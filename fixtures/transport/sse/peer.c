/*
 * The loopback HTTP/SSE peer for the GraphQL SSE adapter checks.
 *
 * It binds 127.0.0.1 on an ephemeral port, prints `PORT <n>`, accepts the scripted number of
 * connections, serves one script named by its single argument, and exits. It never binds a
 * public interface and reaches no external service.
 *
 * The peer parses each request structurally: the request line into method and target, each field
 * line into a lowercased name and its exact value, and the body by the declared Content-Length.
 * It reports what it parsed before writing the response, so the check binds its assertions to the
 * parsed request rather than to text it merely observes passing.
 *
 * Output rows: `PORT <port>`, `REQUEST <conn> <method> <target>`,
 * `HEADER <conn> <lowercase name> <hex value>`, `BODY <conn> <hex octets>`,
 * `ENDREQUEST <conn>`, `CLOSED <conn> <elapsed-ms>` (sse5: the peer's monotonic milliseconds
 * between finishing its event write and observing the client's close), and `COUNT <n>` (sse8:
 * its `GET /count` probe). A probe request is answered without being reported or counted as a
 * GraphQL request.
 *
 * Scripts:
 *   sse1  one request; a 200 `text/event-stream; charset=utf-8` response carrying one `next`
 *         event with partial data and an error, then `complete`
 *   sse2  one request; an initial payload, two subsequent defer/stream payloads, and `complete`
 *   sse3  one request; one `next` event whose JSON payload spans several `data:` lines, then
 *         `complete`
 *   sse4  two requests; the first response names an event ID and a retry value before its events,
 *         the second response answers the resumed request
 *   sse5  one request; a close-delimited stream (head and one `next` event carrying an event ID),
 *         then the peer blocks reading until the client's close arrives and reports
 *         `CLOSED <conn> <elapsed-ms>`
 *   sse6  one request; a `503` response whose media type is an event stream
 *   sse7  one request; a `200` response whose media type is `application/json`
 *   sse8  request-count detector: serves and counts every `/graphql` request, and answers a
 *         `GET /count` probe with `COUNT <n>`
 *
 * Usage:
 *   peer <sse1|sse2|sse3|sse4|sse5|sse6|sse7|sse8>
 */

#define _POSIX_C_SOURCE 200809L

#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

#define HEAD_CAP 65536u
#define BODY_CAP 65536u

/* The scripted payloads, as the exact JSON text the peer writes. */
static const char *sse1_payload =
    "{\"data\":{\"heroUpdated\":{\"id\":\"1\",\"name\":\"R2-D2\"}},"
    "\"errors\":[{\"message\":\"name is stale\",\"path\":[\"heroUpdated\",\"name\"]}]}";

static const char *sse2_initial =
    "{\"data\":{\"hero\":{\"id\":\"1\",\"name\":\"R2-D2\",\"friends\":[]}},\"hasNext\":true}";
static const char *sse2_sub1 =
    "{\"incremental\":[{\"path\":[\"hero\"],\"data\":{\"home\":\"Tatooine\"}}],"
    "\"errors\":[{\"message\":\"home deferred\",\"path\":[\"hero\",\"home\"]}],\"hasNext\":true}";
static const char *sse2_sub2 =
    "{\"incremental\":[{\"path\":[\"hero\",\"friends\"],\"items\":[\"f1\",\"f2\"]}],"
    "\"errors\":[{\"message\":\"friend unavailable\",\"path\":[\"hero\",\"friends\",1]}],"
    "\"hasNext\":false}";

static const char *sse3_payload =
    "{\"data\":\n{\"heroUpdated\":{\"id\":\"1\",\"name\":\"R2-D2\"}}}";

static const char *sse4_first =
    "id: first-event\nretry: 1500\nevent: next\ndata: {\"data\":{\"event\":\"first\"}}\n\n"
    "event: complete\ndata: \n\n";
static const char *sse4_second =
    "event: next\ndata: {\"data\":{\"event\":\"second\"}}\n\n"
    "event: complete\ndata: \n\n";

static const char *sse5_event =
    "id: close-event\nevent: next\ndata: {\"data\":{\"event\":\"open\"}}\n\n";

/* ------------------------------------------------------------------------------------------ */
/* Reporting helpers.                                                                          */
/* ------------------------------------------------------------------------------------------ */

static void print_hex(const unsigned char *bytes, size_t length) {
  size_t i;
  for (i = 0; i < length; i++) {
    printf("%02x", bytes[i]);
  }
}

static void lower_in_place(char *text) {
  char *p;
  for (p = text; *p; p++) {
    if (*p >= 'A' && *p <= 'Z') {
      *p = (char)(*p - 'A' + 'a');
    }
  }
}

static int send_all(int fd, const char *bytes, size_t length) {
  size_t sent = 0;
  while (sent < length) {
    ssize_t written = send(fd, bytes + sent, length - sent, 0);
    if (written < 0) {
      if (errno == EINTR) {
        continue;
      }
      return -1;
    }
    sent += (size_t)written;
  }
  return 0;
}

static int send_str(int fd, const char *text) {
  return send_all(fd, text, strlen(text));
}

/* ------------------------------------------------------------------------------------------ */
/* Request parsing.                                                                            */
/* ------------------------------------------------------------------------------------------ */

/* Read through the blank line that ends the request head, one octet at a time so no body byte is
 * consumed here. Returns the head length, or -1 when the peer ends before the head completes. */
static ssize_t read_head(int fd, char *head) {
  size_t used = 0;
  while (used + 1 < HEAD_CAP) {
    ssize_t got = recv(fd, head + used, 1, 0);
    if (got < 0) {
      if (errno == EINTR) {
        continue;
      }
      return -1;
    }
    if (got == 0) {
      return -1;
    }
    used += 1;
    if (used >= 4 && memcmp(head + used - 4, "\r\n\r\n", 4) == 0) {
      head[used] = '\0';
      return (ssize_t)used;
    }
  }
  return -1;
}

/* Read exactly `want` body octets into `body`. */
static int read_body(int fd, unsigned char *body, size_t want) {
  size_t used = 0;
  while (used < want) {
    ssize_t got = recv(fd, body + used, want - used, 0);
    if (got < 0) {
      if (errno == EINTR) {
        continue;
      }
      return -1;
    }
    if (got == 0) {
      return -1;
    }
    used += (size_t)got;
  }
  return 0;
}

/* Parse one request from `fd`, print its structural rows for connection `conn`, and return 0 for
 * a served request, 1 for a `GET /count` probe (whose report the caller writes, and which is not
 * a counted request), or -1 on a read failure. */
static int handle_request(int fd, int conn) {
  char head[HEAD_CAP];
  char method[64];
  char target[4096];
  char *first_end;
  char *cursor;
  size_t content_length = 0;
  int report = 1;
  static unsigned char body[BODY_CAP];

  ssize_t head_length = read_head(fd, head);
  if (head_length <= 0) {
    return -1;
  }
  first_end = strstr(head, "\r\n");
  if (first_end == NULL) {
    return -1;
  }
  *first_end = '\0';
  if (sscanf(head, "%63s %4095s", method, target) != 2) {
    return -1;
  }
  if (strcmp(method, "GET") == 0 && strcmp(target, "/count") == 0) {
    report = 0;
  }
  if (report) {
    printf("REQUEST %d %s %s\n", conn, method, target);
  }

  cursor = first_end + 2;
  for (;;) {
    char *line_end = strstr(cursor, "\r\n");
    char *colon;
    char *value;
    size_t value_length;
    if (line_end == NULL || line_end == cursor) {
      break;
    }
    *line_end = '\0';
    colon = strchr(cursor, ':');
    if (colon != NULL) {
      *colon = '\0';
      value = colon + 1;
      while (*value == ' ' || *value == '\t') {
        value++;
      }
      value_length = strlen(value);
      while (value_length > 0 &&
             (value[value_length - 1] == ' ' || value[value_length - 1] == '\t')) {
        value[--value_length] = '\0';
      }
      lower_in_place(cursor);
      if (report) {
        printf("HEADER %d %s ", conn, cursor);
        print_hex((const unsigned char *)value, value_length);
        printf("\n");
      }
      if (strcmp(cursor, "content-length") == 0) {
        content_length = (size_t)strtoul(value, NULL, 10);
      }
    }
    cursor = line_end + 2;
  }

  if (content_length > BODY_CAP) {
    printf("ERROR request body of %zu octets exceeds the peer's %u-octet buffer\n",
           content_length, BODY_CAP);
    fflush(stdout);
    return -1;
  }
  if (content_length > 0 && read_body(fd, body, content_length) != 0) {
    return -1;
  }
  if (report) {
    printf("BODY %d ", conn);
    print_hex(body, content_length);
    printf("\n");
    printf("ENDREQUEST %d\n", conn);
  }
  fflush(stdout);
  return report ? 0 : 1;
}

/* ------------------------------------------------------------------------------------------ */
/* Scripted responses.                                                                         */
/* ------------------------------------------------------------------------------------------ */

static const char *event_stream_head =
    "HTTP/1.1 200 OK\r\n"
    "Content-Type: Text/Event-Stream; charset=utf-8\r\n"
    "Connection: close\r\n"
    "\r\n";

static void respond(int fd, const char *mode, int conn) {
  if (strcmp(mode, "sse1") == 0) {
    send_str(fd, event_stream_head);
    send_str(fd, "event: next\ndata: ");
    send_str(fd, sse1_payload);
    send_str(fd, "\n\n");
    send_str(fd, "event: complete\ndata: \n\n");
  } else if (strcmp(mode, "sse2") == 0) {
    send_str(fd, event_stream_head);
    send_str(fd, "event: next\ndata: ");
    send_str(fd, sse2_initial);
    send_str(fd, "\n\n");
    send_str(fd, "event: next\ndata: ");
    send_str(fd, sse2_sub1);
    send_str(fd, "\n\n");
    send_str(fd, "event: next\ndata: ");
    send_str(fd, sse2_sub2);
    send_str(fd, "\n\n");
    send_str(fd, "event: complete\ndata: \n\n");
  } else if (strcmp(mode, "sse3") == 0) {
    /* The payload is written as several data lines; the event-stream parser joins them with LF,
     * and the joined text is still one JSON document. */
    send_str(fd, event_stream_head);
    send_str(fd, "event: next\n");
    send_str(fd, "data: {\"data\":\n");
    send_str(fd, "data: {\"heroUpdated\":{\"id\":\"1\",\"name\":\"R2-D2\"}}}\n");
    send_str(fd, "\n");
    send_str(fd, "event: complete\ndata: \n\n");
  } else if (strcmp(mode, "sse4") == 0) {
    send_str(fd, event_stream_head);
    send_str(fd, conn == 1 ? sse4_first : sse4_second);
  } else if (strcmp(mode, "sse6") == 0) {
    send_str(fd,
             "HTTP/1.1 503 Service Unavailable\r\n"
             "Content-Type: text/event-stream\r\n"
             "Connection: close\r\n"
             "\r\n"
             "unavailable\n");
  } else if (strcmp(mode, "sse7") == 0) {
    send_str(fd,
             "HTTP/1.1 200 OK\r\n"
             "Content-Type: application/json\r\n"
             "Connection: close\r\n"
             "\r\n"
             "{}");
  }
}

/* The sse8 script: a request-count detector. It serves and counts every `/graphql` request and
 * answers a `GET /count` probe with the count it has served, without counting the probe. The
 * consumer makes its manual control request first, then the request under test; because a pooled
 * send completes before the public open returns, any request the open made is already ahead of
 * the probe in the accept queue, so the reported count is affirmative rather than a time-window
 * absence. */
static void serve_sse8(int listen_fd) {
  int count = 0;
  for (;;) {
    int fd = accept(listen_fd, NULL, NULL);
    int kind;
    if (fd < 0) {
      if (errno == EINTR) {
        continue;
      }
      printf("ERROR accept: %s\n", strerror(errno));
      fflush(stdout);
      return;
    }
    kind = handle_request(fd, count + 1);
    if (kind < 0) {
      printf("ERROR reading a counted request\n");
      fflush(stdout);
      close(fd);
      return;
    }
    if (kind == 1) {
      printf("COUNT %d\n", count);
      fflush(stdout);
      send_str(fd, event_stream_head);
      send_str(fd, "event: complete\ndata: \n\n");
      close(fd);
      return;
    }
    count++;
    send_str(fd, event_stream_head);
    send_str(fd, "event: complete\ndata: \n\n");
    close(fd);
  }
}

/* Read the monotonic clock in nanoseconds, or -1 with errno set. */
static int monotonic_ns(int64_t *out) {
  struct timespec now;
  if (clock_gettime(CLOCK_MONOTONIC, &now) != 0) {
    return -1;
  }
  *out = (int64_t)now.tv_sec * 1000000000LL + (int64_t)now.tv_nsec;
  return 0;
}

/* The sse5 script: serve a close-delimited stream — the event-stream head and exactly one
 * `next` event carrying an event ID — then block reading the same connection until the client's
 * close arrives. It measures the monotonic milliseconds between finishing the event write and
 * observing the close (a clean EOF or ECONNRESET/EPIPE), reports `CLOSED <conn> <elapsed-ms>`,
 * and returns without closing the socket before the close was observed. */
static int serve_sse5(int listen_fd) {
  int fd;
  char drain[64];
  int64_t started_ns;
  int64_t closed_ns;
  int64_t elapsed_ms;

  for (;;) {
    fd = accept(listen_fd, NULL, NULL);
    if (fd >= 0) {
      break;
    }
    if (errno == EINTR) {
      continue;
    }
    printf("ERROR accept: %s\n", strerror(errno));
    fflush(stdout);
    return 1;
  }
  if (handle_request(fd, 1) != 0) {
    printf("ERROR reading request 1\n");
    fflush(stdout);
    close(fd);
    return 1;
  }
  if (send_str(fd, event_stream_head) != 0 || send_str(fd, sse5_event) != 0) {
    printf("ERROR writing the event stream: %s\n", strerror(errno));
    fflush(stdout);
    close(fd);
    return 1;
  }
  if (monotonic_ns(&started_ns) != 0) {
    printf("ERROR reading the monotonic clock: %s\n", strerror(errno));
    fflush(stdout);
    close(fd);
    return 1;
  }
  for (;;) {
    ssize_t got = recv(fd, drain, sizeof drain, 0);
    if (got == 0) {
      break;
    }
    if (got < 0) {
      if (errno == EINTR) {
        continue;
      }
      if (errno == ECONNRESET || errno == EPIPE) {
        break;
      }
      printf("ERROR recv: %s\n", strerror(errno));
      fflush(stdout);
      close(fd);
      return 1;
    }
  }
  if (monotonic_ns(&closed_ns) != 0) {
    printf("ERROR reading the monotonic clock: %s\n", strerror(errno));
    fflush(stdout);
    close(fd);
    return 1;
  }
  elapsed_ms = (closed_ns - started_ns) / 1000000LL;
  if (elapsed_ms < 0) {
    elapsed_ms = 0;
  }
  printf("CLOSED 1 %lld\n", (long long)elapsed_ms);
  fflush(stdout);
  close(fd);
  return 0;
}

/* ------------------------------------------------------------------------------------------ */
/* Entry point.                                                                                */
/* ------------------------------------------------------------------------------------------ */

static int listen_on_loopback(int *out_port) {
  int fd = socket(AF_INET, SOCK_STREAM, 0);
  int reuse = 1;
  struct sockaddr_in address;
  socklen_t length = sizeof address;
  if (fd < 0) {
    return -1;
  }
  setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &reuse, sizeof reuse);
  memset(&address, 0, sizeof address);
  address.sin_family = AF_INET;
  address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  address.sin_port = 0;
  if (bind(fd, (struct sockaddr *)&address, sizeof address) != 0) {
    close(fd);
    return -1;
  }
  if (listen(fd, 4) != 0) {
    close(fd);
    return -1;
  }
  if (getsockname(fd, (struct sockaddr *)&address, &length) != 0) {
    close(fd);
    return -1;
  }
  *out_port = (int)ntohs(address.sin_port);
  return fd;
}

int main(int argc, char **argv) {
  const char *mode;
  int port = 0;
  int listen_fd;
  int conn;

  if (argc < 2) {
    fprintf(stderr, "usage: peer <sse1|sse2|sse3|sse4|sse5|sse6|sse7|sse8>\n");
    return 2;
  }
  mode = argv[1];
  if (strcmp(mode, "sse1") != 0 && strcmp(mode, "sse2") != 0 && strcmp(mode, "sse3") != 0 &&
      strcmp(mode, "sse4") != 0 && strcmp(mode, "sse5") != 0 && strcmp(mode, "sse6") != 0 &&
      strcmp(mode, "sse7") != 0 && strcmp(mode, "sse8") != 0) {
    fprintf(stderr, "unknown script %s\n", mode);
    return 2;
  }

  listen_fd = listen_on_loopback(&port);
  if (listen_fd < 0) {
    fprintf(stderr, "the peer could not bind 127.0.0.1: %s\n", strerror(errno));
    return 1;
  }
  printf("PORT %d\n", port);
  fflush(stdout);

  if (strcmp(mode, "sse8") == 0) {
    serve_sse8(listen_fd);
    close(listen_fd);
    return 0;
  }

  if (strcmp(mode, "sse5") == 0) {
    int status = serve_sse5(listen_fd);
    close(listen_fd);
    return status;
  }

  for (conn = 1; conn <= (strcmp(mode, "sse4") == 0 ? 2 : 1); conn++) {
    int fd = accept(listen_fd, NULL, NULL);
    if (fd < 0) {
      if (errno == EINTR) {
        conn--;
        continue;
      }
      printf("ERROR accept: %s\n", strerror(errno));
      fflush(stdout);
      close(listen_fd);
      return 1;
    }
    if (handle_request(fd, conn) != 0) {
      printf("ERROR reading request %d\n", conn);
      fflush(stdout);
      close(fd);
      close(listen_fd);
      return 1;
    }
    respond(fd, mode, conn);
    close(fd);
  }
  close(listen_fd);
  return 0;
}
