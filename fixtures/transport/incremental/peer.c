/*
 * The loopback HTTP/multipart peer for the GraphQL incremental transport checks.
 *
 * It binds 127.0.0.1 on an ephemeral port, prints `PORT <n>`, accepts one scripted connection,
 * serves the script named by its single argument, and exits. It never binds a public interface
 * and reaches no external service.
 *
 * The peer parses each request structurally: the request line into method and target, each field
 * line into a lowercased name and its exact value, and the body by the declared Content-Length.
 * It reports what it parsed before writing the response, so the check binds its assertions to the
 * parsed request rather than to text it merely observes passing.
 *
 * Output rows: `PORT <port>`, `REQUEST <conn> <method> <target>`,
 * `HEADER <conn> <lowercase name> <hex value>`, `BODY <conn> <hex octets>`,
 * `ENDREQUEST <conn>`, and `CLOSED <conn>` once the scripted connection is closed.
 *
 * Scripts:
 *   inc1  one request; a 200 `multipart/mixed; boundary="-"` response whose body is written in
 *         small chunks with a short delay between writes: an initial part with partial data and
 *         an indexed error, a defer part, a stream part, and the closing delimiter
 *   inc2  one request; a 200 `multipart/mixed; boundary="-"` response carrying the head and only
 *         the first part's bytes, then the peer closes the connection without the closing
 *         delimiter (a truncated body)
 *
 * Usage:
 *   peer <inc1|inc2>
 */

#define _POSIX_C_SOURCE 200809L

#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/socket.h>
#include <time.h>
#include <unistd.h>

#define HEAD_CAP 65536u
#define BODY_CAP 65536u

/* The response head the incremental scripts share. The boundary is a single hyphen, so the
 * dash-boundary is `---`, the delimiter is CRLF `---`, and the close delimiter is `-----`. */
static const char *multipart_head =
    "HTTP/1.1 200 OK\r\n"
    "Content-Type: multipart/mixed; boundary=\"-\"\r\n"
    "Connection: close\r\n"
    "\r\n";

/* The inc1 body: three JSON parts separated by delimiters and ended by the closing delimiter. */
static const char *inc1_body =
    "---\r\n"
    "Content-Type: application/json\r\n"
    "\r\n"
    "{\"data\":{\"hero\":{\"name\":\"Aria\",\"friends\":[{\"name\":\"Bo\"},{\"name\":\"Cy\"}]}},"
    "\"errors\":[{\"message\":\"friends partial\",\"path\":[\"hero\",\"friends\",1]}],"
    "\"hasNext\":true}\r\n"
    "---\r\n"
    "Content-Type: application/json\r\n"
    "\r\n"
    "{\"incremental\":[{\"label\":\"heroDefer\",\"path\":[\"hero\"],"
    "\"data\":{\"bio\":\"archer\"}}],"
    "\"errors\":[{\"message\":\"defer failed\",\"path\":[\"hero\",\"bio\"]}],"
    "\"hasNext\":true}\r\n"
    "---\r\n"
    "Content-Type: application/json\r\n"
    "\r\n"
    "{\"incremental\":[{\"path\":[\"hero\",\"friends\"],"
    "\"items\":[{\"name\":\"Dax\"}]}],"
    "\"errors\":[{\"message\":\"stream failed\",\"path\":[\"hero\",\"friends\",2]}],"
    "\"hasNext\":false}\r\n"
    "-----\r\n";

/* The inc2 body: the head and first part bytes only, with no closing delimiter. */
static const char *inc2_body =
    "---\r\n"
    "Content-Type: application/json\r\n"
    "\r\n"
    "{\"data\":{\"hero\":{\"name\":\"Aria\"}},\"hasNext\":true}\r\n";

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

static void sleep_millis(long millis) {
  struct timespec pause;
  pause.tv_sec = millis / 1000;
  pause.tv_nsec = (millis % 1000) * 1000000L;
  while (nanosleep(&pause, &pause) != 0 && errno == EINTR) {
  }
}

/* Write `body` in `chunk_size` pieces, waiting `delay_ms` between pieces, so the client's carrier
 * delivers the response body as several separate read pieces rather than one. */
static int send_chunked(int fd, const char *body, size_t length, size_t chunk_size,
                        long delay_ms) {
  size_t offset = 0;
  while (offset < length) {
    size_t chunk = length - offset;
    if (chunk > chunk_size) {
      chunk = chunk_size;
    }
    if (send_all(fd, body + offset, chunk) != 0) {
      return -1;
    }
    offset += chunk;
    if (offset < length) {
      sleep_millis(delay_ms);
    }
  }
  return 0;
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
 * a served request or -1 on a read failure. */
static int handle_request(int fd, int conn) {
  char head[HEAD_CAP];
  char method[64];
  char target[4096];
  char *first_end;
  char *cursor;
  size_t content_length = 0;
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
  printf("REQUEST %d %s %s\n", conn, method, target);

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
      printf("HEADER %d %s ", conn, cursor);
      print_hex((const unsigned char *)value, value_length);
      printf("\n");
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
  printf("BODY %d ", conn);
  print_hex(body, content_length);
  printf("\n");
  printf("ENDREQUEST %d\n", conn);
  fflush(stdout);
  return 0;
}

/* ------------------------------------------------------------------------------------------ */
/* Scripted responses.                                                                         */
/* ------------------------------------------------------------------------------------------ */

static int respond(int fd, const char *mode) {
  if (strcmp(mode, "inc1") == 0) {
    if (send_str(fd, multipart_head) != 0) {
      return -1;
    }
    sleep_millis(40);
    return send_chunked(fd, inc1_body, strlen(inc1_body), 48u, 40L);
  }
  if (strcmp(mode, "inc2") == 0) {
    if (send_str(fd, multipart_head) != 0) {
      return -1;
    }
    sleep_millis(40);
    return send_all(fd, inc2_body, strlen(inc2_body));
  }
  return -1;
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
  int fd;
  int status = 0;
  int nodelay = 1;

  if (argc < 2) {
    fprintf(stderr, "usage: peer <inc1|inc2>\n");
    return 2;
  }
  mode = argv[1];
  if (strcmp(mode, "inc1") != 0 && strcmp(mode, "inc2") != 0) {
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

  fd = accept(listen_fd, NULL, NULL);
  while (fd < 0 && errno == EINTR) {
    fd = accept(listen_fd, NULL, NULL);
  }
  if (fd < 0) {
    printf("ERROR accept: %s\n", strerror(errno));
    fflush(stdout);
    close(listen_fd);
    return 1;
  }
  setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &nodelay, sizeof nodelay);

  if (handle_request(fd, 1) != 0) {
    printf("ERROR reading request 1\n");
    fflush(stdout);
    close(fd);
    close(listen_fd);
    return 1;
  }
  if (respond(fd, mode) != 0) {
    printf("ERROR writing the multipart response: %s\n", strerror(errno));
    fflush(stdout);
    status = 1;
  }
  close(fd);
  printf("CLOSED 1\n");
  fflush(stdout);
  close(listen_fd);
  return status;
}
