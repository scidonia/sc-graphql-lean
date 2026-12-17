/*
 * The loopback RFC 6455 peer for the graphql-transport-ws LeanIn adapter's checks.
 *
 * It binds 127.0.0.1 on an ephemeral port, prints `PORT <n>`, accepts one connection, serves one
 * script named by its single argument, and exits. It never binds a public interface and reaches
 * no external service.
 *
 * For the handshake scripts, the peer reports the subprotocol it parsed from the request head
 * and the value it wrote into the response head as two separate fields, both bound to the actual
 * exchange: `OFFER <hex>` is the request's parsed `Sec-WebSocket-Protocol`, `SELECTED <hex>` is
 * the value this peer put in the response's `Sec-WebSocket-Protocol`. A field with no value is
 * printed as the bare label. The accept value is derived from the parsed `Sec-WebSocket-Key`, so
 * an otherwise valid upgrade is valid except where a script changes the selected subprotocol.
 *
 * Scripts:
 *   li1       echo the actual offered subprotocol (omitting the response field when nothing was
 *             offered), parse the client's `connection_init`, report it, acknowledge it, then
 *             answer the close handshake
 *   li2-none  send an otherwise valid 101 with no `Sec-WebSocket-Protocol` field, then release
 *             the failed upgrade
 *   li2-wrong send an otherwise valid 101 selecting `not-graphql-transport-ws`, then release
 *             the failed upgrade
 *   li3       echo the actual offered subprotocol, parse the client's `connection_init`, report
 *             it, acknowledge it, report the client's next text frame, then send one fixed result
 *             and completion for its operation without waiting for a matching id, and answer the
 *             close handshake
 *   li4       echo the actual offered subprotocol, parse the client's `connection_init`, report
 *             it, acknowledge it, send one fixed protocol ping, then report the client's next text
 *             frame without checking its payload and answer the close handshake
 *   li5       echo the actual offered subprotocol, parse the client's `connection_init`, report
 *             it, acknowledge it, report the client's next text frame, send one fixed pong
 *             carrying the requested payload, then answer the close handshake
 *   li6       echo the actual offered subprotocol, parse the client's `connection_init`, report
 *             it, acknowledge it, report the client's first text frame, then report the next two
 *             text frames without checking their contents, and answer the close handshake
 *   li7       echo the actual offered subprotocol, parse the client's `connection_init`, report
 *             it, acknowledge it, then report and echo the client's close handshake without
 *             checking its code or reason
 *   li8       echo the actual offered subprotocol, parse the client's `connection_init`, report
 *             it, acknowledge it, then report the client's close handshake once and echo it
 *             without checking its code or reason
 *   li9       echo the actual offered subprotocol, parse the client's `connection_init`, report
 *             it, acknowledge it, then initiate a close with code 4002 and reason
 *             `t3b-li9-peer-close`, report the close frame it sent, and require the client's
 *             masked empty close reply
 *   li10      echo the actual offered subprotocol, parse the client's `connection_init`, report
 *             it, acknowledge it, then shut its write side down and close the socket without
 *             sending a WebSocket Close frame; report `CARRIER_EOF` after the close and do not
 *             wait for another client frame
 *   li11      echo the actual offered subprotocol, parse the client's `connection_init`, report
 *             it, acknowledge it, report the two subscribes, send next for li11-mux-a, next for
 *             li11-mux-b, next for li11-mux-a, complete li11-mux-a, and complete li11-mux-b, then
 *             answer the close handshake
 *   li12      echo the actual offered subprotocol, parse the client's `connection_init`, report
 *             it, acknowledge it, report the li12-bounded-op subscribe, send three nexts for it,
 *             then answer the close handshake
 *   li13      echo the actual offered subprotocol, parse the client's `connection_init`, report
 *             it, acknowledge it, report the li13-cancel-op subscribe and its complete, report
 *             the li13-next-op subscribe, send one next for it, then answer the close handshake
 *   li14      serve two sequential connections: each echoes the actual offered subprotocol,
 *             parses and reports the client's `connection_init`, acknowledges it, reports the
 *             li14-resub-op subscribe, sends one next for it (li14-resub-1 on the first
 *             connection, li14-resub-2 on the second), then answers the close handshake
 *
 * Output rows: `PORT <port>`, `OFFER [hex]`, `SELECTED [hex]`, `TEXT <hex octets>`,
 * `CLOSE <code> <hex reason>`, `CLIENT_CLOSE_EMPTY`, `CARRIER_EOF`, and `ERROR <detail>` before a
 * nonzero exit.
 * The `li3`, `li4`, `li5`, `li6`, `li7`, `li8`, `li9` and `li10` scripts do not print the
 * `OFFER`/`SELECTED` rows, so their row stream starts with the handshake frames.
 *
 * Every client frame must be masked, as RFC 6455 requires; an unmasked frame is reported as an
 * ERROR rather than accepted.
 *
 * Usage:
 *   peer <li1|li2-none|li2-wrong|li3|li4|li5|li6|li7|li8|li9|li10|li11|li12|li13|li14>
 */

#define _POSIX_C_SOURCE 200809L

#include <arpa/inet.h>
#include <errno.h>
#include <netinet/in.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <strings.h>
#include <sys/socket.h>
#include <unistd.h>

#define WS_GUID "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"
#define HEAD_CAP 65536u
#define FRAME_CAP 1048576u

/* The distinct wrong selection the li2-wrong script writes. */
static const char *wrong_protocol = "not-graphql-transport-ws";

/* The scripted acknowledgement, as the exact text the peer writes. */
static const char *ack_message = "{\"type\":\"connection_ack\"}";

/* The scripted result and completion the `li3` script sends for its operation, as the exact text
 * the peer writes. */
static const char *li3_result_message =
    "{\"type\":\"next\",\"id\":\"li3-op\",\"payload\":"
    "{\"data\":{\"heroUpdated\":{\"id\":\"1\",\"name\":\"R2-D2\"}}}}";
static const char *li3_complete_message = "{\"type\":\"complete\",\"id\":\"li3-op\"}";

/* The fixed protocol ping the `li4` script sends. Its payload is distinct from the liveness
 * probe payload the transport check uses. */
static const char *li4_ping_message =
    "{\"type\":\"ping\",\"payload\":{\"nonce\":\"t3b-li4-inbound\"}}";

/* The fixed protocol pong the `li5` script answers the client's outbound ping with. Its payload is
 * the value the LI5 caller requests, so the reply binding cannot pass on a different value. */
static const char *li5_pong_message =
    "{\"type\":\"pong\",\"payload\":{\"nonce\":\"t3b-li5-outbound\"}}";

/* The close the `li9` script initiates immediately after the acknowledgement, and the reason it
 * reports from the exact frame it sent. */
static const int li9_close_code = 4002;
static const char *li9_close_reason = "t3b-li9-peer-close";

static int fail(const char *detail) {
  printf("ERROR %s\n", detail);
  fflush(stdout);
  return 1;
}

/* ------------------------------------------------------------------------------------------- */
/* SHA-1 and base64, so the accept value needs no library beyond the C runtime.                */
/* ------------------------------------------------------------------------------------------- */

typedef struct {
  uint32_t h[5];
  uint64_t total;
  unsigned char block[64];
  size_t used;
} Sha1;

static uint32_t rol(uint32_t value, int shift) {
  return (value << shift) | (value >> (32 - shift));
}

static void sha1_compress(uint32_t h[5], const unsigned char block[64]) {
  uint32_t w[80];
  int i;
  for (i = 0; i < 16; i++) {
    w[i] = ((uint32_t)block[i * 4] << 24) | ((uint32_t)block[i * 4 + 1] << 16) |
           ((uint32_t)block[i * 4 + 2] << 8) | (uint32_t)block[i * 4 + 3];
  }
  for (i = 16; i < 80; i++) {
    w[i] = rol(w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16], 1);
  }
  uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4];
  for (i = 0; i < 80; i++) {
    uint32_t f, k;
    if (i < 20) {
      f = (b & c) | ((~b) & d);
      k = 0x5A827999u;
    } else if (i < 40) {
      f = b ^ c ^ d;
      k = 0x6ED9EBA1u;
    } else if (i < 60) {
      f = (b & c) | (b & d) | (c & d);
      k = 0x8F1BBCDCu;
    } else {
      f = b ^ c ^ d;
      k = 0xCA62C1D6u;
    }
    uint32_t temp = rol(a, 5) + f + e + k + w[i];
    e = d;
    d = c;
    c = rol(b, 30);
    b = a;
    a = temp;
  }
  h[0] += a;
  h[1] += b;
  h[2] += c;
  h[3] += d;
  h[4] += e;
}

static void sha1_init(Sha1 *state) {
  state->h[0] = 0x67452301u;
  state->h[1] = 0xEFCDAB89u;
  state->h[2] = 0x98BADCFEu;
  state->h[3] = 0x10325476u;
  state->h[4] = 0xC3D2E1F0u;
  state->total = 0;
  state->used = 0;
}

static void sha1_update(Sha1 *state, const unsigned char *data, size_t length) {
  state->total += (uint64_t)length;
  while (length > 0) {
    size_t room = 64 - state->used;
    size_t take = length < room ? length : room;
    memcpy(state->block + state->used, data, take);
    state->used += take;
    data += take;
    length -= take;
    if (state->used == 64) {
      sha1_compress(state->h, state->block);
      state->used = 0;
    }
  }
}

static void sha1_final(Sha1 *state, unsigned char digest[20]) {
  uint64_t bits = state->total * 8;
  unsigned char pad = 0x80;
  sha1_update(state, &pad, 1);
  unsigned char zero = 0;
  while (state->used != 56) {
    sha1_update(state, &zero, 1);
  }
  unsigned char length[8];
  int i;
  for (i = 0; i < 8; i++) {
    length[i] = (unsigned char)((bits >> (56 - 8 * i)) & 0xffu);
  }
  sha1_update(state, length, 8);
  for (i = 0; i < 5; i++) {
    digest[i * 4] = (unsigned char)((state->h[i] >> 24) & 0xffu);
    digest[i * 4 + 1] = (unsigned char)((state->h[i] >> 16) & 0xffu);
    digest[i * 4 + 2] = (unsigned char)((state->h[i] >> 8) & 0xffu);
    digest[i * 4 + 3] = (unsigned char)(state->h[i] & 0xffu);
  }
}

static void base64_encode(const unsigned char *data, size_t length, char *out) {
  static const char *alphabet =
      "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  size_t i = 0;
  size_t o = 0;
  while (i + 3 <= length) {
    uint32_t value = ((uint32_t)data[i] << 16) | ((uint32_t)data[i + 1] << 8) | data[i + 2];
    out[o++] = alphabet[(value >> 18) & 63u];
    out[o++] = alphabet[(value >> 12) & 63u];
    out[o++] = alphabet[(value >> 6) & 63u];
    out[o++] = alphabet[value & 63u];
    i += 3;
  }
  if (i < length) {
    uint32_t value = (uint32_t)data[i] << 16;
    int remaining = (int)(length - i);
    if (remaining > 1) {
      value |= (uint32_t)data[i + 1] << 8;
    }
    out[o++] = alphabet[(value >> 18) & 63u];
    out[o++] = alphabet[(value >> 12) & 63u];
    out[o++] = remaining > 1 ? alphabet[(value >> 6) & 63u] : '=';
    out[o++] = '=';
  }
  out[o] = '\0';
}

static int accept_key(const char *key, char *out, size_t capacity) {
  Sha1 state;
  unsigned char digest[20];
  char material[512];
  int written = snprintf(material, sizeof(material), "%s%s", key, WS_GUID);
  if (written <= 0 || (size_t)written >= sizeof(material)) {
    return -1;
  }
  sha1_init(&state);
  sha1_update(&state, (const unsigned char *)material, (size_t)written);
  sha1_final(&state, digest);
  if (capacity < 29) {
    return -1;
  }
  base64_encode(digest, 20, out);
  return 0;
}

/* ------------------------------------------------------------------------------------------- */
/* Carrier I/O and RFC 6455 framing.                                                           */
/* ------------------------------------------------------------------------------------------- */

typedef struct {
  int fin;
  int opcode;
  unsigned char *payload;
  size_t length;
} Frame;

static int send_all(int fd, const void *data, size_t length) {
  const unsigned char *bytes = data;
  while (length > 0) {
    ssize_t sent = send(fd, bytes, length, MSG_NOSIGNAL);
    if (sent < 0) {
      if (errno == EINTR) {
        continue;
      }
      return -1;
    }
    if (sent == 0) {
      return -1;
    }
    bytes += (size_t)sent;
    length -= (size_t)sent;
  }
  return 0;
}

static int recv_exact(int fd, unsigned char *buffer, size_t length) {
  size_t got = 0;
  while (got < length) {
    ssize_t received = recv(fd, buffer + got, length - got, 0);
    if (received < 0) {
      if (errno == EINTR) {
        continue;
      }
      return -1;
    }
    if (received == 0) {
      return 0;
    }
    got += (size_t)received;
  }
  return 1;
}

static void report_hex(const char *label, const unsigned char *bytes, size_t length) {
  printf("%s ", label);
  size_t i;
  for (i = 0; i < length; i++) {
    printf("%02x", bytes[i]);
  }
  printf("\n");
  fflush(stdout);
}

/* Report a parsed or written header value, or the bare label when the value is absent. */
static void report_field(const char *label, const char *value) {
  if (value == NULL || value[0] == '\0') {
    printf("%s\n", label);
  } else {
    report_hex(label, (const unsigned char *)value, strlen(value));
  }
  fflush(stdout);
}

/* Whether the frame's payload contains `needle`, without assuming the payload is NUL-terminated. */
static int payload_contains(const Frame *frame, const char *needle) {
  size_t needle_length = strlen(needle);
  if (needle_length == 0 || frame->length < needle_length) {
    return 0;
  }
  size_t i;
  for (i = 0; i + needle_length <= frame->length; i++) {
    if (memcmp(frame->payload + i, needle, needle_length) == 0) {
      return 1;
    }
  }
  return 0;
}

static void report_text(const Frame *frame) {
  report_hex("TEXT", frame->payload, frame->length);
}

static int close_code(const Frame *frame) {
  if (frame->length < 2) {
    return -1;
  }
  return ((int)frame->payload[0] << 8) | (int)frame->payload[1];
}

static void report_close(const Frame *frame) {
  printf("CLOSE %d ", close_code(frame));
  fflush(stdout);
  if (frame->length > 2) {
    size_t i;
    for (i = 2; i < frame->length; i++) {
      printf("%02x", frame->payload[i]);
    }
  }
  printf("\n");
  fflush(stdout);
}

static int send_frame(int fd, int opcode, const unsigned char *payload, size_t length) {
  unsigned char header[10];
  size_t header_length;
  header[0] = (unsigned char)(0x80 | (opcode & 0x0f));
  if (length < 126) {
    header[1] = (unsigned char)length;
    header_length = 2;
  } else if (length <= 0xffffu) {
    header[1] = 126;
    header[2] = (unsigned char)((length >> 8) & 0xffu);
    header[3] = (unsigned char)(length & 0xffu);
    header_length = 4;
  } else {
    header[1] = 127;
    int i;
    for (i = 0; i < 8; i++) {
      header[2 + i] = (unsigned char)((length >> (56 - 8 * i)) & 0xffu);
    }
    header_length = 10;
  }
  if (send_all(fd, header, header_length) != 0) {
    return -1;
  }
  if (length > 0 && send_all(fd, payload, length) != 0) {
    return -1;
  }
  return 0;
}

static int send_text(int fd, const char *text) {
  return send_frame(fd, 0x1, (const unsigned char *)text, strlen(text));
}

static int recv_frame(int fd, Frame *out) {
  unsigned char header[2];
  int received = recv_exact(fd, header, 2);
  if (received <= 0) {
    return received;
  }
  out->fin = (header[0] & 0x80) != 0;
  out->opcode = header[0] & 0x0f;
  int masked = (header[1] & 0x80) != 0;
  uint64_t length = header[1] & 0x7fu;
  if (length == 126) {
    unsigned char extended[2];
    if (recv_exact(fd, extended, 2) <= 0) {
      return -1;
    }
    length = ((uint64_t)extended[0] << 8) | extended[1];
  } else if (length == 127) {
    unsigned char extended[8];
    if (recv_exact(fd, extended, 8) <= 0) {
      return -1;
    }
    length = 0;
    int i;
    for (i = 0; i < 8; i++) {
      length = (length << 8) | extended[i];
    }
  }
  if (!masked) {
    printf("ERROR the client sent an unmasked frame\n");
    fflush(stdout);
    return -1;
  }
  if (length > FRAME_CAP) {
    printf("ERROR the client frame announced %llu octets\n", (unsigned long long)length);
    fflush(stdout);
    return -1;
  }
  unsigned char mask[4];
  if (recv_exact(fd, mask, 4) <= 0) {
    return -1;
  }
  unsigned char *payload = malloc(length == 0 ? 1 : (size_t)length);
  if (payload == NULL) {
    return -1;
  }
  if (length > 0 && recv_exact(fd, payload, (size_t)length) <= 0) {
    free(payload);
    return -1;
  }
  size_t i;
  for (i = 0; i < (size_t)length; i++) {
    payload[i] ^= mask[i % 4];
  }
  out->payload = payload;
  out->length = (size_t)length;
  return 1;
}

static void free_frame(Frame *frame) {
  free(frame->payload);
  frame->payload = NULL;
}

static int echo_close(int fd, Frame *frame) {
  int result = send_frame(fd, 0x8, frame->payload, frame->length);
  free_frame(frame);
  return result;
}

/* Read frames until the client's close frame and answer it. A text frame that arrives here is
 * reported and ignored; the script has already delivered everything the check asserts on. */
static int drain_until_close(int fd) {
  for (;;) {
    Frame frame;
    memset(&frame, 0, sizeof(frame));
    int received = recv_frame(fd, &frame);
    if (received <= 0) {
      return 0;
    }
    if (frame.opcode == 0x8) {
      report_close(&frame);
      return echo_close(fd, &frame);
    }
    if (frame.opcode == 0x1) {
      report_text(&frame);
    } else {
      printf("ERROR unexpected client opcode %d\n", frame.opcode);
      fflush(stdout);
      free_frame(&frame);
      return -1;
    }
    free_frame(&frame);
  }
}

/* ------------------------------------------------------------------------------------------- */
/* HTTP upgrade.                                                                               */
/* ------------------------------------------------------------------------------------------- */

static int read_head(int fd, unsigned char *buffer, size_t capacity, size_t *length) {
  size_t used = 0;
  while (used + 1 < capacity) {
    ssize_t received = recv(fd, buffer + used, capacity - 1 - used, 0);
    if (received < 0) {
      if (errno == EINTR) {
        continue;
      }
      return -1;
    }
    if (received == 0) {
      return -1;
    }
    used += (size_t)received;
    buffer[used] = '\0';
    if (strstr((const char *)buffer, "\r\n\r\n") != NULL) {
      *length = used;
      return 0;
    }
  }
  return -1;
}

static int header_value(const char *head, const char *name, char *out, size_t capacity) {
  size_t name_length = strlen(name);
  const char *line = head;
  while (*line != '\0') {
    const char *end = strstr(line, "\r\n");
    if (end == NULL || end == line) {
      break;
    }
    if ((size_t)(end - line) > name_length && strncasecmp(line, name, name_length) == 0 &&
        line[name_length] == ':') {
      const char *value = line + name_length + 1;
      while (value < end && (*value == ' ' || *value == '\t')) {
        value++;
      }
      const char *value_end = end;
      while (value_end > value && (value_end[-1] == ' ' || value_end[-1] == '\t')) {
        value_end--;
      }
      size_t length = (size_t)(value_end - value);
      if (length >= capacity) {
        length = capacity - 1;
      }
      memcpy(out, value, length);
      out[length] = '\0';
      return 0;
    }
    line = end + 2;
  }
  return -1;
}

static int send_upgrade(int fd, const char *accept, const char *protocol) {
  char response[1024];
  int written;
  if (protocol != NULL && protocol[0] != '\0') {
    written = snprintf(response, sizeof(response),
                       "HTTP/1.1 101 Switching Protocols\r\n"
                       "Upgrade: websocket\r\n"
                       "Connection: Upgrade\r\n"
                       "Sec-WebSocket-Accept: %s\r\n"
                       "Sec-WebSocket-Protocol: %s\r\n\r\n",
                       accept, protocol);
  } else {
    written = snprintf(response, sizeof(response),
                       "HTTP/1.1 101 Switching Protocols\r\n"
                       "Upgrade: websocket\r\n"
                       "Connection: Upgrade\r\n"
                       "Sec-WebSocket-Accept: %s\r\n\r\n",
                       accept);
  }
  if (written <= 0 || (size_t)written >= sizeof(response)) {
    return -1;
  }
  return send_all(fd, response, (size_t)written);
}

/* Report the client's next text frame as the exact text it wrote, or report why it could not be
 * read. */
static int report_next_text(int fd, const char *detail) {
  Frame frame;
  memset(&frame, 0, sizeof(frame));
  int received = recv_frame(fd, &frame);
  if (received <= 0) {
    return fail(detail);
  }
  if (frame.opcode != 0x1) {
    free_frame(&frame);
    return fail(detail);
  }
  report_text(&frame);
  free_frame(&frame);
  return 0;
}

/* Write one `next` message for the operation id carrying the exact payload text. */
static int send_next_payload(int fd, const char *id, const char *payload) {
  char message[1024];
  int written = snprintf(message, sizeof(message),
                         "{\"type\":\"next\",\"id\":\"%s\",\"payload\":%s}", id, payload);
  if (written <= 0 || (size_t)written >= sizeof(message)) {
    return -1;
  }
  return send_text(fd, message);
}

/* Write one `complete` message for the operation id. */
static int send_complete_id(int fd, const char *id) {
  char message[256];
  int written = snprintf(message, sizeof(message), "{\"type\":\"complete\",\"id\":\"%s\"}", id);
  if (written <= 0 || (size_t)written >= sizeof(message)) {
    return -1;
  }
  return send_text(fd, message);
}

/* One connection of the li14 script: upgrade echoing the offered subprotocol, report and
 * acknowledge the client's connection_init, report the resub-op subscribe, send one next carrying
 * `payload`, then drain to the close. The script prints no OFFER/SELECTED rows. */
static int serve_li14_connection(int listener, const char *payload) {
  int fd;
  do {
    fd = accept(listener, NULL, NULL);
  } while (fd < 0 && errno == EINTR);
  if (fd < 0) {
    return fail("the peer could not accept the connection");
  }
  unsigned char head[HEAD_CAP];
  size_t head_length = 0;
  if (read_head(fd, head, sizeof(head), &head_length) != 0) {
    close(fd);
    return fail("the li14 upgrade request head was not read");
  }
  char key[256];
  if (header_value((const char *)head, "sec-websocket-key", key, sizeof(key)) != 0) {
    close(fd);
    return fail("the li14 request carries no Sec-WebSocket-Key");
  }
  char accept[64];
  if (accept_key(key, accept, sizeof(accept)) != 0) {
    close(fd);
    return fail("the li14 Sec-WebSocket-Accept was not computed");
  }
  char offered[256];
  int has_offer = header_value((const char *)head, "sec-websocket-protocol", offered,
                               sizeof(offered)) == 0 &&
                  offered[0] != '\0';
  const char *selected = has_offer ? offered : NULL;
  if (send_upgrade(fd, accept, selected) != 0) {
    close(fd);
    return fail("the li14 upgrade response was not written");
  }
  if (report_next_text(fd, "the li14 connection_init frame was not read") != 0) {
    close(fd);
    return 1;
  }
  if (send_text(fd, ack_message) != 0) {
    close(fd);
    return fail("the li14 connection_ack was not written");
  }
  if (report_next_text(fd, "the li14 subscribe frame was not read") != 0) {
    close(fd);
    return 1;
  }
  if (send_next_payload(fd, "li14-resub-op", payload) != 0) {
    close(fd);
    return fail("the li14 operation result was not written");
  }
  int status = drain_until_close(fd);
  close(fd);
  return status == 0 ? 0 : 1;
}

/* Serve the two sequential connections of the li14 script on one listener. */
static int serve_li14_pair(int listener) {
  if (serve_li14_connection(listener, "{\"data\":{\"result\":\"li14-resub-1\"}}") != 0) {
    close(listener);
    return 1;
  }
  if (serve_li14_connection(listener, "{\"data\":{\"result\":\"li14-resub-2\"}}") != 0) {
    close(listener);
    return 1;
  }
  close(listener);
  return 0;
}

/* ------------------------------------------------------------------------------------------- */
/* Entry point.                                                                                */
/* ------------------------------------------------------------------------------------------- */

int main(int argc, char **argv) {
  if (argc != 2) {
    return fail("usage: peer <li1|li2-none|li2-wrong|li3|li4|li5|li6|li7|li8|li9|li10|li11|li12|li13|li14>");
  }
  const char *mode = argv[1];
  int script_li1 = strcmp(mode, "li1") == 0;
  int script_none = strcmp(mode, "li2-none") == 0;
  int script_wrong = strcmp(mode, "li2-wrong") == 0;
  int script_li3 = strcmp(mode, "li3") == 0;
  int script_li4 = strcmp(mode, "li4") == 0;
  int script_li5 = strcmp(mode, "li5") == 0;
  int script_li6 = strcmp(mode, "li6") == 0;
  int script_li7 = strcmp(mode, "li7") == 0;
  int script_li8 = strcmp(mode, "li8") == 0;
  int script_li9 = strcmp(mode, "li9") == 0;
  int script_li10 = strcmp(mode, "li10") == 0;
  int script_li11 = strcmp(mode, "li11") == 0;
  int script_li12 = strcmp(mode, "li12") == 0;
  int script_li13 = strcmp(mode, "li13") == 0;
  int script_li14 = strcmp(mode, "li14") == 0;
  if (!script_li1 && !script_none && !script_wrong && !script_li3 && !script_li4 && !script_li5 &&
      !script_li6 && !script_li7 && !script_li8 && !script_li9 && !script_li10 && !script_li11 &&
      !script_li12 && !script_li13 && !script_li14) {
    char detail[128];
    snprintf(detail, sizeof(detail), "unknown script %s", mode);
    return fail(detail);
  }
  signal(SIGPIPE, SIG_IGN);

  int listener = socket(AF_INET, SOCK_STREAM, 0);
  if (listener < 0) {
    return fail("the listening socket could not be created");
  }
  int one = 1;
  setsockopt(listener, SOL_SOCKET, SO_REUSEADDR, &one, sizeof(one));
  struct sockaddr_in address;
  memset(&address, 0, sizeof(address));
  address.sin_family = AF_INET;
  address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  address.sin_port = 0;
  if (bind(listener, (struct sockaddr *)&address, sizeof(address)) < 0) {
    return fail("the peer could not bind 127.0.0.1");
  }
  socklen_t address_length = sizeof(address);
  if (getsockname(listener, (struct sockaddr *)&address, &address_length) < 0) {
    return fail("the peer could not read its bound address");
  }
  if (listen(listener, 1) < 0) {
    return fail("the peer could not listen");
  }
  printf("PORT %d\n", (int)ntohs(address.sin_port));
  fflush(stdout);

  if (script_li14) {
    return serve_li14_pair(listener);
  }

  int fd = accept(listener, NULL, NULL);
  if (fd < 0) {
    return fail("the peer could not accept the connection");
  }
  close(listener);

  static unsigned char head[HEAD_CAP];
  size_t head_length = 0;
  if (read_head(fd, head, sizeof(head), &head_length) != 0) {
    return fail("the peer could not read the request head");
  }

  char key[256];
  if (header_value((const char *)head, "sec-websocket-key", key, sizeof(key)) != 0) {
    return fail("the request carries no Sec-WebSocket-Key");
  }
  char accept[64];
  if (accept_key(key, accept, sizeof(accept)) != 0) {
    return fail("the peer could not compute Sec-WebSocket-Accept");
  }

  char offered[256];
  int has_offer = header_value((const char *)head, "sec-websocket-protocol", offered,
                               sizeof(offered)) == 0 &&
                  offered[0] != '\0';
  const char *selected = NULL;
  if (script_li1 || script_li3 || script_li4 || script_li5 || script_li6 || script_li7 ||
      script_li8 || script_li9 || script_li10 || script_li11 || script_li12 || script_li13) {
    selected = has_offer ? offered : NULL;
  } else if (script_wrong) {
    selected = wrong_protocol;
  }
  if (!script_li3 && !script_li4 && !script_li5 && !script_li6 && !script_li7 && !script_li8 &&
      !script_li9 && !script_li10 && !script_li11 && !script_li12 && !script_li13) {
    report_field("OFFER", has_offer ? offered : NULL);
    report_field("SELECTED", selected);
  }

  if (send_upgrade(fd, accept, selected) != 0) {
    return fail("the peer could not write the upgrade response");
  }

  if (!script_li1 && !script_li3 && !script_li4 && !script_li5 && !script_li6 && !script_li7 &&
      !script_li8 && !script_li9 && !script_li10 && !script_li11 && !script_li12 &&
      !script_li13) {
    /* The upgrade is refused by the client below; release the connection cleanly. */
    close(fd);
    return 0;
  }

  Frame frame;
  memset(&frame, 0, sizeof(frame));
  int received = recv_frame(fd, &frame);
  if (received <= 0) {
    return fail("the peer could not read connection_init");
  }
  if (frame.opcode != 0x1) {
    free_frame(&frame);
    return fail("the client's first frame is not a text frame");
  }
  report_text(&frame);
  if (!payload_contains(&frame, "\"connection_init\"")) {
    free_frame(&frame);
    return fail("the client's first message is not connection_init");
  }
  free_frame(&frame);
  if (send_text(fd, ack_message) != 0) {
    return fail("the peer could not write connection_ack");
  }
  if (script_li10) {
    /* End the carrier cleanly without a WebSocket Close frame: send FIN on the write side, close
     * the socket, then report the end. Do not wait for another client frame. */
    if (shutdown(fd, SHUT_WR) != 0) {
      close(fd);
      return fail("the peer could not shut down its write side");
    }
    close(fd);
    printf("CARRIER_EOF\n");
    fflush(stdout);
    return 0;
  }
  if (script_li9) {
    /* Initiate the close immediately after the acknowledgement. The row reports the exact frame
     * sent; the script then requires the client's masked empty-payload close reply and does not
     * wait for a later application message. */
    unsigned char close_payload[2 + 64];
    size_t reason_length = strlen(li9_close_reason);
    close_payload[0] = (unsigned char)((li9_close_code >> 8) & 0xff);
    close_payload[1] = (unsigned char)(li9_close_code & 0xff);
    memcpy(close_payload + 2, li9_close_reason, reason_length);
    if (send_frame(fd, 0x8, close_payload, 2 + reason_length) != 0) {
      return fail("the peer could not write its close frame");
    }
    Frame sent;
    memset(&sent, 0, sizeof(sent));
    sent.payload = close_payload;
    sent.length = 2 + reason_length;
    report_close(&sent);
    memset(&frame, 0, sizeof(frame));
    received = recv_frame(fd, &frame);
    if (received <= 0) {
      return fail("the peer could not read the client's close reply");
    }
    if (frame.opcode != 0x8) {
      free_frame(&frame);
      return fail("the client's reply to the peer close is not a close frame");
    }
    if (frame.length != 0) {
      free_frame(&frame);
      return fail("the client's close reply carries a payload");
    }
    free_frame(&frame);
    printf("CLIENT_CLOSE_EMPTY\n");
    fflush(stdout);
    close(fd);
    return 0;
  }
  if (script_li3) {
    /* Report the client's next text frame and answer it with the fixed result and completion,
     * without waiting for a matching operation id. */
    memset(&frame, 0, sizeof(frame));
    received = recv_frame(fd, &frame);
    if (received <= 0) {
      return fail("the peer could not read the client's subscribe");
    }
    if (frame.opcode != 0x1) {
      free_frame(&frame);
      return fail("the client's subscribe is not a text frame");
    }
    report_text(&frame);
    free_frame(&frame);
    if (send_text(fd, li3_result_message) != 0) {
      return fail("the peer could not write the operation result");
    }
    if (send_text(fd, li3_complete_message) != 0) {
      return fail("the peer could not write the operation completion");
    }
  }
  if (script_li5) {
    /* Report the client's outbound ping as the actual text it wrote, then answer it with one fixed
     * pong carrying the requested payload. */
    memset(&frame, 0, sizeof(frame));
    received = recv_frame(fd, &frame);
    if (received <= 0) {
      return fail("the peer could not read the client's ping");
    }
    if (frame.opcode != 0x1) {
      free_frame(&frame);
      return fail("the client's ping is not a text frame");
    }
    report_text(&frame);
    free_frame(&frame);
    if (send_text(fd, li5_pong_message) != 0) {
      return fail("the peer could not write the protocol pong");
    }
  }
  if (script_li6) {
    /* Report the client's initial subscribe, then the next two actual text frames without
     * checking their contents: the check binds the first to the cancellation's complete id and
     * the second to the follow-on subscription, so a second complete in the follow-on position
     * fails the assertion there. */
    int index;
    for (index = 0; index < 3; index++) {
      memset(&frame, 0, sizeof(frame));
      received = recv_frame(fd, &frame);
      if (received <= 0) {
        return fail("the peer could not read the client's li6 frame");
      }
      if (frame.opcode != 0x1) {
        free_frame(&frame);
        return fail("the client's li6 frame is not a text frame");
      }
      report_text(&frame);
      free_frame(&frame);
    }
  }
  if (script_li4) {
    /* Send one fixed protocol ping, then report the client's next text frame as the actual text it
     * wrote; the check builds the expected reply from the ping it received. */
    if (send_text(fd, li4_ping_message) != 0) {
      return fail("the peer could not write the protocol ping");
    }
    memset(&frame, 0, sizeof(frame));
    received = recv_frame(fd, &frame);
    if (received <= 0) {
      return fail("the peer could not read the client's pong");
    }
    if (frame.opcode != 0x1) {
      free_frame(&frame);
      return fail("the client's pong is not a text frame");
    }
    report_text(&frame);
    free_frame(&frame);
  }
  if (script_li11) {
    /* Report the two subscribes, then send next for A, next for B, next for A, complete A, and
     * complete B, in that order, before draining to the close. */
    if (report_next_text(fd, "the peer could not read the client's li11 first subscribe") != 0) {
      return 1;
    }
    if (report_next_text(fd, "the peer could not read the client's li11 second subscribe") != 0) {
      return 1;
    }
    if (send_next_payload(fd, "li11-mux-a", "{\"data\":{\"result\":\"li11-a-1\"}}") != 0 ||
        send_next_payload(fd, "li11-mux-b", "{\"data\":{\"result\":\"li11-b-1\"}}") != 0 ||
        send_next_payload(fd, "li11-mux-a", "{\"data\":{\"result\":\"li11-a-2\"}}") != 0 ||
        send_complete_id(fd, "li11-mux-a") != 0 ||
        send_complete_id(fd, "li11-mux-b") != 0) {
      return fail("the peer could not write the li11 messages");
    }
  }
  if (script_li12) {
    /* Report the bounded-op subscribe, send three nexts for it, then drain to the close. */
    if (report_next_text(fd, "the peer could not read the client's li12 subscribe") != 0) {
      return 1;
    }
    if (send_next_payload(fd, "li12-bounded-op",
                          "{\"data\":{\"result\":\"li12-bounded-1\"}}") != 0 ||
        send_next_payload(fd, "li12-bounded-op",
                          "{\"data\":{\"result\":\"li12-bounded-2\"}}") != 0 ||
        send_next_payload(fd, "li12-bounded-op",
                          "{\"data\":{\"result\":\"li12-bounded-3\"}}") != 0) {
      return fail("the peer could not write the li12 operation results");
    }
  }
  if (script_li13) {
    /* Report the cancelled operation's subscribe and complete, report the follow-on subscribe,
     * send one next for it, then drain to the close. */
    if (report_next_text(fd, "the peer could not read the client's li13 subscribe") != 0) {
      return 1;
    }
    if (report_next_text(fd, "the peer could not read the client's li13 complete") != 0) {
      return 1;
    }
    if (report_next_text(fd, "the peer could not read the client's li13 follow-on subscribe") != 0) {
      return 1;
    }
    if (send_next_payload(fd, "li13-next-op", "{\"data\":{\"result\":\"li13-second-1\"}}") != 0) {
      return fail("the peer could not write the li13 follow-on result");
    }
  }
  int drained = drain_until_close(fd);
  close(fd);
  return drained == 0 ? 0 : 1;
}
