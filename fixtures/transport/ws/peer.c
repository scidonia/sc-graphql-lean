/*
 * The loopback RFC 6455 peer for the graphql-transport-ws adapter checks.
 *
 * It binds 127.0.0.1 on an ephemeral port, prints `PORT <n>`, accepts one connection, serves one
 * script named by its single argument, and exits. It never binds a public interface and reaches
 * no external service. The peer is transport-only: every text frame it receives is reported to
 * the check as the exact payload octets, and the check parses the GraphQL message with the pure
 * codec. Each run is a fresh peer for one case.
 *
 * Scripts:
 *   ws1  echo the canonical `graphql-transport-ws` subprotocol, report the client's
 *        connection_init, acknowledge it, then answer the close handshake
 *   ws2  acknowledge, report the subscribe frame, deliver one `next` and `complete` for op-1
 *   ws3  acknowledge, send a JSON ping, report the client's answering pong
 *   ws4  acknowledge, report the client's JSON ping, answer it with a JSON pong
 *   ws5  acknowledge, report the subscribe and complete frames and the second subscribe
 *   ws6  acknowledge, report the client's close code and reason, echo the close frame
 *   ws7  acknowledge, report the first reuse-op subscribe, send its complete, report the
 *        subscribe under the reused id
 *   ws8  acknowledge, report the finished-op subscribe, send its complete, report any text
 *        while draining to the close
 *   ws9  acknowledge, report mux-a and mux-b subscribes, send next mux-a, next mux-b, next
 *        mux-a, complete mux-a, complete mux-b, then drain to the close
 *   ws10 acknowledge, report the bounded-op subscribe, send three nexts for it, then drain
 *   ws11 acknowledge, report the pump-cancel-op subscribe and its complete, report the
 *        pump-second-op subscribe, send one next for it, then drain
 *   ws12 serve two sequential connections: each acknowledges, reports the resub-op subscribe,
 *        sends one next for it (resub-1 on the first connection, resub-2 on the second), and
 *        drains to the close
 *
 * Output rows: `PORT <port>`, `PROTOCOL <offered subprotocol>`, `TEXT <hex octets>`,
 * `CLOSE <code> <hex reason>`, and `ERROR <detail>` before a nonzero exit.
 *
 * Every frame the client sends is masked, as RFC 6455 requires; an unmasked frame is reported as
 * an ERROR rather than accepted. The accept value is derived from the parsed `Sec-WebSocket-Key`.
 *
 * Usage:
 *   peer <ws1|ws2|ws3|ws4|ws5|ws6|ws7|ws8|ws9|ws10|ws11|ws12>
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

/* The canonical subprotocol the ws1 script echoes regardless of what the client offered. */
static const char *canonical_protocol = "graphql-transport-ws";

/* The scripted protocol messages, as the exact text the peer writes. */
static const char *ack_message = "{\"type\":\"connection_ack\"}";
static const char *next_message =
    "{\"type\":\"next\",\"id\":\"op-1\",\"payload\":"
    "{\"data\":{\"heroUpdated\":{\"id\":\"1\",\"name\":\"R2-D2\"}}}}";
static const char *complete_message = "{\"type\":\"complete\",\"id\":\"op-1\"}";
static const char *reuse_complete_message =
    "{\"type\":\"complete\",\"id\":\"reuse-op\"}";
static const char *finished_complete_message =
    "{\"type\":\"complete\",\"id\":\"finished-op\"}";
static const char *ping_message = "{\"type\":\"ping\",\"payload\":{\"nonce\":\"liveness-7\"}}";
static const char *pong_message = "{\"type\":\"pong\",\"payload\":{\"nonce\":\"liveness-7\"}}";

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

static int send_next_payload(int fd, const char *id, const char *payload) {
  char text[1024];
  int written = snprintf(text, sizeof(text),
                         "{\"type\":\"next\",\"id\":\"%s\",\"payload\":%s}", id, payload);
  if (written <= 0 || (size_t)written >= sizeof(text)) {
    return -1;
  }
  return send_text(fd, text);
}

static int send_complete_id(int fd, const char *id) {
  char text[256];
  int written = snprintf(text, sizeof(text), "{\"type\":\"complete\",\"id\":\"%s\"}", id);
  if (written <= 0 || (size_t)written >= sizeof(text)) {
    return -1;
  }
  return send_text(fd, text);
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
    printf("ERROR the client frame announced %llu octets\n",
           (unsigned long long)length);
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

/* Echo the peer's close frame and end the run; used by every script's final drain. */
static int echo_close(int fd, Frame *frame) {
  int result = send_frame(fd, 0x8, frame->payload, frame->length);
  free_frame(frame);
  return result;
}

/* Read frames until the client's close frame and answer it. A text frame that arrives here is
 * reported and ignored; the scripts have already delivered everything the case asserts on. */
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

/* Read the next text frame and report it. A close frame ends the run with its echo; any other
 * opcode is an ERROR. */
static int next_text(int fd) {
  Frame frame;
  memset(&frame, 0, sizeof(frame));
  int received = recv_frame(fd, &frame);
  if (received <= 0) {
    return -1;
  }
  if (frame.opcode == 0x8) {
    report_close(&frame);
    echo_close(fd, &frame);
    return -2;
  }
  if (frame.opcode != 0x1) {
    printf("ERROR expected a text frame, got opcode %d\n", frame.opcode);
    fflush(stdout);
    free_frame(&frame);
    return -1;
  }
  report_text(&frame);
  free_frame(&frame);
  return 0;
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

/* ------------------------------------------------------------------------------------------- */
/* Scripts.                                                                                    */
/* ------------------------------------------------------------------------------------------- */

static int serve_ws1(int fd) {
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_text(fd, ack_message) != 0) {
    return -1;
  }
  return drain_until_close(fd);
}

static int serve_ws2(int fd) {
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_text(fd, ack_message) != 0) {
    return -1;
  }
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_text(fd, next_message) != 0) {
    return -1;
  }
  if (send_text(fd, complete_message) != 0) {
    return -1;
  }
  return drain_until_close(fd);
}

static int serve_ws3(int fd) {
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_text(fd, ack_message) != 0) {
    return -1;
  }
  if (send_text(fd, ping_message) != 0) {
    return -1;
  }
  if (next_text(fd) != 0) {
    return -1;
  }
  return drain_until_close(fd);
}

static int serve_ws4(int fd) {
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_text(fd, ack_message) != 0) {
    return -1;
  }
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_text(fd, pong_message) != 0) {
    return -1;
  }
  return drain_until_close(fd);
}

static int serve_ws5(int fd) {
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_text(fd, ack_message) != 0) {
    return -1;
  }
  if (next_text(fd) != 0) {
    return -1;
  }
  if (next_text(fd) != 0) {
    return -1;
  }
  if (next_text(fd) != 0) {
    return -1;
  }
  return drain_until_close(fd);
}

static int serve_ws6(int fd) {
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_text(fd, ack_message) != 0) {
    return -1;
  }
  Frame frame;
  memset(&frame, 0, sizeof(frame));
  int received = recv_frame(fd, &frame);
  if (received <= 0) {
    return -1;
  }
  if (frame.opcode != 0x8) {
    printf("ERROR expected a close frame, got opcode %d\n", frame.opcode);
    fflush(stdout);
    free_frame(&frame);
    return -1;
  }
  report_close(&frame);
  return echo_close(fd, &frame);
}

static int serve_ws7(int fd) {
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_text(fd, ack_message) != 0) {
    return -1;
  }
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_text(fd, reuse_complete_message) != 0) {
    return -1;
  }
  if (next_text(fd) != 0) {
    return -1;
  }
  return drain_until_close(fd);
}

static int serve_ws8(int fd) {
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_text(fd, ack_message) != 0) {
    return -1;
  }
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_text(fd, finished_complete_message) != 0) {
    return -1;
  }
  return drain_until_close(fd);
}

static int serve_ws9(int fd) {
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_text(fd, ack_message) != 0) {
    return -1;
  }
  if (next_text(fd) != 0) {
    return -1;
  }
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_next_payload(fd, "mux-a", "{\"data\":{\"result\":\"mux-a-1\"}}") != 0) {
    return -1;
  }
  if (send_next_payload(fd, "mux-b", "{\"data\":{\"result\":\"mux-b-1\"}}") != 0) {
    return -1;
  }
  if (send_next_payload(fd, "mux-a", "{\"data\":{\"result\":\"mux-a-2\"}}") != 0) {
    return -1;
  }
  if (send_complete_id(fd, "mux-a") != 0) {
    return -1;
  }
  if (send_complete_id(fd, "mux-b") != 0) {
    return -1;
  }
  return drain_until_close(fd);
}

static int serve_ws10(int fd) {
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_text(fd, ack_message) != 0) {
    return -1;
  }
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_next_payload(fd, "bounded-op", "{\"data\":{\"result\":\"bounded-1\"}}") != 0) {
    return -1;
  }
  if (send_next_payload(fd, "bounded-op", "{\"data\":{\"result\":\"bounded-2\"}}") != 0) {
    return -1;
  }
  if (send_next_payload(fd, "bounded-op", "{\"data\":{\"result\":\"bounded-3\"}}") != 0) {
    return -1;
  }
  return drain_until_close(fd);
}

static int serve_ws11(int fd) {
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_text(fd, ack_message) != 0) {
    return -1;
  }
  if (next_text(fd) != 0) {
    return -1;
  }
  if (next_text(fd) != 0) {
    return -1;
  }
  if (next_text(fd) != 0) {
    return -1;
  }
  if (send_next_payload(fd, "pump-second-op", "{\"data\":{\"result\":\"second-1\"}}") != 0) {
    return -1;
  }
  return drain_until_close(fd);
}

/* One connection of the ws12 script: upgrade, acknowledge, report the resub-op subscribe, send
 * one next carrying `payload`, then drain to the close. */
static int serve_ws12_connection(int listener, const char *payload) {
  int fd;
  do {
    fd = accept(listener, NULL, NULL);
  } while (fd < 0 && errno == EINTR);
  if (fd < 0) {
    fprintf(stderr, "peer: accept failed: %s\n", strerror(errno));
    return 1;
  }

  unsigned char head[HEAD_CAP];
  size_t head_length = 0;
  if (read_head(fd, head, sizeof(head), &head_length) != 0) {
    printf("ERROR the upgrade request head was not read\n");
    fflush(stdout);
    close(fd);
    return 1;
  }
  char key[256];
  if (header_value((const char *)head, "Sec-WebSocket-Key", key, sizeof(key)) != 0) {
    printf("ERROR the upgrade request carries no Sec-WebSocket-Key\n");
    fflush(stdout);
    close(fd);
    return 1;
  }
  char offered[256];
  int has_protocol =
      header_value((const char *)head, "Sec-WebSocket-Protocol", offered, sizeof(offered)) == 0;
  printf("PROTOCOL %s\n", has_protocol ? offered : "<none>");
  fflush(stdout);
  char accept[64];
  if (accept_key(key, accept, sizeof(accept)) != 0) {
    printf("ERROR the accept value was not computed\n");
    fflush(stdout);
    close(fd);
    return 1;
  }
  const char *selected = has_protocol ? offered : NULL;
  if (send_upgrade(fd, accept, selected) != 0) {
    fprintf(stderr, "peer: the upgrade response was not written\n");
    close(fd);
    return 1;
  }

  if (next_text(fd) != 0) {
    close(fd);
    return 1;
  }
  if (send_text(fd, ack_message) != 0) {
    close(fd);
    return 1;
  }
  if (next_text(fd) != 0) {
    close(fd);
    return 1;
  }
  if (send_next_payload(fd, "resub-op", payload) != 0) {
    close(fd);
    return 1;
  }
  int status = drain_until_close(fd);
  close(fd);
  return status;
}

static int serve_ws12_pair(int listener) {
  if (serve_ws12_connection(listener, "{\"data\":{\"result\":\"resub-1\"}}") != 0) {
    close(listener);
    return 1;
  }
  if (serve_ws12_connection(listener, "{\"data\":{\"result\":\"resub-2\"}}") != 0) {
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
  const char *mode;
  if (argc != 2) {
    fprintf(stderr, "usage: peer <ws1|ws2|ws3|ws4|ws5|ws6|ws7|ws8|ws9|ws10|ws11|ws12>\n");
    return 2;
  }
  mode = argv[1];
  signal(SIGPIPE, SIG_IGN);
  setvbuf(stdout, NULL, _IOLBF, 0);

  int listener = socket(AF_INET, SOCK_STREAM, 0);
  if (listener < 0) {
    fprintf(stderr, "peer: socket failed: %s\n", strerror(errno));
    return 1;
  }
  int reuse = 1;
  setsockopt(listener, SOL_SOCKET, SO_REUSEADDR, &reuse, sizeof(reuse));
  struct sockaddr_in address;
  memset(&address, 0, sizeof(address));
  address.sin_family = AF_INET;
  address.sin_port = htons(0);
  address.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
  if (bind(listener, (struct sockaddr *)&address, sizeof(address)) != 0) {
    fprintf(stderr, "peer: bind failed: %s\n", strerror(errno));
    return 1;
  }
  if (listen(listener, 1) != 0) {
    fprintf(stderr, "peer: listen failed: %s\n", strerror(errno));
    return 1;
  }
  socklen_t address_size = sizeof(address);
  if (getsockname(listener, (struct sockaddr *)&address, &address_size) != 0) {
    fprintf(stderr, "peer: getsockname failed: %s\n", strerror(errno));
    return 1;
  }
  printf("PORT %d\n", (int)ntohs(address.sin_port));
  fflush(stdout);

  if (strcmp(mode, "ws12") == 0) {
    return serve_ws12_pair(listener);
  }

  int fd;
  do {
    fd = accept(listener, NULL, NULL);
  } while (fd < 0 && errno == EINTR);
  close(listener);
  if (fd < 0) {
    fprintf(stderr, "peer: accept failed: %s\n", strerror(errno));
    return 1;
  }

  unsigned char head[HEAD_CAP];
  size_t head_length = 0;
  if (read_head(fd, head, sizeof(head), &head_length) != 0) {
    printf("ERROR the upgrade request head was not read\n");
    fflush(stdout);
    close(fd);
    return 1;
  }

  char key[256];
  if (header_value((const char *)head, "Sec-WebSocket-Key", key, sizeof(key)) != 0) {
    printf("ERROR the upgrade request carries no Sec-WebSocket-Key\n");
    fflush(stdout);
    close(fd);
    return 1;
  }
  char offered[256];
  int has_protocol =
      header_value((const char *)head, "Sec-WebSocket-Protocol", offered, sizeof(offered)) == 0;
  printf("PROTOCOL %s\n", has_protocol ? offered : "<none>");
  fflush(stdout);

  char accept[64];
  if (accept_key(key, accept, sizeof(accept)) != 0) {
    printf("ERROR the accept value was not computed\n");
    fflush(stdout);
    close(fd);
    return 1;
  }
  /* The ws1 script always echoes the canonical protocol, so an offer of any other value is
   * refused at the upgrade; the other scripts echo what the client offered. */
  const char *selected = strcmp(mode, "ws1") == 0 ? canonical_protocol
                                                  : (has_protocol ? offered : NULL);
  if (send_upgrade(fd, accept, selected) != 0) {
    fprintf(stderr, "peer: the upgrade response was not written\n");
    close(fd);
    return 1;
  }

  int status;
  if (strcmp(mode, "ws1") == 0) {
    status = serve_ws1(fd);
  } else if (strcmp(mode, "ws2") == 0) {
    status = serve_ws2(fd);
  } else if (strcmp(mode, "ws3") == 0) {
    status = serve_ws3(fd);
  } else if (strcmp(mode, "ws4") == 0) {
    status = serve_ws4(fd);
  } else if (strcmp(mode, "ws5") == 0) {
    status = serve_ws5(fd);
  } else if (strcmp(mode, "ws6") == 0) {
    status = serve_ws6(fd);
  } else if (strcmp(mode, "ws7") == 0) {
    status = serve_ws7(fd);
  } else if (strcmp(mode, "ws8") == 0) {
    status = serve_ws8(fd);
  } else if (strcmp(mode, "ws9") == 0) {
    status = serve_ws9(fd);
  } else if (strcmp(mode, "ws10") == 0) {
    status = serve_ws10(fd);
  } else if (strcmp(mode, "ws11") == 0) {
    status = serve_ws11(fd);
  } else {
    printf("ERROR unknown script %s\n", mode);
    fflush(stdout);
    status = -1;
  }
  close(fd);
  if (status < 0) {
    return 1;
  }
  return 0;
}
