/* Straightforward reference implementation used only by the tests. */
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

static const char REF_ALPHA[] =
    "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

static size_t ref_encode(uint8_t *out, const uint8_t *in, size_t n) {
  size_t o = 0, i = 0;
  for (; i + 3 <= n; i += 3) {
    uint32_t w = (uint32_t)in[i] << 16 | (uint32_t)in[i + 1] << 8 | in[i + 2];
    out[o++] = REF_ALPHA[w >> 18]; out[o++] = REF_ALPHA[(w >> 12) & 63];
    out[o++] = REF_ALPHA[(w >> 6) & 63]; out[o++] = REF_ALPHA[w & 63];
  }
  if (n - i == 1) {
    uint32_t w = (uint32_t)in[i] << 16;
    out[o++] = REF_ALPHA[w >> 18]; out[o++] = REF_ALPHA[(w >> 12) & 63];
    out[o++] = '='; out[o++] = '=';
  } else if (n - i == 2) {
    uint32_t w = (uint32_t)in[i] << 16 | (uint32_t)in[i + 1] << 8;
    out[o++] = REF_ALPHA[w >> 18]; out[o++] = REF_ALPHA[(w >> 12) & 63];
    out[o++] = REF_ALPHA[(w >> 6) & 63]; out[o++] = '=';
  }
  return o;
}

static int ref_val(uint8_t c) {
  const char *p = c ? memchr(REF_ALPHA, c, 64) : NULL;
  return p ? (int)(p - REF_ALPHA) : -1;
}

static ptrdiff_t ref_decode(uint8_t *out, const uint8_t *in, size_t n) {
  if (n % 4) return -1;
  size_t o = 0;
  for (size_t i = 0; i < n; i += 4) {
    int last = i + 4 == n;
    int pads = 0;
    if (last && in[i + 3] == '=') pads = in[i + 2] == '=' ? 2 : 1;
    int v[4];
    for (int k = 0; k < 4 - pads; k++)
      if ((v[k] = ref_val(in[i + k])) < 0) return -1;
    for (int k = 4 - pads; k < 4; k++) v[k] = 0;
    uint32_t w = (uint32_t)v[0] << 18 | v[1] << 12 | v[2] << 6 | v[3];
    if (pads == 2 && (v[1] & 15)) return -1;
    if (pads == 1 && (v[2] & 3)) return -1;
    out[o++] = w >> 16;
    if (pads < 2) out[o++] = w >> 8;
    if (pads < 1) out[o++] = w;
  }
  return (ptrdiff_t)o;
}

/* Base64url without padding, by translation to the padded standard form. */
static size_t ref_url_encode(uint8_t *out, const uint8_t *in, size_t n) {
  size_t len = ref_encode(out, in, n);
  while (len && out[len - 1] == '=') len--;
  for (size_t i = 0; i < len; i++) out[i] = out[i] == '+' ? '-' : out[i] == '/' ? '_' : out[i];
  return len;
}

/* Needs n + 2 bytes at out. */
static ptrdiff_t ref_url_decode(uint8_t *out, const uint8_t *in, size_t n) {
  uint8_t *text = malloc(n + 3);
  size_t len = n;
  int ok = n % 4 != 1;
  for (size_t i = 0; i < n; i++) {
    ok &= in[i] != '+' && in[i] != '/' && in[i] != '=';
    text[i] = in[i] == '-' ? '+' : in[i] == '_' ? '/' : in[i];
  }
  while (len % 4) text[len++] = '=';
  ptrdiff_t got = ok ? ref_decode(out, text, len) : -1;
  free(text);
  return got;
}
