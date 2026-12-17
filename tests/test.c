/* Differential tests against tests/ref.h, RFC 4648 vectors, and guard pages
   to catch out-of-bounds reads and writes. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <unistd.h>
#include "vb64.h"
#include "ref.h"

static uint64_t rng = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static int failures = 0;
#define CHECK(c, ...) do { if (!(c)) { failures++; fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); if (failures > 20) exit(1); } } while (0)

/* A buffer of n bytes that ends exactly at an inaccessible page. */
typedef struct { uint8_t *base; size_t maplen; uint8_t *p; } guarded;
static guarded galloc(size_t n) {
  size_t pg = (size_t)sysconf(_SC_PAGESIZE);
  size_t data = (n + pg - 1) / pg * pg;
  guarded g;
  g.maplen = data + pg;
  g.base = mmap(NULL, g.maplen, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  if (g.base == MAP_FAILED) { perror("mmap"); exit(1); }
  mprotect(g.base + data, pg, PROT_NONE);
  g.p = g.base + data - n;
  return g;
}
static void gfree(guarded g) { munmap(g.base, g.maplen); }

typedef size_t (*encf)(uint8_t *, const uint8_t *, size_t);
typedef ptrdiff_t (*decf)(uint8_t *, const uint8_t *, size_t);
static encf enc_fn = vb64_encode;
static decf dec_fn = vb64_decode;

#if defined(__aarch64__)
size_t vb64_encode_neon(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_neon(uint8_t *, const uint8_t *, size_t);
/* Only valid on CPUs with FEAT_DIT. */
static unsigned long dit_get(void) { unsigned long v; __asm__ volatile("mrs %0, S3_3_C4_C2_5" : "=r"(v)); return v; }
static void dit_on(void) { __asm__ volatile(".inst 0xd503415f" ::: "memory"); }
static void dit_off(void) { __asm__ volatile(".inst 0xd503405f" ::: "memory"); }
#endif
/* When set, every call must leave DIT as it found it. */
static int check_dit = 0;
static unsigned long dit_want;
static void dit_check(const char *what, size_t n) {
#if defined(__aarch64__)
  if (check_dit) CHECK(dit_get() == dit_want, "%s n=%zu changed DIT", what, n);
#else
  (void)what; (void)n;
#endif
}

static void check_encode(const uint8_t *in, size_t n) {
  guarded src = galloc(n), dst = galloc(VB64_ENCODED_LEN(n));
  memcpy(src.p, in, n);
  uint8_t *ref = malloc(VB64_ENCODED_LEN(n) + 1);
  size_t rl = ref_encode(ref, in, n);
  dit_check("encode", n);
  size_t l = enc_fn(dst.p, src.p, n);
  dit_check("encode", n);
  CHECK(l == rl, "encode len n=%zu got %zu want %zu", n, l, rl);
  CHECK(memcmp(dst.p, ref, rl) == 0, "encode bytes n=%zu", n);
  free(ref); gfree(src); gfree(dst);
}

static void check_decode(const uint8_t *in, size_t n) {
  guarded src = galloc(n), dst = galloc(VB64_DECODE_CAPACITY(n));
  memcpy(src.p, in, n);
  uint8_t *ref = malloc(n + 1);
  ptrdiff_t rl = ref_decode(ref, in, n);
  dit_check("decode", n);
  ptrdiff_t l = dec_fn(dst.p, src.p, n);
  dit_check("decode", n);
  CHECK(l == rl, "decode len n=%zu got %td want %td [%.*s]", n, l, rl, (int)(n < 80 ? n : 80), in);
  if (rl >= 0 && l == rl) CHECK(memcmp(dst.p, ref, (size_t)rl) == 0, "decode bytes n=%zu", n);
  free(ref); gfree(src); gfree(dst);
}

static void suite(void) {
  static const char *rfc[][2] = {
    {"", ""}, {"f", "Zg=="}, {"fo", "Zm8="}, {"foo", "Zm9v"},
    {"foob", "Zm9vYg=="}, {"fooba", "Zm9vYmE="}, {"foobar", "Zm9vYmFy"}};
  for (int i = 0; i < 7; i++) {
    uint8_t out[16]; size_t n = strlen(rfc[i][0]);
    size_t l = enc_fn(out, (const uint8_t *)rfc[i][0], n);
    CHECK(l == strlen(rfc[i][1]) && !memcmp(out, rfc[i][1], l), "rfc encode %d", i);
    ptrdiff_t d = dec_fn(out, (const uint8_t *)rfc[i][1], strlen(rfc[i][1]));
    CHECK(d == (ptrdiff_t)n && !memcmp(out, rfc[i][0], n), "rfc decode %d", i);
  }
  static const char *bad[] = {"Zg", "Zg=", "Zh==", "Zm9=", "Z===", "====", "Zg==Zg==", "Zm9v\n", "Zm 9", "Zm9v=AAA", ("\x80" "AAA"), "AA\xff="};
  for (size_t i = 0; i < sizeof bad / sizeof *bad; i++) {
    uint8_t out[16];
    CHECK(dec_fn(out, (const uint8_t *)bad[i], strlen(bad[i])) == -1, "accepted bad %zu", i);
  }

  uint8_t *buf = malloc(1 << 16), *enc = malloc(1 << 17);
  for (int iter = 0; iter < 20000; iter++) {
    size_t n = iter < 600 ? (size_t)iter : rnd() % (iter % 100 == 0 ? 60000 : 700);
    for (size_t i = 0; i < n; i++) buf[i] = (uint8_t)rnd();
    check_encode(buf, n);
    size_t el = ref_encode(enc, buf, n);
    check_decode(enc, el);
    if (el) {
      /* Corrupt one or two positions, sometimes with alphabet chars, '=' or high bytes. */
      for (int k = 0; k < 1 + (int)(rnd() % 2); k++) {
        size_t pos = rnd() % el;
        uint8_t c;
        switch (rnd() % 4) {
          case 0: c = (uint8_t)rnd(); break;
          case 1: c = '='; break;
          case 2: c = (uint8_t)REF_ALPHA[rnd() % 64]; break;
          default: c = (uint8_t)(0x80 | rnd()); break;
        }
        enc[pos] = c;
      }
      check_decode(enc, el);
      check_decode(enc, el - 1);
    }
  }
  /* Every char in every position of the final quad and of a full quad. */
  for (int pos = 0; pos < 8; pos++)
    for (int c = 0; c < 256; c++) {
      uint8_t q[8]; memcpy(q, "QUJDQQ==", 8); q[pos] = (uint8_t)c; check_decode(q, 8);
      memcpy(q, "QUJDQUJD", 8); q[pos] = (uint8_t)c; check_decode(q, 8);
    }
  free(buf); free(enc);
}

int main(void) {
  printf("implementation: %s\n", vb64_impl());
  suite();
#if defined(__aarch64__)
  if (strstr(vb64_impl(), "-dit")) {
    /* DIT off at entry, then DIT already on at entry: both must restore it. */
    check_dit = 1;
    dit_off(); dit_want = dit_get(); suite();
    dit_on(); dit_want = dit_get(); suite();
    CHECK(dit_get() != 0, "DIT cleared");
    dit_off();
    check_dit = 0;
    printf("DIT restored with DIT off and on at entry\n");
  }
  enc_fn = vb64_encode_neon; dec_fn = vb64_decode_neon;
  suite();
  printf("vb64_*_neon (no DIT) tested\n");
#endif
  if (failures) { printf("FAILED (%d)\n", failures); return 1; }
  printf("all tests passed\n");
  return 0;
}
