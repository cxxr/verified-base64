/* Differential tests against tests/ref.h, RFC 4648 vectors, and guard pages
   to catch out-of-bounds reads and writes. */
#define __USE_MINGW_ANSI_STDIO 1
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(_WIN32)
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#else
#include <sys/mman.h>
#include <unistd.h>
#endif
#include "vb64.h"
#include "ref.h"

static uint64_t rng = 0x9E3779B97F4A7C15ull;
static uint64_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 7; rng ^= rng << 17; return rng; }
static int failures = 0;
#define CHECK(c, ...) do { if (!(c)) { failures++; fprintf(stderr, __VA_ARGS__); fputc('\n', stderr); if (failures > 20) exit(1); } } while (0)

#if defined(__GNUC__) || defined(__clang__)
/* Existing callers also use VB64_ENCODED_LEN for fixed array bounds. */
_Static_assert(VB64_ENCODED_LEN(3) == 4, "constant expression");
_Static_assert(VB64_ENCODED_LEN(VB64_MAX_INPUT + 1) == SIZE_MAX, "constant overflow");
#endif

static void require(int ok, const char *what) {
  if (!ok) { fprintf(stderr, "%s failed\n", what); exit(1); }
}
#if defined(_WIN32)
static size_t page_size(void) { SYSTEM_INFO info; GetSystemInfo(&info); return info.dwPageSize; }
static uint8_t *map_pages(size_t n) {
  uint8_t *p = VirtualAlloc(NULL, n, MEM_RESERVE | MEM_COMMIT, PAGE_READWRITE);
  require(p != NULL, "VirtualAlloc");
  return p;
}
static void protect(uint8_t *p, size_t n, DWORD access) {
  DWORD old;
  require(VirtualProtect(p, n, access, &old), "VirtualProtect");
}
static void no_access(uint8_t *p, size_t n) { protect(p, n, PAGE_NOACCESS); }
static void read_only(uint8_t *p, size_t n) { protect(p, n, PAGE_READONLY); }
static void unmap_pages(uint8_t *p, size_t n) { (void)n; VirtualFree(p, 0, MEM_RELEASE); }
#else
static size_t page_size(void) { return (size_t)sysconf(_SC_PAGESIZE); }
static uint8_t *map_pages(size_t n) {
  uint8_t *p = mmap(NULL, n, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON, -1, 0);
  require(p != MAP_FAILED, "mmap");
  return p;
}
static void no_access(uint8_t *p, size_t n) { require(!mprotect(p, n, PROT_NONE), "mprotect"); }
static void read_only(uint8_t *p, size_t n) { require(!mprotect(p, n, PROT_READ), "mprotect"); }
static void unmap_pages(uint8_t *p, size_t n) { munmap(p, n); }
#endif

/* A buffer of n bytes that ends exactly at an inaccessible page. */
typedef struct { uint8_t *base; size_t maplen; uint8_t *p; } guarded;
static guarded galloc(size_t n) {
  size_t pg = page_size();
  size_t data = (n + pg - 1) / pg * pg;
  guarded g;
  g.maplen = data + pg;
  g.base = map_pages(g.maplen);
  no_access(g.base + data, pg);
  g.p = g.base + data - n;
  return g;
}
/* Catch a write that restores the original bytes as well as an overrun. */
static void seal_source(guarded g) {
  size_t len = g.maplen - page_size();
  if (len) read_only(g.base, len);
}
static void gfree(guarded g) { unmap_pages(g.base, g.maplen); }

typedef size_t (*encf)(uint8_t *, const uint8_t *, size_t);
typedef ptrdiff_t (*decf)(uint8_t *, const uint8_t *, size_t);

/* The suite runs once per codec. A url codec has no padding. */
typedef struct {
  const char *name;
  int url;
  encf enc, ref_enc;
  decf dec, ref_dec;
  size_t (*enc_len)(size_t), (*dec_cap)(size_t);
} codec;
static size_t std_dec_cap(size_t n) { return VB64_DECODE_CAPACITY(n); }
static const codec std_codec = {"base64", 0, vb64_encode, ref_encode, vb64_decode, ref_decode,
                                vb64_encoded_len, std_dec_cap};
static const codec url_codec = {"base64url", 1, vb64url_encode, ref_url_encode, vb64url_decode, ref_url_decode,
                                vb64url_encoded_len, vb64url_decoded_len};
static codec cur;

#if defined(__aarch64__)
size_t vb64_encode_neon(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_neon(uint8_t *, const uint8_t *, size_t);
size_t vb64url_encode_neon(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64url_decode_neon(uint8_t *, const uint8_t *, size_t);
/* Only valid on CPUs with FEAT_DIT. */
static uint64_t dit_get(void) { uint64_t v; __asm__ volatile("mrs %0, S3_3_C4_C2_5" : "=r"(v)); return v; }
static void dit_on(void) { __asm__ volatile(".inst 0xd503415f" ::: "memory"); }
static void dit_off(void) { __asm__ volatile(".inst 0xd503405f" ::: "memory"); }
/* When set, every call must leave DIT as it found it. */
static int check_dit = 0;
static uint64_t dit_want;
#endif
static void dit_check(const char *what, size_t n) {
#if defined(__aarch64__)
  if (check_dit) CHECK(dit_get() == dit_want, "%s n=%zu changed DIT", what, n);
#else
  (void)what; (void)n;
#endif
}

static void check_encode(const uint8_t *in, size_t n) {
  guarded src = galloc(n), dst = galloc(cur.enc_len(n));
  memcpy(src.p, in, n);
  seal_source(src);
  uint8_t *ref = malloc(VB64_ENCODED_LEN(n) + 1);
  size_t rl = cur.ref_enc(ref, in, n);
  dit_check("encode", n);
  size_t l = cur.enc(dst.p, src.p, n);
  dit_check("encode", n);
  CHECK(l == rl && l == cur.enc_len(n), "encode len n=%zu got %zu want %zu", n, l, rl);
  CHECK(memcmp(dst.p, ref, rl) == 0, "encode bytes n=%zu", n);
  free(ref); gfree(src); gfree(dst);
}

static void check_decode(const uint8_t *in, size_t n) {
  guarded src = galloc(n), dst = galloc(cur.dec_cap(n));
  memcpy(src.p, in, n);
  seal_source(src);
  uint8_t *ref = malloc(n + 2);
  ptrdiff_t rl = cur.ref_dec(ref, in, n);
  dit_check("decode", n);
  ptrdiff_t l = cur.dec(dst.p, src.p, n);
  dit_check("decode", n);
  CHECK(l == rl, "decode len n=%zu got %td want %td [%.*s]", n, l, rl, (int)(n < 80 ? n : 80), in);
  if (rl >= 0 && l == rl) CHECK(memcmp(dst.p, ref, (size_t)rl) == 0, "decode bytes n=%zu", n);
  free(ref); gfree(src); gfree(dst);
}

/* A uint32_t length used to yield a four-byte allocation on 64-bit hosts.
   Put both pointers on an inaccessible page for the rejected calls. */
static void sizing(void) {
  static const uint8_t foo[] = "foo";
  uint8_t out[4] = {0};
  uint32_t narrow = UINT32_C(0xc0000001);
  size_t want = SIZE_MAX > UINT32_MAX ? (size_t)UINT64_C(4294967300) : SIZE_MAX;
  CHECK(VB64_ENCODED_LEN(narrow) == want, "narrow length wrapped");
  CHECK(VB64_ENCODED_LEN(UINT32_C(0xc0000001)) == want, "constant length wrapped");
  CHECK(vb64_encoded_len(VB64_MAX_INPUT) == SIZE_MAX - 3, "largest valid input");
  CHECK(VB64_ENCODED_LEN(VB64_MAX_INPUT + 1) == SIZE_MAX, "first overflow");
  CHECK(VB64_ENCODED_LEN(SIZE_MAX) == SIZE_MAX, "n + 2 overflow");
  size_t i = 3;
  CHECK(VB64_ENCODED_LEN(i++) == 4 && i == 4, "length evaluated more than once");
  guarded src = galloc(0), dst = galloc(0);
  CHECK(vb64_encode_checked(dst.p, 4, src.p, narrow) == SIZE_MAX, "short narrow dst");
  CHECK(vb64_encode_checked(dst.p, SIZE_MAX, src.p, VB64_MAX_INPUT + 1) == SIZE_MAX, "overflow");
  CHECK(vb64_encode(dst.p, src.p, SIZE_MAX) == SIZE_MAX, "unchecked API overflow");
  CHECK(vb64_encode_checked(dst.p, 0, src.p, 0) == 0, "empty input");
  gfree(dst); gfree(src);
  CHECK(vb64_encode_checked(out, 3, foo, 3) == SIZE_MAX && !memcmp(out, "\0\0\0", 4),
        "short dst modified");
  CHECK(vb64_encode_checked(out, sizeof out, foo, 3) == 4 && !memcmp(out, "Zm9v", 4),
        "exact dst");
  CHECK(vb64url_encoded_len(VB64_MAX_INPUT) == SIZE_MAX - 3, "largest valid url input");
  CHECK(vb64url_encoded_len(VB64_MAX_INPUT + 1) == SIZE_MAX, "url overflow");
  CHECK(vb64url_encode(out, foo, SIZE_MAX) == SIZE_MAX, "unchecked url overflow");
  memset(out, 0, sizeof out);
  CHECK(vb64url_encode_checked(out, 2, foo, 2) == SIZE_MAX && !memcmp(out, "\0\0\0", 4),
        "short url dst modified");
  CHECK(vb64url_encode_checked(out, 3, foo, 2) == 3 && !memcmp(out, "Zm8", 4), "exact url dst");
}

static void suite(const codec *c) {
  cur = *c;
  /* Big-endian AArch64 once accepted these 64 forbidden characters. */
  uint8_t bad_vector[68], decoded[51];
  memset(bad_vector, '@', 64);
  memcpy(bad_vector + 64, "AAAA", 4);
  CHECK(cur.dec(decoded, bad_vector, sizeof bad_vector) == -1, "accepted invalid vector");
  static const char *rfc[][3] = {
    {"", "", ""}, {"f", "Zg==", "Zg"}, {"fo", "Zm8=", "Zm8"}, {"foo", "Zm9v", "Zm9v"},
    {"foob", "Zm9vYg==", "Zm9vYg"}, {"fooba", "Zm9vYmE=", "Zm9vYmE"}, {"foobar", "Zm9vYmFy", "Zm9vYmFy"},
    {"\xfb\xff\xbf", "+/+/", "-_-_"}, {"\xff\xfe", "//4=", "__4"}};
  for (size_t i = 0; i < sizeof rfc / sizeof *rfc; i++) {
    const char *raw = rfc[i][0], *text = rfc[i][1 + cur.url];
    uint8_t out[16]; size_t n = strlen(raw);
    size_t l = cur.enc(out, (const uint8_t *)raw, n);
    CHECK(l == strlen(text) && !memcmp(out, text, l), "%s vector encode %zu", cur.name, i);
    ptrdiff_t d = cur.dec(out, (const uint8_t *)text, strlen(text));
    CHECK(d == (ptrdiff_t)n && !memcmp(out, raw, n), "%s vector decode %zu", cur.name, i);
  }
  static const char *bad_std[] = {"Zg", "Zg=", "Zh==", "Zm9=", "Z===", "====", "Zg==Zg==", "Zm9v\n", "Zm 9",
    "Zm9v=AAA", ("\x80" "AAA"), "AA\xff=", "-_-_", NULL};
  static const char *bad_url[] = {"Z", "Zg==", "Zm8=", "Zh", "Zm9", "Zm9vZ", "Zg=", "====", "Zm9v\n", "Zm 9",
    ("\x80" "AAA"), "AA\xff", "+/+/", "Zm9v=", NULL};
  for (const char **s = cur.url ? bad_url : bad_std; *s; s++) {
    uint8_t out[16];
    CHECK(cur.dec(out, (const uint8_t *)*s, strlen(*s)) == -1, "%s accepted bad [%s]", cur.name, *s);
  }

  uint8_t *buf = malloc(1 << 16), *enc = malloc(1 << 17);
  for (int iter = 0; iter < 20000; iter++) {
    size_t n = iter < 600 ? (size_t)iter : rnd() % (iter % 100 == 0 ? 60000 : 700);
    for (size_t i = 0; i < n; i++) buf[i] = (uint8_t)rnd();
    check_encode(buf, n);
    size_t el = cur.ref_enc(enc, buf, n);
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
  /* Every char in every position of the final quad, of a full quad and of a
     shorter final group. */
  for (int pos = 0; pos < 8; pos++)
    for (int c = 0; c < 256; c++) {
      uint8_t q[8]; memcpy(q, "QUJDQQ==", 8); q[pos] = (uint8_t)c; check_decode(q, 8);
      memcpy(q, "QUJDQUJD", 8); q[pos] = (uint8_t)c;
      for (size_t n = 5; n <= 8; n++) check_decode(q, n);
    }
  free(buf); free(enc);
}

#if defined(_WIN32) && defined(__x86_64__)
typedef struct { uint8_t xmm[10][16]; uint64_t rdi, rsi; } saved_regs;

/* Load the registers that Windows callers expect preserved, call fn and
   record them again. The 32 bytes are the home space Windows calls require. */
static void call_with_regs(void *fn, uint8_t *dst, const uint8_t *src, size_t n,
                           const saved_regs *before, saved_regs *after) {
  register const saved_regs *in __asm__("r12") = before;
  register saved_regs *out __asm__("r13") = after;
  register void *target __asm__("r14") = fn;
  register size_t len __asm__("r8") = n;
  __asm__ volatile(
    "movdqu 0(%[in]), %%xmm6\n\t"    "movdqu 16(%[in]), %%xmm7\n\t"
    "movdqu 32(%[in]), %%xmm8\n\t"   "movdqu 48(%[in]), %%xmm9\n\t"
    "movdqu 64(%[in]), %%xmm10\n\t"  "movdqu 80(%[in]), %%xmm11\n\t"
    "movdqu 96(%[in]), %%xmm12\n\t"  "movdqu 112(%[in]), %%xmm13\n\t"
    "movdqu 128(%[in]), %%xmm14\n\t" "movdqu 144(%[in]), %%xmm15\n\t"
    "movq 160(%[in]), %%rdi\n\t"     "movq 168(%[in]), %%rsi\n\t"
    "movq %%rsp, %%rbx\n\t"
    "andq $-16, %%rsp\n\t"
    "subq $32, %%rsp\n\t"
    "callq *%[target]\n\t"
    "movq %%rbx, %%rsp\n\t"
    "movdqu %%xmm6, 0(%[out])\n\t"    "movdqu %%xmm7, 16(%[out])\n\t"
    "movdqu %%xmm8, 32(%[out])\n\t"   "movdqu %%xmm9, 48(%[out])\n\t"
    "movdqu %%xmm10, 64(%[out])\n\t"  "movdqu %%xmm11, 80(%[out])\n\t"
    "movdqu %%xmm12, 96(%[out])\n\t"  "movdqu %%xmm13, 112(%[out])\n\t"
    "movdqu %%xmm14, 128(%[out])\n\t" "movdqu %%xmm15, 144(%[out])\n\t"
    "movq %%rdi, 160(%[out])\n\t"     "movq %%rsi, 168(%[out])"
    : "+c"(dst), "+d"(src), "+r"(len)
    : [in] "r"(in), [out] "r"(out), [target] "r"(target)
    : "rax", "rbx", "rdi", "rsi", "r9", "r10", "r11", "cc", "memory",
      "xmm0", "xmm1", "xmm2", "xmm3", "xmm4", "xmm5", "xmm6", "xmm7", "xmm8",
      "xmm9", "xmm10", "xmm11", "xmm12", "xmm13", "xmm14", "xmm15");
}

static void windows_registers(void) {
  uint8_t bytes[300], text[400], back[300]; /* 300 bytes need no padding. */
  saved_regs before, after;
  for (size_t i = 0; i < sizeof bytes; i++) bytes[i] = (uint8_t)rnd();
  for (size_t i = 0; i < sizeof before; i++) ((uint8_t *)&before)[i] = (uint8_t)rnd();
  const codec *codecs[] = {&std_codec, &url_codec};
  for (int i = 0; i < 2; i++) {
    memset(back, 0, sizeof back);
    call_with_regs((void *)codecs[i]->enc, text, bytes, sizeof bytes, &before, &after);
    CHECK(!memcmp(&before, &after, sizeof before), "%s encode changed a saved register", codecs[i]->name);
    call_with_regs((void *)codecs[i]->dec, back, text, sizeof text, &before, &after);
    CHECK(!memcmp(&before, &after, sizeof before), "%s decode changed a saved register", codecs[i]->name);
    CHECK(!memcmp(bytes, back, sizeof bytes), "%s round trip with saved registers", codecs[i]->name);
  }
  printf("Windows saved registers preserved\n");
}
#endif

static void suites(void) { suite(&std_codec); suite(&url_codec); }

int main(void) {
  sizing();
  printf("implementation: %s\n", vb64_impl());
  suites();
#if defined(_WIN32) && defined(__x86_64__)
  windows_registers();
#endif
#if defined(__aarch64__)
  if (strstr(vb64_impl(), "-dit")) {
    /* DIT off at entry, then DIT already on at entry: both must restore it. */
    check_dit = 1;
    dit_off(); dit_want = dit_get(); suites();
    dit_on(); dit_want = dit_get(); suites();
    CHECK(dit_get() != 0, "DIT cleared");
    dit_off();
    check_dit = 0;
    printf("DIT restored with DIT off and on at entry\n");
  }
  codec plain = std_codec, plain_url = url_codec;
  plain.enc = vb64_encode_neon; plain.dec = vb64_decode_neon;
  plain_url.enc = vb64url_encode_neon; plain_url.dec = vb64url_decode_neon;
  suite(&plain); suite(&plain_url);
  printf("vb64_*_neon (no DIT) tested\n");
#endif
  if (failures) { printf("FAILED (%d)\n", failures); return 1; }
  printf("all tests passed\n");
  return 0;
}
