/* Runtime dispatch (tested, not proven). */

#if defined(_WIN32) && !defined(__x86_64__) && !defined(__aarch64__)
#error "vb64 on Windows needs GCC or Clang and a 64-bit target"
#endif

#if defined(__ARMEB__) || defined(__AARCH64EB__) || \
    (defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__)
#error "vb64 requires little-endian byte order"
#endif

#if (defined(__x86_64__) || defined(__aarch64__)) && __SIZEOF_POINTER__ != 8
#error "vb64 needs 64-bit pointers on this architecture"
#endif

#if defined(__CYGWIN__) && defined(__clang__)
#error "vb64 on Cygwin needs GCC, because Clang ignores sysv_abi there"
#endif

#include "vb64.h"
#include <stdatomic.h>

static size_t encode_impl(uint8_t *dst, const uint8_t *src, size_t n);
static size_t url_encode_impl(uint8_t *dst, const uint8_t *src, size_t n);

size_t vb64_encode_checked(uint8_t *dst, size_t capacity, const uint8_t *src, size_t n) {
  size_t need = vb64_encoded_len(n);
  if (need == SIZE_MAX || need > capacity) return SIZE_MAX;
  return encode_impl(dst, src, n);
}

size_t vb64_encode(uint8_t *dst, const uint8_t *src, size_t n) {
  return vb64_encode_checked(dst, SIZE_MAX, src, n);
}

size_t vb64url_encode_checked(uint8_t *dst, size_t capacity, const uint8_t *src, size_t n) {
  size_t need = vb64url_encoded_len(n);
  if (need == SIZE_MAX || need > capacity) return SIZE_MAX;
  return url_encode_impl(dst, src, n);
}

size_t vb64url_encode(uint8_t *dst, const uint8_t *src, size_t n) {
  return vb64url_encode_checked(dst, SIZE_MAX, src, n);
}

#if !defined(__arm__)
/* Only the integer is published. Concurrent probes may race to initialize
   it, but every caller uses the winning value. */
static atomic_int cached = -1;
static int detect(void);
static int pick(void) {
  int value = atomic_load_explicit(&cached, memory_order_relaxed);
  if (value >= 0) return value;
  int candidate = detect();
  return atomic_compare_exchange_strong_explicit(&cached, &value, candidate,
           memory_order_relaxed, memory_order_relaxed) ? candidate : value;
}
#endif

#if defined(__aarch64__)
size_t vb64_encode_neon(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_neon(uint8_t *, const uint8_t *, size_t);
size_t vb64_encode_neon_dit(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_neon_dit(uint8_t *, const uint8_t *, size_t);
size_t vb64url_encode_neon(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64url_decode_neon(uint8_t *, const uint8_t *, size_t);
size_t vb64url_encode_neon_dit(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64url_decode_neon_dit(uint8_t *, const uint8_t *, size_t);

/* Use the DIT entry points when the OS reports FEAT_DIT. A probe failure
   selects plain NEON. */
#if defined(__APPLE__)
#include <sys/sysctl.h>
static int have_dit(void) {
  int v = 0;
  size_t len = sizeof v;
  return sysctlbyname("hw.optional.arm.FEAT_DIT", &v, &len, NULL, 0) == 0 && v;
}
#elif defined(__linux__)
#include <sys/auxv.h>
#ifndef HWCAP_DIT
#define HWCAP_DIT (1UL << 24)
#endif
static int have_dit(void) { return (getauxval(AT_HWCAP) & HWCAP_DIT) != 0; }
#else
static int have_dit(void) { return 0; }
#endif

static int detect(void) { return have_dit(); }

static size_t encode_impl(uint8_t *dst, const uint8_t *src, size_t n) {
  return pick() ? vb64_encode_neon_dit(dst, src, n) : vb64_encode_neon(dst, src, n);
}
ptrdiff_t vb64_decode(uint8_t *dst, const uint8_t *src, size_t n) {
  return pick() ? vb64_decode_neon_dit(dst, src, n) : vb64_decode_neon(dst, src, n);
}
static size_t url_encode_impl(uint8_t *dst, const uint8_t *src, size_t n) {
  return pick() ? vb64url_encode_neon_dit(dst, src, n) : vb64url_encode_neon(dst, src, n);
}
ptrdiff_t vb64url_decode(uint8_t *dst, const uint8_t *src, size_t n) {
  return pick() ? vb64url_decode_neon_dit(dst, src, n) : vb64url_decode_neon(dst, src, n);
}
const char *vb64_impl(void) { return pick() ? "aarch64-neon-dit" : "aarch64-neon"; }

#elif defined(__x86_64__)
#include <cpuid.h>
#include <stdlib.h>

/* The assembly takes System V arguments on every OS. Windows and Cygwin use
   other registers and preserve rdi, rsi and xmm6-xmm15 across calls. The
   attribute makes the compiler move and save them. It has no effect elsewhere. */
#define SYSV __attribute__((sysv_abi))
SYSV size_t vb64_encode_avx2(uint8_t *, const uint8_t *, size_t);
SYSV ptrdiff_t vb64_decode_avx2(uint8_t *, const uint8_t *, size_t);
SYSV size_t vb64_encode_ssse3(uint8_t *, const uint8_t *, size_t);
SYSV ptrdiff_t vb64_decode_ssse3(uint8_t *, const uint8_t *, size_t);
SYSV size_t vb64_encode_x64(uint8_t *, const uint8_t *, size_t);
SYSV ptrdiff_t vb64_decode_x64(uint8_t *, const uint8_t *, size_t);
SYSV size_t vb64url_encode_avx2(uint8_t *, const uint8_t *, size_t);
SYSV ptrdiff_t vb64url_decode_avx2(uint8_t *, const uint8_t *, size_t);
SYSV size_t vb64url_encode_ssse3(uint8_t *, const uint8_t *, size_t);
SYSV ptrdiff_t vb64url_decode_ssse3(uint8_t *, const uint8_t *, size_t);
SYSV size_t vb64url_encode_x64(uint8_t *, const uint8_t *, size_t);
SYSV ptrdiff_t vb64url_decode_x64(uint8_t *, const uint8_t *, size_t);

enum { IMPL_SCALAR, IMPL_SSSE3, IMPL_AVX2 };

/* AVX2 also needs the OS to save the ymm state (OSXSAVE and XCR0 bits 1-2). */
static int have_avx2(void) {
  unsigned a, b, c, d;
  if (!__get_cpuid(1, &a, &b, &c, &d) || !((c >> 27) & 1) ||
      !((c >> 28) & 1)) return 0;
  unsigned lo, hi;
  __asm__("xgetbv" : "=a"(lo), "=d"(hi) : "c"(0));
  if ((lo & 6) != 6) return 0;
  if (!__get_cpuid_count(7, 0, &a, &b, &c, &d)) return 0;
  return (b >> 5) & 1;
}

static int have_ssse3(void) {
  unsigned a, b, c, d;
  if (!__get_cpuid(1, &a, &b, &c, &d)) return 0;
  return (c >> 9) & 1;
}

/* VB64_FORCE_SCALAR / VB64_FORCE_SSSE3 cap the choice, for testing. */
static int detect(void) {
  if (getenv("VB64_FORCE_SCALAR") || !have_ssse3()) return IMPL_SCALAR;
  if (getenv("VB64_FORCE_SSSE3") || !have_avx2()) return IMPL_SSSE3;
  return IMPL_AVX2;
}

static size_t encode_impl(uint8_t *dst, const uint8_t *src, size_t n) {
  switch (pick()) {
  case IMPL_AVX2: return vb64_encode_avx2(dst, src, n);
  case IMPL_SSSE3: return vb64_encode_ssse3(dst, src, n);
  default: return vb64_encode_x64(dst, src, n);
  }
}
ptrdiff_t vb64_decode(uint8_t *dst, const uint8_t *src, size_t n) {
  switch (pick()) {
  case IMPL_AVX2: return vb64_decode_avx2(dst, src, n);
  case IMPL_SSSE3: return vb64_decode_ssse3(dst, src, n);
  default: return vb64_decode_x64(dst, src, n);
  }
}
static size_t url_encode_impl(uint8_t *dst, const uint8_t *src, size_t n) {
  switch (pick()) {
  case IMPL_AVX2: return vb64url_encode_avx2(dst, src, n);
  case IMPL_SSSE3: return vb64url_encode_ssse3(dst, src, n);
  default: return vb64url_encode_x64(dst, src, n);
  }
}
ptrdiff_t vb64url_decode(uint8_t *dst, const uint8_t *src, size_t n) {
  switch (pick()) {
  case IMPL_AVX2: return vb64url_decode_avx2(dst, src, n);
  case IMPL_SSSE3: return vb64url_decode_ssse3(dst, src, n);
  default: return vb64url_decode_x64(dst, src, n);
  }
}
const char *vb64_impl(void) {
  static const char *names[] = {"x86_64-scalar", "x86_64-ssse3", "x86_64-avx2"};
  return names[pick()];
}
#elif defined(__arm__)
/* ARMv7-A: NEON is assumed present (build with -mfpu=neon). */
size_t vb64_encode_armv7_neon(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_armv7_neon(uint8_t *, const uint8_t *, size_t);
size_t vb64url_encode_armv7_neon(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64url_decode_armv7_neon(uint8_t *, const uint8_t *, size_t);

static size_t encode_impl(uint8_t *dst, const uint8_t *src, size_t n) { return vb64_encode_armv7_neon(dst, src, n); }
ptrdiff_t vb64_decode(uint8_t *dst, const uint8_t *src, size_t n) { return vb64_decode_armv7_neon(dst, src, n); }
static size_t url_encode_impl(uint8_t *dst, const uint8_t *src, size_t n) { return vb64url_encode_armv7_neon(dst, src, n); }
ptrdiff_t vb64url_decode(uint8_t *dst, const uint8_t *src, size_t n) { return vb64url_decode_armv7_neon(dst, src, n); }
const char *vb64_impl(void) { return "armv7-neon"; }

#elif defined(__i386__)
#include <cpuid.h>
#include <stdlib.h>
size_t vb64_encode_i686_ssse3(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_i686_ssse3(uint8_t *, const uint8_t *, size_t);
size_t vb64_encode_i686(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_i686(uint8_t *, const uint8_t *, size_t);
size_t vb64url_encode_i686_ssse3(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64url_decode_i686_ssse3(uint8_t *, const uint8_t *, size_t);
size_t vb64url_encode_i686(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64url_decode_i686(uint8_t *, const uint8_t *, size_t);

static int have_ssse3(void) {
  unsigned a, b, c, d;
  if (!__get_cpuid(1, &a, &b, &c, &d)) return 0;
  return (c >> 9) & 1;
}

static int detect(void) { return have_ssse3() && !getenv("VB64_FORCE_SCALAR"); }

static size_t encode_impl(uint8_t *dst, const uint8_t *src, size_t n) {
  return pick() ? vb64_encode_i686_ssse3(dst, src, n) : vb64_encode_i686(dst, src, n);
}
ptrdiff_t vb64_decode(uint8_t *dst, const uint8_t *src, size_t n) {
  return pick() ? vb64_decode_i686_ssse3(dst, src, n) : vb64_decode_i686(dst, src, n);
}
static size_t url_encode_impl(uint8_t *dst, const uint8_t *src, size_t n) {
  return pick() ? vb64url_encode_i686_ssse3(dst, src, n) : vb64url_encode_i686(dst, src, n);
}
ptrdiff_t vb64url_decode(uint8_t *dst, const uint8_t *src, size_t n) {
  return pick() ? vb64url_decode_i686_ssse3(dst, src, n) : vb64url_decode_i686(dst, src, n);
}
const char *vb64_impl(void) { return pick() ? "i686-ssse3" : "i686-scalar"; }
#else
#error "unsupported architecture"
#endif
