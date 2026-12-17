/* Runtime dispatch (tested, not proven). */
#include "vb64.h"

#if defined(__aarch64__)
size_t vb64_encode_neon(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_neon(uint8_t *, const uint8_t *, size_t);
size_t vb64_encode_neon_dit(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_neon_dit(uint8_t *, const uint8_t *, size_t);

/* FEAT_DIT: the _dit entry points turn on data-independent timing for the
   duration of the call. There is deliberately no override: wherever the CPU
   has DIT, it is used. */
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

static int dit = -1;
static int use_dit(void) {
  if (dit < 0) dit = have_dit();
  return dit;
}

size_t vb64_encode(uint8_t *dst, const uint8_t *src, size_t n) {
  return use_dit() ? vb64_encode_neon_dit(dst, src, n) : vb64_encode_neon(dst, src, n);
}
ptrdiff_t vb64_decode(uint8_t *dst, const uint8_t *src, size_t n) {
  return use_dit() ? vb64_decode_neon_dit(dst, src, n) : vb64_decode_neon(dst, src, n);
}
const char *vb64_impl(void) { return use_dit() ? "aarch64-neon-dit" : "aarch64-neon"; }

#elif defined(__x86_64__)
#include <cpuid.h>
#include <stdlib.h>
size_t vb64_encode_avx2(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_avx2(uint8_t *, const uint8_t *, size_t);
size_t vb64_encode_ssse3(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_ssse3(uint8_t *, const uint8_t *, size_t);
size_t vb64_encode_x64(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_x64(uint8_t *, const uint8_t *, size_t);

enum { IMPL_SCALAR, IMPL_SSSE3, IMPL_AVX2 };

/* AVX2 also needs the OS to save the ymm state (OSXSAVE and XCR0 bits 1-2). */
static int have_avx2(void) {
  unsigned a, b, c, d;
  if (!__get_cpuid(1, &a, &b, &c, &d) || !((c >> 27) & 1)) return 0;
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
static int impl = -1;
static int pick(void) {
  if (impl < 0) {
    int best = have_avx2() ? IMPL_AVX2 : have_ssse3() ? IMPL_SSSE3 : IMPL_SCALAR;
    if (getenv("VB64_FORCE_SCALAR")) best = IMPL_SCALAR;
    else if (getenv("VB64_FORCE_SSSE3") && best > IMPL_SSSE3) best = IMPL_SSSE3;
    impl = best;
  }
  return impl;
}

size_t vb64_encode(uint8_t *dst, const uint8_t *src, size_t n) {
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
const char *vb64_impl(void) {
  static const char *names[] = {"x86_64-scalar", "x86_64-ssse3", "x86_64-avx2"};
  return names[pick()];
}
#elif defined(__arm__)
/* ARMv7-A: NEON is assumed present (build with -mfpu=neon). */
size_t vb64_encode_armv7_neon(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_armv7_neon(uint8_t *, const uint8_t *, size_t);

size_t vb64_encode(uint8_t *dst, const uint8_t *src, size_t n) { return vb64_encode_armv7_neon(dst, src, n); }
ptrdiff_t vb64_decode(uint8_t *dst, const uint8_t *src, size_t n) { return vb64_decode_armv7_neon(dst, src, n); }
const char *vb64_impl(void) { return "armv7-neon"; }

#elif defined(__i386__)
#include <cpuid.h>
#include <stdlib.h>
size_t vb64_encode_i686_ssse3(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_i686_ssse3(uint8_t *, const uint8_t *, size_t);
size_t vb64_encode_i686(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_i686(uint8_t *, const uint8_t *, size_t);

static int have_ssse3(void) {
  unsigned a, b, c, d;
  if (!__get_cpuid(1, &a, &b, &c, &d)) return 0;
  return (c >> 9) & 1;
}

static int use_ssse3 = -1;
static int pick(void) {
  if (use_ssse3 < 0) use_ssse3 = have_ssse3() && !getenv("VB64_FORCE_SCALAR");
  return use_ssse3;
}

size_t vb64_encode(uint8_t *dst, const uint8_t *src, size_t n) {
  return pick() ? vb64_encode_i686_ssse3(dst, src, n) : vb64_encode_i686(dst, src, n);
}
ptrdiff_t vb64_decode(uint8_t *dst, const uint8_t *src, size_t n) {
  return pick() ? vb64_decode_i686_ssse3(dst, src, n) : vb64_decode_i686(dst, src, n);
}
const char *vb64_impl(void) { return pick() ? "i686-ssse3" : "i686-scalar"; }
#else
#error "unsupported architecture"
#endif
