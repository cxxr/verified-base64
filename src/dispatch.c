/* Runtime dispatch (tested, not proven). */
#include "vb64.h"

#if defined(__aarch64__)
size_t vb64_encode_neon(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_neon(uint8_t *, const uint8_t *, size_t);

size_t vb64_encode(uint8_t *dst, const uint8_t *src, size_t n) { return vb64_encode_neon(dst, src, n); }
ptrdiff_t vb64_decode(uint8_t *dst, const uint8_t *src, size_t n) { return vb64_decode_neon(dst, src, n); }
const char *vb64_impl(void) { return "aarch64-neon"; }

#elif defined(__x86_64__)
#include <cpuid.h>
#include <stdlib.h>
size_t vb64_encode_ssse3(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_ssse3(uint8_t *, const uint8_t *, size_t);
size_t vb64_encode_x64(uint8_t *, const uint8_t *, size_t);
ptrdiff_t vb64_decode_x64(uint8_t *, const uint8_t *, size_t);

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
  return pick() ? vb64_encode_ssse3(dst, src, n) : vb64_encode_x64(dst, src, n);
}
ptrdiff_t vb64_decode(uint8_t *dst, const uint8_t *src, size_t n) {
  return pick() ? vb64_decode_ssse3(dst, src, n) : vb64_decode_x64(dst, src, n);
}
const char *vb64_impl(void) { return pick() ? "x86_64-ssse3" : "x86_64-scalar"; }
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
