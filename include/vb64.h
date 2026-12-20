#ifndef VB64_H
#define VB64_H
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* dst and src must not overlap; restrict lets compilers flag calls that
   pass the same buffer twice (GCC -Wrestrict, part of -Wall). */
#if defined(__cplusplus) || defined(_MSC_VER)
#define VB64_RESTRICT __restrict
#else
#define VB64_RESTRICT restrict
#endif

/* SIZE_MAX is never a valid encoded length. Check before either operation,
   including when a narrower integer was supplied by the caller. */
#define VB64_MAX_INPUT ((SIZE_MAX / 4) * 3)
static inline size_t vb64_encoded_len(size_t n) {
  return n > VB64_MAX_INPUT ? SIZE_MAX : ((n + 2) / 3) * 4;
}
/* Preserve constant expressions for array bounds and evaluate variables once.
   Adding 0 keeps GCC from warning that a narrow n is always in range. */
#if defined(__GNUC__) || defined(__clang__)
#define VB64_ENCODED_LEN(n) \
  (__builtin_constant_p(n) ? ((size_t)(n) + (size_t)0 > VB64_MAX_INPUT ? SIZE_MAX : \
    (((size_t)(n) + 2) / 3) * 4) : vb64_encoded_len(n))
#else
#define VB64_ENCODED_LEN(n) vb64_encoded_len(n)
#endif
/* Destination capacity vb64_decode requires for n input chars. */
#define VB64_DECODE_CAPACITY(n) (((size_t)(n) / 4) * 3)

/* RFC 4648 base64 with padding. Writes VB64_ENCODED_LEN(n) bytes to dst and
   returns that length, or SIZE_MAX without accessing either buffer if the
   length overflows. Provide that much writable space or use the checked API.
   For both operations keep src stable and disjoint from dst throughout.
   The assembly's branches and data addresses are independent of src bytes. */
size_t vb64_encode(uint8_t *VB64_RESTRICT dst, const uint8_t *VB64_RESTRICT src,
                   size_t n);

/* Also returns SIZE_MAX without writing if capacity is too small. */
size_t vb64_encode_checked(uint8_t *VB64_RESTRICT dst, size_t capacity,
                           const uint8_t *VB64_RESTRICT src, size_t n);

/* Strict RFC 4648 decoding: rejects non-alphabet characters, bad padding and
   non-zero trailing bits, so each byte string has exactly one accepted
   encoding. Returns the decoded length, or -1 if src is not valid. Writes up
   to VB64_DECODE_CAPACITY(n) bytes to dst (contents beyond the returned
   length, or on error, are unspecified). Reserve the full capacity even for
   padded inputs. dst must not overlap src. */
ptrdiff_t vb64_decode(uint8_t *VB64_RESTRICT dst,
                      const uint8_t *VB64_RESTRICT src, size_t n);

/* Base64url without padding: RFC 4648 section 5, with - and _ in place of +
   and /, and no = characters. This is the form that JWTs use (RFC 7515).
   The rules above apply, but both capacities are now exact. */
static inline size_t vb64url_encoded_len(size_t n) {
  return n > VB64_MAX_INPUT ? SIZE_MAX : n / 3 * 4 + (n % 3 ? n % 3 + 1 : 0);
}
/* Decoded length of any valid input of n chars. */
static inline size_t vb64url_decoded_len(size_t n) {
  return n / 4 * 3 + (n % 4 ? n % 4 - 1 : 0);
}
size_t vb64url_encode(uint8_t *VB64_RESTRICT dst, const uint8_t *VB64_RESTRICT src,
                      size_t n);
size_t vb64url_encode_checked(uint8_t *VB64_RESTRICT dst, size_t capacity,
                              const uint8_t *VB64_RESTRICT src, size_t n);
ptrdiff_t vb64url_decode(uint8_t *VB64_RESTRICT dst,
                         const uint8_t *VB64_RESTRICT src, size_t n);

/* Name of the implementation that all of these dispatch to. The first call of
   any function here chooses it. On x86 that reads the environment, so call this
   first if another thread may change the environment later. */
const char *vb64_impl(void);

#ifdef __cplusplus
}
#endif
#endif
