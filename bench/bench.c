/* Throughput of vb64 against the naive table-driven reference. */
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
#include "vb64.h"
#include "ref.h"

static double now(void) {
  struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts);
  return ts.tv_sec + ts.tv_nsec * 1e-9;
}

typedef size_t (*encf)(uint8_t *, const uint8_t *, size_t);
typedef ptrdiff_t (*decf)(uint8_t *, const uint8_t *, size_t);

static volatile size_t sink;

static double bench_enc(encf f, uint8_t *dst, const uint8_t *src, size_t n) {
  size_t reps = (size_t)(2e8 / (n + 64)) + 1;
  double best = 1e9;
  for (int t = 0; t < 5; t++) {
    double t0 = now();
    for (size_t r = 0; r < reps; r++) sink += f(dst, src, n);
    double dt = (now() - t0) / reps;
    if (dt < best) best = dt;
  }
  return n / best / 1e9;
}
static double bench_dec(decf f, uint8_t *dst, const uint8_t *src, size_t n) {
  size_t reps = (size_t)(2e8 / (n + 64)) + 1;
  double best = 1e9;
  for (int t = 0; t < 5; t++) {
    double t0 = now();
    for (size_t r = 0; r < reps; r++) sink += (size_t)f(dst, src, n);
    double dt = (now() - t0) / reps;
    if (dt < best) best = dt;
  }
  return n / best / 1e9;
}

int main(void) {
  static const size_t sizes[] = {16, 64, 256, 1024, 4096, 65536, 1 << 20};
  size_t maxn = 1 << 20;
  uint8_t *src = malloc(maxn), *enc = malloc(VB64_ENCODED_LEN(maxn)), *dec = malloc(maxn);
  for (size_t i = 0; i < maxn; i++) src[i] = (uint8_t)(i * 2654435761u >> 13);
  printf("implementation: %s\n", vb64_impl());
  printf("%9s  %12s %12s  %12s %12s   (GB/s of input)\n", "bytes", "enc vb64", "enc ref", "dec vb64", "dec ref");
  for (size_t k = 0; k < sizeof sizes / sizeof *sizes; k++) {
    size_t n = sizes[k];
    size_t el = vb64_encode(enc, src, n);
    double e1 = bench_enc(vb64_encode, enc, src, n), e2 = bench_enc(ref_encode, enc, src, n);
    double d1 = bench_dec(vb64_decode, dec, enc, el), d2 = bench_dec(ref_decode, dec, enc, el);
    printf("%9zu  %12.2f %12.2f  %12.2f %12.2f\n", n, e1, e2, d1, d2);
  }
  return 0;
}
