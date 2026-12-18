/* Run in a fresh process so the threads race to make the first dispatch. */
#include <pthread.h>
#include <stdatomic.h>
#include <stdio.h>
#include <string.h>
#include "vb64.h"

enum { THREADS = 8 };
static atomic_int ready, go;
static const char *names[THREADS];

static void *worker(void *arg) {
  const char **name = arg;
  uint8_t out[4], back[3];
  atomic_fetch_add(&ready, 1);
  while (!atomic_load(&go)) {}
  if (vb64_encode(out, (const uint8_t *)"foo", 3) == 4 &&
      !memcmp(out, "Zm9v", 4) && vb64_decode(back, out, 4) == 3 &&
      !memcmp(back, "foo", 3))
    *name = vb64_impl();
  return NULL;
}

int main(void) {
  pthread_t threads[THREADS];
  for (int i = 0; i < THREADS; i++)
    if (pthread_create(&threads[i], NULL, worker, &names[i])) return 1;
  while (atomic_load(&ready) != THREADS) {}
  atomic_store(&go, 1);
  for (int i = 0; i < THREADS; i++)
    if (pthread_join(threads[i], NULL) || !names[i] || strcmp(names[i], vb64_impl()))
      return 1;
  printf("concurrent first use passed (%s)\n", vb64_impl());
  return 0;
}
