#include <stdint.h>
#include <stdio.h>
int main(void) {
  uint64_t r = 1;
  for (uint64_t i = 1; i <= 10000000000ULL; ++i) {
    r *= 2;
    if (r > i) r -= i;
    if (r == 1) printf("%llu\n", (unsigned long long)i);
  }
  printf("final residual %llu\n", (unsigned long long)r);
}
