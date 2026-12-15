#include <stdint.h>
#include <stdio.h>
int main(void) {
  int64_t r=151233998;
  int hits=0;
  for(int64_t m=302467995;m<=10000000000LL;m++){
    int bit=2*r>m;
    r=2*r-bit*m;
    if(r==1 || r==m || (bit && r==2)){
      printf("%lld %lld\n",(long long)m,(long long)r);
      if(r==1)hits++;
      if(hits>=2 && r==m)return 0;
    }
  }
  return 1;
}
