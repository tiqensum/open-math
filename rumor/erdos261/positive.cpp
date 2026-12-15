// Exact raw recurrence, independent of the double-step implementation.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#include <numeric>
#include <cstdint>
using I = std::int64_t;
int main(){
  std::vector<I> seeds(10000002);
  std::iota(seeds.begin(),seeds.end(),1);
  I n=10000001;
  while(seeds.size()>1 && n<1500000000){
    ++n;
    for(I &s:seeds){s+=s; if(s>n)s-=n;}
    if(n%64==0 || seeds.size()<10){
      std::sort(seeds.begin(),seeds.end());
      seeds.erase(std::unique(seeds.begin(),seeds.end()),seeds.end());
      if(!seeds.empty() && seeds[0]==0)seeds.erase(seeds.begin());
    }
  }
  std::cout<<"absolute index "<<n<<" remaining "<<seeds.size()<<std::endl;
  for(auto x:seeds)std::cout<<x<<" ";
}
