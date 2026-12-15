// Exact raw recurrence, independent of the double-step implementation.
#include <algorithm>
#include <cassert>
#include <iostream>
#include <vector>
#include <numeric>
#include <cstdint>
using I = std::int64_t;
int main(){
  I count=0,empty=0,even=0;
  for(I t=28;t<=2000;t++){
    std::vector<bool> seen(2*t+132);
    auto run=[&](I n,I s){
      while(n<2*t+130) s=2*s%(++n);
      return s;
    };
    for(I s=0;s<t;s++) seen[run(2*t-1,s)]=true;
    I old=count;
    for(I r=1;r<=t;r++){
      if(t%4<=1 && r==t-2)continue;
      I y=run(2*t+1,r);
      if(!seen[y]){
        assert((t%4==0 && r%4==1)||(t%4==2 && r%4==2)||(t%4==3 && r%4>=2));
        count++;
        even+=t%2==0;
        seen[y]=true;
      }
    }
    if(t%4<=1)assert(seen[run(2*t+1,t-2)]);
    empty+=old==count;
  }
  std::cout<<"remaining "<<count<<" even "<<even<<" odd "<<count-even<<" empty "<<empty<<std::endl;
  std::vector<I> seeds(1000000);
  std::iota(seeds.begin(),seeds.end(),1);
  I n=2000001;
  while(!seeds.empty() && n<1450000000){
    ++n;
    for(I &s:seeds){s+=s; if(s>=n)s-=n;}
    if(n%64==0 || seeds.size()<10){
      std::sort(seeds.begin(),seeds.end());
      seeds.erase(std::unique(seeds.begin(),seeds.end()),seeds.end());
      if(!seeds.empty() && seeds[0]==0)seeds.erase(seeds.begin());
    }
  }
  std::cout<<"absolute index "<<n<<" remaining "<<seeds.size()<<std::endl;
  return !seeds.empty();
}
