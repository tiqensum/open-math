#include <iostream>
#include <cstdint>
#include <vector>
#include <numeric>
using I = uint64_t;
int main(){
  I n=100000001;
  // x and x+(n+1)/2 have the same positive successor.
  std::vector<I> v((n+1)/2);
  std::iota(v.begin(),v.end(),1);
  std::vector<I> used;
  while(v.size()>1 && n<2148845166){
    ++n;
    for(auto& x:v){ x+=x;if(x>n)x-=n; }
    if(v.size()<12 || n%32==0){
      if(v.size()<12){
        unsigned s=0;
        for(I x:v){
          unsigned i=0; while(i<s && v[i]!=x)++i;
          if(i==s)v[s++]=x;
        }
        v.resize(s);
      }else{
        used.resize(1+n/64);
        unsigned s=0;
        for(I x:v){
          I b=I(1)<<(x%64);
          if(!(used[x/64]&b)){used[x/64]|=b; v[s++]=x;}
        }
        v.resize(s);
        for(I x:v)used[x/64]=0;
      }
    }
  }
  std::cout<<n<<" "<<v.size()<<" "<<v[0]<<"\n";
}
