// g++ -O3 -std=c++17 frontier.cpp -o frontier && ./frontier
// All seeds at index 2*t+1. Coalesce equal nonzero representatives.
// An exhausted search budget is an unresolved result.
#include <iostream>
#include <vector>
#include <algorithm>
#include <numeric>
#include <cstdint>
int main(){
  using I = int64_t;
  for (I start : {2000LL,10000LL,100000LL,1000000LL}) {
    std::vector<I> w(start);
    std::iota(w.begin(), w.end(),1);
    I t=start, next=t+1;
    while (t<1000000000LL && !w.empty()){
      for(auto &x : w) {
        I y = 4*x;
        if(y >= 2*t+3) y -= 2*t+3;
        if(y >= t+2) y -= t+2;
        x = y;
      }
      t++;
      if(t==next || w.size()<=10){
        std::sort(w.begin(), w.end());
        w.erase(std::unique(w.begin(),w.end()),w.end());
        if (!w.empty() && w[0]==0) w.erase(w.begin());
        next=t+std::min<I>(100,1+(t-start)/4);
      }
    }
    std::cout << "start="<<start<<" layer="<<t<<" survivors="<<w.size()<<std::endl;
  }
}
