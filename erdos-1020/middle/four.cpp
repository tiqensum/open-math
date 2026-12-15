#include <algorithm>
#include <array>
#include <bitset>
#include <iostream>
#include <utility>
#include <cstdlib>
using namespace std;
using Mask=bitset<256>;
using Point=array<int,3>;
int chooseN[40][40];
int C(int n,int k){return (k<0||k>n)?0:chooseN[n][k];}
bool le(Point a,Point b){return a[0]<=b[0]&&a[1]<=b[1]&&a[2]<=b[2];}
Point sub(Point a,Point b){return {a[0]-b[0],a[1]-b[1],a[2]-b[2]};}
struct Search {
 int n,r,goal;
 int ext[256][10]={};
 int limit[10]={};
 int gap=0;
 int outside(int i,int t){
  int left=0,sum=0;
  for(int u=0;u<=3;u++){
   int right=u==3?n:cap[u], next=u==3?r:P[i][u];
   if(right>=4*t-1){
    int l=4*t-1-left,k=next-sum;
    int result=0;
    for(int x=0;x<=k && x+sum<t;x++)result+=C(l,x)*C(right-left-l,k-x);
    return w[i]/C(right-left,k)*result;
   }
   sum=next;left=right;
  }
  abort();
 }
 Point cap,P[256];
 Mask down[256], up[256],all;
 int w[256],N=0;
 long long nodes=0;
 int weight(Mask a){
  int s=0;
  for(int i=a._Find_first();i<256;i=a._Find_next(i))s+=w[i];
  return s;
 }
 void prove(Mask a,Mask fixed,int score){
  ++nodes;
  if(score<=goal-gap)return;
  if(gap){
   for(int j=1;j<=r;j++){
    int left=limit[j]-gap;
    for(int i=a._Find_first();i<256 && left>0;i=a._Find_next(i))left-=ext[i][j];
    if(left>0)return;
   }
  }
  int m=0;
  pair<int,int> v[256];
  for(int i=a._Find_first();i<256;i=a._Find_next(i)){
   auto d=down[i]&a;
   if(d.count()==1)v[m++]={fixed[i]?1000000000:weight(up[i]&a),i};
  }
  // Search among minimal profiles for four demands fitting the capacities.
  sort(v,v+m);
  for(int z=0;z<m;z++)for(int y=0;y<=z;y++){
   auto rem=sub(sub(cap,P[v[z].second]),P[v[y].second]);
   if(rem[0]<0||rem[1]<0||rem[2]<0)continue;
   for(int x=0;x<=y;x++){
    auto last=sub(rem,P[v[x].second]);
    for(int t=0;t<=x;t++)if(le(P[v[t].second],last)){
     int row[]={v[z].second,v[y].second,v[x].second,v[t].second};
     Point slack=sub(last,P[row[3]]);
     for(int &i:row){
      if(fixed[i])continue;
      int target=i,best=0;
      auto avail=a&up[i];
      for(int j=avail._Find_first();j<256;j=avail._Find_next(j)){
       if(!le(sub(P[j],P[i]),slack))continue;
       int cost=fixed[j]?1000000000:weight(a&down[j]);
       if(cost>best){best=cost;target=j;}
      }
      slack=sub(slack,sub(P[target],P[i]));i=target;
     }
     // Enlarging demands while staying within capacity preserves the conflict.
     Point check=cap;
     for(int i:row) check=sub(check,P[i]);
     if(!le({0,0,0},check))exit(6);
     // Branch on the first member of the conflict that is excluded.
     for(int i:row){
      if(!fixed[i]){
       prove(a & ~down[i],fixed,score-weight(a & down[i]));
       fixed|=up[i];
      }
     }
     return;
    }
   }
  }
  cerr<<"Violation "<<score<<" "<<cap[0]<<" "<<cap[1]<<" "<<cap[2]<<endl;
  exit(2);
 }
 void run(int rank, Point p,int g){
  gap=g;
  r=rank;n=4*r+1;goal=C(n,r)-C(n-3,r);cap=p;
  auto [a,b,c]=cap;
  int total=0;
  for(int i=0;i<=r;i++)for(int j=i;j<=r;j++)for(int k=j;k<=r;k++){
   int wt=C(a,i)*C(b-a,j-i)*C(c-b,k-j)*C(n-c,r-k);
   if(!wt)continue;
   total+=wt;
   if(4*i<=a&&4*j<=b&&4*k<=c)continue;
   if(N>=256)exit(5);
   P[N]={i,j,k};w[N]=wt;all.set(N++);
  }
  if(total!=C(n,r))exit(4);
  for(int i=0;i<N;i++)for(int j=0;j<N;j++)if(le(P[i],P[j])){
   up[i].set(j);down[j].set(i);
  }
  if(gap){

   int cuts8[]={0,841356,963690,1043935,1096651,1141412,1186713,1246408,1504133};
   int cuts9[]={0,7420240,8574837,9260102,9695794,10050489,10387770,10753328,11259985,13516835};
   for(int j=1;j<=r;j++){
    limit[j]=r==8?cuts8[j]:cuts9[j];
    for(int i=0;i<N;i++)ext[i][j]=outside(i,j);
   }
  }
  prove(all,{},weight(all));
 }
};
int main(){
 for(int n=0;n<40;n++){chooseN[n][0]=1;for(int k=1;k<=min(n,9);k++)chooseN[n][k]=chooseN[n-1][k-1]+chooseN[n-1][k];}
 for(int filtered=0;filtered<=1;filtered++){
 for(int r=filtered?8:1;r<=9;r++){
 int n=4*r+1;long long nodes=0; int cuts=0;
 for(int a=1;a<n;a++){

  for(int b=a+1;b<n;b++)for(int c=b+1;c<n;c++){
    Search s;s.run(r,{a,b,c},filtered?(r==8?600000:5000000):0);nodes+=s.nodes;++cuts;
  }
 }
 if(cuts!=C(n-1,3))return 3;
 cout<<(filtered?"filtered ":"ordinary ")<<"rank "<<r<<" cuts "<<cuts<<" search nodes "<<nodes<<endl;
 }
}
}
