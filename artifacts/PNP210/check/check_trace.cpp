// Standalone checker of a compressed polynomial calculus derivation in apex-centred variables.
// Input lines: sign, axiom index (0 = none), count, then (signed earlier row, monomial) pairs.
// Each 6-bit digit of a monomial is one variable number. The verifier uses sorted arrays.
#include <array>
#include <cstdint>
#include <cstdio>
#include <string>
#include <vector>
#include <algorithm>
#include <stdexcept>
#include <map>
#include <fstream>
#include <iostream>
using namespace std;
using M=array<unsigned char,6>;
using Poly=map<M,int>;
void must(bool ok){if(!ok)throw runtime_error("bad certificate");}
int n,peak;
long long blocks,products;
M mon(initializer_list<int> v){
  M r{};int i=0;for(auto a:v){must(1<=a&&a<=n&&i<6);r[i++]=a;}
  sort(r.begin(),r.end());return r;
}
void add(Poly&p,M m,int c){
  int a=(p[m]+c+3)%3;
  if(a)p[m]=a;else p.erase(m);
}
M extend(M m,const vector<int>& vars){
  int i=0;
  for(int x:vars){must(i<6&&!m[i]);m[i++]=x;}
  sort(m.begin(),m.end());return m;
}
int main(int argc,char**argv){
  must(argc==3);
  int k=stoi(argv[1]);must(k>=3&&k%2&&k<=11);n=5*k;
  ifstream in(argv[2]);must(in.good());
  M unit{};
  vector<Poly> ax(1);
  for(int i=1;i<=n;i++) ax.push_back({{mon({i,i,i}),1},{mon({i}),2}});
  for(int i=1;i<=k;i++) ax.push_back({{mon({i,i}),1},{unit,2}});
  auto edge=[&](int x,int y){
    must(abs((x-1)/k-(y-1)/k)==1||(x>4*k&&y>4*k));
    must(abs((x-1)%k-(y-1)%k)==1||abs((x-1)%k-(y-1)%k)==k-1);
    ax.push_back({{mon({x,x}),1},{mon({x,y}),1},{mon({y,y}),1},{unit,2}});
  };
  for(int i=1;i<=k;i++){
    int j=i==k?1:i+1;
    edge(4*k+i,4*k+j);
    for(int y=0;y<4;y++){edge(y*k+i,(y+1)*k+j);edge(y*k+j,(y+1)*k+i);}
  }
  int sign,a,len;
  vector<Poly> rows(1);
  while(in>>sign){
    must(bool(in>>a>>len));must((sign==1||sign==-1)&&a>=0&&a<(int)ax.size()&&len>=0);
    Poly r=ax[a];
    for(int h=0;h<len;h++){
      int t;uint64_t word;
      must(bool(in>>t>>word));must(t!=0&&t>-(int)rows.size()&&t<(int)rows.size());
      const auto &q=rows[abs(t)];
      vector<int> v;
      while(word){int x=word%64;must(x>0&&x<=n);v.push_back(x);word/=64;}
      blocks++;products+=v.size();
      for(auto &[m,c]:q){
        int degree=v.size()+count_if(m.begin(),m.end(),[](auto z){return z!=0;});
        peak=max(peak,degree);must(degree<=6);
        add(r,extend(m,v),t<0?-c:c);
      }
    }
    if(sign<0)for(auto &it:r)it.second=3-it.second;
    rows.push_back(std::move(r));
  }
  must(in.eof() && rows.back()==Poly{{unit,1}});
  cout<<"GM("<<k<<",5) valid refutation. Rows "<<rows.size()-1<<", blocks "<<blocks
      <<", variable factors "<<products<<", strict degree "<<peak<<", final 1.\n";
}
