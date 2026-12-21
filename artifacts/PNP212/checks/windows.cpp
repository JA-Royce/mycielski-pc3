// Solve the centered GM(13,6) equations over F_3 after fixing all seven-column windows.
// Vertex = column*6 + level (base is level 0). The common apex is at colour 0.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
#include <unordered_map>
#include <map>
#include <stdexcept>
#include <string>
using namespace std;
using L=uint64_t;
using Sparse=map<L,int>;
using Row=vector<L>;
unordered_map<L,int> table;
unordered_map<L,Row> basis;
unordered_map<L,int> sol;
L eqs=0,moves=0,terms=0;
int startAt[8192],stage=0;
bool replay=false;
void require(bool b){if(!b)throw runtime_error("verification failed");}
void add(Sparse &a,L j,int v){
  int c=(a[j]+v+6)%3;if(!c)a.erase(j);else a[j]=c;
}
L pack(int*v,int n){
  sort(v,v+n);L ans=0;for(int i=n-1;i>=0;i--)ans=128*ans+(v[i]+1);return ans;
}
L key(const int* v,int n,int &value){
  int b[7],m=0;
  for(int j=0;j<n;j++)m|=1<<(v[j]/6);
  int i=startAt[m];
  if(i>=0){
    for(int j=0;j<n;j++)b[j]=((v[j]/6-i+13)%13%2)*6+v[j]%6;
    value=table.at(pack(b,n));return 0;
  }
  // Lexicographically minimize among dihedral images having an occupied first column.
  L ans=~L(0);
  for(int j=0;j<n;j++)for(int s:{-1,1}){
    for(int z=0;z<n;z++)b[z]=((v[z]/6-v[j]/6)*s+13)%13*6+v[z]%6;
    ans=min(ans,pack(b,n));
  }
  value=1;return ans;
}
void input(Sparse &a,int*v,int n,int sign){
  int w[7],p=0;
  for(int j=0;j<n;j++){
    w[p++]=v[j];
    int maxexp=(v[j]%6==5?1:2),c=0;
    for(int z=0;z<p;z++)c+=w[z]==v[j];
    if(c>maxexp){
      int z=0;while(w[z]!=v[j])z++;
      --p;w[z]=w[--p];
    }
  }
  int val;L k=key(w,p,val);
  if(replay&&k){
    auto it=sol.find(k);if(it==sol.end())return;
    val=it->second;k=0;
  }
  if(val)add(a,k,sign*val);
}
void reduce(Sparse &a){
  ++eqs;
  if(replay)require(a.empty());
  while(!a.empty()){
    L k=a.rbegin()->first;int c=a.rbegin()->second;
    if(k==0){cerr<<"Contradiction "<<eqs<<" at degree "<<stage<<endl;throw runtime_error("inconsistent");}
    auto it=basis.find(k);
    a.erase(k);
    if(it==basis.end()){
      Row b;b.reserve(a.size());
      for(auto t:a)b.push_back(2*t.first+(t.second!=c));
      terms+=b.size();basis.emplace(k,std::move(b));return;
    }
    ++moves;
    for(L u:it->second)add(a,u/2,(u&1)?c:-c);
  }
}
void visit(int *v,int p,int h){
  if(p+2<stage){
    for(int i=p?v[p-1]:0;i<78;i++){
      if(p&&i%6==5&&i==v[p-1])continue;
      if(p>=2&&v[p-2]==i)continue;
      v[p]=i;visit(v,p+1,h);
    }
    return;
  }
  int x=h,y=6+max(h-1,0);
  Sparse a;
  input(a,v,p,-1);
  v[p]=x;v[p+1]=x;input(a,v,p+2,1);
  v[p+1]=y;input(a,v,p+2,1);
  v[p]=y;input(a,v,p+2,1);
  reduce(a);
}
void loop(int d){
  int v[7];eqs=0;
  for(stage=2;stage<=d;stage++){
    for(int h=0;h<6;h++)visit(v,0,h);
    cout<<(replay?"replay ":"solve ")<<stage<<" cumulative rows "<<eqs<<" pivots "<<basis.size()<<" terms "<<terms<<" moves "<<moves<<endl;
  }
}
int main(int argc,char**argv){
  require(argc==4);
  int d=stoi(argv[1]);require(d>=2&&d<=7);
  for(int m=0;m<8192;m++){
    startAt[m]=-1;
    for(int i=0;i<13;i++){
      int u=0;for(int j=0;j<7;j++)u|=1<<((i+j)%13);
      if(!(m&~u)){startAt[m]=i;break;}
    }
  }
  ifstream in(argv[2]);L k;int c;while(in>>k>>c)table[k]=c;require(table.at(0)==1);
  loop(d);
  vector<L> keys;for(auto &e:basis)keys.push_back(e.first);
  sort(keys.begin(),keys.end());
  ofstream out(argv[3]);
  for(L i:keys){
    int v=0;for(L u:basis.at(i)){
      L j=u/2;auto r=sol.find(j);v+=(u&1?1:-1)*(j==0?1:r==sol.end()?0:r->second);
    }
    v=(v%3+3)%3;
    if(v){sol[i]=v;out<<i<<" "<<v<<"\n";}
  }
  out.close();require(out.good());
  cout<<"nonzero outside windows "<<sol.size()<<endl;
  basis.clear();keys.clear();replay=true;loop(d);
}
