// Exhaustive check of a degree-six truncated Groebner certificate over F_3.
// No search queue, pruning heuristic or precomputed reduction trace is used.
// Compile: c++ -O3 -std=c++17 filter.cpp -o filter
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <iterator>
#include <stdexcept>
#include <unordered_map>
#include <vector>
#include <string>
using namespace std;
using U=uint32_t;
using UL=uint64_t;
using Word=vector<unsigned char>; // variables sorted ascending, with repetition
using Sparse=vector<U>;          // twice column rank + sign bit
constexpr int n=78, limit=6;
constexpr U N=406481544;
void check(bool ok){if(!ok)throw runtime_error("invalid degree-six certificate");}
unsigned long long chooseN[90][7];
U offset[8];
void prepare(){
  for(int i=0;i<=88;i++){
    chooseN[i][0]=1;
    for(int j=1;j<=6&&j<=i;j++)chooseN[i][j]=chooseN[i-1][j-1]+chooseN[i-1][j];
  }
  for(int i=1;i<=7;i++)offset[i]=chooseN[n+i-1][i-1];
  check(offset[7]==N);
}
U col(const Word& w){
  check(w.size()<=6);
  U z=offset[w.size()];
  for(size_t j=0;j<w.size();j++)z+=chooseN[w[j]+j-1][j+1];
  check(z<N);return z;
}
Word decode(U id){
  int d=6;while(id<offset[d])--d;
  Word w(d);U r=id-offset[d];
  for(int j=d-1;j>=0;j--){
    int x=1;while(x<n&&chooseN[x+j][j+1]<=r)++x;
    w[j]=x;r-=chooseN[x+j-1][j+1];
  }
  check(!r&&is_sorted(w.begin(),w.end())&&col(w)==id);
  return w;
}
Word parse(UL q){
  Word w;
  while(q){U a=q%128;check(a>=1&&a<=78);w.push_back(a);q/=128;}
  check(w.size()<=limit&&is_sorted(w.begin(),w.end()));return w;
}
struct Rule {Word lead; Sparse items;};
vector<Rule> rules;
unordered_map<U,U> heads;
void readFile(const char *filename) {
  ifstream file(filename,ios::binary);check(file.good());
  U little=1;check(*reinterpret_cast<unsigned char*>(&little)==1);
  while(file.peek()!=EOF){
    U size;check(bool(file.read(reinterpret_cast<char*>(&size),4)));check(size>=1&&size<500000);
    Rule rule;U prev=N;
    for(U j=0;j<size;j++){
      UL q;check(bool(file.read(reinterpret_cast<char*>(&q),8)));
      Word w=parse(q>>1);U z=col(w);check(z<prev);prev=z;
      if(!j){check(z!=0&&q%2==0);rule.lead=w;check(heads.emplace(z,rules.size()).second);}
      rule.items.push_back(2*z+q%2);
    }
    rules.push_back(std::move(rule));
  }
  check(file.eof()&&!file.bad());check(rules.size()==13243);
}
// A sparse accumulator whose highest set column implements the graded term order.
vector<signed char> residue(N);
array<vector<UL>,5> nonzero;
UL work=0,subtractions=0;
inline void plusTerm(U id,int weight){
  int a=residue[id],b=a+weight;if(b>1)b-=3;if(b< -1)b+=3;
  residue[id]=b;if(bool(a)==bool(b))return;
  for(auto &v:nonzero){
    U j=id/64;UL old=v[j];v[j]^=UL(1)<<(id%64);
    if(bool(old)==bool(v[j]))return;
    id=j;
  }
}
inline U highest(){
  U p=0;
  for(int i=4;i>=0;--i)p=64*p+63-__builtin_clzll(nonzero[i][p]);
  return p;
}
void addRow(const Sparse& r,int scale){
  work+=r.size();
  for(U v:r)plusTerm(v/2,(v&1)?-scale:scale);
}
Sparse multiply(const Rule& g,const Word& m){
  Word q;
  set_difference(m.begin(),m.end(),g.lead.begin(),g.lead.end(),back_inserter(q));
  check(q.size()+g.lead.size()==m.size());
  if(q.empty())return g.items;
  Sparse r;r.reserve(g.items.size());
  for(U v:g.items){
    Word w=decode(v/2);w.insert(w.end(),q.begin(),q.end());sort(w.begin(),w.end());
    U z=col(w);check(r.empty()||z<r.back()/2);
    r.push_back(2*z+(v%2));
  }
  check(r[0]==2*col(m));return r;
}
// Memoize only the leading multiples actually needed by division.
unordered_map<U,Sparse> memo;
const Sparse& reducer(U c){
  auto h=heads.find(c);if(h!=heads.end())return rules[h->second].items;
  auto m=memo.find(c);if(m!=memo.end())return m->second;
  Word w=decode(c),part;U best=rules.size();
  for(U mask=1;mask+1<(1u<<w.size());mask++){
    part.clear();
    for(U j=0;j<w.size();j++)if(mask&(1u<<j))part.push_back(w[j]);
    auto i=heads.find(col(part));if(i!=heads.end())best=min(best,i->second);
  }
  if(best==rules.size()){cerr<<"nonzero remainder at "<<c<<endl;throw runtime_error("not in span");}
  return memo.emplace(c,multiply(rules[best],w)).first->second;
}

// Independent rank audit. For each t<=6, record the coefficients of bare degree-t
// rules in reductions of inputs and overlaps of strictly smaller-degree rules.
// Every omitted summand is a multiple of a lower rule, by construction.
#include <map>
using Coefs=map<U,int>;
void add(Coefs &a,U j,int v){
  int val=(a[j]+v)%3;
  if(val<0)val+=3;
  if(!val)a.erase(j);else a[j]=val;
}
map<U,Coefs> piv;
U ranks[7]={};
inline void insertEq(Coefs &row,U d){
  while(!row.empty()){
    U j=row.rbegin()->first;
    auto it=piv.find(j);
    if(it==piv.end()){
      ranks[d]++;piv.emplace(j,std::move(row));return;
    }
    int c=-row.rbegin()->second*it->second.rbegin()->second;
    for(auto a:it->second)add(row,a.first,c*a.second);
  }
}
void zeroCheck(U d){
  Coefs row;
  while(nonzero[4][0]){
    U z=highest();int v=residue[z];const Sparse& r=reducer(z);
    if(d<=6&&z>=offset[d]){
       auto h=heads.find(z);if(h!=heads.end())add(row,h->second,v);
    }
    check(r[0]==2*z);addRow(r,-v);subtractions++;
    check(residue[z]==0);
  }
  if(d<=6)insertEq(row,d);
}
// The variable order uses bottom first, columns moving alternately inwards from either end.
int vertex(int h,int i){return (i%2==0?i/2:12-i/2)*6+h+1;}
void term(initializer_list<int> v,int c){Word w;for(auto a:v){check(a>0&&a<=78);w.push_back(a);}
  sort(w.begin(),w.end());plusTerm(col(w),c);}
void link(int x,int y){term({x,x},1);term({x,y},1);term({y,y},1);term({},-1);zeroCheck(2);}
int main(int argc,char**argv){
  check(argc==2);prepare();readFile(argv[1]);
  U size=N;for(auto& v:nonzero){size=(size+63)/64;v.resize(size);}check(size==1);
  for(int i=1;i<=n;i++){term({i,i,i},1);term({i},-1);zeroCheck(3);}
  for(int i=0;i<13;i++){
    int e=vertex(5,i);term({e,e},1);term({},-1);zeroCheck(2);
    link(vertex(0,i),vertex(0,(i+1)%13));
    for(int h=0;h<5;h++){
      link(vertex(h,i),vertex(h+1,(i+1)%13));
      link(vertex(h,i),vertex(h+1,(i+12)%13));
    }
  }
  cout<<"78 field, 13 apex, 143 remaining edge equations reduce to zero."<<endl;
  // Degrees of lcm are checked for ALL unordered pairs. Include coprime pairs.
  UL high=0,pairs=0,coprime=0;
  Word lcm;lcm.reserve(12);
  for(U i=0;i<rules.size();i++){
    auto &a=rules[i];
    for(U j=0;j<i;j++){
      auto&b=rules[j];lcm.clear();
      set_union(a.lead.begin(),a.lead.end(),b.lead.begin(),b.lead.end(),back_inserter(lcm));
      if(lcm.size()>limit){high++;continue;}
      if(lcm.size()==a.lead.size()+b.lead.size())coprime++;
      addRow(multiply(a,lcm),1);addRow(multiply(b,lcm),-1);
      check(!nonzero[4][0]||highest()<col(lcm));zeroCheck((a.lead.size()<lcm.size()&&b.lead.size()<lcm.size())?lcm.size():7);pairs++;
    }
    if(i%1000==999)cerr<<i+1<<" rules; pairs "<<pairs<<", term additions "<<work<<endl;
  }
  U count[7]={};
  for(auto& v:rules)count[v.lead.size()]++;
  for(int j=1;j<=6;j++){
    cout<<"degree "<<j<<" audit rank "<<ranks[j]<<"/"<<count[j]<<endl;
    check(ranks[j]==count[j]);
  }
  check(high+pairs==rules.size()*(rules.size()-1)/2);
  cout<<"Rules "<<rules.size()<<". All "<<pairs<<" eligible S-pairs reduced to zero ("<<coprime
      <<" coprime). Above degree 6: "<<high<<". Total pairs "<<high+pairs<<".\n"
      <<"Reductions "<<subtractions<<"; nonconstant leading monomials only. GM(13,6): degree 6 excluded. All orders through 6 consistent for the centered system.\n";
}
