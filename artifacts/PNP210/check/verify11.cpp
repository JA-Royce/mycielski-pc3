// Exhaustive check of a degree-six truncated Groebner certificate over F_3.
// No search queue, pruning heuristic or precomputed reduction trace is used.
// Compile: c++ -O3 -std=c++17 verify11.cpp -o verify11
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
constexpr int n=55, limit=6;
constexpr U N=55525372;
void check(bool ok){if(!ok)throw runtime_error("invalid degree-six certificate");}
unsigned long long chooseN[63][7];
U offset[8];
void prepare(){
  for(int i=0;i<=62;i++){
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
  while(q){U a=q%64;check(a>=1&&a<=55);w.push_back(a);q/=64;}
  check(w.size()<=limit&&is_sorted(w.begin(),w.end()));return w;
}
struct Rule {Word lead; Sparse items;};
vector<Rule> rules;
unordered_map<U,U> heads;
void readFile(const char *filename) {
  ifstream file(filename,ios::binary);check(file.good());
  U little=1;check(*reinterpret_cast<unsigned char*>(&little)==1);
  while(file.peek()!=EOF){
    U size;check(bool(file.read(reinterpret_cast<char*>(&size),4)));check(size>=1&&size<100000);
    Rule rule;U prev=N;
    for(U j=0;j<size;j++){
      UL q;check(bool(file.read(reinterpret_cast<char*>(&q),8)));
      Word w=parse(q>>1);U z=col(w);check(z<prev);prev=z;
      if(!j){check(z!=0&&q%2==0);rule.lead=w;check(heads.emplace(z,rules.size()).second);}
      rule.items.push_back(2*z+q%2);
    }
    rules.push_back(std::move(rule));
  }
  check(file.eof()&&!file.bad());check(rules.size()==8659);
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
unordered_map<U,U> dict;
ofstream table,steps;
void byte4(U val){ if(steps.is_open())steps.write(reinterpret_cast<const char*>(&val),4); }
void entry(U r, const Word &w){
  if(!table.is_open())return;
  UL code=0;for(auto i=w.rbegin();i!=w.rend();++i)code=64*code+*i;
  table.write(reinterpret_cast<const char*>(&r),4);table.write(reinterpret_cast<const char*>(&code),8);
}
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
  if(table.is_open()){
    Word q;set_difference(w.begin(),w.end(),rules[best].lead.begin(),rules[best].lead.end(),back_inserter(q));
    entry(best,q);dict.emplace(c,dict.size()+1);
  }
  return memo.emplace(c,multiply(rules[best],w)).first->second;
}
void zeroCheck(){
  while(nonzero[4][0]){
    U z=highest();int v=residue[z];const Sparse& r=reducer(z);
    if(steps.is_open())byte4(2*dict.at(z)+(v==1?1:0));check(r[0]==2*z);addRow(r,-v);subtractions++;
    check(residue[z]==0);
  }
  byte4(0);
}
// Order 7 uses bottom first, columns moving alternately inwards from either end.
int vertex(int h,int i){return (i%2==0?i/2:10-i/2)*5+h+1;}
void term(initializer_list<int> v,int c){Word w;for(auto a:v){check(a>0&&a<=55);w.push_back(a);}
  sort(w.begin(),w.end());plusTerm(col(w),c);}
void link(int x,int y){term({x,x},1);term({x,y},1);term({y,y},1);term({},-1);zeroCheck();}
int main(int argc,char**argv){
  check(argc==2||argc==4);prepare();readFile(argv[1]);
  if(argc==4){table.open(argv[2],ios::binary);steps.open(argv[3],ios::binary);check(table.good()&&steps.good());
    for(U i=0;i<rules.size();++i){entry(i,{});dict.emplace(col(rules[i].lead),i+1);}}
  U size=N;for(auto& v:nonzero){size=(size+63)/64;v.resize(size);}check(size==1);
  for(int i=1;i<=n;i++){term({i,i,i},1);term({i},-1);zeroCheck();}
  for(int i=0;i<11;i++){
    int e=vertex(4,i);term({e,e},1);term({},-1);zeroCheck();
    link(vertex(0,i),vertex(0,(i+1)%11));
    for(int h=0;h<4;h++){
      link(vertex(h,i),vertex(h+1,(i+1)%11));
      link(vertex(h,i),vertex(h+1,(i+10)%11));
    }
  }
  cout<<"55 field, 11 apex, 99 remaining edge equations reduce to zero."<<endl;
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
      check(!nonzero[4][0]||highest()<col(lcm));zeroCheck();pairs++;
    }
    if(i%1000==999)cerr<<i+1<<" rules; pairs "<<pairs<<", term additions "<<work<<endl;
  }
  if(argc==4){table.close();steps.close();check(table.good()&&steps.good());cout<<"Hint rows "<<dict.size()<<endl;}
  check(high+pairs==rules.size()*(rules.size()-1)/2);
  cout<<"Rules "<<rules.size()<<". All "<<pairs<<" eligible S-pairs reduced to zero ("<<coprime
      <<" coprime). Above degree 6: "<<high<<". Total pairs "<<high+pairs<<".\n"
      <<"Reductions "<<subtractions<<"; nonconstant leading monomials only. GM(11,5): degree 6 excluded.\n";
}
