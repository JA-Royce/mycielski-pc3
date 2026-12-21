// Finite-field critical pairs in filtered polynomial calculus. Output is untrusted.
#include <cstdint>
#include <vector>
#include <deque>
#include <string>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <stdexcept>
using namespace std;
using U=uint32_t; using L=uint64_t;
#ifndef K
#define K 13
#endif
#ifndef R
#define R 6
#endif
#ifndef D
#define D 7
#endif
constexpr int n=K*R;
static_assert(n<=127&&D<=7);
constexpr L bin(int a,int b){return b?bin(a-1,b-1)*a/b:1;}
constexpr L N=bin(n+D,D),M=bin(n+5,5);
L C[130][10],off[10];
inline L id(L a){L x=0;int i=0;while(a){x+=C[(a&127)+i-1][i+1];i++;a>>=7;}return x+off[i];}
inline int deg(L a){return a?(70-__builtin_clzll(a))/7:0;}
inline L mul(L a,L b){
 if(!b)return a;
 L c=0;int i=0;
 while(a&&b){if((a&127)<(b&127)) {c|=(a&127)<<i;a>>=7;}else{c|=(b&127)<<i;b>>=7;}i+=7;}
 return c|((a|b)<<i);
}
inline L divide(L a,L b){
 L c=0;int i=0;
 while(b){if(!a)throw runtime_error("division");
  if((a&127)==(b&127))b>>=7;else{c|=(a&127)<<i;i+=7;}a>>=7;}
 return c|(a<<i);
}
inline L without(L a,int b){return (a&((1ULL<<b)-1))|((a>>(b+7))<<b);}
inline L lcmBounded(L a,L b){
 int d=deg(a)+deg(b),z=0;
 L out=0; int s=0;
 while(a&&b){
  if((a&127)==(b&127)){z++;b>>=7;out|=(a&127)<<s;a>>=7;}
  else if((a&127)<(b&127)){out|=(a&127)<<s;a>>=7;}
  else{out|=(b&127)<<s;b>>=7;}
  s+=7;if(s>D*7)return 0;
 }
 return z&&d-z<=D?out|((a|b)<<s):0;
}
using Row=vector<L>;
struct Task{L m;U a,b;};
deque<Task> todo[D+1]; vector<Row> rows(1);
vector<U> small,active;
U queueN=0;L changes=0,terms=0,issues=0,tasks=0,divs=0;
inline L head(U i){return rows[i][0]>>1;}
static constexpr U H=1<<22;
static L exactKey[H];static U exactVal[H];
inline U hashOf(L m){return (m*11400714819323198485ULL)>>(64-22);}
inline U ex(L m){U i=hashOf(m);while(exactKey[i] && exactKey[i]!=m)i=(i+1)&(H-1);return i;}
inline void addex(U i){auto m=head(i);auto j=ex(m);if(exactKey[j])abort();exactKey[j]=m;exactVal[j]=i;}
static L memo[H]; static U mv[H];
U who6(L m){
 auto i=hashOf(m);if(memo[i]==m)return mv[i];
 U b=exactVal[ex(m)];
 L q=m,p=0;
 for(int s=0;q;q>>=7,s+=7){if((q&127)!=p){U v=small[id(without(m,s))];if(v&&(!b||v<b)) b=v;}p=q&127;}
 if(b)memo[i]=m,mv[i]=b;
 return b;
}
U who(L m){
 int d=deg(m);if(d<=5)return small[id(m)];if(d==6)return who6(m);
 auto i=hashOf(m);if(memo[i]==m)return mv[i]; U b=exactVal[ex(m)];
 L q=m,p=0;
 for(int s=0;q;q>>=7,s+=7){if((q&127)!=p){U v=who6(without(m,s));if(v&&(!b||v<b))b=v;}p=q&127;}
 if(b)memo[i]=m,mv[i]=b;
 return b;
}
void fillSmall(U r,L m,int d,int x){
 auto &v=small[id(m)];if(v)return;
 v=r;if(d>=5)return;
 for(int i=x;i<=n;i++)fillSmall(r,mul(m,i),d+1,i);
}
void enqueue(U r){
 L a=head(r);int d=deg(a);
 if(d<D){
  vector<L> v;
  for(U i:active){L m=lcmBounded(a,head(i));if(m)v.push_back(m);}
  sort(v.begin(),v.end());v.erase(unique(v.begin(),v.end()),v.end());
  for(L m:v){
   L extra=divide(m,a);bool minimal=true;
   for(;extra;extra>>=7)if(who(divide(m,extra&127))){minimal=false;break;}
   if(!minimal)continue;
   U h=who(m);if(!h)abort();
   if(!lcmBounded(head(h),a))continue;
   todo[deg(m)].push_back({m,h,r});issues++;queueN++;
  }
  active.push_back(r);
 }
 if(d<=5)fillSmall(r,a,d,1);else addex(r);
}
struct Page {int8_t a[256];L bm[4];U flags;};
static Page* tab[(N+255)/256];vector<Page*> unused;
static L tree[5][N/16384+2];U used=0;
inline void changeId(L t,int c){
 L p=t>>8; int bit=t&255;
 Page *a=tab[p];
 if(!a){
  if(unused.empty()){a=new Page{};if(++used>2000000)throw runtime_error("page budget");}
  else a=unused.back(),unused.pop_back();
  tab[p]=a;
 }
 int b=a->a[bit]; int z=b+c;z=z==2?-1:z==-2?1:z;
 a->a[bit]=z;if(z&&b)return;
 int j=bit>>6;L &u=a->bm[j];u^=1ULL<<(bit&63);
 if(z?(u&(u-1))!=0:u!=0)return;
 a->flags^=1u<<j;
 if(z?(a->flags&(a->flags-1))!=0:a->flags!=0)return;
 if(!z){unused.push_back(a);tab[p]=nullptr;}
 for(int i=0;i<5;i++){L &w=tree[i][p>>6];w^=1ULL<<(p&63);p>>=6;if(z?(w&(w-1))!=0:w!=0)break;}
}
inline void change(L m,int c){changeId(id(m),c);}
inline L top(int &c){
 L p=0;for(int j=4;j>=0;j--)p=64*p+63-__builtin_clzll(tree[j][p]);
 auto t=tab[p];int j=31-__builtin_clz(t->flags);U i=64*j+63-__builtin_clzll(t->bm[j]); c=t->a[i];return 256*p+i;
}
L decode(L ind){
 int d=0;while(d<D&&ind>=off[d+1])d++;
 ind-=off[d];L m=0;int j=n;
 while(d){while(C[j+d-2][d]>ind)j--;ind-=C[j+d-2][d];m=(m<<7)|j;d--;}
 return m;
}
void multiple(U i,L m,int c){
 auto const &a=rows[i]; changes+=a.size();divs++;
 if(deg(head(i))==D){if(head(i)!=m)abort();change(m,c);
 for(size_t j=1;j<a.size();j++)changeId(a[j]>>1,(a[j]&1)?-c:c);}
 else{L q=divide(m,head(i));for(L t:a)change(mul(q,t>>1),(t&1)?-c:c);}
}
void report(){
 fprintf(stderr,"%.2fs rules %lu active %lu terms %llu queue %u pairs %llu/%llu ops %llu reductions %llu pages %u\n",double(clock())/CLOCKS_PER_SEC,rows.size()-1,active.size(),terms,queueN,tasks,issues,changes,divs,used);fflush(stderr);
}
void reduceRow(){
 Row out;int sign=0;bool partial=false;
 while(tree[4][0]){
  int c;L t=top(c); if(partial){out.push_back(2*t+(c!=sign));changeId(t,-c);continue;}
  L m=decode(t);U v=who(m);
  if(v){multiple(v,m,-c);continue;}
  if(!sign){sign=c;partial=deg(m)==D;}
  out.push_back(2*m+(c!=sign));changeId(t,-c);
 }
 if(!sign)return;
 U j=rows.size();
 terms+=out.size();rows.emplace_back(std::move(out));
 if(!head(j)){report();fprintf(stderr,"ONE\n");exit(10);}
 enqueue(j);
 if(j%1000==0)report();
 if(terms>70000000||queueN>4000000||j>1100000){report();exit(5);}
}
void edge(L x,L y){change(mul(x,x),1);change(mul(x,y),1);change(mul(y,y),1);change(0,-1);reduceRow();}
U var(int h,int i){return 1+(i%2?K-1-i/2:i/2)*R+(R-1-h);}
int main(){
 for(int i=0;i<130;i++){C[i][0]=1;if(i)for(int j=1;j<10;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];}
 for(int d=1;d<=D+1;d++)off[d]=C[n+d-1][d-1];
 if(off[D+1]!=N)abort();
 static_assert(N < (1ULL<<38)); small.resize(M); for(int i=1;i<=n;i++){L m=0;for(int j=0;j<D;j++)m=mul(m,i);change(m,1);int c=0;auto t=top(c);if(c!=1||t!=id(m)||decode(t)!=m)abort();change(m,-1);}
 for(int i=0;i<=n;i++)if(decode(id(i))!=L(i))abort();
 for(int x=1;x<=n;x++){change(mul(mul(x,x),x),1);change(x,-1);reduceRow();}
 for(int i=0;i<K;i++){int t=var(0,i);change(mul(t,t),1);change(0,-1);reduceRow();}
 for(int i=0;i<K;i++){int z=(i+1)%K;edge(var(R-1,i),var(R-1,z));
 for(int t=0;t<R-1;t++){edge(var(t,i),var(t+1,z));edge(var(t,z),var(t+1,i));}}
 for(;;){
   int d=0;while(d<=D&&todo[d].empty())d++;if(d>D)break;
   auto a=todo[d].front();todo[d].pop_front();queueN--;tasks++;
   multiple(a.a,a.m,1);multiple(a.b,a.m,-1);
   reduceRow();
   if(tasks%2500==0)report();
 }
 report();fprintf(stderr,"CLOSED\n");
 FILE*f=fopen(("rules"+to_string(K)+"_"+to_string(R)+".bin").c_str(),"wb");if(!f)return 8;
 for(U i=1;i<rows.size();i++){auto &v=rows[i];if(deg(head(i))==D)for(size_t j=1;j<v.size();j++)v[j]=2*decode(v[j]>>1)+(v[j]&1);U l=v.size();fwrite(&l,4,1,f);fwrite(v.data(),8,l,f);}
 if(fclose(f))return 9;
}
