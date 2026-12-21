// Truncated critical pairs for strict degree 6. Monomials stored as increasing digits.
#include <cstdint>
#include <vector>
#include <array>
#include <deque>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <string>
#include <stdexcept>
using namespace std;
using U=uint32_t;using L=uint64_t;
#ifndef W
#define W 9
#endif
constexpr int k=W,n=5*k,D=6;
constexpr U bin(int a,int b){return b?U(L(a)*bin(a-1,b-1)/b):1;}
constexpr U N=bin(n+D,D);
U C[70][9],off[8];
inline U id(L a){U x=0,i=0;while(a){x+=C[(a&63)+i-1][i+1];i++;a>>=6;}return x+off[i];}
inline int degree(L a){return a? (69-__builtin_clzll(a))/6:0;}
inline L mul(L a,L b){
 if(!b)return a;
 L c=0;int i=0;
 while(a&&b){if((a&63)<(b&63)) {c|=(a&63)<<i;a>>=6;}else{c|=(b&63)<<i;b>>=6;}i+=6;}
 return c|((a|b)<<i);
}
inline L divide(L a,L b){
 L c=0;int i=0;
 while(b){if(!a)throw runtime_error("bad division");
  if((a&63)==(b&63))b>>=6;else{c|=(a&63)<<i;i+=6;}
  a>>=6;
 }
 return c|(a<<i);
}
inline bool disjoint(L a,L b){
 while(a&&b){if((a&63)==(b&63))return false;if((a&63)<(b&63))a>>=6;else b>>=6;}
 return true;
}
using Row=vector<L>;
struct Task{L m;U a,b;};
deque<Task> todo[7];
vector<Row> rows(1);
vector<U> owner(N);
vector<int8_t> acc(N);
static L bm[5][N/64+2];
U queueN=0;
L changes=0,terms=0,tally=0,assigned=0,issues=0,tasks=0;
L decode(U ind){
 int d=0;while(d<6&&ind>=off[d+1])d++;
 ind-=off[d];L m=0;int j=n;
 while(d){while(C[j+d-2][d]>ind)j--;ind-=C[j+d-2][d];m=(m<<6)|j;d--;}
 return m;
}
void changeId(U p,int c){
 int z=acc[p]+c;z=z==2?-1:z==-2?1:z;
 bool dif=(!z)!=(!acc[p]);acc[p]=z;if(!dif)return;
 for(int j=0;j<5;j++){L &a=bm[j][p>>6];a^=1ULL<<(p&63);p>>=6;
  if(z?(a&(a-1))!=0:a!=0)break;}
}
void change(L m,int c){changeId(id(m),c);}
U top(){U p=0;for(int i=4;i>=0;i--)p=64*p+63-__builtin_clzll(bm[i][p]);return p;}
L head(U i){return rows[i][0]>>1;}
void multiple(U i,L m,int c){
 L q=divide(m,head(i));changes+=rows[i].size();
 if(degree(head(i))==6){
  changeId(id(m),c);const auto& v=rows[i];
  for(size_t j=1;j<v.size();j++)changeId(v[j]>>1,v[j]&1?-c:c);
 }else for(L term:rows[i])change(mul(q,term>>1),term&1?-c:c);
}
void report(){
 fprintf(stderr,"time %.2f rules %lu terms %llu shadow %llu queue %u pairs %llu/%llu ops %llu\n",
   double(clock())/CLOCKS_PER_SEC,rows.size()-1,terms,assigned,queueN,tasks,issues,changes);fflush(stderr);
}
// Process multiples in increasing degree so all parent indices have been visited.
void fillLayer(U r,L m,L extra,int d,int end,int x){
 if(d==end){
  U &v=owner[id(m)];
  if(!v){v=r;assigned++;return;}
  if(disjoint(head(r),head(v)))return;
  int last=0;
  for(L t=extra;t;t>>=6){
   int i=t&63;
   if(i!=last && owner[id(divide(m,i))]!=r)return;
   last=i;
  }
  todo[d].push_back({m,v,r});queueN++;issues++;return;
 }
 if(owner[id(m)]!=r)return;
 for(int i=x;i<=n;i++)fillLayer(r,mul(m,i),mul(extra,i),d+1,end,i);
}
void reduceRow(){
 Row out;
 int sign=0;
 while(bm[4][0]){
  U p=top();int c=acc[p];L m=decode(p);
  if(owner[p] && (!sign || degree(out[0]>>1)<6)){
   multiple(owner[p],m,-c);
  }else{
   if(!sign)sign=c;
   out.push_back(2*m+(c!=sign));change(m,-c);
  }
 }
 if(out.empty())return;
 U j=rows.size();
 terms+=out.size();rows.emplace_back(std::move(out));
 L m=head(j);
 if(!m){report();fprintf(stderr,"ONE\n");exit(10);}
 int d=degree(m); if(d==6){auto &v=rows[j];for(size_t z=1;z<v.size();z++)v[z]=2ull*id(v[z]>>1)+(v[z]&1);}
 for(int i=d;i<=6;i++)fillLayer(j,m,0,d,i,1);
 if(j%1000==0)report();
 if(terms>130000000||queueN>8000000||changes>30000000000ULL){report();exit(5);}
}
void edge(L x,L y){
 change(mul(x,x),1);change(mul(x,y),1);change(mul(y,y),1);change(0,-1);reduceRow();
}
void init(){
 for(int i=0;i<70;i++){C[i][0]=1;if(i)for(int j=1;j<9;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];}
 for(int d=1;d<=7;d++)off[d]=C[n+d-1][d-1];
 if(off[7]!=N)abort();
}
int order=0;
U nameOf(int layer,int col){
  --col;
  if(order%2)layer=4-layer;
  int mode=order/2;
  if(mode==0)return 1+layer*k+col;
  if(mode==1)return 1+col*5+layer;
  if(mode==2)return 1+(col%2?(k+1)/2+col/2:col/2)*5+layer;
  if(mode==3)return 1+(col%2?k-1-col/2:col/2)*5+layer;
  if(mode==4)return 1+layer*k+(col%2?(k+1)/2+col/2:col/2);
  return 1+layer*k+(col%2?k-1-col/2:col/2);
}
int main(int argc,char**argv){
 if(argc!=2 || string(argv[1])!="7")return 2;
 order=7;

 init();
 for(int x=1;x<=n;x++){change(mul(mul(x,x),x),1);change(x,-1);reduceRow();}
 for(U i=1;i<=k;i++){int t=nameOf(0,i);change(mul(t,t),1);change(0,-1);reduceRow();}
 for(int i=1;i<=k;i++){int z=i%k+1;edge(nameOf(4,i),nameOf(4,z));
   for(int t=0;t<4;t++){edge(nameOf(t,i),nameOf(t+1,z));edge(nameOf(t,z),nameOf(t+1,i));}}
 for(;;){
   int d=0;while(d<=6 && todo[d].empty())d++;
   if(d>6)break;
   auto q=todo[d].front();todo[d].pop_front();queueN--;tasks++;
   multiple(q.a,q.m,1);multiple(q.b,q.m,-1);
   reduceRow();
   if(tasks%2000==0)report();
 }
 report();
 fprintf(stderr,"CLOSED\n");
 FILE*f=fopen(("gb"+to_string(k)+"_"+to_string(order)+".bin").c_str(),"wb");
 for(U i=1;i<rows.size();i++){auto &v=rows[i]; if(degree(head(i))==6)for(size_t j=1;j<v.size();j++)v[j]=2*decode(v[j]>>1)+(v[j]&1);U l=rows[i].size();fwrite(&l,4,1,f);fwrite(rows[i].data(),8,l,f);}
 fclose(f);
}
