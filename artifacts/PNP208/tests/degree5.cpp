// Sparse exact elimination for the strict PC3 degree-5 search on GM(7,3).
// A basis row is produced by one axiom or one legal multiplication,
// followed by deterministic elimination with previously accepted rows.
// The separate Python verifier does not trust the ranks printed here.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <deque>
#include <iostream>
#include <map>
#include <unordered_map>
#include <vector>
#include <ctime>
using namespace std;
using U=uint32_t;
using Row=vector<U>;
// key is a sorted sequence of 5-bit vertex numbers (1..22); last bit of term encodes 1 or -1.
U mulkey(U k, U x){
    if(!k || (k&31)<=x)return (k<<5)|x;
    return (mulkey(k>>5,x)<<5)|(k&31);
}
int degree(U k){ int n=0; for(;k;k>>=5)n++;return n; }
struct Basis { Row row;int source;int var;vector<int> deps; };
vector<Basis> B;
unordered_map<U,int> idx;
deque<int> Q[5];
uint64_t work=0,terms=0,nrefs=0,processed=0;
long counts[6]={};
void finish(int id){
    vector<int> used(id+1);used[id]=1;
    for(int j=id;j>=0;j--)if(used[j]){
        auto &b=B[j];if(b.source>=0)used[b.source]=1;
        for(auto i:b.deps)used[i]=1;
    }
    int n=0;
    for(int j=0;j<=id;j++)if(used[j]){
        auto &b=B[j];used[j]=++n;
        cout << (b.source<0?b.source:used[b.source]) << ' ' << b.var << ' ' << (b.row[0]>>1) << '\n';
    }
    cerr<<"derived 1, search pivots "<<B.size()<<", certificate rows "<<n<<", operations "<<work<<"\n"; exit(0);
}
void add(Row &r,int s,int x){
    vector<int> used;
    Row t;
    while(!r.empty()){
        auto it=idx.find(r[0]>>1);
        if(it==idx.end())break;
        const auto &p=B[it->second].row;used.push_back(it->second);
        U sign=1^(r[0]&1);
        work+=r.size()+p.size();
        if(work>12000000000ULL || nrefs>50000000 || terms>40000000){cerr<<"search budget\n";exit(3);}
        size_t i=1,j=1;
        t.clear();
        while(i<r.size() && j<p.size()){
            U a=r[i],b=p[j]^sign;
            if((a>>1)==(b>>1)){if(a==b)t.push_back(a^1);i++;j++;}
            else if(a>b){t.push_back(a);i++;}
            else{t.push_back(b);j++;}
        }
        while(i<r.size())t.push_back(r[i++]);
        while(j<p.size())t.push_back(p[j++]^sign);
        swap(t,r);
    }
    if(r.empty())return;
    if(r[0]&1)for(U &a:r)a^=1;
    int id=(int)B.size();U key=r[0]>>1;
    int deg=degree(key);
    idx[key]=id;counts[deg]++;
    terms+=r.size();nrefs+=used.size();
    B.push_back({r,s,x,used});
    if(key==0)finish(id);
    if(deg<5)Q[deg].push_back(id);
    if(id%5000==0)cerr<<id<<" pivots, "<<terms<<" terms, "<<nrefs<<" references, "<<work<<" ops\n";
}
int main(){
    int seq=0;
    for(U i=1;i<=22;i++){
        Row f={mulkey(mulkey(i,i),i)<<1,(i<<1)|1};add(f,--seq,0);
    }
    for(U u=0;u<22;u++)for(U v=0;v<u;v++){
        if(!((u==21 && v>=14)||(u<21 && ((u-v)%7==1 || (u-v)%7==6) && (u<7 || u/7==v/7+1))))continue;
        U a=u+1,b=v+1;Row f={mulkey(a,a)<<1,mulkey(a,b)<<1,mulkey(b,b)<<1,1};add(f,--seq,0);
    }
    if(seq!=-64)return 4;
    for(;;){
        int d=0;while(d<5 && Q[d].empty())d++;if(d==5)break;
        int s=Q[d].front();Q[d].pop_front();
        for(U x=1;x<=22;x++){
            Row f;for(auto a:B[s].row)f.push_back((mulkey(a>>1,x)<<1)|(a&1));
            // Inserting a common variable preserves graded lexicographic order.
            add(f,s,x);processed++;
        }
    }
    cerr<<"closed without 1, products "<<processed<<", ranks";
    for(long n:counts)cerr<<" "<<n;cerr<<"\n";return 2;
}
