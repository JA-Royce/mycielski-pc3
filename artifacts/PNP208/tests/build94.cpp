// Strict PC3 degree 5. Deterministic column order by degree then colex.
// The last vertex, the apex, is assigned the first variable.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <deque>
#include <iostream>
#include <vector>
#include <ctime>
using namespace std;
using U=uint32_t;
using L=uint64_t;
using Row=vector<U>;
constexpr U k=9,r=4,n=k*r+1,N=850668;
U C[49][8],cols[N],base[7],flags[N];
int8_t acc[N];
vector<Row> basis(N);
deque<U> Q[5];
L counts[6],subs=0,ops=0,tally=0,mass=0;
U addvar(U id,U x){
    U code=cols[id],v=0,rank=0;
    while(code || x){
        U a=code&63;
        if(!a || (x && x<a)){a=x;x=0;}else code>>=6;
        rank+=C[a+v-1][v+1];v++;
    }
    return base[v]+rank;
}
void gen(U d,U last,U code,U rank){
    cols[base[d]+rank]=code;
    if(d<5)for(U i=last;i<=n;i++)gen(d+1,i,code|(i<<(6*d)),rank+C[i+d-1][d+1]);
}
L bitmap[4][14000];
void change(U p,int a){
    int v=acc[p]+a;
    if(v==2)v=-1;else if(v==-2)v=1;
    bool alter=(!v)!=(!acc[p]);acc[p]=v;
    if(alter)for(int j=0;j<4;j++){
        L &z=bitmap[j][p>>6];z^=1ULL<<(p&63);p>>=6;
        if(v? (z&(z-1))!=0:z!=0)break;
    }
}
U top(){
    U p=0;
    for(int i=3;i>=0;i--)p=64*p+63-__builtin_clzll(bitmap[i][p]);
    return p;
}
void addrow(int src,int x){
    while(bitmap[3][0]){
        U p=top();int a=acc[p];
        if(!basis[p].size()){
            Row &row=basis[p];
            while(bitmap[3][0]){U j=top();row.push_back(2*j+(acc[j]!=a));change(j,-acc[j]);}
            U d=0;while(d<5 && p>=base[d+1])d++;
            counts[d]++;mass+=row.size();tally++;
            if(d<5)Q[d].push_back(p);
            if(src<0)cout<<src<<" "<<x<<" "<<p<<"\n";
            else cout<<src+1<<" "<<x<<" "<<p<<"\n";
            if(tally%100000==0)cerr<<tally<<" pivots, "<<mass<<" terms, "<<ops<<" ops, "<<clock()/1000000.0<<"s\n";
            if(!p){cerr<<"ONE ";for(auto y:counts)cerr<<y<<" ";cerr<<" ops "<<ops<<"\n";exit(0);}
            if(mass>30000000)exit(4);
            return;
        }
        subs++;ops+=basis[p].size();
        if(ops>3000000000ULL){cerr<<"budget, "<<tally<<" "<<mass<<"\n";exit(3);}
        for(U t:basis[p])change(t>>1,(t&1)?a:-a);
    }
}
int main(){
    for(int i=0;i<49;i++){
        C[i][0]=1;
        if(i)for(int j=1;j<8;j++)C[i][j]=C[i-1][j]+C[i-1][j-1];
    }
    for(int d=1;d<=6;d++)base[d]=C[n+d-1][d-1];
    if(base[6]!=N)return 11;
    gen(0,1,0,0);
    int seq=0;
    for(U x=1;x<=n;x++){
        change(addvar(addvar(x,x),x),1);change(x,-1);addrow(--seq,0);
    }
    for(U u=0;u<n;u++)for(U v=0;v<u;v++)if((u==n-1 && v>=n-k-1)||(u<n-1&&((u-v)%k==1||(u-v)%k==k-1)&&(u<k||u/k==v/k+1))){
        U x=n-u,y=n-v;
        change(addvar(x,x),1);change(addvar(x,y),1);change(addvar(y,y),1);change(0,-1);addrow(--seq,0);
    }
    for(;;){
        int d=0;while(d<5 && Q[d].empty())d++;if(d==5)break;
        int i=Q[d].front();Q[d].pop_front();
        for(U x=1;x<=n;x++){
            for(U t:basis[i])change(addvar(t>>1,x),(t&1)?-1:1);
            addrow(i,x);
        }
    }
    cerr<<"CLOSED ";for(auto y:counts)cerr<<y<<" ";cerr<<" ops "<<ops<<" terms "<<mass<<"\n";
    FILE* f=fopen("gm94.basis","wb");
    for(auto &row:basis)if(!row.empty()){
        U size=row.size();fwrite(&size,sizeof(U),1,f);fwrite(row.data(),sizeof(U),size,f);
    }
    fclose(f);
}
