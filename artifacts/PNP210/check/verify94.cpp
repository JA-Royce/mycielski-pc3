// Standalone certificate checker. No elimination-search code or external libraries.
// Usage: ./check94 evidence/gm94.basis   (little-endian words on disk).
// Generate all monomials by enumerating non-increasing tuples. Columns increase
// first by total degree, then lexicographically in these tuples. Variables 1..37
// correspond to graph vertices 36..0. Rows have strictly decreasing column IDs.
#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <vector>
#include <stdexcept>
#include <queue>
#include <unordered_map>
#include <array>
using namespace std;
using Word=uint32_t;
using Row=vector<Word>;
void require(bool test){if(!test)throw runtime_error("invalid certificate");}
constexpr int n=37;
vector<Row> B;
vector<array<int,n+1>> timesX;
vector<int> deg;
unordered_map<int,int> small;
void columns(int length,int maxval,vector<int> &w){
    if((int)w.size()<length){
        for(int a=1;a<=maxval;a++){w.push_back(a);columns(length,a,w);w.pop_back();}
        return;
    }
    int id=deg.size();deg.push_back(length);
    if(length<5){
        int key=0;for(auto a:w)key=key*38+a;
        small.emplace(key,id);timesX.emplace_back();
    }
    for(int j=0;j<length;j++){
        int key=0;
        for(int i=0;i<length;i++)if(i!=j)key=key*38+w[i];
        timesX.at(small.at(key))[w[j]]=id;
    }
}
vector<unsigned char> coef,inQ;
priority_queue<int> active;
void add(int id,int z){
    if(!inQ[id]){active.push(id);inQ[id]=1;}
    coef[id]=(coef[id]+z)%3;
}
uint64_t subtractions=0;
FILE *out=nullptr;
void emit(Word v){if(out)require(fwrite(&v,sizeof v,1,out)==1);}
void verify_in_span(){
    while(!active.empty()){
        int id=active.top();active.pop();inQ[id]=0;
        int c=coef[id];if(!c)continue;
        const Row &row=B[id];require(!row.empty());
        emit(2*id+(c==1));subtractions++;coef[id]=0;
        int f=3-c;
        for(size_t i=1;i<row.size();i++){
            auto t=row[i];add(t/2,(t%2)?c:f);
        }
    }
    emit(0);
}
int main(int argc,char**argv){
    require(argc==2||argc==3);if(argc==3){out=fopen(argv[2],"wb");require(out!=nullptr);}
    FILE *in=fopen(argv[1],"rb");require(in!=nullptr);
    Word endian=1;require(*(unsigned char*)&endian==1);
    vector<int> tup;
    for(int d=0;d<=5;d++)columns(d,n,tup);
    require(deg.size()==850668 && timesX.size()==101270);
    int N=deg.size(); B.resize(N);coef.resize(N);inQ.resize(N);
    array<int,6> ranks={};
    int prev=0;
    int c;
    while((c=fgetc(in))!=EOF){
        require(ungetc(c,in)!=EOF);
        Word size;require(fread(&size,4,1,in)==1 && size>0 && size<=(Word)N);
        Row row(size);require(fread(row.data(),4,size,in)==size);
        int lead=row.front()/2;
        require(lead>prev && lead<N && row.front()%2==0);prev=lead;
        for(size_t j=1;j<size;j++)require(row[j]/2<row[j-1]/2);
        ranks[deg[lead]]++;B[lead].swap(row);
    }
    require(!ferror(in));fclose(in);require(B[0].empty());
    for(auto &ar:timesX)for(int j=1;j<=n;j++)require(ar[j]>0 && ar[j]<N);
    for(int i=1;i<=n;i++){
        add(timesX[timesX[i][i]][i],1);add(i,2);verify_in_span();
    }
    int edges=0;
    auto edge=[&](int u,int v){
        int x=n-u,y=n-v;
        add(timesX[x][x],1);add(timesX[x][y],1);add(timesX[y][y],1);add(0,2);
        verify_in_span();edges++;
    };
    for(int j=0;j<9;j++){
        edge(j,(j+1)%9);
        for(int h=1;h<4;h++){
            edge(9*h+j,9*(h-1)+(j+1)%9);
            edge(9*h+j,9*(h-1)+(j+8)%9);
        }
        edge(36,27+j);
    }
    require(edges==72);
    cout<<"37 field axioms and 72 edge axioms in span. Columns "<<N<<". Pivots by degree";
    for(auto a:ranks)cout<<" "<<a;
    cout<<endl;
    long products=0;
    for(int p=1;p<N;p++)if(deg[p]<5 && !B[p].empty()){
        for(int j=1;j<=n;j++){
            for(auto t:B[p])add(timesX.at(t/2)[j],1+t%2);
            verify_in_span();products++;
        }
    }
    if(out)require(fclose(out)==0);
    cout<<products<<" products verified, "<<subtractions<<" reductions. No constant pivot. PC3 degree 5 excluded.\n";
}
