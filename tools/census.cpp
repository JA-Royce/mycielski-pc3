// Alternative Hilbert function audit. Mark each multiple of a leading
// monomial in a bitset indexed by colex rank. Does not use the trie,
// the reduction code, or the variable-order recursion of dimension.cpp.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using std::uint64_t;
using std::uint32_t;
using std::uint8_t;
using M = std::array<int,6>;
uint64_t C[85][7];
std::vector<uint64_t> seen;
uint64_t hits, marked;
M head{},factor{};
int h,d;

void require(bool good){ if(!good)throw std::runtime_error("invalid input or dimension"); }
uint64_t word(std::ifstream& f,int bytes){
    uint64_t r=0;
    for(int j=0;j<bytes;++j){int c=f.get();require(c>=0);r|=uint64_t(c)<<(8*j);}
    return r;
}
void visit(int depth, int minimum){
    if(depth+h<d){
        for(int a=minimum;a<=78;++a){factor[depth]=a;visit(depth+1,a);}
        return;
    }
    int i=0,j=0;
    uint64_t rank=0;
    for(int k=0;k<d;++k){
        int x=(j==depth || (i<h && head[i]<=factor[j]))?head[i++]:factor[j++];
        rank += C[x-1+k][k+1];
    }
    require(rank<C[77+d][d]);
    uint64_t bit=uint64_t(1)<<(rank%64);
    auto &place=seen[rank/64];
    if(!(place&bit)){place|=bit;++marked;}
    ++hits;
}
int main(int argc,char **argv){
 try{
    require(argc==2);
    std::ifstream f(argv[1],std::ios::binary);require(f.good());
    std::vector<std::pair<int,M>> leaders;
    while(f.peek()!=EOF){
        uint32_t n=word(f,4);require(n>0 && n<500000);
        uint64_t w=word(f,8);require(!(w&1)); w>>=1;
        M a{};int l=0;
        while(w){int x=w&127;require(x>=1 && x<=78 && l<6 && (!l || x>=a[l-1]));
            a[l++]=x;w>>=7;}
        require(l>0); leaders.push_back({l,a});
        if(n>1){f.ignore((n-1)*8);require(f.gcount()==(n-1)*8);}
    }
    require(leaders.size()==13243);
    for(int i=0;i<=84;++i){
        C[i][0]=1;
        for(int j=1;j<=6 && j<=i;++j)C[i][j]=C[i-1][j]+C[i-1][j-1];
    }
    uint64_t a[7]={},tot=0;
    const uint64_t want[]={1,78,2925,70148,1207141,15850965,164855327};
    std::cout<<"d raw products marked standard with_apex cumulative\n";
    for(d=0;d<=6;++d){
        uint64_t m=C[77+d][d];hits=marked=0;seen.assign((m+63)/64,0);
        for(const auto &p:leaders){h=p.first;head=p.second;if(h<=d)visit(0,1);}
        a[d]=m-marked;require(a[d]==want[d]);
        uint64_t n=a[d]+(d?a[d-1]:0)+(d>1?a[d-2]:0);tot+=n;
        std::cout<<d<<" "<<m<<" "<<hits<<" "<<marked<<" "<<a[d]<<" "<<n<<" "<<tot<<std::endl;
    }
    require(tot==200398136);
    std::cout<<"PASS independent monomial census through degree six\n";
 }catch(const std::exception &e){std::cerr<<e.what()<<"\n";return 1;}
}
