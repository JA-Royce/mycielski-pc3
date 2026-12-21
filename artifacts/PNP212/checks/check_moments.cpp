// Independent scalar replay of the GM(13,6) degree-six moment table.
// No elimination, no stored pivot information. Enumerate even unreduced multipliers.
#include <array>
#include <iostream>
#include <fstream>
#include <cstdint>
#include <algorithm>
#include <unordered_map>
#include <stdexcept>
using namespace std;
using Code=uint64_t;
using Word=array<int,6>;
unordered_map<Code,int> inside,outside;
int windowAt[8192];
long long nrows=0,nproducts=0;
void check(bool t){if(!t)throw runtime_error("invalid moment certificate");}
void load(const char* file,unordered_map<Code,int>& a,int bound){
    ifstream in(file);Code j;int c;
    check(bool(in));a.reserve(bound);
    while(in>>j>>c){check(0<=c && c<3);check(a.emplace(j,c).second);}
    check(in.eof()&&a.size()==size_t(bound));
}
// canonical packed number by insertion, ordered from high to low
inline Code encode(const Word &v,int n){
    int b[6];
    for(int i=0;i<n;i++){
        int j=i;while(j&&v[i]>b[j-1]){b[j]=b[j-1];--j;}b[j]=v[i];
    }
    Code q=0;for(int i=0;i<n;i++)q=(q<<7)|(b[i]+1);return q;
}
int readWord(Word w,int n){
    ++nproducts;
    sort(w.begin(),w.begin()+n);int count=0,supp=0;
    for(int i=0;i<n;){
        int x=w[i],j=i+1;while(j<n&&w[j]==x)j++;
        // x^3 = x, and the top layer also has x^2 = 1.
        int exp=(j-i)%2;
        if(!exp&&x%6!=5)exp=2;
        if(exp)supp|=1<<(x/6);
        while(exp--)w[count++]=x;
        i=j;
    }
    int a=windowAt[supp];
    if(a!=-1){
        for(int i=0;i<count;i++)
            w[i]=w[i]%6+6*((13+w[i]/6-a)%13&1);
        return inside.at(encode(w,count));
    }
    Code best=~Code(0);
    for(int h=0;h<13;h++)if((supp>>h)&1){
        // Any orbit minimum must meet column zero.
        Word left,right;
        for(int i=0;i<count;i++){
            int u=w[i]/6;
            left[i]=6*((u+13-h)%13)+w[i]%6;
            right[i]=6*((h+13-u)%13)+w[i]%6;
        }
        best=min(best,min(encode(left,count),encode(right,count)));
    }
    auto it=outside.find(best);return it==outside.end()?0:it->second;
}
void checkAll(Word &w,int n,int first){
    int mass=readWord(w,n);
    for(int level=0;level<6;level++){
        int x=level,y=6+(level?level-1:0);
        w[n]=x;w[n+1]=x;int u=readWord(w,n+2);
        w[n]=y;int v=readWord(w,n+2);
        w[n+1]=y;int z=readWord(w,n+2);
        check((u+v+z-mass)%3==0);
        nrows++;
    }
    if(n<4)for(int x=first;x<78;x++){
        w[n]=x;checkAll(w,n+1,x);
    }
}
int main(int argc,char **argv){
    check(argc==3);
    load(argv[1],inside,18564);load(argv[2],outside,2111051);
    check(inside.at(0)==1);
    for(int m=0;m<8192;m++){
        windowAt[m]=-1;
        for(int i=0;i<13;i++){
            bool good=true;
            for(int r=7;r<13;r++)if(m&(1<<((i+r)%13)))good=false;
            if(good)windowAt[m]=i;  // last compatible window, not first
        }
    }
    Word w{};checkAll(w,0,0);
    cout<<"Unreduced multipliers, 6 edge orbits. Rows "<<nrows<<", monomial evaluations "<<nproducts<<". All residuals zero."<<endl;
    check(nrows==6LL*82*81*80*79/24);
}
