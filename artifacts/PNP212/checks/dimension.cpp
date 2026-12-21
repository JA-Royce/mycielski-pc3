// Count standard monomials from the independently checked list of leading terms.
// State = all subsequences of the current word that are prefixes of a leader.
// Only relative order matters since each monomial is sorted with multiplicities.
#include <fstream>
#include <iostream>
#include <cstdint>
#include <vector>
#include <stdexcept>
using namespace std;
using U=uint64_t;
using Mask=unsigned __int128;
struct Node{ int child[79]={};Mask deny=0,follow=0;};
vector<Node> trie(1);
U num[8]={},branches[8]={};
const Mask all=(Mask(1)<<79)-2;
void check(bool b){if(!b)throw runtime_error("invalid census");}
void add(U w){
    int j=0,last=0;
    while(w){
        int x=w&127;check(x>=1&&x<=78&&x>=last);last=x;w>>=7;
        if(!w){trie[j].deny|=Mask(1)<<x;return;}
        trie[j].follow|=Mask(1)<<x;
        if(!trie[j].child[x]){
            int t=trie.size();trie.emplace_back();trie[j].child[x]=t;
        }
        j=trie[j].child[x];
    }
}
int pop(Mask u){return __builtin_popcountll(U(u))+__builtin_popcountll(U(u>>64));}
int low(Mask u){return U(u)?__builtin_ctzll(U(u)):64+__builtin_ctzll(U(u>>64));}
void countWords(int d,Mask allow,Mask adv,int *state,int n,int limit) {
    num[d+1]+=pop(allow);
    if(d+1==limit)return;
    while(allow){
        int x=low(allow);
        Mask use=allow,forward=adv;
        int p=n;
        if((adv>>x)&1){
            for(int i=0;i<n;i++){
                int t=trie[state[i]].child[x];
                if(t){
                    use&=~trie[t].deny;
                    forward|=trie[t].follow;state[p++]=t;
                }
            }
        }
        countWords(d+1,use,forward,state,p,limit);
        allow&=allow-1;
    }
}
int main(int argc,char **argv){
    check(argc==2);
    ifstream f(argv[1],ios::binary);uint32_t size=0;U w;int cnt=0;
    while(f.read(reinterpret_cast<char*>(&size),4)){
        check(size>=1&&size<500000);
        check(bool(f.read(reinterpret_cast<char*>(&w),8)));
        add(w>>1);++cnt;f.seekg((size-1)*8,ios::cur);
    }
    check(cnt==13243);
    int state[128]={};
    num[0]=1;countWords(0,all&~trie[0].deny,trie[0].follow,state,1,7);
    U sum=0;
    cout<<"degree  centered_new  centered_cumulative   with_apex_new   with_apex_cumulative\n";
    U allsum=0;
    for(int i=0;i<=7;i++){
        sum+=num[i];U a=num[i]+(i?num[i-1]:0)+(i>1?num[i-2]:0);allsum+=a;
        if(i==7)cout<<"Next line counts avoidance of degree<=6 leaders only, before any degree-7 overlap.\n";
        cout<<i<<" "<<num[i]<<" "<<sum<<" "<<a<<" "<<allsum<<endl;
    }
}
