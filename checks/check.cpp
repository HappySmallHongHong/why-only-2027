// Proof2027 独立复核 v0.1。无需 Lean 或原项目文件。
// clang++ -std=c++17 -O3 -ftrapv check.cpp -o check && ./check
#include <iostream>
#include <vector>
#include <string>
#include <algorithm>
#include <cassert>
using Integer = __int128;
constexpr Integer limit = Integer(1000000000000LL)*100000000000LL;
std::vector<int> primes;
long long candidates=0, positions=0, fine=0, matches=0;
Integer largest=0, maxTau=0;
std::string show(Integer x) {
    std::string s;
    do {s.push_back(char('0'+x%10)); x/=10;} while(x);
    std::reverse(s.begin(),s.end());
    return s;
}
Integer H(Integer t) {
    Integer k=(t+1)/2, f=k*(k+1)/2;
    return f*f;
}
Integer B(Integer t) {return 3*H(t)+2;}

// 返回小质数贡献 d、剩余约数个数的上下界
struct Range {
    Integer d;
    int lo,hi;
    Integer value(int j) const {return H(d*j);}
};
Range bounds(Integer x, int q) {
    assert(x>0);
    Integer d=1;
    for(int p:primes) {
        if(p>=q || x==1) break;
        int e=0;
        while(x%p==0) {x/=p; ++e;}
        d*=e+1;
    }
    int hi=1;
    for(Integer power=q;power<=x;power*=q) hi*=2;
    return {d,x==1?1:2,hi};
}
// 两个有序集合从一头一尾向中间扫描，保留全部 n，包括 2027
bool canPair(Integer x,Integer y,Integer target) {
    Range a=bounds(x,211),b=bounds(y,211);
    int i=a.lo,j=b.hi;
    while(i<=a.hi && j>=b.lo) {
        Integer s=a.value(i)+b.value(j);
        if(s==target) return true;
        if(s<target) ++i;
        else --j;
    }
    return false;
}
void test(Integer m,Integer t) {
    Integer h=H(t);
    if(m<h+2 || m>3*h+2) return;
    ++candidates;
    largest=std::max(largest,m); maxTau=std::max(maxTau,t);
    // 下标 0,1,2,3 对应 m-2,m-1,m+1,m+2
    Integer neighbors[]={m-2,m-1,m+1,m+2}, upper[4];
    for(int j=0;j<4;++j) {
        Range r=bounds(neighbors[j],37);
        upper[j]=r.value(r.hi);
    }
    for(int pos=0;pos<3;++pos) {
        Integer n=m-pos;
        if(n<h+2) continue;
        ++positions;
        int j=2-pos;
        if(upper[j]+upper[j+1]<n-h) continue;
        ++fine;
        if(canPair(neighbors[j],neighbors[j+1],n-h)) {
            ++matches;
            std::cout<<"n="<<show(n)<<" m="<<show(m)<<" tau="<<show(t)<<" i="<<pos<<"\n";
        }
    }
}
// 直接枚举下一个实际出现的质因子，不要求指数递减
void extend(Integer m,Integer t,int start) {
    if(m>B(t)) return; // 本函数中的可用质数均 >=17
    test(m,t);
    for(int i=start;i<int(primes.size());++i) {
        int p=primes[i];
        Integer x=m*p;
        if(x>limit || x>B(2*t)) break;
        for(int e=1;x<=limit;++e,x*=p) {
            Integer nextT=t*(e+1);
            if(x>B(nextT)) break;
            extend(x,nextT,i+1);
        }
    }
}
// 先穷尽六个小质数的指数，允许指数为零
void small(Integer m,Integer t,int i) {
    if(primes[i]>=17) {extend(m,t,i);return;}
    for(int e=0;m<=limit;++e,m*=primes[i]) small(m,t*(e+1),i+1);
}
int main() {
    std::vector<bool> composite(60000);
    for(int p=2;p<60000;++p) if(!composite[p]) {
        primes.push_back(p);
        for(int j=2*p;j<60000;j+=p) composite[j]=true;
    }
    small(1,1,0);
    std::cout<<"primes="<<primes.size()<<" candidates="<<candidates
             <<" positions="<<positions<<" fine="<<fine<<" matches="<<matches
             <<" max_m="<<show(largest)<<" max_tau="<<show(maxTau)<<"\n";
}
