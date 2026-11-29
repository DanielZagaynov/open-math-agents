// C++17. Exhaustive semiprime-rank certificate up to 10^12.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U=uint64_t;
using namespace std;
vector<int> primes;
U rank_calls=0,visited=0;
U root(U x){U r=sqrt((long double)x);while((r+1)*(r+1)<=x)r++;while(r*r>x)r--;return r;}

// Simultaneous Eratosthenes prime counts at all t<=sqrt(x) and floor(x/i).
U rank2(U x){
    rank_calls++;
    int r=root(x);vector<unsigned> lo(r+1);vector<U> hi(r+1);
    for(int i=1;i<=r;i++){lo[i]=i-1;hi[i]=x/i-1;}
    for(int p:primes){
        if(p>r)break;
        U pp=U(p)*p,prev=lo[p-1];int stop=min<U>(r,x/pp),split=min(stop,r/p);
        for(int i=1;i<=split;i++)hi[i]-=hi[i*p]-prev;
        for(int i=split+1;i<=stop;i++)hi[i]-=lo[x/(U(i)*p)]-prev;
        for(int t=r;t>=int64_t(pp);t--)lo[t]-=lo[t/p]-prev;
    }
    U total=0; int i=0;
    for(int p:primes){if(p>r)break;total+=hi[p]-i;i++;}
    return total;
}

// Visit each n in (a,b], given the already exact number of semiprimes <=a.
void block(U a,U b,U rank,U expected){
    int len=b-a;vector<uint64_t> remaining(len);vector<uint8_t> omega(len);
    for(int i=0;i<len;i++)remaining[i]=a+i+1;
    for(int p:primes){
        if(U(p)*p>b)break;
        for(U n=(a/p+1)*p;n<=b;n+=p){
            int i=n-a-1;
            while(remaining[i]%p==0){omega[i]++;remaining[i]/=p;}
        }
    }
    for(int i=0;i<len;i++)if(omega[i]+int(remaining[i]>1)==2){
        rank++;U n=a+i+1;
        if(n%rank==0)cout<<"HIT "<<n<<" rank "<<rank<<'\n';
    }
    assert(rank==expected);visited+=len;
}

void cover(U a,U b,U sa,U sb){
    // Beyond 4, the quotient of a qualifying semiprime is itself prime.
    if(a>=4){
        U lower=(a+1+sb-1)/sb,upper=b/(sa?sa:1);
        assert(upper<primes.back());
        auto p=lower_bound(primes.begin(),primes.end(),lower);
        if(U(*p)>upper)return;
    }
    if(b-a<=600000){block(a,b,sa,sb);return;}
    U m=a+(b-a)/2,sm=rank2(m);
    cover(a,m,sa,sm);cover(m,b,sm,sb);
}

int main(int argc,char**argv){
    U cap=argc>1?strtoull(argv[1],nullptr,10):1000000000000ULL;
    U r=root(cap)+100;vector<bool> composite(r+1);
    for(int p=2;p<=r;p++)if(!composite[p]){primes.push_back(p);for(U j=U(p)*p;j<=r;j+=p)composite[j]=true;}
    if(argc>2){cout<<rank2(cap)<<endl;return 0;}
    U a=0,sa=0;
    for(U b=min<U>(cap,100000);;b=min(cap,2*b)){
        U sb=rank2(b);cover(a,b,sa,sb);
        cout<<"COVER "<<b<<" rank "<<sb<<" rank_calls "<<rank_calls<<" factored "<<visited<<endl;
        if(b==cap)break;
        a=b;sa=sb;
    }
}
