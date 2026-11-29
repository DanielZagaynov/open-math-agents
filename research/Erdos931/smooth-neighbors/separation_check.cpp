#include <algorithm>
#include <cassert>
#include <cstdio>
#include <set>
#include <vector>
using namespace std;

// Luca & Najman, corrected Corollary 6. If d = n2-n1 <= 98 then
// every prime of n2+j (1 <= j <= 3) divides d+j-i for some 1<=i<=k1.
// These differences are positive and at most 100. Thus n2+1 occurs in
// the exhaustive list of 100-smooth triple starts.
constexpr int MAX_START = 407498958;
constexpr int LIMIT = MAX_START+3;
constexpr int MAX_D = 98;
constexpr int primes[] = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,
                           47,53,59,61,67,71,73,79,83,89,97};
vector<bool> smooth(LIMIT);
void generate(int first, int n) {
    smooth[n]=true;
    for (int i=first;i<25 && n<=(LIMIT-1)/primes[i];++i)
        generate(i,n*primes[i]);
}
using Factors = set<int>;
Factors factors(int n) {
    Factors result;
    for (int p=2;p<=n/p;++p) if (n%p==0) {
        result.insert(p);
        do { n/=p; } while (n%p==0);
    }
    if (n>1) result.insert(n);
    return result;
}
int main() {
    generate(0,1);
    int triples=0;
    long long hits=0, bad=0, with_large_prime=0;
    for (int b=1;b<=MAX_START;++b) {
        if (!smooth[b] || !smooth[b+1] || !smooth[b+2]) continue;
        ++triples;
        // For this b, cache the factor sets of all potentially used
        // terms, including b-1-MAX_D for the intervening-prime check.
        int low=max(0,b-1-MAX_D), high=b+MAX_D-1;
        vector<Factors> fac;
        for (int t=low;t<=high;++t) fac.push_back(factors(t));
        vector<Factors> right(MAX_D+1);
        for (int k2=1;k2<=MAX_D;++k2) {
            right[k2]=right[k2-1];
            auto &f=fac[b+k2-1-low];
            right[k2].insert(f.begin(),f.end());
        }
        for (int d=3;d<=min(MAX_D,b-1);++d) {
            int a=b-d;
            bool has_prime=false;
            for (int t=a-1;t<=b-1;++t) {
                auto &f=fac[t-low];
                if (f.size()==1 && *f.begin()==t) { has_prime=true; break; }
            }
            Factors left;
            for (int k1=1;k1<=d;++k1) {
                auto &f=fac[a+k1-1-low];
                left.insert(f.begin(),f.end());
                for (int k2=3;k2<=k1;++k2) if (left==right[k2]) {
                    ++hits;
                    if (*left.rbegin()>97) ++with_large_prime;
                    if (!has_prime) {
                        ++bad;
                        printf("COUNTEREXAMPLE: n1=%d n2=%d k1=%d k2=%d\n",a-1,b-1,k1,k2);
                    }
                }
            }
        }
    }
    printf("d<=%d triple_starts=%d equal_support_pairs=%lld shared_prime_above_97=%lld counterexamples=%lld\n",
           MAX_D,triples,hits,with_large_prime,bad);
    assert(bad==0);
}
