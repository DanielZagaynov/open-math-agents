#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>
using namespace std;
// Luca & Najman, "On the largest prime factor of x^2-1", corrected
// author version, Corollary 6: no 100-smooth triple starts above this.
constexpr int MAX_START = 407498958;
constexpr int LIMIT = MAX_START + 3;
constexpr int primes[] = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,
                           47,53,59,61,67,71,73,79,83,89,97};
vector<bool> smooth(LIMIT);
size_t count_smooth;
void generate(int first, int n) {
    smooth[n] = true;
    ++count_smooth;
    for (int i = first; i < 25 && n <= (LIMIT-1)/primes[i]; ++i)
        generate(i, n*primes[i]);
}
uint32_t support(int n) {
    uint32_t result = 0;
    for (int i=0;i<25;++i) if (n%primes[i]==0) result |= 1u<<i;
    return result;
}
bool prime(int n) {
    if (n<2) return false;
    for (int p=2;p<=n/p;++p) if (n%p==0) return false;
    return true;
}
struct Block {int start, finish; uint32_t mask;};
int main() {
    generate(0,1);
    vector<Block> blocks;
    int triples=0;
    for (int n=1;n<=MAX_START;++n)
        if (smooth[n] && smooth[n+1] && smooth[n+2]) {
            ++triples;
            uint32_t mask=support(n)|support(n+1);
            for (int end=n+2;end<LIMIT && smooth[end];++end) {
                mask |= support(end);
                blocks.push_back({n,end,mask});
            }
        }
    // Any block of length >=3 ends at most MAX_START+2 since its
    // last three values form another smooth triple. Every possible
    // ordered block pair is therefore present.
    long long same=0, bad=0;
    for (const Block &a:blocks) for (const Block &b:blocks) {
        if (a.finish>=b.start || a.finish-a.start<b.finish-b.start ||
            a.mask!=b.mask) continue;
        ++same;
        int p=a.start-1;
        while (p<=b.start-1 && !prime(p)) ++p;
        if (p>b.start-1) {
            ++bad; printf("COUNTEREXAMPLE: %d %d %d %d\n",
                          a.start,a.finish,b.start,b.finish);
        }
    }
    printf("smooth=%zu triple_starts=%d blocks=%zu same_support_ordered_pairs=%lld counterexamples=%lld\n",
           count_smooth,triples,blocks.size(),same,bad);
    assert(bad==0);
}
