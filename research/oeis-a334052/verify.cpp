#include <algorithm>
#include <cstdint>
#include <cstdio>
#include <vector>
#include <unordered_set>
int main() {
    constexpr int stop = 155724;
    std::vector<int> a{0,1,0,1};
    std::vector<std::int64_t> ps{0,1,1,2};
    std::unordered_set<std::int64_t> seen{0,1};
    for(int j=3;j<stop;++j) {
        seen.insert(ps[j-1]);
        int s = j-1;
        while (s>=1 && !seen.count(ps[s-1]+a[j])) --s;
        if (!s) {std::fprintf(stderr,"no offset at %d\n",j); return 1;}
        a.push_back(j-s);
        ps.push_back(ps[j]+a.back());
    }
    constexpr int split = 13056;
    constexpr int period = stop-split;
    const int bound = *std::max_element(a.begin()+split+1,a.end());
    int first=split;
    while(first>0 && a[first]==a[first+period]) --first;
    ++first;
    if(bound!=12188 || first!=868 || split-first+1<bound+1) return 2;
    static_assert(period == 2 * 2 * 3 * 3 * 3 * 1321);
    for (int divisor = 2; divisor * divisor <= 1321; ++divisor) {
        if (1321 % divisor == 0) return 3;
    }
    if (a[868] != 6 || a[868 + period/2] != 295 ||
        a[868 + period/3] != 12 || a[868 + period/1321] != 11) return 4;
    if (a[867] != 19 || a[867 + period] != 40) return 5;
    std::printf("first matching index %d; split %d; period %d; maximum offset %d; last index %d\n",first,split,period,bound,stop);
}
