#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using Small = std::uint64_t;
using Wide = __uint128_t;

constexpr Wide bound = Wide(10000000000ULL) * 10000000000ULL;
constexpr Small max_prime = 100000;

std::vector<unsigned> primes_up_to(unsigned limit) {
    std::vector<bool> prime(limit + 1, true);
    std::vector<unsigned> result;
    for (unsigned p = 2; p <= limit; ++p) {
        if (!prime[p]) continue;
        result.push_back(p);
        if (p <= limit / p)
            for (unsigned m = p*p; m <= limit; m += p) prime[m] = false;
    }
    return result;
}

void enumerate(Wide n, std::size_t first, const std::vector<unsigned>& primes,
               std::vector<Wide>& values) {
    values.push_back(n);
    for (std::size_t j = first; j < primes.size(); ++j) {
        const Wide p = primes[j];
        const Wide first_power = p*p*p*p;
        if (first_power > bound / n) break;
        for (Wide value = n*first_power; value <= bound; value *= p)
            enumerate(value, j+1, primes, values);
    }
}

Wide gcd(Wide x, Wide y) {
    while (y != 0) {
        const Wide remainder = x % y;
        x = y;
        y = remainder;
    }
    return x;
}

struct Counts {
    Small sum_hits = 0;
    Small difference_hits = 0;
};

Counts check_triples(const std::vector<Wide>& values, Wide limit) {
    // Divide each number by 16 for the storage and lookup operations. Both
    // floor(limit/16) and twice that quotient plus one fit in 64 bits.
    if (limit > bound) throw std::runtime_error("limit too large");
    const Small max_even_quotient = static_cast<Small>(limit / 16);
    std::array<std::vector<Small>, 16> odd;
    std::unordered_set<Small> even;
    constexpr Small mask = (Small(1)<<25)-1;
    std::vector<bool> residue_seen(mask+1, false);
    for (Wide n : values) {
        if (n == 0 || n > limit) throw std::runtime_error("input out of range");
        const auto r = static_cast<unsigned>(n % 16);
        const auto q = static_cast<Small>(n / 16);
        if (r % 2 == 1) odd[r].push_back(q);
        else if (r == 0) {
            even.insert(q);
            residue_seen[q & mask] = true;
        } else throw std::runtime_error("even member is not divisible by 16");
    }
    const auto present = [&](Small q) {
        return residue_seen[q & mask] && even.count(q);
    };
    for (auto& bucket : odd) std::sort(bucket.begin(), bucket.end());
    Counts counts;
    for (unsigned r = 1; r < 16; r+=2) {
        const auto& same = odd[r];
        for (std::size_t j = 0; j < same.size(); ++j) {
            const Small q = same[j];
            for (std::size_t i = 0; i < j; ++i) {
                const Small d = q-same[i];
                if (present(d) && gcd(Wide(16)*q+r, Wide(16)*same[i]+r)==1)
                    ++counts.difference_hits;
            }
        }
        const unsigned other = 16-r;
        if (r >= other) continue;
        for (Small q : same) {
            for (Small t : odd[other]) {
                const Small s = q+t+1;
                if (s > max_even_quotient) break;
                if (present(s) && gcd(Wide(16)*q+r, Wide(16)*t+other)==1)
                    ++counts.sum_hits;
            }
        }
    }
    return counts;
}

int main() {
    const auto control = check_triples({1,5,9,11,16,17,39,48},48);
    if (control.sum_hits!=1 || control.difference_hits!=1)
        throw std::runtime_error("synthetic sum/difference/gcd control failed");
    const auto primes = primes_up_to(max_prime);
    std::vector<Wide> values;
    enumerate(1,0,primes,values);
    std::sort(values.begin(), values.end());
    if (std::adjacent_find(values.begin(),values.end())!=values.end())
        throw std::runtime_error("duplicate value generated");
    const auto previously_counted = std::upper_bound(values.begin(), values.end(),
                                                     Wide(1000000000000000000ULL));
    if (previously_counted-values.begin()!=246653)
        throw std::runtime_error("mismatch with the published count through 10^18");
    const auto odds = std::count_if(values.begin(),values.end(),[](Wide n){return n%2==1;});
    std::cout << "4-full positives through 10^20: " << values.size() << " ("
              << odds << " odd, " << values.size()-odds << " even)" << std::endl;
    const auto counts = check_triples(values,bound);
    std::cout << "Coprime hits with odd c: " << counts.difference_hits
              << "\nCoprime hits with even c: " << counts.sum_hits << '\n';
    return counts.sum_hits || counts.difference_hits;
}
