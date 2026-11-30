// Check every n! for a factorization of width <= 6, 2 <= n <= bound.
// Compile with c++ -O3 -std=c++20 sieve.cpp -o sieve
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>

using Word = std::uint64_t;
constexpr unsigned WIDTH = 6;
constexpr unsigned PATTERNS = (1u << WIDTH) - 1;
constexpr Word ALL = (Word{1} << PATTERNS) - 1;

bool prime(unsigned n) {
    if (n < 2) return false;
    for (unsigned d = 2; Word{d} * d <= n; ++d)
        if (n % d == 0) return false;
    return true;
}

int main(int argc, char** argv) {
    unsigned bound = argc > 1 ? std::stoul(argv[1]) : 1000000;
    if (bound < 100 || bound > 10000000) return 2;
    std::vector<Word> possible(bound + 1, ALL);
    unsigned p = bound;
    for (unsigned round = 1; round <= 125; ++round) {
        do { ++p; } while (!prime(p));
        std::vector<Word> image(p);
        Word active = 0;
        for (unsigned n = 101; n <= bound; ++n) active |= possible[n];
        if (!active) break;
        // A pattern code s=1..63 has positive offsets i+1 for each set bit i.
        // The least factor x is always present and is excluded from this code.
        // Every active residue is computed even if some predecessors are inactive.
        std::vector<unsigned> masks;
        Word submasks = active;
        for (unsigned s = PATTERNS; s; --s) {
            if (!(submasks & (Word{1} << (s - 1)))) continue;
            unsigned parent = s & (s - 1);
            if (parent) submasks |= Word{1} << (parent - 1);
        }
        for (unsigned s=1; s<=PATTERNS; ++s)
            if (submasks & (Word{1} << (s-1))) masks.push_back(s);
        std::vector<unsigned> product(PATTERNS + 1);
        for (unsigned x = 0; x < p; ++x) {
            product[0] = x;
            for (unsigned s : masks) {
                unsigned offset = 1 + std::countr_zero(s);
                auto r = Word{product[s & (s-1)]} * (x + offset) % p;
                product[s] = static_cast<unsigned>(r);
                image[r] |= Word{1} << (s-1);
            }
        }
        Word factorial = 1;
        unsigned indices = 0, pairs = 0;
        for (unsigned n = 1; n <= bound; ++n) {
            factorial = factorial * n % p;
            if (n <= 100) continue; // verified exactly by exact_small.py
            possible[n] &= image[factorial];
            indices += possible[n] != 0;
            pairs += std::popcount(possible[n]);
        }
        std::cout << round << " " << p << " " << indices << " " << pairs << std::endl;
    }
    for (unsigned n=101; n<=bound; ++n) {
        if (possible[n]) {
            std::cerr << "unresolved n: " << n << " masks " << possible[n] << "\n";
            return 1;
        }
    }
    std::cout << "Excluded every n in [101," << bound << "] at width <= " << WIDTH << ".\n";
}
