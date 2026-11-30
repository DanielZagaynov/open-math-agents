#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

// A finite row stores only its fully certified prefix. Columns at and after
// the last occurrence of its maximum may depend on later, unknown entries.
int main(int argc, char** argv) {
  unsigned limit = argc > 1 ? std::strtoul(argv[1], nullptr, 10) : 100000000u;
  std::vector<bool> composite(limit + 1);
  for (unsigned i = 2; i <= limit / i; ++i) {
    if (!composite[i]) for (unsigned j = i*i; j <= limit; j += i) composite[j] = true;
  }
  std::vector<unsigned> row;
  for (unsigned i = 2; i <= limit; ++i) if (!composite[i]) row.push_back(i);
  std::cout << "sieve_limit " << limit << " prime_count " << row.size() << "\n";
  std::vector<unsigned> stack, next;
  for (unsigned r = 0; !row.empty(); ++r) {
    if (r > 0 && row[0] != 1) {
      std::cout << "COUNTEREXAMPLE row " << r << " front " << row[0] << "\n";
      return 2;
    }
    unsigned max = *std::max_element(row.begin(),row.end());
    unsigned end = row.size()-1;
    while (row[end] != max) --end;
    std::cout << "row " << r << " width " << row.size() << " max " << max
              << " last_max_index " << end << "\n";
    // On an isolated binary tail, all 2-markers shift left one column,
    // with the front preserved until the last marker reaches it.
    if (r > 0 && max == 2) {
      bool isolated = true, binary = true;
      for (unsigned i=1;i<row.size();++i) {
        binary &= row[i] == 0 || row[i] == 2;
        if (i>1 && row[i] == 2 && row[i-1] == 2) isolated = false;
      }
      if (!binary) return 3;
      if (isolated) {
        std::cout << "last_certified_front " << r+end << "\n";
        return 0;
      }
    }
    next.assign(end,0);
    stack.clear();
    for (unsigned i=end+1; i-- > 0;) {
      while (!stack.empty() && row[stack.back()] < row[i]) stack.pop_back();
      if (i<end) {
        if (stack.empty()) return 4;
        next[i] = row[stack.back()]-row[i];
      }
      stack.push_back(i);
    }
    row.swap(next);
  }
}
