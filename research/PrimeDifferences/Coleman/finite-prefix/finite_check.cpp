#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <vector>

// Independent implementation: an odd-only sieve produces the first gap
// row directly. A Fenwick tree tracks the least later index for each upper
// interval of row values, independently of the monotone-stack algorithm.
int main(int argc,char** argv) {
  uint32_t limit=argc>1 ? std::strtoul(argv[1],nullptr,10) : 1000000000u;
  std::vector<bool> marked(limit/2+1);
  for (uint32_t p=3;p<=limit/p;p+=2) if (!marked[p/2]) {
    for (uint64_t m=uint64_t(p)*p; m<=limit; m+=2*p) marked[m/2]=true;
  }
  std::vector<uint32_t> values;
  uint32_t last=2;
  for (uint32_t p=3;p<=limit;p+=2) if (!marked[p/2]) {values.push_back(p-last);last=p;}
  std::vector<uint32_t> out;
  std::cout<<"sieve_limit "<<limit<<" prime_count "<<values.size()+1<<"\n";
  for (uint32_t r=1; !values.empty();++r) {
    if (values.front()!=1) return 2;
    uint32_t maximum=*std::max_element(values.begin(),values.end());
    uint32_t cutoff=values.size()-1;
    while (values[cutoff]!=maximum) --cutoff;
    std::cout<<"row "<<r<<" width "<<values.size()<<" max "<<maximum<<" last_max_index "<<cutoff<<"\n";
    if (maximum==2) {
      bool isolated=true;
      for (uint32_t i=1;i<values.size();++i) {
        if (values[i]!=0 && values[i]!=2) return 3;
        if (i>1 && values[i]==2 && values[i-1]==2) isolated=false;
      }
      if (isolated) {std::cout<<"last_certified_front "<<r+cutoff<<"\n";return 0;}
    }
    auto sentinel=std::numeric_limits<uint32_t>::max();
    std::vector<uint32_t> first(maximum+2,sentinel);
    out.resize(cutoff);
    for (uint32_t i=cutoff+1; i-- >0;) {
      uint32_t key=1+maximum-values[i];
      if (i<cutoff) {
        uint32_t next=sentinel;
        for (uint32_t k=key;k;k-=k&(-k)) next=std::min(next,first[k]);
        if (next==sentinel) return 4;
        out[i]=values[next]-values[i];
      }
      for (uint32_t k=key;k<first.size();k+=k&(-k)) first[k]=i;
    }
    values.swap(out);
  }
}
