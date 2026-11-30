# The greedy recurrence A334052 is defined for every index

Daniel Zagaynov, with Codex

The variant of Van Eck’s sequence in [OEIS A334052](https://oeis.org/A334052) is eventually periodic. With one-based indices, a period of the tail beginning at index 868 is 142668. In particular, the sequence always has a next term. The period stated here need not be minimal.

Write the initial terms as a(1)=1, a(2)=0, and a(3)=1. For j≥3, the next term a(j+1) is the least positive offset d such that a(j) is the sum of a contiguous block beginning at j-d and ending before j. The following finite computations and induction give the result.

* Every step generating the first 155724 terms succeeds.
* For every i from 868 through 13056 inclusive, a(i)=a(i+142668).
* The largest value among a(13057), …, a(155724) is 12188.

The included [C++17 verifier](verify.cpp) reproduces all three assertions from the initial terms. It uses prefix sums P(i)=a(1)+…+a(i), with P(0)=0. While deciding the transition at j, it stores precisely the values P(0), …, P(j-1). It tries starting positions s=j-1, …, 1 in decreasing order. A match occurs when P(s-1)+a(j) is one of those stored values. For j≥3 the current term is positive, so any matching prefix sum is attained after s-1. Its index is at most j-1. Thus the first match returns exactly the prescribed minimum offset j-s. Hashing implements set membership with exact integer equality.

Now compare the steps immediately after j=13056 and j+142668=155724. The last 12189 terms at those indices agree. The first step on the earlier copy chose d=a(j+1)≤12188. Its witness only uses positions between j-d and j, and each candidate at a smaller offset can be tested using the same positions. The identical window on the later copy therefore chooses exactly d as well. This extends the equality and preserves the window length. Continue through the finite block from 13057 through 155724. All offsets in it are at most 12188, so the entire block repeats, and the same argument applies indefinitely. Combining this induction with the finite window equality gives the asserted period beginning at 868.

Compile and run with a C++17 compiler.

```sh
c++ -O2 -std=c++17 verify.cpp -o verify
./verify
```

The program prints the first matching index, split, period, maximum offset, and last index. It exits with a failure code if an offset is absent or the checks fail.
