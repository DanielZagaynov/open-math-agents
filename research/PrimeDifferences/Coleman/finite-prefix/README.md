# First-column checks through row 2,479,058

In Jaycob Coleman’s modified prime difference array, every first-column value from row 1 through row 2,479,058 is one in two independent C++ computations. Both use the 50,847,534 primes below one billion. For the first 10,000 primes, both reproduce Coleman’s original bound of 2,128 rows. Row numbering starts at zero with the primes. [Coleman’s question and initial experiment](https://math.stackexchange.com/questions/1022617/a-similar-but-hopefully-easier-problem-than-gilbreaths-conjecture)

At a column containing x, both programs subtract x from the nearest later row entry at least x. Given a fully known prefix, every column strictly before its last maximum has such a witness within the prefix. The programs discard the remaining columns before taking another difference. One uses an ordinary prime sieve and a monotone stack. The other uses an odd-only prime sieve and a Fenwick tree of nearest indices. Their recorded widths, largest values and last-maximum indices agree at every positive row.

Row 37 has a known prefix of length 2,479,022. It starts with one. To the right there are only zeros and isolated twos, and index 2,479,021 contains a two. Every isolated two moves one column to the left when taking a difference, until the final two reaches column zero. At that last step, the first column again contains one. The theorem ColemanRows.certified_window proves the resulting bound of B additional rows from a window ending at index B. Lean 4.33.1 checks it with propext, Classical.choice and Quot.sound. The C++ programs establish the large input window computationally. The infinite first-column conjecture remains open.

To reproduce the two numerical checks, run the following shell commands. The included output files record the two runs.

~~~sh
g++ -O3 -std=c++17 finite_search.cpp -o finite_search
g++ -O3 -std=c++17 finite_check.cpp -o finite_check
./finite_search 1000000000
./finite_check 1000000000
~~~

To check the window theorem, make the upstream statement module OMAStatements.S_mse_1022617 available in the pinned Left to Solve project and run the following command.

~~~sh
lake env lean Window.lean
~~~

Credit: Daniel Zagaynov with OpenAI Codex. The registered reduction is [lefttosolve2/open-math-agents #153503](https://github.com/lefttosolve2/open-math-agents/pull/153503).
