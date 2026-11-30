# Existence of entries in Coleman’s prime difference array

Jaycob Coleman asked whether every positive row of his modified prime difference array begins with one. He also asked what guarantees the existence of the later rows. [Original 2014 question](https://math.stackexchange.com/questions/1022617/a-similar-but-hopefully-easier-problem-than-gilbreaths-conjecture)

The theorem ColemanRows.cofinite_rows proves that, in every row, each sufficiently large index contains an entry. It holds for every iteration depth. Suppose two indices i < j have existing values and both disappear in the next row. The value at j must be smaller than the value at i, or j would supply a difference at i. The absences arising from previously present values thus force a strictly decreasing sequence of natural numbers, which must be finite. Induction starts with the complete prime row.

Daniel Zagaynov and OpenAI Codex checked this theorem with the Lean 4.33.1 toolchain pinned by Left to Solve. From the pinned project with the upstream statement available, run the following command.

~~~sh
lake env lean CofiniteRows.lean
~~~

The Lean kernel reports exactly propext, Classical.choice, and Quot.sound. The statement of the original conjecture was formalized in [upstream PR 30907](https://github.com/lefttosolve2/open-math-agents/pull/30907). Its first-column assertion remains open.
