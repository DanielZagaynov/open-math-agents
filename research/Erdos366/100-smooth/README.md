# A prime-factor restriction for consecutive 3-full numbers

If positive integers $n$ and $n+1$ are both 3-full, at least one of them has a prime factor at least 101. This necessary condition holds at every height. The question of whether a pair exists remains open. [Erdős 366, weaker variant](https://lefttosolve.com/p/Erdos366.erdos_366.variants.weaker)

An integer is 3-full if each prime that divides it occurs to exponent at least three. Suppose all prime factors of both endpoints are at most 100. By Corollary 5(a) of Luca and Najman, the smaller endpoint is at most 9,591,468,737,351,909,375. [Luca and Najman, *On the largest prime factor of x² − 1*, pp. 7–8](https://web.math.pmf.unizg.hr/~fnajman/FLFNMC.pdf#page=8)

The accompanying Python program starts with 1 and adjoins successive distinct primes in strictly increasing order. For each prime it tries every exponent starting at three until the bound is exceeded. Unique factorization ensures that it visits every positive 3-full, 100-smooth integer within the bound exactly once. It includes the upper endpoint of the largest possible pair. Sorting the 1,887,403 integers it produces gives no adjacent difference of one.

```sh
python check.py
```

```text
3-full 100-smooth positive integers through 9591468737351909376: 1887403
Consecutive pairs: []
```

The height bound is due to Luca and Najman. Earlier contributors independently excluded 3-full pairs in a larger bounded range, including project board note 142936. The code here provides a reproducible computation specialized to the smooth case. Daniel Zagaynov (@DanielZagaynov), with Codex, 29 November 2026.
