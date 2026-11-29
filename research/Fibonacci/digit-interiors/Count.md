# An explicit bound for the number of qualifying Fibonacci values

Use the notation of the [finiteness proof](README.md). The same argument gives a uniform estimate in terms of the base $b$. Put $h=\lceil\log_2 b\rceil$ and $C=\exp(4\cdot 30^{15})$. The number of distinct qualifying values, including zero, is at most

$$
b^2+62h\,b(b-1)C.
$$

To see this, fix the two digits and the labels of the minimal vanishing subsum containing $T$. There are at most 31 choices of a nonempty subset of the other five labels. After dividing by $-T$, separate the fixed nonzero coefficient of each coordinate from its variable part. In each coordinate the variable part is $b^{-t}$ times one of $\alpha^n,\beta^n,\alpha^m,\beta^m,1$. The resulting vector belongs to the image of a homomorphism from $\mathbb Z^3$ into $(K^\times)^k$, with the three exponents $n,m,t$. This group has rank at most three.

For $2\le k\le5$, the bound of Evertse, Schlickewei and Schmidt for a nondegenerate unit equation in $k$ terms in a group of rank $r$ is $\exp((6k)^{3k}(r+1))\le C$. For $k=1$ the normalized equation has a unique solution. Each resulting vector determines the ratio of any fixed label to $-T$ and therefore determines $t$ by its absolute norm. At most $31b(b-1)C$ digit lengths occur among solutions with at least three digits. [Evertse–Schlickewei–Schmidt, Theorem 1.1 and equation (1.2)](https://arxiv.org/pdf/math/0409604#page=2)

At most $2h$ Fibonacci values have any fixed positive digit length. Indeed, $F_{j+2}\ge2F_j$ for $j\ge1$. If $F_j$ is the first positive Fibonacci value of that length, then $F_{j+2h}\ge bF_j$ has greater length. The values with fewer than three digits contribute at most $b^2$ more. This gives the stated estimate, which bounds the count and leaves the largest solution undetermined.
