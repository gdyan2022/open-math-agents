# Twelve remaining partner periods

Let $a=v_2(n)=16m$ on the low branch and put $D=2^a+1$. The following twelve values of $e(192ek+1)$ suffice to decide whether $D$ has a square prime divisor. For each row set $y=192ek+1$. The condition is that at least one of the listed products $ey$ divides $m$. [Lean statement and runnable Boolean test](BinaryTwelvePeriods.lean)

| $e$ | $k$ | $y$ | $16ey$ |
|---:|---:|---:|---:|
| 1021 | 4 | 784129 | 12,809,531,344 |
| 2789 | 1 | 535489 | 23,895,661,136 |
| 3733 | 2 | 1433473 | 85,618,475,344 |
| 7529 | 1 | 1445569 | 174,139,024,016 |
| 8039 | 1 | 1543489 | 198,529,729,136 |
| 2851 | 10 | 5473921 | 249,698,380,336 |
| 7753 | 2 | 2977153 | 369,309,875,344 |
| 12323 | 1 | 2366017 | 466,502,839,856 |
| 38069 | 1 | 7309249 | 4,452,092,802,896 |
| 56543 | 1 | 10856257 | 9,821,525,432,816 |
| 68659 | 1 | 13182529 | 14,481,588,137,776 |
| 75029 | 1 | 14405569 | 17,293,366,984,016 |

The preceding test contains 42 pairs. For each of the 30 exclusions, the certificate lists every dyadic multiplier $s\in\{1,2,\ldots,2048\}$ (powers of two) for which $sy-1$ can be prime. It exhibits a proper factor at each unused multiplier. In the abundance inequality, each remaining multiplier contributes at most $2/(sy)$. Summing the contributions and comparing the resulting rational numbers contradicts the strict inequality required on the branch. Independent integer cross-multiplication gave the same 30 exclusions and 12 remaining pairs. [Weighted source bound](WeightedDyadicSourceBudget.md) · [Rational comparisons and factors](BinaryWeightedPeriodData.lean) · [42-pair starting point](BinaryPartnerFrontier.md)

Write $\Omega(m)$ for the number of prime factors of $m$, counting multiplicity. A square prime divisor of $D$ forces
$$
a\ \ge\ 12{,}809{,}531{,}344\cdot193^{\Omega(m)-2}.
$$
In fact $m=eyt$ for one row, $e$ and $y$ are prime, and each prime factor of $t$ is at least 193. Consequently, below **2,472,239,549,392**, the only possible exponents are the first eight entries in the last column. If $m$ is a product of two primes, then $t=1$ and the last column lists all possible exponents without any upper limit assumption. These are possibilities under the branch hypotheses. No example of a unitary perfect number realizing a row is known from this calculation. [Multiplier bound and sparse interval](BinaryRamifiedMultiplierSize.lean) · [Semiprime exponents](BinaryTwelvePeriods.lean)
