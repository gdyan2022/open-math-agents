# Five remaining binary periods on the low branch

Let $n$ satisfy the eight hypotheses of the low branch, with $a=v_2(n)=16m$ and $D=2^a+1$. Then $D$ has a square prime divisor if and only if $m$ is divisible by at least one of the five products $ey$ below. Each pair gives a necessary candidate for a unitary perfect number. [Formal equivalence](BinaryFivePeriods.lean)

| Period $e$ | Partner $y$ | $16ey$ |
|---:|---:|---:|
| 1021 | 784129 | 12,809,531,344 |
| 3733 | 1433473 | 85,618,475,344 |
| 7529 | 1445569 | 174,139,024,016 |
| 8039 | 1543489 | 198,529,729,136 |
| 2851 | 5473921 | 249,698,380,336 |

Starting with twelve candidates, six are excluded by bounding the contribution from ordinary primes that supply the repeated partner. The exact product over the 43 options and four named primes gives an upper bound of $7/1000$ for the normalized contribution outside the twelve dyadic scales. At each remaining scale $s$, the first possible odd prime supplying $sy-1$ has the form $k(sy-1)-1$. Lower bounds on $k$ reduce the corresponding contribution. The six exclusions follow by exact rational comparisons. [Previous twelve candidates](BinaryTwelvePeriods.md) · [Predecessor estimate](DyadicPredecessorThresholds.md) · [Tail estimate](BinarySharpDyadicTail.lean) · [Six exclusions and their factors](BinarySixPeriods.lean)

For $e=12323$ the putative partner is $y=2366017$. Only the scale 2 can give a prime, which forces $4732033$ to divide $n$ to exponent one. Its abundance factor $1+1/4732033$ gives a sharper upper bound for the product over the 43 canonical options present in $n$. The predecessor bound also provides a lower bound of $10000199820824/10^{13}$ for this product. The proof uses 14 membership decisions, together with divisibility and the uniqueness of the odd supplier of an ordinary prime, to exclude every possible product in this interval. [Forced prime and finite case proof](BinaryFivePeriods.lean)

In particular, all exponents $a<2,472,239,549,392$ other than the five displayed values have squarefree $D$ on this branch. A multiplier with any prime factor beyond $e$ and $y$ is at least $193ey$. [Multiplier lower bound](BinaryRamifiedMultiplierSize.lean)
