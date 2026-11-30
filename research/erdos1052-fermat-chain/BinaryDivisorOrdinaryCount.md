# Counting ordinary primes from divisors of the low binary multiplier

Write $a=v_2(n)=16m$, $D=2^a+1$, and let $j$ count the ordinary odd prime divisors of $n$. Assume the low 7933/19423 branch recorded in `FermatK4MultiplierWindow.Branch n y m`, with repeated odd primes 65537 and $y$. Also assume $y\ne65537$, $a\ge48$ and that the exponents of both repeated odd primes are even. Then

$$
  j\ge \tau(m)+11,\qquad
  j\ge \tau(m)+12\quad\text{if }m\text{ is not a square}.
$$

Here $\tau(m)$ counts the positive divisors of $m$. Both bounds allow repeated factors in $m$ and in $D$. The formal statements are `FermatDivisorOrdinaryCount.count` and `.nonsquare`. [Lean proof](BinaryDivisorOrdinaryCount.lean)

Each divisor of $m$ yields a distinct prime factor of $D$, distinguished by the multiplicative order of 65536. No ordinary prime in the ten-prime core divides $D$. Let $B$ consist of the ordinary prime factors of $D$, and let $R$ contain the remaining ordinary primes outside the core. Then $j=10+|B|+|R|$, while the only additional possible prime factors of $D$ are 65537 and $y$. [Primitive divisors and valuation bound](BinaryPrimitiveLayers.lean)

Let $q<r$ be the first two ordinary primes outside the core. The known bounds give $q\le177481$ and $r\le2500000$. If $q\mid D$, its residue modulo 32 forces $q=2y-1$. If $r\mid D$, then $r=2y-1$ or $r=2q-1$ with $q=2y-1$. The 425-pair period window applies to every prime divisor $x\ne65537$ of $D$ between 40423 and 16999999. Among these window values, none at most 2500000 is $2x-1$ or $4x-3$ for another window value $x$. Consequently at least one of $q,r$ lies in $R$. Both lie in $R$ when $y\mid D$. [Candidate theorem](TwelfthOrdinaryChoices.lean) · [Full period window](BinaryPartnerPeriodWindow.lean)

A further prime distinct from $q,r$ lies in $R$. Otherwise its two-adic contribution would be at most 42, although the valuation balance gives $14a\le555+15\sum_{p\in R}v_2(p+1)$ and the known multiplier bound gives $a\ge3088$. Therefore $|R|\ge2$, or $|R|\ge3$ when $y\mid D$. This proves the first inequality. Both $j$ and $\tau(m)$ are even when $m$ is nonsquare, which gives the second. [Primitive-divisor count and remainder mass](BinaryPrimitiveLayers.lean)
