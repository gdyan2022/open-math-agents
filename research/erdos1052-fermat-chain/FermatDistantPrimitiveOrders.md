# Distant prime factors at prescribed orders

Assume that the restricted unitary-perfect branch holds and that the binary component $2^a+1$ has a square factor, where $a=v_2(n)=16m$. The period sieve gives $y=1543489$ and $m=Et$, with $E=8039y=12408108071$. Every prime dividing $t$ is at least 331, and $8039\nmid t$. Write $\Omega(s)$ for the number of prime factors of $s$ counted with multiplicity, including $\Omega(1)=0$.

For every $s\mid t$, each row gives a prime $p$ dividing both $n$ and $2^a+1$. The exponent of $p$ in $n$ is one. The order is the multiplicative order of $-65536$ modulo $p$.

| Exact order | Strict lower bound for $p$ | Lean theorem |
| --- | --- | --- |
| $8039s$ | $10^{40\cdot4^{\Omega(s)}}$ | FermatPeriodDivisorFamily.period |
| $1543489s$ | $10^{167\cdot4^{\Omega(s)}}$ | FermatSevenDivisorFamily.both |
| $12408108071s$ | $10^{1648\cdot4^{\Omega(s)}}$ | FermatSevenDivisorFamily.both |

For $s=t$, the third prime has full signed order $m$ and satisfies $192m\mid p-1$. For $s=1$, the three primes are distinct because their orders differ.

Let $\tau(t)$ be the number of positive divisors of $t$. At least $\tau(t)$ distinct binary primes exceed $10^{1648}$. At least $2\tau(t)$ exceed $10^{167}$. For the latter count, orders from the third row are divisible by 8039, while orders from the second row are coprime to 8039. Within each row distinct divisors $s$ give distinct orders. FermatSevenDivisorCount.all proves both counts. Its companion counting theorem restricts to divisors with $\Omega(s)\ge j$ and raises the exponent by $4^j$.

Every composite divisor $s$ of $t$ supplies a prime of exact signed order $s$ exceeding $10^{81\cdot4^{\Omega(s)-2}}$. This uses the lower bound 331 for each prime factor, including repeated ones. FermatCompositeExtraIndex.divisor proves this fourth family.

For the size argument, multiply $(p+1)/p$ over all ordinary primes below a cutoff. Every prime in this product supplied by the binary component survives in the denominator, since it occurs exactly once in $n$. If all ordinary divisors of a primitive cyclotomic component lie below the cutoff, this bounds the whole component after accounting for the possible prime dividing the index. Its lower bound follows from $65535^{\varphi(2d)}<\Phi_{2d}(65536)$. Each new prime divisor of $s$, counted with multiplicity, increases the totient by a factor of at least 330. Quadrupling the decimal exponent increases the denominator budget by a factor of at most 256. The index 8039 separately uses modular checks of the exponents at 65537 and 1543489.

The sieve groups six candidate exponents at a time. For a fixed exponent at 65537, it groups two adjacent exponents at 1543489 with three successive dyadic exponents of the required parity. Exactly one candidate in each group is divisible by 7. The sieve keeps the prime 7 separately. FermatSmoothSevenGrid.shrink proves coverage, and FermatSmoothSevenBounds gives the two base cutoffs.

The repeated components give additional primes. Write $h_z$ and $h_y$ for the odd parts of $v_{65537}(n)$ and $v_{1543489}(n)$ respectively. Each of the $\tau(h_z)$ cyclotomic blocks of the 65537 component has a prime above $10^{40}$. Each of the $\tau(h_y)$ blocks of the 1543489 component has a prime above $10^{75}$. Two different blocks in one component have disjoint prime factors because the odd half of the component is squarefree. Prime factors from the three different components are disjoint by the unitary-perfect equation and their valuation one in $n$. In all, at least $2\tau(t)+\tau(h_y)+\tau(h_z)$ ordinary primes exceed $10^{40}$, and at least $2\tau(t)+\tau(h_y)$ exceed $10^{75}$. FermatDistantRepeatedLayers.row and FermatDistantSourceCounts.counts give the proofs.
