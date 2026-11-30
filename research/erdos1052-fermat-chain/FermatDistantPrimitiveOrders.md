# Distant prime factors at prescribed orders

Assume that the restricted unitary-perfect branch holds and that the binary component $2^a+1$ has a square factor, where $a=v_2(n)=16m$. The period sieve gives $y=1543489$ and $m=Et$, with $E=8039y=12408108071$. Every prime dividing $t$ is at least 331, and $8039\nmid t$. Write $\Omega(s)$ for the number of prime factors of $s$ counted with multiplicity, including $\Omega(1)=0$.

For every $s\mid t$, each row gives a prime $p$ dividing both $n$ and $2^a+1$. The exponent of $p$ in $n$ is one. The order is the multiplicative order of $-65536$ modulo $p$.

| Exact order | Strict lower bound for $p$ | Lean theorem |
| --- | --- | --- |
| $8039s$ | $10^{40\cdot4^{\Omega(s)}}$ | FermatPeriodDivisorFamily.period |
| $1543489s$ | $10^{162\cdot4^{\Omega(s)}}$ | FermatPartnerDivisorFamily.partner |
| $12408108071s$ | $10^{1577\cdot4^{\Omega(s)}}$ | FermatPrimitiveMultiplierGrowth.divisor |

For $s=t$, the third prime has full signed order $m$ and satisfies $192m\mid p-1$. For $s=1$, the three primes are distinct because their orders differ.

Let $\tau(t)$ be the number of positive divisors of $t$. At least $\tau(t)$ distinct binary primes exceed $10^{1577}$. At least $2\tau(t)$ exceed $10^{162}$. For the latter count, orders from the third row are divisible by 8039, while orders from the second row are coprime to 8039. Within each row distinct divisors $s$ give distinct orders. The two Lean endpoints are FermatPrimitiveDivisorCount.divisor_count and FermatPartnerDivisorCount.all. Their companion counting theorems restrict to divisors with $\Omega(s)\ge j$ and raise the exponent by $4^j$.

For the size argument, multiply $(p+1)/p$ over all ordinary primes below a cutoff. Every prime in this product supplied by the binary component survives in the denominator, since it occurs exactly once in $n$. If all ordinary divisors of a primitive cyclotomic component lie below the cutoff, this bounds the whole component after accounting for the possible prime dividing the index. Its lower bound follows from $65535^{\varphi(2d)}<\Phi_{2d}(65536)$. Each new prime divisor of $s$, counted with multiplicity, increases the totient by a factor of at least 330. Quadrupling the decimal exponent increases the denominator budget by a factor of at most 256. The index 8039 separately uses modular checks of the exponents at 65537 and 1543489.
