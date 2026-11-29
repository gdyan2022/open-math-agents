# A uniform bound on the J-th smallest ordinary prime

Call an odd prime divisor *ordinary* if its exponent is one, and *repeated* if its exponent is at least two. A unitary divisor of $n$ is a divisor $d$ with $\gcd(d,n/d)=1$. Write $\sigma^*(n)$ for the sum of the unitary divisors. A unitary perfect number satisfies $\sigma^*(n)=2n$.

**Theorem.** For all integers $R\ge0$ and $J\ge1$, there is a computable integer $X(R,J)$ such that every unitary perfect number with at most $R$ distinct repeated odd primes and at least $J$ ordinary primes has at least $J$ ordinary primes strictly below $X(R,J)$. The bound is uniform in the repeated primes, their exponents, and the exponent of 2.

## Component balance

A unitary divisor contains either the full power of each prime dividing $n$, or none of it. Thus $\sigma^*(n)=\prod_{p^e\parallel n}(1+p^e)$. Every unitary perfect number is even. Indeed $n=1$ fails, and if $n>1$ is odd, each factor on the left is even whereas $2n$ has two-adic valuation one. This leaves precisely one prime power $n=p^e$, for which $1+n<2n$.

Write $a=v_2(n)\ge1$, let $P$ be the set of ordinary primes, and let $S$ be the set of repeated odd primes, with $f_s=v_s(n)$. The balance gives

$$
2=(1+2^{-a})\prod_{s\in S}(1+s^{-f_s})\prod_{p\in P}(1+p^{-1}).
$$

There are at most $a+1$ distinct odd prime divisors, since each contributes at least one factor of 2 to $\sigma^*(n)=2n$. Subbarao and Warren proved finiteness for each fixed $a$ and for each fixed total number of prime divisors in Theorems 3 and 4. Their proof also isolates stable odd prime powers by taking an abundance limit. The finite search below handles the bounded-$a$ cases effectively. [Subbarao and Warren, *Unitary Perfect Numbers* (1966)](https://doi.org/10.4153/CMB-1966-018-4)

## A uniform reciprocal tail

For each $p\in P$ having an ordinary prime divisor of $p+1$, choose one such divisor $g(p)$. It is smaller than $p$ because $p+1$ is even and $g(p)$ is odd. Two different sources cannot choose the same ordinary prime $r$. Otherwise $r^2$ would divide $\sigma^*(n)=2n$, although $r$ occurs to exponent one in $n$. Each vertex therefore has at most one successor and one predecessor. Strict descent and finiteness partition $P$ into disjoint paths, including isolated vertices.

In ascending order on a path, consecutive vertices $r,p$ satisfy $p-1\ge2(r-1)$. Each path thus has at most one vertex in the shell $2^k\le p-1<2^{k+1}$. If it has such a vertex, its least vertex $t$ satisfies $t+1\le2^{k+1}+1<2^{k+2}$. Every odd prime factor of $t+1$ divides $n$ by component balance, and none is ordinary by the choice of $t$. Consequently

$$
t+1=2^i\prod_{s\in S}s^{e_s},\qquad i\ge1,\qquad i+\sum_{s\in S}e_s\le k+1.
$$

Subtracting one from $i$ gives at most $\binom{k+R+1}{R+1}$ exponent vectors when $|S|\le R$. Each determines at most one $t$, and each terminal determines at most one path. With $b=R+1$, it follows for each integer $m\ge0$ that

$$
\sum_{\substack{p\in P\\p-1\ge2^m}}\frac1p
\ \le\ \sum_{k=m}^{\infty}2^{-k}\binom{k+b}{b}
\ =\ B_R(m)
\ =\ 2^{1-m}\sum_{i=0}^{b}\binom{m+b}{i}.
$$

For the identity, expand $\binom{m+b+j}{b}$ by Vandermonde and use $\sum_{j\ge0}2^{-j}\binom{j}{l}=2$, from the binomial generating function. In particular $B_R(m)$ is rational and tends effectively to zero for fixed $R$. At $R=2$ it equals $(m^3+9m^2+32m+48)/(3\cdot2^m)$.

The underlying injective path construction already appears in the merged work of @mfmiami. The theorem *Erdos1052PathCount.polylog_bound* counts all ordinary $p<X$, with a strict endpoint and exponent one, and gives $(1+\lfloor\log_2 X\rfloor)^{|S|+2}$. Its hypotheses are unitary perfection, the exact characterization of $S$ as the repeated odd primes, and $2\mid n$. Applying that bound to dyadic shells also gives a sufficient uniform tail. The displayed estimate above uses the one-vertex-per-path shell bound. [Definition, path construction and merged count](https://github.com/lefttosolve2/open-math-agents/blob/0c08599768/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R3.H1.R1.lean#L164)

## An effective gap for finitely many odd components

For every $L\ge0$ there is a computable rational $\delta_L>0$ such that every product of at most $L$ factors $1+1/u$ with odd integers $u\ge3$ has distance at least $\delta_L$ from 2. Repeated denominators are allowed. No such product equals 2. The empty product equals 1, a single factor is at most $4/3$, and for two or more factors clearing the odd denominator gives a numerator divisible by 4 whereas twice the denominator is 2 modulo 4.

Start with partial product $r=1$ and $L$ remaining positions. If $r>2$, all extensions have gap at least $r-2$. With no position remaining return $|r-2|$. Otherwise $r<2$ and at least one position remains. Find an integer $M\ge3$ satisfying

$$
r(1+1/M)^L\le(r+2)/2.
$$

If all remaining denominators are at least $M$, including the case of no more denominators, half the current gap suffices. Otherwise one odd denominator $u<M$ can be taken next. Recurse on $r(1+1/u)$ with $L-1$ remaining positions for all odd $3\le u<M$. Take the minimum of their returned gaps and $(2-r)/2$. The search for $M$ terminates and recursion depth decreases. The parity argument applies at every generated node, so the resulting minimum is strictly positive. All comparisons are rational.

## Large and small binary exponents

Choose $L=R+J-1$. Take integers $m,A\ge1$ with $B_R(m)<\delta_L/4$ and $2^{-A}<\delta_L/4$. Set $X_0=2^m+1$. Suppose $a>A$ and fewer than $J$ ordinary primes lie below $X_0$. Keep all repeated components and the ordinary components with $p<X_0$, obtaining a product $r$ with at most $L$ odd denominators. The omitted binary factor exceeds 1, hence $r<2$ and $2-r\ge\delta_L$. But the abundance identity and $\log(1+x)\le x$ give

$$
\log(2/r)\le 2^{-a}+B_R(m)<\delta_L/2.
$$

This contradicts $\log(2/r)=-\log(1-(2-r)/2)\ge(2-r)/2$. Thus $a>A$ forces at least $J$ ordinary primes below $X_0$.

It remains to handle $1\le a\le A$. For each such $a$, enumerate product representations of the rational number $2^{a+1}/(2^a+1)$ by at most $a+1$ factors $1+1/u$ with odd $u\ge3$. The search is finite and effective. At a partial product equal to the target, record the denominators and stop. Above the target, or below it with no position remaining, discard the node. Otherwise choose $M$ such that $r(1+1/M)^l$ is strictly below the target, where $l$ positions remain. Every exact completion has a denominator below $M$, and it can be placed next because multiplication is commutative. Enumerate those finitely many choices. The depth is at most $a+1$ and all tests use integer arithmetic on fractions.

Every actual odd prime power is recorded on an exact representation. The search may include other denominators as well. Take $X(R,J)$ to be the larger of $X_0$ and one more than the largest denominator recorded for $1\le a\le A$, using zero if no denominator was recorded. This handles both ranges with the asserted strict endpoint. The construction proves computability without a claim of feasible running time.
