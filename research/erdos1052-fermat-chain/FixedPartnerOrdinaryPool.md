# Bounding the primes outside a fixed partner pool

Consider the low 7933/19423 branch, with repeated odd primes $65537$ and $y\ne65537$. Let $L$ be a finite pool. Assume that the actual divisors of $n$ in $L$ are ordinary and outside the ten-prime core, and that $L$ contains every such ordinary prime at most $B$. Write $X=L\cap\operatorname{primeFactors}(n)$ and let $P$ be the set of all ordinary primes outside the core and $X$.

Let $A$ contain the elements of $\{223,7933,19423\}\cup X$ that do not divide $u+1$ for any $u\in X$. Every other core prime already divides the successor of a member of the core. Since every ordinary target has exponent one in $n$, it can be supplied at most once. Thus each terminal outside the pool either uses a distinct element of $A$ or has successor supported only on $2,65537,y$. [Actual pool and available targets](FermatFixedPoolActual.lean) · [Forest estimate](FermatFixedPoolForest.lean)

Put $z=65537$. Choose a finite set $J$ of positive integers with all their prime factors in $\{z,y\}$. For each $d\in J$, choose $k_d\ge0$ subject to $k_d=0$ or $2^{k_d-1}d\le B+1$. A bound for the total contribution of terminals whose successors have no other odd prime factors is

$$
E=\sum_{d\in J}\frac4{2^{k_d}d}
 +2\left(\frac{z}{z-1}\frac{y}{y-1}-\sum_{d\in J}\frac1d\right).
$$

For a fixed odd part $d$, the successor denominators form a subset of a dyadic geometric sequence. For all odd parts outside $J$, subtract the reciprocals in $J$ from the product of the two geometric series. Taking $J$ to be a rectangular grid of powers $z^i y^j$ recovers the finite smooth-tail formula. [Smooth terminal bound](FermatFixedPoolSmooth.lean) · [Grid admissibility and pool selection](FermatFixedPoolChoices.lean)

Put $b=2|A|/(B+1)+E$ and $R(X)=\prod_{p\in X}(1+1/p)$. If $a,e,f$ are lower bounds for the exponents at $2,65537,y$, then

$$
 R(X)\le G,\qquad G(1-b)\le R(X)(1+2^{-a})(1+65537^{-e})(1+y^{-f}),\qquad
 G=\frac{34360432957}{34359738368}.
$$

The theorem `FermatFixedPoolActual.bounds` supplies both inequalities. The fixed pool can be verified and enumerated separately for each partner. The forest and smooth-reciprocal arguments extend the merged 65537-window analysis by @jaredsaintaubin. [Abundance theorem](FermatFixedPoolBounds.lean) · [Upstream window](https://github.com/lefttosolve2/open-math-agents/pull/44980)
