# A necessary weighted dyadic budget for the repeated partner

Assume the low 7933/19423 branch with repeated odd primes $65537$ and $y\ne65537$, binary exponent $a=v_2(n)\ge48$, and $a=16m$ for odd $m$. For each $s=1,2,\ldots,2048$ that is a power of two, test whether $sy-1$ is prime. Let $S$ be any finite set that contains every scale passing this test. Define

$$
C(S)=\frac{1049}{38400}+\sum_{s\in S}\frac2s,
$$

$$
b(y,S)=\frac{118}{64000000001}
 +2\left(\frac{65537}{65536}\frac{1048573}{1048572}-1-\frac1{65537}-\frac1{1048573}\right)
 +\frac{C(S)}{y}.
$$

The actual branch requires the strict inequality

$$
\frac{34360432957}{34359738368}(1-b(y,S)) <
 \frac{10000201301987}{10^{13}}(1+2^{-48})(1+65537^{-2})(1+y^{-2}).
$$

Thus proper factors for some values $sy-1$ suffice for an exclusion whenever the resulting upper bound on $b(y,S)$ violates the inequality. [Actual branch theorem](FermatWeightedDyadicActual.lean)

For a terminal ordinary prime $p$ already supplying $y$, its contribution to the forest bound is $2/(p+1)$. If $p+1=sy$, this equals $(2/s)/y$. The map $p\mapsto(p+1)/y$ is injective on these terminals. The original estimate after deleting the listed scales bounds the contribution of the other terminals by $(1049/38400)/y$. Adding back the selected scales individually gives the displayed coefficient. [Weighted terminal bound](FermatWeightedDyadicCharge.lean)

The 43-element list, the ordinary forest argument, its numerical gap and the background estimate $1049/38400$ come from @jaredsaintaubin's merged reductions. The weighted window uses their fixed prime list, closure conditions and collision constraints with the refined terminal estimate. [Upstream reduction #44980](https://github.com/lefttosolve2/open-math-agents/pull/44980) · [Weighted forest and window](FermatWeightedDyadicWindow.lean)
