# Ordinary suppliers through ten to the eighteenth

Assume the fixed branch `FermatK4MultiplierWindow.Branch n 1543489 m`. Write $W=10^{18}$. The ordinary primes are the odd prime divisors of $n$ having exponent one. Every ordinary prime at most $W$ divides none of the three numbers

$$
2^{v_2(n)}+1,\quad 1543489^{v_{1543489}(n)}+1,\quad
65537^{v_{65537}(n)}+1.
$$

For each ordinary prime $p$ outside the fixed ten-prime core with $p\le W$, there is exactly one ordinary prime $q$ with $p\mid q+1$. Both are odd, so $q>p$. Iterating yields a finite increasing chain that ends at an ordinary prime above $W$.

The finite certificate covers 1,077 possible labels for ordinary primes outside the core. The bounded grid is checked in 212 blocks. Each possible binary root must have residue 1 modulo 192. For each of the 60 labels with that residue, a modular-power certificate forces a prime divisor below 193 in the order of $-2^{16}$, contradicting the least-prime condition on $m$. The fixed-prime row congruences and modular order exclusions handle the two other sources. The ten core primes are treated separately. The unique supplier follows from the exponent-one condition on $p$ and the unitary divisor-sum identity.

The statements are `FermatSource8039.all_sources`, `FermatSource8039.supplier` and `FermatSource8039.chain`. They apply under the branch hypotheses alone. Subsequent counting applications can additionally assume that the binary source has a repeated prime divisor.
