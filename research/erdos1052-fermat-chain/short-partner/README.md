# The 116917561 supplier cannot come from the other repeated prime

Let $n$ be unitary perfect with exactly two repeated odd primes, $65537$ and $y$. Assume the ten primes $3,5,7,19,31,223,607,3967,7933,19423$ divide $n$, and every simple odd prime divisor of $n$ below $49468$ belongs to this list. Here a simple prime has exponent one in $n$. Assume $40423\le y<17000000$, with $y<8500000$ when $y\equiv2\pmod3$. Let $P=116917561$, and assume $262147$ and $P$ are simple divisors of $n$.

**Claim.** If $v_y(n)=4h$ with $h$ odd, then $P\nmid 1+y^{4h}$. This closes the short alternative in the 65537 supplier chain. The uniform upper bound for $v_2(n)$ remains open.

Run the verifier from this directory with standard Python 3.

```sh
python3 -I verify.py
```

The script uses only the standard library. It verifies the coverage of the search, all primality certificates, and every edge in every contradiction path. The sets of 31,022 and 21,573 in the output partition one set of 52,595. Both files use the same verification rules. No restriction on a separate dyadic supplier of $y$ is needed.

## Why the finite computation suffices

The product identity $\prod_{p\mid n}(1+p^{v_p(n)})=2n$ implies that an odd prime divisor of any term divides $n$. For a simple odd target prime, only one term can supply it. For instance, 5 already supplies 3, and 607 already supplies 19. The equalities $116917561+1=2\cdot223\cdot262147$ and $262147+1=4\cdot65537$ supply two additional known edges.

Suppose $P\mid 1+y^{4h}$. The order of $-y^4$ modulo $P$ divides $h$. If 3733 does not divide this order, then using $P-1=8\cdot135\cdot29\cdot3733$ gives $y^{15660}=-1\pmod P$. There are 15,660 roots. The interval and residue constraints leave 1,925 integers, of which 110 are prime. The first certificate excludes all 110 by following divisors of $y^4+1$. The order statement and this finite exclusion are also proved in Lean. [ShortPartnerOrder.lean](../ShortPartnerOrder.lean)

Consequently $3733\mid h$. Both $y^4+1$ and $y^{14932}+1$ divide $y^{4h}+1$, since $h$ and $h/3733$ are odd. Also $y^{(P-1)/2}=-1\pmod P$. Indeed $y^{(P-1)/2}$ squares to one by Fermat's theorem. Raising it to the odd exponent $h$ gives $(-1)^{(P-1)/8}=-1$.

The verifier enumerates all 827,002 primes in the allowed range and residue classes. It removes a residue modulo a prime $q$ only after confirming the corresponding power is $-1\pmod q$ and that $q$ cannot occur in that term. The quartic sieve leaves 187,782 candidates, the $14932$-power sieve leaves 105,166, and the Euler criterion leaves 52,595.

For each of these primes start with $y^4+1$. An intermediate certified prime $q$ divides the current term, differs from $2,y,65537$, and therefore occurs once in $n$. The next term is $q+1$. Every path reaches one of three contradictions in at most five entries.

- A simple prime below 49468 is absent from the ten-prime list.
- A second distinct term supplies an already occupied simple prime.
- A divisor congruent to two modulo three is coprime to $2\cdot5\cdot y\cdot65537$. It has a prime factor congruent to two modulo three. In the present window any such simple prime must be 5, since every larger one would supply 3 a second time.

The small prime sieve uses elementary trial divisors. The shared Lucas certificates prove primality at the larger intermediate nodes by certifying the complete factorization of $q-1$ and the order of a witness modulo $q$. This directory contains the independently replayable integer certificate. The Lean files in the parent directory establish the source-chain and small-order results.
