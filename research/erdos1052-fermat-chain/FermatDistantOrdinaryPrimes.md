# Large ordinary primes in the nonsquarefree binary branch

Let $n$ satisfy the eight hypotheses in `FermatK4MultiplierWindow.Branch n y m` and suppose $2^{v_2(n)}+1$ has a squared prime divisor. The previously proved period reduction gives $y=1543489$, $8039y\mid m$, and $a=v_2(n)\ge198529729136$. The other repeated odd prime is $z=65537$. An ordinary prime is an odd prime that occurs exactly once in $n$.

The formal results give at least 56 ordinary prime factors in all. The following lower bounds count distinct ordinary primes strictly above each cutoff.

| Cutoff | Number of primes | Lean theorem |
|---|---:|---|
| $10^{14}$ | 27 | FermatMassThreeWindows.at14 |
| $3\cdot10^{15}$ | 27 | FermatMassThreeWindows.at3e15 |
| $10^{18}$ | 26 | FermatMassThreeWindows.at18 |
| $10^{30}$ | 21 | FermatDistantOrdinaryPrimes.at30 |
| $10^{60}$ | 17 | FermatDistantOrdinaryPrimes.at60 |
| $10^{100}$ | 14 | FermatDistantOrdinaryPrimes.at100 |
| $10^{300}$ | 8 | FermatDistantOrdinaryPrimes.at300 |
| $10^{500}$ | 5 | FermatDistantOrdinaryPrimes.at500 |
| $10^{900}$ | 2 | FermatDistantOrdinaryPrimes.at900 |
| $10^{1100}$ | 1 | FermatDistantOrdinaryPrimes.at1100 |

## Cancelling an ordinary prime from each available numerator

Fix a cutoff $W$. Take the product of $(p+1)/p$ over all ordinary $p\le W$. If an ordinary prime $r$ divides $p+1$, then $r<p$, so $r$ is already in the denominators of this product. The unitary perfect identity gives $r$ exactly one supplier. Select one such $r$ for every $p$ that has one. The chosen $r$ are distinct, and each cancels from the denominator against its supplier's numerator.

The number of remaining denominator factors is bounded by the number of possible ordinary primes $p$ whose $p+1$ has no ordinary odd prime factor. For $W=10^{18}$, the complete list for the window leaves at most 26 such labels, including three in the fixed core. Thus the product can be written as $N/D$ with $D\le 2^{1560}$. Comparing the remaining unitary components with the previously established lower bound for $n$ forces 26 primes above this window.

## Cutoffs beyond the finite table

When $p+1$ has no ordinary odd prime factor, it has the form $2^i z^j y^k$. For $W+1<2^L$, $z>2^{16}$ and $y>2^{20}$ give $i+16j+20k<L$. Apart from $p=3$, the parity of $i$ must differ from that of $j$. Otherwise $p$ would be divisible by 3. Summing the allowed dyadic exponents bounds the denominator using one finite arithmetic progression per pair of odd-base exponents. The Lean proof sums each progression in closed form.

At $W=10^{1100}$ one can use $L=3655$. At most 12,914,213 labels remain in this counting bound. The reduced-denominator and component estimate then forces an ordinary prime above $W$. These statements give necessary conditions on a candidate. Existence in this branch remains open.
