# The first two ordinary primes outside the ten-prime core

Let $n$ be unitary perfect, so $\prod_{p^e\parallel n}(p^e+1)=2n$. Write $a=v_2(n)$ and call an odd prime divisor *ordinary* when it occurs to exponent one. Under the H3 and H4 assumptions of the binary-index reduction, $a\ge48$, the ordinary primes below 49468 form the set $K=\{3,5,7,19,31,223,607,3967,7933,19423\}$, and the only repeated odd primes are $y,z$. Every additional ordinary prime $p$ is 1 modulo 3, since $5+1$ already supplies the unique factor of 3 in $2n$. The following bounds use these additional branch hypotheses.

- **Low index (H3).** $40423\le y<17000000$, $z=65537$, $v_y(n)$ is divisible by 4, and $v_z(n)\ge16$.
- **High index (H4).** $25000\le y\le1005996$, $z=167772161$ or $z\ge10^{10}$, $z\equiv2\pmod 3$, and both repeated-prime exponents are even.

| Branch | 11th ordinary prime | 12th ordinary prime |
|---|---:|---:|
| Low | ≤177481 | ≤2500000 |
| High | ≤155383 | ≤40000000 |

In both branches the 11th ordinary prime belongs to $\{63463,131071,155383,2y-1,4y-1\}$. Each upper bound asserts existence of the indicated number of distinct ordinary primes. The first numeric column uses the refined path calculation. A shorter rational calculation gives 262147 and 200000 in that column and proves the second column directly.

The Lean proof takes the ten ordinary core primes, exactly two distinct repeated odd primes, $a\ge48$, and $y\ge25000$. The low branch requires $z=65537$ and $y\ge40423$. The high branch requires $z\ge167772161$, with $z\equiv2\pmod3$ for the twelfth-prime bound. The ordinary-prime gap below 49468 follows from the ten core primes and the unitary-perfect product identity. The theorem selects the two least ordinary primes outside the core, supplies the four branch bounds in the table, and proves the five alternatives for the first prime. [Eleventh-prime bounds and classification](EleventhOrdinaryBounds.lean) · [Twelfth-prime bounds and core gap](TwelfthOrdinaryBounds.lean)

To replay the Lean results, build the sibling BinaryIndexAlternatives module and its imports, then build these files in order.

1. [EleventhOrdinaryChoices.lean](EleventhOrdinaryChoices.lean)
2. [EleventhPathBounds.lean](EleventhPathBounds.lean)
3. [EleventhPartnerTableLow.lean](EleventhPartnerTableLow.lean) and [EleventhPartnerTableHigh.lean](EleventhPartnerTableHigh.lean)
4. [EleventhOrdinaryBounds.lean](EleventhOrdinaryBounds.lean)
5. [TwelfthOrdinaryBounds.lean](TwelfthOrdinaryBounds.lean)
6. [TwelfthOrdinaryChoices.lean](TwelfthOrdinaryChoices.lean) and [FourteenOrdinaryPrimes.lean](FourteenOrdinaryPrimes.lean)
7. [ThirteenthPrimeIntervals.lean](ThirteenthPrimeIntervals.lean) and [OrdinaryValuationRemainder.lean](OrdinaryValuationRemainder.lean)
8. [ThirteenthOrdinaryPrime.lean](ThirteenthOrdinaryPrime.lean)
9. [FourteenthOrdinaryBounds.lean](FourteenthOrdinaryBounds.lean). The low- and high-branch bounds and the sharper integer comparisons are given in the [fourteenth-prime calculation](FourteenthOrdinaryWindow7933.md).
10. [SixteenOrdinaryPrimes.lean](SixteenOrdinaryPrimes.lean). At least sixteen ordinary primes are forced in the original branches. The shifts of the thirteenth and fourteenth primes together contribute at most 291 units of two-adic valuation at low index or 534 at high index. After all fourteen primes, the missing valuation is at least $a-364$ or $a-607$. At $a\ge1616$ a further prime must occur, and exterior parity supplies another.
11. [HighIndexOrdinaryWindows.lean](HighIndexOrdinaryWindows.lean) and [ResidualOrdinaryCounts.lean](ResidualOrdinaryCounts.lean). The [component-count argument](PrefixOrdinaryCounts7933.md) gives stronger branch counts.
12. [LowIndexEighteen.lean](LowIndexEighteen.lean) derives divisibility by 128 of the exponent of 65537 and proves the low count of eighteen.
13. Build [BinarySquarefreeBound](BinarySquarefreeBound.md) and [LowIndexDenominator.lean](LowIndexDenominator.lean), then [LowIndexTwenty.lean](LowIndexTwenty.lean) for the low count of twenty.

## Which primes can occur in position twelve?

Write $r+1=2^i d$ with $d$ odd. Every prime divisor of $d$ occurs exactly once. In particular, an ordinary factor of $q+1$ cannot occur again in $r+1$. The least-prime conditions and the explicit bounds give the following possibilities. A listed value is a necessary alternative; the list does not assert the existence of a unitary perfect number realizing a row. [Candidate factorization and finite prime certificates](TwelfthOrdinaryChoices.lean)

| Branch | Fixed values of $r$ | All other possible odd parts $d$ |
|---|---|---|
| Low | 131071, 155383, 262147, 524287, 1015423 | $y,2y-1,4y-1$ with $1\le i\le5$ |
| High | 63463, 131071, 155383, 524287, 1015423, 4194271, 8662657 | $y,2y-1,4y-1,223y,223(2y-1)$ with $1\le i\le10$ |

## At least fourteen ordinary primes

Suppose $a\ge80$ and both repeated odd prime exponents are even, in addition to the hypotheses of the twelfth-prime theorem. At least fourteen distinct odd primes occur to exponent one. The low-index branch already has $a\ge1616$, and the high-index branch has $2^{20}\mid a$ with $a>0$. [Count and parity theorems](FourteenOrdinaryPrimes.lean) · [Low-index lower bound](BinaryMultiplierPrimes.lean)

Write $X$ for the ordinary primes outside the ten-prime core. The core contributes 36 to the valuation at 2 of $\sigma^*(n)$, and the two repeated prime powers each contribute 1. Since $v_2(2n)=a+1$, it follows that $a=37+\sum_{p\in X}v_2(p+1)$. If $X=\{q,r\}$, the proven bounds give $v_2(q+1)\le17$, $v_2(r+1)\le25$, and hence $a\le79$.

The size of $X$ is even. To see this, cancel one factor of 3 from each side of the integer component balance. Both remaining core products are 2 modulo 3. Every $p\in X$ is 1 modulo 3. The right side is nonzero modulo 3, so the shifted binary component and both shifted repeated components on the left are nonzero as well. Their unshifted prime powers are therefore all 1 modulo 3. Reduction of the balance now gives $2^{|X|}\equiv1\pmod3$. This parity step holds even without the lower bound on $a$ or the even-exponent assumptions.

The ordinary primes beyond $q,r$ account for at least $a-73$ powers of 2 in their shifts. Indeed $v_2(q+1)\le17$, and whenever an exterior ordinary $r\le40000000$ has $2^{20}\mid r+1$, the cofactor $(r+1)/2^{20}$ belongs to $[1,38]$. In each case a proper divisor rules out primality of $r$ or supplies an already unavailable ordinary target. Thus $v_2(r+1)\le19$. The same argument gives the fourteen-prime conclusion already at $a\ge74$. [Valuation remainder](OrdinaryValuationRemainder.lean)

## The thirteenth ordinary prime

In both original branches the thirteenth ordinary prime is at most **26100000000**. The theorem uses $25000\le y\le40000001$, the same two alternatives for $z$ as the twelfth-prime theorem, and $a\ge48$. It selects the three least exterior ordinary primes in order and proves the bound for each. [End-to-end theorem](ThirteenthOrdinaryPrime.lean)

Let $G=68719476736/34360432957$ and $A=G(1+1/q)(1+1/r)$. Unitary perfection gives $A<2$ since the binary component also has abundance greater than one. The arithmetic certificate strengthens this to $A\le2(1-3/10^9)$. Each allowed $q$ and odd part of $r+1$ is an affine function of $y$ or a constant. For each row and dyadic exponent, $A$ decreases or stays constant with $y$. Two integer endpoints cover the range where $A\ge2$ and the range where the desired inequality already holds or a prime exceeds its allowed size. In the intervening short interval the certificate checks order, residues modulo 3 and eleven small divisors. The kernel checks every endpoint and every intervening integer. [Integer interval certificates and transfer theorem](ThirteenthPrimeIntervals.lean)

Even after including the binary component and both repeated components, the remaining ordinary primes have reciprocal sum strictly greater than $10^{-9}$. If all of them exceeded $B$, at most five ordinary paths could extend from the twelve specified primes, contributing at most $10/B$. For each of the six terminal odd parts $1,y,z,y^2,yz,z^2$ the possible exponents of 2 have fixed parity. A geometric sum bounds that group's contribution by $8/(3B)$. For all other odd parts the total is at most $4s^3/(1-s)$ with $s=1/y+1/z\le2/25000$, which is below $3/10^{12}$. Thus the remaining reciprocal sum is at most $26/B+3/10^{12}$. This is strictly less than $10^{-9}$ at $B=26100000000$. [Path and abundance estimates](ThirteenthOrdinaryPrime.lean)

## The short calculation

Choose, for each ordinary prime $p$ with an ordinary divisor of $p+1$, one such divisor as its successor. Such a target occurs just once in $2n$, so these choices give disjoint paths. In ascending order a path satisfies $p-1\ge2(r-1)$ for consecutive vertices $r,p$. Beginning at $v$, its entire reciprocal sum is at most $2/(v-1)$. The three paths inside the known core end at the top vertices $223,7933,19423$. In ascending order their vertices are $(7,223)$, $(31,3967,7933)$ and $(3,5,19,607,19423)$.

For the short 11th-prime bound assume no extra prime is at most $X$, with $X=262147$ in the low branch or $X=200000$ in the high one. If a first new vertex $p\le10^7$ extends a core path at $c$, then $c\mid p+1$. No repeated prime can be a second odd factor of $p+1$, since $2\cdot223\cdot25000>10^7+1$. The same size inequality excludes another extra ordinary prime. An already used ordinary target cannot occur again. Hence the odd part of $p+1$ is a nonempty squarefree product of a subset of the three top vertices containing $c$. Those vertices and $p$ are 1 modulo 3, so the exponent of 2 in $p+1$ is odd. Trial division gives the following complete list through $10^7$, prior to applying the simple-prime gap.

| Subset product $u$ | Primes $2^i u-1\le10^7$ with $i$ odd |
|---|---|
| 223 | 1783 |
| 7933 | 63463, 1015423 |
| 19423 | 155383 |
| $223\cdot19423$ | 8662657 |
| Other nonempty subsets | none |

The three possible continuations therefore contribute at most
$$
U_1=\frac4{8662656}+\frac2{1015422}.
$$
Counting 8662657 twice is permissible in this upper bound.

For the 12th-prime bound suppose there is at most one extra ordinary prime at most $X$, with $X=2500000$ or $40000000$ as in the table. The 11th-prime result provides exactly one, say $q$. All ordinary proper successors of $q$ lie in the core, so at most four paths contain a member of $K\cup\{q\}$. Each path's first vertex outside this set exceeds $X$, giving a combined tail at most $U_2=8/X$. The smallest possible $q$ in the low branch is at least 63463. Below 63463 any divisor $y$ or $z$ of its shift would require $q+1\ge2\min(y,z)>63463$. There is no pure power of 2 between 49469 and 63463, and the core table supplies no candidate. In the high branch a least $q<63463$ must instead have $q=2y-1$, since $4y>63463$ and $z$ is larger. Here $y\equiv1\bmod3$. Checking all primes from 25000 to 25111 gives 25111 as the first prime for which $2y-1$ is a prime of the required residue. Thus $q\ge50221$.

Each remaining path begins at a terminal $t>X$, with $t+1=2^i y^j z^l$, $i\ge1$. Since $t\equiv1\bmod3$, the parity of $i$ is fixed for each $(j,l)$. Starting with height $H=2^i y^j z^l$, possible heights grow by a factor of four. The total, including every associated ascending path, is at most
$$
V(H)=\frac{8}{3(H-2)}.
$$

- For $j=l=0$ the exponent of a Mersenne prime must be prime. In the 11th-prime calculation, the only possible root between $X$ and $2^{31}-1$ is 524287, since $2^{23}-1$ and $2^{29}-1$ are composite. The contribution is at most $2/524286+V(2^{31})$. In the 12th-prime calculation it is at most $V(2^{31})$.
- For $(j,l)=(1,0)$ the first height is at least $X+2$, giving $8/(3X)$.
- For $(j,l)=(0,1)$, $i$ must be even because $z\equiv2\bmod3$. In the low branch $4z-1=262147$ is already in the accounted region or absent. Direct factor checks rule out $i=4,6,8,10,12$, giving $V(2^{14}65537)$. In the high branch use $V(4\cdot167772161)$.
- When $j+l\ge2$, put $L=40423$ in the low branch and $L=25000$ in the high one. Since $H-2\ge y^jz^l$, the sum is bounded by $\frac83((1-1/L)^{-2}-1-2/L)$.

Let $T$ be the sum of these four bounds and $U_1$ or $U_2$. The known core abundance is $G=68719476736/34360432957$. Bound the binary and repeated components above by $(1+2^{-48})(1+y_0^{-2})(1+z_0^{-2})$ at the indicated lower bounds for their bases. Multiply this by $G$ and, for the 12th-prime calculation only, by $1+1/q_0$ using the lower bounds on $q$. Call the result $F$. For a finite set of nonnegative reciprocals with sum at most $T<1$, their abundance product is at most $1/(1-T)$ by the geometric series. Thus $F<2(1-T)$ contradicts unitary perfection.

| Branch, ordinal | $10^6 T$ | $10^6(1-F/2)$ |
|---|---:|---:|
| Low, 11 | 16.4271194 | 20.2139470 |
| High, 11 | 19.5974378 | 20.2131919 |
| Low, 12 | 4.2752880 | 4.4570527 |
| High, 12 | 0.2846828 | 0.3016054 |

The decimals are rounded for display. The four strict inequalities are checked using fractions of integers. [Short rational calculation](verify_ordinary_windows.py)

## The sharper 11th-prime test

Assume every extra ordinary prime is at least $x$. For an extra ordinary $p$ on a path, an immediate parent has the form $cp-1$ where $c$ is even and $c\equiv2\bmod3$. If $c<446$ has an odd prime divisor, that divisor is below 223. The only available odd primes below 223 are $3,5,7,19,31$, and their copies have already been supplied by $5,19,223,607,3967$ respectively. Thus below 446 one only needs $c=2,8,32,128$. For larger $c$ the full continuation is at most $2/(446p-2)$. Taking the largest possible continuation counts one path, even when several candidates pass primality filters. The exact sieve ends at 6000000. Above that cutoff, retaining an unrecognized composite can only increase this bound. [Refined calculation](verify_next_ordinary.py)

For single-$y$ terminals the checker enumerates primes $y$ in the allowed range through 1200000, chooses the parity of $i$ as above, and evaluates possible roots up to 6000000. It then uses $V(H)$ for all higher heights. For larger $y$, $V(2y)=4/(3(y-1))\le2/(1200000-1)$ suffices. Integer path weights are rounded upward at scale $10^{18}$. For mixed terms put $s=1/y_0+1/z_0$ and $L=\min(y_0,z_0)$ at the branch's lower bounds. For $u=y^jz^l$ with $j+l\ge2$ one has $2^iu-2\ge2^iu(1-L^{-2})$. Summing $2/(2^iu-2)$ over all $i\ge1$ contributes at most $2/(u(1-L^{-2}))$. The sum of $1/u$ in degree $d$ is bounded by $s^d$, since every binomial coefficient is at least one. This gives the checker's mixed bound $2s^2/((1-s)(1-L^{-2}))$.

At $x=177482$ the low-branch tail is 19.19566124 ppm. At $x=155384$ the high-branch tail is 18.20666111 ppm. The rational comparison succeeds in both cases. Thus the first extra prime, which exists, is at most 177481 or 155383. Its possible values are 63463, 131071, 155383, $2y-1$, and $4y-1$. The core table gives the two core extensions. The only available pure Mersenne root is 131071. Heights involving both repeated primes or a repeated-prime square exceed the thresholds. The first $z$-only root exceeds them as well. In the single-$y$ case any $i\ge3$ gives $2^i y-1\ge199999$, already too large.

## Sources and reproduction

Adam Carter proved the path-product bound for an injective descending successor relation. The ordinary-prime forest and explicit count below a cutoff were subsequently formalized by @mfmiami. The general fixed-window theorem gives a computable bound for the $J$th ordinary prime whenever there are at least $J$ ordinary primes and at most $R$ repeated odd primes. Its bound depends only on $R,J$. The ten-prime core and abundance deficit here give existence of the 11th and 12th ordinary primes in both branches, with the numerical bounds above. [Carter's path bound, PR #915](https://github.com/lefttosolve2/open-math-agents/blob/232b59f73e/reductions/Erdos1052.erdos_1052.R1.H2.R1.lean#L224) · [@mfmiami's forest and count](https://github.com/lefttosolve2/open-math-agents/blob/0c08599768/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R3.H1.R1.lean#L164) · [General fixed-window argument](OrdinaryPrimeWindow.md)

The merged ten-prime statement gives the ordinary-prime gap below 49468. The merged 43-element optional window also restricts the divisors of a candidate's shift. The abundance calculations above force the existence of further primes. [Ten-prime core and gap, PR #39881](https://github.com/lefttosolve2/open-math-agents/pull/39881) · [Conditional window, PR #44980](https://github.com/lefttosolve2/open-math-agents/pull/44980)

Run both commands in the directory containing this note. The refined verifier checks both branch thresholds by default.

```sh
mise exec python@3.12.13 -- python3 -I verify_next_ordinary.py
mise exec python@3.12.13 -- python3 -I verify_ordinary_windows.py
```
