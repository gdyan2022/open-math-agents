# An explicit upper bound for the fourteenth ordinary prime

On the low-index and high-index branches of the ten-prime problem, respectively, the fourteenth ordinary prime is **strictly below $2^{235}$** and **strictly below $2^{468}$**. The proof uses integer inequalities and a uniform reciprocal tail. [Arithmetic verifier](verify_fourteenth_window.py)

The Lean kernel also verifies explicit bounds $2^{257}$ and $2^{500}$ respectively. The Lean theorem uses the merged polynomial count for ordinary primes in a dyadic shell, while the sharper bounds below use the path-by-path shell count and a split at the preceding prime $10^9$. Build the sibling ThirteenthOrdinaryPrime module first. [End-to-end Lean theorem](FourteenthOrdinaryBounds.lean) · [Build order for its imports](OrdinaryPrimeWindows7933.md)

Let $K$ be the ordinary core and $q<r<t$ the first three ordinary primes outside it. Write $a=v_2(n)$ and $y^e,z^f$ for the two repeated odd components. The inputs are unitary perfection, the known bounds on $q,r,t$, and evenness of the number of ordinary primes outside $K$. The latter and the existence of $t$ give a fourth exterior prime $s$. Thus every partial abundance product formed using $K,q,r,t$ and some or all of the three nonordinary components is strictly below two. On the low branch $a\ge1616$, $z=65537$ and $f\ge16$. On the high branch $a\ge2^{20}$. The three-stage bound below also works without the last two binary-exponent lower bounds. [First and second exterior primes](OrdinaryPrimeWindows7933.md)

## The denominator argument

The core has abundance $G=68719476736/34360432957$. Start with
$$
P=G(1+1/q)(1+1/r)(1+1/t)
$$
and any integer $d$ bounding its denominator. One may use $34360432957\,QRT$ if $q\le Q$, $r\le R$ and $t\le T$. Any positive rational $P<2$ with denominator at most $d$ satisfies $P/2\le1-1/(2d)$.

Order the three remaining denominators $2^a,y^e,z^f$ by increasing size. If the smallest unused one is $u\ge12d$, the reciprocals of all unused ones sum to at most $3/u\le1/(4d)$. For nonnegative reciprocals with sum $x<1$, the product of the corresponding factors $1+h$ is at most $1/(1-x)$, since $1+h\le1/(1-h)$ and $\prod(1-h)\ge1-x$. Thus the completed prefix $H$, including all three nonordinary components, satisfies
$$
1-H/2\ge1-\frac{1-1/(2d)}{1-1/(4d)}\ge\frac1{4d}.
$$
If $u<12d$, insert $1+1/u$. The new denominator is bounded by $12d^2$. The fourth exterior prime still lies outside this enlarged prefix, so the rational separation applies again.

Put $D_0=D$ and $D_{j+1}=12D_j^2$. After three insertions, $1-H/2\ge1/(2D_3)$. An earlier stop gives at least as much because $D_3\ge2D_j$ for $j<3$. If just $k<3$ denominators can be below $12D_k$, then at most $k$ insertions are possible and $1-H/2\ge1/(4D_k)$.

## Passing from the abundance deficit to a prime

If $1-H/2\ge\delta>0$, the ordinary primes beyond $t$ have reciprocal sum at least $\delta$. A smaller sum would make the full abundance strictly below two by the product inequality above.

For two repeated odd primes, the sum of reciprocals over **all** ordinary $p$ with $p-1\ge2^m$ is at most
$$
L(m)=\frac{m^3+9m^2+32m+48}{3\cdot2^m}.
$$
Choose one ordinary prime divisor of $p+1$ whenever possible. Unitary balance makes the chosen map injective on its ordinary targets, since a target is available to exponent one in $2n$. As a path ascends, $p-1$ at least doubles. A path meeting $2^j\le p-1<2^{j+1}$ has a terminal $v$ with $v+1=2^i y^h z^l<2^{j+2}$, where $i\ge1$. Thus $i+h+l\le j+1$, giving at most $\binom{j+3}{3}$ terminal values. Each determines one path and contributes at most one vertex to the shell. Summing $2^{-j}\binom{j+3}{3}$ from $m$ gives $L(m)$. If $s>2^m$, all primes beyond $t$ lie in this tail. Therefore $L(m)<\delta$ gives $s\le2^m$, strictly since $s$ is odd. [General fixed-window argument and path-count sources](OrdinaryPrimeWindow.md)

## Numerical bounds

For a baseline independent of the branch phase, take $Q=177481$, $R=40000000$ and $T=26100000000$. The resulting $D$ is $6366650257713534948000000000000000$. With $D_3=12^7D^8$, direct multiplication gives $L(953)<1/(2D_3)$.

The branch data remove one or two stages. The bounds on $(q,r)$ are $(177481,2500000)$ at low index and $(155383,40000000)$ at high index. Keeping the preceding $T$ gives the following comparisons.

| Branch | Denominators that may need insertion | Large denominators | Tail comparison |
|---|---|---|---|
| Low | $y^e$ | $z^f\ge65537^{16}>2^{256}$ and $2^a\ge2^{1616}$, both $>12D_1$ | $L(245)<1/(4D_1)$ |
| High | $y^e,z^f$ | $2^a\ge2^{1616}>12D_2$ | $L(487)<1/(4D_2)$ |

The previously established prefix through $r$, including the three nonordinary components, has relative deficit at least $10^{-9}$. If $t\ge10^9$, inserting $t$ leaves a relative deficit at least $10^{-18}$, since $(1-10^{-9})(1+10^{-9})=1-10^{-18}$. Here $L(78)<10^{-18}$. Otherwise use $T=10^9$ in the preceding table. The initial denominator bounds become $15245810004103292500000000000000$ and $213561086166301240000000000000000$. Then $L(235)<1/(4D_1)$ in the low branch and $L(468)<1/(4D_2)$ in the high branch. [Verified deficit after the twelfth prime](verify_twelfth_monotone.py)

The general fixed-window theorem supplies a computable window at every fixed rank and ordinal when sufficiently many ordinary primes exist. The estimates here use the first three bounded exterior primes to give explicit integers without searching through unitary perfect numbers of bounded binary exponent.
