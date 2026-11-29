# At least twenty ordinary odd primes at low binary index

On the low-index rank-two sparse 7933/19423 branch, **at least twenty distinct odd primes divide $n$ exactly once**. The Lean theorem assumes the low multiplier branch, a partner distinct from 65537, $4\mid v_y(n)$ and $v_2(n)\ge48$. [Lean statement and proof](LowIndexTwenty.lean)

 The existing count gives at least eighteen ordinary odd primes, and the ordinary count is even. The argument below rules out exactly eighteen using the low-branch bound $a=v_2(n)\ge3088$ and squarefreeness of $2^a+1$ below the established finite cutoff. [Previous count](PrefixOrdinaryCounts7933.md) · [Squarefreeness proof](BinarySquarefreeBound.md)

Suppose the ten core primes are followed by exactly eight exterior ordinary primes, whose first three in increasing order are $q,r,t$. Put $K=34360432957$, $A=34359738368$, so the abundance of the ten core components is $2A/K$. The three other components are $X=2^a$, $Y=y^e$ and $Z=65537^f$. Here $e\ge4$ and $f\ge128$ are even and $40423\le y<17000000$.

## A small denominator after the thirteenth ordinary prime

For positive $q,r$ put $D(q,r)=Kqr$ and $N(q,r)=A(q+1)(r+1)$. After inserting the first two exterior primes, the abundance divided by two is $N/D<1$. The six exterior primes beginning at $t$, and the three components $X,Y,Z$, are all at least $t$: for the latter use $t\le26100000000$. Applying $1-\prod_i(1-h_i)\le\sum_i h_i$ to $h_i=1/(x_i+1)$ therefore gives

$$t\,(D-N)\le9D.$$

Take $c=7933$ when $q$ is represented by the fixed template 63463, and $c=1$ otherwise. This $c$ divides both $K$ and $q+1$. The unreduced denominator $Kqrt/c$ is an integer denominator for the abundance after inserting $t$. The finite comparison proves **$Kqrt/c<2^{94}$**.

The five earlier templates for $q$ are $63463,131071,155383,2y-1,4y-1$. The twenty templates for $r$ are the five fixed primes $131071,524287,1015423,155383,262147$, and $2^id-1$ for $1\le i\le5$, $d\in\{y,2y-1,4y-1\}$. Independent choices cover the previous simultaneous constraints. Use the proven bounds $q\le177481$ and $r\le2500000$. [Prime templates and fixed rows](TwelfthOrdinaryChoices.lean)

For each pair of templates use the four partner intervals with consecutive boundaries $40423,50000,90000,500000,17000000$, each left-closed and right-open. Write $q_l,r_l$ for the values at the lowest integer and $q_h,r_h$ for the values at the highest integer capped by their respective upper bounds. Each template is increasing or constant. If $D(q_l,r_l)\le N(q_l,r_l)$, set $T=26100000000$. Otherwise let $T$ be the lesser of this bound and $\lfloor 9D(q_l,r_l)/(D(q_l,r_l)-N(q_l,r_l))\rfloor$. The monotonic decrease of $(q+1)(r+1)/(qr)$ proves $t\le T$ in either case. The 400 integer rows have the following results. In 201 rows the order or size constraints fail, in 12 the ratio is already at least one even at the upper endpoint, and in 49 the upper bound for $t$ is at most $r_l$. The remaining 138 satisfy $Kq_hr_hT<c2^{94}$. Each row can be checked by integer arithmetic even for composite partners. [Lean numerical certificate](LowIndexDenominator.lean) · [Independent integer verifier](verify_low_eighteen_denominator.py)

## The five smallest remaining components

There are eight remaining components after $q,r,t$. Starting with a denominator at most $M=2^{94}$, if the current denominator is $H$ and $R$ components remain, the smallest component is at most $2RH$. Including it leaves denominator at most $2RH^2$. In particular every remaining component is at most $(16M)^{128}$. This yields $a\le12544$, below the squarefreeness cutoff.

Order the remaining eight components by size. Their fifth is at most $(16M)^{16}\le2^{1568}$, below both $X$ and $Z$. Iterating the exact remaining lengths $8,7,6,5,4$ bounds the product of the first five by

$$L=16^{16}14^8 12^4 10^2 8\,M^{31}.$$

Partition the eight exterior ordinary primes into $B$, the divisors of $2^a+1$, and $R$, the others. No core prime divides $2^a+1$, since each prime divisor is 1 modulo 32 and none of the ten core primes is. All odd prime divisors of $2^a+1$ divide $n$, and the component is squarefree. Its two possible factors outside $B$ are $65537$ and $y$. Thus $\prod B>2^{a-41}\ge2^{3047}$, using $65537\cdot17000000<2^{41}$.

Every $p\in B$ has $v_2(p+1)=1$. The ten core shifts contribute 36 to $v_2(2n)$ and the two repeated shifts contribute one each. Therefore

$$\sum_{p\in R}v_2(p+1)=a-37-|B|.$$

In particular $R$ is nonempty, $|B|\le7$, and $2^{a-44}\le\prod_{p\in R}2^{v_2(p+1)}\le\prod_{p\in R}(p+1)<(5/4)\prod R$. The final strict inequality follows from $(1+1/49468)^8<5/4$.

If $Y$ is absent from the first five remaining components, those five are precisely the remaining ordinary primes. Then $\prod B\prod R\le Lqrt < LM7933/K$, which is less than $2^{3047+3042}$ by exact multiplication. The two lower bounds contradict this.

If $Y$ is present, all but one exterior ordinary prime have product below $S=LM7933/(K40423^4)$. Exact multiplication gives $S<2^{3047}$ and $5S<4\cdot 2^{3044}$. If the one remaining prime belongs to $R$, all of $B$ has product below $S$, an impossibility. If it belongs to $B$, all of $R$ has product below $S$, so the valuation bound gives $2^{3044}\le2^{a-44}<(5/4)S<2^{3044}$. This excludes eighteen ordinary odd primes and hence gives at least twenty. The integer verifier above includes both final strict inequalities.

The formal proof uses the earlier size bound $qrt\le2^{67}$ for eighteen ordinary primes to compare the two groups. The independent numerical argument above uses the endpoint denominator estimate to bound $qrt$ directly. [Normalized denominator and triple-product bound](LowIndexDenominator.lean) · [Binary valuation partition and twenty-prime theorem](LowIndexTwenty.lean)
