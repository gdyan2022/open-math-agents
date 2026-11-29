# Counting ordinary odd primes from a known prefix

Let $j$ be the number of ordinary odd primes of the unitary perfect integer $n$. Under the hypotheses of the low and high binary-index branches, respectively, **$j\ge18$ and $j\ge26$**. The inputs include the ten ordinary core primes, exactly two repeated odd primes $y,z$, even exponents $e,f$ on those primes, evenness of $j-10$, and the earlier bounds on the first three exterior ordinary primes $q<r<t$. Their core abundance is $G=68719476736/34360432957$. [First three windows and build order](OrdinaryPrimeWindows7933.md)

Lean verifies both branch counts. In the low branch, assume $40423\le y<17000000$, $4\mid v_y(n)$ and $a\ge1616$. From the ten-prime core and the exact pair of repeated odd primes, the kernel derives $128\mid v_{65537}(n)$, then rules out sixteen ordinary primes. [Low-index proof](LowIndexEighteen.lean)

For the high bound of 26 the kernel requires $a\ge974849$ and derives the needed exterior parity without a parity assumption on the repeated exponents. The original high branch has $a\ge1048576$. [Component bound and high-index count](ResidualOrdinaryCounts.lean)

The high branch also has explicit ordinary-prime windows through position 18. Starting from the first fourteen ordinary primes, their product is at most $2^{660}$. From a prefix product at most $2^d$, denominator separation for the two repeated components and dyadic shell counting force the next ordinary prime to be at most $2^{4d+128}$ when $4d+16\le a$ and $4d+130\le2^{20}$. The successive exponents for positions 15 through 18 are 2768, 13840, 69200 and 346000. The count of 26 uses the separate remaining-component argument below. [Lean proof of the high-index windows](HighIndexOrdinaryWindows.lean)

The full low-branch hypotheses also force at least twenty ordinary primes. [Twenty-prime proof](LowIndexTwenty.md)

## Smallest remaining component

Given a prefix abundance $P$ with denominator at most $D$, suppose exactly $R>0$ remaining prime powers $x_i$ satisfy $P\prod(1+1/x_i)=2$. Then $P<2$ and $1-P/2\ge1/(2D)$. If each $x_i>2RD$, the reciprocal sum of the remaining components is strictly below $1/(2D)$. The product of their abundance factors is at most the reciprocal of one minus that sum, contradicting the balance. Thus the smallest $x_i$ is at most $2RD$. After adding it to the prefix, the new denominator is at most $2RD^2$. In ascending order the $\ell$th remaining prime power is consequently at most $(2RD)^{2^{\ell-1}}$. This permits repeated values and needs no parity assumption.

After inserting the three ordinary primes the initial denominator is bounded by $D_0=34360432957qrt$. There remain $R=j-10$ prime powers, including $2^a$, where $a=v_2(n)$.

## High index

Take $D_0\le34360432957\cdot155383\cdot40000000\cdot26100000000$. If $j\le24$, then $R\le14$ and $2RD_0<2^{117}$. The largest remaining prime power is therefore less than $2^{117\cdot8192}$. This is below $2^a$ because $a\ge2^{20}$. Thus $j\ge25$ and evenness gives $j\ge26$.

## Low index

Here $a\ge1616$, $z=65537$, $e\ge4$, and $y\ge40423$. The exclusions at exponents 1, 2, 4, 8, 32 and 64 use the respective prime divisors 11, 8681, 17, 257, 1409 and 641 of $65537^d+1$. These are all absent by the core gap. Doubling the surviving exponent divisor gives $f\equiv16\bmod32$ or $128\mid f$. In the first alternative the distinct primes $4365089$ and $38899171806337$ divide $1+65537^f$, since both divide $1+65537^{16}$ and $f/16$ is odd. Their successors are divisible by 17 and 23 respectively. Neither 17 nor 23 divides $n$ by the ordinary-prime gap and repeated-prime floors. Each of the two displayed primes must therefore repeat, which together with 65537 would give three repeats. Hence $f\ge128$ and $z^f>2^{2048}$. The primality certificates and both successor witnesses are in the merged source of AlfredMelson. [Exponent and successor factors, lines 700–701](https://github.com/lefttosolve2/open-math-agents/blob/36d30bde8f/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.lean#L700)

The coarse bound $D_0\le34360432957\cdot177481\cdot2500000\cdot26100000000$ gives $8D_0<2^{112}$. Thus $R\le4$ would imply $a<896$. It follows that $j\ge16$. Suppose $j=16$, with six exterior ordinary primes $q,r,t,u,v,w$. The six remaining components after $q,r,t$ are $u,v,w,y^e,z^f,2^a$. The fourth smallest is at most $(12D_0)^8<2^{904}$, so the four smallest are precisely $u,v,w,y^e$.

The abundance through $r$ with all three nonordinary components included is at most $2(1-10^{-9})$. The four remaining ordinary primes each have reciprocal at most $1/t$, whence $t\le4\cdot10^9$. Also $q,r\ge q_0=63463$. With $T=2^{34}$, if $qr\ge T$, expanding $(q-q_0)(r-q_0)\ge0$ gives
$$
(1+1/q)(1+1/r)\le1+\frac1{q_0}+\frac{q_0+1}{T}.
$$
Multiplying the right side by $G(1+2^{-48})(1+40423^{-4})(1+65537^{-16})$ gives a rational number strictly smaller than $2(1-4/10^7)$. This contradicts $t\ge10^7$, since then the remaining reciprocal sum would be at most $4/10^7$. Hence $qrt\le W=2^{34}\cdot4\cdot10^9$: for $t\ge10^7$ use $qr<T$, and for smaller $t$ use the original bounds on $q,r$. [Deficit after the twelfth prime](verify_twelfth_monotone.py)

Set $D=34360432957W$. Using the decreasing remaining lengths $6,5,4,3$ in the smallest-component estimate bounds the product of the first four components by $CD^{15}$, where $C=12^8 10^4 8^2 6$. In particular $uvw\le CD^{15}/40423^4$. The ten core shifts contribute 36 to the two-adic valuation, and the two even repeated exponents contribute one each. Since $(1+1/49468)^6<2$, the unitary balance now gives
$$
2^{a+1}\le 2^{38}\!\!\prod_{p\in\{q,r,t,u,v,w\}}\!\!(p+1)
  <2^{39}WCD^{15}/40423^4<2^{1608}.
$$
The Lean proof uses the uniform factor 12 throughout, bounding the first four components by $(12D)^{15}$. The weaker estimate already contradicts $a\ge1616$ by an exact integer comparison. Evenness of $j$ gives $j\ge18$. [Exact arithmetic verifier](verify_prefix_ordinary_counts.py)

## Relation to general results

For any unitary perfect number with $K$ distinct prime factors, Goto proved $n<2^{2^K}$. Nielsen's rational product lemma also applies: order the distinct integers $x_i=p_i^{e_i}+1$ and use $\prod_i(1-1/x_i)=1/2$. Omitting the last factor gives a strict upper comparison to $1/2$. Lemma 1 yields $\prod_i x_i=2n<2^{2^K}$. Its main theorem about odd ordinary multiperfect numbers has different hypotheses. Subbarao and Warren proved qualitative finiteness at fixed $K$ in Theorem 4. The counts above instead retain a specified prefix, its denominator, and the large component sizes on these two branches. [Goto (2007)](https://doi.org/10.1216/rmjm/1194275935) · [Nielsen (2003), Lemma 1](https://www2.math.ethz.ch/EMIS/journals/INTEGERS/papers/d14/d14.pdf) · [Subbarao and Warren (1966)](https://doi.org/10.4153/CMB-1966-018-4)

The merged work of sobrien032 gives a smallest-entry estimate $m\le P3^{|X|}$ for the balance $P\prod_{x\in X}(1+x)=Q\prod_{x\in X}x$ and proves boundedness at fixed length. Its use of the rational product and of Nielsen is explicit. [Minimum estimate and fixed-length theorem](https://github.com/lefttosolve2/open-math-agents/blob/d7131d0466/reductions/Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.lean#L82)
