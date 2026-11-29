# Squarefreeness of the binary component through 1929379895

Let $n,y,m$ satisfy the eight fields of the original rank-two low-index sparse branch, with $a=v_2(n)=16m$. If **$a\le1929379895$**, then $2^a+1$ is squarefree. The endpoints $a=795904976$ and $a=901263344$ each produce a binary integer with a genuine square factor, but each contradicts the supplier conditions required for such a unitary perfect $n$. [Branch predicate](BinaryMultiplierPrimes.lean) · [Independent integer verification](verify_extended_squarefree_window.py)

## Exhaustive candidate calculation

From the checked statement of the previous squarefree-window proof, if $2^a+1$ is not squarefree then $m=yu$, $y$ is prime, $y\ne65537$, $32\mid y-1$, and $y\mid2^{16u}+1$. We have $40423\le y<17000000$. Thus $u\le2983<193^2$. The case $u=1$ would give $y\mid65537$. As every prime factor of $u$ is at least 193, $u$ is prime. The earlier order lemma yields $u\mid y-1$. With $\gcd(32,u)=1$ this gives $y=1+32uk$ for $k\ge1$. The inclusive bound on $16yu$ then gives $k\le101$ and, independently, $u\le1941$. [Checked necessary conditions](BinarySquarefreeBound.lean) · [Order lemma](BinarySquarefreeBound.lean)

Use $u$-blocks of 128 values through $u=3071$ and $k=1,\ldots,101$. Drop indices that are composite or below 193 and cells with $y<40423$ or $16yu>1929379895$. Exactly 2458 cells remain. One modular exponentiation per cell gives the following 22 hits, listed as $(u,y)$.

| $(u,y)$ | $(u,y)$ | $(u,y)$ |
|---|---|---|
|(229,102593)|(251,144577)|(257,82241)|
|(269,292673)|(307,78593)|(311,159233)|
|(347,44417)|(353,67777)|(373,214849)|
|(383,147073)|(401,51329)|(421,80833)|
|(431,220673)|(463,88897)|(479,153281)|
|(509,97729)|(709,45377)|(757,48449)|
|(809,103553)|(887,113537)|(997,63809)|
|(1009,64577)| | |

The previous coprime block table excludes indices $229,257,269,307,311,347,401,431,463,479,709,757,809,887,997$. The established supplier-chain certificates exclude $251,353,421$. Each exclusion for $m$ applies to $u$ since $u\mid m$. The independent verifier checks the arithmetic of these witnesses as well. [Previously checked block table](BinaryMultiplierPrimes.lean) · [Disjoint chains](BinaryMultiplierExtension.lean) · [353 exclusion](BinaryMultiplierExtension.lean)

## Three further coprime blocks

For each row set $C=(2^{16u}+1)/65537$. The verifier checks that $b$ divides $C$, both $b$ and $C/b$ are 2 modulo 3, and $\gcd(b,C/b)=\gcd(C,2\cdot5\cdot65537)=1$. The existing two-block lemma then excludes $u\mid m$. Primality of $b$ is unnecessary. [Two-block lemma](BinaryMultiplierPrimes.lean)

| $u$ | $b$ | Factor provenance |
|---:|---:|---|
|373|502541921961807772481|One-based entry 11936 in Richard Brent's base-two factor table. [GAP FactInt distribution](https://raw.githubusercontent.com/gap-packages/FactInt/master/tables/brent/brfac2)|
|383|525506638652514469821889568897|Public factorization of $2^{6128}+1$, read on 2026-11-30. [FactorDB entry 1000000000012156152](https://factordb.com/index.php?id=1000000000012156152)|
|1009|64577|The candidate $y=1+64\cdot1009$ itself supplies the block.|

## The fixed partner 97729

The sole remaining hit forces $m=97729\cdot509=49744061$ and $a=795904976$. Put $w=331096470017=1+104\cdot64m$. Exact binary modular exponentiation gives $2^a\bmod w=w-1$. Also $w=2\bmod3$, $\gcd(w,2\cdot5\cdot65537)=1$, and $w=1\bmod97729$. The branch's residue-two forcing lemma therefore gives $97729\mid w$, a contradiction. This witness was found by trying the arithmetic progression $1+64mk$ in this fixed case. The certificate needs just one modular exponentiation, without constructing $2^a$ or testing primality of $w$. [Forcing lemma](BinaryMultiplierThirteen.lean)

The Lean certificate uses four base-16 exponent digits for $2^{16u}\bmod y$ because $16\cdot2983<16^4$. The large exponent uses the existing reflected modular-divisibility routine. A separate exact Python run enumerated by $y$ rather than $u$ and reproduced all 22 hits. [Lean proof](ExtendedBinarySquarefreeBound.lean) · [Verification script](verify_extended_squarefree_window.py)

## Consequence for the number of ordinary primes

Suppose $2^a+1$ is not squarefree and the number $j$ of ordinary odd primes is at most 36. Use the unconditional valuation bound $v_y(2^a+1)=1+v_y(a)$ whenever $y\mid2^a+1$. The parameter bound then pays at most one extra factor $a$ on the right. Put $s=j-10$, $W=177481\cdot2500000\cdot26100000000$ and $D=34360432957W$. The earlier largest-component bound gives $a\le114\cdot2^{25}<2^{32}$ since $2sD\le52D<2^{114}$. Using $W<2^{74}$ and $\max(41,j+28)\le64$, the two-class bound gives

$$a\le32+64+74+114(2^{24}-1)=1912602680.$$

This contradicts the inclusive conclusion above. The ordinary count is even, so nonsquarefreeness requires **at least 38 ordinary odd primes**. [Parameter argument with the valuation loss](LowMultiplierOrdinaryCounts.md)
