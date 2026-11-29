# A certified upper exponent of 47/34

Let $D=4H-\sum_{j=0}^3 H_j$ denote the total collision loss of a law on the four constant rank patterns and the two patterns $0123,3210$. A single finite integer certificate proves

$$47D\le52H,\qquad n+2L(P)\le n^{47/34}.$$

Here $P$ is any finite set of $n$ points in a product of arbitrary real alphabets of size at most four. The second inequality follows since the first is $H\le(47/136)\sum_jH_j$, which tensorizes over coordinates. The accompanying script is `e101_entropy_tight.py`. The previous $7/5$ certificate is available separately.

## Domain and point masses

The reduction to two boxes in `E101EntropyInterval.md` uses only $1<\kappa<2$, so it applies to $\kappa=52/47$. A positive maximum of $D-\kappa H$ would have both activity masses positive and its four constant masses of the form $(a,b,b,b)$ with $a\ge b$. The homogeneous density formulation allows us to scale the largest mass to one. After ordering the two activity masses $c\ge d$, either $a=1$ or $c=1$. The box with $c=1$ allows $d=c$, and the box with $a=1$ allows $b=a$. Boundaries at zero and at ties are retained.

If $r$ is the sum of the remaining five masses, then deleting the largest mass leaves at most $2r\log5$ collision loss, and the incident star contributes at most the total entropy $E$. Also $E\ge r\log(1/r)$. For $0<r\le 2^{-48}$ the elementary inequality $25<32$ gives

$$D\le(1+5/48)E=(53/48)E<(52/47)E,$$

since $53\cdot47=2491<2496=52\cdot48$. The case $r=0$ is accepted using $D=E=0$.

## Exact arithmetic and replay

The grid denominator is $2^{64}$ and the integer scale used for natural logarithms is $S=2^{100}$. Write an integer $x\ge1$ as $2^e u$, set $t=(u-1)/(u+1)\le1/3$, and lower-bound $S\log u$ by the sum of the first 32 terms $2St^{2j+1}/(2j+1)$, rounded down separately. Their total rounding loss is less than 32. The remaining series has scaled tail at most $9S/(4\cdot65\cdot3^{65})<1$. The lower integer plus 33 therefore encloses the logarithm from above. The same calculation at $t=1/3$ bounds $\log2$. Multiplying by the nonnegative integer $x$ gives outward bounds for $Sx\log x$. The branch $x=0$ is handled exactly.

Entropy and collision loss are each nondecreasing in the six masses but their difference need not be. The checker uses the entropy lower bound at the low corner and the loss upper bound at the high corner. It accepts an entropy leaf only if the former multiplied by 52 exceeds or equals the latter multiplied by 47. Each excluded ordering box is strictly outside the ordered domain; each point-mass leaf is wholly within the analytic cutoff.

| Fixed largest mass | Splits | Ordering leaves | Point-mass leaves | Entropy leaves | Maximum depth |
|---|---:|---:|---:|---:|---:|
| $a=1$ | 132,837 | 4,401 | 44 | 128,393 | 160 |
| $c=1$ | 1,926,625 | 22,168 | 47 | 1,904,411 | 159 |

Each row has exactly one more leaf than splits. Every split must have a strictly interior dyadic dividing point. The depth-first traversal stores the current search path and pending siblings. The integer logarithm cache is capped at 8,192 entries. To rerun the upper-bound certificate with the pinned interpreter, use the following command.

```sh
mise exec python@3.12.13 -- python3 -I e101_entropy_tight.py
```

Replacing the logarithm series with independently outward-rounded 80-digit decimal logarithms gave the same terminal counts in both domains. Peak resident memory in that replay was 22,216,704 bytes. The integer series above suffices for the certificate.

## Lower bound from one integer type

The type with masses $(3,3,3,3,7,7)/26$ gives marginal masses $(10,10,3,3)/26$ up to permutation. Its joint entropy and any of its marginal entropies satisfy

$$26(21H-29H_j)=580\log10-208\log26-78\log3-294\log7>0.$$

The final inequality is the integer comparison $10^{580}>26^{208}3^{78}7^{294}$, independent of the interval upper-bound code. The type-capacity construction therefore gives

$$\frac{29}{21}<\alpha\le\frac{47}{34},\qquad
\frac{47}{34}-\frac{29}{21}=\frac{47\cdot21-29\cdot34}{714}=\frac1{714}.$$

The rational type with multiplicities $(4,4,4,4,9,9)$ gives a slightly stronger numerical lower bound

$$\frac{34\log34-16\log4-18\log9}{34\log34-26\log13-8\log4}=1.3810385905\ldots.$$

Indeed each marginal has multiplicities $13,13,4,4$ in some order. The lower bound exceeds $1381/1000$ by the exact integer comparison $13^{17953}>34^{6477}4^{2476}9^{9000}$. Thus the interval from this point law to the certified upper bound $47/34$ has width about $0.001315$. These bounds do not identify a maximizing law.
