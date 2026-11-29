# A certified exponent of 7/5 for four coordinate values

For a finite $P\subseteq A_1\times\cdots\times A_d$ with each $A_i\subset\mathbb R$ of size at most four, the six-pattern argument gives

$$|P|+2L(P)\le |P|^{7/5}.$$

Here $L(P)$ counts four-point lines. The finite computation below uses only integer arithmetic and a depth-first subdivision of two three-dimensional boxes. It has been replayed independently of Lean.

## The scalar assertion

Let the six modes be the constant patterns of masses $x_1,\ldots,x_4$ and the two oriented patterns $0123,3210$ of masses $y,z$. Their masses can be unnormalized. Put $g(u)=u\log u$, with $g(0)=0$, and write

$$E=g\Big(\sum_i x_i+y+z\Big)-\sum_i g(x_i)-g(y)-g(z),\qquad
f(u,v)=g(u+v)-g(u)-g(v).$$

The sum of the four output entropy losses is

$$D=\sum_i\big(f(x_i,y)+f(x_i,z)\big).$$

Indeed, each constant mode coincides with each oriented mode in exactly one position and the two collisions at each position are disjoint. For normalized masses $D=4H-\sum_j H_j$. Both $D$ and $E$ are homogeneous of degree one and nondecreasing in every argument. The desired scalar inequality is $7D\le8E$. This gives $H\le(7/20)\sum_j H_j$ and tensorizes by conditioning on the previous coordinates, as in the type-capacity argument.

## Reducing to two boxes

Put $\kappa=8/7$. If $D-\kappa E$ could be positive, it would have a positive maximum on the normalized compact simplex. Fix the masses $y,z$ of such a maximizing point. With their sum and the sum of the $x_i$ fixed, the varying part of the objective is a sum of four copies of

$$G(x)=f(x,y)+f(x,z)+\kappa g(x).$$

If just one of $y,z$ is positive, then $xG''(x)\ge\kappa-1>0$. Hence the maximum for fixed total constant mass is achieved by placing all of it at one constant mode. There $D=E$, contradicting positivity. If either total group mass is zero, $D=0$ directly.

Suppose now $y,z>0$ and some constant mass is positive. The right derivative of $G$ at zero is $+\infty$, since $f'(x,y)=\log(1+y/x)$ and $\kappa<2$. Shifting a small amount from a positive constant mass to a zero one strictly improves the objective. Hence all four $x_i$ at a positive maximum are nonzero. At that point they satisfy the same first-derivative equation. Moreover,

$$xG''(x)=\kappa-\frac{y}{x+y}-\frac{z}{x+z}.$$

This expression strictly increases from $\kappa-2<0$ to $\kappa>0$. Thus $G'$ first decreases and then increases, allowing at most two distinct constant masses. If there are two, the larger is in the strictly convex part. Two copies of that larger mass would admit a small opposite perturbation that increases their sum of $G$ values. Consequently the four masses have shape $(a,b,b,b)$ with $a\ge b$. The equal-mass case is included.

Permute the active modes to have $c\ge d$, and rescale so $\max(a,c)=1$. There are two boxes. In the first, $a=1$ and the free coordinates are $(b,c,d)\in[0,1]^3$, with $d\le c$. In the second, $c=1$ and $(a,b,d)\in[0,1]^3$, with $b\le a$.

## A neighborhood of the point masses

Remove the normalized largest mass 1 and let $r$ be the sum of the other five masses. The collision losses on edges incident to that vertex form a star. Their total is at most $E$, since $f$ is nondecreasing and merging leaves one at a time telescopes to the entropy of the star. The remaining edges give exactly the collision loss of the remaining law of mass $r$. Any two distinct positions determine a mode, so the sum of the four marginal entropies is at least twice its joint entropy by subadditivity applied to two disjoint position pairs. The remaining collision loss is therefore at most twice the remaining entropy, hence at most $2r\log5$.

If $0<r\le2^{-36}$, then $E\ge f(1,r)\ge r\log(1/r)\ge36r\log2$. As $25<32$, this proves

$$D\le E+2r\log5\le(1+5/36)E< (8/7)E.$$

The point $r=0$ gives equality directly. This step does not require any previous nontrivial exponent.

## The finite certificate

Run `mise exec python@3.12.13 -- python3 -I e101_entropy_interval.py`. It covers both closed boxes with axis-aligned dyadic subboxes. A leaf is accepted when its ordering condition is impossible, when the entire subbox meets the point-mass estimate above, or when a lower bound for $8E$ at the low corner is at least an upper bound for $7D$ at the high corner. These corner estimates hold throughout the subbox because both functions are coordinatewise nondecreasing. Otherwise both children are checked. All endpoints are integers in units of $2^{-48}$; homogeneity permits direct evaluation of $E,D$ at these integer endpoints.

For completeness, if $x\ge1$ is integral, factor $x=2^e u$ with $1\le u<2$ and put $t=(u-1)/(u+1)$. For $0\le t\le1/3$ use

$$\log u=2\sum_{j=0}^{19}\frac{t^{2j+1}}{2j+1}+R,\qquad 0\le R\le \frac{9}{4\cdot41\cdot3^{41}}.$$

With scale $S=2^{60}$ the upper bound on $SR$ is less than one. Each scaled term individually rounded down by integer division loses less than one unit. Thus the scaled partial lower sum plus 21 is an upper bound. The same expansion at $t=1/3$ encloses $\log2$. The implementation combines these bounds linearly to enclose every $Sx\log x$. No floating point logarithm is called.

| Fixed maximum | Branches split | Outside the ordered domain | Point-mass leaves | Entropy leaves | Maximum depth |
|---|---:|---:|---:|---:|---:|
| $a=1$ | 39,124 | 1,783 | 32 | 37,310 | 123 |
| $c=1$ | 73,819 | 2,072 | 47 | 71,701 | 123 |

For each row the number of terminal leaves equals one plus the number of branches split. The program asserts that each split is strict and each of the two original boxes is fully exhausted. Together with the analytic maximum reduction, the certificate proves $7D\le8E$ for every law on the six modes.
