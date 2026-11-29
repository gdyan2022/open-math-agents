# Four-point lines on four-letter coordinate sets

For any finite set of $n$ real points in any dimension with at most four values on each coordinate, the number $L$ of four-point lines satisfies $n+2L\le n^{47/34}$. The proof uses an exact integer interval certificate. A construction inside the integer cube gives the optimal exponent $\alpha$ in the interval $29/21<\alpha\le47/34$, of width $1/714$. [Upper bound and replay instructions](E101EntropyTight.md) · [Matching variational formula and explicit lower examples](Capacity.md)

The following analytic proof gives $108/73$ without a numerical subdivision.

The Lean theorem `E101Geometric.affine_lines` proves that bound for a finite family of distinct real affine lines, each containing at least four points from the set. Its hypotheses allow each coordinate its own four real values. The array-counting module uses Mathlib alone. The geometric module also imports the original `ParametrizedLines` module from the pinned four-value manuscript. [Array proof](RankArrayBound.lean) · [Affine-line theorem](AffineLineBound.lean) · [Four pinned geometry dependencies](https://github.com/CataP97/open-math-agents/tree/c4bec234ae466d1078e308b6aa6dafcbe1610183/research/erdos101-four-value-coordinates)

To replay with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, put the two Lean files and the four upstream files together at the root of a Mathlib-enabled project. Run the following in that directory.

```sh
for m in RectangleCount FourSymbols AffineAlphabet ParametrizedLines RankArrayBound; do
  LEAN_PATH=".:$(lake env printenv LEAN_PATH)" lean -j1 -o "$m.olean" "$m.lean" || exit 1
done
LEAN_PATH=".:$(lake env printenv LEAN_PATH)" lean -j1 AffineLineBound.lean
```

For a nonempty finite set $P$ in a real coordinate space, assume that each coordinate takes at most four values on $P$. Write $N=|P|$ and let $L_4(P)$ be its number of distinct lines containing four points of $P$. Then

$$
2L_4(P)+N \le N^{108/73}.
$$

The exponent $108/73$ is strictly smaller than $3/2$. The prior four-value coordinate result of @CataP97 gives a $3/2$ exponent via a heavy-row rectangle argument. The theorem here concerns sets with four-value coordinate projections, including the integer cube. The general planar Erdős problem still allows arbitrarily many coordinate values. [Earlier four-value manuscript](https://github.com/CataP97/open-math-agents/tree/c4bec234ae466d1078e308b6aa6dafcbe1610183/research/erdos101-four-value-coordinates) · [Erdős problem 101](https://www.erdosproblems.com/101)

## The six rows and their collision graph

Replace the different values in each coordinate by their ranks, in increasing order. On a line containing four points, any coordinate that varies must take all four values. The order is increasing or decreasing in a common affine line parameter. Order the four points along the line, and write them as four columns. Every coordinate row is one of

$$
0000,\quad1111,\quad2222,\quad3333,\quad0123,\quad3210.
$$

An arbitrary four-value real coordinate set can have unequal gaps. Only the implication from actual collinearity to these rank rows is needed. The constant four-column arrays give $N$ distinct arrays. Every four-point line contributes two further arrays, one in each direction. A line has at most four points because some coordinate varies injectively along it.

Let $T$ have any probability distribution on the six rows. Denote the four column letters by $X_1,\ldots,X_4$, and use natural logarithms and $0\log 0=0$. Each column has two doubleton fibers and two singleton fibers. Over all four columns the doubletons are precisely the eight pairs formed from a constant row and a nonconstant row, each appearing once. For two masses put

$$
f(u,v)=(u+v)\log(u+v)-u\log u-v\log v.
$$

This is the contribution of a doubleton fiber to the conditional entropy. If $x_0,\ldots,x_3$ are the constant row masses and $y,z$ the other two, the total loss is

$$
J=\sum_{k=1}^4 H(T\mid X_k)
  =\sum_{i=0}^3\{f(x_i,y)+f(x_i,z)\}.
$$

## Two ways to bound the loss

For a subset $U$ of the six rows, let $m_U$ be its mass and define

$$
E(U)=m_U\log m_U-\sum_{r\in U}m_r\log m_r.
$$

This is mass times the entropy of the normalized restricted distribution, with value zero when $m_U=0$. For two sets one has

$$
E(U)+E(V)\le E(U\cup V)+E(U\cap V).
$$

Indeed, the single-atom terms cancel, and the function $g(x)=x\log x$ has increasing increments. With $a=m_{U\setminus V}, b=m_{V\setminus U}, c=m_{U\cap V}$, this reads $g(a+c)-g(c)\le g(a+b+c)-g(b+c)$.

Two local bounds will be used on the bipartite graph of the eight pairs.

* For any tree on $U$, the sum of $f$ over its edges is at most $E(U)$. Add the edges one at a time. Each joins two components with masses $a,b$, and the increase in the sum of their entropies is exactly $f(a,b)$. This dominates the edge's own $f$, since $f$ is increasing in each argument. The initial singletons have entropy zero. Monotonicity holds up to the boundary by continuity and in the interior follows from $\partial f/\partial u=\log(1+v/u)$.
* For a four-cycle on $U$, the same inequality holds. Its edges split into two perfect matchings. In the normalized four-vertex distribution let $A,B$ denote the matching blocks containing the sampled vertex in the respective matchings. The pair of blocks determines the vertex. Hence $H(A)+H(B)\ge H(A,B)=H(T_U)$. The sum of conditional losses for the matchings is $2H(T_U)-H(A)-H(B)\le H(T_U)$. Multiplication by $m_U$ gives the claimed bound for the four edges.

Let $X$ be the set of four constant rows, $Y$ the set of the two other rows, and write $A=E(X), B=E(Y), H=H(T)$. Grouping the edges by their vertex in $Y$ gives two stars. Their vertex sets intersect in $X$, so the tree bound and the set inequality give $J\le H+A$. Alternatively, partition $X$ into two pairs. Each pair together with $Y$ induces a four-cycle, and the two vertex sets intersect in $Y$. The four-cycle bound now gives $J\le H+B$. Thus

$$
J\le H+\min(A,B).
$$

## A strict improvement over $3/2$

Let $s=m_X$, $h(s)=-s\log s-(1-s)\log(1-s)$. By the entropy chain rule and the sizes of the two sets,

$$
H=h(s)+A+B,\qquad A\le s\log4,\quad B\le(1-s)\log2.
$$

Concavity gives

$$
h(s)\ge \tfrac{11}{8}\min\{s\log4,(1-s)\log2\}.
$$

The right side is affine on each side of $s=1/3$ and vanishes at the endpoints. At $s=1/3$ the inequality reduces to $12\log3\ge19\log2$, or $531441\ge524288$. Consequently $H\ge(27/8)\min(A,B)$ and $J\le35H/27$. Since $X_k$ is a function of $T$, it follows that

$$
\sum_{k=1}^4H(X_k)=4H-J\ge\tfrac{73}{27}H.
$$

## Passing to all coordinates

Take the uniform distribution on all four-column arrays of points of $P$ that have only these six permitted rows. Let $N_*$ be the number of arrays, $T_j$ their $j$-th row and $V_k$ their $k$-th column. Conditional on all rows before $j$, the one-row estimate applies to the resulting six-row distribution. Because the history of a single column is a function of the full row history, conditioning on that history alone has at least as much entropy. Summing gives

$$
\log N_*=\sum_j H(T_j\mid T_{<j})
\le \frac{27}{73}\sum_{j,k}H((V_k)_j\mid (V_k)_{<j})
=\frac{27}{73}\sum_k H(V_k)
\le\frac{108}{73}\log N.
$$

Together with the initial injection $2L_4(P)+N\le N_*$, this proves the theorem. For $P\subseteq\{0,1,2,3\}^d$, every nonconstant admissible rank array is in fact an arithmetic progression of four distinct points. The upper bound for general real coordinate alphabets only uses the injection.

The largest coefficient of $\min\{s\log4,(1-s)\log2\}$ certified by these two chords is $\gamma=3h(1/3)/(2\log 2)=3\log3/(2\log2)-1$. Equality at $s=1/3$ shows that no larger constant can hold for this scalar inequality. Using $\gamma$ yields the exponent $4/(3-1/(2+\gamma))$.
