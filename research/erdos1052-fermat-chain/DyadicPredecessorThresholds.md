# Dyadic predecessor thresholds

The low 7933/19423 branch has a repeated odd prime $y$ besides 65537. A terminal ordinary prime $u=sy-1$, with $s$ one of the twelve powers of two from 1 to 2048, can only be supplied by an ordinary predecessor $p$ along a forest edge if $p+1=ku$. Both ordinary vertices are odd and are 1 modulo 3, so $k\equiv2\pmod 6$. To use a threshold $T_s\ge2$, it therefore suffices to exhibit a proper factor of each $k(sy-1)-1$ for $k\equiv2\pmod 6$ and $k<T_s$.

For a finite scale set $S$, the coefficient in the dyadic source bound becomes

$$
c_0+\sum_{s\in S}\frac{1+2/T_s}{s}.
$$

The existing bound on leaves outside the twelve scales gives $c_0=1049/38400$. The parameter `FarFamily` accepts a sharper bound supported by a proof. The prime-scale version requires $S$ to contain every one of the twelve scales for which $sy-1$ is prime. The actual-member version only requires that $S$ contain the scales for which $sy-1$ divides $n$ as a prime. [Thresholds and terminal bound](FermatDyadicPredecessorCharge.lean)

Give a vertex $u$ the potential $T_u u/(T_u u-2)$. A lower bound $p+1\ge T_u u$ ensures that this potential covers the predecessor's factor and potential. Cancellation along the finite forest leaves the cost $(1+2/T_u)/(u+1)$ at each terminal. The proof extends the potential argument in @jaredsaintaubin's merged reductions. [Forest inequality](FermatDyadicPredecessorForest.lean) · [Upstream reduction #44980](https://github.com/lefttosolve2/open-math-agents/pull/44980)

With $a\ge48$, `necessary_with` gives the same strict rational inequality as the weighted dyadic budget with the refined coefficient above. For arbitrary numerical lower floors, `branch_window_actual` gives upper and lower bounds for the product over the actual ordinary divisors of $n$ in the fixed 43-element list. The bound also accepts a finite set of additional ordinary primes distinct from the core and from all 43 options. [Branch interfaces](FermatDyadicPredecessorActual.lean) · [Weighted finite window](FermatDyadicPredecessorWindow.lean)
