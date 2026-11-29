# The repeated part of the binary component

Write \(a=v_2(n)\), \(D=2^a+1\), and let \(\operatorname{rad}(D)\) denote the product of its distinct prime factors. For every configuration satisfying the original eight hypotheses of the low-index branch, the following equalities hold for every allowed \(a\).

\[
D=\operatorname{rad}(D)\gcd(a,D),\qquad
D\text{ is squarefree}\ \Longleftrightarrow\ \gcd(a,D)=1.
\]

The gcd can be evaluated from the remainder of \(2^a+1\) modulo \(a\). Thus deciding squarefreeness for a given branch exponent requires no factorization of \(2^a+1\). [Lean proof](BinaryRadicalCriterion.lean)

To see the valuation identity, take a prime \(p\mid D\) and write \(a=p^k v\) with \(p\nmid v\). Reduction modulo \(p\) gives \(p\mid 2^v+1\). The odd-prime lifting formula then gives \(v_p(D)=v_p(2^v+1)+k\), in particular \(v_p(D)\ge1+v_p(a)\). If \(p\) divides \(D\) just once, equality follows immediately. [Lifting lemma](LowBinaryRankBounds.lean)

If \(p^2\mid D\), the odd integer \(D\) divides \(2n\), so \(p\) must be one of the two possible repeated odd primes. Such a \(p\) lies in the checked partner interval and is \(1\) modulo \(32\). The interval certificate excludes \(2^{p-1}\equiv1\pmod{p^2}\). Since \(p\nmid v\), this forces \(v_p(2^v+1)=1\). Hence \(v_p(D)=1+v_p(a)\) for every prime divisor \(p\) of \(D\). Taking the product over those primes gives the displayed identity. [Non-Wieferich interval](BinaryWieferichWindow.lean) · [Prime-by-prime equality](BinaryRadicalCriterion.lean)
