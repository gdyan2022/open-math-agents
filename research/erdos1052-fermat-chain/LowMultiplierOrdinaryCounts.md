# Ordinary prime factors and the odd binary multiplier

Let \(n\) satisfy the rank-two low-index sparse 7933/19423 branch. Write \(a=v_2(n)=16m\), with \(m\) odd, and \(D=2^a+1\). An ordinary prime is an odd prime appearing with exponent exactly one in \(n\). Let \(j\) count those primes. The counting results assume distinct repeated primes \(65537,y\), \(4\mid v_y(n)\), and \(a\ge48\), as in the preceding bound of twenty. [Earlier bound](LowIndexTwenty.md)

| Additional condition | Conclusion |
|---|---|
| \(m\) is composite | \(j\ge26\) |
| A product of three primes divides \(m\), counting multiplicity | \(j\ge34\) |
| \(D\) has a square prime divisor | \(j\ge38\) |
| \(m\) is a prime power | \(D\) is squarefree for every exponent \(a\) allowed by the branch |

The prime-power result needs only the original eight-field branch predicate. If \(D\) has a square divisor then \(m=yu\) with \(y\mid 2^{16u}+1\). The order of \(-2^{16}\) modulo \(y\) divides both \(u\) and \(y-1\), and exceeds one since \(y\ne65537\). It therefore supplies a second prime \(p\mid m\), with \(193\le p\le531249\) and \(p<y\). [Prime-power theorem](BinaryPrimePowerMultipliers.lean)

## How the ordinary count bounds the exponent

Use the ten known ordinary primes as an initial set. Take \(q,r,t\) to be the three smallest ordinary primes outside it. Put \(W=qrt\), \(d=34360432957W\) and \(L=2(j-10)d\). The remaining factors in the Euler product admitting a fixed initial rational ratio contain a set of \(k\) factors with product at most \(L^{2^k-1}\). Reserve two factors. The selected set, together with \(q,r,t\), then covers one of the two disjoint classes of outside ordinary primes, unless it already contains \(2^a\). Those two classes are defined by whether a prime divides \(D\). [Product and covering lemmas](LowBinaryRankBounds.lean)

If \(D\) is squarefree, the resulting bound is
\[
  2^a\le 2^{j+28}W L^{\,2^{j-12}-1}.
\]
For unrestricted \(D\), the right side acquires a factor of \(a\). Indeed, \(65537\) occurs once in \(D\). When \(y\mid D\), the non-Wieferich test and lifting the exponent give \(v_y(D)=1+v_y(a)\). The extra power \(y^{v_y(a)}\) divides \(a\). [Valuation and rank estimates](LowBinaryRankBounds.lean)

For \(j\le24\), the bounded squarefree theorem and the prefix windows give \(a\le466957\). A composite \(m\) would give \(a\ge16\cdot193^2=595984\). For \(j\le32\), a sharper bound on \(W\) gives \(a\le114294804\), whereas three prime factors in \(m\) give \(a\ge16\cdot193^3=115024912\). Finally \(j\le36\) implies \(a\le1912602680\) even without squarefreeness. This lies in the proved squarefree interval. The number of ordinary primes is even in this branch, which gives the counts in the table. [Counting theorems](LowMultiplierOrdinaryCounts.lean) · [Extended squarefree interval](ExtendedBinarySquarefreeBound.md)
