# An exceptional-branch lower bound of 62 ordinary primes

The Lean kernel verified the lower bound
\[
  \#\{p:p\mid n,\ p\text{ an odd prime},\
                  p\notin\{65537,1543489\}\}\ \geq 62 .
\]
It assumes the period-8039 branch with partner \(1543489\) and a
nonsquarefree binary component. Ordinary primes have exponent one.
Their number is even, so the proof assumes at most 60. It uses the
verified whole-number estimate \(n>2^A\) for \(A=595589187300\).
Every calculation involving this estimate takes place on the exponent.

The middle window ends at \(3\cdot10^{15}\). The abundance and
component-product exclusions from the 60-prime proof extend to a
variable cardinality bound. They leave 266 exact middle prefixes
in a 5577-node covering tree. These prefixes already contain the ten
core primes after those primes are adjoined to the ordinary list.

For such a prefix \(F\), write its abundance as \(P=N/d\) in lowest
terms, and put \(R=63-|F|\). As long as \(F\) stays below \(10^{30}\),
the remaining unitary components include at least 24 above that cutoff.
Of these, 21 are ordinary primes by the earlier decimal-window bound.
The other three are the powers of \(2,65537,1543489\). If every
remaining weight exceeded \(u\), then
\[
 \sum_{w\ {\rm remaining}} \frac1w
       \le \frac{R-24}{u+1}+\frac{24}{10^{30}+1}.
\]
The finite product estimate
\(\prod(1+1/w)(1-\sum 1/w)\le1\) gives an upper bound on the least
remaining component. Every resulting \(u\) is at most
71086894422339052086738, so this component is ordinary.

The shifted candidate factors use the unspent ordinary factors of
the prefix, each at most once, and powers of the three exceptional
bases. A true prime passes both modular Fermat tests at bases 2 and 3.
The computation uses radix-16 modular exponentiation. It also uses the
complete list of ordinary candidates below \(10^{18}\).

The independent check by the other project reviewer supplied an additional
reduction within each successor interval. If its least ordinary prime
were at least \(K\), the preceding prefix would cover every ordinary
prime below \(K\). The already verified component-product bound with
lower endpoint \(K\) can contradict \(n>2^A\), which removes every
candidate at and beyond \(K\) in a single step. Over the 266 initial
states this reduces 6615 nodes to 2249. Of those, 1564 compare the
possible successors and 685 end directly with the component-product
bound. The mathematical interfaces include
\(\mathrm{FermatWeightedNextGap.first}\),
\(\mathrm{FermatOrdinaryCutSuccessor.next}\) and
\(\mathrm{FermatOrdinaryPrefixClip.clipped}\).

The local generation scripts are `make-rank62-middle.py`,
`make-rank62-extensions.py` and `check-rank62-one-window.py`.
The dependency manifest is `fermat-rank62-jobs.txt`. The final
declaration is `FermatRank62Midwindow.count`.

All 297 modules in the dependency manifest passed the serial Lean kernel
check. The source hashes match all 297 receipts. The modules emitted no
warnings and took 4047.9 seconds of recorded check time in total. The peak
single-process memory reading was 8,854,519,808 bytes, in
`FermatRank62Tree173.lean`. The final theorem took 5.6 seconds and depends
on `propext`, `Classical.choice`, and `Quot.sound`. Its source SHA-256 is
`670695c607194f77f45a386f1aa818d3116c6bd815a70795e2794e46a4e195ec`.
The three other distinct prime divisors in this branch are 2, 65537, and
1543489, so the lower bound also gives at least 65 distinct prime divisors.
