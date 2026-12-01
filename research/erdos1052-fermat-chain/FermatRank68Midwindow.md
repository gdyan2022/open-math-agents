# At least 68 ordinary odd prime factors on the period-8039 branch

Every unitary-perfect number in the specified low-index branch with a
nonsquarefree binary component has at least 68 ordinary odd prime factors
and at least 71 distinct prime factors in total. The established period
classification fixes the partner at 1543489. The other repeated odd prime is
65537. The count of ordinary odd primes, those of exponent one, is even.
A counterexample to a lower bound of 68 therefore has at most 66 ordinary
primes and at most 69 distinct prime divisors.

## Two windows for an ordinary successor

The first window uses 21 ordinary primes above $10^{30}$ and the three
exceptional components. For the second window the established
17 ordinary primes above $10^{60}$ leave at least 20 components of weight
greater than $2^{128}$. With at most $R$ residual components, prefix
abundance $P$, and $K$ protected weights above $W$, a proposed upper
endpoint $U<W$ is justified by
\[
  1-\frac P2>\frac{R-K}{U+1}+\frac K{W+1}.
\]
The two choices are $(W,K)=(10^{30},24)$ and $(2^{128},20)$. The prime
selected at an endpoint is ordinary because the three exceptional weights
exceed the endpoint. The proved module FermatSecondOrdinaryCut.next
connects the second window to the ordinary-prime successor lists.

## Finite coverage

The exact rational search reaches 8305 nodes in the interval up to
$3\cdot10^{15}$ and 1102 exact prefixes. Their extensions contain 109645
nodes. Of these, 93333 bound the next ordinary prime and 16312 terminate
by the established product bound after deleting a component. Precisely
155 extension nodes need the second window. The largest inferred upper
endpoint is 1389808512428715110366060277251105. The largest endpoint of
an interval actually enumerated after clipping is
283152231547958833090029512818686. Both are below $2^{128}$.
FermatRank68WidePilot checks both extremal intervals.

The independent certificate rank68_two_window_8039.jsonl has SHA-256
89d622b3e949880693b2fdbfb55fa7f9a1211cc8b9e05e14e9006891174556b2.
All 361 independently enumerated starting states occur among the 1102
prefixes. The production generator recovered all 90147 independent
successor lists and all 16310 terminal traces for those states. It
also covers 3188 further nodes. The endpoint estimate can differ between
the two searches because the independent calculation charges selected
large weights at $10^{60}$.

The production files are make-rank68-middle.py, make-rank68-extensions.py,
check-rank68-sample.py and check-rank68-windows.py. These use the
established exact rational and middle-window code from the preceding ranks.
Each extension batch uses the already-closed states from earlier batches
and checks every successor inclusion in the batch. The verifier treats
the binary component symbolically. Its exponent is at least 198529729136.

## Shared arithmetic

The unreduced successor lists revisit 398169 failing Fermat tests on
only 2200 distinct integers. A verified search tree reuses these test
results. For a narrower enumeration the dyadic powers start near the
bottom of the actual interval. In all 93333 intervals the bit lengths
of the endpoints differ by at most five. The short preliminary wheel and
the two original tests together exclude 4816 distinct candidates.

There is a second sharing opportunity. Write a shift as
$2^i 65537^j 1543489^k d$, where $d$ is a product of distinct ordinary
primes from the current list of available factors. Across the 93333
intervals there are 1833526 uses of $d$ but only 1546 different values.
For each such $d$ one larger interval covers all the intervals in which
it is used. Only 793 integers pass the original necessary tests across
these 1546 larger intervals. The theorem FermatRankFamilyTable.verified
justifies reusing each checked family and filtering its candidate list
by a smaller interval. The corresponding finite data come from
audit-rank68-odd-parts.py and make-rank68-part-table.py.

The manifest `fermat-rank68-jobs.txt` lists seven initial-set files, 762
extensions, 260 middle-window files and the count theorem, in dependency
order. Its SHA-256 is
`1aced0d6a34c15936b7d004fd9b82ab923e61990139f52bbe990fb9e5456f808`.
After generating the extension files, apply `apply-rank68-checker.py narrow`
and then `apply-rank68-checker.py family --keep rank68-narrow-modules.txt`
to reconstruct this manifest. The first ten extensions retain the narrow
enumeration. The other 752 use the 36 verified subtrees assembled by
`FermatRank68PartTable`. Both methods prove the same successor inclusion.
The separate theorem `FermatRank68Distinct.bounds` transfers the count to
the variable partner and adds the two repeated odd primes and the prime 2.

## Kernel verification

All 1030 modules in the manifest passed Lean's kernel check. The complete
local verification used 1112 new Lean files, including the general lemmas,
the finite tables, the two-window sample and the total prime-count corollary.
Every final source digest matched a successful receipt. The logs contain
no warnings. The two endpoint declarations use only `propext`,
`Classical.choice` and `Quot.sound`.

The manifest modules used 29877.3 seconds of aggregate check time. The
largest individual compiler footprint in those modules was 13637337088
bytes. During the final three-slot phase, the combined peak was
31935643648 bytes. The SHA-256 of the complete ordered list of 1112 sources
is `e5bb4dad3b7a143bccfb1d0f37bd43983d4f8a069e1a681394afc033f2e13141`.
The hashes of `FermatRank68Count.lean` and `FermatRank68Distinct.lean`
are `ec4ae4ad0beea8e65513ceb8579132e77c0f88c96e2099b505690c3b7efbaccc`
and `b195afde10c855fad47cfd0f181774abe2a2a86ad5d31ef97c8bccdf4ab1fdd6`.
