# At least 64 ordinary prime divisors in the period-8039 branch

The Lean kernel verified the following implication. If
`FermatK4MultiplierWindow.Branch n 1543489 m` holds and the binary
component `FermatBinaryPartition.seed n` is not squarefree, then at least
64 distinct odd prime divisors of \(n\) have exponent one. The three other
prime divisors are 2, 65537, and 1543489. This is a necessary condition for
a solution on this branch of the Erdős 1052 problem.

The number of ordinary primes is even, so a counterexample has at most
62. Such a number has at most 65 unitary components. The existing
component-product lower bound gives \(n>2^A\) for \(A=595589187300\).
All comparisons with this lower bound use exponents. No calculation
constructs the integer \(2^A\).

The middle window extends to \(3\cdot10^{15}\). Its actual set \(X\) of
noncore ordinary primes has at least 16 members. Its restriction to
\(10^{14}\) belongs to one of the nine verified intervals. At a node with
mandatory set \(Y\) and allowable set \(P\), a small interval can meet
the node only if its lower set is contained in \(P\) and \(Y\)'s small members
belong to its upper set. The Lean verifier checks these implications and
starts from the whole admissible middle window. Its 6495 nodes leave
577 exact middle prefixes.

For each exact prefix, the abundance and the 24 unitary components above
\(10^{30}\) bound its next ordinary prime; these are the same verified
lemmas used for the 62-prime bound. The maximum required upper endpoint
is 178857462232184341493121251, a number of 88 bits. A hypothetical
next prime must lie in the finite list obtained by factoring its shift
into admissible ordinary factors and powers of 2, 65537, and 1543489.
It must pass the Fermat tests at bases 2 and 3. The component-product
upper bound further shortens many intervals. The new lemma
`FermatOrdinaryCutRestrict.shorter` proves membership at that shorter
endpoint before the kernel evaluates the modular tests.

There are 11737 successor-tree nodes: 8966 branch over actual
candidate intervals and 2771 terminate with a component-product bound.
For 328 of the middle prefixes, the independent review file
`direct_rank_64_8039_standard_onecut_24_clip.json` supplies the same
steps. The producer reads its frozen SHA-256
`33bdb5f0121da9fab8c9e7af1865acfeafcab6322b3c3bc9fab08d4a1becdde4`
and reuses 11216 steps exactly. Twelve steps use the local comparison.
A further 509 nodes cover the additional verified middle prefixes.
The 33 other independent starting prefixes are discharged earlier in the
middle-window proof. Each terminal and successor inclusion is a Lean proof.
The separate review in `Rank64Handoff8039.md` checks the correspondence
from the generated sources, including all 577 initial lists.

The producers are `make-rank64-middle.py`, `make-rank64-extensions.py`,
`rank64-boxes.py` and `rank64-reviewed-paths.py` together with the shared
`check-rank62-one-window.py`. `audit-rank64-trees.py` compares the shared
subtrees. The manifest is `fermat-rank64-jobs.txt`, and the last module is
`FermatRank64Count.lean`.


All 707 modules in the manifest passed the serial Lean kernel check. Their
recorded check times sum to 10,846.6 seconds. The largest single-process
memory reading was 9,660,809,216 bytes in FermatRank64Tree202.lean. The 203
middle-tree files emit unused-parameter linter messages because some terminal
nodes do not need the cardinality, interval, or context argument. All
remaining modules have no linter warnings.

The fixed-partner theorem FermatRank64Midwindow.count took 5.8 seconds.
The separate corollary FermatRank64Distinct.bounds also took 5.8 seconds.
It uses the established period classification to give the bounds 64 and
67 for any partner parameter satisfying the same branch hypotheses with a
nonsquarefree binary component. Both declarations depend only on propext,
Classical.choice, and Quot.sound. Every checked source digest matched its
receipt, including the last two:

- FermatRank64Count.lean — 218056ccaef289021a4e88d7cde55b3ebf0ea8aba56def106d050a4600713788.
- FermatRank64Distinct.lean — 89a2ddf036c4172fc1cb132976b4cc2c8bfb2d0d9a5195b197203ca30c0857bd.
