# A 66-prime lower bound in the period-8039 branch

Lean verified that every number in the low-index period-8039 branch with
repeated odd bases 65537 and 1543489 and a nonsquarefree binary component
has at least 66 distinct odd prime divisors of exponent one. Together with
2 and the two repeated odd prime bases, this gives at least 69 distinct
prime divisors. The established period classification also gives this
conclusion with a variable partner in the same branch. A counterexample
to the bound would have at most 64 ordinary primes because their count is
even. Consequently the number of prime-power components would be at most 67.

## Product after deleting one component

Write $a=v_2$n$$, $D=2^a+1$, and let $R$ be the product of the
noncore ordinary primes which do not divide $D$. The established
component divisibility supplies $2^a D R \mid n$. The powers of two in
the ordinary shifts give $2^{a-37-b}<2R$, where $b$ counts the noncore
ordinary primes that divide $D$.

A prime power deleted from $n$ can meet at most one of $2^a,D,R$.
If it is the binary power, both $D$ and $R$ remain. For an odd prime
dividing $D$, both $2^a$ and $R$ remain. For any other odd prime,
both $2^a$ and $D$ remain. Hence for every component, the product
after its deletion exceeds $2^E$ whenever $E+38+b\le2a$. This
is the general theorem `FermatErasedComponentLower.lower`. Its proof also
works when the partner is not fixed, under the branch assumptions and
evenness of the two odd exponents.

`FermatErasedProductBound.impossible` uses a component-selection theorem
at one below the remaining cardinality. This bounds the product of
all remaining components except one. The identity of the deleted component
may vary because the lower bound holds for every component. In this
application $a\ge198529729136$, so the verifier may use
$E=397059458144$. All comparisons involving $2^E$ remain symbolic.

## Coverage and numerical cross-check

The ten core primes, the earlier 16-prime bound in the middle window,
and the nine covering intervals at the lower cutoff yield 7321
middle-window nodes and 832 exact prefixes. Their extensions comprise
34520 nodes: 28881 enumerate possible next ordinary primes and 5639
end at a component-product bound. Before applying the deletion theorem,
the corresponding direct search needed 38974 extension nodes. The
largest inferred upper endpoint is 409212168880123911712820318349 (99 bits).
A second product comparison often shortens the interval before testing
its members; the largest endpoint actually enumerated is
79228918091171933001669934590 (97 bits). The largest exponents evaluated
by the numerical Fermat tests are no greater than these endpoints, and
all powers are reduced modulo the tested candidate.

An independent computation covers 361 starting configurations and 37417
nodes without the deleted-component bound. Its frozen certificate is
`direct_rank_66_8039_standard_onecut_24_clip.json`, SHA-256
0ad0b7184ec1ae828729d5fb4ba1f7075f1a5807ffb554bd11129af700309312.
The middle-window proof matches 351 of these configurations, accounting for
37399 of the 37417 nodes in the independent tree. It reaches 481 additional
configurations. Each of its 832 exact configurations has one matching call
from the middle-window proof and one completed extension. Across the
generated extensions, 26047 steps are copied directly from that certificate,
6994 use the local comparison, and 1479 cover additional states. Every
step is submitted to the Lean kernel, including the independently produced
bounds.

The files `make-rank66-middle.py`, `make-rank66-extensions.py`,
`check-rank66-one-window.py`, and `rank66-reviewed-paths.py` produce the
956 modules. Their sources total 92,532,590 bytes. A scan of all 956 files found no direct evaluation of the three fixed
threshold powers of two. The finite decision procedures use the kernel.
The manifest `fermat-rank66-jobs.txt` has SHA-256
afee7c0a25ad02d4e26ed2b7eb7ab1e84a405d58c96d52decee17f542fafe24c.
The terminal declarations are `FermatRank66Midwindow.count` and, in a
separate module, `FermatRank66Distinct.bounds`.

## Kernel verification

All 956 modules in the manifest passed with no warnings. The six general
lemmas for deleting a component and the distinct-prime corollary also
passed. The SHA-256 digests of all 963 source files match their successful
receipts. The core checks took 26,331.4 seconds in total. The peak observed
for one Lean process was 10,247,405,568 bytes in FermatRank66Extra448.lean.

The fixed-partner theorem took 6.0 seconds and the variable-partner
corollary took 6.2 seconds. Both use only the standard axioms propext,
Classical.choice, and Quot.sound. The final source digests are

- FermatRank66Count.lean, 393a6e60e511a1491f25afcb6cd4aedf5481df404ea456d64300527b9f3b157a.
- FermatRank66Distinct.lean, c750561461cd1606caed0133d43fcbde2fcaec105f6708379091b4b1f1c7c45e.
