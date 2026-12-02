# The nonminimal odd multiplier at period 8039

Let n meet the low-index unitary-perfect branch hypotheses, let the two repeated odd primes be 65537 and 1543489, and suppose the binary component 2^a+1 is not squarefree. The nonminimal hypothesis is m ≠ 12408108071. The kernel-checked theorem FermatRank70Nonminimal.count gives at least 70 ordinary odd prime factors, where ordinary means exponent one in n.

FermatMultiplierConsequences.nonminimal supplies the lower bound a ≥ 65713340344016. For a putative solution with at most 68 ordinary primes, deleting any one prime-power component still leaves a product greater than 2^131426680645664. FermatVariablePrefixMass.bound obtains this estimate from the actual valuation and retains it after removing any known prefix. FermatVariableOrdinaryMass.finish and FermatVariablePrefixClip.clipped keep the exponent symbolic; the certificate evaluates integer exponents, ordinary components, and rational comparisons.

The middle-window search has 4417 nodes at the cutoff 3·10^15. It uses nine previously verified sets of conditions for the window at 10^14 and the presence of at least 16 additional ordinary primes through 3·10^15. Exactly 159 prefixes require explicit continuation. They have 983 nodes, with 631 ordinary-successor ranges and 352 terminal product bounds.

The independent certificate for 361 prefixes has SHA-256 `94ed7bca366cfbba0faafb69eb66015bd184ffe55b68043cbcb03d87038c65cc`. It records 1165 nodes. The stronger middle-window bounds already eliminate 217 of its prefixes. The formal continuation uses all 596 independently computed successor lists, 352 independent terminal traces, and 35 additional nodes. The union of the independent and formal initial lists contains 376 different prefixes.

The arithmetic uses the established cutoff at 10^30 with 24 reserved components. Every child in each proposed successor interval must pass both modular Fermat tests and must occur in the certified finite list. At each terminal, successive component upper bounds and the product after one deletion give a contradiction. Parity of the number of ordinary primes changes the exclusion of at most 68 into the stated lower bound of 70.

## Kernel verification

All 171 manifest modules and their five new general dependencies passed. Every source digest matched a successful receipt, and the logs contain no warnings. The endpoint uses only propext, Classical.choice and Quot.sound. The 171 modules took 2310.5 seconds in aggregate, and the largest individual compiler process tree used 9121660928 bytes. The manifest SHA-256 is `435cd603e5c299e5835ecd104b2beb16edf98e79b10249c8d13495183bd15661`. The endpoint source SHA-256 is `3dcf07c3db7c8c73e3d28c511c71561dde7ff0b6c3f8dbe3e7975fb177b831e1`.
