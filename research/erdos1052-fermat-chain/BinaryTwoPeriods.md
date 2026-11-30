# Two binary periods on the low branch

Assume the eight hypotheses in the low-branch structure. Write $a=v_2(n)=16m$ and $D=2^a+1$. Then $D$ has a square prime divisor exactly when $800595709\mid m$ or $12408108071\mid m$. If this happens, the repeated partner $y$ and the order of $-65536$ modulo $y$ must occur in the same row below. [Formal theorem](BinaryTwoPeriods.lean)

| Order | Partner $y$ | Required divisor of $m$ | $16ey$ |
|---:|---:|---:|---:|
| 1021 | 784129 | 800595709 | 12809531344 |
| 8039 | 1543489 | 12408108071 | 198529729136 |

Below $a=2472239549392$, every exponent except the two in the last column gives squarefree $D$ on this branch. Any extra prime factor in $m/(ey)$ would be at least 193. Existence of a unitary perfect number at either exponent remains open here. The exponent of the repeated partner in $n$ is divisible by four in both rows. [Multiplier growth](BinaryRamifiedMultiplierSize.lean) · [Partner exponent](BinaryFixedPartnerPhase.lean)

Starting from five orders, take a window $B$ for each of the three partners below. Every ordinary prime $p$ outside the ten known primes with $p\le B$ appears in the corresponding list. Its smaller ordinary prime divisors in $p+1$ precede it in the list. Explicit proper divisors exclude all composite candidates required for completeness. The product over the selected entries must satisfy both bounds from the abundance identity. Exact rational products, forced divisors and the uniqueness of an ordinary supplier exclude every selection. [Initial five](BinaryFivePeriods.md) · [Completeness proof](BinaryOrdinaryPoolCheck.lean) · [Abundance bounds](BinaryFixedPoolUniform.lean)

| Order excluded | Partner $y$ | Cutoff $B$ | List size | Checked comparison |
|---:|---:|---:|---:|---|
| 2851 | 5473921 | 20000000000000 | 125 | [Proof](BinaryFixedExclusion2851.lean) |
| 3733 | 1433473 | 200000000000 | 50 | [Proof](BinaryFixedExclusion3733.lean) |
| 7529 | 1445569 | 64000000000 | 47 | [Proof](BinaryFixedExclusion7529.lean) |
