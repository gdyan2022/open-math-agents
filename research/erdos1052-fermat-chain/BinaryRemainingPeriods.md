# A finite divisibility test for the binary component

Assume the eight hypotheses of the low branch. Write (a=v_2(n)=16m) and (D=2^a+1). For each of 122 listed pairs ((e,k)), form the positive integer (b=e(192ek+1)). Then (D) has a square prime divisor **if and only if** at least one of these integers divides (m). This gives an exponent-independent test using only integer remainders on (m). The equivalence applies to multipliers of numbers satisfying the branch hypotheses. The existence of such a number realizing any candidate is open. [Branch and 425-pair theorem](BinaryPartnerPeriod.md) · [122 pairs](BinaryOrderWitnessData.lean) · [Boolean test and equivalence](BinaryOrderDivisibility.lean)

## Excluding 303 pairs

Of the original 425 pairs, 191 supply a divisor (dmid ye) and an integer (qmid 2^{16d}+1) with (q=2mod 3) and (65537
mid q). The root residue theorem excludes these rows. Another 106 pairs give primes (q,r), with (qmid 2^{16d}+1), (q
e y,65537,2), and (rmid q+1). Unitary perfection forces the ordinary prime (q) to supply (r). The resulting (r<40423) lies outside the allowed core. The two groups use 403 recursive primality certificates. Six further rows have impossible multipliers divisible by (251,353,383,467,491,) or (1511). The case (491) uses the explicit factor (15269776927031139521). [Arithmetic predicates and certificates](BinaryOrderWitnessData.lean) · [First check group](BinaryOrderWitnessPart00.lean) · [Last check group](BinaryOrderWitnessPart08.lean) · [Complete exclusion](BinaryRemainingPeriods.lean)

For the reverse implication, put (Y=192ek+1>1). Each remaining row satisfies (Ymid 2^{16e}+1), as checked by modular exponentiation. If (eYmid m), then (emid m) and (m/e) is odd, so (Ymid D). Also (Ymid m), whence (Ymidgcd(a,D)). The radical identity now gives the square divisor. This direction uses the arithmetic value of (Y) and works independently of the identity of the repeated prime in (n). [Radical identity](BinaryRadicalCriterion.md) · [Reverse implication](BinaryOrderDivisibility.lean)

The least value of (16b) in this list is **9,832,029,136**, at ((e,k,Y)=(1789,1,343489)). Thus all (a<9,832,029,136) on the branch give squarefree (D). If (m) is a product of two primes and (D) has a square prime divisor, the period argument gives (m=eY), and the table also gives **(ale23,567,872,134,736)**. [Bounds on the exponent](BinaryRemainingPeriods.lean)
