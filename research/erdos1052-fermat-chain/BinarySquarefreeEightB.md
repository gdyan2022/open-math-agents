# Squarefreeness through eight billion and forty ordinary primes

On the low-index sparse rank-two branch of Erdős 1052, let \(a=v_2(n)=16m\) with \(m\) odd and \(D=2^a+1\). For the eight hypotheses of \(\texttt{FermatK4MultiplierWindow.Branch}\), **if \(a\le8{,}000{,}000{,}000\), then \(D\) is squarefree**. For the ordinary-prime count also assume \(y\ne65537\), \(4\mid v_y(n)\), and \(a\ge48\). When \(D\) has a square prime divisor, **at least 40 distinct odd primes occur to exponent one in \(n\)**. Together with \(y\) and \(65537\), that gives at least 42 distinct odd prime divisors. [Both Lean theorems](BinarySquarefreeEightB.lean)

Suppose \(D\) has a square prime divisor. The earlier bound gives \(a>1{,}929{,}379{,}895\). The repeated partner satisfies \(m=yu\) and \(y\mid2^{16u}+1\). A prime divisor of \(D\) other than 65537 is \(1\) modulo 192. In the bounded window the prime floor for factors of \(m\) forces \(u\) to be prime. The order modulo \(y\) then gives \(y=192uk+1\). [Earlier interval](ExtendedBinarySquarefreeBound.md) · [Residue of a binary prime](BinarySeedResidues.lean)

An exhaustive finite check uses the actual bound on \(k\) at each \(u\). The possible indices \(251,307,379,421,457,467,599,757,1511\) are excluded by factor or successor certificates. The remaining row has \(u=751\) and \(y=432577\). Since \(y\mid m\), the factor \(27684929\) of \(2^{16y}+1\) must divide \(D\). Its residue is 2 modulo 3 and it is coprime to \(2\cdot5\cdot65537\). The branch would require \(432577\mid27684929\), which fails. [Finite table and factor certificates](BinarySquarefreeEightB.lean)

Let \(j\) count the ordinary odd primes. It is even in this branch. If \(j<40\), then \(j\le38\). The unconditional estimate for the binary exponent gives
\[
 a\le34+66+74+115(2^{26}-1)=7{,}717{,}519{,}419.
\]
The interval theorem now forces \(D\) to be squarefree. [Exponent estimate](LowMultiplierOrdinaryCounts.lean) · [Squared-prime count](BinarySquarefreeEightB.lean)

The uniform upper bound for \(a\) over the whole branch remains open.
