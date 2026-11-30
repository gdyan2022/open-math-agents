# Multiplier restrictions in the nonsquarefree binary branch

Suppose `FermatK4MultiplierWindow.Branch n y m` holds and the binary component $2^a+1$, with $a=v_2(n)=16m$, has a square factor. The existing signed-period theorem forces $y=1543489$ and $m=12408108071t=8039\cdot 1543489\cdot t$. Write $k=\Omega(t)$, the number of prime factors of $t$ counted with multiplicity. An ordinary prime is an odd prime divisor of $n$ that occurs to exponent one.

* The prime 8039 occurs exactly once in $m$. Every prime divisor of $t$ is at least 331. Consequently $a\ge198529729136\cdot 331^k$. The witness $16544133377$ divides $65536^{8039^2}+1$. If $8039^2$ divided $m$, some ordinary prime at most $10^{18}$ would divide the binary component, contrary to the finite source exclusion.
* There are at least $50+8k$ ordinary primes, and at least 58 even when $k=0$. At least $27+8k$ exceed $10^{14}$, at least $27+8k$ exceed $3\cdot 10^{15}$, and at least $26+8k$ exceed $10^{18}$.
* The largest ordinary prime $P$ exceeds $10^{1577\cdot 4^k}$. If $t>1$, this gives $P>10^{6308}$, at least 34 ordinary primes above $10^{18}$, and $a\ge65713340344016$.
* The prime $P$ divides one of three components. For the binary component $64\mid P-1$. For the component at 65537, $16384\mid P-1$. For the component at 1543489, $131072\mid P-1$. An ordinary supplier of $P$ would itself be a larger ordinary prime.

For the size bound, write the product of $(p+1)/p$ over a prefix of ordinary primes as $N/d$. All ordinary denominators are odd. Every power of 2 supplied by that prefix survives in $N$, whereas the unitary-perfect equation gives $N\le2d$. If $d\le2^D$, the entire prefix therefore supplies at most $D+1$ powers of 2. Distinct ordinary children cancel distinct denominator primes. The remaining candidate successors have the form $2^i65537^j1543489^h$. Their parity restriction and a finite sum bound $D$. Multiplying the bit cutoff by four increases the candidate count by at most 64 and the dyadic budget by at most 256. The minimum multiplier growth of 331 gives the displayed fourth-power scaling.

The Lean endpoints are `FermatMultiplierPeriodValuation.once`, `FermatMultiplierCofactorGap.least`, `FermatMultiplierWindowAmplification.at18`, `FermatMultiplierConsequences.ordinary_bound`, and `FermatLargestOrdinarySource.distant`. All estimates are conditional on the stated branch.
