# Fifty-two ordinary primes at the remaining partner

Assume the eight hypotheses of the low branch with repeated partner $1543489$. If the binary shift has a square prime divisor, $n$ has at least 52 odd prime divisors of exponent one. [Formal count](BinaryFixed8039FiftyTwo.lean)

The first window has cutoff $10^{14}$ and contains 191 possible primes outside the core. For any known subset $Y$ of the ordinary divisors, the product of the abundance factors over the ten core primes together with $Y$ is a known reduced rational $N/d$. If there were at most 50 ordinary primes in total, there would be at most $R=53-(10+|Y|)$ remaining components, including the binary component. Its size would satisfy
\[
2^{v_2(n)}\le (2Rd)^{2^{R-1}}.
\]
The number $53$ comprises 50 ordinary primes and the three components at $2$, $65537$, and $1543489$. [Prefix estimate](BinaryPrefixComponentBound.lean)

The finite verification makes 170 binary choices. At each terminal selection it obtains either an incompatible local abundance estimate or a prefix for which $\lceil\log_2(2Rd)\rceil\,2^{R-1}<198529729136$. This contradicts the proven lower bound for $v_2(n)$. The number of ordinary primes is even on the low branch, giving the stated count. [Complete window](BinaryFixedPool8039LargeComplete.lean) · [Selection constraints](BinaryFixed8039Window.lean) · [Exponent lower bound](BinaryLastPeriod.lean)
