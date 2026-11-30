# Ordinary prime count for a larger multiplier

Suppose the eight low-branch hypotheses hold and $2^{v_2(n)}+1$ has a square prime divisor. Write $v_2(n)=16m$ and $m=8039\cdot1543489\cdot h$. Then the number $j$ of odd primes occurring to exponent one in $n$ satisfies
\[
j>50+7\Omega(h),
\]
where $\Omega$ counts prime factors with multiplicity. Moreover $j$ is even, so the respective lower bounds for $\Omega(h)=0,1,2,3,4$ are 52, 58, 66, 72, and 80. [Formal inequality](BinaryFixed8039ScaledRank.lean) · [Multiplier factorization](BinaryLastPeriod.lean)

The same 170 membership decisions used in the fixed 52-prime bound suffice. At each of its 25 terminal prefix comparisons, the constants $R$ and $b$ satisfy $R\ge7$, $b\ge2$, and $b2^{R-1}<198529729136$. For $t$ extra prime factors, the residual capacity increases to $R+7t$. Its contribution to the exponent estimate is bounded by $(b+t)2^{R+7t-1}\le b2^{R-1}193^t$. The growth of the actual binary exponent is at least $198529729136\cdot193^t$, giving a contradiction. [Fixed-window certificate](BinaryFixed8039FiftyTwo.md) · [Exponent growth](BinaryLastPeriod.lean)
