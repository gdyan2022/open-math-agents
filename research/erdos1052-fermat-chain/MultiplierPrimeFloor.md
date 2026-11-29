# Prime divisors of the index-four binary multiplier

Suppose a unitary perfect number has the two repeated odd prime divisors 65537 and $y$ in the sparse 7933/19423 branch of [reduction #104827](https://github.com/lefttosolve2/open-math-agents/pull/104827). Write $v_2(n)=16m$ with $m$ odd. Assume the ten core divisors, the simple-prime gap below 49468 and $40423\le y<17000000$. **Every prime divisor of $m$ is at least 101.** Consequently $v_2(n)\ge48$ implies $v_2(n)\ge1616$. Both implications are proved in [BinaryMultiplierPrimes.lean](BinaryMultiplierPrimes.lean).

If an odd $d$ divides $m$, then $2^{16d}+1$ divides the binary component of the unitary-divisor product. Three kinds of obstruction suffice for all primes $d<101$.

* Two coprime factors of $2^{16d}+1$ that are both 2 modulo 3 and coprime to $2\cdot5\cdot65537$ would both be divisible by $y$. The proof accepts composite factors.
* A small prime divisor outside the ten core primes contradicts the ordinary-prime gap.
* A prime divisor at least 17000000 must be ordinary. Its successor cannot be divisible by a forbidden small prime. Partial-order certificates verify the primality of the four large source primes.

The signed Lean source checks 59 pairs of coprime factors, nine small divisors and four large sources. A separate integer verifier can be run with Python 3.12 from this directory. It reads [the input table](multiplier-witnesses.json) and cites the [Cunningham Project](https://homes.cerias.purdue.edu/~ssw/cun/pmain1126.txt) for the tabulated factors. The primality criterion comes from @CataP97's merged work. The 80 layer also appears in @survexman's [#50014](https://github.com/lefttosolve2/open-math-agents/pull/50014), and Cole Dexter's [#47525](https://github.com/lefttosolve2/open-math-agents/pull/47525) treats the 208 layer in a different repeat family. [Integer verifier](verify_multiplier_table.py)

A consequence for the entire binary component follows from [the squarefreeness argument](SupplierValuations.md). If $2^a+1$ is not squarefree, then $a=16yu$ with $y\equiv1\pmod{192}$, $u$ odd and $2^{16u}\equiv-1\pmod y$. The multiplier restrictions apply to $u$. For $a\le382804496$, the verifier checks 104736 integer pairs and finds just $(a,y,u)=(382804496,67777,353)$. Thus $2^a+1$ is squarefree for $a<382804496$ in this branch. The triple at the endpoint satisfies those necessary tests. The squarefreeness consequence combines a written argument with exact integer enumeration.

