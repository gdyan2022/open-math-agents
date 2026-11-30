# At least 60 ordinary odd primes in the nonsquarefree binary branch

Suppose $n$ satisfies the hypotheses of FermatK4MultiplierWindow.Branch, and $2^a+1$ has a square factor, where $a=v_2(n)$. The known period sieve forces the two repeated odd primes to be 65537 and 1543489. FermatRank60Midwindow.count proves that $n$ has at least **60 additional odd prime factors**, each of valuation one. Counting 2 and the two repeated primes gives **at least 63 distinct prime factors**. FermatRank60Distinct.bound also retains the lower bound $53+8\Omega(t)$ for the total, with $a=16\cdot12408108071t$.

The ordinary count is even. The proof therefore assumes there are at most 58 ordinary primes. A decision tree with 3,233 nodes covers the admissible ordinary prime sets up to $3\cdot10^{15}$. For 34 prefixes, the initial inequalities leave open a possible continuation. The proof enumerates the eligible next ordinary primes and applies rational bounds on abundancy and the remaining number of prime factors. These continuation trees contribute 1,488 nodes. Every leaf contradicts the assumed count.

The 3,233 coverage nodes are distributed across 102 Lean modules, and the continuation nodes across 87 modules. The counts describe the finite proof certificate. The theorem concerns this branch of Erdős problem 1052. The existence of an integer in the branch remains open.
