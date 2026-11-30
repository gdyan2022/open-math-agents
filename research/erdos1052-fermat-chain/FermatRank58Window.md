# At least 58 ordinary primes in the nonsquarefree binary branch

Let $n$ satisfy the hypotheses of `FermatK4MultiplierWindow.Branch n y m`, and write $a=v_2(n)=16m$. Suppose $2^a+1$ is not squarefree. The signed-period theorem forces $y=1543489$. The ordinary odd prime factors of $n$, each of valuation one, then number at least **58**. The two repeated odd primes and 2 are additional, so $n$ has at least **61 distinct prime factors**.

The theorem `FermatRank58Midwindow.count` proves this by contradiction. The ordinary count is even. If it were at most 56, a finite case split would cover the possible ordinary primes up to $3\cdot 10^{15}$. For each surviving prefix, the exact rational abundancy and a lower bound on the product of the remaining prime-power components bound the available positions. All leaves of the 1,321-node decision tree contradict the assumed count.

`FermatRank58Context` relates these finite tests to the hypothesized integer. `FermatRankMassLookahead` proves the bound for a sequence of residual components. The final theorem and its supporting files were checked serially by Lean. This conclusion concerns the stated branch of Erdős problem 1052. The existence of such an integer remains open.
