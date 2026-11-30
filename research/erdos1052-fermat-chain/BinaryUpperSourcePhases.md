# Five exclusions for repeated-prime components

Assume the low branch with repeated odd primes 65537 and 1543489. For a repeated prime $b$, write $E=v_b(n)$. Each row excludes the indicated $q$ as a divisor of $b^E+1$.

| Candidate $q$ | Base $b$ | $d$ such that $E/d$ must be an odd integer | Divisor $r$ of $b^d+1$ |
|---:|---:|---:|---:|
| 27153291655592804353 | 65537 | 3670016 | 7340033 |
| 147578456180713193473 | 65537 | 50466635776 | 807466172417 |
| 4120281214752252887041 | 1543489 | 720896 | 40370177 |
| 4876602231746510979073 | 1543489 | 52953088 | 97751400449 |
| 4876602231746510979073 | 65537 | 1654784 | 1145110529 |

If $q$ divides the indicated component, modular powering at $q$ determines the exact power of two dividing $E$. Additional order tests force the odd part of $d$ to divide $E$. Thus $E\equiv d\pmod{2d}$. Modular powering at $r$ verifies $r\mid b^d+1$, so $r\mid b^E+1$. In each case $r\equiv2\pmod3$ and $r$ is coprime to $2\cdot5\cdot65537\cdot1543489$. The branch excludes such a divisor of $n$. Each repeated-prime component divides $2n$ and $r$ is odd, giving the contradiction. [First exclusion and order criterion](BinaryUpperFixedObstruction.lean) · [Other four exclusions](BinaryUpperSourcePhases.lean) · [Forbidden divisors](FermatFixed8039Phase.lean)
