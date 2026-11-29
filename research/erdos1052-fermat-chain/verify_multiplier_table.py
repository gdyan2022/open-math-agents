"""Replay the low-branch divisor certificates and the squarefree cutoff."""
from json import loads
from math import gcd, isqrt, prod
from pathlib import Path

root = Path(__file__).resolve().parent
data = loads((root / "multiplier-witnesses.json").read_text())
z = 65537
core = {3,5,7,19,31,223,607,3967,7933,19423}

def small_prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))

proven = set()
for number, a, factors in data["pocklington"]:
    p = int(number)
    primes = [(int(q), e) for q, e in factors]
    F = prod(q**e for q,e in primes)
    assert (p-1) % F == 0 and 1 < p < F*F
    assert pow(a,p-1,p) == 1
    for q,e in primes:
        assert e > 0 and (q in proven or (q <= 1_000_000 and small_prime(q)))
        assert gcd(pow(a,(p-1)//q,p)-1,p) == 1
    proven.add(p)
excluded = set()
for d, factor, source in data["two_block"]:
    b = int(factor)
    D = 2**(16*d) + 1
    assert D % (z*b) == 0
    c = D//(z*b)
    assert b%3 == c%3 == 2 and gcd(b,c) == gcd(b*c,2*5*z) == 1
    excluded.add(d)
for d,q in data["direct_gap"]:
    assert small_prime(q) and q < 40423 and q != 2 and q not in core
    assert pow(2,16*d,q) == q-1
    excluded.add(d)
for d,number,r in data["large_source"]:
    p = int(number)
    assert p in proven and p>=17_000_000 and pow(2,16*d,p)==p-1
    assert (p+1)%r==0 and small_prime(r) and 2<r<40423 and r not in core
    excluded.add(d)
assert all(q in excluded for q in range(3,101) if small_prime(q))
print("Verified",len(data["two_block"]),"coprime splits,",len(data["direct_gap"]),
      "small source divisors and",len(data["large_source"]),"large ordinary sources.")
print("Every odd prime below 101 is excluded.")
cap = 382804496
count = 0
matches = []
for u in range(1,cap//(16*40423)+1,2):
    if any(u%d==0 for d in excluded):
        continue
    for y in range(1+192*((40423-1+191)//192), min(17_000_000,cap//(16*u)+1),192):
        count+=1
        if pow(2,16*u,y)==y-1:
            matches.append((16*y*u,y,u))
assert matches == [(382804496,67777,353)]
print("Binary common-divisor cutoff:",count,"pairs;",matches)

