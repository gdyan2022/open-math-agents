"""Integer certificates for the low- and high-index ordinary prime counts."""
from fractions import Fraction as F
from math import isqrt

G = F(68719476736, 34360432957)
q0, threshold = 63463, 2**34
lower_y = 40423
D_low = G.denominator * 177481 * 2500000 * 26100000000
D_high = G.denominator * 155383 * 40000000 * 26100000000
assert 28 * D_high < 2**117 and 117 * 2**13 < 2**20
assert 8 * D_low < 2**112 and 112 * 2**3 < 1616
assert 12 * D_low < 2**113 and 113 * 8 < 1616

# Certificates that the low-branch phase f % 32 = 16 is impossible.
# Primality of the two larger divisors is proved in the cited merged Lean file.
for p, blocked in ((4365089, 17), (38899171806337, 23)):
    assert pow(65537, 16, p) == p-1 and (p+1) % blocked == 0
    assert all(blocked % d for d in range(2, isqrt(blocked)+1))

remaining = (1 + F(1, 2**48)) * (1 + F(1, lower_y**4)) * (1 + F(1, 65537**16))
pair = 1 + F(1, q0) + F(q0+1, threshold)
assert G * remaining * pair < 2 * (1-F(4, 10**7))
W = threshold * 4*10**9
assert 177481 * 2500000 * 10**7 < W
D = G.denominator * W
C = 12**8 * 10**4 * 8**2 * 6
assert (1+F(1,49468))**6 < 2
assert 2**39 * W * C * D**15 < 2**1608 * lower_y**4
print("W =", W, "D =", D, "C =", C)
print("low: a+1 < 1608; high: a < 958464")
