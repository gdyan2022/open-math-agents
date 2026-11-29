"""Exact reciprocal bounds for the first two ordinary primes outside the core."""
from fractions import Fraction as F
from functools import cache
from itertools import combinations
from math import isqrt, prod

CORE = (3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423)
OPEN = (223, 7933, 19423)
G = prod(1 + F(1, p) for p in CORE)


@cache
def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def core_rows():
    found = {}
    for n in range(1, len(OPEN) + 1):
        for subset in combinations(OPEN, n):
            rows = []
            h = 2 * prod(subset)
            while h - 1 <= 10_000_000:
                if prime(h - 1):
                    rows.append(h - 1)
                h *= 4
            if rows:
                found[subset] = rows
    assert found == {(223,): [1783], (7933,): [63463, 1015423],
                     (19423,): [155383], (223, 19423): [8662657]}
    return found


def needed_composites():
    assert not prime(2**23 - 1) and not prime(2**29 - 1)
    assert all(not prime(2**i * 65537 - 1) for i in (4, 6, 8, 10, 12))
    sophie = [2*y-1 for y in range(25000, 25112)
              if y % 3 == 1 and prime(y) and prime(2*y-1)]
    assert sophie == [50221]


def four_series(height):
    # For t=height-1, path weight <2/(height-2). Further heights grow by 4.
    return F(8, 3*(height-2))


def mixed(lower):
    return F(8, 3) * (F(lower, lower-1)**2 - 1 - F(2, lower))


def tail(branch, ordinal, x):
    low = branch == "low"
    lower = 40423 if low else 25000
    if ordinal == 11:
        old = F(4, 8662657-1) + F(2, 1015423-1)
        mersenne = F(2, 524287-1) + four_series(2**31)
    else:
        old = F(8, x)
        mersenne = four_series(2**31)
    yterm = F(8, 3*x)
    zterm = four_series(2**14*65537 if low else 4*167772161)
    return old + mersenne + yterm + zterm + mixed(lower)


def check():
    assert G == F(68719476736, 34360432957)
    core_rows()
    needed_composites()
    for branch, ordinal, x, lower_q in (
            ("low", 11, 262147, None), ("high", 11, 200000, None),
            ("low", 12, 2500000, 63463), ("high", 12, 40000000, 50221)):
        y, z = (40423, 65537) if branch == "low" else (25000, 167772161)
        known = G * (1+F(1, 2**48)) * (1+F(1, y*y)) * (1+F(1, z*z))
        if lower_q:
            known *= 1+F(1, lower_q)
        total = tail(branch, ordinal, x)
        # If the sum of positive reciprocal weights is <=t<1, then the
        # product of their (1+r) factors is at most 1/(1-t).
        assert 0 < total < 1 and known < 2*(1-total)
        # Display only; the four assertions use exact rational arithmetic.
        print(branch, ordinal, x, "tail ppm", round(float(total*10**6), 7),
              "permitted ppm", round(float((1-known/2)*10**6), 7))


if __name__ == "__main__":
    check()
