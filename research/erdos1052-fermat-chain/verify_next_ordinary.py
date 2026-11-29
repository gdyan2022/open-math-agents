"""Check the eleventh ordinary prime bound in the 7933/19423 family."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import isqrt, prod

PRIME_LIMIT = 6_000_000
PARTNER_LIMIT = 1_200_000
SCALE = 10**18
CORE = (3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423)
HEADS = (223, 7933, 19423)


def sieve(limit):
    flags = bytearray(b"\x01") * (limit + 1)
    flags[:2] = bytes(2)
    for p in range(2, isqrt(limit) + 1):
        if flags[p]:
            flags[p*p::p] = bytes((limit - p*p) // p + 1)
    return flags


prime = sieve(PRIME_LIMIT)


def trial_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def ceiling(numerator, denominator):
    return (numerator + denominator - 1) // denominator


def possibly_prime(p):
    if p <= PRIME_LIMIT:
        return bool(prime[p])
    # Each division can certify a composite. Every other candidate is retained.
    return all(p % q for q in range(2, 72) if prime[q])


@cache
def path_bound(p):
    """Upper bound for SCALE times the reciprocal sum along one path from p."""
    if p > PRIME_LIMIT:
        return ceiling(2*SCALE, p-1)
    # The next prime is c*p-1. An odd factor of c<446 would be below 223.
    # Those odd targets are absent or already supplied by another core vertex.
    alternatives = [ceiling(2*SCALE, 446*p-2)]
    for c in (2, 8, 32, 128):
        parent = c*p-1
        if possibly_prime(parent):
            alternatives.append(path_bound(parent))
    return ceiling(SCALE, p) + max(alternatives)


def core_extensions():
    choices = {h: [] for h in HEADS}
    for size in range(1, len(HEADS) + 1):
        for subset in combinations(HEADS, size):
            height = 2*prod(subset)
            while height-1 <= 10_000_000:
                p = height-1
                if p >= 49468 and p % 3 == 1 and trial_prime(p):
                    for head in subset:
                        choices[head].append(p)
                height *= 2
    assert choices == {223: [8662657], 7933: [63463, 1015423], 19423: [155383, 8662657]}
    return choices


def single_partner(y, cutoff):
    # Terminals with odd part exactly y have heights 2^i*y. Modulo 3 fixes
    # the parity of i. For the remaining heights H,4H,... use their entire tails.
    height = y * (2 if y % 3 == 1 else 4)
    bound = 0
    while height-1 <= PRIME_LIMIT:
        p = height-1
        if p >= cutoff and prime[p]:
            bound += path_bound(p)
        height *= 4
    return bound + ceiling(8*SCALE, 3*(height-2))


def verify(cutoff, y_min, y_max, z_min, low):
    assert cutoff >= 49468 and y_min >= 25000
    assert 2*223*min(cutoff, y_min) > 10_000_001
    known_paths = 0
    for choices in core_extensions().values():
        options = [path_bound(p) for p in choices if p >= cutoff]
        known_paths += max([ceiling(2*SCALE, 10_000_000-1)] + options)

    mersennes = [2**i-1 for i in range(2, 31)]
    pure_two = sum(path_bound(p) for p in mersennes if p >= cutoff and trial_prime(p))
    pure_two += ceiling(2*SCALE, 2**30-2)

    partner = max(single_partner(y, cutoff)
                  for y in range(y_min, min(y_max, PARTNER_LIMIT)+1) if prime[y])
    if y_max > PARTNER_LIMIT:
        partner = max(partner, ceiling(2*SCALE, PARTNER_LIMIT-1))
    if low:
        assert z_min == 65537
        candidates = [2**i*z_min-1 for i in range(2, 14, 2)]
        other = sum(path_bound(p) for p in candidates if p >= cutoff and trial_prime(p))
        other += ceiling(8*SCALE, 3*(2**14*z_min-2))
    else:
        other = ceiling(2*SCALE, z_min-1)

    size = Fraction(1, y_min) + Fraction(1, z_min)
    mixed = 2*size**2 / (1-size) / (1-Fraction(1, min(y_min, z_min)**2))
    tail = Fraction(known_paths + pure_two + partner + other, SCALE) + mixed
    f, e = (4, 16) if low else (2, 2)
    front = prod(Fraction(p+1, p) for p in CORE)
    front *= (1+Fraction(1, 2**48)) * (1+Fraction(1, y_min**f)) * (1+Fraction(1, z_min**e))
    gap = 1-front/2
    assert 0 < tail < gap
    return tail, gap


if __name__ == "__main__":
    for branch, x, y, cap, z, low in (
        ("low", 177482, 40423, 16999999, 65537, True),
        ("high", 155384, 25000, 1005996, 167772161, False),
    ):
        tail, gap = verify(x, y, cap, z, low)
        print(f"{branch}: eleventh ordinary prime < {x}. "
              f"Tail {float(tail*10**6):.7f} ppm, gap {float(gap*10**6):.7f} ppm.")
