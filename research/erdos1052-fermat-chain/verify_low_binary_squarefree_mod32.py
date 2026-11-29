"""Second cutoff certificate using y = 1 modulo 32 and the full partner interval.

Run with mise exec python@3.12.13 -- python3 -I verify_low_binary_squarefree_mod32.py.
"""

from math import gcd, isqrt


CAP = 795904976
Z = 65537
LOW = 40423
HIGH = 17000000
BASE = {251, 353, 421, 463}
OLD_SPLITS = {
    229: 14657, 257: 82241, 307: 78593, 311: 159233,
    347: 44417, 401: 51329, 709: 45377, 757: 48449,
}
ROOTS = [
    (246603184, 44417, 347), (329326864, 51329, 401),
    (338174992, 82241, 257), (375900752, 102593, 229),
    (386048816, 78593, 307), (514756688, 45377, 709),
    (586814288, 48449, 757), (792343408, 159233, 311),
    (795904976, 97729, 509),
]


def prime(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


def order_rows(cap, excluded):
    rows = []
    tests = 0
    assert cap // (16*LOW) < 193**2
    for u in range(193, isqrt(cap//512) + 1):
        if not prime(u) or u in excluded:
            continue
        for k in range(1, (cap//(16*u) - 1)//(32*u) + 1):
            y = 1 + 32*u*k
            if not (LOW <= y < HIGH) or y == Z:
                continue
            tests += 1
            if pow(2, 16*u, y) == y-1:
                rows.append((16*y*u, y, u))
    return tests, sorted(rows)


def main():
    first = 1 + 32*((LOW-1+31)//32)
    assert first-32 < LOW <= first and first % 32 == 1
    window = range(first, HIGH, 32)
    # This includes multiples of three, composite integers and Z itself.
    assert len(window) == 529986 and all(pow(2, p-1, p*p) != 1 for p in window)

    assert prime(Z)
    nz3 = Z**3
    binary_residue = (pow(2, 16*Z, nz3) + 1) % nz3
    assert binary_residue % Z**2 == 0 and binary_residue != 0
    assert (pow(2, 16*Z, 3) + 1) % 3 == 2
    assert Z**2 % 3 == 1 and (pow(2, 16*Z, 5) + 1) % 5 == 2
    assert (HIGH-2)//(32*Z) == 8
    for k, factor in enumerate([5, 3, 487, 7, 3, 5, 13, 3], 1):
        y = 1 + 32*Z*k
        assert 1 < factor < y and y % factor == 0

    for d, b in OLD_SPLITS.items():
        cofactor, rem = divmod(2**(16*d) + 1, Z)
        other, br = divmod(cofactor, b)
        assert rem == br == 0 and b % 3 == other % 3 == 2
        assert gcd(other, b) == gcd(cofactor, 2*5*Z) == 1
    assert order_rows(CAP, BASE) == (715, ROOTS)
    necessary = BASE | OLD_SPLITS.keys()
    assert order_rows(CAP, necessary) == (630, ROOTS[-1:])
    assert order_rows(CAP-1, necessary) == (629, [])

    # Recheck with all y in the progression, including composites. A true
    # square-bearing partner differs from Z by its checked binary valuation.
    blocked = necessary | {p for p in range(2, 193) if prime(p)}
    direct = []
    skipped = tested = 0
    for u in range(1, CAP//(16*LOW) + 1, 2):
        if any(u % d == 0 for d in blocked):
            continue
        for y in range(first, min(HIGH, CAP//(16*u) + 1), 32):
            if y == Z:
                skipped += 1
                continue
            tested += 1
            if pow(2, 16*u, y) == y-1:
                direct.append((16*y*u, y, u))
    assert (tested, skipped, direct) == (749496, 80, ROOTS[-1:])
    _, y, u = direct[0]
    assert prime(y) and prime(u) and pow(2, CAP, y*y) == y*y-1
    print(f"{len(window)} non-Wieferich checks; eight old splits; 630 order tests; {tested} direct tests")
    print("Sole inclusive endpoint", direct[0])


if __name__ == "__main__":
    main()
