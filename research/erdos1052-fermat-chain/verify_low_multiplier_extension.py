"""Check exact factors for the low binary multiplier on the rank-two branch.

Run with mise exec python@3.12.13 -- python3 -I verify_low_multiplier_extension.py.
An optional positional path to the published GAP brfac2 verifies provenance.
For odd d|m, every odd prime factor of 2^(16d)+1 divides n. A simple prime
u|n supplies its factor u+1 to sigma*(n)=2n. The numerical checks isolate two
different sources for a simple prime, produce an absent small prime, or split
the companion into two coprime blocks each requiring the one eligible y.
"""

import hashlib
import json
import re
import sys
from math import gcd, isqrt, prod
from pathlib import Path


def prime_by_trial(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n) + 1))


def verify():
    folder = Path(__file__).resolve().parent
    data = json.loads((folder / "fermat_low_multiplier_extension.json").read_text())
    old = json.loads((folder / "multiplier-witnesses.json").read_text())
    core = {3, 5, 7, 19, 31, 223, 607, 3967, 7933, 19423}
    proven = set()
    nodes = data["pocklington"]

    def certify(p):
        if p <= 1000:
            assert prime_by_trial(p), p
            return
        if p in proven:
            return
        base, factors = nodes[str(p)]
        primes = [q for q, _ in factors]
        assert len(primes) == len(set(primes))
        assert all(1 < q < p and e >= 1 for q, e in factors)
        f = prod(q**e for q, e in factors)
        assert (p - 1) % f == 0 and f*f > p and pow(base, p-1, p) == 1, p
        for q in primes:
            certify(q)
            assert gcd(pow(base, (p-1)//q, p) - 1, p) == 1, (p, q)
        proven.add(p)

    rows = set()
    for d, b in data["two_block"]:
        b = int(b)
        c, rem = divmod(2**(16*d) + 1, 65537)
        assert rem == 0
        other, rem = divmod(c, b)
        assert rem == 0 and b % 3 == other % 3 == 2
        assert gcd(b, other) == gcd(c, 2*5*65537) == 1
        rows.add((d, b))

    def large_simple(d, b):
        assert b > 17000000 and pow(2, 16*d, b) == b-1
        certify(b)
        rows.add((d, b))

    for d, b, t in data["simple_large_forces_absent"]:
        b = int(b)
        large_simple(d, b)
        assert prime_by_trial(t) and (b+1) % t == 0
        assert 2 < t < 40423 and t not in core
    for d, b, t, source in data["two_simple_sources"]:
        b = int(b)
        large_simple(d, b)
        assert t in core and source in core and b != source
        assert (b+1) % t == (source+1) % t == 0
    assert proven == {int(p) for p in nodes}
    assert all(prime_by_trial(d) for d, _ in rows)

    old_indices = {row[0] for table in ("two_block", "direct_gap", "large_source",
                                        "disjoint_paths") for row in old[table]}
    assert sorted(d for d in old_indices if 101 <= d <= 193) == data["old_coverage_in_extension_interval"]
    covered = {d for d, _ in rows} | old_indices
    assert all(d in covered for d in range(3, 193, 2) if prime_by_trial(d))
    assert 193 not in covered and 16*353*67777 == 382804496

    # Every prime divisor p of C has ord_p(2) = 32*193 or 32. Order 32
    # forces p|65537; the stated residue of C excludes that prime.
    cap = data["first_open"]["elementary_search_cap"]
    c193 = (2**3088+1)//65537
    assert prime_by_trial(65537) and len(str(c193)) == 925
    assert (c193 % 3, c193 % 65537, c193 % 67777) == (1, 193, 14643)
    assert all(pow(2, 3088, v) != v-1 for v in range(32*193+1, cap+1, 32*193))

    if len(sys.argv) == 2:
        raw = Path(sys.argv[1]).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == data["factor_file_sha256"]
        body = raw.decode().split("MakeImmutable([", 1)[1].split("]);", 1)[0]
        cells = re.findall(r"(\[[\d,]+\]|)(?:,|$)", body)
        for d, b in rows:
            assert str(b) in cells[32*d-1].strip("[]").split(",")
        assert cells[32*193-1] == ""
    else:
        assert len(sys.argv) == 1
    print(f"{len(rows)} new factor entries, {len(nodes)} Pocklington nodes; all odd primes below 193 covered")
    print(f"d=353 excluded; d=193 has no companion prime <= {cap} and remains open")


if __name__ == "__main__":
    verify()
