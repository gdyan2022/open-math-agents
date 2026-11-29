"""Exact replay of the inclusive low-branch squarefree cutoff 1929379895.

Run with mise exec python@3.12.13 -- python3 -I verify_extended_squarefree_window.py.
The fixed-partner exponent is used only in modular exponentiation.
"""

from math import gcd, isqrt

CAP = 1929379895
Z = 65537
PREVIOUS = {
    229:14657, 257:82241, 269:292673, 307:78593, 311:159233,
    347:44417, 401:51329, 431:220673, 463:29633, 479:153281,
    709:45377, 757:48449, 809:103553, 887:113537, 997:63809,
}
NEW = {373:502541921961807772481, 383:525506638652514469821889568897, 1009:64577}
ROWS = [(229,102593), (251,144577), (257,82241), (269,292673), (307,78593),
        (311,159233), (347,44417), (353,67777), (373,214849), (383,147073),
        (401,51329), (421,80833), (431,220673), (463,88897), (479,153281),
        (509,97729), (709,45377), (757,48449), (809,103553), (887,113537),
        (997,63809), (1009,64577)]


def prime(x):
    return x >= 2 and all(x % d for d in range(2, isqrt(x) + 1))


def check_splits():
    for d, b in (PREVIOUS | NEW).items():
        c, rem = divmod(2**(16*d)+1, Z)
        other, rem_b = divmod(c, b)
        assert rem == rem_b == 0 and b % 3 == other % 3 == 2
        assert gcd(b, other) == gcd(c, 2*5*Z) == 1


def check_old_exclusions():
    # Each of two disjoint prime chains would have to contain the one partner.
    forbidden = {11, 13, 23, 127}
    for index, chains in [(251, [(144577,23), (722881,361441,127)]),
                          (421, [(80833,13), (404161,11)])]:
        assert set(chains[0]).isdisjoint(chains[1])
        for chain in chains:
            assert pow(2, 16*index, chain[0]) == chain[0]-1
            assert all(prime(p) and p != Z for p in chain)
            assert all((p+1) % r == 0 for p,r in zip(chain, chain[1:]))
            assert chain[-1] in forbidden
    # The 353 witness is ordinary and would introduce a second supplier of 19.
    b = 10625989057
    assert b > 17000000 and prime(b) and pow(2, 16*353, b) == b-1
    assert (b+1) % 19 == (607+1) % 19 == 0


def main():
    assert CAP // (16*40423) == 2983 < 193**2
    assert isqrt(CAP//512) == 1941 and (CAP//(16*193)-1)//(32*193) == 101
    check_splits()
    check_old_exclusions()
    cells = []
    hits = []
    # This rectangle is the one used in the Lean draft, including its padding.
    for block in range(24):
        for offset in range(128):
            u = 128*block + offset
            if u < 193 or not prime(u):
                continue
            for k in range(1, 102):
                y = 32*u*k+1
                if y < 40423 or 16*y*u > CAP:
                    continue
                cells.append((u, k))
                if pow(2, 16*u, y) == y-1:
                    hits.append((u, y))
    assert len(cells) == 2458 and hits == ROWS
    assert all(prime(y) and y < 17000000 for _, y in hits)
    # Independently enumerate by y rather than u, with no primality filter on y.
    by_partner = []
    for y in range(40449, CAP//(16*193)+1, 32):
        if y == Z:
            continue
        t = (y-1)//32
        for u in range(193, min(CAP//(16*y),t)+1):
            if t % u == 0 and prime(u) and pow(2,16*u,y) == y-1:
                by_partner.append((u,y))
    assert sorted(by_partner) == hits
    excluded = PREVIOUS.keys() | NEW.keys() | {251,353,421}
    survivors = [(u,y) for u,y in hits if u not in excluded]
    assert survivors == [(509,97729)]
    u, y = survivors[0]
    m, witness = u*y, 331096470017
    assert m == 49744061 and 16*m == 795904976 and pow(2, 16*m, witness) == witness-1
    assert witness % 3 == 2 and gcd(witness,2*5*Z) == 1 and witness % y == 1
    assert (witness-1)//(64*m) == 104 and witness == 1+104*64*m
    # The two previously discussed endpoint powers do contain the indicated
    # square as integers, independently of the obstruction in the actual branch.
    for u, y in [(509,97729), (383,147073)]:
        assert pow(2,16*u*y,y*y) == y*y-1
    print(f"{len(cells)} modular tests, {len(hits)} raw hits, {len(excluded)} excluded indices")
    print(f"Final partner 97729 excluded by {witness}; a <= {CAP} is squarefree on the branch")


if __name__ == "__main__":
    main()
