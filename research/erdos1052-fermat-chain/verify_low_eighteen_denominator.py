"""Check the denominator estimate for 18 ordinary primes in the low branch.

Run with mise exec python@3.12.13 -- python3 -I verify_low_eighteen_denominator.py.
Each of the 400 rows uses only natural-number bounds at two endpoints.
"""

from collections import Counter
from math import prod

K = 34360432957
A = 34359738368
CAP = 2**94
TMAX = 26100000000
BOUNDARIES = (40423, 50000, 90000, 500000, 17000000)
FIXED_Q = (63463, 131071, 155383)
FIXED_R = (131071, 524287, 1015423, 155383, 262147)


def check_rows():
    # Evaluate a*y+b with the constant b possibly negative. All evaluated
    # values are positive. Using truncated subtraction gives the same rows.
    q_forms = [(0, q) for q in FIXED_Q] + [(2, -1), (4, -1)]
    r_forms = [(0, r) for r in FIXED_R]
    for a, b in [(1, 0), (2, -1), (4, -1)]:
        for i in range(1, 6):
            h = 2**i
            r_forms.append((h*a, h*b-1))
    assert len(set(r_forms)) == len(r_forms) == 20
    counts = Counter()
    for a, b in q_forms:
        c0 = 7933 if (a, b) == (0, 63463) else 1
        assert K % c0 == 0 and (c0 == 1 or (b+1) % c0 == 0)
        for c, d in r_forms:
            for lo, stop in zip(BOUNDARIES, BOUNDARIES[1:]):
                hi = stop-1
                ql, rl = a*lo+b, c*lo+d
                qh, rh = min(177481, a*hi+b), min(2500000, c*hi+d)
                dl, nl = K*ql*rl, A*(ql+1)*(rl+1)
                du, nu = K*qh*rh, A*(qh+1)*(rh+1)
                top = TMAX if nl >= dl else min(TMAX, (9*dl)//(dl-nl))
                if ql > 177481 or rl > 2500000 or ql >= rh or (a,b) == (c,d):
                    counts["order/size"] += 1
                elif du <= nu:
                    counts["abundance"] += 1
                elif top <= rl:
                    counts["third at most second"] += 1
                else:
                    assert du*top < CAP*c0, (a,b,c,d,lo,hi)
                    counts["denominator"] += 1
    assert sum(counts.values()) == 400
    return counts


def check_final_sizes():
    # An exact constant for the product of the first five of eight
    # remaining prime powers under the 2R denominator recurrence.
    c5 = 16**16 * 14**8 * 12**4 * 10**2 * 8
    all_small = c5*CAP**31
    assert (16*CAP)**16 < 65537**128 and (16*CAP)**16 < 2**3088
    assert all_small < 2**3033
    # The largest cancellation gives an independently valid raw product bound.
    assert (2**94)*7933 < K*(2**72)
    assert (2**94) < K*(2**59)
    assert (65537*17000000) < 2**41
    assert prod(p+1 for p in (3,5,7,19,31,223,607,3967,7933,19423)) % (2**37) == 2**36
    assert (49469**8)*4 < 5*(49468**8)
    # Removing the small repeated component bounds all but one ordinary prime.
    # The R shifts collectively have abundance at most 5/4.
    assert all_small*CAP*7933 < (2**3047)*K*40423**4
    assert 5*all_small*CAP*7933 < 4*(2**3044)*K*40423**4
    assert all_small*CAP*7933 < 2**(3042+3047)*K


if __name__ == "__main__":
    print(check_rows())
    check_final_sizes()
    print("All 400 interval tests and all final rational comparisons passed.")
