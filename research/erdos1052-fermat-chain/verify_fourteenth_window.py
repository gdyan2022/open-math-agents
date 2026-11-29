"""Integer checks for the fourteenth ordinary prime on the two-repeat branches."""
from fractions import Fraction as F


G_DEN = 34360432957
BILLION = 10**9


def shell(m):
    return F(m**3 + 9*m**2 + 32*m + 48, 3 * 2**m)


def bound(label, initial, depth, last_m, large_bits=None):
    d = initial
    for _ in range(depth):
        d = 12*d*d
    if large_bits is None:
        # All three uncertain factors may have been inserted.
        gap = F(1, 2*d)
    else:
        assert 12*d < 2**large_bits
        gap = F(1, 4*d)
    assert shell(last_m) < gap <= shell(last_m-1)
    print(label, "initial denominator bound", initial, "stages", depth, "m", last_m)


if __name__ == "__main__":
    bound("all three uncertain", G_DEN*177481*40000000*26100000000, 3, 953)
    bounds = (("low", 177481, 2500000, 1, 256, 245, 235),
              ("high", 155383, 40000000, 2, 1616, 487, 468))
    for name, qmax, rmax, depth, large_bits, old_m, new_m in bounds:
        bound(name, G_DEN*qmax*rmax*26100000000, depth, old_m, large_bits)
        bound(name+" with t<10^9", G_DEN*qmax*rmax*BILLION, depth, new_m, large_bits)
    assert (1-F(1,BILLION))*(1+F(1,BILLION)) == 1-F(1,BILLION**2)
    assert shell(78) < F(1,BILLION**2) <= shell(77)
