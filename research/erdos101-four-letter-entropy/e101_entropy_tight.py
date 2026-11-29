"""Integer interval certificate for the six-pattern entropy inequality.

Checks 47 * collision_loss <= 52 * entropy. The two compact boxes and the
small-mass cutoff are justified in E101EntropyTight.md. Standard library.
"""

from functools import lru_cache

GRID = 1 << 64
SCALE = 1 << 100
TERMS = 32
CUTOFF = GRID >> 48


def ratio_log_lower(numerator, denominator):
    """Lower bound for SCALE*log((1+t)/(1-t)), with t=numerator/denominator."""
    assert 0 <= 3 * numerator <= denominator
    numerator_power = numerator
    denominator_power = denominator
    result = 0
    for index in range(TERMS):
        result += (2 * SCALE * numerator_power) // ((2 * index + 1) * denominator_power)
        numerator_power *= numerator**2
        denominator_power *= denominator**2
    return result


# The first omitted term and the factor 1/(1-t^2) bound the scaled tail by 1.
assert 9 * SCALE < 4 * (2 * TERMS + 1) * 3 ** (2 * TERMS + 1)
LOG_ERROR = TERMS + 1
LOG_TWO_LOWER = ratio_log_lower(1, 3)


@lru_cache(maxsize=8192)
def xlogx(value):
    """Integer lower and upper bounds for SCALE * value * log(value)."""
    if value == 0:
        return 0, 0
    exponent = value.bit_length() - 1
    power = 1 << exponent
    log_lower = exponent * LOG_TWO_LOWER + ratio_log_lower(value - power, value + power)
    return value * log_lower, value * (log_lower + (exponent + 1) * LOG_ERROR)


def masses(point, box):
    if box == 0:
        b, c, d = point
        return GRID, b, c, d
    a, b, d = point
    return a, b, GRID, d


def entropy_lower(a, b, c, d):
    return (xlogx(a + 3 * b + c + d)[0] - xlogx(a)[1] - 3 * xlogx(b)[1]
            - xlogx(c)[1] - xlogx(d)[1])


def loss_upper(a, b, c, d):
    return (xlogx(a + c)[1] + xlogx(a + d)[1] + 3 * xlogx(b + c)[1]
            + 3 * xlogx(b + d)[1] - 2 * xlogx(a)[0] - 6 * xlogx(b)[0]
            - 4 * xlogx(c)[0] - 4 * xlogx(d)[0])


def verify(box):
    stack = [((0, 0, 0), (GRID, GRID, GRID), 0)]
    tally = dict(split=0, ordered=0, atom=0, entropy=0)
    max_depth = 0
    weight = (3, 1, 1) if box == 0 else (1, 3, 1)
    while stack:
        low, high, depth = stack.pop()
        max_depth = max(max_depth, depth)
        if (box == 0 and high[1] < low[2]) or (box == 1 and high[0] < low[1]):
            tally["ordered"] += 1
            continue
        a, b, c, d = masses(high, box)
        if a + 3 * b + c + d - GRID <= CUTOFF:
            tally["atom"] += 1
            continue
        if 52 * entropy_lower(*masses(low, box)) >= 47 * loss_upper(a, b, c, d):
            tally["entropy"] += 1
            continue
        axis = max(range(3), key=lambda i: weight[i] * (high[i] - low[i]))
        middle = (low[axis] + high[axis]) // 2
        assert low[axis] < middle < high[axis], (box, low, high)
        left_high = list(high)
        right_low = list(low)
        left_high[axis] = right_low[axis] = middle
        stack.append((tuple(right_low), high, depth + 1))
        stack.append((low, tuple(left_high), depth + 1))
        tally["split"] += 1
    assert tally["split"] + 1 == tally["ordered"] + tally["atom"] + tally["entropy"]
    return tally, max_depth


if __name__ == "__main__":
    for which in range(2):
        print(which, verify(which))
