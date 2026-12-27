"""Check polynomial normalization and the falling-factorial expansion.

Run alongside count_records.py, count_small.py and all_orders.py.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from math import factorial, prod
import argparse
import all_orders
import count_records
import count_small


def factors(offsets, d):
    a, b, u, w, g, h, j = offsets
    assert -d - 1 <= min(a, b) <= max(a, b) <= d
    assert g + h >= 6
    if h < 0:
        a, b, u, w, g, h = b, a, w, u, h, g
    common = max(0, min(a, b))
    assert h >= 3 * common and g >= w and j >= u
    begin = max(0, -a, -b, -(u // 3), -(w // 3))
    assert begin <= d + 1
    # After clearing denominators, the second copy of each n+i is
    # cancelled by 3n+3i, leaving the scalar 3.
    linear = ([(1, i) for i in range(max(a, b, 0) + 1, d + 1)]
              + [(1, i) for i in range(a + 1, 1)]
              + [(1, i) for i in range(b + 1, 1)]
              + [(3, i) for i in range(w + 1, g + 1)]
              + [(3, i) for i in range(u + 1, j + 1)]
              + [(3, i) for i in range(1, h + 1)
                 if i % 3 or i > 3 * common])
    assert len(linear) == d + g + h + j - a - b - u - w <= 2 * d + 7
    assert all(m * begin + c > 0 for m, c in linear)
    assert all(any(m * n + c == 0 for m, c in linear) for n in range(begin))
    return begin, 3 ** common, linear


def expansion(offsets, d):
    # In the falling-factorial basis, multiplying (n)_k by mn+c
    # gives m(n)_{k+1} + (mk+c)(n)_k.
    start, scalar, linear = factors(offsets, d)
    coefs = [scalar]
    for m, c in linear:
        nxt = [0] * (len(coefs) + 1)
        for i, z in enumerate(coefs):
            nxt[i] += z * (m * i + c)
            nxt[i + 1] += z * m
        coefs = nxt
    assert coefs[:start] == [0] * start
    assert all(z > 0 for z in coefs[start:])
    return coefs


def evaluate(coefs, n):
    falling = 1
    value = 0
    for i, z in enumerate(coefs):
        value += z * falling
        falling *= n - i
    return value


def grouped(d):
    terms, _ = count_records.templates(d)
    by_counts = defaultdict(lambda: [Q(0)] * (2 * d + 8))
    for key, weight in terms.items():
        coefficients = expansion(key[3:], d)
        output = by_counts[key[:3]]
        for i, c in enumerate(coefficients):
            output[i] += c * weight
    assert Counter({k: x[-1] for k, x in by_counts.items() if x[-1]}) == count_small.limiting(d)
    totals = [sum(x[i] for x in by_counts.values()) for i in range(2 * d + 8)]
    assert totals[-1] == 3 ** (d + 5) * Q(11, 2) ** d / factorial(d)
    empty = {(0, 0), (0, 1), (0, 3), (1, 1)}
    assert all((z > 0) == ((i, d) not in empty) for i, z in enumerate(totals))
    for n in range(2 * d + 10):
        clearing = prod(range(n + 1, n + d + 1))
        direct = count_small.aggregate(n, d)
        for statistics in set(direct) | set(by_counts):
            expected = clearing * direct[statistics]
            assert evaluate(by_counts[statistics], n) == expected, (d, statistics, n)
    print("d =", d, "terms =", len(terms), "degree =", len(totals) - 1,
          "first nonzero index =", next(i for i, x in enumerate(totals) if x))
    print("Falling-factorial coefficients:", ", ".join(map(str, totals)))


def samples(limit=12):
    total = doubles = swaps = 0
    for skeleton in all_orders.bases(limit):
        for row in all_orders.sequences(limit, skeleton):
            offsets = all_orders.balance(row)
            d = row[1]
            start, scalar, linear = factors(offsets, d)
            total += 1
            doubles += int(min(offsets[:2]) > 0)
            swaps += int(offsets[5] < 0)
            for n in (start, d + 2):
                actual = scalar * prod(m * n + c for m, c in linear)
                top, bottom = all_orders.direct_at(offsets, n)
                assert actual * bottom == top * prod(range(n + 1, n + d + 1))
    print("Representative templates checked:", total, "double factors:", doubles, "side exchanges:", swaps)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extra", action="store_true", help="also enumerate d = 3")
    options = parser.parse_args()
    for d in range(4 if options.extra else 3):
        grouped(d)
    samples()
