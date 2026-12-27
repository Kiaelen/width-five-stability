"""Second count via labelled templates, independent of the support sum.

The only shared routines from count_small are used at the comparison step.
Templates are grouped by row multiplicity before the unmarked rows are
attached.  This enumerator is limited to d <= 3, for which no short row
can occur.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import factorial, prod

H, X, Y = "1234", "125", "345"
WHOLE = (H, X, Y)
TRIPLES = tuple("".join(t) for t in combinations(H, 3))
SPECIAL = tuple("".join(t) for t in combinations("12345", 2))
LOOSE = tuple((i, S) for S in TRIPLES for i in S) + (("5", X), ("5", Y))
EXTRAS = (("1", X), ("2", X), ("3", Y), ("4", Y))


def base_rows(d, rows=()):
    if len(rows) == 10:
        yield rows, d
        return
    base = SPECIAL[len(rows)]
    for S in WHOLE + TRIPLES:
        if set(base) <= set(S):
            slack = 0 if S == H or "5" in base else 1 if S in WHOLE else 2
            if d >= slack:
                yield from base_rows(d - slack, rows + ((base, S),))


def literal_pair(S, i, T, j):
    if i != j and j in S and i in T:
        return False
    for u in "12345":
        if u in (i, j) or u not in S or u not in T:
            continue
        # These three witness supports all occur in multiple rows.
        if any(i in W and j in W and u in W for W in WHOLE):
            return False
    return True


def matchings(rows, k, budget):
    # Each cell is (row index, column, occupied support).
    cells = [(r, i, S) for r, (U, S) in enumerate(rows) for i in S if i not in U]
    cuts = [cell for cell in cells if cell[2] in TRIPLES]
    sides = [cell for cell in cells if cell[2] in (X, Y)]
    target = frozenset(range(len(rows) - k, len(rows)))
    choices = []
    for r, i, S in cuts:
        choices.append([(c, int(c[1] == "5"), int(i in c[2] or c[1] in S))
                        for c in sides if literal_pair(S, i, c[2], c[1])])
    pool = [(a, b, int(a[1] == "5") + int(b[1] == "5"))
            for a, b in combinations(sides, 2)
            if a[2] != b[2] and "5" in (a[1], b[1])]

    def whole_pairs(free, missing, cost, j, v, start):
        if len(missing) > 2 * cost:
            return
        if not cost:
            if missing:
                return
            # Record the residual column-pool sizes.
            residual = [c for c in cells if c[2] == H] + list(free)
            p = Counter((S, i in "125" if S == H else i == "5") for _, i, S in residual)
            yield (p[H, True], p[H, False], p[X, False], p[X, True],
                   p[Y, False], p[Y, True], j, len(cuts) + v)
            return
        for pos in range(start, len(pool)):
            a, b, w = pool[pos]
            if a in free and b in free and w <= cost:
                yield from whole_pairs(free - {a, b}, missing - {a[0], b[0]},
                                       cost - w, j + 1, v + 1, pos + 1)

    def cut_pairs(free, missing, cost, j, row):
        if len(missing) > 2 * cost + len(cuts) - row:
            return
        if row == len(cuts):
            yield from whole_pairs(free, missing, cost, j, 0, 0)
            return
        for c, w, crossed in choices[row]:
            if c in free and w <= cost:
                yield from cut_pairs(free - {c}, missing - {c[0]}, cost - w, j + crossed, row + 1)

    yield from cut_pairs(frozenset(sides), target, budget, 0, 0)


def templates(d):
    assert 0 <= d <= 3
    terms, levels = Counter(), Counter()
    for special, rem in base_rows(d):
        for count in range(rem + 1):
            cost = rem - count
            for ordinary in combinations_with_replacement(LOOSE, count):
                base = special + ordinary
                R = sum(S in TRIPLES for _, S in base)
                ends = sum(len(S) - len(U) for U, S in base if S in TRIPLES)
                for k in range(ends + 2 * cost + 1):
                    for extras in combinations_with_replacement(EXTRAS, k):
                        rows = base + extras
                        b = len(rows)
                        multiplicity = prod(factorial(n) for n in Counter(rows).values())
                        weight = Q(1, 2 ** (b - 10) * multiplicity)
                        for hA, hB, xA, xC, yB, yC, J, K in matchings(rows, k, cost):
                            assert b <= 10 + d + K
                            p, q = hA - yC, hB - xC
                            diff = yB - xA + p - q
                            total, rem4 = divmod(14 + d - b - p - q, 4)
                            a, rem2 = divmod(total + diff, 2)
                            if rem2 or rem4:
                                levels["nonintegral"] += 1
                                continue
                            y = total - a
                            u, v = 2 * a + y + q, a + 2 * y + p
                            g1, g2, g3 = v + yC, u + xC, u + xA
                            assert g3 == v + yB and g1 + g2 + g3 + K == 11 + d
                            assert sum((a, y, u, v, b)) == 14 + d
                            assert g1 + g2 + g3 - a - y - u - v == b - K - 3
                            terms[R, J, K, a, y, u, v, g1, g2, g3] += weight
                            levels[b - K - 3] += 1
    return terms, levels


def shifted(n, i, j):
    f = prod(range(n + min(i, j) + 1, n + max(i, j) + 1))
    return Q(f) if i >= j else Q(1, f)


def evaluate(terms, n):
    """Evaluate the template sum for m = 14 + 8n + d and q = 11 + 9n + d."""
    assert n >= 0
    result = Counter()
    for (R, J, K, a, y, u, v, g1, g2, g3), weight in terms.items():
        # Orient each summand once so that g2 is a nonnegative shift.
        assert a + y >= -2 and g1 + g2 >= 6
        if g2 < 0:
            a, y, u, v, g1, g2 = y, a, v, u, g2, g1
        assert g2 >= 0 and g1 >= v and g3 >= u
        factor = shifted(n, 0, a) * shifted(n, 0, y)
        factor *= shifted(3 * n, g1, v) * shifted(3 * n, g3, u) * shifted(3 * n, g2, 0)
        if min(n + a, n + y, 3 * n + u, 3 * n + v) < 0:
            assert factor == 0
        else:
            assert factor > 0
        if factor:
            result[R, J, K] += weight * factor
    return result


def top(terms, d):
    result = Counter()
    for (R, J, K, a, y, u, v, g1, g2, g3), weight in terms.items():
        if g1 + g2 + g3 - a - y - u - v == 7 + d:
            assert a + y == -2
            result[R, J, K] += weight * 3 ** (g1 + g2 + g3 - u - v)
    return result


def check_shifts():
    """Exercise the negative shifts in the rational count with actual templates."""
    # Each tuple describes the highest-degree groups in Appendix B.
    for ra, rb, zx, zy, vx, vy in ((0, 0, 7, 0, 0, 0), (4, 0, 0, 0, 0, 4),
                                (0, 4, 0, 0, 4, 0), (5, 5, 0, 0, 0, 0)):
        d = ra + rb + zx + zy + vx + vy
        R = ra + rb
        K = 2 * R + vx + vy
        t = ra - rb + zx - zy + vx - vy
        g1, g2, g3 = 3 + t, 3 - t, 5 + zx + zy - R
        u, v = g2 - 2 * rb - vy, g1 - 2 * ra - vx
        assert min(-1 - abs(t), u, v) < 0
        # Test one copy, omitting the constant weight of the marked rows.
        term = (R, K, K, -1 - t, -1 + t, u, v, g1, g2, g3)
        for n in range(d + 4):
            counts = (n - 1 - t, n - 1 + t, 3 * n + u, 3 * n + v)
            value = evaluate({term: Q(1)}, n)[R, K, K]
            if min(counts) < 0:
                assert value == 0
            else:
                numerator = factorial(n) ** 2 * prod(factorial(3 * n + i) for i in (g1, g2, g3))
                denominator = factorial(3 * n) * prod(factorial(i) for i in counts)
                assert value == Q(numerator, denominator)
        print("Exact evaluation at negative and nonnegative shifts passed for", (ra, rb, zx, zy, vx, vy))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use assertions, without python -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extra", action="store_true", help="also enumerate d = 3")
    options = parser.parse_args()
    from count_small import aggregate, limiting
    check_shifts()
    for d in range(4 if options.extra else 3):
        terms, levels = templates(d)
        print("d =", d, "grouped terms:", len(terms), "matches by degree:", dict(levels))
        assert top(terms, d) == limiting(d)
        for n in (0, 1, 2, 3, 5, 11, 37, 100, 1000):
            a, b = evaluate(terms, n), aggregate(n, d)
            assert a == b, (d, n, a - b, b - a)
            assert bool(a) == ((n, d) not in {(0, 0), (0, 1), (0, 3), (1, 1)})
        print("All nine orders agree exactly, by R, J and K, including all lower-order terms.")
