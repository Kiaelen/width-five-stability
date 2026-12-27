"""Independent enumeration by base/support counts for d up to 3.

For these values of d short rows are impossible. We sum over all long-row
choices and count their actual matchings, without using a bounded template
decomposition in aggregate(). The common scale is
15 * m! * 2**(m-10) * (3*n)! / (n!)**2 for m = 14 + 8n + d.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial as fac, prod

A, B, C = map(frozenset, ("12", "34", "5"))
H, X, Y = A | B, A | C, B | C
TYPES = tuple((H - {missing}, a) for missing in "1234" for a in sorted(H - {missing}))
PORTS = ((X, "1"), (X, "2"), (Y, "3"), (Y, "4"), (X, "5"), (Y, "5"))


def compatible(S, i, T, j):
    if i == j:
        return S & T == {i}
    if j in S and i in T:
        return False
    return all(
        not any({i, j, c} <= W for W in (H, X, Y))
        for c in S & T - {i, j}
    )


partners = {
    (S, i): [(k, int(j in S or i in T)) for k, (T, j) in enumerate(PORTS)
             if compatible(S, i, T, j)]
    for S, a in TYPES for i in S
}


def ratio(a, b):
    """Return a!/b! without constructing either large factorial."""
    assert min(a, b) >= 0
    return Q(prod(range(b + 1, a + 1)), prod(range(a + 1, b + 1)))


def nonwhole_matches(endpoints, fixed, free, amount=Q(1), occupied=0):
    """Enumerate choices for the truncated triples.

    fixed stores side endpoints whose columns are fixed, followed by
    available column-5 cells. free stores side endpoints each belonging
    to a singleton row whose anchor has two choices. A particular
    column on such a row fixes that anchor and hence carries factor 1/2.
    """
    if not endpoints:
        L = sum(fixed[:2]) + free[0] + fixed[4]
        if L == sum(fixed[2:4]) + free[1] + fixed[5]:
            yield L, fixed[4], fixed[5], amount, occupied
        return
    for p, cross in partners[endpoints[0]]:
        if fixed[p]:
            weight = amount * fixed[p]
            fixed[p] -= 1
            yield from nonwhole_matches(endpoints[1:], fixed, free, weight, occupied + cross)
            fixed[p] += 1
        if p < 4 and free[p // 2]:
            b = p // 2
            weight = amount * free[b] / 2
            free[b] -= 1
            yield from nonwhole_matches(endpoints[1:], fixed, free, weight, occupied + cross)
            free[b] += 1


def long_rows(d):
    """All choices of exceptional bases and nonwhole supports with slack <= d."""
    for move_a, move_b, zx, zy in product(range(2), range(2), range(d + 1), range(d + 1)):
        paid = move_a + move_b + zx + zy
        if paid > d:
            continue
        truncated_pairs = [None]
        if d - paid >= 2:
            # At d <= 3 at most one double base can be truncated.
            # A base already moved to a side cannot be used again.
            assert d <= 3 and paid <= 1
            truncated_pairs += [(frozenset(P), i) for P in combinations("1234", 2)
                                if not (move_a and set(P) == A or move_b and set(P) == B)
                                for i in sorted(H - set(P))]
        for double in truncated_pairs:
            cost = paid + 2 * int(bool(double))
            for t in range(d - cost + 1):
                for ts in combinations_with_replacement(TYPES, t):
                    endpoints = [(S, i) for S, a in ts for i in sorted(S - {a})]
                    ea, eb = 6 - 2 * move_b, 6 - 2 * move_a
                    if double:
                        P, i = double
                        endpoints.append((P | {i}, i))
                        ea -= len(A - P)
                        eb -= len(B - P)
                    hshift = move_a + move_b + int(bool(double))
                    yield (move_a, move_b, zx, zy, hshift, ea, eb, ts, endpoints, cost + t)


def aggregate(n, d):
    """Direct sum in terms of supports. Output by (R,J,K)."""
    assert 0 <= d <= 3 and n >= 0
    out = Counter()
    for ma, mb, zx, zy, hshift, ea, eb, ts, endpoints, cost in long_rows(d):
        t = len(ts)
        R = t + (len(endpoints) - 2 * t)
        h = 2 * n - 2 + hshift
        sides = 4 + 8 * n + d - h - zx - zy - t
        assert sides + ma + mb - ea - eb - 3 * h == d - cost
        denom = 2 ** (t + zx + zy) * fac(zx) * fac(zy) * prod(fac(k) for k in Counter(ts).values())
        for x in range(h + 1):
            y = h - x
            ha, hb = ea + x + 2 * y, eb + 2 * x + y
            for rx in range(d - cost + 1):
                ry = d - cost - rx
                u, v = hb + rx - ma, ha + ry - mb
                assert u + v == sides
                if abs((u + 2 * zx + rx) - (v + 2 * zy + ry)) > len(endpoints):
                    continue
                scale = (
                    ratio(n, x) * ratio(n, y) * ratio(u + ma, u) * ratio(v + mb, v)
                    / (fac(rx) * fac(ry) * denom)
                )
                initial = [1 + zx, 1 + zx, 1 + zy, 1 + zy, rx, ry]
                for L, ac, bc, weight, j in nonwhole_matches(endpoints, initial, [u, v]):
                    assert ha + hb + len(endpoints) + L == 11 + 9 * n + d
                    factor = scale * weight * ratio(L, 3 * n)
                    for tcc in range(max(0, ac + bc - L), min(ac, bc) + 1):
                        # Under a uniform X-Y bijection, the number of C-C
                        # matches has a hypergeometric distribution.
                        p = Q(comb(bc, tcc) * comb(L - bc, ac - tcc), comb(L, ac))
                        bad = ac + bc - tcc
                        out[R, j + bad, len(endpoints) + bad] += p * factor
    return out


def exact_d1(n):
    """Closed formula, derived from the labelled core templates."""
    if n < 2:
        return Counter()
    x = 3 * n
    scale = n * (n - 1) * ratio(x + 4, x)
    return Counter({
        (0, 0, 0): scale * ((x + 6) * (x + 5) + Q(2 * (x + 4) * (x + 5), n + 1)),
        (0, 1, 1): scale * (2 * (x + 4) * (x + 5) + 4 * (x + 5)),
        (1, 2, 2): scale * (Q(5, 2) * (x + 4) * (x + 3) + 10 * (x + 4) + 4),
    })


def leading(n, d):
    """Exact contribution of all templates of maximal degree."""
    results = Counter()
    for r, z in product(range(d + 1), repeat=2):
        v = d - r - z
        if v < 0:
            continue
        for a, b, c in product(range(r + 1), range(z + 1), range(v + 1)):
            w = 2 * (a + b + c) - d
            if n - 1 < abs(w):
                continue
            x, y = n - 1 - w, n - 1 + w
            first, second, third = 3 + 3 * n + w, 3 + 3 * n - w, 5 + 3 * n + z - r
            side_x, side_y = second - 2 * (r - a) - (v - c), first - 2 * a - c
            if min(side_x, side_y, third) < 0:
                continue
            factor = Q(10 ** r * 4 ** v, 2 ** (3 * r + z + 2 * v))
            factor /= fac(a) * fac(r - a) * fac(b) * fac(z - b) * fac(c) * fac(v - c)
            factor *= ratio(n, x) * ratio(n, y) * ratio(first, side_y) * ratio(second, side_x)
            factor *= ratio(third, 3 * n)
            results[r, 2 * r + v, 2 * r + v] += factor
    return results


def limiting(d):
    L = Counter()
    for r in range(d + 1):
        for z in range(d - r + 1):
            v = d - r - z
            L[r, 2 * r + v, 2 * r + v] = (
                3 ** (d + 5) * Q(5, 2) ** r * 2 ** v / (fac(r) * fac(z) * fac(v))
            )
    assert sum(L.values()) == 3 ** (d + 5) * Q(11, 2) ** d / fac(d)
    return L


def test():
    for d in range(3):
        limits = limiting(d)
        for n in (0, 1, 2, 3, 5, 11, 37, 100, 1000):
            result = aggregate(n, d)
            if d == 0:
                expected = n * n * ratio(3 * n + 5, 3 * n)
                assert result == (Counter({(0, 0, 0): expected}) if n else Counter())
            if d == 1:
                assert result == exact_d1(n)
            lead = leading(n, d)
            assert all(result[k] >= a for k, a in lead.items())
            assert all(j <= k <= j + 2 * r and 2 * k - j <= d + r
                       and 3 * r <= d + j and 4 * r <= d + j + k for r, j, k in result)
            mass = sum(result.values())
            if n <= 3:
                m = 14 + 8 * n + d
                total = mass * 15 * fac(m) * 2 ** (m - 10) * Q(fac(3 * n), fac(n) ** 2)
                assert total.denominator == 1
                if n == 0 and d == 2:
                    assert total == 15 * fac(16) * 2**6 * fac(4)**2 * fac(5) // fac(3)**2
                    assert total == 38_564_886_321_561_600_000
                print("d,n =", d, n, "number of labelled configurations:", total)
            if n >= 100:
                rel = mass / sum(limits.values()) / n ** (d + 7)
                tv = sum(abs(result[k] / mass - limits[k] / sum(limits.values()))
                         for k in set(result) | set(limits)) / 2
                print("d,n =", d, n, "ratio to leading asymptotic", float(rel),
                      "TV for (R,J,K)", float(tv))
                assert abs(rel - 1) < Q(32, n)
                assert tv < Q(5, n)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use assertions, without python -O.")
    test()
