"""Compare the prescribed-support formulas with literal labelled matching DP."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import factorial, prod
from verify_width5 import ray_witness, supports

H, X, Y = "1234", "125", "345"
SUPPORTS = {"H": H, "X": X, "Y": Y, "P": "123", "Q": "134",
            "T": "123", "Z": "15", "S": "15"}


def initial(change="", new="", x="X2", y="Y4", repeats=6):
    rows = []
    for p in map("".join, combinations("12345", 2)):
        T = H if "5" not in p else X if p[0] in "12" else Y
        if (change, p) in {("T", "13"), ("Z", "15")}:
            T = SUPPORTS[change]
        rows.append((T, p))
    rows.extend((SUPPORTS[t], i) for t, i in [x] * repeats + [y] * repeats + new.split())
    return rows


def local_ok(cell1, cell2, occupied, m):
    r, i = cell1
    s, j = cell2
    if r != s and i != j and (r, j) in occupied and (s, i) in occupied:
        return False
    return not any(
        {(t, u), (t, i), (t, j), (r, u), (s, u)} <= occupied
        for t in range(m) if t not in (r, s)
        for u in "12345" if u not in (i, j)
    )


def group(S, i):
    if S == H:
        return 0 if i in "12" else 2
    if S == X:
        return 3 if i == "5" else 4
    if S == Y:
        return 1 if i == "5" else 5
    return 8


def falling(n, k):
    return 0 if k > n or k < 0 else factorial(n) // factorial(n - k)


def saturation(rows):
    # This function is invoked only on rows of the required forms.
    n = Counter((S, i) for S, U in rows for i in S if i not in U)
    groups = Counter()
    for (S, i), count in n.items():
        groups[group(S, i)] += count
    if groups[0] != groups[1] or groups[2] != groups[3]:
        return 0
    result = factorial(groups[0]) * factorial(groups[2])
    residual = []
    for side, D in ((X, "12"), (Y, "34")):
        supplies = {i: n[side, i] for i in D}
        need = Counter()
        number = 0
        for S, U in rows:
            if S in (H, X, Y) or len(D) != len(set(S) - set(D)):
                continue
            number += 2
            actual = next(iter(set(S) & set(D)))
            need[actual] += sum(i not in U and i not in D for i in S)
        result *= prod(falling(supplies[i], need[i]) for i in D)
        total, fixed = sum(supplies.values()), sum(need.values())
        if number > total or not result:
            return 0
        result *= falling(total - fixed, number - fixed)
        residual.append(total - number)
    return result * factorial(residual[0]) if residual[0] == residual[1] else 0


def check(name, rows):
    m = len(rows)
    occupied = {(r, i) for r, (S, U) in enumerate(rows) for i in S}
    cells = [(r, i) for r, (S, U) in enumerate(rows) for i in S if i not in U]
    q = len(cells) // 2
    d = 9 * m - 38 - 8 * q
    R = sum(S not in (H, X, Y) for S, U in rows)
    assert len(cells) == 2 * q and q > m - 4
    port = {(r, i): (rows[r][0], i) for r, i in cells}
    types = sorted(set(port.values()))
    groups = [group(*t) for t in types]
    n = tuple(Counter(port.values())[t] for t in types)
    edge = {}
    for a, b in combinations(cells, 2):
        i, j = sorted((types.index(port[a]), types.index(port[b])))
        ok = local_ok(a, b, occupied, m)
        if i == j:
            assert not ok
            continue
        crossed = int((a[0], b[1]) in occupied or (b[0], a[1]) in occupied)
        bad = int(groups[i] ^ groups[j] != 1)
        assert edge.setdefault((i, j), (ok, crossed, bad)) == (ok, crossed, bad)
    allowed = [(i, j, crossed, bad) for (i, j), (ok, crossed, bad) in edge.items() if ok]

    @lru_cache(maxsize=4096)
    def dp(counts):
        if not any(counts):
            return Counter({(0, 0): 1})
        # A distinguished cell needs one particular labelled partner.
        i = min((i for i, v in enumerate(counts) if v),
                key=lambda i: 0 if groups[i] <= 2 else 1 if groups[i] == 8 else 2)
        result = Counter()
        for a, b, crossed, bad in allowed:
            if i not in (a, b):
                continue
            j = b if i == a else a
            if not counts[j]:
                continue
            rem = list(counts)
            rem[i] -= 1
            rem[j] -= 1
            for (J, K), val in dp(tuple(rem)).items():
                result[J + crossed, K + bad] += counts[j] * val
        return result

    abnormal = [e for e in allowed if e[3]]
    result = Counter()

    def formula(start, counts, J, K, denominator):
        if K > 2 * d:
            return
        if not any(v and g == 8 for g, v in zip(groups, counts)):
            sizes = [sum(v for g, v in zip(groups, counts) if g == t) for t in range(6)]
            if all(sizes[t] == sizes[t + 1] for t in (0, 2, 4)):
                numerator = prod(falling(a, a - b) for a, b in zip(n, counts))
                numerator *= prod(factorial(sizes[t]) for t in (0, 2, 4))
                assert numerator % denominator == 0
                result[J, K] += numerator // denominator
        if K == 2 * d:
            return
        for index in range(start, len(abnormal)):
            i, j, cross, _ = abnormal[index]
            for count in range(1, min(counts[i], counts[j], 2 * d - K) + 1):
                rem = list(counts)
                rem[i] -= count
                rem[j] -= count
                formula(index + 1, rem, J + count * cross, K + count,
                        denominator * factorial(count))

    formula(0, list(n), 0, 0, 1)
    direct = dp(n)
    assert result == direct, (name, result, direct)
    if d == R:
        assert saturation(rows) == sum(direct.values()), (name, saturation(rows), direct)
    print(name, "d,R =", d, R, "counts by (J,K):", dict(direct))
    dp.cache_clear()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use assertions, without python -O.")
    check("tight", initial())
    for i in range(1, 8):
        grid = ray_witness(i)
        rows = [("".join(map(str, sorted(S))), "".join(map(str, sorted(U))))
                for S, U in zip(supports(*grid), grid[0])]
        check("ray " + str(i), rows)
    check("short c endpoint", initial(new="H1 S1", repeats=7))
    check("short other endpoint", initial(new="H1 S5", repeats=7))
    check("saturated requests", initial(new="P1 Q3 P1 Q3"))
    check("infeasible requests", initial(new="P1 Q3 P1 Q3", x="X1", y="Y3"))
