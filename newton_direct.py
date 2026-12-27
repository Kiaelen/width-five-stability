"""Direct labelled-grid counts and finite differences for 0 <= d <= 6.

Run python newton_direct.py with Python 3.9+ and its standard library.
Positional arguments select individual d values. The optional --compare
flag also requires count_small.py for the comparisons at d <= 3.

We assume the forced partition and apply the row and pair weights from the
paper. The direct sum uses no marked-row templates or polynomial formulas.
We count one fixed partition, with all rows and columns labelled, all
pairs unordered and the family of pairs unlabelled.

The ten double bases are distinct. List their individual supports, all
nonwhole singleton rows and the singleton rows based at the isolated column.
Handle every remaining row in four classes according to support and base
side. Resolve requests from nonwhole rows to actual columns, temporarily
reserving two pools of unused c-endpoints, then perform an unrestricted
matching between the remaining X and Y cells. Count labelled grids directly
by integers and only then divide by the proposed factorial normalization.

Each d is checked for 0 <= n <= 2*d+10. These finite tests give numerical
evidence for the general formulas in Appendix B. The separate d=6 example
checks a repeated factor in the denominator using actual labelled grids.
"""

import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import comb, factorial, prod


def require(value, why):
    if not value:
        raise ArithmeticError(why)


def choose(k, seq):
    return tuple("".join(z) for z in combinations(seq, k))


# A = {1,2}, B = {3,4}, C = {5}. A support or base is a sorted string.
H, X, Y = "1234", "125", "345"
WHOLE = H, X, Y
DOUBLES = choose(2, "12345")
SUPPORTS = WHOLE + choose(3, H) + DOUBLES
CELLS = tuple((S, i) for S in WHOLE for i in S)


def compatible(S, i, T, j):
    """Apply the compatibility rule, including the case i == j."""
    if S == T or (i != j and j in S and i in T):
        return False
    if i == j:
        return set(S).intersection(T) == {i}
    for k in set(S).intersection(T).difference((i, j)):
        if any({i, j, k} <= set(U) for U in WHOLE):
            return False
    return True


def price(S, i):
    """Endpoint weight in eighths, before the increase on short rows."""
    if S == H:
        return 3
    if i == "5" or (len(S) == 2 and "5" in S):
        return 5
    return 4


def row(B, S):
    """Record a base, its support, its endpoints and the row slack."""
    endpoints = tuple((S, i) for i in S if i not in B)
    cap = 9 if len(B) == 1 else 4 if "5" in B else 6
    return B, S, endpoints, cap - sum(price(*p) for p in endpoints)


SPECIAL = [[row(B, S) for S in SUPPORTS if set(B) <= set(S)] for B in DOUBLES]
SINGLES = tuple(row(i, S) for S in SUPPORTS for i in S if S not in WHOLE or i == "5")


def check_local_rules():
    # A one-cell support has slack 9. At d <= 6 each short row has
    # support size two and there can be at most one such row.
    require(row("1", "1")[-1] == 9, "singleton support slack")
    for choices in SPECIAL + [SINGLES]:
        for base, support, _, slack in choices:
            require(slack >= 0 and (len(support) > 2 or slack >= 4), "row slack")
            if len(base) == 1:
                require(slack > 0, "ordinary row in the exceptional list")
    endpoints = [(S, i) for S in SUPPORTS for i in S]
    for (S, i), (T, j) in combinations(endpoints, 2):
        if not compatible(S, i, T, j):
            continue
        require(price(S, i) + price(T, j) >= 8, "pair price")
        if S not in WHOLE and T not in WHOLE:
            require(min(len(S), len(T)) == 2, "two truncated triples pair")
        if S == H and T not in WHOLE:
            require(len(T) == 2, "an H row pairs with a truncated triple")
    for i in H:
        for T in (X, Y):
            for j in T:
                expected = j == "5" and i not in T
                require(compatible(H, i, T, j) == expected, "H pairing rule")
    for i in X:
        for j in Y:
            require(compatible(X, i, Y, j), "all X-Y cells must be compatible")


def cores(d, special=(), start=0):
    """Choose the support of each double base and a multiset of exceptions.

    The remaining slack will be spent on the excess weights of pairs.
    Repeated single-base rows are kept in a fixed order in this recursion.
    Their multiplicity factorials are charged later in profiles().
    """
    if len(special) < 10:
        for z in SPECIAL[len(special)]:
            if z[-1] <= d:
                yield from cores(d - z[-1], special + (z,))
        return
    yield special, d
    for j in range(start, len(SINGLES)):
        z = SINGLES[j]
        if z[-1] <= d:
            yield from cores(d - z[-1], special + (z,), j)


@lru_cache(maxsize=128)
def partners(S, i):
    return tuple(
        (index, int(i in T or j in S), price(S, i) + price(T, j) - 8)
        for index, (T, j) in enumerate(CELLS)
        if compatible(S, i, T, j)
    )


def whole_requests(unpaired, budget):
    """Count ways to send each nonwhole endpoint to a whole endpoint type.

    Distinct originating cells with the same type are processed separately.
    A partner type is indexed by CELLS, in the order H1,H2,H3,H4,
    X1,X2,X5,Y3,Y4,Y5. Actual partner cells are allocated in counts().
    """
    counts = Counter({((0,) * 10, 0, budget): 1})
    for S, i in unpaired:
        new = Counter()
        for (demand, J, cost), num in counts.items():
            for k, j, w in partners(S, i):
                if w <= cost:
                    demand1 = demand[:k] + (demand[k] + 1,) + demand[k + 1 :]
                    new[demand1, J + j, cost - w] += num
        counts = new
    return counts


def requests(unpaired, budget):
    # d<=6 allows at most one short row. Two triples never pair, so
    # a single edge within the nonwhole rows is the only extra case.
    for (dem, j, cost), num in whole_requests(unpaired, budget).items():
        yield dem, j, cost, num, len(unpaired)
    if not any(len(S) == 2 for S, i in unpaired):
        return
    for a, b in combinations(range(len(unpaired)), 2):
        S, i = unpaired[a]
        T, j = unpaired[b]
        if not compatible(S, i, T, j):
            continue
        require(min(len(S), len(T)) == 2, "two irregular triples would pair")
        remaining = budget + 8 - price(S, i) - price(T, j)
        if remaining < 0:
            continue
        rest = [z for k, z in enumerate(unpaired) if k not in (a, b)]
        for (dem, J, cost), num in whole_requests(rest, remaining).items():
            yield dem, J + int(i in T or j in S), cost, num, len(unpaired) - 1


@lru_cache(maxsize=512)
def fac(n):
    return factorial(n)


def fall(n, k):
    return fac(n) // fac(n - k) if 0 <= k <= n else 0


@lru_cache(maxsize=8192)
def side_labels(f1, f2, k, r1, r2):
    # Requests in columns 1 and 2, with f1,f2 fixed cells and k rows
    # offering one cell in a freely chosen column. Count their base
    # choices and all injections answering the requests.
    # Choose i and j requests for fixed cells and inject them. The e
    # remaining requests select e different free rows, fixing their bases.
    # Each unused free row still has two choices of base.
    total = 0
    for i in range(min(f1, r1) + 1):
        for j in range(min(f2, r2) + 1):
            e = r1 + r2 - i - j
            if e <= k:
                total += (
                    comb(r1, i)
                    * fall(f1, i)
                    * comb(r2, j)
                    * fall(f2, j)
                    * fall(k, e)
                    * 2 ** (k - e)
                )
    return total


def profiles(d, meta):
    """Solve the remaining row counts, storing their offsets at n=0.

    The unlisted singleton rows are counted by a,b,u,w for H based
    in A, H based in B, X based in A, Y based in B, respectively.
    H0 and U0 are the offsets of a+b and u+w, with slopes 2 and 6.
    The count of all rows of support H is 4+2*n+short by cell counting.
    After the H matches the free side counts tx,ty in column 5 are
    bounded by d. Pairing the two residual sides requires equal sizes M.
    These conditions determine a,b,u,w with slopes 1,1,3,3.
    """
    require(0 <= d <= 6, "this independent enumeration stops at d=6")
    for rows, extra in cores(d):
        meta["ordinary row profiles"] += 1
        short = sum(len(S) == 2 for B, S, ends, cost in rows)
        require(short <= 1, "too many short rows")
        irreg = sum(S not in WHOLE for B, S, ends, cost in rows)
        H0 = 4 + short - sum(S == H for B, S, ends, cost in rows)
        U0 = 14 + d - len(rows) - H0
        fixed = Counter()
        unpaired = []
        for B, S, ends, cost in rows:
            if S in WHOLE:
                fixed.update(ends)
            else:
                unpaired.extend(ends)
        hf = [fixed[H, i] for i in H]
        f1, f2, cx, g1, g2, cy = (fixed[S, i] for S, i in CELLS[4:])
        denom = 1
        for mult in Counter(rows).values():
            denom *= fac(mult)
        # There are at most d listed singleton rows. A common multiplier
        # d! clears all their multiplicity factorials during aggregation.
        require(fac(d) % denom == 0, "singleton label denominator")
        for req, J, cost, num, incident in requests(unpaired, extra):
            h1, h2, h3, h4, s1, s2, sx, t1, t2, sy = req
            require(sum(req[:4]) <= 1, "two short requests in H")
            HA = sum(hf[:2]) - h1 - h2
            HB = sum(hf[2:]) - h3 - h4
            # All remaining H_B must pair with X_C and H_A with Y_C.
            # The total number of C cells left is independent of n.
            leftover = cx + cy + U0 - sx - sy - HA - HB - 3 * H0
            require(leftover == cost, "remaining C-cell count versus pair excess")
            for tx in range(leftover + 1):
                ty = leftover - tx
                # After the H matches and the demands, both sides must
                # have the same number of residual endpoints.
                u0, rem = divmod(
                    U0 + g1 + g2 - t1 - t2 + ty - f1 - f2 + s1 + s2 - tx, 2
                )
                if rem:
                    continue
                w0 = U0 - u0
                a0 = cx + u0 - sx - HB - H0 - tx
                b0 = H0 - a0
                require(cy + w0 - sy - HA - H0 - b0 == ty, "Y_C balance")
                M0 = f1 + f2 + u0 - s1 - s2 + tx
                require(M0 == g1 + g2 + w0 - t1 - t2 + ty, "X/Y balance")
                require(incident + HA + HB + 3 * H0 + M0 == 11 + d, "pair count")
                meta["balanced demands"] += 1
                if short:
                    meta["short balanced demands"] += 1
                if incident < len(unpaired):
                    meta["internal nonwhole pair"] += 1
                Hfactor = None
                if any(req[:4]):
                    # A short row requests a specified H column. Each
                    # listed cell and every singleton based on the opposite
                    # side is available. On the same side precisely one
                    # of the two singleton bases makes this cell available.
                    # Twice the mean supply is Hfactor + 3*n.
                    col = req[:4].index(1)
                    same, other = (a0, b0) if col < 2 else (b0, a0)
                    Hfactor = 2 * hf[col] + 2 * other + same
                left = (a0, u0, cx, tx, *sorted(((f1, s1), (f2, s2))))
                right = (b0, w0, cy, ty, *sorted(((g1, t1), (g2, t2))))
                # Identical scalar counts can be combined, retaining
                # their full multiplicities. No quotient by symmetry.
                key = irreg, J, incident, Hfactor, M0, *sorted((left, right))
                yield key, num * (fac(d) // denom)


def counts(d, orders):
    """Compute integer counts per (R,J,K) for one fixed partition."""
    out = [Counter() for n in range(orders)]
    meta = Counter()

    def consume(entries):
        meta["grouped evaluations"] += len(entries)
        for (irreg, J, incident, Hfactor, M0, left, right), mult in entries.items():
            a0, u0, cx, tx, (f1, s1), (f2, s2) = left
            b0, w0, cy, ty, (g1, t1), (g2, t2) = right
            for n in range(orders):
                a, b, u, w = a0 + n, b0 + n, u0 + 3 * n, w0 + 3 * n
                if min(a, b, u, w) < 0:
                    continue
                M = M0 + 3 * n
                if min(M - tx, M - ty) < 0:
                    continue
                x = side_labels(f1, f2, u, s1, s2)
                y = side_labels(g1, g2, w, t1, t2)
                if not x or not y:
                    continue
                Hchoices = 2 ** (a + b)
                if Hfactor is not None:
                    Hchoices, rem = divmod(Hchoices * (Hfactor + 3 * n), 2)
                    require(rem == 0, "nonintegral number of H assignments")
                if not Hchoices:
                    continue
                m = 14 + 8 * n + d
                # The listed rows and the four other groups receive row
                # labels. The factor mult already includes d! divided by
                # factorials of repeated listed rows. Every C cell except
                # the tx or ty leftover cells answers a distinct request
                # from a nonwhole row or a remaining H endpoint.
                assign = fac(m) // (fac(a) * fac(b) * fac(u) * fac(w))
                score = (
                    assign
                    * Hchoices
                    * x
                    * y
                    * mult
                    * fall(cx + u, cx + u - tx)
                    * fall(cy + w, cy + w - ty)
                )
                require(score > 0, "C demand")
                for both in range(max(0, tx + ty - M), min(tx, ty) + 1):
                    # Pair exactly 'both' of the X_C cells with Y_C.
                    # The other X_C cells need distinct Y_B partners.
                    # Finally all remaining X_A cells match arbitrarily.
                    ways = (
                        comb(tx, both)
                        * fall(ty, both)
                        * fall(M - ty, tx - both)
                        * fac(M - tx)
                    )
                    pairs = tx + ty - both
                    key = irreg, J + pairs, incident + pairs
                    out[n][key] += score * ways

    entries = Counter()
    for key, num in profiles(d, meta):
        entries[key] += num
        if len(entries) >= 20000:
            consume(entries)
            entries.clear()
    consume(entries)
    for totals in out:
        for k in totals:
            require(totals[k] % fac(d) == 0, "integer number of label assignments")
            totals[k] //= fac(d)
    print("d", d, dict(meta), flush=True)
    return out


def newton(values):
    """Yield forward differences at 0, i.e. coefficients of binomial(n,j)."""
    v = list(values)
    while v:
        yield v[0]
        v = [y - x for x, y in zip(v, v[1:])]


def double_grid(n):
    """Build and check one d=6 configuration with both shifts equal to one."""
    supports = {
        "12": X,
        "13": "123",
        "14": H,
        "15": X,
        "23": H,
        "24": "234",
        "25": X,
        "34": Y,
        "35": Y,
        "45": Y,
    }
    rows = [(B, supports[B]) for B in DOUBLES]
    a = b = n + 1
    u = w = 3 * n + 4
    rows += [("1", H)] * a + [("3", H)] * b + [("1", X)] * u + [("3", Y)] * w
    m = 20 + 8 * n
    require(
        len(rows) == m and sum(len(B) for B, S in rows) == m + 10, "base cardinality"
    )
    require(all(set(B) <= set(S) for B, S in rows), "occupied support")
    require(
        all(
            len(set(B).intersection(D)) <= 1 for (B, S), (D, T) in combinations(rows, 2)
        ),
        "rectangle in base",
    )

    def cell(B, i):
        return DOUBLES.index(B), i

    pairs = [(cell("13", "2"), cell("45", "3")), (cell("24", "3"), cell("15", "2"))]
    free = {(r, i) for r, (B, S) in enumerate(rows) for i in S if i not in B}
    required = free.copy()
    for x, y in pairs:
        free.remove(x)
        free.remove(y)

    def group(S, columns):
        return sorted((r, i) for r, i in free if rows[r][1] == S and i in columns)

    # Only the ten double bases are marked. Their residual endpoint counts
    # are h_A=h_B=2 and x_A=x_C=y_B=y_C=1. The three matchings have
    # size 3*n+5 and both unmarked H groups have size n+1.
    groups = [
        group(H, "12"),
        group(H, "34"),
        group(X, "12"),
        group(X, "5"),
        group(Y, "34"),
        group(Y, "5"),
    ]
    require(
        [sum(r < 10 for r, i in block) for block in groups] == [2, 2, 1, 1, 1, 1],
        "marked endpoints",
    )
    for left, right in ((0, 5), (1, 3), (2, 4)):
        require(
            len(groups[left]) == len(groups[right]) == 3 * n + 5,
            "three standard matchings",
        )
        pairs.extend(zip(groups[left], groups[right]))
    require(len(pairs) == 17 + 9 * n and 9 * m - 38 - 8 * len(pairs) == 6, "grid order")
    require(
        Counter(x for pair in pairs for x in pair) == Counter(required),
        "matching coverage",
    )

    # Check C2 and C3 on actual occupied cells, without the compatibility
    # shortcut used in the large direct count.
    crossed = 0
    for (r, i), (s, j) in pairs:
        S, T = rows[r][1], rows[s][1]
        require(r == s or i == j or j not in S or i not in T, "C2")
        crossed += int(j in S or i in T)
        for t, (_, U) in enumerate(rows):
            if t not in (r, s) and i in U and j in U:
                require(not set(S).intersection(T, U).difference((i, j)), "C3")
    require(crossed == 2, "occupied opposite corners")


def double_denominator(raw):
    """Check the repeated denominator for one ordered template.

    Before clearing denominators, the nonconstant factors are
      (3*n+5)^2 * product(3*n+i, i=1..5) / (n+1)^2.
    Multiplication by product(n+i, i=1..6) removes the first n+1.
    The second one cancels against 3*n+3 and leaves the scalar 3.
    """
    for n, per_partition in enumerate(raw):
        m = 20 + 8 * n
        if n in (0, 1, 6):
            double_grid(n)
        # Fix the ten marked rows in a particular relative order. Count
        # choices of their labels, unmarked rows and three bijections.
        labels = comb(m, 10) * fac(m - 10) // (fac(n + 1) ** 2 * fac(3 * n + 4) ** 2)
        count = labels * 2 ** (m - 10) * fac(3 * n + 5) ** 3
        require(0 < count <= per_partition[2, 2, 2], "double-denominator example count")
        normalized = Q(count * fac(n) * fac(n + 6), fac(m) * 2 ** (m - 10) * fac(3 * n))
        cancelled = (
            3
            * prod(n + i for i in range(2, 7))
            * (3 * n + 5) ** 2
            * prod(3 * n + i for i in (1, 2, 4, 5))
        )
        require(normalized * fac(10) == cancelled, "second copy of n+1")
    print("d 6 repeated denominator checked, including three explicit grids.")


def run(d, compare):
    degree = 2 * d + 7
    raw = counts(d, degree + 4)
    normalized = []
    for n, row in enumerate(raw):
        m = 14 + 8 * n + d
        ratio = Q(fac(n) * fac(n + d), fac(m) * 2 ** (m - 10) * fac(3 * n))
        # The 15 choices of partition cancel in the normalization.
        normalized.append({key: value * ratio for key, value in row.items()})
    keys = set().union(*(row.keys() for row in raw))
    for key in keys:
        coeff = list(newton(z.get(key, Q(0)) for z in normalized))
        require(
            all(c >= 0 for c in coeff) and not any(coeff[degree + 1 :]),
            "joint coefficient",
        )
        active = [i for i, c in enumerate(coeff) if c]
        require(
            active == list(range(min(active), max(active) + 1)),
            "gap in joint coefficients",
        )
        require(min(active) <= d + 1 < d + 2 <= max(active), "common positive indices")
        r, j, k = key
        require(
            j <= k <= j + 2 * r
            and 2 * k - j <= d + r
            and 3 * r <= d + j
            and 4 * r <= d + j + k,
            "joint stability inequalities",
        )
        v = k - 2 * r
        z = d - v - r
        lead = (
            3 ** (d + 5) * Q(5, 2) ** r * 2**v / (fac(r) * fac(v) * fac(z))
            if j == k and min(v, z) >= 0
            else 0
        )
        require(coeff[degree] == lead * fac(degree), "joint leading coefficient")
    totals = [sum(row.values(), Q(0)) for row in normalized]
    coeff = [q / fac(j) for j, q in enumerate(newton(totals))]
    require(
        coeff[degree] == 3 ** (d + 5) * Q(11, 2) ** d / fac(d),
        "total leading coefficient",
    )
    excepted = {(0, 0), (0, 1), (1, 1), (0, 3)}
    for i, c in enumerate(coeff):
        require(
            c >= 0 and (c > 0) == (i <= degree and (i, d) not in excepted),
            "Newton sign pattern",
        )
    if d == 6:
        double_denominator(raw)
    print(
        "d",
        d,
        "statistics",
        len(keys),
        "C_d(0)",
        15 * sum(raw[0].values()),
        "C_d(1)",
        15 * sum(raw[1].values()),
        flush=True,
    )
    print("Newton", d, ", ".join(map(str, coeff[: degree + 1])), flush=True)
    if compare and d <= 3:
        # Optional comparison after the entire independent computation.
        import count_small

        for n in (0, 1, 3, degree + 2):
            published = count_small.aggregate(n, d)
            require(
                normalized[n] == {k: v * fall(n + d, d) for k, v in published.items()},
                ("release cross-check", d, n),
            )
        print("Matches the supplied support sum by R,J,K at four orders", flush=True)


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization (-O or -OO).")
    p = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    p.add_argument(
        "d",
        type=int,
        nargs="*",
        metavar="d",
        help="one or more integers from 0 to 6, default all seven",
    )
    p.add_argument(
        "--compare",
        action="store_true",
        help="compare four orders per d <= 3 with count_small.py",
    )
    options = p.parse_args()
    if any(not 0 <= d <= 6 for d in options.d):
        p.error("choose d between 0 and 6")
    check_local_rules()
    for d in options.d or range(7):
        run(d, options.compare)
    print("Direct labelled counts and finite differences passed.")


if __name__ == "__main__":
    main()
