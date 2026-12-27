#!/usr/bin/env python3
"""Integer-only verification for the five-column limited augmented Zarankiewicz number.

This file requires Python 3.9+ and the adjacent profiles.txt. No optimization
software, floating-point operation or downloaded data is used.
"""
import argparse
import json
import re
from concurrent.futures import ProcessPoolExecutor
from contextlib import redirect_stdout
from io import StringIO
from functools import lru_cache
from itertools import combinations, permutations, product
from math import factorial, gcd
from pathlib import Path
from collections import defaultdict


def require(ok, *detail):
    if not ok:
        raise ValueError(detail)


def subsets(s, size):
    return tuple(map(frozenset, combinations(sorted(s), size)))


V = frozenset(range(1, 6))
D = V - {5}
EDGES = subsets(D, 2)
BASE_PAIRS = subsets(V, 2)
TRIPLES = subsets(V, 3)
SUPPORTS = sum((subsets(V, r) for r in range(2, 6)), ())
BASES = subsets(V, 1) + BASE_PAIRS


def supported(S, tau):
    return all(tau[t] > 0 for t in subsets(S, 3))


def possible(S, i, T, j, tau):
    """Necessary pair tests, proved in the paper. S and T include the base cells."""
    if i == j:
        return S & T == {i}
    if S == T:
        # Different rows fail the cross-corner test. In the same row, every
        # triple through both endpoints must occur in that row alone.
        return len(S) >= 3 and all(tau[frozenset((i, j, z))] == 1
                                   for z in S - {i, j})
    if j in S and i in T:
        return False
    hits = int(j in S) + int(i in T)
    return all(tau[frozenset((i, j, z))] == hits for z in (S & T) - {i, j})


def check_no_high():
    # The sole potential obstruction after the incidence count consists of
    # the four size-four rows containing column 5 and no short rows.
    tau = {t: 2 if 5 in t else 1 for t in TRIPLES}
    big = tuple(V - {j} for j in D)
    rest = tuple(T for T in SUPPORTS if len(T) == 3 and 5 in T)
    for S in big:
        for T in big + rest:
            for i, j in product(S, T):
                require(not possible(S, i, T, j, tau), S, i, T, j)


def orbit(code):
    vals = dict(zip(EDGES, code))
    return {''.join(vals[frozenset(p[i - 1] for i in e)] for e in EDGES)
            for p in permutations(sorted(D))}


def check_profiles():
    # A code gives the six remaining triple counts once D is high.
    # The sole unpriced class is a perfect matching with label 2.
    special = orbit('002200')
    require(len(special) == 3)
    covered = special.copy()
    rows_checked = pairs_checked = 0
    lines = Path(__file__).with_name('profiles.txt').read_text(encoding='ascii').splitlines()
    lean = Path(__file__).with_name('Lean5')
    packed = {}
    if lean.is_dir():
        for file in lean.glob('ZCert?.lean'):
            for n, p, b, z0, u in re.findall(
                    r'certificate_(\d+) : Cert (\d+) (\d+) (\d+) (\d+)', file.read_text(encoding='utf-8')):
                require(int(n) not in packed)
                packed[int(n)] = tuple(map(int, (p, b, z0, u)))
        require(set(packed) == set(range(65)))
    for index, line in enumerate(lines):
        fields = line.split()
        require(list(map(len, fields)) == [6, 10, 6, 30, 20, 5], fields)
        require(all(c in '0123456789' for c in ''.join(fields)), fields)
        code, base, unique, *weights = fields
        require(set(code) <= set('012'), code)
        orb = orbit(code)
        require(not (orb & covered), code)
        covered.update(orb)
        tau = {e | {5}: int(a) for e, a in zip(EDGES, code)}
        tau.update({s: 2 for s in subsets(D, 3)})
        c = dict(zip(BASE_PAIRS, map(int, base)))
        z = {e | {5}: int(a) for e, a in zip(EDGES, unique)}
        require(all(not fee or tau[t] == 1 for t, fee in z.items()), code, z)
        require(sum(c.values()) + sum(z.values()) <= 27, code, c, z)
        w = {(S, i): 4 for S in BASE_PAIRS for i in S}
        for size, digits in enumerate(weights, 3):
            ports = [(S, i) for S in subsets(V, size) for i in sorted(S)]
            w.update(zip(ports, map(int, digits)))
        if packed:
            def mask(T):
                return sum(1 << (i - 1) for i in T)

            def pack(table):
                return sum(v << (4 * mask(T)) for T, v in table.items())

            packed_ports = sum(v << (4 * (5 * mask(T) + i - 1)) for (T, i), v in w.items())
            require(packed[index] == (pack(tau), pack(c), pack(z), packed_ports), index, code)
        endpoints = []
        for S in SUPPORTS:
            if not supported(S, tau):
                continue
            endpoints.extend((S, i) for i in S)
            fee = sum(value for t, value in z.items() if t <= S)
            for B0 in BASES:
                if B0 <= S:
                    bound = c[B0] if len(B0) == 2 else 4
                    require(sum(w[S, i] for i in S - B0) <= bound + fee, code, S, B0)
                    rows_checked += 1
        for (S, i), (T, j) in combinations(endpoints, 2):
            if possible(S, i, T, j, tau):
                require(w[S, i] + w[T, j] >= 4, code, S, i, T, j)
                pairs_checked += 1
    require(covered == {''.join(s) for s in product('012', repeat=6)}, len(covered))
    require(len(lines) == 65)
    if packed:
        print('Verified agreement with all 65 packed Lean certificates.')
    print(f'Checked 729 codes, 65 priced orbits, {rows_checked} row inequalities, '
          f'{pairs_checked} pair inequalities.')


A, B, C = frozenset((1, 2)), frozenset((3, 4)), frozenset((5,))
H, X, Y = A | B, A | C, B | C
BLOCKS = (H, X, Y)
TAU = {t: 2 if any(t <= b for b in BLOCKS) else 0 for t in TRIPLES}
LEGAL = tuple(S for S in SUPPORTS if supported(S, TAU))


def weight(S, i, d, p):
    # Scale d, with r=p/d.
    if S == H:
        return p
    if C <= S and (len(S) == 2 or i in C):
        return d - p
    return d // 2


def budget(base, d, p):
    if len(base) == 1:
        return 3 * d // 2 - p
    if C <= base:
        return d // 2
    if base in (A, B):
        return max(2 * p, d - p)
    return 2 * p


def check_block_bounds():
    for d, p, slope, fixed in [(4, 1, 5, 22), (6, 2, 7, 36), (8, 3, 9, 52)]:
        require(sum(budget(b, d, p) for b in BASE_PAIRS) == fixed)
        require(all(budget(b, d, p) == slope for b in subsets(V, 1)))
        for S in LEGAL:
            for b in BASES:
                if b <= S:
                    slack = budget(b, d, p) - sum(weight(S, i, d, p) for i in S - b)
                    require(slack >= 0, d, S, b)
                    if d == 8 and S not in BLOCKS:
                        require(slack >= 1, d, S, b)
            for T in LEGAL:
                for i, j in product(S, T):
                    if possible(S, i, T, j, TAU):
                        require(weight(S, i, d, p) + weight(T, j, d, p) >= d,
                                d, S, i, T, j)


def role(S, i):
    # H_A, H_B, X_C, Y_C, X_A, Y_B, AAB, ABB
    if S == H:
        return 0 if i in A else 1
    if S == X:
        return 2 if i in C else 4
    if S == Y:
        return 3 if i in C else 5
    require(S < H and len(S) == 3, S)
    return 6 if A <= S else 7


def check_stability():
    # All role statements used in the equality case are checked on supports.
    allowed = {frozenset(e) for e in [(0, 3), (1, 2), (4, 5), (6, 5), (7, 4)]}

    def plus(S, i):
        return weight(S, i, 8, 3) + (0 if S in BLOCKS else 1 if len(S) == 3 else 2)

    def minus(S, i):
        return weight(S, i, 8, 3) - int(S not in BLOCKS and len(S) == 3)

    def short(S, i):
        return weight(S, i, 8, 3) if S in BLOCKS else 2 if len(S) == 3 else 5

    def single_price(S, i):
        return weight(S, i, 8, 3) if len(S) >= 3 else 6

    for S in LEGAL + subsets(V, 1):
        irregular = int(S not in BLOCKS)
        for b in BASES:
            if not b <= S:
                continue
            cap = budget(b, 8, 3)
            require(sum(plus(S, i) for i in S - b) <= cap + irregular, S, b)
            require(sum(minus(S, i) for i in S - b) + 3 * irregular <= cap, S, b)
            require(sum(short(S, i) for i in S - b) + 4 * irregular <= cap, S, b)
            require(len(S - b) * irregular <= 2 * irregular)
            require(sum(single_price(S, i) for i in S - b)
                    + (3 - len(S - b)) * irregular + int(len(S) <= 2) <= cap, S, b)
            slack = cap - sum(weight(S, i, 8, 3) for i in S - b)
            require(slack >= irregular)
            if slack == irregular:
                require(len(S) >= 3)
                if len(b) == 2:
                    require(S == (H if not b & C else (X if b & A else Y)))
                elif S in (X, Y):
                    require(not b & C)
                elif irregular:
                    require(len(S) == 3 and S < H)
        if len(S) < 2:
            continue
        for T in LEGAL:
            for i, j in product(S, T):
                if possible(S, i, T, j, TAU):
                    hit = int(i in T or j in S)
                    outside = int(not standard(S, i, T, j))
                    require(hit <= outside)
                    require(plus(S, i) + plus(T, j) >= 8 + 2 * outside - hit, S, i, T, j)
                    require(minus(S, i) + minus(T, j) >= 8 - hit, S, i, T, j)
                    require(short(S, i) + short(T, j) >= 8 - hit - outside, S, i, T, j)
                    require(outside - hit <= irregular + int(T not in BLOCKS))
                    u = int(S not in BLOCKS and T not in BLOCKS)
                    v = int(S in BLOCKS and T in BLOCKS and outside)
                    require(single_price(S, i) + single_price(T, j)
                            >= 8 + u + v + outside - hit, S, i, T, j)
                    if S in BLOCKS and T in BLOCKS:
                        require(outside == int({S, T} == {X, Y} and 5 in (i, j)))
                    cost = weight(S, i, 8, 3) + weight(T, j, 8, 3)
                    if min(len(S), len(T)) >= 3 and cost == 8:
                        require(frozenset((role(S, i), role(T, j))) in allowed)
    print('Checked the refined joint bounds and all local equality conditions.')


def check_signed_charges():
    # These signs describe the additional linear combination used at k=7,13.
    lambdas = (4, 2, -2, -4, -1, 1, -1, 1)

    def mu(b):
        if len(b) == 1:
            return -3
        if b == A:
            return 4
        if b == B:
            return 8
        if C <= b:
            return -1 if A & b else 1
        return 6

    require(sum(map(mu, BASE_PAIRS)) == 36)
    for d, p, tight, defect in [(6, 2, {-12, -6, 0}, {-7, -5, 1, 5, 11, 13}),
                                (8, 3, {0, 11, 13}, {-12, -6, 1, 5})]:
        values = [set(), set()]
        for S in LEGAL:
            for b in BASES:
                if b <= S:
                    slack = budget(b, d, p) - sum(weight(S, i, d, p) for i in S - b)
                    if slack <= 1:
                        require(len(S) >= 3 and (slack == 1 or S in BLOCKS))
                        x = sum(lambdas[role(S, i)] for i in S - b) - mu(b)
                        values[slack].add(x)
        require(values == [tight, defect], d, values)
        for S, T in product(LEGAL, repeat=2):
            if min(len(S), len(T)) < 3:
                continue
            for i, j in product(S, T):
                if possible(S, i, T, j, TAU):
                    slack = weight(S, i, d, p) + weight(T, j, d, p) - d
                    x = -lambdas[role(S, i)] - lambdas[role(T, j)]
                    if slack == 0:
                        require(x == 0, S, i, T, j)
                    if slack == 1 and S in BLOCKS and T in BLOCKS:
                        require(x in (1, 5), S, i, T, j)
        k = 7 if d == 6 else 13
        target = 3 * k - 36
        # Enumerate the possible sums of signed contributions with one defect.
        nterms = k + 10 + (14 if k == 7 else 21)
        totals = defect | {1, 5}
        for _ in range(nterms - 1):
            totals = {s + a for s in totals for a in tight}
        require(target not in totals, k, target)


def check_exception(k, target, d, p):
    # This additional finite check does not need the paper's case split.
    # Coarsening endpoints to eight roles only enlarges the set of matchings.
    cap = sum(budget(b, d, p) for b in BASE_PAIRS) + k * budget(C, d, p)
    require(cap - target * d == 1)
    compatible = [set() for _ in range(8)]
    for S, T in product(LEGAL, repeat=2):
        if min(len(S), len(T)) < 3:
            continue
        for i, j in product(S, T):
            if possible(S, i, T, j, TAU):
                compatible[role(S, i)].add(role(T, j))

    def choices(bases):
        out = set()
        for b in bases:
            for S in LEGAL:
                if b <= S:
                    cost = budget(b, d, p) - sum(weight(S, i, d, p) for i in S - b)
                    if cost <= 1:
                        require(len(S) >= 3)
                        row = [0] * 8
                        for i in S - b:
                            row[role(S, i)] += 1
                        out.add((cost, tuple(row)))
        return out

    states = {(0, (0,) * 8)}
    singles = choices(subsets(V, 1))
    for options in [choices([b]) for b in BASE_PAIRS] + [singles] * k:
        states = {(u + v, tuple(a + b for a, b in zip(x, y)))
                  for u, x in states for v, y in options if u + v <= 1}

    @lru_cache(None)
    def matched(x):
        if not any(x):
            return True
        i = next(t for t, n in enumerate(x) if n)
        rest = list(x)
        rest[i] -= 1
        for j in compatible[i]:
            if rest[j]:
                rest[j] -= 1
                if matched(tuple(rest)):
                    return True
                rest[j] += 1
        return False

    candidates = {x for _, x in states if sum(x) == 2 * target}
    require(candidates and not any(map(matched, candidates)), k, target)
    print(f'k={k}: excluded {target} pairs in all {len(candidates)} candidate role counts.')

# Direct base and pair witnesses. Equal letters form a pair within one tile.
EVEN = '+.a+. .++c. .b++. +.+.e +.b.+ d.+.+ c..++ .+.+d ++.af .+fe+'.split()
ODD = '.ac+. .++d. .+b+. ++..f +e..+ a+..+ +.+.b +..+d ..f++ c.++g .g+e+'.split()
TWO = '.+ab. +.b.a'.split()


def small(k):
    base, pairs = [], []
    for rows in [ODD if k % 2 else EVEN] + [TWO] * (k // 2):
        ends = defaultdict(list)
        for row in rows:
            require(len(row) == 5)
            for j, c in enumerate(row, 1):
                if c not in '+.':
                    ends[c].append((len(base), j))
            base.append(frozenset(i for i, c in enumerate(row, 1) if c == '+'))
        for pair in ends.values():
            require(len(pair) == 2)
            pairs.append(tuple(pair))
    return base, pairs


def single(i):
    return frozenset((i,))


def tile(name):
    # Each row is a triple (block union, chosen support, base).
    def copies(T, i, n):
        return [(T, T, single(i))] * n

    if name in ('six', 'twelve'):
        out = []
        for b in BASE_PAIRS:
            T = H
            if C <= b or (name == 'six' and b in (A, B)):
                T = X if b & A else Y
            out.append((T, T, b))
        a = 3 if name == 'six' else 6
        return out + copies(X, 1, a) + copies(Y, 3, a)
    if name == 'two':
        return copies(X, 5, 1) + copies(Y, 5, 1)
    if name == 'three':
        return [(H, H - {4}, single(1))] + copies(X, 1, 1) + copies(Y, 3, 1)
    if name == 'eight':
        return copies(H, 1, 1) + copies(H, 3, 1) + copies(X, 1, 3) + copies(Y, 3, 3)
    if name == 'nine':
        return copies(H, 1, 2) + copies(X, 1, 4) + copies(Y, 3, 2) + copies(Y, 5, 1)
    raise ValueError(name)


def blocks(names):
    base, pairs = [], []
    for name in names:
        groups = defaultdict(list)
        for T, S, b in tile(name):
            require(b <= S <= T and T in BLOCKS)
            for j in S - b:
                part = next(L for L in (A, B, C) if j in L)
                groups[T, part].append((len(base), j))
            base.append(b)
        for u, v in [((H, A), (Y, C)), ((H, B), (X, C)), ((X, A), (Y, B))]:
            require(len(groups[u]) == len(groups[v]), name, u, v)
            pairs.extend(zip(groups[u], groups[v]))
    return base, pairs


def plan(k):
    if k in (6, 8, 9, 10, 11, 13):
        out, rest = ['six'], k - 6
    else:
        require(k >= 12)
        q, rest = divmod(k - 12, 8)
        if rest == 1:
            require(q >= 1)
            return ['twelve', 'nine'] + ['eight'] * (q - 1)
        out = ['twelve'] + ['eight'] * q
    if rest % 2:
        out.append('three')
        rest -= 3
    require(rest >= 0 and rest % 2 == 0)
    return out + ['two'] * (rest // 2)


def formula(k):
    return (52 + 9 * k) // 8 - int(k in (4, 5, 7, 13))


def check_grid(k, base, pairs, loss=0):
    """Check both forbidden patterns on cells, independently of the profile test."""
    require(len(base) == k + 10 and len(pairs) == formula(k) - loss, k, len(pairs))
    require(sum(map(len, base)) == k + 20)
    require(all(b <= V for b in base))
    for b, c in combinations(base, 2):
        require(len(b & c) <= 1)
    cells = {(r, j) for r, b in enumerate(base) for j in b}
    for pair in pairs:
        for r, j in pair:
            require(0 <= r < len(base) and j in V and (r, j) not in cells)
            cells.add((r, j))
    for (r, i), (s, j) in pairs:
        if r != s and i != j:
            require(not {(r, j), (s, i)} <= cells, k, r, i, s, j)
        for t in range(len(base)):
            if t in (r, s):
                continue
            for z in V - {i, j}:
                require(not {(t, z), (t, i), (t, j), (r, z), (s, z)} <= cells,
                        k, r, i, s, j, t, z)


def sharp_tile(d, step=False):
    """Generate one of the five starting grids or four extension modules."""
    rows = []

    def append(S, b, kind=None):
        rows.append((S, b, kind))

    if step:
        require(0 <= d <= 3)
        e = d % 2
        for i in range(2):
            append(H, single(1 if i < 1 + e else 3))
        nx, ny = 3 + e, 3 - e
    else:
        require(d in (0, 2, 4, 6, 8))
        for b in BASE_PAIRS:
            S = H if C.isdisjoint(b) else (X if A & b else Y)
            append(S, b)
        nx = ny = 6
    for _ in range(nx):
        append(X, single(2))
    for _ in range(ny):
        append(Y, single(4))
    for _ in range(d // 2):
        append(A | {3}, single(1), 'RA')
    for _ in range((d + 1) // 2):
        append(B | {1}, single(3), 'RB')

    ends = defaultdict(list)
    for i, (S, b, kind) in enumerate(rows):
        for j in sorted(S - b):
            ends[kind or S, j].append((i, j))
    pairs = []
    for kind, u, v, side in [('RA', 2, 3, Y), ('RB', 4, 1, X)]:
        for x in ends[kind, u]:
            pairs.append((x, ends[side, v].pop()))
        for x in ends[kind, v]:
            pair = next(ends[side, j] for j in sorted(side - C) if ends[side, j])
            pairs.append((x, pair.pop()))

    def group(S, T):
        return [p for j in sorted(T) for p in ends[S, j]]

    for u, v in [((H, A), (Y, C)), ((H, B), (X, C)), ((X, A), (Y, B))]:
        left, right = group(*u), group(*v)
        require(len(left) == len(right), u, v)
        pairs.extend(zip(left, right))
    require(len(rows) == (8 if step else 22) + d)
    require(len(pairs) == (9 if step else 20) + d)
    return [b for _, b, _ in rows], pairs


def append_grids(*grids):
    base, pairs = [], []
    for b, es in grids:
        n = len(base)
        base.extend(b)
        pairs.extend(((n + i, x), (n + j, y)) for (i, x), (j, y) in es)
    return base, pairs


def supports(base, pairs):
    rows = list(base)
    for pair in pairs:
        for i, x in pair:
            rows[i] = rows[i] | {x}
    return rows


def check_sharpness():
    # The two parity witnesses can be extended forever without gaining
    # any new supported triple. Either seed already has at least seven.
    for k in (0, 1):
        rows = supports(*small(k))
        tri = {t for t in TRIPLES if any(t <= s for s in rows)}
        require(len(tri) >= 7)
        for T in (frozenset((2, 3, 4)), frozenset((1, 3, 5))):
            require(sum(T <= s for s in rows) >= 2)
    for r in range(0, 9, 2):
        for d in (None, 0, 1, 2, 3):
            s = int(d is not None)
            count = r + (d or 0)
            k = 12 + 8 * s + count
            q = 20 + 9 * s + count
            grid = sharp_tile(r)
            if s:
                grid = append_grids(grid, sharp_tile(d, step=True))
            check_grid(k, *grid, loss=formula(k) - q)
            rows = supports(*grid)
            hits = sum(x in rows[j] or y in rows[i] for (i, x), (j, y) in grid[1])
            require(hits == 2 * count)
            require(sum(S not in BLOCKS for S in rows) == count)
            for U in TRIPLES:
                require(min(2, sum(U <= S for S in rows)) == TAU[U])
    print('Checked five saturated grids and all four extensions after each grid.')


def standard(S, i, T, j):
    def orient(U, u, W, w):
        return ((U == H and u in A and W == Y and w in C)
                or (U == H and u in B and W == X and w in C)
                or (U == X and u in A and W == Y and w in B))

    return orient(S, i, T, j) or orient(T, j, S, i)


# Coordinates are (R,J,K,Delta). The first three examples realize twice
# their primitive vector, and the others realize the primitive vector.
RAYS = ((0, 0, 0, 1), (0, 1, 1, 1), (1, 2, 2, 1), (1, 0, 2, 3),
        (1, 1, 1, 2), (1, 0, 1, 3), (1, 0, 0, 4))
FACETS = ((0, 1, 0, 0), (0, -1, 1, 0), (2, 1, -1, 0),
          (1, 1, -2, 1), (-3, 1, 0, 1), (-4, 1, 1, 1))


def ray_witness(index):
    """The seven small grids in the proof of the cone theorem."""
    require(1 <= index <= 7)
    P, Q = A | {3}, B | {1}
    rows = []
    for b in BASE_PAIRS:
        S = H if C.isdisjoint(b) else X if A & b else Y
        if index in (5, 6) and b == {1, 3}:
            S = P
        if index == 7 and b == {1, 5}:
            S = b
        rows.append((S, b))
    rows += [(X, single(2))] * 6 + [(Y, single(4))] * 6
    additions = {
        1: [(X, 5), (Y, 5)],
        2: [(X, 1), (Y, 3)],
        3: [(P, 1), (Q, 3)],
        4: [(P, 1), (X, 1), (Y, 3)],
        5: [(H, 3), (Y, 4)],
        6: [(H, 1), (X, 1), (Y, 3)],
        7: [(H, 1), (X, 1), (X, 1), (Y, 3)],
    }
    rows.extend((S, single(i)) for S, i in additions[index])
    ports = defaultdict(list)
    for i, (S, b) in enumerate(rows):
        for j in sorted(S - b):
            ports[S, j].append((i, j))
    special_pairs = {
        1: [],
        2: [(X, 5, Y, 4), (Y, 5, X, 2)],
        3: [(P, 2, Y, 3), (P, 3, Y, 3), (Q, 4, X, 1), (Q, 1, X, 1)],
        4: [(P, 2, Y, 5), (P, 3, X, 5)],
        5: [(P, 2, Y, 3)],
        6: [(P, 2, Y, 5)],
        7: [],
    }
    pairs = [(ports[S, x].pop(), ports[T, y].pop())
             for S, x, T, y in special_pairs[index]]
    for S, U, T, W in [(H, A, Y, C), (H, B, X, C), (X, A, Y, B)]:
        left = [p for i in sorted(U) for p in ports[S, i]]
        right = [p for j in sorted(W) for p in ports[T, j]]
        require(len(left) == len(right))
        pairs.extend(zip(left, right))
    grid = [b for S, b in rows], pairs
    require(supports(*grid) == [S for S, b in rows])
    return grid


def joint_coordinates(grid):
    base, pairs = grid
    rows = supports(*grid)
    for U in TRIPLES:
        require(min(2, sum(U <= S for S in rows)) == TAU[U])
    r = sum(S not in BLOCKS for S in rows)
    j = sum(x in rows[b] or y in rows[a] for (a, x), (b, y) in pairs)
    k = sum(not standard(rows[a], x, rows[b], y) for (a, x), (b, y) in pairs)
    return r, j, k, 9 * len(base) - 38 - 8 * len(pairs)


def check_cone():
    def dot(u, v):
        return sum(a * b for a, b in zip(u, v))

    def det(a):
        if len(a) == 1:
            return a[0][0]
        return sum((-1) ** i * x * det([row[:i] + row[i+1:] for row in a[1:]])
                   for i, x in enumerate(a[0]))

    def directions(planes):
        # Cofactors of every triple of plane normals give the lines of
        # intersection. Keep both signs only when feasible and normalize.
        require(any(det(x) for x in combinations(planes, 4)))
        result = set()
        for triple in combinations(planes, 3):
            v = tuple((-1) ** i * det([r[:i] + r[i+1:] for r in triple]) for i in range(4))
            g = gcd(*v)
            if g:
                for s in (-1, 1):
                    w = tuple(s * x // g for x in v)
                    if all(dot(a, w) >= 0 for a in planes):
                        result.add(w)
        return result

    require(directions(FACETS) == set(RAYS))
    require(directions(RAYS) == set(FACETS))
    for index, ray in enumerate(RAYS, 1):
        example = ray_witness(index)
        for grid in (example, append_grids(example, blocks(['eight']))):
            check_grid(len(grid[0]) - 10, *grid)
            require(len(grid[1]) > len(grid[0]) - 4)
            require(joint_coordinates(grid) == tuple((2 if index <= 3 else 1) * x for x in ray))
    print('Checked six facets, seven extreme rays, seven optimal grids and their eight-row extensions.')


def saturated_pairings(base, rows):
    """Count pairings when the prescribed labelled rows meet the equality conditions."""
    require(len(base) == len(rows))
    nonwhole = [S for S in rows if S not in BLOCKS]
    total = sum(len(S - b) for S, b in zip(rows, base))
    require(4 * total + len(nonwhole) == 9 * len(rows) - 38)
    for U in TRIPLES:
        require(min(2, sum(U <= S for S in rows)) == TAU[U])
    h = {A: 0, B: 0}
    c = {A: 0, B: 0}
    n = {i: 0 for i in H}
    f = {i: 0 for i in H}
    e = {A: 0, B: 0}
    for S, b in zip(rows, base):
        require(b <= S)
        require(budget(b, 8, 3) - sum(weight(S, i, 8, 3) for i in S - b)
                == int(S not in BLOCKS))
        if S == H:
            for D in (A, B):
                h[D] += len((S - b) & D)
        elif S in (X, Y):
            for i in S - b:
                if i == 5:
                    c[S - C] += 1
                else:
                    n[i] += 1
        else:
            require(S < H and len(S) == 3 and len(b) == 1)
            D = B if A <= S else A
            i, = S & D
            f[i] += len((S - b) - D)
            e[D] += 2
    if h[A] != c[B] or h[B] != c[A] or any(f[i] > n[i] for i in H):
        return 0
    left = sum(n[i] for i in A) - e[A]
    if left < 0 or left != sum(n[i] for i in B) - e[B]:
        return 0
    answer = factorial(h[A]) * factorial(h[B]) * factorial(left)
    for i in H:
        answer *= factorial(n[i]) // factorial(n[i] - f[i])
    for D in (A, B):
        answer *= factorial(sum(n[i] - f[i] for i in D)) // factorial(left)
    return answer


def direct_pairings(base, rows):
    """Recursive independent count by the next available cell and its partners."""
    numbers = defaultdict(int)
    for b, S in zip(base, rows):
        for i in sorted(S - b):
            numbers[S, i] += 1
    types = sorted(numbers, key=lambda t: (t[0] in BLOCKS, t[0] != H, sorted(t[0]), t[1]))
    options = [[b for b, (T, j) in enumerate(types) if possible(S, i, T, j, TAU)]
               for S, i in types]
    weights = [weight(S, i, 8, 3) for S, i in types]
    require(all(a not in partners for a, partners in enumerate(options)))

    @lru_cache(None)
    def visit(state):
        if not any(state):
            return 1
        if sum(x * y for x, y in zip(weights, state)) < 4 * sum(state):
            return 0
        i = next(i for i, n in enumerate(state) if n)
        rest = list(state)
        rest[i] -= 1
        result = 0
        for j in options[i]:
            if rest[j]:
                rest[j] -= 1
                result += state[j] * visit(tuple(rest))
                rest[j] += 1
        return result

    return visit(tuple(numbers[t] for t in types))


def check_matching_counts():
    checked = zero = 0
    for start in (0, 2, 4, 6, 8):
        for step in (None, 0, 1, 2, 3):
            grid = sharp_tile(start)
            if step is not None:
                grid = append_grids(grid, sharp_tile(step, step=True))
            rows = supports(*grid)
            for variant in range(3):
                base = list(grid[0])
                for i, S in enumerate(rows):
                    if variant == 1 and S not in BLOCKS:
                        base[i] = S & (B if A <= S else A)
                    if variant == 2 and S in (X, Y) and len(base[i]) == 1 and i % 2:
                        base[i] = S - C - base[i]
                by_formula = saturated_pairings(base, rows)
                require(by_formula == direct_pairings(base, rows), start, step, variant)
                require(variant or by_formula > 0)
                checked += 1
                zero += int(not by_formula)
    require(zero > 0)
    print(f'Compared labelled equality counts on {checked} row assignments, including {zero} impossible cases.')


def threshold(t):
    return 22 + 8 * max(t + 1, (11 * t + 1) // 3)


def tail_witness(m, t):
    """Construct one joint extremizer on the sharp tail and validate its cells."""
    require(t >= 0 and m >= threshold(t), 'outside the stated tail', m, t)
    n, j = divmod(m - 22, 8)
    q = formula(m - 10) - t
    count = (9 * m - 38) % 8 + 8 * t
    require(count == j + 8 * t)
    s = n - t
    require(s > 0 and count <= 8 + 3 * s)
    rem = count
    steps = []
    for left in range(s - 1, -1, -1):
        d = rem % 2 if rem <= 8 + 3 * left else rem - (8 + 3 * left)
        require(0 <= d <= 3)
        steps.append(sharp_tile(d, step=True))
        rem -= d
    grid = append_grids(sharp_tile(rem), *steps)
    check_grid(m - 10, *grid, loss=t)
    rows = supports(*grid)
    for U in TRIPLES:
        require(min(2, sum(U <= S for S in rows)) == TAU[U])
    require(sum(S not in BLOCKS for S in rows) == count)
    require(len(grid[1]) == q)
    hits = sum(x in rows[j] or y in rows[i] for (i, x), (j, y) in grid[1])
    outside = sum(not standard(rows[i], x, rows[j], y) for (i, x), (j, y) in grid[1])
    require(hits == outside == 2 * count)
    return grid


def check_tail(t):
    first = threshold(t)
    n, j = divmod(first - 1 - 22, 8)
    s, r = n - t, j + 8 * t
    require(j == 7 and s >= 0)
    require(r > 8 + 3 * s or (s == 0 and r % 2 == 1))
    for m in range(first, first + 8):
        tail_witness(m, t)
    print(f't={t}: checked sharp threshold {first} and eight residue witnesses.')


def check_seeds():
    require(all(r != s and i != j for (r, i), (s, j) in small(0)[1]))
    # Liu and Song, arXiv:2609.07227v1, Theorem 4.1, label columns 0 through 4.
    # The first three pairs from that proof admit both additional pairs at once.
    base = list(BASE_PAIRS)

    def cell(label, column):
        return base.index(frozenset(int(i) + 1 for i in label)), column + 1

    pairs = [(cell(u, i), cell(v, j)) for u, i, v, j in [
        ('01', 2, '02', 3), ('13', 0, '23', 1), ('24', 1, '34', 2),
        ('02', 4, '04', 1), ('03', 4, '12', 0)]]
    check_grid(0, base, pairs, loss=1)
    for k in range(30):
        grid = small(k) if k < 6 or k == 7 else blocks(plan(k))
        check_grid(k, *grid)
    for k in range(14, 22):
        require(plan(k + 8) == plan(k) + ['eight'] or
                sorted(plan(k + 8)) == sorted(plan(k) + ['eight']))
        require(formula(k + 8) == formula(k) + 9)
    print('Checked cell witnesses through m=39, including eight successive tail residues.')


def one_task(task):
    fn, *arguments = task
    output = StringIO()
    with redirect_stdout(output):
        fn(*arguments)
    return output.getvalue()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=4, help='worker processes (1 for serial)')
    parser.add_argument('--example', nargs=2, type=int, metavar=('M', 'T'),
                        help='instead output a verified extremizer at m=M, deficit T, as JSON')
    args = parser.parse_args()
    if args.example:
        m, t = args.example
        if t < 0 or m < threshold(t):
            parser.error(f'Choose t >= 0 and m >= M(t) = {threshold(t)}.')
        base, pairs = tail_witness(m, t)
        print(json.dumps(dict(m=m, t=t, q=len(pairs), R=(9*m - 38) % 8 + 8*t,
                              base=[sorted(b) for b in base],
                              pairs=[[[i + 1, x], [j + 1, y]] for (i, x), (j, y) in pairs])))
        return
    if not 1 <= args.jobs <= 16:
        parser.error('Choose between 1 and 16 workers.')
    tasks = [(check_no_high,), (check_profiles,), (check_block_bounds,), (check_stability,),
             (check_signed_charges,), (check_exception, 7, 14, 6, 2),
             (check_exception, 13, 21, 8, 3), (check_seeds,), (check_sharpness,), (check_cone,),
             (check_matching_counts,)]
    tasks.extend((check_tail, t) for t in range(5))
    if args.jobs == 1:
        for result in map(one_task, tasks):
            print(result, end='')
    else:
        with ProcessPoolExecutor(max_workers=args.jobs) as pool:
            for result in pool.map(one_task, tasks):
                print(result, end='')
    print('All finite checks passed.')


if __name__ == '__main__':
    main()
