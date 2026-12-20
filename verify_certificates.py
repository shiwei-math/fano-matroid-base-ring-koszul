"""Exact finite proofs for Koszulness of the Fano matroid base ring.

Coordinates are integers in ground-set order. Bit j of a mask denotes
column j of the current configuration, starting at zero. The input files
supply choices and proof trails. All constraints are reconstructed here.
"""

import argparse
import sys

if not __debug__:
    sys.exit(1)

import json
from collections import Counter, defaultdict
from functools import cache, reduce
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod
from operator import add, sub, xor
from pathlib import Path


def load_data(name):
    def invalid(x):
        raise ValueError("expected integer data", x)

    return json.loads(
        Path(__file__).with_name(name).read_text("ascii"),
        parse_float=invalid,
        parse_constant=invalid,
    )


# For a matrix input the omitted left block is the identity. Sparse
# configurations list all excluded sets of the given rank.
def basis_columns(n, names):
    return [tuple(int(i in name) for i in range(n)) for name in names]


def matroid(n, rank, allowed):
    return basis_columns(n, [x for x in combinations(range(n), rank) if allowed(x)])


def sparse(n, r, text):
    avoid = {tuple(sorted(ord(c) - 97 for c in word)) for word in text.split()}
    assert len(avoid) == len(text.split())
    assert all(len(set(v)) == len(v) == r and max(v) < n for v in avoid)
    assert all(len(set(x) & set(y)) <= r - 2 for x, y in combinations(avoid, 2))
    return matroid(n, r, lambda v: v not in avoid)


def represented(block, p):
    r = len(block)
    rows = [
        tuple(int(i == j) for j in range(r)) + tuple(map(int, row)) for i, row in enumerate(block)
    ]
    perms = [(q, (-1) ** sum(i > j for i, j in combinations(q, 2))) for q in permutations(range(r))]

    def nonzero(v):
        return sum(sign * prod(rows[i][v[q[i]]] for i in range(r)) for q, sign in perms) % p

    return matroid(len(rows[0]), r, nonzero)


def dual(d):
    return sorted([tuple(1 - a for a in row) for row in d], reverse=True)


def catalog():
    faces = "abfg bcdg defg cdeh aefh abch"
    q = faces + " abde cfgh bcef adgh acdf"
    non_pappus_lines = "abc ceg bfg cdh afh bdi aei ghi"
    return {
        "F7": matroid(7, 3, lambda v: reduce(xor, (i + 1 for i in v))),
        "nonFano": represented(["0111", "1011", "1101"], 3),
        "V8": sparse(8, 4, "abcd abef cdef abgh efgh"),
        "AG32": matroid(8, 4, lambda v: reduce(xor, v)),
        "P8": represented(["2110", "1101", "1011", "0112"], 3),
        "L8": sparse(8, 4, faces + " aceg bdfh"),
        "R8": represented(["2111", "1211", "1121", "1112"], 3),
        "Q8": sparse(8, 4, q),
        "F8": sparse(8, 4, q + " aceg"),
        "T8": represented(["0111", "1011", "1101", "1110"], 3),
        "Pappus": sparse(9, 3, "def " + non_pappus_lines),
        "nonPappus": sparse(9, 3, non_pappus_lines),
        "AG23": matroid(9, 3, lambda v: sum(i % 3 for i in v) % 3 or sum(i // 3 for i in v) % 3),
    }


def has_fano(d):
    n = len(d[0])
    for orient in (d, dual(d)):
        r = sum(orient[0])
        if r < 3 or r > n - 4:
            continue
        for keep in combinations(range(n), 7):
            for fix in combinations(sorted(set(range(n)) - set(keep)), r - 3):
                f = {
                    tuple(a[i] for i in keep)
                    for a in orient
                    if all(a[i] for i in fix) and sum(a[i] for i in keep) == 3
                }
                if len(f) == 28 and all(
                    sum(a[i] * a[j] for a in f) == 4 for i, j in combinations(range(7), 2)
                ):
                    yield (orient == d, keep, fix)


DATA = load_data("fano_data.json")
ALL = catalog()
D = ALL["F7"]
L = [x for x in D if x[0] + x[1] >= 1]
R = [x for x in D if x[0] + x[1] <= 1]
B = [a + (int(i in (0, 3, 4, 5)),) for i, a in enumerate(R)]
T = [b + (0 if i == 4 else 2 if i == 7 else 1,) for i, b in enumerate(B)]
CSTAR = frozenset((4, 5, 6, 7, 12, 13, 14, 20, 21, 22, 23))
LINES = [x for x in combinations(range(7), 3) if not ((x[0] + 1) ^ (x[1] + 1) ^ (x[2] + 1))]


def bits(s):
    return sum(1 << i for i in set(s))


def plus(u, v):
    assert len(u) == len(v)
    return tuple(map(add, u, v))


def minus(u, v):
    assert len(u) == len(v)
    return tuple(map(sub, u, v))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def layers(x, n):
    # Record all possible last letters, hence also all one-letter divisors.
    ans = [{(0,) * len(x[0]): 0}]
    for _ in range(n):
        m = defaultdict(int)
        for j, g in enumerate(x):
            for a in ans[-1]:
                m[plus(a, g)] |= 1 << j
        ans.append(dict(m))
    return ans


def cut(d, block, k):
    levels = defaultdict(list)
    for row in d:
        levels[sum(row[i] for i in block) - k].append(row)
    assert min(levels) < 0 < max(levels)
    left = [z for v in levels if v >= 0 for z in levels[v]]
    right = [z for v in levels if v <= 0 for z in levels[v]]
    targets = {plus(a, b) for w in [left, right] for a, b in combinations_with_replacement(w, 2)}
    checks = [
        plus(a, b)
        for v in levels
        if v > 0
        for a in levels[v]
        for u in levels
        if u < 0
        for b in levels[u]
    ]
    assert set(checks) <= targets
    return sorted(left, reverse=True), sorted(right, reverse=True), len(levels[0]), len(checks)


def fano_counts():
    assert len(LINES) == 7 and len(D) == 28
    assert (len(L), len(R)) == (20, 24)
    assert cut(D, [0, 1], 1) == (L, R, 16, 32)
    assert {plus(x,y) for x in set(L)-set(R) for y in set(R)-set(L)} <= set(fibers(sorted(set(L) & set(R))))
    assert len(set(dual(D))) == 28 and dual(dual(D)) == D

    def count(n):
        # Visit each bounded composition exactly once, including n=0.
        total = 0
        for a, b in combinations_with_replacement(range(n + 1), 2):
            if a + b > n:
                continue
            for y in product(range(n + 1), repeat=4):
                last = 3 * n - a - b - sum(y)
                if not 0 <= last <= n:
                    continue
                for c, d in {(a, b), (b, a)}:
                    v = (c, d) + y + (last,)
                    if all(v[i] + v[j] + v[k] <= 2 * n for i, j, k in LINES):
                        total += 1
        return total

    vals = [count(n) for n in range(8)]
    assert vals == [1,24,212,1076,3895,11270,27832,61104]
    assert vals == list(map(len,layers(R,7)))
    h = [sum((-1) ** i * comb(7, i) * vals[j - i] for i in range(j + 1)) for j in range(8)]
    assert h == [1, 17, 65, 61, 10, 0, 0, 0]
    return [sum(v * comb(7 - i, j - i) for i, v in enumerate(h[: j + 1])) for j in range(8)]


def left_proof():
    """Minimize each colon using the exact inequalities of the left monoid."""

    def forms(v):
        n, rem = divmod(sum(v), 3)
        assert not rem
        return (
            v
            + tuple(n - t for t in v)
            + tuple(2 * n - v[i] - v[j] - v[k] for i, j, k in LINES)
            + (v[0] + v[1] - n,)
        )

    profiles = [forms(a) for a in L]
    assert all(len(v) == 22 and min(v) >= 0 for v in profiles)
    steps = dict(DATA["STEPS"])
    assert len(steps) == len(DATA["STEPS"]) == 192
    positive = [[a for a, v in zip(L, profiles, strict=True) if v[s]] for s in range(22)]
    zero = (0,) * 7

    @cache
    def lower_gens(r):
        # Intersect with one half-space at a time. Discard a sum if a
        # one-letter predecessor already lies in the same intersection.
        candidates = {zero}
        prev = []
        for j in sorted(
            (i for i, t in enumerate(r) if t), key=lambda i: (len(positive[i]), -r[i], i)
        ):
            ready = set()
            pending = candidates
            while pending:
                more = set()
                for v in pending:
                    if forms(v)[j] >= r[j]:
                        ready.add(v)
                    else:
                        more.update(plus(v, a) for a in positive[j])
                pending = more
            prev.append(j)

            def redundant(v):
                for a in L:
                    p = forms(minus(v, a))
                    if min(p) >= 0 and all(p[s] >= r[s] for s in prev):
                        return True
                return False

            candidates = {v for v in ready if not redundant(v)}
        assert candidates
        return candidates

    @cache
    def check_pair(i, j):
        r = tuple(max(0, t) for t in minus(profiles[j], profiles[i]))
        gen = lower_gens(r)
        supports = {}
        for v in gen:
            assert min(forms(v)) >= 0 and min(forms(minus(plus(v, L[i]), L[j]))) >= 0
            supp = bits(k for k, a in enumerate(L) if min(forms(minus(v, a))) >= 0)
            assert supp
            supports[v] = supp
        return supports

    links = {}
    tally = Counter()
    for m, i in steps.items():
        assert 0 < m < 1 << 20 and 0 <= i < 20 and m & (1 << i)
        smaller = m ^ (1 << i)
        js = [j for j in range(20) if smaller >> j & 1]
        single = bits(
            k for k, b in enumerate(L) if any(minus(plus(L[i], b), L[j]) in L for j in js)
        )
        for j in js:
            for v, supp in check_pair(i, j).items():
                assert single & supp, (i, j, m, v, supp)
                tally[sum(v) // 3] += 1
        links[m] = (smaller, single)
    reach = {(1 << 20) - 1}
    while True:
        new = reach | {s for m in reach if m for s in links[m]}
        if new == reach:
            break
        reach = new
    assert reach == set(steps) | {0}
    assert check_pair.cache_info().misses == 191
    return sorted(tally.items())


def fibers(columns):
    table = defaultdict(list)
    for i, j in combinations_with_replacement(range(len(columns)), 2):
        table[plus(columns[i], columns[j])].append((i, j))
    return dict(table)


def advance(v):
    return v[:-1] + (v[-1] + 1,)


def raisable(pairs):
    points = defaultdict(set)
    for x in pairs:
        points[x[:-1]].add(x[-1])
    for a in points.values():
        assert a == set(range(min(a), max(a) + 1))
    return sorted((x for x in pairs if advance(x) in pairs), key=lambda x: min(pairs[x]))


def check_forms(mutate):
    normals = [
        (0, 0, 3, 3, 0, 0, 0, -3),
        (1, 1, 1, 1, -2, 1, 1, -3),
        (1, 1, 1, 4, 1, -2, 1, -3),
        (2, -1, 2, 2, -1, 2, -1, -3),
        (2, 2, -1, 2, -1, -1, 2, -3),
        (3, 0, 0, 0, 0, 0, 0, -3),
    ]
    high = [frozenset(i for i, b in enumerate(B) if dot(b, y) > 0) for y in normals]
    for y in normals:
        assert y[-1] == -3 and all(dot(b, y) >= 0 and dot(b, y) % 3 == 0 for b in B)
    # Berge's incremental transversal algorithm.
    family = {frozenset()}
    for h in high:
        pool = {u | {j} for u in family for j in h}
        family = {u for u in pool if not any(v < u for v in pool)}
    assert Counter(map(len, family)) == {2: 22, 3: 43, 4: 4}
    bp = fibers(B)
    q = set(raisable(bp))
    assert len(q) == 16
    if mutate:
        q.remove(min(q))
    rest = [{(0,) * 8}, set(B), set(bp)]
    for u in sorted(family, key=lambda u: (len(u), sorted(u))):
        assert all(h & u for h in high)
        assert all(any(h & u == {j} for h in high) for j in u)
        w = tuple(map(sum, zip(*(B[i] for i in u), strict=True)))
        assert any(minus(w, p) in rest[len(u) - 2] for p in q), ("no unit move at", u, w)


def determinant(rows):
    # Ordinary forward elimination using integral cross products and exact divisions.
    m = [list(row) for row in rows]
    n = len(m)
    assert all(len(x) == n for x in m)
    minor = 1
    sign = 1
    for k in range(n - 1):
        if not m[k][k]:
            p = next((j for j in range(k + 1, n) if m[j][k]), None)
            if p is None:
                return 0
            m[k], m[p] = m[p], m[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                q, r = divmod(m[k][k] * m[i][j] - m[i][k] * m[k][j], minor)
                assert r == 0
                m[i][j] = q
        minor = m[k][k]
    return sign * m[-1][-1]


def minor_plane(d, cost, indices, expected):
    m = [d[i] for i in indices]
    h = [cost[i] for i in indices]
    det = determinant(m)
    assert abs(det) == expected
    solution = [
        determinant([row[:j] + (p,) + row[j + 1 :] for row, p in zip(m, h, strict=True)])
        for j in range(len(m))
    ]
    for i, row in enumerate(d):
        diff = (cost[i] * det - dot(row, solution)) * det
        assert diff == 0 if i in indices else diff > 0


def poly(values):
    hist = Counter(v.bit_count() for v in values)
    return [hist[i] for i in range(max(hist) + 1)]


def normal_system(d, cost, pairs, check):
    """Compute normal supports and return a quotient polynomial function.

    check gives the maximal clique count for a supporting plane test.
    Otherwise the caller compares with a known Hilbert series.
    """
    assert all(len(pairs[plus(v, v)]) == 1 for v in d)
    assert len(d) == len(cost) and all(type(x) is int for x in cost)
    # Insert vertices one at a time, explicitly retain every face.
    adj = [0] * len(d)
    restrictions = set()
    for f in pairs.values():
        prices = [cost[a] + cost[b] for a, b in f]
        low = min(prices)
        assert prices.count(low) == 1
        i, j = f[prices.index(low)]
        if i == j:
            assert len(f) == 1
        else:
            adj[j] |= 1 << i
            for p in f:
                restrictions.add((bits(p), bits((i, j))))
    faces = {0}
    for k, w in enumerate(adj):
        faces.update([m | (1 << k) for m in faces if (m & w) == m])
    if check:
        maximal = faces.copy()
        for m in faces:
            v = m
            while v:
                maximal.discard(m ^ (v & -v))
                v &= v - 1
        assert len(maximal) == check
        for m in maximal:
            indices = [i for i in range(len(d)) if m >> i & 1]
            minor_plane(d, cost, indices, 3)

    def quotient(c):
        assert all((not c & p) or c & q for p, q in restrictions)
        return poly(v for v in faces if not v & c)

    return quotient


def as_u(r, h):
    return [sum(z * comb(r - i, j - i) for i, z in enumerate(h) if i <= j) for j in range(r + 1)]


def polynomial_product(a, b):
    y = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, z in enumerate(b):
            y[i + j] += x * z
    return y


def polynomial_diff(a, b):
    return [
        x - y
        for x, y in zip(
            a + [0] * max(0, len(b) - len(a)), b + [0] * max(0, len(a) - len(b)), strict=True
        )
    ]


def eval_degree(pol, n):
    if not n:
        return pol[0]
    return sum(a * comb(n - 1, i - 1) for i, a in enumerate(pol) if i and i <= n)


def multi(d, lower, ordered, terms):
    # Independently form the quotient by forgetting the last coordinate.
    # At fixed downstairs exponent x the kernel has dimension |fibre(x)|-1.
    up = layers(d, 5)
    down = layers(lower, 5)
    out = []
    hist = []
    for n in range(2, 6):
        fiber = defaultdict(set)
        for w in up[n]:
            fiber[w[:-1]].add(w[-1])
        assert fiber.keys() == down[n].keys()
        dimensions = Counter()
        for x, heights in fiber.items():
            dimensions[x] = len(heights) - 1
            assert max(heights) - min(heights) == dimensions[x]
        actual = {w for w in up[n] if advance(w) in up[n]}
        full = set()
        per_x = Counter()
        for (q, mask), pol in zip(ordered, terms, strict=True):
            summands = {plus(q, v) for v, div in up[n - 2].items() if not (mask & div)}
            multiples = {plus(q, v) for v in up[n - 2]}
            assert summands == multiples - full
            assert len(summands) == eval_degree(pol, n - 2)
            full.update(multiples)
            per_x.update(z[:-1] for z in summands)
        assert full == actual and per_x == dimensions
        out.append(len(full))
        hist.append(dict(sorted(Counter(dimensions.values()).items())))
    return out, hist


def test_projection(d, lower, tag, pol, small, cliques, expected, counts, special=None):
    pairs = fibers(d)
    qs = raisable(pairs)
    assert (len(pairs), len(qs)) == {"T": (240, 12), "B": (228, 16)}[tag]
    systems = []
    for i, h in enumerate(DATA[tag + "_HEIGHTS"]):
        quotient = normal_system(d, h, pairs, cliques if i == 0 else None)
        assert quotient(0) == pol
        systems.append(quotient)
    assert len(systems) == {"T": 8, "B": 6}[tag]
    steps = DATA[tag + "_STEPS"][:]
    c = bits(CSTAR)
    assert c == 15757552
    if tag == "T":
        assert steps.pop() == [-1, c, 7]
        special = systems[7](c)
        assert special == [1, 13, 60, 140, 185, 141, 58, 10]
        for q in qs:
            for u in [q, advance(q)]:
                assert any(set(v) & CSTAR for v in pairs[u]), ("endpoint survives", u)
    assert sorted(row[0] for row in steps) == list(range(len(qs)))
    reached = set()
    terms = []
    ordered = []
    total = []
    for i, mask, k in steps:
        q = qs[i]
        multiples = [plus(q, x) for x in d]
        assert bits(j for j, w in enumerate(multiples) if w in reached) == mask
        if k < 0:
            assert tag == "B" and k == -1 and mask == c and len(terms) == 11
            value = special
        else:
            value = systems[k](mask)
        terms.append(value)
        ordered.append((q, mask))
        reached.update(multiples)
        total = polynomial_diff(total, [-v for v in value])
    assert total == expected
    assert polynomial_product([1, 2, 1], polynomial_diff(pol, small)) == [0, 0] + total
    kernel, hist = multi(d, lower, ordered, terms)
    assert kernel == counts
    return special, hist


def projection_proof(r_pol):
    b_pol = as_u(8, [1, 16, 64, 72, 19])
    t_pol = as_u(9, [1, 15, 60, 88, 51, 9])
    special, upper = test_projection(
        T,
        B,
        "T",
        t_pol,
        b_pol,
        224,
        [12, 188, 1176, 4004, 8344, 11172, 9688, 5276, 1644, 224],
        [12, 188, 1364, 6544],
    )
    transferred, lower = test_projection(
        B,
        R,
        "B",
        b_pol,
        r_pol,
        172,
        [16, 204, 1050, 2922, 4880, 5056, 3194, 1130, 172],
        [16, 204, 1254, 5226],
        special,
    )
    assert transferred == special
    return upper, lower


def bad_controls():
    # Move endpoint 7 before 8. Find the first nonlinear colon obstruction itself.
    fs = fibers(B)
    qs = raisable(fs)
    order = [i for i, _, _ in DATA["B_STEPS"]]
    order[11:13] = [7, 8]
    assert sorted(order) == list(range(16))
    div = layers(B, 2)
    prior = [set() for _ in range(3)]
    failures = []
    predicted = 0
    for i in order:
        q = qs[i]
        m = bits(j for j, b in enumerate(B) if plus(q, b) in prior[1])
        survivors = [z for z, a in div[2].items() if not (a & m)]
        predicted += len(survivors)
        failures.extend((i, z) for z in survivors if plus(q, z) in prior[2])
        for t in (1, 2):
            prior[t].update(plus(q, x) for x in div[t])
    assert predicted == 1256 and len(failures) == 2
    bad = [a + ((9453648 >> j) & 1,) for j, a in enumerate(B)]
    bf = fibers(bad)
    x = plus(bad[9], bad[15])
    assert bf[x] == [(9, 15)] and bf[advance(x)] == [(11, 14)]
    assert not (set(bf[x][0]) & CSTAR) and set(bf[advance(x)][0]) & CSTAR
    return failures


# No direct one- or two-coordinate quadratic Groebner lift over Fano.
FIRST = {
    20: tuple(x[0] * x[1] for x in D),
    23: (
        0,
        0,
        0,
        0,
        0,
        -1,
        -1,
        -1,
        0,
        0,
        -1,
        -1,
        0,
        -1,
        0,
        -1,
        0,
        0,
        0,
        0,
        -1,
        0,
        -2,
        -1,
        0,
        -1,
        0,
        -1,
    ),
    28: (
        0,
        0,
        0,
        0,
        0,
        -1,
        -1,
        -1,
        0,
        0,
        -1,
        -1,
        0,
        -1,
        -1,
        -1,
        0,
        0,
        0,
        0,
        -1,
        0,
        -2,
        -1,
        0,
        -1,
        0,
        -1,
    ),
    36: (
        0,
        0,
        0,
        0,
        0,
        -1,
        -1,
        -1,
        0,
        0,
        -1,
        0,
        0,
        -1,
        -1,
        -1,
        0,
        0,
        -1,
        0,
        0,
        0,
        -1,
        -1,
        -1,
        0,
        0,
        -1,
    ),
}


def lift(d, h):
    assert all(type(x) is int for x in h)
    return [x + (y,) for x, y in zip(d, h, strict=True)]


def fano_group():
    perms = set()
    for i, j, k in product(range(1, 8), repeat=3):
        p = [i, j, i ^ j, k, i ^ k, j ^ k, i ^ j ^ k]
        if sorted(p) == list(range(1, 8)):
            perms.add(tuple(D.index(tuple(x[a - 1] for a in p)) for x in D))
    assert len(perms) == 168
    return sorted(perms)


def ternary_search(d, anchors):
    """Enumerate normalized interval heights passing cubic connectivity.

    A rule (a, [(b,c,e),...]) records all size-two fibres closed at a.
    The three other entries are earlier. Each cubic fibre is tested at
    the first stage where all its heights are known.
    """
    assert abs(determinant([d[i] for i in anchors])) == 3
    eqs = [p + q for p, q in (f for f in fibers(d).values() if len(f) == 2)]
    assigned = set(anchors)
    rules = []
    while len(assigned) < len(d):
        pool = defaultdict(list)
        for i, j, k, m in eqs:
            for a, b, c, e in ((i, j, k, m), (j, i, k, m), (k, m, i, j), (m, k, i, j)):
                if a not in assigned and {b, c, e} <= assigned:
                    pool[a].append((b, c, e))
        v = max(pool, key=lambda a: (len(pool[a]), -a))
        rules.append((v, pool[v]))
        assigned.add(v)
    assert sum(len(q) for _, q in rules) == len(eqs)
    assert all(len(set(q)) == 4 for q in eqs)
    assert {
        tuple(sorted((tuple(sorted((a, b))), tuple(sorted((c, e))))))
        for a, deps in rules
        for b, c, e in deps
    } == {(w[:2], w[2:]) for w in eqs}
    pos = {a: i for i, (a, _) in enumerate(rules)}
    bins = defaultdict(list)
    for t in combinations_with_replacement(range(len(d)), 3):
        i, j, k = t
        bins[plus(d[i], plus(d[j], d[k]))].append(t)
    ctrl = defaultdict(list)
    for f in bins.values():
        if len(f) == 1 or set.intersection(*(set(p) for p in f)):
            continue
        last = max(pos.get(a, -1) for w in f for a in w)
        assert last >= 0
        ctrl[last].append([(a, b, c, (1 << a) | (1 << b) | (1 << c)) for a, b, c in f])
    for q in ctrl.values():
        q.sort(key=len)
    h = [0] * len(d)
    long_pairs = [f for f in fibers(d).values() if len(f) > 2]

    def connected(rows):
        for f in rows:
            by_cost = {}
            for a, b, c, mask in f:
                by_cost.setdefault(h[a] + h[b] + h[c], []).append(mask)
            for group in by_cost.values():
                connected_set = group.pop()
                while group:
                    for j, y in enumerate(group):
                        if y & connected_set:
                            connected_set |= group.pop(j)
                            break
                    else:
                        return False
        return True

    def dfs(k):
        if k == len(rules):
            for f in long_pairs:
                values = {h[a] + h[b] for a, b in f}
                if max(values) - min(values) + 1 != len(values):
                    return
            yield tuple(h)
            return
        i, dep = rules[k]
        base, *others = dep
        a, b, c = base
        mid = h[b] + h[c] - h[a]
        lo, hi = mid - 1, mid + 1
        for a, b, c in others:
            mid = h[b] + h[c] - h[a]
            if mid - 1 > lo:
                lo = mid - 1
            if mid + 1 < hi:
                hi = mid + 1
            if lo > hi:
                return
        for w in range(lo, hi + 1):
            h[i] = w
            if connected(ctrl[k]):
                yield from dfs(k + 1)

    return set(dfs(0)), rules


def normalize(h, rules):
    out = [0] * len(h)
    for a, deps in rules:
        b, c, e = deps[0]
        out[a] = h[a] + h[b] - h[c] - h[e] + out[c] + out[e] - out[b]
    return tuple(out)


def survivor_lists():
    anchors = [0, 1, 2, 3, 4, 8, 12]
    accepted, rules = ternary_search(D, anchors)
    assert len(accepted) == 547
    eq = [p + q for p, q in (f for f in fibers(D).values() if len(f) == 2)]
    group = fano_group()
    orbit = {(0,) * 28}
    for k, h in FIRST.items():
        assert sum(h[a] + h[b] != h[c] + h[e] for a, b, c, e in eq) == k
        f = {normalize(tuple(s * h[i] for i in p), rules) for p in group for s in (-1, 1)}
        assert len(f) == (42 if k == 20 else 168)
        assert not orbit & f
        orbit.update(f)
    assert accepted == orbit
    keep = {}
    for k, h in FIRST.items():
        extra = 20 if k == 20 else 5
        seen, _ = ternary_search(lift(D, h), sorted(anchors + [extra]))
        assert len(seen) == {20: 265, 23: 149, 28: 111, 36: 9}[k]
        seen.remove((0,) * 28)
        assert seen == {tuple(-v for v in z) for z in seen}
        keep[k] = seen
    return keep


def impossibility(d, axioms, steps):
    # A label denotes the least monomial in a nontrivial pair fibre.
    fs = fibers(d)
    tags = {}
    arcs = []
    for f in fs.values():
        if len(f) > 1:
            for p in f:
                tags[p] = len(tags) + 1
                for q in f:
                    if p != q:
                        arcs.append((p, q))

    def evaluate(w):
        assert list(w) == sorted(w) and all(0 <= i < len(d) for i in w)
        return tuple(map(sum, zip(*(d[i] for i in w), strict=True)))

    proven = []
    for typ, reason in axioms:
        if typ == "p":
            assert len(reason) == 2
            u = fs[evaluate(reason)]
            assert len(u) > 1
            clause = {tags[p] for p in u}
        elif typ == "w":
            a, b = reason
            assert a != b and 2 <= len(a) == len(b) <= 4 and evaluate(a) == evaluate(b)
            clause = {-tags[p] for w in (a, b) for p in combinations(w, 2) if p in tags}
        else:
            assert typ == "f" and reason
            clause = set()
            net = [0] * len(d)
            for index, r in reason:
                assert type(r) is int and r > 0 and 0 <= index < len(arcs)
                p, q = arcs[index]
                clause.add(-tags[p])
                for x in p:
                    net[x] += r
                for x in q:
                    net[x] -= r
            assert not any(net)
        assert clause
        proven.append(frozenset(clause))
    for row, trail in steps:
        false = set(row)
        assert len(false) == len(row) and all(
            0 < abs(i) <= len(tags) and -i not in false for i in row
        )
        assert trail and all(0 <= j < len(proven) for j in trail)
        for j in trail[:-1]:
            left = proven[j] - false
            assert len(left) == 1
            x = next(iter(left))
            assert -x not in false
            false.add(-x)
        assert proven[trail[-1]] <= false
        proven.append(frozenset(row))
    assert steps and not proven[-1]


def signature(d, pair_maps):
    """Use a binary rank lower bound and a canonical list of pair relations."""
    assert len(d) == 28 and len(d[0]) == 9 and full_rank(d)
    edges = [
        (28 * a + b, 28 * c + e)
        for f in fibers(d).values()
        for (a, b), (c, e) in combinations(f, 2)
    ]
    pivots = {}
    for u, v in edges:
        code = bits(divmod(u, 28) + divmod(v, 28))
        assert code.bit_count() == 4
        while code:
            w = code.bit_length()
            if w not in pivots:
                pivots[w] = code
                break
            code ^= pivots[w]
    assert len(pivots) == 19

    def key(m):
        return tuple(
            sorted((m[u] * 1024 + m[v] if m[u] < m[v] else m[v] * 1024 + m[u]) for u, v in edges)
        )

    return min(map(key, pair_maps))


def ceiling():
    accepted = survivor_lists()
    group = fano_group()
    action = [tuple(28 * min(a, b) + max(a, b) for a in p for b in p) for p in group]
    proof = load_data("ceiling.json")
    assert len(proof) == 84
    for key, d in [("r", R)] + [("p" + str(i), lift(D, FIRST[i])) for i in (23, 28, 36)]:
        h, axioms, rup = proof[key]
        assert h is None
        impossibility(d, axioms, rup)
    # For the first pair-indicator lift the zero-height face is R.
    assert [x for x, v in zip(D, FIRST[20], strict=True) if not v] == R
    wanted = set()
    for k, choices in accepted.items():
        base = lift(D, FIRST[k])
        for h in choices:
            if next(v for v in h if v) > 0:
                wanted.add(signature(lift(base, h), action))
    assert sum(map(len, accepted.values())) == 530 and len(wanted) == 80
    for key, (h, axioms, rup) in proof.items():
        if not key.startswith("z"):
            continue
        k = int(key[1:3])
        assert tuple(h) in accepted[k]
        d = lift(lift(D, FIRST[k]), h)
        wanted.remove(signature(d, action))
        impossibility(d, axioms, rup)
    assert not wanted
    assert (sum(len(v[1]) for v in proof.values()), sum(len(v[2]) for v in proof.values())) == (
        13622,
        9699,
    )


def three_cover(d, rows):
    qs = raisable(fibers(d))
    zero = (0,) * len(d[0])
    atoms = [{zero}]

    def divides(x):
        n = sum(x[:7]) // 3
        if n < 2:
            return False
        while len(atoms) <= n - 2:
            atoms.append({plus(a, b) for a in d for b in atoms[-1]})
        return any(minus(x, p) in atoms[n - 2] for p in qs)

    survivors = {()}
    bounds = []
    for v in sorted(rows, key=lambda r: sum(dot(a, r) > 0 for a in d)):
        weights = [dot(a, v) for a in d]
        assert v[-1] < 0 and min(weights) >= 0
        hits = [i for i, w in enumerate(weights) if w > 0]
        bounds.append((weights, -v[-1]))
        ready = set()
        pending = survivors
        while pending:
            next_step = set()
            for w in pending:
                if sum(weights[i] for i in w) >= -v[-1]:
                    ready.add(w)
                else:
                    next_step.update(tuple(sorted(w + (i,))) for i in hits)
            pending = next_step

        def essential(w):
            needed = set(w)
            for row, t in reversed(bounds):
                slack = sum(row[i] for i in w) - t
                assert slack >= 0
                needed = {i for i in needed if row[i] <= slack}
                if not needed:
                    return True
            return False

        survivors = {w for w in ready if essential(w)}
    for w in survivors:
        x = tuple(map(sum, zip(*(d[i] for i in w), strict=True)))
        assert divides(x), (w, x)
    return len(qs), len(survivors), max(map(len, survivors))


def three():
    cols, cost, upper = load_data("three.json")
    d = list(map(tuple, cols))
    assert [v[:7] for v in d] == D and list(map(len, upper)) == [4, 27, 17]
    assert tuple(x[7] - 2 for x in d) == FIRST[28]
    profile = normal_system(d, cost, fibers(d), 1081)(0)
    assert profile == [1, 28, 316, 1931, 7180, 17174, 27015, 27805, 18031, 6686, 1081]
    return [three_cover([v[:n] for v in d], rows) for n, rows in enumerate(upper, 8)]


def nonlinear_witnesses():
    # Syzygies in the three-level example, tested over every field.
    cols, _, _ = load_data("three.json")
    out = []
    for n in [9, 10]:
        d = [tuple(x[:n]) for x in cols]
        q = raisable(fibers(d))
        nodes = defaultdict(set)
        for i, p in enumerate(q):
            for t in d:
                nodes[plus(t, p)].add(i)
        degree4 = defaultdict(list)
        for x, indices in nodes.items():
            for a in d:
                degree4[plus(x, a)].append(indices)
        for w in sorted(degree4):
            groups = degree4[w]
            union = set.union(*groups)
            link = {min(union)}
            while True:
                more = set.union(*(s for s in groups if s & link))
                if more == link:
                    break
                link = more
            if union != link:
                out.append((w, sorted(link), sorted(union - link)))
                break
    assert len(out) == 2
    return out


def zero_planes(d):
    # Null spaces of independent subsets, deduplicated after each intersection.
    from math import gcd

    n = len(d[0])
    spaces = {tuple(tuple(int(i == j) for i in range(n)) for j in range(n))}
    for _ in range(n - 1):
        successors = set()
        for basis in spaces:
            for a in d:
                coeff = [dot(b, a) for b in basis]
                if not any(coeff):
                    continue
                p = next(i for i, t in enumerate(coeff) if t)
                new = []
                for j, b in enumerate(basis):
                    if j == p:
                        continue
                    y = tuple(coeff[p] * u - coeff[j] * v for u, v in zip(b, basis[p], strict=True))
                    den = gcd(*y)
                    if next(w for w in y if w) < 0:
                        den = -den
                    new.append(tuple(w // den for w in y))
                successors.add(tuple(new))
        spaces = successors
    return {v for (v,) in spaces}


def pair_cuts(d):
    fs = fibers(d)
    normals = zero_planes(d)
    assert full_rank(d)
    assert len(normals) == (3339 if d == D else 1785)
    feasible = set()
    for f in normals:
        v = tuple(dot(x, f) for x in d)
        if min(v) < 0 < max(v) and all(any(v[i] * v[j] >= 0 for i, j in p) for p in fs.values()):
            assert full_rank([x for x in d if not dot(x, f)] + [next(x for x in d if dot(x, f))])
            feasible.add(v)
    assert len(feasible) == (84 if d == D else 33)
    # Detect cubic components by restricting all cubic expressions to each child.
    words = defaultdict(list)
    for i, j, k in combinations_with_replacement(range(len(d)), 3):
        words[plus(d[i], plus(d[j], d[k]))].append(bits((i, j, k)))

    def cubic(m):
        for bucket in words.values():
            f = [x for x in bucket if x & m == x]
            if len(f) < 2:
                continue
            start = f[0]
            while True:
                prev = start
                for v in f:
                    if v & start:
                        start |= v
                if prev == start:
                    break
            if any(not (t & start) for t in f):
                return False
        return True

    keep = set()
    for v in feasible:
        halves = tuple(bits(i for i, u in enumerate(v) if u * b >= 0) for b in (-1, 1))
        if all(map(cubic, halves)):
            keep.add(tuple(sorted(halves)))
    return keep


def bar_defect(mask, w):
    # All refinements from ordered generator words. Index the boundary by
    # the words after a merge. Row signs can be removed separately.
    from math import gcd

    a = [x for j, x in enumerate(R) if mask >> j & 1]
    words = []
    for t in combinations_with_replacement(range(len(a)), 5):
        if tuple(map(sum, zip(*(a[i] for i in t)))) == w:
            words.extend(set(permutations(tuple(a[i] for i in t))))
    assert len(set(words)) == len(words) == 960
    assert set.union(*(set(t) for t in words)) == set(a)

    def merge(t, j):
        return t[:j] + (plus(t[j], t[j + 1]),) + t[j + 2 :]

    rows = defaultdict(list)
    for col, t in enumerate(words):
        for j in range(4):
            rows[merge(t, j)].append(col)
    segments = set(rows)
    sizes = [len(words), len(rows)]
    for length in (4, 3, 2):
        segments = {merge(t, i) for t in segments for i in range(length - 1)}
        sizes.append(len(segments))
    assert sum((-1) ** i * s for i, s in enumerate(sizes)) == 27
    # Fraction-free row rank over Q. Rank can only drop in positive characteristic.
    pivots = {}
    for support in sorted(rows.values(), key=len):
        v = dict.fromkeys(support, 1)
        while v:
            j = min(v)
            if j not in pivots:
                pivots[j] = v
                break
            u = pivots[j]
            a0, b0 = u[j], v[j]
            z = {i: a0 * v.get(i, 0) - b0 * u.get(i, 0) for i in v.keys() | u.keys()}
            common = gcd(*z.values())
            v = {i: x // common for i, x in z.items() if x}
    assert len(pivots) == 932
    return sizes


def split_obstructions():
    candidates = pair_cuts(D)
    canonical = set()
    for i, j in combinations(range(7), 2):
        s = [x[i] + x[j] - 1 for x in D]
        canonical.add(
            tuple(sorted(bits(k for k, v in enumerate(s) if t * v >= 0) for t in (-1, 1)))
        )
    assert candidates == canonical and len(candidates) == 21
    hard = pair_cuts(R)
    assert len(hard) == 12
    sym = []
    for p in fano_group():
        image = [D[p[D.index(x)]] for x in R]
        if set(image) == set(R):
            sym.append([R.index(v) for v in image])
    assert len(sym) == 8
    blocked = set()
    dims = []
    for test, digits in [(9211534, "2230224"), (15790304, "2103333")]:
        w = tuple(map(int, digits))
        dims.append(bar_defect(test, w))
        extra = set()
        for indices in combinations_with_replacement(range(24), 5):
            if tuple(map(sum, zip(*(R[i] for i in indices)))) == w:
                extra.add(bits(indices) & ~test)
        assert 0 in extra
        extra.remove(0)
        for pair in hard:
            for m in pair:
                for perm in sym:
                    back = bits(i for i, j in enumerate(perm) if m >> j & 1)
                    if test & back == test and all(y & back != y for y in extra):
                        blocked.add(pair)
    assert hard == blocked
    return dims


def full_rank(vectors):
    pivots = {}
    for row in vectors:
        u = row
        for j in range(len(row)):
            if not u[j]:
                continue
            if j not in pivots:
                pivots[j] = u
                break
            v = pivots[j]
            u = tuple(v[j] * x - u[j] * y for x, y in zip(u, v, strict=True))
    return len(pivots) == len(vectors[0])


def affine_cube():
    d = ALL["AG32"]
    assert len(d) == 56 and dual(d) == d
    points = range(8)
    fs = fibers(d)
    faces = [[j for j, a in enumerate(d) if a[i] == s] for i in points for s in (0, 1)]
    for i in points:
        for s in (0, 1):
            # For s=1 translate the contracted point to the origin.
            assert {
                tuple(a[i ^ j] if s else 1 - a[i ^ j] for j in range(1, 8)) for a in d if a[i] == s
            } == set(D)
    for a in d:
        assert full_rank([b for b in d if b != a and plus(a, b) != (1,) * 8])
    pair = [tuple(x[j] + x[k] - 1 for x in d) for j, k in combinations(points, 2)]
    possibilities = set()
    for i in points:
        for s in (0, 1):
            for j, k in combinations([v for v in points if v != i], 2):
                for offset in (-1, 0, 1):
                    f = tuple(x[j] + x[k] - 1 + offset * int(x[i] != s) for x in d)
                    possibilities.add(f)
    keep = set()
    for f in possibilities:
        if any(all(f[a] * f[b] < 0 for a, b in reps) for reps in fs.values()):
            continue

        def permitted(idx, f=f):
            w = [f[j] for j in idx]
            if min(w) >= 0 or max(w) <= 0:
                return True
            scale = max(w)
            return any(all(h * p[j] == f[j] for j in idx) for p in pair for h in (scale, -scale))

        if all(permitted(idx) for idx in faces):
            keep.add(f)
    assert keep == set(pair) and len(keep) == 28
    # The affine group is 2-transitive. Complementation exchanges the children.
    _, a, _, _ = cut(d, [0, 1], 1)
    assert len(a) == 44 and {x for x in a if not x[0]} == {x for x in d if not x[0]}
    for i in range(2, 8):
        face = {tuple(x[i ^ j] for j in range(1, 8)) for x in a if x[i]}
        assert any({D[p[D.index(v)]] for v in face} == set(R) for p in fano_group())
    for x, y in combinations(a, 2):
        outside = [tuple(i for i in range(2, 8) if z[i]) for z in (x, y)]
        if set(outside[0]) & set(outside[1]):
            continue
        assert tuple(map(len, outside)) == (3, 3)
        zeros = [z for z in a if tuple(i for i in range(2, 8) if z[i]) not in outside]
        assert full_rank(zeros)


def sparse_count(n, r, m, t):
    all_points = sum(
        (-1) ** j * comb(n, j) * comb(r * t - j * (t + 1) + n - 1, n - 1)
        for j in range(r + 1)
        if r * t >= j * (t + 1)
    )
    cap = sum(comb(a + r - 1, r - 1) * comb(a + n - r - 1, n - r - 1) for a in range(t))
    return all_points - m * cap


def frontier():
    costs = load_data("frontier.json")
    assert set(costs) == {"P8", "V8", "L8", "Q8", "R8", "nonFano", "Pappus", "nonPappus"}
    counts = {}
    for name, d in ALL.items():
        n = len(d[0])
        r = sum(d[0])
        absent = [
            set(p)
            for p in combinations(range(n), r)
            if tuple(int(i in p) for i in range(n)) not in d
        ]
        assert all(len(x & y) <= r - 2 for x, y in combinations(absent, 2))
        qgb = None
        if name in costs:
            pol = normal_system(d, costs[name], fibers(d), None)(0)
            assert len(pol) == n + 1
            assert all(
                eval_degree(pol, j) == sparse_count(n, r, len(absent), j) for j in range(n + 1)
            )
            if name == "Pappus":
                assert pol == [1, 75, 1308, 9055, 32166, 65808, 81009, 59418, 23976, 4104]
            if name == "nonPappus":
                assert pol == [1, 76, 1326, 9163, 32492, 66378, 81615, 59806, 24114, 4125]
            qgb = pol[-1]
        mixed = []
        for i, j in combinations(range(n), 2):
            score = [x[i] + x[j] - 1 for x in d]
            layer = [a + (1 - int(v == 1),) for a, v in zip(d, score, strict=True)]
            q = raisable(fibers(layer))
            a, b, c, t = cut(d, [i, j], 1)
            assert all(-1 <= v <= 1 for v in score)
            expected = {
                plus(x, y)
                for x, v in zip(layer, score, strict=True)
                if v < 0
                for y, w in zip(layer, score, strict=True)
                if w > 0
            }
            assert expected == set(q)
            assert t == (len(a) - c) * (len(b) - c)
            mixed.append((t, len(q)))
        counts[name] = (
            len(d),
            len(list(has_fano(d))),
            qgb,
            min(t for t, _ in mixed),
            max(t for t, _ in mixed),
            min(v for _, v in mixed),
            max(v for _, v in mixed),
        )
    return counts


def shuffle_signs():
    # Free commutative monomials in disjoint letters encoded as subsets.
    # On the second word we use the identity retract to exercise both actions.
    def shuffle(a, b):
        n = len(a) + len(b)
        for pos in combinations(range(n), len(a)):
            sign = (-1) ** (sum(pos) - len(a) * (len(a) - 1) // 2)
            left, right = iter(a), iter(b)
            yield tuple(next(left) if j in pos else next(right) for j in range(n)), sign

    def boundary(w, right):
        for i in range(len(w)):
            if not right and i == 0:
                yield w[0], w[1:], 1
            elif right and i == len(w) - 1:
                yield w[-1], w[:-1], (-1) ** len(w)
            else:
                j = i if right else i - 1
                yield 0, w[:j] + (w[j] | w[j + 1],) + w[j + 2 :], (-1) ** (j + 1)

    def project(a, b):
        r = (-1) ** (len(a) * (len(a) + 1) // 2)
        for w, s in shuffle(a[::-1], b):
            yield w, r * s

    for n in range(1, 9):
        for i in range(n + 1):
            u = tuple(1 << j for j in range(n))
            a, b = u[:i], u[i:]
            eq = Counter()
            for w, s in project(a, b):
                for c, y, r in boundary(w, False):
                    eq[c, y] += s * r
            for c, x, r in boundary(a, True):
                for w, s in project(x, b):
                    eq[c, w] -= s * r
            for c, y, r in boundary(b, False):
                for w, s in project(a, y):
                    eq[c, w] -= (-1) ** i * s * r
            assert not any(eq.values())


EXPECTED = {
    "F7": (28, 1, None, 32, 32, 25, 25),
    "nonFano": (29, 0, 242, 32, 40, 25, 29),
    "V8": (65, 0, 2316, 156, 210, 95, 115),
    "AG32": (56, 16, None, 144, 144, 91, 91),
    "P8": (60, 0, 2216, 144, 169, 89, 100),
    "L8": (62, 0, 2256, 169, 225, 99, 121),
    "R8": (58, 0, 2176, 144, 169, 91, 99),
    "Q8": (59, 0, 2196, 144, 182, 91, 104),
    "F8": (58, 4, None, 144, 169, 91, 100),
    "T8": (59, 0, None, 144, 169, 91, 100),
    "Pappus": (75, 0, 4104, 186, 224, 115, 131),
    "nonPappus": (76, 0, 4125, 186, 231, 115, 134),
    "AG23": (72, 0, None, 180, 180, 113, 113),
}


def fano_monomial_obstruction():
    div = layers(D, 3)

    @cache
    def removal(m, i):
        c = bits(j for j, a in enumerate(D) if m & div[2][plus(a, D[i])])
        if any((not mask & c) and m & div[3][plus(w, D[i])] for w, mask in div[2].items()):
            return None
        return c

    @cache
    def path(m):
        if not m:
            return True
        for i in range(28):
            if m >> i & 1:
                tail = m ^ (1 << i)
                if removal(tail, i) is not None and path(tail):
                    return True
        return False

    tally = Counter()
    for i, j in permutations(range(28), 2):
        q = removal(1 << j, i)
        if q is None:
            tally[0] += 1
        else:
            assert not path(q)
            tally[q.bit_count()] += 1
    assert tally == {0: 504, 6: 252}


def negative_orders():
    data = load_data("controls.json")
    for tag, key, defect in [("T8", "T8", 2), ("AG", "AG23", 15)]:
        d = ALL[key]
        h = data[tag]
        table = fibers(d)
        pol = normal_system(d, h, table, 0)(0)
        n = len(d[0])
        r = sum(d[0])
        assert eval_degree(pol, 3) - sparse_count(n, r, comb(n, r) - len(d), 3) == defect
        if tag != "T8":
            continue
        good = {min(f, key=lambda p: h[p[0]] + h[p[1]]) for f in table.values()}
        grouped = defaultdict(list)
        for t in combinations_with_replacement(range(len(d)), 3):
            if all(p in good for p in combinations(t, 2)):
                grouped[tuple(map(sum, zip(*(d[i] for i in t))))].append(t)
        assert sorted(f for f in grouped.values() if len(f) > 1) == [
            [(8, 18, 27), (11, 16, 26)],
            [(11, 35, 54), (18, 36, 45)],
        ]
        assert all(
            d[i][7] == 1 and d[i][3] == 0
            for f in grouped.values()
            if len(f) > 1
            for t in f
            for i in t
        )
        assert all((0, i) not in good for i in (8, 18, 27))
        assert d[0][3] == 1
        assert [dot(d[i], d[j]) for i, j in combinations((8, 18, 27), 2)] == [2, 3, 2]
        assert h[8] + h[18] + h[27] > h[11] + h[16] + h[26]


def members(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask -= b


WITNESSES = (
    (4, 15757424, "1103223"),
    (4, 9211530, "1230123"),
    (5, 9211534, "2230224"),
    (4, 5402725, "2113221"),
    (5, 15790304, "2103333"),
)


def integral_rank(rows):
    # A unit pivot with only row additions and sign changes works in every field.
    pivots = {}
    for indices in sorted(rows, key=len):
        v = dict.fromkeys(indices, 1)
        while v:
            j = max(v)
            z = v[j]
            if j not in pivots:
                assert abs(z) == 1
                pivots[j] = {k: z * a for k, a in v.items()}
                break
            for k, a in pivots[j].items():
                b = v.get(k, 0) - z * a
                if b:
                    v[k] = b
                else:
                    v.pop(k, None)
    return len(pivots)


def prefix_cover():
    """A second exhaustive left-colon check, using all terminal prefixes."""

    def slack(v):
        return (
            v
            + tuple(1 - x for x in v)
            + tuple(2 - sum(v[i] for i in h) for h in LINES)
            + (v[0] + v[1] - 1,)
        )

    rows = list(map(slack, L))
    assert all(min(row) >= 0 for row in rows)
    div = layers(L, 5)
    assert list(map(len, div[:5])) == [1, 20, 157, 739, 2542]

    @cache
    def prefixes(r):
        if not any(r):
            return {(0,) * 7}
        j = r.index(max(r))
        out = set()
        for x, row in zip(L, rows, strict=True):
            if row[j]:
                tail = tuple(max(t, 0) for t in minus(r, row))
                assert sum(tail) < sum(r)
                out.update(plus(x, y) for y in prefixes(tail))
        assert out
        return out

    seen = set()
    totals = Counter()
    for mask, i in DATA["STEPS"]:
        rest = mask ^ (1 << i)
        c = bits(j for j, b in enumerate(L) if div[2][plus(b, L[i])] & rest)
        for j in members(rest):
            seen.add((i, j))
            need = tuple(max(0, z) for z in minus(rows[j], rows[i]))
            for v in prefixes(need):
                t = sum(v) // 3
                assert 1 <= t <= 5 and div[t][v] & c
                assert minus(plus(v, L[i]), L[j]) in div[t]
                totals[t] += 1
    assert (len(seen), sum(totals.values()), max(totals)) == (191, 392056, 5)


def reject_single_deletions():
    """Tests that any variable Koszul filtration of the right ring must pass."""
    div = layers(R, 4)

    def colon(rest, i):
        c = bits(j for j, b in enumerate(R) if div[2][plus(b, R[i])] & rest)
        for t in (2, 3):
            if any(not m & c and rest & div[t + 1][plus(w, R[i])] for w, m in div[t].items()):
                return None
        return c

    @cache
    def linear_presentation(c):
        for w, m in div[3].items():
            active = m & c
            if active.bit_count() < 2:
                continue
            edges = [div[2].get(minus(w, b), 0) & c for b in R]
            reach = active & -active
            while True:
                before = reach
                for e in edges:
                    if e & reach:
                        reach |= e
                if reach == before:
                    break
            if reach != active:
                return False
        return True

    pairs = set()
    for i, j in permutations(range(len(R)), 2):
        c = colon(1 << j, i)
        if c is not None and linear_presentation(c):
            pairs.add(bits((i, j)))
    assert len(pairs) == 4
    assert all(colon(m, i) is None for m in pairs for i in range(len(R)) if not m >> i & 1)


def right_group():
    """Ground-set symmetries acting on the ordered right configuration."""
    keep = set()
    for p in fano_group():
        img = [D[p[D.index(a)]] for a in R]
        if set(img) == set(R):
            keep.add(tuple(R.index(v) for v in img))
    assert len(keep) == 8
    return sorted(keep)


def image(mask, pi):
    return bits(pi[i] for i in members(mask))


@cache
def right_layers():
    return layers(R, 5)


def bar_and_extensions(mask, w, n):
    """All ordered words on the support and all outside supports in the fibre."""
    chosen = [R[i] for i in members(mask)]
    sub = layers(chosen, n)
    full = right_layers()
    assert sub[n][w] == (1 << len(chosen)) - 1

    @cache
    def euler(x, t):
        if not t:
            assert x == (0,) * 7
            return 1
        return sum(
            (-1) ** (i + 1) * euler(z, t - i)
            for i in range(1, t + 1)
            for y in sub[i]
            if (z := minus(x, y)) in sub[t - i]
        )

    def words(x, t):
        if t == 0:
            yield ()
        else:
            for i in members(sub[t][x]):
                a = chosen[i]
                for tail in words(minus(x, a), t - 1):
                    yield (a,) + tail

    rows = defaultdict(list)
    cols = 0
    for v in words(w, n):
        for j in range(n - 1):
            merged = v[:j] + (plus(v[j], v[j + 1]),) + v[j + 2 :]
            rows[merged].append(cols)
        cols += 1
    rank = integral_rank(rows.values())
    assert (cols, rank, euler(w, n)) == {4: (120, 110, 9), 5: (960, 932, 27)}[n]
    assert cols - rank > euler(w, n)

    def collect(x, t, low):
        if not t:
            assert x == (0,) * 7
            yield 0
        else:
            for i in members(full[t][x]):
                if i >= low:
                    for rest in collect(minus(x, R[i]), t - 1, i):
                        yield rest | (1 << i)

    sets = {e & ~mask for e in collect(w, n, 0)}
    sets.remove(0)
    return tuple(sorted(q for q in sets if not any(p != q and p & q == p for p in sets)))


class Formula:
    """Variable 1 is pinned true. Gates are exact conjunctions."""

    def __init__(self):
        self.clauses = [[1]]
        self.nvars = 1
        self.gates = {}
        self.edges = {}

    def new(self):
        self.nvars += 1
        return self.nvars

    def add(self, *literals):
        row = set(literals)
        if 1 in row or any(-a in row for a in row):
            return
        row.discard(-1)
        assert row
        self.clauses.append(sorted(row))

    def conjunction(self, literals):
        terms = tuple(sorted(set(literals) - {1}))
        if not terms:
            return 1
        if len(terms) == 1:
            return terms[0]
        if terms not in self.gates:
            x = self.gates[terms] = self.new()
            for y in terms:
                self.add(-x, y)
            self.add(x, *(-y for y in terms))
        return self.gates[terms]

    def edge(self, i, j):
        return self.edges.get((min(i, j), max(i, j)), 1)

    def clique(self, vertices):
        return self.conjunction(self.edge(i, j) for i, j in combinations(vertices, 2))

    def pairs(self, d):
        fibers = defaultdict(list)
        for i, j in combinations(range(len(d)), 2):
            fibers[plus(d[i], d[j])].append((i, j))
        for f in fibers.values():
            if len(f) == 1:
                continue
            for p in f:
                self.edges[p] = self.new()
            self.add(*(self.edges[p] for p in f))
        assert len(self.edges) == 160
        self.add(*(-x for x in self.edges.values()))
        # Two co-cell pairs of equal sum have identical common neighborhoods.
        for f in fibers.values():
            for a, b in combinations(f, 2):
                for i in range(len(d)):
                    for p, q in ((a, b), (b, a)):
                        v = [-self.edges[p], -self.edges[q]] + [-self.edge(i, j) for j in p]
                        for j in q:
                            self.add(*v, self.edge(i, j))
        return fibers

    def triples(self, d):
        fibers = defaultdict(list)
        for t in combinations_with_replacement(range(len(d)), 3):
            fibers[plus(d[t[0]], plus(d[t[1]], d[t[2]]))].append(t)
        for f in fibers.values():
            if len(f) == 1:
                continue
            good = [self.clique(t) for t in f]
            self.add(*good)
            for u, v in combinations(range(len(f)), 2):
                if set(f[u]).isdisjoint(f[v]):
                    for i in (u, v):
                        self.add(
                            -good[u],
                            -good[v],
                            *(
                                good[j]
                                for j, t in enumerate(f)
                                if j != i and not set(f[i]).isdisjoint(t)
                            ),
                        )

    def rescue(self, mask, options):
        # Conditional on mask being a clique, test every edge incident to extras.
        self.add(
            -self.clique(members(mask)),
            *(
                self.conjunction(self.edge(i, j) for i in members(mask | q) for j in members(q))
                for q in options
            ),
        )

    def circuits(self, pairs, t):
        # Formal signed vectors in the FREE lattice on t chart vertices.
        arcs = {}
        for f in pairs.values():
            for p, q in permutations(f, 2):
                v = tuple(int(i in q) - int(i in p) for i in range(t))
                assert v not in arcs
                arcs[v] = (self.edges[p], self.edges[q])
        count = 0
        for a, b in combinations(sorted(arcs), 2):
            c = tuple(-i - j for i, j in zip(a, b, strict=True))
            if c > b and c in arcs:
                count += 1
                for v in (a, b, c):
                    self.add(-arcs[a][0], -arcs[b][0], -arcs[c][0], arcs[v][1])
        assert count == 496


def build_formula():
    d = R
    cnf = Formula()
    pairs = cnf.pairs(d)
    cnf.triples(d)
    group = right_group()
    for (n, mask, digits), length in zip(WITNESSES, (2, 3, 2, 9, 1), strict=True):
        w = tuple(map(int, digits))
        extras = bar_and_extensions(mask, w, n)
        assert len(extras) == length
        orbit = {(image(mask, p), tuple(sorted(image(q, p) for q in extras))) for p in group}
        for a, b in sorted(orbit):
            cnf.rescue(a, b)
    cnf.circuits(pairs, len(d))
    assert (cnf.nvars, len(cnf.clauses)) == (1613, 16714)
    return cnf


def rup(cnf):
    """Check every clause from scratch under its negation.

    Watches select candidate rows. The actual unit or conflict condition
    is checked against the whole candidate before making an inference.
    """
    watchers = defaultdict(list)
    units = []

    def register(row):
        if len(row) == 1:
            units.append(row[0])
        else:
            watchers[row[0]].append(row)
            watchers[row[1]].append(row)

    def contradiction(claim):
        false = set(claim)
        queue = list(claim)
        for u in units:
            if u in false:
                return True
            if -u not in false:
                false.add(-u)
                queue.append(-u)
        for bad in queue:
            waiting = watchers[bad]
            i = 0
            while i < len(waiting):
                row = waiting[i]
                if row[0] != bad:
                    row[1], row[0] = row[0], row[1]
                assert row[0] == bad
                if -row[1] in false:
                    i += 1
                    continue
                for k in range(2, len(row)):
                    if row[k] not in false:
                        row[0], row[k] = row[k], bad
                        watchers[row[0]].append(row)
                        waiting[i] = waiting[-1]
                        waiting.pop()
                        break
                else:
                    assert all(x in false for j, x in enumerate(row) if j != 1)
                    u = row[1]
                    if u in false:
                        return True
                    assert -u not in false
                    false.add(-u)
                    queue.append(-u)
                    i += 1
        return False

    for row in cnf.clauses:
        register(row[:])
    proof = Path(__file__).with_name("chart24.rup").read_text("ascii").splitlines()
    assert len(proof) == 2444
    for pos, line in enumerate(proof, 1):
        clause = list(map(int, line.split()))
        assert clause and clause.pop() == 0
        assert len(set(map(abs, clause))) == len(clause)
        assert all(1 <= abs(v) <= cnf.nvars for v in clause)
        assert contradiction(clause), ("invalid implication at line", pos)
        assert bool(clause) == (pos < len(proof))
        if clause:
            register(clause)


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("--mutate", action="store_true", help="delete one required quadratic step")
    args = parser.parse_args()
    check_forms(args.mutate)
    assert left_proof() == [(1, 4238), (2, 3696), (3, 702)]
    upper, lower = projection_proof(fano_counts())
    assert upper == [
        {0: 216, 1: 12},
        {0: 1094, 1: 184, 2: 2},
        {0: 3873, 1: 1188, 2: 88},
        {0: 10851, 1: 4768, 2: 855, 3: 22},
    ]
    assert lower == [
        {0: 196, 1: 16},
        {0: 878, 1: 192, 2: 6},
        {0: 2771, 1: 995, 2: 128, 3: 1},
        {0: 7019, 1: 3336, 2: 855, 3: 60},
    ]
    assert set(bad_controls()) == {(7, (2, 0, 1, 1, 0, 1, 1, 2)), (7, (1, 0, 1, 1, 0, 2, 1, 1))}
    shuffle_signs()
    fano = layers(D, 4)
    betti = [1]
    for n in range(1, 5):
        betti.append(sum((-1) ** (i + 1) * len(fano[i]) * betti[n - i] for i in range(1, n + 1)))
    assert betti == [1, 28, 518, 8463, 133343]
    fano_monomial_obstruction()
    ceiling()
    assert three() == [(35, 112, 4), (26, 354, 7), (17, 326, 6)]
    assert nonlinear_witnesses() == [
        ((1, 2, 2, 2, 2, 3, 0, 7, 6), [7], [19, 23]),
        ((2, 1, 1, 1, 3, 3, 1, 6, 6, 4), [0, 6], [11]),
    ]
    assert split_obstructions() == [[960, 1608, 774, 100, 1]] * 2
    affine_cube()
    assert frontier() == EXPECTED
    assert sum(comb(len(d[0]), 2) for d in ALL.values()) == 374
    pair_lift = lift(D, FIRST[20])
    assert fibers(pair_lift)[plus(pair_lift[1], pair_lift[20])] == [(1, 20)]
    assert D[1] == (1, 1, 0, 0, 1, 0, 0) and D[20] == (0, 0, 1, 1, 1, 0, 0)
    negative_orders()
    prefix_cover()
    reject_single_deletions()
    rup(build_formula())
    print("PASS split | 28 bases, 20 and 24 columns, 16 shared, 32 mixed pairs")
    print("PASS left | 191 ordered pairs, 392056 covering tests through weight 5")
    print("PASS right | 4 possible variable pairs, no third variable")
    print("PASS subdivision | 5 bar defects, 1613 atoms, 16714 clauses, 2444 RUP lines")
    print("PASS Fano | 192 masks, 8636 minimal colon tests, 69 hitting sets")
    print("PASS T and B | 224 and 172 planes, 14 orders, 24 marked endpoints")
    print("PASS both polynomial identities and every projected multidegree through 5")
    print("PASS direct lifts | 547 first heights, 80 two-height systems, 9699 RUP deductions")
    print("PASS triple lift | 1081 planes, quadratic kernels, two nonlinear presentations")
    print("PASS AG(3,2) split obstruction | 28 first cuts, two degree-five bar defects")
    print("PASS frontier | 8 quadratic orders including Pappus and non-Pappus")
    print("PASS 374 joint-membership lifts and two failed quadratic orders")


if __name__ == "__main__":
    main()
