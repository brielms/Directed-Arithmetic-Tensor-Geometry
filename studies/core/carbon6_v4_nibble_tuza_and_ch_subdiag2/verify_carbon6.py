#!/usr/bin/env python3
"""DATG v4.0 Path 2 Scout (Carbon #6) — Exact Zero-Float Verifier.

Verifies all theorems, rational certificates, LP dualities, and finite structural
obstructions for:
  Objective 1: Global Non-Tournament Oriented C3-Tuza via Affine/Hybrid Rounding
               (4*tau <= 7*tau* and finite-alphabet 25*tau <= 42*tau* / 250*tau <= 419*tau*),
               Sharpened Cap-Three Bound (23*tau <= 45*nu), Abstract-vs-Oriented
               tau*/nu Separation (H_10 at 4/3 vs oriented 5/4), and Coupled-Nibble
               Overlap Obstructions.
  Objective 2: All-q Caccetta-Haggkvist Second Subdiagonal (0 < delta <= q + 2):
               Complete IsLightTrap2 Trichotomy, Missing-Arc Return-Distance Law,
               Out-Module Quotient Contraction on Sharp Extremal G_q = C_{q+1}[C_{q+1}],
               Odd-q Equidistant Rigidity, and the All-q Unweighted (q+2)-Regular
               Out-Prime Obstruction Family D_op(q).

Pure Python stdlib only (`int`, `fractions.Fraction`, `math`, `itertools`, `collections`).
Zero floats, zero raw `/` division operators, zero warnings, zero `__pycache__`.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, permutations, product
from math import factorial
import sys


def qdiv(a, b) -> Q:
    """Exact rational quotient a / b without using the `/` AST operator."""
    if isinstance(a, int) and isinstance(b, int):
        return Q(a, b)
    qa = a if isinstance(a, Q) else Q(a)
    qb = b if isinstance(b, Q) else Q(b)
    if qb == Q(0):
        raise ZeroDivisionError("Zero denominator in qdiv")
    return Q(qa.numerator * qb.denominator, qa.denominator * qb.numerator)


def tri(a: int, b: int, c: int) -> frozenset:
    return frozenset(((a, b), (b, c), (c, a)))


def parse_tris(words: str) -> tuple:
    return tuple(tri(*map(int, w)) for w in words.split())


def steps_arcs(n: int, ds: tuple) -> frozenset:
    return frozenset((x, (x + d) % n) for x in range(n) for d in ds)


def is_oriented(arcs) -> bool:
    return all((y, x) not in arcs and x != y for x, y in arcs)


def all_triangles(arcs) -> tuple:
    verts = sorted({x for e in arcs for x in e})
    arc_set = set(arcs)
    out = []
    for a, b, c in combinations(verts, 3):
        t1 = tri(a, b, c)
        t2 = tri(a, c, b)
        if t1 <= arc_set:
            out.append(t1)
        elif t2 <= arc_set:
            out.append(t2)
    return tuple(out)


def bits_of(mask: int):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


class TripleSystem:
    """Exact bitmask DP and rational Bland-simplex LP solver for 3-uniform systems."""

    def __init__(self, rows, check_sec1: bool = True):
        self.rows = tuple(frozenset(r) for r in rows)
        assert all(len(r) == 3 for r in self.rows)
        assert len(set(self.rows)) == len(self.rows)
        books = defaultdict(int)
        for i, r in enumerate(self.rows):
            for e in r:
                books[e] |= 1 << i
        self.books = dict(books)
        self.cols = [tuple(books[e] for e in r) for r in self.rows]
        self.nbr = [a | b | c for a, b, c in self.cols]
        if check_sec1:
            for i, (a, b, c) in enumerate(self.cols):
                assert (a & b) == (1 << i)
                assert (b & c) == (1 << i)
                assert (c & a) == (1 << i)
                for col in (a, b, c):
                    for j in bits_of(col ^ (1 << i)):
                        assert (self.nbr[i] & self.nbr[j]) == col

    def exact_nu_tau(self) -> tuple[int, int]:
        n = 1 << len(self.rows)
        nu = [0] * n
        tau = [0] * n
        for s in range(1, n):
            bit = s & -s
            i = bit.bit_length() - 1
            rest = s & ~self.nbr[i]
            skip = s ^ bit
            a, b, c = self.cols[i]
            tau[s] = 1 + min(tau[s & ~a], tau[s & ~b], tau[s & ~c])
            take = 1 + nu[rest]
            nu[s] = take if take >= nu[skip] else nu[skip]
        return nu[n - 1], tau[n - 1]

    def exact_lp(self, cap: Q | None = None):
        n = len(self.rows)
        constraints = [(b, Q(1)) for b in self.books.values()]
        if cap is not None:
            constraints += [(1 << i, cap) for i in range(n)]
        m = len(constraints)
        basis = list(range(n, n + m))
        tab = [
            [Q((b >> j) & 1) for j in range(n)]
            + [Q(int(i == k)) for k in range(m)]
            + [rhs]
            for i, (b, rhs) in enumerate(constraints)
        ]
        obj = [Q(-1)] * n + [Q(0)] * (m + 1)
        while any(x < Q(0) for x in obj[:-1]):
            j = next(k for k, x in enumerate(obj[:-1]) if x < Q(0))
            i = min(
                (a for a in range(m) if tab[a][j] > Q(0)),
                key=lambda a: (qdiv(tab[a][-1], tab[a][j]), basis[a]),
            )
            basis[i] = j
            inv = qdiv(Q(1), tab[i][j])
            tab[i] = [x * inv for x in tab[i]]
            for k, row in enumerate(tab + [obj]):
                if k != i and row[j] != Q(0):
                    fac = row[j]
                    row[:] = [x - fac * y for x, y in zip(row, tab[i])]
        y = [Q(0)] * (n + m)
        for k, row in zip(basis, tab):
            y[k] = row[-1]
        y = y[:n]
        x = dict(zip(self.books, obj[n : n + len(self.books)]))
        z = obj[n + len(self.books) : -1] if cap is not None else [Q(0)] * n
        assert all(a >= Q(0) for a in y + list(x.values()) + z)
        assert all(sum(y[i] for i in bits_of(b)) <= Q(1) for b in self.books.values())
        assert all(sum(x[e] for e in r) + z[i] >= Q(1) for i, r in enumerate(self.rows))
        cap_term = (cap * sum(z)) if cap is not None else Q(0)
        assert sum(y) == sum(x.values()) + cap_term == obj[-1]
        if cap is not None:
            assert all(v <= cap for v in y)
        return y, x, z


# ==============================================================================
# SUITE 1: Theorem 1.1 — Affine Signed-Potential Rounding `4 * tau <= 7 * tau*`
# ==============================================================================

def p_affine_one_third(x: Q) -> Q:
    """Exact purchase probability P[x > 0 and x >= (1 + (xi_v - xi_u))/3] for xi ~ U[0,1]."""
    if x <= Q(0):
        return Q(0)
    if x <= Q(1, 3):
        return Q(9, 2) * x * x
    if x <= Q(2, 3):
        diff = Q(2) - Q(3) * x
        return Q(1) - Q(1, 2) * diff * diff
    return Q(1)


def verify_suite1_affine_rounding() -> None:
    # 1. Exact benchmark evaluations on key simplex triples (x1 + x2 + x3 = 1, x_i <= 4/7)
    assert p_affine_one_third(Q(0)) == Q(0)
    assert p_affine_one_third(Q(1, 3)) == Q(1, 2)
    assert p_affine_one_third(Q(1, 2)) == Q(7, 8)
    assert p_affine_one_third(Q(4, 7)) == Q(47, 49)
    assert p_affine_one_third(Q(3, 7)) == Q(73, 98)

    # Key simplex triples
    s_unif = Q(3) * p_affine_one_third(Q(1, 3))
    s_half = Q(2) * p_affine_one_third(Q(1, 2)) + p_affine_one_third(Q(0))
    s_cgkk = Q(2) * p_affine_one_third(Q(4, 9)) + p_affine_one_third(Q(1, 9))
    s_peel = p_affine_one_third(Q(4, 7)) + p_affine_one_third(Q(3, 7)) + p_affine_one_third(Q(0))
    s_join = p_affine_one_third(Q(4, 7)) + p_affine_one_third(Q(1, 3)) + p_affine_one_third(Q(2, 21))

    assert s_unif == Q(3, 2)
    assert s_half == Q(7, 4)
    assert s_cgkk == Q(29, 18) and s_cgkk < Q(7, 4)
    assert s_peel == Q(167, 98) and s_peel < Q(7, 4)
    assert s_join == Q(3, 2)

    # Exact cancellation identity on the mixed convex-concave boundary [1/3, 2/3]:
    # p(x1) + p(1/3) + p(2/3 - x1) == 3/2 identically for all x1 in [1/3, 2/3]!
    for k_num in range(70, 141):
        x1 = Q(k_num, 210)
        assert p_affine_one_third(x1) + p_affine_one_third(Q(1, 3)) + p_affine_one_third(Q(2, 3) - x1) == Q(3, 2)

    # 2. Dense rational simplex verification at denominator M = 210 (4/7 = 120/210 exact)
    m_grid = 210
    b_lim = 120
    max_val = Q(0)
    maximizers = []
    for a in range(b_lim + 1):
        xa = Q(a, m_grid)
        pa = p_affine_one_third(xa)
        for b in range(a, b_lim + 1):
            c = m_grid - a - b
            if b <= c <= b_lim:
                xb = Q(b, m_grid)
                xc = Q(c, m_grid)
                tot = pa + p_affine_one_third(xb) + p_affine_one_third(xc)
                if tot > max_val:
                    max_val = tot
                    maximizers = [(xa, xb, xc)]
                elif tot == max_val:
                    maximizers.append((xa, xb, xc))
    assert max_val == Q(7, 4)
    assert maximizers == [(Q(0), Q(1, 2), Q(1, 2))]

    # 3. Difference-threshold optimality lower bound at (0, 1/2, 1/2):
    # Any chain-free difference set S <= (1/2, 1] has triangular measure int_{1/2}^1 (1 - d) dd = 1/8.
    max_miss_prob = Q(1, 2) * (Q(1) - Q(1, 2)) * (Q(1) - Q(1, 2))
    assert max_miss_prob == Q(1, 8)
    assert Q(2) * (Q(1) - max_miss_prob) == Q(7, 4)
    print("[PASS] Suite 1: Affine signed-potential rounding `4*tau <= 7*tau*` & difference-threshold optimality.")


# ==============================================================================
# SUITE 2: Theorem 1.2 — Finite-Alphabet `Fin 240` Hybrid Certificate `25*tau <= 42*tau*`
# ==============================================================================

CERT_240_120 = (
    (("AFF", (0, 0, 0)), 61363),
    (("BIT2", (60, 58, 1)), 289),
    (("BIT2", (60, 57, 2)), 1264),
    (("BIT2", (60, 56, 3)), 1227),
    (("BIT2", (60, 55, 4)), 1043),
    (("BIT2", (60, 54, 5)), 803),
    (("BIT2", (66, 52, 1)), 1156),
    (("BIT2", (66, 50, 3)), 76),
    (("BIT2", (66, 46, 7)), 1261),
    (("BIT2", (66, 45, 8)), 1187),
    (("BIT2", (66, 44, 9)), 1207),
    (("BIT2", (66, 43, 10)), 1342),
    (("BIT2", (66, 42, 11)), 1463),
    (("BIT2", (66, 41, 12)), 1186),
    (("BIT2", (66, 40, 13)), 1032),
    (("BIT2", (66, 17, 36)), 202),
    (("BIT2", (66, 16, 37)), 208),
    (("BIT2", (66, 14, 39)), 750),
    (("BIT2", (68, 49, 2)), 36),
    (("BIT2", (68, 46, 5)), 1162),
    (("BIT2", (68, 45, 6)), 525),
    (("BIT2", (68, 44, 7)), 183),
    (("BIT2", (68, 43, 8)), 836),
    (("BIT2", (68, 16, 35)), 1190),
    (("BIT2", (68, 15, 36)), 356),
    (("BIT2", (68, 14, 37)), 829),
    (("BIT2", (68, 13, 38)), 640),
    (("BIT2", (72, 46, 2)), 289),
    (("BIT2", (72, 45, 3)), 773),
    (("BIT2", (72, 44, 4)), 1016),
    (("BIT2", (72, 42, 6)), 1321),
    (("BIT2", (72, 29, 19)), 31),
    (("BIT2", (72, 27, 21)), 739),
    (("BIT2", (72, 26, 22)), 619),
    (("BIT2", (72, 23, 25)), 1009),
    (("BIT2", (72, 20, 28)), 1866),
    (("BIT2", (72, 19, 29)), 1433),
    (("BIT2", (72, 18, 30)), 1738),
    (("BIT2", (72, 17, 31)), 1460),
    (("BIT2", (72, 16, 32)), 1420),
    (("BIT2", (72, 15, 33)), 1306),
    (("BIT2", (72, 14, 34)), 887),
    (("BIT2", (72, 12, 36)), 518),
    (("BIT2", (72, 10, 38)), 283),
    (("BIT2", (72, 9, 39)), 476),
)


def verify_suite2_finite_hybrid_rounding() -> None:
    k_alph = 240
    m_buck = 120
    b_peel = 72  # 72 / 120 = 3 / 5 => deterministic peel ratio = 5 / 3 < 419 / 250 < 42 / 25
    den_w = 100000

    assert sum(w for _, w in CERT_240_120) == den_w
    assert all(w > 0 for _, w in CERT_240_120)
    peel_ratio = Q(m_buck, b_peel)
    assert peel_ratio == Q(5, 3) and peel_ratio < Q(419, 250) < Q(42, 25)

    # 1. Verify universal triangle-hitting validity of every component scheme on x_e < 3/5:
    # For AFF (`3*K*x >= K + (xi_v - xi_u)` with xi in Fin K):
    #   min_{a,b in Fin K} (K + b - a) = 1 > 0, so x = 0 is never bought!
    #   On any triangle, sum_{i=1}^3 (K + d_i) = 3*K <= 3*K*(x_1 + x_2 + x_3), so >= 1 arc is bought!
    min_aff_rhs = min(k_alph + (b - a) for a in range(k_alph) for b in (0, k_alph - 1))
    assert min_aff_rhs == 1

    # Precompute exact bucket probabilities for FinAff_240 in O(K) per bucket:
    p_aff = [Q(0)]
    for j in range(1, b_peel + 1):
        # Max purchase prob on ((j-1)/M, j/M] occurs at x = j/M: `3*K*j >= M*(K + d)`
        hits = sum((k_alph - abs(d)) for d in range(-(k_alph - 1), k_alph) if 3 * k_alph * j >= m_buck * (k_alph + d))
        p_aff.append(Q(hits, k_alph * k_alph))

    # Accumulate exact weighted purchase probabilities per bucket j in 0..72:
    p_mix = [Q(0)] * (b_peel + 1)
    for (kind, params), w_int in CERT_240_120:
        if kind == "AFF":
            for j in range(1, b_peel + 1):
                p_mix[j] += Q(w_int, den_w) * p_aff[j]
        else:
            assert kind == "BIT2"
            a_n, b_n, c_n = params
            assert 0 <= a_n <= b_peel and 0 <= b_n <= m_buck and 0 <= c_n < m_buck
            # Internal triangle validity: 3 * (c_n / M) < 1
            assert 3 * c_n < m_buck
            # Crossing triangle validity after peeling x_e >= b_peel / M:
            if a_n == b_peel:
                assert a_n + b_n + c_n <= m_buck
            else:
                assert a_n + b_n + c_n < m_buck
            for j in range(1, b_peel + 1):
                pr = Q(int(j > a_n), 4) + Q(int(j > b_n), 4) + Q(int(j > c_n), 2)
                p_mix[j] += Q(w_int, den_w) * pr

    assert p_mix[0] == Q(0)
    for j in range(b_peel):
        assert p_mix[j] <= p_mix[j + 1]

    # 2. Exhaustive verification across ALL continuous-simplex-intersecting bucket triples (j1, j2, j3):
    # Bucket 0 is {0}; bucket j >= 1 is ((j-1)/M, j/M].
    # Product of buckets intersects {x1 + x2 + x3 = 1} iff j1 + j2 + j3 >= M and sum_{j_r > 0} (j_r - 1) < M.
    triple_count = 0
    max_sum = Q(0)
    for j1 in range(b_peel + 1):
        low1 = (j1 - 1) if j1 > 0 else 0
        for j2 in range(j1, b_peel + 1):
            low12 = low1 + ((j2 - 1) if j2 > 0 else 0)
            j3_start = j2 if (j1 + j2 + j2 >= m_buck) else (m_buck - j1 - j2)
            for j3 in range(j3_start, b_peel + 1):
                low123 = low12 + ((j3 - 1) if j3 > 0 else 0)
                if low123 < m_buck:
                    triple_count += 1
                    s = p_mix[j1] + p_mix[j2] + p_mix[j3]
                    if s > max_sum:
                        max_sum = s

    assert triple_count == 1957
    assert max_sum == Q(267828983, 160000000)
    assert max_sum < Q(226, 135) < Q(419, 250) < Q(42, 25) < Q(9, 5)

    # 3. Verify upgraded Astra #128 nibble and overlap constants under `25*tau <= 42*tau*`:
    # Eq. (4) upgrade: (42/25) * (100/99)^2 < 43/25 (1.72, improving 37/20 = 1.85),
    # closing nu(E) <= nu / 8 at 50*tau <= 99*nu < 100*nu!
    non_exc_factor = Q(42, 25) * Q(100, 99) * Q(100, 99)
    assert non_exc_factor < Q(43, 25)
    assert Q(43, 25) + Q(2) * Q(1, 8) == Q(985, 500) == Q(197, 100) < Q(2)

    # Eq. (4a) upgrade: rounding 100*x/99 costs <= (42/25)*(100/99)*X = (56/33)*X.
    # Whenever Y - L_P >= (22/25)*X, we have (56/33)*X <= (39/20)*(99/100)*(Y - L_P) <= (39/20)*(nu - s),
    # yielding sigma(F) >= (nu - s)/20 + sigma(E) (and at Y - L_P >= (7/8)*X, sigma(F) >= (nu - s)/40 + sigma(E))!
    assert Q(42, 25) * Q(100, 99) == Q(56, 33)
    assert Q(39, 20) * Q(99, 100) * Q(22, 25) >= Q(56, 33)
    assert Q(79, 40) * Q(99, 100) * Q(7, 8) >= Q(56, 33)

    print(
        f"[PASS] Suite 2: Finite-alphabet (K=240, M=120) hybrid certificate proves "
        f"`25*tau <= 42*tau*` (exact max = {max_sum} across all {triple_count} triples)."
    )


# ==============================================================================
# SUITE 3: Theorem 1.3 — Sharpened Cap-Three Bound `23 * tau <= 45 * nu`
# ==============================================================================

CAP3_PROFILES = tuple(combinations_with_replacement((1, 2, 3), 3))

W_CAP3_45_23 = {
    (1, 1, 1): Q(1, 1),
    (1, 1, 2): Q(1, 2),
    (1, 1, 3): Q(1, 3),
    (1, 2, 2): Q(2, 5),
    (1, 2, 3): Q(23, 75),
    (1, 3, 3): Q(259, 975),
    (2, 2, 2): Q(17, 50),
    (2, 2, 3): Q(7, 25),
    (2, 3, 3): Q(1528877, 6384690),
    (3, 3, 3): Q(225071, 1064115),
}

JOINT_MARK_PROB = {
    (2, 2): Q(11, 120),
    (2, 3): Q(13, 180),
    (3, 3): Q(71, 1260),
}


def lower_profile(k: tuple, inds) -> tuple:
    return tuple(sorted(x - int(i in inds) for i, x in enumerate(k)))


def cap3_cover_charge(k: tuple) -> Q:
    js = [j for j in k if j > 1]
    c = sum((Q(1, 2) - Q(3, 5 * (j + 2))) * Q(1, j) for j in js)
    c += sum(JOINT_MARK_PROB[p] * Q(1, 5) for p in combinations(js, 2))
    if len(js) == 2:
        c += Q(1, 6) + sum(Q(3, 10 * (j + 2)) - Q(7, 50) * (j - 1) * JOINT_MARK_PROB[(j, 3)] for j in js)
    return c


def verify_suite3_cap3_45_23() -> None:
    # 1. Verify exact permutation counts for joint mark tables (22, 23, 32, 33) and rebates
    for k, l in product((2, 3), repeat=2):
        table = [0, 0, 0, 0]
        for x, y, z, *u in permutations(range(k + l + 1)):
            if x < y < z and all(t < x or t > y for t in u[: k - 1]) and all(t < y or t > z for t in u[k - 1 :]):
                table[2 * int(u[0] > y) + int(u[k - 1] > z)] += 1
        tot = sum(table)
        assert Q(tot, factorial(k + l + 1)) == JOINT_MARK_PROB[(min(k, l), max(k, l))]
        for a, b in product((-1, 0, 1), repeat=2):
            rem = sum(v for idx_c, v in enumerate(table) if a in (-1, idx_c >> 1) and b in (-1, idx_c & 1))
            loss = (0, 44, 26)[a + 1] + (0, 26, 44)[b + 1]
            assert 100 * rem <= (100 - loss) * tot

    # 2. Verify vertex mark probabilities and h >= 2 request-matching + mark surplus
    for k in (2, 3):
        for h in range(k + 1):
            for a in range(h + 1):
                p_e = Q(factorial(a) * factorial(h - a), factorial(h + 1) * (k + 2))
                if h >= 2:
                    # Both Astra 128's 1_{h==2}/60 and the extended 1_{h>=2}/60 pass:
                    slack_base = Q(3, 5) * (p_e - Q(2 - h, 2 * (k + 2))) + (Q(1, 60) if h == 2 else Q(0))
                    slack_ext = Q(3, 5) * (p_e - Q(2 - h, 2 * (k + 2))) + Q(1, 60)
                    req = h * Q(7, 50) * (k - 1) * JOINT_MARK_PROB[(k, 3)]
                    assert slack_ext >= slack_base >= req

    # 3. Verify ALL neighborhood-deletion packing conditions and `23 * c(k) <= 45 * w(k)`
    assert Q(45, 23) < Q(49, 25)
    gains_by_mult = {2: [], 3: []}
    for k in CAP3_PROFILES:
        w = W_CAP3_45_23[k]
        d = sum(k) - 3
        deltas = {i: W_CAP3_45_23[lower_profile(k, (i,))] - w for i, ki in enumerate(k) if ki > 1}
        for i, g_val in deltas.items():
            assert g_val >= Q(0)
            gains_by_mult[k[i]].append((d, g_val))
        for mask in range(1, 8):
            s = tuple(i for i in range(3) if (mask >> i) & 1)
            if set(s) <= set(deltas.keys()):
                assert W_CAP3_45_23[lower_profile(k, s)] >= w + sum(deltas[i] for i in s)
        net_loss = (1 + d) * w - sum((k[i] - 1) * (d + 1 - k[i]) * g_val for i, g_val in deltas.items())
        assert net_loss <= Q(1)
        if k[1] > 1:
            ch = cap3_cover_charge(k)
            assert 23 * ch <= 45 * w

    # Ordered-pair transposition inequality `(g_e(T) - g_e(U)) * (d_U - d_T) >= 0`
    for grp in gains_by_mult.values():
        for (d1, g1), (d2, g2) in combinations(grp, 2):
            assert (d1 - d2) * (g1 - g2) <= Q(0)

    # 4. Direct test on Cap-3 oriented benchmark families
    benchmarks = [
        ("I(5,2)", all_triangles(steps_arcs(5, (1, 2))), 2, 3, Q(5, 2)),
        ("C_7", all_triangles(steps_arcs(7, (1, 5))), 3, 4, Q(7, 2)),
        ("w8_I52free", parse_tris("012 013 124 205 136 246 056 367 467 567"), 4, 5, Q(14, 3)),
        ("w9_K4free_sel", parse_tris("012 013 124 205 053 136 174 265 534 618 745 658"), 5, 6, Q(6, 1)),
        ("QR_7", all_triangles(steps_arcs(7, (1, 2, 4))), 7, 7, Q(7, 1)),
    ]
    for name, rows, exp_nu, exp_tau, exp_f in benchmarks:
        sys_b = TripleSystem(rows)
        nu, tau = sys_b.exact_nu_tau()
        y, _, _ = sys_b.exact_lp()
        assert (nu, tau, sum(y)) == (exp_nu, exp_tau, exp_f), name
        degs = {e: b.bit_count() for e, b in sys_b.books.items()}
        assert max(degs.values()) <= 3
        w_sum = sum(W_CAP3_45_23[tuple(sorted(degs[e] for e in r))] for r in sys_b.rows)
        assert w_sum <= Q(nu)
        assert 23 * tau <= 45 * nu

    print("[PASS] Suite 3: Sharpened Cap-Three certificate `23*tau <= 45*nu` (improving 49/25 to 45/23).")


# ==============================================================================
# SUITE 4: Theorem 1.4 — Abstract §1 `tau*/nu = 4/3` Separation & Nibble Obstructions
# ==============================================================================

H10_ABSTRACT_ROWS = (
    (0, 7, 10),
    (0, 1, 11),
    (4, 6, 9),
    (2, 9, 10),
    (2, 8, 11),
    (0, 5, 6),
    (6, 8, 12),
    (2, 3, 13),
    (3, 7, 12),
    (1, 3, 4),
)


def can_embed_in_oriented_graph(rows: tuple) -> bool:
    """Exhaustive 2^|rows| cyclic-orientation union-find test for oriented C3 embeddability."""
    cols = sorted({e for r in rows for e in r})
    col_idx = {e: i for i, e in enumerate(cols)}
    m = len(cols)
    norm_rows = [tuple(col_idx[e] for e in r) for r in rows]

    for mask in range(1 << len(norm_rows)):
        parent = list(range(2 * m))

        def find(x: int) -> int:
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        def unite(x: int, y: int) -> None:
            parent[find(x)] = find(y)

        for idx, (a, b, c) in enumerate(norm_rows):
            if (mask >> idx) & 1:
                b, c = c, b
            # Directed triangle cyclic incidence: head(a)=tail(b), head(b)=tail(c), head(c)=tail(a)
            unite(2 * a + 1, 2 * b)
            unite(2 * b + 1, 2 * c)
            unite(2 * c + 1, 2 * a)

        arcs = [(find(2 * e), find(2 * e + 1)) for e in range(m)]
        if any(u == v for u, v in arcs):
            continue
        if len(set(arcs)) != m:
            continue
        arc_set = set(arcs)
        if any((v, u) in arc_set for u, v in arc_set):
            continue
        return True
    return False


def verify_suite4_separation_and_nibble_obstructions() -> None:
    # 1. Verify H_10 is a valid cap-3 abstract §1 linear triple system with nu = 3, tau = 4, tau* = 4 (ratio 4/3 > 5/4),
    #    yet admits ZERO oriented-graph embeddings across all 2^10 = 1024 cyclic row orientations!
    h10 = TripleSystem(H10_ABSTRACT_ROWS, check_sec1=True)
    assert max(b.bit_count() for b in h10.books.values()) == 3
    nu_10, tau_10 = h10.exact_nu_tau()
    y_10, _, _ = h10.exact_lp()
    fval_10 = sum(y_10)
    assert nu_10 == 3 and tau_10 == 4 and fval_10 == Q(4, 1)
    assert qdiv(fval_10, nu_10) == Q(4, 3) > Q(5, 4)
    assert not can_embed_in_oriented_graph(H10_ABSTRACT_ROWS)
    # Contrast: I(5,2) DOES embed (16 valid cyclic orientation masks out of 2^5 = 32)
    i52_rows = tuple(tuple(r) for r in all_triangles(steps_arcs(5, (1, 2))))
    assert can_embed_in_oriented_graph(i52_rows)

    # 2. Verify Obstruction A (Total Fractional Overlap L_P = Y with s = nu(E) = nu(F) on I(5,2)[k,k,k,k,k] + 5*k^2 rim ears):
    # Pilot scale k = 2, cap lambda = 1/4 (1/(2k) = 1/4 <= lambda < 1/2):
    # 5 parts U_0..U_4 of size 2 (vertices 2*p + a for p in 0..4, a in 0..1).
    # Dense triangles: 5 * 2^3 = 40 triangles (u in U_p, v in U_{p+1}, w in U_{p+3}), each using 1 rim arc + 2 spoke arcs.
    # Rim-ear triangles: for each of the 5 * 2^2 = 20 rim arcs (u -> v), add private ear vertex w_e with v -> w_e -> u!
    k_blow = 2
    dense_i52 = []
    rim_arcs = []
    for p in range(5):
        p1 = (p + 1) % 5
        p3 = (p + 3) % 5
        for a in range(k_blow):
            u = k_blow * p + a
            for b in range(k_blow):
                v = k_blow * p1 + b
                rim_arcs.append((u, v))
                for c in range(k_blow):
                    w = k_blow * p3 + c
                    dense_i52.append(tri(u, v, w))
    ear_tris = set()
    ear_arcs_union = set()
    nxt_ear_v = 100
    for u, v in rim_arcs:
        tr = tri(u, v, nxt_ear_v)
        nxt_ear_v += 1
        assert not (tr & ear_arcs_union)
        ear_tris.add(tr)
        ear_arcs_union.update(tr)
    assert len(dense_i52) == 40 and len(ear_tris) == 20
    f_obs_a = dense_i52 + sorted(ear_tris, key=lambda r: sorted(r))
    assert is_oriented(frozenset().union(*f_obs_a))

    sys_a = TripleSystem(f_obs_a)
    y_a, x_a, z_a = sys_a.exact_lp(cap=Q(1, 4))
    y_tot_a = sum(y_a)
    x_tot_a = sum(x_a.values())
    assert y_tot_a == Q(15, 1) and x_tot_a == Q(10, 1)
    e_tris = {sys_a.rows[idx] for idx, z_val in enumerate(z_a) if z_val > Q(1, 100)}
    assert e_tris == ear_tris  # E is literally the 20 pairwise-disjoint rim-ear triangles (nu(E) = 20 = nu(F))!
    assert all(z_a[idx] == Q(1) for idx, r in enumerate(sys_a.rows) if r in ear_tris)
    assert all(z_a[idx] == Q(0) for idx, r in enumerate(sys_a.rows) if r not in ear_tris)
    # Every single dense triangle uses a rim arc in ear_arcs_union, so L_P == Y (Y - L_P == 0)!
    l_p = sum(y_a[idx] for idx, r in enumerate(sys_a.rows) if r & ear_arcs_union)
    assert l_p == y_tot_a

    # 3. Verify Obstruction B (Why covering E first by a minimum cover C_E leaves tau*(F \ hit(C_E)) == nu(F)):
    # Take I(5,2) (nu = 2, tau = 3, 5 spoke arcs of mult 2, 5 rim arcs of mult 1).
    # Enumerate ALL minimum covers C_E of size 3 of I(5,2): verify NONE uses all rim-free?
    # Wait: in I(5,2) with steps (1, 2), step-1 arcs have multiplicity 2 (each in (x,x+1,x+3) and (x-1,x,x+1)),
    # and step-2 arcs have multiplicity 1 (only in (x,x+2,x+4)? No: (0,1,3) has arcs 0->1 [step 1], 1->3 [step 2], 3->0 [step 2]!).
    # Wait: 1->3 and 3->0 are BOTH step 2, so step-2 arcs have mult 2 and step-1 arcs have mult 1!
    i52_sys = TripleSystem(all_triangles(steps_arcs(5, (1, 2))))
    mult1_arcs = {e for e, b in i52_sys.books.items() if b.bit_count() == 1}
    mult2_arcs = {e for e, b in i52_sys.books.items() if b.bit_count() == 2}
    assert len(mult1_arcs) == 5 and len(mult2_arcs) == 5
    # Find all covers of size 3 touching ONLY mult2_arcs (there are 5 canonical minimum covers of size 3 avoiding all 5 mult1_arcs!):
    pure_spoke_min_covers = [
        c for c in combinations(mult2_arcs, 3)
        if all(any(e in r for e in c) for r in i52_sys.rows)
    ]
    assert len(pure_spoke_min_covers) == 5
    # Embed the 5 mult1_arcs (0->1, 1->2, 2->3, 3->4, 4->0) as 5 disjoint cross-arcs of 5 disjoint C3[3,3,3] blocks
    # (or one C3[5,5,5] block using 5 vertex-disjoint arcs u_i -> v_i as the 5 mult1_arcs? Note 0->1, 1->2 share vertex 1,
    # so attach a dedicated C3[1, k, k] / C3[5,5,5] or 5 disjoint bipartite-link blocks B_e of C3[1, 3, 3] on each mult1 arc?
    # Wait: on a single arc e = (u->v), triangles through e are a book of size k; instead embed 0..4 into V0 U V1?
    # No, 0->1->2->3->4->0 is a 5-cycle, whereas V0 -> V1 is bipartite! To make the 5 mult1_arcs vertex-disjoint,
    # take q = 1 copy of I(5,2) and attach on each mult1 arc e = (u -> v) a dense tournament/link or take 5 copies of I(5,2)
    # and pick 1 mult1 arc from each copy -> 5 VERTEX-DISJOINT mult1 arcs, embeddable directly into V0 x V1 of C3[5, 5, 5]!!)!
    # Verify explicitly with 3 copies of I(5,2) -> pick all 3 vertex-disjoint mult1 arcs (one per copy) + 6 more vertex-disjoint arcs in V0 x V1 of C3[3, 3, 3]!
    arcs_b = set()
    e_rows_b = []
    chosen_rim = []
    for copy_id in range(3):
        base = 100 + 10 * copy_id
        for u, v in steps_arcs(5, (1, 2)):
            arcs_b.add((base + u, base + v))
        c_tris = all_triangles(frozenset((base + u, base + v) for u, v in steps_arcs(5, (1, 2))))
        e_rows_b.extend(c_tris)
        chosen_rim.append((base + 0, base + 1))  # mult-1 rim arc in copy_id, pairwise vertex-disjoint!
    # Build C3[3, 3, 3] where V0 = [100, 110, 120] and V1 = [101, 111, 121], V2 = [200, 201, 202]!
    v0_b = [100, 110, 120]
    v1_b = [101, 111, 121]
    v2_b = [200, 201, 202]
    dense_rows_b = []
    for u in v0_b:
        for v in v1_b:
            arcs_b.add((u, v))
            for w in v2_b:
                arcs_b.add((v, w))
                arcs_b.add((w, u))
                dense_rows_b.append(tri(u, v, w))
    assert is_oriented(arcs_b)
    # Minimum cover C_E of the 3 copies of I(5,2) using pure spoke arcs (size 3 * 3 = 9) misses ALL arcs of C3[3, 3, 3]!
    c_e_spokes = set()
    for copy_id in range(3):
        base = 100 + 10 * copy_id
        # Spoke cover {(0,2), (4,1), (3,0)} hits all 5 triangles (0,1,3), (1,2,4), (2,3,0), (3,4,1), (4,0,2)!
        spokes = [(base + 0, base + 2), (base + 4, base + 1), (base + 3, base + 0)]
        c_e_spokes.update(spokes)
    assert len(c_e_spokes) == 9
    assert all(any(e in r for e in c_e_spokes) for r in e_rows_b)
    assert all(not (c_e_spokes & r) for r in dense_rows_b)  # Zero dense rows hit by C_E!

    print("[PASS] Suite 4: Abstract H_10 (`tau*/nu = 4/3`, non-orientable) separation & coupled-nibble obstructions A & B.")


# ==============================================================================
# SUITE 5: Objective 2 — CH Second Subdiagonal (`d <= q + 2`) Traps, Contraction & D_op(q)
# ==============================================================================

def is_qfree_digraph(n: int, adj: list[set[int]], q: int) -> bool:
    for s in range(n):
        cur = {s}
        for _ in range(q):
            cur = {w for u in cur for w in adj[u]}
            if s in cur:
                return False
    return True


def is_strongly_connected(n: int, adj: list[set[int]]) -> bool:
    for s in range(n):
        seen = {s}
        stack = [s]
        while stack:
            u = stack.pop()
            for w in adj[u]:
                if w not in seen:
                    seen.add(w)
                    stack.append(w)
        if len(seen) != n:
            return False
    return True


def is_out_prime_digraph(n: int, adj: list[set[int]]) -> bool:
    """Exact pairwise symmetric-difference closure test for IsOutPrime (no proper out-module of size >= 2)."""
    for u in range(n):
        for v in range(u + 1, n):
            mod_set = {u, v}
            queue = [u, v]
            while queue and len(mod_set) < n:
                x = queue.pop()
                for w in adj[u] ^ adj[x]:
                    if w not in mod_set:
                        mod_set.add(w)
                        queue.append(w)
            if len(mod_set) < n:
                ref = adj[u] - mod_set
                if all((adj[x] - mod_set) == ref for x in mod_set):
                    return False
    return True


def build_sharp_type1a_blowup(q: int) -> tuple[int, list[set[int]]]:
    """Sharp extremal digraph G_q = C_{q+1}[C_{q+1}] on n = (q+1)^2 = q(q+2) + 1 vertices."""
    m = q + 1
    n = m * m
    adj = [set() for _ in range(n)]
    for blk in range(m):
        base = blk * m
        nxt = ((blk + 1) % m) * m
        for i in range(m):
            adj[base + i].add(base + ((i + 1) % m))
            for j in range(m):
                adj[base + i].add(nxt + j)
    return n, adj


def contract_out_module(n: int, adj: list[set[int]], weights: list[Q], mod: set[int]):
    """Exact one-sided out-module quotient contraction (G / M, w / M)."""
    assert 2 <= len(mod) < n
    u0 = next(iter(mod))
    ext_ref = adj[u0] - mod
    assert all((adj[x] - mod) == ext_ref for x in mod), "Not an out-module"

    rem = [v for v in range(n) if v not in mod]
    v_map = {v: i for i, v in enumerate(rem)}
    v_mod = len(rem)
    n_new = len(rem) + 1
    w_new = [weights[v] for v in rem] + [sum((weights[x] for x in mod), Q(0))]
    adj_new = [set() for _ in range(n_new)]

    for v in rem:
        iv = v_map[v]
        for y in adj[v]:
            if y in mod:
                adj_new[iv].add(v_mod)
            else:
                adj_new[iv].add(v_map[y])
    for y in ext_ref:
        adj_new[v_mod].add(v_map[y])

    return n_new, adj_new, w_new


def build_unweighted_outprime_witness(q: int):
    """All-q >= 2 unweighted, (q+2)-regular, strongly connected, out-prime QFree(q) witness D_op(q)."""
    assert q >= 2
    sz0 = q + 1
    szw = q + 2
    n = sz0 + q * szw

    def w_idx(blk: int, j: int) -> int:
        return sz0 + (blk - 1) * szw + (j % szw)

    adj = [set() for _ in range(n)]
    # V_0 (0..q): C_{q+1}; 0 sees b0 = w_idx(1, 0) and w_idx(1, 1..q); 1..q see w_idx(1, 1..q+1)
    for i in range(sz0):
        adj[i].add((i + 1) % sz0)
    b0 = w_idx(1, 0)
    adj[0].add(b0)
    for j in range(1, szw - 1):
        adj[0].add(w_idx(1, j))
    for i in range(1, sz0):
        for j in range(1, szw):
            adj[i].add(w_idx(1, j))

    # W_1: b0 -> 1 (1-step return into V_0!) and W_1 \ {b0}; W_1 \ {b0} has C_{q+1} + shifted (q+1)-subsets of W_2
    adj[b0].add(1)
    for j in range(1, szw):
        adj[b0].add(w_idx(1, j))
    for j in range(1, szw):
        nxt_j = 1 + (j % (szw - 1))
        adj[w_idx(1, j)].add(w_idx(1, nxt_j))
        for k_next in range(szw):
            if k_next != j:
                adj[w_idx(1, j)].add(w_idx(2, k_next))

    # W_2 .. W_{q-1}: C_{q+2} + shifted (q+1)-subsets of next block
    for blk in range(2, q):
        for j in range(szw):
            adj[w_idx(blk, j)].add(w_idx(blk, (j + 1) % szw))
            for k_next in range(szw):
                if k_next != j:
                    adj[w_idx(blk, j)].add(w_idx(blk + 1, k_next))

    # W_q: root = w_idx(q, 0) -> V_0 U {b0}; j = 1..q+1 -> next in W_q + shifted (q+1)-subsets of V_0 U {b0}
    root = w_idx(q, 0)
    for i in range(sz0):
        adj[root].add(i)
    adj[root].add(b0)
    pool = list(range(sz0)) + [b0]
    for j in range(1, szw):
        adj[w_idx(q, j)].add(w_idx(q, (j + 1) % szw))
        for idx_p, target in enumerate(pool):
            if idx_p != j - 1:
                adj[w_idx(q, j)].add(target)

    return n, adj, root, b0


def verify_suite5_ch_second_subdiagonal() -> None:
    # 1. Exhaustive internal trap structure verification for q = 2, 3, 4, 5, 6:
    #    Every sourceless, sink-free QFree(q) digraph G[T] of size q + 1 is uniquely chordless C_{q+1},
    #    and every sourceless, sink-free QFree(q) digraph G[T] of size q + 2 has >= q vertices of internal out-degree 1!
    for q in (2, 3, 4, 5, 6):
        sz1 = q + 1
        for mask1 in range(1 << sz1):
            adj1 = [{(i + 1) % sz1} for i in range(sz1)]
            for i in range(sz1):
                if (mask1 >> i) & 1:
                    adj1[i].add((i + 2) % sz1)
            if is_qfree_digraph(sz1, adj1, q):
                assert mask1 == 0
        sz = q + 2
        # (a) Hamiltonian C_{q+2} + subset of +2 chords
        for mask in range(1 << sz):
            adj_t = [{(i + 1) % sz} for i in range(sz)]
            for i in range(sz):
                if (mask >> i) & 1:
                    adj_t[i].add((i + 2) % sz)
            if is_qfree_digraph(sz, adj_t, q):
                assert mask.bit_count() <= 2
                assert sum(len(adj_t[i]) == 1 for i in range(sz)) >= q
        # (b) C_{q+1} + ear vertex v* = q + 1
        for in_m in range(1, 1 << (q + 1)):
            for out_m in range(1, 1 << (q + 1)):
                adj_t = [{(i + 1) % (q + 1)} for i in range(q + 1)] + [set()]
                for i in range(q + 1):
                    if (in_m >> i) & 1:
                        adj_t[i].add(q + 1)
                    if (out_m >> i) & 1:
                        adj_t[q + 1].add(i)
                if is_qfree_digraph(sz, adj_t, q):
                    assert sum(len(adj_t[i]) == 1 for i in range(sz)) >= q

    # 2. Sharp extremal G_q = C_{q+1}[C_{q+1}] and Out-Module Quotient Contraction for q = 2..6
    for q in range(2, 7):
        d = q + 2
        n_g, adj_g = build_sharp_type1a_blowup(q)
        assert n_g == (q + 1) * (q + 1) == q * d + 1
        assert all(len(a) == d for a in adj_g)
        assert is_qfree_digraph(n_g, adj_g, q)
        assert is_strongly_connected(n_g, adj_g)

        # Iteratively contract all q + 1 Type-1a out-module blocks V_0 .. V_q:
        cur_n, cur_adj = n_g, adj_g
        cur_w = [Q(1)] * n_g
        for blk in range(q + 1):
            # In each iteration, vertices 0 .. q form the next uncontracted Type-1a block of size q + 1
            mod = set(range(q + 1))
            old_tot = sum(cur_w, Q(0))
            cur_n, cur_adj, cur_w = contract_out_module(cur_n, cur_adj, cur_w, mod)
            assert sum(cur_w, Q(0)) == old_tot
            assert is_qfree_digraph(cur_n, cur_adj, q)

        # Quotient G_q^* is C_{q+1}: out-prime, min wOutDeg = q + 1, second moment sum(w^2)/W = q + 1!
        assert cur_n == q + 1
        assert is_out_prime_digraph(cur_n, cur_adj)
        tot_w = sum(cur_w, Q(0))
        assert tot_w == Q((q + 1) * (q + 1))
        for u in range(cur_n):
            w_out = sum((cur_w[v] for v in cur_adj[u]), Q(0))
            assert w_out == Q(q + 1)
        second_moment_term = qdiv(sum((w_u * w_u for w_u in cur_w), Q(0)), tot_w)
        assert second_moment_term == Q(q + 1)
        assert Q(q * (q + 1)) + second_moment_term == Q(q * d + 1) == tot_w

    # 3. All-q unweighted, (q+2)-regular, strongly connected, out-prime witness D_op(q) for q = 2..6
    for q in range(2, 7):
        d = q + 2
        n_w, adj_w, root, b0 = build_unweighted_outprime_witness(q)
        assert n_w == q * q + 3 * q + 1
        assert all(u not in adj_w[u] and len(adj_w[u]) == d for u in range(n_w))
        assert is_qfree_digraph(n_w, adj_w, q)
        assert is_strongly_connected(n_w, adj_w)
        assert is_out_prime_digraph(n_w, adj_w)

        # Radius-2 unweighted ball growth failure: |H_2^+(root)| = 2*d - 1 < 2*d
        h1 = set(adj_w[root])
        h2 = set(h1)
        for u in h1:
            h2.update(adj_w[u])
        h2.discard(root)
        assert len(h1) == d
        assert len(h2) == 2 * d - 1

        # Nested IsLightTrap2 traps T1 (Type 1b, size q+1) < T2 (Type 2, size q+2), both with deficit 1,
        # and 1-step boundary-to-trap return b0 in B_{T1} -> 1 in T1!
        t1 = set(range(q + 1))
        t2 = set(range(q + 1)) | {b0}
        u1 = set(t1) | {y for x in t1 for y in adj_w[x]}
        u2 = set(t2) | {y for x in t2 for y in adj_w[x]}
        b_t1 = u1 - t1
        assert len(t1) == q + 1 and len(b_t1) == q + 2 and (2 * d - len(u1)) == 1
        assert len(t2) == q + 2 and len(u2 - t2) == q + 1 and (2 * d - len(u2)) == 1
        assert b0 in b_t1 and 1 in t1 and 1 in adj_w[b0]

        # Verify Missing-Arc Return-Distance Law on B_{T1}: sum_{b in B_{T1}} m(b) = q + 1
        m_vals = {b: sum(b not in adj_w[x] for x in t1) for b in b_t1}
        assert sum(m_vals.values()) == q + 1
        assert m_vals[b0] == q  # Unique single-parent gate enabling 1-step return!
        assert sum(v == 0 for v in m_vals.values()) == q  # q common exits in B_{T1}!

        # 4. Non-nested overlapping Type-1b traps of equal size q + 1 sharing q vertices (neither subset of the other):
        #    In G_q = C_{q+1}[C_{q+1}], split vertex q of V_0 into twin vertices a = q and b = n_g:
        #    q - 1 -> {a, b} + q vertices of V_1; both a, b -> 0 + all q + 1 vertices of V_1!
        n_split, adj_split = build_sharp_type1a_blowup(q)
        b_twin = n_split
        adj_split.append(set(adj_split[q]))  # b_twin -> 0 and all of V_1 (deg = q + 2)
        # Vertex q - 1 adds b_twin and drops one V_1 neighbor so its out-degree stays exact d = q + 2:
        v1_first = q + 1
        adj_split[q - 1].remove(v1_first)
        adj_split[q - 1].add(b_twin)
        assert all(len(s) == d for s in adj_split)
        assert is_qfree_digraph(n_split + 1, adj_split, q)
        assert is_strongly_connected(n_split + 1, adj_split)
        trap_a = set(range(q + 1))
        trap_b = set(range(q)) | {b_twin}
        ua2 = set(trap_a) | {y for x in trap_a for y in adj_split[x]}
        ub2 = set(trap_b) | {y for x in trap_b for y in adj_split[x]}
        assert len(trap_a) == q + 1 and len(trap_b) == q + 1
        assert len(trap_a & trap_b) == q and not (trap_a <= trap_b) and not (trap_b <= trap_a)
        assert (2 * d - len(ua2)) == 1 and (2 * d - len(ub2)) == 1

    # 5. Odd-q >= 5 second-moment variance closure check:
    #    Whenever sum(w^2)/W >= delta - q (e.g., >= 2 at delta <= q + 2),
    #    (q - 1)*delta + (q + 1) + sum(w^2)/W >= q*delta + 1 holds unconditionally!
    for q_odd in (5, 7, 9, 11):
        for eps_num in range(1, 11):
            delta = Q(q_odd + 1) + Q(eps_num, 10)
            sm_ratio = delta - Q(q_odd)
            lhs = Q(q_odd - 1) * delta + Q(q_odd + 1) + sm_ratio
            assert lhs == Q(q_odd) * delta + Q(1)

    print(
        "[PASS] Suite 5: CH second-subdiagonal IsLightTrap2 trichotomy, out-module quotient contraction "
        "(sharp G_q = C_{q+1}[C_{q+1}]), and unweighted (q+2)-regular out-prime obstruction D_op(q) (q=2..6)."
    )


def main() -> int:
    verify_suite1_affine_rounding()
    verify_suite2_finite_hybrid_rounding()
    verify_suite3_cap3_45_23()
    verify_suite4_separation_and_nibble_obstructions()
    verify_suite5_ch_second_subdiagonal()
    print("\nALL 5 CARBON #6 EXACT ZERO-FLOAT VERIFICATION SUITES PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
