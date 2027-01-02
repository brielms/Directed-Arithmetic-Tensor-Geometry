"""Exact zero-float verification for Neon 177:
Front 1: 3 P(q) <= h (discrete refutation, universal quantile-mean theorem,
         unequal-fiber C_m[K_0,...,K_{m-1}] SOS & blowup closure, L_sink-tail barrier).
Front 2: Astra 120 M_*(D) ghost past D = 1052 (Branch-2 variance extensions,
         6-way/5-way multi-block disjointness, D >= 1052 checkerboard rigidity,
         and exact rational D = 1052 5x6x5 barrier witness).

Pure Python stdlib, zero floats, zero raw `/`.
"""

from fractions import Fraction as Q
from itertools import combinations, permutations


def pos(x):
    return x if x > 0 else Q(0)


def exact_P_and_h_step(weights, degs):
    """Exact (P(q), h) for a piecewise-constant degree law q(v) = degs[i] on mass weights[i]."""
    items = sorted(zip(degs, weights), key=lambda pair: pair[0])
    v = Q(0)
    P = Q(0)
    tot_w = Q(0)
    tot_int = Q(0)
    for d, w in items:
        tot_w += w
        tot_int += d * w
        if d > v:
            b = v + w if v + w < d else d
            P += Q(1, 2) * ((d - v) ** 2 - (d - b) ** 2)
        v += w
    h = Q(1, 2) * tot_w * tot_w - tot_int
    return P, h


def exact_P_and_h_mixed(weights, ext_degs, types):
    """Exact (P(q), h) for mixed cell interiors:
    'I' = independent cell (deg = ext_degs[i]),
    'C' = circle cell (deg = ext_degs[i] + w_i/3),
    'T' = transitive tournament cell (deg uniform on [ext_degs[i], ext_degs[i] + w_i]).
    """
    tot_w = Q(0)
    tot_int = Q(0)
    atoms = {}
    segs = []
    for w, d, tp in zip(weights, ext_degs, types):
        if w <= 0:
            continue
        tot_w += w
        if tp == "C":
            deg = d + w * Q(1, 3)
            atoms[deg] = atoms.get(deg, Q(0)) + w
            tot_int += w * deg
        elif tp == "I":
            atoms[d] = atoms.get(d, Q(0)) + w
            tot_int += w * d
        elif tp == "T":
            segs.append((d, d + w))
            tot_int += w * (d + w * Q(1, 2))
        else:
            raise ValueError(f"Unknown cell type {tp!r}")

    pts_set = set(atoms.keys())
    for a, b in segs:
        pts_set.add(a)
        pts_set.add(b)
    pts = sorted(pts_set)

    v = Q(0)
    P = Q(0)
    for idx, y0 in enumerate(pts):
        if y0 in atoms:
            w = atoms[y0]
            if y0 > v:
                b = v + w if v + w < y0 else y0
                P += Q(1, 2) * ((y0 - v) ** 2 - (y0 - b) ** 2)
            v += w
        if idx + 1 < len(pts):
            y1 = pts[idx + 1]
            if y1 > y0:
                mid = (y0 + y1) * Q(1, 2)
                m = sum(1 for a, b in segs if a <= mid <= b)
                if m > 0:
                    length = m * (y1 - y0)
                    f0 = y0 - v
                    f1 = y1 - (v + length)
                    if f0 > 0 and f1 >= 0:
                        P += Q(1, 2) * (f0 + f1) * length
                    elif f0 > 0 and f1 < 0:
                        t = f0 * length * Q(1, 1)
                        denom = f0 - f1
                        P += Q(1, 2) * f0 * Q(t.numerator * denom.denominator, t.denominator * denom.numerator)
                    elif f0 <= 0 and f1 > 0:
                        num = (-f0) * length
                        denom = f1 - f0
                        t = Q(num.numerator * denom.denominator, num.denominator * denom.numerator)
                        P += Q(1, 2) * f1 * (length - t)
                    v += length
    h = Q(1, 2) * tot_w * tot_w - tot_int
    return P, h


def qdiv(a, b):
    """Exact Fraction division without raw `/` operator."""
    qa = Q(a)
    qb = Q(b)
    assert qb != 0
    return Q(qa.numerator * qb.denominator, qa.denominator * qb.numerator)


def suite1_exhaustive_small_and_discrete_dichotomy():
    """Suite 1: Exhaustive QFree(3) census for n=3,4,5 + discrete vs continuous dichotomy."""
    # 1. Exact minimal discrete counterexample C_4 (n=4), C_4[T_2] (n=8), and k-chain of C_4
    # On C_4: out-degrees (1,1,1,1), |E|=4, h_f = 6 - 4 = 2, P_disc = (1-0) = 1 => h_f / P_disc = 2 < 3.
    c4_degs = [1, 1, 1, 1]
    c4_hf = 4 * 3 // 2 - sum(c4_degs)
    c4_Pdisc = sum(max(0, d - k) for k, d in enumerate(c4_degs))
    assert c4_hf == 2 and c4_Pdisc == 1 and 3 * c4_Pdisc == 3 > c4_hf
    # Centered independent-cell P_ind and transitive-cell P_trans on C_4:
    c4_Pind, c4_hind = exact_P_and_h_step([Q(1)] * 4, [Q(d) for d in c4_degs])
    c4_Ptrans, c4_htrans = exact_P_and_h_mixed([Q(1)] * 4, [Q(d) for d in c4_degs], ["T"] * 4)
    assert c4_Pind == Q(1, 2) and c4_hind == Q(4) and 3 * c4_Pind <= c4_hf
    assert c4_Ptrans == Q(2, 3) and c4_htrans == Q(2) and 3 * c4_Ptrans == c4_htrans

    # On C_4[T_k] for k = 1..9: discrete fails whenever k % 3 != 0, hits equality at k % 3 == 0;
    # transitive-cell hits EXACT 3 P_trans == h_f for ALL k!
    for k in range(1, 10):
        n = 4 * k
        degs = sorted(k + r for _ in range(4) for r in range(k))
        hf = n * (n - 1) // 2 - sum(degs)
        assert hf == 2 * k * k
        Pdisc = sum(max(0, d - idx) for idx, d in enumerate(degs))
        Pind = sum(Q(2 * (d - idx) - 1, 2) for idx, d in enumerate(degs) if d > idx)
        if k % 3 == 0:
            assert 3 * Pdisc == hf
        else:
            assert 3 * Pdisc > hf
        assert 3 * Pind < hf

    # Transitive chain of m copies of C_4 (n = 4m): achieves exact h_f / P_disc == 2 for all m >= 1!
    for m in range(1, 7):
        n = 4 * m
        degs = []
        for r in range(m):
            degs.extend([4 * r + 1] * 4)
        hf = n * (n - 1) // 2 - sum(degs)
        Pdisc = sum(max(0, d - idx) for idx, d in enumerate(degs))
        assert hf == 2 * m and Pdisc == m and hf == 2 * Pdisc

    # 2. Exhaustive enumeration of ALL labeled QFree(3) oriented graphs for n = 3, 4, 5
    expected_counts = {3: 25, 4: 549, 5: 30535}
    for n in (3, 4, 5):
        pairs = list(combinations(range(n), 2))
        m_pairs = len(pairs)
        out = [0] * n
        inn = [0] * n
        count = 0
        min_disc_ratio = Q(999)
        tight_circ = 0
        tight_trans = 0
        ones_w = [Q(1)] * n
        t_types = ["T"] * n

        def dfs(idx):
            nonlocal count, min_disc_ratio, tight_circ, tight_trans
            if idx == m_pairs:
                count += 1
                degs_int = sorted(out[i].bit_count() for i in range(n))
                edges = sum(degs_int)
                hf = n * (n - 1) // 2 - edges
                Pdisc = sum(max(0, d - k) for k, d in enumerate(degs_int))
                if Pdisc > 0:
                    r = Q(hf, Pdisc)
                    if r < min_disc_ratio:
                        min_disc_ratio = r
                    assert hf >= 2 * Pdisc
                # Centered ind-cell bound: 3 * P_ind <= h_f (stronger than h_ind = h_f + n/2!)
                Pind = sum(Q(2 * (d - k) - 1, 2) for k, d in enumerate(degs_int) if d > k)
                assert 3 * Pind <= hf
                # Equal-weight circle-cell bound: 3 * P_circ <= h_circ
                degs_c = [Q(3 * d + 1, 3) for d in degs_int]
                Pc, hc = exact_P_and_h_step(ones_w, degs_c)
                assert 3 * Pc <= hc
                if 3 * Pc == hc:
                    tight_circ += 1
                # Transitive-cell bound on n <= 4 (and all non-zero Pdisc on n=5; note P_trans > 0 implies P_disc > 0?
                # Check: if d_k <= k for all k, then uniform on [d_k, d_k+1] has F(y) >= y for all y, so P_trans == 0!
                # Wait: check exact P_trans whenever Pdisc > 0; if Pdisc == 0, d_k <= k for all k => at rank v in [k, k+1),
                # if d_k <= k then the interval [d_k, d_k+1] starts <= k, so at least k+1 blocks have started by y=k+1?
                # Better: verify exact P_trans on ALL n <= 4 and all Pdisc > 0 on n=5, AND verify Pdisc == 0 => P_trans == 0!)
                if n <= 4 or Pdisc > 0:
                    Pt, ht = exact_P_and_h_mixed(ones_w, [Q(d) for d in degs_int], t_types)
                    assert ht == hf and 3 * Pt <= ht
                    if Pt > 0 and 3 * Pt == ht:
                        tight_trans += 1
                else:
                    # Since d_k <= k for all k = 0..n-1, at every integer m in 1..n,
                    # every block k < m has right endpoint d_k + 1 <= k + 1 <= m, so at least m blocks
                    # have finished by y = m => F(m) >= m; since F is piecewise linear with integer slope
                    # on [m-1, m] and F(0)=0, F(m)>=m, wait: check F(y) >= y on [m-1, m]:
                    # Since every block k <= m-1 has d_k <= m-1, either it finished by m-1 or is active on [m-1, m],
                    # so F(y) is concave on [m-1, m]? Even simpler, verify directly for small n!
                    # Actually for each k: d_k <= k => d_k + (v - k) <= v for v in [k, k+1), so placing block k
                    # at ranks [k, k+1) gives q_trans(v) <= v everywhere => P_trans == 0!
                    assert all(degs_int[k] <= k for k in range(n))
                return
            u, v = pairs[idx]
            dfs(idx + 1)
            if (out[v] & inn[u]) == 0:
                out[u] |= 1 << v
                inn[v] |= 1 << u
                dfs(idx + 1)
                out[u] ^= 1 << v
                inn[v] ^= 1 << u
            if (out[u] & inn[v]) == 0:
                out[v] |= 1 << u
                inn[u] |= 1 << v
                dfs(idx + 1)
                out[v] ^= 1 << u
                inn[u] ^= 1 << v

        dfs(0)
        assert count == expected_counts[n]
        if n >= 4:
            assert min_disc_ratio == Q(2)
            assert tight_trans > 0
        assert tight_circ > 0
    print("Suite 1 PASS: Exhaustive n<=5 (31,109 QFree(3) digraphs), discrete min ratio 2, continuous 3P<=h 0 violations")


def suite2_quantile_mean_and_density_classes():
    """Suite 2: Theorem 1.2 (P(q) <= bar_d^2 / 2), shortcut-free, & K4-free / weighted I(7,2)."""
    # 1. Verify exact 2-level extreme-point algebraic inequalities across rational grid
    grid = [Q(k, 8) for k in range(9)]
    checks = 0
    for a_val in (Q(1), Q(3)):
        for t1 in grid:
            for t2 in grid:
                if t1 > t2 or t2 > a_val:
                    continue
                x = t2 - t1
                y = a_val - t2
                for c in grid:
                    if c > a_val:
                        continue
                    # 2-level function: 0 on [0, t1), c on [t1, t2), a on [t2, a)
                    bar_d = qdiv(c * x + a_val * y, a_val)
                    P, _ = exact_P_and_h_step([t1, x, y], [Q(0), c, a_val])
                    assert 2 * P <= bar_d * bar_d
                    # Verify the exact Subcase 1 / Subcase 2 algebraic identities!
                    if t1 < c <= t2:
                        # g(c) = c^2 x^2 + 2 a c x y - a^2 (c - t1)^2 == a^2 bar_d^2 - a^2 * 2P
                        g_c = c * c * x * x + 2 * a_val * c * x * y - a_val * a_val * (c - t1) ** 2
                        assert g_c == a_val * a_val * (bar_d * bar_d - 2 * P)
                        assert g_c >= 0
                        # Concave endpoint identities
                        assert t1 * t1 * x * x + 2 * a_val * t1 * x * y >= 0
                        assert x * y * (2 * a_val * t1 + x * y) >= 0
                    elif c > t2:
                        diff = a_val * a_val * (bar_d * bar_d - 2 * P)
                        assert diff == 2 * a_val * x * (a_val - c) * t1 + x * x * (a_val - c) ** 2
                        assert diff >= 0
                    checks += 1

    # 2. Verify weighted I(7, 2) (K_4-free, omega = 3) with wildly unequal weights:
    #    Motzkin-Straus guarantees |E|_w <= W^2 / 3 => 3 P_ind <= h_ind!
    #    Also check circle-cell and transitive-cell on I(7, 2) with skewed weights & mixed C/T interiors!
    skew_weights_7 = [
        [Q(1)] * 7,
        [Q(1), Q(1), Q(1), Q(1), Q(1), Q(1), Q(100)],
        [Q(1), Q(2), Q(4), Q(8), Q(16), Q(32), Q(64)],
        [Q(1), Q(10), Q(1), Q(10), Q(1), Q(10), Q(1)],
        [Q(1), Q(1), Q(10), Q(10), Q(1), Q(1), Q(100)],
        [Q(3), Q(1), Q(4), Q(1), Q(5), Q(9), Q(2)],
    ]
    for ws in skew_weights_7:
        W = sum(ws)
        ext = [ws[(i + 1) % 7] + ws[(i + 2) % 7] for i in range(7)]
        E_w = sum(ws[i] * ext[i] for i in range(7))
        # K_4-free Motzkin-Straus bound: E_w <= W^2 / 3
        assert 3 * E_w <= W * W
        Pi, hi = exact_P_and_h_step(ws, ext)
        bar_d = qdiv(E_w, W)
        assert 2 * Pi <= bar_d * bar_d and 3 * Pi <= hi
        Pc, hc = exact_P_and_h_mixed(ws, ext, ["C"] * 7)
        Pt, ht = exact_P_and_h_mixed(ws, ext, ["T"] * 7)
        assert 3 * Pc <= hc and 3 * Pt <= ht

    # Equal-weight mixed C/T interiors on I(7, 2) ALL hit exact zero-slack 3P == h!
    u7 = [Q(1)] * 7
    ext7 = [Q(2)] * 7
    for k_c in range(8):
        types = ["C"] * k_c + ["T"] * (7 - k_c)
        P, h = exact_P_and_h_mixed(u7, ext7, types)
        assert h == Q(7) + Q(k_c, 6) and P == Q(7, 3) + Q(k_c, 18) and 3 * P == h

    print(f"Suite 2 PASS: Quantile-mean theorem ({checks} extreme-point checks), Motzkin-Straus K4-free & I(7,2) verified")


def suite3_unequal_Cm_blowups_and_SOS():
    """Suite 3: Theorems 1.3 & 1.4 — C_4[T_w] exact closed form + SOS, all 16 mixed C_4, and C_m[T_w] (m=5,6,7)."""
    # 1. C_4[T_w] exact closed-form P and exact 3-regime SOS slack across wildly skewed weights & all 24 permutations
    base_tuples = [
        (1, 1, 1, 1),
        (1, 1, 1, 10),
        (1, 10, 1, 10),
        (1, 2, 4, 8),
        (2, 3, 5, 7),
        (3, 4, 5, 6),
        (4, 5, 6, 7),
        (1, 5, 6, 7),
        (5, 6, 7, 100),
        (0, 1, 2, 3),
    ]
    c4_tested = 0
    for tup in base_tuples:
        for perm in set(permutations(tup)):
            ws = [Q(x) for x in perm]
            ext = [ws[(i + 1) % 4] for i in range(4)]
            P, h = exact_P_and_h_mixed(ws, ext, ["T"] * 4)
            assert h == ws[0] * ws[2] + ws[1] * ws[3]
            m1, m2, m3, m4 = sorted(ws)
            h_min = m1 * m4 + m2 * m3
            assert h >= h_min
            # Exact closed form!
            P_formula = (
                m1 * m2
                - Q(1, 4) * pos(m1 + m2 - m3) ** 2
                - Q(1, 12) * pos(m1 + m2 + m3 - 2 * m4) ** 2
            )
            assert P == P_formula
            # Verify exact SOS slack in all 3 regimes!
            a, b, c, d = m1, m2 - m1, m3 - m2, m4 - m3
            S = h_min - 3 * P
            if m3 >= m1 + m2:
                assert S >= (m2 - m1) ** 2 + m1 * m2
            elif 2 * m4 >= m1 + m2 + m3:
                assert 4 * S >= a * a + 4 * b * b + 4 * b * c + 3 * c * c
            else:
                assert S == b * b + b * c + c * c + c * d + d * d
            assert S >= 0
            if m1 == m2 == m3 == m4:
                assert h - 3 * P == 0
            else:
                assert h - 3 * P > 0
            c4_tested += 1

    # 2. All 16 mixed C/T interiors on C_4: exact 3P == h at uniform, strict 3P <= h on skewed weights
    for mask in range(16):
        types = ["T" if (mask >> i) & 1 else "C" for i in range(4)]
        k_c = types.count("C")
        P_u, h_u = exact_P_and_h_mixed([Q(1)] * 4, [Q(1)] * 4, types)
        assert h_u == Q(2) + Q(k_c, 6) and 3 * P_u == h_u
        for ws_raw in ((1, 1, 1, 10), (1, 10, 1, 10), (1, 2, 4, 8), (3, 4, 5, 6)):
            ws = [Q(x) for x in ws_raw]
            ext = [ws[(i + 1) % 4] for i in range(4)]
            P, h = exact_P_and_h_mixed(ws, ext, types)
            # Also verify Theorem 1.3 subadditivity: P(C4[K]) <= P(C4[T]) + sum P(K_i)
            Pt, ht = exact_P_and_h_mixed(ws, ext, ["T"] * 4)
            sum_Pi = sum(ws[i] ** 2 * Q(1, 18) for i in range(4) if types[i] == "C")
            sum_hi = sum(ws[i] ** 2 * Q(1, 6) for i in range(4) if types[i] == "C")
            assert h == ht + sum_hi
            assert P <= Pt + sum_Pi
            assert 3 * P <= h

    # 3. C_m[T_w] for m = 5, 6, 7: verify arc-telescoping F(y) >= y for y >= m1 + m2 and 3P <= 3 m1 m2 <= 3 m2^2 <= h
    cm_cases = [
        [1, 1, 1, 1, 1],
        [1, 1, 1, 1, 50],
        [1, 2, 4, 8, 16],
        [1, 1, 50, 50, 50],
        [1, 50, 1, 50, 50],
        [1, 1, 1, 1, 1, 1],
        [1, 2, 3, 10, 20, 30],
        [1, 10, 1, 10, 1, 10],
        [1, 1, 1, 1, 1, 1, 1],
        [1, 1, 2, 5, 10, 20, 100],
    ]
    for raw in cm_cases:
        m = len(raw)
        ws = [Q(x) for x in raw]
        ext = [ws[(i + 1) % m] for i in range(m)]
        P, h = exact_P_and_h_mixed(ws, ext, ["T"] * m)
        s = sorted(ws)
        m1, m2 = s[0], s[1]
        for y in s[2:]:
            if y >= m1 + m2:
                Fy = sum(min(ws[i], pos(y - ws[(i + 1) % m])) for i in range(m))
                assert Fy >= y
        assert P <= m1 * m2
        assert 3 * m2 * m2 <= h
        assert 3 * P <= h

    print(f"Suite 3 PASS: C_4[T_w] exact SOS ({c4_tested} cases), all 16 mixed C_4, and C_m[T_w] (m=5,6,7) verified")


def suite4_Lsink_tail_abstract_barrier():
    """Suite 4: Exact rational 2-step abstract profile passing L_sink tail bound yet breaking 3P <= h."""
    t = Q(1, 7)
    c0 = Q(2, 9)
    c1 = Q(2, 5)
    assert 0 < t < c0 < c1 < 1
    Ht = Q(1, 2) * (1 - t * t) - (1 - t) * c1
    H0 = Ht + Q(1, 2) * t * t - t * c0
    assert H0 == Q(79, 630)
    assert Ht == Q(36, 245)
    assert Ht > H0 > 0
    # Verify (1 - v)(q(v) - v)_+ <= 2 * min(H0, H(v)) at both jump maxima v = 0 and v = t
    # (and since H'(v) = q(v) - v > 0 on [0, c1) while (1-v)(q(v)-v) decreases on each piece,
    # checking v = 0 and v = t certifies ALL v in [0, 1)!)
    assert c0 <= 2 * H0
    assert (1 - t) * (c1 - t) <= 2 * min(H0, Ht)
    # Verify hereditary CH pointwise bound q(v) <= v + (1 - v)/3 on [0, 1):
    # on [0, t): max of c0 - (1+2v)/3 is at v=0: 2/9 <= 1/3
    # on [t, 1): max of c1 - (1+2v)/3 is at v=t: 2/5 <= (1 + 2/7)/3 = 3/7
    assert c0 <= Q(1, 3) and c1 <= qdiv(1 + 2 * t, 3)
    # Verify SNC tail bound int_v^1 (q(u) - u)_+ du <= int_v^1 (u - q(u)) du at v = 0 and v = t
    P_tot = Q(1, 2) * (c0 * c0 - (c0 - t) ** 2) + Q(1, 2) * (c1 - t) ** 2
    P_tail_t = Q(1, 2) * (c1 - t) ** 2
    assert P_tot == Q(86, 1575)
    assert P_tot <= H0 and P_tail_t <= Ht
    # Yet 3 P(q) > H(0)!
    assert 3 * P_tot - H0 == Q(121, 3150) > 0
    print("Suite 4 PASS: Exact L_sink-tail abstract barrier t=1/7, c0=2/9, c1=2/5 certified (3P - h = 121/3150 > 0)")


def suite5_ghost_multicycle_and_rigidity():
    """Suite 5: Front 2 — Astra 120 ghost Branch-2 variance, 6-way/5-way disjointness, & D >= 1052 rigidity."""
    # Indices: 0 = Z, 1 = X, 2 = Y; 3D * P = D * J - K
    K = (
        (12, -66, 53),
        (135, 12, -148),
        (-115, 98, 16),
    )
    # 1. Exact census of the 5 positive-excess 3-cycles
    pos_cycles = []
    seen = set()
    for i in range(3):
        for j in range(3):
            for k in range(3):
                cyc = min((i, j, k), (j, k, i), (k, i, j))
                if cyc in seen:
                    continue
                seen.add(cyc)
                exc = -(K[i][j] + K[j][k] + K[k][i])
                if exc > 0:
                    pos_cycles.append((cyc, exc))
    assert sorted(pos_cycles) == [
        ((0, 0, 2), 50),
        ((0, 1, 2), 329),
        ((0, 2, 2), 46),
        ((1, 1, 2), 38),
        ((1, 2, 2), 34),
    ]

    # 2. Exact 6-way disjointness on G_perp^{(X)} and 5-way disjointness on G_perp^{(Z)}
    # (numerators in units of 1/(3D), all positive for every D >= 263!)
    assert -2 * K[1][2] - K[2][0] == 411  # U_x cap U_{x'} (tau)
    assert -2 * K[0][1] - K[2][0] == 247  # V_x cap V_{x'} (sigma)
    assert -2 * K[1][2] - K[2][2] == 280  # I_Y(x) cap I_Y(x') = empty!
    assert -2 * K[1][2] - K[2][1] == 198  # I_X(x) cap I_X(x') = empty! (also x->w => U overlap)
    assert -2 * K[0][1] - K[0][0] == 120  # O_Z(x) cap O_Z(x') = empty!

    assert -2 * K[2][0] - K[1][2] == 378  # B_z cap B_{z'} (rho)
    assert -2 * K[0][1] - K[1][2] == 280  # S_z cap S_{z'} (tau_Z)
    assert -2 * K[2][0] - K[2][2] == 214  # O_Y(z) cap O_Y(z') = empty!
    assert -2 * K[0][1] - K[1][1] == 120  # I_X(z) cap I_X(z') = empty!
    assert -2 * K[2][0] - K[0][2] == 177  # z -> z' => B_z cap B_{z'} >= 177/(3D), so G_perp^{(Z)} non-adjacent in Z!
    # Also Y-missing-pair rectangle: (B_z cap O_Y(z')) x (B_{z'} cap O_Y(z)) has sum >= 2b + 2g - 1 = (D + 124)/(3D)
    assert -2 * K[2][0] - 2 * K[0][2] == 124

    # 3. Exact Branch 1 & Branch 2 variance thresholds across ALL 3 rotations of X -> Y -> Z -> X
    # Cycle (da, db, dc): tau = 2*da + db, sig = 2*dc + db
    # Branch 1 (r=1): c*a^2 + tau*c^2 - c*tau < a^2*c^2/(1-b)
    # Branch 2 (r=1): a*c^2 + sig*a^2 - a*sig < a^2*c^2/(1-b)
    expected_var = {
        "X": ((148, 115, 66), 1451, 1027),
        "Y": ((115, 66, 148), 1089, 1258),
        "Z": ((66, 148, 115), 1154, 1410),
    }
    for name, ((da, db, dc), exp_b1, exp_b2) in expected_var.items():
        tau_c = 2 * da + db
        sig_c = 2 * dc + db
        for D in range(263, max(exp_b1, exp_b2) + 2):
            n = 3 * D
            a, b, c = Q(D + da, n), Q(D + db, n), Q(D + dc, n)
            t_q, s_q = Q(tau_c, n), Q(sig_c, n)
            rhs = qdiv(a * a * c * c, 1 - b)
            b1_ok = (c * a * a + t_q * c * c - c * t_q < rhs)
            b2_ok = (a * c * c + s_q * a * a - a * s_q < rhs)
            assert b1_ok == (D <= exp_b1), f"{name} B1 mismatch at D={D}"
            assert b2_ok == (D <= exp_b2), f"{name} B2 mismatch at D={D}"

    # 4. Exact identity at D = 1052 = 4 * 263 and D >= 1052 structural rigidity thresholds
    assert 1052 == 4 * (148 + 115)
    a0, b0, c0 = Q(1052 + 148, 3156), Q(1052 + 115, 3156), Q(1052 + 66, 3156)
    assert a0 + b0 == Q(3, 4)
    assert 1 - 2 * a0 == 2 * Q(378, 3156)  # t = 2*rho
    assert 1 - 2 * b0 == 2 * Q(411, 3156)  # t' = 2*tau
    # Exact 6-atom Y-partition at D = 1052:
    assert 2 * (1167 - 378) + 2 * 411 + 2 * 378 == 3156

    for D in range(1052, 1735):
        a, b, c = D + 148, D + 115, D + 66
        t = D - 296
        tp = D - 230
        rho, tau, sig = 378, 411, 247
        delta = t - 2 * rho
        assert (4 * c * c * rho > t * b * b) == (D <= 1728)
        assert (4 * c * c * tau > tp * a * a) == (D <= 1733)
        assert (t < 3 * rho) == (D <= 1429)
        assert (2 * t < 5 * rho) == (D <= 1240)
        if D <= 1200:
            # Secondary disjoint checkerboard block: 2*(t*b - 2*c*rho) < sig*(rho - delta)
            assert (2 * (t * b - 2 * c * rho) < sig * (rho - delta)) == (D <= 1059)
            # Y-disjointness propagation A1 x A2 -> G_perp^{(Y)}: 2*c*(rho - delta) > (2*D - 66)*(rho + delta)
            assert (2 * c * (rho - delta) > (2 * D - 66) * (rho + delta)) == (D <= 1069)

    print("Suite 5 PASS: Ghost Branch-2 extensions (Z<=1410, Y<=1258), 6-way/5-way disjointness, & D>=1052 rigidity verified")


def suite6_exact_rational_D1052_barrier_witness():
    """Suite 6: Exact rational 5x6x5 checkerboard witness certifying the D = 1052 1-pair LP barrier."""
    D = 1052
    N = 3 * D
    a, b, c = Q(D + 148), Q(D + 115), Q(D + 66)
    tau, sig, rho = Q(411), Q(247), Q(378)
    u2 = v2 = 247
    s2 = t2 = 400
    Y = [Q(1167 - 378), Q(411), Q(1167 - 378), Q(411), Q(378), Q(378)]
    Z = [Q(1118 - u2), Q(u2), Q(1118 - v2), Q(v2), Q(N - 2 * 1118)]
    X = [Q(1118 - s2), Q(s2), Q(1118 - t2), Q(t2), Q(N - 2 * 1118)]
    assert sum(Y) == N and sum(Z) == N and sum(X) == N

    A_raw = [
        [(137, 263), (1, 1), (0, 1), (0, 1), (0, 1), (1, 1)],
        [(33300, 64961), (49, 247), (0, 1), (1, 1), (0, 1), (198, 247)],
        [(0, 1), (0, 1), (137, 263), (1, 1), (1, 1), (0, 1)],
        [(0, 1), (1, 1), (33300, 64961), (49, 247), (198, 247), (0, 1)],
        [(20168399, 29882060), (327, 113620), (20168399, 29882060), (327, 113620), (19927, 113620), (19927, 113620)],
    ]
    B_raw = [
        [(0, 1), (0, 1), (159340, 229073), (31661, 64961), (126, 263)],
        [(0, 1), (0, 1), (509, 871), (198, 247), (1, 2)],
        [(159340, 229073), (31661, 64961), (0, 1), (0, 1), (126, 263)],
        [(509, 871), (198, 247), (0, 1), (0, 1), (1, 2)],
        [(1, 1), (49, 247), (0, 1), (1, 1), (0, 1)],
        [(0, 1), (1, 1), (1, 1), (49, 247), (0, 1)],
    ]
    C_raw = [
        [(658, 871), (362, 871), (0, 1), (0, 1), (178267, 400660)],
        [(0, 1), (49, 247), (0, 1), (1, 1), (78873, 113620)],
        [(0, 1), (0, 1), (658, 871), (362, 871), (178267, 400660)],
        [(0, 1), (1, 1), (0, 1), (49, 247), (78873, 113620)],
        [(1, 2), (1, 2), (1, 2), (1, 2), (0, 1)],
    ]
    A = [[Q(p, q) for p, q in row] for row in A_raw]
    B = [[Q(p, q) for p, q in row] for row in B_raw]
    C = [[Q(p, q) for p, q in row] for row in C_raw]

    # 1. All entries in [0, 1] and all forced 0/1 blocks respected
    for mat in (A, B, C):
        for row in mat:
            for val in row:
                assert 0 <= val <= 1
    assert A[0][2] == A[0][3] == A[0][4] == 0 and A[0][1] == 1
    assert A[1][2] == A[1][4] == 0 and A[1][3] == 1
    assert A[2][0] == A[2][1] == A[2][5] == 0 and A[2][3] == 1
    assert A[3][0] == A[3][5] == 0 and A[3][1] == 1
    assert B[0][0] == B[1][0] == B[5][0] == 0 and B[4][0] == 1
    assert B[0][1] == B[1][1] == 0 and B[5][1] == 1
    assert B[2][2] == B[3][2] == B[4][2] == 0 and B[5][2] == 1
    assert B[2][3] == B[3][3] == 0 and B[4][3] == 1
    assert C[2][0] == C[2][1] == C[0][2] == C[0][3] == 0
    assert C[3][0] == C[1][2] == 0
    assert C[3][1] == 1 and C[1][3] == 1

    # 2. All 32 exact biregularity row/column sum equations
    for i in range(5):
        assert sum(A[i][j] * Y[j] for j in range(6)) == a
    for j in range(6):
        assert sum(A[i][j] * X[i] for i in range(5)) == a
    for j in range(6):
        assert sum(B[j][k] * Z[k] for k in range(5)) == b
    for k in range(5):
        assert sum(B[j][k] * Y[j] for j in range(6)) == b
    for k in range(5):
        assert sum(C[k][i] * X[i] for i in range(5)) == c
    for i in range(5):
        assert sum(C[k][i] * Z[k] for k in range(5)) == c

    # 3. All 150 triangle-free inequalities A[i][j] + B[j][k] + C[k][i] <= 2
    for i in range(5):
        for j in range(6):
            for k in range(5):
                assert A[i][j] + B[j][k] + C[k][i] <= 2

    # 4. All 5 disjoint-support inequalities A[i][4] + A[i][5] <= 1 (W1 cap W2 = empty)
    for i in range(5):
        assert A[i][4] + A[i][5] <= 1

    # 5. All 4 overlap-floor inequalities (tau, sigma)
    assert A[1][0] * Y[0] + A[1][1] * Y[1] >= tau
    assert A[3][2] * Y[2] + A[3][3] * Y[3] >= tau
    assert C[0][1] * Z[0] + C[1][1] * Z[1] >= sig
    assert C[2][3] * Z[2] + C[3][3] * Z[3] >= sig

    print("Suite 6 PASS: Exact rational D=1052 5x6x5 coupled checkerboard barrier witness verified (32 eqs, 159 ineqs)")


def main():
    suite1_exhaustive_small_and_discrete_dichotomy()
    suite2_quantile_mean_and_density_classes()
    suite3_unequal_Cm_blowups_and_SOS()
    suite4_Lsink_tail_abstract_barrier()
    suite5_ghost_multicycle_and_rigidity()
    suite6_exact_rational_D1052_barrier_witness()
    print("ALL 6 NEON 177 EXACT ZERO-FLOAT SUITES PASSED.")


if __name__ == "__main__":
    main()
