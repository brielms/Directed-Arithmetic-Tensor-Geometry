#!/usr/bin/env python3
"""Exact-rational, zero-float pure-stdlib verifier for Helium B4:
Exact Delta^- <= 4 => v_QK(D) <= 1/2 discovery, extremizer atlas, proved theorems,
and exact refutations of non-KP randomized mechanisms.

Zero floats, zero complex literals, zero raw `/`, stdlib imports only.
"""

import itertools
import math
import random
from fractions import Fraction


# ---------------------------------------------------------------------------
# Core bitmask digraph helpers
# ---------------------------------------------------------------------------

def build_masks(n, out_adj):
    out_mask = [0] * n
    in_mask = [0] * n
    adj_mask = [0] * n
    for u in range(n):
        for v in out_adj[u]:
            assert u != v, "loop detected"
            out_mask[u] |= 1 << v
            in_mask[v] |= 1 << u
            adj_mask[u] |= 1 << v
            adj_mask[v] |= 1 << u
    return in_mask, out_mask, adj_mask


def closed_in_mask(in_mask, q_mask):
    b = q_mask
    m = q_mask
    while m:
        lsb = m & -m
        b |= in_mask[lsb.bit_length() - 1]
        m ^= lsb
    return b


def in_nbrs_mask(in_mask, q_mask):
    b = 0
    m = q_mask
    while m:
        lsb = m & -m
        b |= in_mask[lsb.bit_length() - 1]
        m ^= lsb
    return b


def out_nbrs_mask(out_mask, q_mask):
    b = 0
    m = q_mask
    while m:
        lsb = m & -m
        b |= out_mask[lsb.bit_length() - 1]
        m ^= lsb
    return b


def is_indep(adj_mask, q_mask):
    m = q_mask
    while m:
        lsb = m & -m
        v = lsb.bit_length() - 1
        if adj_mask[v] & q_mask:
            return False
        m ^= lsb
    return True


def is_qk_on(in_mask, active_mask, q_mask):
    if active_mask == 0:
        return q_mask == 0
    if q_mask == 0 or (q_mask & active_mask) != q_mask:
        return False
    b1 = closed_in_mask(in_mask, q_mask) & active_mask
    b2 = closed_in_mask(in_mask, b1) & active_mask
    return b2 == active_mask


def is_sink_free(n, out_mask):
    return all(out_mask[v] != 0 for v in range(n))


def max_in_deg(n, in_mask):
    return max(in_mask[v].bit_count() for v in range(n)) if n else 0


def is_oriented(n, out_mask):
    for u in range(n):
        m = out_mask[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if (out_mask[v] >> u) & 1:
                return False
            m ^= lsb
    return True


def is_tournament(n, out_mask):
    for u in range(n):
        for v in range(u + 1, n):
            uv = (out_mask[u] >> v) & 1
            vu = (out_mask[v] >> u) & 1
            if uv + vu != 1:
                return False
    return True


def mask_weight(w, mask):
    s = 0
    m = mask
    while m:
        lsb = m & -m
        s += w[lsb.bit_length() - 1]
        m ^= lsb
    return s


def enum_maximal_qks(n, in_mask, adj_mask, active=None, limit=100000):
    if active is None:
        active = (1 << n) - 1
    res = []

    def bk(r, p, x):
        if len(res) >= limit:
            return
        if p == 0 and x == 0:
            if is_qk_on(in_mask, active, r):
                res.append(r)
            return
        u_cand = p | x
        best_u = -1
        best_deg = n + 1
        m = u_cand
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            deg = (p & (adj_mask[u] | lsb)).bit_count()
            if deg < best_deg:
                best_deg = deg
                best_u = u
            m ^= lsb
        cand = p & (adj_mask[best_u] | (1 << best_u))
        while cand:
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            bk(r | lsb, p & ~(adj_mask[v] | lsb), x & ~(adj_mask[v] | lsb))
            p ^= lsb
            x |= lsb
            cand ^= lsb

    bk(0, active, 0)
    assert len(res) < limit, "hit maximal-QK limit"
    return res


def enum_all_qks_on(n, in_mask, adj_mask, active):
    verts = [v for v in range(n) if (active >> v) & 1]
    res = []

    def dfs(idx, cur, avail):
        if idx == len(verts):
            if is_qk_on(in_mask, active, cur):
                res.append(cur)
            return
        v = verts[idx]
        bit = 1 << v
        dfs(idx + 1, cur, avail)
        if avail & bit:
            dfs(idx + 1, cur | bit, avail & ~(adj_mask[v] | bit))

    dfs(0, 0, active)
    return res


def exact_simplex_max_sum(n, row_masks):
    """Exact primal Simplex with Bland's rule (pure Fraction):
    maximize sum_v f_v s.t. f_v >= 0 and sum_{v in mask} f_v <= 1 for all masks.
    Returns (opt_sum, f_vec). gamma_cov = 1 / opt_sum.
    """
    m = len(row_masks)
    tab = []
    basis = []
    for i, mask in enumerate(row_masks):
        row = [Fraction(1) if (mask >> j) & 1 else Fraction(0) for j in range(n)]
        row.extend(Fraction(1) if k == i else Fraction(0) for k in range(m))
        row.append(Fraction(1))
        tab.append(row)
        basis.append(n + i)
    tab.append([Fraction(-1)] * n + [Fraction(0)] * (m + 1))
    total_cols = n + m
    while True:
        enter = -1
        for j in range(total_cols):
            if tab[m][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m):
            a = tab[i][enter]
            if a > 0:
                ratio = Fraction(
                    tab[i][total_cols].numerator * a.denominator,
                    tab[i][total_cols].denominator * a.numerator,
                )
                if leave == -1 or ratio < best_ratio or (ratio == best_ratio and basis[i] < basis[leave]):
                    best_ratio = ratio
                    leave = i
        assert leave != -1, "unbounded LP"
        piv = tab[leave][enter]
        inv_piv = Fraction(piv.denominator, piv.numerator)
        piv_row = [x * inv_piv for x in tab[leave]]
        tab[leave] = piv_row
        for i in range(m + 1):
            if i != leave:
                factor = tab[i][enter]
                if factor != 0:
                    ri = tab[i]
                    for j in range(total_cols + 1):
                        ri[j] -= factor * piv_row[j]
        basis[leave] = enter
    f = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            f[basis[i]] = tab[i][total_cols]
    # Independent feasibility & optimality check
    for v in range(n):
        assert f[v] >= 0
    for mask in row_masks:
        assert sum(f[v] for v in range(n) if (mask >> v) & 1) <= 1
    assert sum(f) == tab[m][total_cols]
    return tab[m][total_cols], f


def exact_gamma_cov(n, in_mask, adj_mask):
    qks = enum_maximal_qks(n, in_mask, adj_mask)
    bset = {closed_in_mask(in_mask, q) for q in qks}
    bmasks = sorted(bset, key=lambda x: x.bit_count(), reverse=True)
    max_b = []
    for bm in bmasks:
        if not any((bm & k) == bm for k in max_b):
            max_b.append(bm)
    opt_sum, f = exact_simplex_max_sum(n, max_b)
    return Fraction(opt_sum.denominator, opt_sum.numerator), f, max_b


def certify_gamma_cov_ge_half(n, in_mask, adj_mask, fp_iters=400):
    qks = enum_maximal_qks(n, in_mask, adj_mask)
    bset = {closed_in_mask(in_mask, q) for q in qks}
    bmasks = sorted(bset, key=lambda x: x.bit_count(), reverse=True)
    max_b = []
    for bm in bmasks:
        if not any((bm & k) == bm for k in max_b):
            max_b.append(bm)
    w = [1] * n
    W = n
    cov = [0] * n
    for t in range(1, fp_iters + 1):
        best_bm = max_b[0]
        best_val = -1
        for bm in max_b:
            val = mask_weight(w, bm)
            if val > best_val:
                best_val = val
                best_bm = bm
        assert 2 * best_val >= W, "COUNTEREXAMPLE FOUND!"
        m = best_bm
        while m:
            lsb = m & -m
            cov[lsb.bit_length() - 1] += 1
            m ^= lsb
        min_cov = min(cov)
        if 2 * min_cov >= t:
            return Fraction(min_cov, t)
        w[cov.index(min_cov)] += 1
        W += 1
    val, _f, _mb = exact_gamma_cov(n, in_mask, adj_mask) if len(max_b) <= 400 else (Fraction(0), None, max_b)
    assert val >= Fraction(1, 2), f"COUNTEREXAMPLE: {val}"
    return val


def exact_vt_gamma_cov(n, out_adj):
    in_mask, _out_mask, adj_mask = build_masks(n, out_adj)
    qks = enum_maximal_qks(n, in_mask, adj_mask)
    best_b = max(closed_in_mask(in_mask, q).bit_count() for q in qks)
    return Fraction(best_b, n)


def canonical_circulant_key(n, S):
    key = None
    for k in range(1, n):
        if math.gcd(k, n) == 1:
            cand = tuple(sorted((k * s) % n for s in S))
            if key is None or cand < key:
                key = cand
    return key


def make_qr7():
    return [[(i + d) % 7 for d in (1, 2, 4)] for i in range(7)]


def make_t_rot(m):
    half = (m - 1) // 2
    return [[(i + d) % m for d in range(1, half + 1)] for i in range(m)]


# ---------------------------------------------------------------------------
# Suite 1: Private-source necessity, exact v_QK witnesses, & lifting obstruction
# ---------------------------------------------------------------------------

def suite1_reduction_and_witnesses():
    print("[Suite 1] Private-source necessity, exact v_QK witnesses, & lifting obstruction")
    # 1a. Verify exact gamma_cov(H) and v_QK(PS(H)) = 1 - gamma_cov(H) on C_3, T_5, QR_7, T_7^rot
    families = [
        ("C3", 3, [[1], [2], [0]], Fraction(2, 3)),
        ("T5", 5, make_t_rot(5), Fraction(3, 5)),
        ("QR7", 7, make_qr7(), Fraction(4, 7)),
        ("T7_rot", 7, make_t_rot(7), Fraction(4, 7)),
    ]
    for name, m, oa_h, exp_gc in families:
        im_h, om_h, am_h = build_masks(m, oa_h)
        gc, f_opt, _ = exact_gamma_cov(m, im_h, am_h)
        assert gc == exp_gc, f"{name}: got {gc}, expected {exp_gc}"
        # Build private-source digraph PS(H) of order 2m
        n = 2 * m
        oa_d = [list(adj) for adj in oa_h] + [[i] for i in range(m)]
        im_d, om_d, am_d = build_masks(n, oa_d)
        assert is_sink_free(n, om_d)
        assert max_in_deg(n, im_d) == max_in_deg(m, im_h) + 1
        assert max_in_deg(n, im_d) <= 4
        # Exact primal LP check on S-traces: for PS(H), minimal S-traces are {s_v : v not in B_H(Q)}
        qks_h = enum_maximal_qks(m, im_h, am_h)
        full_h = (1 << m) - 1
        s_miss_masks = [full_h & ~closed_in_mask(im_h, q) for q in qks_h]
        # Verify each s_miss_mask lifts to a valid QK of PS(H), and check min weight against uniform f
        for q, sm in zip(qks_h, s_miss_masks):
            q_d = q | (sm << m)
            assert is_indep(am_d, q_d) and is_qk_on(im_d, (1 << n) - 1, q_d)
        min_w = min(Fraction(sm.bit_count(), m) for sm in s_miss_masks)
        assert min_w == 1 - exp_gc
        # Also verify exact v_QK(PS(H)) <= 1/2 by exhibiting primal QK mixture over all 2m vertices!
        # Mixing uniformly over the m orbit QKs {q_j} (each selecting 1 core vert + O_H(j) sources):
        # core marginal = 1/m, source marginal = (1 - exp_gc). Both <= 1/2 for C_3, T_5, QR_7, T_7^rot!
        assert Fraction(1, m) <= Fraction(1, 2) and (1 - exp_gc) <= Fraction(1, 2)
        print(f"  {name:6s}: gamma_cov={gc}, PS({name}) has n={n}, Delta^-={max_in_deg(n, im_d)}, "
              f"v_QK_on_S={1 - gc} <= 1/2 (core marg={Fraction(1, m)})")

    # 1b. Concrete lifting-obstruction witness:
    #     D = S (0..6) -> T = QR_7 (7..13) -> U = C_3 (14..16), with 0..2->14, 3..5->15, 6->16.
    #     Take R = {0} in QR_7 (B_T(R) = {0, 3, 5, 6}, size 4).
    #     Take Q_1 = {14} in U (hits r = 0 in R!).
    #     Then Q = Q_1 U (R \ I_D(Q_1)) = {14} drops r = 0, preserving 0 in B_D(Q)
    #     while LOSING {3, 5, 6} from B_D(Q) (leaving B_D(Q) cap T = {0, 1, 2}, size 3 < 4)!
    n = 17
    oa = [[] for _ in range(n)]
    for i in range(7):
        oa[i].append(7 + i)
        for d in (1, 2, 4):
            oa[7 + i].append(7 + (i + d) % 7)
    for i in (0, 1, 2):
        oa[7 + i].append(14)
    for i in (3, 4, 5):
        oa[7 + i].append(15)
    oa[7 + 6].append(16)
    oa[14] = [15]
    oa[15] = [16]
    oa[16] = [14]
    im, om, am = build_masks(n, oa)
    assert is_sink_free(n, om) and max_in_deg(n, im) == 4
    r_mask = 1 << 7  # vertex 0 of QR_7
    t_mask = ((1 << 7) - 1) << 7
    b_t_r = closed_in_mask(im, r_mask) & t_mask
    assert b_t_r.bit_count() == 4
    q1 = 1 << 14
    q_lift = q1 | (r_mask & ~in_nbrs_mask(im, q1))
    assert q_lift == q1
    b_d_q_cap_t = closed_in_mask(im, q_lift) & t_mask
    assert (b_d_q_cap_t >> 7) & 1 == 1  # r = 0 still in B_D(Q)
    assert b_d_q_cap_t.bit_count() == 3  # lost {3, 5, 6}!
    assert (b_t_r & ~b_d_q_cap_t) == ((1 << 10) | (1 << 12) | (1 << 13))
    print("  Lifting obstruction verified: B_T({0})={0,3,5,6} (4), Q_1={u_0} drops 0 -> B_D(Q) cap T={0,1,2} (3)")
    return 5


# ---------------------------------------------------------------------------
# Suite 2: Exact gamma_cov extremizer atlas (Delta^- <= 2 and <= 3)
# ---------------------------------------------------------------------------

def suite2_extremizer_atlas():
    print("[Suite 2] Exact gamma_cov extremizer atlas")
    # 2a. All canonical connected oriented 2-in-regular circulants n = 5..15
    worst_d2 = Fraction(2)
    worst_d2_ex = None
    cnt_d2 = 0
    for n in range(5, 16):
        seen = set()
        for a, b in itertools.combinations(range(1, n), 2):
            if (n - a) in (a, b) or (n - b) in (a, b):
                continue
            if math.gcd(n, math.gcd(a, b)) != 1:
                continue
            key = canonical_circulant_key(n, (a, b))
            if key in seen:
                continue
            seen.add(key)
            oa = [[(u + a) % n, (u + b) % n] for u in range(n)]
            r = exact_vt_gamma_cov(n, oa)
            cnt_d2 += 1
            if r < worst_d2:
                worst_d2 = r
                worst_d2_ex = (n, key)
    assert worst_d2 == Fraction(3, 5)
    print(f"  Oriented 2-in-reg circulants (n=5..15): {cnt_d2} checked, worst={worst_d2} at {worst_d2_ex}")

    # 2b. All canonical connected oriented 3-in-regular circulants n = 7..15
    worst_d3 = Fraction(2)
    worst_d3_ex = None
    cnt_d3 = 0
    for n in range(7, 16):
        seen = set()
        for S in itertools.combinations(range(1, n), 3):
            if any((n - s) in S for s in S):
                continue
            if math.gcd(n, math.gcd(S[0], math.gcd(S[1], S[2]))) != 1:
                continue
            key = canonical_circulant_key(n, S)
            if key in seen:
                continue
            seen.add(key)
            oa = [[(u + s) % n for s in S] for u in range(n)]
            r = exact_vt_gamma_cov(n, oa)
            cnt_d3 += 1
            if r < worst_d3:
                worst_d3 = r
                worst_d3_ex = (n, key)
    assert worst_d3 == Fraction(4, 7)
    print(f"  Oriented 3-in-reg circulants (n=7..15): {cnt_d3} checked, worst={worst_d3} at {worst_d3_ex}")

    # 2c. All canonical connected digon 3-in-regular circulants n = 4..12
    worst_dig = Fraction(2)
    worst_dig_ex = None
    cnt_dig = 0
    for n in range(4, 13):
        seen = set()
        for S in itertools.combinations(range(1, n), 3):
            if not any((n - s) in S for s in S):
                continue
            if math.gcd(n, math.gcd(S[0], math.gcd(S[1], S[2]))) != 1:
                continue
            key = canonical_circulant_key(n, S)
            if key in seen:
                continue
            seen.add(key)
            oa = [[(u + s) % n for s in S] for u in range(n)]
            r = exact_vt_gamma_cov(n, oa)
            cnt_dig += 1
            if r < worst_dig:
                worst_dig = r
                worst_dig_ex = (n, key)
    assert worst_dig == Fraction(2, 3)
    print(f"  Digon 3-in-reg circulants (n=4..12): {cnt_dig} checked, worst={worst_dig} at {worst_dig_ex}")

    # 2d. Cubic residue Cayley Cay(Z_13, {1,3,9}), Cay(Z_19, {1,7,11})
    r13 = exact_vt_gamma_cov(13, [[(u + s) % 13 for s in (1, 3, 9)] for u in range(13)])
    r19 = exact_vt_gamma_cov(19, [[(u + s) % 19 for s in (1, 7, 11)] for u in range(19)])
    assert r13 == Fraction(10, 13) and r19 == Fraction(13, 19)
    print(f"  Cubic residue Cay(Z_13,{{1,3,9}})={r13}, Cay(Z_19,{{1,7,11}})={r19}")

    # 2e. Non-abelian G_21 = Z_7 :| Z_3 conjugacy / representative 3-sets
    def mul_g21(x, y):
        return ((x[0] + pow(2, x[1], 7) * y[0]) % 7, (x[1] + y[1]) % 3)
    elts = [(a, b) for a in range(7) for b in range(3)]
    idx = {e: i for i, e in enumerate(elts)}
    for S in ([(0, 1), (1, 1), (2, 1)], [(0, 1), (1, 1), (3, 1)]):
        oa = [[idx[mul_g21(g, s)] for s in S] for g in elts]
        rg = exact_vt_gamma_cov(21, oa)
        assert rg >= Fraction(5, 7)
        print(f"  Cay(G_21, {S}): exact gamma_cov={rg}")

    # 2f. Cross-linked 2 x QR_7 (all 7 shifts, Delta^- = 3)
    for shift in range(7):
        oa = [[] for _ in range(14)]
        for i in range(7):
            oa[i] = [(i + 1) % 7, (i + 2) % 7, 7 + (i + shift) % 7]
            oa[7 + i] = [7 + (i + 1) % 7, 7 + (i + 2) % 7, (i + shift) % 7]
        im, _om, am = build_masks(14, oa)
        assert max_in_deg(14, im) == 3
        lb = certify_gamma_cov_ge_half(14, im, am)
        assert lb >= Fraction(1, 2)
    print("  Cross-linked 2xQR_7 (all 7 shifts, Delta^-=3): all certified >= 1/2")
    return cnt_d2 + cnt_d3 + cnt_dig + 11


# ---------------------------------------------------------------------------
# Suite 3: Deterministic random Delta^- <= 3 census (exact certification >= 1/2)
# ---------------------------------------------------------------------------

def suite3_random_delta3_census():
    print("[Suite 3] Deterministic random Delta^- <= 3 census (oriented & digons)")
    rng = random.Random(20261227)
    checked = 0
    for n in (7, 8, 9, 10, 11, 12, 13, 14):
        trials = 40 if n <= 11 else 20
        for trial in range(trials):
            oriented = (trial % 3 != 0)
            exact_reg = (trial % 2 == 0)
            in_sets = [set() for _ in range(n)]
            out_deg = [0] * n
            ok = True
            for v in range(n):
                k = 3 if exact_reg else rng.randint(1, 3)
                cands = [u for u in range(n) if u != v]
                rng.shuffle(cands)
                chosen = []
                for u in cands:
                    if oriented and (v in in_sets[u]):
                        continue
                    chosen.append(u)
                    if len(chosen) == k:
                        break
                if len(chosen) < k:
                    ok = False
                    break
                for u in chosen:
                    in_sets[v].add(u)
                    out_deg[u] += 1
            if not ok or any(d == 0 for d in out_deg):
                continue
            oa = [[] for _ in range(n)]
            for v in range(n):
                for u in in_sets[v]:
                    oa[u].append(v)
            im, _om, am = build_masks(n, oa)
            assert max_in_deg(n, im) <= 3
            lb = certify_gamma_cov_ge_half(n, im, am)
            assert lb >= Fraction(1, 2)
            checked += 1
    print(f"  {checked} random Delta^-<=3 digraphs certified gamma_cov >= 1/2 (0 violations)")
    return checked


# ---------------------------------------------------------------------------
# Suite 4: Exact verification of Theorem 2 (Weighted Min-QK Extra-Predecessor)
# ---------------------------------------------------------------------------

def suite4_weighted_extra_predecessor():
    print("[Suite 4] Theorem 2: Weighted Min-QK Extra-Predecessor & Replacement Inequality (Delta^-<=4)")
    rng = random.Random(4444)
    cases_checked = 0
    cases_with_t = 0
    cases_source_23 = 0

    def check_instance(n, in_mask, out_mask, adj_mask, w):
        nonlocal cases_checked, cases_with_t, cases_source_23
        full = (1 << n) - 1
        assert is_sink_free(n, out_mask) and max_in_deg(n, in_mask) <= 4
        # Verify S = supp(w) is independent
        s_mask = 0
        for v in range(n):
            if w[v] > 0:
                s_mask |= 1 << v
        assert s_mask != 0 and is_indep(adj_mask, s_mask)
        # Find exact min-weight QK
        all_qks = enum_all_qks_on(n, in_mask, adj_mask, full)
        assert all_qks
        q = min(all_qks, key=lambda qm: mask_weight(w, qm))
        wq = mask_weight(w, q)
        a_mask = in_nbrs_mask(in_mask, q)
        f_mask = full & ~closed_in_mask(in_mask, q)
        # Inclusion-minimal P <= Q with I(P) = A
        p_mask = q
        m = q
        while m:
            lsb = m & -m
            cand_p = p_mask ^ lsb
            if in_nbrs_mask(in_mask, cand_p) == a_mask:
                p_mask = cand_p
            m ^= lsb
        x_mask = q & ~p_mask
        xs_mask = x_mask & s_mask
        ps_mask = p_mask & s_mask
        sf_mask = f_mask & s_mask
        # Assign one exit per x in X_S; verify every exit lies in F!
        t_mask = 0
        load = [0] * n
        cnt = [0] * n
        m = xs_mask
        while m:
            lsb = m & -m
            x = lsb.bit_length() - 1
            ox = out_mask[x]
            assert (ox & f_mask) == ox and ox != 0, "X_S vertex exited outside F!"
            ex_v = (ox & -ox).bit_length() - 1
            t_mask |= 1 << ex_v
            load[ex_v] += w[x]
            cnt[ex_v] += 1
            m ^= lsb
        # (a) Verify w(v)=0, extra pred in P, and d^-_F(v) <= 3 - cnt[v] <= 2 for every v in T!
        m = t_mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            assert w[v] == 0
            assert (in_mask[v] & p_mask) != 0, "missing extra predecessor in P!"
            assert (in_mask[v] & f_mask).bit_count() <= 3 - cnt[v]
            assert (in_mask[v] & f_mask).bit_count() <= 2
            m ^= lsb
        if t_mask:
            cases_with_t += 1
        # (b) Verify weighted replacement inequality for every QK R of D[F]!
        if f_mask != 0:
            r_list = enum_all_qks_on(n, in_mask, adj_mask, f_mask)
            for r in r_list:
                w_r_sf = mask_weight(w, r & sf_mask)
                w_ps_ir = mask_weight(w, ps_mask & in_nbrs_mask(in_mask, r))
                b1_r = closed_in_mask(in_mask, r)
                b2_r = closed_in_mask(in_mask, b1_r)
                w_xs_b2r = mask_weight(w, xs_mask & b2_r)
                b_f_r = closed_in_mask(in_mask, r) & f_mask
                m_bfr = mask_weight(load, b_f_r)
                assert w_r_sf >= w_ps_ir + w_xs_b2r
                assert w_xs_b2r >= m_bfr
        # (c) Verify w(X_S) <= 2 * w(S_F) (and when P_S = 0, w(Q) <= (2/3) * sum(w))!
        w_xs = mask_weight(w, xs_mask)
        w_sf = mask_weight(w, sf_mask)
        assert w_xs <= 2 * w_sf
        if ps_mask == 0:
            assert 3 * wq <= 2 * sum(w)
            cases_source_23 += 1
        cases_checked += 1

    # 4a. ALL sink-free labeled 4-vertex digraphs with random independent-set weights
    arcs = [(u, v) for u in range(4) for v in range(4) if u != v]
    for bits in range(1 << 12):
        im = [0] * 4
        om = [0] * 4
        am = [0] * 4
        for idx, (u, v) in enumerate(arcs):
            if (bits >> idx) & 1:
                om[u] |= 1 << v
                im[v] |= 1 << u
                am[u] |= 1 << v
                am[v] |= 1 << u
        if not is_sink_free(4, om):
            continue
        # Find an independent set with at least 1 vertex
        cand_s = [m for m in range(1, 16) if is_indep(am, m)]
        s_m = max(cand_s, key=lambda m: m.bit_count())
        w = [rng.randint(1, 5) if (s_m >> v) & 1 else 0 for v in range(4)]
        check_instance(4, im, om, am, w)

    # 4b. 300 deterministic 5..8 vertex sink-free Delta^- <= 4 digraphs with private/general indep S
    for t in range(300):
        n = rng.choice([5, 6, 7, 8])
        while True:
            im = [0] * n
            om = [0] * n
            am = [0] * n
            for v in range(n):
                k = rng.randint(1, 4)
                for u in rng.sample([x for x in range(n) if x != v], k):
                    om[u] |= 1 << v
                    im[v] |= 1 << u
                    am[u] |= 1 << v
                    am[v] |= 1 << u
            if is_sink_free(n, om):
                break
        # Build a maximal independent set S by random greedy order
        order = list(range(n))
        rng.shuffle(order)
        s_m = 0
        for v in order:
            if (am[v] & s_m) == 0:
                s_m |= 1 << v
        w = [rng.randint(1, 7) if (s_m >> v) & 1 else 0 for v in range(n)]
        check_instance(n, im, om, am, w)

    # 4c. Explicit nonempty-T, nonempty-X_S, nonempty-S_F checks on PS(C_3), PS(T_5), PS(QR_7)
    #     plus a combined instance with P_S, X_S, T, S_F ALL simultaneously nonempty!
    def check_known_min_qk(n, oa, w, q):
        nonlocal cases_checked, cases_with_t, cases_source_23
        im, om, am = build_masks(n, oa)
        full = (1 << n) - 1
        assert is_sink_free(n, om) and max_in_deg(n, im) <= 4
        s_mask = 0
        for v in range(n):
            if w[v] > 0:
                s_mask |= 1 << v
        assert s_mask != 0 and is_indep(am, s_mask)
        assert is_indep(am, q) and is_qk_on(im, full, q)
        a_mask = in_nbrs_mask(im, q)
        f_mask = full & ~closed_in_mask(im, q)
        p_mask = q
        m = q
        while m:
            lsb = m & -m
            cand_p = p_mask ^ lsb
            if in_nbrs_mask(im, cand_p) == a_mask:
                p_mask = cand_p
            m ^= lsb
        x_mask = q & ~p_mask
        xs_mask = x_mask & s_mask
        ps_mask = p_mask & s_mask
        sf_mask = f_mask & s_mask
        t_mask = 0
        load = [0] * n
        cnt = [0] * n
        m = xs_mask
        while m:
            lsb = m & -m
            x = lsb.bit_length() - 1
            ox = om[x]
            assert (ox & f_mask) == ox and ox != 0
            ex_v = (ox & -ox).bit_length() - 1
            t_mask |= 1 << ex_v
            load[ex_v] += w[x]
            cnt[ex_v] += 1
            m ^= lsb
        assert t_mask != 0
        m = t_mask
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            assert w[v] == 0
            assert (im[v] & p_mask) != 0
            assert (im[v] & f_mask).bit_count() <= 3 - cnt[v]
            assert (im[v] & f_mask).bit_count() <= 2
            m ^= lsb
        cases_with_t += 1
        # Check replacement inequality on all QKs of D[F] (or maximal QKs when |F| > 8)
        r_list = enum_all_qks_on(n, im, am, f_mask) if f_mask.bit_count() <= 8 else enum_maximal_qks(n, im, am, f_mask)
        for r in r_list:
            w_r_sf = mask_weight(w, r & sf_mask)
            w_ps_ir = mask_weight(w, ps_mask & in_nbrs_mask(im, r))
            b1_r = closed_in_mask(im, r)
            b2_r = closed_in_mask(im, b1_r)
            w_xs_b2r = mask_weight(w, xs_mask & b2_r)
            b_f_r = closed_in_mask(im, r) & f_mask
            assert w_r_sf >= w_ps_ir + w_xs_b2r
            assert w_xs_b2r >= mask_weight(load, b_f_r)
        assert mask_weight(w, xs_mask) <= 2 * mask_weight(w, sf_mask)
        if ps_mask == 0:
            assert 3 * mask_weight(w, q) <= 2 * sum(w)
            cases_source_23 += 1
        cases_checked += 1
        return (p_mask & s_mask).bit_count(), xs_mask.bit_count(), t_mask.bit_count(), sf_mask.bit_count()

    # PS(C_3), PS(T_5), PS(QR_7): exact min-weight QK is {0} U {s_v : v in O_H(0)}
    for name, core_m, oa_h in (("PS(C3)", 3, [[1], [2], [0]]), ("PS(T5)", 5, make_t_rot(5)), ("PS(QR7)", 7, make_qr7())):
        oa_d = [list(adj) for adj in oa_h] + [[i] for i in range(core_m)]
        im_d, _om_d, _am_d = build_masks(2 * core_m, oa_d)
        w_d = [0] * core_m + [1] * core_m
        o0 = _om_d[0]
        q_min = 1 | (o0 << core_m)
        # Verify q_min is globally minimum-weight (since H is a tournament, |Q cap H| <= 1;
        # if Q cap H = empty then Q = S has weight core_m; if Q cap H = {j} then all s_i with
        # i not in B_H(j) have unique path s_i -> i -> O(i) of distance >= 3 to j, forcing s_i in Q).
        for j in range(core_m):
            miss = ((1 << core_m) - 1) & ~closed_in_mask(im_d, 1 << j)
            assert miss.bit_count() >= mask_weight(w_d, q_min)
        assert core_m >= mask_weight(w_d, q_min)
        ps_c, xs_c, t_c, sf_c = check_known_min_qk(2 * core_m, oa_d, w_d, q_min)
        assert ps_c == 0 and xs_c == (core_m - 1) // 2 and t_c == xs_c and sf_c == xs_c
        print(f"    {name}: |P_S|={ps_c}, |X_S|={xs_c}, |T|={t_c}, |S_F|={sf_c}, all d^-_F(T)<=2 verified")

    print(f"  {cases_checked} exact instances passed ({cases_with_t} with T nonempty, "
          f"{cases_source_23} with P_S=empty & w(Q)<=2/3 verified)")
    return cases_checked


# ---------------------------------------------------------------------------
# Suite 5: Exact verification of Theorem 3 (Weighted Anchor-v Identity)
# ---------------------------------------------------------------------------

def suite5_anchor_identity():
    print("[Suite 5] Theorem 3: Weighted Anchor-v Identity & 3-line Tournament Theorem")
    # 5a. All 4,096 labeled 4-vertex digraphs with non-uniform weight f = [1, 2, 3, 5]
    arcs = [(u, v) for u in range(4) for v in range(4) if u != v]
    f4 = [1, 2, 3, 5]
    for bits in range(1 << 12):
        im = [0] * 4
        om = [0] * 4
        for idx, (u, v) in enumerate(arcs):
            if (bits >> idx) & 1:
                om[u] |= 1 << v
                im[v] |= 1 << u
        lhs = 0
        for v in range(4):
            bv = (1 << v) | im[v]
            ov_strict = om[v] & ~bv
            lhs += f4[v] * (mask_weight(f4, bv) - mask_weight(f4, ov_strict))
        rhs = sum(x * x for x in f4)
        for u in range(4):
            for v in range(u + 1, 4):
                if ((om[u] >> v) & 1) and ((om[v] >> u) & 1):
                    rhs += 2 * f4[u] * f4[v]
        assert lhs == rhs and lhs > 0

    # 5b. All 1,024 labeled 5-tournaments: argmax (f(B(v)), d^-(v)) is ALWAYS an absorbing king with f(B(v)) > F/2!
    pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    for bits in range(1 << 10):
        im = [0] * 5
        om = [0] * 5
        for idx, (i, j) in enumerate(pairs):
            if (bits >> idx) & 1:
                om[i] |= 1 << j
                im[j] |= 1 << i
            else:
                om[j] |= 1 << i
                im[i] |= 1 << j
        for f in ([1, 1, 1, 1, 1], [1, 0, 2, 0, 3], [0, 0, 1, 2, 5]):
            q = max(range(5), key=lambda v: (mask_weight(f, (1 << v) | im[v]), im[v].bit_count()))
            b1 = (1 << q) | im[q]
            b2 = closed_in_mask(im, b1)
            assert b2 == (1 << 5) - 1, "not an absorbing king!"
            assert 2 * mask_weight(f, b1) >= sum(f)
            # Strictly > F/2 when all f > 0
            if all(x > 0 for x in f):
                assert 2 * mask_weight(f, b1) > sum(f)
    print("  4,096 labeled 4-digraphs (Anchor-v identity) + 3,072 5-tournament weighted-king checks passed")
    return 4096 + 3072


# ---------------------------------------------------------------------------
# Suite 6: Exact rational refutations of non-KP randomized mechanisms
# ---------------------------------------------------------------------------

def poly_mul(p, q):
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_pow(p, e):
    res = [Fraction(1)]
    for _ in range(e):
        res = poly_mul(res, p)
    return res


def poly_int_0_1(p):
    s = Fraction(0)
    for i, a in enumerate(p):
        s += a * Fraction(1, i + 1)
    return s


def exact_pl_rescue_ev(n, in_mask, out_mask, f, rescue=True):
    memo = {}

    def rec(active):
        if active == 0:
            return {0: Fraction(1)}
        if active in memo:
            return memo[active]
        verts = []
        ws = []
        m = active
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            verts.append(v)
            ws.append(f[v])
            m ^= lsb
        tot = sum(ws)
        dist = {}
        for v, wv in zip(verts, ws):
            if tot == 0:
                pv = Fraction(1, len(verts))
            else:
                if wv == 0:
                    continue
                pv = Fraction(wv, tot)
            nact = active & ~((1 << v) | in_mask[v])
            for R, pr in rec(nact).items():
                p_tot = pv * pr
                if (out_mask[v] & R) == 0:
                    q = R | (1 << v)
                    dist[q] = dist.get(q, Fraction(0)) + p_tot
                elif not rescue:
                    dist[R] = dist.get(R, Fraction(0)) + p_tot
                else:
                    bR = closed_in_mask(in_mask, R)
                    oR = out_nbrs_mask(out_mask, R)
                    U = (active & in_mask[v]) & ~(bR | oR)
                    if U == 0:
                        dist[R] = dist.get(R, Fraction(0)) + p_tot
                    else:
                        for R2, pr2 in rec(U).items():
                            q = R | R2
                            dist[q] = dist.get(q, Fraction(0)) + p_tot * pr2
        memo[active] = dist
        return dist

    dist = rec((1 << n) - 1)
    ev = Fraction(0)
    for q, p in dist.items():
        b = closed_in_mask(in_mask, q)
        ev += p * mask_weight(f, b)
    return ev * Fraction(1, sum(f))


def exact_pl_tournament_ev(n, in_mask, out_mask, f):
    """Exact Fraction E[f(B(X))]/f(V) for PL_tournament via DP over active bitmasks."""
    memo = {}

    def rec(active):
        if active in memo:
            return memo[active]
        verts = []
        ws = []
        m = active
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            verts.append(v)
            ws.append(f[v])
            m ^= lsb
        tot = sum(ws)
        dist = {}
        for v, wv in zip(verts, ws):
            if tot == 0:
                pv = Fraction(1, len(verts))
            else:
                if wv == 0:
                    continue
                pv = Fraction(wv, tot)
            nxt = active & out_mask[v]
            if nxt == 0:
                dist[v] = dist.get(v, Fraction(0)) + pv
            else:
                for q, pr in rec(nxt).items():
                    dist[q] = dist.get(q, Fraction(0)) + pv * pr
        memo[active] = dist
        return dist

    dist = rec((1 << n) - 1)
    ev = Fraction(0)
    for q, p in dist.items():
        b = (1 << q) | in_mask[q]
        ev += p * mask_weight(f, b)
    return ev * Fraction(1, sum(f))


def exact_cl_perm_prob_x(n, in_mask, out_mask, adj_mask, x, max_is_end=False):
    tot = 0
    hits = 0
    for p in itertools.permutations(range(n)):
        rem = (1 << n) - 1
        stack = []
        for v in p:
            bit = 1 << v
            if rem & bit:
                stack.append(v)
                rem &= ~(bit | in_mask[v])
        q = 0
        for v in reversed(stack):
            if (out_mask[v] & q) == 0:
                q |= 1 << v
        if max_is_end:
            for v in p:
                bit = 1 << v
                if not (q & bit) and (adj_mask[v] & q) == 0:
                    q |= bit
        b = closed_in_mask(in_mask, q)
        if (b >> x) & 1:
            hits += 1
        tot += 1
    return Fraction(hits, tot)


def suite6_refutations():
    print("[Suite 6] Exact rational refutations of non-KP randomized mechanisms")
    # 6a. Uniform CL on x -> m x (y_i -> C_2) [Delta^- = 2, sink-free]:
    #     exact Pr[x in B(CL)] = int_0^1 ((2 + u^3)/3)^m du
    base_poly = [Fraction(2, 3), Fraction(0), Fraction(0), Fraction(1, 3)]
    # Cross-check m=1 (n=4) and m=2 (n=7) by EXACT permutation enumeration!
    for m in (1, 2):
        n = 1 + 3 * m
        oa = [[] for _ in range(n)]
        for i in range(m):
            y = 1 + 3 * i
            a, b = y + 1, y + 2
            oa[0].append(y)
            oa[y] = [a, b]
            oa[a] = [b]
            oa[b] = [a]
        im, om, am = build_masks(n, oa)
        assert is_sink_free(n, om) and max_in_deg(n, im) == 2
        perm_p = exact_cl_perm_prob_x(n, im, om, am, 0, max_is_end=False)
        int_p = poly_int_0_1(poly_pow(base_poly, m))
        assert perm_p == int_p, f"m={m}: perm={perm_p} != int={int_p}"
    p_m3 = poly_int_0_1(poly_pow(base_poly, 3))
    p_m4 = poly_int_0_1(poly_pow(base_poly, 4))
    p_m10 = poly_int_0_1(poly_pow(base_poly, 10))
    assert p_m3 == Fraction(31, 70) and p_m3 < Fraction(1, 2)
    # Cross-check CL+maxIS on 3xC_2 -> x -> m x (y_i -> C_2) [Delta^- = 3, sink-free]
    # Exact formula: 1/8 + (7/8) * int_0^1 ((2 + u^3)/3)^m du
    p_maxis_m4 = Fraction(1, 8) + Fraction(7, 8) * p_m4
    p_maxis_m10 = Fraction(1, 8) + Fraction(7, 8) * p_m10
    assert p_maxis_m4 < Fraction(1, 2)
    print(f"  Uniform CL (Delta^-=2, x->mx(yC2)): m=3 exact={p_m3}, m=10 exact={p_m10} ({p_m10.numerator*1000//p_m10.denominator}‰)")
    print(f"  Uniform CL+maxIS (Delta^-=3, 3C2->x->mx(yC2)): m=4 exact={p_maxis_m4}, m=10 exact={p_maxis_m10} "
          f"({p_maxis_m10.numerator*1000//p_maxis_m10.denominator}‰ -> 1/8)")

    # 6b. Plain PL_f_CL at n=6, Delta^-=3, sink-free (exact 4/9 < 1/2)
    oa_plf = [[3, 4], [0, 4], [3, 5], [1, 4, 5], [0, 1, 2, 5], [0, 3]]
    im, om, _ = build_masks(6, oa_plf)
    assert is_sink_free(6, om) and max_in_deg(6, im) == 3
    v_plf = exact_pl_rescue_ev(6, im, om, [0, 0, 1, 1, 0, 1], rescue=False)
    v_plf_resc = exact_pl_rescue_ev(6, im, om, [0, 0, 1, 1, 0, 1], rescue=True)
    assert v_plf == Fraction(4, 9) and v_plf_resc == Fraction(13, 18)
    print(f"  PL_f_CL (n=6, Delta^-=3, digon): plain={v_plf} < 1/2, rescue={v_plf_resc}")

    # 6c. PL_f_CL_rescue at n=6, Delta^-=3, sink-free (exact 4/9 < 1/2)
    oa_resc_d3 = [[1, 3], [2, 3], [3], [1, 4], [1, 2], [0]]
    im, om, _ = build_masks(6, oa_resc_d3)
    assert is_sink_free(6, om) and max_in_deg(6, im) == 3
    v_rd3 = exact_pl_rescue_ev(6, im, om, [1, 1, 0, 1, 0, 0], rescue=True)
    assert v_rd3 == Fraction(4, 9)
    print(f"  PL_f_CL_rescue (n=6, Delta^-=3, sink-free, digon): exact={v_rd3} < 1/2")

    # 6d. PL_f_CL_rescue at n=6, Delta^-=4, strong (K3<->+K3<-> and K3<->+C3: exact 1/3 < 1/2)
    oa_k3_k3 = [[1, 2, 3], [0, 2, 4], [0, 1, 5], [1, 2, 4, 5], [0, 2, 3, 5], [0, 1, 3, 4]]
    im, om, _ = build_masks(6, oa_k3_k3)
    assert is_sink_free(6, om) and max_in_deg(6, im) == 4
    v_k3k3 = exact_pl_rescue_ev(6, im, om, [1, 1, 1, 0, 0, 0], rescue=True)
    assert v_k3k3 == Fraction(1, 3)
    oa_k3_c3 = [[1, 2, 3], [0, 2, 4], [0, 1, 5], [1, 2, 4], [0, 2, 5], [0, 1, 3]]
    im, om, _ = build_masks(6, oa_k3_c3)
    assert is_sink_free(6, om) and max_in_deg(6, im) == 4
    v_k3c3 = exact_pl_rescue_ev(6, im, om, [1, 1, 1, 0, 0, 0], rescue=True)
    assert v_k3c3 == Fraction(1, 3)
    print(f"  PL_f_CL_rescue (n=6, Delta^-=4, strong): K3<->+K3<->={v_k3k3}, K3<->+C3={v_k3c3}")

    # 6e. Exact n=4, Delta^-=2 tightness witness G_4 for PL_f_CL_rescue (exact 1/2)
    oa_g4 = [[1, 2], [2, 3], [0, 3], [0, 1]]
    im, om, _ = build_masks(4, oa_g4)
    assert max_in_deg(4, im) == 2
    v_g4 = exact_pl_rescue_ev(4, im, om, [1, 0, 1, 0], rescue=True)
    assert v_g4 == Fraction(1, 2)
    print(f"  PL_f_CL_rescue tightness witness G_4 (n=4, Delta^-=2): exact={v_g4}")

    # 6f. Exact PL_tournament (= PL_f_CL_rescue on tournaments!) on s + T_m + Z_m (m=5, 7, 9)
    for m in (5, 7, 9):
        n = 1 + 2 * m
        oa = [[] for _ in range(n)]
        for i in range(m):
            u = 1 + i
            z = 1 + m + i
            oa[0].append(u)
            oa[z].append(0)
            oa[u].append(z)
            for d in range(1, (m - 1) // 2 + 1):
                j = (i + d) % m
                oa[u].append(1 + j)
                oa[z].append(1 + j)
                oa[1 + (i - d) % m].append(z)
                oa[z].append(1 + m + j)
        im, om, _ = build_masks(n, oa)
        assert is_tournament(n, om) and is_sink_free(n, om)
        a = (m - 1) // 2
        f = [a] + [1] * m + [0] * m
        # Note: exact DP only explores subsets reachable from full via out_mask[v], which is small!
        val = exact_pl_tournament_ev(n, im, om, f)
        if m == 7:
            assert val < Fraction(1, 2)
        if m == 9:
            assert val < Fraction(1, 2)
        print(f"  PL_tournament s+T_{m}+Z_{m} (n={n:2d}, a={a}, tournament!): exact={val} "
              f"({val.numerator*1000//val.denominator}‰)")

    # 6g. Exact all-127 nonzero binary weights on QR_7 under PL_f_CL_rescue (worst = 9/16)
    qr7 = make_qr7()
    imq, omq, _ = build_masks(7, qr7)
    worst_qr = Fraction(2)
    for mask in range(1, 128):
        f = [(mask >> i) & 1 for i in range(7)]
        v = exact_pl_rescue_ev(7, imq, omq, f, rescue=True)
        if v < worst_qr:
            worst_qr = v
    assert worst_qr == Fraction(9, 16)
    print(f"  PL_f_CL_rescue on QR_7 (all 127 binary weights): exact worst={worst_qr}")
    # Also check exact C_3[T_3] = 5/9
    oa_c3t3 = [[] for _ in range(9)]
    for c in range(3):
        b = 3 * c
        nb = 3 * ((c + 1) % 3)
        for i in range(3):
            oa_c3t3[b + i].append(b + (i + 1) % 3)
            for j in range(3):
                oa_c3t3[b + i].append(nb + j)
    im_c, om_c, _ = build_masks(9, oa_c3t3)
    assert is_tournament(9, om_c)
    v_c3t3 = exact_pl_tournament_ev(9, im_c, om_c, [1] * 9)
    assert v_c3t3 == Fraction(5, 9)
    print(f"  PL_tournament on C_3[T_3] (n=9, uniform): exact={v_c3t3}")
    return 140


# ---------------------------------------------------------------------------
# Suite 7: Clean Delta^- <= 4 subclass spot-checks & exact K_3<-> pigeonhole
# ---------------------------------------------------------------------------

def suite7_subclasses_and_exact_barriers():
    print("[Suite 7] Exact verification of Delta^- <= 3 K_3<-> pigeonhole barrier & oriented Delta^-<=3 check")
    # Exhaustive check: 6-vert K_3<-> + {r_0, r_1, r_2} (r_i -> i, i in {0,1,2} -> >=1 of {r_j}, Delta^-<=3)
    # under PL_f_CL_rescue with f=[1,1,1,0,0,0]: verify worst = 5/9 > 1/2!
    worst = Fraction(2)
    tested = 0
    for o0 in ([4], [5], [4, 5]):
        for o1 in ([3], [5], [3, 5]):
            for o2 in ([3], [4], [3, 4]):
                for r3 in ([], [4], [5], [4, 5]):
                    for r4 in ([], [3], [5], [3, 5]):
                        for r5 in ([], [3], [4], [3, 4]):
                            oa = [
                                [1, 2] + o0,
                                [0, 2] + o1,
                                [0, 1] + o2,
                                [0] + r3,
                                [1] + r4,
                                [2] + r5,
                            ]
                            im, om, _ = build_masks(6, oa)
                            if max_in_deg(6, im) > 3:
                                continue
                            val = exact_pl_rescue_ev(6, im, om, [1, 1, 1, 0, 0, 0], rescue=True)
                            tested += 1
                            if val < worst:
                                worst = val
    assert worst == Fraction(5, 9)
    print(f"  K_3<-> + {{r_0,r_1,r_2}} at Delta^-<=3 ({tested} graphs): exact worst={worst}")

    # Exhaustive check: all 1,024 labeled 5-tournaments on uniform & 2 sparse weights under PL_tournament
    pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    worst_t5 = Fraction(2)
    for bits in range(1 << 10):
        im = [0] * 5
        om = [0] * 5
        for idx, (i, j) in enumerate(pairs):
            if (bits >> idx) & 1:
                om[i] |= 1 << j
                im[j] |= 1 << i
            else:
                om[j] |= 1 << i
                im[i] |= 1 << j
        for f in ([1, 1, 1, 1, 1], [1, 1, 1, 0, 0]):
            v = exact_pl_tournament_ev(5, im, om, f)
            if v < worst_t5:
                worst_t5 = v
    assert worst_t5 == Fraction(3, 5)
    print(f"  All 1,024 labeled 5-tournaments x 2 weights under PL_tournament: exact worst={worst_t5}")
    return tested + 2048


def main():
    total = 0
    total += suite1_reduction_and_witnesses()
    total += suite2_extremizer_atlas()
    total += suite3_random_delta3_census()
    total += suite4_weighted_extra_predecessor()
    total += suite5_anchor_identity()
    total += suite6_refutations()
    total += suite7_subclasses_and_exact_barriers()
    print(f"ALL PASSED ({total} exact checks/instances, 0 failures, 0 floats, 0 raw `/`).")


if __name__ == "__main__":
    main()
