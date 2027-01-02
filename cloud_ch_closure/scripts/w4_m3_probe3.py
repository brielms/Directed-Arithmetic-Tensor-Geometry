#!/usr/bin/env python3
"""W4-M3 Probe 3: Fast Cutting-Plane LP for Weak/DoublyWeak/Tight Cones,
Exact Minimality of n=5/6 Hits, Hypothesis H1 (Weak+SC => Hall-Circ),
Regime 4b/4c Assault on n=6..14 (q=3 and q=4), & Weighted-p Repair."""

from __future__ import annotations

import itertools
import random
import time
from collections import deque
from fractions import Fraction
from math import gcd, lcm

from w4_m3_probe1 import (
    G7_UNW_EB,
    G10_G5_EB,
    Mq_rows,
    bool_pow,
    build_g6_bip,
    build_g8_marc,
    build_g9_canon,
    build_handle_circle,
    build_obs6,
    check_hall_circ,
    check_weak_all_subsets,
    check_weak_sd_M,
    check_weak_sd_univ,
    circulant,
    directed_girth,
    enumerate_sc_c3free_noniso,
    eval_M_weighted_sum,
    eval_univ_weighted_sum,
    is_strongly_connected,
    refl_mat,
    solve_lp_max,
    transpose_mat,
)
from w4_m3_probe2 import adj_to_edges, exact_nullspace, is_prime_digraph, rational_approx


# ---------------------------------------------------------------------------
# Fast Cutting-Plane LP on Weak / DoublyWeak / Tight Cones (n up to 16!)
# ---------------------------------------------------------------------------

def precompute_masks(adj: list[list[int]], q: int):
    n = len(adj)
    A = refl_mat(adj)
    Aq = bool_pow(A, q)
    a_mask = [sum((1 << j) for j in range(n) if A[i][j]) for i in range(n)]
    aq_mask = [sum((1 << j) for j in range(n) if Aq[i][j]) for i in range(n)]
    return a_mask, aq_mask


def find_most_violated_subset(a_mask: list[int], aq_mask: list[int], w: list[float], q: int):
    """Exact O(2^n) scan for n <= 16 returning (min_val, row_int, mask)."""
    n = len(w)
    N = 1 << n
    w_sub = [0.0] * N
    for mask in range(1, N):
        lsb = mask & -mask
        v = lsb.bit_length() - 1
        w_sub[mask] = w_sub[mask ^ lsb] + w[v]
    xa = [0] * N
    xaq = [0] * N
    min_val = 1e30
    best_mask = 0
    best_s1 = 0
    best_sq = 0
    for mask in range(1, N - 1):
        lsb = mask & -mask
        v = lsb.bit_length() - 1
        prev = mask ^ lsb
        m1 = xa[prev] | a_mask[v]
        mq = xaq[prev] | aq_mask[v]
        xa[mask] = m1
        xaq[mask] = mq
        s1 = m1 & ~mask
        sq = mq & ~mask
        val = q * w_sub[s1] - w_sub[sq]
        if val < min_val:
            min_val = val
            best_mask = mask
            best_s1 = s1
            best_sq = sq
    row = [(q if ((best_s1 >> j) & 1) else 0) - (1 if ((best_sq >> j) & 1) else 0) for j in range(n)]
    return min_val, row, best_mask


def cutting_plane_lp(adj: list[list[int]], q: int, c_obj: list[float],
                     doubly: bool = False, tight_A: bool = False, tight_AT: bool = False,
                     min_w: float = 1e-4, extra_eq=None):
    """Maximize c_obj . w over {w >= min_w, sum w = 1, Weak(q,A,w) [, Weak(q,A^T,w), M_q w=0, M_q^T w=0]}
    using exact cutting planes! Runs in ~milliseconds for n <= 14!"""
    n = len(adj)
    a_mask, aq_mask = precompute_masks(adj, q)
    if doubly:
        aT_mask, aqT_mask = precompute_masks(transpose_mat(adj), q)
    MqA = Mq_rows(adj, q)
    MqAT = Mq_rows(transpose_mat(adj), q)

    # Seed inequalities: all singletons (and pairs if small)
    active_rows = []
    seen = set()

    def add_row(r):
        t = tuple(r)
        if any(v != 0 for v in t) and t not in seen:
            seen.add(t)
            active_rows.append(list(t))

    for i in range(n):
        add_row(MqA[i])
        if doubly:
            add_row(MqAT[i])

    rem = 1.0 - n * min_w
    A_eq = [[1.0] * n]
    b_eq = [rem]
    if tight_A:
        for i in range(n):
            if any(v != 0 for v in MqA[i]):
                A_eq.append([float(v) for v in MqA[i]])
                b_eq.append(-min_w * float(sum(MqA[i])))
    if tight_AT:
        for i in range(n):
            if any(v != 0 for v in MqAT[i]):
                A_eq.append([float(v) for v in MqAT[i]])
                b_eq.append(-min_w * float(sum(MqAT[i])))
    if extra_eq:
        for row, rhs in extra_eq:
            A_eq.append(row)
            b_eq.append(rhs - min_w * sum(row))

    for it in range(100):
        A_ub = [[-float(v) for v in r] for r in active_rows]
        b_ub = [min_w * float(sum(r)) for r in active_rows]
        st, _, y = solve_lp_max(c_obj, A_ub, b_ub, A_eq, b_eq)
        if st != "optimal":
            return st, None, None
        w = [yi + min_w for yi in y]
        vA, rA, _ = find_most_violated_subset(a_mask, aq_mask, w, q)
        added = False
        if vA < -1e-7:
            add_row(rA)
            added = True
        if doubly:
            vT, rT, _ = find_most_violated_subset(aT_mask, aqT_mask, w, q)
            if vT < -1e-7:
                add_row(rT)
                added = True
        if not added:
            opt = sum(c_obj[i] * w[i] for i in range(n))
            return "optimal", opt, w
    return "cut_limit", None, None


# ---------------------------------------------------------------------------
# Direct LP test for Hypothesis H1: Weak(q, A, w) & SC => Hall-Circ(A, w)
# ---------------------------------------------------------------------------

def test_weak_breaks_hall_circ(adj: list[list[int]], q: int, doubly: bool = False):
    """Try to find w > 0 in Weak(q, A, w) violating Hall-Circ(A, w): w(Z) - w(Z A^circ) > 0."""
    n = len(adj)
    # Build out-neighbor masks
    out_mask = [sum((1 << j) for j in range(n) if j != i and adj[i][j]) for i in range(n)]
    # Check feasibility first
    st, _, w0 = cutting_plane_lp(adj, q, [0.0] * n, doubly=doubly)
    if st != "optimal":
        return False, None
    # Collect candidate Z's: all Z for n <= 8, else singletons, pairs, triples, in-nbhds, random
    Z_masks = []
    if n <= 8:
        Z_masks = list(range(1, (1 << n) - 1))
    else:
        for i in range(n):
            Z_masks.append(1 << i)
        for i in range(n):
            for j in range(i + 1, n):
                Z_masks.append((1 << i) | (1 << j))
        # In-neighborhood of each vertex and complements of out-neighborhoods
        in_mask = [sum((1 << u) for u in range(n) if u != v and adj[u][v]) for v in range(n)]
        for v in range(n):
            if 0 < in_mask[v] < (1 << n) - 1:
                Z_masks.append(in_mask[v])
        rng = random.Random(1234)
        for _ in range(80):
            m = rng.randint(1, (1 << n) - 2)
            Z_masks.append(m)

    # First quickly filter Z's that could possibly be positive? Actually test LP directly on
    # unique coefficient vectors c_Z = 1_Z - 1_{Z A^circ}
    seen_c = set()
    best_val = -1e30
    best_hit = None
    for mask in Z_masks:
        za = 0
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            v = lsb.bit_length() - 1
            za |= out_mask[v]
            tmp ^= lsb
        if (mask & za) == mask:
            # Z subset Z A^circ -> w(Z) - w(Z A^circ) <= 0 trivially!
            continue
        c = tuple((1 if ((mask >> j) & 1) else 0) - (1 if ((za >> j) & 1) else 0) for j in range(n))
        if c in seen_c:
            continue
        seen_c.add(c)
        st, opt, w = cutting_plane_lp(adj, q, [float(v) for v in c], doubly=doubly)
        if st == "optimal" and opt > best_val:
            best_val = opt
            if opt > 1e-6:
                best_hit = (opt, w, [i for i in range(n) if (mask >> i) & 1])
                return True, best_hit
    return False, best_val


def main():
    print("=" * 78)
    print("W4-M3 PROBE 3: MINIMAL WITNESSES, HYPOTHESIS H1 (HALL-CIRC), & REGIME 4b/4c")
    print("=" * 78)

    # ------------------------------------------------------------------
    # PART 1: EXACT SMALL-INTEGER POLISH OF n=5 & n=6 HITS + INSPECT ALL 5 TIGHT DW n=6
    # ------------------------------------------------------------------
    print("\n[PART 1] EXACT SMALL-INTEGER POLISH OF n=5 AND n=6 HITS:")
    g5 = enumerate_sc_c3free_noniso(5)
    g6 = enumerate_sc_c3free_noniso(6)

    # n=5 idx=2 (C_4[1, 1, T_2, 1])
    A5_2 = g5[2]
    for w in ([2, 2, 1, 2, 1], [3, 3, 1, 3, 2], [4, 4, 1, 4, 3]):
        wkA, mnA, _ = check_weak_all_subsets(A5_2, w, 3)
        wkT, mnT, _ = check_weak_all_subsets(transpose_mat(A5_2), w, 3)
        u_ok, u_val, u_U = check_weak_sd_univ(A5_2, w)
        m_ok, m_val, m_U = check_weak_sd_M(A5_2, w)
        hc_ok, hc_def, _ = check_hall_circ(A5_2, w)
        MqA = Mq_rows(A5_2, 3)
        MqT = Mq_rows(transpose_mat(A5_2), 3)
        m3 = [sum(MqA[i][j] * w[j] for j in range(5)) for i in range(5)]
        m3T = [sum(MqT[i][j] * w[j] for j in range(5)) for i in range(5)]
        print(f"  A5_2 w={w} (sum={sum(w)}): Weak={wkA}(min={mnA}) WeakT={wkT}(min={mnT}) "
              f"M3={m3} M3T={m3T} HC={hc_ok} U={u_ok}({u_val}) M={m_ok}({m_val})")

    # n=6 idx=31 (PRIME SC Tight-Singleton Weak: M_3 w = 0!)
    A6_31 = g6[31]
    ker31 = exact_nullspace(Mq_rows(A6_31, 3))
    print(f"\n  A6_31 (PRIME n=6) ker(M_3) basis = {[[str(x) for x in v] for v in ker31]}")
    for w in ([2, 4, 4, 3, 1, 2], [2, 3, 3, 3, 1, 1], [4, 6, 6, 6, 1, 2], [3, 5, 5, 4, 1, 2], [2, 5, 5, 3, 2, 3]):
        wkA, mnA, xA = check_weak_all_subsets(A6_31, w, 3)
        wkT, mnT, xT = check_weak_all_subsets(transpose_mat(A6_31), w, 3)
        MqA = Mq_rows(A6_31, 3)
        MqT = Mq_rows(transpose_mat(A6_31), 3)
        m3 = [sum(MqA[i][j] * w[j] for j in range(6)) for i in range(6)]
        m3T = [sum(MqT[i][j] * w[j] for j in range(6)) for i in range(6)]
        u_ok, u_val, u_U = check_weak_sd_univ(A6_31, w)
        m_ok, m_val, m_U = check_weak_sd_M(A6_31, w)
        hc_ok, hc_def, _ = check_hall_circ(A6_31, w)
        print(f"  A6_31 w={w} (sum={sum(w)}): Weak={wkA}(min={mnA}) WeakT={wkT}(min={mnT}) "
              f"M3={m3} M3T={m3T} HC={hc_ok} U={u_ok}({u_val}) M={m_ok}({m_val})")
        if wkA and all(v == 0 for v in m3) and not u_ok:
            print(f"    bad_U_univ={u_U} (check={eval_univ_weighted_sum(A6_31, w, u_U)})")
            print(f"    bad_U_M   ={m_U} (check={eval_M_weighted_sum(A6_31, w, m_U)})")

    # n=6 idx=54 (PRIME SC Doubly-Weak!)
    A6_54 = g6[54]
    print(f"\n  A6_54 (PRIME n=6 Doubly-Weak) edges={adj_to_edges(A6_54)}:")
    for w in ([2, 1, 1, 2, 1, 1], [3, 1, 2, 3, 1, 2], [4, 1, 3, 4, 1, 3]):
        wkA, mnA, _ = check_weak_all_subsets(A6_54, w, 3)
        wkT, mnT, _ = check_weak_all_subsets(transpose_mat(A6_54), w, 3)
        MqA = Mq_rows(A6_54, 3)
        MqT = Mq_rows(transpose_mat(A6_54), 3)
        m3 = [sum(MqA[i][j] * w[j] for j in range(6)) for i in range(6)]
        m3T = [sum(MqT[i][j] * w[j] for j in range(6)) for i in range(6)]
        u_ok, u_val, _ = check_weak_sd_univ(A6_54, w)
        m_ok, m_val, _ = check_weak_sd_M(A6_54, w)
        hc_ok, hc_def, _ = check_hall_circ(A6_54, w)
        print(f"  A6_54 w={w} (sum={sum(w)}): Weak={wkA}(min={mnA}) WeakT={wkT}(min={mnT}) "
              f"M3={m3} M3T={m3T} HC={hc_ok} U={u_ok}({u_val}) M={m_ok}({m_val})")

    # Inspect the 5 graphs on n=6 with tight_dw feasible!
    print("\n  ALL n=6 SC C_3-free graphs with tight_dw feasible:")
    for idx, adj in enumerate(g6):
        st, _, w = cutting_plane_lp(adj, 3, [0.0] * 6, doubly=True, tight_A=True)
        if st == "optimal":
            print(f"    idx={idx} prime={is_prime_digraph(adj)} g={directed_girth(adj)} m={len(adj_to_edges(adj))} "
                  f"dim_ker={len(exact_nullspace(Mq_rows(adj,3)))} edges={adj_to_edges(adj)}")

    # ------------------------------------------------------------------
    # PART 2: DIRECT LP ASSAULT ON HYPOTHESIS H1 (Weak(q,A,w) & SC => Hall-Circ(A,w)?)
    # ------------------------------------------------------------------
    print("\n[PART 2] DIRECT LP ASSAULT ON H1: CAN Weak(3, A, w) & SC EVER BREAK Hall-Circ(A, w)?")
    h1_hits_n5 = 0
    for idx, adj in enumerate(g5):
        hit, info = test_weak_breaks_hall_circ(adj, 3, doubly=False)
        if hit:
            h1_hits_n5 += 1
            print(f"  [H1 REFUTED n=5!] idx={idx} opt={info[0]:.6f} Z={info[2]} w={[round(x,4) for x in info[1]]}")
    h1_hits_n6 = 0
    for idx, adj in enumerate(g6):
        hit, info = test_weak_breaks_hall_circ(adj, 3, doubly=False)
        if hit:
            h1_hits_n6 += 1
            w_int = rational_approx(info[1], 1000)
            wk_ok, _, _ = check_weak_all_subsets(adj, w_int, 3)
            hc_ok, hc_def, hc_Z = check_hall_circ(adj, w_int)
            print(f"  [H1 REFUTED n=6!] idx={idx} prime={is_prime_digraph(adj)} opt={info[0]:.6f} Z={info[2]} "
                  f"w_int={w_int} exact_wk={wk_ok} exact_hc={hc_ok}(def={hc_def})")
    print(f"  Exhaustive n=5,6 H1 hits: n=5 -> {h1_hits_n5}/4, n=6 -> {h1_hits_n6}/75")

    # ------------------------------------------------------------------
    # PART 3: NAMED GRAPHS n=10,11 (cutting plane!) + RANDOM/STRUCTURED n=7..12!
    # ------------------------------------------------------------------
    print("\n[PART 3] CUTTING-PLANE PROBE ON NAMED GRAPHS n=10..12 & GIRTH-5 (q=4):")
    named_big = [
        ("C_10(1,2,3)", circulant(10, [1, 2, 3]), 3),
        ("N_3=C_11(1,2,4)", circulant(11, [1, 2, 4]), 3),
        ("C_8(1,2)", circulant(8, [1, 2]), 3),
        ("C_9(1,2)", circulant(9, [1, 2]), 3),
        ("C_10(1,2)", circulant(10, [1, 2]), 3),
        ("G10_g5_eb (q=3)", G10_G5_EB, 3),
        ("G10_g5_eb (q=4)", G10_G5_EB, 4),
        ("C_11(1,3) (q=4)", circulant(11, [1, 3]), 4),
        ("C_13(1,3) (q=4)", circulant(13, [1, 3]), 4),
        ("C_9(1,2) (q=4)", circulant(9, [1, 2]), 4),
    ]
    for name, adj, q in named_big:
        n = len(adj)
        for label, d, tA, tT in [
            ("weak", False, False, False),
            ("dw", True, False, False),
            ("tight_w", False, True, False),
            ("dt_dw", True, True, True),
        ]:
            Mq = Mq_rows(adj, q)
            c_sum = [float(sum(Mq[i][j] for i in range(n))) for j in range(n)]
            st, opt, w = cutting_plane_lp(adj, q, c_sum, doubly=d, tight_A=tA, tight_AT=tT)
            if st == "optimal":
                w_int = rational_approx(w, 1000)
                u_ok, u_val, _ = check_weak_sd_univ(adj, w_int)
                hc_ok, hc_def, _ = check_hall_circ(adj, w_int)
                print(f"  {name:16s} [{label:7s}]: FEAS max_sum_Mq={opt:.5f} HC={hc_ok} U={u_ok}({u_val}) w={w_int}")

    # ------------------------------------------------------------------
    # PART 4: CONSTRUCT & HUNT FOR:
    #   (A) UNWEIGHTED (w = 1^n) SC Weak / DoublyWeak breaking Weak-SD!
    #   (B) REGIME 4b (DoublyWeak + M_3 w = 0) & 4c (DoublyWeak + M_3 w = 0 + M_3^T w = 0)
    #       breaking Weak-SD on n = 7..12 (q = 3 and q = 4)!
    #   (C) H1 (Weak + SC breaking Hall-Circ) on n = 7..12!
    # ------------------------------------------------------------------
    print("\n[PART 4] SYSTEMATIC HUNT ON n = 7..12 (BLOWUP PERTURBATIONS, RANDOM SC, q=3 & q=4):")
    rng = random.Random(202703)

    # Family A: Blowups of C_4, C_5, C_6, C_7(1,2) with internal arcs & cross-perturbations!
    def gen_blowup_perturbs(base_adj, parts, n_trials=60):
        k = len(base_adj)
        offsets = []
        tot = 0
        for p in parts:
            offsets.append(tot)
            tot += p
        # Build base blowup
        base = [[0] * tot for _ in range(tot)]
        for i in range(k):
            for j in range(k):
                if base_adj[i][j]:
                    for a in range(parts[i]):
                        for b in range(parts[j]):
                            base[offsets[i] + a][offsets[j] + b] = 1
        out = [base]
        for _ in range(n_trials):
            g = [row[:] for row in base]
            # Add some internal arcs inside parts (making T_p or partial) and delete/flip a few cross arcs
            for i in range(k):
                if parts[i] >= 2:
                    for a in range(parts[i]):
                        for b in range(a + 1, parts[i]):
                            if rng.random() < 0.5:
                                g[offsets[i] + a][offsets[i] + b] = 1
            # Randomly delete 0..4 edges and try adding 0..3 random non-C3 edges
            n_del = rng.randint(0, 4)
            edges = adj_to_edges(g)
            for _d in range(n_del):
                if edges:
                    u, v = rng.choice(edges)
                    g[u][v] = 0
            for _a in range(rng.randint(0, 3)):
                u = rng.randrange(tot)
                v = rng.randrange(tot)
                if u != v and g[u][v] == 0 and g[v][u] == 0:
                    g[u][v] = 1
                    if directed_girth(g) < 4:
                        g[u][v] = 0
            if directed_girth(g) >= 4 and is_strongly_connected(g):
                out.append(g)
        return out

    candidates = []
    # n = 7, 8, 9, 10 blowup perturbations of C_4, C_5, C_6, C_7(1,2)
    for base_name, base_adj, part_list in [
        ("C4", circulant(4, [1]), [[2, 2, 2, 1], [3, 2, 1, 1], [2, 2, 2, 2], [3, 2, 2, 1], [3, 3, 2, 1]]),
        ("C5", circulant(5, [1]), [[2, 1, 1, 1, 1], [2, 2, 1, 1, 1], [2, 1, 2, 1, 1], [2, 2, 2, 1, 1], [2, 2, 2, 2, 1]]),
        ("C6", circulant(6, [1]), [[2, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1], [2, 1, 1, 2, 1, 1]]),
        ("C7_12", circulant(7, [1, 2]), [[2, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1, 1]]),
    ]:
        for parts in part_list:
            for g in gen_blowup_perturbs(base_adj, parts, n_trials=40):
                candidates.append((f"{base_name}{parts}", g))

    print(f"  Generated {len(candidates)} SC C_3-free perturbation candidates (n = 6..9).")
    cnt_4b_feas = 0
    cnt_4c_feas = 0
    cnt_4b_fail = 0
    cnt_4c_fail = 0
    cnt_unw_dw_fail = 0
    cnt_h1_fail = 0
    seen_sig = set()

    for tag, adj in candidates:
        sig = tuple(tuple(r) for r in adj)
        if sig in seen_sig:
            continue
        seen_sig.add(sig)
        n = len(adj)
        # Check unweighted Doubly-Weak breaking Weak-SD!
        w1 = [1] * n
        wk1, _, _ = check_weak_all_subsets(adj, w1, 3)
        if wk1:
            wkT1, _, _ = check_weak_all_subsets(transpose_mat(adj), w1, 3)
            u_ok, u_val, _ = check_weak_sd_univ(adj, w1)
            m_ok, m_val, _ = check_weak_sd_M(adj, w1)
            if wkT1 and not u_ok:
                cnt_unw_dw_fail += 1
                if cnt_unw_dw_fail <= 3:
                    MqA = Mq_rows(adj, 3)
                    m3 = [sum(MqA[i][j] for j in range(n)) for i in range(n)]
                    print(f"  [UNWEIGHTED SC DOUBLY-WEAK FAIL!] tag={tag} n={n} prime={is_prime_digraph(adj)} "
                          f"M3={m3} U_val={u_val} M_val={m_val} edges={adj_to_edges(adj)}")

        # Check Regime 4b (DoublyWeak + M_3 w = 0) -> maximize sum M_3^T w AND random directions!
        MqT = Mq_rows(transpose_mat(adj), 3)
        c_T = [float(sum(MqT[i][j] for i in range(n))) for j in range(n)]
        st4b, opt4b, w4b = cutting_plane_lp(adj, 3, c_T, doubly=True, tight_A=True, tight_AT=False)
        if st4b == "optimal":
            cnt_4b_feas += 1
            if opt4b > 1e-6:
                cnt_4b_fail += 1
                w_int = rational_approx(w4b, 1000)
                wkA, _, _ = check_weak_all_subsets(adj, w_int, 3)
                wkT, _, _ = check_weak_all_subsets(transpose_mat(adj), w_int, 3)
                u_ok, u_val, _ = check_weak_sd_univ(adj, w_int)
                m_ok, m_val, _ = check_weak_sd_M(adj, w_int)
                print(f"  [*** REGIME 4b FAIL (DW + M3=0, M3T>0) ***] tag={tag} n={n} opt4b={opt4b:.5f} "
                      f"exact_DW={wkA and wkT} U={u_ok}({u_val}) M={m_ok}({m_val}) w={w_int}")

        # Check Regime 4c (DoublyWeak + M_3 w = 0 + M_3^T w = 0) in 12 random directions!
        st4c, _, w4c0 = cutting_plane_lp(adj, 3, [0.0] * n, doubly=True, tight_A=True, tight_AT=True)
        if st4c == "optimal":
            cnt_4c_feas += 1
            for _d in range(12):
                c_rand = [rng.uniform(-1.0, 1.0) for _ in range(n)]
                st_r, _, w_r = cutting_plane_lp(adj, 3, c_rand, doubly=True, tight_A=True, tight_AT=True)
                if st_r == "optimal":
                    w_int = rational_approx(w_r, 500)
                    if any(x <= 0 for x in w_int):
                        continue
                    wkA, _, _ = check_weak_all_subsets(adj, w_int, 3)
                    wkT, _, _ = check_weak_all_subsets(transpose_mat(adj), w_int, 3)
                    MqA = Mq_rows(adj, 3)
                    if (wkA and wkT
                            and all(sum(MqA[i][j] * w_int[j] for j in range(n)) == 0 for i in range(n))
                            and all(sum(MqT[i][j] * w_int[j] for j in range(n)) == 0 for i in range(n))):
                        u_ok, u_val, _ = check_weak_sd_univ(adj, w_int)
                        m_ok, m_val, _ = check_weak_sd_M(adj, w_int)
                        hc_ok, hc_def, _ = check_hall_circ(adj, w_int)
                        if (not u_ok) or (not m_ok) or (not hc_ok):
                            cnt_4c_fail += 1
                            print(f"  [*** REGIME 4c HIT!! ***] tag={tag} n={n} prime={is_prime_digraph(adj)} "
                                  f"HC={hc_ok}({hc_def}) U={u_ok}({u_val}) M={m_ok}({m_val}) w={w_int} edges={adj_to_edges(adj)}")
                            break

        # Also test H1 (Weak + SC breaking Hall-Circ) on first 200 unique graphs!
        if len(seen_sig) <= 200:
            hit, info = test_weak_breaks_hall_circ(adj, 3, doubly=False)
            if hit:
                cnt_h1_fail += 1
                if cnt_h1_fail <= 3:
                    w_int = rational_approx(info[1], 1000)
                    wkA, _, _ = check_weak_all_subsets(adj, w_int, 3)
                    hc_ok, hc_def, hc_Z = check_hall_circ(adj, w_int)
                    print(f"  [*** H1 REFUTED (n={n}) ***] tag={tag} prime={is_prime_digraph(adj)} "
                          f"exact_wk={wkA} exact_HC={hc_ok}(def={hc_def}, Z={hc_Z}) w={w_int} edges={adj_to_edges(adj)}")

    print(f"\n  PART 4 SUMMARY ({len(seen_sig)} unique SC C_3-free perturbations):")
    print(f"    unw_dw_fail={cnt_unw_dw_fail}, 4b_feas={cnt_4b_feas} (fail={cnt_4b_fail}), "
          f"4c_feas={cnt_4c_feas} (fail={cnt_4c_fail}), H1_fail(on <=200)={cnt_h1_fail}")


if __name__ == "__main__":
    main()
