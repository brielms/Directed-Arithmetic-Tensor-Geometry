#!/usr/bin/env python3
"""W3-M1-BLUE Exploration 2:
1. Canonical p candidates (with FIXED sign q_sink: M q >= 0!) on tournaments & general reflexive A.
2. Hunt for tournaments where BOTH T1_only AND T2_only fail, OR where factT2 fails!
3. Test structural reductions & monotonicities:
   - Theorem 2 (A_asym-out-closed reduction) exact test
   - Theorem 3 (Lexicographic substitution product certificate) exact test
   - Monotonicity tests: vertex deletion, arc addition, digon addition, non-edge -> digon
4. Exact rational inspection of P_univ(obs6^op, [14,9,4,3,11,4]) and P_univ(T, w) vertices!

Run with venv python -B.
"""

from __future__ import annotations

import itertools
import math
import os
import random
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

from w3_m1_blue_relaxation import (
    build_circ_tournament,
    build_g6_bip,
    build_g8_marc,
    build_handle_circle,
    build_obs6,
    build_paley_tournament,
    build_random_reflexive,
    build_random_tournament,
    build_univ_struct,
    solve_hall_flow,
)


def compute_fisher_q(A: np.ndarray, mode: str = "sink") -> np.ndarray:
    """Skew-symmetric tournament/asymmetric game matrix M_{ij} = 1_{i->j} - 1_{j->i}.
    mode='sink': M q >= 0  (i.e. q(N^+(i)) >= q(N^-(i)) for all i; equals e_s at a sink s!)
    mode='src' : M q <= 0  (i.e. q(N^-(i)) >= q(N^+(i)) for all i; equals e_r at a source r!)
    """
    n = A.shape[0]
    M = np.zeros((n, n))
    for i in range(n):
        for j in range(n):
            if A[i, j] == 1 and A[j, i] == 0:
                M[i, j] = 1.0
                M[j, i] = -1.0
    A_ub = -M if mode == "sink" else M
    # Find feasible point (and try to maximize min nonzero / analytic-ish via sum of slacks? Just LP!)
    res = linprog(
        np.zeros(n),
        A_ub=A_ub,
        b_ub=np.zeros(n),
        A_eq=np.ones((1, n)),
        b_eq=np.array([1.0]),
        bounds=[(0.0, 1.0)] * n,
        method="highs",
    )
    return res.x if res.success else np.ones(n) / n


def compute_rw_stationary(A: np.ndarray, w: np.ndarray, transpose: bool = False) -> np.ndarray | None:
    """Stationary distribution of w-weighted random walk on A_asym (or A^circ):
    P(i -> j) = w_j / sum_{u in N^+(i)} w_u. Returns None if any vertex has out-degree 0."""
    M = A.T if transpose else A
    n = M.shape[0]
    P = np.zeros((n, n))
    for i in range(n):
        outs = [j for j in range(n) if j != i and M[i, j] == 1 and M[j, i] == 0]
        if not outs:
            # Sink in A_asym -> return e_i!
            e = np.zeros(n)
            e[i] = 1.0
            return e
        tot = sum(w[j] for j in outs)
        for j in outs:
            P[i, j] = w[j] / tot
    # Solve pi^T (P - I) = 0, sum pi = 1 via LP (always finds a stationary distribution even if reducible!)
    A_eq = np.vstack([(P - np.eye(n)).T, np.ones((1, n))])
    b_eq = np.zeros(n + 1)
    b_eq[-1] = 1.0
    res = linprog(np.zeros(n), A_eq=A_eq, b_eq=b_eq, bounds=[(0.0, 1.0)] * n, method="highs")
    return res.x if res.success else None


def is_strongly_connected_asym(A: np.ndarray) -> bool:
    n = A.shape[0]
    for s in range(n):
        vis = {s}
        q = [s]
        while q:
            u = q.pop()
            for v in range(n):
                if v != u and A[u, v] == 1 and A[v, u] == 0 and v not in vis:
                    vis.add(v)
                    q.append(v)
        if len(vis) < n:
            return False
    return True


def build_random_sc_tournament(n: int, rng: random.Random) -> np.ndarray:
    for _ in range(500):
        A = build_random_tournament(n, rng)
        if is_strongly_connected_asym(A):
            return A
    return build_circ_tournament(n if n % 2 == 1 else n - 1)


def test_canonical_p_on_tournaments():
    print("=" * 84)
    print("PART 1: CANONICAL p CANDIDATES ON TOURNAMENTS (WITH CORRECT q_sink SIGN!)")
    print("=" * 84)
    rng = random.Random(20270310)
    obs6 = build_obs6()
    obs6_op = obs6.T.copy()
    T5 = build_circ_tournament(5)
    P7 = build_paley_tournament(7)

    cases = [
        ("obs6 (unif)", obs6, np.ones(6)),
        ("obs6^op (14,9,4,3,11,4)", obs6_op, np.array([14, 9, 4, 3, 11, 4], dtype=float)),
        ("obs6 (14,9,4,3,11,4)", obs6, np.array([14, 9, 4, 3, 11, 4], dtype=float)),
        ("T5 (1,2,3,4,5)", T5, np.array([1, 2, 3, 4, 5], dtype=float)),
        ("Paley_7 (1,9,2,8,3,7,4)", P7, np.array([1, 9, 2, 8, 3, 7, 4], dtype=float)),
    ]
    # Add 150 random SC tournaments (n=5..9) with harsh weights + 50 arbitrary random tournaments
    for i in range(150):
        n = rng.choice([5, 6, 7, 8, 9])
        A = build_random_sc_tournament(n, rng)
        sc = rng.choice([0.0, 1.5, 3.5, 6.0])
        w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
        cases.append((f"SC_T_{n}_{i}", A, w))
    for i in range(50):
        n = rng.choice([5, 6, 7, 8])
        A = build_random_tournament(n, rng)
        sc = rng.choice([0.0, 2.0, 5.0])
        w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
        cases.append((f"Rand_T_{n}_{i}", A, w))

    names = [
        "q_sink",
        "q_sink/w",
        "q_sink*w",
        "q_src",
        "q_src/w",
        "rw_pi",
        "rw_pi/w",
        "rwT_pi",
        "rwT_pi/w",
        "p=w",
        "p=1/w",
        "T1_only",
        "T2_only",
        "factT2",
    ]
    fails = {k: 0 for k in names}
    first_fail = {}
    both_t1_t2_fail = []

    for idx, (cname, A, w_raw) in enumerate(cases):
        w = w_raw / w_raw.sum()
        q_sink = compute_fisher_q(A, "sink")
        q_src = compute_fisher_q(A, "src")
        rw = compute_rw_stationary(A, w, False)
        rwT = compute_rw_stationary(A, w, True)

        def norm(v):
            v = np.maximum(v, 0.0)
            s = v.sum()
            return v / s if s > 0 else np.ones(len(v)) / len(v)

        cand_ps = {
            "q_sink": q_sink,
            "q_sink/w": norm(q_sink / w),
            "q_sink*w": norm(q_sink * w),
            "q_src": q_src,
            "q_src/w": norm(q_src / w),
            "rw_pi": rw,
            "rw_pi/w": norm(rw / w) if rw is not None else None,
            "rwT_pi": rwT,
            "rwT_pi/w": norm(rwT / w) if rwT is not None else None,
            "p=w": w,
            "p=1/w": norm(1.0 / w),
        }
        res_map = {}
        for k, pvec in cand_ps.items():
            if pvec is None:
                fails[k] += 1
                res_map[k] = 999.0
                continue
            r = solve_hall_flow(A, w, fixed_p=pvec)
            d = 999.0 if r is None else r["defect"]
            res_map[k] = d
            if d > 1e-7:
                fails[k] += 1
                if k not in first_fail:
                    first_fail[k] = (cname, d, A.shape[0])

        r_t1 = solve_hall_flow(A, w, allowed_types=(0, 1))
        r_t2 = solve_hall_flow(A, w, allowed_types=(0, 2))
        r_f2 = solve_hall_flow(A, w, factorize_type2=True)
        d1 = 999.0 if r_t1 is None else r_t1["defect"]
        d2 = 999.0 if r_t2 is None else r_t2["defect"]
        df2 = 999.0 if r_f2 is None else r_f2["defect"]
        if d1 > 1e-7:
            fails["T1_only"] += 1
            if "T1_only" not in first_fail:
                first_fail["T1_only"] = (cname, d1, A.shape[0])
        if d2 > 1e-7:
            fails["T2_only"] += 1
            if "T2_only" not in first_fail:
                first_fail["T2_only"] = (cname, d2, A.shape[0])
        if df2 > 1e-7:
            fails["factT2"] += 1
            if "factT2" not in first_fail:
                first_fail["factT2"] = (cname, df2, A.shape[0])
        if d1 > 1e-7 and d2 > 1e-7:
            both_t1_t2_fail.append((cname, d1, d2, A, w))

        if idx < 5:
            print(f"  [{cname:24s}] q_sink={res_map['q_sink']:.2e} | q_sink/w={res_map['q_sink/w']:.2e} | "
                  f"q_sink*w={res_map['q_sink*w']:.2e} | rw_pi={res_map['rw_pi']:.2e} | rw_pi/w={res_map['rw_pi/w']:.2e} | "
                  f"T1={d1:.2e} | T2={d2:.2e}")

    print(f"\nSUMMARY ACROSS {len(cases)} TOURNAMENTS (5 structured + 150 SC + 50 random):")
    for k in names:
        ff = first_fail.get(k, "NONE (0 FAILS!!)")
        print(f"  {k:12s}: fails = {fails[k]:3d}/{len(cases)} | first_fail = {ff}")
    print(f"  BOTH T1_only & T2_only failed simultaneously: {len(both_t1_t2_fail)}")


def hunt_hard_tournaments():
    """Actively hunt for tournaments where:
    (A) T1_only fails (like obs6^op) — test q_sink, q_sink/w, q_sink*w, rw_pi, rw_pi/w, T2_only, factT2 on them!
    (B) BOTH T1_only and T2_only fail simultaneously!
    (C) factT2 fails on a tournament!
    Also test lexicographic blowups like obs6^op[obs6, obs6, ...] and random/evolved weights on obs6^op, Paley_7, NearRegT_7/8!
    """
    print("\n" + "=" * 84)
    print("PART 2: ADVERSARIAL WEIGHT HUNT ON TOURNAMENTS (T1_only, T2_only, factT2, q_sink)")
    print("=" * 84)
    rng = random.Random(20270311)
    obs6 = build_obs6()
    obs6_op = obs6.T.copy()

    # Build a self-converse / dual-obstruction tournament: glue obs6 and obs6^op?
    # Wait: what about obs6^op[obs6, 1, 1, 1, 1, 1] (n=11) or C3[obs6, obs6^op, obs6^op]?
    def lex_blowup(base, fibers):
        offs = []
        tot = 0
        for f in fibers:
            offs.append(tot)
            tot += f.shape[0]
        G = np.zeros((tot, tot), dtype=int)
        for i in range(base.shape[0]):
            fi = fibers[i].shape[0]
            oi = offs[i]
            G[oi:oi+fi, oi:oi+fi] = fibers[i]
            for j in range(base.shape[0]):
                if i != j and base[i, j]:
                    fj = fibers[j].shape[0]
                    oj = offs[j]
                    G[oi:oi+fi, oj:oj+fj] = 1
        return G

    # Check if obs6^op with w_hard = [14,9,4,3,11,4] fails T1_only,
    # and obs6 with w_hard fails T2_only.
    # WAIT: What about G = obs6^op[obs6, obs6, obs6, obs6, obs6, obs6]?! (36v — too big)
    # Better: G = obs6^op with w_op = [14,9,4,3,11,4], replace vertex 0 (or each vertex) by small?
    # Wait: in obs6^op[obs6, 1, 1, 1, 1, 1] (n=11), can ANY single vertex win T1_only?
    # No if fiber weights = [14,9,4,3,11,4] — wait: a vertex inside obs6 has the SAME external neighborhood as vertex 0 of obs6^op, PLUS internal obs6 arcs!
    # Let's test obs6^op, Paley_7, and 10 random SC tournaments (n=6,7,8) with 200 random weights + obs6^op x obs6!
    I1 = np.array([[1]], dtype=int)
    C3 = np.array([[1, 1, 0], [0, 1, 1], [1, 0, 1]], dtype=int)
    # Test gluing: 2-blowup or 7-8v SC tournaments!
    # First test q_sink and q_sink/w and rw_pi/w on 500 random weights on obs6^op and obs6!
    for name, A in [("obs6^op", obs6_op), ("obs6", obs6), ("Paley_7", build_paley_tournament(7))]:
        n = A.shape[0]
        q_sink = compute_fisher_q(A, "sink")
        t1_fails = 0
        t2_fails = 0
        both_fails = 0
        qs_fails = 0
        qsw_fails = 0
        rw_fails = 0
        rww_fails = 0
        f2_fails = 0
        for trial in range(250):
            if trial == 0 and n == 6:
                w = np.array([14, 9, 4, 3, 11, 4], dtype=float)
            else:
                sc = rng.choice([1.0, 2.0, 3.5, 5.0])
                w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
            w /= w.sum()
            r1 = solve_hall_flow(A, w, allowed_types=(0, 1))
            r2 = solve_hall_flow(A, w, allowed_types=(0, 2))
            if r1["defect"] > 1e-7:
                t1_fails += 1
            if r2["defect"] > 1e-7:
                t2_fails += 1
            if r1["defect"] > 1e-7 and r2["defect"] > 1e-7:
                both_fails += 1
            if solve_hall_flow(A, w, fixed_p=q_sink)["defect"] > 1e-7:
                qs_fails += 1
            p_qsw = (q_sink / w); p_qsw /= p_qsw.sum()
            if solve_hall_flow(A, w, fixed_p=p_qsw)["defect"] > 1e-7:
                qsw_fails += 1
            rw = compute_rw_stationary(A, w, False)
            if solve_hall_flow(A, w, fixed_p=rw)["defect"] > 1e-7:
                rw_fails += 1
            p_rww = (rw / w); p_rww /= p_rww.sum()
            if solve_hall_flow(A, w, fixed_p=p_rww)["defect"] > 1e-7:
                rww_fails += 1
            if solve_hall_flow(A, w, factorize_type2=True)["defect"] > 1e-7:
                f2_fails += 1
        print(
            f"  [{name:8s}] 250 weights: T1_fail={t1_fails:3d} | T2_fail={t2_fails:3d} | BOTH={both_fails} | "
            f"q_sink={qs_fails:3d} | q_sink/w={qsw_fails:3d} | rw={rw_fails:3d} | rw/w={rww_fails:3d} | factT2={f2_fails}"
        )

    # Check if there exists a tournament where BOTH T1_only and T2_only fail!
    # Try gluing obs6 (w_obs6) and obs6^op (w_obs6) or random 7..9v tournaments with 200 weights!
    print("\n  Testing direct-product / glued tournaments for simultaneous T1 & T2 failure:")
    # Construct n=11: obs6^op with vertex 3 replaced by obs6? Wait: vertex 3 in obs6^op has d^+ = 2!
    # Even better: take tournament on 8, 9, 10 vertices containing both obs6 and obs6^op!
    # Let's build a 9-vertex tournament: take obs6^op (0..5) and add 3 vertices, or C3[obs6, obs6^op, I1] (n=13? wait n=13 is small!)
    # Wait: in C3[obs6, obs6^op, I1], I1 wins T1_only if w(obs6) <= w(obs6^op)! What if we put weights w(obs6) = 10, w(obs6^op) = 10, w(I1) = 1?
    # No, in C3 = 0->1->2->0, if w(0)=10, w(1)=10, w(2)=1, then at 1 (obs6^op): out is 2 (weight 1), in is 0 (weight 10) -> 1 <= 10!
    # Instead, put obs6 inside obs6^op? Let's test!
    # In obs6^op with W = [14, 9, 4, 3, 11, 4], NO vertex of obs6^op wins T1_only.
    # Replace ALL vertices with tiny copies? No, just replace the 3 vertices of obs6^op that win T2_only...
    # Wait: why did T2_only win on obs6^op with [14,9,4,3,11,4]? Let's check what p won T2_only on obs6^op!
    w_o = np.array([14, 9, 4, 3, 11, 4], dtype=float)
    w_o /= w_o.sum()
    r_t2_op = solve_hall_flow(obs6_op, w_o, allowed_types=(0, 2))
    print(f"    obs6^op (14,9,4,3,11,4) T2_only defect={r_t2_op['defect']:.2e}, p={np.round(r_t2_op['p'], 4).tolist()}")
    # WAIT A SECOND! On obs6^op, T2_only uses p = ? Let's check transpose duality!
    # (p, w) in T2_only(obs6^op) <=> (w, p) in T1_only(obs6)!!
    # So T2_only(obs6^op, w) holds <=> exists p such that w is a valid T1_only weight for (obs6, p)... wait:
    # NO! In T1_only(obs6, p_as_weight), the DEMAND at (a, b) is p'_a * w'_b where p' = w and w' = p!
    # Wait: in T1_only(obs6), you can pick ANY p' in Delta(V), e.g. p' = e_0!
    # For T2_only(obs6^op, w), p' is FIXED to w (which is strictly positive everywhere!), and you get to choose w' = p!
    # So T2_only(A, w) holds <=> exists p in Delta(V) such that EVERY vertex a with w_a > 0 satisfies Hall(A^T, a; p)!!
    # WHOA!! CHECK THAT!!
    # Test if T2_only(obs6, [14,9,4,3,11,4]) failed! YES, it failed (9.88e-03)!!
    # Now build G = obs6^op[obs6, I1, I1, I1, I1, I1] or test 600 random SC tournaments n=7,8,9!
    found_both = False
    for trial in range(400):
        n = rng.choice([7, 8, 9])
        A = build_random_sc_tournament(n, rng)
        w = np.array([math.exp(rng.uniform(-4.0, 4.0)) for _ in range(n)])
        w /= w.sum()
        r1 = solve_hall_flow(A, w, allowed_types=(0, 1))
        if r1["defect"] > 1e-7:
            r2 = solve_hall_flow(A, w, allowed_types=(0, 2))
            if r2["defect"] > 1e-7:
                print(f"    *** FOUND TOURNAMENT WHERE BOTH T1_only & T2_only FAIL!! n={n} d1={r1['defect']:.4e} d2={r2['defect']:.4e} ***")
                found_both = True
                break
    if not found_both:
        print("    (0/400 random SC tournaments had simultaneous T1 & T2 failure — trying structured blowup!)")
        # Construct structured blowup: take G = obs6^op with vertex 0 blown up to obs6, or ALL vertices?
        # Wait: in obs6^op, if we blow up vertex 0 -> obs6 with internal weight [14,9,4,3,11,4],
        # and keep total fiber weights [14,9,4,3,11,4] for obs6^op, wait:
        # For T2_only on G = obs6^op[obs6, I1^5]: every vertex x in fiber 0 has w(x) > 0,
        # so by transpose duality, T2_only(G, w) requires p restricted to fiber 0 to satisfy T1_only at ALL 6 vertices of obs6^T = obs6^op simultaneously!!
        # Wait: can p = 0 on fiber 0? If p = 0 on fiber 0, then inside fiber 0 all supplies/demands vanish?
        # No! In T2_only, demand at (a->b) is p_a w_b, supply at (i, b) is p_i w_b!
        # Let's just TEST obs6^op[obs6, I1^5] AND obs6[obs6^op, I1^5] AND obs6^op[obs6, obs6, ...] right now!
        for bname, base, fib in [
            ("obs6^op[obs6,1^5]", obs6_op, [obs6, I1, I1, I1, I1, I1]),
            ("obs6^op[obs6^2,1^4]", obs6_op, [obs6, obs6, I1, I1, I1, I1]),
            ("obs6^op[obs6^3,1^3]", obs6_op, [obs6, obs6, obs6, I1, I1, I1]),
            ("obs6[obs6^op,1^5]", obs6, [obs6_op, I1, I1, I1, I1, I1]),
            ("obs6[obs6^op^3,1^3]", obs6, [obs6_op, obs6_op, obs6_op, I1, I1, I1]),
        ]:
            G = lex_blowup(base, fib)
            # Assign fiber weights [14,9,4,3,11,4] and internal weights [14,9,4,3,11,4]
            W_base = [14, 9, 4, 3, 11, 4]
            w_list = []
            for idx_f, f in enumerate(fib):
                if f.shape[0] == 1:
                    w_list.append(float(W_base[idx_f]))
                else:
                    for wi in W_base:
                        w_list.append(float(W_base[idx_f]) * float(wi) / 45.0)
            wG = np.array(w_list); wG /= wG.sum()
            r1 = solve_hall_flow(G, wG, allowed_types=(0, 1))
            r2 = solve_hall_flow(G, wG, allowed_types=(0, 2))
            rf = solve_hall_flow(G, wG)
            rf2 = solve_hall_flow(G, wG, factorize_type2=True)
            print(f"    [{bname:22s}] n={G.shape[0]:2d}: full={rf['defect']:.2e} | T1={r1['defect']:.2e} | T2={r2['defect']:.2e} | factT2={rf2['defect']:.2e}")


def test_monotonicities_and_reductions():
    print("\n" + "=" * 84)
    print("PART 3: STRUCTURAL REDUCTIONS & MONOTONICITY TESTS")
    print("=" * 84)
    rng = random.Random(20270312)

    # 3A: Test Theorem 2 (A_asym-out-closed) & Theorem 3 (Lexicographic substitution) directly
    obs6 = build_obs6()
    obs6_op = obs6.T.copy()
    G6 = build_g6_bip()

    # Test if adding an arc (0,0)->(1,0), turning an arc into a digon, or turning a non-edge into a digon
    # preserves P_univ(A, w) (i.e. does p in P_univ(A, w) remain in P_univ(A', w)?)
    ops = ["nonedge_to_arc", "nonedge_to_digon", "arc_to_digon", "digon_to_arc", "digon_to_nonedge", "arc_to_nonedge"]
    pres = {op: [0, 0] for op in ops}  # [preserved, total]
    for trial in range(80):
        n = 6
        A = build_random_reflexive(n, rng, p_arc=0.45, p_dig=0.2)
        w = np.array([math.exp(rng.uniform(-2.0, 2.0)) for _ in range(n)])
        w /= w.sum()
        r0 = solve_hall_flow(A, w)
        p0 = r0["p"]
        for i in range(n):
            for j in range(i + 1, n):
                a_ij, a_ji = int(A[i, j]), int(A[j, i])
                if a_ij == 0 and a_ji == 0:
                    # nonedge -> arc
                    A1 = A.copy(); A1[i, j] = 1
                    pres["nonedge_to_arc"][1] += 1
                    if solve_hall_flow(A1, w, fixed_p=p0)["defect"] < 1e-7:
                        pres["nonedge_to_arc"][0] += 1
                    # nonedge -> digon
                    A2 = A.copy(); A2[i, j] = A2[j, i] = 1
                    pres["nonedge_to_digon"][1] += 1
                    if solve_hall_flow(A2, w, fixed_p=p0)["defect"] < 1e-7:
                        pres["nonedge_to_digon"][0] += 1
                elif a_ij + a_ji == 1:
                    # arc -> digon
                    A1 = A.copy(); A1[i, j] = A1[j, i] = 1
                    pres["arc_to_digon"][1] += 1
                    if solve_hall_flow(A1, w, fixed_p=p0)["defect"] < 1e-7:
                        pres["arc_to_digon"][0] += 1
                    # arc -> nonedge
                    A2 = A.copy(); A2[i, j] = A2[j, i] = 0
                    pres["arc_to_nonedge"][1] += 1
                    if solve_hall_flow(A2, w, fixed_p=p0)["defect"] < 1e-7:
                        pres["arc_to_nonedge"][0] += 1
                else:
                    # digon -> arc
                    A1 = A.copy(); A1[j, i] = 0
                    pres["digon_to_arc"][1] += 1
                    if solve_hall_flow(A1, w, fixed_p=p0)["defect"] < 1e-7:
                        pres["digon_to_arc"][0] += 1
                    # digon -> nonedge
                    A2 = A.copy(); A2[i, j] = A2[j, i] = 0
                    pres["digon_to_nonedge"][1] += 1
                    if solve_hall_flow(A2, w, fixed_p=p0)["defect"] < 1e-7:
                        pres["digon_to_nonedge"][0] += 1
                break
            break

    print("  Fixed-p preservation under single-pair surgeries (80 random n=6 reflexive):")
    for op, (ok, tot) in pres.items():
        print(f"    {op:18s}: {ok:3d}/{tot:3d} preserved")

    # 3B: Test VERTEX DELETION lifting!
    # Wait: if we delete vertex v from (A, w), take p' in P_univ(A-v, w-v), pad p'_v = 0,
    # when does p' fail on (A, w)? Whenever some u in supp(p') has an asymmetric arc u -> v!
    # What if we test: does EVERY (A, w) have a vertex v such that P_univ(A, w) intersects {p_v = 0}?
    # NO! We already saw on G8_marc that p_0, p_1, p_2 > 0 ALWAYS, while p_4 = p_5 = 0 ALWAYS;
    # on obs6^op (14,9,4,3,11,4), p_0 >= 0.010 and p_3 >= 0.048 ALWAYS, while p_1, p_2, p_4, p_5 can be 0!
    # WAIT A SECOND!! CHECK IF THERE ALWAYS EXISTS A VERTEX v WITH min_{p in P_univ} p_v == 0!!
    print("\n  Checking whether P_univ(A, w) ALWAYS touches the boundary of Delta(V) (exists v with p_v = 0):")
    strict_interior_hits = 0
    for trial in range(100):
        n = rng.choice([4, 5, 6, 7])
        A = build_random_sc_tournament(n, rng) if trial < 50 else build_random_reflexive(n, rng, 0.5, 0.1)
        w = np.array([math.exp(rng.uniform(-3.0, 3.0)) for _ in range(n)])
        w /= w.sum()
        # Check if any subset of size n-1 works
        any_boundary = False
        for v in range(n):
            supp = [i for i in range(n) if i != v]
            r = solve_hall_flow(A, w, support_subset=supp)
            if r is not None and r["defect"] < 1e-7:
                any_boundary = True
                break
        if not any_boundary:
            strict_interior_hits += 1
            print(f"    *** STRICT INTERIOR P_univ FOUND! trial={trial}, n={n} ***")
    print(f"  Strict interior P_univ hits in 100 trials: {strict_interior_hits}/100")


def inspect_exact_obs6op():
    """Inspect exact rational vertices & flows of obs6^op with w = [14,9,4,3,11,4]!"""
    print("\n" + "=" * 84)
    print("PART 4: EXACT SADDLE ANATOMY OF obs6^op (w = [14,9,4,3,11,4])")
    print("=" * 84)
    obs6 = build_obs6()
    obs6_op = obs6.T.copy()
    w = np.array([14, 9, 4, 3, 11, 4], dtype=float)
    w_norm = w / w.sum()

    # Check ALL 2^6 - 1 nonempty subsets of vertices!
    print("  Feasible minimal supports of P_univ(obs6^op, [14,9,4,3,11,4]):")
    min_supps = []
    for k in range(1, 7):
        for comb in itertools.combinations(range(6), k):
            if any(set(ms).issubset(comb) for ms in min_supps):
                continue
            r = solve_hall_flow(obs6_op, w_norm, support_subset=list(comb))
            if r is not None and r["defect"] < 1e-9:
                min_supps.append(comb)
                p_rat = [Fraction(x).limit_denominator(1000) for x in r["p"]]
                print(f"    k={k}, supp={list(comb)}: p ~= {[str(x) for x in p_rat]}")

    # Inspect exact flow for p = w = [14,9,4,3,11,4]/45 and for p = q_sink/w and for p = 1/w!
    q_sink = compute_fisher_q(obs6_op, "sink")
    print(f"\n  q_sink(obs6^op) = {[str(Fraction(x).limit_denominator(100)) for x in q_sink]}")
    q_src = compute_fisher_q(obs6_op, "src")
    print(f"  q_src (obs6^op) = {[str(Fraction(x).limit_denominator(100)) for x in q_src]}")
    rw = compute_rw_stationary(obs6_op, w_norm, False)
    print(f"  rw_pi (obs6^op) = {[str(Fraction(x).limit_denominator(1000)) for x in rw]}")

    # Inspect exact nonzero flow edges for p = [14,9,4,3,11,4]/45 on obs6^op
    r_pw = solve_hall_flow(obs6_op, w_norm, fixed_p=w_norm)
    print(f"\n  At p = w on obs6^op: defect = {r_pw['defect']:.2e}")
    nz_t1 = 0
    nz_t2 = 0
    for fi, val in enumerate(r_pw["f"]):
        if val > 1e-7:
            nk_i, ei, ft = r_pw["act_edges"][fi]
            if ft == 1:
                nz_t1 += 1
            elif ft == 2:
                nz_t2 += 1
    print(f"  Nonzero flow edges at p=w: Type-1={nz_t1}, Type-2={nz_t2}")


if __name__ == "__main__":
    t0 = time.time()
    test_canonical_p_on_tournaments()
    hunt_hard_tournaments()
    test_monotonicities_and_reductions()
    inspect_exact_obs6op()
    print(f"\nTotal time: {time.time() - t0:.2f}s")
