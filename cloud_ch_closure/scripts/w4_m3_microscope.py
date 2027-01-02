#!/usr/bin/env python3
"""W4-M3 3-Second Microscope: Exact Minimal Rational Polish of All Witnesses,
q=4 C_5[1,1,1,T_2,1] Check, Exhaustive n<=6 H1 Check, and Weighted-p Repair."""

from __future__ import annotations

from fractions import Fraction

from w4_m3_probe1 import (
    Mq_rows,
    build_g6_bip,
    build_g8_marc,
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
    transpose_mat,
)
from w4_m3_probe2 import adj_to_edges, exact_nullspace, is_prime_digraph, rational_approx
from w4_m3_probe3 import cutting_plane_lp, test_weak_breaks_hall_circ


def check_p_in_P_univ(adj: list[list[int]], w: list[int | Fraction], p: list[int | Fraction]):
    """Exact check whether p / sum(p) in P_univ(A, w) via Dinic max-flow."""
    from w4_m3_probe1 import Dinic
    n = len(adj)
    A = refl_mat(adj)
    E_compat = [(a, b) for a in range(n) for b in range(n) if a != b and A[b][a] == 0]
    non_arcs = [(i, k) for i in range(n) for k in range(n) if A[i][k] == 0]
    na_idx = {ik: idx for idx, ik in enumerate(non_arcs)}
    mE, mN = len(E_compat), len(non_arcs)
    src, snk = mE + mN, mE + mN + 1
    dinic = Dinic(snk + 1)
    tot_dem = sum(p[a] * w[b] for a, b in E_compat)
    tot_sup = sum(p[i] * w[k] for i, k in non_arcs)
    INF = (tot_dem + tot_sup) * 2 + 1
    for idx, (a, b) in enumerate(E_compat):
        dinic.add_edge(src, idx, p[a] * w[b])
    for idx, (i, k) in enumerate(non_arcs):
        dinic.add_edge(mE + idx, snk, p[i] * w[k])
    for idx, (a, b) in enumerate(E_compat):
        targets = set()
        for i in range(n):
            if A[i][a] and A[i][b] == 0:
                targets.add((i, b))
        for k in range(n):
            if A[b][k] and A[a][k] == 0:
                targets.add((a, k))
        for ik in targets:
            dinic.add_edge(idx, mE + na_idx[ik], INF)
    mf, _ = dinic.max_flow(src, snk)
    return (mf == tot_dem), tot_dem - mf


def main():
    g5 = enumerate_sc_c3free_noniso(5)
    g6 = enumerate_sc_c3free_noniso(6)

    print("=== 1. EXACT MINIMAL WITNESSES (q = 3) ===")

    # 1A: C_4 + source(4 -> {0, 1}) [Regime 1] and C_4 + source(4 -> {0}) [Regime 4a non-SC separation]
    for name, src_outs in [("C4_src01", [0, 1]), ("C4_src0", [0])]:
        adj = [[0] * 5 for _ in range(5)]
        for i in range(4):
            adj[i][(i + 1) % 4] = 1
        for t in src_outs:
            adj[4][t] = 1
        w = [1] * 5
        wkA, mnA, _ = check_weak_all_subsets(adj, w, 3)
        wkT, mnT, _ = check_weak_all_subsets(transpose_mat(adj), w, 3)
        M3 = Mq_rows(adj, 3)
        m3 = [sum(M3[i][j] * w[j] for j in range(5)) for i in range(5)]
        hc, hd, hZ = check_hall_circ(adj, w)
        uo, uv, uU = check_weak_sd_univ(adj, w)
        mo, mv, mU = check_weak_sd_M(adj, w)
        # Check repair p = [1,1,1,1,0] (on C_4)
        rep_ok, rep_gap = check_p_in_P_univ(adj, w, [1, 1, 1, 1, 0])
        print(f"  {name:10s} w={w}: Weak={wkA}({mnA}) WeakT={wkT}({mnT}) M3={m3} HC={hc}(def={hd},Z={hZ}) "
              f"P_univ={uo}(val={uv}) (M)={mo}(val={mv}) | p=[1,1,1,1,0] in P_univ: {rep_ok}")

    # 1B: A5_2 = C_4[1, 1, T_2, 1] (SC Doubly-Weak refutation of Regimes 1, 2, 3 at EXACT minimal n = 5!)
    A5_2 = g5[2]
    print(f"\n  A5_2 = C_4[1,1,T_2,1] edges={adj_to_edges(A5_2)}:")
    for w in ([2, 2, 1, 2, 1], [3, 3, 1, 3, 2]):
        wkA, mnA, _ = check_weak_all_subsets(A5_2, w, 3)
        wkT, mnT, _ = check_weak_all_subsets(transpose_mat(A5_2), w, 3)
        M3 = Mq_rows(A5_2, 3)
        M3T = Mq_rows(transpose_mat(A5_2), 3)
        m3 = [sum(M3[i][j] * w[j] for j in range(5)) for i in range(5)]
        m3T = [sum(M3T[i][j] * w[j] for j in range(5)) for i in range(5)]
        hc, hd, _ = check_hall_circ(A5_2, w)
        uo, uv, uU = check_weak_sd_univ(A5_2, w)
        mo, mv, mU = check_weak_sd_M(A5_2, w)
        # Try weighted-p repair: p in ker(M_3^T) or supported on C_4 {0,1,3,4} or {0,1,2,3}!
        kerT = exact_nullspace(M3T)
        p_cyc1 = [1, 1, 0, 1, 1]  # 0->1->4->3->0
        p_cyc2 = [1, 1, 1, 1, 0]  # 0->1->2->3->0
        r1, _ = check_p_in_P_univ(A5_2, w, p_cyc1)
        r2, _ = check_p_in_P_univ(A5_2, w, p_cyc2)
        print(f"    w={w} (sum={sum(w)}): Weak={wkA}({mnA}) WeakT={wkT}({mnT}) M3={m3} M3T={m3T} "
              f"HC={hc} P_univ={uo}({uv}) (M)={mo}({mv}) | p_cyc0143={r1}, p_cyc0123={r2}, ker(M3^T)={len(kerT)}")
        if wkA and wkT and not uo:
            print(f"      U_univ={uU} (eval={eval_univ_weighted_sum(A5_2, w, uU)}), U_M={mU} (eval={eval_M_weighted_sum(A5_2, w, mU)})")

    # 1C: A6_54 (PRIME SC Doubly-Weak refutation at EXACT minimal prime n = 6!)
    A6_54 = g6[54]
    print(f"\n  A6_54 (PRIME SC Doubly-Weak) edges={adj_to_edges(A6_54)}:")
    for w in ([2, 1, 1, 2, 1, 1], [3, 1, 2, 3, 1, 2]):
        wkA, mnA, _ = check_weak_all_subsets(A6_54, w, 3)
        wkT, mnT, _ = check_weak_all_subsets(transpose_mat(A6_54), w, 3)
        M3 = Mq_rows(A6_54, 3)
        M3T = Mq_rows(transpose_mat(A6_54), 3)
        m3 = [sum(M3[i][j] * w[j] for j in range(6)) for i in range(6)]
        m3T = [sum(M3T[i][j] * w[j] for j in range(6)) for i in range(6)]
        hc, hd, _ = check_hall_circ(A6_54, w)
        uo, uv, _ = check_weak_sd_univ(A6_54, w)
        mo, mv, _ = check_weak_sd_M(A6_54, w)
        # Check repair on 4-cycle 0->5->2->3->0
        r_cyc, _ = check_p_in_P_univ(A6_54, w, [1, 0, 1, 1, 0, 1])
        print(f"    w={w} (sum={sum(w)}): Weak={wkA}({mnA}) WeakT={wkT}({mnT}) M3={m3} M3T={m3T} "
              f"HC={hc} P_univ={uo}({uv}) (M)={mo}({mv}) | p_cyc0523={r_cyc}")

    # 1D: A6_31 (PRIME SC Tight-Singleton Weak: M_3 w = 0!)
    A6_31 = g6[31]
    ker31 = exact_nullspace(Mq_rows(A6_31, 3))
    ker31T = exact_nullspace(Mq_rows(transpose_mat(A6_31), 3))
    print(f"\n  A6_31 (PRIME SC Tight-Singleton Weak) edges={adj_to_edges(A6_31)}:")
    print(f"    ker(M_3)  = {[[str(x) for x in v] for v in ker31]}")
    print(f"    ker(M_3^T)= {[[str(x) for x in v] for v in ker31T]}")
    for w in ([2, 4, 4, 3, 1, 2], [2, 3, 3, 3, 1, 1], [4, 7, 7, 6, 1, 3]):
        wkA, mnA, xA = check_weak_all_subsets(A6_31, w, 3)
        wkT, mnT, xT = check_weak_all_subsets(transpose_mat(A6_31), w, 3)
        M3 = Mq_rows(A6_31, 3)
        M3T = Mq_rows(transpose_mat(A6_31), 3)
        m3 = [sum(M3[i][j] * w[j] for j in range(6)) for i in range(6)]
        m3T = [sum(M3T[i][j] * w[j] for j in range(6)) for i in range(6)]
        hc, hd, _ = check_hall_circ(A6_31, w)
        uo, uv, uU = check_weak_sd_univ(A6_31, w)
        mo, mv, mU = check_weak_sd_M(A6_31, w)
        # Test repair p in ker(M_3^T) = [1, 1, 1, 1, 0, 0] etc!
        r_c4, _ = check_p_in_P_univ(A6_31, w, [1, 1, 1, 1, 0, 0])
        r_c4b, _ = check_p_in_P_univ(A6_31, w, [0, 1, 1, 1, 0, 1])
        print(f"    w={w} (sum={sum(w)}): Weak={wkA}({mnA},X={xA}) WeakT={wkT}({mnT}) M3={m3} M3T={m3T} "
              f"HC={hc} P_univ={uo}({uv}) (M)={mo}({mv}) | p_0123={r_c4}, p_1235={r_c4b}")
        if wkA and all(v == 0 for v in m3) and not uo:
            print(f"      U_univ={uU} (eval={eval_univ_weighted_sum(A6_31, w, uU)})")
            print(f"      U_M   ={mU} (eval={eval_M_weighted_sum(A6_31, w, mU)})")

    # 1E: Check ALL 5 tight_dw graphs on n = 6!
    print("\n=== 2. ALL 5 n = 6 SC C_3-FREE GRAPHS WITH DOUBLY-WEAK + M_3 w = 0 ===")
    for idx, adj in enumerate(g6):
        st, _, w = cutting_plane_lp(adj, 3, [0.0] * 6, doubly=True, tight_A=True)
        if st == "optimal":
            print(f"  idx={idx:2d} prime={str(is_prime_digraph(adj)):5s} g={directed_girth(adj)} "
                  f"m={len(adj_to_edges(adj)):2d} edges={adj_to_edges(adj)}")

    # 1F: q = 4 (girth 5!) SC Doubly-Weak refutation: C_5[1, 1, 1, T_2, 1] (n = 6, girth = 5!)
    print("\n=== 3. q = 4 (GIRTH 5) SC DOUBLY-WEAK REFUTATION AT EXACT MINIMAL n = 6 ===")
    # C_5 on {0,1,2,{3,5},4} with internal arc 3->5!
    A6_q4 = [[0] * 6 for _ in range(6)]
    for u, v in [(0, 1), (1, 2), (2, 3), (2, 5), (3, 5), (3, 4), (5, 4), (4, 0)]:
        A6_q4[u][v] = 1
    w6_q4 = [2, 2, 2, 1, 2, 1]
    wkA, mnA, _ = check_weak_all_subsets(A6_q4, w6_q4, 4)
    wkT, mnT, _ = check_weak_all_subsets(transpose_mat(A6_q4), w6_q4, 4)
    M4 = Mq_rows(A6_q4, 4)
    M4T = Mq_rows(transpose_mat(A6_q4), 4)
    m4 = [sum(M4[i][j] * w6_q4[j] for j in range(6)) for i in range(6)]
    m4T = [sum(M4T[i][j] * w6_q4[j] for j in range(6)) for i in range(6)]
    hc, hd, _ = check_hall_circ(A6_q4, w6_q4)
    uo, uv, uU = check_weak_sd_univ(A6_q4, w6_q4)
    rep_q4, _ = check_p_in_P_univ(A6_q4, w6_q4, [1, 1, 1, 0, 1, 1])
    print(f"  C_5[1,1,1,T_2,1] (n=6, g={directed_girth(A6_q4)}, SC={is_strongly_connected(A6_q4)}), w={w6_q4}:")
    print(f"    Weak(4)={wkA}({mnA}), WeakT(4)={wkT}({mnT}), M4={m4}, M4T={m4T}")
    print(f"    Hall-Circ={hc}, P_univ={uo}(val={uv}, |U|={len(uU) if uU else 0}), repair p_C5={rep_q4}")

    # 1G: Quick H1 check on ALL 80 SC C_3-free graphs on n = 4, 5, 6!
    print("\n=== 4. EXHAUSTIVE H1 CHECK ON ALL 80 SC C_3-FREE (n <= 6): Weak(3,A,w) & SC => Hall-Circ(A,w)? ===")
    h1_fails = []
    for n, gl in [(4, [circulant(4, [1])]), (5, g5), (6, g6)]:
        for idx, adj in enumerate(gl):
            hit, info = test_weak_breaks_hall_circ(adj, 3, doubly=False)
            if hit:
                h1_fails.append((n, idx, info))
    print(f"  Exhaustive n <= 6 (80 SC C_3-free graphs): H1 counterexamples = {len(h1_fails)}")
    for n, idx, info in h1_fails[:5]:
        print(f"    n={n} idx={idx} opt={info[0]:.6f} Z={info[2]} w={[round(x,4) for x in info[1]]}")

    # 1H: Quick check of C_3 [2,1,1] and G6_bip [1,1,1,2,2,2] and A5_1 [1^5] and A5_2 [1^5]
    print("\n=== 5. EXACT HALL-CIRC <-> P_univ SEPARATION WITNESSES ===")
    c3 = circulant(3, [1])
    for name, adj, w in [
        ("C_3, w=[2,1,1]", c3, [2, 1, 1]),
        ("A5_1=C_4[1,1,I_2,1], w=1^5", g5[1], [1]*5),
        ("A5_2=C_4[1,1,T_2,1], w=1^5", g5[2], [1]*5),
        ("G6_bip, w=[1,1,1,2,2,2]", build_g6_bip(), [1, 1, 1, 2, 2, 2]),
        ("G8_marc, w=1^8", build_g8_marc(), [1]*8),
    ]:
        hc, hd, hZ = check_hall_circ(adj, w)
        uo, uv, _ = check_weak_sd_univ(adj, w)
        mo, mv, _ = check_weak_sd_M(adj, w) if directed_girth(adj) >= 4 else (None, None, None)
        print(f"  {name:28s}: HC={str(hc):5s}(def={hd},Z={hZ}) | P_univ={str(uo):5s}(val={uv}) | (M)={str(mo):5s}(val={mv})")


if __name__ == "__main__":
    main()
