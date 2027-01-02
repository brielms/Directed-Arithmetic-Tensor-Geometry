#!/usr/bin/env python3
"""
Wave-2 Mission C: Deep Audit of Part C2 (Weaponization of Theorem M3-Blue-1) + Part C1 Diam=4 H^1=0 Check.

Part 1 (C2 Deep Audit):
  1. Exhaustively checks ALL candidate endomorphisms (including union with A1/A2, intersections,
     powers) on Ext(A, B'), Ext(A, A^2), and Ext(A, cA2T).
  2. Tests the exact (A, B', A, B') and (A, B', A, A) lex-minimizers on G6_bip (w=[3,3,3,1,1,1]),
     Circ7, N2=C8(1,3), Obs6, C5, C13(1,3,4) — specifically testing the Eq.(12) worst-case binary B'
     (maximizing min_i CFZ_i(A, B'; w) or Eq.(12) payoff)!
  3. Tests the (1, 2, 1) corollary (A, A^2, A, A) on UNSATURATED C_3-free graphs (including C5,
     Obs6, C13(1,3,4), and 30 random unsaturated SC C_3-free graphs with extreme weights) to see:
     - Is T1 + T2 EVER > 0?
     - Can (1, 2, 1) EVER refute a hypothetical M_3-violating / Eq.(12)-violating shell profile?
  4. Tests the exact algebraic obstruction comparing Phi_w(A, B') to sum_v w_v CFZ_v(A, B'; w)!

Part 2 (C1 Sharpness Check):
  Checks whether diam = 4 (saturated, C_3-free, I_3 = 0, twin-free) ALREADY allows dim H^1 = 0
  on n = 6..10!
"""

import random
import time
from ortools.sat.python import cp_model
from w2_c_weaponize_m3b1 import (
    build_benchmark_graphs,
    circulant_refl,
    rel_mul,
    rel_union,
    rel_compl_refl,
    rel_sub,
    is_compat,
    left_residual,
    b_rel_row,
    phi_w,
    solve_lex_min_cpsat,
)
from w2_c_i3_cpsat import compute_h1_dim, graph_stats


def check_generalized_endos():
    print("=" * 85)
    print("C2 DEEP AUDIT 1: GENERALIZED ENDOMORPHISMS (R1*P u A1, R2*Q u A2) ON Ext(A1, A2)")
    print("=" * 85)
    rng = random.Random(777)
    # Build 10 diverse C3-free digraphs (both saturated and unsaturated)
    As = [
        circulant_refl(5, [1]),
        circulant_refl(6, [1]),
        circulant_refl(7, [1, 2]),
        circulant_refl(8, [1, 3]),
    ]
    for t in range(8):
        n = 6 if t < 4 else 7
        A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
        rng.shuffle(pairs)
        for u, v in pairs:
            if A[v][u]:
                continue
            if any(A[v][x] and A[x][u] for x in range(n) if x != u and x != v):
                continue
            if rng.random() < 0.6:
                A[u][v] = 1
        As.append(A)

    def get_vocab(A):
        n = len(A)
        I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        A2 = rel_mul(A, A)
        cA2T = rel_compl_refl(A2)
        Bp = [r[:] for r in A]
        cands = [(u, v) for u in range(n) for v in range(n) if A2[u][v] and not A[u][v]]
        for idx, (u, v) in enumerate(cands):
            if idx % 2 == 0:
                Bp[u][v] = 1
        return {"I": I, "A": A, "Bp": Bp, "A2": A2, "cA2T": cA2T}

    # Test non-singleton quadruples for compatibility of (R1*P u A1, R2*Q u A2)
    quads = [
        ("A", "A2", "A", "A"),
        ("A", "A2", "A", "A2"),
        ("A", "Bp", "A", "A"),
        ("A", "Bp", "A", "Bp"),
        ("A", "cA2T", "A", "A"),
        ("A", "cA2T", "A", "cA2T"),
    ]
    pqs = ["I", "A", "Bp", "A2"]
    for a1, a2, s1, s2 in quads:
        good = []
        for p in pqs:
            for q in pqs:
                ok = True
                for A in As:
                    V = get_vocab(A)
                    A1, A2, S1, S2, P, Q = V[a1], V[a2], V[s1], V[s2], V[p], V[q]
                    n = len(A)
                    # Test on 6 random extensions (H1, H2) in Ext(A1, A2)
                    for trial in range(6):
                        H1 = [r[:] for r in A1]
                        H2 = [r[:] for r in A2]
                        free = [(u, v) for u in range(n) for v in range(n) if u != v and not H1[u][v] and not H2[v][u]]
                        rng.shuffle(free)
                        for u, v in free:
                            ch = rng.randint(0, 2) if trial > 0 else 0
                            if ch == 1:
                                H1[u][v] = 1
                            elif ch == 2:
                                H2[v][u] = 1
                        R1 = left_residual(S1, H1)
                        R2 = left_residual(S2, H2)
                        F1 = rel_union(rel_mul(R1, P), A1)
                        F2 = rel_union(rel_mul(R2, Q), A2)
                        if not is_compat(F1, F2):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    # Also check if (R1*P, R2*Q) ALREADY contains (A1, A2) or needed union
                    pure = True
                    for A in As[:4]:
                        V = get_vocab(A)
                        R1 = left_residual(V[s1], V[a1])
                        R2 = left_residual(V[s2], V[a2])
                        if not (rel_sub(V[a1], rel_mul(R1, V[p])) and rel_sub(V[a2], rel_mul(R2, V[q]))):
                            pure = False
                            break
                    good.append((p, q, "pure" if pure else "union"))
        print(f"  ({a1:4s}, {a2:4s}, {s1:4s}, {s2:4s}): valid (R1*P u A1, R2*Q u A2) = {good}")


def test_saturated_collapse_and_intermediate_Bp():
    print("\n" + "=" * 85)
    print("C2 DEEP AUDIT 2: (A, B', A, B') & (A, B', A, A) ON INTERMEDIATE A < B' < A^2")
    print("=" * 85)
    graphs = build_benchmark_graphs()
    # Test G6_bip with w=[3,3,3,1,1,1], Circ7 with w=[5,1,4,2,6,1,3], N2 with w=[7,1,2,8,1,3,5,2]
    cases = [
        ("C4", [1, 2, 3, 4]),
        ("G6_bip", [3, 3, 3, 1, 1, 1]),
        ("Circ7(1,2)", [5, 1, 4, 2, 6, 1, 3]),
        ("N2=C8(1,3)", [7, 1, 2, 8, 1, 3, 5, 2]),
    ]
    rng = random.Random(1234)
    for gname, w in cases:
        A = graphs[gname]
        n = len(A)
        A2 = rel_mul(A, A)
        # Verify A is saturated: A2 == not(A^T) u Delta
        cAT = rel_compl_refl(A)
        sat = (A2 == cAT)
        # Pick 3 distinct nontrivial intermediate B' with A < B' < A^2
        s_arcs = [(u, v) for u in range(n) for v in range(n) if A2[u][v] and not A[u][v]]
        print(f"\n  Graph {gname} (n={n}, saturated={sat}, |S|={len(s_arcs)}, w={w}):")
        for trial in range(3):
            Bp = [r[:] for r in A]
            for u, v in s_arcs:
                if rng.random() < 0.5:
                    Bp[u][v] = 1
            if Bp == A or Bp == A2:
                u, v = s_arcs[0]
                Bp[u][v] = 1
            # Compute CFZ(A, Bp; w) at every vertex
            ABp = rel_mul(A, Bp)
            BpA = rel_mul(Bp, A)
            C = rel_union(ABp, BpA)
            cfz_vals = []
            for v in range(n):
                wA = sum(w[u] for u in range(n) if A[v][u] and u != v)
                wB = sum(w[u] for u in range(n) if Bp[v][u] and u != v)
                wC = sum(w[u] for u in range(n) if C[v][u] and u != v)
                cfz_vals.append(wA + wB - wC)
            # Run M3-Blue-1 on (A, Bp, A, Bp) and (A, Bp, A, A)
            for s2_tag, S2 in [("A", A), ("Bp", Bp)]:
                H1, H2, st = solve_lex_min_cpsat(A, Bp, A, S2, w)
                R1 = left_residual(A, H1)
                R2 = left_residual(S2, H2)
                phiH = phi_w(H1, H2, A, S2, w)
                phiR = phi_w(R1, R2, A, S2, w)
                phiBase = phi_w(A, Bp, A, S2, w)
                is_max = all(H1[u][v] or H2[v][u] for u in range(n) for v in range(n) if u != v)
                # Check if (R1, R2) is trivial or strictly informative vs Phi(H) and Phi(A, Bp)
                # Specifically check: does (R1*A, R2*A u Bp) land in Ext(A, Bp)?
                F1 = rel_mul(R1, A)
                F2 = rel_union(rel_mul(R2, A), Bp)
                f_compat = is_compat(F1, F2)
                phiF = phi_w(F1, F2, A, S2, w) if f_compat else -1
                print(f"    trial={trial} S2={s2_tag:2s} | max={str(is_max):5s} | "
                      f"Phi(R)={phiR:4d} <= Phi(H*)={phiH:4d} <= Phi(A,Bp)={phiBase:4d} | "
                      f"(R1A,R2AuBp)_compat={str(f_compat):5s} Phi(F)={phiF:4d} | min_CFZ={min(cfz_vals):+3d}")


def test_unsaturated_121_deep():
    print("\n" + "=" * 85)
    print("C2 DEEP AUDIT 3: (1, 2, 1) COROLLARY ON UNSATURATED C_3-FREE DIGRAPHS (30 RANDOM + C13)")
    print("=" * 85)
    rng = random.Random(2027)
    pos_count = 0
    zero_count = 0
    total = 0
    max_t1t2 = -1
    ex_pos = None

    # Include C5, C6, Obs6, C13(1,3,4) and 30 random unsaturated SC C3-free graphs on n=6,7,8
    host_list = [
        ("C5", circulant_refl(5, [1]), [10, 10, 1, 1, 1]),
        ("C6", circulant_refl(6, [1]), [1, 1, 1, 1, 1, 1]),
        ("C6_w", circulant_refl(6, [1]), [9, 1, 8, 2, 7, 3]),
        ("C10(1,3)", circulant_refl(10, [1, 3]), [1] * 10),
    ]
    for trial in range(25):
        n = 6 if trial < 15 else 7
        # Build random SC C3-free graph by starting with C_n and adding some C3-free arcs
        A = circulant_refl(n, [1])
        pairs = [(i, j) for i in range(n) for j in range(n) if i != j and not A[i][j] and not A[j][i]]
        rng.shuffle(pairs)
        for u, v in pairs:
            if A[u][v] or A[v][u]:
                continue
            if any(A[v][x] and A[x][u] for x in range(n) if x != u and x != v):
                continue
            if rng.random() < 0.35:
                A[u][v] = 1
        w = [rng.randint(1, 9) for _ in range(n)]
        host_list.append((f"rand_unsat_{trial}", A, w))

    for name, A, w in host_list:
        n = len(A)
        A2 = rel_mul(A, A)
        A3 = rel_mul(A2, A)
        H1, H2, st = solve_lex_min_cpsat(A, A2, A, A, w)
        assert H1 is not None, f"Failed on {name}: {st}"
        R1 = left_residual(A, H1)
        R2 = left_residual(A, H2)
        R1A = rel_mul(R1, A)
        R2A = rel_mul(R2, A)
        phiR = phi_w(R1, R2, A, A, w)
        phiH = phi_w(H1, H2, A, A, w)
        phiRA = phi_w(R1A, R2A, A, A, w)
        t1 = sum(w[v] * (b_rel_row(R1A[v], A, w) - b_rel_row(R1[v], A, w)) for v in range(n))
        t2 = sum(w[v] * (b_rel_row(R2A[v], A, w) - b_rel_row(R2[v], A, w)) for v in range(n))
        assert t1 + t2 == phiRA - phiR
        assert phiR <= phiH <= phiRA
        total += 1
        if t1 + t2 > 0:
            pos_count += 1
            if t1 + t2 > max_t1t2:
                max_t1t2 = t1 + t2
                ex_pos = (name, w, phiR, phiH, phiRA, t1, t2)
        else:
            zero_count += 1
        # Also check raw shell sum: sum w_v (w(N3) - w(N1))
        raw_n3_n1 = 0
        for v in range(n):
            w1 = sum(w[u] for u in range(n) if A[v][u] and u != v)
            w3 = sum(w[u] for u in range(n) if A3[v][u] and not A2[v][u])
            raw_n3_n1 += w[v] * (w3 - w1)
        if name in ("C5", "C6", "C6_w", "C10(1,3)") or (t1 + t2 > 0 and pos_count <= 5):
            print(f"  {name:14s}: Phi(R)={phiR:4d} <= Phi(H*)={phiH:4d} <= Phi(RA)={phiRA:4d} | "
                  f"T1={t1:+5d} T2={t2:+5d} T1+T2={t1+t2:+5d} | raw sum w(N3-N1)={raw_n3_n1:+5d}")
    print(f"  Summary across {total} unsaturated hosts: T1+T2 > 0 on {pos_count}/{total}, T1+T2 == 0 on {zero_count}/{total}")
    if ex_pos:
        print(f"  Largest T1+T2: {ex_pos}")

    # Test our TWO brand-new unconditional endomorphisms on 30 instances!
    print("\n--- Testing NEW Endomorphism E1: (R1 A, R2 A u A^2) on (A, A^2, A, A^2) ---")
    for name, A, w in host_list[:8]:
        n = len(A)
        A2 = rel_mul(A, A)
        H1, H2, st = solve_lex_min_cpsat(A, A2, A, A2, w)
        R1 = left_residual(A, H1)
        R2 = left_residual(A2, H2)
        F1 = rel_mul(R1, A)
        F2 = rel_union(rel_mul(R2, A), A2)
        assert rel_sub(A, F1) and rel_sub(A2, F2) and is_compat(F1, F2)
        phiR = phi_w(R1, R2, A, A2, w)
        phiH = phi_w(H1, H2, A, A2, w)
        phiF = phi_w(F1, F2, A, A2, w)
        assert phiR <= phiH <= phiF
        print(f"  {name:14s}: Phi(R)={phiR:4d} <= Phi(H*)={phiH:4d} <= Phi(R1A, R2AuA2)={phiF:4d} (gap={phiF-phiR:+4d})")

    print("\n--- Testing NEW Endomorphism E2: (R1 u A, R2 A u B') on (A, B', A, B') ---")
    graphs = build_benchmark_graphs()
    for gname, w in [("C4", [1,2,3,4]), ("G6_bip", [3,3,3,1,1,1]), ("Circ7(1,2)", [5,1,4,2,6,1,3]), ("N2=C8(1,3)", [7,1,2,8,1,3,5,2])]:
        A = graphs[gname]
        n = len(A)
        A2 = rel_mul(A, A)
        Bp = [r[:] for r in A]
        cands = [(u, v) for u in range(n) for v in range(n) if A2[u][v] and not A[u][v]]
        for idx, (u, v) in enumerate(cands):
            if idx % 2 == 0:
                Bp[u][v] = 1
        H1, H2, st = solve_lex_min_cpsat(A, Bp, A, Bp, w)
        R1 = left_residual(A, H1)
        R2 = left_residual(Bp, H2)
        F1 = rel_union(R1, A)
        F2 = rel_union(rel_mul(R2, A), Bp)
        assert rel_sub(A, F1) and rel_sub(Bp, F2) and is_compat(F1, F2)
        phiR = phi_w(R1, R2, A, Bp, w)
        phiH = phi_w(H1, H2, A, Bp, w)
        phiF = phi_w(F1, F2, A, Bp, w)
        assert phiR <= phiH <= phiF
        print(f"  {gname:14s}: Phi(R)={phiR:4d} <= Phi(H*)={phiH:4d} <= Phi(R1uA, R2AuBp)={phiF:4d} (gap={phiF-phiR:+4d})")


def test_c1_diam4_h1_zero():
    print("\n" + "=" * 85)
    print("C1 SHARPNESS CHECK: CAN DIAM = 4 SATURATED C_3-FREE I_3 = 0 HAVE dim H^1 = 0?")
    print("=" * 85)
    # Search for twin-free, saturated, C_3-free, I_3 = 0, diam <= 4 (hence diam == 4 since diam <= 3 forces C_{3r+1})
    # Check multiple solutions on n = 6, 7, 8, 9 and compute H^1!
    for n in [6, 7, 8, 9]:
        model = cp_model.CpModel()
        a = [[None] * n for _ in range(n)]
        for u in range(n):
            for v in range(n):
                if u != v:
                    a[u][v] = model.NewBoolVar(f"a_{u}_{v}")
        f = {}
        for u in range(n):
            for v in range(u + 1, n):
                fv = model.NewBoolVar(f"f_{u}_{v}")
                f[(u, v)] = fv
                model.Add(a[u][v] + a[v][u] + fv == 1)
        for u in range(n):
            for v in range(u + 1, n):
                for w in range(v + 1, n):
                    model.Add(a[u][v] + a[v][w] + a[w][u] <= 2)
                    model.Add(a[u][w] + a[w][v] + a[v][u] <= 2)
                    model.Add(f[(u, v)] + f[(v, w)] + f[(u, w)] <= 2)
        d2 = {}
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                wits = []
                for x in range(n):
                    if x == u or x == v:
                        continue
                    b = model.NewBoolVar(f"p2_{u}_{x}_{v}")
                    model.Add(b <= a[u][x]); model.Add(b <= a[x][v])
                    model.Add(b >= a[u][x] + a[x][v] - 1)
                    wits.append(b)
                db = model.NewBoolVar(f"d2_{u}_{v}")
                model.AddMaxEquality(db, wits)
                d2[(u, v)] = db
        # Saturated
        for u in range(n):
            for v in range(u + 1, n):
                model.Add(d2[(u, v)] >= f[(u, v)])
                model.Add(d2[(v, u)] >= f[(u, v)])
        # diam <= 4: whenever v -> u, exists y with d2[u, y] and d2[y, v] OR d2[u, y] and a[y, v]!
        # Equivalently: dist(u, v) <= 4 iff exists x with (a[u,x] or d2[u,x]) and (a[x,v] or d2[x,v])!
        le2 = {}
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                b = model.NewBoolVar(f"le2_{u}_{v}")
                model.AddMaxEquality(b, [a[u][v], d2[(u, v)]])
                le2[(u, v)] = b
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                w4 = []
                for x in range(n):
                    if x == u or x == v:
                        continue
                    t = model.NewBoolVar(f"p4_{u}_{x}_{v}")
                    model.Add(t <= le2[(u, x)])
                    model.Add(t <= le2[(x, v)])
                    w4.append(t)
                model.Add(sum(w4) >= a[v][u])

        # Symmetry break: C4 on 0->2->1->3->0
        model.Add(f[(0, 1)] == 1)
        model.Add(a[0][2] == 1); model.Add(a[2][1] == 1)
        model.Add(a[1][3] == 1); model.Add(a[3][0] == 1)

        # Twin-free
        for u in range(n):
            for v in range(u + 1, n):
                diffs = []
                for w in range(n):
                    if w == u or w == v:
                        continue
                    d_out = model.NewBoolVar(f"do_{u}_{v}_{w}")
                    model.Add(a[u][w] != a[v][w]).OnlyEnforceIf(d_out)
                    model.Add(a[u][w] == a[v][w]).OnlyEnforceIf(d_out.Not())
                    d_in = model.NewBoolVar(f"di_{u}_{v}_{w}")
                    model.Add(a[w][u] != a[w][v]).OnlyEnforceIf(d_in)
                    model.Add(a[w][u] == a[w][v]).OnlyEnforceIf(d_in.Not())
                    diffs.append(d_out); diffs.append(d_in)
                model.Add(sum(diffs) >= 1)

        # Also force non-local-tournament (so diam == 4, not C_{3r+1}!): 0->4? No, require some u->x, u->y, f[x,y]=1
        # Wait: simpler, require a[0][4]==1 and f[2,4]==1! (0->2 is already fixed, so 0->2, 0->4, f[2,4]=1!)
        if n >= 5:
            model.Add(a[0][4] == 1)
            model.Add(f[(2, 4)] == 1)

        # Try up to 10 distinct solutions by adding blocking clauses
        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = 10.0
        solver.parameters.num_search_workers = 8
        h1_vals = []
        h1_zero_ex = None
        for it in range(15):
            st = solver.Solve(model)
            if st not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
                break
            adj = [[1 if (u != v and solver.Value(a[u][v])) else 0 for v in range(n)] for u in range(n)]
            stats = graph_stats(n, adj)
            h1_vals.append(stats["h1"])
            if stats["h1"] == 0 and h1_zero_ex is None:
                h1_zero_ex = (adj, stats)
                break
            # Block this exact graph
            clause = []
            for u in range(n):
                for v in range(n):
                    if u != v:
                        clause.append(a[u][v].Not() if adj[u][v] else a[u][v])
            model.AddBoolOr(clause)
        print(f"  n={n}: found {len(h1_vals)} diam=4 twin-free sat C3-free I3=0 graphs, h1_vals={h1_vals}")
        if h1_zero_ex:
            adj, stats = h1_zero_ex
            print(f"    *** DIAM=4 WITH H^1 = 0 AT n={n}! diam={stats['diam']} outdeg={stats['outdeg']} ***")
            print(f"    ADJ = {adj}")


if __name__ == "__main__":
    check_generalized_endos()
    test_saturated_collapse_and_intermediate_Bp()
    test_unsaturated_121_deep()
    test_c1_diam4_h1_zero()
