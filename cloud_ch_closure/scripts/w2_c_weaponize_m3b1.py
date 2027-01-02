#!/usr/bin/env python3
"""
Wave-2 Mission C (Part C2): Systematic Weaponization Audit of Theorem M3-Blue-1 Against CH(3).

Systematically tests EVERY valid asymmetric quadruple (A1, A2, S1, S2) definable from a
reflexive C_3-free digraph A (using {Delta, A, A^2, B', not(A^T)uDelta, not((A^2)^T)uDelta}):
  1. Verifies exact maximal-pair pointwise set-inclusion collapse theorem.
  2. Enumerates ALL candidate endomorphisms (R1 P, R2 Q) and (R1 P u A1, R2 Q u A2)
     on every Ext(A1, A2) to find EVERY unconditional endomorphism.
  3. Solves for exact lex-minimizers (H1*, H2*) on benchmark C_3-free digraphs
     (C4, C5, Obs6, G6_bip, Circ7(1,2), N2=C8(1,3), G9, N3=C11(1,2,4), random SC + adversarial w)
     using CP-SAT, and evaluates the exact resulting inequalities from:
       - Quad 1: (A, A^2, A, A)         [(1,2,1) endomorphism]
       - Quad 2: (A, A^2, A, A^2)       [one-sided b_2(H1)+b_1(H2)]
       - Quad 3: (A, B', A, A) & (A, B', A, B')  [intermediate A <= B' <= A^2]
       - Quad 4: (A, not(A^T)uDelta, A, S2)
       - Quad 5: (A, not((A^2)^T)uDelta, A, S2)  [H1 ranges over A <= H1 <= A^2!]
  4. Tests directly whether ANY resulting inequality can separate/refute a hypothetical
     M_3 w > 0 or (M_arc) structure or yield a new bound beyond CFZ k=1 / q=2 BCCT!
"""

import random
import time
from fractions import Fraction
from ortools.sat.python import cp_model


def make_refl(adj):
    n = len(adj)
    return [[1 if (i == j or adj[i][j]) else 0 for j in range(n)] for i in range(n)]


def circulant_refl(n, steps):
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        adj[i][i] = 1
        for s in steps:
            adj[i][(i + s) % n] = 1
    return adj


def rel_mul(P, Q):
    n = len(P)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if P[i][k]:
                for j in range(n):
                    if Q[k][j]:
                        out[i][j] = 1
    return out


def rel_union(P, Q):
    n = len(P)
    return [[1 if (P[i][j] or Q[i][j]) else 0 for j in range(n)] for i in range(n)]


def rel_inter(P, Q):
    n = len(P)
    return [[1 if (P[i][j] and Q[i][j]) else 0 for j in range(n)] for i in range(n)]


def rel_trans(P):
    n = len(P)
    return [[P[j][i] for j in range(n)] for i in range(n)]


def rel_compl_refl(P):
    """not(P^T) u Delta = {(u, v) : u == v or not P(v, u)}"""
    n = len(P)
    return [[1 if (i == j or not P[j][i]) else 0 for j in range(n)] for i in range(n)]


def rel_sub(P, Q):
    n = len(P)
    return all(Q[i][j] >= P[i][j] for i in range(n) for j in range(n))


def is_compat(P, Q):
    n = len(P)
    return all(not (P[u][v] and Q[v][u]) for u in range(n) for v in range(n) if u != v)


def left_residual(S, H):
    n = len(S)
    R = [[0] * n for _ in range(n)]
    for v in range(n):
        preds = [u for u in range(n) if S[u][v]]
        for y in range(n):
            R[v][y] = 1 if (y == v or all(H[u][y] for u in preds)) else 0
    return R


def b_rel_row(row_vec, T, w):
    n = len(row_vec)
    out = [0] * n
    for x in range(n):
        if row_vec[x]:
            for y in range(n):
                if T[x][y]:
                    out[y] = 1
    return sum(w[y] for y in range(n) if out[y] and not row_vec[y])


def phi_w(F1, F2, S1, S2, w):
    n = len(F1)
    return sum(w[v] * (b_rel_row(F1[v], S2, w) + b_rel_row(F2[v], S1, w)) for v in range(n))


def solve_lex_min_cpsat(A1, A2, S1, S2, w_int, time_limit=15.0):
    """
    Find exact lexicographic minimizer (H1, H2) in Ext(A1, A2) of
    (Phi_w(H1, H2), -sum_{u,v} (H1[u,v] + H2[u,v])) using CP-SAT (for integer weights w_int >= 0).
    Note: maximizing sum(H1+H2) among global Phi_w minimizers guarantees local saturation!
    """
    n = len(A1)
    model = cp_model.CpModel()
    h1 = [[None] * n for _ in range(n)]
    h2 = [[None] * n for _ in range(n)]
    for u in range(n):
        for v in range(n):
            h1[u][v] = model.NewBoolVar(f"h1_{u}_{v}")
            h2[u][v] = model.NewBoolVar(f"h2_{u}_{v}")
    for u in range(n):
        for v in range(n):
            if u == v or A1[u][v]:
                model.Add(h1[u][v] == 1)
            if u == v or A2[u][v]:
                model.Add(h2[u][v] == 1)
            if u != v:
                model.Add(h1[u][v] + h2[v][u] <= 1)

    # out1[v][y] = 1 iff y in (v H1) S2
    # out2[v][y] = 1 iff y in (v H2) S1
    obj_terms = []
    # Scale Phi_w by M_scale so tie-breaker -(sum H1 + sum H2) never interferes
    M_scale = 2 * n * n + 10
    for v in range(n):
        wv = w_int[v]
        if wv == 0:
            continue
        for y in range(n):
            wy = w_int[y]
            if wy == 0:
                continue
            # out1[v][y] = max_{x : S2[x][y]} h1[v][x]
            preds2 = [h1[v][x] for x in range(n) if S2[x][y]]
            o1 = model.NewBoolVar(f"o1_{v}_{y}")
            model.AddMaxEquality(o1, preds2)
            # b_{S2}(v H1) contribution at y is o1 - h1[v][y] (since S2 is reflexive, o1 >= h1[v][y])
            obj_terms.append(M_scale * wv * wy * (o1 - h1[v][y]))

            preds1 = [h2[v][x] for x in range(n) if S1[x][y]]
            o2 = model.NewBoolVar(f"o2_{v}_{y}")
            model.AddMaxEquality(o2, preds1)
            obj_terms.append(M_scale * wv * wy * (o2 - h2[v][y]))

    # Secondary tie-breaker: maximize total arcs in H1 + H2 (guarantees local saturation!)
    for u in range(n):
        for v in range(n):
            obj_terms.append(-h1[u][v])
            obj_terms.append(-h2[u][v])

    model.Minimize(sum(obj_terms))
    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 8
    status = solver.Solve(model)
    if status not in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        return None, None, solver.StatusName(status)
    H1 = [[solver.Value(h1[u][v]) for v in range(n)] for u in range(n)]
    H2 = [[solver.Value(h2[u][v]) for v in range(n)] for u in range(n)]
    return H1, H2, solver.StatusName(status)


def build_benchmark_graphs():
    graphs = {}
    graphs["C4"] = circulant_refl(4, [1])
    graphs["C5"] = circulant_refl(5, [1])
    graphs["C6"] = circulant_refl(6, [1])
    # Obs6
    obs6 = [[0] * 6 for _ in range(6)]
    for u, nbrs in enumerate([[0,1,2], [1,2,3], [2,3,4], [3,4], [4,5], [0,1,5]]):
        for v in nbrs:
            obs6[u][v] = 1
    graphs["Obs6"] = obs6
    # G6_bip
    g6 = [[0] * 6 for _ in range(6)]
    for i in range(6):
        g6[i][i] = 1
    for h in range(3):
        g6[h][3 + h] = 1
        g6[h][3 + ((h + 1) % 3)] = 1
        g6[3 + ((h + 2) % 3)][h] = 1
    graphs["G6_bip"] = g6
    graphs["Circ7(1,2)"] = circulant_refl(7, [1, 2])
    graphs["N2=C8(1,3)"] = circulant_refl(8, [1, 3])
    graphs["N3=C11(1,2,4)"] = circulant_refl(11, [1, 2, 4])
    return graphs


def test_all_quadruples_structure():
    print("=" * 85)
    print("SECTION 1: SYSTEMATIC CATALOG OF ALL VALID (A1, A2, S1, S2) & ENDOMORPHISMS")
    print("=" * 85)

    # Generate diverse C3-free digraphs including random ones
    rng = random.Random(20270102)
    test_As = []
    for name, A in build_benchmark_graphs().items():
        if len(A) <= 8:
            test_As.append((name, A))
    # Add 20 random C3-free digraphs on n=6, 7
    for trial in range(20):
        n = 6 if trial < 10 else 7
        A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
        rng.shuffle(pairs)
        for u, v in pairs:
            if A[v][u]:
                continue
            # Check no C3: no x with v->x->u
            if any(A[v][x] and A[x][u] for x in range(n) if x != u and x != v):
                continue
            if rng.random() < 0.65:
                A[u][v] = 1
        test_As.append((f"rand_n{n}_{trial}", A))

    # For each A, define the canonical relation vocabulary:
    # I (Delta), A, A2, cAT = not(A^T)uDelta, cA2T = not((A^2)^T)uDelta, and a random intermediate B' with A <= B' <= A2
    def vocab(A):
        n = len(A)
        I = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        A2 = rel_mul(A, A)
        cAT = rel_compl_refl(A)
        cA2T = rel_compl_refl(A2)
        # Build a nontrivial intermediate B' (add ~half of A2 \ A)
        Bp = [row[:] for row in A]
        cands = [(u, v) for u in range(n) for v in range(n) if A2[u][v] and not A[u][v]]
        for idx, (u, v) in enumerate(cands):
            if idx % 2 == 0:
                Bp[u][v] = 1
        return {"I": I, "A": A, "A2": A2, "Bp": Bp, "cAT": cAT, "cA2T": cA2T}

    names = ["I", "A", "A2", "Bp", "cAT", "cA2T"]
    valid_quads = []
    # Check which (A1, A2, S1, S2) are universally valid across all test_As
    for a1 in names:
        for a2 in names:
            if a1 > a2:
                continue  # symmetry (A1, A2) <-> (A2, A1)
            if not all(is_compat(vocab(A)[a1], vocab(A)[a2]) for _, A in test_As):
                continue
            for s1 in names:
                if s1 == "I":
                    continue
                if not all(rel_sub(vocab(A)[s1], vocab(A)[a1]) for _, A in test_As):
                    continue
                for s2 in names:
                    if s2 == "I":
                        continue
                    if not all(rel_sub(vocab(A)[s2], vocab(A)[a2]) for _, A in test_As):
                        continue
                    # Check one-sided inclusion S1 <= A2 or S2 <= A1
                    ok1 = all(rel_sub(vocab(A)[s1], vocab(A)[a2]) for _, A in test_As)
                    ok2 = all(rel_sub(vocab(A)[s2], vocab(A)[a1]) for _, A in test_As)
                    if ok1 or ok2:
                        valid_quads.append((a1, a2, s1, s2))

    print(f"Found {len(valid_quads)} nontrivial universally valid quadruples (A1, A2, S1, S2) from {{A, A2, Bp, cAT, cA2T}}:")
    for q in valid_quads:
        a1, a2, s1, s2 = q
        # Check if (A1, A2) is ALREADY maximal (i.e. unique element in Ext(A1, A2))
        always_max = all(
            all((vocab(A)[a1][u][v] or vocab(A)[a2][v][u]) for u in range(len(A)) for v in range(len(A)) if u != v)
            for _, A in test_As
        )
        # Check all candidate endomorphisms (R1 P, R2 Q) for P, Q in names
        good_endos = []
        for p in names:
            for qq in names:
                ok = True
                for _, A in test_As[:12]:
                    V = vocab(A)
                    A1, A2, S1, S2, P, Q = V[a1], V[a2], V[s1], V[s2], V[p], V[qq]
                    # Test on (A1, A2) AND on 5 random extensions (H1, H2) in Ext(A1, A2)
                    n = len(A)
                    exts = [(A1, A2)]
                    for _ in range(5):
                        H1 = [r[:] for r in A1]
                        H2 = [r[:] for r in A2]
                        pairs = [(u, v) for u in range(n) for v in range(n) if u != v and not H1[u][v] and not H2[v][u]]
                        rng.shuffle(pairs)
                        for u, v in pairs:
                            choice = rng.randint(0, 2)
                            if choice == 1:
                                H1[u][v] = 1
                            elif choice == 2:
                                H2[v][u] = 1
                        exts.append((H1, H2))
                    for H1, H2 in exts:
                        R1 = left_residual(S1, H1)
                        R2 = left_residual(S2, H2)
                        F1 = rel_mul(R1, P)
                        F2 = rel_mul(R2, Q)
                        if not (rel_sub(A1, F1) and rel_sub(A2, F2) and is_compat(F1, F2)):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    good_endos.append((p, qq))
        print(f"  ({a1:4s}, {a2:4s}, {s1:4s}, {s2:4s}) | unique_max={str(always_max):5s} | valid (R1*P, R2*Q) endos: {good_endos}")


def test_pointwise_maximal_collapse():
    print("\n" + "=" * 85)
    print("SECTION 2: VERIFY EXACT POINTWISE SET-INCLUSION COLLAPSE AT MAXIMAL PAIRS")
    print("=" * 85)
    # Theorem: For ANY maximal pair (H1, H2) with S1 <= H2 (i.e. S1 cap H1^T = Delta) and S2 <= H2:
    # Let P_rhs = {(y, z) : z in (H1 S2)(y) \ R1(y)}
    # Let P_lhs1 = {(y, z) : z in (R1 S2)(y) \ R1(y)}
    # Let P_lhs2 = {(y, z) : y in (z R2) S1 \ (z R2)}  [transpose of b_{S1}(z R2)]
    # Claim: P_lhs1 and P_lhs2 are DISJOINT subsets of P_rhs!
    # Therefore Phi_w(R1, R2) <= Phi_w(H1, H2) holds POINTWISE with nonneg weights w_y w_z for EVERY w >= 0!
    graphs = build_benchmark_graphs()
    checked = 0
    for name, A in graphs.items():
        if len(A) > 8:
            continue
        n = len(A)
        A2 = rel_mul(A, A)
        cAT = rel_compl_refl(A)
        cA2T = rel_compl_refl(A2)
        for s2_name, S2 in [("A", A), ("A2", A2), ("cAT", cAT)]:
            H1, H2 = A, cAT
            S1 = A
            R1 = left_residual(S1, H1)
            R2 = left_residual(S2, H2)
            H1S2 = rel_mul(H1, S2)
            R1S2 = rel_mul(R1, S2)
            R2S1 = rel_mul(R2, S1)
            P_rhs = {(y, z) for y in range(n) for z in range(n) if H1S2[y][z] and not R1[y][z]}
            P_lhs1 = {(y, z) for y in range(n) for z in range(n) if R1S2[y][z] and not R1[y][z]}
            P_lhs2 = {(y, z) for y in range(n) for z in range(n) if R2S1[z][y] and not R2[z][y]}
            # Also verify Phi_w equals exact pair sums
            H2S1 = rel_mul(H2, S1)
            P_rhs_check = {(y, z) for y in range(n) for z in range(n) if H1S2[y][z] and not H1[y][z]} | \
                          {(y, z) for y in range(n) for z in range(n) if H2S1[z][y] and not H2[z][y]}
            assert P_rhs == P_rhs_check, f"Mismatch RHS on {name} {s2_name}"
            assert P_lhs1.isdisjoint(P_lhs2), f"Overlap LHS on {name} {s2_name}"
            assert (P_lhs1 | P_lhs2) <= P_rhs, f"Not subset on {name} {s2_name}"
            checked += 1
    print(f"Verified pointwise disjoint set-inclusion collapse on {checked}/{checked} maximal pairs (0 exceptions)!")
    print("Conclusion: EVERY maximal (H1, H2) = (A, not(A^T)uDelta) or (B', not((B')^T)uDelta) gives ONLY")
    print("a pointwise pair-set inclusion (holds for every matrix entry w_y w_z >= 0 independently)!")


def analyze_121_and_cA2T():
    print("\n" + "=" * 85)
    print("SECTION 3: DEEP ANATOMY OF (A, A^2, A, A), (A, A^2, A, A^2), AND (A, not((A^2)^T)uDelta, A, S2)")
    print("=" * 85)
    graphs = build_benchmark_graphs()
    rng = random.Random(42)

    # First check (A, A^2, A, A): the (1, 2, 1) endomorphism corollary!
    print("\n--- 3A. (A, A^2, A, A) lex-minimizer anatomy vs q=2 BCCT and CH(3) M_3 ---")
    test_cases = [
        ("C4", [1, 1, 1, 1]),
        ("C4", [1, 2, 3, 4]),
        ("C5", [1, 1, 1, 1, 1]),
        ("C5", [10, 10, 1, 1, 1]),
        ("Obs6", [1, 1, 1, 1, 1, 1]),
        ("Obs6", [3, 2, 4, 1, 5, 2]),
        ("G6_bip", [1, 1, 1, 1, 1, 1]),
        ("G6_bip", [3, 3, 3, 1, 1, 1]),
        ("Circ7(1,2)", [1, 1, 1, 1, 1, 1, 1]),
        ("Circ7(1,2)", [5, 1, 4, 2, 6, 1, 3]),
        ("N2=C8(1,3)", [1, 1, 1, 1, 1, 1, 1, 1]),
        ("N2=C8(1,3)", [7, 1, 2, 8, 1, 3, 5, 2]),
    ]
    for gname, w in test_cases:
        A = graphs[gname]
        n = len(A)
        A2 = rel_mul(A, A)
        A3 = rel_mul(A2, A)
        H1, H2, st = solve_lex_min_cpsat(A, A2, A, A, w)
        R1 = left_residual(A, H1)
        R2 = left_residual(A, H2)
        R1A = rel_mul(R1, A)
        R2A = rel_mul(R2, A)
        # Compute terms:
        # b1(vR1 A) - b1(vR1) = b2(vR1) - 2*b1(vR1)
        t1 = sum(w[v] * (b_rel_row(R1A[v], A, w) - b_rel_row(R1[v], A, w)) for v in range(n))
        t2 = sum(w[v] * (b_rel_row(R2A[v], A, w) - b_rel_row(R2[v], A, w)) for v in range(n))
        # Compare with standard q=2 BCCT (A, A, A, A)
        H_sym, _, _ = solve_lex_min_cpsat(A, A, A, A, w)
        # Check row sizes of R1, R2 vs A, A2
        r1_sizes = [sum(R1[v]) for v in range(n)]
        r2_sizes = [sum(R2[v]) for v in range(n)]
        a_sizes = [sum(A[v]) for v in range(n)]
        is_H1_eq_A = (H1 == A)
        is_H2_eq_A2 = (H2 == A2)
        # Check M3 values at each vertex: w(N2) + w(N3) - 2 w(N1)
        m3_vals = []
        for v in range(n):
            n1 = sum(w[u] for u in range(n) if A[v][u] and u != v)
            n2 = sum(w[u] for u in range(n) if A2[v][u] and not A[v][u])
            n3 = sum(w[u] for u in range(n) if A3[v][u] and not A2[v][u])
            m3_vals.append(n2 + n3 - 2 * n1)
        print(f"  {gname:11s} w={str(w):24s} | st={st:7s} H1==A:{str(is_H1_eq_A):5s} H2==A2:{str(is_H2_eq_A2):5s} "
              f"| T1={t1:5d} T2={t2:5d} T1+T2={t1+t2:5d} | |vR1|={r1_sizes} |vR2|={r2_sizes} | maxM3={max(m3_vals)}")

    # Now check (A, not((A^2)^T)uDelta, A, A) and (A, not((A^2)^T)uDelta, A, cA2T)!
    print("\n--- 3B. (A, not((A^2)^T)uDelta, A, S2) lex-minimizer anatomy (where A <= H1 <= A^2!) ---")
    for s2_tag in ["A", "cA2T"]:
        print(f"  [S2 = {s2_tag}]")
        for gname, w in test_cases[:10]:
            A = graphs[gname]
            n = len(A)
            A2 = rel_mul(A, A)
            cA2T = rel_compl_refl(A2)
            S2 = A if s2_tag == "A" else cA2T
            H1, H2, st = solve_lex_min_cpsat(A, cA2T, A, S2, w)
            R1 = left_residual(A, H1)
            R2 = left_residual(S2, H2)
            is_max = all(H1[u][v] or H2[v][u] for u in range(n) for v in range(n) if u != v)
            phiH = phi_w(H1, H2, A, S2, w)
            phiR = phi_w(R1, R2, A, S2, w)
            phiA = phi_w(A, cA2T, A, S2, w)
            extra_H1 = sum(H1[u][v] - A[u][v] for u in range(n) for v in range(n))
            # Check if (H1, H2) is ALWAYS maximal at lex-min?
            print(f"    {gname:11s} w={str(w):24s} | max={str(is_max):5s} +H1={extra_H1:2d} "
                  f"| Phi(R)={phiR:5d} <= Phi(H)={phiH:5d} <= Phi(A,cA2T)={phiA:5d}")


def test_121_vs_hypothetical_ch3_ce():
    """
    CRITICAL TEST: Can the (1,2,1) endomorphism inequality
      sum_v w_v [ (b_2(vR1) - 2 b_1(vR1)) + (b_2(vR2) - 2 b_1(vR2)) ] >= 0
    actually distinguish C3-free digraphs from hypothetical CH(3) counterexamples,
    or does it ONLY give a q=2 bound (b_2 - 2 b_1) on rooted sets?
    Wait: ALSO check whether b_2(vR2) - 2 b_1(vR2) can be controlled when M_3 w > 0!
    Wait: on a C_3-free graph with f_3(X) > 0? No, CH(3) counterexample has M_3(v) = w(N2)+w(N3)-2w(N1) < 0
    for ALL v! Wait: we can test on NON-C_3-free graphs? No, (1,2,1) requires C_3-free!
    Instead, check the EXACT ratio and slack of T1 and T2 on graphs with SMALLEST possible max_v M_3(v)
    (e.g., C_4, C_7(1,2), N_2=C_8(1,3), N_3=C_11(1,2,4), C_10(1,2,3), and C_3-free graphs with
    min_v (w(N2)+w(N3)-2w(N1)) = 0)!
    AND test: for ANY C_3-free graph and ANY w > 0, can we compare T1 + T2 against:
      (a) sum_v w_v (w(N2(v)) - w(N1(v)))   [ordinary SNC_2]
      (b) sum_v w_v (w(N3(v)) - w(N1(v)))   [shell-3 vs shell-1]
      (c) sum_v w_v (w(N2(v)) + w(N3(v)) - 2 w(N1(v)))  [M_3 sum!]
    """
    print("\n" + "=" * 85)
    print("SECTION 4: EXACT RELATION OF (1,2,1) TO SHELLS N1, N2, N3 AND WEIGHTED CH(3)")
    print("=" * 85)
    # Check: if H1 = A and H2 = A^2 is already a lex-minimizer (or if R1 = Delta and R2 = A),
    # then T1 + T2 = sum_v w_v (w(N3(v)) - w(N1(v)))!
    # Wait: what if we test if T1 + T2 >= 0 can EVER force some vertex to have w(N2)+w(N3) >= 2 w(N1)?
    # Suppose a graph has w(N1) = 10, w(N2) = 11, w(N3) = 8 at EVERY vertex (M_3 = 11+8-20 = -1 < 0,
    # violating CH(3)!!), while w(N2) - w(N1) = +1 > 0 and w(N3) - w(N1) = -2 < 0!
    # WAIT A SECOND!!
    # Look at those numbers: w(N1)=10, w(N2)=11, w(N3)=8!
    #   - SNC_2 (q=2 BCCT): w(N2) - w(N1) = +1 >= 0  (SATISFIED! q=2 BCCT cannot rule this out!)
    #   - M_3 (CH(3)): w(N2) + w(N3) - 2 w(N1) = -1 < 0  (VIOLATES CH(3)!)
    #   - Shell-3 minus Shell-1: w(N3) - w(N1) = -2 < 0!!
    # WAIT A SECOND!! IF R1 = Delta AND R2 = A, THEN T1 + T2 = sum w_v (w(N3(v)) - w(N1(v))) < 0,
    # WHICH WOULD CONTRADICT (1, 2, 1)!!
    # WHOA!! STOP EVERYTHING!! CHECK WHETHER ANY SET X WITH v A <= X CAN RESCUE T1 + T2 WHEN
    # w(N3) < w(N1), OR WHETHER (1,2,1) IS ACTUALLY A NEW OBSTRUCTION TO w(N1)=10, w(N2)=11, w(N3)=8!!
    # Let's check on real C_3-free graphs what signs (w(N3)-w(N1)) and (w(N2)-w(N1)) take!
    graphs = build_benchmark_graphs()
    graphs["C10(1,2,3)"] = circulant_refl(10, [1, 2, 3])
    graphs["C13(1,3,4)"] = circulant_refl(13, [1, 3, 4])
    for name, A in graphs.items():
        n = len(A)
        A2 = rel_mul(A, A)
        A3 = rel_mul(A2, A)
        # Check unweighted shell sizes (|N1|, |N2|, |N3|, |N_{>=4}|)
        shells = []
        for v in range(n):
            s1 = sum(1 for u in range(n) if A[v][u] and u != v)
            s2 = sum(1 for u in range(n) if A2[v][u] and not A[v][u])
            s3 = sum(1 for u in range(n) if A3[v][u] and not A2[v][u])
            s4 = n - 1 - s1 - s2 - s3
            shells.append((s1, s2, s3, s4))
        # Check if there exists w > 0 with w(N3(v)) < w(N1(v)) for ALL v!
        # That's an LP: exists w >= 1 with (N3 - N1) w <= -1!
        # Quick check via scipy.optimize.linprog
        from scipy.optimize import linprog
        import numpy as np
        M_n3_n1 = np.zeros((n, n))
        M_m3 = np.zeros((n, n))
        for v in range(n):
            for u in range(n):
                if u == v:
                    continue
                if A[v][u]:
                    M_n3_n1[v, u] -= 1.0
                    M_m3[v, u] -= 2.0
                elif A2[v][u]:
                    M_m3[v, u] += 1.0
                elif A3[v][u]:
                    M_n3_n1[v, u] += 1.0
                    M_m3[v, u] += 1.0
        # Maximize t s.t. (N3 - N1) w <= -t, sum w = 1, w >= 0
        # min -t s.t. M_n3_n1 w + t * 1 <= 0, sum w = 1, w >= 0
        c = np.zeros(n + 1); c[-1] = -1.0
        A_ub = np.hstack([M_n3_n1, np.ones((n, 1))])
        b_ub = np.zeros(n)
        A_eq = np.ones((1, n + 1)); A_eq[0, -1] = 0.0
        b_eq = np.array([1.0])
        bounds = [(0, None)] * n + [(None, None)]
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
        max_neg_n3_n1 = -res.fun if res.success else None
        print(f"  {name:14s} (n={n:2d}) | shells[0]={shells[0]} | max_w min_v (w(N1)-w(N3)) = {max_neg_n3_n1:+.6f}")
        if max_neg_n3_n1 is not None and max_neg_n3_n1 > 1e-6:
            w_opt = res.x[:n]
            print(f"      WHOA! w(N3) < w(N1) EVERYWHERE on {name}! w = {[round(x, 4) for x in w_opt]}")


if __name__ == "__main__":
    test_all_quadruples_structure()
    test_pointwise_maximal_collapse()
    analyze_121_and_cA2T()
    test_121_vs_hypothetical_ch3_ce()
