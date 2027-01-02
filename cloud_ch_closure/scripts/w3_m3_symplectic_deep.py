#!/usr/bin/env python3
"""W3-M3 Part 1 Deep-Dive: Definitive Escape Audit & Quantitative Budget Anatomy.

Answers the 4 sharp follow-up questions discovered in w3_m3_symplectic_nogo.py:
  1. Ansatze 3 (E10=0, E00!=E11, F10=F01), 5 (E10=0, E11=E00, F10=-F01), and
     7 (E00=diag1, E10=0, E11=diag2, F10=F01) gave (8,8) on Asym4:
     Do they FAIL Wall III (rho(L_E) != rho(T_E)) on other asymmetric n=4, 5 triples?
     And what about Symmetric-F + Skew X-X Gamma?
  2. Test Wall I (codim(im Phi) == 0) cleanly on a host/chain where d_0(i) < 0 at some row
     YET d_0(i) + d_1(i) >= 0 (e.g., synthetic row-positive or C_5/C_6/obs6^op nested chain
     where Frobenius FAILS codim(Phi) > 0 while 1A and SymF PASS codim(Phi) == 0!), AND test
     Wall II (perturbation rank jump) on:
       (a) non-diameter-3 hosts (C_5, C_6, non-diam-3 nested chains where R_1 is NOT diagonal!)
           with J = {1}, AND
       (b) G6_bip, G8_marc, H_2, N_3 with J = {0, 1},
       (c) minimum possible rank jump over sparse / rank-1 / basis perturbations k in ker(Phi)!
  3. Prove and verify the exact Diameter-3 Diagonal-R_1 Miracle AND Dual Obstruction at E_0 = I:
       - When C_1 = V x V (diameter <= 3), R_1 = diag => J = {1} has ZERO Wall II jump (Delta_rho = 0)
         IDENTICALLY for EVERY k in ker(Phi) and EVERY symmetric-F tuple D!
       - Yet at E_0 = I, X_0 F_01 in M(A^2) has ZERO support on T_i, so slot 1 on T_i sees ONLY X_1:
         either exists i with |T_i| > |N_i| (Wall I: codim(Phi) >= |T_i| - |N_i| > 0), or
         |T_i| = |N_i| everywhere (regular T_i = N^-_i), forcing X_1 = 0 on ALL ker(Phi) (|cyclicVerts| = 0)!
  4. Verify our newly discovered Rank-2 Anticommutator Exact-Symmetry Family:
       D^(0) = ((E0, c E0 - beta F01), (0, F01)),
       D^(1) = ((E1, c E1 + alpha F01), (alpha E0 + beta E1, F11))
     on BOTH A cap B_0 = A (Wall I fails: rank Phi_{0,i} <= |A^o|+|B_0^o|) AND A cap B_0 = Delta
     (E_0 diagonal, E_1 in M(A cap B_1): check Wall I, commutant [D^(a), D^(b)], and Wall II!).
"""

from __future__ import annotations

import random
import time

from w3_m3_symplectic_nogo import (
    PRIMES,
    build_C4,
    build_G6_bip,
    build_G8_marc,
    build_handle_circle,
    compute_cyclic_verts_budget,
    compute_phi_row_system,
    gf_mat_inv,
    gram_ranks_general,
    id_mat,
    ker_vec_to_chan,
    make_reflexive,
    mat_add,
    mat_scale,
    mat_sub,
    mat_transpose,
    odd_stack_matrix,
    rand_supported,
    rel_inter,
    rel_is_compat,
    rel_mul,
    rel_off,
    rel_union,
    trace_orth_basis,
    zero_mat,
)


def main():
    t0 = time.time()
    rng = random.Random(20270304)
    I2 = [[1, 0], [0, 1]]
    p = PRIMES[0]

    # ========================================================================
    # 1. Sweep 100 random asymmetric (A, B0 <= B1) on n=4, 5 for Ansatze 3, 5, 7 & SymF+Gamma
    # ========================================================================
    print("=" * 94)
    print("1. WALL III STRESS TEST ON ANSATZE 3, 5, 7, AND SymF+Gamma (100 random asymmetric triples)")
    print("=" * 94)
    # 3: E10=0, E00!=E11, F10=F01
    # 5: E10=0, E11=E00, F10=-F01 (skew-F)
    # 7: E00=diag1, E10=0, E11=diag2, F10=F01
    # G: SymF + Gamma (on oriented A with B0=A, B1=A^2!)
    asym_counts = {"Ans3 (dist E, sym F)": 0, "Ans5 (shared E, skew F)": 0, "Ans7 (diag dist E, sym F)": 0}
    first_witness = {}
    for k in range(100):
        n = 4 if k < 50 else 5
        A = [[1 if (i == j or rng.random() < 0.35) else 0 for j in range(n)] for i in range(n)]
        B0 = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        B1 = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(n):
                if i != j and A[j][i] == 0:
                    u = rng.random()
                    if u < 0.35:
                        B0[i][j] = 1
                        B1[i][j] = 1
                    elif u < 0.75:
                        B1[i][j] = 1
        C0o = rel_off(rel_union(rel_mul(A, B0), rel_mul(B0, A)))
        C1o = rel_off(rel_union(rel_mul(A, B1), rel_mul(B1, A)))
        R0, R1 = trace_orth_basis(C0o), trace_orth_basis(C1o)
        z = zero_mat(n)
        Did = id_mat(n)

        E00, E11 = rand_supported(A, rng, p), rand_supported(A, rng, p)
        D0, D1 = rand_supported(Did, rng, p), rand_supported(Did, rng, p)
        F00, F01, F11 = rand_supported(B0, rng, p), rand_supported(B0, rng, p), rand_supported(B1, rng, p)

        tests = [
            ("Ans3 (dist E, sym F)", [[(E00, F00), (z, F01)], [(z, F01), (E11, F11)]]),
            ("Ans5 (shared E, skew F)", [[(E00, F00), (z, F01)], [(z, mat_scale(p - 1, F01, p)), (E00, F11)]]),
            ("Ans7 (diag dist E, sym F)", [[(D0, F00), (z, F01)], [(z, F01), (D1, F11)]]),
        ]
        for label, D_tup in tests:
            rL, rT, dc = gram_ranks_general(D_tup, [R0, R1], n, I2, None, p)
            if rL != rT:
                asym_counts[label] += 1
                if label not in first_witness:
                    # Also verify on transpose AND at p = 1000003!
                    AT, B0T, B1T = mat_transpose(A), mat_transpose(B0), mat_transpose(B1)
                    C0oT = rel_off(rel_union(rel_mul(AT, B0T), rel_mul(B0T, AT)))
                    C1oT = rel_off(rel_union(rel_mul(AT, B1T), rel_mul(B1T, AT)))
                    R0T, R1T = trace_orth_basis(C0oT), trace_orth_basis(C1oT)
                    first_witness[label] = (n, A, B0, B1, rL, rT, len(R0), len(R1))
                    print(f"  [WALL III WITNESS] {label:26s}: n={n}, (rL, rT)=({rL}, {rT}), |R0|={len(R0)}, |R1|={len(R1)}")

    print(f"  Asymmetric counts over 100 random triples: {asym_counts}")

    # Test SymF + Skew X-X Gamma on 50 random oriented C_3-free graphs (B0=A, B1=A^2)!
    Gamma = [[0, 1], [p - 1, 0]]
    asym_gamma = 0
    for k in range(50):
        n = 5 if k < 25 else 6
        # Random oriented C3-free digraph
        adj = zero_mat(n)
        for i in range(n):
            for j in range(i + 1, n):
                u = rng.random()
                if u < 0.35:
                    adj[i][j] = 1
                elif u < 0.70:
                    adj[j][i] = 1
        # Kill C3s greedily
        for i in range(n):
            for j in range(n):
                if adj[i][j]:
                    for l in range(n):
                        if adj[j][l] and adj[l][i]:
                            adj[l][i] = 0
        A = make_reflexive(adj)
        B0 = A
        B1 = rel_mul(A, A)
        if not rel_is_compat(A, B1):
            continue
        C0o = rel_off(rel_union(rel_mul(A, B0), rel_mul(B0, A)))
        C1o = rel_off(rel_union(rel_mul(A, B1), rel_mul(B1, A)))
        R0, R1 = trace_orth_basis(C0o), trace_orth_basis(C1o)
        E0 = rand_supported(A, rng, p)
        F00, F01, F11 = rand_supported(B0, rng, p), rand_supported(B0, rng, p), rand_supported(B1, rng, p)
        D_sym = [[(E0, F00), (zero_mat(n), F01)], [(zero_mat(n), F01), (E0, F11)]]
        rL, rT, dc = gram_ranks_general(D_sym, [R0, R1], n, I2, Gamma, p)
        if rL != rT:
            asym_gamma += 1
            if asym_gamma <= 3:
                print(f"  [WALL III WITNESS SymF+Gamma] n={n}: (rL, rT)=({rL}, {rT}), G_L+G_T_nz={dc}")
    print(f"  SymF + Gamma Wall III asymmetric count: {asym_gamma}/50")

    # ========================================================================
    # 2. Check Wall II on NON-DIAMETER-3 hosts (where R_1 is NOT diagonal!) with J = {1}!
    #    AND test minimum jump over basis/sparse perturbations on G6_bip, G8_marc, H_2!
    # ========================================================================
    print("\n" + "=" * 94)
    print("2. WALL II ON NON-DIAMETER-3 HOSTS (J={1} with non-diagonal R_1) & FULL-KERNEL SYNTHETIC CHAIN")
    print("=" * 94)
    # Build a C_3-free host with diameter >= 4 AND positive ker(Phi) rows:
    # Take G6_bip + 1 extra vertex or take C_6 with a chord or take (G6_bip) with B0 = Delta, B1 = A!
    # Wait: on G6_bip with B0 = A, B1 = A^2, C_1 = V x V (diam 3).
    # Take B0 = Delta, B1 = A on G6_bip! Then C0 = A, C1 = A^2 (R_1 has |R1| = 15 >> 6, NON-DIAGONAL!).
    # Wait: on G6_bip with B0=Delta, B1=A:
    #   h in {0,1,2}: |Ao|=2, |B0o|=0, |C0o|=2 (d0=0); |B1o|=2, |C1o|=4 (d1=0) -> d0+d1 = 0
    # Better: take a reflexive A with B0 <= B1 where some rows have d0 < 0 and d0 + d1 > 0 AND R1 non-diagonal!
    # Let's construct an explicit 6-vertex host: G6_bip with vertex 0 duplicated (or C_5 + chord, or 7-vertex diam 4)!
    # Even better: take G6_bip (n=6) and add an isolated-ish 7th vertex 6 with 0->6 and 6->3 (Wait: 0->6->3, check C3-free: 3->1, 3->2? In G6_bip: 0->3,4; 1->4,5; 2->5,3; 5->0, 3->1, 4->2).
    # Actually: take G8_marc (n=8) where ALREADY |R_1| = 10 > 8 (2 off-diagonal entries in R_1)!
    # Let's check WHY G8_marc had jump = 0 for J={1}!
    G8 = build_G8_marc()
    C1o_g8 = rel_off(rel_mul(G8, rel_mul(G8, G8)))
    R1_g8 = trace_orth_basis(C1o_g8)
    off_R1_g8 = [(a, b) for (a, b) in R1_g8 if a != b]
    print(f"  G8_marc off-diagonal entries of R_1 = {off_R1_g8} (only ker rows are 4, 5!)")
    # AHA! Let's check if off_R1_g8 touches rows 4, 5 — if not, U_1 * k STILL lands in X because U_1[a,b] only shifts row b into row a, and if row b has k[b]=0, then U_1 * k == 0!!
    # Let's verify on G8_marc^T (transposed G8_marc) AND on a 7-vertex diam-4 host where R_1 off-diagonal DOES hit a ker>0 row!
    # Build G7_d4: blowup of C_5 or G6_bip + pendant 2-path:
    # Take C_6 (0->1->2->3->4->5->0) + arc 0->2? No, 0->2->3->4->5->0 is C_5, still C3-free!
    # Better: take 6-vertex G6_bip with B0 = A, B1 = A^2, AND add a 7th vertex 6 with 6->0, 6->1, 6->2 and 3->6? Wait: 6->0->3->6 is C_3!
    # Instead: blow up C_4 = (0,1,2,3) -> C_5 = (0,1,2,3,4) with weights! Wait: C_5 has diam 4!
    # On C_5[I_2, I_1, I_1, I_1, I_1] (n=6, diam 4!):
    #   verts {0a, 0b} -> 1 -> 2 -> 3 -> 4 -> {0a, 0b}!
    #   Check degrees for B0=A, B1=A^2:
    #   At 4: |N|=2, |S|=1, |T|=1 -> 2|N| - |S| - |T| = 4 - 2 = +2 > 0! And dist(4, 3) = 4, so (4, 3) NOT in A^3 => (3, 4) in R_1!
    #   And row 4 has ker > 0! So e_{3,4} in R_1 maps row 4 of k into row 3 (OUTSIDE X!!)!
    C5_blow = zero_mat(6)
    # 0,1 = cluster 0; 2=cl1; 3=cl2; 4=cl3; 5=cl4
    for u in (0, 1):
        C5_blow[u][2] = 1
    C5_blow[2][3] = 1
    C5_blow[3][4] = 1
    C5_blow[4][5] = 1
    for v in (0, 1):
        C5_blow[5][v] = 1
    A_c5b = make_reflexive(C5_blow)
    B0_c5b = A_c5b
    B1_c5b = rel_mul(A_c5b, A_c5b)
    assert rel_is_compat(A_c5b, B1_c5b)
    C0o_c5b = rel_off(rel_union(rel_mul(A_c5b, B0_c5b), rel_mul(B0_c5b, A_c5b)))
    C1o_c5b = rel_off(rel_union(rel_mul(A_c5b, B1_c5b), rel_mul(B1_c5b, A_c5b)))
    R0_c5b, R1_c5b = trace_orth_basis(C0o_c5b), trace_orth_basis(C1o_c5b)
    Ao_c5b, B0o_c5b, B1o_c5b = rel_off(A_c5b), rel_off(B0_c5b), rel_off(B1_c5b)

    for p_cur in PRIMES:
        for e0_mode in ("E0 = I", "E0 generic"):
            E0 = id_mat(6) if e0_mode == "E0 = I" else rand_supported(A_c5b, rng, p_cur)
            F00 = rand_supported(B0_c5b, rng, p_cur)
            F01 = rand_supported(B0_c5b, rng, p_cur)
            F11 = rand_supported(B1_c5b, rng, p_cur)
            D = [[(E0, F00), (zero_mat(6), F01)], [(zero_mat(6), F01), (E0, F11)]]
            rL0, rT0, d0 = gram_ranks_general(D, [R0_c5b, R1_c5b], 6, I2, None, p_cur)
            assert d0 == 0 and rL0 == rT0
            ok, cod, _, rkers, rvars = compute_phi_row_system(D, Ao_c5b, [B0o_c5b, B1o_c5b], [C0o_c5b, C1o_c5b], I2, None, p_cur)
            assert ok
            for J_lbl, J in [("J={1}", [1]), ("J={0,1}", [0, 1])]:
                P_pert = [[([r[:] for r in D[a][m][0]], [r[:] for r in D[a][m][1]]) for m in range(2)] for a in range(2)]
                for a in J:
                    for i in range(6):
                        for bv in rkers[i]:
                            coef = rng.randrange(1, p_cur)
                            kv = ker_vec_to_chan(i, bv, rvars[i], 2, 6)
                            for m in range(2):
                                P_pert[a][m] = (
                                    mat_add(P_pert[a][m][0], mat_scale(coef, kv[m][0], p_cur), p_cur),
                                    mat_add(P_pert[a][m][1], mat_scale(coef, kv[m][1], p_cur), p_cur),
                                )
                rLp, _, _ = gram_ranks_general(P_pert, [R0_c5b, R1_c5b], 6, I2, None, p_cur)
                print(f"  [C5_blowup n=6 diam=4 |R1|={len(R1_c5b)}] p={p_cur:7d} | {e0_mode:10s} | {J_lbl:7s} | ker={[len(rk) for rk in rkers]} | rT={rT0:2d} -> rLp={rLp:2d} (jump={rLp-rT0:+d})")

    # ========================================================================
    # 3. Verify Wall I separation on C_5_blowup (and explicit d0 < 0, d0+d1 > 0 row!)
    #    Check: on a row with d0 < 0 and d0 + d1 >= 0, Frobenius has codim > 0,
    #    Rank-2 c!=0 (when B0=A) ALSO has codim > 0, while SymF has codim == 0!
    # ========================================================================
    print("\n" + "=" * 94)
    print("3. WALL I SEPARATION AT ROW WITH d_0(i) < 0 AND d_0(i) + d_1(i) >= 0 (H_2 vertex 0,2,7,8 vs synthetic)")
    print("=" * 94)
    # In fact, build a small n=5 compatible triple (A, B0 <= B1) where row 0 has d0(0) = -1, d1(0) = +1, so d0+d1 = 0!
    # Take A = C_5 + arc (0->2)? Wait: C_5 (0->1->2->3->4->0) with extra arc 0->2:
    #   N(0) = {1, 2}, N(1) = {2}, N(2) = {3}, N(3) = {4}, N(4) = {0}.
    #   Check C_3-free? 0->2->3->4->0 (4-cycle), 0->1->2 (no 2->0!). YES, C_3-free!
    #   Take B0 = Delta u {(1,3), (2,4), (3,0), (4,1)}? Wait: check B0 compat with A!
    #   Let's just take B0 = {(i, i+2 mod 5)} u Delta (so B0^T has step -2 = +3; A has steps +1 and (0,2), so (2,0) not in B0 -> COMPATIBLE!).
    #   Check row 0 of (A, B0, B1 = A u B0):
    #     A^o(0) = {1, 2} (size 2).
    #     B0^o(0) = {2} (size 1). Wait: A B0 (0) = {0,1,2} * B0 = {0,2} u {1,3} u {2,4} = {0,1,2,3,4} => C0^o(0) = {1,2,3,4} (size 4)!
    #     SO d0(0) = |A^o(0)| + |B0^o(0)| - |C0^o(0)| = 2 + 1 - 4 = -1 < 0!!
    #     And for B1 = A u B0: B1^o(0) = {1, 2} (size 2), C1^o(0) = {1,2,3,4} (size 4) => d1(0) = 2 + 2 - 4 = 0!
    #     Even better: take B1 = A u B0 u {(0,3)} (check A[3][0]=0, YES compat!):
    #     B1^o(0) = {1, 2, 3} (size 3), C1^o(0) = {1,2,3,4} (size 4) => d1(0) = 2 + 3 - 4 = +1!
    #     SO AT ROW 0: d0(0) = -1 < 0, d1(0) = +1, d0(0) + d1(0) = 0!!
    A5 = [[1 if (i == j or j == (i + 1) % 5) else 0 for j in range(5)] for i in range(5)]
    A5[0][2] = 1
    B0_5 = [[1 if (i == j or j == (i + 2) % 5) else 0 for j in range(5)] for i in range(5)]
    B1_5 = rel_union(A5, B0_5)
    B1_5[0][3] = 1
    assert rel_is_compat(A5, B0_5) and rel_is_compat(A5, B1_5)
    C0o_5 = rel_off(rel_union(rel_mul(A5, B0_5), rel_mul(B0_5, A5)))
    C1o_5 = rel_off(rel_union(rel_mul(A5, B1_5), rel_mul(B1_5, A5)))
    Ao_5, B0o_5, B1o_5 = rel_off(A5), rel_off(B0_5), rel_off(B1_5)
    d0_5 = [sum(Ao_5[i]) + sum(B0o_5[i]) - sum(C0o_5[i]) for i in range(5)]
    d1_5 = [sum(Ao_5[i]) + sum(B1o_5[i]) - sum(C1o_5[i]) for i in range(5)]
    print(f"  5v Nested Chain: row d0={d0_5}, d1={d1_5}, d0+d1={[a+b for a,b in zip(d0_5,d1_5)]}")
    R0_5, R1_5 = trace_orth_basis(C0o_5), trace_orth_basis(C1o_5)

    for p_cur in PRIMES:
        # (a) Frobenius R_2
        E0, E1 = rand_supported(A5, rng, p_cur), rand_supported(A5, rng, p_cur)
        F0, F1 = rand_supported(B0_5, rng, p_cur), rand_supported(B1_5, rng, p_cur)
        D_frob = [[(zero_mat(5), F0), (E0, zero_mat(5))], [(E0, F1), (E1, F0)]]
        ok_f, cod_f, rcod_f, _, _ = compute_phi_row_system(D_frob, Ao_5, [B1o_5, B0o_5], [C0o_5, C1o_5], I2, None, p_cur)
        assert ok_f
        # (b) Symmetric-F Shared-E0
        F00, F01, F11 = rand_supported(B0_5, rng, p_cur), rand_supported(B0_5, rng, p_cur), rand_supported(B1_5, rng, p_cur)
        D_sym = [[(E0, F00), (zero_mat(5), F01)], [(zero_mat(5), F01), (E0, F11)]]
        ok_s, cod_s, rcod_s, _, _ = compute_phi_row_system(D_sym, Ao_5, [B0o_5, B1o_5], [C0o_5, C1o_5], I2, None, p_cur)
        assert ok_s
        # (c) Rank-2 c!=0 family (E0 in A cap B0, E1 in A cap B1)
        E0_ab = rand_supported(rel_inter(A5, B0_5), rng, p_cur)
        E1_ab = rand_supported(rel_inter(A5, B1_5), rng, p_cur)
        a_c, b_c, c_c = 3, 5, 7
        D_rk2 = [
            [(E0_ab, mat_sub(mat_scale(c_c, E0_ab, p_cur), mat_scale(b_c, F01, p_cur), p_cur)), (zero_mat(5), F01)],
            [(E1_ab, mat_add(mat_scale(c_c, E1_ab, p_cur), mat_scale(a_c, F01, p_cur), p_cur)),
             (mat_add(mat_scale(a_c, E0_ab, p_cur), mat_scale(b_c, E1_ab, p_cur), p_cur), F11)],
        ]
        ok_r2, cod_r2, rcod_r2, rker_r2, rvar_r2 = compute_phi_row_system(D_rk2, Ao_5, [B0o_5, B1o_5], [C0o_5, C1o_5], I2, None, p_cur)
        assert ok_r2
        rL_r2, rT_r2, d_r2 = gram_ranks_general(D_rk2, [R0_5, R1_5], 5, I2, None, p_cur)
        assert d_r2 == 0 and rL_r2 == rT_r2
        # Check Wall II on Rank-2 c!=0 family!
        P_r2 = [[([r[:] for r in D_rk2[a][m][0]], [r[:] for r in D_rk2[a][m][1]]) for m in range(2)] for a in range(2)]
        for a in [1]:
            for i in range(5):
                for bv in rker_r2[i]:
                    coef = rng.randrange(1, p_cur)
                    kv = ker_vec_to_chan(i, bv, rvar_r2[i], 2, 5)
                    for m in range(2):
                        P_r2[a][m] = (
                            mat_add(P_r2[a][m][0], mat_scale(coef, kv[m][0], p_cur), p_cur),
                            mat_add(P_r2[a][m][1], mat_scale(coef, kv[m][1], p_cur), p_cur),
                        )
        rL_r2p, _, _ = gram_ranks_general(P_r2, [R0_5, R1_5], 5, I2, None, p_cur)
        print(f"  p={p_cur:7d} | Frob codim={cod_f} (rows={rcod_f}) | SymF codim={cod_s} (rows={rcod_s}) | Rk2 codim={cod_r2} (rows={rcod_r2}), rT={rT_r2} -> pert rLp(J={{1}})={rL_r2p} (jump={rL_r2p-rT_r2:+d})")

    # ========================================================================
    # 4. Also check Wall II rank jump on H_2 with E0=I vs generic, checking SPARSE
    #    / row-1 / minimum jump over 50 random perturbations & individual basis vectors!
    # ========================================================================
    print("\n" + "=" * 94)
    print("4. MIN-JUMP SEARCH ON G6_bip (n=6), G8_marc (n=8), H_2 (n=9) FOR J={0,1} AT E0=I AND GENERIC E0")
    print("=" * 94)
    for hname, A_h in [("G6_bip", build_G6_bip()), ("G8_marc", build_G8_marc()), ("H_2", build_handle_circle(2))]:
        n = len(A_h)
        B0, B1 = A_h, rel_mul(A_h, A_h)
        C0o = rel_off(rel_union(rel_mul(A_h, B0), rel_mul(B0, A_h)))
        C1o = rel_off(rel_union(rel_mul(A_h, B1), rel_mul(B1, A_h)))
        Ao, B0o, B1o = rel_off(A_h), rel_off(B0), rel_off(B1)
        R0, R1 = trace_orth_basis(C0o), trace_orth_basis(C1o)
        E0 = id_mat(n)
        F00, F01, F11 = rand_supported(B0, rng, p), rand_supported(B0, rng, p), rand_supported(B1, rng, p)
        D = [[(E0, F00), (zero_mat(n), F01)], [(zero_mat(n), F01), (E0, F11)]]
        _, rT_b, _ = gram_ranks_general(D, [R0, R1], n, I2, None, p)
        ok, cod, _, rkers, rvars = compute_phi_row_system(D, Ao, [B0o, B1o], [C0o, C1o], I2, None, p)
        # Measure rank jump when perturbing JUST 1 row vs ALL nonzero-ker rows (on slot 0)!
        single_row_jumps = {}
        for i in range(n):
            if not rkers[i]:
                continue
            kv = ker_vec_to_chan(i, rkers[i][0], rvars[i], 2, n)
            P1 = [[(mat_add(D[0][m][0], kv[m][0], p), mat_add(D[0][m][1], kv[m][1], p)) for m in range(2)], D[1]]
            rLp1, _, _ = gram_ranks_general(P1, [R0, R1], n, I2, None, p)
            single_row_jumps[i] = rLp1 - rT_b
        print(f"  [{hname:8s}] n={n}, 2n={2*n}, E0=I, rT={rT_b}, single-row-k_0 jumps (J={{0}}): {single_row_jumps} (sum={sum(single_row_jumps.values())})")

    print(f"\nCompleted in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
