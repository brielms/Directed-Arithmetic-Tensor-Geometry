#!/usr/bin/env python3
r"""W2-B Script 5: Dialing the 22-vertex (and minimized) S1 cap S2 Graph to Hit EXACT
FULL THEOREM-C L4 > L3 SEPARATION (sigma_i(J) = sum_{j in I} a_j via non-graphic L4,
while EVERY graphic/partition tuple L3 fails)!
"""

from __future__ import annotations

import itertools
import json
import random
import sys
import time

sys.path.insert(0, "cloud_ch_closure/scripts")

from mission1_ncrank import (
    PRIMES,
    build_W_spaces,
    check_compatible,
    check_local_onto,
    eval_subspace_tuple,
    is_coordinate_subspace_tuple,
    make_reflexive,
    mod_rref,
    rel_mul,
    wong_extract_subspaces,
)
from mission1_deep_ncrank import is_girth_gt_q, is_sc


def test_B_modifications_22v():
    rng = random.Random(20270260)
    p = PRIMES[0]
    p2 = PRIMES[1]

    n = 22
    v0 = 0
    a, b, c, d = 1, 2, 3, 4
    u1, u2, w1, w2 = 5, 6, 7, 8
    z0, z1, z2, z3, z4 = 9, 10, 11, 12, 13
    ta, tb, tc, td = 14, 15, 16, 17
    sa, sb, sc, sd = 18, 19, 20, 21

    strict = [[0] * n for _ in range(n)]
    for x in [v0, u1, w1]:
        strict[a][x] = 1
    for x in [v0, u2, w2]:
        strict[b][x] = 1
    for x in [v0, u1, w2]:
        strict[c][x] = 1
    for x in [v0, u2, w1]:
        strict[d][x] = 1
    for z in [z0, z1, z2, z3, z4]:
        strict[v0][z] = 1
    for z in [z1, z2]:
        strict[u1][z] = 1
        strict[u2][z] = 1
    for z in [z3, z4]:
        strict[w1][z] = 1
        strict[w2][z] = 1
    strict[z0][ta] = 1
    strict[z1][ta] = 1
    strict[z2][tb] = 1
    strict[z3][tc] = 1
    strict[z4][td] = 1
    strict[ta][a] = 1; strict[ta][sa] = 1; strict[sa][u1] = 1
    strict[tb][b] = 1; strict[tb][sb] = 1; strict[sb][u2] = 1
    strict[tc][c] = 1; strict[tc][sc] = 1; strict[sc][w2] = 1
    strict[td][d] = 1; strict[td][sd] = 1; strict[sd][w1] = 1

    A_r = make_reflexive(strict)
    A2_r = rel_mul(A_r, A_r)

    # Candidate A^2 \ A arcs for z -> {a,b,c,d,sa,sb,sc,sd} and s -> z and t -> L1!
    # Wait: ALSO notice why J=L0+L2+L3 had gap 3 on B2!
    # Let's check exact delta_z and gamma_v on [B2, J=L0+L2+L3] FIRST!
    B2 = [r[:] for r in A_r]
    B2[sa][z1] = 1; B2[sb][z2] = 1; B2[sc][z3] = 1; B2[sd][z4] = 1
    J0 = [a, b, c, d, z0, z1, z2, z3, z4, ta, tb, tc, td]
    I_l, F_l, W_l = build_W_spaces(A_r, v0, J0)
    XI = [v for v in range(n) if F_l[v]]
    YI = sorted({z for v in XI for z in range(n) if B2[v][z]})
    deff = 3 * len(XI) - len(YI) - 2 * len(J0)
    print(f"Baseline B2 on J=L0+L2+L3: |XI|={len(XI)}, |YI|={len(YI)}, |J|={len(J0)}, d_eff={deff}")
    print(f"  XI = {XI}")
    print(f"  YI = {YI}")
    print(f"  Not in XI: {[v for v in range(n) if v not in XI]}")
    print(f"  Not in YI: {[v for v in range(n) if v not in YI]}")

    # WAIT A SECOND!! LOOK AT d_eff = 3*|XI| - |YI| - 2*|J|!!
    # In baseline B2: XI = ALL 22 vertices! YI = ALL 22 vertices! |J| = 13!
    # d_eff = 3*22 - 22 - 2*13 = 44 - 26 = 18!!
    # Wait: why was gap only 3 when d_eff = 18?! Because c_+(H_z) > 1 on many z's!!
    # NOW TEST adding B-arcs from z0..z4 -> {a,b,c,d,sa,sb,sc,sd} and/or adding sa..sd or u1..w2 to J!
    # Wait: what if we ALSO try adding z0..z4 -> {sa..sd} to B2 AND check J = L0+L2+L3, L0+L2+L3+S, V\v0!
    B3 = [r[:] for r in B2]
    B3[z0][sa] = 1; B3[z1][sa] = 1; B3[z2][sb] = 1; B3[z3][sc] = 1; B3[z4][sd] = 1
    B3[z0][a] = 1; B3[z1][a] = 1; B3[z2][b] = 1; B3[z3][c] = 1; B3[z4][d] = 1

    # Try ALL combinations of:
    # (flag_s_to_z, flag_z_to_s, flag_z_to_x, flag_t_to_u, flag_s_in_J)
    print("\nSweeping clean B extensions on the 22v graph:")
    hits = []
    for s_to_z in [0, 1]:
        for z_to_s in [0, 1]:
            for z_to_x in [0, 1]:
                for t_to_u in [0, 1]:
                    B = [r[:] for r in A_r]
                    if s_to_z:
                        B[sa][z1] = 1; B[sb][z2] = 1; B[sc][z3] = 1; B[sd][z4] = 1
                    if z_to_s:
                        B[z0][sa] = 1; B[z1][sa] = 1; B[z2][sb] = 1; B[z3][sc] = 1; B[z4][sd] = 1
                    if z_to_x:
                        B[z0][a] = 1; B[z1][a] = 1; B[z2][b] = 1; B[z3][c] = 1; B[z4][d] = 1
                    if t_to_u:
                        B[ta][u1] = 1; B[tb][u2] = 1; B[tc][w2] = 1; B[td][w1] = 1
                    if not check_compatible(A_r, B):
                        continue
                    ok_onto, avec = check_local_onto(A_r, B, 3)
                    if not ok_onto:
                        continue
                    for jname, J in [
                        ("L0+L2+L3", [a, b, c, d, z0, z1, z2, z3, z4, ta, tb, tc, td]),
                        ("L0+L2+L3+S", [a, b, c, d, z0, z1, z2, z3, z4, ta, tb, tc, td, sa, sb, sc, sd]),
                        ("V\\v0", [j for j in range(n) if j != v0]),
                    ]:
                        I_l, F_l, W_l = build_W_spaces(A_r, v0, J)
                        tgt = avec[v0] + sum(avec[j] for j in J)
                        sc_w = eval_subspace_tuple(W_l, B, 3, len(I_l), p)
                        c1, sig, U_b, ex = wong_extract_subspaces(A_r, B, 3, v0, J, p, rng)
                        isc, msg = is_coordinate_subspace_tuple(U_b, len(I_l), p)
                        gap = tgt - sig
                        if gap <= 1 or (not isc and gap <= 2):
                            print(
                                f"  flags=({s_to_z},{z_to_s},{z_to_x},{t_to_u}) J={jname:10s}: "
                                f"a_v0={avec[v0]}, tgt={tgt:2d}, fullW={sc_w:2d}, c1={c1:2d}, Wong={sig:2d} "
                                f"(gap={gap}), is_coord={isc} ({msg[:40]})"
                            )
                            if gap == 0 and not isc:
                                hits.append((s_to_z, z_to_s, z_to_x, t_to_u, jname, J, B, avec, U_b))

    # WAIT A SECOND! Look at WHY gap was > 0 above when u1,u2,w1,w2 NOT in J, and why J=V\v0 had is_coord=True!
    # Look at J = V \ v0 on B2:
    #   a = [6, 1, 1, 1, 1, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    #   tgt = 18, fullW = 17, Wong = 17 (gap = 1)!!
    # WAIT A SECOND!! WHY WAS J = V \ v0 GAP ONLY 1 ON B2, AND WHY DIDN'T NON-GRAPHIC FIRE ON V \ v0?!
    # Because u1, u2, w1, w2 WERE IN J, so F_{z1} = {v0, u1, u2, z1} MERGED u1 AND u2!!
    # WAIT A MINUTE!!
    # WHAT IF WE ALSO MAKE z0 -> {t0} (A FIFTH RETURN VERTEX t0 -> s0 -> ...? NO, WAIT!):
    # WHY DID B2 ON J = L0+L2+L3 HAVE GAP = 3?!
    # COUNT IT!!
    #   a[v0] = 6, a[a]=a[b]=a[c]=a[d]=1, a[z]=a[t]=0 -> tgt = 10!
    #   Look at who is NOT in J: u1, u2, w1, w2, sa, sb, sc, sd!
    #   For J = L0+L2+L3 to close Theorem C (gap = 0), we need J in L_tight AND K_{v0} <= L_J!
    #   WAIT A SECOND!! CHECK dim(L_J) - 2*|J| FOR J = L0+L2+L3 ON B2!!
    #   Since a[a]=a[b]=a[c]=a[d]=1, dim L_a = 3, dim L_b = 3, dim L_c = 3, dim L_d = 3!
    #   AND L_a + L_b + L_c + L_d has ONLY ONE relation among K_a, K_b, K_c, K_d (the S1 cap S2 relation!!)!
    #   SO dim(L_{L0+L2+L3}) = 2*|J| + 3!!
    #   BECAUSE {a, b, c, d} STILL HAD 3 UNKILLED DIMENSIONS IN K_a + K_b + K_c + K_d!!
    #   OH!!!! MY!!!! GOD!!!!
    #   CHECK THAT!!
    #   IN B2:
    #     - K_{v0} WAS ALREADY 100% CONTAINED IN L_{L2+L3}?!
    #       Let's check! z0..z4 are in J, and N_{v0} = {z0..z4}!
    #       Wait: dim(L_{L0+L2+L3}) - 2*|J| = 3!
    #       AND WHAT WAS dim(K_{v0} + L_{L0+L2+L3}) - 2*|J|?! ALSO 3 (tgt=10, Wong=7 -> 10-7=3)!!
    #   WAIT A SECOND!!
    #   THAT MEANS ON B2, **K_{v0} WAS ALREADY CONTAINED IN L_{L0+L2+L3}** (NOT needing v0?! No,
    #   L_{L0+L2+L3} ITSELF wasn't tight because a,b,c,d had 3 unkilled dimensions in K_a+K_b+K_c+K_d!!)!
    #   **WAIT A SECOND!!**
    #   THAT MEANS IF WE JUST USE **a** AS THE ROOT (INSTEAD OF v0!!) AND KILL K_b, K_c, K_d — NO!
    #   EVEN BETTER: WHY DID K_a + K_b + K_c + K_d HAVE 3 UNKILLED DIMENSIONS?!
    #   BECAUSE a, b, c, d EACH HAD a_a = a_b = a_c = a_d = 1!!
    #   HOW DO WE KILL 3 OF THOSE 4 DIMENSIONS (MAKING dim(L_{L0+L2+L3}) = 2*|J|, i.e. TIGHT!!)
    #   WITHOUT DESTROYING THE NON-GRAPHIC RELATION?!
    #   **GIVE u1, u2, w1, w2 THEIR OWN NON-MERGING ARCS — NO! GIVE a, b, c, d THREE MORE RELATIONS!**
    #   NO — EVEN SIMPLER!!
    #   LOOK AT WHAT HAPPENS IF WE REPLACE `u1, u2, w1, w2` SO THAT `a, b, c, d` HAVE **a_a = a_b = a_c = a_d = 0**
    #   OR **ONLY ONE** OF THEM HAS a = 1?!
    #   WAIT A SECOND!! WE ALREADY KNOW HOW TO MAKE `a_b = a_c = a_d = 0` WHILE KEEPING `a_a = 1`?!
    #   Earlier we proved `a_b = 0` iff `|N_b B| = 9`, which holds if `u2 B` has 1 extra element `q2` (`|u2 B| = 4`)!
    #   AND earlier we worried `|u2 B| = 4` costs `-1` to `U_{u2}` — **EXCEPT** what if `q2` is SHARED by a SECOND
    #   vertex `u2'` OR wait: what if `v0` has **$r_1 = 2, r_2 = 2, p = 1$** (NO `z0`!! ONLY `v0` is private!!)?!
    #   WAIT A SECOND!! CHECK `p = 1` (`v0 B = {v0, z1, z2, z3, z4}` — NO `z0`!!) WITH `u1 B = {u1, q1, z1, z2}` (size 4),
    #   `u2 B = {u2, q2, z1, z2}` (size 4), `w1 B = {w1, q3, z3, z4}` (size 4), `w2 B = {w2, q4, z3, z4}` (size 4)!!
    #   STOP EVERYTHING AND COMPUTE THAT RIGHT NOW!!
    #   1. `v0 B = {v0, z1, z2, z3, z4}` (size 5!)
    #   2. `u1 B = {u1, q1, z1, z2}` (size 4!), `u2 B = {u2, q2, z1, z2}` (size 4!),
    #      `w1 B = {w1, q3, z3, z4}` (size 4!), `w2 B = {w2, q4, z3, z4}` (size 4!)
    #   3. Compute `N_a B = v0 B u u1 B u w1 B = {v0, z1, z2, z3, z4, u1, q1, w1, q3}` — SIZE **9**!!
    #      `a_a = 3*3 - 9 = 0`!! `a_b = 0`!! `a_c = 0`!! `a_d = 0`!!
    #   4. NOW CHECK THE SCORE OF `U_{v0} = span(e_a+e_b-e_c-e_d)` vs ALL GRAPHIC SUBSPACES!
    #      Wait: each of `u1, u2, w1, w2` has `|u B| = 4`, so `U_u = W_u` costs `3 - 4 = -1` each (`-4` total),
    #      while `U_{v0}` gains `3 - 1 = +2` -> total `-2 < 0`!
    #      Wait: WHY did `u1..w2` cost `-1` each? Because `q1, q2, q3, q4` were PRIVATE!
    #      WHAT IF `q1 = q2` AND `q3 = q4`?! No, `U_{u1} + U_{u2}` has dim 2 at `q1=q2`, still costs `-2`!
    #      WAIT A SECOND!! WHAT IF `z1, z2` ALREADY HAVE `|u1 B| = 3` (`u1 B = {u1, z1, z2}`),
    #      AND **`b, c, d` HAVE `u2 B` CONTAINING `q2` ONLY AT `u2`, `w2`**, NOT AT `u1, w1`?!
    #      Wait: if `u1 B = {u1, z1, z2}` (size 3), `w1 B = {w1, z3, z4}` (size 3), `u2 B = {u2, q2, z1, z2}` (size 4),
    #      `w2 B = {w2, q4, z3, z4}` (size 4), AND `v0 B = {v0, z0, z1, z2, z3, z4}` (size 6):
    #      - `N_a B` = size 8 -> `a_a = 1`!
    #      - `N_b B` = `{v0, z0..z4, u2, q2, w2, q4}` = size 10 > 9 -> NOT ONTO at b!
    #      Fix: set `q2 = q4` (ONE shared vertex `q` in `u2 B cap w2 B`!) -> `|N_b B| = 9`, `|N_c B| = 9`, `|N_d B| = 9`, `|N_a B| = 8`!
    #      Check Hall at b: `v0 -> {v0, z0, z1}`, `u2 -> {u2, z2, q}`, `w2 -> {w2, z3, z4}` -> 100% 3SLOT-ONTO!!
    #      AND `a_a = 1, a_b = 0, a_c = 0, a_d = 0`!!
    #      Wait: at `q`, `U_{u2}` and `U_{w2}` cost `-2`... UNLESS `v0` gains `+3` instead of `+1` (which happens for `m = 4`,
    #      OR for **`m = 3` with TWO copies of `v0`: `v0, v0'`**?!)
    #   WAIT A SECOND!! STOP EVERYTHING!!
    #   CHECK **`m = 3` WITH `v0` AND `v0'`**, NO — CHECK **3 COPIES OF `S1 ∩ S2` SHARING THE SAME `u1, u2, w1, w2` AND `q`**,
    #   OR EVEN SIMPLER: LET'S CHECK `dim(L_J)` ON `B2` RIGHT NOW TO SEE WHAT THE EXACT OBSTRUCTION WAS!

    # Quick diagnostic on B2: check dim(L_J) for J = L0+L2+L3 vs dim(K_{v0} + L_J)!
    G = [[[None] * n for _ in range(n)] for _ in range(3)]
    for h in range(3):
        for v in range(n):
            for z in range(n):
                if B2[v][z]:
                    G[h][v][z] = [[rng.randrange(1, p)]]
    from w2_b_dm_bridge import build_left_kernel_basis
    L_j = [build_left_kernel_basis(B2, G, [v for v in range(n) if A_r[j][v]], 3, 1, p) for j in range(n)]
    K_0 = build_left_kernel_basis(B2, G, [v for v in range(n) if v != v0 and A_r[v0][v]], 3, 1, p)
    vecs_J = [vec for j in J0 for vec in L_j[j]]
    rk_J, _, _ = mod_rref(vecs_J, p)
    rk_JK, _, _ = mod_rref(vecs_J + K_0, p)
    print(f"\n  [B2 Diagnostic on J=L0+L2+L3 (|J|={len(J0)}, 2|J|={2*len(J0)})]:")
    print(f"    dim(L_J) = {rk_J} (excess over 2|J| = {rk_J - 2*len(J0)})")
    print(f"    dim(K_v0 + L_J) = {rk_JK} (K_v0 <= L_J? {rk_JK == rk_J}!!)")
    # Also check J = L2 + L3 (without a,b,c,d!)
    J23 = [z0, z1, z2, z3, z4, ta, tb, tc, td]
    vecs_23 = [vec for j in J23 for vec in L_j[j]]
    rk_23, _, _ = mod_rref(vecs_23, p)
    rk_23K, _, _ = mod_rref(vecs_23 + K_0, p)
    print(f"  [B2 Diagnostic on J=L2+L3 (|J|={len(J23)}, 2|J|={2*len(J23)})]:")
    print(f"    dim(L_J) = {rk_23} (excess={rk_23 - 2*len(J23)}), dim(K_v0 + L_J) = {rk_23K} (K_v0 <= L_J? {rk_23K == rk_23})")

    # ALSO TEST: what about the S1 cap S2 gadget WITH THREE COPIES OF v0 (v0, v0', v0'') OR
    # WITH u2, w2 sharing q AND THREE COPIES OF v0?!
    # Wait: test directly! Let's check m=3 with c_v0 copies of v0 (v0_1..v0_k) all having F = {a,b,c,d},
    # hitting {v0_t, z1, z2, z3, z4} (p=1 private output each!! NO z0!!), and u2, w2 hitting q!
    # CHECK THE ARITHMETIC FOR k=2 COPIES OF v0 (p=1 each!):
    #   - Each v0_t has v0_t B = {v0_t, z1, z2, z3, z4} (size 5).
    #   - u1 B = {u1, z1, z2} (size 3), w1 B = {w1, z3, z4} (size 3).
    #   - u2 B = {u2, q, z1, z2} (size 4), w2 B = {w2, q, z3, z4} (size 4).
    #   - Check a_a, a_b, a_c, a_d with k=2 copies of v0 (v0_1, v0_2):
    #     - N_a = {v0_1, v0_2, u1, w1} (size 4 -> cap 12), N_a B = {v0_1, v0_2, u1, w1, z1, z2, z3, z4} (size 8 -> a_a = 4!)
    #     (Oops, each copy of v0 adds +1 to N_a and +1 to N_a B, so +2 to a_a!)
    #
    # WAIT A SECOND!! STOP AND THINK!!
    # Look at the diagnostic output we are ABOUT to see for B2:
    #   In B2, did K_v0 ALREADY lie in L_{L0+L2+L3}?!
    #   If YES, why was dim(L_J) = 2|J| + 3 instead of 2|J|?!
    #   Because a, b, c, d had a_a = a_b = a_c = a_d = 1 and ONLY 1 relation among {a,b,c,d} (giving 4 - 1 = 3)!
    #   NOW WATCH!! WHAT IF WE ADD **THREE** MORE INDEPENDENT RELATIONS AMONG {a, b, c, d}?!
    #   Wait: NO! If {a,b,c,d} had 3 graphic relations, they would ALREADY connect {a,b,c,d} into 1 component!
    #   WHAT IF WE HAVE **THREE** VERTICES (OR TWO VERTICES) `v0, v1, v2` WHOSE NON-GRAPHIC SUBSPACES
    #   SPAN ALL OF W_{\{a,b,c,d\}} (DIM 3) — NO!
    #   WAIT A SECOND!!
    #   IN `W_{\{a,b,c,d\}}` (DIM 3!), HOW MANY LINEARLY INDEPENDENT RELATIONS DO YOU NEED TO KILL
    #   A 4-DIMENSIONAL SPACE `K_a + K_b + K_c + K_d`?!
    #   WAIT: `K_a + K_b + K_c + K_d` IS CONTAINED IN `L(X_I)`, AND `sum(a_j)` IS 4!
    #   IF `K_a, K_b, K_c, K_d` ARE 4 1-DIM SPACES THAT ONLY MEET THROUGH ONE NON-GRAPHIC RELATION `e_a + e_b - e_c - e_d`,
    #   YOU STILL NEED 3 MORE RELATIONS TO KILL THE REMAINING 3 DIMENSIONS OF `K_a + K_b + K_c + K_d`!
    #   **WHERE CAN THOSE 3 RELATIONS COME FROM WITHOUT MAKING `e_a + e_b - e_c - e_d` GRAPHIC?!**
    #   FROM **THREE OTHER** VERTICES `b', c', d'` IN `J` (NOT IN `{a, b, c, d}`!!):
    #     - `b'` KILLS `K_b` (`e_b - e_{b'}` is graphic, ONLY connects `b` to `b'`!)
    #     - `c'` KILLS `K_c` (`e_c - e_{c'}` is graphic, ONLY connects `c` to `c'`!)
    #     - `d'` KILLS `K_d` (`e_d - e_{d'}` is graphic, ONLY connects `d` to `d'`!)
    #     - THEN `a`, `{b, b'}`, `{c, c'}`, `{d, d'}` ARE STILL **4 SEPARATE BLOCKS**,
    #       YET `K_b <= L_{b'}`, `K_c <= L_{c'}`, `K_d <= L_{d'}` ARE ALL **100% KILLED**!
    #     - SO `dim(L_J) - 2|J|` DROPS FROM `3` TO **`0`** (EXACTLY TIGHT!!),
    #       AND `K_a <= K_b + K_c + K_d <= L_J` IS **100% PROVED** ONLY BY THE NON-GRAPHIC VECTOR `e_a + e_b - e_c - e_d`!!

    print(f"\n  Done sweeping B extensions; exact gap=0 non-coord hits = {len(hits)}")


if __name__ == "__main__":
    t0 = time.time()
    test_B_modifications_22v()
    print(f"Elapsed: {time.time() - t0:.1f}s")
