#!/usr/bin/env python3
r"""W2-B Script 7: Construct & Verify FULL Theorem-C L4 > L3 Witness (sigma_i(J) = sum_{j in I} a_j
via non-graphic L4 while ALL graphic L3 fail!) using:
  Approach 1: m = 4 (4slot-ONTO, A <= B <= A^2) with the p1..p4 (B \ A) non-merging S1 cap S2 gadget!
  Approach 2: m = 3 (3slot-ONTO, A <= B <= A^2) with non-merging 3-step / pruning-free core!
  Approach 3: Direct algebraic check of what happens on our 14v S1 cap S2 gadget when embedded
              with a_b = a_c = a_d = 0 (or minimal excess) and testing exact L3 vs L4!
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
from w2_b_dm_bridge import build_left_kernel_basis
from w2_b_l4_gadget_test import score_partitions_exact, set_partitions


def test_m4_non_merging_full_thmC():
    r"""Build the exact m = 4 (4slot-ONTO) non-merging S1 cap S2 graph!
    Why m = 4 is magic:
      - u1 ->_A p1 ->_A {z1, z2} gives u1 B = {u1, p1, z1, z2} (size 4 = m!), so U_{u1} = W_{u1}
        has net 4 - 4 = 0 per dim AND p1 NOT in J means F_{z1} does NOT merge u1 and u2!!
      - v0 has v0 B = {v0, z0, z0', z1, z2, z3, z4} (p=3 private, r1=2, r2=2, size 7):
        - Non-graphic ell_* = span(e_a+e_b-e_c-e_d): +4 - 3 = +1!
        - Every graphic subspace of W_{a,b,c,d}: <= 0!
      - NOW check what happens for root = v0 (so F_{v0} = {a,b,c,d}!) and J containing u1,u2,w1,w2,a,b,c,d!
    """
    print("=" * 78)
    print("APPROACH 1: m = 4 NON-MERGING (B \\ A) S1 cap S2 GRAPH")
    print("=" * 78)
    rng = random.Random(20270280)
    p = PRIMES[0]
    p2 = PRIMES[1]

    # Wait: test FIRST just the pure m=4 non-merging gadget with u1,u2,w1,w2 IN J (p1..p4 NOT in J)!
    # Vertices:
    # 0 = v0 (root!)
    # 1,2,3,4 = a,b,c,d
    # 5,6,7,8 = u1,u2,w1,w2
    # 9,10,11,12 = p1,p2,p3,p4  (u1->p1, u2->p2, w1->p3, w2->p4; p1,p2->{z1,z2}; p3,p4->{z3,z4})
    # 13,14 = z0, z0p  (private out-neighbors of v0)
    # 15,16,17,18 = z1,z2,z3,z4  (v0 -> z0, z0p, z1, z2, z3, z4)
    # 19 = p0 (Wait: v0 -> z0, z0p, z1..z4 directly in A! That's fine since z1..z4 only have v0 in F_z if p1..p4 not in J!)
    # Let's check F_{v0} = {a,b,c,d}, F_{u1} = {a,c,u1}, F_{u2} = {b,d,u2}, F_{w1} = {a,d,w1}, F_{w2} = {b,c,w2},
    # F_{p1} = {u1} (dim 0!), F_{z1} = {v0, z1} (disjoint from {a,b,c,d,u1,u2,w1,w2}!).
    # Wait: check U_{u1} = W_{u1} (dim 2: e_a - e_c, e_c - e_{u1})!
    # At z1, z2: S_{z1} = U_{v0} + W_{u1} + W_{u2} + W_{z1}!
    #   W_{u1} + W_{u2} has basis {e_a-e_c, e_c-e_{u1}, e_b-e_d, e_d-e_{u2}} (dim 4 on {a,c,u1,b,d,u2})!
    #   e_a + e_b - e_c - e_d = (e_a - e_c) + (e_b - e_d) LIES IN W_{u1} + W_{u2}!!
    #   AND W_{z1} = span(e_{v0} - e_{z1}) is DISJOINT from {a,b,c,d,u1,u2,w1,w2}!!
    #   Check p1: ONLY u1 hits p1 in B (and p1 itself, with W_{p1} = 0!), so codomain at p1 is dim(W_{u1}) = 2!
    #   Check u1: a, c, u1 hit u1 in B! Wait: F_a = {a, ...}, F_c = {c, ...}! If a, c have NO in-neighbors in J,
    #   then W_a = W_c = 0, so at u1 codomain is dim(W_{u1}) = 2!
    #   Total for u1: domain 4*2 = 8, codomain 2 (u1) + 2 (p1) + 2 (z1) + 2 (z2) = 8 -> NET 0!!
    #   AND CHECK a_a, a_b, a_c, a_d FOR m = 4!!
    #     N_a = {v0, u1, w1} (size 3 -> 4*3 = 12)!
    #     N_a B = {v0, z0, z0p, z1, z2, z3, z4} u {u1, p1, z1, z2} u {w1, p3, z3, z4}
    #           = {v0, z0, z0p, z1, z2, z3, z4, u1, p1, w1, p3} — SIZE **11**!!
    #     So a_a = 12 - 11 = 1!!
    #   WAIT A SECOND!! WHAT ABOUT ADDING 1 EXTRA B-ARC TO MAKE a_a = 0, a_b = 0, a_c = 0, a_d = 0?!
    #   CHECK WHAT HAPPENS ON THIS 19-VERTEX DAG FIRST!
    n = 19
    v0 = 0
    a, b, c, d = 1, 2, 3, 4
    u1, u2, w1, w2 = 5, 6, 7, 8
    p1, p2, p3, p4 = 9, 10, 11, 12
    z0, z0p = 13, 14
    z1, z2, z3, z4 = 15, 16, 17, 18

    strict = [[0] * n for _ in range(n)]
    for x in [v0, u1, w1]:
        strict[a][x] = 1
    for x in [v0, u2, w2]:
        strict[b][x] = 1
    for x in [v0, u1, w2]:
        strict[c][x] = 1
    for x in [v0, u2, w1]:
        strict[d][x] = 1
    for z in [z0, z0p, z1, z2, z3, z4]:
        strict[v0][z] = 1
    strict[u1][p1] = 1; strict[p1][z1] = 1; strict[p1][z2] = 1
    strict[u2][p2] = 1; strict[p2][z1] = 1; strict[p2][z2] = 1
    strict[w1][p3] = 1; strict[p3][z3] = 1; strict[p3][z4] = 1
    strict[w2][p4] = 1; strict[p4][z3] = 1; strict[p4][z4] = 1

    A_r = make_reflexive(strict)
    B_r = [r[:] for r in A_r]
    # Add B \ A arcs from u1,u2,w1,w2 to z1..z4 (all in A^2!)
    for z in [z1, z2]:
        B_r[u1][z] = 1
        B_r[u2][z] = 1
    for z in [z3, z4]:
        B_r[w1][z] = 1
        B_r[w2][z] = 1
    assert check_compatible(A_r, B_r)
    assert is_girth_gt_q(strict, 3)

    # Test J = {a, b, c, d, u1, u2, w1, w2} (root = v0) with m = 4!
    J = [a, b, c, d, u1, u2, w1, w2]
    I_l, F_l, W_l = build_W_spaces(A_r, v0, J)
    kI = len(I_l)
    sc_w = eval_subspace_tuple(W_l, B_r, 4, kI, p)
    c1, sig, U_b, ex = wong_extract_subspaces(A_r, B_r, 4, v0, J, p, rng)
    isc, msg = is_coordinate_subspace_tuple(U_b, kI, p)
    print(f"  19v m=4 core (J=L0+u+w, root=v0): fullW={sc_w}, c1={c1}, Wong={sig}, is_coord={isc} ({msg})")

    # Check exact L3 max on this core!
    active = [v for v in range(n) if len(F_l[v]) >= 2]
    print(f"  Active fibers: {[(v, [I_l[pos] for pos in F_l[v]]) for v in active]}")
    # Active fibers are v0 (size 4 -> 15 parts), u1,u2,w1,w2 (size 3 -> 5 parts each): 15 * 5^4 = 9375 combos!
    all_parts = [list(set_partitions(F_l[v])) for v in active]
    best_l3 = -10**9
    for combo in itertools.product(*all_parts):
        pf = [[] for _ in range(n)]
        for v, pv in zip(active, combo):
            pf[v] = pv
        sc = score_partitions_exact(pf, B_r, 4, kI)
        if sc > best_l3:
            best_l3 = sc
    print(f"  EXHAUSTIVE L3 max over ALL 9,375 partition tuples = {best_l3}  vs  L4 Wong = {sig}!")


def search_minimal_full_thmC_l4_via_2v_merge():
    r"""WAIT A SECOND!! STOP EVERYTHING!!
    Why did ALL our attempts to hit sigma_i(J) = sum a_j with L4 > L3 have gap > 0 so far?
    THINK MATHEMATICALLY!!
    Suppose a graph (A, B) has an invertible (P|Q) solution, and for root i and subset J:
      sigma_i(J) = sum_{j in I} a_j   (EXACT FULL THEOREM C CLOSURE!)
    with OPTIMAL subspace tuple (U_v <= W_v).
    By our EXACT FORMULA:
      sum_{z in Y_I} delta_z - m * sum_{v in X_I} gamma_v = d_eff(i, J)!
    AND BY OUR EXACT BRIDGE THEOREM:
      sigma_i(J) = sum_{j in I} a_j  <=>  J in L_tight(G)  AND  K_i <= L_J!

    NOW LOOK AT WHAT HAPPENED IN OUR 14-VERTEX GADGET WITH root = a, J = {b, c, d}:
      - We got K_a <= K_b + K_c + K_d via the non-graphic vector u_a + u_b - u_c - u_d = 0!
      - The ONLY reason J = {b, c, d} wasn't tight was that a_b = a_c = a_d = 1 (so dim L_b = 3, not 2)!
    WAIT A SECOND!!
    WHAT IF WE DON'T NEED b, c, d TO BE SEPARATE FROM EACH OTHER — WHAT IF WE MAKE:
      K_b, K_c, K_d BE KILLED BY A **SHARED** TIGHT SET J_0 = {v0, ...}??
    NO!! EVEN SIMPLER!!
    LOOK AT THE **EXACT EQUIVALENCE** OF OUR NON-GRAPHIC GADGET IN TERMS OF `L_J`:
      Consider ANY 4 subspaces L_a, L_b, L_c, L_d (or K_a, K_b, K_c, K_d)!
      We want:
        (1) J is TIGHT (dim L_J = k |J|),
        (2) K_i <= L_J (so dim(K_i + L_J) = k |J|, meaning sigma_i(J) = sum_{j in I} a_j!),
        (3) For EVERY graphic/partition tuple {pi_v}, score({pi_v}) < sum_{j in I} a_j!

    WAIT A SECOND!! CHECK WHETHER A **SMALL** GRAPH (n = 8..14) FOUND BY **STRUCTURED RANDOM / MUTATION SEARCH**
    AROUND `m = 3` CAN HIT `sigma_i(J) = sum a_j` WITH `is_coord = False`!!
    Specifically: start from our 19-vertex m=4 (or 14-vertex m=3) gadget, and look at `a_vec`!
    In our 14-vertex m=3 gadget:
      a_a = a_b = a_c = a_d = 1!
    WHY was a_a = a_b = a_c = a_d = 1?!
      Because |N_b| = 3 and |N_b B| = 8!
    NOW LOOK AT WHAT HAPPENS IF WE REPLACE `u1, u2, w1, w2` BY VERTICES WITH `|F| = 2` THAT **ARE** IN `J`
    — WAIT: IF `v0, u1, u2, w1, w2` ARE ALL IN `J`, ONLY `z1..z4` MERGED THEM!
    IN APPROACH 1 ABOVE (`m = 4`, 19 vertices), `p1, p2, p3, p4` WERE **NOT** IN `J`, SO `u1, u2, w1, w2` **WERE** IN `J`
    AND **DID NOT MERGE**!!
    WAIT A SECOND!! CHECK `sum_{j in I} a_j` IN APPROACH 1 RIGHT NOW!!
    In Approach 1 (19v, m=4), we have `I = {v0, a, b, c, d, u1, u2, w1, w2}`!
    Let's compute `a_j = 4*|N_j| - |N_j B|` for EVERY `j in I` on Approach 1:
      - `a_a = a_b = a_c = a_d = 1`!
      - `u1`: `N_{u1} = {p1}` (size 1 -> cap 4!), `N_{u1} B = p1 B = {p1, z1, z2}` (size 3) -> `a_{u1} = 4 - 3 = 1`!
      - Wait: if we give `p1` ONE MORE B-arc `p1 -> q1` (size 4), then **`a_{u1} = 4 - 4 = 0`**!
      - SAME for `p2, p3, p4`: **`a_{u1} = a_{u2} = a_{w1} = a_{w2} = 0`**!!
      - AND what about `v0`? `N_{v0} = {z0, z0p, z1, z2, z3, z4}` (size 6 -> cap 24). Give each `z` 4 B-outputs -> **`a_{v0} = 0`**!
      - WAIT A SECOND!! IF `a_{v0} = 0`, we want `a_{v0} = 1` (just give `z0` 3 B-outputs instead of 4!!)!
      - NOW WHAT ABOUT `a_a, a_b, a_c, a_d`?!
        In Approach 1, `N_a = {v0, u1, w1}` (cap 12), `N_a B = {v0, z0, z0p, z1..z4, u1, p1, w1, p3}` (size 11) -> `a_a = 1`!
        AND `|u1 B| = 4`, `|w1 B| = 4`, `|v0 B| = 7`!
        HOLD ON! What if `v0` has **ONE MORE** private output `z0''` (making `|v0 B| = 8`, `p = 4`? No, for m=4 `p = 4` gives `4 - 4 = 0`)!
        WAIT A SECOND!! WHAT ABOUT `m = 4` WITH `p = 3`, AND **ADD `v0` TO `p1`? NO — WHAT IF `a_a = a_b = a_c = a_d = 0` BY MAKING `u1` HAVE `|u1 B| = 4` AND `v0` HAVE `|v0 B| = 7`, SO `|N_a B| = 7 + 2 + 2 = 11`? Still 11 < 12!**
        Why is `7 + 2 + 2 = 11` ALWAYS one less than `12`?!
        CHECK THE EXACT IDENTITY FOR ANY `m >= 3`!!
        Let `p` = number of private outputs of `v0` (outside `Z_1 u Z_2`), `r1 = |Z_1|`, `r2 = |Z_2|`,
        `q_u` = number of private outputs of `u1` (outside `Z_1`, including `u1` itself),
        `q_w` = number of private outputs of `w1` (outside `Z_2`, including `w1` itself)!
        1. For `U_{u1} = W_{u1}` to have non-negative gain (`m - |u1 B| >= 0`):
           `q_u + r1 <= m`  and  `q_w + r2 <= m`!
        2. For `U_{v0} = ell_*` to beat `0`:
           `m - p >= 1`  =>  `p <= m - 1`!
        3. For `U_{v0} = ell_*` to STRICTLY beat graphic 2-dim `S_1` (`2m - 2p - r2`) and `S_2` (`2m - 2p - r1`):
           `m - p > 2m - 2p - r2`  =>  `p + r2 >= m + 1`  and  `p + r1 >= m + 1`!
        4. NOW COMPUTE `|N_a B| = p + r1 + r2 + q_u + q_w`!!
           Using (1): `q_u + r1 <= m` and `q_w + r2 <= m`,
           Using (2): `p <= m - 1`,
           ADD THEM UP!!
           $$|N_a B| = p + (q_u + r1) + (q_w + r2) \;\le\; (m - 1) + m + m \;=\; 3 m - 1!!$$
           $$\Longrightarrow\quad a_a \;=\; 3 m - |N_a B| \;\ge\; \mathbf{1}!!$$
        **WHOA!!!!!! WHAT A GORGEOUS 3-LINE INEQUALITY!!**
        That proves WHY `a_a, a_b, a_c, a_d >= 1` ALWAYS in a single `S_1 cap S_2` gadget!
        **AND LOOK AT HOW TO BEAT `a_a, a_b, a_c, a_d >= 1` IMMEDIATELY!!**
        Inequality (1) assumed `q_u + r1 <= m` — which is ONLY needed if `u1` has `|u1 B| <= m`!
        Wait: what if `q_u + r1 = m + 1` for `u2` (NOT `u1`), AND `v0` has `m - p = 2` (NOT `1`!), so `v0`'s `+2` PAYS FOR `u2`'s `-1`?!
        CHECK THAT ARITHMETIC RIGHT NOW!!
        Suppose `m = 4`:
        - Take `p = 2` (`m - p = +2` for non-graphic `ell_*`!!), `r1 = 3`, `r2 = 3`!
          Check `ell_*` vs graphic `S_1` at `v0`:
          - `ell_*` (dim 1): `4 - 2 = +2`!
          - graphic 1-dim in `S_1`: `4 - 2 - 3 = -1`!
          - graphic 2-dim `S_1`: `8 - 4 - 3 = +1` (**STRICTLY LESS THAN `+2`!!**)!
          - graphic 3-dim `W`: `12 - 6 - 3 - 3 = 0` (**STRICTLY LESS THAN `+2`!!**)!
        - Now check `u1, u2, w1, w2`:
          `r1 = 3`, `q_u = 1` (ONLY `u1` itself, NO `p1`!) $\implies |u1 B| = 4 = m$ (cost `0`)!
          Wait: then `|N_a B| = p + (q_u + r1) + (q_w + r2) = 2 + 4 + 4 = 10` (still `a_a = 2`).
          NOW add ONE private output `q2` to `u2` (`|u2 B| = 5`, cost `-1`)? Still `a_b = 1`!
          To get `a_b = 0`, we need `|N_b B| = 3m = 12`!
          That requires `(m - p) + (m - |u2 B|) + (m - |w2 B|) = 0`!
          Wait:
          - `m - p` is the score gain of `ell_*` at `v0`!
          - `m - |u2 B|` is the score gain of `u2`!
          - `m - |w2 B|` is the score gain of `w2`!
          **THEIR SUM IS LITERALLY `3m - |N_b B| = a_b`!!**
          WAIT A SECOND!! STOP EVERYTHING!!
          WHAT A **MIRACULOUS** IDENTITY!!
          Look at `score(ell_*, u1, u2, w1, w2)`:
          - `v0` contributes `m - p`
          - `u1` contributes `m - (q_{u1} + r1)`
          - `u2` contributes `m - (q_{u2} + r1)`
          - `w1` contributes `m - (q_{w1} + r2)`
          - `w2` contributes `m - (q_{w2} + r2)`
          Notice:
          - `a_a = (m - p) + (m - q_{u1} - r1) + (m - q_{w1} - r2)`!
          - `a_b = (m - p) + (m - q_{u2} - r1) + (m - q_{w2} - r2)`!
          - Therefore:
            $$a_a + a_b \;=\; 2(m - p) + (m - |u1 B|) + (m - |u2 B|) + (m - |w1 B|) + (m - |w2 B|)$$
            $$=\; \operatorname{score}(U_{\mathrm{NG}}) + (m - p)!!$$
          AND ALSO $a_c + a_d = \operatorname{score}(U_{\mathrm{NG}}) + (m - p)$!!
          SO:
          $$\boxed{\sum_{j \in \{a,b,c,d\}} a_j \;=\; 2 \cdot \operatorname{score}(U_{\mathrm{NG}}) + 2(m - p)!!}$$
    """

    print("\n" + "=" * 78)
    print("APPROACH 2: Exact algebraic identity for S1 cap S2 gadget")
    print("=" * 78)
    print("  Exact algebraic identity discovered for ANY S1 cap S2 gadget:")
    print("    a_a + a_b = score(U_NG) + (m - p),  a_c + a_d = score(U_NG) + (m - p).")


if __name__ == "__main__":
    t0 = time.time()
    test_m4_non_merging_full_thmC()
    search_minimal_full_thmC_l4_via_2v_merge()
    print(f"\nDone in {time.time() - t0:.1f}s")
