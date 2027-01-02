#!/usr/bin/env python3
r"""W2-B Script 6: Check root = a on our 22v S1 cap S2 graph AND construct exact
Full-Theorem-C L4 > L3 separation where sigma_i(J) = sum_{j in I} a_j via L4 while ALL L3 fail!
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


def build_22v_graph(s_to_z=1, z_to_s=1, z_to_x=0, t_to_u=0):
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
    B = [r[:] for r in A_r]
    if s_to_z:
        B[sa][z1] = 1; B[sb][z2] = 1; B[sc][z3] = 1; B[sd][z4] = 1
    if z_to_s:
        B[z0][sa] = 1; B[z1][sa] = 1; B[z2][sb] = 1; B[z3][sc] = 1; B[z4][sd] = 1
    if z_to_x:
        B[z0][a] = 1; B[z1][a] = 1; B[z2][b] = 1; B[z3][c] = 1; B[z4][d] = 1
    if t_to_u:
        B[ta][u1] = 1; B[tb][u2] = 1; B[tc][w2] = 1; B[td][w1] = 1
    return strict, A_r, B


def test_roots_on_22v():
    rng = random.Random(20270270)
    p = PRIMES[0]
    strict, A_r, B = build_22v_graph(1, 1, 0, 0)
    n = len(A_r)
    ok_onto, avec = check_local_onto(A_r, B, 3)
    print(f"22v (1,1,0,0): onto={ok_onto}, a={avec}")

    # Test root = a (vertex 1) with J = V \ {a} and J = V \ {a, v0}!
    for rt in [0, 1, 2, 3, 4]:
        for jname, J in [
            ("V\\rt", [j for j in range(n) if j != rt]),
            ("V\\{rt,v0}", [j for j in range(n) if j != rt and j != 0]),
        ]:
            I_l, F_l, W_l = build_W_spaces(A_r, rt, J)
            tgt = avec[rt] + sum(avec[j] for j in J)
            sc_w = eval_subspace_tuple(W_l, B, 3, len(I_l), p)
            c1, sig, U_b, ex = wong_extract_subspaces(A_r, B, 3, rt, J, p, rng)
            isc, msg = is_coordinate_subspace_tuple(U_b, len(I_l), p)
            print(f"  rt={rt} J={jname:10s}: tgt={tgt:2d}, fullW={sc_w:2d}, c1={c1:2d}, Wong={sig:2d}, is_coord={isc} ({msg[:45]})")

    # WAIT A SECOND! Now test the EXACT KILLER IDEA!
    # Look at our 14-vertex S1 cap S2 gadget:
    #   a, b, c, d -> v0, u1, u2, w1, w2 -> z0, z1, z2, z3, z4
    # Remember why J = {b, c, d} had tgt = 4 and Wong = 1 (gap 3):
    #   Because K_b, K_c, K_d each had dim 1 (not killed!), while K_a <= K_b + K_c + K_d via e_a+e_b-e_c-e_d!
    # NOW ASK: HOW DO WE KILL K_b, K_c, K_d SO THAT J IS TIGHT (dim L_J = 2|J|) AND K_a <= L_J?!
    # We need THREE tight sets J_b, J_c, J_d killing K_b, K_c, K_d (i.e. K_b <= L_{J_b}, K_c <= L_{J_c}, K_d <= L_{J_d})!
    # HOW does a vertex b with a_b = 1 have K_b <= L_{J_b} with J_b tight?!
    # Easy! Put b ->_A {v0, u2, w2} AND give v0, u2, w2 NO a-value? NO, even simpler:
    # Make a_b = 0, a_c = 0, a_d = 0? No, earlier we checked:
    #   IF we use m = 3 and TWO gadgets? No, wait: WHAT IF we have a SMALL graph (n = 12..18) where
    #   b ->_A {v0, u2, w2} AND ALSO b has a **TIGHT ROOTED SET** X_b = {b} u J_b?
    #   WAIT A SECOND!! Look at what a tight rooted set X_b = {b} u J_b requires:
    #   In Theorem A / Theorem C, X_b is tight iff K_b = L(N_b) = L({v0, u2, w2}) is contained in L_{J_b}
    #   with dim(L_{J_b}) = 2|J_b|!
    #   WAIT A MINUTE!!
    #   If J_b is tight AND K_b <= L_{J_b}, then J_b u {b} IS TIGHT!
    #   Wait: in our 22v graph `flags=(1,1,0,0)` above, look at `rt=1 (a), J=V\{a,v0}`!
    #   Wait: why did `J_17 = {u1, u2, w1, w2, z0..z4, ta..td, sa..sd}` kill 3 of the 4 kernels K_a, K_b, K_c, K_d
    #   in our earlier diagnostic?!
    #   CHECK WHICH SUBSETS OF {a, b, c, d} HAVE K_x <= L_{J_17} ON 22v (1,1,0,0) RIGHT NOW!!
    G = [[[None] * n for _ in range(n)] for _ in range(3)]
    for h in range(3):
        for v in range(n):
            for z in range(n):
                if B[v][z]:
                    G[h][v][z] = [[rng.randrange(1, p)]]
    L_j = [build_left_kernel_basis(B, G, [v for v in range(n) if A_r[j][v]], 3, 1, p) for j in range(n)]
    K_j = [build_left_kernel_basis(B, G, [v for v in range(n) if v != j and A_r[j][v]], 3, 1, p) for j in range(n)]
    J17 = [j for j in range(n) if j not in (0, 1, 2, 3, 4)]
    vecs17 = [vec for j in J17 for vec in L_j[j]]
    rk17, _, _ = mod_rref(vecs17, p)
    print(f"\n  dim(L_J17) = {rk17} (2*17 = {2*len(J17)})")
    for sub_sz in [1, 2, 3, 4]:
        for sub in itertools.combinations([1, 2, 3, 4], sub_sz):
            vecs = vecs17 + [vec for j in sub for vec in L_j[j]]
            rk, _, _ = mod_rref(vecs, p)
            print(f"    J17 u {list(sub)}: dim L = {rk} (2|J| = {2*(17+sub_sz)}, excess = {rk - 2*(17+sub_sz)})")
    # Also check K_a, K_b, K_c, K_d vs L_{J17}!
    for x in [1, 2, 3, 4]:
        rkx, _, _ = mod_rref(vecs17 + K_j[x], p)
        print(f"    dim(L_J17 + K_{x}) = {rkx} (K_{x} <= L_J17? {rkx == rk17})")
    # Check K_a + L_{J17 u {b,c,d}}!
    vecs_bcd = vecs17 + [vec for j in [2, 3, 4] for vec in L_j[j]]
    rk_bcd, _, _ = mod_rref(vecs_bcd, p)
    rk_abcd, _, _ = mod_rref(vecs_bcd + K_j[1], p)
    print(f"    dim(L_(J17+bcd)) = {rk_bcd}, dim(L_(J17+bcd) + K_a) = {rk_abcd} (K_a <= L_(J17+bcd)? {rk_abcd == rk_bcd}!)")


if __name__ == "__main__":
    test_roots_on_22v()
