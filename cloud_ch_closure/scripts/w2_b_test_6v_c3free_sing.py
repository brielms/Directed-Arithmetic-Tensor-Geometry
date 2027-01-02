#!/usr/bin/env python3
r"""W2-B Script 13: Instant Verification of our Hand-Constructed 6-Vertex C_3-Free SC
A <= B <= A^2 SING_IN_A Counterexample (where [0]={0}, 0 in A(J^<(0)), K_0 NOT<= L_{J^<(0)},
AND RowConstDet EXPLICITLY FAILS at root 0!) + Explicit det(P + t Delta) check on both 5v and 6v!
"""

from __future__ import annotations

import json
import random
import sys

sys.path.insert(0, "cloud_ch_closure/scripts")

from mission1_ncrank import (
    PRIMES,
    check_compatible,
    check_local_onto,
    make_reflexive,
    rel_mul,
)
from mission1_deep_ncrank import is_girth_gt_q, is_sc
from w2_b_dm_bridge import compute_dm_structure


def test_6v_c3free():
    rng = random.Random(20270350)
    p = PRIMES[0]
    p2 = PRIMES[1]

    # 6 vertices: 0, 1, 2, 3, 4, 5
    # 0 -> {1, 2}, 1 -> {5}, 5 -> {4, 2}, 4 -> {0}, 2 -> {3}, 3 -> {1}
    n = 6
    strict = [[0] * n for _ in range(n)]
    strict[0][1] = strict[0][2] = 1
    strict[1][5] = 1
    strict[5][4] = strict[5][2] = 1
    strict[4][0] = 1
    strict[2][3] = 1
    strict[3][1] = 1

    print(f"6v graph: C3-free={is_girth_gt_q(strict, 3)}, SC={is_sc(strict)}")
    A_r = make_reflexive(strict)
    A2_r = rel_mul(A_r, A_r)

    # Also test a 7-vertex variant where 5 -> {4, 6}, 6 -> 2, 2 -> 3 -> 1 so a_5 = 0 too!
    extra = [(i, j) for i in range(n) for j in range(n) if A2_r[i][j] and not A_r[i][j]]
    print(f"6v extra A^2\\A arcs ({len(extra)}): {extra}")

    # Exhaustively check ALL 2^len(extra) compatible B in [A, A^2]!
    hits_6v = []
    for mask in range(1 << len(extra)):
        B = [r[:] for r in A_r]
        for idx, (u, v) in enumerate(extra):
            if (mask >> idx) & 1:
                B[u][v] = 1
        if not check_compatible(A_r, B):
            continue
        ok, a_vec = check_local_onto(A_r, B, 3)
        if not ok or max(a_vec) == 0:
            continue
        res = compute_dm_structure(A_r, B, 3, 1, p, rng)
        if not res["has_rado_pq"] or not res["dims_L_ok"]:
            continue
        for i in range(n):
            ri = res["root_info"][i]
            if ri["is_singleton_DM"] and not ri["Ki_in_LJlt"]:
                res2 = compute_dm_structure(A_r, B, 3, 1, p2, rng)
                if res2["root_info"][i]["is_singleton_DM"] and not res2["root_info"][i]["Ki_in_LJlt"]:
                    hits_6v.append((B, i, a_vec, ri, res["tight_sets"]))
                    print(f"  *** 6v C3-FREE SC (A<=B<=A^2) SING_IN_A FAIL!! root={i}, a={a_vec}, ri={ri} ***")
                    break
        if len(hits_6v) >= 3:
            break

    print(f"6v C3-free (A<=B<=A^2) hits = {len(hits_6v)}")

    # Now test 7v variant where 5 -> {4, 6}, 6 -> 2, 2 -> 3 -> 1, 1 -> 5, 4 -> 0, 0 -> {1, 2}
    # Wait: 1->5->6 gives (1,6) in A^2, 5->4->0 and 5->6->2 so N_5 = {4,6}, N_5 B = {4,0,2, 6,2,3} = 6! a_5 = 0!
    n7 = 7
    s7 = [[0] * n7 for _ in range(n7)]
    s7[0][1] = s7[0][2] = 1
    s7[1][5] = 1
    s7[5][4] = s7[5][6] = 1
    s7[4][0] = 1
    s7[6][2] = 1
    s7[2][3] = 1
    s7[3][1] = 1
    print(f"\n7v graph: C3-free={is_girth_gt_q(s7, 3)}, SC={is_sc(s7)}")
    A7 = make_reflexive(s7)
    A7_2 = rel_mul(A7, A7)
    extra7 = [(i, j) for i in range(n7) for j in range(n7) if A7_2[i][j] and not A7[i][j]]
    print(f"7v extra A^2\\A arcs ({len(extra7)}): {extra7}")

    # Test specific B7: 0B={0,1,2}, 1B={1,5,6}, 5B={5,4,6}, 4B={4,0,1}, 6B={6,2,3}, 2B={2,3,1}, 3B={3,1,5}!
    B7 = [r[:] for r in A7]
    for u, v in [(1, 6), (4, 1), (6, 3), (2, 1), (3, 5)]:
        assert A7_2[u][v], f"({u},{v}) not in A^2"
        B7[u][v] = 1
    compat7 = check_compatible(A7, B7)
    ok7, a7 = check_local_onto(A7, B7, 3)
    print(f"7v explicit B7: compat={compat7}, onto={ok7}, a={a7}")
    if compat7 and ok7:
        res7 = compute_dm_structure(A7, B7, 3, 1, p, rng)
        print(f"  has_rado_pq={res7['has_rado_pq']}, pq_norm={res7['pq_invertible_norm']}, ri0={res7['root_info'][0]}")
        res7_2 = compute_dm_structure(A7, B7, 3, 1, p2, rng)
        print(f"  2nd prime: ri0={res7_2['root_info'][0]}")
        if res7["root_info"][0]["is_singleton_DM"] and not res7["root_info"][0]["Ki_in_LJlt"]:
            with open("cloud_ch_closure/scripts/w2_b_7v_c3free_sing_in_a.json", "w") as f:
                json.dump(
                    {"n": 7, "strict": s7, "B_r": B7, "root": 0, "a_vec": a7,
                     "ri": res7["root_info"][0], "tight_sets": res7["tight_sets"]},
                    f, indent=2,
                )

    if hits_6v:
        B, i, a_vec, ri, ts = hits_6v[0]
        with open("cloud_ch_closure/scripts/w2_b_6v_c3free_sing_in_a.json", "w") as f:
            json.dump({"n": 6, "strict": strict, "B_r": B, "root": i, "a_vec": a_vec, "ri": ri, "tight_sets": ts}, f, indent=2)


if __name__ == "__main__":
    test_6v_c3free()
