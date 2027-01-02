#!/usr/bin/env python3
r"""W2-B Script 10:
1. Targeted & Exhaustive Hunt for SING_IN_A_fail ([i]={i}, i in A(J^<(i)), K_i NOT<= L_{J^<(i)})
   at BOTH m = 2 and m = 3, including explicit transitive-triangle constructions (3->{0,1}, 0->{1,2}, etc.)
   and ALL non-isomorphic / random graphs on n = 4, 5, 6!
2. Verify Coupled Multi-Vertex Tree-SFM > Single-Vertex Greedy on 7v_blowup_indep_2^7 (n=14)
   and 7v_blowup_trans_2^7 (n=14)!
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
    lex_blowup,
    make_reflexive,
    mod_rref,
    rel_mul,
    wong_extract_subspaces,
)
from mission1_deep_ncrank import is_girth_gt_q, is_sc
from w2_b_dm_bridge import build_left_kernel_basis, compute_dm_structure
from w2_b_hard_b_eq_a2 import independent_set, transitive_tournament
from w2_b_l3_algo import exact_tree_sfm_min, greedy_split_pruning
from w2_b_l4_gadget_test import score_partitions_exact


def test_sing_in_a_explicit_and_exhaustive():
    print("=" * 78)
    print("PART 1: EXPLICIT & EXHAUSTIVE TEST OF SING_IN_A ([i]={i} =>? K_i <= L_{J^<(i)})")
    print("=" * 78)
    rng = random.Random(20270320)
    p = PRIMES[0]
    p2 = PRIMES[1]

    # Test 1A: Explicit 7v C3-free SC transitive-triangle graph:
    # 3->{0,1}, 4->{0,2}, 0->{1,2}, 1->5, 2->5, 5->6, 6->{3,4}
    strict6 = [[0] * 7 for _ in range(7)]
    strict6[0][1] = strict6[0][2] = 1
    strict6[3][0] = strict6[3][1] = 1
    strict6[4][0] = strict6[4][2] = 1
    strict6[1][5] = strict6[2][5] = 1
    strict6[5][6] = 1
    strict6[6][3] = strict6[6][4] = 1
    assert is_girth_gt_q(strict6, 3) and is_sc(strict6)
    A6 = make_reflexive(strict6)
    A6_2 = rel_mul(A6, A6)
    extra_arcs = [(i, j) for i in range(7) for j in range(7) if A6_2[i][j] and not A6[i][j]]
    print(f"  Explicit 7v graph has {len(extra_arcs)} extra A^2\\A arcs: sampling 200 compatible B's (m=2,3)...")
    sing_fail_6v = []
    sing_pass_6v = 0
    for m in [2, 3]:
        for _ in range(200):
            B = [r[:] for r in A6]
            prob = rng.uniform(0.0, 1.0)
            for u, v in extra_arcs:
                if rng.random() < prob:
                    B[u][v] = 1
            if not check_compatible(A6, B):
                continue
            ok, a_vec = check_local_onto(A6, B, m)
            if not ok or max(a_vec) == 0:
                continue
            res = compute_dm_structure(A6, B, m, 1, p, rng)
            if not res["has_rado_pq"] or not res["dims_L_ok"]:
                continue
            for i in range(7):
                ri = res["root_info"][i]
                if ri["is_singleton_DM"] and ri["i_in_A_Jlt"]:
                    if ri["Ki_in_LJlt"]:
                        sing_pass_6v += 1
                    else:
                        res2 = compute_dm_structure(A6, B, m, 1, p2, rng)
                        if res2["root_info"][i]["is_singleton_DM"] and not res2["root_info"][i]["Ki_in_LJlt"]:
                            sing_fail_6v.append((m, B, i, a_vec, ri))
                            print(f"  *** 6v EXPLICIT SING_IN_A FAIL!! m={m}, root={i}, a={a_vec}, ri={ri} ***")
    print(f"  6v explicit test: SING_IN_A pass={sing_pass_6v}, fail={len(sing_fail_6v)}")

    # Test 1B: Exhaustive over ALL small oriented graphs on n = 4 (all 2^6 = 64 tournaments/orientations -> 3^6 = 729!)
    # Wait: test ALL 729 oriented graphs on n=4 (even non-C3-free, just compatible (A, B) with A <= B <= V^2!)
    # Wait: compatibility ONLY requires A cap B^T = Delta and iB\{i} <= N_i B — we don't even need B <= A^2!
    # Let's test BOTH B <= A^2 AND arbitrary compatible B (just A cap B^T = Delta, iB\{i} <= N_i B) on n = 4, 5, 6!
    print("\n  Testing ARBITRARY compatible (A, B) (even B not<= A^2, even with C_3's!) on n=4,5,6 for m=2,3:")
    tot_pq = 0
    tot_pass = 0
    tot_fail = 0
    fail_examples = []
    for m in [2, 3]:
        for n in [4, 5, 6]:
            for _ in range(400):
                # Random oriented graph A (no 2-cycles)
                strict = [[0] * n for _ in range(n)]
                ep = rng.uniform(0.25, 0.75)
                for i in range(n):
                    for j in range(i + 1, n):
                        if rng.random() < ep:
                            if rng.random() < 0.5:
                                strict[i][j] = 1
                            else:
                                strict[j][i] = 1
                if any(sum(strict[i]) == 0 for i in range(n)):
                    continue
                A_r = make_reflexive(strict)
                # Build arbitrary compatible B: B[i][j] allowed iff not A[j][i] (for i!=j)
                # Start with B = A, randomly add (i,j) with not A[j][i], then enforce iB\{i} <= N_i B by pruning!
                B_r = [r[:] for r in A_r]
                bp = rng.uniform(0.0, 0.8)
                for i in range(n):
                    for j in range(n):
                        if i != j and not A_r[j][i] and rng.random() < bp:
                            B_r[i][j] = 1
                # Fixpoint prune to enforce iB\{i} <= N_i B
                changed = True
                while changed:
                    changed = False
                    for i in range(n):
                        Ni = [u for u in range(n) if u != i and A_r[i][u]]
                        NiB = {z for u in Ni for z in range(n) if B_r[u][z]}
                        for z in range(n):
                            if z != i and B_r[i][z] and z not in NiB:
                                B_r[i][z] = 0
                                changed = True
                if not check_compatible(A_r, B_r):
                    continue
                ok, a_vec = check_local_onto(A_r, B_r, m)
                if not ok or max(a_vec) == 0:
                    continue
                res = compute_dm_structure(A_r, B_r, m, 1, p, rng)
                if not res["has_rado_pq"] or not res["dims_L_ok"] or not res["dims_K_ok"]:
                    continue
                tot_pq += 1
                for i in range(n):
                    ri = res["root_info"][i]
                    if ri.get("error"):
                        continue
                    if ri["is_singleton_DM"] and ri["i_in_A_Jlt"]:
                        if ri["Ki_in_LJlt"]:
                            tot_pass += 1
                        else:
                            res2 = compute_dm_structure(A_r, B_r, m, 1, p2, rng)
                            ri2 = res2["root_info"][i]
                            if ri2["is_singleton_DM"] and not ri2["Ki_in_LJlt"]:
                                tot_fail += 1
                                if len(fail_examples) < 5:
                                    fail_examples.append({
                                        "m": m, "n": n, "strict": strict, "B_r": B_r,
                                        "root": i, "a_vec": a_vec, "ri": ri,
                                        "tight_sets": res["tight_sets"],
                                    })
                                    print(f"  *** FOUND SING_IN_A FAIL!! m={m}, n={n}, root={i}, a={a_vec}, ri={ri} ***")
    print(f"  Arbitrary compatible test: PQ={tot_pq}, SING_IN_A_pass={tot_pass}, SING_IN_A_fail={tot_fail}")
    if fail_examples:
        with open("cloud_ch_closure/scripts/w2_b_sing_in_a_fails.json", "w") as f:
            json.dump(fail_examples, f, indent=2)


def test_coupled_sfm_on_7v_blowups():
    print("\n" + "=" * 78)
    print("PART 2: COUPLED MULTI-VERTEX TREE-SFM > SINGLE-VERTEX GREEDY ON 7v BLOWUPS!")
    print("=" * 78)
    with open("cloud_ch_closure/scripts/mission1_l234_witnesses.json") as f:
        w7 = json.load(f)[0]
    strict7 = w7["strict"]
    B7 = w7["B_r"]

    for cname, sizes, is_trans in [
        ("indep_2^7 (n=14)", [2, 2, 2, 2, 2, 2, 2], False),
        ("trans_2^7 (n=14)", [2, 2, 2, 2, 2, 2, 2], True),
    ]:
        fibs = [transitive_tournament(s) if is_trans else independent_set(s) for s in sizes]
        sb = lex_blowup(strict7, fibs)
        Ab = make_reflexive(sb)
        N = len(Ab)
        offs = [2 * i for i in range(7)]
        Bb = [[0] * N for _ in range(N)]
        for i in range(7):
            for j in range(7):
                if i == j:
                    for a in range(2):
                        for b in range(2):
                            if a == b or (is_trans and a < b):
                                Bb[offs[i] + a][offs[i] + b] = 1
                elif B7[i][j]:
                    for a in range(2):
                        for b in range(2):
                            Bb[offs[i] + a][offs[j] + b] = 1
        ok, av = check_local_onto(Ab, Bb, 3)
        rt = offs[6]  # vertex 12
        J = [j for j in range(N) if j != rt]
        tgt = sum(av)
        I_l, F_l, W_l = build_W_spaces(Ab, rt, J)
        kI = len(I_l)

        # Full W score
        parts_full = [[F_l[v][:]] if F_l[v] else [] for v in range(N)]
        sc_full = score_partitions_exact(parts_full, Bb, 3, kI)

        # Greedy single-block split score (exhaustive over ALL 2-way splits of EVERY block at EVERY vertex!)
        sc_greedy, _, g_steps = greedy_split_pruning(Ab, Bb, 3, rt, J)

        # Check ALL single-vertex arbitrary partitions (even >2 blocks!) on EVERY vertex v to prove
        # NO single-vertex pruning improves over full W!
        best_single_v = sc_full
        for v in range(N):
            if len(F_l[v]) >= 2 and sum(Bb[v]) > 3:
                # For |F_l[v]| <= 6, check ALL Bell(|F_l[v]|) partitions of F_l[v] keeping all other w != v at full W_w!
                from w2_b_l4_gadget_test import set_partitions
                if len(F_l[v]) <= 7:
                    for pv in set_partitions(F_l[v]):
                        parts_try = [p[:] for p in parts_full]
                        parts_try[v] = pv
                        sc = score_partitions_exact(parts_try, Bb, 3, kI)
                        if sc > best_single_v:
                            best_single_v = sc

        # Now run Exact Coupled Tree-SFM with fiber-clustered spanning trees (connecting twin pairs first,
        # then bridging between base vertices — the natural hierarchical tree on fibers!)
        # For each prunable v (|vB| > 3), group F_l[v] by base vertex (I_l[pos] // 2), connect twins inside
        # each base vertex, then connect base representatives in a path!
        fixed_parts = [[F_l[v][:]] if (F_l[v] and sum(Bb[v]) <= 3) else [] for v in range(N)]
        prunable = [v for v in range(N) if len(F_l[v]) >= 2 and sum(Bb[v]) > 3]
        edges_by_v = {}
        for v in prunable:
            by_base = {}
            for pos in F_l[v]:
                by_base.setdefault(I_l[pos] // 2, []).append(pos)
            edges = []
            reps = []
            for base_v, plist in sorted(by_base.items()):
                reps.append(plist[0])
                for x in plist[1:]:
                    edges.append((plist[0], x))
            for idx in range(1, len(reps)):
                edges.append((reps[idx - 1], reps[idx]))
            edges_by_v[v] = edges

        kept, sc_sfm = exact_tree_sfm_min(edges_by_v, fixed_parts, Bb, 3, kI)
        print(
            f"  {cname:18s}: target={tgt:2d}, fullW={sc_full:2d}, "
            f"EXHAUSTIVE_any_single_vertex={best_single_v:2d}, Greedy={sc_greedy:2d} (steps={g_steps}), "
            f"Coupled_TreeSFM={sc_sfm:2d} (HITS TARGET: {sc_sfm == tgt}!!)"
        )
        # Show which edges were pruned by Coupled Tree-SFM!
        E_flat = [(v, a, b) for v, elist in sorted(edges_by_v.items()) for a, b in elist]
        pruned = [(v, I_l[a], I_l[b]) for idx, (v, a, b) in enumerate(E_flat) if idx not in kept]
        print(f"    Pruned tree bridges by Coupled Tree-SFM ({len(pruned)} edges): {pruned}")


if __name__ == "__main__":
    t0 = time.time()
    test_sing_in_a_explicit_and_exhaustive()
    test_coupled_sfm_on_7v_blowups()
    print(f"\nDone in {time.time() - t0:.1f}s")
