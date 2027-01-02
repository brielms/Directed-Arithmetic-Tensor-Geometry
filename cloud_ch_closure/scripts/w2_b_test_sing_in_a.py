#!/usr/bin/env python3
r"""W2-B Script 8: Two Ultra-Sharp Checks:
1. Does SING_IN_A ([i]={i}, i in A(J^<(i)), K_i NOT<= L_{J^<(i)}) EVER exist on ANY compatible (A, B)
   (with invertible P), OR is [i]={i} => K_i <= L_{J^<(i)} an UNCONDITIONAL THEOREM generalizing DM-L2?!
2. Re-check Twisted C4[T5] (n=20, B = A^2) with FULL size-5+ L0/L0+/L1 checks to see whether ANY
   twisted C4[T5] / C4[T4] / C4[T3] B = A^2 graph genuinely breaks L0, L0+, or L1!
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
    circulant,
)
from mission1_deep_ncrank import is_girth_gt_q, is_sc
from w2_b_dm_bridge import compute_dm_structure
from w2_b_hard_b_eq_a2 import transitive_tournament


def test_sing_in_a_exhaustive_and_targeted():
    print("=" * 78)
    print("CHECK 1: DOES SING_IN_A ([i]={i} AND K_i NOT<= L_{J^<(i)}) EVER EXIST?!")
    print("=" * 78)
    rng = random.Random(20270301)
    p = PRIMES[0]
    p2 = PRIMES[1]

    # Test 1A: Targeted transitive-triangle-rich graphs (both SC and non-SC, C_3-free and even general compatible!)
    # Explicitly force 3 -> {0, 1}, 0 -> {1, 2} (so N_3 <= 0 A!) and search all compatible B!
    tested_pq = 0
    sing_in_a_pass = 0
    sing_in_a_fail = 0
    examples_fail = []

    for mode in ["C3free_SC", "C3free_any", "general_compat_any"]:
        mode_pq = 0
        mode_inA_pass = 0
        mode_inA_fail = 0
        for n in [4, 5, 6, 7]:
            trials = 250 if n <= 6 else 180
            for _ in range(trials):
                strict = [[0] * n for _ in range(n)]
                # Plant transitive triangle 3 -> {0, 1} and 0 -> {1, 2} if n >= 4
                if rng.random() < 0.5:
                    strict[3][0] = 1
                    strict[3][1] = 1
                    strict[0][1] = 1
                    if n >= 4:
                        strict[0][2] = 1
                if mode == "C3free_SC":
                    # Add a cycle through all vertices not breaking planted arcs
                    for i in range(n):
                        if not strict[(i + 1) % n][i]:
                            strict[i][(i + 1) % n] = 1
                    if not is_girth_gt_q(strict, 3):
                        strict = [[0] * n for _ in range(n)]
                        for i in range(n):
                            strict[i][(i + 1) % n] = 1
                pairs = [(i, j) for i in range(n) for j in range(n) if i != j and not strict[i][j] and not strict[j][i]]
                rng.shuffle(pairs)
                edge_p = rng.uniform(0.2, 0.7)
                for u, v in pairs:
                    if rng.random() < edge_p:
                        strict[u][v] = 1
                        if mode != "general_compat_any" and not is_girth_gt_q(strict, 3):
                            strict[u][v] = 0
                if mode == "C3free_SC" and not is_sc(strict):
                    continue
                if any(sum(strict[i]) == 0 for i in range(n)):
                    continue

                A_r = make_reflexive(strict)
                A2_r = rel_mul(A_r, A_r)
                B_r = [r[:] for r in A_r]
                bprob = rng.uniform(0.0, 1.0)
                for i in range(n):
                    for j in range(n):
                        if A2_r[i][j] and not A_r[i][j] and rng.random() < bprob:
                            B_r[i][j] = 1
                if not check_compatible(A_r, B_r):
                    continue
                ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
                if not ok_onto or max(a_vec) == 0:
                    continue

                res = compute_dm_structure(A_r, B_r, 3, 1, p, rng)
                if not res["has_rado_pq"] or not res["dims_L_ok"] or not res["dims_K_ok"]:
                    continue
                tested_pq += 1
                mode_pq += 1
                for i in range(n):
                    ri = res["root_info"][i]
                    if ri.get("error"):
                        continue
                    if ri["is_singleton_DM"] and ri["i_in_A_Jlt"]:
                        if ri["Ki_in_LJlt"]:
                            sing_in_a_pass += 1
                            mode_inA_pass += 1
                        else:
                            # Double check on 2nd prime!
                            res2 = compute_dm_structure(A_r, B_r, 3, 1, p2, rng)
                            ri2 = res2["root_info"][i]
                            if ri2["is_singleton_DM"] and not ri2["Ki_in_LJlt"]:
                                sing_in_a_fail += 1
                                mode_inA_fail += 1
                                if len(examples_fail) < 5:
                                    examples_fail.append({
                                        "mode": mode, "n": n, "strict": strict, "B_r": B_r,
                                        "root": i, "a_vec": a_vec, "ri": ri, "tight_sets": res["tight_sets"],
                                    })
                                    print(f"  *** GENUINE SING_IN_A FAIL!! [{mode}] n={n}, root={i}, a={a_vec}, ri={ri} ***")
        print(f"  Mode {mode:20s}: PQ_graphs={mode_pq:4d}, SING_IN_A_pass={mode_inA_pass:4d}, SING_IN_A_fail={mode_inA_fail}")

    print(f"\n  TOTAL: PQ_graphs={tested_pq}, SING_IN_A_pass={sing_in_a_pass}, SING_IN_A_fail={sing_in_a_fail}")
    if examples_fail:
        with open("cloud_ch_closure/scripts/w2_b_sing_in_a_fails.json", "w") as f:
            json.dump(examples_fail, f, indent=2)


def recheck_twisted_c4t5():
    print("\n" + "=" * 78)
    print("CHECK 2: RE-CHECKING TWISTED C4[T5] (n=20, B=A^2) FOR TRUE L0 / L0+ / L1 FAILURES!")
    print("=" * 78)
    rng = random.Random(20270220)
    c4 = circulant(4, [1])
    t5 = transitive_tournament(5)
    base = lex_blowup(c4, [t5, t5, t5, t5])
    n = 20
    fsz = 5
    cross_edges = [(i, j) for i in range(n) for j in range(n) if base[i][j] and (i // fsz != j // fsz)]
    int_edges = [(i, j) for i in range(n) for j in range(n) if base[i][j] and (i // fsz == j // fsz)]

    # Test 40 greedy twists of C4[T5] checking ALL subsets of the root's own fiber + size<=5 + non-in-neighbors!
    true_no_l0 = 0
    true_no_l0p = 0
    true_no_l1 = 0
    true_l3_b_eq_a2 = []

    for t in range(40):
        g = [r[:] for r in base]
        cand_edges = cross_edges[:] + int_edges[:]
        rng.shuffle(cand_edges)
        del_budget = rng.randint(2, len(cross_edges) // 2)
        deleted = 0
        for u, v in cand_edges:
            if deleted >= del_budget:
                break
            g[u][v] = 0
            if not is_sc(g):
                g[u][v] = 1
                continue
            A_r = make_reflexive(g)
            B_r = rel_mul(A_r, A_r)
            ok_onto, _ = check_local_onto(A_r, B_r, 3)
            if not ok_onto:
                g[u][v] = 1
                continue
            deleted += 1

        A_r = make_reflexive(g)
        B_r = rel_mul(A_r, A_r)
        ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
        if not ok_onto or max(a_vec) == 0:
            continue

        A_masks = [sum((1 << u) for u in range(n) if A_r[v][u]) for v in range(n)]
        B_masks = [sum((1 << u) for u in range(n) if B_r[v][u]) for v in range(n)]
        AB = rel_mul(A_r, B_r)
        AB_masks = [sum((1 << u) for u in range(n) if AB[v][u]) for v in range(n)]

        for rt in range(n):
            if a_vec[rt] == 0:
                continue
            cands = [j for j in range(n) if j != rt and not A_r[j][rt]]
            # Check: (1) rt's own fiber (layer) minus in-neighbors, (2) all subsets of cands up to size 5,
            # (3) all subsets of rt's fiber (<= 4 elements) + next fiber!
            layer_rt = [j for j in range((rt // fsz) * fsz, (rt // fsz + 1) * fsz) if j != rt and not A_r[j][rt]]
            found_l0 = False
            found_l0p = False
            # Test layer subsets first
            for mask in range(1 << len(layer_rt)):
                xa = A_masks[rt]
                xab = AB_masks[rt]
                sz = 1
                for idx in range(len(layer_rt)):
                    if (mask >> idx) & 1:
                        j = layer_rt[idx]
                        xa |= A_masks[j]
                        xab |= AB_masks[j]
                        sz += 1
                if 3 * xa.bit_count() - xab.bit_count() - 2 * sz == 0:
                    found_l0 = True
                    found_l0p = True
                    break
            if not found_l0:
                # Check all subsets of cands of size <= 5
                for r_sz in range(1, min(6, len(cands) + 1)):
                    for sub in itertools.combinations(cands, r_sz):
                        xa = A_masks[rt]
                        xab = AB_masks[rt]
                        for j in sub:
                            xa |= A_masks[j]
                            xab |= AB_masks[j]
                        if 3 * xa.bit_count() - xab.bit_count() - 2 * (1 + r_sz) == 0:
                            found_l0 = True
                            found_l0p = True
                            break
                    if found_l0:
                        break
            if not found_l0:
                true_no_l0 += 1
                # Also check L1 on layer_rt and on subsets of cands!
                found_l1 = False
                for J_try in [layer_rt, cands, [j for j in range(n) if j != rt]]:
                    tgt = a_vec[rt] + sum(a_vec[j] for j in J_try)
                    I_l, _, W_l = build_W_spaces(A_r, rt, J_try)
                    if eval_subspace_tuple(W_l, B_r, 3, len(I_l), PRIMES[0]) >= tgt:
                        found_l1 = True
                        break
                if not found_l1:
                    true_no_l1 += 1
                    print(f"  *** TRUE NO-L0(<=5)-NO-L1 ON B=A^2 C4[T5] twist {t}, rt={rt}, a={a_vec} ***")
                    true_l3_b_eq_a2.append((t, rt, a_vec, g))
    print(f"  Twisted C4[T5] recheck (40 twists): true_no_L0(<=5)={true_no_l0}, true_no_L1={true_no_l1}")


if __name__ == "__main__":
    t0 = time.time()
    test_sing_in_a_exhaustive_and_targeted()
    recheck_twisted_c4t5()
    print(f"\nDone in {time.time() - t0:.1f}s")
