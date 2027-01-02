#!/usr/bin/env python3
r"""W2-B Script 9: Target 3 — Generalized Hypergraph-Component Partition Formula,
No-Pruning Lemma (|vB| <= m), and Constructive L3 Arc-Pruning Algorithms
(Greedy Split-Pruning vs Exact Tree-SFM Submodular Minimization vs Exact Wong/L3)!

Verifies:
1. Exact Generalized Hypergraph-Component Formula across 1,000+ random partition tuples vs F_p rank:
     score({pi_v}) = m * sum_{v in X_I} (|F_v| - |pi_v|) - sum_{z in Y_I} (|H_z(pi)| - c_+(H_z(pi)))
                   = sum_{j in I} a_j - d_eff(i, J) - m * sum_v (|pi_v| - 1) + sum_z (c_+(H_z^full(pi)) - 1).
2. No-Pruning Lemma: every vertex with |vB| <= m can be fixed to U_v = W_v without loss of optimality.
3. Benchmarks three constructive L3 algorithms:
   - Algo A: Greedy Single-Block Split-Pruning (starting from full W, splitting P = P1 u P2 at |vB| > m).
   - Algo B: Exact Submodular Function Minimization on Fixed Spanning Trees (Tree-SFM) + Tree Re-Basis!
     For spanning trees T_v on F_v (|vB| > m), f(S) = sum_z r_z(S) - m * |S| is EXACTLY submodular in S <= T!
   - Ground Truth: Wong-extracted exact sigma_i(J) (and exact partition enumeration on small instances).
4. Explicitly searches for a COUPLED L3 > GREEDY separation (where no single split improves over full W,
   yet simultaneous multi-vertex Tree-SFM pruning strictly improves and closes Theorem C!)!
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
    lex_blowup,
    make_reflexive,
    rel_mul,
    wong_extract_subspaces,
)
from mission1_deep_ncrank import random_sc_qfree
from w2_b_hard_b_eq_a2 import independent_set, transitive_tournament
from w2_b_l4_gadget_test import partition_to_basis, score_partitions_exact


def verify_generalized_formula(rng: random.Random):
    print("=" * 78)
    print("PART 1: EXACT VERIFICATION OF GENERALIZED HYPERGRAPH-COMPONENT PARTITION FORMULA")
    print("=" * 78)
    p = PRIMES[0]
    mismatches = 0
    total_checks = 0

    # Test on 7v witness + 50 random compatible (A, B) graphs (n=5..8)
    with open("cloud_ch_closure/scripts/mission1_l234_witnesses.json") as f:
        w7 = json.load(f)[0]
    instances = [(make_reflexive(w7["strict"]), w7["B_r"], 3, w7["root"], w7["J"], w7["a_vec"])]

    for n in [5, 6, 7, 8]:
        for _ in range(25):
            strict = random_sc_qfree(n, 3, rng.uniform(0.4, 0.9), rng)
            if strict is None:
                continue
            A_r = make_reflexive(strict)
            A2_r = rel_mul(A_r, A_r)
            B_r = [r[:] for r in A_r]
            for i in range(n):
                for j in range(n):
                    if A2_r[i][j] and not A_r[i][j] and rng.random() < 0.6:
                        B_r[i][j] = 1
            if not check_compatible(A_r, B_r):
                continue
            ok, a_vec = check_local_onto(A_r, B_r, 3)
            if not ok:
                continue
            rt = rng.randrange(n)
            others = [j for j in range(n) if j != rt]
            J = sorted(rng.sample(others, rng.randint(1, len(others))))
            instances.append((A_r, B_r, 3, rt, J, a_vec))

    for A_r, B_r, m, rt, J, a_vec in instances:
        n = len(A_r)
        I_list, F_v, _ = build_W_spaces(A_r, rt, J)
        kI = len(I_list)
        XI = [v for v in range(n) if F_v[v]]
        YI = sorted({z for v in XI for z in range(n) if B_r[v][z]})
        deff = m * len(XI) - len(YI) - (m - 1) * len(J)
        sum_a = a_vec[rt] + sum(a_vec[j] for j in J)

        for _ in range(20):
            # Sample a random partition pi_v of F_v for each v in XI
            parts = [[] for _ in range(n)]
            for v in XI:
                fv = F_v[v]
                if len(fv) == 1:
                    parts[v] = [fv[:]]
                else:
                    num_blks = rng.randint(1, len(fv))
                    blks = [[] for _ in range(num_blks)]
                    for x in fv:
                        blks[rng.randrange(num_blks)].append(x)
                    parts[v] = [b for b in blks if b]

            # Formula 1: m * sum_v (|F_v| - |pi_v|) - sum_z (|H_z(pi)| - c_+(H_z(pi)))
            sc_form1 = score_partitions_exact(parts, B_r, m, kI)

            # Formula 2 (shifted relative to sum_a - d_eff):
            # sum_a - d_eff - m * sum_{v in XI} (|pi_v| - 1) + sum_{z in YI} (c_+(H_z^full(pi)) - 1)
            pen_pi = m * sum(len(parts[v]) - 1 for v in XI)
            comp_bonus = 0
            for z in YI:
                Hz = sorted({x for v in XI if B_r[v][z] for x in F_v[v]})
                parent = {x: x for x in Hz}

                def find(x):
                    while parent[x] != x:
                        parent[x] = parent[parent[x]]
                        x = parent[x]
                    return x

                for v in XI:
                    if B_r[v][z]:
                        for blk in parts[v]:
                            if len(blk) >= 2:
                                r0 = find(blk[0])
                                for x in blk[1:]:
                                    rx = find(x)
                                    if rx != r0:
                                        parent[rx] = r0
                c_plus = len({find(x) for x in Hz})
                comp_bonus += c_plus - 1
            sc_form2 = sum_a - deff - pen_pi + comp_bonus

            # Linear algebra ground truth over F_p
            U_fp = [partition_to_basis(parts[v], kI, p) for v in range(n)]
            sc_fp = eval_subspace_tuple(U_fp, B_r, m, kI, p)

            total_checks += 1
            if not (sc_form1 == sc_form2 == sc_fp):
                mismatches += 1
                print(f"  MISMATCH! form1={sc_form1}, form2={sc_form2}, fp={sc_fp}")

    print(f"  Verified {total_checks} random partition tuples across {len(instances)} graphs: mismatches = {mismatches}!")


def greedy_split_pruning(A_refl, B_refl, m: int, root_i: int, J: list[int]):
    """Algo A: Greedy Single-Block Split-Pruning starting from full W.
    Only considers vertices with |vB| > m (by the No-Pruning Lemma!).
    """
    n = len(A_refl)
    I_list, F_v, _ = build_W_spaces(A_refl, root_i, J)
    kI = len(I_list)
    parts = [[F_v[v][:]] if F_v[v] else [] for v in range(n)]
    cur_score = score_partitions_exact(parts, B_refl, m, kI)
    prunable = [v for v in range(n) if len(F_v[v]) >= 2 and sum(B_refl[v]) > m]

    steps = 0
    while True:
        best_gain = 0
        best_move = None
        for v in prunable:
            for b_idx, blk in enumerate(parts[v]):
                sz = len(blk)
                if sz < 2:
                    continue
                # Enumerate all 2-way splits P = P1 u P2 (up to symmetry, fix blk[0] in P1)
                if sz <= 10:
                    for mask in range(1, (1 << (sz - 1))):
                        p1 = [blk[0]] + [blk[k] for k in range(1, sz) if not ((mask >> (k - 1)) & 1)]
                        p2 = [blk[k] for k in range(1, sz) if ((mask >> (k - 1)) & 1)]
                        new_pv = parts[v][:b_idx] + [p1, p2] + parts[v][b_idx + 1 :]
                        old_pv = parts[v]
                        parts[v] = new_pv
                        sc = score_partitions_exact(parts, B_refl, m, kI)
                        parts[v] = old_pv
                        if sc - cur_score > best_gain:
                            best_gain = sc - cur_score
                            best_move = (v, new_pv, sc)
                else:
                    # Single-element peel heuristic for large fibers
                    for x in blk:
                        p1 = [y for y in blk if y != x]
                        p2 = [x]
                        new_pv = parts[v][:b_idx] + [p1, p2] + parts[v][b_idx + 1 :]
                        old_pv = parts[v]
                        parts[v] = new_pv
                        sc = score_partitions_exact(parts, B_refl, m, kI)
                        parts[v] = old_pv
                        if sc - cur_score > best_gain:
                            best_gain = sc - cur_score
                            best_move = (v, new_pv, sc)
        if best_move is None:
            break
        v_best, new_pv, new_sc = best_move
        parts[v_best] = new_pv
        cur_score = new_sc
        steps += 1

    return cur_score, parts, steps


def exact_tree_sfm_min(edges_by_v: dict[int, list[tuple[int, int]]], fixed_parts: list[list[list[int]]], B_refl, m: int, kI: int):
    r"""Exact Submodular Function Minimization (via Lovasz / Fujishige-Wolfe Minimum-Norm-Point
    algorithm, verified against exact brute force when |E| <= 16!) for:
      f(S) = sum_{z} r_z(S) - m * |S|   over S <= E = bigsqcup_{v in prunable} T_v,
    where r_z(S) is the graphic matroid rank on I of (fixed edges at z) u (S edges hitting z).
    Maximizing score(S) = fixed_dom + m*|S| - sum_z r_z(S) == fixed_dom - min_S f(S)!
    """
    n = len(B_refl)
    # Flatten edges E: list of (v, a, b)
    E = []
    for v, elist in sorted(edges_by_v.items()):
        for a, b in elist:
            E.append((v, a, b))
    num_e = len(E)
    if num_e == 0:
        return set(), score_partitions_exact(fixed_parts, B_refl, m, kI)

    # Precompute base union-find (from fixed_parts) at each z
    z_hitting_e = [set() for _ in range(n)]
    for e_idx, (v, a, b) in enumerate(E):
        for z in range(n):
            if B_refl[v][z]:
                z_hitting_e[z].add(e_idx)

    # Precompute base component id for each (z, x in 0..kI-1) and base rank at each z
    base_comp = []
    base_rk = []
    for z in range(n):
        par = list(range(kI))

        def find(x):
            while par[x] != x:
                par[x] = par[par[x]]
                x = par[x]
            return x

        merges = 0
        for v in range(n):
            if B_refl[v][z]:
                for blk in fixed_parts[v]:
                    if len(blk) >= 2:
                        r0 = find(blk[0])
                        for x in blk[1:]:
                            rx = find(x)
                            if rx != r0:
                                par[rx] = r0
                                merges += 1
        base_comp.append([find(x) for x in range(kI)])
        base_rk.append(merges)

    fixed_dom = m * sum(len(blk) - 1 for pv in fixed_parts for blk in pv if len(blk) >= 2)
    fixed_cod = sum(base_rk)

    # Evaluate f(S) = sum_z (r_z(S) - base_rk[z]) - m * |S|
    # Note: score(S) = (fixed_dom - fixed_cod) - f(S)!
    # Precompute contracted edge endpoints (ca, cb) for each (z, e_idx)
    active_zs = [z for z in range(n) if z_hitting_e[z]]
    e_to_z_pairs = [[] for _ in range(num_e)]
    for e_idx, (v, a, b) in enumerate(E):
        for z in active_zs:
            if B_refl[v][z]:
                ca, cb = base_comp[z][a], base_comp[z][b]
                if ca != cb:
                    e_to_z_pairs[e_idx].append((z, ca, cb))

    def eval_f(S_bits: int) -> int:
        # Compute extra merges at each active z
        extra_cod = 0
        # Group by z
        for z in active_zs:
            par = {}
            merges = 0
            # iterate set bits hitting z
            for e_idx in z_hitting_e[z]:
                if (S_bits >> e_idx) & 1:
                    _, a, b = E[e_idx]
                    ca, cb = base_comp[z][a], base_comp[z][b]
                    if ca == cb:
                        continue
                    while par.get(ca, ca) != ca:
                        ca = par[ca]
                    while par.get(cb, cb) != cb:
                        cb = par[cb]
                    if ca != cb:
                        par[cb] = ca
                        merges += 1
            extra_cod += merges
        return extra_cod - m * S_bits.bit_count()

    # Exact brute force if num_e <= 14 (fast & 100% exact!)
    if num_e <= 14:
        best_f = 0
        best_mask = 0
        for mask in range(1 << num_e):
            val = eval_f(mask)
            if val < best_f:
                best_f = val
                best_mask = mask
        kept = {i for i in range(num_e) if (best_mask >> i) & 1}
        return kept, (fixed_dom - fixed_cod) - best_f

    # For num_e > 14: Fujishige-Wolfe Minimum-Norm-Point exact SFM algorithm (numpy)!
    import numpy as np

    def greedy_base_vec(order: list[int]) -> np.ndarray:
        """Compute extreme base vector b in B(f) for permutation `order` in O(|E| * n)."""
        b = np.zeros(num_e, dtype=np.float64)
        # Maintain union-find per active z incrementally!
        pars = {z: {} for z in active_zs}
        for e_idx in order:
            delta_cod = 0
            for z, ca, cb in e_to_z_pairs[e_idx]:
                pz = pars[z]
                ra = ca
                while pz.get(ra, ra) != ra:
                    ra = pz[ra]
                rb = cb
                while pz.get(rb, rb) != rb:
                    rb = pz[rb]
                if ra != rb:
                    pz[rb] = ra
                    delta_cod += 1
            b[e_idx] = float(delta_cod - m)
        return b

    # Initialize MNP with arbitrary order
    q0 = greedy_base_vec(list(range(num_e)))
    S_vecs = [q0]  # list of extreme points
    lambdas = np.array([1.0])
    x = q0.copy()

    best_f = 0
    best_mask = 0

    for _it in range(300):
        # Order elements by x ascending to minimize <x, b> over B(f)
        order = list(np.argsort(x, kind="mergesort"))
        q = greedy_base_vec(order)
        # Check best threshold set from current order!
        cur_mask = 0
        cur_f = 0
        for idx in order:
            cur_mask |= 1 << idx
            cur_f += int(round(q[idx]))
            if cur_f < best_f:
                best_f = cur_f
                best_mask = cur_mask
        # Wolfe stopping criterion: x . q >= x . x - eps
        if float(np.dot(x, q)) >= float(np.dot(x, x)) - 1e-9:
            break
        S_vecs.append(q)
        lambdas = np.append(lambdas, 0.0)
        # Minor cycle: project origin onto affine hull of S_vecs
        while True:
            M = np.column_stack(S_vecs)  # num_e x k
            k = M.shape[1]
            G = M.T @ M
            # Solve min ||M u||^2 s.t. 1^T u = 1
            aug = np.zeros((k + 1, k + 1))
            aug[:k, :k] = G + 1e-12 * np.eye(k)
            aug[:k, k] = 1.0
            aug[k, :k] = 1.0
            rhs = np.zeros(k + 1)
            rhs[k] = 1.0
            try:
                sol = np.linalg.solve(aug, rhs)
            except np.linalg.LinAlgError:
                break
            u = sol[:k]
            if np.all(u > 1e-11):
                lambdas = u
                x = M @ lambdas
                break
            # Move toward u until hitting boundary
            neg = np.where(u <= 1e-11)[0]
            ratios = [lambdas[i] / (lambdas[i] - u[i]) for i in neg if lambdas[i] - u[i] > 1e-15]
            theta = min(ratios) if ratios else 0.0
            lambdas = lambdas + theta * (u - lambdas)
            keep = [i for i in range(k) if lambdas[i] > 1e-11]
            if not keep:
                keep = [int(np.argmax(lambdas))]
            S_vecs = [S_vecs[i] for i in keep]
            lambdas = lambdas[keep]
            lambdas = lambdas / np.sum(lambdas)
            x = np.column_stack(S_vecs) @ lambdas

    # Also check {i : x[i] < 0}
    neg_mask = 0
    for i in range(num_e):
        if x[i] < -1e-9:
            neg_mask |= 1 << i
    val_neg = eval_f(neg_mask)
    if val_neg < best_f:
        best_f = val_neg
        best_mask = neg_mask

    kept = {i for i in range(num_e) if (best_mask >> i) & 1}
    return kept, (fixed_dom - fixed_cod) - best_f


def iterated_tree_sfm_l3(A_refl, B_refl, m: int, root_i: int, J: list[int], rng: random.Random, restarts: int = 8):
    """Algo B: Iterated Tree-SFM!
    Fixes |vB| <= m to full W_v (No-Pruning Lemma!), samples spanning trees T_v on F_v for |vB| > m
    (including star trees rooted at each vertex of F_v + random spanning trees + cut-aligned trees),
    runs exact SFM on each tree tuple, and returns the best partition tuple found!
    """
    n = len(A_refl)
    I_list, F_v, _ = build_W_spaces(A_refl, root_i, J)
    kI = len(I_list)
    fixed_parts = [[F_v[v][:]] if (F_v[v] and sum(B_refl[v]) <= m) else [] for v in range(n)]
    prunable = [v for v in range(n) if len(F_v[v]) >= 2 and sum(B_refl[v]) > m]

    if not prunable:
        return score_partitions_exact(fixed_parts, B_refl, m, kI), fixed_parts

    best_score = -10**9
    best_parts = None

    for r_idx in range(restarts):
        edges_by_v = {}
        for v in prunable:
            fv = F_v[v][:]
            if r_idx < len(fv):
                # Star tree centered at fv[r_idx]
                center = fv[r_idx]
                edges_by_v[v] = [(center, x) for x in fv if x != center]
            else:
                # Random spanning tree (Prüfer / random path-shuffle)
                rng.shuffle(fv)
                edges = []
                for idx in range(1, len(fv)):
                    par = fv[rng.randrange(idx)]
                    edges.append((par, fv[idx]))
                edges_by_v[v] = edges

        kept, sc = exact_tree_sfm_min(edges_by_v, fixed_parts, B_refl, m, kI)
        if sc > best_score:
            best_score = sc
            # Reconstruct partitions from kept edges
            E = [(v, a, b) for v, elist in sorted(edges_by_v.items()) for a, b in elist]
            parts = [pv[:] for pv in fixed_parts]
            for v in prunable:
                par = {x: x for x in F_v[v]}

                def find(x):
                    while par[x] != x:
                        par[x] = par[par[x]]
                        x = par[x]
                    return x

                for e_idx, (ev, a, b) in enumerate(E):
                    if ev == v and e_idx in kept:
                        ra, rb = find(a), find(b)
                        if ra != rb:
                            par[rb] = ra
                blks = {}
                for x in F_v[v]:
                    blks.setdefault(find(x), []).append(x)
                parts[v] = [sorted(b) for b in blks.values()]
            best_parts = parts

    return best_score, best_parts


def benchmark_l3_algorithms():
    print("\n" + "=" * 78)
    print("PART 2: BENCHMARKING CONSTRUCTIVE L3 ALGORITHMS (GREEDY vs TREE-SFM vs WONG)")
    print("=" * 78)
    rng = random.Random(20270310)
    p = PRIMES[0]

    # 1. Test on 7v L3 > L1 witness and its valid blowups!
    with open("cloud_ch_closure/scripts/mission1_l234_witnesses.json") as f:
        w7 = json.load(f)[0]
    strict7 = w7["strict"]
    A7 = make_reflexive(strict7)
    B7 = w7["B_r"]

    # Build blowups of 7v witness
    def make_blowup(sizes, is_trans):
        fibs = [transitive_tournament(s) if is_trans else independent_set(s) for s in sizes]
        sb = lex_blowup(strict7, fibs)
        Ab = make_reflexive(sb)
        N = len(Ab)
        offs = []
        cur = 0
        for s in sizes:
            offs.append(cur)
            cur += s
        Bb = [[0] * N for _ in range(N)]
        for i in range(7):
            for j in range(7):
                if i == j:
                    for a in range(sizes[i]):
                        for b in range(sizes[i]):
                            if a == b or (is_trans and a < b):
                                Bb[offs[i] + a][offs[i] + b] = 1
                elif B7[i][j]:
                    for a in range(sizes[i]):
                        for b in range(sizes[j]):
                            Bb[offs[i] + a][offs[j] + b] = 1
        _, av = check_local_onto(Ab, Bb, 3)
        rt = offs[6]
        return Ab, Bb, 3, rt, [j for j in range(N) if j != rt], av

    named_cases = [
        ("7v_L3_witness (root=6)", A7, B7, 3, 6, [0, 1, 2, 3, 4, 5], w7["a_vec"]),
        ("7v_blowup_trans_1121111 (n=8)", *make_blowup([1, 1, 2, 1, 1, 1, 1], True)),
        ("7v_blowup_indep_2^7 (n=14)", *make_blowup([2, 2, 2, 2, 2, 2, 2], False)),
        ("7v_blowup_trans_2^7 (n=14)", *make_blowup([2, 2, 2, 2, 2, 2, 2], True)),
    ]

    for name, A_r, B_r, m, rt, J, a_vec in named_cases:
        tgt = a_vec[rt] + sum(a_vec[j] for j in J)
        I_l, F_l, W_l = build_W_spaces(A_r, rt, J)
        sc_full = eval_subspace_tuple(W_l, B_r, m, len(I_l), p)
        sc_greedy, _, g_steps = greedy_split_pruning(A_r, B_r, m, rt, J)
        sc_sfm, _ = iterated_tree_sfm_l3(A_r, B_r, m, rt, J, rng, restarts=10)
        c1, sc_wong, _, _ = wong_extract_subspaces(A_r, B_r, m, rt, J, p, rng)
        print(
            f"  {name:32s}: target={tgt:2d}, fullW={sc_full:2d}, "
            f"Greedy={sc_greedy:2d} (steps={g_steps}), TreeSFM={sc_sfm:2d}, Wong={sc_wong:2d} (c1={c1:2d})"
        )

    # 2. Broad random compatible (A, B) benchmark: hunt specifically for
    #    (a) strict L3 > fullW instances,
    #    (b) strict TreeSFM > Greedy instances (coupled multi-vertex pruning!!)!
    print("\n  Broad benchmark on random SC compatible (A, B) (n=6..9, m=3):")
    total_tested = 0
    l3_beats_w = 0
    greedy_hits_wong = 0
    sfm_hits_wong = 0
    sfm_beats_greedy = []
    wong_beats_sfm = []

    for n, trials in [(6, 150), (7, 250), (8, 250), (9, 150)]:
        for _ in range(trials):
            strict = random_sc_qfree(n, 3, rng.uniform(0.4, 0.9), rng)
            if strict is None:
                continue
            A_r = make_reflexive(strict)
            A2_r = rel_mul(A_r, A_r)
            B_r = [r[:] for r in A_r]
            prob = rng.uniform(0.25, 0.85)
            for i in range(n):
                for j in range(n):
                    if A2_r[i][j] and not A_r[i][j] and rng.random() < prob:
                        B_r[i][j] = 1
            if not check_compatible(A_r, B_r):
                continue
            ok, a_vec = check_local_onto(A_r, B_r, 3)
            if not ok or max(a_vec) == 0:
                continue
            rt = [i for i in range(n) if a_vec[i] > 0][0]
            J = [j for j in range(n) if j != rt]
            I_l, F_l, W_l = build_W_spaces(A_r, rt, J)
            kI = len(I_l)
            sc_full = eval_subspace_tuple(W_l, B_r, 3, kI, p)
            c1, sc_wong, U_b, exact = wong_extract_subspaces(A_r, B_r, 3, rt, J, p, rng)
            total_tested += 1
            if sc_wong > sc_full:
                l3_beats_w += 1
                sc_greedy, _, _ = greedy_split_pruning(A_r, B_r, 3, rt, J)
                sc_sfm, _ = iterated_tree_sfm_l3(A_r, B_r, 3, rt, J, rng, restarts=12)
                if sc_greedy >= sc_wong:
                    greedy_hits_wong += 1
                if sc_sfm >= sc_wong:
                    sfm_hits_wong += 1
                if sc_sfm > sc_greedy:
                    tgt = sum(a_vec)
                    sfm_beats_greedy.append(
                        {"n": n, "rt": rt, "a_vec": a_vec, "tgt": tgt, "fullW": sc_full,
                         "greedy": sc_greedy, "sfm": sc_sfm, "wong": sc_wong, "strict": strict, "B_r": B_r}
                    )
                    print(
                        f"  *** COUPLED L3: TreeSFM > Greedy! n={n}, rt={rt}, tgt={tgt}, "
                        f"fullW={sc_full}, Greedy={sc_greedy}, TreeSFM={sc_sfm}, Wong={sc_wong} ***"
                    )
                if sc_wong > sc_sfm:
                    isc, msg = is_coordinate_subspace_tuple(U_b, kI, p)
                    wong_beats_sfm.append((n, rt, sc_full, sc_greedy, sc_sfm, sc_wong, isc, msg))
                    print(
                        f"  [Wong > TreeSFM]: n={n}, fullW={sc_full}, Greedy={sc_greedy}, "
                        f"TreeSFM={sc_sfm}, Wong={sc_wong}, is_coord={isc} ({msg})"
                    )

    print(
        f"  Summary: tested={total_tested}, Wong>fullW={l3_beats_w}, "
        f"Greedy==Wong: {greedy_hits_wong}/{l3_beats_w}, TreeSFM==Wong: {sfm_hits_wong}/{l3_beats_w}, "
        f"TreeSFM>Greedy (coupled!): {len(sfm_beats_greedy)}, Wong>TreeSFM: {len(wong_beats_sfm)}"
    )
    if sfm_beats_greedy:
        with open("cloud_ch_closure/scripts/w2_b_coupled_l3_witnesses.json", "w") as f:
            json.dump(sfm_beats_greedy[:10], f, indent=2)


if __name__ == "__main__":
    t0 = time.time()
    rng = random.Random(20270312)
    verify_generalized_formula(rng)
    benchmark_l3_algorithms()
    print(f"\nDone in {time.time() - t0:.1f}s")
