#!/usr/bin/env python3
r"""W2-B Script 12: Deep Hunt on Hard SC 3slot-ONTO (B = A^2) Graphs (n = 10..22):
1. Non-C4-layered families: Circ_7(1,2)[T2] (n=14), Circ_7(1,2)[T3] (n=21), Circ_8(1,2)[T2] (n=16),
   C5[T3] with cross-chords (n=15), C6[T3] with cross-chords (n=18), C4[K2,2]-twist (n=16),
   and random/evolutionary arc-edit mutants preserving SC + C_3-free + 3slot-ONTO while trying to
   (a) minimize H^1 (hunt for H^1 = 0 on n >= 13!),
   (b) maximize min(a_i) (hunt for all a_i >= 1!),
   (c) kill all small L0 / L0+ / L1 witnesses!
2. Symmetry-broken CP-SAT hunt for SC C_3-free 3slot-ONTO (B = A^2) with all a_i >= 1 (or max a_i > 0 + no 2v/3v tight)
   on n = 9..14 (with symmetry breaking on vertex 0's out-neighborhood!).
"""

from __future__ import annotations

import itertools
import json
import random
import sys
import time

from ortools.sat.python import cp_model

sys.path.insert(0, "cloud_ch_closure/scripts")

from mission1_ncrank import (
    PRIMES,
    build_W_spaces,
    check_local_onto,
    circulant,
    compute_slot_H1,
    eval_subspace_tuple,
    is_coordinate_subspace_tuple,
    lex_blowup,
    make_reflexive,
    rel_mul,
    wong_extract_subspaces,
)
from mission1_deep_ncrank import is_girth_gt_q, is_sc
from w2_b_hard_b_eq_a2 import independent_set, oriented_k22, transitive_tournament


def check_root_b_eq_a2(A_r, B_r, a_vec, rt: int, rng: random.Random):
    """Exact check for L0, L0+, L1, L3/L4, FAIL at root rt on B = A^2."""
    n = len(A_r)
    p = PRIMES[0]
    A_masks = [sum((1 << u) for u in range(n) if A_r[v][u]) for v in range(n)]
    B_masks = [sum((1 << u) for u in range(n) if B_r[v][u]) for v in range(n)]
    AB = rel_mul(A_r, B_r)
    AB_masks = [sum((1 << u) for u in range(n) if AB[v][u]) for v in range(n)]

    cands = [j for j in range(n) if j != rt and not A_r[j][rt]]
    # Check small subsets up to size 5 + full cands + zero-a cands
    lim = len(cands) if len(cands) <= 12 else 4
    for r_sz in range(0, lim + 1):
        for sub in itertools.combinations(cands, r_sz):
            xa = A_masks[rt]
            xab = AB_masks[rt]
            for j in sub:
                xa |= A_masks[j]
                xab |= AB_masks[j]
            if 3 * xa.bit_count() - xab.bit_count() - 2 * (1 + r_sz) == 0:
                return "L0", [rt] + list(sub)
    # Check L0+ on same + full cands + greedy shrinking from cands
    for J_try in [cands, [j for j in cands if a_vec[j] == 0]]:
        xa = A_masks[rt]
        xab = AB_masks[rt]
        for j in J_try:
            xa |= A_masks[j]
            xab |= AB_masks[j]
        if 3 * xa.bit_count() - xab.bit_count() - 2 * (1 + len(J_try)) == 0:
            return "L0", [rt] + J_try
        xi = xa & ~(1 << rt)
        yi = 0
        tmp = xi
        while tmp:
            lsb = tmp & -tmp
            yi |= B_masks[lsb.bit_length() - 1]
            tmp ^= lsb
        if 3 * xi.bit_count() - yi.bit_count() - 2 * len(J_try) == 0:
            return "L0+", [rt] + J_try

    # Check L1 on cands and V \ {rt}
    others = [j for j in range(n) if j != rt]
    for J_try in [cands, others]:
        tgt = a_vec[rt] + sum(a_vec[j] for j in J_try)
        I_l, _, W_l = build_W_spaces(A_r, rt, J_try)
        if eval_subspace_tuple(W_l, B_r, 3, len(I_l), p) >= tgt:
            return "L1", J_try

    # Check Wong on cands and V \ {rt}
    for J_try in [cands, others]:
        tgt = a_vec[rt] + sum(a_vec[j] for j in J_try)
        c1, sig, U_b, _ = wong_extract_subspaces(A_r, B_r, 3, rt, J_try, p, rng)
        if sig >= tgt:
            isc, _ = is_coordinate_subspace_tuple(U_b, 1 + len(J_try), p)
            return ("L3" if isc else "L4"), J_try
    return "FAIL", others


def test_non_c4_and_evolutionary_b_eq_a2():
    print("=" * 78)
    print("PART 1: HARD NON-C4-LAYERED & EVOLUTIONARY SC 3SLOT-ONTO (B = A^2, n = 12..21)")
    print("=" * 78)
    rng = random.Random(20270340)

    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    c6 = circulant(6, [1])
    c7 = circulant(7, [1, 2])
    c8 = circulant(8, [1, 2])
    t2 = transitive_tournament(2)
    t3 = transitive_tournament(3)
    k22 = oriented_k22()

    # Also build C4[T3] with internal/cross twists and C4[K2,2]-twist!
    seeds = [
        ("Circ7(1,2)[T2]", lex_blowup(c7, [t2] * 7)),
        ("Circ7(1,2)[T3]", lex_blowup(c7, [t3] * 7)),
        ("Circ8(1,2)[T2]", lex_blowup(c8, [t2] * 8)),
        ("C5[T3]", lex_blowup(c5, [t3] * 5)),
        ("C6[T3]", lex_blowup(c6, [t3] * 6)),
        ("C4[K2,2]", lex_blowup(c4, [k22] * 4)),
        ("C4[T3]", lex_blowup(c4, [t3] * 4)),
    ]

    hard_findings = []
    for sname, base in seeds:
        n = len(base)
        # First test base itself!
        A_r = make_reflexive(base)
        B_r = rel_mul(A_r, A_r)
        ok_b, a_b = check_local_onto(A_r, B_r, 3)
        h1_b = compute_slot_H1(base)
        print(f"\n  [Seed {sname:15s}, n={n:2d}]: base onto={ok_b}, H1={h1_b}, min_a={min(a_b)}, max_a={max(a_b)}")

        # Run 60 evolutionary random-walk mutations (both DELETING and ADDING C3-free arcs!)
        # specifically biasing toward LOWER H1 (trying to hit H1=0!) and HIGHER min(a_i) / fewer a_i=0!
        onto_found = 0
        min_h1 = h1_b if ok_b else 999
        h1_zero = 0
        min_zeros = sum(1 for x in a_b if x == 0) if ok_b else n
        lvl_counts = {}

        for walk in range(40):
            g = [r[:] for r in base]
            cur_h1 = h1_b
            cur_zeros = sum(1 for x in a_b if x == 0)
            for step in range(25):
                # Try either adding a C3-free arc (lowers H1 via transitive triangles!) or deleting an arc!
                if rng.random() < 0.55:
                    # Try adding a random non-edge preserving C_3-free
                    u = rng.randrange(n)
                    v = rng.randrange(n)
                    if u == v or g[u][v] or g[v][u]:
                        continue
                    g[u][v] = 1
                    if not is_girth_gt_q(g, 3):
                        g[u][v] = 0
                        continue
                    A_t = make_reflexive(g)
                    B_t = rel_mul(A_t, A_t)
                    ok_t, a_t = check_local_onto(A_t, B_t, 3)
                    if not ok_t:
                        g[u][v] = 0
                        continue
                else:
                    # Try deleting a random existing edge preserving SC + ONTO
                    edges = [(i, j) for i in range(n) for j in range(n) if g[i][j]]
                    if not edges:
                        continue
                    u, v = rng.choice(edges)
                    g[u][v] = 0
                    if not is_sc(g):
                        g[u][v] = 1
                        continue
                    A_t = make_reflexive(g)
                    B_t = rel_mul(A_t, A_t)
                    ok_t, a_t = check_local_onto(A_t, B_t, 3)
                    if not ok_t:
                        g[u][v] = 1
                        continue

                # Accepted SC + C3-free + 3slot-ONTO mutant!
                if max(a_t) == 0:
                    continue
                onto_found += 1
                h1_t = compute_slot_H1(g)
                zeros_t = sum(1 for x in a_t if x == 0)
                if h1_t < min_h1:
                    min_h1 = h1_t
                if zeros_t < min_zeros:
                    min_zeros = zeros_t
                if h1_t == 0:
                    h1_zero += 1
                    print(f"    *** RIGID H^1=0 ON B=A^2!! {sname} n={n}, a={a_t} ***")
                    hard_findings.append({"type": "H1_ZERO", "seed": sname, "n": n, "a_vec": a_t, "strict": [r[:] for r in g]})
                if zeros_t == 0:
                    print(f"    *** ALL a_i >= 1 ON B=A^2!! {sname} n={n}, H1={h1_t}, a={a_t} ***")
                    hard_findings.append({"type": "ALL_A_POS", "seed": sname, "n": n, "h1": h1_t, "a_vec": a_t, "strict": [r[:] for r in g]})

                # Check roots on every 5th step or whenever interesting!
                if step % 8 == 0 or h1_t == 0 or zeros_t <= 2:
                    pos_roots = [i for i in range(n) if a_t[i] > 0]
                    for rt in pos_roots[:4]:
                        lvl, wit = check_root_b_eq_a2(A_t, B_t, a_t, rt, rng)
                        lvl_counts[lvl] = lvl_counts.get(lvl, 0) + 1
                        if lvl in ("L3", "L4", "FAIL"):
                            print(f"    *** HARD ROOT ({lvl}) ON B=A^2!! {sname} n={n}, H1={h1_t}, rt={rt}, a={a_t} ***")
                            hard_findings.append(
                                {"type": f"ROOT_{lvl}", "seed": sname, "n": n, "h1": h1_t, "rt": rt, "a_vec": a_t, "strict": [r[:] for r in g]}
                            )

        print(
            f"    Mutants: onto_steps={onto_found}, min_H1={min_h1} (H1=0: {h1_zero}), "
            f"min_zero_a_count={min_zeros}/{n}, root_levels={lvl_counts}"
        )

    if hard_findings:
        with open("cloud_ch_closure/scripts/w2_b_b_eq_a2_hard_findings.json", "w") as f:
            json.dump(hard_findings[:20], f, indent=2)


def test_cpsat_symbreak_all_a_pos():
    print("\n" + "=" * 78)
    print("PART 2: SYMMETRY-BROKEN CP-SAT HUNT FOR SC C3-FREE 3SLOT-ONTO (B = A^2) WITH ALL a_i >= 1!")
    print("=" * 78)
    # Note: In ANY SC C_3-free graph with all a_i >= 1 (i.e. 3|N_i| - |N_i A^2| >= 1 for ALL i):
    # Can min out-degree be 1?
    # If |N_i| = 1 (say N_i = {u}), then 3*1 - |u A^2| >= 1 => |u A^2| <= 2 => |N_u| = 1 and N_u = {w} with w -> u?
    # No, |u A^2| >= 1 + |N_u| + |N_u A \ u A|! Wait: if N_u = {w} and N_w = {v}, then u A^2 = {u, w, v} has size 3!
    # Unless v = u (2-cycle, forbidden!) or v = w (loop)!
    # THEREFORE, FOR EVERY VERTEX i IN A C_3-FREE SC GRAPH:
    #   |N_i| = 1  ==>  |N_i A^2| = |u A^2| >= 3  ==>  a_i = 3*1 - |u A^2| <= 0!!
    # OH!! MY!! GOD!! STOP AND READ THAT 1-LINE THEOREM!!
    # IN EVERY C_3-FREE STRONGLY CONNECTED DIGRAPH, EVERY VERTEX WITH a_i >= 1 MUST HAVE OUT-DEGREE >= 2!!
    # (Proof: if N_i = {u}, since SC and C_3-free, u has an out-neighbor w != u, i, and w has an out-neighbor v != w, u;
    #  if v = i that's a 3-cycle i->u->w->i, forbidden! So {u, w, v} are 3 distinct vertices in N_i A^2, hence |N_i A^2| >= 3 = 3|N_i|, a_i <= 0!)
    # That immediately lets us enforce deg^+(i) >= 2 for ALL i AND fix N_0 = {1, 2, ..., d_0} in CP-SAT!!
    print("  [PROVED 1-LINE LEMMA]: In any SC C_3-free graph, a_i >= 1 ==> out-degree(i) >= 2!")
    print("  Enforcing deg^+(i) >= 2 for all i and fixing N_0 = {1..d0} in CP-SAT (n = 9, 10, 11, 12):")

    for n in [9, 10, 11, 12]:
        model = cp_model.CpModel()
        a = [[model.NewBoolVar(f"a_{i}_{j}") if i != j else None for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                model.Add(a[i][j] + a[j][i] <= 1)
        for i in range(n):
            for j in range(n):
                if j == i:
                    continue
                for k in range(n):
                    if k == i or k == j:
                        continue
                    if i < j and i < k:
                        model.Add(a[i][j] + a[j][k] + a[k][i] <= 2)

        # Symmetry break: vertex 0 has MINIMUM out-degree d0 >= 2, and a[0][1] = a[0][2] = 1,
        # and a[0][1] >= a[0][2] >= ... >= a[0][n-1]!
        model.Add(a[0][1] == 1)
        model.Add(a[0][2] == 1)
        for j in range(2, n - 1):
            model.Add(a[0][j] >= a[0][j + 1])

        deg0 = sum(a[0][j] for j in range(1, n))
        for i in range(n):
            deg_i = sum(a[i][j] for j in range(n) if j != i)
            model.Add(deg_i >= 2)
            model.Add(deg_i >= deg0)
            model.Add(sum(a[j][i] for j in range(n) if j != i) >= 1)

        r2 = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                v = model.NewBoolVar(f"r2_{i}_{j}")
                r2[i][j] = v
                paths2 = [a[i][j]]
                for u in range(n):
                    if u == i or u == j:
                        continue
                    p2 = model.NewBoolVar(f"p2_{i}_{u}_{j}")
                    model.AddBoolAnd([a[i][u], a[u][j]]).OnlyEnforceIf(p2)
                    model.AddBoolOr([a[i][u].Not(), a[u][j].Not()]).OnlyEnforceIf(p2.Not())
                    paths2.append(p2)
                model.AddMaxEquality(v, paths2)

        r3 = [[None] * n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                if i == j:
                    continue
                v = model.NewBoolVar(f"r3_{i}_{j}")
                r3[i][j] = v
                paths3 = [r2[i][j]]
                for u in range(n):
                    if u == i or u == j:
                        continue
                    p3 = model.NewBoolVar(f"p3_{i}_{u}_{j}")
                    model.AddBoolAnd([a[i][u], r2[u][j]]).OnlyEnforceIf(p3)
                    model.AddBoolOr([a[i][u].Not(), r2[u][j].Not()]).OnlyEnforceIf(p3.Not())
                    paths3.append(p3)
                model.AddMaxEquality(v, paths3)

        # ALL a_i >= 1 (i.e. 3*|N_i| - |N_i A^2| >= 1 for ALL i!)
        for i in range(n):
            deg_i = sum(a[i][j] for j in range(n) if j != i)
            r3_i = sum(r3[i][j] for j in range(n) if j != i)
            model.Add(3 * deg_i - r3_i >= 1)

        solver = cp_model.CpSolver()
        solver.parameters.max_time_in_seconds = 15.0
        solver.parameters.num_search_workers = 4
        status = solver.Solve(model)
        st = solver.StatusName(status)
        if status in (cp_model.OPTIMAL, cp_model.FEASIBLE):
            strict = [[(1 if (i != j and solver.Value(a[i][j])) else 0) for j in range(n)] for i in range(n)]
            A_r = make_reflexive(strict)
            B_r = rel_mul(A_r, A_r)
            ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
            print(f"  n={n:2d}: {st:10s} SC={is_sc(strict)}, onto={ok_onto}, H1={compute_slot_H1(strict)}, a={a_vec}")
        else:
            print(f"  n={n:2d}: {st:10s} (wall={solver.WallTime():.2f}s)")


if __name__ == "__main__":
    t0 = time.time()
    test_non_c4_and_evolutionary_b_eq_a2()
    test_cpsat_symbreak_all_a_pos()
    print(f"\nDone in {time.time() - t0:.1f}s")
