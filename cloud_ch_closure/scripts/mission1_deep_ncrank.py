#!/usr/bin/env python3
"""Mission 1 Round 2: Hunting Strongly Connected 3slot-ONTO & 4slot-ONTO Digraphs,
No-Tight-Rooted-Set Roots, Non-Coordinate Subspace Witnesses, and Integer-Weight Blowups!

Key findings from Round 1:
- All 3 C_4 calibrations passed to the exact digit!
- In 1,639 random (mostly non-SC) 3slot-ONTO graphs, EVERY root had a tight rooted set.
Now we push MUCH harder:
1. Generate ONLY STRONGLY CONNECTED (and 2-connected / high-min-deg) 3slot-ONTO C_3-free graphs
   (n = 6..16), plus non-standard compatible B (A <= B <= A^2) and weighted 3slot-ONTO blowups!
2. Also test m = 4, B = A^3 on strongly connected C_4-free 4slot-ONTO digraphs!
3. Whenever a root has a_i > 0 and NO tight rooted set, run FULL exact Theorem C analysis
   (all J or deep search, r = 1, 2, 3 blowups, Wong extraction, and coordinate-vs-non-coordinate test)
   AND inspect the exact structure of the extracted shrunk subspaces (U_v <= W_v)!
"""

from __future__ import annotations

import json
import random
import time

from mission1_ncrank import (
    PRIMES,
    analyze_root,
    build_Dr_matrix,
    check_compatible,
    check_local_onto,
    check_tight_rooted_set,
    circulant,
    compute_slot_H1,
    is_coordinate_subspace_tuple,
    lex_blowup,
    make_reflexive,
    mod_rref,
    rel_mul,
    wong_extract_subspaces,
)


def is_sc(strict: list[list[int]]) -> bool:
    n = len(strict)
    for s in range(n):
        seen = {s}
        q = [s]
        while q:
            u = q.pop()
            for v in range(n):
                if strict[u][v] and v not in seen:
                    seen.add(v)
                    q.append(v)
        if len(seen) < n:
            return False
    return True


def is_girth_gt_q(strict: list[list[int]], q: int) -> bool:
    """Check no directed cycle of length <= q."""
    n = len(strict)
    # Check reachable in 1..q-1 steps from v does not contain u when u->v
    # Compute boolean powers of strict adjacency
    reach = [row[:] for row in strict]
    for step in range(1, q + 1):
        for i in range(n):
            if reach[i][i]:
                return False
        if step < q:
            nxt = [[0] * n for _ in range(n)]
            for i in range(n):
                for k in range(n):
                    if reach[i][k]:
                        rk = strict[k]
                        ni = nxt[i]
                        for j in range(n):
                            if rk[j]:
                                ni[j] = 1
            reach = nxt
    return True


def random_sc_qfree(n: int, q: int, p_keep: float, rng: random.Random) -> list[list[int]] | None:
    """Build a strongly connected girth > q digraph starting from a Hamiltonian cycle C_n!"""
    if n <= q:
        return None
    adj = [[0] * n for _ in range(n)]
    # Start with directed Hamiltonian cycle 0 -> 1 -> ... -> n-1 -> 0 (guarantees SC!)
    for i in range(n):
        adj[i][(i + 1) % n] = 1
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j and not adj[i][j]]
    rng.shuffle(pairs)
    for u, v in pairs:
        if rng.random() > p_keep:
            continue
        adj[u][v] = 1
        if not is_girth_gt_q(adj, q):
            adj[u][v] = 0
    return adj


def random_sc_3slot_onto_by_blowup(rng: random.Random):
    """Build strongly connected non-uniform blowups and arc-edited blowups that are 3slot-ONTO!"""
    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    c6 = circulant(6, [1])
    c7 = circulant(7, [1, 2])
    t2 = [[0, 1], [0, 0]]
    t3 = [[0, 1, 1], [0, 0, 1], [0, 0, 0]]
    i2 = [[0, 0], [0, 0]]
    i3 = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
    pt = [[0]]

    pool = []
    # Blowups of C_4 with unequal transitive/independent fibers
    for fibers in [
        [t2, pt, pt, pt],
        [t2, t2, pt, pt],
        [t2, pt, t2, pt],
        [t3, t2, pt, pt],
        [t3, t2, t2, pt],
        [i2, t2, pt, pt],
        [t2, i2, t2, pt],
        [t3, i2, t2, pt],
    ]:
        g = lex_blowup(c4, fibers)
        pool.append((f"C4_bl_{len(g)}", g))
    # Blowups of C_5
    for fibers in [
        [t2, pt, pt, pt, pt],
        [t2, t2, pt, pt, pt],
        [t2, pt, t2, pt, pt],
        [t3, t2, pt, pt, pt],
        [t2, t2, t2, pt, pt],
        [t2, i2, t2, pt, pt],
    ]:
        g = lex_blowup(c5, fibers)
        pool.append((f"C5_bl_{len(g)}", g))
    # Random arc deletions from C4[T2], C4[T3], C5[T2], Circ7[T2] keeping SC and C3-free!
    for base_name, base in [("C4[T2]", lex_blowup(c4, [t2, t2, t2, t2])), ("C5[T2]", lex_blowup(c5, [t2, t2, t2, t2, t2])), ("C4[T3,T2,T2,1]", lex_blowup(c4, [t3, t2, t2, pt]))]:
        n = len(base)
        edges = [(i, j) for i in range(n) for j in range(n) if base[i][j]]
        for trial in range(40):
            g = [row[:] for row in base]
            for u, v in rng.sample(edges, rng.randint(1, min(8, len(edges) // 3))):
                g[u][v] = 0
                if not is_sc(g):
                    g[u][v] = 1
            pool.append((f"{base_name}_del{trial}", g))
    return pool


def main():
    t0 = time.time()
    rng = random.Random(20270103)

    print("=" * 78)
    print("MISSION 1 ROUND 2: SC 3SLOT-ONTO, 4SLOT-ONTO, CUSTOM-B & NON-COORDINATE HUNT")
    print("=" * 78)

    # 1. Strongly connected random C_3-free 3slot-ONTO sweep (n = 5..12)
    print("\n--- PHASE 1: Strongly Connected C_3-Free 3slot-ONTO Graphs (n=5..12) ---")
    sc_onto_graphs = []
    no_tight_cases = []
    non_coord_cases = []
    fail_cases = []

    for n, trials in [(5, 500), (6, 1500), (7, 2500), (8, 3000), (9, 2500), (10, 1500), (11, 800), (12, 500)]:
        n_onto = 0
        n_a_pos = 0
        n_h1_0 = 0
        n_notight = 0
        n_notight_pass = 0
        n_notight_fail = 0
        n_noncoord = 0
        for t in range(trials):
            p_keep = 1.0 if (t % 3 == 0) else rng.uniform(0.3, 0.95)
            strict = random_sc_qfree(n, 3, p_keep, rng)
            if strict is None:
                continue
            A_r = make_reflexive(strict)
            B_r = rel_mul(A_r, A_r)
            ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
            if not ok_onto:
                continue
            n_onto += 1
            if max(a_vec) == 0:
                continue
            n_a_pos += 1
            h1 = compute_slot_H1(strict)
            if h1 == 0:
                n_h1_0 += 1

            for rt in range(n):
                if a_vec[rt] == 0:
                    continue
                has_tight, _ = check_tight_rooted_set(A_r, B_r, 3, rt)
                if has_tight:
                    continue
                n_notight += 1
                info = analyze_root(A_r, B_r, 3, rt, a_vec, rng, full_subset_limit=10)
                if info["passed"]:
                    n_notight_pass += 1
                    if not info.get("is_coord", True):
                        n_noncoord += 1
                        non_coord_cases.append((n, h1, strict, rt, a_vec, info))
                        print(f"    *** NON-COORD SUBSPACE WITNESS! n={n}, H1={h1}, root={rt}, a={a_vec}, {info['coord_status']} ***")
                    if len(no_tight_cases) < 25:
                        no_tight_cases.append(("PASS", n, h1, strict, rt, a_vec, info))
                else:
                    n_notight_fail += 1
                    fail_cases.append((n, h1, strict, rt, a_vec, info))
                    print(f"    *** ROOT FAIL (SC 3slot-ONTO)! n={n}, H1={h1}, root={rt}, a={a_vec}, sig={info['sigma_lower']}/{info['target']}, r1={info['corank_r1']}, r2={info['corank_r2_avg']} ***")
        print(f"  n={n:2d}: SC_ONTO={n_onto:4d}, a>0={n_a_pos:4d}, H1=0={n_h1_0:3d}, no_tight={n_notight:3d} (pass={n_notight_pass}, fail={n_notight_fail}, non_coord={n_noncoord})")

    # 2. Blowup & arc-edited SC 3slot-ONTO pool
    print("\n--- PHASE 2: Blowup & Arc-Edited SC 3slot-ONTO Pool ---")
    pool = random_sc_3slot_onto_by_blowup(rng)
    p_onto = 0
    p_notight = 0
    for name, strict in pool:
        n = len(strict)
        A_r = make_reflexive(strict)
        B_r = rel_mul(A_r, A_r)
        ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
        if not ok_onto or max(a_vec) == 0:
            continue
        p_onto += 1
        h1 = compute_slot_H1(strict)
        for rt in range(n):
            if a_vec[rt] == 0:
                continue
            has_tight, _ = check_tight_rooted_set(A_r, B_r, 3, rt)
            if not has_tight:
                p_notight += 1
                info = analyze_root(A_r, B_r, 3, rt, a_vec, rng, full_subset_limit=10)
                print(f"  {name} (n={n}, H1={h1}, rt={rt}, a={a_vec}): NO-TIGHT-SET! pass={info['passed']}, sig={info['sigma_lower']}/{info['target']}, coord={info['coord_status']}")
                no_tight_cases.append(("BLOWUP_" + ("PASS" if info["passed"] else "FAIL"), n, h1, strict, rt, a_vec, info))
                if not info.get("is_coord", True):
                    non_coord_cases.append((n, h1, strict, rt, a_vec, info))
    print(f"  Blowup pool: {p_onto}/{len(pool)} ONTO(a>0), no_tight_roots={p_notight}")

    # 3. General Compatible Pairs (A, B) with A <= B <= A^2 (m = 3) — crucial test of Theorem C!
    print("\n--- PHASE 3: General Compatible Pairs (A, B) with A <= B <= A^2 (m=3, SC) ---")
    gen_onto = 0
    gen_notight = 0
    gen_pass = 0
    gen_fail = 0
    gen_noncoord = 0
    for n in [5, 6, 7, 8]:
        for t in range(400):
            strict = random_sc_qfree(n, 3, rng.uniform(0.35, 0.9), rng)
            if strict is None:
                continue
            A_r = make_reflexive(strict)
            A2_r = rel_mul(A_r, A_r)
            # Pick random B between A and A^2
            B_r = [row[:] for row in A_r]
            for i in range(n):
                for j in range(n):
                    if A2_r[i][j] and not A_r[i][j] and rng.random() < 0.65:
                        B_r[i][j] = 1
            if not check_compatible(A_r, B_r):
                continue
            ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
            if not ok_onto or max(a_vec) == 0:
                continue
            gen_onto += 1
            for rt in range(n):
                if a_vec[rt] == 0:
                    continue
                has_tight, _ = check_tight_rooted_set(A_r, B_r, 3, rt)
                if has_tight:
                    continue
                gen_notight += 1
                info = analyze_root(A_r, B_r, 3, rt, a_vec, rng, full_subset_limit=10)
                if info["passed"]:
                    gen_pass += 1
                    if not info.get("is_coord", True):
                        gen_noncoord += 1
                        print(f"    *** GENERAL (A,B) NON-COORD WITNESS! n={n}, rt={rt}, a={a_vec}, {info['coord_status']} ***")
                else:
                    gen_fail += 1
                    if gen_fail <= 5:
                        print(f"    [General (A,B) root fail] n={n}, rt={rt}, a={a_vec}, sig={info['sigma_lower']}/{info['target']}, r1={info['corank_r1']}")
    print(f"  General (A,B) m=3: ONTO(a>0)={gen_onto}, no_tight={gen_notight} (pass={gen_pass}, fail={gen_fail}, non_coord={gen_noncoord})")

    # 4. m = 4, B = A^3 on strongly connected C_4-free 4slot-ONTO digraphs!
    print("\n--- PHASE 4: Strongly Connected C_4-Free 4slot-ONTO (m=4, B=A^3, n=6..11) ---")
    for n, trials in [(6, 500), (7, 800), (8, 800), (9, 600), (10, 400)]:
        n_onto4 = 0
        n_apos4 = 0
        n_nt4 = 0
        n_p4 = 0
        n_f4 = 0
        for t in range(trials):
            strict = random_sc_qfree(n, 4, rng.uniform(0.35, 0.9), rng)
            if strict is None:
                continue
            A_r = make_reflexive(strict)
            A2_r = rel_mul(A_r, A_r)
            B_r = rel_mul(A2_r, A_r)
            ok_onto, a_vec = check_local_onto(A_r, B_r, 4)
            if not ok_onto:
                continue
            n_onto4 += 1
            if max(a_vec) == 0:
                continue
            n_apos4 += 1
            for rt in range(n):
                if a_vec[rt] == 0:
                    continue
                has_tight, _ = check_tight_rooted_set(A_r, B_r, 4, rt)
                if has_tight:
                    continue
                n_nt4 += 1
                info = analyze_root(A_r, B_r, 4, rt, a_vec, rng, full_subset_limit=9)
                if info["passed"]:
                    n_p4 += 1
                else:
                    n_f4 += 1
                    if n_f4 <= 3:
                        print(f"    *** 4slot-ONTO ROOT FAIL! n={n}, rt={rt}, a={a_vec}, sig={info['sigma_lower']}/{info['target']}, r1={info['corank_r1']} ***")
        print(f"  q=4, n={n:2d}: SC_ONTO={n_onto4:4d}, a>0={n_apos4:3d}, no_tight={n_nt4:3d} (pass={n_p4}, fail={n_f4})")

    print(f"\nMission 1 Round 2 complete in {time.time() - t0:.1f}s")
    print(f"  Total SC 3slot no-tight cases: {len(no_tight_cases)}, fails: {len(fail_cases)}, non_coord: {len(non_coord_cases)}")
    with open("cloud_ch_closure/scripts/mission1_round2.json", "w") as f:
        json.dump(
            {
                "no_tight_cases": [
                    {"tag": x[0], "n": x[1], "h1": x[2], "strict": x[3], "root": x[4], "a_vec": x[5], "info": x[6]}
                    for x in no_tight_cases[:20]
                ],
                "fail_cases": [
                    {"n": x[0], "h1": x[1], "strict": x[2], "root": x[3], "a_vec": x[4], "info": x[5]}
                    for x in fail_cases[:20]
                ],
                "non_coord_cases": [
                    {"n": x[0], "h1": x[1], "strict": x[2], "root": x[3], "a_vec": x[4], "info": x[5]}
                    for x in non_coord_cases[:20]
                ],
            },
            f,
            indent=2,
        )


if __name__ == "__main__":
    main()
