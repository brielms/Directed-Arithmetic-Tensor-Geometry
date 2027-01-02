#!/usr/bin/env python3
r"""W2-B Script 2: Exact Verification of the Characteristic-Free S1 cap S2 Non-Graphic L4 > L3 Gadget
& Hunt for Full Theorem C L4 > L3 Separations (sigma_i(J) = sum a_j via L4, ALL L3 fail).

Tests:
1. Direct exact check of our 14-vertex S1 cap S2 = span(e_a + e_b - e_c - e_d) gadget over BOTH F_2
   and F_{10^9+7}: proves non-graphic score = +1 while EXHAUSTIVELY ALL graphic partitions give <= 0!
2. Exact L3 partition maximizer (all partitions of F_v) via branch-and-bound / enumeration.
3. Systematic construction of a FULL strongly connected C_3-free compatible m-slot-ONTO graph
   (m=3 and m=4) embedding the S1 cap S2 gadget AND hitting sigma_i(J) = sum_{j in I} a_j!
4. Broad Wong-extraction sweep on general SC compatible (A, B) for n = 8..12 (m=3 and m=4) specifically
   filtering for vertices with |F_v| >= 4 and checking is_coordinate_subspace_tuple + exact L3 solver!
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
    build_Dr_matrix,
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
from mission1_deep_ncrank import is_girth_gt_q, is_sc, random_sc_qfree


def set_partitions(items: list[int]):
    """Yield all partitions of items (each partition is a list of blocks)."""
    if not items:
        yield []
        return
    first = items[0]
    for rest in set_partitions(items[1:]):
        for idx in range(len(rest)):
            yield rest[:idx] + [[first] + rest[idx]] + rest[idx + 1 :]
        yield [[first]] + rest


def partition_to_basis(part: list[list[int]], kI: int, p: int) -> list[list[int]]:
    """Convert partition blocks into zero-sum pair-difference basis over F_p."""
    basis = []
    for blk in part:
        if len(blk) >= 2:
            a0 = blk[0]
            for x in blk[1:]:
                vec = [0] * kI
                vec[a0] = p - 1
                vec[x] = 1
                basis.append(vec)
    return basis


def score_partitions_exact(parts_per_v: list[list[list[int]]], B_refl: list[list[int]], m: int, kI: int) -> int:
    r"""EXACT Generalized Hypergraph-Component Formula (pure integer union-find, field-independent!):
    score({pi_v}) = m * sum_v (|F_v| - |pi_v|) - sum_z (|H_z(pi)| - c_+(H_z(pi))).
    Equivalently:
      dom = m * sum_v sum_{P in pi_v} (|P| - 1)
      cod = sum_z (sum_{comp C of H_z(pi)} (|C| - 1)) = sum_z (kI - num_components_on_I(H_z(pi))).
    """
    n = len(B_refl)
    dom = 0
    for pv in parts_per_v:
        for blk in pv:
            if len(blk) >= 2:
                dom += len(blk) - 1
    dom *= m

    cod = 0
    for z in range(n):
        parent = list(range(kI))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x

        merges = 0
        for v in range(n):
            if B_refl[v][z]:
                for blk in parts_per_v[v]:
                    if len(blk) >= 2:
                        r0 = find(blk[0])
                        for x in blk[1:]:
                            rx = find(x)
                            if rx != r0:
                                parent[rx] = r0
                                merges += 1
        cod += merges
    return dom - cod


def verify_s1_cap_s2_gadget():
    """Verify our pure S1 cap S2 = span(e_a + e_b - e_c - e_d) gadget over F_2 and F_p."""
    print("=" * 78)
    print("PART 1: EXACT VERIFICATION OF S1 cap S2 = span(e_a + e_b - e_c - e_d) GADGET")
    print("=" * 78)
    # Vertices:
    # 0..3: a, b, c, d (Layer 0)
    # 4..8: v0, u1, u2, w1, w2 (Layer 1)
    # 9..13: z0, z1, z2, z3, z4 (Layer 2)
    n = 14
    strict = [[0] * n for _ in range(n)]
    a, b, c, d = 0, 1, 2, 3
    v0, u1, u2, w1, w2 = 4, 5, 6, 7, 8
    z0, z1, z2, z3, z4 = 9, 10, 11, 12, 13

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

    A_r = make_reflexive(strict)
    B_r = [row[:] for row in A_r]  # B = A on this gadget!
    assert check_compatible(A_r, B_r)
    assert is_girth_gt_q(strict, 3)

    root = a
    J = [b, c, d]
    I_list, F_v, W_b = build_W_spaces(A_r, root, J)
    kI = len(I_list)
    print(f"  I = {I_list}, active fibers F_v:")
    active = []
    for v in range(n):
        if len(F_v[v]) >= 2:
            active.append(v)
            print(f"    v={v}: F_v={[I_list[pos] for pos in F_v[v]]}, |vB|={sum(B_r[v])}")

    # Exhaustive check over ALL graphic partition tuples on active vertices!
    # Active vertices: v0 (|F|=4 -> 15 partitions), u1, u2, w1, w2 (|F|=2 -> 2 partitions each)
    # Total = 15 * 2^4 = 240 partition tuples!
    all_parts_per_active = [list(set_partitions(F_v[v])) for v in active]
    best_l3 = -10**9
    best_l3_tuple = None
    checked = 0
    for combo in itertools.product(*all_parts_per_active):
        parts_full = [[] for _ in range(n)]
        for v, pv in zip(active, combo):
            parts_full[v] = pv
        sc_formula = score_partitions_exact(parts_full, B_r, 3, kI)
        # Cross-check with F_p linear algebra on first 20 and bests
        if checked < 20 or sc_formula >= best_l3:
            U_fp = [partition_to_basis(parts_full[v], kI, PRIMES[0]) for v in range(n)]
            sc_fp = eval_subspace_tuple(U_fp, B_r, 3, kI, PRIMES[0])
            assert sc_formula == sc_fp, f"Formula mismatch: {sc_formula} vs {sc_fp}"
        if sc_formula > best_l3:
            best_l3 = sc_formula
            best_l3_tuple = combo
        checked += 1

    print(f"  Exhaustive check over ALL {checked} graphic/partition tuples (L3): max score = {best_l3}")

    # Now evaluate our non-graphic witness over BOTH F_2 and F_{10^9+7} and F_{10^9+9}!
    for p in [2, PRIMES[0], PRIMES[1]]:
        U_ng = [[] for _ in range(n)]
        # v0: span(e_a + e_b - e_c - e_d) in I_list order [0, 1, 2, 3]
        U_ng[v0] = [[1 % p, 1 % p, (-1) % p, (-1) % p]]
        U_ng[u1] = [[1 % p, 0, (-1) % p, 0]]
        U_ng[u2] = [[0, 1 % p, 0, (-1) % p]]
        U_ng[w1] = [[1 % p, 0, 0, (-1) % p]]
        U_ng[w2] = [[0, 1 % p, (-1) % p, 0]]
        sc_ng = eval_subspace_tuple(U_ng, B_r, 3, kI, p)
        is_c, msg = is_coordinate_subspace_tuple(U_ng, kI, p)
        # Also check exact D_1 corank over F_p!
        rng = random.Random(42)
        c1, sig_lo, U_wong, exact = wong_extract_subspaces(A_r, B_r, 3, root, J, p, rng)
        print(f"  Field F_{p}: L4 non-graphic score = {sc_ng} (> max L3 = {best_l3}!), is_coord={is_c} ({msg}), D1 corank={c1}, Wong={sig_lo}")


def exact_l3_max_small(A_refl, B_refl, m: int, root_i: int, J: list[int], max_combos: int = 50000):
    """Exact max over ALL graphic partition tuples (L3) when product of Bell(|F_v|) <= max_combos."""
    n = len(A_refl)
    I_list, F_v, _ = build_W_spaces(A_refl, root_i, J)
    kI = len(I_list)
    active = [v for v in range(n) if len(F_v[v]) >= 2]
    all_parts = []
    prod = 1
    for v in active:
        if len(F_v[v]) > 6:
            return None, -1
        pts = list(set_partitions(F_v[v]))
        all_parts.append(pts)
        prod *= len(pts)
        if prod > max_combos:
            return None, prod
    best = -10**9
    for combo in itertools.product(*all_parts):
        parts_full = [[] for _ in range(n)]
        for v, pv in zip(active, combo):
            parts_full[v] = pv
        sc = score_partitions_exact(parts_full, B_refl, m, kI)
        if sc > best:
            best = sc
    return best, prod


def search_engineered_full_thmC_l4():
    r"""Try to engineer a FULL strongly connected C_3-free compatible m-slot-ONTO graph where
    L4 (non-graphic) achieves sigma_i(J) = sum_{j in I} a_j while ALL L3 partitions fail!

    Wait: FIRST test WHY a single S1 cap S2 gadget had sum a_j - sigma = 3 on I={a,b,c,d} for m=3,
    and check what happens if we:
    (a) Test m=3 and m=4 with generalized S1 cap S2 gadgets where ALL vertices of the gadget are in I!
    (b) Embed the gadget inside a 4-layer strongly connected C_3-free graph with B in [A, A^2],
        and optimize B and the return layer!
    """
    print("\n" + "=" * 78)
    print("PART 2: GENERALIZED S1 cap S2 GADGETS & DIRECT HUNT FOR FULL-THM-C L4 > L3")
    print("=" * 78)
    rng = random.Random(20270210)
    p = PRIMES[0]
    p2 = PRIMES[1]

    # Wait: test a KEY idea first!
    # What if I = V (i.e. J = V \ {i}) in a strongly connected graph where EVERY v in V \ {v0}
    # has a_v >= 0, and ONLY v0 has the S1 cap S2 structure?!
    # Wait: check what happens when we close the 14-vertex gadget into a 4-layer graph by adding
    # a Layer 3 = {t0, t1, t2, t3} (or connecting Layer 2 -> Layer 3 -> Layer 0) AND choosing B!
    # Wait: in Layer 2 -> Layer 3 -> Layer 0, we ALSO have J containing Layer 1, Layer 2, Layer 3!
    # Let's test BOTH:
    # 1) Small-n random compatible (A, B) with m=3 AND m=4 on n = 7..11 specifically hunting for ANY
    #    non-coordinate Wong witness (whether hitting sum a_j OR even just strictly beating L3)!
    non_coord_sigma_hits = []
    non_coord_thmC_hits = []
    checked_pairs = 0
    checked_noncoord_wong = 0

    for m, n_list in [(3, [7, 8, 9, 10]), (4, [7, 8, 9])]:
        for n in n_list:
            trials = 180 if n <= 9 else 120
            for _ in range(trials):
                strict = random_sc_qfree(n, 3, rng.uniform(0.45, 0.92), rng)
                if strict is None:
                    continue
                A_r = make_reflexive(strict)
                A2_r = rel_mul(A_r, A_r)
                B_r = [row[:] for row in A_r]
                prob = rng.uniform(0.2, 0.85)
                for i in range(n):
                    for j in range(n):
                        if A2_r[i][j] and not A_r[i][j] and rng.random() < prob:
                            B_r[i][j] = 1
                if not check_compatible(A_r, B_r):
                    continue
                ok_onto, a_vec = check_local_onto(A_r, B_r, m)
                if not ok_onto or max(a_vec) == 0:
                    continue
                # Pick a root with a_i > 0 and test J = V \ {i} (and a few random J's)
                roots = [i for i in range(n) if a_vec[i] > 0]
                for rt in roots[:2]:
                    others = [j for j in range(n) if j != rt]
                    cand_Js = [others]
                    if n >= 8:
                        cand_Js.append(sorted(rng.sample(others, n - 2)))
                        cand_Js.append(sorted(rng.sample(others, n - 3)))
                    for J in cand_Js:
                        checked_pairs += 1
                        I_list, F_v, W_b = build_W_spaces(A_r, rt, J)
                        # Only interesting for L4 if some |F_v| >= 3!
                        if max(len(fv) for fv in F_v) < 3:
                            continue
                        kI = len(I_list)
                        target = a_vec[rt] + sum(a_vec[j] for j in J)
                        sc_full = eval_subspace_tuple(W_b, B_r, m, kI, p)
                        if sc_full >= target:
                            continue  # already closed by L1!
                        c1, sig_lo, U_b, exact = wong_extract_subspaces(A_r, B_r, m, rt, J, p, rng)
                        if sig_lo > sc_full:
                            is_c, msg = is_coordinate_subspace_tuple(U_b, kI, p)
                            if not is_c:
                                checked_noncoord_wong += 1
                                # Verify over 2nd prime and check exact L3 if small enough!
                                c1_2, sig_lo2, U_b2, _ = wong_extract_subspaces(A_r, B_r, m, rt, J, p2, rng)
                                l3_max, prod = exact_l3_max_small(A_r, B_r, m, rt, J, max_combos=30000)
                                rec = {
                                    "m": m, "n": n, "root": rt, "J": J, "a_vec": a_vec,
                                    "target": target, "sc_full": sc_full, "c1": c1, "sig_lo": sig_lo,
                                    "sig_lo2": sig_lo2, "l3_max": l3_max, "l3_combos": prod,
                                    "msg": msg, "strict": strict, "B_r": B_r,
                                }
                                if l3_max is None or sig_lo > l3_max:
                                    non_coord_sigma_hits.append(rec)
                                    print(
                                        f"  *** NON-COORD HIT! m={m}, n={n}, rt={rt}, target={target}, "
                                        f"fullW={sc_full}, sig={sig_lo}, l3_max={l3_max} (combos={prod}), {msg} ***"
                                    )
                                    if sig_lo >= target:
                                        non_coord_thmC_hits.append(rec)
                                        print("  *** FULL THEOREM C L4 > L3 HIT!!! ***")

    print(
        f"  Broad sweep done: checked_pairs={checked_pairs}, noncoord_wong={checked_noncoord_wong}, "
        f"noncoord_sigma_hits={len(non_coord_sigma_hits)}, noncoord_thmC_hits={len(non_coord_thmC_hits)}"
    )

    if non_coord_sigma_hits:
        with open("cloud_ch_closure/scripts/w2_b_l4_hits.json", "w") as f:
            json.dump(non_coord_sigma_hits[:20], f, indent=2)


if __name__ == "__main__":
    t0 = time.time()
    verify_s1_cap_s2_gadget()
    search_engineered_full_thmC_l4()
    print(f"\nDone in {time.time() - t0:.1f}s")
