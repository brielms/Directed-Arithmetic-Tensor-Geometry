#!/usr/bin/env python3
"""W3-M1-BLUE Exploration 4: Deep Probes on:
1. Exact verification of hand-constructed T11_reg (11v regular tournament breaking (N^-, N^+) matching
   AND breaking uniform p = (1/11)*1 while satisfying UniversalCoupledCFZ!).
2. Explicit NON-CAYLEY vertex-transitive oriented digraph (e.g., A_5 / C_3 on 20v or A_5 / D_5, etc.)
   verifying Theorem 4 (uniform p = (1/n)*1 exact flow via G/H fiber projection!).
3. Complete oriented bipartite digraphs K_{H,L}: test p=w, factT2, T1_only, T2_only!
4. Adversarial search to break `factT2` on a TOURNAMENT (evolutionary weight search on T11_reg,
   obs6^op, Paley_7, NearReg_7/8/9, obs6^op[obs6,1^5])!
5. Exhaustive check of ALL SC tournaments on n=5 (and random weights) for T1_only!

Run with venv python -B.
"""

from __future__ import annotations

import itertools
import math
import random
import time
from fractions import Fraction

import numpy as np

from w3_m1_blue_relaxation import (
    build_g6_bip,
    build_obs6,
    solve_hall_flow,
)
from w3_m1_blue_cayley_and_tourn import (
    build_random_regular_tournament,
    check_hall_regular_bipartite,
    group_An,
    group_Sn,
)


def build_T11_reg() -> np.ndarray:
    """Our hand-constructed 11-vertex regular tournament breaking Hall on (N^-(b), N^+(b))!
    Vertices:
      0: b
      1, 2, 3: X (C3: 1->2->3->1)
      4, 5, 6: Z (C3: 4->5->6->4)
      7, 8: Y (y1=7 -> y2=8)
      9, 10: W (w1=9 -> w2=10)
    Arcs:
      - b -> Y union Z (7,8,4,5,6); X union W (1,2,3,9,10) -> b
      - X -> Z (all 9 arcs)
      - W union Y -> X (all 12 arcs)
      - Z -> W union Y (all 12 arcs)
      - Inside X: 1->2, 2->3, 3->1
      - Inside Z: 4->5, 5->6, 6->4
      - Inside Y: 7->8
      - Inside W: 9->10
      - Between Y and W: 8->9, 8->10, 7->9, 10->7
    """
    A = np.eye(11, dtype=int)
    b = 0
    X = [1, 2, 3]
    Z = [4, 5, 6]
    Y = [7, 8]
    W = [9, 10]
    for v in Y + Z:
        A[b, v] = 1
    for v in X + W:
        A[v, b] = 1
    for x in X:
        for z in Z:
            A[x, z] = 1
    for u in W + Y:
        for x in X:
            A[u, x] = 1
    for z in Z:
        for u in W + Y:
            A[z, u] = 1
    # Internal cycles & arcs
    A[1, 2] = A[2, 3] = A[3, 1] = 1
    A[4, 5] = A[5, 6] = A[6, 4] = 1
    A[7, 8] = 1
    A[9, 10] = 1
    # Between Y and W
    A[8, 9] = 1
    A[8, 10] = 1
    A[7, 9] = 1
    A[10, 7] = 1
    return A


def test_T11_reg():
    print("=" * 84)
    print("PART 1: VERIFY HAND-CONSTRUCTED T11_reg (SHARP n=11 REGULAR TOURNAMENT THRESHOLD)")
    print("=" * 84)
    A = build_T11_reg()
    # Verify tournament + 5-regular!
    for i in range(11):
        for j in range(11):
            if i != j:
                assert A[i, j] + A[j, i] == 1, f"Not tournament at ({i},{j})"
    out_degs = [int(np.sum(A[i]) - 1) for i in range(11)]
    in_degs = [int(np.sum(A[:, i]) - 1) for i in range(11)]
    print(f"  out_degs = {out_degs}")
    print(f"  in_degs  = {in_degs}")
    assert all(d == 5 for d in out_degs) and all(d == 5 for d in in_degs)
    ok, fail_b = check_hall_regular_bipartite(A)
    print(f"  Hall (N^-(b), N^+(b)) passes? {ok} (first failing vertex b = {fail_b})")
    assert not ok and fail_b == 0
    # Verify X={1,2,3} subset N^-(0) has N^-(X) cap N^+(0) == {7, 8} (size 2 < 3)!
    X = {1, 2, 3}
    Np0 = {j for j in range(11) if j != 0 and A[0, j] == 1}
    NmX = {i for i in Np0 if any(A[i, x] == 1 for x in X)}
    print(f"  At b=0: X={sorted(X)} (|X|=3) -> N^-(X) cap N^+(0) = {sorted(NmX)} (size {len(NmX)} < 3!)")
    assert NmX == {7, 8}

    # Test uniform p = (1/11)*1 on T11_reg with integer weight w = [10, 1, 1, ..., 1]!
    for wb in [1, 2, 3, 4, 5, 10]:
        w = np.ones(11)
        w[0] = float(wb)
        w /= w.sum()
        r_unif = solve_hall_flow(A, w, fixed_p=np.ones(11) / 11.0)
        r_full = solve_hall_flow(A, w)
        r_f2 = solve_hall_flow(A, w, factorize_type2=True)
        print(f"  w_0={wb:2d}, others=1: unif_p defect={r_unif['defect']:.4e} | full={r_full['defect']:.2e} | factT2={r_f2['defect']:.2e}")


def test_non_cayley_vertex_transitive():
    print("\n" + "=" * 84)
    print("PART 2: EXPLICIT NON-CAYLEY VERTEX-TRANSITIVE ORIENTED DIGRAPH (THEOREM 4!)")
    print("=" * 84)
    # Build Schreier coset digraph of G = A_5 (order 60) acting on cosets of H = C_3 (order 3) -> n = 20,
    # OR G = A_5 acting on cosets of H = C_2 (order 2) -> 30,
    # Wait: even smaller! Can we get a NON-CAYLEY vertex-transitive ORIENTED digraph on n = 10 or 12 or 15 or 20?
    # Note: on n = 10, the ONLY non-Cayley vertex-transitive graphs are Petersen and its complement (both symmetric!).
    # Wait: can Petersen (n=10) be oriented vertex-transitively? No, degree 3 is odd!
    # What about n = 12? Every 12-vertex VT graph is Cayley? Let's check n = 15 (A_5 / C_4? No, A_5 has no C_4; A_5 / V_4 has 15 cosets,
    # and the suborbits of V_4 in A_5 have sizes 1, 2, 4, 4, 4 -> check if any 4-orbit is asymmetric (non-self-paired)!).
    # Even simpler: G = S_4 (order 24) on H = C_2 (12 cosets) — check if S_4/C_2 has asymmetric suborbit!
    # Actually let's check G = A_5 (order 60) on H = V_4 (order 4, 15 cosets) AND H = C_5 (order 5, 12 cosets) AND H = C_3 (order 3, 20 cosets)!
    mult, inv = group_An(5)
    nG = len(mult)
    # Find subgroups of order 4 (V_4) and order 5 (C_5) and order 3 (C_3) in A_5!
    # Element orders:
    def elem_order(g):
        cur = g
        k = 1
        while cur != 0:
            cur = mult[cur][g]
            k += 1
        return k

    # Build a subgroup H of order 3 (C_3) and a subgroup of order 5 (C_5) and order 4 (V_4)
    c3 = next(g for g in range(1, nG) if elem_order(g) == 3)
    H3 = {0, c3, mult[c3][c3]}
    # Find V_4: identity + three commuting elements of order 2
    ord2 = [g for g in range(1, nG) if elem_order(g) == 2]
    H4 = None
    for a in ord2:
        for b in ord2:
            if a != b and mult[a][b] == mult[b][a]:
                H4 = {0, a, b, mult[a][b]}
                break
        if H4 is not None:
            break

    for hname, H in [("A_5 / V_4 (n=15)", H4), ("A_5 / C_3 (n=20)", H3)]:
        # Left cosets g H
        cosets = []
        elem_to_c = {}
        for g in range(nG):
            cset = frozenset(mult[g][h] for h in H)
            if cset not in cosets:
                cid = len(cosets)
                cosets.append(cset)
                for x in cset:
                    elem_to_c[x] = cid
        nV = len(cosets)
        # Find H-orbits on cosets (suborbits of the vertex-transitive action on V = G/H!)
        c0 = elem_to_c[0]
        orbits = []
        seen = set()
        for cid in range(nV):
            if cid in seen:
                continue
            orb = set()
            rep = next(iter(cosets[cid]))
            for h in H:
                orb.add(elem_to_c[mult[h][rep]])
            orbits.append(sorted(orb))
            seen.update(orb)
        # Find an ASYMMETRIC suborbit (where g in orbit implies g^-1 NOT in same orbit!)
        asym_orbs = []
        for orb in orbits:
            if c0 in orb:
                continue
            rep = next(iter(cosets[orb[0]]))
            inv_c = elem_to_c[inv[rep]]
            if inv_c not in orb:
                asym_orbs.append(orb)
        print(f"  {hname}: suborbit sizes = {[len(o) for o in orbits]} | asymmetric suborbits = {len(asym_orbs)}")
        if asym_orbs:
            orb = asym_orbs[0]
            # Build oriented VT digraph A on nV vertices: A[c1, c2] = 1 iff g1^-1 g2 in S
            S_G = set(H)
            for cid in orb:
                S_G.update(cosets[cid])
            A = np.eye(nV, dtype=int)
            for c1 in range(nV):
                g1 = next(iter(cosets[c1]))
                ig1 = inv[g1]
                for c2 in range(nV):
                    g2 = next(iter(cosets[c2]))
                    if mult[ig1][g2] in S_G:
                        A[c1, c2] = 1
            # Verify oriented (digon-free) and regular!
            digons = sum(1 for i in range(nV) for j in range(i + 1, nV) if A[i, j] and A[j, i])
            out_d = [int(np.sum(A[i]) - 1) for i in range(nV)]
            in_d = [int(np.sum(A[:, i]) - 1) for i in range(nV)]
            assert digons == 0 and len(set(out_d)) == 1 and out_d[0] == in_d[0]
            # Check girth!
            # Test uniform p = (1/nV)*1 with harsh random weights!
            rng = random.Random(20270330)
            w = np.array([math.exp(rng.uniform(-4.0, 4.0)) for _ in range(nV)])
            w /= w.sum()
            r_unif = solve_hall_flow(A, w, fixed_p=np.ones(nV) / nV)
            r_unif_t2 = solve_hall_flow(A, w, allowed_types=(0, 2), fixed_p=np.ones(nV) / nV)
            print(f"    -> Oriented VT digraph (n={nV}, reg d={out_d[0]}, digons=0): "
                  f"unif FULL defect={r_unif['defect']:.2e} | unif T2_only defect={r_unif_t2['defect']:.2e}!!")


def test_complete_oriented_bipartite():
    print("\n" + "=" * 84)
    print("PART 3: COMPLETE ORIENTED BIPARTITE DIGRAPHS K_{H,L} — CAN p=w OR factT2 FAIL?")
    print("=" * 84)
    rng = random.Random(20270331)
    pw_fails = 0
    f2_fails = 0
    t1_fails = 0
    t2_fails = 0
    full_fails = 0
    tested = 0
    first_pw_fail = None
    first_f2_fail = None
    for trial in range(150):
        nh = rng.choice([2, 3, 4, 5])
        nl = rng.choice([2, 3, 4, 5])
        n = nh + nl
        A = np.eye(n, dtype=int)
        for h in range(nh):
            for l in range(nh, n):
                if rng.random() < 0.5:
                    A[h, l] = 1
                else:
                    A[l, h] = 1
        sc = rng.choice([0.0, 1.5, 3.0, 5.0])
        w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
        w /= w.sum()
        rf = solve_hall_flow(A, w)
        rpw = solve_hall_flow(A, w, fixed_p=w)
        rf2 = solve_hall_flow(A, w, factorize_type2=True)
        rt1 = solve_hall_flow(A, w, allowed_types=(0, 1))
        rt2 = solve_hall_flow(A, w, allowed_types=(0, 2))
        tested += 1
        if rf["defect"] > 1e-7:
            full_fails += 1
        if rpw["defect"] > 1e-7:
            pw_fails += 1
            if first_pw_fail is None:
                first_pw_fail = (nh, nl, rpw["defect"])
        if rf2["defect"] > 1e-7:
            f2_fails += 1
            if first_f2_fail is None:
                first_f2_fail = (nh, nl, rf2["defect"])
        if rt1["defect"] > 1e-7:
            t1_fails += 1
        if rt2["defect"] > 1e-7:
            t2_fails += 1
    print(f"  K_{{H,L}} ({tested} random trials): full={full_fails} | p=w={pw_fails} ({first_pw_fail}) | "
          f"factT2={f2_fails} ({first_f2_fail}) | T1={t1_fails} | T2={t2_fails}")


def adversarial_hunt_factT2_tournaments():
    print("\n" + "=" * 84)
    print("PART 4: EVOLUTIONARY ADVERSARIAL WEIGHT HUNT TO BREAK `factT2` ON TOURNAMENTS")
    print("=" * 84)
    rng = random.Random(20270332)
    obs6 = build_obs6()
    obs6_op = obs6.T.copy()
    T11 = build_T11_reg()

    # Build a PRIME (module-free) 9v / 10v / 11v tournament by taking obs6^op[obs6, 1^5] and flipping 1-2 arcs!
    I1 = np.array([[1]], dtype=int)
    def lex_blowup(base, fibers):
        offs = []
        tot = 0
        for f in fibers:
            offs.append(tot)
            tot += f.shape[0]
        G = np.zeros((tot, tot), dtype=int)
        for i in range(base.shape[0]):
            fi = fibers[i].shape[0]
            oi = offs[i]
            G[oi:oi+fi, oi:oi+fi] = fibers[i]
            for j in range(base.shape[0]):
                if i != j and base[i, j]:
                    fj = fibers[j].shape[0]
                    oj = offs[j]
                    G[oi:oi+fi, oj:oj+fj] = 1
        return G

    G11_prime = lex_blowup(obs6_op, [obs6, I1, I1, I1, I1, I1])
    # Break the module by flipping arc (0, 6) -> (6, 0)
    G11_prime[0, 6], G11_prime[6, 0] = G11_prime[6, 0], G11_prime[0, 6]

    hosts = [
        ("obs6^op", obs6_op),
        ("T11_reg", T11),
        ("G11_prime", G11_prime),
        ("RandReg9", build_random_regular_tournament(9, rng)),
        ("RandReg11", build_random_regular_tournament(11, rng)),
    ]
    for name, A in hosts:
        n = A.shape[0]
        best_def = 0.0
        best_w = None
        for restart in range(25):
            w = np.array([math.exp(rng.uniform(-4.0, 4.0)) for _ in range(n)])
            w /= w.sum()
            r = solve_hall_flow(A, w, factorize_type2=True)
            d = r["defect"]
            if d > best_def:
                best_def = d
                best_w = w.copy()
            # Hill climb on log-weights if any signal, else random kicks
            for _ in range(15):
                w2 = w * np.exp(np.array([rng.gauss(0, 0.8) for _ in range(n)]))
                w2 /= w2.sum()
                r2 = solve_hall_flow(A, w2, factorize_type2=True)
                if r2["defect"] > d:
                    d = r2["defect"]
                    w = w2
                    if d > best_def:
                        best_def = d
                        best_w = w.copy()
        print(f"  [{name:10s}] (n={n:2d}) max factT2 defect across 400 evals = {best_def:.4e}")
        if best_def > 1e-7:
            rf = solve_hall_flow(A, best_w)
            print(f"    *** BREAK FOUND!! factT2={best_def:.4e}, full={rf['defect']:.2e}, w={np.round(best_w, 4).tolist()} ***")


def exhaustive_sc_n5_tournaments():
    print("\n" + "=" * 84)
    print("PART 5: EXHAUSTIVE CHECK OF ALL 5-VERTEX TOURNAMENTS (2^10 = 1024 LABELED -> ALL SC)")
    print("=" * 84)
    rng = random.Random(20270333)
    # Enumerate all 1024 tournaments on 5 vertices, filter strongly connected & canonicalize by degree seq + 3-cycles
    pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    seen_canon = set()
    sc_reps = []
    for mask in range(1 << 10):
        A = np.eye(5, dtype=int)
        for bit, (i, j) in enumerate(pairs):
            if (mask >> bit) & 1:
                A[i, j] = 1
            else:
                A[j, i] = 1
        # Check strongly connected
        sc = True
        for s in range(5):
            vis = {s}; q = [s]
            while q:
                u = q.pop()
                for v in range(5):
                    if A[u, v] and v not in vis:
                        vis.add(v); q.append(v)
            if len(vis) < 5:
                sc = False; break
        if not sc:
            continue
        # Canonical key up to S_5
        best_key = None
        for perm in itertools.permutations(range(5)):
            key = tuple(int(A[perm[i], perm[j]]) for i, j in pairs)
            if best_key is None or key < best_key:
                best_key = key
        if best_key not in seen_canon:
            seen_canon.add(best_key)
            sc_reps.append(A)

    print(f"  Total non-isomorphic SC tournaments on n=5: {len(sc_reps)}")
    for idx, A in enumerate(sc_reps):
        degs = sorted(int(np.sum(A[i]) - 1) for i in range(5))
        t1_fails = 0
        t2_fails = 0
        for _ in range(120):
            w = np.array([math.exp(rng.uniform(-4.5, 4.5)) for _ in range(5)])
            w /= w.sum()
            if solve_hall_flow(A, w, allowed_types=(0, 1))["defect"] > 1e-7:
                t1_fails += 1
            if solve_hall_flow(A, w, allowed_types=(0, 2))["defect"] > 1e-7:
                t2_fails += 1
        print(f"    SC_T5 #{idx}: out_degs={degs} | T1_only fails={t1_fails}/120 | T2_only fails={t2_fails}/120")


if __name__ == "__main__":
    t0 = time.time()
    test_T11_reg()
    test_non_cayley_vertex_transitive()
    test_complete_oriented_bipartite()
    adversarial_hunt_factT2_tournaments()
    exhaustive_sc_n5_tournaments()
    print(f"\nDone in {time.time() - t0:.2f}s.")
