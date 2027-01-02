#!/usr/bin/env python3
"""W3-M1-BLUE Exploration 3:
1. Non-Abelian Scherk / Cayley test: does |S*B| >= |S| + |B| - 1 for 1 in S,B, S cap B^-1 = {1}
   hold in non-Abelian finite groups S_3, D_4, Q_8, D_5, A_4, D_6, Dic_3, S_4?
   And does uniform p = (1/|G|)*1 satisfy UniversalCoupledCFZ on non-Abelian Cayley digraphs?
2. Regular tournaments (n=5,7,9,11): does uniform p = (1/n)*1 ALWAYS satisfy T2_only / Hall on (N^-(b), N^+(b)),
   or does regular-tournament T2_only fail somewhere while full UniversalCoupledCFZ holds?
3. Unweighted tournaments: test q_sink on T' = obs6[T_{w_1},...,T_{w_6}] (confirming q_sink fails even unweighted!)
   and test factT2 on 300 hard weighted tournaments (including blowups, NearReg, random SC, evolved weights)!
4. Check Theorem 4 (Abelian Cayley) exact shift-matching on Z_n, Z_2 x Z_4, Z_3 x Z_3 with digons & C_3's!

Run with venv python -B.
"""

from __future__ import annotations

import itertools
import math
import random
import time

import numpy as np

from w3_m1_blue_relaxation import (
    build_obs6,
    build_paley_tournament,
    build_random_tournament,
    solve_hall_flow,
)
from w3_m1_blue_reductions import build_random_sc_tournament, compute_fisher_q


# ---------------------------------------------------------------------------
# Finite Non-Abelian Group Builders (multiplication table mult[a][b])
# ---------------------------------------------------------------------------

def build_perm_group(perms: list[tuple[int, ...]]) -> tuple[list[list[int]], list[int]]:
    """Build multiplication table & inverse table for a list of permutations (0 is identity)."""
    idx = {p: i for i, p in enumerate(perms)}
    n = len(perms)
    m = len(perms[0])
    ident = tuple(range(m))
    assert perms[0] == ident
    mult = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i, p in enumerate(perms):
        # inverse
        pi = [0] * m
        for k, v in enumerate(p):
            pi[v] = k
        inv[i] = idx[tuple(pi)]
        for j, q in enumerate(perms):
            # (p o q)(k) = p[q[k]]
            pq = tuple(p[q[k]] for k in range(m))
            mult[i][j] = idx[pq]
    return mult, inv


def group_Sn(k: int):
    perms = list(itertools.permutations(range(k)))
    return build_perm_group(perms)


def group_An(k: int):
    def is_even(p):
        invs = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
        return invs % 2 == 0
    perms = [p for p in itertools.permutations(range(k)) if is_even(p)]
    return build_perm_group(perms)


def group_Dn(m: int):
    """Dihedral group D_m of order 2m: elements (r, s) with r in 0..m-1, s in 0..1."""
    n = 2 * m
    # Index (r, s) -> r + s*m; identity is (0, 0) = 0
    mult = [[0] * n for _ in range(n)]
    inv = [0] * n
    for r1 in range(m):
        for s1 in range(2):
            i = r1 + s1 * m
            # inverse of (r, 0) is (-r, 0); inverse of (r, 1) is (r, 1)
            inv[i] = ((-r1) % m) if s1 == 0 else i
            for r2 in range(m):
                for s2 in range(2):
                    j = r2 + s2 * m
                    # (r1, s1)(r2, s2): if s1 == 0: (r1+r2, s2); if s1 == 1: (r1-r2, 1-s2)
                    r = (r1 + r2) % m if s1 == 0 else (r1 - r2) % m
                    s = s2 if s1 == 0 else (1 - s2)
                    mult[i][j] = r + s * m
    return mult, inv


def group_Q8():
    """Quaternion group Q_8 of order 8: 1, -1, i, -i, j, -j, k, -k."""
    # Represent as signed index: (sign in {1, -1}, unit in {0,1,2,3}) -> 0..7
    # 0:(+,1), 1:(-,1), 2:(+,i), 3:(-,i), 4:(+,j), 5:(-,j), 6:(+,k), 7:(-,k)
    qmul = {
        (0, 0): (1, 0), (0, 1): (1, 1), (0, 2): (1, 2), (0, 3): (1, 3),
        (1, 0): (1, 1), (1, 1): (-1, 0), (1, 2): (1, 3), (1, 3): (-1, 2),
        (2, 0): (1, 2), (2, 1): (-1, 3), (2, 2): (-1, 0), (2, 3): (1, 1),
        (3, 0): (1, 3), (3, 1): (1, 2), (3, 2): (-1, 1), (3, 3): (-1, 0),
    }
    def enc(sgn, u):
        return 2 * u + (0 if sgn == 1 else 1)
    def dec(idx):
        return (1 if idx % 2 == 0 else -1), idx // 2
    mult = [[0] * 8 for _ in range(8)]
    inv = [0] * 8
    for a in range(8):
        sa, ua = dec(a)
        for b in range(8):
            sb, ub = dec(b)
            sm, um = qmul[(ua, ub)]
            c = enc(sa * sb * sm, um)
            mult[a][b] = c
            if c == 0:
                inv[a] = b
    return mult, inv


def cayley_matrix(mult: list[list[int]], inv: list[int], S: set[int]) -> np.ndarray:
    """A[x, y] = 1 iff inv[x] * y in S."""
    n = len(mult)
    A = np.zeros((n, n), dtype=int)
    for x in range(n):
        ix = inv[x]
        for y in range(n):
            if mult[ix][y] in S:
                A[x, y] = 1
    return A


def test_nonabelian_scherk():
    print("=" * 84)
    print("PART 1: NON-ABELIAN SCHERK / OLSON INEQUALITY TEST (|S*B| >= |S| + |B| - 1)")
    print("=" * 84)
    groups = [
        ("S_3 (ord 6)", *group_Sn(3), True),
        ("D_4 (ord 8)", *group_Dn(4), True),
        ("Q_8 (ord 8)", *group_Q8(), True),
        ("D_5 (ord 10)", *group_Dn(5), True),
        ("A_4 (ord 12)", *group_An(4), False),
        ("D_6 (ord 12)", *group_Dn(6), False),
        ("S_4 (ord 24)", *group_Sn(4), False),
    ]
    rng = random.Random(20270320)

    for gname, mult, inv, exhaustive in groups:
        n = len(mult)
        scherk_fails = 0
        sample_fail = None
        if exhaustive and n <= 10:
            # Test ALL subsets S containing 0 (1 << (n-1)) and ALL compatible B containing 0!
            checked_S = 0
            for smask in range(1, 1 << (n - 1)):
                S = {0} | {i + 1 for i in range(n - 1) if (smask >> i) & 1}
                S_inv = {inv[s] for s in S}
                L = [g for g in range(n) if g not in S_inv]
                checked_S += 1
                # Check all subsets X of L (B = X | {0})
                for xmask in range(1, 1 << len(L)):
                    X = [L[i] for i in range(len(L)) if (xmask >> i) & 1]
                    SB = set(S)
                    for s in S:
                        ms = mult[s]
                        for x in X:
                            SB.add(ms[x])
                    if len(SB) < len(S) + len(X):
                        scherk_fails += 1
                        if sample_fail is None:
                            sample_fail = (sorted(S), sorted(X), len(SB), len(S) + len(X))
                        break
            print(f"  [{gname:14s}] EXHAUSTIVE all {checked_S:4d} sets S: Scherk fails = {scherk_fails} | sample = {sample_fail}")
        else:
            # Random sampling of S and X
            checked = 0
            for _ in range(1500):
                sz = rng.randint(2, n - 2)
                S = {0} | set(rng.sample(range(1, n), sz - 1))
                S_inv = {inv[s] for s in S}
                L = [g for g in range(n) if g not in S_inv]
                if not L:
                    continue
                if len(L) <= 9:
                    # Exhaustive X for this S!
                    for xmask in range(1, 1 << len(L)):
                        X = [L[i] for i in range(len(L)) if (xmask >> i) & 1]
                        SB = set(S)
                        for s in S:
                            ms = mult[s]
                            for x in X:
                                SB.add(ms[x])
                        if len(SB) < len(S) + len(X):
                            scherk_fails += 1
                            if sample_fail is None:
                                sample_fail = (sorted(S), sorted(X), len(SB), len(S) + len(X))
                            break
                else:
                    for _ in range(40):
                        kx = rng.randint(1, len(L))
                        X = rng.sample(L, kx)
                        SB = set(S)
                        for s in S:
                            ms = mult[s]
                            for x in X:
                                SB.add(ms[x])
                        if len(SB) < len(S) + len(X):
                            scherk_fails += 1
                            if sample_fail is None:
                                sample_fail = (sorted(S), sorted(X), len(SB), len(S) + len(X))
                            break
                checked += 1
            print(f"  [{gname:14s}] SAMPLED {checked:4d} sets S: Scherk fails = {scherk_fails} | sample = {sample_fail}")

        # If a Scherk fail was found, test uniform p = (1/n)*1 on Cay(G, S) with T2_only vs full!
        if sample_fail is not None:
            S_bad = set(sample_fail[0])
            A_bad = cayley_matrix(mult, inv, S_bad)
            p_unif = np.ones(n) / n
            w_rand = np.array([math.exp(rng.uniform(-2, 2)) for _ in range(n)])
            w_rand /= w_rand.sum()
            r_t2 = solve_hall_flow(A_bad, w_rand, allowed_types=(0, 2), fixed_p=p_unif)
            r_full_unif = solve_hall_flow(A_bad, w_rand, fixed_p=p_unif)
            print(f"    -> On Cay({gname}, {sorted(S_bad)}): unif T2_only defect={r_t2['defect']:.4e} | unif FULL defect={r_full_unif['defect']:.4e}")


def build_random_regular_tournament(n: int, rng: random.Random) -> np.ndarray:
    """n odd. Start from circulant and apply many random 3-cycle flips."""
    assert n % 2 == 1
    A = np.eye(n, dtype=int)
    half = (n - 1) // 2
    for i in range(n):
        for s in range(1, half + 1):
            A[i, (i + s) % n] = 1
    for _ in range(n * n * 6):
        i, j, k = rng.sample(range(n), 3)
        if A[i, j] and A[j, k] and A[k, i]:
            A[i, j] = A[j, k] = A[k, i] = 0
            A[j, i] = A[k, j] = A[i, k] = 1
        elif A[j, i] and A[i, k] and A[k, j]:
            A[j, i] = A[i, k] = A[k, j] = 0
            A[i, j] = A[k, i] = A[j, k] = 1
    return A


def check_hall_regular_bipartite(A: np.ndarray) -> tuple[bool, int]:
    """Check if for EVERY vertex b, the bipartite graph (N^-(b), N^+(b), i->a) has a perfect matching!"""
    n = A.shape[0]
    for b in range(n):
        L = [a for a in range(n) if a != b and A[a, b] == 1]
        R = [i for i in range(n) if i != b and A[b, i] == 1]
        if len(L) != len(R):
            return False, b
        # Max matching via augmenting paths
        match_r = {}
        def dfs(u, vis):
            for v in R:
                if A[v, u] == 1 and v not in vis:
                    vis.add(v)
                    if v not in match_r or dfs(match_r[v], vis):
                        match_r[v] = u
                        return True
            return False
        matched = 0
        for u in L:
            if dfs(u, set()):
                matched += 1
        if matched < len(L):
            return False, b
    return True, -1


def test_regular_tournaments():
    print("\n" + "=" * 84)
    print("PART 2: REGULAR TOURNAMENTS (n = 5, 7, 9, 11, 13) — PERFECT MATCHING (N^-(b), N^+(b))?")
    print("=" * 84)
    rng = random.Random(20270321)
    for n in [5, 7, 9, 11, 13]:
        pm_fails = 0
        unif_full_fails = 0
        trials = 150 if n <= 11 else 80
        first_fail_A = None
        for t in range(trials):
            A = build_random_regular_tournament(n, rng)
            ok, b = check_hall_regular_bipartite(A)
            if not ok:
                pm_fails += 1
                if first_fail_A is None:
                    first_fail_A = (A.copy(), b)
                # Test if uniform p STILL works with BOTH Type 1 + Type 2 for harsh weights!
                w = np.array([math.exp(rng.uniform(-4, 4)) for _ in range(n)])
                w /= w.sum()
                r = solve_hall_flow(A, w, fixed_p=np.ones(n) / n)
                if r is None or r["defect"] > 1e-7:
                    unif_full_fails += 1
        print(f"  Regular T (n={n:2d}): {trials:3d} tested | T2-matching fails = {pm_fails:3d} | unif full fails (among those) = {unif_full_fails}")
        if first_fail_A is not None:
            A0, b0 = first_fail_A
            # Also test uniform p on A0 with a weight concentrating on b0!
            w_b0 = np.ones(n) * 1e-3
            w_b0[b0] = 1.0
            w_b0 /= w_b0.sum()
            r0 = solve_hall_flow(A0, w_b0, fixed_p=np.ones(n) / n)
            print(f"    -> Concentrated weight on failing vertex b={b0}: unif FULL defect = {r0['defect']:.4e}")


def test_unweighted_qsink_counterexample():
    print("\n" + "=" * 84)
    print("PART 3: EXPLICIT UNWEIGHTED TOURNAMENT WHERE q_sink FAILS (VIA T[T_{w_i}] BLOWUP!)")
    print("=" * 84)
    obs6 = build_obs6()
    # Find small integer weight w on obs6 where q_sink(obs6) fails!
    q_sink = compute_fisher_q(obs6, "sink")
    print(f"  q_sink(obs6) = {np.round(q_sink, 5).tolist()}")
    best = None
    for w_cand in [
        [1, 1, 1, 1, 1, 5],
        [1, 1, 1, 1, 5, 1],
        [1, 1, 1, 5, 1, 1],
        [1, 1, 5, 1, 1, 1],
        [1, 5, 1, 1, 1, 1],
        [5, 1, 1, 1, 1, 1],
        [1, 1, 1, 1, 1, 3],
        [1, 1, 1, 1, 3, 1],
        [1, 1, 1, 3, 1, 1],
        [1, 1, 3, 1, 1, 1],
        [1, 3, 1, 1, 1, 1],
        [3, 1, 1, 1, 1, 1],
        [1, 1, 1, 1, 1, 2],
        [1, 1, 1, 1, 2, 1],
        [1, 1, 1, 2, 1, 1],
        [1, 1, 2, 1, 1, 1],
        [1, 2, 1, 1, 1, 1],
        [2, 1, 1, 1, 1, 1],
    ]:
        w = np.array(w_cand, dtype=float)
        w /= w.sum()
        r = solve_hall_flow(obs6, w, fixed_p=q_sink)
        if r["defect"] > 1e-7:
            if best is None or sum(w_cand) < sum(best[0]):
                best = (w_cand, r["defect"])
    print(f"  Minimal integer weight on obs6 breaking q_sink: {best}")
    if best is not None:
        w_int = best[0]
        # Build unweighted tournament obs6[T_{w_0}, ..., T_{w_5}]!
        tot = sum(w_int)
        offs = []
        c = 0
        for wi in w_int:
            offs.append(c)
            c += wi
        T_unw = np.eye(tot, dtype=int)
        for i in range(6):
            for x in range(w_int[i]):
                for y in range(x + 1, w_int[i]):
                    T_unw[offs[i] + x, offs[i] + y] = 1
            for j in range(6):
                if i != j and obs6[i, j] == 1:
                    T_unw[offs[i]:offs[i]+w_int[i], offs[j]:offs[j]+w_int[j]] = 1
        q_unw = compute_fisher_q(T_unw, "sink")
        r_unw = solve_hall_flow(T_unw, np.ones(tot) / tot, fixed_p=q_unw)
        r_full = solve_hall_flow(T_unw, np.ones(tot) / tot)
        print(f"  Unweighted tournament T_unw (n={tot}): q_sink defect = {r_unw['defect']:.4e} | full defect = {r_full['defect']:.4e}")


def test_factT2_on_tournaments_hard():
    print("\n" + "=" * 84)
    print("PART 4: STRESS-TESTING factT2 (f_2(i->a; k) = h(i,a) w_k) ON HARD TOURNAMENTS")
    print("=" * 84)
    rng = random.Random(20270322)
    fails = 0
    tested = 0
    # Test 300 random SC tournaments (n=6..10) + 100 random regular/near-regular tournaments (n=7..11)
    for t in range(250):
        n = rng.choice([6, 7, 8, 9, 10])
        A = build_random_sc_tournament(n, rng)
        w = np.array([math.exp(rng.uniform(-6.0, 6.0)) for _ in range(n)])
        w /= w.sum()
        r = solve_hall_flow(A, w, factorize_type2=True)
        tested += 1
        if r is None or r["defect"] > 1e-7:
            fails += 1
            print(f"  *** factT2 FAILED on SC tournament n={n} defect={None if r is None else r['defect']:.4e} ***")
    for t in range(80):
        n = rng.choice([7, 9, 11])
        A = build_random_regular_tournament(n, rng)
        w = np.array([math.exp(rng.uniform(-6.0, 6.0)) for _ in range(n)])
        w /= w.sum()
        r = solve_hall_flow(A, w, factorize_type2=True)
        tested += 1
        if r is None or r["defect"] > 1e-7:
            fails += 1
            print(f"  *** factT2 FAILED on regular tournament n={n} defect={None if r is None else r['defect']:.4e} ***")
    print(f"  factT2 stress test on tournaments: {fails}/{tested} failures!")


if __name__ == "__main__":
    t0 = time.time()
    test_nonabelian_scherk()
    test_regular_tournaments()
    test_unweighted_qsink_counterexample()
    test_factT2_on_tournaments_hard()
    print(f"\nDone in {time.time() - t0:.2f}s.")
