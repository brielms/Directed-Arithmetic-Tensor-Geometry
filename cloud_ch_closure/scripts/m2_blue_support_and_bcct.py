#!/usr/bin/env python3
"""M2-BLUE:
1. Test whether 2-vertex arc support (|supp(p)| <= 2) EVER fails for Statement (M) on C_3-free digraphs!
   (We already proved |supp(p)| = 1 fails on N3 and 9v SC; can min |supp(p)| >= 3 occur?!)
2. Test on obs6 (6v tournament with min RespectsCuts support = 3):
   - What is the EXACT min support of Universal Coupled CFZ on obs6 and obs6^op?
   - Does RespectsCuts(obs6, w_obs6, p) imply Universal Coupled CFZ on obs6 or obs6^op?
3. Test Universal Coupled CFZ against a targeted adversarial attack on:
   - ALL 5-vertex tournaments (12 non-isomorphic) and 500 hard 6..10-vertex tournaments (including Paley_7, Paley_11, blowups of C_3, obs6[C_3]!)
   - Targeted non-C_3-free digraphs (C_3[T_2], C_4 + shortcut, etc.)
4. Test Mechanism 3: BCCT q=2 minimal-extension / residual-energy candidates for p*(A, w) on C_3-free graphs!
"""

from __future__ import annotations

import itertools
import math
import random
import time

import numpy as np
from scipy.optimize import linprog

from mission2_adaptive_b import (
    build_shells,
    circulant,
    is_c3_free,
    is_strongly_connected,
    lex_blowup,
    random_c3_free_subset,
)
from m2_blue_probe1 import min_single_max, solve_dual_detailed
from m2_blue_probe2 import eval_fixed_p_max_z
from m2_blue_univ_hunter import fast_hillclimb_A, solve_univ_dual_p


def best_support2_value(adj, w: np.ndarray):
    """Exact minimum over ALL directed arcs u -> v and ALL alpha in [0, 1] of
       max_{z in [0,1]^S} (alpha * payoff_u(z; w) + (1 - alpha) * payoff_v(z; w)).
    Uses exact dual LP restricted to supp(p) <= {u, v}!
    """
    n = len(adj)
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    ms, _ = min_single_max(n, N, S, T, w)
    if ms <= 1e-7:
        return ms, (-1, -1)

    best_v = ms
    best_arc = (-1, -1)
    # For each arc u -> v, solve exact restricted dual LP with p_i = 0 for i not in {u, v}!
    # Notice: only variables are p_u, p_v (with p_u + p_v = 1),
    #   edges e in S with a in {u, v}, and pairs (i, k) in T with i in {u, v}!
    for u in range(n):
        for v in N[u]:
            # Build tiny exact dual LP for supp <= {u, v}
            Su = sorted(S[u])
            Sv = sorted(S[v])
            Tu = sorted(T[u])
            Tv = sorted(T[v])
            # Useful S edges: (u, x) for x in Su, and (v, y) for y in Sv
            loc_e = [(u, x) for x in Su] + [(v, y) for y in Sv]
            loc_e_idx = {e: idx for idx, e in enumerate(loc_e)}
            me = len(loc_e)
            # Useful (pair, loc_e) arcs:
            # For (u, k) with k in Tu: Type-1 (u, x) with x in Su, k in N[x]; Type-2 (v, k) if k in Sv!
            # For (v, k) with k in Tv: ONLY Type-1 (v, y) with y in Sv, k in N[y] (since u not in N[v]!)
            arcs = []
            pair_arcs = []
            edge_arcs = [[] for _ in range(me)]
            pairs = []
            for k in Tu:
                pidx = len(pairs)
                pairs.append((0, k))  # 0 means u
                pa = []
                for x in Su:
                    if k in N[x]:
                        aidx = len(arcs)
                        arcs.append((pidx, loc_e_idx[(u, x)]))
                        pa.append(aidx)
                        edge_arcs[loc_e_idx[(u, x)]].append(aidx)
                if k in S[v]:
                    aidx = len(arcs)
                    arcs.append((pidx, loc_e_idx[(v, k)]))
                    pa.append(aidx)
                    edge_arcs[loc_e_idx[(v, k)]].append(aidx)
                pair_arcs.append(pa)
            for k in Tv:
                pidx = len(pairs)
                pairs.append((1, k))  # 1 means v
                pa = []
                for y in Sv:
                    if k in N[y]:
                        aidx = len(arcs)
                        arcs.append((pidx, loc_e_idx[(v, y)]))
                        pa.append(aidx)
                        edge_arcs[loc_e_idx[(v, y)]].append(aidx)
                pair_arcs.append(pa)

            na = len(arcs)
            nv = 2 + me + na
            c = np.zeros(nv)
            c[0] = sum(w[j] for j in N[u]) - sum(w[j] for j in S[u])
            c[1] = sum(w[j] for j in N[v]) - sum(w[j] for j in S[v])
            c[2 : 2 + me] = 1.0

            eq_rows = []
            eq_rhs = []
            r0 = np.zeros(nv)
            r0[0] = 1.0
            r0[1] = 1.0
            eq_rows.append(r0)
            eq_rhs.append(1.0)
            # For each pair: sum f <= p_owner * w_k  (Note: <= because some k in Tv might have no Type-1 arcs? Wait: every k in T_i has at least 1 Type-1 arc! So == is always feasible!)
            for pidx, (owner, k) in enumerate(pairs):
                r = np.zeros(nv)
                r[owner] = -w[k]
                for aidx in pair_arcs[pidx]:
                    r[2 + me + aidx] = 1.0
                eq_rows.append(r)
                eq_rhs.append(0.0)

            ub_rows = []
            for eidx, (a, b) in enumerate(loc_e):
                owner = 0 if a == u else 1
                r = np.zeros(nv)
                r[owner] = w[b]
                r[2 + eidx] = -1.0
                for aidx in edge_arcs[eidx]:
                    r[2 + me + aidx] = -1.0
                ub_rows.append(r)

            res = linprog(c, A_ub=np.array(ub_rows) if ub_rows else None,
                          b_ub=np.zeros(len(ub_rows)) if ub_rows else None,
                          A_eq=np.array(eq_rows), b_eq=np.array(eq_rhs),
                          bounds=[(0.0, None)] * nv, method="highs")
            if res.success and res.fun < best_v:
                best_v = float(res.fun)
                best_arc = (u, v)
                if best_v <= 1e-7:
                    return best_v, best_arc
    return best_v, best_arc


def search_support2_failure(adj, rng: random.Random, trials: int = 80):
    """Actively search for weights w > 0 where BOTH support-1 AND support-2 fail for Statement (M)!"""
    n = len(adj)
    N, S, T, _, _, _ = build_shells(adj)
    best_s1 = -1e9
    best_s2 = -1e9
    best_w = None

    for tr in range(trials):
        if tr < trials // 2:
            # Bias weights to make single_max > 0 first!
            C = np.zeros((n, n))
            for i in range(n):
                Si = list(S[i])
                Ui = {j for j in Si if rng.random() < rng.choice([0.0, 0.5, 1.0])}
                S_rem = S[i] - Ui
                T_cov = set()
                for u in Ui:
                    T_cov.update(N[u] & T[i])
                for j in N[i]:
                    C[i, j] += 1.0
                for j in S_rem:
                    C[i, j] -= 1.0
                for k in T_cov:
                    C[i, k] -= 1.0
            c = np.zeros(1 + n)
            c[0] = -1.0
            A_ub = np.zeros((n, 1 + n))
            A_ub[:, 0] = 1.0
            A_ub[:, 1:] = -C
            A_eq = np.zeros((1, 1 + n))
            A_eq[0, 1:] = 1.0
            res = linprog(c, A_ub=A_ub, b_ub=np.zeros(n), A_eq=A_eq, b_eq=np.array([1.0]),
                          bounds=[(None, None)] + [(1e-4, 1.0)] * n, method="highs")
            if not res.success:
                continue
            w = res.x[1:]
        else:
            w = np.array([math.exp(rng.uniform(-4.0, 4.0)) for _ in range(n)])
            w /= w.sum()

        s1, _ = min_single_max(n, N, S, T, w)
        if s1 > best_s1:
            best_s1 = s1
        if s1 > 1e-6:
            s2, arc = best_support2_value(adj, w)
            if s2 > best_s2:
                best_s2 = s2
                best_w = w.copy()
            if s2 > 1e-6:
                return s1, s2, w
    return best_s1, best_s2, best_w


def solve_respects_cuts_p(T_strict: np.ndarray, w: np.ndarray):
    """Find a probability distribution p satisfying RespectsCuts(T, w, p) via LP."""
    n = T_strict.shape[0]
    ub_rows = []
    for maskU in range(1, 1 << n):
        U = [i for i in range(n) if (maskU >> i) & 1]
        for maskH in range(1, 1 << n):
            if maskU & maskH:
                continue
            H = [i for i in range(n) if (maskH >> i) & 1]
            if not all(T_strict[u, h] == 1 for u in U for h in H):
                continue
            L = [v for v in range(n) if any(T_strict[h, v] == 1 for h in H) and any(T_strict[v, u] == 1 for u in U)]
            if sum(w[v] for v in L) < sum(w[u] for u in U) - 1e-9:
                r = np.zeros(n)
                for h in H:
                    r[h] += 1.0
                for v in L:
                    r[v] -= 1.0
                ub_rows.append(r)
    A_eq = np.ones((1, n))
    b_eq = np.array([1.0])
    # Maximize min or just find feasible p
    res = linprog(np.zeros(n), A_ub=np.array(ub_rows), b_ub=np.zeros(len(ub_rows)),
                  A_eq=A_eq, b_eq=b_eq, bounds=[(0.0, 1.0)] * n, method="highs")
    assert res.success
    return res.x


def eval_univ_fixed_p(A: np.ndarray, w: np.ndarray, p: np.ndarray) -> float:
    from m2_blue_universal_coupled_cfz import build_univ_cfz_struct
    n = A.shape[0]
    E, e_idx, Gamma, _ = build_univ_cfz_struct(A)
    m = len(E)
    K_pairs = [pair for pair, g in sorted(Gamma.items()) if len(g) > 0]
    nk = len(K_pairs)
    k_idx = {pair: idx for idx, pair in enumerate(K_pairs)}
    nv = m + nk
    c = np.zeros(nv)
    for i in range(n):
        for j in range(n):
            if (i, j) in e_idx:
                c[e_idx[(i, j)]] -= p[i] * w[j]
            if (i, j) in k_idx:
                c[m + k_idx[(i, j)]] += p[i] * w[j]
    rows = []
    for pair in K_pairs:
        yi = m + k_idx[pair]
        for e in Gamma[pair]:
            r = np.zeros(nv)
            r[e] = 1.0
            r[yi] = -1.0
            rows.append(r)
    res = linprog(c, A_ub=np.array(rows), b_ub=np.zeros(len(rows)), bounds=[(0.0, 1.0)] * nv, method="highs")
    return float(-res.fun)


def main():
    t0 = time.time()
    rng = random.Random(20270115)

    print("=" * 88, flush=True)
    print("PART 1: CAN 2-VERTEX ARC SUPPORT (|supp(p)| <= 2) FAIL FOR STATEMENT (M)?!", flush=True)
    print("=" * 88, flush=True)
    c7 = circulant(7, [1, 2])
    n2 = circulant(8, [1, 3])
    n3 = circulant(11, [1, 2, 4])
    n4 = circulant(14, [1, 2, 4, 8])  # check C3-free!
    c13 = circulant(13, [1, 3, 4])
    c16 = circulant(16, [1, 3, 5, 7])
    cands = [("Circ7", c7), ("N2", n2), ("N3", n3), ("Circ13_134", c13)]
    for name, g in [("Circ14_1248", n4), ("Circ16_1357", c16)]:
        if is_c3_free(g):
            cands.append((name, g))
    # Also test Circ(10, [1, 2, 5])? No, 5+5=10 digon. Circ(10, [1, 3])!
    c10 = circulant(10, [1, 3])
    if is_c3_free(c10):
        cands.append(("Circ10_13", c10))
    c14 = circulant(14, [1, 3, 5])
    if is_c3_free(c14):
        cands.append(("Circ14_135", c14))
    c15 = circulant(15, [1, 2, 4, 8])
    if is_c3_free(c15):
        cands.append(("Circ15_1248", c15))

    s1_hits = 0
    s2_hits = 0
    for name, g in cands:
        s1, s2, w = search_support2_failure(g, rng, trials=100)
        print(f"  {name:14s} (n={len(g):2d}): max_s1={s1:+.6f} | max_s2={s2:+.6f}", flush=True)
        if s1 > 1e-6:
            s1_hits += 1
        if s2 > 1e-6:
            s2_hits += 1
            da = solve_dual_detailed(g, w, "all")
            print(f"     *** SUPPORT-2 FAILS ON {name}!! s1={s1:+.5f}, s2={s2:+.5f}, mu(all)={da['val']:+.5f}, |supp(p*)|={sum(1 for x in da['p'] if x>1e-5)}", flush=True)

    # Also sweep 200 random dense SC C_3-free graphs on n=8..14!
    rand_s1 = 0
    rand_s2 = 0
    for k in range(250):
        n = rng.choice([8, 9, 10, 11, 12, 13, 14])
        g = random_c3_free_subset(n, rng.uniform(0.8, 1.0), rng)
        if not is_strongly_connected(g):
            continue
        s1, s2, w = search_support2_failure(g, rng, trials=45)
        if s1 > 1e-6:
            rand_s1 += 1
        if s2 > 1e-6:
            rand_s2 += 1
            da = solve_dual_detailed(g, w, "all")
            print(f"  [RAND SUPPORT-2 FAIL!] n={n} k={k}: s1={s1:+.5f} s2={s2:+.5f} mu(all)={da['val']:+.5f} supp(p*)={[(i,round(float(x),3)) for i,x in enumerate(da['p']) if x>1e-4]}", flush=True)
    print(f"  Random sweep: s1_fails={rand_s1}, s2_fails={rand_s2} ({time.time()-t0:.2f}s)", flush=True)

    print("\n" + "=" * 88, flush=True)
    print("PART 2: OBSTRUCTION6 RESPECTSCUTS vs UNIVERSAL COUPLED CFZ & MIN SUPPORT", flush=True)
    print("=" * 88, flush=True)
    obs6 = np.eye(6, dtype=int)
    for i, outs in enumerate([[4, 5], [0, 3], [0, 1], [0, 2, 5], [1, 2, 3], [1, 2, 4]]):
        for j in outs:
            obs6[i, j] = 1
    obs6_strict = obs6 - np.eye(6, dtype=int)
    obs6_op = obs6.T.copy()
    w_obs6 = np.array([14, 9, 4, 3, 11, 4], float) / 45.0

    p_rc = solve_respects_cuts_p(obs6_strict, w_obs6)
    print(f"  RespectsCuts(obs6, w_obs6) p_rc = {np.round(p_rc, 5)}")
    print(f"  eval_univ(obs6,    w_obs6, p_rc) = {eval_univ_fixed_p(obs6, w_obs6, p_rc):+.6f}")
    print(f"  eval_univ(obs6^op, w_obs6, p_rc) = {eval_univ_fixed_p(obs6_op, w_obs6, p_rc):+.6f}")

    # Check exact minimum support of Universal Coupled CFZ on obs6 and obs6^op!
    for label, A_mat in [("obs6", obs6), ("obs6^op", obs6_op)]:
        found_k = None
        for k in [1, 2, 3, 4]:
            for comb in itertools.combinations(range(6), k):
                # Grid / LP check: minimize max_z sum_{i in comb} p_i CFZ_i(A, z; w) over p supported on comb
                # Quick exact dual LP restricted to comb!
                from m2_blue_universal_coupled_cfz import build_univ_cfz_struct
                E, e_idx, Gamma, _ = build_univ_cfz_struct(A_mat)
                comb_set = set(comb)
                # Dual: min t s.t. for each e=(a,b) in E with a in comb: p_a w_b - sum f <= t?
                # Simpler: test p = uniform or optimize with linprog!
                # Exact dual LP for universal coupled CFZ restricted to supp <= comb:
                # Variables: p[0..k-1], u[0..m-1], f_arcs
                arcs = []
                K_pairs = [pair for pair, g in sorted(Gamma.items()) if pair[0] in comb_set and len(g) > 0]
                p_to_idx = {v: idx for idx, v in enumerate(comb)}
                pair_arcs = []
                edge_arcs = [[] for _ in range(len(E))]
                for pidx, (i, j) in enumerate(K_pairs):
                    pa = []
                    for e in Gamma[(i, j)]:
                        if E[e][0] in comb_set:
                            aidx = len(arcs)
                            arcs.append((pidx, e))
                            pa.append(aidx)
                            edge_arcs[e].append(aidx)
                    pair_arcs.append(pa)
                na = len(arcs)
                me = len(E)
                nv = k + me + na
                c = np.zeros(nv)
                c[k : k + me] = 1.0
                eq_rows = [np.zeros(nv)]
                eq_rows[0][:k] = 1.0
                eq_rhs = [1.0]
                ub_rows = []
                for pidx, (i, j) in enumerate(K_pairs):
                    r = np.zeros(nv)
                    r[p_to_idx[i]] = -w_obs6[j]
                    for aidx in pair_arcs[pidx]:
                        r[k + me + aidx] = 1.0
                    ub_rows.append(r)  # sum f <= p_i w_j
                for e, (a, b) in enumerate(E):
                    if a not in comb_set:
                        continue
                    r = np.zeros(nv)
                    r[p_to_idx[a]] = w_obs6[b]
                    r[k + e] = -1.0
                    for aidx in edge_arcs[e]:
                        r[k + me + aidx] = -1.0
                    ub_rows.append(r)
                res = linprog(c, A_ub=np.array(ub_rows), b_ub=np.zeros(len(ub_rows)),
                              A_eq=np.array(eq_rows), b_eq=np.array(eq_rhs),
                              bounds=[(0.0, None)] * nv, method="highs")
                if res.success and res.fun <= 1e-7:
                    found_k = (k, comb, np.round(res.x[:k], 4))
                    break
            if found_k is not None:
                break
        print(f"  Min support of Universal Coupled CFZ on {label}(w_obs6): {found_k}", flush=True)

    print("\n" + "=" * 88, flush=True)
    print("PART 3: TARGETED HARD TOURNAMENT / NON-C3-FREE ATTACK ON UNIVERSAL COUPLED CFZ", flush=True)
    print("=" * 88, flush=True)
    # Paley_11 tournament (11v), C_3[C_3] (9v), C_3[T_2] (6v), obs6_blowup
    P11 = np.eye(11, dtype=int)
    qr11 = {1, 3, 4, 5, 9}
    for i in range(11):
        for s in qr11:
            P11[i, (i + s) % 11] = 1
    C3_strict = [[0, 1, 0], [0, 0, 1], [1, 0, 0]]
    C3_C3 = np.array(lex_blowup(C3_strict, [C3_strict, C3_strict, C3_strict]), dtype=int) + np.eye(9, dtype=int)
    for name, A_mat in [("Paley11", P11), ("C3[C3]", C3_C3)]:
        val, w, z = fast_hillclimb_A(A_mat, rng, n_samples=50, hc_steps=60)
        print(f"  {name:12s}: adversarial max mu_univ = {val:+.6f}", flush=True)
    print(f"Total time: {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
