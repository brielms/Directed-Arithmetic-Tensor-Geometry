#!/usr/bin/env python3
"""Mission 2 Discovery Script: Exact LP + Adversarial Weight Crucible for Eq. (12) Statement (M).

Tests whether there exists any finite C_3-free reflexive digraph A, positive vertex weights w > 0,
and fractional z in [0, 1]^S such that:
    payoff_i(z) = w(N_i) - w(S_i) + sum_{j in S_i} w_j z_{i,j} - sum_{k in T_i} w_k max_{e in Gamma_{i,k}} z_e > 0
for ALL i in V.
"""

from __future__ import annotations

import itertools
import json
import math
import random
import sys
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog


def is_c3_free(adj: list[list[int]]) -> bool:
    """adj is strict loopless adjacency matrix (0/1). Check no digons and no directed 3-cycles."""
    n = len(adj)
    for i in range(n):
        if adj[i][i]:
            return False
        for j in range(n):
            if adj[i][j] and adj[j][i]:
                return False
    # Check A^2 cap A^T = empty
    for i in range(n):
        for j in range(n):
            if adj[i][j]:
                for k in range(n):
                    if adj[j][k] and adj[k][i]:
                        return False
    return True


def build_shells(adj: list[list[int]]):
    """Return N, S, T, S_edges, edge_idx, Gamma for strict C_3-free adjacency matrix adj."""
    n = len(adj)
    N = [set() for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if adj[i][j]:
                N[i].add(j)
    S = [set() for _ in range(n)]
    for i in range(n):
        s2 = set()
        for u in N[i]:
            s2.update(N[u])
        s2.discard(i)
        s2.difference_update(N[i])
        S[i] = s2
    T = [set() for _ in range(n)]
    for i in range(n):
        s3 = set()
        for u in S[i]:
            s3.update(N[u])
        s3.discard(i)
        s3.difference_update(N[i])
        s3.difference_update(S[i])
        T[i] = s3

    S_edges = []
    edge_idx = {}
    for i in range(n):
        for j in sorted(S[i]):
            edge_idx[(i, j)] = len(S_edges)
            S_edges.append((i, j))

    Gamma = {}
    for i in range(n):
        for k in sorted(T[i]):
            g = []
            for j in sorted(S[i]):
                if k in N[j]:
                    g.append(edge_idx[(i, j)])
            for j in sorted(N[i]):
                if k in S[j]:
                    g.append(edge_idx[(j, k)])
            assert len(g) >= 2, f"Expected |Gamma_{i},{k}| >= 2, got {len(g)}"
            Gamma[(i, k)] = g

    return N, S, T, S_edges, edge_idx, Gamma


def solve_z_given_w(n: int, N, S, T, S_edges, edge_idx, Gamma, w: np.ndarray):
    """Maximize t = min_i payoff_i(z; w) over z in [0, 1]^S.
    Returns (t_val, z_opt, dual_p) or (None, None, None) on failure.
    """
    m = len(S_edges)
    T_pairs = sorted(Gamma.keys())
    nt = len(T_pairs)
    t_idx = {pair: idx for idx, pair in enumerate(T_pairs)}

    # Variables: [t, z_0..z_{m-1}, y_0..y_{nt-1}]
    num_vars = 1 + m + nt
    c = np.zeros(num_vars)
    c[0] = -1.0  # maximize t

    # Constraints:
    # 1) Row constraints (n): t - sum_{j in S_i} w_j z_{ij} + sum_{k in T_i} w_k y_{ik} <= w(N_i) - w(S_i)
    # 2) Epigraph constraints: z_e - y_{ik} <= 0 for each (i,k) and e in Gamma[(i,k)]
    num_epi = sum(len(g) for g in Gamma.values())
    A_ub = np.zeros((n + num_epi, num_vars))
    b_ub = np.zeros(n + num_epi)

    for i in range(n):
        A_ub[i, 0] = 1.0
        for j in S[i]:
            A_ub[i, 1 + edge_idx[(i, j)]] = -w[j]
        for k in T[i]:
            A_ub[i, 1 + m + t_idx[(i, k)]] = w[k]
        b_ub[i] = sum(w[j] for j in N[i]) - sum(w[j] for j in S[i])

    row = n
    for pair in T_pairs:
        yi = 1 + m + t_idx[pair]
        for e in Gamma[pair]:
            A_ub[row, 1 + e] = 1.0
            A_ub[row, yi] = -1.0
            row += 1

    bounds = [(None, None)] + [(0.0, 1.0)] * m + [(0.0, 1.0)] * nt
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        return None, None, None
    t_val = float(res.x[0])
    z_opt = res.x[1 : 1 + m]
    # Dual multipliers for row constraints (marginals in scipy highs are <= 0 for <= constraints with min)
    dual_p = -res.ineqlin.marginals[:n] if res.ineqlin is not None else None
    return t_val, z_opt, dual_p


def solve_w_given_z(n: int, N, S, T, S_edges, edge_idx, Gamma, z: np.ndarray, eps_w: float = 1e-6):
    """Maximize t = min_i payoff_i(z; w) over w >= eps_w, sum w_i = 1."""
    # C[i, j] = coefficient of w_j in payoff_i(z; w)
    C = np.zeros((n, n))
    for i in range(n):
        for j in N[i]:
            C[i, j] = 1.0
        for j in S[i]:
            C[i, j] = z[edge_idx[(i, j)]] - 1.0
        for k in T[i]:
            mx = max(z[e] for e in Gamma[(i, k)])
            C[i, k] = -mx

    # Variables: [t, w_0..w_{n-1}]
    # Constraints: t - sum_j C[i,j] w_j <= 0
    # Equality: sum_j w_j = 1
    c = np.zeros(1 + n)
    c[0] = -1.0
    A_ub = np.zeros((n, 1 + n))
    A_ub[:, 0] = 1.0
    A_ub[:, 1:] = -C
    b_ub = np.zeros(n)
    A_eq = np.zeros((1, 1 + n))
    A_eq[0, 1:] = 1.0
    b_eq = np.array([1.0])
    bounds = [(None, None)] + [(eps_w, 1.0)] * n
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return None, None
    return float(res.x[0]), res.x[1:]


def exact_verify_payoff(adj, w_frac: list[Fraction], z_frac: list[Fraction]):
    """Exact Fraction verification of min_i payoff_i(z; w)."""
    n = len(adj)
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    assert all(w > 0 for w in w_frac), "Weights must be strictly positive"
    assert all(Fraction(0) <= zv <= Fraction(1) for zv in z_frac), "z must be in [0, 1]"
    payoffs = []
    for i in range(n):
        val = sum((w_frac[j] for j in N[i]), Fraction(0)) - sum((w_frac[j] for j in S[i]), Fraction(0))
        val += sum((w_frac[j] * z_frac[edge_idx[(i, j)]] for j in S[i]), Fraction(0))
        for k in T[i]:
            mx = max(z_frac[e] for e in Gamma[(i, k)])
            val -= w_frac[k] * mx
        payoffs.append(val)
    return min(payoffs), payoffs


def adversarial_search_graph(adj, rng: random.Random, restarts: int = 12, max_iter: int = 15):
    """Run alternating LP + random restarts to maximize mu(A, w) over w > 0, z in [0, 1]^S."""
    n = len(adj)
    N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
    m = len(S_edges)
    if m == 0:
        return -1e9, None, None, None

    best_t = -1e9
    best_w = None
    best_z = None
    best_p = None

    # Always test unit weights first
    w_inits = [np.ones(n) / n]
    # Add z-init restarts (uniform, near-1/2, half-integral, binary-perturbed)
    for r in range(restarts):
        if r % 3 == 0:
            w0 = np.array([math.exp(rng.uniform(-2.0, 2.0)) for _ in range(n)])
            w0 /= w0.sum()
            w_inits.append(w0)
        else:
            if r % 3 == 1:
                z0 = np.array([rng.choice([0.0, 0.5, 1.0]) for _ in range(m)])
            else:
                z0 = np.array([rng.random() for _ in range(m)])
            t0, w0 = solve_w_given_z(n, N, S, T, S_edges, edge_idx, Gamma, z0, eps_w=1e-5)
            if w0 is not None:
                if t0 > best_t:
                    best_t, best_w, best_z = t0, w0.copy(), z0.copy()
                w_inits.append(w0)

    for w0 in w_inits:
        w = w0.copy()
        prev_t = -1e9
        for _ in range(max_iter):
            t_z, z, p = solve_z_given_w(n, N, S, T, S_edges, edge_idx, Gamma, w)
            if t_z is None:
                break
            if t_z > best_t:
                best_t, best_w, best_z, best_p = t_z, w.copy(), z.copy(), (None if p is None else p.copy())
            if t_z > 1e-6:
                return best_t, best_w, best_z, best_p
            t_w, w_new = solve_w_given_z(n, N, S, T, S_edges, edge_idx, Gamma, z, eps_w=1e-5)
            if t_w is None:
                break
            if t_w > best_t:
                best_t, best_w, best_z = t_w, w_new.copy(), z.copy()
            if t_w > 1e-6:
                return best_t, best_w, best_z, best_p
            if t_w <= prev_t + 1e-9:
                break
            prev_t = t_w
            w = w_new

    return best_t, best_w, best_z, best_p


def try_rationalize_counterexample(adj, w_arr, z_arr, max_denom: int = 10000):
    """Attempt exact Fraction verification from floating-point LP solution."""
    for den in [12, 60, 120, 1000, max_denom]:
        w_f = [max(Fraction(1, den * 10), Fraction(float(x)).limit_denominator(den)) for x in w_arr]
        z_f = [min(Fraction(1), max(Fraction(0), Fraction(float(x)).limit_denominator(den))) for x in z_arr]
        mn, pays = exact_verify_payoff(adj, w_f, z_f)
        if mn > 0:
            return mn, w_f, z_f, pays
    return None


def circulant(n: int, steps: list[int]) -> list[list[int]]:
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in steps:
            adj[i][(i + s) % n] = 1
    return adj


def lex_blowup(base, fibers):
    """Lexicographic blowup: replace vertex i of base with digraph fibers[i]."""
    offsets = []
    tot = 0
    for f in fibers:
        offsets.append(tot)
        tot += len(f)
    adj = [[0] * tot for _ in range(tot)]
    nb = len(base)
    for i in range(nb):
        fi = len(fibers[i])
        oi = offsets[i]
        for a in range(fi):
            for b in range(fi):
                if fibers[i][a][b]:
                    adj[oi + a][oi + b] = 1
        for j in range(nb):
            if base[i][j]:
                fj = len(fibers[j])
                oj = offsets[j]
                for a in range(fi):
                    for b in range(fj):
                        adj[oi + a][oj + b] = 1
    return adj


def random_maximal_c3_free(n: int, rng: random.Random) -> list[list[int]]:
    """Build a random maximal C_3-free oriented graph on n vertices."""
    adj = [[0] * n for _ in range(n)]
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    rng.shuffle(pairs)
    for u, v in pairs:
        if adj[v][u]:
            continue
        # Check if adding u -> v creates a directed 3-cycle (i.e. path v -> w -> u)
        bad = False
        for w in range(n):
            if adj[v][w] and adj[w][u]:
                bad = True
                break
        if not bad:
            adj[u][v] = 1
    return adj


def random_c3_free_subset(n: int, p_keep: float, rng: random.Random) -> list[list[int]]:
    adj = random_maximal_c3_free(n, rng)
    for i in range(n):
        for j in range(n):
            if adj[i][j] and rng.random() > p_keep:
                adj[i][j] = 0
    return adj


def is_strongly_connected(adj: list[list[int]]) -> bool:
    n = len(adj)
    for s in range(n):
        seen = {s}
        q = [s]
        while q:
            u = q.pop()
            for v in range(n):
                if adj[u][v] and v not in seen:
                    seen.add(v)
                    q.append(v)
        if len(seen) < n:
            return False
    return True


def enumerate_c3_free_n(n: int, min_outdeg: int = 1):
    """Generate all C_3-free oriented graphs on n vertices with min outdeg >= min_outdeg (up to vertex-0 symmetries)."""
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    m = len(pairs)
    # Recursive backtracking over unordered pairs: 0=none, 1=i->j, 2=j->i
    adj = [[0] * n for _ in range(n)]
    out_cnt = [0] * n
    rem_deg = [n - 1] * n
    results = []

    def backtrack(idx: int):
        if idx == m:
            if all(out_cnt[v] >= min_outdeg for v in range(n)):
                results.append([row[:] for row in adj])
            return
        u, v = pairs[idx]
        rem_deg[u] -= 1
        rem_deg[v] -= 1

        # Option 1: u -> v (only if no v -> w -> u)
        ok1 = True
        for w in range(n):
            if adj[v][w] and adj[w][u]:
                ok1 = False
                break
        if ok1:
            adj[u][v] = 1
            out_cnt[u] += 1
            if out_cnt[v] + rem_deg[v] >= min_outdeg:
                backtrack(idx + 1)
            out_cnt[u] -= 1
            adj[u][v] = 0

        # Option 2: v -> u (only if no u -> w -> v)
        ok2 = True
        for w in range(n):
            if adj[u][w] and adj[w][v]:
                ok2 = False
                break
        if ok2:
            adj[v][u] = 1
            out_cnt[v] += 1
            if out_cnt[u] + rem_deg[u] >= min_outdeg:
                backtrack(idx + 1)
            out_cnt[v] -= 1
            adj[v][u] = 0

        # Option 0: no edge
        if out_cnt[u] + rem_deg[u] >= min_outdeg and out_cnt[v] + rem_deg[v] >= min_outdeg:
            backtrack(idx + 1)

        rem_deg[u] += 1
        rem_deg[v] += 1

    backtrack(0)
    return results


def main():
    t_start = time.time()
    rng = random.Random(20270101)
    hits = []

    print("=" * 78)
    print("MISSION 2: FRACTIONAL ADAPTIVE-B MINIMAX CRUCIBLE (EQ. 12, STATEMENT M)")
    print("=" * 78)

    # 1. Structured family benchmark first!
    structured = []
    structured.append(("C4", circulant(4, [1])))
    structured.append(("C5", circulant(5, [1])))
    structured.append(("Circ7(1,2)", circulant(7, [1, 2])))
    structured.append(("Circ10(1,2,3)", circulant(10, [1, 2, 3])))
    structured.append(("Circ13(1,2,3,4)", circulant(13, [1, 2, 3, 4])))
    # N_d = C_{3d+2}(1..d-1, d+1)
    for d in [2, 3, 4, 5]:
        steps = list(range(1, d)) + [d + 1]
        g = circulant(3 * d + 2, steps)
        assert is_c3_free(g), f"N_{d} not C3-free"
        structured.append((f"N_{d}=Circ{3*d+2}", g))
    # C_{3d+4} with S_0 = [0, d+1] \ {1} -> strict steps [2..d+1]
    for d in [2, 3, 4, 5]:
        steps = list(range(2, d + 2))
        g = circulant(3 * d + 4, steps)
        if is_c3_free(g):
            structured.append((f"C_{3*d+4}_shift", g))
    # Blowups
    c4 = circulant(4, [1])
    c5 = circulant(5, [1])
    t2 = [[0, 1], [0, 0]]
    i2 = [[0, 0], [0, 0]]
    structured.append(("C4[T2]", lex_blowup(c4, [t2, t2, t2, t2])))
    structured.append(("C4[C4]", lex_blowup(c4, [c4, c4, c4, c4])))
    structured.append(("C5[T2]", lex_blowup(c5, [t2, t2, t2, t2, t2])))
    structured.append(("Circ7[T2,1..]", lex_blowup(circulant(7, [1, 2]), [t2] + [[[0]]] * 6)))
    # 6-vertex §7 obstruction graph (strict arcs)
    g6_obs = [[0] * 6 for _ in range(6)]
    for i, row in enumerate([[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]):
        for j in row:
            if j != i:
                g6_obs[i][j] = 1
    assert is_c3_free(g6_obs)
    structured.append(("Obs6_sec7", g6_obs))

    print("\n--- PHASE 1: Structured Families ---")
    for name, adj in structured:
        assert is_c3_free(adj), f"{name} failed C3-free"
        t_val, w_opt, z_opt, p_opt = adversarial_search_graph(adj, rng, restarts=20, max_iter=20)
        # Also test unit weights explicitly
        N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
        t_unit, z_unit, p_unit = solve_z_given_w(len(adj), N, S, T, S_edges, edge_idx, Gamma, np.ones(len(adj)) / len(adj))
        print(f"  {name:18s} (n={len(adj):2d}, |S|={len(S_edges):3d}): unit_mu={t_unit:+.6f}  adv_mu={t_val:+.6f}")
        if t_val > 1e-6:
            rat = try_rationalize_counterexample(adj, w_opt, z_opt)
            print(f"    *** HIT! exact_rational_verified={rat is not None} ***")
            if rat is not None:
                mn, wf, zf, pays = rat
                print(f"    min_payoff = {mn} ({float(mn):.6e})")
                hits.append((name, adj, wf, zf, mn, pays))

    # 2. Exhaustive n=4, 5 (and broad n=6..16)
    print("\n--- PHASE 2: Exhaustive n=4, 5 and Dense Random n=6..16 ---")
    for n in [4, 5]:
        graphs = enumerate_c3_free_n(n, min_outdeg=1)
        max_mu_n = -1e9
        tested = 0
        # Deduplicate roughly by (outdeg_sorted, indeg_sorted, edge_count) is not exact, so test all for n=4 and SC/all for n=5!
        print(f"  n={n}: total min_outdeg>=1 C3-free labeled graphs = {len(graphs)}")
        # Filter to canonical-ish subset or test all SC + sample for speed
        sc_graphs = [g for g in graphs if is_strongly_connected(g)]
        print(f"  n={n}: strongly connected = {len(sc_graphs)}")
        pool = graphs if n == 4 else sc_graphs
        for adj in pool:
            tested += 1
            t_val, w_opt, z_opt, p_opt = adversarial_search_graph(adj, rng, restarts=8, max_iter=10)
            if t_val > max_mu_n:
                max_mu_n = t_val
            if t_val > 1e-6:
                rat = try_rationalize_counterexample(adj, w_opt, z_opt)
                if rat is not None:
                    mn, wf, zf, pays = rat
                    print(f"  *** HIT at n={n}! min_payoff={mn} ***")
                    hits.append((f"exh_n{n}_{tested}", adj, wf, zf, mn, pays))
                    break
        print(f"  n={n}: tested={tested}, max_mu={max_mu_n:+.6e}")

    # Phase 3: Large random adversarial sweep n = 6..16 (both maximal and thinned, SC and non-SC)
    print("\n--- PHASE 3: Adversarial Random Sweep n=6..16 ---")
    for n, trials in [(6, 400), (7, 400), (8, 350), (9, 300), (10, 250), (11, 200), (12, 150), (14, 80), (16, 50)]:
        max_mu_n = -1e9
        found_hit = None
        for k in range(trials):
            p_keep = 1.0 if (k % 3 == 0) else rng.uniform(0.55, 0.95)
            adj = random_c3_free_subset(n, p_keep, rng)
            t_val, w_opt, z_opt, p_opt = adversarial_search_graph(adj, rng, restarts=10, max_iter=12)
            if t_val > max_mu_n:
                max_mu_n = t_val
            if t_val > 1e-6:
                rat = try_rationalize_counterexample(adj, w_opt, z_opt)
                if rat is not None:
                    mn, wf, zf, pays = rat
                    found_hit = (f"rand_n{n}_k{k}", adj, wf, zf, mn, pays)
                    hits.append(found_hit)
                    print(f"  *** HIT at n={n} (trial {k})! min_payoff={mn} ({float(mn):.6e}) ***")
                    break
        print(f"  n={n:2d}: trials={trials:3d}, max_mu={max_mu_n:+.6e}, hit={found_hit is not None}")
        if hits and n >= 8:
            # Keep searching smaller n first, stop huge sweep if we already have small counterexamples
            pass

    print(f"\nTotal exact-verified hits: {len(hits)} (elapsed {time.time() - t_start:.1f}s)")
    if hits:
        # Sort by smallest n
        hits.sort(key=lambda x: len(x[1]))
        name, adj, wf, zf, mn, pays = hits[0]
        print(f"\nSMALLEST COUNTEREXAMPLE: {name}, n={len(adj)}, min_payoff={mn}")
        print("  adj =", adj)
        print("  w   =", [str(x) for x in wf])
        N, S, T, S_edges, edge_idx, Gamma = build_shells(adj)
        print("  z (non-integer or nonzero):")
        for idx, (u, v) in enumerate(S_edges):
            if zf[idx] != 0:
                print(f"    ({u},{v}): {zf[idx]}")
        print("  payoffs =", [str(x) for x in pays])
        out_path = "cloud_ch_closure/scripts/mission2_hits.json"
        with open(out_path, "w") as f:
            json.dump(
                [
                    {
                        "name": h[0],
                        "n": len(h[1]),
                        "adj": h[1],
                        "w": [str(x) for x in h[2]],
                        "z": [str(x) for x in h[3]],
                        "min_payoff": str(h[4]),
                        "payoffs": [str(x) for x in h[5]],
                    }
                    for h in hits[:10]
                ],
                f,
                indent=2,
            )
        print(f"Saved hits to {out_path}")


if __name__ == "__main__":
    main()
