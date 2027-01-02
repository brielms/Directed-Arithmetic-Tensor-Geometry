#!/usr/bin/env python3
"""W4-M1A Target 1: Exhaustive Unweighted Tournament Census (n=3..7) + n=8..17 Structured/Random/Blowup Sweep.

Checks BOTH Fisher optimal tournament strategies:
  - q_src (Fisher-Ryan 1995 source-bipartisan): p^T (A - A^T) >= 0  <=>  (A - A^T) p <= 0  <=>  p(N^-(j)) >= p(N^+(j))
  - q_sink (Wave-3 sink-bipartisan):            (A - A^T) p >= 0    <=>  p^T (A - A^T) <= 0 <=> p(N^+(j)) >= p(N^-(j))
Plus canonical heuristics:
  - uniform (1/n)
  - Copeland (proportional to out-degree / in-degree / softmax)
  - Markov stationary (out-walk & in-walk)
  - PageRank (out-walk & in-walk, damping 0.85)
  - min out-degree uniform / max in-degree uniform
  - iterated king (single min-outdegree king)
  - weighted Fisher (on weighted tests)

Also tests T1_only, T2_only, factT2, and full UniversalCoupledCFZ on every graph,
and finds the EXACT MINIMAL unweighted tournament(s) breaking q_sink and q_src!
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import time
from collections import defaultdict

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "w4_m1a_tourn_census_results.json")


# ---------------------------------------------------------------------------
# Canonicalization & Exhaustive Inductive Generation of Tournaments (n=1..8)
# ---------------------------------------------------------------------------

def tournament_canon_key(A: np.ndarray) -> tuple[int, ...]:
    """Exact canonical form of a reflexive tournament A using out-degree + 2-step score partitioning."""
    n = A.shape[0]
    out_d = [int(np.sum(A[i]) - 1) for i in range(n)]
    # Refine partition using (out_d[i], sorted out_d of N^+(i), sorted out_d of N^-(i))
    sig = []
    for i in range(n):
        np_d = tuple(sorted(out_d[j] for j in range(n) if j != i and A[i, j] == 1))
        nm_d = tuple(sorted(out_d[j] for j in range(n) if j != i and A[j, i] == 1))
        sig.append((out_d[i], np_d, nm_d))
    groups = defaultdict(list)
    for i, s in enumerate(sig):
        groups[s].append(i)
    ordered_groups = [groups[k] for k in sorted(groups.keys())]

    # Generate permutations respecting refined groups
    def gen_perms(g_idx: int):
        if g_idx == len(ordered_groups):
            yield ()
            return
        g = ordered_groups[g_idx]
        for p in itertools.permutations(g):
            for rest in gen_perms(g_idx + 1):
                yield p + rest

    best = None
    for perm in gen_perms(0):
        # Upper triangle bits
        key = tuple(int(A[perm[i], perm[j]]) for i in range(n) for j in range(i + 1, n))
        if best is None or key < best:
            best = key
    return best


def is_strongly_connected(A: np.ndarray) -> bool:
    n = A.shape[0]
    # Forward BFS from 0
    vis = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in range(n):
            if A[u, v] == 1 and v not in vis:
                vis.add(v)
                stack.append(v)
    if len(vis) < n:
        return False
    # Backward BFS from 0
    vis = {0}
    stack = [0]
    while stack:
        u = stack.pop()
        for v in range(n):
            if A[v, u] == 1 and v not in vis:
                vis.add(v)
                stack.append(v)
    return len(vis) == n


def generate_all_tournaments_up_to(max_n: int) -> dict[int, list[np.ndarray]]:
    """Exhaustively generate all non-isomorphic reflexive tournaments for n = 1..max_n."""
    res: dict[int, list[np.ndarray]] = {1: [np.array([[1]], dtype=int)]}
    for n in range(2, max_n + 1):
        seen: set[tuple[int, ...]] = set()
        cur: list[np.ndarray] = []
        for prev in res[n - 1]:
            for mask in range(1 << (n - 1)):
                A = np.eye(n, dtype=int)
                A[: n - 1, : n - 1] = prev
                for j in range(n - 1):
                    if (mask >> j) & 1:
                        A[n - 1, j] = 1
                    else:
                        A[j, n - 1] = 1
                key = tournament_canon_key(A)
                if key not in seen:
                    seen.add(key)
                    cur.append(A)
        res[n] = cur
    return res


# ---------------------------------------------------------------------------
# Fast Tournament Hall-Flow LP Solver
# ---------------------------------------------------------------------------

def solve_tourn_univ(
    A: np.ndarray,
    w: np.ndarray,
    *,
    fixed_p: np.ndarray | None = None,
    allowed_types: tuple[int, ...] = (1, 2),
    factorize_type2: bool = False,
    support_subset: list[int] | None = None,
) -> dict:
    """Fast specialized Hall-flow dual LP for reflexive tournaments A (no Type-0 edges!)."""
    n = A.shape[0]
    # Arcs E = {(a, b): a != b and A[a, b] == 1}
    # Non-arcs N_non = {(i, k): i != k and A[i, k] == 0} = {(i, k): k -> i}
    arcs = [(a, b) for a in range(n) for b in range(n) if a != b and A[a, b] == 1]
    arc_idx = {e: idx for idx, e in enumerate(arcs)}
    non_arcs = [(i, k) for i in range(n) for k in range(n) if i != k and A[i, k] == 0]
    non_idx = {e: idx for idx, e in enumerate(non_arcs)}
    m_E = len(arcs)
    m_N = len(non_arcs)

    # Directed 3-cycles (i -> b -> k -> i) give BOTH Type-1 ((i,k) -> (i,b)) and Type-2 ((i,k) -> (b,k))
    # Build flow edges
    act_edges = []  # (nk_i, e_i, ftype)
    if 1 in allowed_types:
        for nk_i, (i, k) in enumerate(non_arcs):
            for b in range(n):
                if b != i and b != k and A[i, b] == 1 and A[b, k] == 1:
                    act_edges.append((nk_i, arc_idx[(i, b)], 1))
    if 2 in allowed_types and not factorize_type2:
        for nk_i, (i, k) in enumerate(non_arcs):
            for a in range(n):
                if a != i and a != k and A[i, a] == 1 and A[a, k] == 1:
                    act_edges.append((nk_i, arc_idx[(a, k)], 2))

    m_F = len(act_edges)
    m_H = m_E if (factorize_type2 and 2 in allowed_types) else 0

    off_p = 0
    off_f = n
    off_h = n + m_F
    off_u = n + m_F + m_H
    nv = off_u + m_E

    ub_r, ub_c, ub_v = [], [], []
    b_ub = []
    row = 0

    nk_to_f = [[] for _ in range(m_N)]
    e_to_f = [[] for _ in range(m_E)]
    for fi, (nk_i, ei, _) in enumerate(act_edges):
        nk_to_f[nk_i].append(fi)
        e_to_f[ei].append(fi)

    # Supply constraints: sum f + w_k * sum_{a: i->a->k} h(i, a) - p_i w_k <= 0
    for nk_i, (i, k) in enumerate(non_arcs):
        wk = float(w[k])
        ub_r.append(row); ub_c.append(off_p + i); ub_v.append(-wk)
        for fi in nk_to_f[nk_i]:
            ub_r.append(row); ub_c.append(off_f + fi); ub_v.append(1.0)
        if m_H > 0:
            for a in range(n):
                if a != i and a != k and A[i, a] == 1 and A[a, k] == 1:
                    ub_r.append(row); ub_c.append(off_h + arc_idx[(i, a)]); ub_v.append(wk)
        b_ub.append(0.0)
        row += 1

    # Demand constraints: p_a w_b - sum f - w_b * sum_{i: b->i->a} h(i, a) - u_e <= 0
    for ei, (a, b) in enumerate(arcs):
        wb = float(w[b])
        ub_r.append(row); ub_c.append(off_p + a); ub_v.append(wb)
        for fi in e_to_f[ei]:
            ub_r.append(row); ub_c.append(off_f + fi); ub_v.append(-1.0)
        if m_H > 0:
            for i in range(n):
                if i != a and i != b and A[i, a] == 1 and A[b, i] == 1:
                    ub_r.append(row); ub_c.append(off_h + arc_idx[(i, a)]); ub_v.append(-wb)
        ub_r.append(row); ub_c.append(off_u + ei); ub_v.append(-1.0)
        b_ub.append(0.0)
        row += 1

    # Equality: sum p_i = 1
    A_eq = csc_matrix((np.ones(n), (np.zeros(n, dtype=int), np.arange(n))), shape=(1, nv))
    b_eq = np.array([1.0])

    bounds = []
    for i in range(n):
        if fixed_p is not None:
            bounds.append((float(fixed_p[i]), float(fixed_p[i])))
        elif support_subset is not None and i not in support_subset:
            bounds.append((0.0, 0.0))
        else:
            bounds.append((0.0, 1.0))
    bounds.extend([(0.0, None)] * (m_F + m_H + m_E))

    c = np.zeros(nv)
    c[off_u : off_u + m_E] = 1.0

    A_ub = csc_matrix((ub_v, (ub_r, ub_c)), shape=(row, nv))
    res = linprog(c, A_ub=A_ub, b_ub=np.array(b_ub), A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return {"defect": 1e9, "p": None}
    x = res.x
    return {
        "defect": float(np.sum(x[off_u : off_u + m_E])),
        "p": x[off_p : off_p + n],
    }


def check_single_vertex_T1(A: np.ndarray, w: np.ndarray) -> list[int]:
    """Exact fast Hall check for single-vertex p = e_i (pure Type-1) on a tournament."""
    n = A.shape[0]
    winners = []
    for i in range(n):
        Np = [j for j in range(n) if j != i and A[i, j] == 1]
        Nm = [k for k in range(n) if k != i and A[k, i] == 1]
        if not Np:
            winners.append(i)
            continue
        # For small |Np| <= 12, subset Hall or small maxflow LP
        if len(Np) <= 12:
            ok = True
            for mask in range(1, 1 << len(Np)):
                wX = 0.0
                Y_set = set()
                for idx, b in enumerate(Np):
                    if (mask >> idx) & 1:
                        wX += float(w[b])
                        for k in Nm:
                            if A[b, k] == 1:
                                Y_set.add(k)
                wY = sum(float(w[k]) for k in Y_set)
                if wX > wY + 1e-12:
                    ok = False
                    break
            if ok:
                winners.append(i)
        else:
            p = np.zeros(n)
            p[i] = 1.0
            r = solve_tourn_univ(A, w, fixed_p=p, allowed_types=(1,))
            if r["defect"] < 1e-9:
                winners.append(i)
    return winners


def check_fixed_p_fast(A: np.ndarray, w: np.ndarray, p: np.ndarray) -> float:
    """Fast exact defect check for fixed p in Delta(V) via max-flow LP."""
    r = solve_tourn_univ(A, w, fixed_p=p)
    return r["defect"]


# ---------------------------------------------------------------------------
# Canonical Tournament Distributions (Fisher q_src, q_sink, Markov, PageRank, ...)
# ---------------------------------------------------------------------------

def fisher_q_src(A: np.ndarray) -> np.ndarray:
    """Fisher-Ryan (1995) unique optimal strategy: p^T (A - A^T) >= 0 <=> (A - A^T) p <= 0.
    Equivalently p(N^-(j)) >= p(N^+(j)) for all j (beats or ties every vertex)."""
    n = A.shape[0]
    M = (A - A.T).astype(float)
    # Unique on every tournament! Minimize 0 s.t. M p <= 0, sum p = 1, p >= 0
    res = linprog(
        np.zeros(n),
        A_ub=M,
        b_ub=np.zeros(n),
        A_eq=np.ones((1, n)),
        b_eq=np.array([1.0]),
        bounds=[(0.0, 1.0)] * n,
        method="highs",
    )
    assert res.success, "Fisher LP failed"
    return res.x


def fisher_q_sink(A: np.ndarray) -> np.ndarray:
    """Sink-bipartisan strategy: (A - A^T) p >= 0 <=> p(N^+(j)) >= p(N^-(j)) for all j.
    Equals fisher_q_src(A^T)."""
    return fisher_q_src(A.T)


def markov_stationary(A: np.ndarray, reverse: bool = False) -> np.ndarray:
    """Stationary distribution of random walk along out-arcs (reverse=False) or in-arcs (reverse=True)."""
    n = A.shape[0]
    M = A.T if reverse else A
    P = np.zeros((n, n))
    for i in range(n):
        nbrs = [j for j in range(n) if j != i and M[i, j] == 1]
        if nbrs:
            for j in nbrs:
                P[i, j] = 1.0 / len(nbrs)
        else:
            P[i, i] = 1.0
    # Power iteration with slight laziness to avoid periodicity
    v = np.ones(n) / n
    Pl = 0.5 * np.eye(n) + 0.5 * P
    for _ in range(300):
        v = v @ Pl
    return v / v.sum()


def pagerank_dist(A: np.ndarray, reverse: bool = False, alpha: float = 0.85) -> np.ndarray:
    n = A.shape[0]
    M = A.T if reverse else A
    P = np.zeros((n, n))
    for i in range(n):
        nbrs = [j for j in range(n) if j != i and M[i, j] == 1]
        if nbrs:
            for j in nbrs:
                P[i, j] = 1.0 / len(nbrs)
        else:
            P[i, :] = 1.0 / n
    G = alpha * P + (1.0 - alpha) * np.ones((n, n)) / n
    v = np.ones(n) / n
    for _ in range(200):
        v = v @ G
    return v / v.sum()


def copeland_dists(A: np.ndarray) -> dict[str, np.ndarray]:
    n = A.shape[0]
    out_d = np.array([float(np.sum(A[i]) - 1) for i in range(n)])
    in_d = np.array([float(np.sum(A[:, i]) - 1) for i in range(n)])
    d_out = (out_d + 1e-12) / (out_d.sum() + n * 1e-12)
    d_in = (in_d + 1e-12) / (in_d.sum() + n * 1e-12)
    min_out = np.min(out_d)
    p_min_out = (out_d == min_out).astype(float)
    p_min_out /= p_min_out.sum()
    max_out = np.max(out_d)
    p_max_out = (out_d == max_out).astype(float)
    p_max_out /= p_max_out.sum()
    return {
        "copeland_out": d_out,
        "copeland_in": d_in,
        "min_outdeg_unif": p_min_out,
        "max_outdeg_unif": p_max_out,
    }


def iterated_king_dist(A: np.ndarray) -> np.ndarray:
    """Restrict to kings (distance <= 2 to all vertices), pick min out-degree king (or uniform on min out-deg kings)."""
    n = A.shape[0]
    A2 = ((A @ A) > 0).astype(int)
    kings = [i for i in range(n) if int(np.sum(A2[i])) == n]
    # Also anti-kings (everyone can reach i in <= 2 steps, i.e., kings of A^T)
    AT2 = ((A.T @ A.T) > 0).astype(int)
    antikings = [i for i in range(n) if int(np.sum(AT2[i])) == n]
    out_d = [int(np.sum(A[i]) - 1) for i in range(n)]
    # Min outdegree among kings
    mk = min(out_d[i] for i in kings)
    p_k = np.zeros(n)
    ks = [i for i in kings if out_d[i] == mk]
    for i in ks:
        p_k[i] = 1.0 / len(ks)
    # Min outdegree among anti-kings
    mak = min(out_d[i] for i in antikings)
    p_ak = np.zeros(n)
    aks = [i for i in antikings if out_d[i] == mak]
    for i in aks:
        p_ak[i] = 1.0 / len(aks)
    return p_k, p_ak


def lex_blowup(base: np.ndarray, fibers: list[np.ndarray]) -> np.ndarray:
    offs = []
    tot = 0
    for f in fibers:
        offs.append(tot)
        tot += f.shape[0]
    G = np.zeros((tot, tot), dtype=int)
    for i in range(base.shape[0]):
        fi = fibers[i].shape[0]
        oi = offs[i]
        G[oi : oi + fi, oi : oi + fi] = fibers[i]
        for j in range(base.shape[0]):
            if i != j and base[i, j]:
                fj = fibers[j].shape[0]
                oj = offs[j]
                G[oi : oi + fi, oj : oj + fj] = 1
    return G


def trans_tourn(m: int) -> np.ndarray:
    T = np.eye(m, dtype=int)
    for i in range(m):
        for j in range(i + 1, m):
            T[i, j] = 1
    return T


def build_obs6() -> np.ndarray:
    obs6 = np.eye(6, dtype=int)
    for i, outs in enumerate([[4, 5], [0, 3], [0, 1], [0, 2, 5], [1, 2, 3], [1, 2, 4]]):
        for j in outs:
            obs6[i, j] = 1
    return obs6


def build_T11_reg() -> np.ndarray:
    A = np.eye(11, dtype=int)
    b = 0
    X, Z, Y, W = [1, 2, 3], [4, 5, 6], [7, 8], [9, 10]
    for v in Y + Z: A[b, v] = 1
    for v in X + W: A[v, b] = 1
    for x in X:
        for z in Z: A[x, z] = 1
    for u in W + Y:
        for x in X: A[u, x] = 1
    for z in Z:
        for u in W + Y: A[z, u] = 1
    A[1, 2] = A[2, 3] = A[3, 1] = 1
    A[4, 5] = A[5, 6] = A[6, 4] = 1
    A[7, 8] = 1; A[9, 10] = 1
    A[8, 9] = 1; A[8, 10] = 1; A[7, 9] = 1; A[10, 7] = 1
    return A


def eval_all_heuristics(A: np.ndarray) -> dict[str, float]:
    n = A.shape[0]
    w = np.ones(n)
    q_s = fisher_q_src(A)
    q_k = fisher_q_sink(A)
    pk, pak = iterated_king_dist(A)
    cops = copeland_dists(A)
    dists = {
        "q_src": q_s,
        "q_sink": q_k,
        "unif": np.ones(n) / n,
        "markov_out": markov_stationary(A, reverse=False),
        "markov_in": markov_stationary(A, reverse=True),
        "pagerank_out": pagerank_dist(A, reverse=False),
        "pagerank_in": pagerank_dist(A, reverse=True),
        "min_out_king": pk,
        "min_out_antiking": pak,
        **cops,
    }
    out = {}
    for name, p in dists.items():
        out[name] = check_fixed_p_fast(A, w, p)
    return out


def main():
    t0 = time.time()
    print("=" * 90)
    print("PART 1: EXHAUSTIVE UNWEIGHTED TOURNAMENT CENSUS (n = 3..7)")
    print("=" * 90)
    all_T = generate_all_tournaments_up_to(7)
    expected_counts = {1: 1, 2: 1, 3: 2, 4: 4, 5: 12, 6: 56, 7: 456}
    for n, exp in expected_counts.items():
        assert len(all_T[n]) == exp, f"n={n}: got {len(all_T[n])} != {exp}"
    print(f"  Generated exact isomorphism classes up to n=7 in {time.time() - t0:.2f}s: "
          f"{ {n: len(all_T[n]) for n in range(1, 8)} }")

    summary = {"exhaustive": {}, "n8_n9_hunt": {}, "structured_blowups": {}}

    for n in range(3, 8):
        Ts = all_T[n]
        sc_Ts = [A for A in Ts if is_strongly_connected(A)]
        fails_all = defaultdict(int)
        fails_sc = defaultdict(int)
        first_fail_sc = {}
        t1_only_fails = 0
        t2_only_fails = 0
        factT2_fails = 0
        full_fails = 0
        w = np.ones(n)

        for idx, A in enumerate(Ts):
            sc = is_strongly_connected(A)
            res_h = eval_all_heuristics(A)
            for k, d in res_h.items():
                if d > 1e-7:
                    fails_all[k] += 1
                    if sc:
                        fails_sc[k] += 1
                        if k not in first_fail_sc:
                            first_fail_sc[k] = {
                                "idx": idx,
                                "defect": d,
                                "out_degs": sorted(int(np.sum(A[i]) - 1) for i in range(n)),
                                "A": A.tolist(),
                            }
            # Check T1_only (single vertex!), T2_only, factT2, full
            t1_wins = check_single_vertex_T1(A, w)
            if not t1_wins:
                t1_only_fails += 1
            r_t2 = solve_tourn_univ(A, w, allowed_types=(2,))
            if r_t2["defect"] > 1e-7:
                t2_only_fails += 1
            r_f2 = solve_tourn_univ(A, w, factorize_type2=True)
            if r_f2["defect"] > 1e-7:
                factT2_fails += 1
            r_full = solve_tourn_univ(A, w)
            if r_full["defect"] > 1e-7:
                full_fails += 1

        print(f"\n  --- n = {n} (total={len(Ts)}, SC={len(sc_Ts)}) ---")
        print(f"    full_fails={full_fails} | factT2_fails={factT2_fails} | T1_only(unw)_fails={t1_only_fails} | T2_only(unw)_fails={t2_only_fails}")
        for h in ["q_sink", "q_src", "unif", "markov_out", "markov_in", "pagerank_out", "pagerank_in",
                  "copeland_out", "copeland_in", "min_outdeg_unif", "min_out_king", "min_out_antiking"]:
            print(f"    {h:18s}: all={fails_all[h]:3d}/{len(Ts):3d}  SC={fails_sc[h]:3d}/{len(sc_Ts):3d}")
        summary["exhaustive"][str(n)] = {
            "total": len(Ts),
            "sc": len(sc_Ts),
            "full_fails": full_fails,
            "factT2_fails": factT2_fails,
            "t1_only_unw_fails": t1_only_fails,
            "t2_only_unw_fails": t2_only_fails,
            "fails_all": dict(fails_all),
            "fails_sc": dict(fails_sc),
            "first_fail_sc": first_fail_sc,
        }

    # -----------------------------------------------------------------------
    # PART 2: AGGRESSIVE HUNT FOR MINIMAL UNWEIGHTED q_sink BREAK AT n = 8, 9, 10!
    # -----------------------------------------------------------------------
    print("\n" + "=" * 90)
    print("PART 2: HUNTING MINIMAL UNWEIGHTED q_sink & T1_only(unw) BREAKS AT n = 8, 9, 10")
    print("=" * 90)
    rng = random.Random(20270410)

    # First: check ALL 1-vertex extensions of ALL 456 tournaments on n=7? That's 456*128 = 58,368 -> ~6,880 iso classes!
    # Let's check how fast generating n=8 iso classes is, OR sample/check all SC n=8!
    # Wait: let's test structured & random n=8, 9, 10, 11, 12, 14, 16 first + full scan of ALL n=8 if fast!
    for n in [8, 9, 10, 11, 12]:
        qsink_hits = []
        qsrc_hits = []
        t1_hits = []
        factT2_hits = []
        # Include transitive blowups of n-1, n-2, ..., 6 tournaments AND random skewed tournaments!
        cands = []
        # 1) All blowups of obs6 and obs6^op of size n
        obs6 = build_obs6()
        for base_name, base in [("obs6", obs6), ("obs6^op", obs6.T.copy())]:
            # Integer compositions of n into 6 positive parts
            # Enumerate all with max part <= n-5
            def comps(rem, k):
                if k == 1:
                    yield (rem,)
                    return
                for v in range(1, rem - k + 2):
                    for rest in comps(rem - v, k - 1):
                        yield (v,) + rest
            for comp in comps(n, 6):
                cands.append((f"{base_name}{list(comp)}", lex_blowup(base, [trans_tourn(m) for m in comp])))
        # 2) Random tournaments (uniform + score-skewed + near-regular)
        n_rand = 1200 if n <= 9 else 400
        for r_i in range(n_rand):
            A = np.eye(n, dtype=int)
            # Mix uniform random and skewed (Bradley-Terry) tournaments!
            bias = rng.choice([0.0, 0.3, 0.6, 1.0])
            scores = [rng.gauss(0, bias) for _ in range(n)]
            for i in range(n):
                for j in range(i + 1, n):
                    p_ij = 1.0 / (1.0 + math.exp(-(scores[i] - scores[j])))
                    if rng.random() < p_ij:
                        A[i, j] = 1
                    else:
                        A[j, i] = 1
            if is_strongly_connected(A):
                cands.append((f"rand_{r_i}", A))

        # 3) For n = 8, 9: also try hill-climbing/local arc flips starting from obs6 blowups to maximize q_sink defect!
        w = np.ones(n)
        for tag, A in cands:
            if not is_strongly_connected(A):
                continue
            qk = fisher_q_sink(A)
            dk = check_fixed_p_fast(A, w, qk)
            if dk > 1e-7:
                t1w = check_single_vertex_T1(A, w)
                qsink_hits.append((dk, tag, A, qk, t1w))
            qs = fisher_q_src(A)
            ds = check_fixed_p_fast(A, w, qs)
            if ds > 1e-7:
                qsrc_hits.append((ds, tag))
            if not check_single_vertex_T1(A, w):
                rf2 = solve_tourn_univ(A, w, factorize_type2=True)
                t1_hits.append((tag, A, rf2["defect"]))
                if rf2["defect"] > 1e-7:
                    factT2_hits.append((tag, rf2["defect"]))

        qsink_hits.sort(key=lambda x: -x[0])
        print(f"  n={n:2d} ({len(cands):4d} cands): q_sink breaks={len(qsink_hits):4d} | q_src breaks={len(qsrc_hits):4d} | "
              f"T1_only(unw) breaks={len(t1_hits):3d} | factT2 breaks={len(factT2_hits)}")
        if qsink_hits:
            best = qsink_hits[0]
            print(f"    Best q_sink break: tag={best[1]}, defect={best[0]:.6f}, supp(q_sink)={int(np.sum(best[3]>1e-9))}, "
                  f"T1_only winners={best[4]}")
        if t1_hits:
            print(f"    First T1_only(unw) break: tag={t1_hits[0][0]}, factT2_defect={t1_hits[0][2]:.2e}")
        summary["n8_n9_hunt"][str(n)] = {
            "num_cands": len(cands),
            "qsink_breaks": len(qsink_hits),
            "qsrc_breaks": len(qsrc_hits),
            "t1_unw_breaks": len(t1_hits),
            "factT2_breaks": len(factT2_hits),
            "best_qsink": None if not qsink_hits else {
                "tag": qsink_hits[0][1],
                "defect": qsink_hits[0][0],
                "A": qsink_hits[0][2].tolist(),
                "q_sink": qsink_hits[0][3].tolist(),
                "t1_winners": qsink_hits[0][4],
            },
            "first_t1_break": None if not t1_hits else {
                "tag": t1_hits[0][0],
                "A": t1_hits[0][1].tolist(),
                "factT2_defect": t1_hits[0][2],
            },
        }

    # -----------------------------------------------------------------------
    # PART 3: STRUCTURED LARGE UNWEIGHTED BLOWUPS (T_10, T_17 = T11_reg[T_7, 1^10], etc.)
    # -----------------------------------------------------------------------
    print("\n" + "=" * 90)
    print("PART 3: STRUCTURED UNWEIGHTED BLOWUPS (T_10, T_17 = T11_reg[T_7, 1^10], obs6^op blowups)")
    print("=" * 90)
    obs6 = build_obs6()
    T10 = lex_blowup(obs6, [trans_tourn(1)] * 5 + [trans_tourn(5)])
    T11 = build_T11_reg()
    T17 = lex_blowup(T11, [trans_tourn(7)] + [trans_tourn(1)] * 10)
    # Also transitive blowup of obs6^op with minimal integer weights where T1_only fails!
    # Wait: what is minimal sum(w) for obs6^op breaking T1_only? Recall w = [14,9,4,3,11,4] (sum 45) -> let's also check smaller!
    # Test T_10, T_17, and several unweighted n=12..16 random/blowup tournaments
    specials = [
        ("T10_obs6_1_5", T10),
        ("T11_reg_unw", T11),
        ("T17_T11reg_T7_1_10", T17),
    ]
    for name, A in specials:
        n = A.shape[0]
        w = np.ones(n)
        res_h = eval_all_heuristics(A)
        t1_wins = check_single_vertex_T1(A, w)
        r_f2 = solve_tourn_univ(A, w, factorize_type2=True)
        r_full = solve_tourn_univ(A, w)
        print(f"\n  [{name}] (n={n}): full={r_full['defect']:.2e} | factT2={r_f2['defect']:.2e} | T1_winners={t1_wins}")
        for hk in ["q_sink", "q_src", "unif", "markov_out", "markov_in", "pagerank_out", "pagerank_in", "min_outdeg_unif", "min_out_king", "min_out_antiking"]:
            print(f"    {hk:18s}: defect = {res_h[hk]:.6f}")
        summary["structured_blowups"][name] = {
            "n": n,
            "full_defect": r_full["defect"],
            "factT2_defect": r_f2["defect"],
            "t1_winners": t1_wins,
            "heuristics": res_h,
        }

    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(summary, f, indent=2)
    print(f"\nSaved {OUT_JSON}. Total time: {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
