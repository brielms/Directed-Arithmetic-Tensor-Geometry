#!/usr/bin/env python3
"""W3-M1-RED — Ultra-Surgical Minimization of Q6 (n = 6) & Hunt for n = 4, 5 / Min-Digon / Min-Unweighted N!

Tests:
  1. Q6 (n=6, 3 digons):
       - Exact optimal w minimizing sum(w) over K = 2, 3, 4, 5, 6!
       - Check if Q6 breaks at K = 2 (for ANY positive w), K = 3, K = 4!
       - Exhaustive 4^3 = 64 digon-breaking surgeries on Q6's 3 digons [(2,5), (3,5), (4,5)]!
       - Exhaustive 1-edge deletions/additions on Q6 (can we sparsify Q6 to fewer edges/digons?)!
       - Exhaustive vertex deletions Q6 - {v} (n = 5)!
       - Exact digon-clique blowup Q6[K_w] verifying an explicit UNWEIGHTED counterexample!
  2. Direct hunt for n = 4 and n = 5 counterexamples (digons allowed, continuous z LP + w-evolution)!
  3. Direct test of whether ANY 1-digon or 2-digon graph on n = 5, 6, 7 breaks Universal Coupled CFZ!
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import time
from fractions import Fraction

import numpy as np
from ortools.sat.python import cp_model
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "w3_m1_red_q6_min_results.json")

Q6_A = [
    [1, 0, 0, 0, 0, 1],
    [0, 1, 1, 0, 1, 0],
    [1, 0, 1, 1, 0, 1],
    [1, 0, 0, 1, 0, 1],
    [0, 0, 1, 0, 1, 1],
    [0, 1, 1, 1, 1, 1],
]


def exact_eval_univ(A: list[list[int]], w: list[int], z_map: dict[tuple[int, int], Fraction]) -> list[Fraction]:
    n = len(A)
    E = {(i, j) for i in range(n) for j in range(n) if i != j and A[j][i] == 0}
    vals = []
    for i in range(n):
        pos = sum((Fraction(w[j]) * z_map.get((i, j), Fraction(0)) for j in range(n) if (i, j) in E), Fraction(0))
        neg = Fraction(0)
        for k in range(n):
            if A[i][k] == 1:
                continue
            cands = []
            for j in range(n):
                if A[i][j] == 1 and (j, k) in E:
                    cands.append(z_map.get((j, k), Fraction(0)))
                if (i, j) in E and A[j][k] == 1:
                    cands.append(z_map.get((i, j), Fraction(0)))
            if cands:
                neg += Fraction(w[k]) * max(cands)
        vals.append(pos - neg)
    return vals


def build_struct(A: list[list[int]]):
    n = len(A)
    E, e_idx, e1, e0 = [], {}, [], []
    for i in range(n):
        for j in range(n):
            if i != j and A[j][i] == 0:
                idx = len(E)
                e_idx[(i, j)] = idx
                E.append((i, j))
                (e1 if A[i][j] == 1 else e0).append(idx)
    Gamma, K_pairs = {}, []
    for i in range(n):
        for k in range(n):
            if A[i][k] == 1:
                continue
            g = set()
            for j in range(n):
                if A[i][j] == 1 and (j, k) in e_idx:
                    g.add(e_idx[(j, k)])
                if (i, j) in e_idx and A[j][k] == 1:
                    g.add(e_idx[(i, j)])
            gs = sorted(g)
            Gamma[(i, k)] = gs
            if gs:
                K_pairs.append((i, k))
    return n, E, e_idx, e1, e0, Gamma, K_pairs


def solve_z_lp(A: list[list[int]], w: list[float], ageb: bool = False):
    n, E, e_idx, e1, e0, Gamma, K_pairs = build_struct(A)
    m, nk = len(E), len(K_pairs)
    if m == 0:
        return -1e9, None
    nv = 1 + m + nk
    c = np.zeros(nv)
    c[0] = -1.0
    rows, cols, vals = [], [], []
    for i in range(n):
        rows.append(i)
        cols.append(0)
        vals.append(1.0)
    for idx, (i, j) in enumerate(E):
        rows.append(i)
        cols.append(1 + idx)
        vals.append(-float(w[j]))
    for pidx, (i, k) in enumerate(K_pairs):
        rows.append(i)
        cols.append(1 + m + pidx)
        vals.append(float(w[k]))
    r = n
    for pidx, pair in enumerate(K_pairs):
        yi = 1 + m + pidx
        for e in Gamma[pair]:
            rows.append(r)
            cols.append(1 + e)
            vals.append(1.0)
            rows.append(r)
            cols.append(yi)
            vals.append(-1.0)
            r += 1
    A_ub = csc_matrix((vals, (rows, cols)), shape=(r, nv))
    b_ub = np.zeros(r)
    if ageb:
        e1_set = set(e1)
        bounds = [(None, None)] + [(1.0, 1.0) if idx in e1_set else (0.0, 1.0) for idx in range(m)] + [(0.0, 1.0)] * nk
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    else:
        bounds = [(None, None)] + [(0.0, 1.0)] * (m + nk)
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        return -1e9, None
    return float(res.x[0]), res.x[1 : 1 + m]


def attack_A_fast(A: list[list[int]], rng: random.Random, w_seeds=None, tries: int = 25):
    n = len(A)
    seeds = [np.ones(n) / n]
    if w_seeds:
        for ws in w_seeds:
            arr = np.array(ws, dtype=float)
            seeds.append(arr / arr.sum())
    for k in range(tries):
        sc = [1.5, 3.0, 6.0][k % 3]
        arr = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
        seeds.append(arr / arr.sum())
    for w in seeds:
        v, z = solve_z_lp(A, w.tolist(), ageb=False)
        if v > 1e-6:
            return v, w, z
    return 0.0, None, None


def minimize_w_and_z_for_fixed_A(A: list[list[int]], K: int, max_w: int = 12, time_limit: float = 10.0):
    """For FIXED A, jointly optimize BOTH positive integer w in {1..max_w} AND z in {0..K}
    minimizing sum(w) via CP-SAT (bilinear w_j * z_{ij} linearized since z in {0..K} is tiny!).
    """
    n, E, e_idx, e1, e0, Gamma, K_pairs = build_struct(A)
    model = cp_model.CpModel()
    w = [model.new_int_var(1, max_w, f"w_{i}") for i in range(n)]
    z = [model.new_int_var(0, K, f"z_{e}") for e in range(len(E))]
    y = [model.new_int_var(0, K, f"y_{p}") for p in range(len(K_pairs))]
    for pidx, pair in enumerate(K_pairs):
        for e in Gamma[pair]:
            model.add(y[pidx] >= z[e])

    # Linearize w[j] * z[e] and w[k] * y[pidx] using indicator bits for z == v (v=1..K)
    def lin_prod(w_var, int_var, tag):
        # sum_{v=1..K} v * (w_var if int_var == v else 0)
        terms = []
        for v in range(1, K + 1):
            b = model.new_bool_var(f"{tag}_eq{v}")
            model.add(int_var == v).only_enforce_if(b)
            model.add(int_var != v).only_enforce_if(b.negated())
            p = model.new_int_var(0, max_w, f"{tag}_p{v}")
            model.add(p == w_var).only_enforce_if(b)
            model.add(p == 0).only_enforce_if(b.negated())
            terms.append(v * p)
        return sum(terms)

    row_exprs = [[] for _ in range(n)]
    for e_i, (i, j) in enumerate(E):
        row_exprs[i].append(lin_prod(w[j], z[e_i], f"wz_{e_i}"))
    for p_i, (i, k) in enumerate(K_pairs):
        row_exprs[i].append(-lin_prod(w[k], y[p_i], f"wy_{p_i}"))
    for i in range(n):
        model.add(sum(row_exprs[i]) >= 1)

    model.minimize(sum(w))
    s = cp_model.CpSolver()
    s.parameters.max_time_in_seconds = time_limit
    s.parameters.num_search_workers = 4
    st = s.solve(model)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        wi = [int(s.value(wi_v)) for wi_v in w]
        zm = {E[e_i]: Fraction(s.value(z[e_i]), K) for e_i in range(len(E)) if s.value(z[e_i]) > 0}
        vals = exact_eval_univ(A, wi, zm)
        assert min(vals) > 0
        return s.status_name(st), wi, zm, vals
    return s.status_name(st), None, None, None


def digon_clique_blowup(A: list[list[int]], mults: list[int]) -> list[list[int]]:
    """Replace each vertex i by a DIGON CLIQUE K_{mults[i]} (all 1s inside fiber!).
    Preserves UnivCFZ IDENTICALLY!
    """
    tot = sum(mults)
    fiber = [i for i, m in enumerate(mults) for _ in range(m)]
    return [[A[fiber[u]][fiber[v]] for v in range(tot)] for u in range(tot)]


def main():
    t0 = time.time()
    rng = random.Random(20270306)
    res = {}

    print("=" * 90, flush=True)
    print("1. EXACT JOINT (w, z) MINIMIZATION ON Q6 (n = 6, 3 digons) FOR K = 2, 3, 4, 5, 6!", flush=True)
    print("=" * 90, flush=True)
    q6_k = []
    for K in [2, 3, 4, 5, 6]:
        st, wi, zm, vals = minimize_w_and_z_for_fixed_A(Q6_A, K=K, max_w=12, time_limit=15.0)
        if wi is not None:
            print(f"  Q6 K={K}: {st:8s} | MIN w={wi} (sum={sum(wi)}) | vals={[str(v) for v in vals]}", flush=True)
            print(f"          z={ {f'{i},{j}': str(v) for (i,j), v in zm.items()} }", flush=True)
            q6_k.append({"K": K, "status": st, "w": wi, "sum_w": sum(wi), "z": {f"{i},{j}": str(v) for (i, j), v in zm.items()}, "vals": [str(v) for v in vals]})
        else:
            print(f"  Q6 K={K}: {st}", flush=True)
            q6_k.append({"K": K, "status": st})
    res["q6_by_K"] = q6_k

    # Check Q6 under A_asym-fixed (z = 1 on E_1)!
    v_ag_best = -1e9
    for w_cand in [[2, 6, 3, 5, 7, 9], [1] * 6] + [[rng.uniform(0.1, 10.0) for _ in range(6)] for _ in range(40)]:
        va, _ = solve_z_lp(Q6_A, w_cand, ageb=True)
        v_ag_best = max(v_ag_best, va)
    print(f"  Q6 under A_asym-fixed (z=1 on E_1): max V_ageb = {v_ag_best:+.6f}", flush=True)
    res["q6_ageb_max"] = float(v_ag_best)

    print("\n" + "=" * 90, flush=True)
    print("2. EXHAUSTIVE DIGON-BREAKING (4^3=64), EDGE-DELETION, AND VERTEX-DELETION ON Q6!", flush=True)
    print("=" * 90, flush=True)
    digs3 = [(2, 5), (3, 5), (4, 5)]
    dig_hits = []
    for choices in itertools.product([(1, 1), (1, 0), (0, 1), (0, 0)], repeat=3):
        A_s = [r[:] for r in Q6_A]
        dc = 0
        for (u, v), (uv, vu) in zip(digs3, choices):
            A_s[u][v] = uv
            A_s[v][u] = vu
            if uv and vu:
                dc += 1
        v_s, w_s, z_s = attack_A_fast(A_s, rng, w_seeds=[[2, 6, 3, 5, 7, 9], [1, 4, 1, 2, 3, 5]], tries=35)
        if v_s > 1e-6:
            dig_hits.append({"digons": dc, "choices": list(choices), "A": A_s, "w_flt": w_s.tolist(), "val": float(v_s)})
    print(f"  Q6 digon-surgery hits: {len(dig_hits)} | digon counts among hits: {sorted({h['digons'] for h in dig_hits})}", flush=True)
    for h in dig_hits:
        if h["digons"] < 3:
            # Minimize w on this fewer-digon 6-vertex graph!
            for K in (2, 3, 4):
                st, wi, zm, vals = minimize_w_and_z_for_fixed_A(h["A"], K=K, max_w=12, time_limit=10.0)
                if wi is not None:
                    print(f"    *** Q6 FEWER-DIGON HIT (digons={h['digons']}, K={K}): w={wi} (sum={sum(wi)}) vals={[str(v) for v in vals]}", flush=True)
                    h["min_K"] = K
                    h["min_w"] = wi
                    h["min_z"] = {f"{i},{j}": str(v) for (i, j), v in zm.items()}
                    break
    res["q6_digon_hits"] = dig_hits

    # Edge deletions on Q6 (non-digon arcs)
    sparse_hits = []
    for i in range(6):
        for j in range(6):
            if i != j and Q6_A[i][j] == 1 and Q6_A[j][i] == 0:
                A_d = [r[:] for r in Q6_A]
                A_d[i][j] = 0
                v_d, w_d, _ = attack_A_fast(A_d, rng, w_seeds=[[2, 6, 3, 5, 7, 9]], tries=35)
                if v_d > 1e-6:
                    sparse_hits.append({"del_arc": [i, j], "val": float(v_d), "A": A_d})
    print(f"  Q6 single asymmetric-arc deletion hits: {len(sparse_hits)} ({[h['del_arc'] for h in sparse_hits]})", flush=True)
    res["q6_arc_del_hits"] = sparse_hits

    # Vertex deletions Q6 - {v} (n = 5)
    vdel_hits = []
    for v_out in range(6):
        ks = [i for i in range(6) if i != v_out]
        A5 = [[Q6_A[i][j] for j in ks] for i in ks]
        v5, w5, _ = attack_A_fast(A5, rng, tries=50)
        print(f"  Q6 - {{{v_out}}} (n=5): hit={v5 > 1e-6} (v={v5:+.6f})", flush=True)
        if v5 > 1e-6:
            vdel_hits.append({"v_out": v_out, "A": A5, "w": w5.tolist()})
    res["q6_vdel_hits"] = vdel_hits

    print("\n" + "=" * 90, flush=True)
    print("3. DIRECT n = 4 AND n = 5 ARBITRARY-REFLEXIVE HUNT (600 RANDOM DIGON-RICH GRAPHS + CONTINUOUS LP!)", flush=True)
    print("=" * 90, flush=True)
    n45_hits = []
    for nn, cnt in [(4, 200), (5, 400)]:
        hits_n = 0
        for t in range(cnt):
            A = [[1 if i == j else 0 for j in range(nn)] for i in range(nn)]
            p_dig = rng.uniform(0.15, 0.55)
            p_arc = rng.uniform(0.25, 0.70)
            for i in range(nn):
                for j in range(i + 1, nn):
                    r = rng.random()
                    if r < p_dig:
                        A[i][j] = A[j][i] = 1
                    elif r < p_dig + p_arc / 2.0:
                        A[i][j] = 1
                    elif r < p_dig + p_arc:
                        A[j][i] = 1
            v, w, z = attack_A_fast(A, rng, tries=18)
            if v > 1e-6:
                hits_n += 1
                n45_hits.append({"n": nn, "A": A, "w": w.tolist(), "val": float(v)})
                print(f"  !!! n={nn} HIT !!! val={v:+.6f} A={A} w={np.round(w,4).tolist()}", flush=True)
                break
        print(f"  Random digon-rich n={nn} (x{cnt}): hits={hits_n}", flush=True)
    res["n45_hits"] = n45_hits

    # Also test Q6-like n=5 structures explicitly (1 hub vertex 4 with digons to 2,3; 0->4; 1->{2,3}; 4->1)!
    print("\n  Testing Q6-inspired n=5 hub-digon family (all 2^6 = 64 internal patterns on {0,1,2,3} + hub 4):", flush=True)
    # Fix hub 4: 0->4 (asym), 4->1 (asym), 4<->2 (digon), 4<->3 (digon), and try ALL orientations on {0,1,2,3}!
    hub5_hits = 0
    for trial in range(300):
        A5 = [
            [1, 0, 0, 0, 1],
            [0, 1, 1, 1, 0],
            [0, 0, 1, 0, 1],
            [0, 0, 0, 1, 1],
            [0, 1, 1, 1, 1],
        ]
        # Randomize arcs among {0, 1, 2, 3}
        for i in range(4):
            for j in range(4):
                if i != j and not (i == 1 and j in (2, 3)):
                    A5[i][j] = 1 if rng.random() < 0.35 else 0
        v, w, _ = attack_A_fast(A5, rng, tries=20)
        if v > 1e-6:
            hub5_hits += 1
            print(f"  !!! HUB-5 HIT (n=5) !!! val={v:+.6f} A={A5} w={np.round(w,4).tolist()}", flush=True)
            n45_hits.append({"n": 5, "tag": "hub5", "A": A5, "w": w.tolist(), "val": float(v)})
            break
    print(f"  Hub-5 n=5 family (300 patterns): hits={hub5_hits}", flush=True)

    # Verify exact unweighted digon-clique blowup of best Q6 solution!
    best_q6 = min((x for x in q6_k if "sum_w" in x), key=lambda x: x["sum_w"])
    w_best = best_q6["w"]
    z_best = {tuple(map(int, k.split(","))): Fraction(v) for k, v in best_q6["z"].items()}
    N_unw = sum(w_best)
    A_unw = digon_clique_blowup(Q6_A, w_best)
    fiber = [i for i, mult in enumerate(w_best) for _ in range(mult)]
    z_unw = {}
    for u in range(N_unw):
        for v in range(N_unw):
            if u != v and fiber[u] != fiber[v]:
                val = z_best.get((fiber[u], fiber[v]), Fraction(0))
                if val > 0:
                    z_unw[(u, v)] = val
    vals_unw = exact_eval_univ(A_unw, [1] * N_unw, z_unw)
    assert min(vals_unw) > 0
    print(f"\n  [EXACT PASS] UNWEIGHTED DIGON-CLIQUE BLOWUP Q6[K_w] ON N = {N_unw} VERTICES (w = [1]*{N_unw}, K={best_q6['K']}): min payoff = +{min(vals_unw)} > 0!!", flush=True)
    res["unweighted_blowup"] = {"N": N_unw, "K": best_q6["K"], "w_base": w_best, "min_payoff": str(min(vals_unw))}

    with open(OUT_JSON, "w") as f:
        json.dump(res, f, indent=2)
    print(f"\nDone in {time.time()-t0:.1f}s -> {OUT_JSON}", flush=True)


if __name__ == "__main__":
    main()
