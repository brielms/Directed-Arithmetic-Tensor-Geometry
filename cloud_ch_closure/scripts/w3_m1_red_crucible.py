#!/usr/bin/env python3
"""W3-M1-RED — Task 1A: Brutal Arbitrary-Reflexive Crucible for Universal Coupled CFZ (n = 8..16, + non-Abelian Cayley up to n = 24).

Upgrades over Wave-2:
  1. Sparse HiGHS LP for exact NONDEGENERATE z-maximization:
       V_nondeg(A, w) := max_{z >= 0, sum_e z_e = 1} min_i UnivCFZ_i(A, z; w)
     NEVER collapses to trivial z = 0! Directly measures closeness to 0 (and detects > 0 instantly!).
  2. Exact A_asym-fixed sub-regime solver: z = 1 on E_1(A) = {(i,j): A_ij=1, A_ji=0}, z in [0,1] on E_0(A).
  3. Exact unbounded-weight Farkas oracle eta(z) = max_{w >= 0, sum w = 1} min_i (C(z) w)_i,
     with automatic strictly-positive w > 0 perturbation & independent exact Fraction verification on ANY hit!
  4. TRUE Bilevel Alternating Ascent (w <-> z via V_nondeg & Farkas) + direct w-space evolutionary optimization
     maximizing V_nondeg(A, w) (optimizing in n dimensions with EXACT global inner z-LP!) + z-space Farkas evolution.
  5. Exhaustive & ruthless target suite:
     - Tournaments (n = 8..16): Paley_11, QR/multi-step circulants (9,11,13,15), high-diameter SC tournaments
       (diam 3,4,5 where dist(i,k) >= 3 kills Gamma_{ik} = empty!), perturbed obs6^op blowups & extensions
       (n = 8,9,10,12), random regular & near-regular tournaments.
     - Semicomplete-minus-k (deleted arcs) & Tournaments + added digons (n = 8..14).
     - Exhaustive 1-digon + targeted multi-digon surgery on obs6, obs6^op, G6_bip, G8_marc, H_2, H_3
       (testing both Wave-2 critical w and fresh adversarial w-search!).
     - Digon-rich & triangle-rich circulants and random reflexive digraphs (n = 8..16).
     - Non-Abelian Cayley graphs with non-C3-free generating sets (both oriented+C3 and digon+C3):
       D_5 (10), D_6 (12), D_7 (14), D_8 (16), A_4 (12), Z_7 x| Z_3 (21), S_4 (24), SL_2(F_3) (24).
     - Joint evolutionary (A, w, z) hunter directly mutating reflexive A on n = 8, 9, 10, 12, 14!
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import sys
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csc_matrix

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
OUT_JSON = os.path.join(SCRIPT_DIR, "w3_m1_red_crucible_results.json")


# ---------------------------------------------------------------------------
# Exact Fraction Verifier (Independent Sanity Check for ANY Candidate Hit)
# ---------------------------------------------------------------------------


def exact_eval_univ_cfz(A: list[list[int]], w: list[Fraction], z: list[Fraction], E: list[tuple[int, int]]) -> list[Fraction]:
    n = len(A)
    e_idx = {e: idx for idx, e in enumerate(E)}
    vals: list[Fraction] = []
    for i in range(n):
        pos = Fraction(0)
        for j in range(n):
            if (i, j) in e_idx:
                pos += w[j] * z[e_idx[(i, j)]]
        neg = Fraction(0)
        for k in range(n):
            if A[i][k] == 1:
                continue
            cands = []
            for j in range(n):
                if A[i][j] == 1 and (j, k) in e_idx:
                    cands.append(z[e_idx[(j, k)]])
                if (i, j) in e_idx and A[j][k] == 1:
                    cands.append(z[e_idx[(i, j)]])
            if cands:
                neg += w[k] * max(cands)
        vals.append(pos - neg)
    return vals


# ---------------------------------------------------------------------------
# Compiled Structure & Sparse HiGHS Exact Solvers
# ---------------------------------------------------------------------------


class UnivStruct:
    __slots__ = (
        "A",
        "n",
        "E",
        "m",
        "e_idx",
        "Gamma",
        "K_pairs",
        "nk",
        "epi_rows",
        "epi_cols",
        "epi_vals",
        "n_epi",
        "e1_indices",
        "e0_indices",
        "info",
    )

    def __init__(self, A: np.ndarray):
        self.A = A.astype(np.int8, copy=True)
        n = int(A.shape[0])
        self.n = n
        E: list[tuple[int, int]] = []
        e_idx: dict[tuple[int, int], int] = {}
        e1_indices: list[int] = []
        e0_indices: list[int] = []
        for i in range(n):
            for j in range(n):
                if i != j and A[j, i] == 0:
                    idx = len(E)
                    e_idx[(i, j)] = idx
                    E.append((i, j))
                    if A[i, j] == 1:
                        e1_indices.append(idx)
                    else:
                        e0_indices.append(idx)
        self.E = E
        self.m = len(E)
        self.e_idx = e_idx
        self.e1_indices = e1_indices
        self.e0_indices = e0_indices

        Gamma: dict[tuple[int, int], list[int]] = {}
        K_pairs: list[tuple[int, int]] = []
        for i in range(n):
            for k in range(n):
                if A[i, k] == 1:
                    continue
                g: set[int] = set()
                for j in range(n):
                    if A[i, j] == 1:
                        idx = e_idx.get((j, k))
                        if idx is not None:
                            g.add(idx)
                    if A[j, k] == 1:
                        idx = e_idx.get((i, j))
                        if idx is not None:
                            g.add(idx)
                gs = sorted(g)
                Gamma[(i, k)] = gs
                if gs:
                    K_pairs.append((i, k))
        self.Gamma = Gamma
        self.K_pairs = K_pairs
        self.nk = len(K_pairs)

        # Prebuild static epigraph triplets (rows shifted by +n when assembling LP)
        epi_rows: list[int] = []
        epi_cols: list[int] = []
        epi_vals: list[float] = []
        r = 0
        m = self.m
        for pidx, pair in enumerate(K_pairs):
            yi = 1 + m + pidx
            for e in Gamma[pair]:
                epi_rows.append(r)
                epi_cols.append(1 + e)
                epi_vals.append(1.0)
                epi_rows.append(r)
                epi_cols.append(yi)
                epi_vals.append(-1.0)
                r += 1
        self.epi_rows = np.array(epi_rows, dtype=np.int32)
        self.epi_cols = np.array(epi_cols, dtype=np.int32)
        self.epi_vals = np.array(epi_vals, dtype=np.float64)
        self.n_epi = r
        self.info = classify_reflexive(self.A)


def classify_reflexive(A: np.ndarray) -> dict:
    n = int(A.shape[0])
    digons = 0
    non_edges = 0
    asym = 0
    for i in range(n):
        for j in range(i + 1, n):
            aij = int(A[i, j])
            aji = int(A[j, i])
            if aij and aji:
                digons += 1
            elif not aij and not aji:
                non_edges += 1
            else:
                asym += 1
    c3_any = 0
    c3_strict = 0
    for i in range(n):
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                if j == k:
                    continue
                if A[i, j] and A[j, k] and A[k, i]:
                    c3_any += 1
                    if not A[j, i] and not A[k, j] and not A[i, k]:
                        c3_strict += 1
    # Diameter on off-diagonal A
    diam = 0
    sc = True
    for s in range(n):
        dist = [-1] * n
        dist[s] = 0
        q = [s]
        for u in q:
            for v in range(n):
                if u != v and A[u, v] and dist[v] == -1:
                    dist[v] = dist[u] + 1
                    q.append(v)
        if -1 in dist:
            sc = False
        else:
            d = max(dist)
            if d > diam:
                diam = d
    return {
        "n": n,
        "asym": asym,
        "digons": digons,
        "non_edges": non_edges,
        "c3_any": c3_any,
        "c3_strict": c3_strict,
        "sc": sc,
        "diam": diam if sc else -1,
        "is_tournament": (digons == 0 and non_edges == 0),
    }


def eval_C_matrix(st: UnivStruct, z: np.ndarray) -> np.ndarray:
    n = st.n
    C = np.zeros((n, n), dtype=np.float64)
    for idx, (i, j) in enumerate(st.E):
        C[i, j] += z[idx]
    for i, k in st.K_pairs:
        g = st.Gamma[(i, k)]
        C[i, k] -= float(np.max(z[g]))
    return C


def solve_farkas_eta(C: np.ndarray, min_w: float = 0.0) -> tuple[float, np.ndarray | None]:
    n = C.shape[0]
    c = np.zeros(1 + n)
    c[0] = -1.0
    A_ub = np.zeros((n, 1 + n))
    A_ub[:, 0] = 1.0
    A_ub[:, 1:] = -C
    A_eq = np.zeros((1, 1 + n))
    A_eq[0, 1:] = 1.0
    res = linprog(
        c,
        A_ub=A_ub,
        b_ub=np.zeros(n),
        A_eq=A_eq,
        b_eq=np.array([1.0]),
        bounds=[(None, None)] + [(min_w, 1.0)] * n,
        method="highs",
    )
    if not res.success:
        return -1e9, None
    return float(res.x[0]), res.x[1:]


def solve_univ_z_nondeg(st: UnivStruct, w: np.ndarray, mode: str = "simplex") -> tuple[float, np.ndarray | None, np.ndarray | None]:
    """Exact sparse LP for UnivCFZ with trivial z=0 REMOVED!
    mode == 'simplex': max_{z >= 0, sum_e z_e = 1} min_i UnivCFZ_i(A, z; w)
       (By 1-homogeneity, > 0 <=> counterexample, == 0 <=> tight nontrivial equality, < 0 <=> strict gap!)
    mode == 'ageb': z_e = 1 on E_1(A) (A_asym), z_e in [0, 1] on E_0(A) (generalized A <= B sub-regime!).
    """
    n = st.n
    m = st.m
    nk = st.nk
    if m == 0:
        return -1e9, None, None
    nv = 1 + m + nk
    c = np.zeros(nv)
    c[0] = -1.0

    # First n rows: t - sum_{(i,j) in E} w_j z_{ij} + sum_{(i,k) in K} w_k y_{ik} <= 0
    top_r = list(range(n))
    top_c = [0] * n
    top_v = [1.0] * n
    for idx, (i, j) in enumerate(st.E):
        top_r.append(i)
        top_c.append(1 + idx)
        top_v.append(-float(w[j]))
    for pidx, (i, k) in enumerate(st.K_pairs):
        top_r.append(i)
        top_c.append(1 + m + pidx)
        top_v.append(float(w[k]))

    rows = np.concatenate([np.array(top_r, dtype=np.int32), st.epi_rows + n])
    cols = np.concatenate([np.array(top_c, dtype=np.int32), st.epi_cols])
    vals = np.concatenate([np.array(top_v, dtype=np.float64), st.epi_vals])
    A_ub = csc_matrix((vals, (rows, cols)), shape=(n + st.n_epi, nv))
    b_ub = np.zeros(n + st.n_epi)

    if mode == "simplex":
        eq_cols = np.arange(1, 1 + m, dtype=np.int32)
        A_eq = csc_matrix((np.ones(m), (np.zeros(m, dtype=np.int32), eq_cols)), shape=(1, nv))
        b_eq = np.array([1.0])
        bounds = [(None, None)] + [(0.0, 1.0)] * (m + nk)
    elif mode == "ageb":
        if not st.e1_indices:
            return -1e9, None, None
        A_eq = None
        b_eq = None
        e1_set = set(st.e1_indices)
        bounds = [(None, None)]
        for idx in range(m):
            bounds.append((1.0, 1.0) if idx in e1_set else (0.0, 1.0))
        bounds.extend([(0.0, 1.0)] * nk)
    else:
        raise ValueError(mode)

    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success:
        return -1e9, None, None
    p_opt = -res.ineqlin.marginals[:n] if res.ineqlin is not None else np.zeros(n)
    return float(res.x[0]), res.x[1 : 1 + m], p_opt


def verify_hit_and_rationalize(st: UnivStruct, z: np.ndarray, w_raw: np.ndarray):
    """Given candidate (z, w_raw), produce strictly positive w > 0 AND verify in exact Fraction arithmetic!"""
    mx = float(np.max(z))
    if mx <= 1e-12:
        return False, -1e9, None, None
    z_norm = np.clip(z / mx, 0.0, 1.0)
    C = eval_C_matrix(st, z_norm)
    v0 = float(np.min(C @ w_raw))
    if v0 <= 1e-9:
        return False, v0, None, None
    n = st.n
    normC = float(np.max(np.abs(C))) + 1.0
    eps = min(1e-6, v0 / (4.0 * n * normC))
    w_pos = np.maximum(w_raw, 0.0) + eps
    w_pos /= w_pos.sum()
    v_pos = float(np.min(C @ w_pos))
    if v_pos <= 1e-9:
        return False, v_pos, None, None

    # Exact Fraction verification!
    for den in (1000, 100000, 10000000):
        wf = [Fraction(max(1, int(round(float(x) * den)))) for x in w_pos]
        zf = [Fraction(min(den, max(0, int(round(float(x) * den)))), den) for x in z_norm]
        vals = exact_eval_univ_cfz(st.A.tolist(), wf, zf, st.E)
        if min(vals) > 0:
            return True, v_pos, w_pos, z_norm
    return False, v_pos, w_pos, z_norm


def ruthless_attack(
    st: UnivStruct,
    rng: random.Random,
    extra_w: list[np.ndarray] | None = None,
    budget: str = "medium",
) -> dict:
    """Multi-pronged ruthless refutation attack on a single reflexive digraph A:
      Prong 1: Diverse w-seeds -> exact V_nondeg(A, w) + A_asym-fixed V_ageb(A, w) + TRUE bilevel (w <-> z) ascent!
      Prong 2: Direct n-dimensional w-space evolutionary optimization maximizing V_nondeg(A, w)!
      Prong 3: Diverse z-seeds + z-space evolutionary optimization maximizing exact Farkas eta(z)!
    """
    n = st.n
    m = st.m
    if m == 0:
        return {"hit": False, "best_v_nondeg": -1e9, "best_v_ageb": -1e9, "best_eta": -1e9, "best_w": None, "best_z": None}

    if budget == "heavy":
        n_wseeds, alt_iters, w_evo_steps, n_zseeds, z_evo_steps = 28, 8, 90, 36, 90
    elif budget == "medium":
        n_wseeds, alt_iters, w_evo_steps, n_zseeds, z_evo_steps = 16, 6, 45, 22, 45
    elif budget == "light":
        n_wseeds, alt_iters, w_evo_steps, n_zseeds, z_evo_steps = 8, 4, 20, 12, 20
    else:  # fast (for graph-space evo inner loop / massive sweeps)
        n_wseeds, alt_iters, w_evo_steps, n_zseeds, z_evo_steps = 5, 3, 10, 8, 12

    best_v = -1e9
    best_ageb = -1e9
    best_eta = -1e9
    best_w = None
    best_z = None

    def check_hit(z_cand: np.ndarray, w_cand: np.ndarray):
        ok, vpos, wpos, znorm = verify_hit_and_rationalize(st, z_cand, w_cand)
        if ok:
            return {
                "hit": True,
                "best_v_nondeg": float(vpos),
                "best_v_ageb": float(max(best_ageb, vpos)),
                "best_eta": float(vpos),
                "best_w": wpos.tolist(),
                "best_z": znorm.tolist(),
            }
        return None

    # Build diverse w-seeds (uniform, 2-tier, geometric, extreme log-normal, deg-inverse, extra_w)
    w_seeds: list[np.ndarray] = [np.ones(n) / n]
    if extra_w:
        for ew in extra_w:
            ww = np.array(ew, dtype=np.float64)
            ww = np.maximum(ww, 1e-6)
            w_seeds.append(ww / ww.sum())
    # Out-degree weighted & inverse out-degree weighted
    odeg = np.sum(st.A, axis=1).astype(np.float64)
    ideg = np.sum(st.A, axis=0).astype(np.float64)
    w_seeds.append(odeg / odeg.sum())
    w_seeds.append((1.0 / odeg) / np.sum(1.0 / odeg))
    w_seeds.append(ideg / ideg.sum())
    for k in range(n_wseeds):
        sc = [1.0, 2.0, 3.5, 5.5, 8.0, 11.0][k % 6]
        if k % 5 == 0:
            # Two-tier adversarial weights
            hi = rng.choice([3.0, 7.0, 20.0, 100.0])
            ws = np.array([hi if rng.random() < 0.4 else 1.0 for _ in range(n)])
        else:
            ws = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
        w_seeds.append(ws / ws.sum())

    w_pop: list[tuple[float, np.ndarray]] = []
    # PRONG 1: Exact V_nondeg + V_ageb + TRUE Bilevel Alternating Ascent
    for w0 in w_seeds:
        w = np.maximum(w0, 1e-7)
        w /= w.sum()
        # Check A_asym-fixed sub-regime once per seed
        if st.e1_indices:
            va, za, _ = solve_univ_z_nondeg(st, w, mode="ageb")
            if va > best_ageb:
                best_ageb = va
            if va > 1e-7 and za is not None:
                hit = check_hit(za, w)
                if hit:
                    return hit

        for it in range(alt_iters):
            v, z, _ = solve_univ_z_nondeg(st, w, mode="simplex")
            if z is None:
                break
            if v > best_v:
                best_v = v
                best_w = w.copy()
                best_z = z.copy()
            if it == 0:
                w_pop.append((v, w.copy()))
            if v > 1e-7:
                hit = check_hit(z, w)
                if hit:
                    return hit
            # Now run exact unbounded Farkas on this nontrivial z!
            zn = z / max(float(np.max(z)), 1e-12)
            C = eval_C_matrix(st, zn)
            eta, wf = solve_farkas_eta(C, min_w=0.0)
            if eta > best_eta:
                best_eta = eta
            if eta > 1e-7 and wf is not None:
                hit = check_hit(zn, wf)
                if hit:
                    return hit
            # Also regularize Farkas with min_w = 1e-4 to keep w strictly interior for next z-solve
            eta_r, wr = solve_farkas_eta(C, min_w=1e-4)
            if wr is None:
                break
            # Damped update to avoid 2-cycles
            alpha = 0.7 if it % 2 == 0 else 0.4
            w_next = alpha * wr + (1.0 - alpha) * w
            w_next = np.maximum(w_next, 1e-6)
            w_next /= w_next.sum()
            if np.linalg.norm(w_next - w) < 1e-7:
                break
            w = w_next

    # PRONG 2: Direct w-space Evolutionary Optimization of V_nondeg(A, w)!
    w_pop.sort(key=lambda x: x[0], reverse=True)
    elites_w = [item[1].copy() for item in w_pop[:5]]
    elite_scores_w = [item[0] for item in w_pop[:5]]
    for step in range(w_evo_steps):
        if not elites_w:
            break
        base = elites_w[rng.randrange(len(elites_w))].copy()
        mut = rng.randrange(4)
        if mut == 0:
            # Multiplicative perturbation on 1-2 coordinates
            for _ in range(rng.choice([1, 1, 2])):
                idx = rng.randrange(n)
                base[idx] *= math.exp(rng.uniform(-2.5, 2.5))
        elif mut == 1:
            # Global log-Gaussian jiggle
            scale = rng.choice([0.15, 0.4, 1.0])
            base *= np.exp(np.array([rng.gauss(0.0, scale) for _ in range(n)]))
        elif mut == 2:
            # Geometric crossover of two elites
            other = elites_w[rng.randrange(len(elites_w))]
            lam = rng.uniform(0.2, 0.8)
            base = np.power(np.maximum(base, 1e-8), lam) * np.power(np.maximum(other, 1e-8), 1.0 - lam)
        else:
            # Spike / suppress one vertex sharply
            idx = rng.randrange(n)
            base[idx] = float(np.max(base)) * rng.choice([0.005, 0.05, 5.0, 30.0])
        base = np.maximum(base, 1e-7)
        base /= base.sum()
        v, z, _ = solve_univ_z_nondeg(st, base, mode="simplex")
        if z is None:
            continue
        if v > best_v:
            best_v = v
            best_w = base.copy()
            best_z = z.copy()
        if v > 1e-7:
            hit = check_hit(z, base)
            if hit:
                return hit
        worst_i = min(range(len(elites_w)), key=lambda idx: elite_scores_w[idx])
        if v > elite_scores_w[worst_i] + 1e-10:
            elites_w[worst_i] = base
            elite_scores_w[worst_i] = v

    # PRONG 3: z-space Evolutionary Farkas eta(z) Search (handles unbounded weight ratios!)
    a_mask = np.zeros(m)
    a_mask[st.e1_indices] = 1.0
    z_elites: list[tuple[float, float, np.ndarray]] = []
    if best_z is not None and float(np.max(best_z)) > 1e-12:
        zn = best_z / float(np.max(best_z))
        C = eval_C_matrix(st, zn)
        e0, _ = solve_farkas_eta(C, 0.0)
        er, _ = solve_farkas_eta(C, 1e-4)
        z_elites.append((e0, er, zn))

    for k in range(n_zseeds):
        mode = k % 6
        if mode == 0:
            z = np.array([rng.choice([0.0, 0.5, 1.0]) for _ in range(m)])
        elif mode == 1:
            z = np.array([rng.choice([0.0, 1.0 / 3.0, 2.0 / 3.0, 1.0]) for _ in range(m)])
        elif mode == 2:
            z = np.array([rng.random() for _ in range(m)])
        elif mode == 3:
            z = a_mask.copy()
            for idx in st.e0_indices:
                z[idx] = rng.choice([0.0, 0.25, 0.5, 0.75, 1.0])
        elif mode == 4:
            # Distance-shell decay on E_compat (inspired by q-level chains!)
            z = a_mask * 1.0
            for idx in st.e0_indices:
                z[idx] = rng.choice([0.0, 0.5])
            if np.max(z) < 0.5:
                z = np.array([rng.choice([0.0, 0.5, 1.0]) for _ in range(m)])
        else:
            z = np.array([rng.random() if a_mask[idx] > 0.5 else 0.0 for idx in range(m)])
        mx = float(np.max(z))
        if mx < 1e-9:
            z[rng.randrange(m)] = 1.0
            mx = 1.0
        zn = z / mx
        C = eval_C_matrix(st, zn)
        e0, w0 = solve_farkas_eta(C, 0.0)
        if e0 > best_eta:
            best_eta = e0
        if e0 > 1e-7 and w0 is not None:
            hit = check_hit(zn, w0)
            if hit:
                return hit
        er, _ = solve_farkas_eta(C, 1e-4)
        z_elites.append((e0, er, zn))

    z_elites.sort(key=lambda x: (x[0], x[1]), reverse=True)
    z_elites = z_elites[:5]
    for _ in range(z_evo_steps):
        if not z_elites:
            break
        cand = z_elites[rng.randrange(len(z_elites))][2].copy()
        mt = rng.randrange(4)
        if mt == 0:
            for _ in range(rng.choice([1, 1, 2])):
                cand[rng.randrange(m)] = rng.choice([0.0, 0.25, 1.0 / 3.0, 0.5, 2.0 / 3.0, 0.75, 1.0])
        elif mt == 1:
            for _ in range(rng.choice([1, 2, 3])):
                e = rng.randrange(m)
                cand[e] = min(1.0, max(0.0, cand[e] + rng.uniform(-0.4, 0.4)))
        elif mt == 2:
            other = z_elites[rng.randrange(len(z_elites))][2]
            mask = np.array([rng.random() < 0.5 for _ in range(m)])
            cand = np.where(mask, cand, other)
        else:
            # Row-block mutation
            v = rng.randrange(n)
            val = rng.choice([0.0, 0.25, 0.5, 0.75, 1.0])
            for idx, (i, _) in enumerate(st.E):
                if i == v:
                    cand[idx] = val
        mx = float(np.max(cand))
        if mx < 1e-9:
            continue
        zn = cand / mx
        C = eval_C_matrix(st, zn)
        e0, w0 = solve_farkas_eta(C, 0.0)
        if e0 > best_eta:
            best_eta = e0
        if e0 > 1e-7 and w0 is not None:
            hit = check_hit(zn, w0)
            if hit:
                return hit
        er, _ = solve_farkas_eta(C, 1e-4)
        worst_i = min(range(len(z_elites)), key=lambda idx: (z_elites[idx][0], z_elites[idx][1]))
        if (e0, er) > (z_elites[worst_i][0] + 1e-10, z_elites[worst_i][1] + 1e-10):
            z_elites[worst_i] = (e0, er, zn)

    return {
        "hit": False,
        "best_v_nondeg": float(best_v),
        "best_v_ageb": float(best_ageb),
        "best_eta": float(best_eta),
        "best_w": best_w.tolist() if best_w is not None else None,
        "best_z": best_z.tolist() if best_z is not None else None,
    }


# ---------------------------------------------------------------------------
# Graph Constructors (Tournaments, High-Diam, Blowups, Surgery, Non-Abelian Cayley)
# ---------------------------------------------------------------------------


def make_refl(adj: np.ndarray) -> np.ndarray:
    A = adj.astype(np.int8, copy=True)
    np.fill_diagonal(A, 1)
    return A


def build_obs6() -> np.ndarray:
    A = np.eye(6, dtype=np.int8)
    for i, outs in enumerate([[4, 5], [0, 3], [0, 1], [0, 2, 5], [1, 2, 3], [1, 2, 4]]):
        for j in outs:
            A[i, j] = 1
    return A


def build_g6_bip() -> np.ndarray:
    A = np.eye(6, dtype=np.int8)
    for h in range(3):
        A[h, 3 + h] = 1
        A[h, 3 + (h + 1) % 3] = 1
        A[3 + (h + 2) % 3, h] = 1
    return A


def build_g8_marc() -> np.ndarray:
    raw = [
        [0, 0, 1, 0, 0, 0, 0, 0],
        [0, 0, 0, 1, 0, 0, 1, 0],
        [0, 1, 0, 0, 1, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 1, 0],
        [0, 1, 0, 1, 0, 0, 1, 1],
        [1, 1, 1, 1, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0, 1],
        [1, 0, 0, 0, 0, 1, 0, 0],
    ]
    return make_refl(np.array(raw, dtype=np.int8))


def build_handle_circle(r: int) -> np.ndarray:
    m = 3 * r + 1
    n = m + 2
    A = np.eye(n, dtype=np.int8)
    for i in range(m):
        for s in range(1, r + 1):
            A[i, (i + s) % m] = 1
    u, v = m, m + 1
    A[u, v] = 1
    for x in [0] + list(range(2, r + 1)):
        A[x, u] = 1
    for x in range(r + 1, 2 * r + 1):
        A[u, x] = 1
    for x in range(r + 2, 2 * r + 1):
        A[x, v] = 1
    for x in [1] + list(range(2 * r + 1, 3 * r + 1)):
        A[v, x] = 1
    return A


def build_paley(p: int) -> np.ndarray:
    qr = {(x * x) % p for x in range(1, p)}
    A = np.eye(p, dtype=np.int8)
    for i in range(p):
        for j in range(p):
            if i != j and (j - i) % p in qr:
                A[i, j] = 1
    return A


def build_circ(n: int, steps: list[int]) -> np.ndarray:
    A = np.eye(n, dtype=np.int8)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1
    return A


def build_high_diam_tournament(n: int, diam_target: int, rng: random.Random) -> np.ndarray:
    """Build a strongly connected tournament of diameter >= diam_target (so many pairs have Gamma = empty!)."""
    # Layered transitive backbone 0 -> 1 -> ... -> n-1 with backward arcs ONLY within limited jump,
    # except a few long return arcs from tail to head to achieve target diameter!
    A = np.eye(n, dtype=np.int8)
    # Start with transitive: i -> j for i < j, EXCEPT reverse i -> i+1? No:
    # Make main directed path 0 -> 1 -> 2 -> ... -> n-1, and ALL non-adjacent pairs go BACKWARD j -> i (j >= i+2)!
    # Wait: if all j >= i+2 go j -> i, then dist(0, n-1) = n-1!! That has HUGE diameter (n-1) and is SC!
    # We can then flip a controlled fraction of backward arcs forward to tune diameter to diam_target!
    for i in range(n):
        for j in range(i + 1, n):
            if j == i + 1:
                A[i, j] = 1
            else:
                A[j, i] = 1
    # Flip some arcs to make rich triangles while keeping diameter >= diam_target
    pairs = [(i, j) for i in range(n) for j in range(i + 2, n)]
    rng.shuffle(pairs)
    for i, j in pairs:
        if rng.random() < 0.45:
            A[j, i] = 0
            A[i, j] = 1
            info = classify_reflexive(A)
            if not info["sc"] or info["diam"] < diam_target:
                A[i, j] = 0
                A[j, i] = 1
    return A


def build_near_reg_tournament(n: int, rng: random.Random) -> np.ndarray:
    A = np.eye(n, dtype=np.int8)
    half = n // 2
    for i in range(n):
        for j in range(i + 1, n):
            d = (j - i) % n
            if d < half or (n % 2 == 0 and d == half and i < half):
                A[i, j] = 1
            else:
                A[j, i] = 1
    for _ in range(n * n * 4):
        i, j, k = rng.sample(range(n), 3)
        if A[i, j] and A[j, k] and A[k, i]:
            A[i, j] = A[j, k] = A[k, i] = 0
            A[j, i] = A[k, j] = A[i, k] = 1
        elif A[j, i] and A[i, k] and A[k, j]:
            A[j, i] = A[i, k] = A[k, j] = 0
            A[i, j] = A[k, i] = A[j, k] = 1
    return A


def refl_blowup(base: np.ndarray, fibers: list[np.ndarray]) -> np.ndarray:
    offsets = []
    tot = 0
    for f in fibers:
        offsets.append(tot)
        tot += f.shape[0]
    A = np.zeros((tot, tot), dtype=np.int8)
    nb = base.shape[0]
    for i in range(nb):
        fi = fibers[i].shape[0]
        oi = offsets[i]
        A[oi : oi + fi, oi : oi + fi] = fibers[i]
        for j in range(nb):
            if i != j and base[i, j]:
                fj = fibers[j].shape[0]
                oj = offsets[j]
                A[oi : oi + fi, oj : oj + fj] = 1
    return A


def perturb_tournament(T: np.ndarray, flips: int, rng: random.Random) -> np.ndarray:
    A = T.copy()
    n = A.shape[0]
    for _ in range(flips):
        i, j = rng.sample(range(n), 2)
        A[i, j], A[j, i] = A[j, i], A[i, j]
    return A


def delete_arcs(T: np.ndarray, k: int, rng: random.Random) -> np.ndarray:
    A = T.copy()
    n = A.shape[0]
    arcs = [(i, j) for i in range(n) for j in range(n) if i != j and A[i, j] == 1]
    rng.shuffle(arcs)
    for i, j in arcs[:k]:
        A[i, j] = 0
    return A


def add_random_digons(T: np.ndarray, k: int, rng: random.Random) -> np.ndarray:
    A = T.copy()
    n = A.shape[0]
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n) if not (A[i, j] and A[j, i])]
    rng.shuffle(pairs)
    for i, j in pairs[:k]:
        A[i, j] = A[j, i] = 1
    return A


def build_random_reflexive(n: int, rng: random.Random, mode: str) -> np.ndarray:
    A = np.eye(n, dtype=np.int8)
    if mode == "tournament":
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    A[i, j] = 1
                else:
                    A[j, i] = 1
    elif mode == "semi_minus":
        A = build_near_reg_tournament(n, rng)
        k = rng.randint(1, max(2, n))
        A = delete_arcs(A, k, rng)
    elif mode == "tourn_digons":
        A = build_near_reg_tournament(n, rng)
        k = rng.randint(1, max(2, n))
        A = add_random_digons(A, k, rng)
    elif mode == "digon_rich":
        p_dig = rng.uniform(0.12, 0.45)
        p_arc = rng.uniform(0.25, 0.70)
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < p_dig:
                    A[i, j] = A[j, i] = 1
                elif r < p_dig + p_arc / 2.0:
                    A[i, j] = 1
                elif r < p_dig + p_arc:
                    A[j, i] = 1
    elif mode == "oriented_c3":
        p = rng.uniform(0.45, 0.92)
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < p / 2.0:
                    A[i, j] = 1
                elif r < p:
                    A[j, i] = 1
    return A


# ---------------------------------------------------------------------------
# Non-Abelian Finite Groups & Cayley Graphs (D_5..D_8, A_4, Z_7 x| Z_3, S_4, SL_2(F_3))
# ---------------------------------------------------------------------------


def cayley_from_table(mult: list[list[int]], gen_set: list[int]) -> np.ndarray:
    n = len(mult)
    A = np.eye(n, dtype=np.int8)
    for g in range(n):
        for s in gen_set:
            A[g, mult[g][s]] = 1
    return A


def group_dihedral(m: int) -> tuple[list[list[int]], list[int]]:
    # Elements (r, f) with r in 0..m-1, f in 0..1; index = r + m*f
    # (r1, f1) * (r2, f2) = ((r1 + (-1)^f1 * r2) % m, f1 ^ f2)
    n = 2 * m
    mult = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i in range(n):
        r1, f1 = i % m, i // m
        for j in range(n):
            r2, f2 = j % m, j // m
            rn = (r1 + (r2 if f1 == 0 else -r2)) % m
            fn = f1 ^ f2
            p = rn + m * fn
            mult[i][j] = p
            if p == 0:
                inv[i] = j
    return mult, inv


def group_z7_semi_z3() -> tuple[list[list[int]], list[int]]:
    # Z_7 x| Z_3 (order 21): (a, b)*(c, d) = ((a + 2^b * c) % 7, (b + d) % 3)
    elems = [(a, b) for b in range(3) for a in range(7)]
    idx = {e: i for i, e in enumerate(elems)}
    n = 21
    mult = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i, (a, b) in enumerate(elems):
        for j, (c, d) in enumerate(elems):
            p = idx[((a + (1 << b) * c) % 7, (b + d) % 3)]
            mult[i][j] = p
            if p == 0:
                inv[i] = j
    return mult, inv


def group_perm(elems: list[tuple[int, ...]]) -> tuple[list[list[int]], list[int]]:
    idx = {p: i for i, p in enumerate(elems)}
    n = len(elems)
    mult = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i, p in enumerate(elems):
        for j, q in enumerate(elems):
            comp = tuple(p[q[k]] for k in range(len(p)))
            r = idx[comp]
            mult[i][j] = r
            if r == 0:
                inv[i] = j
    return mult, inv


def group_s4() -> tuple[list[list[int]], list[int]]:
    perms = list(itertools.permutations(range(4)))
    return group_perm(perms)


def group_a4() -> tuple[list[list[int]], list[int]]:
    def parity(p):
        inv_c = sum(1 for i in range(len(p)) for j in range(i + 1, len(p)) if p[i] > p[j])
        return inv_c % 2

    perms = [p for p in itertools.permutations(range(4)) if parity(p) == 0]
    return group_perm(perms)


def group_sl2_f3() -> tuple[list[list[int]], list[int]]:
    mats = []
    for a in range(3):
        for b in range(3):
            for c in range(3):
                for d in range(3):
                    if (a * d - b * c) % 3 == 1:
                        mats.append((a, b, c, d))
    # Put identity first
    id_m = (1, 0, 0, 1)
    mats.remove(id_m)
    mats = [id_m] + mats
    idx = {m: i for i, m in enumerate(mats)}
    n = len(mats)
    assert n == 24
    mult = [[0] * n for _ in range(n)]
    inv = [0] * n
    for i, (a1, b1, c1, d1) in enumerate(mats):
        for j, (a2, b2, c2, d2) in enumerate(mats):
            p = (
                (a1 * a2 + b1 * c2) % 3,
                (a1 * b2 + b1 * d2) % 3,
                (c1 * a2 + d1 * c2) % 3,
                (c1 * b2 + d1 * d2) % 3,
            )
            r = idx[p]
            mult[i][j] = r
            if r == 0:
                inv[i] = j
    return mult, inv


def sample_cayley_gens(mult: list[list[int]], inv: list[int], rng: random.Random, allow_digons: bool, target_deg: int) -> list[int]:
    n = len(mult)
    non_id = list(range(1, n))
    rng.shuffle(non_id)
    S: set[int] = set()
    for g in non_id:
        if len(S) >= target_deg:
            break
        if not allow_digons:
            if inv[g] == g or inv[g] in S:
                continue
        S.add(g)
    return sorted(S)


# ---------------------------------------------------------------------------
# Main Crucible Runner
# ---------------------------------------------------------------------------


def main():
    t0 = time.time()
    rng = random.Random(20270301)
    results = {
        "tournaments_and_blowups": [],
        "semi_minus_and_tourn_digons": [],
        "digon_surgery": [],
        "nonabelian_cayley": [],
        "circulant_and_random_sweep": {},
        "graph_evo": [],
        "counterexamples": [],
    }

    obs6 = build_obs6()
    obs6_op = obs6.T.copy()
    g6_bip = build_g6_bip()
    g8_marc = build_g8_marc()
    h2 = build_handle_circle(2)
    h3 = build_handle_circle(3)
    I1 = np.array([[1]], dtype=np.int8)
    T2 = np.array([[1, 1], [0, 1]], dtype=np.int8)
    K2 = np.array([[1, 1], [1, 1]], dtype=np.int8)
    I2 = np.eye(2, dtype=np.int8)
    C3 = np.array([[1, 1, 0], [0, 1, 1], [1, 0, 1]], dtype=np.int8)

    def record_ce(tag: str, st: UnivStruct, res: dict):
        ce = {
            "tag": tag,
            "info": st.info,
            "A": st.A.tolist(),
            "E": st.E,
            "w": res["best_w"],
            "z": res["best_z"],
            "val": res["best_v_nondeg"],
        }
        results["counterexamples"].append(ce)
        print(f"  !!! COUNTEREXAMPLE HIT [{tag}] val={res['best_v_nondeg']:+.8f} info={st.info} !!!", flush=True)

    # ======================================================================
    # BLOCK 1: TOURNAMENTS (n = 8..16) & PERTURBED obs6^op BLOWUPS
    # ======================================================================
    print("=" * 90, flush=True)
    print("BLOCK 1: TOURNAMENTS (n = 8..16) — PALEY, QR/CIRCULANT, HIGH-DIAM, PERTURBED obs6^op BLOWUPS", flush=True)
    print("=" * 90, flush=True)

    tourn_suite: list[tuple[str, np.ndarray, list[np.ndarray] | None, str]] = [
        ("Paley_11", build_paley(11), None, "heavy"),
        ("CircT_9_1234", build_circ(9, [1, 2, 3, 4]), None, "heavy"),
        ("CircT_9_1246", build_circ(9, [1, 2, 4, 6]), None, "heavy"),
        ("CircT_11_12345", build_circ(11, [1, 2, 3, 4, 5]), None, "medium"),
        ("CircT_11_12458", build_circ(11, [1, 2, 4, 5, 8]), None, "medium"),
        ("CircT_13_1..6", build_circ(13, [1, 2, 3, 4, 5, 6]), None, "medium"),
        ("CircT_13_QR", build_circ(13, [1, 3, 4, 2, 5, 6]), None, "medium"),
        ("CircT_13_1247810", build_circ(13, [1, 2, 4, 7, 8, 10]), None, "medium"),
        ("CircT_15_1..7", build_circ(15, [1, 2, 3, 4, 5, 6, 7]), None, "light"),
        ("CircT_15_124791012", build_circ(15, [1, 2, 4, 7, 9, 10, 12]), None, "light"),
        # Perturbed obs6^op blowups & extensions (n = 8, 9, 10, 12)
        ("obs6op[C3,1^5]", refl_blowup(obs6_op, [C3, I1, I1, I1, I1, I1]), None, "heavy"),
        ("obs6op[C3,1^5]_flip1", perturb_tournament(refl_blowup(obs6_op, [C3, I1, I1, I1, I1, I1]), 1, rng), None, "heavy"),
        ("obs6op[C3,1^5]_flip2", perturb_tournament(refl_blowup(obs6_op, [C3, I1, I1, I1, I1, I1]), 2, rng), None, "heavy"),
        ("obs6op[T2,T2,1^4]", refl_blowup(obs6_op, [T2, T2, I1, I1, I1, I1]), None, "heavy"),
        ("obs6op[T2,T2,1^4]_flip2", perturb_tournament(refl_blowup(obs6_op, [T2, T2, I1, I1, I1, I1]), 2, rng), None, "heavy"),
        ("obs6op[C3,T2,1^4](n=9)", refl_blowup(obs6_op, [C3, T2, I1, I1, I1, I1]), None, "medium"),
        ("obs6op[C3,T2,1^4]_f2", perturb_tournament(refl_blowup(obs6_op, [C3, T2, I1, I1, I1, I1]), 2, rng), None, "medium"),
        ("obs6op[C3,C3,1^4]_f2", perturb_tournament(refl_blowup(obs6_op, [C3, C3, I1, I1, I1, I1]), 2, rng), None, "medium"),
        ("obs6op[T2^6]_f3(n=12)", perturb_tournament(refl_blowup(obs6_op, [T2] * 6), 3, rng), None, "medium"),
        ("obs6op[C3^2,T2^2,1^2]", refl_blowup(obs6_op, [C3, C3, T2, T2, I1, I1]), None, "medium"),
    ]
    # High-diameter SC tournaments (diam >= 3, 4, 5) on n = 8, 9, 10, 11, 12, 14, 16!
    for nn, dt in [(8, 3), (8, 4), (9, 3), (9, 4), (10, 4), (11, 4), (12, 5), (14, 5), (16, 5)]:
        tourn_suite.append((f"HighDiamT_n{nn}_d{dt}", build_high_diam_tournament(nn, dt, rng), None, "medium" if nn <= 12 else "light"))
    # Random regular / near-regular tournaments n = 8..16
    for nn in [8, 9, 10, 11, 12, 13, 14, 15, 16]:
        cnt = 3 if nn <= 11 else 2
        for k in range(cnt):
            tourn_suite.append((f"NearRegT_n{nn}_{k}", build_near_reg_tournament(nn, rng), None, "medium" if nn <= 12 else "light"))

    for name, A, ew, bud in tourn_suite:
        st = UnivStruct(A)
        res = ruthless_attack(st, rng, extra_w=ew, budget=bud)
        entry = {"name": name, **st.info, "v_nondeg": res["best_v_nondeg"], "v_ageb": res["best_v_ageb"], "eta": res["best_eta"], "hit": res["hit"]}
        results["tournaments_and_blowups"].append(entry)
        if res["hit"]:
            record_ce(name, st, res)
        print(
            f"  {name:24s} (n={st.n:2d}, C3={st.info['c3_any']:3d}, d={st.info['diam']:2d}): "
            f"V_nondeg={res['best_v_nondeg']:+.6f} | V_ageb={res['best_v_ageb']:+.6f} | eta={res['best_eta']:+.6f}",
            flush=True,
        )

    # ======================================================================
    # BLOCK 2: EXHAUSTIVE & TARGETED DIGON-SURGERY ON obs6^op, G6_bip, G8_marc, H_2, H_3
    # ======================================================================
    print("\n" + "=" * 90, flush=True)
    print("BLOCK 2: DIGON-SURGERY ON obs6, obs6^op, G6_bip, G8_marc, H_2, H_3", flush=True)
    print("=" * 90, flush=True)

    surgery_hosts = [
        ("obs6", obs6, [np.array([14, 9, 4, 3, 11, 4], dtype=float)]),
        ("obs6^op", obs6_op, [np.array([14, 9, 4, 3, 11, 4], dtype=float)]),
        ("G6_bip", g6_bip, [np.array([3, 3, 3, 1, 1, 1], dtype=float), np.array([1, 1, 1, 2, 2, 2], dtype=float)]),
        ("G8_marc", g8_marc, [np.array([13, 20, 20, 4, 1, 1, 11, 11], dtype=float)]),
        ("H_2", h2, [np.array([30, 10, 19, 20, 17, 19, 10, 2, 4], dtype=float), np.array([31, 4, 38, 5, 27, 14, 12, 1, 18], dtype=float)]),
        ("H_3", h3, [np.array([41, 3, 42, 38, 32, 9, 42, 34, 2, 40, 1, 8], dtype=float)]),
    ]
    for hname, H, ew_list in surgery_hosts:
        nh = H.shape[0]
        # 2a. Exhaustive 1-digon additions (all pairs for n <= 9; 24 sampled pairs for H_3)
        pairs = [(i, j) for i in range(nh) for j in range(i + 1, nh)]
        if nh > 9:
            rng.shuffle(pairs)
            pairs = pairs[:24]
        max_v1 = -1e9
        max_ageb1 = -1e9
        max_eta1 = -1e9
        hits1 = 0
        for u, v in pairs:
            A_mod = H.copy()
            A_mod[u, v] = A_mod[v, u] = 1
            st = UnivStruct(A_mod)
            res = ruthless_attack(st, rng, extra_w=ew_list, budget="light" if nh <= 9 else "fast")
            max_v1 = max(max_v1, res["best_v_nondeg"])
            max_ageb1 = max(max_ageb1, res["best_v_ageb"])
            max_eta1 = max(max_eta1, res["best_eta"])
            if res["hit"]:
                hits1 += 1
                record_ce(f"{hname}+1dig({u},{v})", st, res)
        # 2b. Multi-digon additions (k = 2, 3, 4, 6 digons, 12 trials each) + 1-arc deletions
        max_vm = -1e9
        max_etam = -1e9
        hitsm = 0
        for kdig in [2, 3, 4, min(6, nh)]:
            for tr in range(8):
                A_mod = add_random_digons(H, kdig, rng)
                st = UnivStruct(A_mod)
                res = ruthless_attack(st, rng, extra_w=ew_list, budget="fast")
                max_vm = max(max_vm, res["best_v_nondeg"])
                max_etam = max(max_etam, res["best_eta"])
                if res["hit"]:
                    hitsm += 1
                    record_ce(f"{hname}+{kdig}dig_{tr}", st, res)
        print(
            f"  {hname:10s} (n={nh:2d}): 1-dig({len(pairs):2d} pairs) maxV={max_v1:+.6f} maxAgeb={max_ageb1:+.6f} hits={hits1} | "
            f"multi-dig(32) maxV={max_vm:+.6f} hits={hitsm}",
            flush=True,
        )
        results["digon_surgery"].append({
            "host": hname,
            "n": nh,
            "one_dig_tested": len(pairs),
            "one_dig_max_v": float(max_v1),
            "one_dig_max_ageb": float(max_ageb1),
            "one_dig_max_eta": float(max_eta1),
            "one_dig_hits": hits1,
            "multi_dig_tested": 32,
            "multi_dig_max_v": float(max_vm),
            "multi_dig_max_eta": float(max_etam),
            "multi_dig_hits": hitsm,
        })

    # ======================================================================
    # BLOCK 3: SEMICOMPLETE-MINUS-k & TOURNAMENTS + DIGONS (n = 8..14)
    # ======================================================================
    print("\n" + "=" * 90, flush=True)
    print("BLOCK 3: SEMICOMPLETE-MINUS-k & TOURNAMENTS + DIGONS (n = 8..14)", flush=True)
    print("=" * 90, flush=True)

    for family_name, mode_fn in [
        ("SemiComplete_minus_k", "semi_minus"),
        ("Tournament_plus_digons", "tourn_digons"),
    ]:
        for nn in [8, 9, 10, 11, 12, 14]:
            tested = 10 if nn <= 11 else 6
            mv, ma, me, hits = -1e9, -1e9, -1e9, 0
            for t in range(tested):
                A = build_random_reflexive(nn, rng, mode_fn)
                st = UnivStruct(A)
                res = ruthless_attack(st, rng, budget="light" if nn <= 10 else "fast")
                mv = max(mv, res["best_v_nondeg"])
                ma = max(ma, res["best_v_ageb"])
                me = max(me, res["best_eta"])
                if res["hit"]:
                    hits += 1
                    record_ce(f"{family_name}_n{nn}_{t}", st, res)
            print(
                f"  {family_name:24s} n={nn:2d} (x{tested:2d}): maxV={mv:+.6f} | maxAgeb={ma:+.6f} | maxEta={me:+.6f} | hits={hits}",
                flush=True,
            )
            results["semi_minus_and_tourn_digons"].append({
                "family": family_name,
                "n": nn,
                "tested": tested,
                "max_v": float(mv),
                "max_ageb": float(ma),
                "max_eta": float(me),
                "hits": hits,
            })

    # ======================================================================
    # BLOCK 4: NON-ABELIAN CAYLEY GRAPHS (D_5..D_8, A_4, Z_7 x| Z_3, S_4, SL_2(F_3))
    # ======================================================================
    print("\n" + "=" * 90, flush=True)
    print("BLOCK 4: NON-ABELIAN CAYLEY GRAPHS WITH NON-C3-FREE GENERATING SETS (ORIENTED & DIGON)", flush=True)
    print("=" * 90, flush=True)

    groups = [
        ("D_5", group_dihedral(5), [3, 4, 5]),
        ("D_6", group_dihedral(6), [4, 5, 6]),
        ("D_7", group_dihedral(7), [4, 6, 7]),
        ("D_8", group_dihedral(8), [5, 7, 8]),
        ("A_4", group_a4(), [4, 5, 6]),
        ("Z7_semi_Z3", group_z7_semi_z3(), [6, 8, 10]),
        ("S_4", group_s4(), [6, 9, 11]),
        ("SL2_F3", group_sl2_f3(), [6, 9, 11]),
    ]
    for gname, (mult, inv), degs in groups:
        gn = len(mult)
        for allow_dig in (False, True):
            tag_mode = "digon" if allow_dig else "oriented"
            mv, ma, me, hits, tested = -1e9, -1e9, -1e9, 0, 0
            c3_max, dig_max = 0, 0
            for d in degs:
                trials = 3 if gn <= 16 else 2
                for tr in range(trials):
                    S = sample_cayley_gens(mult, inv, rng, allow_digons=allow_dig, target_deg=d)
                    if not S:
                        continue
                    A = cayley_from_table(mult, S)
                    st = UnivStruct(A)
                    if st.info["c3_any"] == 0 and st.info["digons"] == 0:
                        # Force non-C3-free by adding a product of two generators if needed
                        continue
                    tested += 1
                    c3_max = max(c3_max, st.info["c3_any"])
                    dig_max = max(dig_max, st.info["digons"])
                    bud = "light" if gn <= 16 else "fast"
                    res = ruthless_attack(st, rng, budget=bud)
                    mv = max(mv, res["best_v_nondeg"])
                    ma = max(ma, res["best_v_ageb"])
                    me = max(me, res["best_eta"])
                    if res["hit"]:
                        hits += 1
                        record_ce(f"Cayley_{gname}_{tag_mode}_d{d}_{tr}", st, res)
            print(
                f"  {gname:11s} (n={gn:2d}, {tag_mode:8s}, x{tested:2d}, maxDig={dig_max:3d}, maxC3={c3_max:4d}): "
                f"maxV={mv:+.6f} | maxAgeb={ma:+.6f} | hits={hits} [{time.time()-t0:.1f}s]",
                flush=True,
            )
            results["nonabelian_cayley"].append({
                "group": gname,
                "n": gn,
                "mode": tag_mode,
                "tested": tested,
                "max_dig": dig_max,
                "max_c3": c3_max,
                "max_v": float(mv),
                "max_ageb": float(ma),
                "max_eta": float(me),
                "hits": hits,
            })

    # ======================================================================
    # BLOCK 5: CIRCULANTS (DIGONS + C3) & MASSIVE RANDOM SWEEP (n = 8..16)
    # ======================================================================
    print("\n" + "=" * 90, flush=True)
    print("BLOCK 5: DIGON+C3 CIRCULANTS & RANDOM REFLEXIVE SWEEP (n = 8..16)", flush=True)
    print("=" * 90, flush=True)

    circ_specs = [
        ("C8(1,7,2,3)", 8, [1, 7, 2, 3]),
        ("C8(1,2,3,5)", 8, [1, 2, 3, 5]),
        ("C9(1,8,2,4)", 9, [1, 8, 2, 4]),
        ("C10(1,9,2,3,4)", 10, [1, 9, 2, 3, 4]),
        ("C10(1,2,3,7,8)", 10, [1, 2, 3, 7, 8]),
        ("C12(1,11,2,3,5)", 12, [1, 11, 2, 3, 5]),
        ("C12(1,2,4,5,8)", 12, [1, 2, 4, 5, 8]),
        ("C14(1,13,2,3,5,6)", 14, [1, 13, 2, 3, 5, 6]),
        ("C16(1,15,2,3,5,7)", 16, [1, 15, 2, 3, 5, 7]),
    ]
    circ_res = []
    for cname, cn, csteps in circ_specs:
        A = build_circ(cn, csteps)
        st = UnivStruct(A)
        res = ruthless_attack(st, rng, budget="medium" if cn <= 12 else "light")
        if res["hit"]:
            record_ce(cname, st, res)
        circ_res.append({"name": cname, **st.info, "v_nondeg": res["best_v_nondeg"], "v_ageb": res["best_v_ageb"], "hit": res["hit"]})
        print(
            f"  {cname:20s} (n={cn:2d}, dig={st.info['digons']:2d}, C3={st.info['c3_any']:3d}): "
            f"V_nondeg={res['best_v_nondeg']:+.6f} | V_ageb={res['best_v_ageb']:+.6f}",
            flush=True,
        )
    results["circulant_and_random_sweep"]["circulants"] = circ_res

    for mode, count, n_list in [
        ("digon_rich", 100, [8, 9, 10, 11, 12, 14, 16]),
        ("oriented_c3", 80, [8, 9, 10, 11, 12, 14]),
        ("tournament", 60, [8, 9, 10, 11, 12, 14, 16]),
    ]:
        mv, ma, me, hits = -1e9, -1e9, -1e9, 0
        for k in range(count):
            nn = rng.choice(n_list)
            A = build_random_reflexive(nn, rng, mode)
            st = UnivStruct(A)
            res = ruthless_attack(st, rng, budget="fast")
            mv = max(mv, res["best_v_nondeg"])
            ma = max(ma, res["best_v_ageb"])
            me = max(me, res["best_eta"])
            if res["hit"]:
                hits += 1
                record_ce(f"rand_{mode}_n{nn}_{k}", st, res)
        print(
            f"  Random [{mode:12s}] (x{count:3d}, n in {n_list}): maxV={mv:+.6f} | maxAgeb={ma:+.6f} | hits={hits} [{time.time()-t0:.1f}s]",
            flush=True,
        )
        results["circulant_and_random_sweep"][mode] = {
            "tested": count,
            "n_list": n_list,
            "max_v": float(mv),
            "max_ageb": float(ma),
            "max_eta": float(me),
            "hits": hits,
        }

    # ======================================================================
    # BLOCK 6: JOINT BILEVEL EVOLUTIONARY (A, w, z) HUNTER (n = 8, 9, 10, 12, 14)
    # ======================================================================
    print("\n" + "=" * 90, flush=True)
    print("BLOCK 6: JOINT BILEVEL EVOLUTIONARY (A, w, z) HUNTER (n = 8, 9, 10, 12, 14)", flush=True)
    print("=" * 90, flush=True)

    evo_specs = [
        (8, "digon_rich", 40),
        (8, "tournament", 40),
        (9, "digon_rich", 35),
        (10, "digon_rich", 30),
        (10, "oriented_c3", 30),
        (12, "digon_rich", 24),
        (12, "tournament", 24),
        (14, "digon_rich", 18),
    ]
    for nn, emode, gens in evo_specs:
        parents = []
        hit_flag = False
        for _ in range(5):
            A = build_random_reflexive(nn, rng, emode)
            st = UnivStruct(A)
            res = ruthless_attack(st, rng, budget="fast")
            parents.append((res["best_v_nondeg"], A, res["best_w"], st.info))
            if res["hit"]:
                record_ce(f"evo_init_{emode}_n{nn}", st, res)
                hit_flag = True
                break
        if not hit_flag:
            for g in range(gens):
                parents.sort(key=lambda x: x[0], reverse=True)
                _, A_base, w_base, _ = rng.choice(parents[:3])
                A_mut = A_base.copy()
                for _ in range(rng.choice([1, 1, 2])):
                    i, j = rng.sample(range(nn), 2)
                    if emode == "tournament":
                        A_mut[i, j], A_mut[j, i] = A_mut[j, i], A_mut[i, j]
                    elif emode == "oriented_c3":
                        r = rng.randrange(3)
                        if r == 0:
                            A_mut[i, j], A_mut[j, i] = 1, 0
                        elif r == 1:
                            A_mut[i, j], A_mut[j, i] = 0, 1
                        else:
                            A_mut[i, j], A_mut[j, i] = 0, 0
                    else:
                        A_mut[i, j] = 1 - A_mut[i, j]
                st = UnivStruct(A_mut)
                ew = [np.array(w_base)] if w_base is not None else None
                res = ruthless_attack(st, rng, extra_w=ew, budget="fast")
                if res["hit"]:
                    record_ce(f"evo_{emode}_n{nn}_g{g}", st, res)
                    parents.append((res["best_v_nondeg"], A_mut, res["best_w"], st.info))
                    hit_flag = True
                    break
                if res["best_v_nondeg"] > parents[-1][0]:
                    parents[-1] = (res["best_v_nondeg"], A_mut, res["best_w"], st.info)
        parents.sort(key=lambda x: x[0], reverse=True)
        bv, _, _, binfo = parents[0]
        print(
            f"  Evo n={nn:2d} ({emode:11s}, {gens:2d} gens): best V_nondeg={bv:+.6f} "
            f"(dig={binfo['digons']:2d}, C3={binfo['c3_any']:3d}, d={binfo['diam']:2d}) hit={hit_flag} [{time.time()-t0:.1f}s]",
            flush=True,
        )
        results["graph_evo"].append({
            "n": nn,
            "mode": emode,
            "gens": gens,
            "best_v_nondeg": float(bv),
            "hit": hit_flag,
            **binfo,
        })

    with open(OUT_JSON, "w") as f:
        json.dump(results, f, indent=2)
    print("\n" + "=" * 90, flush=True)
    print(
        f"W3-M1-RED CRUCIBLE COMPLETE in {time.time() - t0:.1f}s | Counterexamples={len(results['counterexamples'])} | Saved -> {OUT_JSON}",
        flush=True,
    )
    print("=" * 90, flush=True)


if __name__ == "__main__":
    main()
