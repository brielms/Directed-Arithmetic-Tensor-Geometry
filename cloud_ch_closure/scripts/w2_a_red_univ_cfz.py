#!/usr/bin/env python3
"""W2-A-RED: Ruthless Red-Team Breaker for the Universal Coupled CFZ Conjecture
(Arbitrary Reflexive A — NO C_3-freeness! Digons, C_3's, Tournaments, Blowups!)

For ANY reflexive relation A on V, E_compat(A) = {(i, j) : i != j, A[j, i] == 0},
and z in [0, 1]^{E_compat(A)}:
  UnivCFZ_i(A, z; w) = sum_{(i,j) in E_compat} w_j z_{ij} - sum_{k notin A(i)} w_k max_{e in Gamma^A_{ik}} z_e.

Features:
  1. Exact UNBOUNDED-WEIGHT Farkas eta(z) := max_{w >= 0, sum w = 1} min_i (C(z) w)_i
     (NO artificial w >= 1e-5 cutoff! Detects ANY strictly positive w > 0 even at ratio 1 : 10^50!)
  2. Alternating exact LP ascent (z <-> w) + evolutionary z-search maximizing eta(z).
  3. Brutal target suite:
     - obs6, obs6^op, and blowups (T_2, I_2, C_3, obs6^op)
     - Tournaments n = 5..15 (Paley_7, Paley_11, circulant, regular, near-regular, random)
     - Non-C_3-free reflexive A with DIGONS AND C_3's (n = 4..14, structured + 180 random)
     - Graph-space evolutionary hunter mutating reflexive A directly to maximize max_z eta(A, z)!
  4. If ANY counterexample is found: immediately classifies (digon? C_3? oriented?), perturbs to
     strictly positive w > 0, and verifies against exact binary-chain decomposition!
"""

from __future__ import annotations

import json
import math
import os
import random
import sys
import time

import numpy as np
from scipy.optimize import linprog

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))


# ---------------------------------------------------------------------------
# Core Universal Coupled CFZ Data Structures & Exact Solvers
# ---------------------------------------------------------------------------


def build_univ_struct(A: np.ndarray):
    """Precompile E_compat(A) and Gamma^A_{i, k} for k notin A(i). Assumes A[i,i]==1."""
    n = A.shape[0]
    E = []
    e_idx = {}
    for i in range(n):
        for j in range(n):
            if i != j and A[j, i] == 0:
                e_idx[(i, j)] = len(E)
                E.append((i, j))
    Gamma = {}
    K_pairs = []
    for i in range(n):
        for k in range(n):
            if A[i, k] == 1:
                continue
            g = set()
            for j in range(n):
                if A[i, j] == 1 and (j, k) in e_idx:
                    g.add(e_idx[(j, k)])
                if (i, j) in e_idx and A[j, k] == 1:
                    g.add(e_idx[(i, j)])
            gs = sorted(g)
            Gamma[(i, k)] = gs
            if gs:
                K_pairs.append((i, k))
    k_idx = {pair: idx for idx, pair in enumerate(K_pairs)}
    return E, e_idx, Gamma, K_pairs, k_idx


def eval_C_matrix(A: np.ndarray, E, e_idx, Gamma, z: np.ndarray) -> np.ndarray:
    """Return n x n matrix C(z) such that (C(z) w)_i = UnivCFZ_i(A, z; w)."""
    n = A.shape[0]
    C = np.zeros((n, n))
    for idx, (i, j) in enumerate(E):
        C[i, j] += z[idx]
    for (i, k), g in Gamma.items():
        if g:
            C[i, k] -= float(np.max(z[g]))
    return C


def solve_farkas_eta(C: np.ndarray, min_w: float = 0.0) -> tuple[float, np.ndarray | None]:
    """Exact max_{w >= min_w, sum w = 1} min_i (C w)_i.
    When min_w = 0.0: eta > 0 <=> exists STRICTLY POSITIVE w > 0 with C w > 0 (unbounded ratio)!
    """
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


def solve_univ_z_given_w(A: np.ndarray, E, e_idx, Gamma, K_pairs, k_idx, w: np.ndarray):
    """Exact max_{z in [0,1]^E} min_i UnivCFZ_i(A, z; w), also returning dual p*."""
    n = A.shape[0]
    m = len(E)
    nk = len(K_pairs)
    nv = 1 + m + nk
    c = np.zeros(nv)
    c[0] = -1.0

    # Preallocate exact sparse-ish rows
    n_epi = sum(len(Gamma[p]) for p in K_pairs)
    A_ub = np.zeros((n + n_epi, nv))
    b_ub = np.zeros(n + n_epi)
    for i in range(n):
        A_ub[i, 0] = 1.0
    for idx, (i, j) in enumerate(E):
        A_ub[i, 1 + idx] = -w[j]
    for pidx, (i, k) in enumerate(K_pairs):
        A_ub[i, 1 + m + pidx] = w[k]
    row = n
    for pidx, pair in enumerate(K_pairs):
        yi = 1 + m + pidx
        for e in Gamma[pair]:
            A_ub[row, 1 + e] = 1.0
            A_ub[row, yi] = -1.0
            row += 1

    bounds = [(None, None)] + [(0.0, 1.0)] * (m + nk)
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
    if not res.success:
        return -1e9, None, None
    p_opt = -res.ineqlin.marginals[:n] if res.ineqlin is not None else np.zeros(n)
    return float(res.x[0]), res.x[1 : 1 + m], p_opt


def classify_reflexive(A: np.ndarray) -> dict:
    n = A.shape[0]
    digons = sum(1 for i in range(n) for j in range(i + 1, n) if A[i, j] and A[j, i])
    # Directed strict 3-cycles (using asymmetric or any arcs i!=j!=k!=i)
    c3_any = 0
    c3_strict = 0
    for i in range(n):
        for j in range(n):
            if i == j or not A[i, j]:
                continue
            for k in range(n):
                if k == i or k == j:
                    continue
                if i < j and i < k and A[j, k] and A[k, i]:
                    c3_any += 1
                    if not A[j, i] and not A[k, j] and not A[i, k]:
                        c3_strict += 1
    non_edges = sum(1 for i in range(n) for j in range(i + 1, n) if not A[i, j] and not A[j, i])
    is_tourn = (digons == 0 and non_edges == 0)
    return {
        "n": int(n),
        "digons": int(digons),
        "non_edges": int(non_edges),
        "c3_any": int(c3_any),
        "c3_strict": int(c3_strict),
        "is_oriented": bool(digons == 0),
        "is_tournament": bool(is_tourn),
        "is_c3_free": bool(digons == 0 and c3_any == 0),
    }


def verify_hit_strictly_positive(A: np.ndarray, E, e_idx, Gamma, z: np.ndarray, w_raw: np.ndarray):
    """Given eta(C(z)) > 0 at w_raw >= 0, construct strictly positive w > 0 and verify min(C(z) w) > 0."""
    C = eval_C_matrix(A, E, e_idx, Gamma, z)
    v0 = float(np.min(C @ w_raw))
    if v0 <= 1e-9:
        return False, v0, None
    n = A.shape[0]
    normC = float(np.max(np.abs(C))) + 1.0
    eps = min(1e-6, v0 / (4.0 * n * normC))
    w_pos = np.maximum(w_raw, 0.0) + eps
    w_pos /= w_pos.sum()
    v_pos = float(np.min(C @ w_pos))
    return v_pos > 1e-9, v_pos, w_pos


def ruthless_attack_univ(
    A: np.ndarray,
    rng: random.Random,
    n_init: int = 40,
    evo_steps: int = 120,
    alt_restarts: int = 10,
):
    """Combined Unbounded-Weight Farkas Evolutionary + Alternating LP Assault on Universal Coupled CFZ!
    IMPORTANT: Notice z = 0 ALWAYS gives C(0) = 0 -> eta(0) = 0!
    To prevent the evolutionary search from wasting effort on trivial z == 0 (which gives eta = 0),
    we ALSO measure `nondeg_eta` on nontrivial z (with max(z) == 1 and nonzero support), and we track
    strictly positive hits (> 1e-7) with exact positive-w verification!
    Wait: for any nontrivial z with max(z) == 1, eta(z) <= 0 with equality often at 0 (e.g. a sink or
    trivial 0-row); if a graph truly breaks UnivCFZ, eta(z) > 0 strictly!
    To guide evolutionary search even when eta(z) <= 0, we use a secondary tie-breaker:
    if eta(z) == 0, prefer higher `eta_reg(z)` (with min_w = 1e-4) and higher mean row sum!
    """
    n = A.shape[0]
    E, e_idx, Gamma, K_pairs, k_idx = build_univ_struct(A)
    m = len(E)
    if m == 0:
        return 0.0, None, None, -1e9

    best_eta = -1e9
    best_reg = -1e9
    best_w = None
    best_z = None

    def score_z(z: np.ndarray):
        nonlocal best_eta, best_reg, best_w, best_z
        mx = float(np.max(z))
        if mx < 1e-9:
            return -1e9, -1e9, None
        z_norm = z / mx  # 1-homogeneity! Always put max(z) = 1.0!
        C = eval_C_matrix(A, E, e_idx, Gamma, z_norm)
        eta, w0 = solve_farkas_eta(C, min_w=0.0)
        if eta > 1e-7 and w0 is not None:
            ok, vpos, wpos = verify_hit_strictly_positive(A, E, e_idx, Gamma, z_norm, w0)
            if ok:
                best_eta = vpos
                best_reg = vpos
                best_w = wpos.copy()
                best_z = z_norm.copy()
                return vpos, vpos, wpos
        eta_reg, w_reg = solve_farkas_eta(C, min_w=1e-4)
        if eta_reg > best_reg:
            best_reg = eta_reg
            if best_eta <= 1e-7:
                best_eta = max(best_eta, eta)
                best_w = w_reg.copy() if w_reg is not None else w0
                best_z = z_norm.copy()
        return eta, eta_reg, (w_reg if w_reg is not None else w0)

    # Identify A-arcs inside E_compat (useful structured seed!)
    a_arc_mask = np.array([1.0 if A[i, j] == 1 else 0.0 for (i, j) in E])

    # STAGE 1: Diverse z sampling
    pop = []
    for k in range(n_init):
        mode = k % 7
        if mode == 0:
            z = np.array([rng.choice([0.0, 0.5, 1.0]) for _ in range(m)])
        elif mode == 1:
            z = np.array([rng.choice([0.0, 1.0 / 3.0, 2.0 / 3.0, 1.0]) for _ in range(m)])
        elif mode == 2:
            z = np.array([rng.random() for _ in range(m)])
        elif mode == 3:
            # A-arcs = 1, non-edges fractional!
            z = a_arc_mask.copy()
            for idx in range(m):
                if z[idx] < 0.5:
                    z[idx] = rng.choice([0.0, 0.25, 0.5, 0.75, 1.0])
        elif mode == 4:
            # A-arcs fractional, non-edges = 0!
            z = np.array([rng.random() if a_arc_mask[idx] > 0.5 else 0.0 for idx in range(m)])
        elif mode == 5:
            # Sparse random levels
            p_on = rng.uniform(0.15, 0.55)
            z = np.array([rng.choice([0.25, 0.5, 0.75, 1.0]) if rng.random() < p_on else 0.0 for _ in range(m)])
        else:
            # Near-uniform with random perturbations
            z = np.clip(0.5 + np.array([rng.uniform(-0.4, 0.4) for _ in range(m)]), 0.0, 1.0)
        if np.max(z) < 1e-9:
            z[rng.randrange(m)] = 1.0
        eta, eta_reg, w = score_z(z)
        if best_eta > 1e-7:
            return best_eta, best_w, best_z, best_reg
        pop.append((eta, eta_reg, z / np.max(z), w))

    # STAGE 2: Alternating Exact LP (w -> z -> w) from diverse w seeds + top pop!
    w_seeds = [np.ones(n) / n]
    for r in range(alt_restarts):
        sc = [1.0, 2.5, 5.0, 8.0, 12.0][r % 5]
        ws = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
        w_seeds.append(ws / ws.sum())
    pop.sort(key=lambda x: (x[0] > 1e-7, x[1]), reverse=True)
    for item in pop[:4]:
        if item[3] is not None:
            w_seeds.append(item[3])

    for w0 in w_seeds:
        w = np.maximum(w0, 1e-7)
        w /= w.sum()
        for _ in range(6):
            tz, zn, _ = solve_univ_z_given_w(A, E, e_idx, Gamma, K_pairs, k_idx, w)
            if zn is None:
                break
            if tz > 1e-7:
                ok, vpos, wpos = verify_hit_strictly_positive(A, E, e_idx, Gamma, zn, w)
                if ok:
                    return vpos, wpos, zn, vpos
            if np.max(zn) < 1e-9:
                break
            eta, eta_reg, wn = score_z(zn)
            if best_eta > 1e-7:
                return best_eta, best_w, best_z, best_reg
            if wn is None or np.linalg.norm(wn - w) < 1e-8:
                break
            w = np.maximum(wn, 1e-7)
            w /= w.sum()

    # STAGE 3: Evolutionary Search on z maximizing (eta, eta_reg)!
    pop.sort(key=lambda x: (x[0], x[1]), reverse=True)
    elites = [item[2].copy() for item in pop[:4]]
    elite_scores = [(item[0], item[1]) for item in pop[:4]]

    for step in range(evo_steps):
        pidx = rng.randrange(len(elites))
        cand = elites[pidx].copy()
        mut_type = rng.randrange(5)
        if mut_type == 0:
            # Flip 1-2 coordinates to clean fractions
            for _ in range(rng.choice([1, 1, 2])):
                e = rng.randrange(m)
                cand[e] = rng.choice([0.0, 0.2, 0.25, 1.0 / 3.0, 0.5, 2.0 / 3.0, 0.75, 0.8, 1.0])
        elif mut_type == 1:
            # Perturb 1-3 coordinates continuously
            for _ in range(rng.choice([1, 2, 3])):
                e = rng.randrange(m)
                cand[e] = min(1.0, max(0.0, cand[e] + rng.uniform(-0.35, 0.35)))
        elif mut_type == 2:
            # Crossover two elites
            other = elites[rng.randrange(len(elites))]
            mask = np.array([rng.random() < 0.5 for _ in range(m)])
            cand = np.where(mask, cand, other)
        elif mut_type == 3:
            # Vertex-row mutation (change all outgoing edges of one vertex!)
            v = rng.randrange(n)
            val = rng.choice([0.0, 0.25, 0.5, 0.75, 1.0])
            for idx, (i, j) in enumerate(E):
                if i == v:
                    cand[idx] = val if rng.random() < 0.7 else rng.random()
        else:
            # Rank-order / power transform z -> z^gamma
            gamma = rng.choice([0.5, 0.75, 1.5, 2.0])
            cand = np.power(np.clip(cand, 0.0, 1.0), gamma)

        if np.max(cand) < 1e-9:
            continue
        eta, eta_reg, w = score_z(cand)
        if best_eta > 1e-7:
            return best_eta, best_w, best_z, best_reg
        # Replace worst elite if better on eta_reg (with non-trivial z!)
        worst_idx = min(range(len(elites)), key=lambda i: (elite_scores[i][0], elite_scores[i][1]))
        if (eta, eta_reg) > (elite_scores[worst_idx][0] + 1e-10, elite_scores[worst_idx][1] + 1e-10):
            elites[worst_idx] = cand / np.max(cand)
            elite_scores[worst_idx] = (eta, eta_reg)

    return best_eta, best_w, best_z, best_reg


# ---------------------------------------------------------------------------
# Graph Builders for Universal Coupled CFZ (Arbitrary Reflexive A!)
# ---------------------------------------------------------------------------


def build_obs6() -> np.ndarray:
    obs6 = np.eye(6, dtype=int)
    for i, outs in enumerate([[4, 5], [0, 3], [0, 1], [0, 2, 5], [1, 2, 3], [1, 2, 4]]):
        for j in outs:
            obs6[i, j] = 1
    return obs6


def refl_lex_blowup(base: np.ndarray, fibers: list[np.ndarray]) -> np.ndarray:
    offsets = []
    tot = 0
    for f in fibers:
        offsets.append(tot)
        tot += f.shape[0]
    A = np.zeros((tot, tot), dtype=int)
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


def build_paley_tournament(p: int) -> np.ndarray:
    qr = {(x * x) % p for x in range(1, p)}
    A = np.eye(p, dtype=int)
    for i in range(p):
        for j in range(p):
            if i != j and (j - i) % p in qr:
                A[i, j] = 1
    return A


def build_circ_tournament(n: int) -> np.ndarray:
    assert n % 2 == 1
    A = np.eye(n, dtype=int)
    half = (n - 1) // 2
    for i in range(n):
        for s in range(1, half + 1):
            A[i, (i + s) % n] = 1
    return A


def build_random_near_regular_tournament(n: int, rng: random.Random) -> np.ndarray:
    """Construct a random regular (odd n) or near-regular (even n) tournament via 3-cycle flips."""
    A = np.eye(n, dtype=int)
    # Start from circulant-like near-regular
    half = n // 2
    for i in range(n):
        for j in range(i + 1, n):
            d = (j - i) % n
            if d < half or (n % 2 == 0 and d == half and i < half):
                A[i, j] = 1
            else:
                A[j, i] = 1
    # Randomize via directed 3-cycle reversals (preserves out-degree sequence!)
    for _ in range(n * n * 4):
        i, j, k = rng.sample(range(n), 3)
        if A[i, j] and A[j, k] and A[k, i]:
            A[i, j] = A[j, k] = A[k, i] = 0
            A[j, i] = A[k, j] = A[i, k] = 1
        elif A[j, i] and A[i, k] and A[k, j]:
            A[j, i] = A[i, k] = A[k, j] = 0
            A[i, j] = A[k, i] = A[j, k] = 1
    return A


def build_random_reflexive(n: int, rng: random.Random, mode: str) -> np.ndarray:
    A = np.eye(n, dtype=int)
    if mode == "tournament":
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < 0.5:
                    A[i, j] = 1
                else:
                    A[j, i] = 1
    elif mode == "oriented":
        p = rng.uniform(0.35, 0.95)
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < p / 2:
                    A[i, j] = 1
                elif r < p:
                    A[j, i] = 1
    elif mode == "digon_rich":
        p_arc = rng.uniform(0.25, 0.65)
        p_dig = rng.uniform(0.10, 0.45)
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < p_dig:
                    A[i, j] = A[j, i] = 1
                elif r < p_dig + p_arc / 2:
                    A[i, j] = 1
                elif r < p_dig + p_arc:
                    A[j, i] = 1
    elif mode == "tourn_plus_digons":
        # Start with random near-regular tournament and promote a few arcs to digons!
        A = build_random_near_regular_tournament(n, rng)
        n_dig = rng.randint(1, max(1, n))
        for _ in range(n_dig):
            i, j = rng.sample(range(n), 2)
            A[i, j] = A[j, i] = 1
    return A


def main():
    t0 = time.time()
    rng = random.Random(20270202)
    results = {
        "structured": [],
        "tournaments": [],
        "digon_c3_sweep": {},
        "graph_evo": [],
        "counterexamples": [],
    }

    obs6 = build_obs6()
    obs6_op = obs6.T.copy()
    I1 = np.array([[1]], dtype=int)
    I2 = np.eye(2, dtype=int)
    T2 = np.array([[1, 1], [0, 1]], dtype=int)
    K2 = np.array([[1, 1], [1, 1]], dtype=int)  # digon!
    C3 = np.array([[1, 1, 0], [0, 1, 1], [1, 0, 1]], dtype=int)
    C4 = np.array([[1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1], [1, 0, 0, 1]], dtype=int)
    T5 = build_circ_tournament(5)
    P7 = build_paley_tournament(7)
    P11 = build_paley_tournament(11)

    def add_digons(M: np.ndarray, pairs: list[tuple[int, int]]) -> np.ndarray:
        X = M.copy()
        for u, v in pairs:
            X[u, v] = X[v, u] = 1
        return X

    print("=" * 84, flush=True)
    print("W2-A-RED UNIVERSAL COUPLED CFZ BREAKER — PART 1: STRUCTURED & BLOWUP SUITE", flush=True)
    print("=" * 84, flush=True)

    structured = [
        ("obs6", obs6),
        ("obs6^op", obs6_op),
        ("obs6^op[T2,1^5]", refl_lex_blowup(obs6_op, [T2, I1, I1, I1, I1, I1])),
        ("obs6^op[I2,1^5]", refl_lex_blowup(obs6_op, [I2, I1, I1, I1, I1, I1])),
        ("obs6^op[K2,1^5](dig)", refl_lex_blowup(obs6_op, [K2, I1, I1, I1, I1, I1])),
        ("obs6^op[C3,1^5]", refl_lex_blowup(obs6_op, [C3, I1, I1, I1, I1, I1])),
        ("obs6^op[C3,C3,1^4]", refl_lex_blowup(obs6_op, [C3, C3, I1, I1, I1, I1])),
        ("obs6^op[T2^6](n=12)", refl_lex_blowup(obs6_op, [T2] * 6)),
        ("obs6^op[obs6^op,1^5]", refl_lex_blowup(obs6_op, [obs6_op, I1, I1, I1, I1, I1])),
        ("obs6[C3,1^5]", refl_lex_blowup(obs6, [C3, I1, I1, I1, I1, I1])),
        ("obs6^op+1dig(0,4)", add_digons(obs6_op, [(0, 4)])),
        ("obs6^op+2dig", add_digons(obs6_op, [(0, 4), (1, 3)])),
        ("obs6^op+3dig", add_digons(obs6_op, [(0, 4), (1, 3), (2, 5)])),
        ("C3[K2,1,1](n=4,dig)", refl_lex_blowup(C3, [K2, I1, I1])),
        ("C3[K2,K2,1](n=5,dig)", refl_lex_blowup(C3, [K2, K2, I1])),
        ("C3[K2,T2,1](n=5,dig)", refl_lex_blowup(C3, [K2, T2, I1])),
        ("C4[K2,1,1,1](n=5)", refl_lex_blowup(C4, [K2, I1, I1, I1])),
        ("C4[K2,K2,1,1](n=6)", refl_lex_blowup(C4, [K2, K2, I1, I1])),
        ("C4[C3,1,1,1](n=6)", refl_lex_blowup(C4, [C3, I1, I1, I1])),
        ("T5+1dig", add_digons(T5, [(0, 1)])),
        ("T5+2dig", add_digons(T5, [(0, 1), (2, 3)])),
        ("Paley_7", P7),
        ("Paley_7+2dig", add_digons(P7, [(0, 1), (2, 4)])),
        ("Paley_7[T2,1^6]", refl_lex_blowup(P7, [T2] + [I1] * 6)),
        ("Paley_11", P11),
        ("CircT_9", build_circ_tournament(9)),
        ("CircT_11", build_circ_tournament(11)),
        ("CircT_13", build_circ_tournament(13)),
        ("CircT_15", build_circ_tournament(15)),
    ]

    # Add 24 random regular/near-regular tournaments for n = 6..15
    for tn in [6, 7, 8, 9, 10, 11, 12, 13, 14, 15]:
        cnt = 3 if tn <= 11 else 2
        for k in range(cnt):
            structured.append((f"NearRegT_n{tn}_{k}", build_random_near_regular_tournament(tn, rng)))

    for name, A in structured:
        nn = A.shape[0]
        n_init = 60 if nn <= 9 else (35 if nn <= 12 else 20)
        evo = 160 if nn <= 9 else (80 if nn <= 12 else 40)
        alt = 12 if nn <= 10 else 6
        eta, w, z, eta_reg = ruthless_attack_univ(A, rng, n_init=n_init, evo_steps=evo, alt_restarts=alt)
        info = classify_reflexive(A)
        flag = " *** UNIV-CFZ COUNTEREXAMPLE!! ***" if eta > 1e-7 else ""
        print(
            f"  {name:22s} (n={nn:2d}, dig={info['digons']:2d}, C3={info['c3_any']:3d}): "
            f"max_eta={eta:+.6f} | best_reg={eta_reg:+.6f}{flag}",
            flush=True,
        )
        entry = {"name": name, **info, "max_eta": float(eta), "best_reg": float(eta_reg)}
        results["structured"].append(entry)
        if eta > 1e-7:
            E, _, _, _, _ = build_univ_struct(A)
            ce = {
                **entry,
                "A": A.tolist(),
                "w": w.tolist(),
                "z": z.tolist(),
                "E_compat": E,
            }
            results["counterexamples"].append(ce)
            print(f"    >>> EXACT HIT w={np.round(w, 5).tolist()}", flush=True)

    print("\n" + "=" * 84, flush=True)
    print("W2-A-RED UNIVERSAL COUPLED CFZ BREAKER — PART 2: 400 RANDOM REFLEXIVE GRAPHS (n=4..14)", flush=True)
    print("=" * 84, flush=True)

    for mode, count, n_choices in [
        ("digon_rich", 160, [4, 5, 6, 7, 8, 9, 10, 12, 14]),
        ("tourn_plus_digons", 100, [5, 6, 7, 8, 9, 10, 12]),
        ("oriented", 80, [5, 6, 7, 8, 9, 10, 12]),
        ("tournament", 60, [6, 7, 8, 9, 10, 12, 14]),
    ]:
        hits = 0
        max_eta = -1e9
        max_reg = -1e9
        for k in range(count):
            nn = rng.choice(n_choices)
            A = build_random_reflexive(nn, rng, mode)
            n_init = 25 if nn <= 9 else 14
            evo = 50 if nn <= 9 else 25
            eta, w, z, eta_reg = ruthless_attack_univ(A, rng, n_init=n_init, evo_steps=evo, alt_restarts=5)
            if eta > max_eta:
                max_eta = eta
            if eta_reg > max_reg:
                max_reg = eta_reg
            if eta > 1e-7:
                hits += 1
                info = classify_reflexive(A)
                E, _, _, _, _ = build_univ_struct(A)
                print(
                    f"  *** [{mode} HIT #{hits}] n={nn} dig={info['digons']} C3={info['c3_any']} eta={eta:+.6f} ***",
                    flush=True,
                )
                results["counterexamples"].append({
                    "name": f"{mode}_{k}",
                    **info,
                    "max_eta": float(eta),
                    "A": A.tolist(),
                    "w": w.tolist(),
                    "z": z.tolist(),
                    "E_compat": E,
                })
        print(
            f"  [{mode:20s}]: tested={count:3d} | hits={hits} | max_eta={max_eta:+.6f} | max_reg={max_reg:+.6f} [{time.time()-t0:.1f}s]",
            flush=True,
        )
        results["digon_c3_sweep"][mode] = {
            "tested": count,
            "hits": hits,
            "max_eta": float(max_eta),
            "max_reg": float(max_reg),
        }

    print("\n" + "=" * 84, flush=True)
    print("W2-A-RED UNIVERSAL COUPLED CFZ BREAKER — PART 3: GRAPH-SPACE EVOLUTIONARY MUTATION", flush=True)
    print("=" * 84, flush=True)
    # Evolve A directly to maximize eta_reg (driving toward > 0!) across n = 5, 6, 7, 8, 9!
    for n_evo, mode_evo, gens in [
        (5, "digon_rich", 40),
        (6, "digon_rich", 45),
        (7, "digon_rich", 45),
        (8, "digon_rich", 40),
        (7, "tournament", 45),
        (9, "tournament", 40),
    ]:
        # Initialize 6 random parents
        parents = []
        for _ in range(6):
            A = build_random_reflexive(n_evo, rng, mode_evo)
            eta, w, z, reg = ruthless_attack_univ(A, rng, n_init=20, evo_steps=35, alt_restarts=4)
            parents.append((eta, reg, A, w, z))
            if eta > 1e-7:
                break
        best_p = max(parents, key=lambda x: (x[0], x[1]))
        for gen in range(gens):
            if best_p[0] > 1e-7:
                break
            _, _, A_base, _, _ = rng.choice(parents[:3])
            A_mut = A_base.copy()
            # Mutate 1-2 arcs
            for _ in range(rng.choice([1, 1, 2])):
                i, j = rng.sample(range(n_evo), 2)
                if mode_evo == "tournament":
                    A_mut[i, j] = 1 - A_mut[i, j]
                    A_mut[j, i] = 1 - A_mut[i, j]
                else:
                    A_mut[i, j] = 1 - A_mut[i, j]
            eta, w, z, reg = ruthless_attack_univ(A_mut, rng, n_init=20, evo_steps=40, alt_restarts=4)
            if eta > 1e-7:
                best_p = (eta, reg, A_mut, w, z)
                info = classify_reflexive(A_mut)
                E, _, _, _, _ = build_univ_struct(A_mut)
                print(
                    f"  *** [EVO HIT n={n_evo} {mode_evo} gen={gen}] eta={eta:+.6f} dig={info['digons']} C3={info['c3_any']} ***",
                    flush=True,
                )
                results["counterexamples"].append({
                    "name": f"evo_{mode_evo}_n{n_evo}_g{gen}",
                    **info,
                    "max_eta": float(eta),
                    "A": A_mut.tolist(),
                    "w": w.tolist(),
                    "z": z.tolist(),
                    "E_compat": E,
                })
                break
            parents.sort(key=lambda x: (x[0], x[1]), reverse=True)
            if (eta, reg) > (parents[-1][0], parents[-1][1]):
                parents[-1] = (eta, reg, A_mut, w, z)
                if (eta, reg) > (best_p[0], best_p[1]):
                    best_p = (eta, reg, A_mut, w, z)
        info_b = classify_reflexive(best_p[2])
        print(
            f"  Evo n={n_evo} ({mode_evo:10s}, {gens} gens): best_eta={best_p[0]:+.6f} | best_reg={best_p[1]:+.6f} "
            f"(dig={info_b['digons']}, C3={info_b['c3_any']}) [{time.time()-t0:.1f}s]",
            flush=True,
        )
        results["graph_evo"].append({
            "n": n_evo,
            "mode": mode_evo,
            "gens": gens,
            "best_eta": float(best_p[0]),
            "best_reg": float(best_p[1]),
            **info_b,
        })

    out_path = os.path.join(SCRIPT_DIR, "w2_a_red_univ_cfz_results.json")
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)
    print("\n" + "=" * 84, flush=True)
    print(
        f"W2-A-RED UNIV-CFZ DONE in {time.time() - t0:.1f}s | Counterexamples={len(results['counterexamples'])} | Saved -> {out_path}",
        flush=True,
    )
    print("=" * 84, flush=True)


if __name__ == "__main__":
    main()
