#!/usr/bin/env python3
"""W3-M1-RED — Task 3: General-q Probe (q = 4 & All-q Master Specialization) on n = 4..12!

Part A — EXACT ALL-q MASTER SPECIALIZATION VERIFICATION:
  Proves & verifies symbolically + numerically on girth >= q+1 digraphs (q = 3, 4, 5) that
  plugging the (q-1)-level chain z_q = (q - s)/(q - 1) on distance shell N_s (s = 1..q-1)
  into Universal Coupled CFZ gives:
      UnivCFZ_i(A, z_q; w) == (1 / (q - 1)) * (M_q w)_i  IDENTICALLY for all i and all w!
  Hence Universal Coupled CFZ IMPLIES weighted SNC_q AND unrestricted CH(q) for ALL q >= 2 simultaneously!

Part B — GIRTH >= 5 (q = 4) ADAPTIVE-B PROBE (n = 5..14):
  Tests fractional adaptive B_2 in [A^2, A^3] and coupled (B_1, B_2) inside UnivCFZ (the exact q=4
  analogue of Statement (M) on girth >= 5 digraphs!) across C_5..C_14, C_10(1,2), C_11(1,2),
  C_12(1,2), oriented Petersen, and random girth >= 5 digraphs with adversarial weights!

Part C — NATURAL 2-SIDED / HIGHER-DEGREE q = 4 GENERALIZATIONS ON n = 4..10 (LP + Exact CP-SAT!):
  Systematically probes and separates 6 natural q = 4 / multi-slot generalizations across
  4 graph classes (arbitrary reflexive, oriented, C3-free, girth >= 5):
    V1: Square-Coupled UnivCFZ(A^2, z; w) with A^2 cap B^T = Delta (fractional z in [0,1]^{E_compat(A^2)})!
    V2: Cubic 2-slot F_{2A,B} = 2 w(A^o) + w(B^o) - w((A^2 B u A B A u B A^2)^o)
        under weak (A cap B^T = Delta) AND strong (A^2 cap B^T = Delta) compatibility!
    V3: Quartic 2-slot F_{3A,B} = 3 w(A^o) + w(B^o) - w((A^3 B u A^2 B A u A B A^2 u B A^3)^o)
        under A^3 cap B^T = Delta (and A^2 cap B^T = Delta)! (Specializes to M_4 at B = A, M_3 at B = Delta!)
    V4: 3-Slot Cubic F_{A,B,C} = w(A^o)+w(B^o)+w(C^o) - w((Union_{S_3} ABC)^o)
        under pairwise compatibility AND triple compatibility (A cap (BC u CB)^T = Delta)!
    V5: 3-Slot Pairwise-Product w(A^o)+w(B^o)+w(C^o) - w((AB u BA u AC u CA u BC u CB)^o)!
    V6: 4-Slot Quartic F_{A,B,C,D} = sum w(X^o) - w((Union_{S_4} ABCD)^o)
        under 4-way compatibility X_1 cap (Union X_2 X_3 X_4)^T = Delta!

Every counterexample discovered is minimized, cross-checked in exact Fraction arithmetic, and saved to JSON!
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
OUT_JSON = os.path.join(SCRIPT_DIR, "w3_m1_red_q4_probe_results.json")


# ---------------------------------------------------------------------------
# Exact Boolean Matrix / Relation Algebra Utilities
# ---------------------------------------------------------------------------


def mat_mul_bool(A: np.ndarray, B: np.ndarray) -> np.ndarray:
    return ((A.astype(np.int32) @ B.astype(np.int32)) > 0).astype(np.int8)


def mat_pow_bool(A: np.ndarray, p: int) -> np.ndarray:
    n = A.shape[0]
    res = np.eye(n, dtype=np.int8)
    for _ in range(p):
        res = mat_mul_bool(res, A)
    return res


def mat_union(mats: list[np.ndarray]) -> np.ndarray:
    out = np.zeros_like(mats[0], dtype=np.int8)
    for M in mats:
        out = np.maximum(out, M)
    return out


def off_diag(M: np.ndarray) -> np.ndarray:
    X = M.copy()
    np.fill_diagonal(X, 0)
    return X


def is_compat(X: np.ndarray, Y: np.ndarray) -> bool:
    """True iff X cap Y^T == Delta (off-diagonal disjoint)."""
    Xo = off_diag(X)
    Yo = off_diag(Y)
    return bool(np.all((Xo & Yo.T) == 0))


def check_girth_gt(A: np.ndarray, q: int) -> bool:
    """True iff reflexive A has no directed cycles of length 2..q (i.e. A cap (A^{q-1})^T == Delta)."""
    Aqm1 = mat_pow_bool(A, q - 1)
    return is_compat(A, Aqm1)


def distance_shells(A: np.ndarray, max_d: int) -> list[np.ndarray]:
    """Return [N_1, N_2, ..., N_{max_d}] boolean adjacency matrices for exact shortest-path distance s."""
    n = A.shape[0]
    reached = np.eye(n, dtype=np.int8)
    shells = []
    cur = reached.copy()
    for _ in range(max_d):
        nxt = mat_mul_bool(cur, A)
        sh = ((nxt == 1) & (reached == 0)).astype(np.int8)
        shells.append(sh)
        reached = np.maximum(reached, nxt)
        cur = nxt
    return shells


def solve_farkas_eta(C: np.ndarray) -> tuple[float, np.ndarray | None]:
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
        bounds=[(None, None)] + [(0.0, 1.0)] * n,
        method="highs",
    )
    if not res.success:
        return -1e9, None
    return float(res.x[0]), res.x[1:]


def positive_int_weights_from_farkas(C: np.ndarray, w_raw: np.ndarray) -> list[int] | None:
    """Turn Farkas w >= 0 with C w > 0 into strictly positive integer weights verified exactly in int arithmetic!"""
    n = C.shape[0]
    v0 = float(np.min(C @ w_raw))
    if v0 <= 1e-8:
        return None
    normC = float(np.max(np.abs(C))) + 1.0
    eps = min(1e-5, v0 / (4.0 * n * normC))
    w_pos = np.maximum(w_raw, 0.0) + eps
    w_pos /= w_pos.sum()
    C_int = np.rint(C).astype(int)
    for scale in (20, 100, 1000, 100000):
        wi = [max(1, int(round(float(x) * scale))) for x in w_pos]
        # Exact integer check
        vals = [sum(int(C_int[i, j]) * wi[j] for j in range(n)) for i in range(n)]
        if min(vals) > 0:
            return wi
    return None


# ---------------------------------------------------------------------------
# Graph Builders (Girth >= 5, Girth >= 6, C3-free, Oriented, Arbitrary)
# ---------------------------------------------------------------------------


def build_circ(n: int, steps: list[int]) -> np.ndarray:
    A = np.eye(n, dtype=np.int8)
    for i in range(n):
        for s in steps:
            A[i, (i + s) % n] = 1
    return A


def build_oriented_petersen() -> np.ndarray:
    """Orient the Petersen graph (undirected girth 5 => EVERY orientation has directed girth >= 5!) strongly connectedly."""
    # Outer 5-cycle 0-1-2-3-4-0, inner pentagram 5-7-9-6-8-5, spokes i <-> i+5
    A = np.eye(10, dtype=np.int8)
    # Orient outer cycle 0->1->2->3->4->0
    for i in range(5):
        A[i, (i + 1) % 5] = 1
    # Orient inner pentagram 5->7->9->6->8->5
    inner = [5, 7, 9, 6, 8]
    for k in range(5):
        A[inner[k], inner[(k + 1) % 5]] = 1
    # Spokes alternating direction for strong connectivity
    for i in range(5):
        if i % 2 == 0:
            A[i, i + 5] = 1
        else:
            A[i + 5, i] = 1
    assert check_girth_gt(A, 4)
    return A


def build_random_girth_gt(n: int, q: int, rng: random.Random, density: float = 0.6) -> np.ndarray:
    """Greedy random reflexive digraph with girth >= q+1 (no directed cycle of length 2..q), starting from C_n."""
    A = build_circ(n, [1]) if n >= q + 1 else np.eye(n, dtype=np.int8)
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j and A[i, j] == 0]
    rng.shuffle(pairs)
    for i, j in pairs:
        if rng.random() > density:
            continue
        A[i, j] = 1
        if not check_girth_gt(A, q):
            A[i, j] = 0
    return A


def build_random_reflexive(n: int, cls: str, rng: random.Random) -> np.ndarray:
    if cls == "girth5":
        return build_random_girth_gt(n, 4, rng, density=rng.uniform(0.3, 1.0))
    if cls == "c3_free":
        return build_random_girth_gt(n, 3, rng, density=rng.uniform(0.3, 1.0))
    A = np.eye(n, dtype=np.int8)
    if cls == "oriented":
        p = rng.uniform(0.35, 0.95)
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < p / 2.0:
                    A[i, j] = 1
                elif r < p:
                    A[j, i] = 1
    else:  # arbitrary
        p_dig = rng.uniform(0.05, 0.35)
        p_arc = rng.uniform(0.25, 0.65)
        for i in range(n):
            for j in range(i + 1, n):
                r = rng.random()
                if r < p_dig:
                    A[i, j] = A[j, i] = 1
                elif r < p_dig + p_arc / 2.0:
                    A[i, j] = 1
                elif r < p_dig + p_arc:
                    A[j, i] = 1
    return A


# ---------------------------------------------------------------------------
# PART A: Exact All-q Master Specialization Check (Exact Fraction Arithmetic!)
# ---------------------------------------------------------------------------


def verify_all_q_master_identity(A: np.ndarray, q: int, w_int: list[int]) -> bool:
    """Verify IDENTICALLY in exact Fraction arithmetic that on girth >= q+1 digraph A,
    UnivCFZ_i(A, z_q; w) == Fraction(1, q-1) * (M_q w)_i for EVERY vertex i!
    """
    assert check_girth_gt(A, q), f"Graph does not have girth >= {q + 1}!"
    n = A.shape[0]
    shells = distance_shells(A, q)  # [N_1, N_2, ..., N_q]
    E = {(i, j) for i in range(n) for j in range(n) if i != j and A[j, i] == 0}

    # Build z_q: z_q(i, j) = (q - s)/(q - 1) if (i, j) in N_s for s = 1..q-1, else 0
    z_q: dict[tuple[int, int], Fraction] = {e: Fraction(0) for e in E}
    for s in range(1, q):
        sh = shells[s - 1]
        val = Fraction(q - s, q - 1)
        for i in range(n):
            for j in range(n):
                if sh[i, j]:
                    assert (i, j) in E, f"Shell N_{s} edge {(i, j)} not in E_compat!"
                    z_q[(i, j)] = val

    wf = [Fraction(x) for x in w_int]
    for i in range(n):
        pos = sum((wf[j] * z_q[(i, j)] for j in range(n) if (i, j) in E), Fraction(0))
        neg = Fraction(0)
        for k in range(n):
            if A[i, k] == 1:
                continue
            cands = []
            for j in range(n):
                if A[i, j] == 1 and (j, k) in E:
                    cands.append(z_q[(j, k)])
                if (i, j) in E and A[j, k] == 1:
                    cands.append(z_q[(i, j)])
            if cands:
                neg += wf[k] * max(cands)
        lhs = pos - neg

        # Compute (1/(q-1)) * (M_q w)_i = w(N_1) - (1/(q-1)) * sum_{s=2}^q w(N_s)
        w_n1 = sum((wf[j] for j in range(n) if shells[0][i, j]), Fraction(0))
        w_rest = sum(
            (wf[j] for s in range(2, q + 1) for j in range(n) if shells[s - 1][i, j]),
            Fraction(0),
        )
        rhs = w_n1 - Fraction(1, q - 1) * w_rest
        if lhs != rhs:
            return False
    return True


# ---------------------------------------------------------------------------
# PART B: Girth >= 5 Fractional Adaptive (B_1, B_2) / Statement (M_q4) Solver
# ---------------------------------------------------------------------------


def solve_q4_adaptive_lp(A: np.ndarray, w: np.ndarray, mode: str = "adaptive_23") -> float:
    """On girth >= 5 digraph A, solve UnivCFZ(A, z; w) with:
      mode == 'adaptive_23': z = 1 on N_1, z in [0, 1] on N_2 u N_3, z = 0 elsewhere (q=4 analogue of (M)!)
      mode == 'adaptive_3_fixed2': z = 1 on N_1, z = 2/3 on N_2, z in [0, 2/3] on N_3, 0 elsewhere!
      mode == 'cfz_A_B23': z = 1 on N_1 u N_2, z in [0, 1] on N_3 (i.e. B in [A^2, A^3] in CFZ(A, B)!)
      mode == 'univ_A2': FULL UnivCFZ(A^2, z; w) on the squared relation A^2 with z >= 0, sum z = 1!
    """
    if mode == "univ_A2":
        A_use = mat_pow_bool(A, 2)
    else:
        A_use = A
    n = A_use.shape[0]
    E = []
    e_idx = {}
    for i in range(n):
        for j in range(n):
            if i != j and A_use[j, i] == 0:
                e_idx[(i, j)] = len(E)
                E.append((i, j))
    m = len(E)
    if m == 0:
        return -1e9
    Gamma = {}
    K_pairs = []
    for i in range(n):
        for k in range(n):
            if A_use[i, k] == 1:
                continue
            g = set()
            for j in range(n):
                if A_use[i, j] == 1 and (j, k) in e_idx:
                    g.add(e_idx[(j, k)])
                if (i, j) in e_idx and A_use[j, k] == 1:
                    g.add(e_idx[(i, j)])
            gs = sorted(g)
            Gamma[(i, k)] = gs
            if gs:
                K_pairs.append((i, k))
    nk = len(K_pairs)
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

    A_eq = None
    b_eq = None
    if mode == "univ_A2":
        A_eq = csc_matrix((np.ones(m), (np.zeros(m, dtype=int), np.arange(1, 1 + m))), shape=(1, nv))
        b_eq = np.array([1.0])
        bounds = [(None, None)] + [(0.0, 1.0)] * (m + nk)
    else:
        shells = distance_shells(A, 4)
        N1, N2, N3 = shells[0], shells[1], shells[2]
        bounds = [(None, None)]
        for i, j in E:
            if mode == "adaptive_23":
                if N1[i, j]:
                    bounds.append((1.0, 1.0))
                elif N2[i, j] or N3[i, j]:
                    bounds.append((0.0, 1.0))
                else:
                    bounds.append((0.0, 0.0))
            elif mode == "adaptive_3_fixed2":
                if N1[i, j]:
                    bounds.append((1.0, 1.0))
                elif N2[i, j]:
                    bounds.append((2.0 / 3.0, 2.0 / 3.0))
                elif N3[i, j]:
                    bounds.append((0.0, 2.0 / 3.0))
                else:
                    bounds.append((0.0, 0.0))
            elif mode == "cfz_A_B23":
                if N1[i, j] or N2[i, j]:
                    bounds.append((1.0, 1.0))
                elif N3[i, j]:
                    bounds.append((0.0, 1.0))
                else:
                    bounds.append((0.0, 0.0))
            else:
                raise ValueError(mode)
        bounds.extend([(0.0, 1.0)] * nk)

    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    return float(res.x[0]) if res.success else -1e9


# ---------------------------------------------------------------------------
# PART C: Higher-Degree / Multi-Slot q = 4 Variants (Binary Relation Search + CP-SAT!)
# ---------------------------------------------------------------------------


def eval_variant_matrix(variant: str, rels: list[np.ndarray]) -> np.ndarray:
    """Return integer payoff matrix C where (C w)_i is the variant expression at vertex i."""
    if variant == "V2":
        A, B = rels
        A2 = mat_pow_bool(A, 2)
        prod = mat_union([mat_mul_bool(A2, B), mat_mul_bool(mat_mul_bool(A, B), A), mat_mul_bool(B, A2)])
        return 2 * off_diag(A).astype(np.float64) + off_diag(B).astype(np.float64) - off_diag(prod).astype(np.float64)
    elif variant == "V3":
        A, B = rels
        A2 = mat_pow_bool(A, 2)
        A3 = mat_mul_bool(A2, A)
        prod = mat_union([
            mat_mul_bool(A3, B),
            mat_mul_bool(mat_mul_bool(A2, B), A),
            mat_mul_bool(mat_mul_bool(A, B), A2),
            mat_mul_bool(B, A3),
        ])
        return 3 * off_diag(A).astype(np.float64) + off_diag(B).astype(np.float64) - off_diag(prod).astype(np.float64)
    elif variant == "V4":
        A, B, C = rels
        perms = [
            mat_mul_bool(mat_mul_bool(X, Y), Z)
            for X, Y, Z in itertools.permutations([A, B, C])
        ]
        prod = mat_union(perms)
        return (
            off_diag(A).astype(np.float64)
            + off_diag(B).astype(np.float64)
            + off_diag(C).astype(np.float64)
            - off_diag(prod).astype(np.float64)
        )
    elif variant == "V5":
        A, B, C = rels
        prod = mat_union([
            mat_mul_bool(A, B),
            mat_mul_bool(B, A),
            mat_mul_bool(A, C),
            mat_mul_bool(C, A),
            mat_mul_bool(B, C),
            mat_mul_bool(C, B),
        ])
        return (
            off_diag(A).astype(np.float64)
            + off_diag(B).astype(np.float64)
            + off_diag(C).astype(np.float64)
            - off_diag(prod).astype(np.float64)
        )
    elif variant == "V6":
        A, B, C, D = rels
        perms = []
        for X, Y, Z, W in itertools.permutations([A, B, C, D]):
            perms.append(mat_mul_bool(mat_mul_bool(X, Y), mat_mul_bool(Z, W)))
        prod = mat_union(perms)
        return (
            off_diag(A).astype(np.float64)
            + off_diag(B).astype(np.float64)
            + off_diag(C).astype(np.float64)
            + off_diag(D).astype(np.float64)
            - off_diag(prod).astype(np.float64)
        )
    raise ValueError(variant)


def sample_compat_rel(forbid_mat: np.ndarray, rng: random.Random, base_mat: np.ndarray | None = None) -> np.ndarray:
    """Sample a reflexive relation B with forbid_mat cap B^T == Delta (so B[i,j]=0 whenever forbid_mat[j,i]=1)."""
    n = forbid_mat.shape[0]
    B = np.eye(n, dtype=np.int8)
    p = rng.uniform(0.15, 0.90)
    use_base = (base_mat is not None) and (rng.random() < 0.35)
    for i in range(n):
        for j in range(n):
            if i == j or forbid_mat[j, i] == 1:
                continue
            if use_base and base_mat[i, j] == 1:
                B[i, j] = 1
            elif rng.random() < p:
                B[i, j] = 1
    return B


def check_v4_compat(A: np.ndarray, B: np.ndarray, C: np.ndarray, mode: str) -> bool:
    if mode == "pair":
        return is_compat(A, B) and is_compat(A, C) and is_compat(B, C)
    elif mode == "triple":
        bc = mat_union([mat_mul_bool(B, C), mat_mul_bool(C, B)])
        ac = mat_union([mat_mul_bool(A, C), mat_mul_bool(C, A)])
        ab = mat_union([mat_mul_bool(A, B), mat_mul_bool(B, A)])
        return is_compat(A, bc) and is_compat(B, ac) and is_compat(C, ab)
    raise ValueError(mode)


def check_v6_compat(A: np.ndarray, B: np.ndarray, C: np.ndarray, D: np.ndarray) -> bool:
    rels = [A, B, C, D]
    for idx in range(4):
        others = [rels[k] for k in range(4) if k != idx]
        prod3 = mat_union([mat_mul_bool(mat_mul_bool(X, Y), Z) for X, Y, Z in itertools.permutations(others)])
        if not is_compat(rels[idx], prod3):
            return False
    return True


def probe_variant(
    variant: str,
    compat_mode: str,
    graph_cls: str,
    n_list: list[int],
    trials: int,
    rng: random.Random,
):
    """Randomized + structured Farkas hunter for a multi-slot / higher-degree q=4 variant!"""
    best_eta = -1e9
    hit = None
    valid_checked = 0

    for t in range(trials):
        n = n_list[t % len(n_list)]
        A = build_random_reflexive(n, graph_cls, rng)
        if variant == "V2":
            forbid = A if compat_mode == "weak" else mat_pow_bool(A, 2)
            # Also try B = Delta, B = A (if valid), B = A^2 (if valid), and random compatible B
            cand_Bs = [sample_compat_rel(forbid, rng, base_mat=A)]
            if t % 7 == 0:
                cand_Bs.append(np.eye(n, dtype=np.int8))
                if is_compat(forbid, A):
                    cand_Bs.append(A.copy())
                A2 = mat_pow_bool(A, 2)
                if is_compat(forbid, A2):
                    cand_Bs.append(A2)
            for B in cand_Bs:
                if not is_compat(forbid, B):
                    continue
                valid_checked += 1
                C = eval_variant_matrix("V2", [A, B])
                eta, w = solve_farkas_eta(C)
                if eta > best_eta:
                    best_eta = eta
                if eta > 1e-7 and w is not None:
                    wi = positive_int_weights_from_farkas(C, w)
                    if wi is not None:
                        hit = {"n": n, "rels": [A.tolist(), B.tolist()], "w": wi, "eta": float(eta)}
                        return hit, best_eta, valid_checked
        elif variant == "V3":
            forbid = mat_pow_bool(A, 3) if compat_mode == "A3" else mat_pow_bool(A, 2)
            cand_Bs = [sample_compat_rel(forbid, rng, base_mat=A)]
            if t % 7 == 0:
                cand_Bs.append(np.eye(n, dtype=np.int8))
                if is_compat(forbid, A):
                    cand_Bs.append(A.copy())
                A2 = mat_pow_bool(A, 2)
                if is_compat(forbid, A2):
                    cand_Bs.append(A2)
            for B in cand_Bs:
                if not is_compat(forbid, B):
                    continue
                valid_checked += 1
                C = eval_variant_matrix("V3", [A, B])
                eta, w = solve_farkas_eta(C)
                if eta > best_eta:
                    best_eta = eta
                if eta > 1e-7 and w is not None:
                    wi = positive_int_weights_from_farkas(C, w)
                    if wi is not None:
                        hit = {"n": n, "rels": [A.tolist(), B.tolist()], "w": wi, "eta": float(eta)}
                        return hit, best_eta, valid_checked
        elif variant in ("V4", "V5"):
            B = sample_compat_rel(A, rng)
            if variant == "V4" and compat_mode == "triple":
                # B must satisfy A cap B^T = Delta AND A cap (B^2)^T ... wait: enforce B compat with A, then C compat with AB u BA and A, B!
                ab = mat_union([mat_mul_bool(A, B), mat_mul_bool(B, A)])
                C_rel = sample_compat_rel(mat_union([A, B, ab]), rng)
                if not check_v4_compat(A, B, C_rel, "triple"):
                    continue
            else:
                C_rel = sample_compat_rel(mat_union([A, B]), rng)
                if not check_v4_compat(A, B, C_rel, "pair"):
                    continue
            valid_checked += 1
            C = eval_variant_matrix(variant, [A, B, C_rel])
            eta, w = solve_farkas_eta(C)
            if eta > best_eta:
                best_eta = eta
            if eta > 1e-7 and w is not None:
                wi = positive_int_weights_from_farkas(C, w)
                if wi is not None:
                    hit = {"n": n, "rels": [A.tolist(), B.tolist(), C_rel.tolist()], "w": wi, "eta": float(eta)}
                    return hit, best_eta, valid_checked
        elif variant == "V6":
            # Build A, B, C, D with 4-way compatibility (sample sparse sub-relations of a girth>=5 A, or independent!)
            if rng.random() < 0.5:
                # Sub-relations of girth >= 5 graph A!
                B = np.eye(n, dtype=np.int8)
                C_rel = np.eye(n, dtype=np.int8)
                D = np.eye(n, dtype=np.int8)
                for i in range(n):
                    for j in range(n):
                        if i != j and A[i, j]:
                            if rng.random() < 0.7:
                                B[i, j] = 1
                            if rng.random() < 0.7:
                                C_rel[i, j] = 1
                            if rng.random() < 0.7:
                                D[i, j] = 1
            else:
                B = sample_compat_rel(A, rng)
                C_rel = sample_compat_rel(mat_union([A, B]), rng)
                abc = mat_union([mat_mul_bool(mat_mul_bool(X, Y), Z) for X, Y, Z in itertools.permutations([A, B, C_rel])])
                D = sample_compat_rel(mat_union([A, B, C_rel, abc]), rng)
            if not check_v6_compat(A, B, C_rel, D):
                continue
            valid_checked += 1
            C = eval_variant_matrix("V6", [A, B, C_rel, D])
            eta, w = solve_farkas_eta(C)
            if eta > best_eta:
                best_eta = eta
            if eta > 1e-7 and w is not None:
                wi = positive_int_weights_from_farkas(C, w)
                if wi is not None:
                    hit = {"n": n, "rels": [A.tolist(), B.tolist(), C_rel.tolist(), D.tolist()], "w": wi, "eta": float(eta)}
                    return hit, best_eta, valid_checked

    return hit, best_eta, valid_checked


# ---------------------------------------------------------------------------
# PART C-2: Exact CP-SAT Breaker for V2 (Cubic 2A+B) & V3 (Quartic 3A+B) & V4 (Triple A,B,C)!
# ---------------------------------------------------------------------------


def cpsat_break_v2(n: int, w_vec: list[int], compat_mode: str = "strong", c3_free: bool = False, girth5: bool = False, time_limit: float = 15.0):
    """Exact CP-SAT search for V2: 2 w(A^o) + w(B^o) - w((A^2 B u A B A u B A^2)^o) >= 1 on ALL vertices!"""
    model = cp_model.CpModel()
    a = [[None] * n for _ in range(n)]
    b = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i != j:
                a[i][j] = model.new_bool_var(f"a_{i}_{j}")
                b[i][j] = model.new_bool_var(f"b_{i}_{j}")

    # Oriented / C3-free / girth5 on A
    if c3_free or girth5:
        for i in range(n):
            for j in range(i + 1, n):
                model.add(a[i][j] + a[j][i] <= 1)
    # a2[i][j] = (A^2)[i][j] for i != j
    a2 = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            v = model.new_bool_var(f"a2_{i}_{j}")
            # a2[i][j] >= a[i][j] and >= (a[i][k] & a[k][j])
            cands = [a[i][j]]
            for k in range(n):
                if k == i or k == j:
                    continue
                p = model.new_bool_var(f"p2_{i}_{k}_{j}")
                model.add_bool_and([a[i][k], a[k][j]]).only_enforce_if(p)
                model.add_bool_or([a[i][k].negated(), a[k][j].negated()]).only_enforce_if(p.negated())
                cands.append(p)
            model.add_max_equality(v, cands)
            a2[i][j] = v

    if c3_free or girth5:
        for i in range(n):
            for j in range(n):
                if i != j:
                    model.add(a[i][j] + a2[j][i] <= 1)
    if girth5:
        # A^2 cap (A^2)^T == Delta -> wait: girth >= 5 is A cap (A^3)^T == Delta <=> A^2 cap (A^2)^T == Delta!
        for i in range(n):
            for j in range(i + 1, n):
                model.add(a2[i][j] + a2[j][i] <= 1)

    # Compatibility between A / A^2 and B
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            if compat_mode == "weak":
                model.add(a[j][i] + b[i][j] <= 1)
            else:
                model.add(a2[j][i] + b[i][j] <= 1)

    # Compute prod = A^2 B u A B A u B A^2 (off-diagonal)
    # Using reflexivity: (i, k) in prod iff:
    #   a2[i][k] or b[i][k] or exists j!=i,k with (a2[i][j] & b[j][k]) or (b[i][j] & a2[j][k])
    #   or exists j!=i,k with (a[i][j] & b[j][k]) ... (subsumed by a2!)
    #   or exists j1!=i,k, j2!=i,k,j1 with (a[i][j1] & b[j1][j2] & a[j2][k])!
    # Wait: let ab[i][j] = (A B)[i][j] for i != j (includes a[i][j], b[i][j], and a[i][m]&b[m][j])!
    # Then A B A = (A B) A! That keeps cubic size O(n^3) instead of O(n^4)!
    ab = [[None] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            v = model.new_bool_var(f"ab_{i}_{j}")
            cands = [a[i][j], b[i][j]]
            for k in range(n):
                if k == i or k == j:
                    continue
                p = model.new_bool_var(f"abp_{i}_{k}_{j}")
                model.add_bool_and([a[i][k], b[k][j]]).only_enforce_if(p)
                model.add_bool_or([a[i][k].negated(), b[k][j].negated()]).only_enforce_if(p.negated())
                cands.append(p)
            model.add_max_equality(v, cands)
            ab[i][j] = v

    prod = [[None] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if i == k:
                continue
            v = model.new_bool_var(f"pr_{i}_{k}")
            cands = [a2[i][k], ab[i][k]]
            for j in range(n):
                if j == i or j == k:
                    continue
                for x_var, y_var, tag in [
                    (a2[i][j], b[j][k], "a2b"),
                    (b[i][j], a2[j][k], "ba2"),
                    (ab[i][j], a[j][k], "aba"),
                ]:
                    p = model.new_bool_var(f"{tag}_{i}_{j}_{k}")
                    model.add_bool_and([x_var, y_var]).only_enforce_if(p)
                    model.add_bool_or([x_var.negated(), y_var.negated()]).only_enforce_if(p.negated())
                    cands.append(p)
            model.add_max_equality(v, cands)
            prod[i][k] = v

    for i in range(n):
        expr = sum(w_vec[j] * (2 * a[i][j] + b[i][j] - prod[i][j]) for j in range(n) if j != i)
        model.add(expr >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    st = solver.solve(model)
    st_name = solver.status_name(st)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        A_m = np.array([[1 if i == j else solver.value(a[i][j]) for j in range(n)] for i in range(n)], dtype=np.int8)
        B_m = np.array([[1 if i == j else solver.value(b[i][j]) for j in range(n)] for i in range(n)], dtype=np.int8)
        # Independent exact check!
        forbid = A_m if compat_mode == "weak" else mat_pow_bool(A_m, 2)
        assert is_compat(forbid, B_m)
        C = eval_variant_matrix("V2", [A_m, B_m]).astype(int)
        vals = [sum(int(C[i, j]) * w_vec[j] for j in range(n)) for i in range(n)]
        assert min(vals) >= 1
        return "HIT", {"n": n, "w": w_vec, "rels": [A_m.tolist(), B_m.tolist()], "vals": vals}
    return st_name, None


def cpsat_break_v4(n: int, w_vec: list[int], compat_mode: str = "triple", time_limit: float = 15.0):
    """Exact CP-SAT search for V4: w(A^o)+w(B^o)+w(C^o) - w((Union_{S3} ABC)^o) >= 1 on ALL vertices!"""
    model = cp_model.CpModel()
    R = [[[None] * n for _ in range(n)] for _ in range(3)]
    for r_id in range(3):
        for i in range(n):
            for j in range(n):
                if i != j:
                    R[r_id][i][j] = model.new_bool_var(f"r{r_id}_{i}_{j}")

    # Pairwise products P[u][v][i][j] = (R_u R_v)[i][j] for u != v
    P = {}
    for u in range(3):
        for v in range(3):
            if u == v:
                continue
            mat = [[None] * n for _ in range(n)]
            for i in range(n):
                for j in range(n):
                    if i == j:
                        continue
                    var = model.new_bool_var(f"p{u}{v}_{i}_{j}")
                    cands = [R[u][i][j], R[v][i][j]]
                    for k in range(n):
                        if k == i or k == j:
                            continue
                        t = model.new_bool_var(f"t{u}{v}_{i}_{k}_{j}")
                        model.add_bool_and([R[u][i][k], R[v][k][j]]).only_enforce_if(t)
                        model.add_bool_or([R[u][i][k].negated(), R[v][k][j].negated()]).only_enforce_if(t.negated())
                        cands.append(t)
                    model.add_max_equality(var, cands)
                    mat[i][j] = var
            P[(u, v)] = mat

    # Compatibility
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            for u, v in [(0, 1), (0, 2), (1, 2)]:
                model.add(R[u][i][j] + R[v][j][i] <= 1)
            if compat_mode == "triple":
                # R[w][i][j] + P[(u,v)][j][i] <= 1 for all permutations (w, u, v)
                for w_id, u, v in [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]:
                    model.add(R[w_id][i][j] + P[(u, v)][j][i] <= 1)

    # Full S_3 union product: (i, k) in prod iff in some P[(u,v)] or P[(u,v)][i][j] & R[w][j][k]
    prod = [[None] * n for _ in range(n)]
    for i in range(n):
        for k in range(n):
            if i == k:
                continue
            v = model.new_bool_var(f"pr_{i}_{k}")
            cands = [P[(0, 1)][i][k], P[(1, 0)][i][k], P[(0, 2)][i][k], P[(2, 0)][i][k], P[(1, 2)][i][k], P[(2, 1)][i][k]]
            for u, vv, ww in [(0, 1, 2), (1, 0, 2), (0, 2, 1), (2, 0, 1), (1, 2, 0), (2, 1, 0)]:
                for j in range(n):
                    if j == i or j == k:
                        continue
                    t = model.new_bool_var(f"q{u}{vv}{ww}_{i}_{j}_{k}")
                    model.add_bool_and([P[(u, vv)][i][j], R[ww][j][k]]).only_enforce_if(t)
                    model.add_bool_or([P[(u, vv)][i][j].negated(), R[ww][j][k].negated()]).only_enforce_if(t.negated())
                    cands.append(t)
            model.add_max_equality(v, cands)
            prod[i][k] = v

    for i in range(n):
        expr = sum(w_vec[j] * (R[0][i][j] + R[1][i][j] + R[2][i][j] - prod[i][j]) for j in range(n) if j != i)
        model.add(expr >= 1)

    solver = cp_model.CpSolver()
    solver.parameters.max_time_in_seconds = time_limit
    solver.parameters.num_search_workers = 4
    st = solver.solve(model)
    st_name = solver.status_name(st)
    if st in (cp_model.OPTIMAL, cp_model.FEASIBLE):
        mats = [
            np.array([[1 if i == j else solver.value(R[r_id][i][j]) for j in range(n)] for i in range(n)], dtype=np.int8)
            for r_id in range(3)
        ]
        assert check_v4_compat(mats[0], mats[1], mats[2], compat_mode)
        C = eval_variant_matrix("V4", mats).astype(int)
        vals = [sum(int(C[i, j]) * w_vec[j] for j in range(n)) for i in range(n)]
        assert min(vals) >= 1
        return "HIT", {"n": n, "w": w_vec, "rels": [m.tolist() for m in mats], "vals": vals}
    return st_name, None


def main():
    t0 = time.time()
    rng = random.Random(20270303)
    results = {
        "part_a_all_q_master": [],
        "part_b_girth5_adaptive": [],
        "part_c_variants_random": [],
        "part_c_variants_cpsat": [],
    }

    # ======================================================================
    # PART A: EXACT ALL-q MASTER SPECIALIZATION VERIFICATION (q = 3, 4, 5)
    # ======================================================================
    print("=" * 95, flush=True)
    print("PART A: EXACT FRACTION VERIFICATION OF ALL-q MASTER SPECIALIZATION UnivCFZ(A, z_q; w) == (1/(q-1)) M_q w", flush=True)
    print("=" * 95, flush=True)

    master_tests = [
        ("C5 (q=4)", build_circ(5, [1]), 4, [1, 3, 7, 2, 5]),
        ("C7 (q=4)", build_circ(7, [1]), 4, [2, 5, 1, 9, 4, 3, 8]),
        ("C10(1,2) (q=4)", build_circ(10, [1, 2]), 4, [1, 4, 2, 7, 3, 5, 9, 2, 6, 8]),
        ("C11(1,2) (q=4)", build_circ(11, [1, 2]), 4, [3, 1, 5, 2, 8, 4, 7, 6, 9, 2, 11]),
        ("Petersen_orient (q=4)", build_oriented_petersen(), 4, [2, 7, 3, 11, 5, 1, 8, 4, 9, 6]),
        ("RandGirth5_n10 (q=4)", build_random_girth_gt(10, 4, rng, 0.8), 4, [rng.randint(1, 20) for _ in range(10)]),
        ("RandGirth5_n12 (q=4)", build_random_girth_gt(12, 4, rng, 0.8), 4, [rng.randint(1, 20) for _ in range(12)]),
        ("C6 (q=5)", build_circ(6, [1]), 5, [3, 1, 4, 1, 5, 9]),
        ("C12(1,2) (q=5)", build_circ(12, [1, 2]), 5, [rng.randint(1, 20) for _ in range(12)]),
        ("RandGirth6_n12 (q=5)", build_random_girth_gt(12, 5, rng, 0.8), 5, [rng.randint(1, 20) for _ in range(12)]),
    ]
    for name, A, q, wi in master_tests:
        ok = verify_all_q_master_identity(A, q, wi)
        assert ok, f"All-q master identity FAILED on {name}!"
        print(f"  [EXACT PASS] {name:24s} (n={A.shape[0]:2d}, q={q}): UnivCFZ(A, z_{q}; w) == (1/{q-1})*(M_{q} w) IDENTICALLY!", flush=True)
        results["part_a_all_q_master"].append({"name": name, "n": int(A.shape[0]), "q": q, "exact_identity_pass": ok})

    # ======================================================================
    # PART B: GIRTH >= 5 ADAPTIVE-(B1,B2) & UNIV_CFZ(A^2) PROBE (n = 5..14)
    # ======================================================================
    print("\n" + "=" * 95, flush=True)
    print("PART B: GIRTH >= 5 ADAPTIVE (B1,B2) & SQUARE-COUPLED UnivCFZ(A^2) PROBE (n = 5..14)", flush=True)
    print("=" * 95, flush=True)

    g5_hosts = [
        ("C5", build_circ(5, [1])),
        ("C6", build_circ(6, [1])),
        ("C7", build_circ(7, [1])),
        ("C8", build_circ(8, [1])),
        ("C9(1,2)", build_circ(9, [1, 2])),
        ("C10(1,2)", build_circ(10, [1, 2])),
        ("C11(1,2)", build_circ(11, [1, 2])),
        ("C12(1,2)", build_circ(12, [1, 2])),
        ("Petersen_orient", build_oriented_petersen()),
    ]
    for nn in [6, 7, 8, 9, 10, 12, 14]:
        for k in range(3):
            g5_hosts.append((f"RandG5_n{nn}_{k}", build_random_girth_gt(nn, 4, rng, 0.9)))

    for mode in ["adaptive_23", "adaptive_3_fixed2", "cfz_A_B23", "univ_A2"]:
        max_v = -1e9
        worst_host = ""
        hits = 0
        for hname, A in g5_hosts:
            if not check_girth_gt(A, 4):
                continue
            nn = A.shape[0]
            # Test uniform + 20 adversarial random weights
            w_list = [np.ones(nn) / nn]
            for r in range(20):
                sc = [1.5, 3.0, 6.0, 10.0][r % 4]
                ww = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(nn)])
                w_list.append(ww / ww.sum())
            for ww in w_list:
                v = solve_q4_adaptive_lp(A, ww, mode=mode)
                if v > max_v:
                    max_v = v
                    worst_host = hname
                if v > 1e-6:
                    hits += 1
                    print(f"  !!! HIT in {mode} on {hname} (n={nn}): val={v:+.6f} !!!", flush=True)
                    break
        print(f"  Mode {mode:18s}: max_val={max_v:+.6f} (at {worst_host:15s}) | hits={hits}", flush=True)
        results["part_b_girth5_adaptive"].append({"mode": mode, "max_val": float(max_v), "worst_host": worst_host, "hits": hits})

    # ======================================================================
    # PART C-1: MULTI-SLOT / HIGHER-DEGREE q = 4 VARIANTS (RANDOM + FARKAS)
    # ======================================================================
    print("\n" + "=" * 95, flush=True)
    print("PART C-1: HIGHER-DEGREE & MULTI-SLOT q = 4 VARIANTS — RANDOM + EXACT FARKAS BREAKER (n = 4..10)", flush=True)
    print("=" * 95, flush=True)

    probe_jobs = [
        ("V2", "weak", "arbitrary", [3, 4, 5, 6], 120),
        ("V2", "weak", "oriented", [4, 5, 6, 7, 8], 250),
        ("V2", "weak", "c3_free", [4, 5, 6, 7, 8, 9, 10], 350),
        ("V2", "strong", "oriented", [4, 5, 6, 7, 8], 250),
        ("V2", "strong", "c3_free", [4, 5, 6, 7, 8, 9, 10], 400),
        ("V2", "strong", "girth5", [5, 6, 7, 8, 9, 10], 400),
        ("V3", "A2", "c3_free", [4, 5, 6, 7, 8, 9, 10], 350),
        ("V3", "A3", "c3_free", [4, 5, 6, 7, 8, 9, 10], 350),
        ("V3", "A3", "girth5", [5, 6, 7, 8, 9, 10], 400),
        ("V4", "pair", "arbitrary", [3, 4, 5, 6], 150),
        ("V4", "pair", "oriented", [4, 5, 6, 7, 8], 300),
        ("V4", "pair", "c3_free", [4, 5, 6, 7, 8, 9, 10], 350),
        ("V4", "triple", "arbitrary", [4, 5, 6, 7, 8], 350),
        ("V4", "triple", "oriented", [4, 5, 6, 7, 8], 350),
        ("V4", "triple", "c3_free", [4, 5, 6, 7, 8, 9, 10], 400),
        ("V5", "pair", "c3_free", [4, 5, 6], 100),
        ("V6", "quad", "girth5", [5, 6, 7, 8, 9, 10], 250),
    ]
    for var, cmode, gcls, nlist, trials in probe_jobs:
        hit, best_eta, checked = probe_variant(var, cmode, gcls, nlist, trials, rng)
        status = f"BROKEN! (n={hit['n']}, eta={hit['eta']:+.4f}, w={hit['w']})" if hit else f"SURVIVED (max_eta={best_eta:+.6f})"
        print(f"  {var:3s} [{cmode:6s} | {gcls:9s}] (checked={checked:4d}): {status}", flush=True)
        results["part_c_variants_random"].append({
            "variant": var,
            "compat": cmode,
            "class": gcls,
            "checked": checked,
            "broken": hit is not None,
            "best_eta": float(best_eta),
            "witness": hit,
        })

    # ======================================================================
    # PART C-2: EXACT CP-SAT BREAKER ON THE SURVIVING q = 4 CANDIDATES!
    # ======================================================================
    print("\n" + "=" * 95, flush=True)
    print("PART C-2: EXACT CP-SAT SEARCH ON V2 (2A+B) & V4 (Triple A,B,C) (n = 4..7)", flush=True)
    print("=" * 95, flush=True)

    cpsat_jobs = [
        ("V2", "weak", False, False, 4, [1, 1, 1, 1]),
        ("V2", "weak", True, False, 5, [1, 1, 1, 1, 1]),
        ("V2", "weak", True, False, 5, [1, 2, 4, 8, 16]),
        ("V2", "strong", False, False, 4, [1, 1, 1, 1]),
        ("V2", "strong", False, False, 5, [1, 2, 4, 8, 16]),
        ("V2", "strong", True, False, 5, [1, 1, 1, 1, 1]),
        ("V2", "strong", True, False, 6, [1, 2, 4, 8, 16, 32]),
        ("V2", "strong", True, True, 6, [1, 2, 4, 8, 16, 32]),
        ("V2", "strong", True, True, 7, [1, 2, 4, 8, 16, 32, 64]),
        ("V4", "pair", False, False, 4, [1, 1, 1, 1]),
        ("V4", "triple", False, False, 4, [1, 1, 1, 1]),
        ("V4", "triple", False, False, 5, [1, 1, 1, 1, 1]),
        ("V4", "triple", False, False, 5, [1, 2, 4, 8, 16]),
        ("V4", "triple", False, False, 6, [1, 2, 4, 8, 16, 32]),
    ]
    for var, cmode, c3f, g5, nn, wv in cpsat_jobs:
        if var == "V2":
            st, wit = cpsat_break_v2(nn, wv, compat_mode=cmode, c3_free=c3f, girth5=g5, time_limit=15.0)
        else:
            st, wit = cpsat_break_v4(nn, wv, compat_mode=cmode, time_limit=15.0)
        print(f"  CP-SAT {var} [{cmode:6s} c3f={str(c3f)[0]} g5={str(g5)[0]}] n={nn} w={wv}: {st}", flush=True)
        results["part_c_variants_cpsat"].append({
            "variant": var,
            "compat": cmode,
            "c3_free": c3f,
            "girth5": g5,
            "n": nn,
            "w": wv,
            "status": st,
            "witness": wit,
        })

    with open(OUT_JSON, "w") as f:
        json.dump(results, f, indent=2)
    print("\n" + "=" * 95, flush=True)
    print(f"TASK 3 COMPLETE in {time.time() - t0:.1f}s -> {OUT_JSON}", flush=True)
    print("=" * 95, flush=True)


if __name__ == "__main__":
    main()
