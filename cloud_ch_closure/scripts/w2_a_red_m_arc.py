#!/usr/bin/env python3
r"""W2-A-RED: Ruthless Red-Team Assault on:
  1. Symmetric Fixed-alpha = 1/2 Single-Arc Duality (M_arc, 1/2)
     - Exhaustive n = 4, 5, 6 SC C_3-free classification
     - Minimal (n, w) counterexample to (M_arc, 1/2)
     - Minimal (n, w) counterexample where BOTH (M_single) AND (M_arc, 1/2) fail
       (proving asymmetric alpha in (0, 1) \ {1/2} is STRICTLY required!)
  2. Full Asymmetric Single-Arc Duality (M_arc)
     - Exact monotone Alternating-LP + unbounded-weight Farkas (w >= 0) +
       multi-restart evolutionary / Nelder-Mead / log-weight hill-climbing
     - Comprehensive testbed (n = 6..24):
       * Carbon #2 Handle-Circle family H_r (r = 2, 3, 4, 5, 6; n = 9..21) + n=9 handle variants
       * N_3, N_4, N_5, N_6, shifted circulants
       * G6_bip and iterated blowups (T_2, I_2, C_4, G6_bip, N_2)
       * G_9, C_4[T_3], Circ_7[T_2], C_4[C_4], C_5[C_4], C_4[G6_bip, ...]
       * Oriented bipartite K_{a,b} (K_{4,4}, K_{5,5}, K_{6,6}, K_{7,7}: circulant, Paley, random)
       * Random dense / saturated SC C_3-free graphs (n = 8..20)
     - If (M_arc) breaks anywhere: immediately dissect & test 2-path, 3-vertex, 4-cycle, full (M)!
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
from scipy.optimize import linprog, minimize

# Ensure repo scripts are importable (read-only) for canonical graph builders
SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)


# ---------------------------------------------------------------------------
# Basic Digraph Utilities & Generators
# ---------------------------------------------------------------------------


def is_c3_free(adj: list[list[int]]) -> bool:
    n = len(adj)
    for i in range(n):
        if adj[i][i]:
            return False
        for j in range(n):
            if adj[i][j] and adj[j][i]:
                return False
    for i in range(n):
        for j in range(n):
            if adj[i][j]:
                for k in range(n):
                    if adj[j][k] and adj[k][i]:
                        return False
    return True


def is_strongly_connected(adj: list[list[int]]) -> bool:
    n = len(adj)
    for s in range(n):
        seen = {s}
        stack = [s]
        while stack:
            u = stack.pop()
            for v in range(n):
                if adj[u][v] and v not in seen:
                    seen.add(v)
                    stack.append(v)
        if len(seen) < n:
            return False
    return True


def is_saturated(adj: list[list[int]]) -> bool:
    n = len(adj)
    for i in range(n):
        for j in range(n):
            if i != j and not adj[i][j] and not adj[j][i]:
                if not any(adj[j][k] and adj[k][i] for k in range(n)):
                    return False
                if not any(adj[i][k] and adj[k][j] for k in range(n)):
                    return False
    return True


def build_shells(adj: list[list[int]]):
    n = len(adj)
    N = [{j for j in range(n) if adj[i][j]} for i in range(n)]
    S = [{v for u in N[i] for v in N[u]} - {i} - N[i] for i in range(n)]
    T = [{v for u in S[i] for v in N[u]} - {i} - N[i] - S[i] for i in range(n)]
    S_edges = [(i, j) for i in range(n) for j in sorted(S[i])]
    edge_idx = {e: idx for idx, e in enumerate(S_edges)}
    Gamma: dict[tuple[int, int], list[int]] = {}
    for i in range(n):
        for k in sorted(T[i]):
            g = set()
            for j in S[i]:
                if k in N[j]:
                    g.add(edge_idx[(i, j)])
            for j in N[i]:
                if k in S[j]:
                    g.add(edge_idx[(j, k)])
            Gamma[(i, k)] = sorted(g)
    return N, S, T, S_edges, edge_idx, Gamma


def circulant(n: int, steps: list[int]) -> list[list[int]]:
    adj = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in steps:
            adj[i][(i + s) % n] = 1
    return adj


def lex_blowup(base: list[list[int]], fibers: list[list[list[int]]]) -> list[list[int]]:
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


def build_g6_bip() -> list[list[int]]:
    g = [[0] * 6 for _ in range(6)]
    for h in range(3):
        g[h][3 + h] = 1
        g[h][3 + (h + 1) % 3] = 1
        g[3 + (h + 2) % 3][h] = 1
    return g


def build_handle_circle(r: int) -> list[list[int]]:
    """Carbon #2 Handle-Circle family H_r (n = 3r + 3):
    Base C_{3r+1}(1..r) on 0..3r + 2-vertex handle u -> v (vertices 3r+1, 3r+2).
    Verified C_3-free, saturated, module-free, diameter-3, I_3 = 2 for all r >= 2.
    """
    m = 3 * r + 1
    n = m + 2
    adj = [[0] * n for _ in range(n)]
    for i in range(m):
        for s in range(1, r + 1):
            adj[i][(i + s) % m] = 1
    u, v = m, m + 1
    adj[u][v] = 1
    for x in [0] + list(range(2, r + 1)):
        adj[x][u] = 1
    for x in range(r + 1, 2 * r + 1):
        adj[u][x] = 1
    for x in range(r + 2, 2 * r + 1):
        adj[x][v] = 1
    for x in [1] + list(range(2 * r + 1, 3 * r + 1)):
        adj[v][x] = 1
    return adj


def build_handle_r2_alt1() -> list[list[int]]:
    """Alternate saturated module-free diam-3 I_3=2 handle on C_7(1,2) (n=9)."""
    m = 7
    n = 9
    adj = [[0] * n for _ in range(n)]
    for i in range(m):
        for s in (1, 2):
            adj[i][(i + s) % m] = 1
    u, v = 7, 8
    adj[u][v] = 1
    for x in [0, 2]:
        adj[x][u] = 1
    for x in [3, 4]:
        adj[u][x] = 1
    for x in [0, 6]:
        adj[x][v] = 1
    for x in [1, 3]:
        adj[v][x] = 1
    return adj


def build_g9_canon() -> list[list[int]]:
    """Exact 9-vertex SC C_3-free G_9 from Wave-1 (no universal p*)."""
    return [
        [0, 1, 0, 1, 0, 0, 1, 1, 1],
        [0, 0, 0, 0, 0, 1, 0, 0, 0],
        [0, 1, 0, 0, 1, 0, 0, 0, 0],
        [0, 1, 1, 0, 0, 0, 0, 0, 0],
        [1, 0, 0, 0, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 1, 0, 0, 0, 1],
        [0, 1, 1, 1, 0, 1, 0, 1, 1],
        [0, 1, 1, 1, 0, 1, 0, 0, 1],
        [0, 0, 1, 1, 0, 0, 0, 0, 0],
    ]


def build_oriented_bip_circ(a: int, b: int, forward_steps: list[int]) -> list[list[int]]:
    n = a + b
    adj = [[0] * n for _ in range(n)]
    fs = set(forward_steps)
    for i in range(a):
        for j in range(b):
            if (j - i) % b in fs:
                adj[i][a + j] = 1
            else:
                adj[a + j][i] = 1
    return adj


def build_paley_bip(p: int) -> list[list[int]]:
    qr = {(x * x) % p for x in range(1, p)}
    n = 2 * p
    adj = [[0] * n for _ in range(n)]
    for i in range(p):
        for j in range(p):
            d = (j - i) % p
            if d == 0 or d in qr:
                adj[i][p + j] = 1
            else:
                adj[p + j][i] = 1
    return adj


def build_random_bip(a: int, b: int, rng: random.Random, p_fwd: float = 0.5) -> list[list[int]]:
    n = a + b
    for _ in range(200):
        adj = [[0] * n for _ in range(n)]
        for i in range(a):
            for j in range(b):
                if rng.random() < p_fwd:
                    adj[i][a + j] = 1
                else:
                    adj[a + j][i] = 1
        if is_strongly_connected(adj):
            return adj
    return build_oriented_bip_circ(a, b, list(range(max(1, b // 2))))


def build_random_dense_sc_c3free(n: int, rng: random.Random, saturate: bool = True) -> list[list[int]] | None:
    for _ in range(300):
        adj = [[0] * n for _ in range(n)]
        pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
        rng.shuffle(pairs)
        p_keep = 1.0 if saturate else rng.uniform(0.55, 0.95)
        for u, v in pairs:
            if adj[v][u] or rng.random() > p_keep:
                continue
            # Check no 2-path v -> k -> u
            if not any(adj[v][k] and adj[k][u] for k in range(n)):
                adj[u][v] = 1
        if is_strongly_connected(adj):
            return adj
    return None


def enumerate_sc_c3free_noniso(n: int) -> list[list[list[int]]]:
    """Enumerate all non-isomorphic SC C_3-free digraphs on n <= 6 vertices cleanly."""
    if n == 4:
        return [circulant(4, [1])]
    # Load from Wave-1 cache if available, otherwise enumerate directly
    if n == 5:
        # Fast exact enumeration for n=5 (only 10 undirected pairs -> 3^10 = 59049)
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        seen = set()
        out = []
        # Use backtracking with C3-free pruning
        adj = [[0] * n for _ in range(n)]

        def canon(g):
            degs = tuple(sorted((sum(g[i]), sum(g[k][i] for k in range(n))) for i in range(n)))
            best = None
            for perm in itertools.permutations(range(n)):
                code = tuple(g[perm[i]][perm[j]] for i in range(n) for j in range(n))
                if best is None or code < best:
                    best = code
            return best

        def bt(idx):
            if idx == len(pairs):
                if is_strongly_connected(adj):
                    c = canon(adj)
                    if c not in seen:
                        seen.add(c)
                        out.append([row[:] for row in adj])
                return
            u, v = pairs[idx]
            # Option 0: no edge
            bt(idx + 1)
            # Option 1: u -> v
            if not any(adj[v][k] and adj[k][u] for k in range(n)):
                adj[u][v] = 1
                bt(idx + 1)
                adj[u][v] = 0
            # Option 2: v -> u
            if not any(adj[u][k] and adj[k][v] for k in range(n)):
                adj[v][u] = 1
                bt(idx + 1)
                adj[v][u] = 0

        bt(0)
        return out
    if n == 6:
        # Use Wave-1 Phase 1 helper if available (instant!)
        try:
            from m2_red_phase1_single_and_exact_bilevel import enumerate_all_sc_c3free_n6
            return enumerate_all_sc_c3free_n6()
        except Exception:
            pass
    return []


# ---------------------------------------------------------------------------
# Fast Precompiled Arc / Subset Evaluators & Monotone Alternating-LP Engine
# ---------------------------------------------------------------------------


class FastArcEngine:
    """Precompiles the structural LP matrices for every vertex and every directed arc u -> v
    of a C_3-free digraph A so evaluating (M_single), (M_arc, 1/2), and (M_arc) takes <0.5ms!
    """

    def __init__(self, adj: list[list[int]]):
        self.adj = adj
        self.n = len(adj)
        self.N, self.S, self.T, self.S_edges, self.edge_idx, self.Gamma = build_shells(adj)
        self.arcs = [(u, v) for u in range(self.n) for v in sorted(self.N[u])]
        self.single_structs = [self._build_subset_struct([i]) for i in range(self.n)]
        self.arc_structs = [self._build_subset_struct([u, v]) for (u, v) in self.arcs]
        self._last_tight_order = list(range(len(self.arcs)))

    def _build_subset_struct(self, subset: list[int]):
        """Precompile structural epigraph constraints for a vertex subset Q <= V.
        Only S-edges originating in Q are needed (all others can be set to 0!).
        """
        Q_set = set(subset)
        loc_S = [(i, j) for i in subset for j in sorted(self.S[i])]
        loc_S_idx = {e: idx for idx, e in enumerate(loc_S)}
        loc_T = [(i, k) for i in subset for k in sorted(self.T[i])]
        loc_T_idx = {p: idx for idx, p in enumerate(loc_T)}
        mS = len(loc_S)
        mT = len(loc_T)

        # Build epigraph constraints z_e - y_{ik} <= 0 for e in Gamma[(i,k)] cap loc_S
        epi_rows = []
        for pidx, (i, k) in enumerate(loc_T):
            for e_global in self.Gamma[(i, k)]:
                e = self.S_edges[e_global]
                if e in loc_S_idx:
                    epi_rows.append((loc_S_idx[e], pidx))

        # Precompute fixed structural matrix for epigraph constraints:
        # Variables for minimax: [t, z_0..z_{mS-1}, y_0..y_{mT-1}] (size 1 + mS + mT)
        # Variables for fixed-alpha (e.g. sum): [z_0..z_{mS-1}, y_0..y_{mT-1}] (size mS + mT)
        return {
            "subset": subset,
            "loc_S": loc_S,
            "loc_S_idx": loc_S_idx,
            "loc_T": loc_T,
            "loc_T_idx": loc_T_idx,
            "mS": mS,
            "mT": mT,
            "epi_rows": epi_rows,
        }

    def eval_single_vertex(self, i: int, w: np.ndarray) -> tuple[float, np.ndarray]:
        """Exact single_max(i; w) and optimal z_local."""
        st = self.single_structs[i]
        mS, mT = st["mS"], st["mT"]
        nv = mS + mT
        const = sum(w[j] for j in self.N[i]) - sum(w[j] for j in self.S[i])
        if nv == 0:
            return float(const), np.zeros(0)
        c = np.zeros(nv)
        for idx, (_, j) in enumerate(st["loc_S"]):
            c[idx] = -w[j]
        for idx, (_, k) in enumerate(st["loc_T"]):
            c[mS + idx] = w[k]
        ne = len(st["epi_rows"])
        if ne > 0:
            A_ub = np.zeros((ne, nv))
            for r, (si, ti) in enumerate(st["epi_rows"]):
                A_ub[r, si] = 1.0
                A_ub[r, mS + ti] = -1.0
            b_ub = np.zeros(ne)
        else:
            A_ub, b_ub = None, None
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(0.0, 1.0)] * nv, method="highs")
        val = float(const - res.fun)
        return val, res.x[:mS]

    def eval_min_single(self, w: np.ndarray) -> tuple[float, int]:
        best_v = 1e9
        best_i = -1
        for i in range(self.n):
            v, _ = self.eval_single_vertex(i, w)
            if v < best_v:
                best_v = v
                best_i = i
        return best_v, best_i

    def eval_arc_half(self, arc_idx: int, w: np.ndarray) -> tuple[float, np.ndarray, np.ndarray]:
        """Exact max_z (payoff_u(z; w) + payoff_v(z; w)) for arc (u, v).
        Returns (val, z_local, coeff_sum_w) where coeff_sum_w @ w == payoff_u(z) + payoff_v(z).
        """
        st = self.arc_structs[arc_idx]
        u, v = st["subset"]
        mS, mT = st["mS"], st["mT"]
        nv = mS + mT
        const_u = sum(w[j] for j in self.N[u]) - sum(w[j] for j in self.S[u])
        const_v = sum(w[j] for j in self.N[v]) - sum(w[j] for j in self.S[v])
        if nv == 0:
            cw = np.zeros(self.n)
            for q in (u, v):
                for j in self.N[q]:
                    cw[j] += 1.0
                for j in self.S[q]:
                    cw[j] -= 1.0
            return float(const_u + const_v), np.zeros(0), cw

        c = np.zeros(nv)
        for idx, (_, j) in enumerate(st["loc_S"]):
            c[idx] = -w[j]
        for idx, (_, k) in enumerate(st["loc_T"]):
            c[mS + idx] = w[k]
        ne = len(st["epi_rows"])
        if ne > 0:
            A_ub = np.zeros((ne, nv))
            for r, (si, ti) in enumerate(st["epi_rows"]):
                A_ub[r, si] = 1.0
                A_ub[r, mS + ti] = -1.0
            b_ub = np.zeros(ne)
        else:
            A_ub, b_ub = None, None
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=[(0.0, 1.0)] * nv, method="highs")
        val = float(const_u + const_v - res.fun)
        z_loc = res.x[:mS]
        y_loc = res.x[mS:]
        # Exact linear coefficient vector in w for payoff_u(z) + payoff_v(z)
        cw = np.zeros(self.n)
        for q in (u, v):
            for j in self.N[q]:
                cw[j] += 1.0
            for j in self.S[q]:
                cw[j] -= 1.0
        for idx, (_, j) in enumerate(st["loc_S"]):
            cw[j] += z_loc[idx]
        for idx, (_, k) in enumerate(st["loc_T"]):
            # recompute exact max to avoid numerical slack in y_loc
            cw[k] -= y_loc[idx]
        return val, z_loc, cw

    def eval_arc_asym(self, arc_idx: int, w: np.ndarray) -> tuple[float, np.ndarray, np.ndarray, np.ndarray, float]:
        """Exact min_{alpha in [0,1]} max_z (alpha payoff_u + (1-alpha) payoff_v)
        == max_z min(payoff_u(z; w), payoff_v(z; w)).
        Returns (val, z_local, c_u, c_v, alpha_u) where c_u @ w = payoff_u(z), c_v @ w = payoff_v(z).
        """
        st = self.arc_structs[arc_idx]
        u, v = st["subset"]
        mS, mT = st["mS"], st["mT"]
        nv = 1 + mS + mT  # [t, z_0..z_{mS-1}, y_0..y_{mT-1}]
        c = np.zeros(nv)
        c[0] = -1.0

        ne = len(st["epi_rows"])
        A_ub = np.zeros((2 + ne, nv))
        b_ub = np.zeros(2 + ne)

        for row_idx, q in enumerate((u, v)):
            A_ub[row_idx, 0] = 1.0
            b_ub[row_idx] = sum(w[j] for j in self.N[q]) - sum(w[j] for j in self.S[q])
        for idx, (owner, j) in enumerate(st["loc_S"]):
            r = 0 if owner == u else 1
            A_ub[r, 1 + idx] = -w[j]
        for idx, (owner, k) in enumerate(st["loc_T"]):
            r = 0 if owner == u else 1
            A_ub[r, 1 + mS + idx] = w[k]
        for r_off, (si, ti) in enumerate(st["epi_rows"]):
            A_ub[2 + r_off, 1 + si] = 1.0
            A_ub[2 + r_off, 1 + mS + ti] = -1.0

        bounds = [(None, None)] + [(0.0, 1.0)] * (mS + mT)
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        val = float(res.x[0])
        z_loc = res.x[1 : 1 + mS]
        # Compute exact epigraph y from z_loc (tight, no slack!)
        y_exact = np.zeros(mT)
        for si, ti in st["epi_rows"]:
            if z_loc[si] > y_exact[ti]:
                y_exact[ti] = z_loc[si]
        c_u = np.zeros(self.n)
        c_v = np.zeros(self.n)
        for j in self.N[u]:
            c_u[j] += 1.0
        for j in self.S[u]:
            c_u[j] -= 1.0
        for j in self.N[v]:
            c_v[j] += 1.0
        for j in self.S[v]:
            c_v[j] -= 1.0
        for idx, (owner, j) in enumerate(st["loc_S"]):
            if owner == u:
                c_u[j] += z_loc[idx]
            else:
                c_v[j] += z_loc[idx]
        for idx, (owner, k) in enumerate(st["loc_T"]):
            if owner == u:
                c_u[k] -= y_exact[idx]
            else:
                c_v[k] -= y_exact[idx]
        # Dual multiplier alpha_u from marginals[:2]
        alpha_u = float(-res.ineqlin.marginals[0]) if res.ineqlin is not None else 0.5
        return val, z_loc, c_u, c_v, alpha_u

    def eval_min_arc_asym(self, w: np.ndarray, cutoff: float = -1e18) -> tuple[float, int]:
        """Short-circuit evaluation of min_{e in arcs} mu_arc(e; w).
        Evaluates recently tightest arcs first; aborts immediately if any arc <= cutoff!
        """
        best_v = 1e9
        best_idx = -1
        for pos, aidx in enumerate(self._last_tight_order):
            v, _, _, _, _ = self.eval_arc_asym(aidx, w)
            if v < best_v:
                best_v = v
                best_idx = aidx
            if v <= cutoff:
                # Move offending arc to front for next call!
                if pos > 0:
                    self._last_tight_order.pop(pos)
                    self._last_tight_order.insert(0, aidx)
                return best_v, best_idx
        return best_v, best_idx

    def eval_min_arc_half(self, w: np.ndarray, cutoff: float = -1e18) -> tuple[float, int]:
        best_v = 1e9
        best_idx = -1
        for aidx in range(len(self.arcs)):
            v, _, _ = self.eval_arc_half(aidx, w)
            if v < best_v:
                best_v = v
                best_idx = aidx
            if v <= cutoff:
                return best_v, best_idx
        return best_v, best_idx

    def eval_subset_asym(self, subset: list[int], w: np.ndarray) -> float:
        """Exact max_z min_{i in subset} payoff_i(z; w)."""
        st = self._build_subset_struct(subset)
        k_sub = len(subset)
        q_pos = {q: idx for idx, q in enumerate(subset)}
        mS, mT = st["mS"], st["mT"]
        nv = 1 + mS + mT
        c = np.zeros(nv)
        c[0] = -1.0
        ne = len(st["epi_rows"])
        A_ub = np.zeros((k_sub + ne, nv))
        b_ub = np.zeros(k_sub + ne)
        for r, q in enumerate(subset):
            A_ub[r, 0] = 1.0
            b_ub[r] = sum(w[j] for j in self.N[q]) - sum(w[j] for j in self.S[q])
        for idx, (owner, j) in enumerate(st["loc_S"]):
            A_ub[q_pos[owner], 1 + idx] = -w[j]
        for idx, (owner, k) in enumerate(st["loc_T"]):
            A_ub[q_pos[owner], 1 + mS + idx] = w[k]
        for r_off, (si, ti) in enumerate(st["epi_rows"]):
            A_ub[k_sub + r_off, 1 + si] = 1.0
            A_ub[k_sub + r_off, 1 + mS + ti] = -1.0
        bounds = [(None, None)] + [(0.0, 1.0)] * (mS + mT)
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        return float(res.x[0])

    def eval_full_M(self, w: np.ndarray) -> tuple[float, np.ndarray]:
        """Exact full Statement (M) value and dual p*."""
        subset = list(range(self.n))
        st = self._build_subset_struct(subset)
        mS, mT = st["mS"], st["mT"]
        nv = 1 + mS + mT
        c = np.zeros(nv)
        c[0] = -1.0
        ne = len(st["epi_rows"])
        A_ub = np.zeros((self.n + ne, nv))
        b_ub = np.zeros(self.n + ne)
        for r in range(self.n):
            A_ub[r, 0] = 1.0
            b_ub[r] = sum(w[j] for j in self.N[r]) - sum(w[j] for j in self.S[r])
        for idx, (owner, j) in enumerate(st["loc_S"]):
            A_ub[owner, 1 + idx] = -w[j]
        for idx, (owner, k) in enumerate(st["loc_T"]):
            A_ub[owner, 1 + mS + idx] = w[k]
        for r_off, (si, ti) in enumerate(st["epi_rows"]):
            A_ub[self.n + r_off, 1 + si] = 1.0
            A_ub[self.n + r_off, 1 + mS + ti] = -1.0
        bounds = [(None, None)] + [(0.0, 1.0)] * (mS + mT)
        res = linprog(c, A_ub=A_ub, b_ub=b_ub, bounds=bounds, method="highs")
        p_opt = -res.ineqlin.marginals[: self.n] if res.ineqlin is not None else np.zeros(self.n)
        return float(res.x[0]), p_opt


def solve_farkas_w(rows: np.ndarray, min_w: float = 0.0) -> tuple[float, np.ndarray | None]:
    """Solve max_{w >= min_w, sum w = 1} min_r (rows @ w)_r.
    With min_w = 0.0, value > 0 <=> exists STRICTLY POSITIVE w > 0 making all rows > 0 (unbounded ratio)!
    """
    m, n = rows.shape
    c = np.zeros(1 + n)
    c[0] = -1.0
    A_ub = np.zeros((m, 1 + n))
    A_ub[:, 0] = 1.0
    A_ub[:, 1:] = -rows
    A_eq = np.zeros((1, 1 + n))
    A_eq[0, 1:] = 1.0
    res = linprog(
        c,
        A_ub=A_ub,
        b_ub=np.zeros(m),
        A_eq=A_eq,
        b_eq=np.array([1.0]),
        bounds=[(None, None)] + [(min_w, 1.0)] * n,
        method="highs",
    )
    if not res.success:
        return -1e9, None
    return float(res.x[0]), res.x[1:]


def strictly_positive_perturb(w: np.ndarray, eps: float = 1e-7) -> np.ndarray:
    w2 = np.maximum(w, 0.0) + eps
    return w2 / w2.sum()


def attack_m_arc_half(eng: FastArcEngine, rng: random.Random, restarts: int = 25, also_break_single: bool = False):
    """Monotone Alternating-LP attack on (M_arc, 1/2).
    If also_break_single=True, jointly forces BOTH all single_max(i) > 0 AND all arc_half(u,v) > 0!
    """
    n = eng.n
    best_v = -1e9
    best_w = None

    for r in range(restarts):
        if r == 0:
            w = np.ones(n) / n
        elif r == 1:
            # Degree-biased seed
            degs = np.array([len(eng.N[i]) + 0.5 for i in range(n)], float)
            w = degs / degs.sum()
        elif r == 2:
            degs = np.array([1.0 / (len(eng.N[i]) + 0.5) for i in range(n)], float)
            w = degs / degs.sum()
        else:
            sc = [1.0, 2.5, 5.0, 8.0][r % 4]
            w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
            w /= w.sum()

        # Alternating LP iterations (guaranteed monotone!)
        for _ in range(12):
            rows = []
            cur_min = 1e9
            for aidx in range(len(eng.arcs)):
                val, _, cw = eng.eval_arc_half(aidx, w)
                rows.append(cw)
                if val < cur_min:
                    cur_min = val
            if also_break_single:
                for i in range(n):
                    val_s, z_s = eng.eval_single_vertex(i, w)
                    st = eng.single_structs[i]
                    y_s = np.zeros(st["mT"])
                    for si, ti in st["epi_rows"]:
                        if z_s[si] > y_s[ti]:
                            y_s[ti] = z_s[si]
                    c_s = np.zeros(n)
                    for j in eng.N[i]:
                        c_s[j] += 1.0
                    for j in eng.S[i]:
                        c_s[j] -= 1.0
                    for idx, (_, j) in enumerate(st["loc_S"]):
                        c_s[j] += z_s[idx]
                    for idx, (_, k) in enumerate(st["loc_T"]):
                        c_s[k] -= y_s[idx]
                    rows.append(c_s)
                    if val_s < cur_min:
                        cur_min = val_s

            if cur_min > best_v:
                best_v = cur_min
                best_w = w.copy()
            if best_v > 1e-6:
                return best_v, best_w

            # Exact unbounded-weight Farkas jump!
            t_new, w_new = solve_farkas_w(np.array(rows), min_w=0.0)
            if w_new is None:
                break
            if t_new > 1e-7:
                # Perturb to strictly positive w > 0 and re-verify!
                w_pos = strictly_positive_perturb(w_new, eps=min(1e-6, t_new * 1e-3 / (n + 1)))
                v_arc, _ = eng.eval_min_arc_half(w_pos)
                if also_break_single:
                    v_sin, _ = eng.eval_min_single(w_pos)
                    v_chk = min(v_arc, v_sin)
                else:
                    v_chk = v_arc
                if v_chk > best_v:
                    best_v = v_chk
                    best_w = w_pos.copy()
                if v_chk > 1e-7:
                    return best_v, best_w
            w_next = strictly_positive_perturb(w_new, eps=1e-6)
            if np.linalg.norm(w_next - w) < 1e-9:
                break
            w = w_next
    return best_v, best_w


def attack_m_arc_asym(
    eng: FastArcEngine,
    rng: random.Random,
    restarts: int = 35,
    hc_steps: int = 120,
    seed_weights: list[np.ndarray] | None = None,
):
    """Ruthless multi-strategy assault on full asymmetric (M_arc):
    Stage 1: Monotone Alternating-LP with unbounded-weight Farkas (min_w = 0.0!)
             from diverse seeds + (M_single)-violating seeds!
    Stage 2: Multi-restart evolutionary + coordinate + log-weight hill-climbing
             directly maximizing min_{u->v} mu_arc(u, v; w) with short-circuit speedups!
    Stage 3: Powell / Nelder-Mead polish on the top-2 hardest log-weight vectors!
    """
    n = eng.n
    best_v = -1e9
    best_w = None
    best_arc_idx = -1

    seeds = []
    if seed_weights:
        for sw in seed_weights:
            s = np.array(sw, dtype=float)
            s = np.maximum(s, 1e-9)
            seeds.append(s / s.sum())
    seeds.append(np.ones(n) / n)
    # Out-degree & in-degree biased seeds
    od = np.array([len(eng.N[i]) + 0.5 for i in range(n)], float)
    seeds.append(od / od.sum())
    seeds.append((1.0 / od) / (1.0 / od).sum())
    # Single-vertex spike seeds (one heavy vertex)
    for sp in range(min(n, 6)):
        w = np.ones(n)
        w[sp] = 10.0
        seeds.append(w / w.sum())
    # Random log-uniform seeds across scales 1..10
    while len(seeds) < restarts:
        sc = [1.0, 2.5, 5.0, 8.0, 12.0][len(seeds) % 5]
        w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
        seeds.append(w / w.sum())

    top_pool: list[tuple[float, np.ndarray]] = []

    # STAGE 1: Monotone Alternating-LP with exact Farkas w >= 0!
    max_alt_it = 7 if len(eng.arcs) <= 45 else 4
    for w0 in seeds:
        w = w0.copy()
        for it in range(max_alt_it):
            rows = []
            cur_min = 1e9
            cur_aidx = -1
            for aidx in range(len(eng.arcs)):
                val, _, c_u, c_v, _ = eng.eval_arc_asym(aidx, w)
                rows.append(c_u)
                rows.append(c_v)
                if val < cur_min:
                    cur_min = val
                    cur_aidx = aidx
            if cur_min > best_v:
                best_v = cur_min
                best_w = w.copy()
                best_arc_idx = cur_aidx
            if best_v > 1e-7:
                return best_v, best_w, eng.arcs[best_arc_idx]

            t_new, w_new = solve_farkas_w(np.array(rows), min_w=0.0)
            if w_new is None:
                break
            if t_new > 1e-7:
                eps = min(1e-7, t_new * 1e-4 / (n + 1))
                w_pos = strictly_positive_perturb(w_new, eps=eps)
                v_chk, a_chk = eng.eval_min_arc_asym(w_pos)
                if v_chk > best_v:
                    best_v = v_chk
                    best_w = w_pos.copy()
                    best_arc_idx = a_chk
                if v_chk > 1e-7:
                    return best_v, best_w, eng.arcs[best_arc_idx]

            t_reg, w_reg = solve_farkas_w(np.array(rows), min_w=1e-5)
            w_cand = w_reg if (w_reg is not None and t_reg > cur_min + 1e-9) else strictly_positive_perturb(w_new, eps=1e-5)
            if np.linalg.norm(w_cand - w) < 1e-8 or t_new <= cur_min + 1e-9:
                break
            w = w_cand
        top_pool.append((cur_min, w.copy()))

    # STAGE 2: Evolutionary + Coordinate Log-Weight Hill-Climbing on Top-2 Elites!
    top_pool.sort(key=lambda x: -x[0])
    elites = top_pool[:2]
    for cur_v, cur_w in elites:
        step_sz = 0.85
        for step in range(hc_steps):
            cand = cur_w.copy()
            mode = rng.randrange(4)
            if mode == 0:
                idx = rng.randrange(n)
                cand[idx] *= math.exp(rng.uniform(-step_sz * 1.5, step_sz * 1.5))
            elif mode == 1:
                for _ in range(2):
                    idx = rng.randrange(n)
                    cand[idx] *= math.exp(rng.uniform(-step_sz, step_sz))
            elif mode == 2:
                cand *= np.exp(np.array([rng.uniform(-step_sz * 0.6, step_sz * 0.6) for _ in range(n)]))
            else:
                lam = rng.uniform(0.2, 0.8)
                cand = (cand ** lam) * (best_w ** (1.0 - lam))
            cand = np.clip(cand, 1e-10, 1e10)
            cand /= cand.sum()
            v, aidx = eng.eval_min_arc_asym(cand, cutoff=cur_v + 1e-10)
            if v > cur_v + 1e-10:
                cur_v = v
                cur_w = cand
                if v > best_v:
                    best_v = v
                    best_w = cand.copy()
                    best_arc_idx = aidx
                    if best_v > 1e-7:
                        return best_v, best_w, eng.arcs[best_arc_idx]
            if step % 25 == 24:
                step_sz *= 0.55

    # STAGE 3: Nelder-Mead Polish in log-weight space ONLY for compact graphs near boundary!
    if best_w is not None and len(eng.arcs) <= 28 and best_v > -0.02:
        x0 = np.log(np.maximum(best_w, 1e-8))
        x0 -= x0.mean()

        def neg_obj(x):
            x_clip = np.clip(x - np.mean(x), -14.0, 14.0)
            ww = np.exp(x_clip)
            ww /= ww.sum()
            v, _ = eng.eval_min_arc_asym(ww)
            return -v

        res_nm = minimize(neg_obj, x0, method="Nelder-Mead", options={"maxiter": 80, "xatol": 1e-3, "fatol": 1e-6})
        ww = np.exp(np.clip(res_nm.x - np.mean(res_nm.x), -14.0, 14.0))
        ww /= ww.sum()
        v_nm, a_nm = eng.eval_min_arc_asym(ww)
        if v_nm > best_v:
            best_v = v_nm
            best_w = ww.copy()
            best_arc_idx = a_nm

    return best_v, best_w, eng.arcs[best_arc_idx]


def rationalize_weights(w: np.ndarray, max_denom: int = 1000) -> list[int]:
    """Convert positive float vector to clean small positive integers."""
    w_pos = np.maximum(w, 1e-9)
    w_norm = w_pos / w_pos.min()
    # Try simple scalings
    for scale in [1, 2, 3, 4, 6, 10, 12, 20, 50, 100, max_denom]:
        ints = [max(1, int(round(float(x) * scale))) for x in w_pos / w_pos.sum() * (len(w) * scale)]
        g = ints[0]
        for x in ints[1:]:
            g = math.gcd(g, x)
        ints = [x // g for x in ints]
        if max(ints) <= 10000:
            yield ints
    # Fallback
    ints = [max(1, int(round(float(x) * 10000))) for x in w_pos / w_pos.sum()]
    g = ints[0]
    for x in ints[1:]:
        g = math.gcd(g, x)
    yield [x // g for x in ints]


def dissect_m_arc_break(name: str, adj: list[list[int]], w: np.ndarray):
    """If (M_arc) breaks on (adj, w), immediately dissect and test sharper support families!"""
    eng = FastArcEngine(adj)
    n = eng.n
    print(f"\n{'!' * 82}", flush=True)
    print(f"!!! (M_arc) BROKEN ON {name} (n={n}) !!!", flush=True)
    v_s1, _ = eng.eval_min_single(w)
    v_arc, aidx = eng.eval_min_arc_asym(w)
    v_full, p_full = eng.eval_full_M(w)
    print(f"  min_single = {v_s1:+.7f}", flush=True)
    print(f"  min_arc    = {v_arc:+.7f} (tightest arc = {eng.arcs[aidx]})", flush=True)
    print(f"  full (M)   = {v_full:+.7f}, supp(p*) = {[(i, round(float(x), 4)) for i, x in enumerate(p_full) if x > 1e-4]}", flush=True)
    print(f"  w = {np.round(w, 6).tolist()}", flush=True)

    # Test directed 2-paths u -> v -> x
    paths2 = []
    for u in range(n):
        for v in eng.N[u]:
            for x in eng.N[v]:
                if x != u:
                    paths2.append([u, v, x])
    if paths2:
        min_p2 = min(eng.eval_subset_asym(p2, w) for p2 in paths2)
        print(f"  min directed 2-path (u->v->x, count={len(paths2)}) = {min_p2:+.7f}", flush=True)
    # Test all 3-vertex subsets (if n <= 16)
    if n <= 16:
        min_k3 = min(eng.eval_subset_asym(list(tri), w) for tri in itertools.combinations(range(n), 3))
        print(f"  min 3-vertex support = {min_k3:+.7f}", flush=True)
    # Test directed 4-cycles
    c4s = []
    for a in range(n):
        for b in eng.N[a]:
            if b <= a:
                continue
            for c in eng.N[b]:
                if c <= a or c == b:
                    continue
                for d in eng.N[c]:
                    if d > a and d != b and d != c and a in eng.N[d]:
                        c4s.append([a, b, c, d])
    if c4s:
        min_c4 = min(eng.eval_subset_asym(cyc, w) for cyc in c4s[:500])
        print(f"  min directed 4-cycle (tested {min(len(c4s),500)}/{len(c4s)}) = {min_c4:+.7f}", flush=True)
    print(f"{'!' * 82}\n", flush=True)


# ---------------------------------------------------------------------------
# Main Red-Team Campaign
# ---------------------------------------------------------------------------


def main():
    t0 = time.time()
    rng = random.Random(20270201)
    results = {
        "m_arc_half_small_n": {},
        "m_arc_half_strict_asym_witnesses": [],
        "m_arc_asym_campaign": [],
        "m_arc_breaks": [],
    }

    print("=" * 84, flush=True)
    print("W2-A-RED PART 1: SYMMETRIC FIXED-ALPHA=1/2 SINGLE-ARC DUALITY (M_arc, 1/2)", flush=True)
    print("=" * 84, flush=True)

    # Exhaustive n = 4, 5, 6 SC C_3-free test for (M_arc, 1/2) AND joint ((M_single) + (M_arc, 1/2)) failure!
    for n in [4, 5, 6]:
        graphs = enumerate_sc_c3free_noniso(n)
        hits_half = []
        hits_both = []
        max_half_overall = -1e9
        for gidx, adj in enumerate(graphs):
            eng = FastArcEngine(adj)
            vh, wh = attack_m_arc_half(eng, rng, restarts=30, also_break_single=False)
            if vh > max_half_overall:
                max_half_overall = vh
            if vh > 1e-6:
                # Find clean integer weights
                clean_w = None
                for cand_int in rationalize_weights(wh):
                    w_f = np.array(cand_int, float) / sum(cand_int)
                    v_chk, _ = eng.eval_min_arc_half(w_f)
                    if v_chk > 1e-6:
                        clean_w = cand_int
                        break
                hits_half.append((gidx, vh, clean_w, adj))

                # Also test whether BOTH (M_single) AND (M_arc, 1/2) fail simultaneously!
                vb, wb = attack_m_arc_half(eng, rng, restarts=40, also_break_single=True)
                if vb > 1e-6:
                    clean_wb = None
                    for cand_int in rationalize_weights(wb):
                        w_f = np.array(cand_int, float) / sum(cand_int)
                        va, _ = eng.eval_min_arc_half(w_f)
                        vs, _ = eng.eval_min_single(w_f)
                        if min(va, vs) > 1e-6:
                            clean_wb = cand_int
                            break
                    hits_both.append((gidx, vb, clean_wb, adj))
        print(
            f"  n={n}: tested {len(graphs):2d} non-iso SC C_3-free | "
            f"(M_arc, 1/2) REFUTED on {len(hits_half)}/{len(graphs)} (max={max_half_overall:+.5f}) | "
            f"BOTH (M_single)&(M_arc,1/2) REFUTED on {len(hits_both)}/{len(graphs)}",
            flush=True,
        )
        for gidx, vh, cw, adj in hits_half[:5]:
            eng = FastArcEngine(adj)
            w_f = np.array(cw, float) / sum(cw) if cw else np.ones(n) / n
            vs, _ = eng.eval_min_single(w_f)
            va, aidx = eng.eval_min_arc_asym(w_f)
            vh_chk, _ = eng.eval_min_arc_half(w_f)
            print(
                f"    -> n={n} graph#{gidx}: w={cw} | min_arc_half={vh_chk:+.5f} (>0!) | "
                f"min_single={vs:+.5f} | min_arc_asym={va:+.5f} (arc={eng.arcs[aidx]})",
                flush=True,
            )
        results["m_arc_half_small_n"][str(n)] = {
            "total": len(graphs),
            "half_refuted_count": len(hits_half),
            "both_refuted_count": len(hits_both),
            "max_half": max_half_overall,
            "examples_half": [{"gidx": g, "val": v, "w_int": w, "adj": a} for g, v, w, a in hits_half[:5]],
            "examples_both": [{"gidx": g, "val": v, "w_int": w, "adj": a} for g, v, w, a in hits_both[:5]],
        }

    # Specifically hunt for minimal witness where BOTH (M_single) AND (M_arc, 1/2) fail simultaneously!
    # (On G6_bip, G6_bip[T2,1,1,1,1,1], Bip_K44, N_3, H_2, G_9!)
    print("\n  [Targeted Strict-Asymmetry Hunt: BOTH (M_single) AND (M_arc, 1/2) FAIL simultaneously]", flush=True)
    g6 = build_g6_bip()
    t2 = [[0, 1], [0, 0]]
    i1 = [[0]]
    i2 = [[0, 0], [0, 0]]
    c4 = circulant(4, [1])
    asym_targets = [
        ("G6_bip", g6),
        ("G6_bip[T2,1..]", lex_blowup(g6, [t2, i1, i1, i1, i1, i1])),
        ("G6_bip[I2,1..]", lex_blowup(g6, [i2, i1, i1, i1, i1, i1])),
        ("Bip_K44_d3", build_oriented_bip_circ(4, 4, [0, 1, 2])),
        ("G_9", build_g9_canon()),
        ("H_2(n=9)", build_handle_circle(2)),
        ("N_3=C11(1,2,4)", circulant(11, [1, 2, 4])),
        ("Bip_K55_d3", build_oriented_bip_circ(5, 5, [0, 1, 2])),
    ]
    for nm, adj in asym_targets:
        eng = FastArcEngine(adj)
        vb, wb = attack_m_arc_half(eng, rng, restarts=15, also_break_single=True)
        # Also test (M_arc, 1/2) alone
        vh, wh = attack_m_arc_half(eng, rng, restarts=10, also_break_single=False)
        clean_wb = None
        if vb > 1e-6:
            for cand_int in rationalize_weights(wb):
                w_f = np.array(cand_int, float) / sum(cand_int)
                if min(eng.eval_min_arc_half(w_f)[0], eng.eval_min_single(w_f)[0]) > 1e-6:
                    clean_wb = cand_int
                    break
        print(
            f"    {nm:18s} (n={len(adj):2d}): max_half_alone={vh:+.5f} | max_BOTH(single & half)={vb:+.5f}"
            + (f"  *** STRICT ASYM WITNESS w={clean_wb} ***" if clean_wb else ""),
            flush=True,
        )
        if clean_wb:
            w_f = np.array(clean_wb, float) / sum(clean_wb)
            va, aidx = eng.eval_min_arc_asym(w_f)
            _, _, _, _, alpha_opt = eng.eval_arc_asym(aidx, w_f)
            print(
                f"       -> Certified! min_single={eng.eval_min_single(w_f)[0]:+.5f}, "
                f"min_arc_half={eng.eval_min_arc_half(w_f)[0]:+.5f}, "
                f"min_arc_asym={va:+.5f} at arc={eng.arcs[aidx]} (alpha_u={alpha_opt:.4f})",
                flush=True,
            )
            results["m_arc_half_strict_asym_witnesses"].append({
                "name": nm,
                "n": len(adj),
                "adj": adj,
                "w_int": clean_wb,
                "min_single": eng.eval_min_single(w_f)[0],
                "min_arc_half": eng.eval_min_arc_half(w_f)[0],
                "min_arc_asym": va,
                "best_arc": list(eng.arcs[aidx]),
                "alpha_u": alpha_opt,
            })

    print("\n" + "=" * 84, flush=True)
    print("W2-A-RED PART 2: RUTHLESS ASSAULT ON FULL ASYMMETRIC SINGLE-ARC DUALITY (M_arc)", flush=True)
    print("=" * 84, flush=True)

    # Assemble the full target suite (n = 6..24)
    n2 = circulant(8, [1, 3])
    t3 = [[0, 1, 1], [0, 0, 1], [0, 0, 0]]
    c7 = circulant(7, [1, 2])
    c5 = circulant(5, [1])

    suite: list[tuple[str, list[list[int]], list[np.ndarray]]] = [
        # Handle-Circle family H_r (r = 2..6) + alt r=2
        ("H_2(n=9)", build_handle_circle(2), [np.array([30, 10, 19, 20, 17, 19, 10, 2, 4], float)]),
        ("H_2_alt(n=9)", build_handle_r2_alt1(), []),
        ("H_3(n=12)", build_handle_circle(3), [np.array([41, 3, 42, 38, 32, 9, 42, 34, 2, 40, 1, 8], float)]),
        ("H_4(n=15)", build_handle_circle(4), [np.array([35, 3] + [35] * 11 + [1, 5], float)]),
        ("H_5(n=18)", build_handle_circle(5), [np.array([35, 3] + [35] * 14 + [1, 5], float)]),
        ("H_6(n=21)", build_handle_circle(6), [np.array([35, 3] + [35] * 17 + [1, 5], float)]),
        # Circulants N_3..N_6 & shifted
        ("N_3=C11(1,2,4)", circulant(11, [1, 2, 4]), [np.array([4, 1, 7, 13, 8, 1, 1, 1, 24, 12, 1], float)]),
        ("N_4=C14(1,2,3,5)", circulant(14, [1, 2, 3, 5]), []),
        ("N_5=C17(1,2,3,4,6)", circulant(17, [1, 2, 3, 4, 6]), []),
        ("N_6=C20(1..5,7)", circulant(20, [1, 2, 3, 4, 5, 7]), []),
        ("C13_shift(2,3,4)", circulant(13, [2, 3, 4]), []),
        ("C13(1,2,4)", circulant(13, [1, 2, 4]), []),
        # G6_bip and iterated blowups
        ("G6_bip", g6, [np.array([3, 3, 3, 1, 1, 1], float)]),
        ("G6[T2,T2,T2,1,1,1]", lex_blowup(g6, [t2, t2, t2, i1, i1, i1]), []),
        ("G6[I2,I2,I2,1,1,1]", lex_blowup(g6, [i2, i2, i2, i1, i1, i1]), []),
        ("G6[C4,C4,C4,1,1,1]", lex_blowup(g6, [c4, c4, c4, i1, i1, i1]), []),
        ("G6[G6,1,1,1,1,1]", lex_blowup(g6, [g6, i1, i1, i1, i1, i1]), []),
        ("G6[1,1,1,G6,1,1]", lex_blowup(g6, [i1, i1, i1, g6, i1, i1]), []),
        ("G6[G6,G6,1,1,1,1]", lex_blowup(g6, [g6, g6, i1, i1, i1, i1]), []),
        ("G6[G6,G6,G6,1,1,1]", lex_blowup(g6, [g6, g6, g6, i1, i1, i1]), []),
        ("G6[T2^6](n=12)", lex_blowup(g6, [t2, t2, t2, t2, t2, t2]), []),
        ("G6[N2,1,1,1,1,1]", lex_blowup(g6, [n2, i1, i1, i1, i1, i1]), []),
        # Classical hard families
        ("G_9", build_g9_canon(), []),
        ("C4[T3](n=12)", lex_blowup(c4, [t3, t3, t3, t3]), []),
        ("Circ7[T2](n=14)", lex_blowup(c7, [t2] * 7), []),
        ("C4[C4](n=16)", lex_blowup(c4, [c4, c4, c4, c4]), []),
        ("C5[C4](n=20)", lex_blowup(c5, [c4, c4, c4, c4, c4]), []),
        ("C4[G6,G6,1,1](n=14)", lex_blowup(c4, [g6, g6, i1, i1]), []),
        ("C4[G6^4](n=24)", lex_blowup(c4, [g6, g6, g6, g6]), []),
        # Oriented bipartite K_{a,b}
        ("Bip_K44_d3", build_oriented_bip_circ(4, 4, [0, 1, 2]), []),
        ("Bip_K55_d3", build_oriented_bip_circ(5, 5, [0, 1, 2]), []),
        ("Bip_K55_d4", build_oriented_bip_circ(5, 5, [0, 1, 2, 3]), []),
        ("Bip_K66_d4", build_oriented_bip_circ(6, 6, [0, 1, 2, 3]), []),
        ("Bip_K66_rand", build_random_bip(6, 6, rng, 0.5), []),
        ("Bip_K77_Paley", build_paley_bip(7), []),
        ("Bip_K77_rand", build_random_bip(7, 7, rng, 0.5), []),
        ("Bip_K77_skew", build_random_bip(7, 7, rng, 0.65), []),
    ]

    # Add 24 random dense / saturated SC C_3-free graphs across n = 8..20!
    for rn in [8, 9, 10, 11, 12, 14, 16, 18, 20]:
        cnt = 3 if rn <= 14 else 2
        for k in range(cnt):
            g_rand = build_random_dense_sc_c3free(rn, rng, saturate=(k % 2 == 0))
            if g_rand is not None:
                tag = "sat" if k % 2 == 0 else "dns"
                suite.append((f"RandSC_{tag}_n{rn}_{k}", g_rand, []))

    global_max_arc = -1e9
    global_hardest = None

    for name, adj, seeds in suite:
        assert is_c3_free(adj), f"{name} not C_3-free!"
        assert is_strongly_connected(adj), f"{name} not SC!"
        nn = len(adj)
        eng = FastArcEngine(adj)
        m_arcs = len(eng.arcs)
        if m_arcs <= 35:
            restarts, hc = 24, 80
        elif m_arcs <= 70:
            restarts, hc = 12, 45
        else:
            restarts, hc = 7, 25

        t_g = time.time()
        v_arc, w_arc, tight_arc = attack_m_arc_asym(eng, rng, restarts=restarts, hc_steps=hc, seed_weights=seeds)
        v_s1, _ = eng.eval_min_single(w_arc)
        v_full, p_full = eng.eval_full_M(w_arc)
        supp_full = sum(1 for x in p_full if x > 1e-4)
        dt = time.time() - t_g

        flag = " *** (M_arc) BREAK!! ***" if v_arc > 1e-7 else ""
        print(
            f"  {name:20s} (n={nn:2d}, m={len(eng.arcs):3d}): "
            f"max_min_arc={v_arc:+.6f} | single@w={v_s1:+.5f} | full_M@w={v_full:+.5f} "
            f"(|supp|={supp_full:2d}) | arc={tight_arc} [{dt:.1f}s]{flag}",
            flush=True,
        )
        entry = {
            "name": name,
            "n": nn,
            "m": len(eng.arcs),
            "max_min_arc": float(v_arc),
            "single_at_w": float(v_s1),
            "full_M_at_w": float(v_full),
            "supp_full": int(supp_full),
            "tight_arc": list(tight_arc),
            "w": [float(x) for x in w_arc],
        }
        results["m_arc_asym_campaign"].append(entry)
        if v_arc > global_max_arc:
            global_max_arc = v_arc
            global_hardest = (name, v_arc, tight_arc)

        if v_arc > 1e-7:
            dissect_m_arc_break(name, adj, w_arc)
            results["m_arc_breaks"].append({**entry, "adj": adj})

    out_path = os.path.join(SCRIPT_DIR, "w2_a_red_m_arc_results.json")
    with open(out_path, "w") as f:
        json.dump(results, f, indent=2)

    print("\n" + "=" * 84, flush=True)
    print(
        f"W2-A-RED M_arc CAMPAIGN DONE in {time.time() - t0:.1f}s | "
        f"Total graphs={len(suite)} | (M_arc) breaks={len(results['m_arc_breaks'])} | "
        f"Hardest={global_hardest}",
        flush=True,
    )
    print(f"Saved JSON -> {out_path}", flush=True)
    print("=" * 84, flush=True)


if __name__ == "__main__":
    main()
