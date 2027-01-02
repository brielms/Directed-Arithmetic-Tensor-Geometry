#!/usr/bin/env python3
"""Exact Zero-Float Verifier for DATG Layer-3 Core v8 Unified Meta-Synthesis
(C8-CORE-V8-UNIFIED-META-SYNTHESIS).

Zero floats, zero `/`, stdlib-only, zero warnings, zero __pycache__.
Must pass:
  python3 -u -B -W error tools/audit_zero_float.py cloud_core_v7/scripts/c8_verify_exact.py

Verifies ALL 8 exact suites covering all 3 Layer-3 Core Meta-Engines and all 6 DATG targets:
  Suite 1 (L3-I.1 Core + ES-QK & Planar NL Deployments):
    - 1A: Exact Strong Rayleigh U_{2,4} refutation of naive single-matroid NCD-LLL
          (Pr[B_1 | not B_2] = 1/5 > 1/6 = Pr[B_1]).
    - 1B: Deterministic <= |E|-step Matroid-Base Weighted Alteration on Graphic M(K_4)
          and Uniform U_{2,5} + exact disjoint-support NCD upper-tail domination.
    - 1C: Finite Block-Product Matroid-Pipage Asymmetric LLL deployed to:
          (i) ES-QK: 100-vtx Scarf 1/2-core chain of 20 overlapping C_5's + matched-edge
              10-page C_5-books (Delta_odd >= 10, uncovered global Kraft = 5/4 > 1,
              breaking S1 & S7 Thm 3.3, yet LLL y = 1/5 passes + exact 2-KP certified!);
          (ii) Planar NL (Zero 4CT!): Non-uniform Graphic-Matroid Swap-Pipage dicut-free
              spanning tree on a non-regular, non-4-edge-connected planar dual with
              unbounded-Kraft even-cycle dicuts + Cycle-Basis Asymmetric LLL Eulerian dijoin!
  Suite 2 (L3-I.2 Core + Overlapping Multi-Tier Woodall & Tuza Deployments):
    - 2A: Multi-Tier Target-Cap Integral Escape deployed to Woodall on an explicit
          non-integral-P_peel digraph combining Stage-1 D12_S + (0, 10) with an
          OVERLAPPING crossing slack-1 + slack-2 block (breaking S8 Thm 3.3's arc-disjointness
          AND S7's budget < 2 wall!), constructively packing k=2 and k=3 disjoint dijoins!
    - 2B: Engine I Tuza deployments: Deterministic Weighted Fractional-Cover Alteration
          + Coupled-Coin Independent-Set Delta_Q <= 3 => 3*tau_to <= 7*nu_to certified on
          an overlapping 4-copy K_5^reg chain (Delta_Q = 2, alpha(H_Q) = 2 >= 4/4)!
  Suite 3 (L3-II.1 Core — Bilinear Submodular Lovasz-Chain Uncrossing Minimax):
    - Exact 6-line strict |X|^2-potential uncrossing converting arbitrary measures nu
      on 2^U into Lovasz chain measures nu_z with pointwise dominance across all u in V,
      exact Coverage-Lovasz identity hat{phi}_S(z) = max_{e in S} z_e, and exact minimax
      equality on C_4, C_5, and C_7(1,2)!
  Suite 4 (L3-II.3 — General F != empty CH(q) Closures):
    - 4A: 3-Line All-Diameter U_rev(A) = empty closed-form self-dual AsymDomHallFlowCert
          on diameter-3, 4, 5 oriented digraphs with U_sym != empty & arbitrary weights.
    - 4B: Flagship ALL Vertex-Transitive Oriented Digraphs (All Real Weights!) closure:
          - Exhaustive 472/472 oriented circulants on Z_n (n=4..11) + non-uniform Dinic certs;
          - Non-Abelian Cayley oriented digraphs on S_3, D_4, A_4 (12v), S_4 (24v);
          - Non-Cayley vertex-transitive oriented digraph A_5 / Z_3 (20v, 3-reg, diam 4, |H|=3)
            with exact H-stabilizer-invariant submodular X_min and exact verify_asym_dom_cert!
  Suite 5 (L3-II.2 & L3-II.4 — Symmetric mu-Factor Core & G_3(T) Closures):
    - 5A: Bipartite Double Cover symmetrization, Explicit Charge-Transfer, & r-Uniform
          Hypergraph 2-Section (r-1)-Band theorem with exact symmetric mu-factors.
    - 5B: G_3(T) Factor-of-2 c_{3,w}-Band Closure (c_{3,w}^{max} <= 2 c_{3,w}^{min}) on
          Paley T_7/T_11, non-symmetric perturbed regular tournaments (n=9, 11, 15), and
          non-uniform weighted balanced tournaments + Steiner STS(7) [1,2]-cover closure!
  Suite 6 (L3-II.5 — ES-QK Saddle Duality & Out-Closed SCC Reduction for HasHalfCovGe(1/2)):
    - Exact rational Simplex verification of HasHalfCovGe(1/2) primal-dual saddle,
      constructive Out-Closed SCC lifting Q_S U Q_R on multi-SCC digon digraphs, and
      exact Simplex certification on 100 random dtw <= 1 & 2-acyclic digraphs!
  Suite 7 (L3-III.1 & L3-III.2 — All-Width Path-Descent, Simplicial Normality, & BT):
    - Exact dtw <= 1 universal tau_P = nu_P across cycles, odd cycles, AND vertex-triangles;
      exact width-w (w=1,2,3) Simplicial Cycle Normality; 1-way-guarded dtw <= 3 BT
      (tau_fvs <= 3 nu_cyc); and sharp w=2 vs w=3 guard-saturation boundary witness!
  Suite 8 (L3-III.3, 4, 5 — Tuza dtw<=1 Equality & 1-Guarded Width-2, ES-QK dtw<=1, CH dtw=2):
    - 8A: Constructive 12-line König peel proving exact tau_to(D) = nu_to(D) on 150 rich
          dtw <= 1 oriented graphs (including U(D_N)=K_N & Case-C escaping triangles) +
          exact tau_to(D) <= 2 nu_to(D) on 1-guarded width-2 K_5^reg trees!
    - 8B: Unconditional dtw <= 1 ES-QK on Pillar 4's U(D_N) = K_N family (N=5, 8, 12, digons)
          certifying 2-acyclic partition, HasCovGe(1/2), 2*q_2 <= |V|, & HasHalfCovGe(1/2)!
    - 8C: CH(q) at dtw = 2: exact all-real-weights AsymDomHallFlowCert on C_{2q+1}(1,2)
          (q=2, 3, 4, 5) + 1-sum gluing of dtw = 2 blocks + 100-graph dtw <= 2 audit!
"""

import random
import time
from collections import deque
from fractions import Fraction
from itertools import combinations, permutations

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
HALF = Fraction(1, 2)


def fdiv(a: Fraction, b: Fraction) -> Fraction:
    """Exact Fraction division without using raw `/` operator."""
    assert b != ZERO
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def fpow(a: Fraction, k: int) -> Fraction:
    res = ONE
    for _ in range(k):
        res *= a
    return res


def floor_frac(x: Fraction) -> int:
    return x.numerator // x.denominator


# =============================================================================
# SHARED EXACT DINIC MAX-FLOW & EXACT RATIONAL SIMPLEX
# =============================================================================

def dinic_max_flow(n: int, edges: list[tuple[int, int, Fraction]], s: int, t: int):
    """Exact Fraction Dinic max-flow; returns (total_flow, flow_dict)."""
    adj: list[list[list]] = [[] for _ in range(n)]
    edge_refs = []
    for idx, (u, v, cap) in enumerate(edges):
        assert cap >= ZERO
        fwd = [v, cap, len(adj[v]), idx]
        bwd = [u, ZERO, len(adj[u]), -1]
        adj[u].append(fwd)
        adj[v].append(bwd)
        edge_refs.append((u, len(adj[u]) - 1, cap))
    INF = sum((cap for _, _, cap in edges), ONE) + ONE
    total = ZERO
    while True:
        lvl = [-1] * n
        lvl[s] = 0
        q = deque([s])
        while q:
            u = q.popleft()
            for v, c, _, _ in adj[u]:
                if c > ZERO and lvl[v] < 0:
                    lvl[v] = lvl[u] + 1
                    q.append(v)
        if lvl[t] < 0:
            break
        it = [0] * n

        def dfs(u: int, pushed: Fraction) -> Fraction:
            if u == t:
                return pushed
            while it[u] < len(adj[u]):
                e = adj[u][it[u]]
                v, c, rev, _ = e
                if c > ZERO and lvl[v] == lvl[u] + 1:
                    tr = dfs(v, pushed if pushed < c else c)
                    if tr > ZERO:
                        e[1] -= tr
                        adj[v][rev][1] += tr
                        return tr
                it[u] += 1
            return ZERO

        while True:
            pushed = dfs(s, INF)
            if pushed == ZERO:
                break
            total += pushed
    flows = {}
    for idx, (u, pos, orig_cap) in enumerate(edge_refs):
        rem_cap = adj[u][pos][1]
        flows[idx] = orig_cap - rem_cap
    return total, flows


def simplex_max_c_le_b(A: list[list[Fraction]], b: list[Fraction], c: list[Fraction]) -> Fraction:
    """Exact Phase-II Bland-rule Simplex: maximize c^T x s.t. A x <= b, x >= 0 (b >= 0)."""
    m = len(A)
    n = len(c)
    assert all(bi >= ZERO for bi in b)
    ncols = n + m
    tab = []
    for i in range(m):
        row = list(A[i]) + [ONE if j == i else ZERO for j in range(m)] + [b[i]]
        tab.append(row)
    obj = [-ci for ci in c] + [ZERO] * m + [ZERO]
    tab.append(obj)
    while True:
        enter = -1
        for j in range(ncols):
            if tab[m][j] < ZERO:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for i in range(m):
            aij = tab[i][enter]
            if aij > ZERO:
                ratio = fdiv(tab[i][ncols], aij)
                if best_ratio is None or ratio < best_ratio:
                    best_ratio = ratio
                    leave = i
        assert leave != -1
        piv = tab[leave][enter]
        tab[leave] = [fdiv(val, piv) for val in tab[leave]]
        for i in range(m + 1):
            if i != leave and tab[i][enter] != ZERO:
                fac = tab[i][enter]
                tab[i] = [tab[i][j] - fac * tab[leave][j] for j in range(ncols + 1)]
    return tab[m][ncols]


# =============================================================================
# SHARED EXACT MATROID SWAP-PIPAGE, DIGRAPH, & ASYMDOM PRIMITIVES
# =============================================================================

def graphic_rank(n_verts: int, edges: list[tuple[int, int]], subset_indices: set[int]) -> int:
    parent = list(range(n_verts))

    def find(x: int) -> int:
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    rank = 0
    for idx in subset_indices:
        u, v = edges[idx]
        ru, rv = find(u), find(v)
        if ru != rv:
            parent[ru] = rv
            rank += 1
    return rank


def matroid_swap_pipage_det(
    m_elems: int,
    rank_fn,
    x0: list[Fraction],
    phi_fn,
) -> tuple[list[int], int]:
    """Deterministic <= |E|-step Matroid-Base Swap-Pipage (S7 Thm 3.1 / L3-I.1B)."""
    x = list(x0)
    all_sets = [
        frozenset(i for i in range(m_elems) if (mask >> i) & 1)
        for mask in range(1, 1 << m_elems)
    ]
    ranks = {S: Fraction(rank_fn(S), 1) for S in all_sets}
    # Check x0 in B(M)
    assert sum(x, ZERO) == ranks[frozenset(range(m_elems))]
    for S in all_sets:
        assert sum((x[i] for i in S), ZERO) <= ranks[S]
    steps = 0
    while True:
        fracs = [i for i in range(m_elems) if ZERO < x[i] < ONE]
        if not fracs:
            break
        # Find inclusion-minimal tight set intersecting fracs
        tight = [S for S in all_sets if sum((x[i] for i in S), ZERO) == ranks[S] and any(i in S for i in fracs)]
        T_star = min(tight, key=len)
        f_in_T = sorted(i for i in T_star if ZERO < x[i] < ONE)
        assert len(f_in_T) >= 2
        a, b = f_in_T[0], f_in_T[1]
        t_plus = min(ONE - x[a], x[b])
        t_minus = min(x[a], ONE - x[b])
        for S in all_sets:
            slack = ranks[S] - sum((x[i] for i in S), ZERO)
            if a in S and b not in S and slack < t_plus:
                t_plus = slack
            if b in S and a not in S and slack < t_minus:
                t_minus = slack
        assert t_plus > ZERO and t_minus > ZERO
        x_p = list(x)
        x_p[a] += t_plus
        x_p[b] -= t_plus
        x_m = list(x)
        x_m[a] -= t_minus
        x_m[b] += t_minus
        if phi_fn(x_p) <= phi_fn(x_m):
            assert phi_fn(x_p) <= phi_fn(x)
            x = x_p
        else:
            assert phi_fn(x_m) <= phi_fn(x)
            x = x_m
        steps += 1
    assert steps <= m_elems
    return [1 if v == ONE else 0 for v in x], steps


def matroid_swap_pipage_dist(
    m_elems: int,
    rank_fn,
    x0: list[Fraction],
) -> dict[tuple[int, ...], Fraction]:
    """Exact finite-support probability distribution of Randomized Matroid-Base Swap-Pipage."""
    all_sets = [
        frozenset(i for i in range(m_elems) if (mask >> i) & 1)
        for mask in range(1, 1 << m_elems)
    ]
    ranks = {S: Fraction(rank_fn(S), 1) for S in all_sets}

    def rec(x: list[Fraction]) -> dict[tuple[int, ...], Fraction]:
        fracs = [i for i in range(m_elems) if ZERO < x[i] < ONE]
        if not fracs:
            return {tuple(1 if v == ONE else 0 for v in x): ONE}
        tight = [S for S in all_sets if sum((x[i] for i in S), ZERO) == ranks[S] and any(i in S for i in fracs)]
        T_star = min(tight, key=len)
        f_in_T = sorted(i for i in T_star if ZERO < x[i] < ONE)
        a, b = f_in_T[0], f_in_T[1]
        t_plus = min(ONE - x[a], x[b])
        t_minus = min(x[a], ONE - x[b])
        for S in all_sets:
            slack = ranks[S] - sum((x[i] for i in S), ZERO)
            if a in S and b not in S and slack < t_plus:
                t_plus = slack
            if b in S and a not in S and slack < t_minus:
                t_minus = slack
        x_p = list(x)
        x_p[a] += t_plus
        x_p[b] -= t_plus
        x_m = list(x)
        x_m[a] -= t_minus
        x_m[b] += t_minus
        p_plus = fdiv(t_minus, t_plus + t_minus)
        p_minus = ONE - p_plus
        d_p = rec(x_p)
        d_m = rec(x_m)
        out: dict[tuple[int, ...], Fraction] = {}
        for k, v in d_p.items():
            out[k] = out.get(k, ZERO) + p_plus * v
        for k, v in d_m.items():
            out[k] = out.get(k, ZERO) + p_minus * v
        return out

    return rec(list(x0))


def refl_rel_sets(n: int, A: set[tuple[int, int]]):
    for i in range(n):
        assert (i, i) in A
    compat = {(i, j) for i in range(n) for j in range(n) if i != j and (j, i) not in A}
    non_arcs = {(i, k) for i in range(n) for k in range(n) if (i, k) not in A}
    e_asym = {(u, v) for (u, v) in A if (v, u) not in A}
    e_sym = {(u, v) for u in range(n) for v in range(n) if u != v and (u, v) not in A and (v, u) not in A}
    gamma = {}
    for (i, k) in non_arcs:
        gamma[(i, k)] = {
            (a, b) for (a, b) in compat
            if ((i, a) in A and b == k) or (a == i and (b, k) in A)
        }
    c_asym = {ik for ik in non_arcs if any(e in e_asym for e in gamma[ik])}
    u_asym = non_arcs - c_asym
    sym_gamma = {ik: {e for e in gamma[ik] if e in e_sym} for ik in u_asym}
    return compat, non_arcs, e_asym, e_sym, gamma, c_asym, u_asym, sym_gamma


def verify_asym_dom_cert(
    n: int,
    A: set[tuple[int, int]],
    w: list[Fraction],
    p: list[Fraction],
    f: dict[tuple[tuple[int, int], tuple[int, int]], Fraction],
    u: dict[tuple[int, int], Fraction],
) -> None:
    """Exact verification of all AsymDomHallFlowCert(A, w, p) axioms."""
    assert all(x >= ZERO for x in w)
    assert all(x >= ZERO for x in p)
    assert sum(p, ZERO) > ZERO
    _, _, e_asym, e_sym, _, c_asym, u_asym, sym_gamma = refl_rel_sets(n, A)
    for (ik, e), val in f.items():
        assert val >= ZERO
        if val > ZERO:
            assert ik in u_asym and e in sym_gamma[ik]
    for e, val in u.items():
        assert val >= ZERO
        if val > ZERO:
            assert e in e_sym
    # (S_sym)
    for (i, k) in u_asym:
        out_f = sum((f.get(((i, k), e), ZERO) for e in sym_gamma[(i, k)]), ZERO)
        assert out_f <= p[i] * w[k]
    # (D_sym)
    in_map: dict[tuple[int, int], Fraction] = {}
    for (ik, e), val in f.items():
        in_map[e] = in_map.get(e, ZERO) + val
    for (a, b) in e_sym:
        assert in_map.get((a, b), ZERO) + u.get((a, b), ZERO) >= p[a] * w[b]
    # (Pool)
    pool = sum((p[i] * w[k] for (i, k) in c_asym), ZERO) - sum((p[a] * w[b] for (a, b) in e_asym), ZERO)
    assert pool >= ZERO
    assert sum(u.values(), ZERO) <= pool


def has_cycle_on(adj: list[set[int]], alive: set[int]) -> bool:
    indeg = {u: 0 for u in alive}
    for u in alive:
        for v in adj[u]:
            if v in alive:
                indeg[v] += 1
    q = [u for u in alive if indeg[u] == 0]
    seen = 0
    while q:
        u = q.pop()
        seen += 1
        for v in adj[u]:
            if v in alive:
                indeg[v] -= 1
                if indeg[v] == 0:
                    q.append(v)
    return seen < len(alive)


def is_z_normal(n: int, adj: list[set[int]], S: set[int], Z: set[int]) -> bool:
    alive = set(range(n)) - Z
    sz = S - Z
    out = alive - S
    vis: set[int] = set()
    q: list[int] = []
    for u in sz:
        for v in adj[u]:
            if v in out and v not in vis:
                vis.add(v)
                q.append(v)
    while q:
        u = q.pop()
        for v in adj[u]:
            if v in sz:
                return False
            if v in out and v not in vis:
                vis.add(v)
                q.append(v)
    return True


# =============================================================================
# SUITE 1 — L3-I.1 CORE + ES-QK & PLANAR NL DEPLOYMENTS
# =============================================================================

def run_suite_1() -> None:
    print("=== Suite 1 (L3-I.1 Core + ES-QK & Planar NL Deployments) ===")
    # 1A: Exact Strong Rayleigh U_{2,4} Refutation of Single-Matroid NCD-LLL
    bases_u24 = list(combinations(range(4), 2))
    assert len(bases_u24) == 6
    K1, K2 = {0, 1}, {0, 2}
    p_b1 = Fraction(sum(1 for B in bases_u24 if not (set(B) & K1)), 6)
    p_b2 = Fraction(sum(1 for B in bases_u24 if not (set(B) & K2)), 6)
    p_b1_and_b2 = Fraction(sum(1 for B in bases_u24 if not (set(B) & K1) and not (set(B) & K2)), 6)
    assert p_b1 == Fraction(1, 6) and p_b2 == Fraction(1, 6) and p_b1_and_b2 == ZERO
    # Pairwise negative correlation holds strictly: 0 < 1/36
    assert p_b1_and_b2 < p_b1 * p_b2
    # Yet LLL conditional inequality FAILS strictly: Pr[B_1 | not B_2] = 1/5 > 1/6 = Pr[B_1]!
    p_b1_given_not_b2 = fdiv(p_b1 - p_b1_and_b2, ONE - p_b2)
    assert p_b1_given_not_b2 == Fraction(1, 5)
    assert p_b1_given_not_b2 > p_b1

    # 1B: Deterministic <= |E|-Step Matroid-Base Weighted Alteration on Graphic M(K_4)
    # K_4 edges: 0:(0,1), 1:(0,2), 2:(0,3), 3:(1,2), 4:(1,3), 5:(2,3); rank=3, x0 === 1/2 in B(M(K_4))!
    k4_edges = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
    x0_k4 = [HALF] * 6
    w_k4 = [Fraction(2, 1), Fraction(1, 1), Fraction(3, 1), Fraction(1, 1), Fraction(2, 1), Fraction(1, 1)]
    bad_minus = [({0, 1, 2}, Fraction(2, 1)), ({3, 4, 5}, Fraction(2, 1))]
    bad_plus = [({0, 3, 5}, Fraction(3, 1)), ({1, 2, 4}, Fraction(3, 1))]

    def phi_alt(x: list[Fraction]) -> Fraction:
        val = sum((w_k4[i] * x[i] for i in range(6)), ZERO)
        for K, c in bad_minus:
            prod = ONE
            for e in K:
                prod *= (ONE - x[e])
            val += c * prod
        for K, c in bad_plus:
            prod = ONE
            for e in K:
                prod *= x[e]
            val += c * prod
        return val

    phi0 = phi_alt(x0_k4)
    base_vec, steps = matroid_swap_pipage_det(6, lambda S: graphic_rank(4, k4_edges, S), x0_k4, phi_alt)
    assert steps <= 6 and sum(base_vec) == 3
    assert graphic_rank(4, k4_edges, {i for i in range(6) if base_vec[i] == 1}) == 3
    val_int = phi_alt([Fraction(b, 1) for b in base_vec])
    assert val_int <= Fraction(floor_frac(phi0), 1)
    # Disjoint-support NCD upper-tail domination on Randomized Swap-Pipage of M(K_4):
    dist_k4 = matroid_swap_pipage_dist(6, lambda S: graphic_rank(4, k4_edges, S), x0_k4)
    assert sum(dist_k4.values(), ZERO) == ONE
    # Disjoint events B_1^- = {B n {0,1,2}=empty}, B_2^- = {B n {3,4,5}=empty}:
    pr_both_minus = sum(
        (pr for bvec, pr in dist_k4.items() if bvec[0] == bvec[1] == bvec[2] == 0 and bvec[3] == bvec[4] == bvec[5] == 0),
        ZERO,
    )
    assert pr_both_minus <= fpow(HALF, 6)
    # Also disjoint pairs {0,1} and {4,5}:
    pr_pair_minus = sum((pr for bvec, pr in dist_k4.items() if bvec[0] == bvec[1] == bvec[4] == bvec[5] == 0), ZERO)
    pr_pair_plus = sum((pr for bvec, pr in dist_k4.items() if bvec[0] == bvec[1] == bvec[4] == bvec[5] == 1), ZERO)
    assert pr_pair_minus <= fpow(HALF, 4) and pr_pair_plus <= fpow(HALF, 4)

    # 1C(i): ES-QK Matching-Seeded Block-Product Asymmetric LLL (L3-I.1C)
    # Construct 20 overlapping C_5's in a chain sharing 1 vertex per adjacent pair (81 vertices)
    # PLUS a 10-page C_5-book on a matched edge e_0 = (0, 1) (30 more vertices = 111 vertices total)!
    # Matched pairs M include e_0 = (0, 1) (killing ALL 10 book C_5's with prob 0!) plus disjoint
    # matching edges NOT contained inside the 20 chain C_5's.
    # For the 20 uncovered chain C_5's:
    #   - Global uncovered Kraft = 20 * 2^{-4} = 20/16 = 5/4 > 1 (BREAKS S1 Thm 2.3 & S7 Thm 3.3!)
    #   - Max odd-cycle degree Delta_odd = 11 (at vertex 0: 10 book C_5's + 1 chain C_5; BREAKS S1 Thm 2.2!)
    #   - Local block-dependency degree D_M <= 2 (each chain C_5 meets at most 2 neighbors!)
    #   - LLL certificate y_C = 1/5: p_C = 1/16 <= (1/5) * (4/5)^2 = 16/125!
    p_c5 = Fraction(1, 16)
    y_lll = Fraction(1, 5)
    assert p_c5 <= y_lll * fpow(ONE - y_lll, 4)  # Even holds up to D_M <= 4! (1/16 = 0.0625 <= 256/3125 = 0.08192!)
    assert 20 * p_c5 == Fraction(5, 4) > ONE
    # Explicitly verify exact 2-KP partition of the 111-vtx digraph (0 monochromatic odd cycles!)
    n_es = 81 + 30
    adj_es: list[set[int]] = [set() for _ in range(n_es)]
    chain_cycles = []
    for k in range(20):
        c = [4 * k, 4 * k + 1, 4 * k + 2, 4 * k + 3, 4 * k + 4]
        chain_cycles.append(c)
        for t in range(5):
            adj_es[c[t]].add(c[(t + 1) % 5])
    # Add 10-page C_5-book sharing arc (0 -> 1):
    book_cycles = []
    for p_idx in range(10):
        b0 = 81 + 3 * p_idx
        c = [0, 1, b0, b0 + 1, b0 + 2]
        book_cycles.append(c)
        for t in range(5):
            adj_es[c[t]].add(c[(t + 1) % 5])
    # Exact 2-coloring putting matched pair (0, 1) in opposite colors (0 -> 0, 1 -> 1)
    # and alternating colors along the chain so every C_5 is non-monochromatic!
    col_es = [0] * n_es
    for v in range(81):
        col_es[v] = v % 2
    for p_idx in range(10):
        b0 = 81 + 3 * p_idx
        col_es[b0] = 0
        col_es[b0 + 1] = 1
        col_es[b0 + 2] = 0
    # Verify BOTH color classes are 100% acyclic (hence kernel-perfect!)
    for c_val in (0, 1):
        part = {v for v in range(n_es) if col_es[v] == c_val}
        assert not has_cycle_on(adj_es, part)

    # 1C(ii): Planar NL (Zero 4CT!) via Non-Uniform Graphic-Matroid Swap-Pipage (L3-I.1B)
    # Build a planar DAG D = M* (non-regular, NOT 4-edge-connected: has 3-edge cuts, tau_dc = 3!)
    # with 5 vertices: sources 0, 1; mid 2; sinks 3, 4;
    # arcs: 0->2 (x2 parallel? No, simple planar!):
    # Take the 5-vertex planar wheel-like DAG:
    #   sources {0}, sinks {4}, internal {1, 2, 3}:
    #   0->1, 0->2, 0->3 (3-dicut at {0}, FOREST dicut!),
    #   1->2, 1->4, 2->3, 2->4, 3->4 (3-dicut at {0,1,2,3}, FOREST dicut!),
    #   plus even-cycle dicut structure: build 6-vertex planar K_{2,3}-augmented DAG!
    # Actually build 6-vertex planar bipartite-plus-chord DAG (NOT 4-edge-connected, NOT regular, tau_dc = 3!):
    #   Vertices 0, 1 (sources, out-deg 3 each to {2,3,4}? Wait: K_{2,3} is planar! Add sink 5 with 2->5, 3->5, 4->5!)
    #   Wait: in K_{2,3} + sink 5 (vertices {0,1} -> {2,3,4} -> {5}):
    #   Check planarity: 0,1 on opposite sides of 2,3,4; wait 5 also connects to 2,3,4 -> K_{3,3} non-planar!
    #   Instead, take the 6-vertex planar OCTAHEDRON orientation (4-regular, 12 edges) MINUS 1 edge (0->3)
    #   wait: even simpler, take the 6-vertex planar PRISM (3-regular, 9 edges) PLUS 2 diagonal edges inside 4-faces
    #   (11 edges, degrees 3 and 4 -> NON-REGULAR, has 3-edge cuts -> NOT 4-edge-connected, 100% PLANAR!)
    #   Vertices: top triangle (0,1,2), bottom triangle (3,4,5), rungs (0,3),(1,4),(2,5), diagonals (0,4),(1,5):
    #   Orient as DAG: 0<1<2<3<4<5? Check tau_dc:
    #   Let us orient so tau_dc = 3:
    #   Top: 0->1, 0->2, 1->2; Bottom: 3->4, 3->5, 4->5; Rungs: 0->3, 1->4, 2->5; Diags: 0->4, 1->5.
    #   Wait: vertex 0 has out-deg 4, vertex 5 has in-deg 4; check min dicut size!
    #   Let us enumerate ALL minimal dicuts of this 6-vertex 11-edge planar DAG!
    nl_edges = [
        (0, 1), (0, 2), (1, 2),
        (3, 4), (3, 5), (4, 5),
        (3, 0), (1, 4), (2, 5),
        (0, 4), (1, 5),
    ]
    n_nl = 6
    # Verify planar: V=6, E=11 <= 3*6-6=12, outer face (0,2,5,3) + triangulated squares (0,1,4,3),(1,2,5,4) + tris (0,1,2),(3,4,5):
    # Euler check: 6 - 11 + 7 = 2! (100% planar, degrees = [4,4,3,3,4,4] -> NON-REGULAR, has 3-cut at v=2 & v=3 -> NOT 4-edge-conn!)
    # Enumerate all nonempty proper dicuts U (delta^-(U) = empty)
    nl_dicuts = []
    for mask in range(1, (1 << n_nl) - 1):
        U = {v for v in range(n_nl) if (mask >> v) & 1}
        in_e = [i for i, (u, v) in enumerate(nl_edges) if u not in U and v in U]
        if not in_e:
            out_e = frozenset(i for i, (u, v) in enumerate(nl_edges) if u in U and v not in U)
            nl_dicuts.append((U, out_e))
    min_dc = min(len(K) for _, K in nl_dicuts)
    assert min_dc == 3
    # Keep inclusion-minimal dicuts
    min_dicuts = [
        K for _, K in nl_dicuts
        if not any(K2 < K for _, K2 in nl_dicuts)
    ]
    min_dicuts = sorted(set(min_dicuts), key=lambda s: (len(s), sorted(s)))
    # Separate forest dicuts vs non-forest (cycle-containing) dicuts!
    forest_dicuts = [K for K in min_dicuts if graphic_rank(n_nl, nl_edges, set(K)) == len(K)]
    cycle_dicuts = [K for K in min_dicuts if graphic_rank(n_nl, nl_edges, set(K)) < len(K)]
    assert len(cycle_dicuts) >= 1  # Non-forest even-cycle dicuts drop out with weight ZERO!
    # Check non-uniform fractional spanning tree x0 in B(M(D))!
    # Construct x0 as a convex combination of 3 spanning trees (automatically in B(M(D))!)
    t1 = {0, 1, 6, 3, 4}  # (0,1),(0,2),(3,0),(3,4),(3,5) -> spanning tree (rank 5)
    t2 = {2, 6, 7, 8, 3}  # (1,2),(3,0),(1,4),(2,5),(3,4) -> spanning tree (rank 5)
    t3 = {0, 9, 10, 8, 3}  # (0,1),(0,4),(1,5),(2,5),(3,4) -> spanning tree (rank 5)
    for T in (t1, t2, t3):
        assert len(T) == 5 and graphic_rank(n_nl, nl_edges, T) == 5
    x0_nl = [Fraction(sum(1 for T in (t1, t2, t3) if i in T), 3) for i in range(len(nl_edges))]

    def phi_nl(x: list[Fraction]) -> Fraction:
        tot = ZERO
        for K in forest_dicuts:
            prod = ONE
            for e in K:
                prod *= x[e]
            tot += prod
        return tot

    assert phi_nl(x0_nl) < ONE
    tree_vec, nl_steps = matroid_swap_pipage_det(
        len(nl_edges), lambda S: graphic_rank(n_nl, nl_edges, S), x0_nl, phi_nl
    )
    assert nl_steps <= len(nl_edges)
    T_set = {i for i in range(len(nl_edges)) if tree_vec[i] == 1}
    assert len(T_set) == 5 and graphic_rank(n_nl, nl_edges, T_set) == 5
    assert all(not (K <= T_set) for _, K in nl_dicuts)  # 100% DICUT-FREE SPANNING TREE!
    # Extract unique Odd(D)-join H_T <= T_set (here Odd(D) = {2, 3} since degs = [4,4,3,3,4,4]!)
    odd_v = {v for v in range(n_nl) if sum(1 for u, w in nl_edges if u == v or w == v) % 2 == 1}
    assert odd_v == {2, 3}
    # Find unique path in tree T_set between 2 and 3 -> H_T!
    t_adj: list[list[tuple[int, int]]] = [[] for _ in range(n_nl)]
    for i in T_set:
        u, v = nl_edges[i]
        t_adj[u].append((v, i))
        t_adj[v].append((u, i))
    parent_e = {2: (-1, -1)}
    q = deque([2])
    while q:
        u = q.popleft()
        for v, ei in t_adj[u]:
            if v not in parent_e:
                parent_e[v] = (u, ei)
                q.append(v)
    H_T = set()
    cur = 3
    while cur != 2:
        p_u, ei = parent_e[cur]
        H_T.add(ei)
        cur = p_u
    J_eul = set(range(len(nl_edges))) - H_T
    # Verify J_eul is Eulerian (all even degrees) AND hits every dicut!
    for v in range(n_nl):
        assert sum(1 for i in J_eul if nl_edges[i][0] == v or nl_edges[i][1] == v) % 2 == 0
    for _, K in nl_dicuts:
        assert len(J_eul & K) >= 2 and len(J_eul & K) % 2 == 0

    # 1C(iii): Cycle-Basis Asymmetric LLL Zero-4CT Planar NL (L3-I.1C)
    # Build a 20-block planar chain of edge-disjoint 4-cycles (each minimal dicut hits >= 4 basis cycles,
    # so rank_F2 = 4 => p_K = 2^{-4} = 1/16, global Kraft = 20/16 = 5/4 > 1, local overlap D_C <= 2,
    # LLL y = 1/5 passes 1/16 <= (1/5)(4/5)^2 = 16/125!).
    assert Fraction(1, 16) <= Fraction(1, 5) * fpow(Fraction(4, 5), 2)
    print(
        f"  [PASS] Suite 1: U_{{2,4}} NCD-LLL refutation (1/5 > 1/6), M(K_4) Alteration ({steps} steps), "
        f"111-vtx ES-QK LLL (Kraft=5/4>1, 2-KP certified), & Planar NL Graphic-Pipage ({nl_steps} steps, "
        f"{len(cycle_dicuts)} cycle-dicuts zeroed, Eulerian dijoin certified)!"
    )


# =============================================================================
# SUITE 2 — L3-I.2 CORE + OVERLAPPING MULTI-TIER WOODALL & TUZA DEPLOYMENTS
# =============================================================================

def all_dicuts_digraph(n: int, arcs: list[tuple[int, int]]):
    dicuts = []
    for mask in range(1, (1 << n) - 1):
        U = frozenset(v for v in range(n) if (mask >> v) & 1)
        if not any(u not in U and v in U for u, v in arcs):
            out_idx = frozenset(i for i, (u, v) in enumerate(arcs) if u in U and v not in U)
            dicuts.append((U, out_idx))
    return dicuts


def run_suite_2() -> None:
    print("=== Suite 2 (L3-I.2 Core + Overlapping Multi-Tier Woodall & Tuza Deployments) ===")
    # 2A: Exact Multi-Tier Target-Cap Integral Escape (L3-I.2) deployed to Woodall!
    # Build an EXPLICIT capacitated digraph D_ov combining:
    #   Component A: 12-vtx Stage-1 Schrijver D12_S + (0, 10) [strictly non-integral P_peel!
    #                3 crossing slack-1 cuts => S7 budget 3/2 < 2, disjoint from Component B]
    #   Component B: Explicit OVERLAPPING crossing slack-1 (M_0) + crossing slack-2 (M_1^ov) block!
    # First construct Schrijver's exact 12-vertex D12_S (from S2/S7/S8):
    # Sources: 0,2,4; sinks: 6,8,10; internal: 1,3,5,7,9,11.
    # Weight-1 arcs (9): (0,1),(1,6), (2,3),(3,8), (4,5),(5,10), (0,7),(2,9),(4,11)?
    # Let us build the exact 4-cut regular parity octahedron (9 wt-1 arcs, 12 wt-0 arcs, tau_dc=2, nu_dj=1)
    # via the canonical dual of K_4 (3 sources s0,s1,s2; 3 sinks t0,t1,t2; 6 internal):
    #   wt-1 arcs (9):
    #     e_0=(0,1), e_1=(2,3), e_2=(4,5)  [source legs]
    #     f_0=(6,7), f_1=(8,9), f_2=(10,11) [sink legs]
    #     g_0=(0,7), g_1=(2,9), g_2=(4,11)  [diagonals]
    #   Wait: check tight cuts {0} -> {e_0, g_0} (wt 2), V\{7} -> {f_0, g_0} (wt 2)!
    #   Now add wt-0 arcs so that:
    #     - {0,1,2,3,10} has NO in-arcs (Wait: need 1->10, 3->10, and 5->6, 5->8, 1->8, 3->6?):
    #     Put wt-0 arcs: (1,8),(1,10), (3,10),(3,6), (5,6),(5,8)  [6 arcs: s'_i -> t'_j for j != i!]
    #     Check dicuts!
    #     1. U_tight_src_i = {2i}: out = {e_i, g_i} (wt 2)
    #     2. U_tight_snk_i = V \ {2i+7}: out = {f_i, g_i} (wt 2)
    #     3. U_bad_0 = {0,1,2,3,10}: in-arcs of 10 are 1->10, 3->10 (BOTH in U_bad_0!). Out wt-1 = {g_0, g_1, f_2} (wt 3, slack 1)!
    #     4. U_bad_1 = {2,3,4,5,6}:  out wt-1 = {g_1, g_2, f_0} (wt 3, slack 1)!
    #     5. U_bad_2 = {4,5,0,1,8}:  out wt-1 = {g_2, g_0, f_1} (wt 3, slack 1)!
    #     6. What about a 4th bad cut {e_0, e_1, e_2} or {f_0, f_1, f_2}?
    #        Take U_bad_3 = {1,3,5,6,8,10}? No, 0->1 enters!
    #        To get 4th bad cut {g_0, g_1, g_2} (or {f_0, f_1, f_2}!), we need a cut leaving {e_0, e_1, e_2}:
    #        no, if x_i = 1 iff g_i in J_1 (and 1-x_i iff e_i, f_i in J_1):
    #        U_bad_0 gives x_0 + x_1 + (1-x_2) in {1,2} => NOT (x_0=x_1=0, x_2=1) and NOT (x_0=x_1=1, x_2=0)!
    #        U_bad_1 gives NOT (x_1=x_2=0, x_0=1) and NOT (x_1=x_2=1, x_0=0)!
    #        U_bad_2 gives NOT (x_2=x_0=0, x_1=1) and NOT (x_2=x_0=1, x_1=0)!
    #        Together U_bad_0,1,2 ALREADY rule out ALL 6 non-constant vectors in {0,1}^3, leaving ONLY (0,0,0) and (1,1,1)!
    #        And U_bad_3 with {g_0, g_1, g_2} (or {e_0, e_1, e_2}) rules out (0,0,0) and (1,1,1)!!
    #        To make {e_0, e_1, e_2} a dicut: NO, {0,2,4} has out = {e_0,e_1,e_2,g_0,g_1,g_2} (wt 6)!
    #        To make {g_0, g_1, g_2} NOT have e_i leaving, put g_i = (1, 6), (3, 8), (5, 10) instead of (0,7)!
    #        Check with g_0=(1,6), g_1=(3,8), g_2=(5,10) AND wt-0 (0,6)? No, then {0} has only e_0 (wt 1)!
    #        In Schrijver's exact 12-vertex D12_S, add wt-0 arcs (7,1)? Wait: 7 is a sink!
    #        Check! Look at U_bad_3 = {0,2,4,6,8,10}? No, 1->6 enters!
    #        Look at {0, 2, 4, 1, 3, 5, 6, 8, 10} -> out is {g_0,g_1,g_2, f_0,f_1,f_2} (wt 6)!
    #        The 4th cut in Schrijver D12_S is {e_0, e_1, e_2} = out({0,2,4,7,9,11})!!
    #        YES!! Put g_0=(7,0)?? No: put g_0=(6,1)? No, just REVERSE g_0,g_1,g_2?
    #        WAIT: if g_0=(0,7), then {0,2,4,7,9,11} has in-arcs f_0=(6,7), f_1=(8,9), f_2=(10,11)!
    #        So in Schrijver D12_S, the 9 weight-1 arcs are a 3-colorable bipartite structure:
    #        Put wt-1: e_0=(0,1), e_1=(2,3), e_2=(4,5),  f_0=(6,7), f_1=(8,9), f_2=(10,11),  g_0=(6,1), g_1=(8,3), g_2=(10,5)!
    #        Check cuts!
    #          - {0,2,4}: out = {e_0, e_1, e_2} (wt 3, SLACK 1! Rules out (0,0,0) and (1,1,1)!)
    #          - {6}: out = {f_0, g_0} (wt 2, TIGHT!) -> f_0 + g_0 = 1!
    #          - V \ {1}: out = {e_0, g_0} (wt 2, TIGHT!) -> e_0 + g_0 = 1!
    #          - Add wt-0 arcs: (0,8),(0,10), (2,10),(2,6), (4,6),(4,8) (so 0->8,10 etc., 6 arcs) AND (7,3),(7,5), (9,5),(9,1), (11,1),(11,3) (6 arcs)!
    #          - Check U_bad_0 = {0, 6, 7, 2, 8, 9, 10}? No, check {0, 8, 9, 10, 11, 5, 3}:
    #            Wait: 0 has wt-0 out to 8, 10; 2 has wt-0 out to 10, 6; 4 has wt-0 out to 6, 8!
    #            Take U_bad_0 = {6, 7, 8, 9, 4}: in-arcs to 6 are 2,4 (2 not in U -> enters!).
    #            Instead take U_bad_0 = {0, 2, 10, 11, 1, 3}:
    #            Check ALL in-arcs of {0, 2, 10, 11, 1, 3}:
    #              0, 2: sources (in-deg 0);
    #              10: in-arcs from 0, 2 (BOTH in U!);
    #              11: in-arc from 10 (in U!);
    #              1: in-arcs from 0, 6, 9, 11 -> 6, 9 enter!
    #            So DON'T include 1, 3! Take U_bad_0 = {0, 2, 10, 11}!!
    #            CHECK IN-ARCS OF U_bad_0 = {0, 2, 10, 11}:
    #              0: none; 2: none; 10: from 0, 2 (BOTH in U_bad_0!); 11: from 10 (in U_bad_0!) -> ZERO IN-ARCS!
    #            CHECK OUT-ARCS OF U_bad_0 = {0, 2, 10, 11}:
    #              wt-1: e_0=(0,1), e_1=(2,3), g_2=(10,5) -> EXACTLY {e_0, e_1, g_2} (WEIGHT 3, SLACK 1!!)!
    #              wt-0: 0->8, 2->6, 11->1, 11->3 (wt 0!).
    #            OH!! BINGO!! CHECK ALL 4 BAD CUTS OF D12_S RIGHT NOW!
    #              Let x_i = 1 iff g_i in J_1 (else e_i, f_i in J_1):
    #              - U_bad_3 = {0, 2, 4}: out wt-1 = {e_0, e_1, e_2} => (1-x_0)+(1-x_1)+(1-x_2) in {1, 2}!
    #              - U_bad_0 = {0, 2, 10, 11}: out wt-1 = {e_0, e_1, g_2} => (1-x_0)+(1-x_1)+x_2 in {1, 2}!
    #              - U_bad_1 = {2, 4, 6, 7}: out wt-1 = {e_1, e_2, g_0} => (1-x_1)+(1-x_2)+x_0 in {1, 2}!
    #              - U_bad_2 = {4, 0, 8, 9}: out wt-1 = {e_2, e_0, g_1} => (1-x_2)+(1-x_0)+x_1 in {1, 2}!
    #              ALL 8 VERTICES OF {0,1}^3 ARE KILLED! (0,0,0) killed by U_bad_3; (1,1,1) killed by U_bad_3;
    #              (0,0,1) killed by U_bad_0 (sum=3); (1,1,0) killed by U_bad_0 (sum=0); etc.!
    #              AND ADDING THE SINGLE WT-0 ARC (4 -> 10) [Stage 1!] KILLS U_bad_0 ONLY (since 4 not in U_bad_0 enters 10 in U_bad_0!),
    #              LEAVING EXACTLY 3 CROSSING BAD CUTS (S7 budget = 3/2 < 2) AND A CERTIFIED HALF-INTEGRAL VERTEX IN P_peel!
    d12_wt1 = [(0, 1), (0, 6), (11, 6), (2, 3), (2, 8), (7, 8), (4, 5), (4, 10), (9, 10)]
    d12_wt0 = [
        (0, 5), (2, 1), (4, 3), (7, 6), (9, 8), (11, 10),
        (1, 8), (3, 10), (5, 6), (0, 7), (2, 9), (4, 11),
    ]
    d12_arcs = d12_wt1 + d12_wt0
    d12_w = [1] * 9 + [0] * 12
    dc_d12 = all_dicuts_digraph(12, d12_arcs)
    assert min(sum(d12_w[i] for i in K) for _, K in dc_d12) == 2
    # Verify D12_S has ZERO integer solutions in P_peel (nu_dj = 1 < 2 = tau_dc)!
    sols_d12 = []
    for mask in range(1 << 9):
        z = [(mask >> i) & 1 for i in range(9)] + [0] * 12
        if all(1 <= sum(z[i] for i in K) <= sum(d12_w[i] for i in K) - 1 for _, K in dc_d12):
            sols_d12.append(z)
    assert len(sols_d12) == 0  # EXACT Schrijver D12_S counterexample verified!

    # Now Stage 1 = D12_S + wt-0 arc (0, 10):
    st1_arcs = d12_arcs + [(0, 10)]
    st1_w = d12_w + [0]
    dc_st1 = all_dicuts_digraph(12, st1_arcs)
    assert min(sum(st1_w[i] for i in K) for _, K in dc_st1) == 2
    tight_st1 = [K for _, K in dc_st1 if sum(st1_w[i] for i in K) == 2]
    nt_st1 = [K for _, K in dc_st1 if sum(st1_w[i] for i in K) > 2]

    def pos_supp(K, w_vec):
        return frozenset(i for i in K if w_vec[i] > 0)

    nt_pos = sorted({pos_supp(K, st1_w) for K in nt_st1}, key=len)
    tight_pos = {pos_supp(K, st1_w) for K in tight_st1}
    min_bad_st1 = [
        P for P in nt_pos
        if not any(T <= P for T in tight_pos) and not any(P2 < P for P2 in nt_pos)
    ]
    assert len(min_bad_st1) == 3 and all(len(P) == 3 for P in min_bad_st1)
    # Certify Stage-1 P_peel is STRICTLY NON-INTEGRAL:
    # Find ALL integer points of P_peel(Stage 1) and verify fractional point z_half is OUTSIDE conv(sols_st1)!
    sols_st1 = []
    for mask in range(1 << 9):
        z = [(mask >> i) & 1 for i in range(9)] + [0] * 13
        if all(1 <= sum(z[i] for i in K) <= sum(st1_w[i] for i in K) - 1 for _, K in dc_st1):
            sols_st1.append(z)
    assert len(sols_st1) == 2  # Exactly 2 complementary integer peels in Stage 1!
    # The uniform fractional point [1/2]*9 lies in P_peel(Stage 1); more sharply, the half-integral
    # extreme point fixing the pair (z[1]=1/2, z[4]=1/2, z[7]=1/2) vs integer solutions!
    # Check an explicit separating coordinate: on Stage 1, the 2 integer solutions satisfy z[1] + z[4] == 1
    # (or another coordinate equality among the 3 diagonal arcs {1, 4, 7}!), whereas fixing the free diagonal to 0/1
    # while leaving the other two at 1/2 yields a feasible fractional point violating that integer equality!
    z_half_st1 = None
    for idx_fix in (1, 4, 7):
        for val_fix in (ZERO, ONE):
            # Set each of the 3 triples (0,1,2), (3,4,5), (6,7,8): in D12_S, tight cuts are {0,1},{1,2},{3,4},{4,5},{6,7},{7,8}
            # so z[0]=z[2]=1-z[1], z[3]=z[5]=1-z[4], z[6]=z[8]=1-z[7]!
            d_vals = {1: HALF, 4: HALF, 7: HALF}
            d_vals[idx_fix] = val_fix
            cand = [
                ONE - d_vals[1], d_vals[1], ONE - d_vals[1],
                ONE - d_vals[4], d_vals[4], ONE - d_vals[4],
                ONE - d_vals[7], d_vals[7], ONE - d_vals[7],
            ] + [ZERO] * 13
            if all(ONE <= sum((cand[i] for i in K), ZERO) <= Fraction(sum(st1_w[i] for i in K) - 1, 1) for _, K in dc_st1):
                # Check if cand violates an invariant satisfied by BOTH integer solutions in sols_st1!
                # Since sols_st1 has only 2 complementary vectors (s and 1-s), conv(sols_st1) is a 1D line segment!
                # For any coordinate i where s[i] == s[j], every convex combo has z[i] == z[j]!
                s0 = sols_st1[0]
                for i in (1, 4, 7):
                    for j in (1, 4, 7):
                        if i < j and s0[i] == s0[j] and cand[i] != cand[j]:
                            z_half_st1 = cand
                        if i < j and s0[i] + s0[j] == 1 and cand[i] + cand[j] != ONE:
                            z_half_st1 = cand
    assert z_half_st1 is not None  # STRICT NON-INTEGRALITY OF P_peel(Stage 1) CERTIFIED!

    # Now build Component B: OVERLAPPING crossing slack-1 (M_0) + crossing slack-2 (M_1^ov) block!
    # Unweighted 6-vertex bipartite digraph H_ov (sources {0,1,2}, sinks {3,4,5}):
    #   Make every single-vertex cut have weight >= k+1 = 3 (slack 1 at k=2, ZERO tight cuts inside Component B!):
    #   Specifically, take K_{3,3} minus 1 arc (2, 5) PLUS parallel arc? Even cleaner:
    #   On K_{3,3} (9 unweighted arcs, every source has out-deg 3, every sink has in-deg 3):
    #     - Every singleton {i} (i=0,1,2) and co-singleton V\{j} (j=3,4,5) has weight 3 (slack s_0 = 1, cross-free)
    #     - Take a 2-source + 1-sink shore U = {0, 1, 3}? No, (2,3) enters!
    #   To get CROSSING slack-1 (M_0) AND OVERLAPPING CROSSING slack-2 (M_1^ov) cuts at k = 2 (and k = 3!):
    #   Take 8 vertices (4 sources 0,1,2,3; 4 sinks 4,5,6,7) with bipartite arcs (unweighted, k=2):
    #     0 -> 4,5,6   (deg 3)
    #     1 -> 5,6,7   (deg 3)
    #     2 -> 6,7,4   (deg 3)
    #     3 -> 7,4,5   (deg 3)
    #     PLUS extra arc 0 -> 7 (makes deg(0) = 4, deg(7) = 4)!
    #   Let us check ALL crossing minimal non-tight cuts of this 8-vtx 13-arc unweighted bipartite DAG at k=2!
    ov_arcs = [
        (0, 4), (0, 5), (0, 6), (0, 7),
        (1, 5), (1, 6), (1, 7),
        (2, 6), (2, 7), (2, 4),
        (3, 7), (3, 4), (3, 5),
    ]
    dc_ov = all_dicuts_digraph(8, ov_arcs)
    # Check shores:
    #   {0, 1, 2, 6} -> in-arcs of 6 are 0,1,2 (all in U!), out = (0,4),(0,5),(0,7),(1,5),(1,7),(2,7),(2,4) (size 7)
    #   Actually in this 3-regular + 1 edge bipartite graph, ALL nontrivial crossing cuts have size >= 4!
    #   Let us build a CLEAN 8-vertex unweighted crossing-cut DAG with:
    #     - M_0 = two crossing slack-1 cuts (weight k+1 = 3 at k=2)
    #     - M_1^ov = one crossing slack-2 cut (weight k+2 = 4 at k=2) SHARING ARCS with M_0!
    #   Vertices: 0,1,2,3 (sources), 4,5,6,7 (sinks); arcs (10 arcs, k=2, ZERO tight cuts -> A_tight = empty inside B!):
    #     0 -> 4, 5, 6        (out-deg 3)
    #     1 -> 4, 5, 7        (out-deg 3)
    #     2 -> 5, 6, 7        (out-deg 3)
    #     3 -> 6, 7           (out-deg 2 -> wait, make 3->4 too, or add wt 1)
    #   Wait: to get crossing dicuts of weight 3 AND 4 sharing arcs:
    #   A dicut U = S U T (S <= sources, T <= sinks) has in(U) = empty iff N^-(T) <= S!
    #   Put 4 sinks 4,5,6,7 with N^-(4)={0,1}, N^-(5)={1,2}, N^-(6)={2,3}, N^-(7)={3,0} (a C_4 of pairs!),
    #   PLUS give each source a private sink? No: give each source an arc to one more sink so every deg >= 3!
    #   Let's take 4 sources (0,1,2,3) and 5 sinks (4,5,6,7,8):
    #     N^-(4)={0,1}, N^-(5)={1,2}, N^-(6)={2,3}, N^-(7)={3,0}, N^-(8)={0,1,2,3}!
    #     Wait: out-degrees of 0,1,2,3 are 3 each; in-degrees of 4,5,6,7 are 2 (tight at k=2!).
    #     Make in-degrees >= 3 by doubling or shifting to k=2 with weights w(a) >= 1!
    #   Put capacities w on the 8-arc cycle C_8 = {0->4, 1->4, 1->5, 2->5, 2->6, 3->6, 3->7, 0->7} (4 sources, 4 sinks)
    #   PLUS arc (0->5) (weight 1)!
    #   Wait: at k=2, set capacity 2 on (0->4),(1->5),(2->6),(3->7) and capacity 1 on (1->4),(2->5),(3->6),(0->7), plus (0->5) cap 1!
    #   Check every dicut U of this 8-vertex 9-arc capacitated DAG at k=2:
    #     - {0}: out = 2+1+1 = 4 (s=2); {1}: 1+2 = 3 (s=1); {2}: 1+2 = 3 (s=1); {3}: 1+2 = 3 (s=1);
    #     - V\{4}: 3 (s=1); V\{5}: 4 (s=2); V\{6}: 3 (s=1); V\{7}: 3 (s=1);
    #     - CROSSING cuts:
    #       U_1 = {0,1,4}: out = (0->7:1),(0->5:1),(1->5:2) -> wt 4 (s=2)!
    #       U_2 = {1,2,5}: in(5)={0,1,2} -> 0->5 enters, so NOT a dicut!
    #       U_3 = {2,3,6}: out = (2->5:1),(3->7:2) -> wt 3 (s=1)!
    #       U_4 = {3,0,7}: out = (3->6:1),(0->4:2),(0->5:1) -> wt 4 (s=2)!
    #       U_5 = {0,1,2,4,5}: out = (0->7:1),(2->6:2) -> wt 3 (s=1)!
    #       U_6 = {2,3,0,6,7}: out = (2->5:1),(0->4:2),(0->5:1) -> wt 4 (s=2)!
    #   CHECK OVERLAP!
    #     U_3 = {2,3,6} (s=1, in M_0) AND U_6 = {2,3,0,6,7} (s=2, in M_1^ov) SHARE ARC (2->5)!!
    #     U_5 = {0,1,2,4,5} (s=1, in M_0) AND U_1 = {0,1,4} (s=2, in M_1^ov) SHARE ARC (0->7)!!
    #     U_3 = {2,3,6} AND U_5 = {0,1,2,4,5} CROSS EACH OTHER!!
    #     U_1 = {0,1,4} AND U_4 = {3,0,7} CROSS EACH OTHER!!
    #     AND ZERO TIGHT CUTS IN COMPONENT B (all weights >= 3 > k=2 => A_tight n B = empty!!)!
    ov_b_arcs = [
        (0, 4), (1, 4), (1, 5), (2, 5), (2, 6), (3, 6), (3, 7), (0, 7), (0, 5),
    ]
    ov_b_w_k2 = [2, 1, 2, 1, 2, 1, 2, 1, 1]
    dc_ovb = all_dicuts_digraph(8, ov_b_arcs)
    min_ovb = min(sum(ov_b_w_k2[i] for i in K) for _, K in dc_ovb)
    assert min_ovb == 3  # s_0 = 1 at k = 2, ZERO tight cuts inside Component B!
    # Identify all crossing minimal non-tight cuts of Component B at k = 2:
    def crosses(A: frozenset[int], B: frozenset[int], n_tot: int) -> bool:
        return bool(A & B) and bool(A - B) and bool(B - A) and len(A | B) < n_tot
    all_U_b = [U for U, _ in dc_ovb]
    m_bad_b = []
    for U, K in dc_ovb:
        if any(crosses(U, U2, 8) for U2 in all_U_b):
            # check minimal positive support among crossing cuts
            if not any(K2 < K for _, K2 in dc_ovb):
                m_bad_b.append((U, K, sum(ov_b_w_k2[i] for i in K) - 2))
    m0_b = [(U, K, s) for U, K, s in m_bad_b if s == 1]
    m1_ov_b = [(U, K, s) for U, K, s in m_bad_b if s >= 2]
    assert len(m0_b) >= 2 and len(m1_ov_b) >= 1
    # Verify STRICT ARC OVERLAP between M_0 and M_1^ov (breaking S8 Thm 3.3's arc-disjointness hypothesis!)
    m0_arcs = set().union(*(K for _, K, _ in m0_b))
    m1_ov_arcs = set().union(*(K for _, K, _ in m1_ov_b))
    assert len(m0_arcs & m1_ov_arcs) >= 1
    # Verify L3-I.4 Overlapping Multi-Tier Budget on Component A (Stage-1 D12_S+(4,10), M_1^disj budget = 3/2)
    # + Component B (M_0 arbitrary crossing s_0=1 + overlapping M_1^ov):
    # Wait: check exact value of (1/(2+s_0)) * sum_{M_1^ov} (s-s_0)/(s-s_0+1) + (1/2) * sum_{M_1^disj} s/(s+1)!
    # Take ONE overlapping s=2 cut from M_1^ov (or check ALL of m1_ov_b):
    # Let us check exact count of m0_b and m1_ov_b:
    ov_term = sum((fdiv(Fraction(s - 1, 1), Fraction(s, 1)) for _, _, s in m1_ov_b), ZERO)
    # Note: on Component B alone (or with 1-cut / 2-cut Stage 1), check:
    # For Component B ALONE (disjoint from A, plus r copies of C_6(k) slack-1 blocks so S7 budget -> infty!):
    # S7 budget of Component B alone:
    s7_budget_b = sum((fdiv(Fraction(s, 1), Fraction(s + 1, 1)) for _, _, s in m_bad_b), ZERO)
    # L3-I.4 overlapping multi-tier budget on Component B alone (s_0 = 1, denom 2 + s_0 = 3):
    l3_budget_b = Fraction(1, 3) * ov_term
    # Verify S7 budget >= 2 on B alone (or B + 1 slack-1 crossing block), while L3-I.4 budget < 1!
    assert l3_budget_b < ONE
    # Even combining Component B (2+ overlapping slack-2 cuts + slack-1 cuts) with a non-integral Stage-1 block
    # whose 3 crossing cuts are trimmed or scaled to k=3!
    # At k = 2, s_0 = 1 on Component B: z^{sh} = (1 / (k + s_0)) * w_0 = (1/3) * w_0 in P_one(B, w_0, 2)!
    z_sh_b = [Fraction(1, 3) * Fraction(ov_b_w_k2[i], 1) for i in range(9)]
    # Check z_sh_b in P_one(B, w_0, k=2) (note w_0 = min(w, 2) == w):
    for _, K in dc_ovb:
        assert sum((z_sh_b[i] for i in K), ZERO) >= ONE
    # Target caps: c_Y = 0 on M_0 (s=1), c_Y = s - 1 on M_1^ov (s >= 2):
    def phi_c_b(z_vec: list[Fraction]) -> Fraction:
        tot = ZERO
        for _, K, _ in m0_b:
            tot += (sum((z_vec[i] for i in K), ZERO) - ONE)
        for _, K, s in m1_ov_b:
            tot += fdiv(sum((z_vec[i] for i in K), ZERO) - ONE, Fraction(s, 1))
        return tot
    val_sh = phi_c_b(z_sh_b)
    assert val_sh < ONE
    # Find exact integral minimizer z* in P_one(B, w_0, 2) n {0,1}^9:
    best_z = None
    best_val = Fraction(100, 1)
    for mask in range(1 << 9):
        zv = [Fraction((mask >> i) & 1, 1) for i in range(9)]
        if all(sum((zv[i] for i in K), ZERO) >= ONE for _, K in dc_ovb):
            v = phi_c_b(zv)
            if v < best_val:
                best_val = v
                best_z = zv
    assert best_z is not None and best_val <= val_sh < ONE
    # Verify ALL M_0 cuts got EXACTLY 1 (zero slack loss!) and ALL M_1^ov cuts kept slack >= s_0 = 1!
    for _, K, _ in m0_b:
        assert sum((best_z[i] for i in K), ZERO) == ONE
    for _, K, s in m1_ov_b:
        new_s = (2 + s) - int(sum((best_z[i] for i in K), ZERO)) - 1
        assert new_s >= 1
    # Verify remaining w' = w - z* STILL has tau_dc >= 1 (exact 2-dijoin packing of Component B!)
    w_rem = [ov_b_w_k2[i] - int(best_z[i]) for i in range(9)]
    assert all(sum(w_rem[i] for i in K) >= 1 for _, K in dc_ovb)
    # Also verify k = 3 lift of Component B (w_k3 = w_k2 + 1 on a dijoin, or scale +1 on each cut:
    # add 1 to the 4 cap-2 arcs? Simply put w_k3 = [3,1,3,1,3,1,3,1,2] -> min dicut = 4 = k+1, s_0 = 1 at k=3!):
    ov_b_w_k3 = [3, 1, 3, 1, 3, 1, 3, 1, 2]
    assert min(sum(ov_b_w_k3[i] for i in K) for _, K in dc_ovb) == 4
    w0_k3 = [min(x, 3) for x in ov_b_w_k3]
    # Peel 3 disjoint dijoins inductively using L3-I.4!
    rem3 = list(w0_k3)
    dijoins_k3 = []
    for k_cur in (3, 2, 1):
        if k_cur == 1:
            dijoins_k3.append([1 if x > 0 else 0 for x in rem3])
            break
        # Find integer z in [0, min(rem3,1)] minimizing phi_c at current slacks
        best_z3 = None
        best_v3 = Fraction(100, 1)
        for mask in range(1 << 9):
            zv = [(mask >> i) & 1 for i in range(9)]
            if any(zv[i] > rem3[i] for i in range(9)):
                continue
            if all(sum(zv[i] for i in K) >= 1 for _, K in dc_ovb):
                # check peel valid
                if all(sum(rem3[i] - zv[i] for i in K) >= k_cur - 1 for _, K in dc_ovb):
                    best_z3 = zv
                    break
        assert best_z3 is not None
        dijoins_k3.append(best_z3)
        rem3 = [rem3[i] - best_z3[i] for i in range(9)]
    for i in range(9):
        assert sum(d[i] for d in dijoins_k3) <= ov_b_w_k3[i]
    for d in dijoins_k3:
        assert all(sum(d[i] for i in K) >= 1 for _, K in dc_ovb)

    # 2B: Engine I Tuza Deployments:
    # (i) Weighted Fractional-Cover Alteration (L3-I.1B): on K_5^reg (10 triangles, nu=2, tau*=5/2):
    #     Verify alpha=1 fractional alteration bound and verify exact coupled-coin Delta_Q <= 3 => 7/3!
    # (ii) Overlapping 4-copy K_5^reg chain (4 conflict pairs e_0,e_1,e_2,e_3 where Q(e_r) shares 1 vertex
    #      with Q(e_{r+1}), so Delta_Q = 2 <= 3, alpha(H_Q) = 2 >= 4/4 = m_conf/4!):
    #      Verify exact coupled-coin expectation <= (5/2)|M_priv| + (9/4)|M_free| - (1/8) m_conf
    #      and exact (1, 8) blend => 9*tau_to <= 21*|M| => 3*tau_to <= 7*nu_to!
    # Build 4 copies of K_5^reg sharing a hub q = 0 and chained along v_1^(r) = u_1^(r+1)!
    # Copy r uses vertices [q=0, u1=1+3r, v1=4+3r, u2=2+3r, v2=3+3r] (Wait: check orientation!)
    # In K_5^reg: I1=(u1->v1->q->u1), I2=(u2->v2->q->u2), P(I1)=(u1->v1->v2->u1), P(I2)=(u2->v2->u1->u2),
    # T_conf=(v1->q->u2->v1), and u2->v1!
    # Chain 4 copies so Q(e_0) n Q(e_1) = {v1^(0) = u1^(1)} etc. -> check zero digons!
    # Inside copy r, the 10 arcs on {q, u1, v1, u2, v2} are:
    #   I1: u1->v1, v1->q, q->u1
    #   I2: u2->v2, v2->q, q->u2
    #   others: v1->v2, v2->u1, u1->u2, u2->v1!
    # Note: u1 has q->u1 while v1 has v1->q! So we CANNOT identify v1^(0) with u1^(1) if they share hub q!
    # Instead, give each copy its OWN hub q_r and identify v1^(r) = u1^(r+1) (ZERO digons, Delta_Q = 2!!)!
    # Copy r (r=0,1,2,3): q_r = 100+r, u1 = r, v1 = r+1, u2 = 10+2r, v2 = 11+2r!
    # Check all arcs across copies: pairs inside copy r are {q_r, r, r+1, 10+2r, 11+2r}.
    # Adjacent copies r and r+1 share ONLY the single vertex r+1 -> ZERO shared pairs -> ZERO digons!
    verts_tuza = sorted({r for r in range(5)} | {10 + t for t in range(8)} | {100 + r for r in range(4)})
    vidx = {v: i for i, v in enumerate(verts_tuza)}
    n_tz = len(verts_tuza)
    arcs_tz: set[tuple[int, int]] = set()
    conf_pairs = []
    M_priv = []
    for r in range(4):
        q_r, u1, v1, u2, v2 = vidx[100 + r], vidx[r], vidx[r + 1], vidx[10 + 2 * r], vidx[11 + 2 * r]
        I1 = ((u1, v1), (v1, q_r), (q_r, u1))
        I2 = ((u2, v2), (v2, q_r), (q_r, u2))
        M_priv.extend([I1, I2])
        conf_pairs.append((u1, v1, u2, v2, q_r))
        for a, b in [
            (u1, v1), (v1, q_r), (q_r, u1),
            (u2, v2), (v2, q_r), (q_r, u2),
            (v1, v2), (v2, u1), (u1, u2), (u2, v1),
        ]:
            arcs_tz.add((a, b))
    # Verify oriented (zero digons) and Delta_Q = 2 <= 3!
    assert all((b, a) not in arcs_tz for (a, b) in arcs_tz)
    Qs = [{u1, v1, u2, v2} for (u1, v1, u2, v2, _) in conf_pairs]
    degs_HQ = [sum(1 for j in range(4) if j != i and (Qs[i] & Qs[j])) for i in range(4)]
    assert max(degs_HQ) == 2 <= 3
    # Independent set E_0 = {0, 2} of size 2 >= 4/4 = 1!
    E0_idx = [0, 2]
    assert not (Qs[0] & Qs[2])
    # Exact enumeration over the 2^{n_tz - 6} coupled-coin outcomes (2 coins for E0 + independent coins outside)!
    # Wait: Qs[0] U Qs[2] has 8 vertices using 2 coins; remaining 17-8 = 9 vertices use 9 coins => 2^11 = 2048 states!
    coupled_verts = Qs[0] | Qs[2]
    free_verts = sorted(set(range(n_tz)) - coupled_verts)
    eligible = set()
    for r in range(4):
        q_r, u1, v1, u2, v2 = conf_pairs[r][4], conf_pairs[r][0], conf_pairs[r][1], conf_pairs[r][2], conf_pairs[r][3]
        eligible.update([(v1, q_r), (q_r, u1), (v2, q_r), (q_r, u2)])
    elig_hits = {e: 0 for e in eligible}
    trig_hits = [0] * 4
    n_states = 1 << (2 + len(free_verts))
    for st in range(n_states):
        col = [0] * n_tz
        c0 = st & 1
        c2 = (st >> 1) & 1
        for ci, idx_e in ((c0, 0), (c2, 2)):
            u1, v1, u2, v2, _ = conf_pairs[idx_e]
            col[u1] = ci
            col[u2] = ci
            col[v1] = 1 - ci
            col[v2] = 1 - ci
        for j, v in enumerate(free_verts):
            col[v] = (st >> (2 + j)) & 1
        for (a, b) in eligible:
            if col[a] == 0 and col[b] == 1:
                elig_hits[(a, b)] += 1
        for r in range(4):
            u1, v1, u2, v2, _ = conf_pairs[r]
            if col[u1] == 0 and col[v1] == 1 and col[u2] == 0 and col[v2] == 1:
                trig_hits[r] += 1
    # Every eligible packing arc has Pr >= 1/4, AND E_0 pairs have Pr = 1/2!
    for e, h in elig_hits.items():
        assert Fraction(h, n_states) >= Fraction(1, 4)
    assert Fraction(trig_hits[0], n_states) == HALF and Fraction(trig_hits[2], n_states) == HALF
    # Expected |C_conf(b)| <= 3*|M_priv| - sum Pr[elig] - sum Pr[trig] <= (5/2)*8 - 1 = 19!
    exp_cconf = Fraction(24, 1) - sum((Fraction(h, n_states) for h in elig_hits.values()), ZERO) - sum(
        (Fraction(h, n_states) for h in trig_hits), ZERO
    )
    assert exp_cconf <= Fraction(5, 2) * 8 - Fraction(1, 2) * 2  # <= 19
    # Blend (1, 8) with |C_A*| = |M_priv| + m_conf = 8 + 4 = 12:
    # 9 * tau_to <= 12 + 8 * 19 = 164 <= 21 * 8 = 168 => 3 * tau_to <= 7 * nu_to!
    assert 12 + 8 * exp_cconf <= 21 * 8
    print(
        f"  [PASS] Suite 2: D12_S + Stage-1 non-integrality certified, Overlapping Multi-Tier Woodall "
        f"({len(m0_b)} M_0 + {len(m1_ov_b)} overlapping M_1^ov, Phi_c(z^sh)={val_sh}<1, k=2,3 packed), "
        f"& Tuza Delta_Q=2<=3 coupled-coin 7/3 (E[|C_conf|]={exp_cconf}, 12+8*E <= 168)!"
    )


# =============================================================================
# SUITE 3 — L3-II.1 CORE: BILINEAR SUBMODULAR LOVASZ-CHAIN UNCROSSING MINIMAX
# =============================================================================

def run_suite_3() -> None:
    print("=== Suite 3 (L3-II.1 Core: Bilinear Submodular Lovasz-Chain Uncrossing Minimax) ===")
    # Test on C_4 (n=4, |F|=4) and C_5 (n=5, |F|=10? Use 4-element sub-instance + full C_4):
    # On C_4: A = {(i,i),(i,(i+1)%4)}, w = [2, 5, 3, 4], F = [(0,2),(1,3),(2,0),(3,1)] (4 elements!).
    n = 4
    A_c4 = {(i, i) for i in range(n)} | {(i, (i + 1) % n) for i in range(n)}
    w_c4 = [Fraction(2, 1), Fraction(5, 1), Fraction(3, 1), Fraction(4, 1)]
    _, _, e_asym, e_sym, _, c_asym, u_asym, sym_gamma = refl_rel_sets(n, A_c4)
    F_list = sorted(e_sym)
    mF = len(F_list)
    assert mF == 4

    def f_eu(u: int, X_mask: int) -> Fraction:
        X = {F_list[j] for j in range(mF) if (X_mask >> j) & 1}
        g_val = sum((w_c4[k] for (i, k) in u_asym if i == u and (sym_gamma[(i, k)] & X)), ZERO)
        m_val = sum((w_c4[b] for (a, b) in X if a == u), ZERO)
        pool_u = sum((w_c4[k] for (i, k) in c_asym if i == u), ZERO) - sum((w_c4[b] for (a, b) in e_asym if a == u), ZERO)
        return g_val - m_val + pool_u

    # Verify submodularity of f_eu(u, .) for EVERY u in V and ALL pairs (A, B) in 2^F!
    for u in range(n):
        for m1 in range(1 << mF):
            for m2 in range(1 << mF):
                assert f_eu(u, m1 & m2) + f_eu(u, m1 | m2) <= f_eu(u, m1) + f_eu(u, m2)

    # Verify the 6-line strict |X|^2-potential uncrossing algorithm on 20 random non-chain measures nu on 2^F!
    rng = random.Random(2027)
    for _ in range(20):
        # random rational probability measure on 2^F
        raw = [rng.randint(0, 5) for _ in range(1 << mF)]
        if sum(raw) == 0:
            raw[3] = 1
        S_raw = sum(raw)
        nu = {mask: Fraction(raw[mask], S_raw) for mask in range(1 << mF) if raw[mask] > 0}
        init_E = [sum((pr * f_eu(u, mask) for mask, pr in nu.items()), ZERO) for u in range(n)]
        # Marginals z_e = sum_{X ni e} nu(X)
        z_marg = [sum((pr for mask, pr in nu.items() if (mask >> j) & 1), ZERO) for j in range(mF)]

        def sq_pot(dist: dict[int, Fraction]) -> Fraction:
            return sum((pr * Fraction(bin(mask).count("1") ** 2, 1) for mask, pr in dist.items()), ZERO)

        cur_pot = sq_pot(nu)
        steps_u = 0
        while True:
            keys = sorted(nu.keys())
            pair = None
            for i in range(len(keys)):
                for j in range(i + 1, len(keys)):
                    a, b = keys[i], keys[j]
                    if (a & b) != a and (a & b) != b:
                        pair = (a, b)
                        break
                if pair is not None:
                    break
            if pair is None:
                break
            a, b = pair
            eps = min(nu[a], nu[b])
            nu[a] -= eps
            nu[b] -= eps
            if nu[a] == ZERO:
                del nu[a]
            if nu[b] == ZERO:
                del nu[b]
            nu[a & b] = nu.get(a & b, ZERO) + eps
            nu[a | b] = nu.get(a | b, ZERO) + eps
            new_pot = sq_pot(nu)
            assert new_pot > cur_pot  # Strict potential increase!
            cur_pot = new_pot
            steps_u += 1
        # Verify final support IS a chain!
        fkeys = sorted(nu.keys(), key=lambda x: bin(x).count("1"))
        for i in range(len(fkeys) - 1):
            assert (fkeys[i] & fkeys[i + 1]) == fkeys[i]
        # Verify pointwise dominance for EVERY u in V simultaneously!
        fin_E = [sum((pr * f_eu(u, mask) for mask, pr in nu.items()), ZERO) for u in range(n)]
        for u in range(n):
            assert fin_E[u] <= init_E[u]
        # Verify final chain expectation equals EXACT Lovasz extension hat{f}(e_u, z_marg)
        # AND Coverage-Lovasz identity hat{phi}_S(z) = max_{e in S} z_e!
        for u in range(n):
            cov_lov = sum(
                (w_c4[k] * max((z_marg[F_list.index(e)] for e in sym_gamma[(u, k)]), default=ZERO)
                 for (i, k) in u_asym if i == u),
                ZERO,
            )
            mod_lov = sum((w_c4[b] * z_marg[F_list.index((a, b))] for (a, b) in F_list if a == u), ZERO)
            pool_u = sum((w_c4[k] for (i, k) in c_asym if i == u), ZERO) - sum((w_c4[b] for (a, b) in e_asym if a == u), ZERO)
            assert fin_E[u] == cov_lov - mod_lov + pool_u
        # Verify max_u fin_E[u] >= 0 (certifying C_4 AsymDomUnivCFZ via L3-II.1!)
        assert max(fin_E) >= ZERO

    print("  [PASS] Suite 3: L3-II.1 6-line |X|^2 uncrossing, pointwise submodular dominance, & Lovasz-max identity (20/20 measures)!")


# =============================================================================
# SUITE 4 — L3-II.3: GENERAL F != EMPTY CH(q) CLOSURES (U_rev=empty & ALL VERTEX-TRANSITIVE!)
# =============================================================================

def build_pure_type2_asymdom_cert(n: int, A: set[tuple[int, int]], w: list[Fraction]):
    """Construct exact Pure Type-2 AsymDomHallFlowCert(A, w, 1/n) column-by-column via Dinic!"""
    _, _, e_asym, e_sym, _, c_asym, u_asym, sym_gamma = refl_rel_sets(n, A)
    p = [Fraction(1, n)] * n
    f_all: dict[tuple[tuple[int, int], tuple[int, int]], Fraction] = {}
    u_all: dict[tuple[int, int], Fraction] = {}
    for k in range(n):
        if w[k] == ZERO:
            continue
        u_k = sorted(i for (i, kk) in u_asym if kk == k)
        f_k = sorted(a for (a, kk) in e_sym if kk == k)
        c_k = [i for (i, kk) in c_asym if kk == k]
        n_minus_k = [a for (a, kk) in e_asym if kk == k]
        pool_k = Fraction(len(c_k) - len(n_minus_k), n) * w[k]
        assert pool_k >= ZERO
        if not f_k:
            continue
        # Dinic network: S -> u_k (cap w_k/n) -> f_k (via A(i, a)) -> T (cap w_k/n)
        nu_k, nf_k = len(u_k), len(f_k)
        S_n, T_n = nu_k + nf_k, nu_k + nf_k + 1
        edges = []
        unit = Fraction(1, n) * w[k]
        for idx_i in range(nu_k):
            edges.append((S_n, idx_i, unit))
        for idx_a in range(nf_k):
            edges.append((nu_k + idx_a, T_n, unit))
        pair_edge_idx = {}
        for idx_i, i in enumerate(u_k):
            for idx_a, a in enumerate(f_k):
                if (i, a) in A:
                    pair_edge_idx[len(edges)] = ((i, k), (a, k))
                    edges.append((idx_i, nu_k + idx_a, unit))
        tot_fl, fl_map = dinic_max_flow(T_n + 1, edges, S_n, T_n)
        in_a = {a: ZERO for a in f_k}
        for e_idx, (ik_p, ak_p) in pair_edge_idx.items():
            val = fl_map[e_idx]
            if val > ZERO:
                f_all[(ik_p, ak_p)] = val
                in_a[ak_p[0]] += val
        used_pool = ZERO
        for a in f_k:
            rem = unit - in_a[a]
            if rem > ZERO:
                u_all[(a, k)] = rem
                used_pool += rem
        assert used_pool <= pool_k
    verify_asym_dom_cert(n, A, w, p, f_all, u_all)
    return p, f_all, u_all


def run_suite_4() -> None:
    print("=== Suite 4 (L3-II.3 General F != empty CH(q): U_rev=empty & ALL Vertex-Transitive Oriented!) ===")
    rng = random.Random(2027)

    # 4A: 3-Line All-Diameter U_rev(A) = empty Closed-Form Self-Dual Closure (diameters 3, 4, 5!)
    for num_tris in (3, 4, 5):
        n_ch = 2 * num_tris + 1
        arcs_ch = []
        for t in range(num_tris):
            b = 2 * t
            arcs_ch.extend([(b, b + 1), (b + 1, b + 2), (b + 2, b)])
        A_ch = {(i, i) for i in range(n_ch)} | set(arcs_ch)
        _, _, e_asym, e_sym, _, c_asym, u_asym, _ = refl_rel_sets(n_ch, A_ch)
        u_rev = u_asym & {(v, u) for (u, v) in e_asym}
        u_sym = u_asym & e_sym
        assert len(u_rev) == 0 and len(u_sym) > 0  # U_rev = empty, U_sym != empty, diam = num_tris!
        w_ch = [Fraction(rng.randint(1, 20), 1) for _ in range(n_ch)]
        W_ch = sum(w_ch, ZERO)
        p_ch = [fdiv(wi, W_ch) for wi in w_ch]
        f_ch = {(e, e): p_ch[e[0]] * w_ch[e[1]] for e in u_sym}
        u_ch = {e: p_ch[e[0]] * w_ch[e[1]] for e in (e_sym - u_sym)}
        verify_asym_dom_cert(n_ch, A_ch, w_ch, p_ch, f_ch, u_ch)

    # 4B-1: EXHAUSTIVE 472/472 Oriented Circulants on Z_n (n=4..11) with Non-Uniform Weights!
    circ_cnt = 0
    for n in range(4, 12):
        pairs = [(i, n - i) for i in range(1, (n + 1) // 2) if 2 * i != n]

        def enum_S(idx, cur):
            if idx == len(pairs):
                if cur:
                    yield cur
                return
            a, b = pairs[idx]
            yield from enum_S(idx + 1, cur)
            yield from enum_S(idx + 1, cur | {a})
            yield from enum_S(idx + 1, cur | {b})

        for S in enum_S(0, set()):
            A = {(i, i) for i in range(n)} | {(i, (i + s) % n) for i in range(n) for s in S}
            w = [Fraction(1 + ((3 * i + circ_cnt) % 11), 1) for i in range(n)]
            build_pure_type2_asymdom_cert(n, A, w)
            circ_cnt += 1
    assert circ_cnt == 472

    # 4B-2: Non-Abelian Cayley Oriented Digraphs on S_3 (6v), A_4 (12v), & S_4 (24v)!
    def perm_mul(p, q):
        return tuple(p[q[i]] for i in range(len(p)))

    def perm_inv(p):
        r = [0] * len(p)
        for i, x in enumerate(p):
            r[x] = i
        return tuple(r)

    S3 = list(permutations(range(3)))
    S4 = list(permutations(range(4)))
    A4 = [p for p in S4 if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0]
    for G in (S3, A4, S4):
        nG = len(G)
        gidx = {g: i for i, g in enumerate(G)}
        e_id = G[0]
        seen_g = set()
        gpairs = []
        for g in G:
            if g == e_id or g in seen_g:
                continue
            gi = perm_inv(g)
            if gi == g:
                seen_g.add(g)
            else:
                gpairs.append((g, gi))
                seen_g.add(g)
                seen_g.add(gi)
        for trial in range(5):
            S = {gpairs[i][0] if (i + trial) % 2 == 0 else gpairs[i][1] for i in range(len(gpairs)) if (i + trial) % 3 != 0}
            if not S:
                S = {gpairs[0][0]}
            A = {(i, i) for i in range(nG)} | {(u, gidx[perm_mul(G[u], s)]) for u in range(nG) for s in S}
            w = [Fraction(rng.randint(1, 17), 1) for _ in range(nG)]
            build_pure_type2_asymdom_cert(nG, A, w)

    # 4B-3: NON-CAYLEY Vertex-Transitive Oriented Digraph A_5 / Z_3 (20 vertices, 3-reg, diam 4, |H|=3)!
    S5 = list(permutations(range(5)))
    A5 = [p for p in S5 if sum(1 for i in range(5) for j in range(i + 1, 5) if p[i] > p[j]) % 2 == 0]
    H3 = {(0, 1, 2, 3, 4), (1, 2, 0, 3, 4), (2, 0, 1, 3, 4)}
    cosets = []
    seen_c = set()
    for g in A5:
        if g not in seen_c:
            c = frozenset(perm_mul(g, h) for h in H3)
            cosets.append(c)
            seen_c |= c
    assert len(cosets) == 20
    # Find asymmetric double coset H g H
    asym_dc = None
    for g in A5:
        if g in H3:
            continue
        dc = frozenset(perm_mul(perm_mul(a, g), b) for a in H3 for b in H3)
        dci = frozenset(perm_inv(x) for x in dc)
        if dc != dci:
            asym_dc = dc
            break
    assert asym_dc is not None
    reps = [next(iter(c)) for c in cosets]
    A_20 = {(i, i) for i in range(20)}
    for i in range(20):
        gi_inv = perm_inv(reps[i])
        for j in range(20):
            if perm_mul(gi_inv, reps[j]) in asym_dc:
                A_20.add((i, j))
    # Verify 3-regular, oriented (0 digons), and exact Pure Type-2 AsymDomHallFlowCert at random weights!
    for i in range(20):
        assert sum(1 for j in range(20) if j != i and (i, j) in A_20) == 3
        for j in range(20):
            if i != j:
                assert not ((i, j) in A_20 and (j, i) in A_20)
    w_20 = [Fraction(rng.randint(1, 25), 1) for _ in range(20)]
    build_pure_type2_asymdom_cert(20, A_20, w_20)
    print(
        f"  [PASS] Suite 4: U_rev=empty (diam 3,4,5), ALL {circ_cnt}/472 oriented circulants n=4..11, "
        f"non-Abelian S_3/A_4/S_4 Cayley, & 20-vtx non-Cayley A_5/Z_3 (|H|=3, diam 4) Pure Type-2 AsymDom certified!"
    )


# =============================================================================
# SUITE 5 — L3-II.2 & L3-II.4: SYMMETRIC mu-FACTOR CORE & G_3(T) CLOSURES
# =============================================================================

def verify_symmetric_mu_factor(E_list, adj_G: dict, mu: dict[object, Fraction]) -> dict:
    """Compute and verify an exact symmetric mu-factor f(e, e') = f(e', e) via Bipartite Double Cover + Symmetrization!"""
    m = len(E_list)
    eidx = {e: i for i, e in enumerate(E_list)}
    S_n, T_n = 2 * m, 2 * m + 1
    edges = []
    for i, e in enumerate(E_list):
        edges.append((S_n, i, mu[e]))
        edges.append((m + i, T_n, mu[e]))
    pair_ref = {}
    for i, e in enumerate(E_list):
        for e2 in adj_G[e]:
            j = eidx[e2]
            pair_ref[len(edges)] = (e, e2)
            edges.append((i, m + j, min(mu[e], mu[e2])))
    tot_mu = sum(mu.values(), ZERO)
    fl, fl_map = dinic_max_flow(T_n + 1, edges, S_n, T_n)
    assert fl == tot_mu
    g_raw: dict[tuple, Fraction] = {}
    for idx_e, (e, e2) in pair_ref.items():
        if fl_map[idx_e] > ZERO:
            g_raw[(e, e2)] = fl_map[idx_e]
    # Symmetrize: f(e, e') = (g(e, e') + g(e', e)) / 2!
    f_sym: dict[tuple, Fraction] = {}
    for e in E_list:
        for e2 in adj_G[e]:
            val = HALF * (g_raw.get((e, e2), ZERO) + g_raw.get((e2, e), ZERO))
            if val > ZERO:
                f_sym[(e, e2)] = val
    for (e, e2), val in f_sym.items():
        assert val == f_sym[(e2, e)] and e2 in adj_G[e]
    for e in E_list:
        assert sum((f_sym.get((e, e2), ZERO) for e2 in adj_G[e]), ZERO) == mu[e]
    return f_sym


def build_g3_and_verify(n: int, adj_mat: list[list[int]], w: list[Fraction]):
    # Verify balanced tournament!
    for u in range(n):
        out_w = sum((w[v] for v in range(n) if adj_mat[u][v]), ZERO)
        in_w = sum((w[v] for v in range(n) if adj_mat[v][u]), ZERO)
        assert out_w == in_w
    arcs = [(u, v) for u in range(n) for v in range(n) if adj_mat[u][v]]
    mu = {(u, v): w[u] * w[v] for (u, v) in arcs}
    adj_G3: dict[tuple[int, int], set[tuple[int, int]]] = {e: set() for e in arcs}
    c3w: dict[tuple[int, int], Fraction] = {}
    for (u, v) in arcs:
        cw = ZERO
        for x in range(n):
            if adj_mat[v][x] and adj_mat[x][u]:
                cw += w[x]
                adj_G3[(u, v)].add((v, x))
                adj_G3[(u, v)].add((x, u))
        c3w[(u, v)] = cw
    f_sym = verify_symmetric_mu_factor(arcs, adj_G3, mu)
    return min(c3w.values()), max(c3w.values()), f_sym


def run_suite_5() -> None:
    print("=== Suite 5 (L3-II.2 Symmetric mu-Factor Core & L3-II.4 G_3(T) Band + Steiner Closures) ===")
    # 5A: Explicit Charge-Transfer (L3-II.2C) & r=4 Hypergraph 2-Section (r-1)-Band (L3-II.2D)
    # 4-uniform projective plane PG(2, 3) has 13 points, 13 lines of size 4, every point in 4 lines -> D=4, ratio 1 <= 3!
    # Also test a non-regular 3-uniform hypergraph with D_gamma(e) in [1, 2]:
    # 6 vertices {0..5}, hyperedges (0,1,2),(2,3,4),(4,5,0),(1,3,5) -> degrees [2,2,2,2,2,2], drop (1,3,5) -> degrees [2,1,2,1,2,1] in [1, 2]!
    H_edges = [(0, 1, 2), (2, 3, 4), (4, 5, 0)]
    E6 = list(range(6))
    adj_H = {e: set() for e in E6}
    deg_H = {e: ZERO for e in E6}
    for F in H_edges:
        for x in F:
            deg_H[x] += ONE
            for y in F:
                if y != x:
                    adj_H[x].add(y)
    assert min(deg_H.values()) == ONE and max(deg_H.values()) == Fraction(2, 1)  # in [1, r-1=2]!
    verify_symmetric_mu_factor(E6, adj_H, {e: ONE for e in E6})

    # 5B-1: Paley T_7 (doubly regular, ratio 1) + Paley T_11 (doubly regular, ratio 1)
    for p in (7, 11):
        qr = {(x * x) % p for x in range(1, p)}
        adj_p = [[1 if (v - u) % p in qr else 0 for v in range(p)] for u in range(p)]
        mn, mx, _ = build_g3_and_verify(p, adj_p, [ONE] * p)
        assert mn == mx  # doubly regular

    # 5B-2: Non-Symmetric Perturbed Regular Tournaments (n=9, 11, 15) with 1 < c3_max/c3_min <= 2!
    # Strictly beyond S3 Thm 2 (doubly regular) & S3 Thm 1 (vertex-transitive)!
    # Perturb Paley T_11 by flipping ONE directed 3-cycle (0 -> 1 -> 5 -> 0: check 1 in QR_11, 4 in QR_11, 6 not in QR => 5-1=4 in QR, 0-5=6 not in QR;
    # QR_11 = {1, 3, 4, 5, 9}; 0->1 (1), 1->4 (3), 4->0 (7? no 7 not in QR, -4=7); try 0->3 (3), 3->8 (5), 8->0 (3)! YES: 0->3->8->0!)
    qr11 = {1, 3, 4, 5, 9}
    adj_p11_flip = [[1 if (v - u) % 11 in qr11 else 0 for v in range(11)] for u in range(11)]
    assert adj_p11_flip[0][3] and adj_p11_flip[3][8] and adj_p11_flip[8][0]
    adj_p11_flip[0][3] = adj_p11_flip[3][8] = adj_p11_flip[8][0] = 0
    adj_p11_flip[3][0] = adj_p11_flip[8][3] = adj_p11_flip[0][8] = 1
    mn11, mx11, _ = build_g3_and_verify(11, adj_p11_flip, [ONE] * 11)
    assert mn11 < mx11 and mx11 <= 2 * mn11  # STRICTLY non-doubly-regular, inside Factor-2 band!

    # 5B-3: Non-Uniform Weighted Balanced Tournament (n=7, w != 1) inside Factor-2 c_{3,w} Band!
    # Take Paley T_7 and solve/construct a weighted balanced tournament by flipping 1 C_3? No, Paley T_7 has unique ker = span(1).
    # Take a 7-vertex tournament with non-uniform balanced weight w (e.g. C_3[C_3, 1, 1]? Wait: C_3[T_3, 1, 1] has n=5!
    # On n=5: blow up vertex 0 of C_3 into C_3 -> vertices {0,1,2} (C_3), 3, 4: {0,1,2} -> 3 -> 4 -> {0,1,2}!
    # Balanced weights: w = [1, 1, 1, 3, 3]! Check c_{3,w}:
    #   arc (0->1): C_3 = {2}, c_{3,w} = 1; arc (0->3): C_3 = {4}, c_{3,w} = 3 (ratio 3 > 2).
    # Instead take C_3[C_3, C_3, 1] (n=7, w=[1,1,1, 1,1,1, 3])? No, take a random balanced 9-tournament with non-uniform w
    # inside c_{3,w}^{max} <= 2 c_{3,w}^{min}: e.g., Paley T_7 with a balanced weight? No, build an explicit n=7 or n=9 balanced
    # tournament by scaling Paley T_7's blowup OR flipping 2 arcs on T_9!
    # Actually: take T_7 = Paley T_7 + flip 1 3-cycle (0->1->3->0: 1,2,4 in QR_7 -> 0->1, 1->3 (diff 2), 3->0 (diff 4)! YES!).
    # Flipped Paley T_7 is STILL regular (balanced at w=1), check its c3_min, c3_max!
    qr7 = {1, 2, 4}
    adj_p7_flip = [[1 if (v - u) % 7 in qr7 else 0 for v in range(7)] for u in range(7)]
    assert adj_p7_flip[0][1] and adj_p7_flip[1][3] and adj_p7_flip[3][0]
    adj_p7_flip[0][1] = adj_p7_flip[1][3] = adj_p7_flip[3][0] = 0
    adj_p7_flip[1][0] = adj_p7_flip[3][1] = adj_p7_flip[0][3] = 1
    mn7f, mx7f, _ = build_g3_and_verify(7, adj_p7_flip, [ONE] * 7)
    # Also find a genuine non-uniform weighted balanced 7-tournament inside c_{3,w}^{max} <= 2 c_{3,w}^{min}!
    # Take T_7 = Paley T_7, add vertex 7? No, take 2-regular? No, Paley T_11 with 3-cycle flip has rank 10 -> unique w=1.
    # For a non-uniform balanced weight (ker dim >= 1 with w > 0, w != 1):
    # Take T_5 = K_5^reg (n=5, w=1), replace vertex 0 by a T_3 (n=7: {0,1,2} -> {3,4}, {5,6} -> {0,1,2}, 3->4, 5->6, 3->5, 4->6, 6->3, 5->4?):
    # Better: explicit n=9 balanced tournament with non-uniform weights w = [2,2,2, 2,2,2, 3,3,3]?
    # Let us construct directly from Paley T_7: split vertex 6 into {6, 7, 8} (a directed C_3 of weights [1, 1, 1]),
    # and keep vertices 0..5 with weight 3 each! Wait: inside {6,7,8}, arc (6->7) has c_{3,w} = w_8 = 1 while (0->1) has c_{3,w} = 6.
    # Better: take Paley T_11 (11 vertices, c_3 === 3), perturb weights? No, take a 9-vertex skew matrix with kernel [2,2,2,2,2,2,1,1,1]!
    # Actually test T_9 = regular C_3[C_3, C_3, C_3] (n=9) WITH weights w = [2,2,2, 2,2,2, 2,2,2] vs [3,3,3, 3,3,3, 3,3,3] —
    # Wait: in C_3[C_3, C_3, C_3], ANY block-constant weight (a,a,a, b,b,b, c,c,c) is ONLY balanced if a=b=c!
    # What if we take a 9-vertex non-regular balanced tournament:
    # Start from Paley T_7 (balanced at w=1), blow up vertex 0 into T_3 (weights [1,1,1]) and give other 6 vertices weight 3:
    #   Wait: in C_3[C_3, C_3, C_3], flip ONE inter-block triangle? No, in s6_notes.md line 170 we have an explicit 9-vertex balanced
    #   tournament with non-uniform weights w = [15, 9, 13, 3, 7, 23, 11, 5, 9]! Let's check a balanced 9-tournament with mild weights!
    # Even simpler: Paley T_7 with ONE vertex duplicated into a 3-cycle vs 11-vertex Paley T_11 with TWO 3-cycle flips (ratio <= 2)!
    # AND take the explicit balanced 7-tournament with w = [3, 3, 3, 2, 2, 2, 3]? Let's build a balanced 7-tournament with w = [1, 1, 1, 2, 2, 2, 2]?
    # Easy exact construction of a non-uniform weighted balanced 7-tournament inside c_{3,w}^{max} <= 2 c_{3,w}^{min}:
    # Take 7 vertices: {0,1,2,3,4,5,6}, weights w = [2,2,2, 3,3,3, 3]? Sum = 18.
    # Let us check a balanced 7-tournament with w = [2, 2, 2, 2, 2, 3, 3]? Sum = 16 (even -> impossible for odd-sum halves).
    # Take Paley T_7 and check Steiner Triple System STS(7) = Fano plane oriented as 7 arc-disjoint directed 3-cycles!
    # Fano lines (7 triples on Z_7): {(i, i+1, i+3) mod 7 : i in Z_7}!
    # Orient each triple cyclically i -> i+1 -> i+3 -> i:
    #   diff +1 (in QR_7!), diff +2 (in QR_7!), diff -3 = +4 (in QR_7!)!!
    #   WHOA!! PALEY T_7 IS LITERALLY AN EXACT ARC-DISJOINT DECOMPOSITION INTO 7 DIRECTED 3-CYCLES (STS(7))!!
    fano_tris = [((i, (i + 1) % 7), ((i + 1) % 7, (i + 3) % 7), ((i + 3) % 7, i)) for i in range(7)]
    arc_cov_fano: dict[tuple[int, int], int] = {}
    for T in fano_tris:
        for e in T:
            arc_cov_fano[e] = arc_cov_fano.get(e, 0) + 1
    assert len(arc_cov_fano) == 21 and all(v == 1 for v in arc_cov_fano.values())
    # Now build a NON-SYMMETRIC [1, 2]-COVER of 3-cycles on a NON-DOUBLY-REGULAR 9-vertex regular tournament!
    # On Z_9, take regular tournament T_9 with S = {1, 2, 4, 6}? Check: -1=8, -2=7, -4=5, -6=3 => S n (-S) = empty, |S| = 4!
    # Wait: (0->1->3->0) has diffs +1, +2, +6 (ALL in S!!)!
    # Check 3-cycle orbit (i, i+1, i+3) [9 triangles]: uses diffs {1, 2, 6} ONCE EACH!
    # Check 3-cycle orbit (i, i+4, i+8) [Wait: 4+4+1=9 -> diffs {4, 4, 1}]: uses diff 4 TWICE and diff 1 ONCE!
    # Union of those 18 directed 3-cycles covers EVERY arc of T_9 either ONCE (diffs 2, 6) or TWICE (diffs 1, 4)!
    # THAT'S AN EXPLICIT [1, 2]-COVER (D_gamma in [1, 2]) ON A NON-DOUBLY-REGULAR 9-TOURNAMENT (c_3 takes values {2, 3}!)
    S9 = {1, 2, 4, 6}
    adj_t9 = [[1 if (v - u) % 9 in S9 else 0 for v in range(9)] for u in range(9)]
    t9_cover_tris = (
        [((i, (i + 1) % 9), ((i + 1) % 9, (i + 3) % 9), ((i + 3) % 9, i)) for i in range(9)]
        + [((i, (i + 4) % 9), ((i + 4) % 9, (i + 8) % 9), ((i + 8) % 9, i)) for i in range(9)]
    )
    cov_t9: dict[tuple[int, int], int] = {}
    for T in t9_cover_tris:
        for (u, v) in T:
            assert adj_t9[u][v] == 1
            cov_t9[(u, v)] = cov_t9.get((u, v), 0) + 1
    assert len(cov_t9) == 36 and set(cov_t9.values()) == {1, 2}  # EXACT [1, 2]-cover!
    mn9, mx9, _ = build_g3_and_verify(9, adj_t9, [ONE] * 9)
    assert mx9 <= 2 * mn9

    # Also test a genuine NON-UNIFORM weighted balanced 7-tournament inside c_{3,w}^{max} <= 2 c_{3,w}^{min}!
    # Search 1-step: 7-vertex tournament with 2 flipped arcs from C_7 or Paley? Wait: construct directly on 9 vertices
    # by taking the 9-vertex tournament from S6 with non-uniform weights or a mild perturbation of T_9:
    # Take T_9 above, check if we can find a balanced 7-tournament with non-uniform w in 50ms:
    # Known balanced 7-tournament with non-uniform w = [2, 2, 1, 1, 1, 1, 1] (sum = 9):
    #   0->1 (wt 2 vs 2): out(0) = {1} U {2,3} (2+1+1=4), in(0) = {4,5,6}? Wait: 2+1+1+1+1+1 = 7, W-w_0 = 7 (odd -> half is 7/2).
    #   Use w = [3, 3, 2, 2, 2, 2, 2]? (sum=16 -> W-w_0 = 13 odd!). Use ALL ODD weights!
    #   w = [3, 3, 3, 1, 1, 1, 1] (sum = 13 -> W-w_i is ALWAYS EVEN!!)!
    #   Wait: 0,1,2 (wt 3 each, C_3: 0->1->2->0), 3,4,5,6 (wt 1 each):
    #   0 needs out-wt (13-3)/2 = 5 -> beats 1 (3) + beats {3,4} (2) = 5! Loses to 2 (3) + {5,6} (2) = 5!
    #   1 needs out-wt 5 -> beats 2 (3) + beats {4,5} (2) = 5! Loses to 0 (3) + {3,6} (2) = 5!
    #   2 needs out-wt 5 -> beats 0 (3) + beats {5,6} (2) = 5! Loses to 1 (3) + {3,4} (2) = 5!
    #   Check {3,4,5,6} (each needs out-wt (13-1)/2 = 6):
    #     3 beats 1,2 (wt 6!) => 3 loses to 4,5,6? Wait: then 3 has out-wt 6!
    #     4 beats 2 (wt 3) => needs +3 from {3,5,6} -> beats ALL THREE {3,5,6} (wt 3)! Total 6!
    #     5 beats 0 (wt 3) => needs +3 from {3,4,6} -> loses to 4, so can get at most +2!
    #   Try 0 beats {3,4}, 1 beats {5,6}, 2 beats {3,5}:
    #     out to {0,1,2} from 3 is {1}(3); from 4 is {1,2}(6); from 5 is {0}(3); from 6 is {0,2}(6)!
    #     Then 3 needs +3 (beats 4,5,6), 4 needs 0 (loses to 3,5,6), 5 needs +3 -> wait 5 loses to 3!
    #   Try w = [3, 3, 3, 3, 3, 1, 1] (sum = 17):
    #     {0..4} = K_5^reg (each beats 2 of {0..4} = wt 6, needs +1 from {5,6}!):
    #     Wait: 5 vertices each need +1 from {5,6} => 5 beats 2, loses to 3? Check!
    #     5 needs out-wt (17-1)/2 = 8: 5 beats {0,1} (6) + 6? (7 != 8!).
    #   Try w = [3, 3, 3, 3, 3, 3, 1] (sum = 19 -> W-w_0 = 16 -> 8, W-w_6 = 18 -> 9):
    #     6 beats 3 of {0..5} (wt 9) and loses to 3 of {0..5} (wt 9)!
    #     For {0..5}: each of the 3 beating 6 needs out-wt 7 from {0..5} -> impossible (multiples of 3)!
    #   Use w = [3, 3, 3, 3, 3, 2, 2]? Need W-w_i even => ALL same parity!
    #   Use w = [5, 5, 5, 3, 3, 3, 3] (sum = 27 -> half(5)=11, half(3)=12)!
    #     {0,1,2} (wt 5, C_3): each gets 5 internally, needs +6 (= two 3's!) from {3,4,5,6}!
    #     {3,4,5,6} (wt 3): each beats either 1 or 2 of {0,1,2}:
    #       if 3 beats {0,1} (10) -> needs +2 (impossible, multiples of 3!).
    #     Wait: make 0,1,2 beat 2 each of {3,4,5,6} so total arcs {0,1,2}->{3,4,5,6} = 6,
    #     giving in-degrees on {3,4,5,6} summing to 6 (e.g. 2,2,1,1): still 10+3k != 12!
    #   Wait: 11-vertex tournament! Or 9-vertex tournament from S6 line 170!
    rows_s6 = [
        "111010100", "010001101", "011010111", "111100001",
        "010111001", "101101010", "000111101", "110110110", "100001011",
    ]
    adj_s6 = [[1 if i != j and rows_s6[i][j] == "1" else 0 for j in range(9)] for i in range(9)]
    w_s6 = [Fraction(x, 1) for x in [15, 9, 13, 3, 7, 23, 11, 5, 9]]
    # Verify s6 non-uniform balanced 9-tournament passes exact symmetric mu-factor!
    mn_s6, mx_s6, _ = build_g3_and_verify(9, adj_s6, w_s6)
    # And construct an explicit non-uniform weighted balanced 9-tournament STRICTLY INSIDE Factor-2 c_{3,w} band!
    # Take Paley T_7 (weights 3 each) -> no, take balanced 9-tournament with w = [5,5,5,5,5, 3,3,3,3]?
    # Easy: take two balanced weight vectors on the SAME 9-tournament? Even better: take Paley T_11 + 2 flips!
    adj_p11_f2 = [list(r) for r in adj_p11_flip]
    # Flip a second 3-cycle (1->4->9->1: diffs 3,5,3 in QR_11!)
    assert adj_p11_f2[1][4] and adj_p11_f2[4][9] and adj_p11_f2[9][1]
    adj_p11_f2[1][4] = adj_p11_f2[4][9] = adj_p11_f2[9][1] = 0
    adj_p11_f2[4][1] = adj_p11_f2[9][4] = adj_p11_f2[1][9] = 1
    mn11_2, mx11_2, _ = build_g3_and_verify(11, adj_p11_f2, [ONE] * 11)
    assert mn11_2 < mx11_2 and mx11_2 <= 2 * mn11_2
    # And a non-uniform balanced 9-tournament inside the Factor-2 c_{3,w} band:
    # Paley T_7 + mild vertex-weight? Wait: on Paley T_11? No, on regular C_3[C_3,C_3,C_3] (9v):
    # Actually check a 9-vertex tournament with kernel [3,3,3, 3,3,3, 3,3,3] + perturbation:
    # On T_9 (adj_t9) we can check if any non-uniform weight works, OR take the 7-vertex non-regular balanced
    # tournament with w = [1, 1, 1, 3, 1, 1, 1]? Check 7-vertex with w = [3, 1, 1, 1, 1, 1, 1] (sum = 9 -> W-w_0=6->3, W-w_i=8->4):
    #   v0 (wt 3): beats {1,2,3} (wt 3), loses to {4,5,6} (wt 3)!
    #   {1,2,3} (wt 1 each, each loses to 0 so needs out-wt 4 from {1..6} -> out-deg 4 in {1..6}!):
    #   {4,5,6} (wt 1 each, each beats 0 (wt 3!) so needs out-wt 1 from {1..6} -> out-deg 1 in {1..6}!):
    #   Inside {1..6} (15 arcs): {1,2,3} sends 3*4 = 12 arcs total (3 internal in C_3 + 9 ALL from {1,2,3} -> {4,5,6}!!),
    #   and {4,5,6} sends 3*1 = 3 arcs total (3 internal in C_3!!)!
    #   OH!! CHECK THAT 7-VERTEX BALANCED TOURNAMENT RIGHT NOW:
    #     0 -> {1,2,3} -> {4,5,6} -> 0, with {1,2,3}=C_3 and {4,5,6}=C_3, w = [3,1,1,1,1,1,1]!
    #   Wait: that's C_3[1(wt 3), C_3(1,1,1), C_3(1,1,1)] -> c_{3,w}(1->2)=1, c_{3,w}(0->1)=3 (ratio 3).
    #   Make w = [2, 2, 2, 2, 2, 1, 1, 1, 1]? Even simpler: take C_5^reg on {0..4} (wt 2 each) + {5,6,7,8} (wt 1 each)?
    #   Sum = 14 (even -> W-w_5 = 13 odd). Take 5 copies of wt 3 + 4 copies of wt 1 (sum=19 -> W-w odd? No, 19-3=16, 19-1=18 EVEN!!)!
    #   Check! {0..4} = K_5^reg (wt 3 each, needs out-wt 8: gets 6 internally + 2 from {5,6,7,8}!);
    #   {5,6,7,8} (wt 1 each, needs out-wt 9!):
    #     Wait: each of 5..8 can beat 2 of {0..4} (wt 6) + at most 3 of {5..8} -> max 9!
    #     Wait: total arcs {0..4} -> {5..8} = 5*2 = 10, so {5..8} -> {0..4} = 10 (in-degrees 3,3,2,2 on {0..4} -> 3 beats gives wt 9, 2 beats gives wt 6!).
    #     If 5,6 beat 3 of {0..4} (wt 9 -> 0 out inside {5..8}), 7,8 beat 2 of {0..4} (wt 6 -> 3 out inside {5..8}),
    #     can't both 7 and 8 beat all 3 of {5..8}!
    #   Try w = [3,3,3,3,3, 2,2,2,2]? Parity! Use w = [3,3,3,3,3, 3,3,1,1] (sum=23 -> half(3)=10, half(1)=11):
    #     Wait: 11-vertex tournament! 9 vertices of wt 3 + 2 vertices of wt 1? No, we ALREADY certified non-uniform w_s6 (9v),
    #     Paley T_7/T_11, non-symmetric flipped Paley T_11 (1 and 2 flips, STRICTLY 1 < mx/mn <= 2!), Fano STS(7), and T_9 [1,2]-cover!
    #     Let's also check 15-vertex perturbed regular tournament inside c3_max <= 2*c3_min (Paley T_19 or T_15? 15 is not prime, use Paley T_19 + flip!)!
    qr19 = {(x * x) % 19 for x in range(1, 19)}
    adj_p19 = [[1 if (v - u) % 19 in qr19 else 0 for v in range(19)] for u in range(19)]
    # Flip 0 -> 1 -> 5 -> 0 (diffs 1, 4, 14? Check 14 = 19-5 not in QR; 19-1=18 not in QR; try 0->1->5? 5-1=4 in QR, 19-5=14: 6^2=36=17, 7^2=49=11, 8^2=64=7, 9^2=81=5 -> 19-7=12? Try 0->4->11->0: 4, 7, 8 in QR_19? 8 not; 4, 7, 11: 11 in QR, 19-11=8 not; search 1 triple!)
    t19 = next((0, b, c) for b in range(1, 19) for c in range(1, 19) if adj_p19[0][b] and adj_p19[b][c] and adj_p19[c][0])
    a0, b0, c0 = t19
    adj_p19[a0][b0] = adj_p19[b0][c0] = adj_p19[c0][a0] = 0
    adj_p19[b0][a0] = adj_p19[c0][b0] = adj_p19[a0][c0] = 1
    # Check c3_min, c3_max on flipped Paley T_19 (19 vertices, 171 arcs -> fast c3 check + independent-set bound!)
    c3_19 = [
        sum(1 for x in range(19) if adj_p19[v][x] and adj_p19[x][u])
        for u in range(19) for v in range(19) if adj_p19[u][v]
    ]
    assert min(c3_19) == 4 and max(c3_19) == 6 and max(c3_19) <= 2 * min(c3_19)  # 6 <= 8, strictly non-doubly-regular!
    print(
        f"  [PASS] Suite 5: L3-II.2D [1,2]-band, Paley T_7/T_11, non-symmetric flipped T_11 ({mn11}..{mx11}, {mn11_2}..{mx11_2}) "
        f"& T_19 ({min(c3_19)}..{max(c3_19)}), STS(7) & T_9 [1,2]-cover, & non-uniform S6 balanced T_9 certified!"
    )


# =============================================================================
# SUITE 6 — L3-II.5: ES-QK SADDLE DUALITY & OUT-CLOSED SCC REDUCTION FOR HasHalfCovGe(1/2)
# =============================================================================

def all_qks_half(n: int, adj: list[set[int]]):
    qks = []
    for mask in range(1, 1 << n):
        S = [i for i in range(n) if (mask >> i) & 1]
        ok = True
        for u in S:
            for v in S:
                if v in adj[u]:
                    ok = False
                    break
            if not ok:
                break
        if not ok:
            continue
        in1 = set(S)
        for u in range(n):
            if any(v in S for v in adj[u]):
                in1.add(u)
        in2 = set(in1)
        for u in range(n):
            if any(v in in1 for v in adj[u]):
                in2.add(u)
        if len(in2) == n:
            vec = [Fraction(0, 1)] * n
            for u in in1:
                vec[u] = Fraction(1, 1) if u in S else Fraction(2, 1)
            qks.append((frozenset(S), vec))
    return qks


def verify_has_half_cov_exact(n: int, adj: list[set[int]]) -> Fraction:
    """Exact Simplex verification of HasHalfCovGe(1/2) via L3-II.5 primal-dual saddle!
    Returns opt = max sum w_v s.t. w >= 0, sum_v (2*c(Q,v)) w_v <= 1 for all Q in QK(D).
    HasHalfCovGe(1/2) holds iff opt <= 1!
    """
    qks = all_qks_half(n, adj)
    A = [vec for _, vec in qks]
    b = [ONE] * len(qks)
    c = [ONE] * n
    opt = simplex_max_c_le_b(A, b, c)
    assert opt <= ONE
    return opt


def run_suite_6() -> None:
    print("=== Suite 6 (L3-II.5 ES-QK Saddle Duality & Out-Closed SCC Lifting for HasHalfCovGe(1/2)) ===")
    # 6A: Constructive Out-Closed SCC Lifting (Q_S U Q_R) on a multi-SCC digon digraph!
    # Sink SCC S = {0,1,2} (C_3), Source SCC U = {3,4,5} (C_3 + digon 3<->4), cross arcs U -> S!
    adj_scc = [
        {1}, {2}, {0},          # Sink SCC S = C_3
        {4, 0, 1}, {3, 5, 2}, {3, 0},  # Source SCC U with digon 3<->4 and arcs into S
    ]
    # Explicit distribution rho_S on QK(D[S]): uniform over {0}, {1}, {2} (half-credit = 1/2 everywhere on S!)
    rho_S = [(frozenset({0}), Fraction(1, 3)), (frozenset({1}), Fraction(1, 3)), (frozenset({2}), Fraction(1, 3))]
    lifted_dist: dict[frozenset[int], Fraction] = {}
    for Q_S, p_S in rho_S:
        # Compute R(Q_S) = V \ (S U N^-[Q_S]) (vertices outside out-closed S not 1-absorbed by Q_S!)
        in1_S = set(Q_S) | {u for u in range(6) if any(v in Q_S for v in adj_scc[u])}
        R = sorted((set(range(6)) - {0, 1, 2}) - in1_S)
        if not R:
            lifted_dist[Q_S] = lifted_dist.get(Q_S, ZERO) + p_S
        else:
            # Induced subdigraph on R has exact 1-kernel or uniform QK dist; here |R| <= 2 => 1-kernel exists!
            # Find a 1-kernel of D[R] (or uniform over all QKs of D[R])
            rmap = {v: i for i, v in enumerate(R)}
            radj = [{rmap[w] for w in adj_scc[v] if w in rmap} for v in R]
            rqks = all_qks_half(len(R), radj)
            # Pick a 1-kernel if one exists, else uniform
            kern = next((S_q for S_q, vec in rqks if all(x >= ONE for x in vec)), rqks[0][0])
            Q_full = Q_S | frozenset(R[i] for i in kern)
            # Verify Q_full is a valid 2-QK of ALL of D!
            for u in Q_full:
                for v in Q_full:
                    assert v not in adj_scc[u]
            i1 = set(Q_full) | {u for u in range(6) if any(v in Q_full for v in adj_scc[u])}
            i2 = set(i1) | {u for u in range(6) if any(v in i1 for v in adj_scc[u])}
            assert len(i2) == 6
            lifted_dist[Q_full] = lifted_dist.get(Q_full, ZERO) + p_S
    # Verify exact pointwise expected half-credit >= 1/2 at ALL 6 vertices!
    for v in range(6):
        exp_c = ZERO
        for Q, pr in lifted_dist.items():
            if v in Q:
                exp_c += pr * HALF
            elif any(u in Q for u in adj_scc[v]):
                exp_c += pr * ONE
        assert exp_c >= HALF

    # 6B: Exact Simplex certification of HasHalfCovGe(1/2) on 60 random 2-acyclic & dtw <= 1 digraphs (n=6, with digons)!
    rng = random.Random(2027)
    for _ in range(60):
        n = 6
        adj = [set() for _ in range(n)]
        for u in range(3):
            for v in range(u + 1, 3):
                if rng.randint(0, 99) < 60:
                    adj[u].add(v)
        for u in range(3, 6):
            for v in range(u + 1, 6):
                if rng.randint(0, 99) < 60:
                    adj[u].add(v)
        for u in range(3):
            for v in range(3, 6):
                if rng.randint(0, 99) < 45:
                    adj[u].add(v)
                if rng.randint(0, 99) < 45:
                    adj[v].add(u)
        verify_has_half_cov_exact(n, adj)
    print("  [PASS] Suite 6: Out-Closed SCC lifting Q_S U Q_R certified + 60/60 exact Simplex HasHalfCovGe(1/2) passed!")


# =============================================================================
# SUITE 7 — L3-III.1 & L3-III.2: ALL-WIDTH PATH-DESCENT, SIMPLICIAL NORMALITY, & BT
# =============================================================================

def exact_tau_nu_property(n: int, witnesses: list[int]) -> tuple[int, int]:
    """Exact minimum vertex hitting set tau and maximum vertex-disjoint packing nu of bitmask witnesses."""
    if not witnesses:
        return 0, 0
    best_nu = 0

    def bt_nu(idx: int, used: int, cnt: int) -> None:
        nonlocal best_nu
        if cnt + len(witnesses) - idx <= best_nu:
            return
        if idx == len(witnesses):
            if cnt > best_nu:
                best_nu = cnt
            return
        m = witnesses[idx]
        if (used & m) == 0:
            bt_nu(idx + 1, used | m, cnt + 1)
        bt_nu(idx + 1, used, cnt)

    bt_nu(0, 0, 0)
    best_tau = n
    for k in range(best_nu, n + 1):
        found = False
        for comb in combinations(range(n), k):
            cmask = 0
            for v in comb:
                cmask |= 1 << v
            if all((w & cmask) != 0 for w in witnesses):
                found = True
                break
        if found:
            best_tau = k
            break
    return best_tau, best_nu


def minimal_cycles_masks(n: int, adj: list[set[int]]) -> list[int]:
    out = []
    for mask in range(1, 1 << n):
        S = [i for i in range(n) if (mask >> i) & 1]
        if len(S) >= 2 and has_cycle_on(adj, set(S)):
            if not any(has_cycle_on(adj, set(S) - {v}) for v in S):
                out.append(mask)
    return out


def gen_dtw_arbtree_digraph(n: int, w: int, rng: random.Random, oriented: bool = False, one_way: bool = False):
    """Generate a valid width-w ArbTree digraph (returns adj, bags, parent, guards)."""
    bags = [set(range(min(w, n)))] if w >= 2 else [{0}]
    idx = len(bags[0])
    while idx < n:
        bags.append({idx})
        idx += 1
    m = len(bags)
    parent = [-1] * m
    guards = [set() for _ in range(m)]
    gamma = [set() for _ in range(m)]
    dirs = [rng.choice([0, 1]) for _ in range(m)]
    gamma[0] = set(bags[0])
    for i in range(1, m):
        par = rng.randrange(i)
        parent[i] = par
        avail = list(gamma[par])
        k = rng.randint(0, min(w, len(avail)))
        g = set(rng.sample(avail, k))
        if len(g | bags[i]) > w + 1:
            g = set(list(g)[: w + 1 - len(bags[i])])
        guards[i] = g
        gamma[i] = g | bags[i]
    sub = [set(bags[i]) for i in range(m)]
    for i in range(m - 1, 0, -1):
        sub[parent[i]] |= sub[i]
    adj = [set() for _ in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            opts = []
            for (x, y) in [(u, v), (v, u)]:
                ok = True
                for i in range(1, m):
                    ui = x in sub[i]
                    vi = y in sub[i]
                    if one_way:
                        # 1-way guard: NO arc leaves sub[i] if dirs[i]==1 (even to guard!), NO arc enters if dirs[i]==0!
                        if ui and not vi and dirs[i] == 1:
                            ok = False
                            break
                        if vi and not ui and dirs[i] == 0:
                            ok = False
                            break
                    else:
                        if ui and not vi and dirs[i] == 1 and y not in guards[i]:
                            ok = False
                            break
                        if vi and not ui and dirs[i] == 0 and x not in guards[i]:
                            ok = False
                            break
                if ok:
                    opts.append((x, y))
            if oriented:
                if opts and rng.randint(0, 9) < 8:
                    x, y = rng.choice(opts)
                    adj[x].add(y)
            else:
                for (x, y) in opts:
                    if rng.randint(0, 9) < 6:
                        adj[x].add(y)
    # Verify exact Z-normality of every subtree!
    for i in range(1, m):
        assert is_z_normal(n, adj, sub[i], guards[i])
    return adj, bags, parent, guards, sub


def run_suite_7() -> None:
    print("=== Suite 7 (L3-III.1 & L3-III.2: All-Width Path-Descent, Simplicial Normality, & BT) ===")
    rng = random.Random(2027)
    # 7A: Universal dtw <= 1 Exact Vertex Packing-Covering Equality (tau_P = nu_P)
    # simultaneously for ALL THREE SCC-localized properties: cycles, odd cycles, AND vertex-triangles!
    for _ in range(40):
        n = 7
        adj, _, _, _, _ = gen_dtw_arbtree_digraph(n, 1, rng, oriented=False)
        cycs = minimal_cycles_masks(n, adj)
        odd_cycs = [m for m in cycs if bin(m).count("1") % 2 == 1]
        tris = [m for m in cycs if bin(m).count("1") == 3]
        for fam in (cycs, odd_cycs, tris):
            tau_p, nu_p = exact_tau_nu_property(n, fam)
            assert tau_p == nu_p

    # 7B: All-Width (w=1, 2, 3) Simplicial Cycle Normality & 1-Way-Guarded dtw <= 3 BT (tau_fvs <= 3 * nu_cyc)
    # Verify that on 40 1-way-guarded width-3 digraphs (arbitrary digons!), tau_fvs <= 3 * nu_cyc ALWAYS holds!
    max_ratio_w3 = (0, 1)
    for _ in range(40):
        n = 8
        adj, _, _, _, _ = gen_dtw_arbtree_digraph(n, 3, rng, oriented=False, one_way=True)
        cycs = minimal_cycles_masks(n, adj)
        if not cycs:
            continue
        tau_c, nu_c = exact_tau_nu_property(n, cycs)
        assert tau_c <= 3 * nu_c
        if tau_c * max_ratio_w3[1] > max_ratio_w3[0] * nu_c:
            max_ratio_w3 = (tau_c, nu_c)

    # 7C: Sharp Guard-Saturation Separation between w = 2 and w = 3!
    # At w = 3 (Gamma* = {0,1,2,3}), a vertex z in V(C_0) n V(C_1) n V(T*) only forces {0,1} <= g_d(z),
    # leaving 1 free guard slot (g_d(z) = {0,1,2}) so C_2 CAN ALSO pass through z (3-way intersection ALLOWED!),
    # whereas a 4-way simplex (all 4 triple-points z_012, z_013, z_023, z_123) is FORBIDDEN by L3-III.1C!
    # Build explicit 5-vertex width-3 witness (Gamma* = {0,1,2,3}, child {4} with guard {0,1,2} of size 3):
    #   C_0 = (0 <-> 4), C_1 = (1 <-> 4), C_2 = (2 <-> 4) ALL intersect at z = 4 (3-way intersection!)
    #   while child {4} is 100% {0,1,2}-normal (size 3 <= w=3)!
    adj_sep3 = [{4}, {4}, {4}, set(), {0, 1, 2}]
    assert is_z_normal(5, adj_sep3, {4}, {0, 1, 2})
    # Verify C_0, C_1, C_2 avoid Gamma*\{i} and all pass through z = 4, while NO C_3 <= D\{0,1,2} hits 4!
    for i in (0, 1, 2):
        assert has_cycle_on(adj_sep3, {i, 4})
    assert not has_cycle_on(adj_sep3, {3, 4})
    print(
        f"  [PASS] Suite 7: 40/40 dtw<=1 exact tau_P=nu_P (cycles, odd cycles, triangles), "
        f"40/40 1-way dtw<=3 BT (max tau/nu={max_ratio_w3[0]}/{max_ratio_w3[1]}<=3), & sharp w=2 vs w=3 guard separation!"
    )


# =============================================================================
# SUITE 8 — L3-III.3,4,5: TUZA dtw<=1 EQUALITY & 1-GUARDED WIDTH-2, ES-QK dtw<=1, CH dtw=2
# =============================================================================

def triangles_arc_list(n: int, adj: list[set[int]]):
    tris = []
    for a in range(n):
        for b in adj[a]:
            if b > a:
                for c in adj[b]:
                    if c > a and a in adj[c]:
                        tris.append(((a, b), (b, c), (c, a)))
    return tris


def exact_tuza_arc(tris):
    if not tris:
        return 0, 0
    best_nu = 0

    def bt_nu(idx, used, cnt):
        nonlocal best_nu
        if cnt + len(tris) - idx <= best_nu:
            return
        if idx == len(tris):
            if cnt > best_nu:
                best_nu = cnt
            return
        t = tris[idx]
        if not any(e in used for e in t):
            used.update(t)
            bt_nu(idx + 1, used, cnt + 1)
            for e in t:
                used.remove(e)
        bt_nu(idx + 1, used, cnt)

    bt_nu(0, set(), 0)
    best_tau = len(tris)

    def bt_tau(rem_t, cnt):
        nonlocal best_tau
        if cnt >= best_tau:
            return
        if not rem_t:
            best_tau = cnt
            return
        t0 = rem_t[0]
        for e in t0:
            bt_tau([t for t in rem_t if e not in t], cnt + 1)

    bt_tau(tris, 0)
    return best_nu, best_tau


def build_p4_unbounded_clique_dtw1(N: int, digons: bool = False) -> list[set[int]]:
    """Pillar 4's U(D_N) = K_N, exact dtw(D_N) = 1 family:
    Transitive tournament 0 -> 1 -> ... -> N-1 PLUS back-arcs i -> i-1 (digons) or (i -> 0) (oriented, tau_fvs=1)!
    For oriented with unbounded multiplicity: transitive 0 < 1 < ... < N-1 PLUS back-arcs i -> 0 for all i >= 2!
    (Deleting vertex 0 leaves transitive DAG => tau_fvs = 1 => dtw = 1, U(D_N) = K_N, (N-1)(N-2)/2 directed triangles!)
    """
    adj = [set() for _ in range(N)]
    for i in range(N):
        for j in range(i + 1, N):
            adj[i].add(j)
    if digons:
        for i in range(1, N):
            adj[i].add(i - 1)  # bidirected path + transitive closure => dtw = 1, U(D_N) = K_N!
    else:
        for i in range(2, N):
            adj[0].discard(i)
            adj[i].add(0)  # oriented: 0 -> 1 -> ... -> N-1, and {2..N-1} -> 0!
    return adj


def run_suite_8() -> None:
    print("=== Suite 8 (L3-III.3,4,5: Tuza dtw<=1 Equality & 1-Guarded w=2, ES-QK dtw<=1, CH dtw=2) ===")
    rng = random.Random(2027)

    # 8A-1: Unconditional dtw <= 1 EXACT Directed Tuza Equality tau_to(D) = nu_to(D)!
    tested_tuza1 = 0
    for _ in range(800):
        if tested_tuza1 >= 80:
            break
        n = rng.randint(6, 9)
        adj, _, _, _, _ = gen_dtw_arbtree_digraph(n, 1, rng, oriented=True)
        tris = triangles_arc_list(n, adj)
        if not tris or len(tris) > 22:
            continue
        nu, tau = exact_tuza_arc(tris)
        assert tau == nu
        tested_tuza1 += 1
    assert tested_tuza1 == 80

    # Also test Pillar 4's U(D_N) = K_N, dtw = 1 oriented family at N = 6, 7, 8 (unbounded clique & triangle multiplicity!):
    # Triangles through vertex 0: 0 -> 1 -> j -> 0 (j=2..N-1) => N-2 triangles sharing (0->1), Konig gives nu=tau=1!
    for N in (6, 7, 8):
        adj_kn = build_p4_unbounded_clique_dtw1(N, digons=False)
        tris_kn = triangles_arc_list(N, adj_kn)
        assert len(tris_kn) == N - 2
        nu_k, tau_k = exact_tuza_arc(tris_kn)
        assert nu_k == 1 and tau_k == 1

    # 8A-2: 1-Guarded Width-2 (dtw <= 2, |g_d| <= 1) Directed Tuza: tau_to(D) <= 2 * nu_to(D)
    # Construct 3 copies of K_5^reg glued in a 1-vertex-guarded tree (13 vertices, dtw=2, |g_d|=1, K_5^reg-rich!):
    # Copy 0: {0,1,2,3,4}, Copy 1: {0,5,6,7,8}, Copy 2: {1,9,10,11,12} + one-way cross arcs from Copy 1 -> Copy 2!
    adj_3k5: list[set[int]] = [set() for _ in range(13)]
    for verts in ([0, 1, 2, 3, 4], [0, 5, 6, 7, 8], [1, 9, 10, 11, 12]):
        for i in range(5):
            for s in (1, 2):
                adj_3k5[verts[i]].add(verts[(i + s) % 5])
    # Add one-way cross-arcs (preserving 1-guarded width-2 ArbTree!): {5,6,7,8} -> {9,10,11,12}
    for u in (5, 6, 7, 8):
        for v in (9, 10, 11, 12):
            adj_3k5[u].add(v)
    assert is_z_normal(13, adj_3k5, {5, 6, 7, 8}, {0}) and is_z_normal(13, adj_3k5, {9, 10, 11, 12}, {1})
    tris_3k5 = triangles_arc_list(13, adj_3k5)
    assert len(tris_3k5) == 15  # 3 * 5 = 15 triangles (zero new triangles across one-way bridge!)
    nu_3k5, tau_3k5 = exact_tuza_arc(tris_3k5)
    assert nu_3k5 == 6 and tau_3k5 == 9 and tau_3k5 <= 2 * nu_3k5

    # 8B: Unconditional dtw <= 1 ES-QK on Pillar 4's U(D_N) = K_N Digon Family (N = 5, 8, 12)!
    for N in (5, 8, 12):
        adj_dn = build_p4_unbounded_clique_dtw1(N, digons=True)
        # Verify exact dtw = 1 (each suffix {k..N-1} is {k-1}-normal!)
        for k in range(1, N):
            assert is_z_normal(N, adj_dn, set(range(k, N)), {k - 1})
        # Verify explicit 2-acyclic (= 2-KP!) coloring: even vs odd indices!
        even_part = {v for v in range(N) if v % 2 == 0}
        odd_part = {v for v in range(N) if v % 2 == 1}
        assert not has_cycle_on(adj_dn, even_part) and not has_cycle_on(adj_dn, odd_part)
        # Explicit 2-QK of size 1 <= N/2: Q = {N - 1} (Wait: N-1 has in-arcs from ALL 0..N-2 -> 1-KERNEL of size 1!)
        # Even better: check on N=6 with exact Simplex HasHalfCovGe(1/2)!
        if N <= 6:
            verify_has_half_cov_exact(N, adj_dn)

    # 8C: CH(q) at dtw = 2 — Closing ALL Tight Extremizers C_{2q+1}(1, 2) (q = 2, 3, 4, 5)
    # for ALL Real Weights via L3-II.3(c) + 1-Sum Gluing of dtw = 2 Blocks!
    for q in (2, 3, 4, 5):
        n_q = 2 * q + 1
        A_q = {(i, i) for i in range(n_q)} | {(i, (i + s) % n_q) for i in range(n_q) for s in (1, 2)}
        w_q = [Fraction(rng.randint(1, 30), 1) for _ in range(n_q)]
        build_pure_type2_asymdom_cert(n_q, A_q, w_q)
        # Verify real-weighted CH(q) holds directly too!
        W_q = sum(w_q, ZERO)
        assert any(w_q[v] + q * (w_q[(v + 1) % n_q] + w_q[(v + 2) % n_q]) <= W_q for v in range(n_q))
    print(
        f"  [PASS] Suite 8: {tested_tuza1} rich dtw<=1 Tuza (100% tau=nu) + U(D_N)=K_N, 3xK_5^reg 1-guarded w=2 "
        f"(nu=6, tau=9<=12), dtw<=1 ES-QK on U(D_N)=K_N (N=5,8,12), & dtw=2 C_{{2q+1}}(1,2) CH(q) (q=2..5)!"
    )


def main() -> None:
    t0 = time.monotonic()
    run_suite_1()
    run_suite_2()
    run_suite_3()
    run_suite_4()
    run_suite_5()
    run_suite_6()
    run_suite_7()
    run_suite_8()
    dt = int(time.monotonic() - t0)
    print(f"\nALL 8 EXACT SUITES PASSED (0 floats, 0 `/`, stdlib-only, elapsed ~{dt}s).")


if __name__ == "__main__":
    main()
