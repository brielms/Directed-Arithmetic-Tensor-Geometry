#!/usr/bin/env python3
"""Exact Zero-Float Verifier for DATG Core v7 — Pillar 5:
Iterative LP Rounding (Basic-Solution Sparsity + Laminar Uncrossing + Token Charging),
Beck-Fiala Linear-Algebraic Discrepancy & Multicolor Rounding,
Negatively-Correlated Pipage / Pair-Swap Rounding,
and Depth-L Hypergraph Augmentation (All-r, All-L Hurkens-Schrijver).

Pure Python stdlib only, zero float/complex literals, zero raw `/` operators.
Must pass:
  python3 -u -B -W error tools/audit_zero_float.py cloud_core_v7/scripts/p5_verify_exact.py
"""

from collections import deque
from fractions import Fraction
import itertools


# =============================================================================
# Section 0: Exact Rational Linear Algebra Engine (Pure Fraction, Zero Floats)
# =============================================================================

def rref_and_nullspace(rows, num_cols):
    """Exact Gauss-Jordan RREF over Q; returns (pivot_cols, nullspace_basis)."""
    mat = [[Fraction(val) for val in row] for row in rows]
    m = len(mat)
    pivot_cols = []
    r = 0
    for c in range(num_cols):
        if r >= m:
            break
        piv = None
        for i in range(r, m):
            if mat[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        mat[r], mat[piv] = mat[piv], mat[r]
        pv = mat[r][c]
        inv_pv = Fraction(1, 1) * Fraction(pv.denominator, pv.numerator)
        mat[r] = [v * inv_pv for v in mat[r]]
        for i in range(m):
            if i != r and mat[i][c] != 0:
                factor = mat[i][c]
                row_r = mat[r]
                mat[i] = [mat[i][j] - factor * row_r[j] for j in range(num_cols)]
        pivot_cols.append(c)
        r += 1

    pivot_set = set(pivot_cols)
    free_cols = [c for c in range(num_cols) if c not in pivot_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * num_cols
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivot_cols):
            vec[pc] = -mat[row_idx][fc]
        basis.append(vec)
    return pivot_cols, basis


def matrix_rank(rows, num_cols):
    pivs, _ = rref_and_nullspace(rows, num_cols)
    return len(pivs)


def extract_row_basis(rows, num_cols):
    """Return indices of a maximal linearly independent subset of rows."""
    # Transpose trick: pivot columns of rows^T are pivot rows of rows.
    m = len(rows)
    if m == 0:
        return []
    trans = [[rows[i][j] for i in range(m)] for j in range(num_cols)]
    piv_rows, _ = rref_and_nullspace(trans, m)
    return piv_rows


def frac_div(a, b):
    """Exact Fraction division without using the raw `/` AST operator."""
    fa = Fraction(a)
    fb = Fraction(b)
    if fb == 0:
        raise ZeroDivisionError("exact rational division by zero")
    return fa * Fraction(fb.denominator, fb.numerator)


def dot_vec(u, v):
    return sum((a * b for a, b in zip(u, v)), Fraction(0))


# =============================================================================
# Section A: Beck-Fiala Linear-Algebraic Discrepancy & Multicolor Rounding
# =============================================================================

def matrix_beck_fiala_round(mat_rows, x0, cost=None):
    """Sign-guided column-sparse Matrix Beck-Fiala deterministic rounding.

    Input:
      mat_rows: list of rows, each a list of length n of Fractions.
      x0: list of n Fractions in [0, 1].
      cost: optional list of n Fractions; guarantees <cost, chi> <= <cost, x0>.
    Returns:
      (chi, delta_max, steps) where chi in {0, 1}^n, delta_max is max column
      sparsity, and steps is the iteration count.
    """
    n = len(x0)
    m = len(mat_rows)
    x = [Fraction(v) for v in x0]
    for v in x:
        assert Fraction(0) <= v <= Fraction(1)
    if cost is None:
        cost = [Fraction(0)] * n
    else:
        cost = [Fraction(c) for c in cost]

    col_deg = [sum(1 for i in range(m) if mat_rows[i][j] != 0) for j in range(n)]
    delta = max(col_deg) if n > 0 else 0

    steps = 0
    while True:
        floating = [j for j in range(n) if Fraction(0) < x[j] < Fraction(1)]
        if not floating:
            break
        steps += 1
        # Keep rows whose support inside floating has size > delta.
        big_rows = [
            i for i in range(m)
            if sum(1 for j in floating if mat_rows[i][j] != 0) > delta
        ]
        # Double-counting invariant: (delta + 1) * |big_rows| <= delta * |floating| < (delta + 1) * |floating|
        assert (delta + 1) * len(big_rows) <= delta * len(floating)
        assert len(big_rows) < len(floating)

        sub_mat = [[mat_rows[i][j] for j in floating] for i in big_rows]
        _, null_basis = rref_and_nullspace(sub_mat, len(floating))
        assert len(null_basis) >= 1
        d_sub = null_basis[0]
        # Sign-guide using cost: ensure <cost, d> <= 0.
        c_dot_d = sum((cost[floating[k]] * d_sub[k] for k in range(len(floating))), Fraction(0))
        if c_dot_d > 0:
            d_sub = [-v for v in d_sub]
            c_dot_d = -c_dot_d
        assert c_dot_d <= 0

        # Compute exact positive step t_plus to hit first box boundary {0, 1}.
        t_candidates = []
        for k, j in enumerate(floating):
            dk = d_sub[k]
            if dk > 0:
                t_candidates.append(frac_div(Fraction(1) - x[j], dk))
            elif dk < 0:
                t_candidates.append(frac_div(-x[j], dk))
        assert len(t_candidates) >= 1
        t_plus = min(t_candidates)
        assert t_plus > 0

        for k, j in enumerate(floating):
            x[j] = x[j] + t_plus * d_sub[k]
            assert Fraction(0) <= x[j] <= Fraction(1)

        new_floating = [j for j in range(n) if Fraction(0) < x[j] < Fraction(1)]
        assert len(new_floating) < len(floating)

    chi = [int(v) for v in x]
    assert all(v in (0, 1) for v in chi)
    assert dot_vec(cost, [Fraction(v) for v in chi]) <= dot_vec(cost, x0)
    return chi, delta, steps


def hypergraph_to_matrix(n, edges):
    rows = []
    for e in edges:
        row = [Fraction(1) if j in e else Fraction(0) for j in range(n)]
        rows.append(row)
    return rows


def multicolor_beck_fiala_round(n, edges, k, x0, cost=None):
    """Exact Multicolor Beck-Fiala Theorem (Theorem A2, strict < 2*Delta - 1).

    Input:
      n: number of vertices (0..n-1)
      edges: list of frozensets/sets of vertices
      k: number of colors (>= 2)
      x0: n x k table of Fractions in [0, 1] with row sums == 1
      cost: optional n x k table of Fractions; guarantees cost(chi) <= cost(x0).
    Returns:
      (colors, delta, case2_hits) where colors[v] in range(k).
    """
    assert k >= 2
    x = [[Fraction(x0[v][c]) for c in range(k)] for v in range(n)]
    for v in range(n):
        assert sum(x[v], Fraction(0)) == Fraction(1)
        for c in range(k):
            assert Fraction(0) <= x[v][c] <= Fraction(1)
    if cost is None:
        cost = [[Fraction(0)] * k for _ in range(n)]
    else:
        cost = [[Fraction(cost[v][c]) for c in range(k)] for v in range(n)]

    deg = [sum(1 for e in edges if v in e) for v in range(n)]
    delta = max(deg) if n > 0 else 0
    case2_hits = 0

    while True:
        floating = [
            (v, c)
            for v in range(n)
            for c in range(k)
            if Fraction(0) < x[v][c] < Fraction(1)
        ]
        if not floating:
            break
        idx_of = {vc: idx for idx, vc in enumerate(floating)}
        v_frac = sorted({v for v, _ in floating})
        # Every floating vertex has >= 2 floating colors.
        for v in v_frac:
            fv = [c for c in range(k) if (v, c) in idx_of]
            assert len(fv) >= 2
        assert 2 * len(v_frac) <= len(floating)

        # Active color-edge constraints: size >= 2 * delta (for delta >= 1).
        if delta == 0:
            big_ec = []
        else:
            big_ec = []
            for e_idx, e in enumerate(edges):
                for c in range(k):
                    supp = [v for v in e if (v, c) in idx_of]
                    if len(supp) >= 2 * delta:
                        big_ec.append((e_idx, c, supp))
            assert 2 * delta * len(big_ec) <= delta * len(floating)
            assert 2 * len(big_ec) <= len(floating)

        assert len(v_frac) + len(big_ec) <= len(floating)

        # Build linear system T : (floating -> Q) -> (v_frac + big_ec -> Q)
        num_vars = len(floating)
        sys_rows = []
        for v in v_frac:
            row = [Fraction(0)] * num_vars
            for c in range(k):
                if (v, c) in idx_of:
                    row[idx_of[(v, c)]] = Fraction(1)
            sys_rows.append(row)
        for _, c, supp in big_ec:
            row = [Fraction(0)] * num_vars
            for v in supp:
                row[idx_of[(v, c)]] = Fraction(1)
            sys_rows.append(row)

        if len(v_frac) + len(big_ec) == num_vars and delta >= 1:
            case2_hits += 1
            # Verify the exact rank-deficiency functional Lambda(y) = sum(B) - delta * sum(V_frac) == 0 on range(T)!
            for col in range(num_vars):
                b_sum = sum(
                    (sys_rows[len(v_frac) + r][col] for r in range(len(big_ec))),
                    Fraction(0),
                )
                v_sum = sum(
                    (sys_rows[r][col] for r in range(len(v_frac))),
                    Fraction(0),
                )
                assert b_sum - Fraction(delta) * v_sum == Fraction(0)

        _, null_basis = rref_and_nullspace(sys_rows, num_vars)
        assert len(null_basis) >= 1
        d_sub = null_basis[0]
        c_dot_d = sum(
            (cost[v][c] * d_sub[idx] for idx, (v, c) in enumerate(floating)),
            Fraction(0),
        )
        if c_dot_d > 0:
            d_sub = [-val for val in d_sub]
            c_dot_d = -c_dot_d
        assert c_dot_d <= 0

        t_cands = []
        for idx, (v, c) in enumerate(floating):
            dv = d_sub[idx]
            if dv > 0:
                t_cands.append(frac_div(Fraction(1) - x[v][c], dv))
            elif dv < 0:
                t_cands.append(frac_div(-x[v][c], dv))
        t_plus = min(t_cands)
        assert t_plus > 0

        for idx, (v, c) in enumerate(floating):
            x[v][c] = x[v][c] + t_plus * d_sub[idx]
            assert Fraction(0) <= x[v][c] <= Fraction(1)
        for v in range(n):
            assert sum(x[v], Fraction(0)) == Fraction(1)

    colors = []
    for v in range(n):
        ones = [c for c in range(k) if x[v][c] == Fraction(1)]
        assert len(ones) == 1
        colors.append(ones[0])

    # Verify cost non-increase and strict < 2*Delta - 1 discrepancy for every (e, c).
    init_cost = sum(
        (cost[v][c] * Fraction(x0[v][c]) for v in range(n) for c in range(k)),
        Fraction(0),
    )
    final_cost = sum((cost[v][colors[v]] for v in range(n)), Fraction(0))
    assert final_cost <= init_cost
    if delta >= 1:
        bound = Fraction(2 * delta - 1)
        for e in edges:
            for c in range(k):
                chi_ec = sum((Fraction(1) for v in e if colors[v] == c), Fraction(0))
                x0_ec = sum((Fraction(x0[v][c]) for v in e), Fraction(0))
                assert abs(chi_ec - x0_ec) < bound
    return colors, delta, case2_hits


def verify_suite_a():
    print("=== Suite A: Beck-Fiala Linear-Algebraic Discrepancy & Multicolor Rounding ===")

    # A1.1: Sharpness on K_3 (Delta = 2, x0 = 1/2)
    k3_edges = [{0, 1}, {1, 2}, {0, 2}]
    k3_mat = hypergraph_to_matrix(3, k3_edges)
    x0_k3 = [Fraction(1, 2), Fraction(1, 2), Fraction(1, 2)]
    chi_k3, delta_k3, _ = matrix_beck_fiala_round(k3_mat, x0_k3, cost=[1, 1, 1])
    assert delta_k3 == 2
    assert sum(chi_k3) <= 1  # cost-guided <= 3/2 -> <= 1!
    max_err_k3 = max(abs(sum(Fraction(chi_k3[v]) - x0_k3[v] for v in e)) for e in k3_edges)
    assert max_err_k3 == Fraction(1)  # exact sharpness: Delta - 1 = 1 < Delta = 2
    # Exhaustive check that NO {0,1}^3 coloring beats max_err = 1 on K_3
    for bits in itertools.product((0, 1), repeat=3):
        err = max(abs(sum(Fraction(bits[v]) - x0_k3[v] for v in e)) for e in k3_edges)
        assert err >= Fraction(1)

    # A1.2: Fano plane PG(2, 2) (7 vertices, 7 lines of size 3, Delta = 3)
    fano_edges = [
        {0, 1, 3}, {1, 2, 4}, {2, 3, 5}, {3, 4, 6},
        {4, 5, 0}, {5, 6, 1}, {6, 0, 2},
    ]
    fano_mat = hypergraph_to_matrix(7, fano_edges)
    x0_fano = [Fraction(1, 2)] * 7
    chi_fano, delta_fano, _ = matrix_beck_fiala_round(fano_mat, x0_fano, cost=[1] * 7)
    assert delta_fano == 3
    assert sum(chi_fano) <= 3  # floor(7/2) = 3!
    for e in fano_edges:
        err = abs(sum(Fraction(chi_fano[v]) - x0_fano[v] for v in e))
        assert err < Fraction(delta_fano)
        sigma_sum = sum(2 * chi_fano[v] - 1 for v in e)
        assert abs(sigma_sum) <= 2 * delta_fano - 1

    # A1.3: Non-uniform fractional x0 + weighted cost + signed matrix A in {-1, 0, +1}
    # Cyclic-window hypergraph on 12 vertices, window size 5, Delta = 5
    cyc12_edges = [{(i + t) % 12 for t in range(5)} for i in range(12)]
    cyc12_mat = hypergraph_to_matrix(12, cyc12_edges)
    x0_cyc12 = [Fraction((i % 4) + 1, 5) for i in range(12)]
    cost_cyc12 = [Fraction(i + 1) for i in range(12)]
    chi_c12, delta_c12, _ = matrix_beck_fiala_round(cyc12_mat, x0_cyc12, cost=cost_cyc12)
    assert delta_c12 == 5
    for e in cyc12_edges:
        assert abs(sum(Fraction(chi_c12[v]) - x0_cyc12[v] for v in e)) < Fraction(delta_c12)

    # Signed matrix test: 8 x 10 matrix with entries in {-1, 0, +1}, max col sparsity 3
    signed_rows = []
    for i in range(8):
        row = [Fraction(0)] * 10
        for t in range(4):
            j = (i + t) % 10
            row[j] = Fraction(1) if (i + t) % 2 == 0 else Fraction(-1)
        signed_rows.append(row)
    x0_s = [Fraction(1, 3) if j % 2 == 0 else Fraction(2, 3) for j in range(10)]
    chi_s, delta_s, _ = matrix_beck_fiala_round(signed_rows, x0_s, cost=[1] * 10)
    for row in signed_rows:
        err = abs(sum(row[j] * (Fraction(chi_s[j]) - x0_s[j]) for j in range(10)))
        assert err < Fraction(delta_s)

    # A2.1: Explicit Case-2 tight rank-deficiency test for Multicolor Beck-Fiala!
    # Build a 2-regular 4-uniform hypergraph on 6 vertices with k = 3 colors where
    # every vertex has EXACTLY 2 floating colors (each 1/2), Delta = 2, and every
    # color-edge of size 4 >= 2*Delta = 4 is active!
    # Edges: e0={0,1,2,3}, e1={0,1,4,5}, e2={2,3,4,5} (each vertex in exactly 2 edges!).
    # Color pairs: vertices 0,1,2,3 float on {0,1}; Wait: to hit |V_frac| + |B| == |F|,
    # we need EVERY (v,c) in F to lie in Delta=2 edges of B(x)!
    # Put ALL 6 vertices floating on colors {0, 1} (each x(v,0)=x(v,1)=1/2, x(v,2)=0):
    # Then |V_frac| = 6, |F| = 12, and for c in {0, 1}, all 3 edges have 4 >= 2*2=4
    # floating vertices, so |B| = 3 * 2 = 6 -> |V_frac| + |B| = 6 + 6 = 12 == |F|!!
    # That triggers Case 2 directly and verifies Lambda(T d) = 0 identically!
    tight_edges = [{0, 1, 2, 3}, {0, 1, 4, 5}, {2, 3, 4, 5}]
    x0_tight = [[Fraction(1, 2), Fraction(1, 2), Fraction(0)] for _ in range(6)]
    cols_tight, d_tight, hits_tight = multicolor_beck_fiala_round(
        6, tight_edges, 3, x0_tight, cost=[[1, 2, 3] for _ in range(6)]
    )
    assert d_tight == 2
    assert hits_tight >= 1  # Explicitly exercised Case 2 rank-deficiency functional!

    # A2.2: True 3-color Case 2 where all 3 colors are genuinely mixed!
    # 12 vertices, 6 edges of size 4, Delta=2, colors split across {0,1}, {1,2}, {0,2}
    # Take 3 disjoint copies of the 6-vertex 2-regular 4-uniform block on color pairs {0,1}, {1,2}, {0,2}
    mix_edges = [
        {0, 1, 2, 3}, {0, 1, 4, 5}, {2, 3, 4, 5},
        {6, 7, 8, 9}, {6, 7, 10, 11}, {8, 9, 10, 11},
        {12, 13, 14, 15}, {12, 13, 16, 17}, {14, 15, 16, 17},
    ]
    x0_mix = (
        [[Fraction(1, 2), Fraction(1, 2), Fraction(0)] for _ in range(6)]
        + [[Fraction(0), Fraction(1, 2), Fraction(1, 2)] for _ in range(6)]
        + [[Fraction(1, 2), Fraction(0), Fraction(1, 2)] for _ in range(6)]
    )
    cols_mix, d_mix, hits_mix = multicolor_beck_fiala_round(18, mix_edges, 3, x0_mix)
    assert d_mix == 2 and hits_mix >= 1

    # A2.3: General k=4 coloring on hypergraph with Delta=3
    edges_k4 = [{(i + t) % 15 for t in range(3)} for i in range(15)]
    x0_k4 = [
        [Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4)]
        for _ in range(15)
    ]
    cols_k4, d_k4, _ = multicolor_beck_fiala_round(15, edges_k4, 4, x0_k4)
    assert d_k4 == 3

    # A3: Cross-target bridges:
    # (1) NL bridge: digraph whose directed cycles have length >= 2*Delta and max vertex cycle-degree <= Delta
    # Take two vertex-disjoint 4-cycles glued along 0 shared vertices? Better: 6-vertex digraph with 3 directed 4-cycles,
    # each vertex in exactly Delta = 2 directed cycles (length 4 >= 2*Delta = 4!).
    # Digraph on 0..5: arcs of C_1=(0->1->2->3->0), C_2=(0->1->4->5->0), C_3=(2->3->4->5->2)? Wait,
    # simpler: hypergraph of directed cycles of length 4 with Delta = 2 (e.g., tight_edges above: every cycle has |C|=4 >= 2*2).
    chi_nl, d_nl, _ = matrix_beck_fiala_round(
        hypergraph_to_matrix(6, tight_edges), [Fraction(1, 2)] * 6, cost=[1] * 6
    )
    assert d_nl == 2
    for e in tight_edges:
        s = sum(chi_nl[v] for v in e)
        assert 1 <= s <= len(e) - 1  # Strictly non-monochromatic! (vec_chi <= 2)

    # (2) Woodall bridge: k=3 disjoint transversals on hypergraph with Delta=2 and tau_min >= 3*(2*2-1) = 9
    # Construct 2-regular 9-uniform hypergraph on 9*3/2? Use 18 vertices, 4 edges of size 9, Delta = 2!
    w_edges = [
        set(range(0, 9)),
        set(range(9, 18)),
        set(range(0, 5)) | set(range(9, 13)),
        set(range(5, 9)) | set(range(13, 18)),
    ]
    assert all(len(e) == 9 for e in w_edges)
    x0_w = [[Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)] for _ in range(18)]
    cols_w, d_w, _ = multicolor_beck_fiala_round(18, w_edges, 3, x0_w)
    assert d_w == 2
    # Every color class c in {0,1,2} hits EVERY edge e in w_edges -> 3 pairwise disjoint transversals!
    for c in range(3):
        for e in w_edges:
            assert any(cols_w[v] == c for v in e)

    # (3) ES bridge: sign-guided balanced Beck-Fiala on closed-in-neighborhood hypergraph
    # Circulant 3-regular digraph on 10 vertices (in-nbrs of v: v-1, v-2, v-3 mod 10 -> |N^-[v]|=4, Delta=4 ->
    # use 2-regular circulant on 8 vertices with N^-[v] = {v, v-1, v-2} -> |N^-[v]|=3, Delta=3; OR
    # 10-vertex digraph where each vertex has d^- = 5 and each v lies in Delta <= 3 chosen hyperedges,
    # Wait: for closed-in-neighborhood hypergraph of a 3-regular digraph on 10 verts, |N^-[v]|=4, Delta=4;
    # for a 10-vertex 2-out-regular / 4-in-regular bipartite? Take 12 vertices, 6 target closed in-nbrhoods of size 4, Delta=2!
    es_nbrs = [
        {0, 1, 2, 3}, {2, 3, 4, 5}, {4, 5, 6, 7},
        {6, 7, 8, 9}, {8, 9, 10, 11}, {10, 11, 0, 1},
    ]
    chi_es, d_es, _ = matrix_beck_fiala_round(
        hypergraph_to_matrix(12, es_nbrs), [Fraction(1, 2)] * 12, cost=[1] * 12
    )
    assert d_es == 2 and sum(chi_es) <= 6  # Size <= n/2 = 6!
    for nb in es_nbrs:
        assert sum(chi_es[v] for v in nb) >= 1  # Strictly hits every in-neighborhood (|e|/2 = 2 >= Delta = 2)!

    # (4) Tuza bridge: sign-guided Beck-Fiala rounding of fractional triangle-cover x0 on bounded-triangle-degree graph
    # Wheel-like / 2-triangle-per-edge graph (9 edges, 6 triangles, each edge in at most Delta=2 triangles)
    tuza_h = [{0, 1, 2}, {2, 3, 4}, {4, 5, 6}, {6, 7, 8}, {8, 0, 1}, {3, 5, 7}]
    x0_tuza = [Fraction(2, 3)] * 9
    chi_tz, d_tz, _ = matrix_beck_fiala_round(
        hypergraph_to_matrix(9, tuza_h), x0_tuza, cost=[1] * 9
    )
    assert d_tz == 2 and sum(chi_tz) <= 6  # Zero cost blowup: sum(chi) <= sum(x0) = 6!
    for tri in tuza_h:
        # Since x0(tri) = 2 >= Delta = 2, chi(tri) > 2 - 2 = 0 -> chi(tri) >= 1 (EXACT triangle cover!)
        assert sum(chi_tz[e] for e in tri) >= 1

    print(
        f"  [PASS] A1 (K3 sharp err={max_err_k3}, Fano Delta={delta_fano}, Cyc12 Delta={delta_c12}, Signed Delta={delta_s})"
    )
    print(
        f"  [PASS] A2 (Multicolor <2Delta-1, Case-2 rank-deficiency hits={hits_tight}+{hits_mix}, k=4 Delta={d_k4})"
    )
    print("  [PASS] A3 (NL 2-col, Woodall k=3 disjoint transversals, ES |S|<=n/2 hitting, Tuza exact cover rounding)")


# =============================================================================
# Section B: Lau-Ravi-Singh Iterative LP Rounding (Sparsity, Laminarity, Jain 1/2, Singh-Lau +1)
# =============================================================================

def is_laminar(family):
    fam = list(family)
    for i in range(len(fam)):
        for j in range(i + 1, len(fam)):
            a, b = fam[i], fam[j]
            if not (a.isdisjoint(b) or a.issubset(b) or b.issubset(a)):
                return False
    return True


def maximal_elements(family):
    fam = list(family)
    return [s for s in fam if not any(s < t for t in fam)]


def children_in_laminar(family, s):
    strict_subs = [t for t in family if t < s]
    return maximal_elements(strict_subs)


def verify_laminar_bound_exhaustive(n):
    """Exhaustively enumerate ALL laminar families of nonempty subsets of range(n)
    and verify |L| <= 2*|union(L)| - c(L) <= 2*n - 1, with exact equality achieved."""
    nonempty = [
        frozenset(comb)
        for r in range(1, n + 1)
        for comb in itertools.combinations(range(n), r)
    ]
    # Backtracking generator of all laminar families
    count = 0
    max_size = 0

    def dfs(idx, cur):
        nonlocal count, max_size
        count += 1
        if cur:
            u = set().union(*cur)
            c_max = len(maximal_elements(cur))
            assert len(cur) <= 2 * len(u) - c_max
            assert len(cur) <= 2 * n - 1
            if len(cur) > max_size:
                max_size = len(cur)
        for nxt in range(idx, len(nonempty)):
            cand = nonempty[nxt]
            ok = True
            for s in cur:
                if not (cand.isdisjoint(s) or cand.issubset(s) or s.issubset(cand)):
                    ok = False
                    break
            if ok:
                cur.append(cand)
                dfs(nxt + 1, cur)
                cur.pop()

    dfs(0, [])
    assert max_size == 2 * n - 1
    return count, max_size


def verify_jain_token_identity(edges, laminar_fam, x_star):
    """Verify the exact 5-line Jain token-charging identity on any laminar cut basis."""
    # Check basic assumptions: all 0 < x* < 1/2 should be IMPOSSIBLE if |E| == |L| and indep!
    # For general x* in (0, 1)^E with integer cut values f(S) >= 1, verify the EXACT algebraic
    # identity tok(S) = |E_ii| + |E_iii| + |E_iv| + f(S) - sum_{C in ch(S)} f(C).
    def cut_edges(s):
        return [idx for idx, (u, v) in enumerate(edges) if (u in s) != (v in s)]

    # Check linear independence of cut rows
    rows = [[Fraction(1) if idx in cut_edges(s) else Fraction(0) for idx in range(len(edges))] for s in laminar_fam]
    assert matrix_rank(rows, len(edges)) == len(laminar_fam)

    f_val = {}
    for s in laminar_fam:
        val = sum((x_star[idx] for idx in cut_edges(s)), Fraction(0))
        assert val.denominator == 1 and val >= 1
        f_val[s] = int(val)

    # Smallest set containing vertex v, and smallest set containing edge {u,v}
    def smallest_containing(sub):
        cands = [s for s in laminar_fam if sub.issubset(s)]
        if not cands:
            return None
        return min(cands, key=len)

    # Distribute tokens: alpha(e) = x*(e) to S_u and S_v; beta(e) = 1 - 2*x*(e) to S_uv
    tok = {s: Fraction(0) for s in laminar_fam}
    unspent = Fraction(0)
    for idx, (u, v) in enumerate(edges):
        xe = x_star[idx]
        su = smallest_containing({u})
        sv = smallest_containing({v})
        suv = smallest_containing({u, v})
        if su is not None:
            tok[su] += xe
        else:
            unspent += xe
        if sv is not None:
            tok[sv] += xe
        else:
            unspent += xe
        if suv is not None:
            tok[suv] += Fraction(1) - Fraction(2) * xe
        else:
            unspent += Fraction(1) - Fraction(2) * xe

    # Total conservation check
    assert sum(tok.values(), Fraction(0)) + unspent == Fraction(len(edges))

    # Exact integer identity at every S in laminar_fam
    for s in laminar_fam:
        ch = children_in_laminar(laminar_fam, s)
        u_ch = set().union(*ch) if ch else set()
        a_set = s - u_ch
        e_ii = 0
        e_iii = 0
        e_iv = 0
        for idx, (u, v) in enumerate(edges):
            if u in a_set and v in u_ch or v in a_set and u in u_ch:
                e_ii += 1
            elif u in a_set and v in a_set:
                e_iii += 1
            elif u in u_ch and v in u_ch:
                cu = next(c for c in ch if u in c)
                cv = next(c for c in ch if v in c)
                if cu != cv:
                    e_iv += 1
        rhs_int = e_ii + e_iii + e_iv + f_val[s] - sum(f_val[c] for c in ch)
        assert tok[s] == Fraction(rhs_int)

    # Check Theorem B3 consequence: if |E| == |L| > 0, then max(x*) >= 1/2!
    if len(edges) == len(laminar_fam) and len(edges) > 0:
        assert max(x_star) >= Fraction(1, 2)


def exact_simplex_min(costs, ge_rows, le_rows, eq_rows=()):
    """Exact-rational Two-Phase Simplex (Bland's rule, zero floats) for:
      min sum_j costs[j] * x[j]
      s.t. 0 <= x[j] <= 1
           row * x >= rhs  for (row, rhs) in ge_rows
           row * x <= rhs  for (row, rhs) in le_rows
           row * x == rhs  for (row, rhs) in eq_rows
    Returns (x_opt, opt_val) at an exact basic feasible extreme point.
    """
    n = len(costs)
    # Build standard-form rows: M * y = d, y >= 0, d >= 0.
    # Variables: x_0..x_{n-1}, then upper-box slacks u_0..u_{n-1} (x_j + u_j = 1),
    # then constraint slacks/surpluses.
    std_rows = []  # list of (dict col->Fraction, rhs Fraction, has_unit_slack_col_or_None)
    num_vars = 2 * n
    for j in range(n):
        std_rows.append(({j: Fraction(1), n + j: Fraction(1)}, Fraction(1), n + j))

    for row, rhs in le_rows:
        f_rhs = Fraction(rhs)
        coeffs = {j: Fraction(row[j]) for j in range(n) if row[j] != 0}
        s_col = num_vars
        num_vars += 1
        coeffs[s_col] = Fraction(1)
        if f_rhs >= 0:
            std_rows.append((coeffs, f_rhs, s_col))
        else:
            neg = {k: -v for k, v in coeffs.items()}
            std_rows.append((neg, -f_rhs, None))

    for row, rhs in ge_rows:
        f_rhs = Fraction(rhs)
        coeffs = {j: Fraction(row[j]) for j in range(n) if row[j] != 0}
        s_col = num_vars
        num_vars += 1
        coeffs[s_col] = Fraction(-1)
        if f_rhs >= 0:
            std_rows.append((coeffs, f_rhs, None))
        else:
            neg = {k: -v for k, v in coeffs.items()}
            std_rows.append((neg, -f_rhs, s_col))

    for row, rhs in eq_rows:
        f_rhs = Fraction(rhs)
        coeffs = {j: Fraction(row[j]) for j in range(n) if row[j] != 0}
        if f_rhs < 0:
            coeffs = {k: -v for k, v in coeffs.items()}
            f_rhs = -f_rhs
        std_rows.append((coeffs, f_rhs, None))

    m = len(std_rows)
    art_cols = []
    basis = []
    for r_idx, (coeffs, f_rhs, unit_col) in enumerate(std_rows):
        if unit_col is not None:
            basis.append(unit_col)
        else:
            a_col = num_vars
            num_vars += 1
            coeffs[a_col] = Fraction(1)
            art_cols.append(a_col)
            basis.append(a_col)

    total_cols = num_vars

    def pivot(tab, b_list, piv_r, piv_c):
        pv = tab[piv_r][piv_c]
        inv_pv = frac_div(Fraction(1), pv)
        tab[piv_r] = [v * inv_pv for v in tab[piv_r]]
        row_p = tab[piv_r]
        for i in range(len(tab)):
            if i != piv_r and tab[i][piv_c] != 0:
                fac = tab[i][piv_c]
                tab[i] = [tab[i][j] - fac * row_p[j] for j in range(len(row_p))]
        b_list[piv_r] = piv_c

    def run_simplex(tab, b_list, obj_row_idx, allowed_cols):
        # Minimize objective represented in tab[obj_row_idx]: z - c_bar * y = z0
        # Wait: standard tableau convention: last row stores reduced costs r_j = c_j - c_B^T B^{-1} A_j
        # (so entering column has r_j < 0, and tab[obj][-1] = -obj_val).
        while True:
            enter = None
            for c in allowed_cols:
                if tab[obj_row_idx][c] < 0:
                    enter = c
                    break
            if enter is None:
                break
            leave = None
            best_ratio = None
            for r in range(m):
                a_rc = tab[r][enter]
                if a_rc > 0:
                    ratio = frac_div(tab[r][-1], a_rc)
                    if best_ratio is None or ratio < best_ratio or (
                        ratio == best_ratio and b_list[r] < b_list[leave]
                    ):
                        best_ratio = ratio
                        leave = r
            assert leave is not None, "Unbounded LP"
            pivot(tab, b_list, leave, enter)

    # Build Phase 1 tableau: m constraint rows + 1 objective row
    tab = []
    for coeffs, f_rhs, _ in std_rows:
        row = [Fraction(0)] * (total_cols + 1)
        for col, val in coeffs.items():
            row[col] = val
        row[total_cols] = f_rhs
        tab.append(row)

    art_set = set(art_cols)
    # Phase 1 reduced-cost row: sum_{a in art} y_a, eliminating basic artificials
    p1_obj = [Fraction(1) if c in art_set else Fraction(0) for c in range(total_cols)] + [Fraction(0)]
    for r in range(m):
        if basis[r] in art_set:
            p1_obj = [p1_obj[j] - tab[r][j] for j in range(total_cols + 1)]
    tab.append(p1_obj)

    if art_cols:
        run_simplex(tab, basis, m, list(range(total_cols)))
        # Optimal Phase 1 value is -tab[m][-1]; must be 0 for feasibility
        assert tab[m][total_cols] == Fraction(0), "LP infeasible"
        # Pivot out any artificial still in basis (at level 0)
        real_cols = [c for c in range(total_cols) if c not in art_set]
        for r in range(m):
            if basis[r] in art_set:
                piv_c = next((c for c in real_cols if tab[r][c] != 0), None)
                if piv_c is not None:
                    pivot(tab, basis, r, piv_c)
    else:
        real_cols = list(range(total_cols))

    # Phase 2: install original costs on x_0..x_{n-1}
    c_full = [Fraction(costs[j]) if j < n else Fraction(0) for j in range(total_cols)]
    p2_obj = list(c_full) + [Fraction(0)]
    for r in range(m):
        bc = basis[r]
        if bc < total_cols and c_full[bc] != 0:
            cb = c_full[bc]
            p2_obj = [p2_obj[j] - cb * tab[r][j] for j in range(total_cols + 1)]
    tab[m] = p2_obj
    run_simplex(tab, basis, m, real_cols)

    sol = [Fraction(0)] * total_cols
    for r in range(m):
        sol[basis[r]] = tab[r][total_cols]
    x_opt = sol[:n]
    opt_val = sum((Fraction(costs[j]) * x_opt[j] for j in range(n)), Fraction(0))
    # Verify feasibility on all original constraints!
    for j in range(n):
        assert Fraction(0) <= x_opt[j] <= Fraction(1)
    for row, rhs in ge_rows:
        assert dot_vec([Fraction(v) for v in row], x_opt) >= Fraction(rhs)
    for row, rhs in le_rows:
        assert dot_vec([Fraction(v) for v in row], x_opt) <= Fraction(rhs)
    for row, rhs in eq_rows:
        assert dot_vec([Fraction(v) for v in row], x_opt) == Fraction(rhs)
    return x_opt, opt_val


def jain_iterative_round_spanning_cut(num_verts, edges, costs, req_cuts):
    """Exact-rational Jain 2-approximation iterative rounding on cut-covering LPs."""
    m = len(edges)

    def solve_residual(active_edges, fixed_one):
        k = len(active_edges)
        if k == 0:
            return {}, Fraction(0)
        ge_rows = []
        for s, req in req_cuts:
            already = sum(1 for e_id in fixed_one if (edges[e_id][0] in s) != (edges[e_id][1] in s))
            res = req - already
            if res > 0:
                row = [
                    Fraction(1)
                    if (edges[active_edges[i]][0] in s) != (edges[active_edges[i]][1] in s)
                    else Fraction(0)
                    for i in range(k)
                ]
                ge_rows.append((row, Fraction(res)))
        c_sub = [Fraction(costs[e_id]) for e_id in active_edges]
        x_vec, opt_val = exact_simplex_min(c_sub, ge_rows, [])
        return {active_edges[i]: x_vec[i] for i in range(k)}, opt_val

    active = list(range(m))
    fixed_one = set()
    _, lp_opt = solve_residual(active, fixed_one)
    while active:
        x_map, _ = solve_residual(active, fixed_one)
        zeros = [e for e in active if x_map[e] == Fraction(0)]
        if zeros:
            active = [e for e in active if e not in zeros]
            continue
        halves = [e for e in active if x_map[e] >= Fraction(1, 2)]
        assert len(halves) >= 1  # Certified by Jain's 1/2-Theorem!
        pick = halves[0]
        fixed_one.add(pick)
        active.remove(pick)

    for s, req in req_cuts:
        cov = sum(1 for e_id in fixed_one if (edges[e_id][0] in s) != (edges[e_id][1] in s))
        assert cov >= req
    int_cost = sum((Fraction(costs[e_id]) for e_id in fixed_one), Fraction(0))
    assert int_cost <= Fraction(2) * lp_opt
    return fixed_one, int_cost, lp_opt


def singh_lau_iterative_bdst(num_verts, edges, costs, deg_bounds):
    """Exact-rational Singh-Lau (2007) Additive-+1 Degree-Bounded Spanning Tree rounding.

    Solves the subtour-elimination + degree-bound LP exactly via exact_simplex_min,
    iteratively deleting x_e == 0, fixing x_e == 1, or dropping a tight vertex v in W
    with |delta_active(v)| <= B_v_res + 1 (certified by Theorem B4!).
    Guarantees:
      1. Resulting edge set F is an exact spanning tree (|F| = n - 1, connected),
      2. cost(F) <= LP_OPT (ZERO cost loss!),
      3. deg_F(v) <= deg_bounds[v] + 1 for EVERY vertex v!
    """
    m = len(edges)
    # Precompute all nonempty proper subsets S with |S| >= 2 for subtour elimination sum_{e in E(S)} x_e <= |S| - 1
    sub_sets = [
        frozenset(comb)
        for sz in range(2, num_verts)
        for comb in itertools.combinations(range(num_verts), sz)
    ]

    active = list(range(m))
    fixed_one = set()
    active_w = set(deg_bounds.keys())

    def solve_residual():
        k = len(active)
        if k == 0:
            return {}, Fraction(0)
        eq_rows = [([Fraction(1)] * k, Fraction(num_verts - 1 - len(fixed_one)))]
        le_rows = []
        for s in sub_sets:
            fixed_in = sum(1 for eid in fixed_one if edges[eid][0] in s and edges[eid][1] in s)
            row = [
                Fraction(1) if (edges[active[i]][0] in s and edges[active[i]][1] in s) else Fraction(0)
                for i in range(k)
            ]
            if any(v != 0 for v in row):
                le_rows.append((row, Fraction(len(s) - 1 - fixed_in)))
        for v in sorted(active_w):
            fixed_deg = sum(1 for eid in fixed_one if v in edges[eid])
            row = [Fraction(1) if v in edges[active[i]] else Fraction(0) for i in range(k)]
            le_rows.append((row, Fraction(deg_bounds[v] - fixed_deg)))
        c_sub = [Fraction(costs[eid]) for eid in active]
        x_vec, val = exact_simplex_min(c_sub, [], le_rows, eq_rows)
        return {active[i]: x_vec[i] for i in range(k)}, val

    _, lp_opt = solve_residual()
    while active:
        x_map, _ = solve_residual()
        zeros = [e for e in active if x_map[e] == Fraction(0)]
        if zeros:
            active = [e for e in active if e not in zeros]
            continue
        ones = [e for e in active if x_map[e] == Fraction(1)]
        if ones:
            for e in ones:
                fixed_one.add(e)
                active.remove(e)
            continue
        # Purely fractional basic solution! By Theorem B4 (Singh-Lau), some v in active_w
        # satisfies |delta_active(v)| <= B_v_res + 1!
        dropped = None
        for v in sorted(active_w):
            fixed_deg = sum(1 for eid in fixed_one if v in edges[eid])
            b_res = deg_bounds[v] - fixed_deg
            act_deg = sum(1 for eid in active if v in edges[eid])
            if act_deg <= b_res + 1:
                dropped = v
                break
        assert dropped is not None
        active_w.remove(dropped)

    # Verify spanning tree: |fixed_one| == n - 1 and connected!
    assert len(fixed_one) == num_verts - 1
    adj = {v: [] for v in range(num_verts)}
    for eid in fixed_one:
        u, v = edges[eid]
        adj[u].append(v)
        adj[v].append(u)
    seen = {0}
    q = deque([0])
    while q:
        cur = q.popleft()
        for nxt in adj[cur]:
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    assert len(seen) == num_verts

    int_cost = sum((Fraction(costs[eid]) for eid in fixed_one), Fraction(0))
    assert int_cost <= lp_opt  # Exact zero cost loss!
    for v, bv in deg_bounds.items():
        dv = sum(1 for eid in fixed_one if v in edges[eid])
        assert dv <= bv + 1  # Exact Singh-Lau additive-+1 guarantee!
    return fixed_one, int_cost, lp_opt


def verify_singh_lau_token_charging(r, hyperedges, laminar_fam, deg_verts, x_star):
    """Verify the generalized r-uniform Singh-Lau (2007) token-charging theorem (Theorem B4 & B4').
    Every hyperedge e has |e| <= r, every x*(e) in (0, 1), and the tight basis consists of:
      - induced-hyperedge constraints sum_{e subseteq S} x*(e) = f(S) in Z (for S in laminar_fam),
      - vertex-degree constraints sum_{e ni v} x*(e) = B_v in Z (for v in deg_verts),
    with |E| == |L| + |W| and full linear independence.
    Verifies the exact token assignment: (1 - x*(e)) to each v in e cap W, and r*x*(e) to S_e,
    proving existence of v in W with |delta_E(v)| <= B_v + r - 1!
    """
    m = len(hyperedges)
    assert all(len(e) <= r for e in hyperedges)
    assert all(Fraction(0) < val < Fraction(1) for val in x_star)
    assert m == len(laminar_fam) + len(deg_verts)

    # Build constraint matrix and verify linear independence
    rows = []
    f_val = {}
    for s in laminar_fam:
        row = [Fraction(1) if e.issubset(s) else Fraction(0) for e in hyperedges]
        rows.append(row)
        val = dot_vec(row, x_star)
        assert val.denominator == 1
        f_val[s] = int(val)
    b_val = {}
    for v in deg_verts:
        row = [Fraction(1) if v in e else Fraction(0) for e in hyperedges]
        rows.append(row)
        val = dot_vec(row, x_star)
        assert val.denominator == 1
        b_val[v] = int(val)
    assert matrix_rank(rows, m) == m

    # Token assignment: r tokens per hyperedge!
    tok_s = {s: Fraction(0) for s in laminar_fam}
    tok_v = {v: Fraction(0) for v in deg_verts}
    unspent = Fraction(0)
    for idx, e in enumerate(hyperedges):
        xe = x_star[idx]
        # r - |e| slack + vertices not in deg_verts
        spent_v = Fraction(0)
        for v in e:
            if v in tok_v:
                tok_v[v] += Fraction(1) - xe
                spent_v += Fraction(1) - xe
        cands = [s for s in laminar_fam if e.issubset(s)]
        spent_s = Fraction(0)
        if cands:
            se = min(cands, key=len)
            tok_s[se] += Fraction(r) * xe
            spent_s = Fraction(r) * xe
        rem = Fraction(r) - spent_v - spent_s
        assert rem >= Fraction(0)
        unspent += rem

    assert sum(tok_s.values(), Fraction(0)) + sum(tok_v.values(), Fraction(0)) + unspent == Fraction(r * m)
    # Every S in laminar_fam gets tok(S) = r * (f(S) - sum_{C in ch(S)} f(C)) >= r!
    for s in laminar_fam:
        ch = children_in_laminar(laminar_fam, s)
        expected = Fraction(r) * Fraction(f_val[s] - sum(f_val[c] for c in ch))
        assert tok_s[s] == expected
        assert tok_s[s] >= Fraction(r)

    # Every v in deg_verts gets tok(v) = |delta(v)| - B_v.
    # By Theorem B4', there MUST exist v in deg_verts with |delta(v)| <= B_v + r - 1!
    droppable = []
    for v in deg_verts:
        dv = sum(1 for e in hyperedges if v in e)
        assert tok_v[v] == Fraction(dv - b_val[v])
        if dv <= b_val[v] + r - 1:
            droppable.append(v)
    assert len(droppable) >= 1
    return droppable


def verify_suite_b():
    print("=== Suite B: Iterative LP Rounding (Sparsity, Laminar, Jain 1/2, Singh-Lau +1 / +(r-1)) ===")

    # B1: Basic-solution sparsity double-counting check
    # On any tight basis with |L| = |F|, if every var appears in <= d constraints,
    # some constraint has support <= d.
    # Verify on an explicit 4x4 nonsingular matrix with column sparsity <= 2 -> min row support <= 2.
    m4 = [
        [Fraction(1), Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(0), Fraction(-1)],
    ]
    assert matrix_rank(m4, 4) == 4
    max_col_supp = max(sum(1 for i in range(4) if m4[i][j] != 0) for j in range(4))
    min_row_supp = min(sum(1 for j in range(4) if m4[i][j] != 0) for i in range(4))
    assert min_row_supp <= max_col_supp

    # B2: Exhaustive laminar family bound |L| <= 2|U| - c(L) <= 2|V| - 1 for n = 1, 2, 3, 4
    for n in range(1, 5):
        cnt, mx = verify_laminar_bound_exhaustive(n)
        assert mx == 2 * n - 1
    # Deep binary tree on n = 16 hitting exact 2*16 - 1 = 31
    tree16 = []
    size = 1
    while size <= 16:
        for start in range(0, 16, size):
            tree16.append(frozenset(range(start, start + size)))
        size *= 2
    assert is_laminar(tree16) and len(tree16) == 31 == 2 * 16 - 1

    # B3.1: Jain 1/2-Theorem token identity + sharpness on K_3 (x* = 1/2, 1/2, 1/2)
    edges_k3 = [(0, 1), (1, 2), (0, 2)]
    lam_k3 = [frozenset({0}), frozenset({1}), frozenset({2})]
    verify_jain_token_identity(edges_k3, lam_k3, [Fraction(1, 2)] * 3)

    # B3.2: Nested linearly independent laminar cut bases!
    # (a) Bowtie (2 triangles sharing vertex 2, 6 edges, 6 laminar cuts, rank 6, exact 1/2):
    edges_bt = [(0, 1), (1, 2), (2, 0), (2, 3), (3, 4), (4, 2)]
    lam_bt = [
        frozenset({0}), frozenset({1}), frozenset({0, 1}),
        frozenset({2}), frozenset({3}), frozenset({4}),
    ]
    assert is_laminar(lam_bt)
    verify_jain_token_identity(edges_bt, lam_bt, [Fraction(1, 2)] * 6)

    # (b) Non-uniform fractional x* in {1/4, 1/2} on K_4 (depth-3 laminar family {0},{1},{0,1},{2},{0,1,2}):
    # Verifies the exact algebraic token identity tok(S) in Z even with x*(e) = 1/4 < 1/2 alongside x*(e) = 1/2!
    edges_k4_nu = [(0, 2), (1, 2), (0, 1), (0, 3), (1, 3), (2, 3)]
    x_k4_nu = [
        Fraction(1, 4), Fraction(1, 4), Fraction(1, 2),
        Fraction(1, 4), Fraction(1, 4), Fraction(1, 2),
    ]
    lam_k4_nu = [
        frozenset({0}), frozenset({1}), frozenset({0, 1}),
        frozenset({2}), frozenset({0, 1, 2}),
    ]
    assert is_laminar(lam_k4_nu)
    verify_jain_token_identity(edges_k4_nu, lam_k4_nu, x_k4_nu)

    # B3.3: Full exact Jain Iterative Rounding execution on a 5-vertex Steiner cut LP!
    # 5-cycle + chord (1,3) + chord (0,3): costs chosen so LP optimum is fractional (1/2 on 5-cycle)!
    edges_st = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (1, 3), (0, 3)]
    costs_st = [1, 1, 1, 1, 1, 3, 3]
    # Require every nonempty proper subset S to have >= 1 crossing edge (2-edge-connected? No, >=1 is spanning tree;
    # for fractional 1/2 optimum require >= 2 on all cuts? No, require >= 1 on every singleton & pair -> 2-edge-connected has 1/2 on C_5 for >=1!)
    # Wait: for 2-edge-connected (req=2 on all nonempty proper cuts), C_5 with x=1 has cost 5; for req=1 on all singletons/cuts,
    # x = 1/2 on C_5 has cost 5/2 while any spanning tree has cost 4 (ratio 4 / (5/2) = 8/5 <= 2)!
    all_cuts_5 = [
        (frozenset(comb), 1)
        for r in range(1, 3)
        for comb in itertools.combinations(range(5), r)
    ]
    picked, int_c, lp_c = jain_iterative_round_spanning_cut(5, edges_st, costs_st, all_cuts_5)
    assert lp_c == Fraction(5, 2) and int_c == Fraction(4) and int_c <= Fraction(2) * lp_c

    # B4.1: Singh-Lau (r=2) Additive-+1 Token-Charging on two odd cycles (rank 6, |L|=1, |W|=5)
    edges_sl2 = [
        frozenset({0, 1}), frozenset({1, 2}), frozenset({2, 0}),
        frozenset({3, 4}), frozenset({4, 5}), frozenset({5, 3}),
    ]
    lam_sl2 = [frozenset({0, 1, 2, 3, 4, 5})]
    w_sl2 = [0, 1, 2, 3, 4]
    x_sl2 = [Fraction(1, 2)] * 6
    drop2 = verify_singh_lau_token_charging(2, edges_sl2, lam_sl2, w_sl2, x_sl2)
    assert len(drop2) == 5  # Every v in W has deg=2 <= B_v + 1 = 2!

    # B4.2: Exact Singh-Lau linear-dependence identity sum_{v in V} chi_{delta(v)} - 2*chi_{E(V)} == 0 on K_4
    k4_edges = [frozenset(e) for e in itertools.combinations(range(4), 2)]
    k4_rows = [
        [Fraction(1) if v in e else Fraction(0) for e in k4_edges]
        for v in range(4)
    ]
    k4_all = [Fraction(1)] * 6
    for idx in range(6):
        assert sum(k4_rows[v][idx] for v in range(4)) - Fraction(2) * k4_all[idx] == Fraction(0)

    # B4.3: Exact residual fractional basis of the Net-Graph BDST (4 edges, |L|=1, |W|=3, rank 4)
    # Edges: inner triangle {0,1},{1,2},{2,0} + outer edge {3,4}, all x* = 1/2, f(V) = 2, B_0=B_1=B_2 = 1!
    edges_sl2_res = [
        frozenset({0, 1}), frozenset({1, 2}), frozenset({2, 0}), frozenset({3, 4}),
    ]
    x_sl2_res = [Fraction(1, 2)] * 4
    lam_sl2_res = [frozenset({0, 1, 2, 3, 4})]
    w_sl2_res = [0, 1, 2]
    drop2_res = verify_singh_lau_token_charging(2, edges_sl2_res, lam_sl2_res, w_sl2_res, x_sl2_res)
    assert drop2_res == [0, 1, 2]  # Each has deg=2 <= B_v_res + 1 = 2!

    # B4.4: End-to-end Singh-Lau (2007) Iterative Rounding on the 6-vertex Net Graph + outer triangle!
    # Strict integrality gap: LP_OPT = 1/2 (strictly fractional!), while every integral deg<=2 tree has cost >= 1!
    # Singh-Lau genuinely triggers fractional constraint-dropping and outputs a cost-0 spanning tree with deg <= 2 + 1!
    edges_net = [
        (0, 1), (1, 2), (2, 0),
        (0, 3), (1, 4), (2, 5),
        (3, 4), (4, 5), (5, 3),
    ]
    costs_net = [0, 0, 0, 0, 0, 0, 1, 1, 1]
    bounds_net = {0: 2, 1: 2, 2: 2, 3: 2, 4: 2, 5: 2}
    sl_tree, sl_cost, sl_lp = singh_lau_iterative_bdst(6, edges_net, costs_net, bounds_net)
    assert sl_lp == Fraction(1, 2) and sl_cost == Fraction(0) and sl_cost <= sl_lp
    assert max(sum(1 for eid in sl_tree if v in edges_net[eid]) for v in range(6)) == 3

    # B4.5: Generalized r = 3 Singh-Lau Additive-+2 Token-Charging (Tuza 3-uniform bridge!)
    # Exact rank-7 basis: 7 3-uniform hyperedges, |L|=1, |W|=6,
    # where deg(0)=deg(1)=deg(2)=deg(3)=4 > B_v+2=3, and vertices 4, 5 have deg=2 <= B_v+2=3!
    h3_edges = [
        frozenset({0, 1, 2}), frozenset({0, 1, 3}),
        frozenset({0, 2, 3}), frozenset({1, 2, 3}),
        frozenset({0, 1, 4}), frozenset({2, 3, 5}),
        frozenset({4, 5, 6}),
    ]
    h3_x = [
        Fraction(1, 4), Fraction(1, 4), Fraction(1, 4), Fraction(1, 4),
        Fraction(1, 4), Fraction(1, 4), Fraction(3, 4),
    ]
    h3_lam = [frozenset({0, 1, 2, 3})]
    h3_w = [0, 1, 2, 3, 4, 5]
    drop3 = verify_singh_lau_token_charging(3, h3_edges, h3_lam, h3_w, h3_x)
    assert drop3 == [4, 5]

    # B4.6: Laminar Directed-Cut Integrality (Woodall bridge) via directed token rule (x*, 1 - x*):
    dir_arcs = [(0, 1), (1, 2), (2, 0), (0, 3), (3, 2)]
    dir_lam = [frozenset({0}), frozenset({0, 1}), frozenset({0, 1, 3}), frozenset({3})]
    d_rows = [
        [Fraction(1) if (u in s and v not in s) else Fraction(0) for (u, v) in dir_arcs]
        for s in dir_lam
    ]
    for cols in itertools.combinations(range(len(dir_arcs)), len(dir_lam)):
        sub = [[d_rows[r][c] for c in cols] for r in range(len(dir_lam))]
        if matrix_rank(sub, len(dir_lam)) == len(dir_lam):
            aug = [sub[r] + [Fraction(1)] for r in range(len(dir_lam))]
            mat = [list(row) for row in aug]
            k = len(dir_lam)
            for c in range(k):
                piv = next(i for i in range(c, k) if mat[i][c] != 0)
                mat[c], mat[piv] = mat[piv], mat[c]
                inv_pv = frac_div(Fraction(1), mat[c][c])
                mat[c] = [v * inv_pv for v in mat[c]]
                for i in range(k):
                    if i != c and mat[i][c] != 0:
                        fac = mat[i][c]
                        mat[i] = [mat[i][j] - fac * mat[c][j] for j in range(k + 1)]
            for r in range(k):
                assert mat[r][k].denominator == 1  # Strictly integral!

    print("  [PASS] B1 (Basic-solution sparsity & row-basis double counting)")
    print("  [PASS] B2 (Exhaustive laminar bound |L|<=2|U|-c(L)<=2|V|-1 for n=1..4 & binary tree n=16)")
    print(f"  [PASS] B3 (Jain 1/2-Theorem token identity + exact iterative rounding: int={int_c} <= 2*LP={2*lp_c})")
    print(f"  [PASS] B4 (Singh-Lau r=2 +1 BDST cost={sl_cost}<=LP={sl_lp}, sharp deg-3 witness, r=3 +2, directed laminar TU)")


# =============================================================================
# Section C: Negatively-Correlated Pipage / Pair-Swap Rounding (ES, NL, Tuza)
# =============================================================================

def pipage_deterministic(x0, blocks, potential_fn, maximize=False):
    """Exact deterministic pair-swap (pipage) rounding on a partition polytope.

    If maximize=False, requires potential_fn to be pair-CONCAVE along e_u - e_v
    (guarantees potential(chi) <= potential(x0)).
    If maximize=True, requires potential_fn to be pair-CONVEX along e_u - e_v
    (guarantees potential(chi) >= potential(x0)).
    """
    x = [Fraction(v) for v in x0]
    for blk in blocks:
        s = sum((x[v] for v in blk), Fraction(0))
        assert s.denominator == 1
    init_val = potential_fn(x)

    steps = 0
    while True:
        pair = None
        for blk in blocks:
            fracs = [v for v in blk if Fraction(0) < x[v] < Fraction(1)]
            if len(fracs) >= 2:
                pair = (fracs[0], fracs[1])
                break
            assert len(fracs) == 0  # Integral block sum forbids singleton fractional var!
        if pair is None:
            break
        steps += 1
        u, v = pair
        t_plus = min(Fraction(1) - x[u], x[v])
        t_minus = min(x[u], Fraction(1) - x[v])
        assert t_plus > 0 and t_minus > 0

        x_plus = list(x)
        x_plus[u] += t_plus
        x_plus[v] -= t_plus

        x_minus = list(x)
        x_minus[u] -= t_minus
        x_minus[v] += t_minus

        val_cur = potential_fn(x)
        val_plus = potential_fn(x_plus)
        val_minus = potential_fn(x_minus)

        # Verify exact weighted convexity/concavity inequality!
        lhs = t_minus * val_plus + t_plus * val_minus
        rhs = (t_plus + t_minus) * val_cur
        if maximize:
            assert lhs >= rhs
            x = x_plus if val_plus >= val_minus else x_minus
            assert potential_fn(x) >= val_cur
        else:
            assert lhs <= rhs
            x = x_plus if val_plus <= val_minus else x_minus
            assert potential_fn(x) <= val_cur

    chi = [int(v) for v in x]
    assert all(v in (0, 1) for v in chi)
    for blk in blocks:
        assert sum(chi[v] for v in blk) == int(sum((Fraction(x0[v]) for v in blk), Fraction(0)))
    final_val = potential_fn([Fraction(v) for v in chi])
    if maximize:
        assert final_val >= init_val
    else:
        assert final_val <= init_val
    return chi, init_val, final_val, steps


def pipage_randomized_dist(x0, blocks):
    """Exact rational full-support distribution of randomized pair-swap rounding.
    Returns dict[tuple[int, ...], Fraction] with sum == 1.
    """
    init_state = tuple(Fraction(v) for v in x0)
    dist = {init_state: Fraction(1)}

    while True:
        next_dist = {}
        changed = False
        for state, prob in dist.items():
            pair = None
            for blk in blocks:
                fracs = [v for v in blk if Fraction(0) < state[v] < Fraction(1)]
                if len(fracs) >= 2:
                    pair = (fracs[0], fracs[1])
                    break
            if pair is None:
                next_dist[state] = next_dist.get(state, Fraction(0)) + prob
                continue
            changed = True
            u, v = pair
            t_plus = min(Fraction(1) - state[u], state[v])
            t_minus = min(state[u], Fraction(1) - state[v])
            p_plus = frac_div(t_minus, t_plus + t_minus)
            p_minus = frac_div(t_plus, t_plus + t_minus)
            assert p_plus + p_minus == Fraction(1)

            s_plus = list(state)
            s_plus[u] += t_plus
            s_plus[v] -= t_plus
            ts_plus = tuple(s_plus)

            s_minus = list(state)
            s_minus[u] -= t_minus
            s_minus[v] += t_minus
            ts_minus = tuple(s_minus)

            next_dist[ts_plus] = next_dist.get(ts_plus, Fraction(0)) + prob * p_plus
            next_dist[ts_minus] = next_dist.get(ts_minus, Fraction(0)) + prob * p_minus

        dist = next_dist
        if not changed:
            break

    int_dist = {}
    for state, prob in dist.items():
        chi = tuple(int(v) for v in state)
        assert all(v in (0, 1) for v in chi)
        int_dist[chi] = int_dist.get(chi, Fraction(0)) + prob
    assert sum(int_dist.values(), Fraction(0)) == Fraction(1)
    return int_dist


def pipage_bipartite_cycle_round(left_n, right_n, edges, x0, cost_fn):
    """Exact deterministic bipartite even-cycle pipage rounding preserving ALL vertex degrees."""
    m = len(edges)
    x = [Fraction(v) for v in x0]
    init_l_deg = [sum((x[i] for i, (u, _) in enumerate(edges) if u == l), Fraction(0)) for l in range(left_n)]
    init_r_deg = [sum((x[i] for i, (_, w) in enumerate(edges) if w == r), Fraction(0)) for r in range(right_n)]
    assert all(d.denominator == 1 for d in init_l_deg + init_r_deg)
    init_val = cost_fn(x)

    while True:
        frac_edges = [i for i in range(m) if Fraction(0) < x[i] < Fraction(1)]
        if not frac_edges:
            break
        # Every vertex in fractional subgraph has degree 0 or >= 2 -> even cycle guaranteed!
        adj = {}
        for i in frac_edges:
            u, w = edges[i]
            lu = ("L", u)
            rw = ("R", w)
            adj.setdefault(lu, []).append((rw, i))
            adj.setdefault(rw, []).append((lu, i))
        # Find a simple cycle via DFS
        cycle_edges = None
        visited = {}
        for start in adj:
            if start in visited:
                continue
            parent_edge = {start: None}
            parent_node = {start: None}
            depth = {start: 0}
            stack = [start]
            while stack and cycle_edges is None:
                cur = stack.pop()
                for nxt, eid in adj[cur]:
                    if eid == parent_edge[cur]:
                        continue
                    if nxt in depth:
                        # Found cycle between cur and nxt!
                        # Walk back to LCA
                        path_a = []
                        a = cur
                        b = nxt
                        path_b = []
                        while depth[a] > depth[b]:
                            path_a.append(parent_edge[a])
                            a = parent_node[a]
                        while depth[b] > depth[a]:
                            path_b.append(parent_edge[b])
                            b = parent_node[b]
                        while a != b:
                            path_a.append(parent_edge[a])
                            a = parent_node[a]
                            path_b.append(parent_edge[b])
                            b = parent_node[b]
                        cycle_edges = [eid] + path_a + list(reversed(path_b))
                        break
                    else:
                        depth[nxt] = depth[cur] + 1
                        parent_node[nxt] = cur
                        parent_edge[nxt] = eid
                        stack.append(nxt)
            if cycle_edges is not None:
                break
        assert cycle_edges is not None and len(cycle_edges) % 2 == 0

        # Alternating +1, -1 along cycle_edges
        even_e = cycle_edges[0::2]
        odd_e = cycle_edges[1::2]
        t_plus = min([Fraction(1) - x[i] for i in even_e] + [x[i] for i in odd_e])
        t_minus = min([x[i] for i in even_e] + [Fraction(1) - x[i] for i in odd_e])
        assert t_plus > 0 and t_minus > 0

        x_plus = list(x)
        x_minus = list(x)
        for i in even_e:
            x_plus[i] += t_plus
            x_minus[i] -= t_minus
        for i in odd_e:
            x_plus[i] -= t_plus
            x_minus[i] += t_minus

        x = x_plus if cost_fn(x_plus) <= cost_fn(x_minus) else x_minus

    chi = [int(v) for v in x]
    assert all(v in (0, 1) for v in chi)
    for l in range(left_n):
        assert sum(chi[i] for i, (u, _) in enumerate(edges) if u == l) == int(init_l_deg[l])
    for r in range(right_n):
        assert sum(chi[i] for i, (_, w) in enumerate(edges) if w == r) == int(init_r_deg[r])
    assert cost_fn([Fraction(v) for v in chi]) <= init_val
    return chi


def verify_suite_c():
    print("=== Suite C: Negatively-Correlated Pipage / Pair-Swap Rounding ===")

    # C1: Exact quadratic identity check
    for a, b, c, tp, tm in [
        (Fraction(2, 3), Fraction(-1, 5), Fraction(-3, 7), Fraction(1, 4), Fraction(2, 5)),
        (Fraction(0), Fraction(1), Fraction(5, 2), Fraction(1, 3), Fraction(1, 2)),
    ]:
        q = lambda t: a + b * t + c * t * t
        lhs = tm * q(tp) + tp * q(-tm) - (tp + tm) * q(Fraction(0))
        rhs = c * tp * tm * (tp + tm)
        assert lhs == rhs

    # C2: Deterministic pipage on partition polytopes for all 4 potential classes:
    # (1) Tuza triangle-miss potential on K_5 (10 edges, 10 triangles), budget 4 edges (2 per block of 5)
    k5_edges = list(itertools.combinations(range(5), 2))
    k5_eidx = {e: idx for idx, e in enumerate(k5_edges)}
    k5_tris = [
        (k5_eidx[(a, b)], k5_eidx[(b, c)], k5_eidx[(a, c)])
        for a, b, c in itertools.combinations(range(5), 3)
    ]
    blocks_k5 = [list(range(0, 5)), list(range(5, 10))]
    x0_k5 = [Fraction(2, 5)] * 10

    def tri_miss(x):
        tot = Fraction(0)
        for e1, e2, e3 in k5_tris:
            tot += (Fraction(1) - x[e1]) * (Fraction(1) - x[e2]) * (Fraction(1) - x[e3])
        return tot

    chi_t, init_t, fin_t, _ = pipage_deterministic(x0_k5, blocks_k5, tri_miss, maximize=False)
    assert fin_t <= init_t and sum(chi_t) == 4
    # In fact K_5 has tau(K_5) = 4, and miss <= 10*(3/5)^3 = 216/125 < 2 -> at most 1 missed triangle!
    assert fin_t <= Fraction(2)

    # (2) Submodular coverage maximization (convex direction!)
    def tri_cov(x):
        return Fraction(len(k5_tris)) - tri_miss(x)

    chi_cov, init_cov, fin_cov, _ = pipage_deterministic(x0_k5, blocks_k5, tri_cov, maximize=True)
    assert fin_cov >= init_cov

    # (3) NL balanced monochromatic cycle potential on 8-vertex oriented graph (directed 4-cycles)
    nl_cycles = [
        (0, 1, 2, 3), (2, 3, 4, 5), (4, 5, 6, 7), (6, 7, 0, 1),
        (0, 2, 4, 6), (1, 3, 5, 7),
    ]
    blocks_nl = [list(range(8))]
    x0_nl = [Fraction(1, 2)] * 8

    def mono_pot(x):
        tot = Fraction(0)
        for cyc in nl_cycles:
            p1 = Fraction(1)
            p0 = Fraction(1)
            for v in cyc:
                p1 *= x[v]
                p0 *= (Fraction(1) - x[v])
            tot += p1 + p0
        return tot

    chi_nl, init_nl, fin_nl, _ = pipage_deterministic(x0_nl, blocks_nl, mono_pot, maximize=False)
    assert sum(chi_nl) == 4  # Exact 4-4 balanced bipartition!
    assert fin_nl == Fraction(0)  # Strictly < 6*(2/16) = 3/4 < 1 -> ZERO monochromatic cycles!

    # (4) ES pairwise-conflict quadratic minimization (independent/sparse set extraction)
    # 6-vertex cycle graph, choose 3 vertices minimizing internal edges -> 0 internal edges!
    c6_edges = [(i, (i + 1) % 6) for i in range(6)]
    x0_c6 = [Fraction(1, 2)] * 6
    blocks_c6 = [list(range(6))]
    quad_edges = lambda x: sum((x[u] * x[v] for u, v in c6_edges), Fraction(0))
    chi_ind, init_ind, fin_ind, _ = pipage_deterministic(x0_c6, blocks_c6, quad_edges, maximize=False)
    assert sum(chi_ind) == 3 and fin_ind <= init_ind  # init = 3/2 -> fin <= 1 (actually 0 or 1)

    # C3: Exact Bipartite Even-Cycle Pipage Rounding (doubly stochastic 3x3 -> exact permutation!)
    bip_edges = [(i, j) for i in range(3) for j in range(3)]
    x0_bip = [
        Fraction(1, 2), Fraction(1, 3), Fraction(1, 6),
        Fraction(1, 6), Fraction(1, 2), Fraction(1, 3),
        Fraction(1, 3), Fraction(1, 6), Fraction(1, 2),
    ]
    w_bip = [Fraction(1 + (i * 2 + j) % 5) for i in range(3) for j in range(3)]
    chi_bip = pipage_bipartite_cycle_round(3, 3, bip_edges, x0_bip, lambda x: dot_vec(w_bip, x))
    assert sum(chi_bip) == 3

    # C4: Exact Randomized Pipage Full Distribution — Exhaustive Negative Cylinder Dependence & MGF Domination!
    # 6 vertices in 2 blocks: B0 = {0,1,2} (sum=1), B1 = {3,4,5} (sum=2)
    x0_rand = [
        Fraction(1, 2), Fraction(1, 3), Fraction(1, 6),
        Fraction(3, 4), Fraction(2, 3), Fraction(7, 12),
    ]
    blocks_rand = [[0, 1, 2], [3, 4, 5]]
    dist = pipage_randomized_dist(x0_rand, blocks_rand)

    # (a) Exact marginals
    for v in range(6):
        marg = sum((prob for chi, prob in dist.items() if chi[v] == 1), Fraction(0))
        assert marg == x0_rand[v]

    # (b) Exact negative cylinder dependence on ALL 2^6 = 64 subsets S (BOTH upper AND lower tails!)
    strict_upper_count = 0
    strict_lower_count = 0
    for r in range(7):
        for subset in itertools.combinations(range(6), r):
            p_all1 = sum((prob for chi, prob in dist.items() if all(chi[v] == 1 for v in subset)), Fraction(0))
            p_all0 = sum((prob for chi, prob in dist.items() if all(chi[v] == 0 for v in subset)), Fraction(0))
            ind_1 = Fraction(1)
            ind_0 = Fraction(1)
            for v in subset:
                ind_1 *= x0_rand[v]
                ind_0 *= (Fraction(1) - x0_rand[v])
            assert p_all1 <= ind_1
            assert p_all0 <= ind_0
            if p_all1 < ind_1:
                strict_upper_count += 1
            if p_all0 < ind_0:
                strict_lower_count += 1
    assert strict_upper_count > 0 and strict_lower_count > 0

    # (c) Pure-polynomial MGF domination for BOTH positive and negative uniform-sign z vectors!
    for z_vec in [
        [Fraction(1, 2), Fraction(1, 3), Fraction(1, 4), Fraction(2, 3), Fraction(1, 5), Fraction(3, 4)],
        [Fraction(-1, 2), Fraction(-1, 3), Fraction(-1, 4), Fraction(-1, 5), Fraction(-2, 5), Fraction(-1, 6)],
    ]:
        e_mgf = Fraction(0)
        for chi, prob in dist.items():
            prod = Fraction(1)
            for v in range(6):
                prod *= (Fraction(1) + z_vec[v] * Fraction(chi[v]))
            e_mgf += prob * prod
        ind_mgf = Fraction(1)
        for v in range(6):
            ind_mgf *= (Fraction(1) + z_vec[v] * x0_rand[v])
        assert e_mgf <= ind_mgf

    print(
        f"  [PASS] C1-C3 (Pipage deterministic: Tuza K5 miss {init_t}->{fin_t}, NL mono {init_nl}->{fin_nl}, bip cycle exact)"
    )
    print(
        f"  [PASS] C4 (Randomized Pipage: |supp|={len(dist)}, ALL 64 subsets neg-dep, strict={strict_upper_count}/{strict_lower_count}, poly-MGF PASS)"
    )


# =============================================================================
# Section D: Depth-L Hypergraph Augmentation — Exact All-r, All-L Hurkens-Schrijver
# =============================================================================

def hurkens_schrijver_rho(r, p):
    """Exact Hurkens-Schrijver (1989) packing ratio rho(r, p) for r >= 3, p = L + 1 >= 1."""
    assert r >= 3 and p >= 1
    if p % 2 == 1:
        k = (p + 1) // 2
        num = r * ((r - 1) ** k) - r
        den = 2 * ((r - 1) ** k) - r
    else:
        k = p // 2
        num = r * ((r - 1) ** k) - 2
        den = 2 * ((r - 1) ** k) - 2
    return Fraction(num, den)


def verify_hs_layer_weights(r, p):
    """Verify EVERY algebraic inequality in our elementary layer-weight proof of Hurkens-Schrijver."""
    rho = hurkens_schrijver_rho(r, p)
    if p == 1:
        assert rho == Fraction(r)
        return rho

    if p % 2 == 0:
        k = p // 2
        # Weights c_0 .. c_{k-1}, c_W
        c = []
        for j in range(k):
            num = (r - 1) ** k - (r - 1) ** (k - 1 - j)
            den = 2 * ((r - 1) ** k - 1)
            c.append(Fraction(num, den))
        c_w = Fraction(1, 2)
        assert c[k - 1] == Fraction(1, 2)
        if k >= 2:
            # Layer equations
            assert Fraction(1) + Fraction(r - 1) * c[0] == rho
            for j in range(1, k - 1):
                assert Fraction(1) - c[j - 1] + Fraction(r - 1) * c[j] == rho
            assert Fraction(1) - c[k - 2] + Fraction(r - 1) * c[k - 1] == rho
        else:
            assert Fraction(1) + Fraction(r - 1) * c[0] == rho
        assert Fraction(r) * c_w < rho
        # Forest-Hall bound c_j >= (j + 1) / p
        for j in range(k):
            assert c[j] >= Fraction(j + 1, p)
        # Hybrid W + 2*U bound
        assert c[0] > Fraction(1, 4)
        assert c_w + Fraction(2) * c[0] > Fraction(1)
    else:
        k = (p + 1) // 2
        # k >= 2; layers U_0 .. U_{k-2}, W
        c = []
        for j in range(k - 1):
            num = (r - 1) ** k - (r - 1) ** (k - 1 - j)
            den = 2 * ((r - 1) ** k) - r
            c.append(Fraction(num, den))
        c_w = frac_div(rho, Fraction(r))
        assert c_w > Fraction(1, 2)
        assert c[k - 2] + c_w == Fraction(1)
        assert Fraction(1) + Fraction(r - 1) * c[0] == rho
        for j in range(1, k - 1):
            assert Fraction(1) - c[j - 1] + Fraction(r - 1) * c[j] == rho
        assert Fraction(r) * c_w == rho
        for j in range(k - 1):
            assert c[j] >= Fraction(j + 1, p)
        assert c[0] > Fraction(1, 4)
        assert c_w + Fraction(2) * c[0] > Fraction(1)
    return rho


def verify_bipartite_p_hall_and_realize_hypergraph(r, p, num_b, a_nbrs):
    """Certify a bipartite conflict graph G = (A, B) satisfies:
      1. deg_G(b) <= r for all b in B,
      2. |N_G(X)| >= |X| for ALL X subseteq A with |X| <= p (exhaustive!),
      3. |A| / |B| == rho(r, p) EXACTLY,
      4. Constructs an EXPLICIT r-uniform hypergraph H with packings M (size |B|)
         and M* (size |A|) realizing G as their conflict graph, and verifies
         M is (p - 1)-locally optimal in H!
    """
    num_a = len(a_nbrs)
    b_deg = [0] * num_b
    for nbrs in a_nbrs:
        assert 1 <= len(nbrs) <= r
        for b in nbrs:
            b_deg[b] += 1
    assert all(d <= r for d in b_deg)

    # Exhaustive p-Hall certification!
    for sz in range(1, p + 1):
        for comb in itertools.combinations(range(num_a), sz):
            nb = set()
            for a in comb:
                nb.update(a_nbrs[a])
            assert len(nb) >= sz, f"Hall failed at r={r}, p={p}, comb={comb}"

    ratio = Fraction(num_a, num_b)
    assert ratio == hurkens_schrijver_rho(r, p)

    # Realize as an EXPLICIT r-uniform hypergraph H = M union M*!
    # Allocate one shared vertex v_{a,b} for each edge (a, b) of G, plus private padding
    # vertices so every hyperedge in M and M* has EXACT cardinality r!
    next_v = 0
    m_edges = [set() for _ in range(num_b)]
    mstar_edges = [set() for _ in range(num_a)]
    for a, nbrs in enumerate(a_nbrs):
        for b in nbrs:
            v = next_v
            next_v += 1
            m_edges[b].add(v)
            mstar_edges[a].add(v)
    for b in range(num_b):
        while len(m_edges[b]) < r:
            m_edges[b].add(next_v)
            next_v += 1
    for a in range(num_a):
        while len(mstar_edges[a]) < r:
            mstar_edges[a].add(next_v)
            next_v += 1

    # Verify r-uniformity, pairwise disjointness of M and M*, and exact conflict graph!
    assert all(len(e) == r for e in m_edges)
    assert all(len(e) == r for e in mstar_edges)
    for i in range(num_b):
        for j in range(i + 1, num_b):
            assert m_edges[i].isdisjoint(m_edges[j])
    for i in range(num_a):
        for j in range(i + 1, num_a):
            assert mstar_edges[i].isdisjoint(mstar_edges[j])
    for a in range(num_a):
        hits = {b for b in range(num_b) if not mstar_edges[a].isdisjoint(m_edges[b])}
        assert hits == set(a_nbrs[a])
    return ratio


def local_search_packing(hyperedges, max_swap_L):
    """Exact L-local-search packing algorithm: repeats t-for-(t+1) swaps for 0 <= t <= L."""
    m = len(hyperedges)
    edge_sets = [frozenset(e) for e in hyperedges]
    packing = []  # indices into edge_sets

    while True:
        improved = False
        pack_set = set(packing)
        outside = [i for i in range(m) if i not in pack_set]
        # Try t = 0, 1, ..., max_swap_L (replacing t edges of packing with t+1 disjoint outside edges)
        for t in range(max_swap_L + 1):
            target_add = t + 1
            if len(outside) < target_add:
                break
            # Backtracking search for target_add pairwise disjoint outside edges hitting <= t packing edges
            found = None

            def search(start_idx, chosen, union_v, hit_pack):
                nonlocal found
                if found is not None:
                    return
                if len(chosen) == target_add:
                    if len(hit_pack) < target_add:
                        found = (list(chosen), set(hit_pack))
                    return
                need = target_add - len(chosen)
                for idx in range(start_idx, len(outside) - need + 1):
                    cand = outside[idx]
                    ev = edge_sets[cand]
                    if not ev.isdisjoint(union_v):
                        continue
                    new_hits = set(hit_pack)
                    for pe in packing:
                        if not ev.isdisjoint(edge_sets[pe]):
                            new_hits.add(pe)
                    if len(new_hits) >= target_add:
                        continue
                    search(idx + 1, chosen + [cand], union_v | ev, new_hits)
                    if found is not None:
                        return

            search(0, [], set(), set())
            if found is not None:
                add_list, rem_set = found
                packing = [pe for pe in packing if pe not in rem_set] + add_list
                improved = True
                break
        if not improved:
            break
    return packing


def exact_max_packing_size(hyperedges):
    """Exact maximum packing size nu(H) by backtracking with upper-bound pruning."""
    edge_sets = [frozenset(e) for e in hyperedges]
    m = len(edge_sets)
    best = 0

    def dfs(idx, cur_sz, used_v):
        nonlocal best
        if cur_sz > best:
            best = cur_sz
        if cur_sz + (m - idx) <= best:
            return
        for i in range(idx, m):
            if edge_sets[i].isdisjoint(used_v):
                dfs(i + 1, cur_sz + 1, used_v | edge_sets[i])

    dfs(0, 0, set())
    return best


def verify_suite_d():
    print("=== Suite D: Depth-L Hypergraph Augmentation (All-r, All-L Hurkens-Schrijver) ===")

    # D1: Exhaustive algebraic verification of our layer-weight proof for r=3..7, p=1..12
    table_r3 = []
    for r in range(3, 8):
        for p in range(1, 13):
            rho = verify_hs_layer_weights(r, p)
            if r == 3 and p <= 8:
                table_r3.append(rho)
    assert table_r3 == [
        Fraction(3, 1),
        Fraction(2, 1),
        Fraction(9, 5),
        Fraction(5, 3),
        Fraction(21, 13),
        Fraction(11, 7),
        Fraction(45, 29),
        Fraction(23, 15),
    ]
    assert [hurkens_schrijver_rho(4, p) for p in range(1, 7)] == [
        Fraction(4, 1),
        Fraction(5, 2),
        Fraction(16, 7),
        Fraction(17, 8),
        Fraction(52, 25),
        Fraction(53, 26),
    ]

    # D2: Explicit sharpness witnesses (bipartite conflict graphs + explicit r-uniform hypergraphs!)
    # (r=3, p=1): |B|=1, |A|=3 -> 3/1
    w_3_1 = verify_bipartite_p_hall_and_realize_hypergraph(3, 1, 1, [{0}, {0}, {0}])
    # (r=3, p=2): |B|=2, |A|=4 -> 2/1
    w_3_2 = verify_bipartite_p_hall_and_realize_hypergraph(3, 2, 2, [{0}, {1}, {0, 1}, {0, 1}])
    # (r=3, p=3): K_{3,2} + 3 leaves: |B|=5 (U={0,1,2}, W={3,4}), |A|=9 -> 9/5
    w_3_3 = verify_bipartite_p_hall_and_realize_hypergraph(
        3, 3, 5,
        [{0}, {1}, {2}, {0, 3}, {0, 4}, {1, 3}, {1, 4}, {2, 3}, {2, 4}],
    )
    # (r=3, p=4): 2 roots {0,1} + 4 children {2,3,4,5} + 4-cycle on children: |B|=6, |A|=10 -> 5/3
    w_3_4 = verify_bipartite_p_hall_and_realize_hypergraph(
        3, 4, 6,
        [
            {0}, {1},
            {0, 2}, {0, 3}, {1, 4}, {1, 5},
            {2, 4}, {4, 3}, {3, 5}, {5, 2},
        ],
    )
    # (r=3, p=5): 3 roots {0,1,2} + 6 children {3,4, 5,6, 7,8} + 4 W-vertices {9,10,11,12}
    # connected via even-weight parity code {000, 011, 101, 110}: |B|=13, |A|=21 -> 21/13!
    edges_3_5 = [
        {0}, {1}, {2},
        {0, 3}, {0, 4}, {1, 5}, {1, 6}, {2, 7}, {2, 8},
        # w=9 -> (3, 5, 7) [000]
        {3, 9}, {5, 9}, {7, 9},
        # w=10 -> (3, 6, 8) [011]
        {3, 10}, {6, 10}, {8, 10},
        # w=11 -> (4, 5, 8) [101]
        {4, 11}, {5, 11}, {8, 11},
        # w=12 -> (4, 6, 7) [110]
        {4, 12}, {6, 12}, {7, 12},
    ]
    w_3_5 = verify_bipartite_p_hall_and_realize_hypergraph(3, 5, 13, edges_3_5)

    # (r=4, p=2): |B|=2, |A|=5 -> 5/2
    w_4_2 = verify_bipartite_p_hall_and_realize_hypergraph(
        4, 2, 2, [{0}, {1}, {0, 1}, {0, 1}, {0, 1}]
    )
    # (r=4, p=3): K_{4,3} + 4 leaves: |B|=7 (U={0,1,2,3}, W={4,5,6}), |A|=16 -> 16/7
    edges_4_3 = [{0}, {1}, {2}, {3}] + [{u, w} for u in range(4) for w in (4, 5, 6)]
    w_4_3 = verify_bipartite_p_hall_and_realize_hypergraph(4, 3, 7, edges_4_3)

    # D3: Cross-target local search execution on Tuza (3-uniform edge-disjoint triangles)
    # and BT (vertex-disjoint directed <=3-cycles / <=4-cycles)!
    # (1) Tuza: K_6 undirected triangles (15 edges, 20 triangles, nu(K_6) = 4!)
    k6_edges = list(itertools.combinations(range(6), 2))
    k6_eidx = {e: idx for idx, e in enumerate(k6_edges)}
    k6_tris = [
        {k6_eidx[(a, b)], k6_eidx[(b, c)], k6_eidx[(a, c)]}
        for a, b, c in itertools.combinations(range(6), 3)
    ]
    nu_k6 = exact_max_packing_size(k6_tris)
    assert nu_k6 == 4
    for L in (0, 1, 2):
        pack = local_search_packing(k6_tris, L)
        assert Fraction(nu_k6, len(pack)) <= hurkens_schrijver_rho(3, L + 1)

    # (2) Tuza oriented: regular 5-tournament K5^reg (10 arcs, 5 directed triangles, nu = 2)
    # plus 7-vertex Paley/circulant tournament QR_7 (21 arcs, 14 directed triangles!)
    # QR_7: arc i -> j iff (j - i) % 7 in {1, 2, 4}
    qr7_arcs = [(i, j) for i in range(7) for j in range(7) if (j - i) % 7 in (1, 2, 4)]
    qr7_aidx = {a: idx for idx, a in enumerate(qr7_arcs)}
    qr7_tris = []
    for a in range(7):
        for b in range(a + 1, 7):
            for c in range(b + 1, 7):
                if (a, b) in qr7_aidx and (b, c) in qr7_aidx and (c, a) in qr7_aidx:
                    qr7_tris.append({qr7_aidx[(a, b)], qr7_aidx[(b, c)], qr7_aidx[(c, a)]})
                elif (a, c) in qr7_aidx and (c, b) in qr7_aidx and (b, a) in qr7_aidx:
                    qr7_tris.append({qr7_aidx[(a, c)], qr7_aidx[(c, b)], qr7_aidx[(b, a)]})
    assert len(qr7_tris) == 14
    nu_qr7 = exact_max_packing_size(qr7_tris)
    assert nu_qr7 == 7  # Steiner triple system STS(7) = Fano decomposition of QR_7 into 7 edge-disjoint directed C3s!
    pack_qr7_l1 = local_search_packing(qr7_tris, 1)
    assert Fraction(nu_qr7, len(pack_qr7_l1)) <= hurkens_schrijver_rho(3, 2)
    # Verify 1-locally-optimal private-competitor arc uniqueness (OrientedPackingDrops bridge!):
    # For every I in pack_qr7_l1, all private competitors (triangles hitting ONLY I among pack_qr7_l1)
    # must pairwise share an arc with each other (since no 1-for-2 swap exists)!
    for idx_i, ti_idx in enumerate(pack_qr7_l1):
        ti = qr7_tris[ti_idx]
        priv_comps = []
        for t_idx, t in enumerate(qr7_tris):
            if t_idx in pack_qr7_l1:
                continue
            hits = [pj for pj in pack_qr7_l1 if not t.isdisjoint(qr7_tris[pj])]
            if hits == [ti_idx]:
                priv_comps.append(t)
        for p1, p2 in itertools.combinations(priv_comps, 2):
            assert not p1.isdisjoint(p2)  # Certified by L=1 local optimality!

    # (3) BT bridge: vertex-disjoint directed <=3-cycles in QR_7 (r = 3) and <=4-cycles in 8-vertex circulant (r = 4)!
    qr7_vtris = []
    for a in range(7):
        for b in range(a + 1, 7):
            for c in range(b + 1, 7):
                if (
                    ((a, b) in qr7_aidx and (b, c) in qr7_aidx and (c, a) in qr7_aidx)
                    or ((a, c) in qr7_aidx and (c, b) in qr7_aidx and (b, a) in qr7_aidx)
                ):
                    qr7_vtris.append({a, b, c})
    nu_bt = exact_max_packing_size(qr7_vtris)
    assert nu_bt == 2
    pack_bt = local_search_packing(qr7_vtris, 1)
    assert Fraction(nu_bt, len(pack_bt)) <= hurkens_schrijver_rho(3, 2)

    # BT r=4: directed <=4-cycles in 8-vertex circulant digraph (i -> i+1, i -> i+2 mod 8)
    bt8_arcs = {(i, (i + s) % 8) for i in range(8) for s in (1, 2)}
    bt8_cycs = []
    seen_vsets = set()
    for length in (3, 4):
        for perm in itertools.permutations(range(8), length):
            if perm[0] != min(perm):
                continue
            if all((perm[i], perm[(i + 1) % length]) in bt8_arcs for i in range(length)):
                vs = frozenset(perm)
                if vs not in seen_vsets:
                    seen_vsets.add(vs)
                    bt8_cycs.append(vs)
    nu_bt4 = exact_max_packing_size(bt8_cycs)
    assert nu_bt4 == 2
    for L in (0, 1, 2):
        pk4 = local_search_packing(bt8_cycs, L)
        assert Fraction(nu_bt4, len(pk4)) <= hurkens_schrijver_rho(4, L + 1)

    # (4) Direct execution of our BFS Layer-Weight proof on a mixed A1 union A2 union A3 p-Hall graph (r=3, p=4)!
    # Take the sharp (r=3, p=4) graph (|B|=6, |A|=10) and test BOTH it AND a mixed graph containing a deg-3 vertex in A!
    # Mixed graph (r=3, p=4): |B|=7, U0={0,1}, U1={2,3,4,5}, W={6};
    # A1: {0}, {1}; T (A2): {0,2},{0,3},{1,4},{1,5}; R_2: {2,4},{3,5}; R_3 (degree 3 in A!): {2,5,6}, {3,4,6} (deg(6)=2 <= 3!)
    mix_b = 7
    mix_a = [
        {0}, {1},
        {0, 2}, {0, 3}, {1, 4}, {1, 5},
        {2, 4}, {3, 5},
        {2, 5, 6}, {3, 4, 6},
    ]
    # Verify p=4 Hall exhaustively and run our explicit BFS layer-weight proof!
    for sz in range(1, 5):
        for comb in itertools.combinations(range(len(mix_a)), sz):
            nb = set().union(*(mix_a[a] for a in comb))
            assert len(nb) >= sz
    # Compute BFS layers U_0, U_1, W in H_2 = (B, A_2)
    a1_idx = [i for i, nb in enumerate(mix_a) if len(nb) == 1]
    a2_idx = [i for i, nb in enumerate(mix_a) if len(nb) == 2]
    u0 = {next(iter(mix_a[i])) for i in a1_idx}
    adj_h2 = {b: [] for b in range(mix_b)}
    for i in a2_idx:
        x_b, y_b = tuple(mix_a[i])
        adj_h2[x_b].append((y_b, i))
        adj_h2[y_b].append((x_b, i))
    dist = {b: 0 for b in u0}
    q = deque(sorted(u0))
    while q:
        cur = q.popleft()
        if dist[cur] >= 1:  # s = k - 1 = 1 for p = 4
            continue
        for nxt, _ in adj_h2[cur]:
            if nxt not in dist:
                dist[nxt] = dist[cur] + 1
                q.append(nxt)
    # Weights for r=3, p=4 (k=2): c_0 = 1/3, c_1 = 1/2, c_W = 1/2, rho = 5/3
    c_wt = [Fraction(1, 3) if dist.get(b, 2) == 0 else Fraction(1, 2) for b in range(mix_b)]
    t_edges = {i for i in a2_idx if {dist.get(v, 2) for v in mix_a[i]} == {0, 1}}
    assert len(t_edges) == sum(1 for b in range(mix_b) if dist.get(b, 2) == 1)
    for i, nb in enumerate(mix_a):
        if i not in a1_idx and i not in t_edges:
            assert sum((c_wt[b] for b in nb), Fraction(0)) >= Fraction(1)  # Every a in R (including A_3!) has weight >= 1!
    assert Fraction(len(mix_a), mix_b) <= hurkens_schrijver_rho(3, 4)

    print(
        f"  [PASS] D1 (Layer-weight proof verified r=3..7, p=1..12; r=3 table={[str(x) for x in table_r3[:6]]})"
    )
    print(
        f"  [PASS] D2 (Sharp hypergraph realizations: 3/1={w_3_1}, 2={w_3_2}, 9/5={w_3_3}, 5/3={w_3_4}, 21/13={w_3_5}, 5/2={w_4_2}, 16/7={w_4_3})"
    )
    print(
        f"  [PASS] D3 (Tuza K6 nu={nu_k6}, QR7 nu={nu_qr7} L1-priv-arc-uniq, BT QR7 nu_C3={nu_bt} & C8 nu_C<=4={nu_bt4}, mixed A1/A2/A3 layer-proof PASS)"
    )


def main():
    verify_suite_a()
    verify_suite_b()
    verify_suite_c()
    verify_suite_d()
    print("\nALL PILLAR 5 EXACT ZERO-FLOAT VERIFICATIONS PASSED (Suites A, B, C, D).")


if __name__ == "__main__":
    main()
