"""Zero-float exact verification suite for DATG Core Engine #9 (Neon #23):
  1. Alon's Combinatorial Nullstellensatz & Alon-Tarsi exact |EE(D)| - |EO(D)| identity.
  2. Exhaustive Alon-Tarsi vs Neumann-Lara (vec_chi) audit on planar graphs (K4, W4, Prism, Octahedron, Q3).
  3. Permanent Nonvanishing (per(A), per(I+A), det(I-A)) on CH(q) and ES-QK benchmark digraphs.
  4. Exact rational simplex LP verification of Ai-Yi (Dec 2026) nu_cyc*(D) = tau_fvs*(D) >= (delta+ + 1)/2
     and the Rosetta Stone bridge to vec_chi_f(D) and girth(D).
  5. Exact rational probe of Ai-Yi Lemma 4.1 optimal constant kappa* in [1/2000, 1/2] and CH(q) lift.

Pure Python stdlib only, 0 floats, 0 raw `/` division operators.
"""

from collections import deque
from fractions import Fraction
from itertools import combinations, permutations, product


# ---------------------------------------------------------------------------
# Basic Digraph Utilities & Simple Cycle Enumeration
# ---------------------------------------------------------------------------

def make_circulant(n: int, jumps: list[int]) -> list[tuple[int, int]]:
    arcs = []
    for u in range(n):
        for j in jumps:
            v = (u + j) % n
            if v != u:
                arcs.append((u, v))
    return sorted(set(arcs))


def make_complete_symmetric(n: int) -> list[tuple[int, int]]:
    return [(u, v) for u in range(n) for v in range(n) if u != v]


def make_directed_cycle(n: int) -> list[tuple[int, int]]:
    return [(i, (i + 1) % n) for i in range(n)]


def make_blowup_cycle(g: int, m: int) -> tuple[int, list[tuple[int, int]]]:
    n = g * m
    arcs = []
    for b in range(g):
        nb = (b + 1) % g
        for i in range(m):
            for j in range(m):
                arcs.append((b * m + i, nb * m + j))
    return n, arcs


def make_paley_7() -> list[tuple[int, int]]:
    # Quadratic residues mod 7: {1, 2, 4}
    return make_circulant(7, [1, 2, 4])


def make_regular_octahedron_orientation() -> tuple[int, list[tuple[int, int]]]:
    # 6 vertices: 0..5, opposite pairs (0,3), (1,4), (2,5), 12 edges.
    # Eulerian 2-regular orientation (all d+ = d- = 2):
    # Two directed triangles (0->1->2->0) and (3->4->5->3), plus alternating 6-cycle 0->4->2->3->1->5->0.
    arcs = [
        (0, 1), (1, 2), (2, 0),
        (3, 4), (4, 5), (5, 3),
        (0, 4), (4, 2), (2, 3), (3, 1), (1, 5), (5, 0),
    ]
    return 6, sorted(set(arcs))


def out_degrees(n: int, arcs: list[tuple[int, int]]) -> list[int]:
    deg = [0] * n
    for u, _ in arcs:
        deg[u] += 1
    return deg


def in_degrees(n: int, arcs: list[tuple[int, int]]) -> list[int]:
    deg = [0] * n
    for _, v in arcs:
        deg[v] += 1
    return deg


def adj_list(n: int, arcs: list[tuple[int, int]]) -> list[list[int]]:
    adj = [[] for _ in range(n)]
    for u, v in arcs:
        adj[u].append(v)
    for u in range(n):
        adj[u].sort()
    return adj


def simple_cycles(n: int, arcs: list[tuple[int, int]]) -> list[tuple[int, ...]]:
    """Enumerate all simple directed cycles (canonicalized by minimum vertex)."""
    adj = adj_list(n, arcs)
    cycles = []
    for start in range(n):
        stack = [(start, [start], 1 << start)]
        while stack:
            curr, path, mask = stack.pop()
            for nxt in adj[curr]:
                if nxt == start:
                    cycles.append(tuple(path))
                elif nxt > start and not (mask & (1 << nxt)):
                    stack.append((nxt, path + [nxt], mask | (1 << nxt)))
    return cycles


def minimal_cycle_vertex_sets(n: int, arcs: list[tuple[int, int]]) -> list[frozenset[int]]:
    """Return inclusion-minimal vertex sets supporting a directed cycle."""
    raw = sorted({frozenset(c) for c in simple_cycles(n, arcs)}, key=lambda s: (len(s), sorted(s)))
    minimal = []
    for s in raw:
        if not any(m.issubset(s) for m in minimal):
            minimal.append(s)
    return minimal


def all_cycle_vertex_sets(n: int, arcs: list[tuple[int, int]]) -> list[frozenset[int]]:
    return sorted({frozenset(c) for c in simple_cycles(n, arcs)}, key=lambda s: (len(s), sorted(s)))


def is_acyclic_induced(n: int, arcs: list[tuple[int, int]], subset_mask: int) -> bool:
    """Check if induced subdigraph on subset_mask is acyclic (Kahn's algorithm)."""
    verts = [v for v in range(n) if subset_mask & (1 << v)]
    indeg = {v: 0 for v in verts}
    adj = {v: [] for v in verts}
    for u, v in arcs:
        if (subset_mask & (1 << u)) and (subset_mask & (1 << v)):
            adj[u].append(v)
            indeg[v] += 1
    q = deque(v for v in verts if indeg[v] == 0)
    seen = 0
    while q:
        u = q.popleft()
        seen += 1
        for w in adj[u]:
            indeg[w] -= 1
            if indeg[w] == 0:
                q.append(w)
    return seen == len(verts)


def maximal_acyclic_subsets(n: int, arcs: list[tuple[int, int]]) -> list[frozenset[int]]:
    """Return all inclusion-maximal acyclic vertex subsets of D."""
    acyc_masks = []
    for mask in range(1, 1 << n):
        if is_acyclic_induced(n, arcs, mask):
            acyc_masks.append(mask)
    acyc_set = set(acyc_masks)
    maximal = []
    for mask in acyc_masks:
        is_max = True
        for v in range(n):
            if not (mask & (1 << v)):
                if (mask | (1 << v)) in acyc_set:
                    is_max = False
                    break
        if is_max:
            maximal.append(frozenset(v for v in range(n) if mask & (1 << v)))
    return maximal


def dichromatic_number_le_2(n: int, arcs: list[tuple[int, int]]) -> bool:
    """Check if V(D) partitions into 2 acyclic subsets."""
    full = (1 << n) - 1
    # Fix vertex 0 in color 0 by symmetry
    for mask in range(1 << (n - 1)):
        c0 = mask << 1 | 1
        c1 = full ^ c0
        if is_acyclic_induced(n, arcs, c0) and is_acyclic_induced(n, arcs, c1):
            return True
    return False


# ---------------------------------------------------------------------------
# Experiment 1 & 2: Exact Graph Polynomial & Alon-Tarsi |EE| - |EO|
# ---------------------------------------------------------------------------

def count_eulerian_subdigraphs(n: int, arcs: list[tuple[int, int]]) -> tuple[int, int]:
    """Exact count of (|EE(D)|, |EO(D)|) over all spanning subdigraphs H subseteq A(D)."""
    m = len(arcs)
    ee = 0
    eo = 0
    # Recursive meet-in-the-middle on arc subsets for speed up to m = 16
    half = m // 2
    left_arcs = arcs[:half]
    right_arcs = arcs[half:]

    def enum_diff_counts(sub_arcs: list[tuple[int, int]]) -> dict[tuple[int, ...], tuple[int, int]]:
        table: dict[tuple[int, ...], list[int]] = {}
        k = len(sub_arcs)
        for mask in range(1 << k):
            diff = [0] * n
            bits = 0
            for idx in range(k):
                if (mask >> idx) & 1:
                    u, v = sub_arcs[idx]
                    diff[u] += 1
                    diff[v] -= 1
                    bits += 1
            key = tuple(diff)
            entry = table.get(key)
            if entry is None:
                entry = [0, 0]
                table[key] = entry
            entry[bits & 1] += 1
        return {k: (v[0], v[1]) for k, v in table.items()}

    left_tab = enum_diff_counts(left_arcs)
    right_tab = enum_diff_counts(right_arcs)
    for diff_l, (le, lo) in left_tab.items():
        neg_key = tuple(-x for x in diff_l)
        r_entry = right_tab.get(neg_key)
        if r_entry is not None:
            re, ro = r_entry
            ee += le * re + lo * ro
            eo += le * ro + lo * re
    return ee, eo


def graph_poly_outdeg_coeff_direct(n: int, arcs: list[tuple[int, int]]) -> int:
    """Directly expand P_D(X) = prod_{(u,v)} (X_u - X_v) as a sparse multivariate polynomial
    and extract the exact coefficient of prod_v X_v^{d^+(v)}."""
    poly: dict[tuple[int, ...], int] = {tuple([0] * n): 1}
    for u, v in arcs:
        nxt: dict[tuple[int, ...], int] = {}
        for exp, coeff in poly.items():
            e1 = list(exp)
            e1[u] += 1
            k1 = tuple(e1)
            nxt[k1] = nxt.get(k1, 0) + coeff
            e2 = list(exp)
            e2[v] += 1
            k2 = tuple(e2)
            nxt[k2] = nxt.get(k2, 0) - coeff
        poly = {k: c for k, c in nxt.items() if c != 0}
    target = tuple(out_degrees(n, arcs))
    return poly.get(target, 0)


# ---------------------------------------------------------------------------
# Experiment 3: Exact Permanent, Determinant & Cycle-Packing Polynomials
# ---------------------------------------------------------------------------

def permanent_int(mat: list[list[int]]) -> int:
    """Exact integer permanent via Ryser's formula (O(n 2^n), exact integer arithmetic)."""
    n = len(mat)
    total = 0
    for mask in range(1, 1 << n):
        row_prod = 1
        bits = 0
        cols = []
        for j in range(n):
            if (mask >> j) & 1:
                cols.append(j)
                bits += 1
        for i in range(n):
            s = 0
            row = mat[i]
            for j in cols:
                s += row[j]
            row_prod *= s
            if row_prod == 0:
                break
        if (n - bits) & 1:
            total -= row_prod
        else:
            total += row_prod
    return total


def determinant_frac(mat: list[list[int]]) -> int:
    """Exact integer determinant via Fraction Gaussian elimination (0 floats)."""
    n = len(mat)
    a = [[Fraction(mat[i][j]) for j in range(n)] for i in range(n)]
    det = Fraction(1)
    for col in range(n):
        pivot = -1
        for r in range(col, n):
            if a[r][col] != 0:
                pivot = r
                break
        if pivot == -1:
            return 0
        if pivot != col:
            a[col], a[pivot] = a[pivot], a[col]
            det = -det
        piv_val = a[col][col]
        det *= piv_val
        for r in range(col + 1, n):
            if a[r][col] != 0:
                factor = Fraction(a[r][col], piv_val)
                for c in range(col, n):
                    a[r][c] -= factor * a[col][c]
    assert det.denominator == 1
    return det.numerator


def count_vertex_disjoint_cycle_packings(n: int, arcs: list[tuple[int, int]]) -> tuple[int, int, int]:
    """Return (total_packings_incl_empty, signed_sum_(-1)^|C|, max_nu_cyc) over all
    vertex-disjoint collections of directed cycles (counting distinct directed cycles!)."""
    cycs = simple_cycles(n, arcs)
    cyc_masks = [sum(1 << v for v in c) for c in cycs]
    # DP over bitmasks is exact, or backtrack since n <= 10.
    # Careful: two different directed cycles on the same vertex set are distinct elements of S_n!
    # Count distinct cycle-decompositions of permutations supported on A(D) union diag.
    by_min_v: list[list[int]] = [[] for _ in range(n)]
    for c, m in zip(cycs, cyc_masks):
        by_min_v[c[0]].append(m)

    total = 0
    signed = 0
    max_k = 0

    def dfs(start_v: int, used_mask: int, num_cycs: int) -> None:
        nonlocal total, signed, max_k
        total += 1
        if num_cycs & 1:
            signed -= 1
        else:
            signed += 1
        if num_cycs > max_k:
            max_k = num_cycs
        for v in range(start_v, n):
            if not (used_mask & (1 << v)):
                for cm in by_min_v[v]:
                    if (cm & used_mask) == 0:
                        dfs(v + 1, used_mask | cm, num_cycs + 1)

    dfs(0, 0, 0)
    return total, signed, max_k


def find_grid_nonvanishing_pm1(mat: list[list[int]], b: list[int]) -> list[int]:
    """Find x in {-1, +1}^n such that (mat * x)_i != b_i for all i (Permanent Lemma witness)."""
    n = len(mat)
    for bits in range(1 << n):
        x = [1 if ((bits >> j) & 1) else -1 for j in range(n)]
        ok = True
        for i in range(n):
            val = sum(mat[i][j] * x[j] for j in range(n))
            if val == b[i]:
                ok = False
                break
        if ok:
            return x
    raise AssertionError("Permanent Lemma violated!")


# ---------------------------------------------------------------------------
# Exact Rational Two-Phase Simplex LP Solver (Zero-Float!)
# ---------------------------------------------------------------------------

def solve_min_cover_lp(rows: list[list[int]], n_vars: int) -> tuple[Fraction, list[Fraction], list[Fraction]]:
    """Solve exact LP in Fraction arithmetic:
        Primal (min cover): min sum_{j=0}^{n_vars-1} x_j  s.t.  M x >= 1, x >= 0
        Dual   (max pack):  max sum_{i=0}^{m-1} y_i       s.t.  M^T y <= 1, y >= 0
    Returns (opt_val, x_opt, y_opt) verified by primal/dual feasibility and strong duality!
    We solve the DUAL directly (standard form: max 1^T y s.t. M^T y + s = 1, y, s >= 0),
    which starts primal-feasible at y = 0, s = 1 with ZERO Phase-I needed!
    """
    m = len(rows)
    assert m > 0
    # Dual problem: maximize sum_{i=0}^{m-1} y_i
    # subject to: for each j in 0..n_vars-1, sum_i rows[i][j] * y_i + s_j = 1, y >= 0, s >= 0.
    # Tableau has n_vars constraint rows + 1 objective row; columns = m + n_vars + 1 (RHS).
    n_cols = m + n_vars
    tab = [[Fraction(0) for _ in range(n_cols + 1)] for _ in range(n_vars + 1)]
    for j in range(n_vars):
        for i in range(m):
            if rows[i][j] != 0:
                tab[j][i] = Fraction(rows[i][j])
        tab[j][m + j] = Fraction(1)
        tab[j][n_cols] = Fraction(1)
    # Objective row: z - sum y_i = 0  => coefficients -1 for y_i
    for i in range(m):
        tab[n_vars][i] = Fraction(-1)

    basis = [m + j for j in range(n_vars)]

    # Bland's rule for guaranteed termination without cycling
    while True:
        enter = -1
        for c in range(n_cols):
            if tab[n_vars][c] < 0:
                enter = c
                break
        if enter == -1:
            break
        leave = -1
        best_ratio = None
        for r in range(n_vars):
            coeff = tab[r][enter]
            if coeff > 0:
                ratio = Fraction(tab[r][n_cols], coeff)
                if best_ratio is None or ratio < best_ratio or (
                    ratio == best_ratio and basis[r] < basis[leave]
                ):
                    best_ratio = ratio
                    leave = r
        assert leave != -1, "Unbounded dual LP (impossible for positive row sums)"
        # Pivot on (leave, enter)
        piv = tab[leave][enter]
        for c in range(n_cols + 1):
            tab[leave][c] = Fraction(tab[leave][c], piv)
        for r in range(n_vars + 1):
            if r != leave and tab[r][enter] != 0:
                factor = tab[r][enter]
                for c in range(n_cols + 1):
                    tab[r][c] -= factor * tab[leave][c]
        basis[leave] = enter

    opt_val = tab[n_vars][n_cols]
    y_opt = [Fraction(0)] * m
    for r in range(n_vars):
        if basis[r] < m:
            y_opt[basis[r]] = tab[r][n_cols]
    # Dual variables of the dual (= primal optimal cover x_opt!) live in objective row at slack cols m..m+n_vars-1
    x_opt = [tab[n_vars][m + j] for j in range(n_vars)]

    # Independent certificate verification (strong duality + feasibility)
    assert all(y >= 0 for y in y_opt)
    assert all(x >= 0 for x in x_opt)
    for j in range(n_vars):
        lhs = sum(rows[i][j] * y_opt[i] for i in range(m))
        assert lhs <= 1, f"Dual packing constraint violated at {j}: {lhs}"
    for i in range(m):
        lhs = sum(rows[i][j] * x_opt[j] for j in range(n_vars))
        assert lhs >= 1, f"Primal cover constraint violated at {i}: {lhs}"
    assert sum(y_opt) == opt_val
    assert sum(x_opt) == opt_val
    return opt_val, x_opt, y_opt


def compute_cycle_lp(n: int, arcs: list[tuple[int, int]]) -> tuple[Fraction, list[Fraction], list[Fraction]]:
    cyc_sets = minimal_cycle_vertex_sets(n, arcs)
    rows = [[1 if v in s else 0 for v in range(n)] for s in cyc_sets]
    return solve_min_cover_lp(rows, n)


def compute_vec_chi_f(n: int, arcs: list[tuple[int, int]]) -> Fraction:
    """Exact fractional dichromatic number vec_chi_f(D):
        min sum w_I s.t. sum_{I ni v} w_I >= 1 for all v, w_I >= 0 (I maximal acyclic).
    Wait: here variables are maximal acyclic sets I and constraints are vertices v!
    So rows = vertices (length n), vars = maximal acyclic sets!
    """
    acycs = maximal_acyclic_subsets(n, arcs)
    # Use dual of vertex-cover by acyclic sets:
    # Primal: min sum_I w_I s.t. sum_{I ni v} w_I >= 1  <=> rows indexed by v (n rows), cols by I (len(acycs)).
    # Wait: our solver solves min sum x_j s.t. M x >= 1 where M has shape (m_rows, n_vars).
    # Here x_j = w_I (n_vars = len(acycs)), rows = vertices (m_rows = n)!
    rows = [[1 if v in s else 0 for s in acycs] for v in range(n)]
    opt_val, _, _ = solve_min_cover_lp(rows, len(acycs))
    return opt_val


# ---------------------------------------------------------------------------
# Experiment 5: Exact Rational Probe of Ai-Yi Lemma 4.1 Constant kappa*
# ---------------------------------------------------------------------------

def lambda_z(z: list[Fraction]) -> Fraction:
    return sum(zv * (Fraction(1) - zv) for zv in z)


def is_feasible_price(z: list[Fraction], cyc_sets: list[frozenset[int]]) -> bool:
    if any(zv < 0 or zv > 1 for zv in z):
        return False
    return all(sum(z[v] for v in s) >= 2 for s in cyc_sets)


def kappa_ratio(z: list[Fraction], r: int) -> Fraction:
    lam = lambda_z(z)
    assert lam > 0
    return Fraction(sum(z) - Fraction(r), lam)


def probe_min_kappa_on_grid(
    n: int, arcs: list[tuple[int, int]], denom: int
) -> tuple[Fraction, list[Fraction]]:
    """Exact rational search over z in {0, 1/d, ..., 1}^n (for small n) or structured candidates."""
    cyc_sets = minimal_cycle_vertex_sets(n, arcs)
    r = min(out_degrees(n, arcs))
    best_ratio = None
    best_z = None
    vals = [Fraction(k, denom) for k in range(denom + 1)]
    for z_tup in product(vals, repeat=n):
        z = list(z_tup)
        if is_feasible_price(z, cyc_sets):
            lam = lambda_z(z)
            if lam > 0:
                rat = Fraction(sum(z) - Fraction(r), lam)
                if best_ratio is None or rat < best_ratio:
                    best_ratio = rat
                    best_z = z
    assert best_ratio is not None and best_z is not None
    return best_ratio, best_z


# ---------------------------------------------------------------------------
# Main Verification Suite
# ---------------------------------------------------------------------------

def main() -> None:
    print("=" * 78)
    print("NEON #23 — EXACT ZERO-FLOAT VERIFICATION SUITE (ALON-TARSI + BT DEC 2026)")
    print("=" * 78)

    # -----------------------------------------------------------------------
    # 1. Alon-Tarsi Exact Identity [prod X_v^{d+(v)}] P_D(X) == |EE(D)| - |EO(D)|
    # -----------------------------------------------------------------------
    print("\n[1] EXACT ALON-TARSI COEFFICIENT IDENTITY & REVERSAL SYMMETRY")
    at_benchmarks: list[tuple[str, int, list[tuple[int, int]]]] = [
        ("Acyclic T3 (trans triangle)", 3, [(0, 1), (1, 2), (0, 2)]),
        ("Digon K2*", 2, make_complete_symmetric(2)),
        ("Directed C3", 3, make_directed_cycle(3)),
        ("Directed C4", 4, make_directed_cycle(4)),
        ("Directed C5", 5, make_directed_cycle(5)),
        ("Directed C6", 6, make_directed_cycle(6)),
        ("Bipartite K2,3 oriented", 5, [(0, 2), (2, 1), (1, 3), (3, 0), (0, 4), (4, 1)]),
        ("Regular tournament T5", 5, make_circulant(5, [1, 2])),
        ("K4 transitive", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]),
        ("K4 cyclic+sink", 4, [(0, 1), (1, 2), (2, 0), (0, 3), (1, 3), (2, 3)]),
        ("Octahedron 2-regular", *make_regular_octahedron_orientation()),
    ]
    for name, n, arcs in at_benchmarks:
        ee, eo = count_eulerian_subdigraphs(n, arcs)
        coeff = graph_poly_outdeg_coeff_direct(n, arcs)
        assert coeff == ee - eo, f"Mismatch on {name}: {coeff} != {ee - eo}"
        op_arcs = [(v, u) for u, v in arcs]
        ee_op, eo_op = count_eulerian_subdigraphs(n, op_arcs)
        assert (ee_op, eo_op) == (ee, eo), f"Reversal symmetry failed on {name}"
        dmax = max(out_degrees(n, arcs))
        print(
            f"  {name:28s}: |A|={len(arcs):2d}, Delta+={dmax}, "
            f"|EE|={ee:3d}, |EO|={eo:3d}, coeff={coeff:+4d} [EXACT MATCH]"
        )

    # -----------------------------------------------------------------------
    # 2. Exhaustive Planar Orientation Audit: Alon-Tarsi vs Neumann-Lara (vec_chi <= 2)
    # -----------------------------------------------------------------------
    print("\n[2] EXHAUSTIVE PLANAR ORIENTATION AUDIT (ALON-TARSI vs NEUMANN-LARA)")
    planar_graphs: list[tuple[str, int, list[tuple[int, int]], bool]] = [
        ("K4 (planar triangulation)", 4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], False),
        ("Wheel W4", 5, [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (2, 3), (3, 4), (4, 1)], False),
        (
            "Triangular prism",
            6,
            [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)],
            False,
        ),
        (
            "Octahedron (4-reg planar)",
            6,
            [
                (0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3),
                (0, 4), (4, 2), (2, 3), (3, 1), (1, 5), (5, 0),
            ],
            False,
        ),
        (
            "Cube Q3 (planar bipartite)",
            8,
            [
                (0, 1), (1, 2), (2, 3), (3, 0),
                (4, 5), (5, 6), (6, 7), (7, 4),
                (0, 4), (1, 5), (2, 6), (3, 7),
            ],
            True,
        ),
    ]
    for gname, n, edges, is_bip in planar_graphs:
        m = len(edges)
        total_orients = 1 << m
        at_nonzero = 0
        at_cancel = 0
        at_num = n + 1
        nl_pass = 0
        max_eo = 0
        for mask in range(total_orients):
            arcs = []
            for idx, (u, v) in enumerate(edges):
                if (mask >> idx) & 1:
                    arcs.append((u, v))
                else:
                    arcs.append((v, u))
            ee, eo = count_eulerian_subdigraphs(n, arcs)
            if eo > max_eo:
                max_eo = eo
            if is_bip:
                assert eo == 0 and ee >= 1, f"Bipartite parity theorem violated on {gname}!"
            if ee != eo:
                at_nonzero += 1
                dmax = max(out_degrees(n, arcs))
                if dmax + 1 < at_num:
                    at_num = dmax + 1
            else:
                at_cancel += 1
            if dichromatic_number_le_2(n, arcs):
                nl_pass += 1
        assert nl_pass == total_orients, f"Neumann-Lara failed on {gname}!"
        print(
            f"  {gname:26s}: 2^{m:2d}={total_orients:4d} orients | "
            f"AT!=0: {at_nonzero:4d}, AT=0: {at_cancel:4d} | "
            f"AT(G)={at_num}, max|EO|={max_eo:2d} | NL(vec_chi<=2): {nl_pass}/{total_orients} [ALL PASS]"
        )

    # -----------------------------------------------------------------------
    # 3. Permanent Nonvanishing, per(I+A) & det(I-A) on CH(q) / ES-QK Digraphs
    # -----------------------------------------------------------------------
    print("\n[3] PERMANENT / DETERMINANT / CYCLE-PACKING IDENTITIES ON CH(q) & ES-QK DIGRAPHS")
    perm_benchmarks: list[tuple[str, int, list[tuple[int, int]]]] = [
        ("Directed C3 (CH(2) ext)", 3, make_directed_cycle(3)),
        ("Directed C4 (QFree(3))", 4, make_directed_cycle(4)),
        ("Directed C5 (QFree(4))", 5, make_directed_cycle(5)),
        ("Regular T5 (ES-QK)", 5, make_circulant(5, [1, 2])),
        ("Regular T7 (ES-QK)", 7, make_circulant(7, [1, 2, 3])),
        ("Paley P7 (ES-QK)", 7, make_paley_7()),
        ("Circulant C(7;1,2) QFree(3)", 7, make_circulant(7, [1, 2])),
        ("Circulant C(8;1,2) QFree(3)", 8, make_circulant(8, [1, 2])),
        ("Circulant C(9;1,2) QFree(4)", 9, make_circulant(9, [1, 2])),
        ("Circulant C(10;1,2,3) QFree(3)", 10, make_circulant(10, [1, 2, 3])),
        ("Octahedron 2-reg (NL)", *make_regular_octahedron_orientation()),
    ]
    for name, n, arcs in perm_benchmarks:
        mat_a = [[0] * n for _ in range(n)]
        mat_ip = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        mat_im = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
        for u, v in arcs:
            mat_a[u][v] = 1
            mat_ip[u][v] = 1
            mat_im[u][v] = -1
        per_a = permanent_int(mat_a)
        per_ip = permanent_int(mat_ip)
        det_im = determinant_frac(mat_im)
        tot_pack, sgn_pack, nu_int = count_vertex_disjoint_cycle_packings(n, arcs)
        assert per_ip == tot_pack, f"per(I+A) mismatch on {name}: {per_ip} != {tot_pack}"
        assert det_im == sgn_pack, f"det(I-A) mismatch on {name}: {det_im} != {sgn_pack}"
        # Verify Permanent Nonvanishing Lemma witness on I + A with S_v = {-1, +1}, b = 0
        witness = find_grid_nonvanishing_pm1(mat_ip, [0] * n)
        assert all(sum(mat_ip[i][j] * witness[j] for j in range(n)) != 0 for i in range(n))
        print(
            f"  {name:30s}: per(A)={per_a:4d}, per(I+A)={per_ip:4d}, "
            f"det(I-A)={det_im:+4d}, nu_cyc={nu_int}, grid_witness=OK"
        )

    # -----------------------------------------------------------------------
    # 4. Exact Rational LP Verification of Ai-Yi Dec 2026 & vec_chi_f Bridge
    # -----------------------------------------------------------------------
    print("\n[4] EXACT RATIONAL LP: AI-YI nu_cyc*(D) = tau_fvs*(D) >= (delta+ + 1)/2 & vec_chi_f BRIDGE")
    lp_benchmarks: list[tuple[str, int, list[tuple[int, int]]]] = [
        ("K2* (sharp d=1)", 2, make_complete_symmetric(2)),
        ("K3* (sharp d=2)", 3, make_complete_symmetric(3)),
        ("K4* (sharp d=3)", 4, make_complete_symmetric(4)),
        ("K5* (sharp d=4)", 5, make_complete_symmetric(5)),
        ("C3 (sharp d=1)", 3, make_directed_cycle(3)),
        ("C4 (sharp d=1)", 4, make_directed_cycle(4)),
        ("C5 (sharp d=1)", 5, make_directed_cycle(5)),
        ("C3[K2_bar] (d=2)", *make_blowup_cycle(3, 2)),
        ("C4[K2_bar] (d=2)", *make_blowup_cycle(4, 2)),
        ("T5 (d=2)", 5, make_circulant(5, [1, 2])),
        ("T7 (d=3)", 7, make_circulant(7, [1, 2, 3])),
        ("Paley P7 (d=3)", 7, make_paley_7()),
        ("C(7;1,2) QFree(3) (d=2)", 7, make_circulant(7, [1, 2])),
        ("C(8;1,2) QFree(3) (d=2)", 8, make_circulant(8, [1, 2])),
        ("C(9;1,2) QFree(4) (d=2)", 9, make_circulant(9, [1, 2])),
        ("C(10;1,2,3) QFree(3) (d=3)", 10, make_circulant(10, [1, 2, 3])),
        ("Octahedron 2-reg (d=2)", *make_regular_octahedron_orientation()),
    ]
    for name, n, arcs in lp_benchmarks:
        r = min(out_degrees(n, arcs))
        nu_star, x_fvs, _ = compute_cycle_lp(n, arcs)
        ai_yi_floor = Fraction(r + 1, 2)
        assert nu_star >= ai_yi_floor, f"Ai-Yi bound violated on {name}!"
        cyc_sets = minimal_cycle_vertex_sets(n, arcs)
        girth = min(len(s) for s in cyc_sets)
        assert girth * (r + 1) <= 2 * n, f"Girth bound violated on {name}!"
        # Compute vec_chi_f for n <= 10 (exact!)
        vec_chi_f = compute_vec_chi_f(n, arcs)
        nl_floor = Fraction(2 * n, 2 * n - r - 1)
        fvs_from_chi = Fraction(n) * (Fraction(1) - Fraction(1, vec_chi_f))
        assert vec_chi_f >= nl_floor, f"vec_chi_f floor violated on {name}!"
        assert nu_star <= fvs_from_chi, f"tau_fvs* <= n(1 - 1/vec_chi_f) violated on {name}!"
        # Compute Ai-Yi Lemma 4.1 ratio at uniform girth price z_v = 2/g (when g >= 2)
        z_girth = [Fraction(2, girth)] * n
        lam_g = lambda_z(z_girth)
        rat_g_str = "inf(lam=0)" if lam_g == 0 else str(Fraction(sum(z_girth) - Fraction(r), lam_g))
        print(
            f"  {name:26s}: d+={r}, g={girth} | nu*=tau*={str(nu_star):5s} >= {str(ai_yi_floor):4s} | "
            f"vec_chi_f={str(vec_chi_f):5s} >= {str(nl_floor):6s} | kappa(2/g)={rat_g_str}"
        )

    # -----------------------------------------------------------------------
    # 5. Exact Rational Probe of Ai-Yi Lemma 4.1 Constant kappa* & CH(q) Lift
    # -----------------------------------------------------------------------
    print("\n[5] EXACT RATIONAL PROBE OF AI-YI LEMMA 4.1 CONSTANT kappa* & CH(q) LIFT")
    grid_targets: list[tuple[str, int, list[tuple[int, int]], int]] = [
        ("Directed C3 (denom 6)", 3, make_directed_cycle(3), 6),
        ("Directed C4 (denom 4)", 4, make_directed_cycle(4), 4),
        ("Directed C5 (denom 5)", 5, make_directed_cycle(5), 5),
        ("Regular T5 (denom 3)", 5, make_circulant(5, [1, 2]), 3),
        ("C3 + extra source v3 (denom 4)", 4, [(0, 1), (1, 2), (2, 0), (3, 0)], 4),
        ("C4 + extra source v4 (denom 4)", 5, [(0, 1), (1, 2), (2, 3), (3, 0), (4, 0)], 4),
        ("Two C3 sharing 1 vtx (denom 3)", 5, [(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)], 3),
    ]
    global_min_ratio = None
    for name, n, arcs, denom in grid_targets:
        best_r, best_z = probe_min_kappa_on_grid(n, arcs, denom)
        assert best_r > Fraction(1, 2), f"Unexpected kappa <= 1/2 on {name}: {best_r}"
        if global_min_ratio is None or best_r < global_min_ratio:
            global_min_ratio = best_r
        z_str = "[" + ", ".join(str(v) for v in best_z) + "]"
        print(f"  {name:32s}: min (|z|-r)/Lambda_z = {str(best_r):6s} at z={z_str}")

    # Exact asymptotic approach to 1/2 on C_g and C(q*r+1; 1..r)
    print("\n  Exact CH(q) upper-bound table from Ai-Yi Lemma 4.1 at candidate kappa values:")
    print("    q  |  Ai-Yi Thm 3.1 (2/(q+1)) |  Lem 4.1 (k=1/2000) |  Lem 4.1 (k=1/2) = (q+3)/(q+1)^2 |  CH(q) = 1/q")
    for q in [2, 3, 4, 5, 6, 10]:
        b0 = Fraction(2, q + 1)
        b_2000 = b0 * (Fraction(1) - Fraction(1, 2000) * Fraction(q - 1, q + 1))
        b_half = b0 * (Fraction(1) - Fraction(1, 2) * Fraction(q - 1, q + 1))
        assert b_half == Fraction(q + 3, (q + 1) * (q + 1))
        b_ch = Fraction(1, q)
        assert b_half > b_ch
        print(
            f"   {q:2d}  |  {str(b0):23s} |  {str(b_2000):18s} |  {str(b_half):32s} |  {str(b_ch)}"
        )

    # Exact ratio on C(q*r + 1; 1..r) at z = 2/(q+1): tends to (q+1)/(2q) -> 1/2
    for q, r in [(3, 10), (4, 10), (10, 10), (50, 50)]:
        n_circ = q * r + 1
        z_val = Fraction(2, q + 1)
        total_z = n_circ * z_val
        lam = n_circ * z_val * (Fraction(1) - z_val)
        rat = Fraction(total_z - Fraction(r), lam)
        assert rat > Fraction(1, 2)
        if q in (3, 10, 50):
            print(f"  Circulant C({n_circ}; 1..{r}) (g={q+1}): (|z|-r)/Lambda_z = {rat} (limit (q+1)/(2q) = {Fraction(q+1, 2*q)})")

    print("\nALL EXACT ZERO-FLOAT VERIFICATIONS PASSED (0 errors, 0 floats, 0 raw '/').")


if __name__ == "__main__":
    main()
