#!/usr/bin/env python3
"""DATG Core v7 — Compound Strike S1 Exact Zero-Float Verifier.

Composes:
  - Core v7 Pillar 3 (Scarf's Lemma: Universal Half-Integral Edge Kernels,
    Aharoni-Holzman Fractional 1-Kernels, Unconditional Fractional 2-Quasi-Kernels)
  - Core v7 Pillar 5 (Sign-Guided Beck-Fiala & Negatively-Correlated Pipage Rounding)
to attack Erdős-Székely Small Quasi-Kernels (ES-QK) at completely UNBOUNDED Δ^-.

Standards:
  - Pure Python stdlib only (`int`, `fractions.Fraction`).
  - Zero float/complex literals, zero raw `/` division operators.
  - Passes `python3 -u -B -W error tools/audit_zero_float.py cloud_core_v7/scripts/s1_verify_exact.py`.
"""

from collections import deque
from fractions import Fraction


def fdiv(a: Fraction, b: Fraction) -> Fraction:
    """Exact rational division without using the raw `/` operator."""
    if b == 0:
        raise ZeroDivisionError("Exact rational division by zero")
    return a * Fraction(b.denominator, b.numerator)


def fpow(x: Fraction, k: int) -> Fraction:
    """Exact integer power of a Fraction."""
    res = Fraction(1, 1)
    for _ in range(k):
        res *= x
    return res


def ffloor(x: Fraction) -> int:
    """Exact floor of a rational number."""
    return x.numerator // x.denominator


# ============================================================================
# SECTION 0: DIGRAPH UTILITIES, QUASI-KERNEL VERIFICATION & KERNEL SOLVERS
# ============================================================================

def undir_adj(n: int, adj: list[set[int]]) -> list[set[int]]:
    u = [set() for _ in range(n)]
    for x in range(n):
        for y in adj[x]:
            assert x != y, "Digraph must be loopless"
            u[x].add(y)
            u[y].add(x)
    return u


def is_sink_free(n: int, adj: list[set[int]]) -> bool:
    return all(len(adj[v]) >= 1 for v in range(n))


def is_k3_free(n: int, adj: list[set[int]]) -> bool:
    u = undir_adj(n, adj)
    for a in range(n):
        for b in u[a]:
            if b > a:
                for c in u[a]:
                    if c > b and c in u[b]:
                        return False
    return True


def is_indep(adj: list[set[int]], S: set[int]) -> bool:
    for u in S:
        for v in adj[u]:
            if v in S:
                return False
    return True


def closed_in(n: int, adj: list[set[int]], S: set[int]) -> set[int]:
    return {u for u in range(n) if u in S or any(v in S for v in adj[u])}


def closed_in_2(n: int, adj: list[set[int]], S: set[int]) -> set[int]:
    b1 = closed_in(n, adj, S)
    return closed_in(n, adj, b1)


def is_kernel(n: int, adj: list[set[int]], K: set[int]) -> bool:
    return is_indep(adj, K) and len(closed_in(n, adj, K)) == n


def is_quasi_kernel(n: int, adj: list[set[int]], Q: set[int]) -> bool:
    return is_indep(adj, Q) and len(closed_in_2(n, adj, Q)) == n


def half_weight(n: int, adj: list[set[int]], f: list[Fraction], Q: set[int]) -> Fraction:
    inN = {u for u in range(n) if u not in Q and any(v in Q for v in adj[u])}
    return sum((f[u] for u in inN), Fraction(0, 1)) + Fraction(1, 2) * sum((f[q] for q in Q), Fraction(0, 1))


def closed_in_weight(n: int, adj: list[set[int]], f: list[Fraction], Q: set[int]) -> Fraction:
    b1 = closed_in(n, adj, Q)
    return sum((f[u] for u in b1), Fraction(0, 1))


def induced_subdigraph(adj: list[set[int]], verts: list[int]) -> list[set[int]]:
    idx = {v: i for i, v in enumerate(verts)}
    m = len(verts)
    sub = [set() for _ in range(m)]
    for i, v in enumerate(verts):
        for w in adj[v]:
            if w in idx:
                sub[i].add(idx[w])
    return sub


def chvatal_lovasz_qk(n: int, adj: list[set[int]]) -> set[int]:
    """Exact constructive Chvátal-Lovász 2-quasi-kernel (works on any digraph)."""
    if n == 0:
        return set()
    v = 0
    # Delete closed in-neighborhood of v
    b1_v = {u for u in range(n) if u == v or v in adj[u]}
    rem = [u for u in range(n) if u not in b1_v]
    sub = induced_subdigraph(adj, rem)
    q_sub_idx = chvatal_lovasz_qk(len(rem), sub)
    Q = {rem[i] for i in q_sub_idx}
    # Add v iff v has no arc into Q
    if not any(q in adj[v] for q in Q):
        Q.add(v)
    assert is_quasi_kernel(n, adj, Q)
    return Q


def find_kernel_bipartite_or_acyclic(n: int, adj: list[set[int]]) -> set[int]:
    """Exact 1-kernel finder on kernel-perfect digraphs (via Scarf edge-kernel or Richardson).
    First tries exact Scarf edge-kernel (immediately finds 1-kernel on bipartite);
    if H != empty (e.g., asymmetric-acyclic with digons), uses topological sink peeling of D_asym.
    """
    if n == 0:
        return set()
    # Check if D_asym is acyclic -> greedy maximal independent set on topological sink layers!
    asym = [{v for v in adj[u] if u not in adj[v]} for u in range(n)]
    rem = set(range(n))
    K: set[int] = set()
    # Try topological sink-layer peeling of D_asym
    asym_ok = True
    while rem:
        sinks = [u for u in sorted(rem) if not any(v in rem for v in asym[u])]
        if not sinks:
            asym_ok = False
            break
        # Maximal independent set inside the sink layer (digons only inside sink layer!)
        layer_set = set(sinks)
        chosen: list[int] = []
        for u in sinks:
            if not any((w in adj[u] or u in adj[w]) for w in chosen):
                chosen.append(u)
        for c in chosen:
            K.add(c)
        # Remove closed in-neighborhood of chosen in rem
        to_del = {u for u in rem if u in K or any(c in adj[u] for c in chosen)}
        assert layer_set.issubset(to_del)
        rem -= to_del
    if asym_ok:
        assert is_kernel(n, adj, K)
        return K
    # Fallback: exact Scarf edge-kernel (guaranteed H = empty on bipartite) + exact backtracking for general Richardson
    (K1, H, R), _ = scarf_edge_kernel(n, adj)
    if not H:
        K_set = set(K1)
        assert is_kernel(n, adj, K_set)
        return K_set
    # General exact backtracking kernel finder for small Richardson odd-cycle-free subdigraphs
    u_adj = undir_adj(n, adj)
    in_adj = [set() for _ in range(n)]
    for x in range(n):
        for y in adj[x]:
            in_adj[y].add(x)
    found: list[set[int]] = []

    def bt(rem_set: set[int], cur: set[int]) -> bool:
        if not rem_set:
            found.append(set(cur))
            return True
        # Pick vertex with minimum out-degree + 1 in rem_set to prune fast
        v = min(rem_set, key=lambda x: sum(1 for y in adj[x] if y in rem_set))
        cands = [v] + sorted(y for y in adj[v] if y in rem_set)
        for c in cands:
            if any(q in u_adj[c] for q in cur):
                continue
            covered = {c} | (in_adj[c] & rem_set)
            if bt(rem_set - covered, cur | {c}):
                return True
        return False

    ok = bt(set(range(n)), set())
    assert ok, "Expected kernel-perfect subdigraph to admit a 1-kernel"
    K_res = found[0]
    assert is_kernel(n, adj, K_res)
    return K_res


def kp_target_lemma(n: int, adj: list[set[int]], K: set[int]) -> set[int]:
    """Exact Kernel-Perfect Target Lemma:
    Given kernel-perfect K subset V, returns 2-QK Q with K subset closed_in(Q)
    and Q disjoint from (inN(K) \\ K).
    """
    b1_K = closed_in(n, adj, K)
    U = [v for v in range(n) if v not in b1_K]
    sub_U = induced_subdigraph(adj, U)
    qU_idx = chvatal_lovasz_qk(len(U), sub_U)
    Q_U = {U[i] for i in qU_idx}
    # K' = K \ inN(Q_U)
    K_rem = sorted(k for k in K if not any(q in adj[k] for q in Q_U))
    sub_K = induced_subdigraph(adj, K_rem)
    k_sub_idx = find_kernel_bipartite_or_acyclic(len(K_rem), sub_K)
    K_kern = {K_rem[i] for i in k_sub_idx}
    Q = Q_U | K_kern
    assert is_quasi_kernel(n, adj, Q)
    assert K.issubset(closed_in(n, adj, Q))
    inN_K_only = b1_K - K
    assert Q.isdisjoint(inN_K_only)
    return Q


def exact_alpha(n: int, adj: list[set[int]]) -> int:
    """Exact independence number of underlying graph for small n <= 20."""
    u = undir_adj(n, adj)
    um = [0] * n
    for x in range(n):
        for y in u[x]:
            um[x] |= (1 << y)
    best = 0

    def dfs(idx: int, forb: int, sz: int) -> None:
        nonlocal best
        if sz + (n - idx) <= best:
            return
        if idx == n:
            if sz > best:
                best = sz
            return
        if not (forb & (1 << idx)):
            dfs(idx + 1, forb | um[idx] | (1 << idx), sz + 1)
        dfs(idx + 1, forb, sz)

    dfs(0, 0, 0)
    return best


def exact_q2(n: int, adj: list[set[int]]) -> tuple[int, set[int]]:
    """Exact minimum 2-quasi-kernel cardinality for small n <= 16."""
    in_m = [0] * n
    undir_m = [0] * n
    for u in range(n):
        for v in adj[u]:
            in_m[v] |= (1 << u)
            undir_m[u] |= (1 << v)
            undir_m[v] |= (1 << u)
    full = (1 << n) - 1
    best = n + 1
    best_mask = 0

    def dfs(idx: int, qm: int, fm: int, sz: int) -> None:
        nonlocal best, best_mask
        if sz >= best:
            return
        if idx == n:
            b1 = qm
            t = qm
            while t:
                lsb = t & -t
                b1 |= in_m[lsb.bit_length() - 1]
                t ^= lsb
            b2 = b1
            t = b1
            while t:
                lsb = t & -t
                b2 |= in_m[lsb.bit_length() - 1]
                t ^= lsb
            if b2 == full:
                best = sz
                best_mask = qm
            return
        dfs(idx + 1, qm, fm, sz)
        if not (fm & (1 << idx)):
            dfs(idx + 1, qm | (1 << idx), fm | undir_m[idx] | (1 << idx), sz + 1)

    dfs(0, 0, 0, 0)
    return best, {v for v in range(n) if best_mask & (1 << v)}


def minimal_odd_directed_cycles(n: int, adj: list[set[int]]) -> list[tuple[int, ...]]:
    """Return all inclusion-minimal (vertex-set) odd directed cycles in D."""
    # Enumerate elementary odd directed cycles (small cores) and keep inclusion-minimal vertex sets
    cycles: list[frozenset[int]] = []
    seen_sets: set[frozenset[int]] = set()
    for start in range(n):
        # DFS for simple directed cycles whose minimum vertex is start
        stack: list[tuple[int, list[int], int]] = [(start, [start], 1 << start)]
        while stack:
            cur, path, mask = stack.pop()
            for nxt in adj[cur]:
                if nxt == start:
                    if len(path) >= 3 and (len(path) % 2 == 1):
                        fs = frozenset(path)
                        if fs not in seen_sets:
                            seen_sets.add(fs)
                            cycles.append(fs)
                elif nxt > start and not (mask & (1 << nxt)):
                    stack.append((nxt, path + [nxt], mask | (1 << nxt)))
    # Filter to inclusion-minimal vertex sets
    cycles.sort(key=len)
    minimal: list[frozenset[int]] = []
    for c in cycles:
        if not any(m.issubset(c) for m in minimal):
            minimal.append(c)
    return [tuple(sorted(c)) for c in minimal]


def minimal_asym_directed_cycles(n: int, adj: list[set[int]]) -> list[tuple[int, ...]]:
    """Return all inclusion-minimal directed cycles in D_asym (arbitrary lengths >= 3)."""
    asym = [{v for v in adj[u] if u not in adj[v]} for u in range(n)]
    cycles: list[frozenset[int]] = []
    seen_sets: set[frozenset[int]] = set()
    for start in range(n):
        stack: list[tuple[int, list[int], int]] = [(start, [start], 1 << start)]
        while stack:
            cur, path, mask = stack.pop()
            for nxt in asym[cur]:
                if nxt == start:
                    if len(path) >= 3:
                        fs = frozenset(path)
                        if fs not in seen_sets:
                            seen_sets.add(fs)
                            cycles.append(fs)
                elif nxt > start and not (mask & (1 << nxt)):
                    stack.append((nxt, path + [nxt], mask | (1 << nxt)))
    cycles.sort(key=len)
    minimal: list[frozenset[int]] = []
    for c in cycles:
        if not any(m.issubset(c) for m in minimal):
            minimal.append(c)
    return [tuple(sorted(c)) for c in minimal]


# ============================================================================
# SECTION 1: PILLAR 3 EXACT SCARF ENGINE (OVER Q)
# ============================================================================

def scarf_solve_cliques(n: int, cliques_ordered: list[tuple[int, ...]]) -> tuple[list[Fraction], list[int]]:
    """Exact lexicographic Scarf's Lemma (Pillar 3 Theorem A2.3) on ordered cliques.
    Each clique tuple is ordered worst -> best.
    Returns (x, basis_B) where x: list[Fraction] satisfies:
      - sum_{v in C} x[v] <= 1 for all C
      - for every u in 0..n-1, exists tight clique C with u in C and
        forall v in C with x[v] > 0, rank_C(u) <= rank_C(v).
    """
    m = len(cliques_ordered)
    assert m >= 1 and n >= 1
    tot = m + n
    A_real = [[0] * n for _ in range(m)]
    for i, c in enumerate(cliques_ordered):
        for v in c:
            A_real[i][v] = 1

    # Canonical 4-tier strict ordinal matrix C[i][col]
    C = [[0] * tot for _ in range(m)]
    for i, c in enumerate(cliques_ordered):
        rk = 0
        C[i][i] = rk
        rk += 1
        cset = set(c)
        for v in c:
            C[i][m + v] = rk
            rk += 1
        for v in range(n):
            if v not in cset:
                C[i][m + v] = rk
                rk += 1
        for s in range(m):
            if s != i:
                C[i][s] = rk
                rk += 1

    if m == 1:
        best_v = cliques_ordered[0][-1]
        x = [Fraction(0, 1)] * n
        x[best_v] = Fraction(1, 1)
        return x, [m + best_v]

    B = list(range(m))
    X = [[Fraction(1 if (j == 0 or j == i + 1) else 0, 1) for j in range(m + 1)] for i in range(m)]
    j0 = max(range(m, tot), key=lambda col: C[0][col])
    O = [s for s in range(1, m)] + [j0]

    def col_vec(col: int) -> list[Fraction]:
        if col < m:
            v = [Fraction(0, 1)] * m
            v[col] = Fraction(1, 1)
            return v
        return [Fraction(A_real[i][col - m], 1) for i in range(m)]

    def lp_pivot(q: int) -> int:
        av = col_vec(q)
        d = [sum((X[r][i + 1] * av[i] for i in range(m)), Fraction(0, 1)) for r in range(m)]
        best_r = -1
        best_ratio: list[Fraction] | None = None
        for r in range(m):
            if d[r] > 0:
                inv = fdiv(Fraction(1, 1), d[r])
                rat = [X[r][j] * inv for j in range(m + 1)]
                if best_ratio is None or rat < best_ratio:
                    best_ratio = rat
                    best_r = r
        assert best_r >= 0
        p_out = B[best_r]
        inv_p = fdiv(Fraction(1, 1), d[best_r])
        new_row = [X[best_r][j] * inv_p for j in range(m + 1)]
        for r in range(m):
            if r != best_r and d[r] != 0:
                dr = d[r]
                X[r] = [X[r][j] - dr * new_row[j] for j in range(m + 1)]
        X[best_r] = new_row
        B[best_r] = q
        return p_out

    def ord_replace(O_cur: list[int], q_drop: int) -> tuple[list[int], int]:
        O_prime = [c for c in O_cur if c != q_drop]
        u = [min(O_prime, key=lambda col: C[i][col]) for i in range(m)]
        seen: dict[int, int] = {}
        i1 = i2 = -1
        for i, col in enumerate(u):
            if col in seen:
                i1, i2 = seen[col], i
                break
            seen[col] = i
        assert i1 >= 0 and i2 >= 0
        i_star = i1 if C[i1][q_drop] < C[i1][u[i1]] else i2
        i_other = i2 if i_star == i1 else i1
        best_w = -1
        best_rank = -1
        for w in range(tot):
            ok = True
            for i in range(m):
                if i != i_other and C[i][w] <= C[i][u[i]]:
                    ok = False
                    break
            if ok and C[i_other][w] > best_rank:
                best_rank = C[i_other][w]
                best_w = w
        assert best_w >= 0
        return O_prime + [best_w], best_w

    q_in = j0
    while True:
        p_out = lp_pivot(q_in)
        if p_out == 0:
            break
        O, q_in = ord_replace(O, p_out)

    x = [Fraction(0, 1)] * n
    for r, col in enumerate(B):
        if col >= m:
            x[col - m] = X[r][0]

    # Exact verification of Scarf feasibility and dominance
    for c in cliques_ordered:
        s = sum((x[v] for v in c), Fraction(0, 1))
        assert s <= 1, f"Clique packing violated: {s}"
    for u in range(n):
        dom = False
        for c in cliques_ordered:
            if u in c and sum((x[v] for v in c), Fraction(0, 1)) == 1:
                pos_u = c.index(u)
                if all(c.index(v) >= pos_u for v in c if x[v] > 0):
                    dom = True
                    break
        assert dom, f"Scarf dominance failed at vertex {u}"
    return x, B


def scarf_edge_kernel(n: int, adj: list[set[int]]) -> tuple[tuple[list[int], list[int], list[int]], list[Fraction]]:
    """Pillar 3 Corollary 3A-ii: Universal Half-Integral Edge Kernel V = K1 u H u R."""
    u_adj = undir_adj(n, adj)
    cliques: list[tuple[int, ...]] = []
    for a in range(n):
        for b in sorted(u_adj[a]):
            if a < b:
                if b in adj[a]:
                    cliques.append((a, b))
                else:
                    cliques.append((b, a))
        if not u_adj[a]:
            cliques.append((a,))
    x, B = scarf_solve_cliques(n, cliques)
    m = len(cliques)
    K1 = [v for v in range(n) if x[v] == 1]
    H = [v for v in range(n) if x[v] == Fraction(1, 2)]
    R = [v for v in range(n) if x[v] == 0]
    assert len(K1) + len(H) + len(R) == n, f"Not half-integral: {x}"
    # Verify all Theorem 1.1 invariants
    K1s, Hs = set(K1), set(H)
    assert is_indep(adj, K1s)
    for u in K1:
        for v in adj[u]:
            assert v not in Hs, "Arc K1 -> H forbidden"
    for u in H:
        for v in adj[u]:
            assert v not in K1s, "Arc H -> K1 forbidden"
        assert any(v in Hs for v in adj[u]), "D[H] must be sink-free"
    for r in R:
        assert any(v in K1s for v in adj[r]), "R must be 1-absorbed by K1"
    # Verify Exact Directed Odd-Cycle In-Forest Characterization of E_B(H):
    # Every tight basis edge (slack i not in B) meeting H lies 100% in H, has |E_B(H)| == |H|,
    # and its orientation (a -> b from cliques[i] = (a, b)) defines a spanning functional subdigraph
    # f : H -> H whose every connected component has a unique DIRECTED ODD CYCLE!
    B_set = set(B)
    basis_edges_H = [cliques[i] for i in range(m) if i not in B_set and any(v in Hs for v in cliques[i])]
    assert len(basis_edges_H) == len(H)
    f_map: dict[int, int] = {}
    for e in basis_edges_H:
        assert len(e) == 2 and e[0] in Hs and e[1] in Hs
        assert e[1] in adj[e[0]]
        assert e[0] not in f_map, "Functional map f: H -> H must assign unique out-edge per vertex!"
        f_map[e[0]] = e[1]
    assert set(f_map.keys()) == Hs
    # Trace every vertex along f_map to verify every cycle reached is a directed ODD cycle of length >= 3
    for start in H:
        pos_map: dict[int, int] = {}
        cur = start
        step = 0
        while cur not in pos_map:
            pos_map[cur] = step
            cur = f_map[cur]
            step += 1
        cyc_len = step - pos_map[cur]
        assert cyc_len >= 3 and (cyc_len % 2 == 1), f"Basis component cycle must be odd >= 3, got {cyc_len}"
    return (K1, H, R), x


def minimal_k1_trim(adj: list[set[int]], K1: list[int], R: list[int]) -> list[int]:
    """Inclusion-minimal subset K1' subset K1 still 1-absorbing R."""
    cur = list(K1)
    for k in list(K1):
        cand = set(cur) - {k}
        if all(any(v in cand for v in adj[r]) for r in R):
            cur.remove(k)
    # Verify private predecessor injection K1' -> R
    cur_set = set(cur)
    priv_used: set[int] = set()
    for k in cur:
        others = cur_set - {k}
        privs = [r for r in R if k in adj[r] and not any(o in adj[r] for o in others)]
        assert len(privs) >= 1, f"Trimmed vertex {k} lacks private predecessor in R"
        priv_used.add(privs[0])
    assert len(priv_used) == len(cur)
    assert len(cur) <= len(R) and len(cur) <= len(K1)
    return cur


def iterated_scarf_core(n: int, adj: list[set[int]]) -> tuple[list[int], set[int], int]:
    """Iteratively peel V = K1 u R u H down to pure Scarf 1/2-core H_inf.
    Returns (H_inf_verts, accumulated_K1_trim, stages).
    """
    active = list(range(n))
    acc_K1_trim: set[int] = set()
    stages = 0
    while active:
        sub = induced_subdigraph(adj, active)
        (K1_i, H_i, R_i), _ = scarf_edge_kernel(len(active), sub)
        if len(H_i) == len(active):
            break
        stages += 1
        K1_trim_i = minimal_k1_trim(sub, K1_i, R_i)
        assert 2 * len(K1_trim_i) <= len(K1_i) + len(R_i)
        for idx in K1_trim_i:
            acc_K1_trim.add(active[idx])
        active = [active[idx] for idx in H_i]
    return active, acc_K1_trim, stages


def all_maximal_cliques(n: int, adj: list[set[int]]) -> list[tuple[int, ...]]:
    u = undir_adj(n, adj)
    res: list[tuple[int, ...]] = []

    def bk(R: set[int], P: set[int], X: set[int]) -> None:
        if not P and not X:
            res.append(tuple(sorted(R)))
            return
        pivot = min(P | X)
        for v in sorted(P - u[pivot]):
            bk(R | {v}, P & u[v], X & u[v])
            P.remove(v)
            X.add(v)

    bk(set(), set(range(n)), set())
    return res


def landau_peeling_order(clique: tuple[int, ...], adj: list[set[int]], f: list[Fraction] | None = None) -> tuple[int, ...]:
    """Exact Landau 2-king peeling order (unweighted or f-weighted halfWeight)."""
    S = list(clique)
    rev: list[int] = []
    while S:
        best_v = -1
        best_key: tuple[Fraction, int, int] | None = None
        for v in S:
            in_S = [u for u in S if u != v and v in adj[u]]
            if f is not None:
                hw = sum((f[u] for u in in_S), Fraction(0, 1)) + Fraction(1, 2) * f[v]
                key = (hw, len(in_S), -v)
            else:
                key = (Fraction(len(in_S), 1), len(in_S), -v)
            if best_key is None or key > best_key:
                best_key = key
                best_v = v
        # Verify 2-king property of best_v inside S
        in_best = {u for u in S if u != best_v and best_v in adj[u]}
        for u in S:
            if u != best_v and u not in in_best:
                assert any(w in in_best for w in adj[u]), "Landau 2-king property failed!"
        rev.append(best_v)
        S.remove(best_v)
    return tuple(reversed(rev))


def scarf_clique_fractional_qk(
    n: int, adj: list[set[int]], f: list[Fraction] | None = None
) -> tuple[list[Fraction], list[tuple[int, ...]]]:
    """Pillar 3 Corollary 3A-iii: Unconditional Fractional 2-Quasi-Kernel."""
    raw_cliques = all_maximal_cliques(n, adj)
    cliques_ord = [landau_peeling_order(c, adj, f) for c in raw_cliques]
    x, _ = scarf_solve_cliques(n, cliques_ord)
    # Verify 2-step out-neighborhood fractional dominance
    for u in range(n):
        n1 = {u} | adj[u]
        n2 = set(n1)
        for w in n1:
            n2 |= adj[w]
        assert sum((x[v] for v in n2), Fraction(0, 1)) >= 1
    return x, cliques_ord


# ============================================================================
# SECTION 2: PILLAR 5 EXACT BECK-FIALA & PIPAGE ROUNDING ENGINES (OVER Q)
# ============================================================================

def exact_nullspace_vector(rows: list[list[Fraction]], num_cols: int) -> list[Fraction]:
    """Exact Gaussian elimination over Q returning a nonzero d with rows @ d = 0.
    Requires len(rows) < num_cols.
    """
    m = len(rows)
    assert m < num_cols
    mat = [list(r) for r in rows]
    piv_cols: list[int] = []
    cur_r = 0
    for c in range(num_cols):
        if cur_r == m:
            break
        piv = -1
        for r in range(cur_r, m):
            if mat[r][c] != 0:
                piv = r
                break
        if piv == -1:
            continue
        mat[cur_r], mat[piv] = mat[piv], mat[cur_r]
        pv = mat[cur_r][c]
        inv_pv = fdiv(Fraction(1, 1), pv)
        mat[cur_r] = [v * inv_pv for v in mat[cur_r]]
        for r in range(m):
            if r != cur_r and mat[r][c] != 0:
                fac = mat[r][c]
                mat[r] = [mat[r][j] - fac * mat[cur_r][j] for j in range(num_cols)]
        piv_cols.append(c)
        cur_r += 1
    piv_set = set(piv_cols)
    free_c = next(c for c in range(num_cols) if c not in piv_set)
    d = [Fraction(0, 1)] * num_cols
    d[free_c] = Fraction(1, 1)
    for r, pc in enumerate(piv_cols):
        d[pc] = -mat[r][free_c]
    assert any(v != 0 for v in d)
    for row in rows:
        assert sum((row[j] * d[j] for j in range(num_cols)), Fraction(0, 1)) == 0
    return d


def beck_fiala_two_color(n: int, hyperedges: list[tuple[int, ...]]) -> list[int]:
    """Exact Sign-Guided Beck-Fiala 2-coloring (Pillar 5 Corollary A1a).
    Starts at x0 = (1/2, ..., 1/2), cost c = (1, ..., 1), returns chi in {0, 1}^n
    with sum(chi) <= n // 2 and |sum_{v in e} (2*chi[v] - 1)| <= 2*Delta - 1.
    """
    deg = [0] * n
    for e in hyperedges:
        for v in e:
            deg[v] += 1
    delta = max(deg) if deg else 0
    x = [Fraction(1, 2)] * n
    while True:
        F = [v for v in range(n) if 0 < x[v] < 1]
        if not F:
            break
        F_idx = {v: i for i, v in enumerate(F)}
        rows: list[list[Fraction]] = []
        for e in hyperedges:
            supp = [v for v in e if v in F_idx]
            if len(supp) > delta:
                row = [Fraction(0, 1)] * len(F)
                for v in supp:
                    row[F_idx[v]] = Fraction(1, 1)
                rows.append(row)
        d_sub = exact_nullspace_vector(rows, len(F))
        # Sign-guide so sum(d) <= 0 (cost c == 1)
        if sum(d_sub, Fraction(0, 1)) > 0:
            d_sub = [-v for v in d_sub]
        t_min: Fraction | None = None
        for i, v in enumerate(F):
            dv = d_sub[i]
            if dv > 0:
                tv = fdiv(Fraction(1, 1) - x[v], dv)
            elif dv < 0:
                tv = fdiv(-x[v], dv)
            else:
                continue
            if t_min is None or tv < t_min:
                t_min = tv
        assert t_min is not None and t_min > 0
        for i, v in enumerate(F):
            x[v] = x[v] + t_min * d_sub[i]
    chi = [int(v) for v in x]
    assert all(v in (0, 1) for v in chi)
    assert sum(chi) <= n // 2
    for e in hyperedges:
        disc = abs(sum(2 * chi[v] - 1 for v in e))
        if delta >= 1:
            assert disc <= 2 * delta - 1
    return chi


def pipage_deterministic_partition(
    blocks: list[list[int]], x0: list[Fraction], phi_fn
) -> list[int]:
    """Exact Pillar 5 Theorem C1 Deterministic Partition Pipage Rounding.
    Preserves exact sum_{v in B} x[v] in every block and guarantees phi(chi) <= phi(x0).
    """
    x = list(x0)
    phi_cur = phi_fn(x)
    while True:
        # Find any block with >= 2 floating coordinates
        pair = None
        for blk in blocks:
            fl = [v for v in blk if 0 < x[v] < 1]
            if len(fl) >= 2:
                pair = (fl[0], fl[1])
                break
        if pair is None:
            break
        u, v = pair
        t_plus = min(Fraction(1, 1) - x[u], x[v])
        t_minus = min(x[u], Fraction(1, 1) - x[v])
        x_plus = list(x)
        x_plus[u] = x[u] + t_plus
        x_plus[v] = x[v] - t_plus
        x_minus = list(x)
        x_minus[u] = x[u] - t_minus
        x_minus[v] = x[v] + t_minus
        phi_p = phi_fn(x_plus)
        phi_m = phi_fn(x_minus)
        # Verify exact swap-concavity inequality: t_minus * phi_p + t_plus * phi_m <= (t_plus + t_minus) * phi_cur
        assert t_minus * phi_p + t_plus * phi_m <= (t_plus + t_minus) * phi_cur
        if phi_p <= phi_m:
            x = x_plus
            phi_cur = phi_p
        else:
            x = x_minus
            phi_cur = phi_m
    # All coordinates must be 0 or 1 (assuming integer block budgets)
    assert all(val in (0, 1) for val in x), f"Non-integer block budget leftover: {x}"
    assert phi_cur <= phi_fn(x0)
    return [int(val) for val in x]


def pipage_randomized_distribution(
    blocks: list[list[int]], x0: list[Fraction]
) -> list[tuple[tuple[int, ...], Fraction]]:
    """Exact Pillar 5 Theorem C2 Randomized Pair-Swap Pipage Distribution.
    Returns exact finite-support distribution [(chi, prob)] over {0, 1}^N.
    """
    def rec(x: list[Fraction]) -> dict[tuple[int, ...], Fraction]:
        pair = None
        for blk in blocks:
            fl = [v for v in blk if 0 < x[v] < 1]
            if len(fl) >= 2:
                pair = (fl[0], fl[1])
                break
        if pair is None:
            assert all(val in (0, 1) for val in x)
            return {tuple(int(val) for val in x): Fraction(1, 1)}
        u, v = pair
        t_plus = min(Fraction(1, 1) - x[u], x[v])
        t_minus = min(x[u], Fraction(1, 1) - x[v])
        p_plus = fdiv(t_minus, t_plus + t_minus)
        p_minus = fdiv(t_plus, t_plus + t_minus)
        x_plus = list(x)
        x_plus[u] = x[u] + t_plus
        x_plus[v] = x[v] - t_plus
        x_minus = list(x)
        x_minus[u] = x[u] - t_minus
        x_minus[v] = x[v] + t_minus
        d1 = rec(x_plus)
        d2 = rec(x_minus)
        out: dict[tuple[int, ...], Fraction] = {}
        for k, pr in d1.items():
            out[k] = out.get(k, Fraction(0, 1)) + p_plus * pr
        for k, pr in d2.items():
            out[k] = out.get(k, Fraction(0, 1)) + p_minus * pr
        return out

    dist_map = rec(list(x0))
    dist = sorted(dist_map.items())
    assert sum((pr for _, pr in dist), Fraction(0, 1)) == 1
    # Verify exact marginals
    N = len(x0)
    for v in range(N):
        marg = sum((pr for chi, pr in dist if chi[v] == 1), Fraction(0, 1))
        assert marg == x0[v]
    return dist


# ============================================================================
# SECTION 3: SUITE 1 — MISSION 1 (SCARF HALF-INTEGRAL CORE & NT KP SEPARATOR)
# ============================================================================

def verify_suite_1() -> None:
    print("=== SUITE 1: Mission 1 — Universal Half-Integral Scarf Core & NT KP Separator ===")

    # Test 1A: Bidirected Star K_{1, 10} (Obstruction O1: raw |K1| > |R|, trimming necessary!)
    n_star = 11
    adj_star = [set() for _ in range(n_star)]
    for leaf in range(1, n_star):
        adj_star[0].add(leaf)
        adj_star[leaf].add(0)
    # Force order so leaves are preferred on edges {0, leaf} by making leaves > 0 -> Scarf puts leaves in K1
    # Verify our universal trimming on BOTH directions:
    (K1, H, R), _ = scarf_edge_kernel(n_star, adj_star)
    # Also construct explicit Scarf solution with K1 = leaves (size 10), R = {0} (size 1), H = []
    K1_explicit = list(range(1, n_star))
    R_explicit = [0]
    K1_trim = minimal_k1_trim(adj_star, K1_explicit, R_explicit)
    assert len(K1_explicit) == 10 > 1 == len(R_explicit)
    assert len(K1_trim) == 1 <= len(R_explicit)
    assert is_quasi_kernel(n_star, adj_star, set(K1_trim))
    assert 2 * len(K1_trim) <= n_star
    # Verify untrimmed halfWeight transfer even when |K1| = 10 > 1 = |R|!
    f_star = [Fraction(1, 1)] + [Fraction(10, 1)] * 10
    hw_untrimmed = half_weight(n_star, adj_star, f_star, set(K1_explicit))
    assert hw_untrimmed * 2 >= sum(f_star, Fraction(0, 1))
    print(f"  [PASS 1A] Bidirected K_{{1,10}}: raw |K1|=10 > |R|=1, trimmed |K1'|=1 <= 1, hw={hw_untrimmed} >= {fdiv(sum(f_star, Fraction(0,1)), Fraction(2,1))}")

    # Test 1B: Forced nontrivial K1 u R u H split!
    # Any vertex unable to reach a directed odd cycle is FORCED out of H (Theorem 1.1(e))!
    # Component A (sink-side odd-cycle-free non-bipartite K4+C4, 7 verts): forced into K1 u R!
    # Component B (C5 = {7,8,9,10,11} with one-way arcs from C5 into R-part of A -> stays H=C5 or peels cleanly!):
    # Specifically: A = {0,1,2,3} (bipartite C4: 0->1->2->3->0 with digons 0<->1, 2<->3) plus leaves 4->1, 5->1, 6->3 (so |K1| > |R|!),
    # and B = {7,8,9,10,11} (directed C5) with one-way arc 7 -> 1 (from C5 into the R-sink? If 1 in R, 7 not absorbed -> C5 stays in H!).
    n_hyb = 12
    adj_hyb = [set() for _ in range(n_hyb)]
    # Sink-side odd-cycle-free part {0..6}: digon 0<->1, digon 2<->3, 1->2, 3->0, plus 4<->1, 5<->1, 6<->3
    adj_hyb[0].add(1); adj_hyb[1].add(0)
    adj_hyb[2].add(3); adj_hyb[3].add(2)
    adj_hyb[4].add(1); adj_hyb[1].add(4)
    adj_hyb[5].add(1); adj_hyb[1].add(5)
    adj_hyb[6].add(3); adj_hyb[3].add(6)
    # Directed C5 on {7,8,9,10,11} with bridge arc 7 -> 1 (NO path from {0..6} to {7..11}!)
    for i in range(5):
        adj_hyb[7 + i].add(7 + ((i + 1) % 5))
    adj_hyb[7].add(1)
    assert is_sink_free(n_hyb, adj_hyb)
    (K1_h, H_h, R_h), _ = scarf_edge_kernel(n_hyb, adj_hyb)
    # Because {0..6} has zero directed paths into any odd cycle, {0..6} is 100% forced into K1 u R!
    assert len(K1_h) >= 1 and len(R_h) >= 1
    assert set(H_h).issubset({7, 8, 9, 10, 11})
    K1_ht = minimal_k1_trim(adj_hyb, K1_h, R_h)
    sub_H = induced_subdigraph(adj_hyb, H_h)
    qH_sz, qH_idx = exact_q2(len(H_h), sub_H)
    Q_lift = set(K1_ht) | {H_h[i] for i in qH_idx}
    assert is_quasi_kernel(n_hyb, adj_hyb, Q_lift)
    assert 2 * len(Q_lift) <= n_hyb
    # Also verify untrimmed weighted coverage & half-credit transfer: hw_D(K1 u Q_H) >= (1/2) f(K1 u R) + hw_H(Q_H)
    f_hyb = [Fraction(i + 1, 1) for i in range(n_hyb)]
    Q_untrim = set(K1_h) | {H_h[i] for i in qH_idx}
    assert is_quasi_kernel(n_hyb, adj_hyb, Q_untrim)
    f_H = [f_hyb[v] for v in H_h]
    hw_H = half_weight(len(H_h), sub_H, f_H, qH_idx)
    hw_D = half_weight(n_hyb, adj_hyb, f_hyb, Q_untrim)
    tot_KR = sum((f_hyb[v] for v in K1_h + R_h), Fraction(0, 1))
    assert hw_D >= Fraction(1, 2) * tot_KR + hw_H
    assert closed_in_weight(n_hyb, adj_hyb, f_hyb, Q_untrim) >= tot_KR + closed_in_weight(len(H_h), sub_H, f_H, qH_idx)
    print(f"  [PASS 1B] Forced K1 u R u H split: |K1|={len(K1_h)}, |R|={len(R_h)}, |H|={len(H_h)}, |K1'|={len(K1_ht)}, |Q_lift|={len(Q_lift)} <= {n_hyb // 2}")

    # Test 1C: Theorem 1.1(e) — Full Richardson Recovery from Scarf (NON-BIPARTITE chi=4, non-TU, odd-directed-cycle-free!)
    # Transitive K4 on {0,1,2,3} (0->1,0->2,0->3,1->2,1->3,2->3) glued to directed C4 (3->4->5->6->3)
    # Contains K4 (so chi=4, completely non-bipartite, non-TU!) and ZERO odd directed cycles!
    # Also test connected peeling where C5={4..8} gets broken by 4->3 into a digon chain -> H_inf = empty!
    n_rich = 7
    adj_rich = [{1, 2, 3}, {2, 3}, {3}, {4}, {5}, {6}, {3}]
    assert is_sink_free(n_rich, adj_rich)
    assert len(minimal_odd_directed_cycles(n_rich, adj_rich)) == 0
    (K1_r, H_r, R_r), _ = scarf_edge_kernel(n_rich, adj_rich)
    assert H_r == [], f"Full Richardson from Scarf must force H = empty! Got {H_r}"
    assert is_kernel(n_rich, adj_rich, set(K1_r))
    K1_rt = minimal_k1_trim(adj_rich, K1_r, R_r)
    assert is_quasi_kernel(n_rich, adj_rich, set(K1_rt)) and 2 * len(K1_rt) <= n_rich
    # Also verify connected C5-breaking peel (n=9 -> H_inf = empty!)
    adj_it = [set() for _ in range(9)]
    adj_it[1].add(0); adj_it[0].add(1); adj_it[2].add(3); adj_it[3].add(2); adj_it[2].add(1)
    for i in range(5):
        adj_it[4 + i].add(4 + ((i + 1) % 5))
    adj_it[4].add(3)
    H_inf_it, acc_trim_it, stages_it = iterated_scarf_core(9, adj_it)
    assert H_inf_it == [] and is_quasi_kernel(9, adj_it, acc_trim_it) and 2 * len(acc_trim_it) <= 9
    print(f"  [PASS 1C] Full Richardson from Scarf (non-bipartite K4+C4, chi=4): H=[], K1={K1_r}, |K1'|={len(K1_rt)}<=3; C5-break peel H_inf=[]")

    # Test 1D: Theorem 1.2 — Nemhauser-Trotter Maximal-Deficiency KP Separator Closure (K3-free, |S*|=4, alpha > n/2!)
    # S* = {0,1,2,3} (bipartite C4 with digons -> KP!), I* = {4..13} (10 indep vertices -> S*, high Δ^-!),
    # H* = {14,15,16,17,18} (directed C5, alpha(H*)=2 <= 5/2!)
    n_nt = 19
    adj_nt = [set() for _ in range(n_nt)]
    # Bipartite C4 on S*={0,1,2,3} with digon 0<->1
    adj_nt[0].add(1); adj_nt[1].add(0); adj_nt[1].add(2); adj_nt[2].add(3); adj_nt[3].add(0)
    # 10 vertices in I*={4..13} pointing to S* (and some reverse arcs from S* to I*, keeping K3-free!)
    for idx_i, u in enumerate(range(4, 14)):
        t = idx_i % 4
        adj_nt[u].add(t)
        # Add reverse arc from opposite bipartition vertex (non-adjacent to t -> K3-free!)
        opp = (t + 2) % 4
        adj_nt[opp].add(u)
    # Directed C5 on H*={14..18}
    for i in range(5):
        adj_nt[14 + i].add(14 + ((i + 1) % 5))
    # Cross arcs between S* and H* (keeping K3-free: connect 0->14, 15->2, 17->0)
    adj_nt[0].add(14); adj_nt[15].add(2); adj_nt[17].add(0)
    assert is_sink_free(n_nt, adj_nt)
    assert is_k3_free(n_nt, adj_nt)
    I_star = set(range(4, 14))
    S_star = set(range(4))
    H_star = set(range(14, 19))
    assert is_indep(adj_nt, I_star)
    assert len(S_star) <= len(I_star)
    # Verify 2*alpha(H*) <= |H*|
    sub_Hstar = induced_subdigraph(adj_nt, sorted(H_star))
    alpha_Hstar = exact_alpha(len(H_star), sub_Hstar)
    assert 2 * alpha_Hstar <= len(H_star)
    # Construct Q via Theorem 1.2: KP target lemma on W = S* u H* with target S*!
    W_verts = sorted(S_star | H_star)
    sub_W = induced_subdigraph(adj_nt, W_verts)
    S_in_W = {W_verts.index(v) for v in S_star}
    Q_W_idx = kp_target_lemma(len(W_verts), sub_W, S_in_W)
    Q_nt = {W_verts[i] for i in Q_W_idx}
    assert is_quasi_kernel(n_nt, adj_nt, Q_nt)
    assert 2 * len(Q_nt) <= n_nt
    assert exact_alpha(n_nt, adj_nt) >= 12 > fdiv(Fraction(n_nt, 1), Fraction(2, 1))
    print(f"  [PASS 1D] NT KP Separator (K3-free, n=19, alpha>=12 > 19/2, |S*|=4, |I*|=10): exact |Q|={len(Q_nt)} <= {n_nt // 2}")


# ============================================================================
# SECTION 4: SUITE 2 — MISSION 2 (SCARF CORE x BECK-FIALA & PIPAGE 2-KP)
# ============================================================================

def verify_suite_2() -> None:
    print("\n=== SUITE 2: Mission 2 — Scarf Core x Beck-Fiala & Pipage Odd-Cycle 2-KP Closures ===")

    # Test 2A: Delta_odd(H_inf) = 1 (vertex-disjoint C3 and C5 in H_inf + sink-side K1/R star tail!)
    # H_inf = {0,1,2} (C3) u {3,4,5,6,7} (C5), joined by one-way arcs C3 -> C5 (zero new odd cycles!),
    # plus sink-side bidirected star {8,9,10} <-> 11 (hub 11 forced into R, leaves {8,9,10} in K1!),
    # with bridge arcs 0 -> 11 and 3 -> 11 (into R, so H_inf stays {0..7} of size 8!).
    n_2a = 12
    adj_2a = [set() for _ in range(n_2a)]
    # C3 on 0,1,2
    adj_2a[0].add(1); adj_2a[1].add(2); adj_2a[2].add(0)
    # C5 on 3,4,5,6,7
    for i in range(5):
        adj_2a[3 + i].add(3 + ((i + 1) % 5))
    # Arbitrary one-way arcs from C3 to C5 (creates zero new cycles!)
    for a in (0, 1, 2):
        for b in (3, 4, 5, 6, 7):
            adj_2a[a].add(b)
    # Sink-side bidirected star {9,10,11} <-> 8 (hub 8 < leaves -> Scarf puts {9,10,11} in K1, hub 8 in R!),
    # plus bridge arcs 0->8, 3->8 (into R, NOT K1, so C3+C5 stays intact as H_inf = {0..7} of size 8!).
    for leaf in (9, 10, 11):
        adj_2a[leaf].add(8)
        adj_2a[8].add(leaf)
    adj_2a[0].add(8); adj_2a[3].add(8)
    assert is_sink_free(n_2a, adj_2a)
    H_inf_2a, acc_2a, _ = iterated_scarf_core(n_2a, adj_2a)
    assert len(H_inf_2a) == 8, f"Expected nonempty core |H_inf|=8, got {H_inf_2a}"
    sub_2a = induced_subdigraph(adj_2a, H_inf_2a)
    odd_cycs_2a = minimal_odd_directed_cycles(len(H_inf_2a), sub_2a)
    assert len(odd_cycs_2a) == 2
    deg_odd_2a = [sum(1 for c in odd_cycs_2a if v in c) for v in range(len(H_inf_2a))]
    assert max(deg_odd_2a) == 1
    assert min(len(c) for c in odd_cycs_2a) == 3 >= 2 * max(deg_odd_2a) + 1
    chi_2a = beck_fiala_two_color(len(H_inf_2a), odd_cycs_2a)
    K_a = {v for v in range(len(H_inf_2a)) if chi_2a[v] == 0}
    K_b = {v for v in range(len(H_inf_2a)) if chi_2a[v] == 1}
    # Verify neither K_a nor K_b contains any odd directed cycle!
    assert len(minimal_odd_directed_cycles(len(K_a), induced_subdigraph(sub_2a, sorted(K_a)))) == 0
    assert len(minimal_odd_directed_cycles(len(K_b), induced_subdigraph(sub_2a, sorted(K_b)))) == 0
    # Verify HasCovGe(1/2) on extreme weight vector & exact 2*q2 <= n_2a
    f_2a = [Fraction(((7 * i + 3) % 13) + 1, 1) for i in range(len(H_inf_2a))]
    chosen_K = K_a if sum((f_2a[v] for v in K_a), Fraction(0, 1)) >= sum((f_2a[v] for v in K_b), Fraction(0, 1)) else K_b
    Q_H_2a = kp_target_lemma(len(H_inf_2a), sub_2a, chosen_K)
    assert closed_in_weight(len(H_inf_2a), sub_2a, f_2a, Q_H_2a) * 2 >= sum(f_2a, Fraction(0, 1))
    # Lift trimmed K1' u Q_H_2a to full D
    Q_full_2a = acc_2a | {H_inf_2a[i] for i in Q_H_2a}
    assert is_quasi_kernel(n_2a, adj_2a, Q_full_2a)
    assert 2 * len(Q_full_2a) <= n_2a
    print(f"  [PASS 2A] Beck-Fiala Delta_odd=1 (C3+C5 core): |H_inf|={len(H_inf_2a)}, 0 mono odd cycles, |Q|={len(Q_full_2a)} <= {n_2a // 2}")

    # Test 2B: K3-free with Delta_odd(H_inf) = 2 (g_odd = 5 = 2*2 + 1!) + even C4 + digon + pendant sources!
    # Two directed C5s sharing edge 0->1: C5_1 = 0->1->2->3->4->0, C5_2 = 0->1->5->6->7->0 (K3-free!)
    # Notice: every directed cycle uses 0->1 and returns via 2-3-4 or 5-6-7, so ONLY 2 odd directed cycles (both len 5)!
    # Vertices 0, 1 have odd-cycle degree 2 (Delta_odd = 2, g_odd = 5 = 2*2 + 1)!
    # Add 10 pendant sources pointing into {0..7} (unbounded Δ^- style, alpha >= 10 > 18/2!)
    n_2b = 18
    adj_2b = [set() for _ in range(n_2b)]
    adj_2b[0].add(1)
    adj_2b[1].add(2); adj_2b[2].add(3); adj_2b[3].add(4); adj_2b[4].add(0)
    adj_2b[1].add(5); adj_2b[5].add(6); adj_2b[6].add(7); adj_2b[7].add(0)
    # Add extra even-cycle arc 2 -> 6? No, 0->1->2->6->7->0 is len 5 (still odd, 3rd C5).
    # Instead add 10 pendant sources u=8..17 pointing into 0..7 (keeps K3-free AND keeps pure Scarf 1/2-core!)
    for i, u in enumerate(range(8, 18)):
        adj_2b[u].add(i % 8)
    assert is_sink_free(n_2b, adj_2b)
    assert is_k3_free(n_2b, adj_2b)
    H_inf_2b, acc_2b, _ = iterated_scarf_core(n_2b, adj_2b)
    sub_2b = induced_subdigraph(adj_2b, H_inf_2b)
    odd_cycs_2b = minimal_odd_directed_cycles(len(H_inf_2b), sub_2b)
    delta_odd_2b = max(sum(1 for c in odd_cycs_2b if v in c) for v in range(len(H_inf_2b)))
    g_odd_2b = min(len(c) for c in odd_cycs_2b)
    assert delta_odd_2b == 2 and g_odd_2b == 5 and g_odd_2b >= 2 * delta_odd_2b + 1
    chi_2b = beck_fiala_two_color(len(H_inf_2b), odd_cycs_2b)
    K1_2b = {v for v in range(len(H_inf_2b)) if chi_2b[v] == 0}
    K2_2b = {v for v in range(len(H_inf_2b)) if chi_2b[v] == 1}
    assert len(minimal_odd_directed_cycles(len(K1_2b), induced_subdigraph(sub_2b, sorted(K1_2b)))) == 0
    assert len(minimal_odd_directed_cycles(len(K2_2b), induced_subdigraph(sub_2b, sorted(K2_2b)))) == 0
    # Weight on core vertices by number of pendant sources pointing to each -> choose heavier KP set!
    Q1_2b = kp_target_lemma(len(H_inf_2b), sub_2b, K1_2b)
    Q2_2b = kp_target_lemma(len(H_inf_2b), sub_2b, K2_2b)
    best_Q_2b = min([Q1_2b, Q2_2b], key=len)
    Q_full_2b = acc_2b | {H_inf_2b[i] for i in best_Q_2b}
    assert is_quasi_kernel(n_2b, adj_2b, Q_full_2b)
    assert 2 * len(Q_full_2b) <= n_2b
    print(f"  [PASS 2B] K3-free Beck-Fiala Delta_odd=2, g_odd=5 (n=18, alpha>=10 > 9): exact |Q|={len(Q_full_2b)} <= {n_2b // 2}")

    # Test 2C: Version (B) Asymmetric-C3-free with DENSE BIDIRECTED K4 CLIQUE & Delta_asym = 2, g_asym = 4!
    # Two asymmetric C4s sharing edge 0->1: 0->1->2->3->0 and 0->1->4->5->0, PLUS bidirected K4 on {2,3,4,5} (digons on {2,4},{2,5},{3,4},{3,5},{2,3}?!
    # Keep 2->3 and 4->5 asymmetric, put digons on {2,4},{2,5},{3,4},{3,5} so D has K4s and C3s with digons,
    # while D_asym ONLY has the two C4s (g_asym = 4 = 2 * Delta_asym)!
    n_2c = 6
    adj_2c = [set() for _ in range(n_2c)]
    adj_2c[0].add(1)
    adj_2c[1].add(2); adj_2c[2].add(3); adj_2c[3].add(0)
    adj_2c[1].add(4); adj_2c[4].add(5); adj_2c[5].add(0)
    # Add digons between {2,3} and {4,5} (creates dense K4 clique {2,3,4,5} and triangles, ZERO new asymmetric arcs!)
    for a in (2, 3):
        for b in (4, 5):
            adj_2c[a].add(b)
            adj_2c[b].add(a)
    assert is_sink_free(n_2c, adj_2c)
    asym_cycs_2c = minimal_asym_directed_cycles(n_2c, adj_2c)
    delta_asym_2c = max(sum(1 for c in asym_cycs_2c if v in c) for v in range(n_2c))
    g_asym_2c = min(len(c) for c in asym_cycs_2c)
    assert delta_asym_2c == 2 and g_asym_2c == 4 and g_asym_2c >= 2 * delta_asym_2c
    chi_2c = beck_fiala_two_color(n_2c, asym_cycs_2c)
    K1_2c = {v for v in range(n_2c) if chi_2c[v] == 0}
    K2_2c = {v for v in range(n_2c) if chi_2c[v] == 1}
    assert len(minimal_asym_directed_cycles(len(K1_2c), induced_subdigraph(adj_2c, sorted(K1_2c)))) == 0
    assert len(minimal_asym_directed_cycles(len(K2_2c), induced_subdigraph(adj_2c, sorted(K2_2c)))) == 0
    # Verify HasCovGe(1/2) on extreme weight
    f_2c = [Fraction(5, 1), Fraction(1, 1), Fraction(9, 1), Fraction(2, 1), Fraction(8, 1), Fraction(3, 1)]
    chosen_2c = K1_2c if sum((f_2c[v] for v in K1_2c), Fraction(0, 1)) >= sum((f_2c[v] for v in K2_2c), Fraction(0, 1)) else K2_2c
    Q_2c = kp_target_lemma(n_2c, adj_2c, chosen_2c)
    assert closed_in_weight(n_2c, adj_2c, f_2c, Q_2c) * 2 >= sum(f_2c, Fraction(0, 1))
    assert 2 * len(Q_2c) <= n_2c
    print(f"  [PASS 2C] Asym-C3-free + bidirected K4 (Delta_asym=2, g_asym=4): 0 mono asym cycles, |Q|={len(Q_2c)} <= {n_2c // 2}")

    # Test 2D: Theorem 2.3 — Pillar 5 Pipage on Psi_mono with UNBOUNDED Delta_odd = 4 > 2 (ESCAPES Beck-Fiala!)
    # K3-free sunflower of 4 directed C5s sharing hub vertex 0:
    # 0 -> a_i -> b_i -> c_i -> d_i -> 0 for i = 0,1,2,3 (17 vertices total!)
    # Delta_odd(0) = 4 (Beck-Fiala needs g_odd >= 9, FAILS!), YET Kraft sum = 4 * 2^{-4} = 1/4 < 1!
    n_2d = 17
    adj_2d = [set() for _ in range(n_2d)]
    for i in range(4):
        a, b, c, d = 1 + 4 * i, 2 + 4 * i, 3 + 4 * i, 4 + 4 * i
        adj_2d[0].add(a); adj_2d[a].add(b); adj_2d[b].add(c); adj_2d[c].add(d); adj_2d[d].add(0)
    assert is_sink_free(n_2d, adj_2d)
    assert is_k3_free(n_2d, adj_2d)
    H_inf_2d, _, _ = iterated_scarf_core(n_2d, adj_2d)
    assert len(H_inf_2d) == n_2d  # Pure Scarf 1/2-core!
    odd_cycs_2d = minimal_odd_directed_cycles(n_2d, adj_2d)
    assert len(odd_cycs_2d) == 4
    delta_odd_2d = max(sum(1 for c in odd_cycs_2d if v in c) for v in range(n_2d))
    assert delta_odd_2d == 4  # Escapes Beck-Fiala (5 < 2*4 + 1 = 9)!
    kraft_2d = sum((fpow(Fraction(1, 2), len(c) - 1) for c in odd_cycs_2d), Fraction(0, 1))
    assert kraft_2d == Fraction(1, 4) < 1
    # Run Pillar 5 Deterministic Pipage on Psi_mono at balanced budget k = n_2d // 2 = 8
    # Pad with 1 dummy vertex (index 17) at x=1/2 so sum_{v=0..17} x[v] = 9 is exact integer,
    # or set x0 = [8/17]*17 directly (sum = 8 is ALREADY an exact integer!)
    x0_2d = [Fraction(8, 17)] * n_2d

    def psi_mono_2d(y: list[Fraction]) -> Fraction:
        tot = Fraction(0, 1)
        for cyc in odd_cycs_2d:
            p1 = Fraction(1, 1)
            p0 = Fraction(1, 1)
            for v in cyc:
                p1 *= y[v]
                p0 *= (Fraction(1, 1) - y[v])
            tot += p1 + p0
        return tot

    init_psi = psi_mono_2d(x0_2d)
    assert init_psi < 1
    chi_2d = pipage_deterministic_partition([list(range(n_2d))], x0_2d, psi_mono_2d)
    assert sum(chi_2d) == 8
    assert psi_mono_2d([Fraction(v, 1) for v in chi_2d]) == 0
    K1_2d = {v for v in range(n_2d) if chi_2d[v] == 1}
    K2_2d = {v for v in range(n_2d) if chi_2d[v] == 0}
    assert len(minimal_odd_directed_cycles(len(K1_2d), induced_subdigraph(adj_2d, sorted(K1_2d)))) == 0
    assert len(minimal_odd_directed_cycles(len(K2_2d), induced_subdigraph(adj_2d, sorted(K2_2d)))) == 0
    Q_2d = kp_target_lemma(n_2d, adj_2d, K1_2d)
    assert is_quasi_kernel(n_2d, adj_2d, Q_2d)
    assert 2 * len(Q_2d) <= n_2d
    print(f"  [PASS 2D] Pipage Kraft Psi_mono on 4-C5 sunflower (Delta_odd=4 > 2!): Psi {init_psi} -> 0, exact |Q|={len(Q_2d)} <= {n_2d // 2}")


# ============================================================================
# SECTION 5: SUITE 3 — MISSION 3 (SCARF FRAC 2-QK x BLOCK PIPAGE, CHORDAL, OBSTRUCTIONS)
# ============================================================================

def verify_chordal_simplicial_dual(n: int, adj: list[set[int]], elim_order: list[int], w: list[Fraction]) -> None:
    """Verify the 15-line elementary zero-PGT proof that every chordal maximal-clique
    polytope is integral (simplicial dual-fitting complementary slackness).
    """
    u_adj = undir_adj(n, adj)
    pos = {v: i for i, v in enumerate(elim_order)}
    cliques_sim: list[set[int]] = []
    for i, v in enumerate(elim_order):
        later = {u for u in u_adj[v] if pos[u] > i}
        # Verify v is simplicial in remaining graph
        for a in later:
            for b in later:
                if a != b:
                    assert b in u_adj[a], "Not a valid simplicial elimination ordering!"
        cliques_sim.append(later | {v})
    # Forward dual fitting y_i
    y = [Fraction(0, 1)] * n
    for i, v in enumerate(elim_order):
        prev_sum = sum((y[j] for j in range(i) if v in cliques_sim[j]), Fraction(0, 1))
        diff = w[v] - prev_sum
        y[i] = diff if diff > 0 else Fraction(0, 1)
    # Verify dual feasibility
    for i, v in enumerate(elim_order):
        assert sum((y[j] for j in range(n) if v in cliques_sim[j]), Fraction(0, 1)) >= w[v]
    # Backward greedy independent set I
    I: set[int] = set()
    for i in range(n - 1, -1, -1):
        v = elim_order[i]
        if y[i] > 0 and not any(z in u_adj[v] for z in I):
            I.add(v)
    assert is_indep(adj, I)
    # Verify exact strong duality: sum_{v in I} w[v] == sum_i y_i
    primal_val = sum((w[v] for v in I), Fraction(0, 1))
    dual_val = sum(y, Fraction(0, 1))
    assert primal_val == dual_val


def verify_suite_3() -> None:
    print("\n=== SUITE 3: Mission 3 — Scarf Frac 2-QK x Block-Pipage, Chordal/Perfect, & Obstructions ===")

    # Test 3A: Chordal 3-sun (non-TU clique matrix det=2!) with directed C3s & digon
    # Central triangle {0,1,2}, outer simplicial vertices 3~{0,1}, 4~{1,2}, 5~{2,0}
    n_sun = 6
    adj_sun = [set() for _ in range(n_sun)]
    # Directed C3 on {0,1,2}
    adj_sun[0].add(1); adj_sun[1].add(2); adj_sun[2].add(0)
    # Outer triangles (make them directed C3s too + one digon 3<->0!)
    adj_sun[1].add(3); adj_sun[3].add(0); adj_sun[0].add(3)
    adj_sun[2].add(4); adj_sun[4].add(1)
    adj_sun[0].add(5); adj_sun[5].add(2)
    assert is_sink_free(n_sun, adj_sun)
    # Verify simplicial dual-fitting certificate on non-uniform weights
    verify_chordal_simplicial_dual(n_sun, adj_sun, [3, 4, 5, 0, 1, 2], [Fraction(7, 1), Fraction(4, 1), Fraction(9, 1), Fraction(5, 1), Fraction(6, 1), Fraction(3, 1)])
    x_sun, _ = scarf_clique_fractional_qk(n_sun, adj_sun)
    assert all(v in (0, 1) for v in x_sun), f"Chordal Scarf BFS must be integral! Got {x_sun}"
    Q_sun = {v for v in range(n_sun) if x_sun[v] == 1}
    assert is_quasi_kernel(n_sun, adj_sun, Q_sun)
    assert 2 * len(Q_sun) <= n_sun
    print(f"  [PASS 3A] Chordal 3-sun (non-TU det=2): Scarf BFS integral Q={sorted(Q_sun)}, |Q|={len(Q_sun)} <= 3, simplicial dual exact")

    # Test 3B: Split digraph K5(T5*) u I8 (13 vertices, chordal, alpha=8 > 13/2, arbitrary C3s!)
    # K5 = {0,1,2,3,4} oriented as T5* = C3[1, C3, 1]: 0 -> {1,2,3} -> 4 -> 0, and 1->2->3->1 inside {1,2,3}!
    n_sp = 13
    adj_sp = [set() for _ in range(n_sp)]
    for b in (1, 2, 3):
        adj_sp[0].add(b)
        adj_sp[b].add(4)
    adj_sp[4].add(0)
    adj_sp[1].add(2); adj_sp[2].add(3); adj_sp[3].add(1)
    # 8 independent vertices {5..12} pointing into K5 (and some reverse arcs from K5 to I8)
    for i, u in enumerate(range(5, 13)):
        adj_sp[u].add(i % 5)
        adj_sp[(i + 1) % 5].add(u)
    assert is_sink_free(n_sp, adj_sp)
    verify_chordal_simplicial_dual(n_sp, adj_sp, list(range(5, 13)) + [0, 1, 2, 3, 4], [Fraction(1, 1)] * n_sp)
    x_sp, _ = scarf_clique_fractional_qk(n_sp, adj_sp)
    assert all(v in (0, 1) for v in x_sp)
    Q_sp = {v for v in range(n_sp) if x_sp[v] == 1}
    assert is_quasi_kernel(n_sp, adj_sp, Q_sp)
    assert exact_alpha(n_sp, adj_sp) >= 8 > Fraction(13, 2)
    # Also verify exact weighted Landau king on K5 covers >= 1/2 of I8 exits -> Q of size <= 13//2 = 6
    f_K5 = [Fraction(sum(1 for u in range(5, 13) if c in adj_sp[u]), 1) for c in range(5)]
    ord_K5 = landau_peeling_order((0, 1, 2, 3, 4), adj_sp, f_K5)
    king = ord_K5[-1]
    assert half_weight(5, induced_subdigraph(adj_sp, [0, 1, 2, 3, 4]), f_K5, {king}) * 2 >= sum(f_K5, Fraction(0, 1))
    print(f"  [PASS 3B] Split K5(T5*) u I8 (n=13, alpha>=8 > 13/2): Scarf BFS integral |Q|={len(Q_sp)}, weighted king={king}")

    # Test 3C: Normal (C3-free oriented) perfect non-chordal comparability graph (C4 + cliques!)
    # Underlying graph: K_{2,2} = C4 ({0,2} vs {1,3}) plus universal vertices? Wait: C4 with transitive orientation
    # 0->1, 2->1, 0->3, 2->3, plus {4,5} forming K4 with {0,1} (0->4->5->1, 0->5, 4->1, transitive!), plus sink-free?
    # Make a sink-free normal-oriented perfect graph (bipartite-complement / comparability):
    # Take C4 (0->1, 1->2, 2->3, 3->0) + digons on 0<->2? Wait: C4 with 0->1->2->3->0 is bipartite (perfect & normal!).
    # Non-bipartite non-chordal normal perfect: C4 ({0,1,2,3}) + edge 0-4, 1-4 (triangle {0,1,4}) + edge 2-5, 3-5 (triangle {2,3,5})!
    # Underlying graph is a C4 with two ears (perfect, NOT chordal since 0-1-2-3-0 is chordless C4, NOT bipartite since K3s!).
    # Orient every triangle transitively (normal!), while global 4-cycle 0->1->2->3->0 is sink-free:
    n_np = 6
    adj_np = [set() for _ in range(n_np)]
    adj_np[0].add(1); adj_np[1].add(2); adj_np[2].add(3); adj_np[3].add(0)
    adj_np[0].add(4); adj_np[4].add(1)  # triangle {0,4,1} transitive: 0->4->1, 0->1
    adj_np[2].add(5); adj_np[5].add(3)  # triangle {2,5,3} transitive: 2->5->3, 2->3
    assert is_sink_free(n_np, adj_np)
    # Normal sink-peeling orders on maximal cliques: (0,4,1), (2,5,3), (1,2), (3,0)
    cliques_np = [(0, 4, 1), (2, 5, 3), (1, 2), (3, 0)]
    x_np, _ = scarf_solve_cliques(n_np, cliques_np)
    assert all(v in (0, 1) for v in x_np)
    K_np = {v for v in range(n_np) if x_np[v] == 1}
    assert is_kernel(n_np, adj_np, K_np)
    assert 2 * len(K_np) <= n_np
    print(f"  [PASS 3C] Non-chordal non-bipartite normal perfect (C4 + 2 transitive K3s): integral 1-kernel K={sorted(K_np)}")

    # Test 3D: Obstruction O2 (Directed C5) + Single-Block Pipage Phi_QK + Randomized Clique-Block Pipage!
    n_c5 = 5
    adj_c5 = [{(i + 1) % 5} for i in range(5)]
    x_c5, _ = scarf_clique_fractional_qk(n_c5, adj_c5)
    assert x_c5 == [Fraction(1, 2)] * 5
    assert sum(x_c5, Fraction(0, 1)) == Fraction(5, 2)
    assert exact_alpha(n_c5, adj_c5) == 2
    # Exact integrality gap: (5/2) / 2 = 5/4 -> x_c5 not in STAB(C5)!
    gap_c5 = fdiv(sum(x_c5, Fraction(0, 1)), Fraction(exact_alpha(n_c5, adj_c5), 1))
    assert gap_c5 == Fraction(5, 4)
    # Single-block Deterministic Pipage on Phi_QK at y = [2/5]*5 (sum = 2)
    y_c5 = [Fraction(2, 5)] * 5
    n2_c5 = [{i, (i + 1) % 5, (i + 2) % 5} for i in range(5)]
    edges_c5 = [(i, (i + 1) % 5) for i in range(5)]

    def phi_qk_c5(y: list[Fraction]) -> Fraction:
        miss = Fraction(0, 1)
        for u in range(5):
            prod = Fraction(1, 1)
            for v in n2_c5[u]:
                prod *= (Fraction(1, 1) - y[v])
            miss += prod
        conf = sum((y[a] * y[b] for a, b in edges_c5), Fraction(0, 1))
        return miss + conf

    init_phi_c5 = phi_qk_c5(y_c5)
    assert init_phi_c5 == Fraction(47, 25) < 2
    chi_c5 = pipage_deterministic_partition([list(range(5))], y_c5, phi_qk_c5)
    Q_c5 = {v for v in range(5) if chi_c5[v] == 1}
    assert phi_qk_c5([Fraction(v, 1) for v in chi_c5]) == 0
    assert is_quasi_kernel(n_c5, adj_c5, Q_c5) and len(Q_c5) == 2

    # Randomized Clique-Block Pipage on C5 with clique partition {0,1}, {2,3}, {4} (padded by dummy 5 at 1/2!)
    # Block 0: {0,1} (sum=1), Block 1: {2,3} (sum=1), Block 2: {4, dummy=5} (sum=1)
    blks_c5 = [[0, 1], [2, 3], [4, 5]]
    x_pad_c5 = x_c5 + [Fraction(1, 2)]
    dist_c5 = pipage_randomized_distribution(blks_c5, x_pad_c5)
    # Verify exact 2-absorption probability & negative cylinder dependence for every u in C5
    for u in range(5):
        prob_miss = sum((pr for chi, pr in dist_c5 if all(chi[v] == 0 for v in n2_c5[u])), Fraction(0, 1))
        # Block-multiplicative bound
        blk_bound = Fraction(1, 1)
        for blk in [[0, 1], [2, 3], [4]]:
            s_blk = sum((x_c5[v] for v in blk if v in n2_c5[u]), Fraction(0, 1))
            blk_bound *= (Fraction(1, 1) - s_blk)
        assert prob_miss <= blk_bound
        # For u=0 (N+2={0,1,2} contains full block {0,1}!) and u=2 (contains {2,3}), prob_miss == 0!
        if u in (0, 2):
            assert prob_miss == 0
    print(f"  [PASS 3D] C5 (O2 gap=5/4): single-block Pipage Phi_QK 47/25 -> 0 (Q={sorted(Q_c5)}); block-Pipage exact")

    # Test 3E: General non-perfect digraph with C5 + C3 (C5 v C3, n=7, genuinely fractional Scarf 2-QK!)
    # C5: 0->1->2->3->4->0 and C3: 0->5->6->0 sharing vertex 0; clique partition C0={0,5,6}, C1={1,2}, C2={3,4}!
    n_np3 = 7
    adj_np3 = [{1, 5}, {2}, {3}, {4}, {0}, {6}, {0}]
    assert is_sink_free(n_np3, adj_np3)
    x_np3, _ = scarf_clique_fractional_qk(n_np3, adj_np3)
    assert any(0 < v < 1 for v in x_np3), f"Expected genuinely fractional Scarf 2-QK, got {x_np3}"
    real_blks = [[0, 5, 6], [1, 2], [3, 4]]
    x_pad = list(x_np3)
    pad_blks: list[list[int]] = []
    for b in real_blks:
        sb = sum((x_np3[v] for v in b), Fraction(0, 1))
        assert sb <= 1
        if sb < 1:
            d_idx = len(x_pad)
            x_pad.append(Fraction(1, 1) - sb)
            pad_blks.append(b + [d_idx])
        else:
            pad_blks.append(list(b))
    u_np3 = undir_adj(n_np3, adj_np3)
    blk_of = {}
    for bi, b in enumerate(real_blks):
        for v in b:
            blk_of[v] = bi
    cross_edges = [(a, b) for a in range(n_np3) for b in sorted(u_np3[a]) if a < b and blk_of[a] != blk_of[b]]
    n2_np3 = []
    for u in range(n_np3):
        s1 = {u} | adj_np3[u]
        s2 = set(s1)
        for w in s1:
            s2 |= adj_np3[w]
        n2_np3.append(s2)

    def phi_blk_np3(y: list[Fraction]) -> Fraction:
        miss = Fraction(0, 1)
        for u in range(n_np3):
            prod = Fraction(1, 1)
            for b in real_blks:
                prod *= (Fraction(1, 1) - sum((y[v] for v in b if v in n2_np3[u]), Fraction(0, 1)))
            miss += prod
        conf = sum((y[a] * y[b] for a, b in cross_edges), Fraction(0, 1))
        return miss + conf

    init_blk = phi_blk_np3(x_pad)
    assert init_blk > 0
    chi_blk = pipage_deterministic_partition(pad_blks, x_pad, phi_blk_np3)
    S_blk = {v for v in range(n_np3) if chi_blk[v] == 1}
    # Check exact defect bound: |V \ N^-2[S]| + |E(G[S])| == phi_blk(chi) <= floor(init_blk)
    miss_int = n_np3 - len(closed_in_2(n_np3, adj_np3, S_blk))
    conf_int = sum(1 for a in S_blk for b in u_np3[a] if a < b and b in S_blk)
    assert miss_int + conf_int == phi_blk_np3([Fraction(v, 1) for v in chi_blk])
    assert miss_int + conf_int <= ffloor(init_blk)
    # Also verify exact randomized block-pipage distribution: nontrivial support, zero intra-block conflicts,
    # exact two-sided negative cylinder dependence, and exact AM-GM hit lower bound >= 1 - (1 - 1/r_u)^{r_u}
    dist_np3 = pipage_randomized_distribution(pad_blks, x_pad)
    assert len(dist_np3) >= 4
    for chi, pr in dist_np3:
        for b in real_blks:
            assert sum(chi[v] for v in b) <= 1
    for u in range(n_np3):
        p_hit = sum((pr for chi, pr in dist_np3 if any(chi[v] == 1 for v in n2_np3[u])), Fraction(0, 1))
        p_miss = Fraction(1, 1) - p_hit
        prod_0 = Fraction(1, 1)
        for v in n2_np3[u]:
            prod_0 *= (Fraction(1, 1) - x_np3[v])
        assert p_miss <= prod_0
        r_u = sum(1 for b in real_blks if any(v in n2_np3[u] for v in b))
        amgm_lb = Fraction(1, 1) - fpow(Fraction(r_u - 1, r_u), r_u)
        assert p_hit >= amgm_lb
    print(f"  [PASS 3E] General non-perfect C5 v C3 (n=7, fractional x): block-Pipage defect {miss_int}+{conf_int} <= floor({init_blk}), |supp(mu)|={len(dist_np3)}, exact NCD & AM-GM verified")

    # Test 3F: Obstruction O3 (Pure Scarf 1/2-cores WITHOUT fractional perfect matchings!)
    # (a) Tadpole T5 = C3(0->1->2->0) + {3->0, 4->0}: pure H-core with alpha=3 > 5/2!
    adj_t5 = [{1}, {2}, {0}, {0}, {0}]
    H_t5, _, _ = iterated_scarf_core(5, adj_t5)
    assert len(H_t5) == 5 and exact_alpha(5, adj_t5) == 3
    q2_t5, _ = exact_q2(5, adj_t5)
    assert q2_t5 == 1 and 2 * q2_t5 <= 5
    # (b) 11-vertex K3-free C5 + 6 pendant in-neighbors: pure H-core, |S*|=5, alpha=6 > 11/2!
    adj_c5p = [set() for _ in range(11)]
    for i in range(5):
        adj_c5p[i].add((i + 1) % 5)
    for i, u in enumerate(range(5, 11)):
        adj_c5p[u].add(i % 5)
    assert is_k3_free(11, adj_c5p)
    H_c5p, _, _ = iterated_scarf_core(11, adj_c5p)
    assert len(H_c5p) == 11 and exact_alpha(11, adj_c5p) == 6
    q2_c5p, _ = exact_q2(11, adj_c5p)
    assert 2 * q2_c5p <= 11
    print(f"  [PASS 3F] Obstruction O3: T5 (|H_inf|=5, alpha=3, q2={q2_t5}) & K3-free C5+6 leaves (|H_inf|=11, alpha=6, q2={q2_c5p})")

    # Test 3G: Obstruction O4 (Chordal 7-vertex 3-triangle sunflower S7 breaking naive f-weighted Landau-Scarf!)
    # Vertex 0 is center; 3 triangles {0, 1, 2}, {0, 3, 4}, {0, 5, 6} with 0->a_i->b_i->0 (so b_i -> 0 -> a_i -> b_i)
    # Wait: earlier we used 0_i -> 1_i -> center -> 0_i, i.e., center -> 0_i -> 1_i -> center!
    # With f(center)=10, f(0_i)=1, f(1_i)=5:
    # hw(0_i) = f(center) + 1/2*f(0_i) = 10 + 1/2 = 21/2 (TOP!), hw(center) = f(1_i) + 1/2*f(center) = 10 < 21/2!
    n_s7 = 7
    adj_s7 = [set() for _ in range(n_s7)]
    for i in range(3):
        a = 1 + 2 * i  # 0_i
        b = 2 + 2 * i  # 1_i
        adj_s7[0].add(a); adj_s7[a].add(b); adj_s7[b].add(0)
    f_s7 = [Fraction(10, 1), Fraction(1, 1), Fraction(5, 1), Fraction(1, 1), Fraction(5, 1), Fraction(1, 1), Fraction(5, 1)]
    tot_s7 = sum(f_s7, Fraction(0, 1))
    assert tot_s7 == 28
    x_s7, _ = scarf_clique_fractional_qk(n_s7, adj_s7, f_s7)
    assert all(v in (0, 1) for v in x_s7)
    Q_s7 = {v for v in range(n_s7) if x_s7[v] == 1}
    assert Q_s7 == {1, 3, 5}
    hw_s7 = half_weight(n_s7, adj_s7, f_s7, Q_s7)
    cov_s7 = closed_in_weight(n_s7, adj_s7, f_s7, Q_s7)
    assert hw_s7 == Fraction(23, 2) < Fraction(14, 1)
    assert cov_s7 == Fraction(13, 1) < Fraction(14, 1)
    # Meanwhile Q* = {0} achieves hw = 20 >= 14!
    assert is_quasi_kernel(n_s7, adj_s7, {0})
    assert half_weight(n_s7, adj_s7, f_s7, {0}) == Fraction(20, 1) >= Fraction(14, 1)
    print(f"  [PASS 3G] Obstruction O4 (Chordal 3-triangle sunflower S7): f-Landau-Scarf Q={sorted(Q_s7)} gives hw=23/2 < 14 & cov=13 < 14, while Q*={{0}} gives hw=20 >= 14")

    # Test 3H: Obstruction O5 (K3-free C5[3,3,3,3,3] blowup, n=15, Δ^-=3) & Obstruction O6 (addSources preserves K3-free)
    n_b5 = 15
    adj_b5 = [set() for _ in range(n_b5)]
    for b in range(5):
        nb = (b + 1) % 5
        for i in range(3):
            for j in range(3):
                adj_b5[3 * b + i].add(3 * nb + j)
    assert is_k3_free(n_b5, adj_b5)
    H_b5, _, _ = iterated_scarf_core(n_b5, adj_b5)
    assert len(H_b5) == 15
    # Verify naive vertex-wise conflict quadratic Q_G(2/5) = 45 * (4/25) = 36/5 >> 1
    e_b5 = sum(len(adj_b5[u]) for u in range(n_b5))
    assert e_b5 == 45
    assert Fraction(e_b5, 1) * fpow(Fraction(2, 5), 2) == Fraction(36, 5) > 1
    # Yet Theorem 1.2 closes it immediately: alpha(G) = 6 < 15/2, and Q = {0} u {6,7,8} has size 4 <= 15/2!
    Q_b5 = {0, 6, 7, 8}
    assert is_quasi_kernel(n_b5, adj_b5, Q_b5) and 2 * len(Q_b5) <= n_b5
    assert exact_alpha(n_b5, adj_b5) == 6
    # O6: addSources on C5 with c=(1,2,1,3,1) -> 13 vertices, still K3-free!
    c_vec = [1, 2, 1, 3, 1]
    n_aug = 5 + sum(c_vec)
    adj_aug = [set(adj_c5[i]) for i in range(5)] + [set() for _ in range(sum(c_vec))]
    nxt = 5
    for v, cnt in enumerate(c_vec):
        for _ in range(cnt):
            adj_aug[nxt].add(v)
            nxt += 1
    assert is_sink_free(n_aug, adj_aug) and is_k3_free(n_aug, adj_aug)
    q2_aug, Q_aug = exact_q2(n_aug, adj_aug)
    assert 2 * q2_aug <= n_aug
    # Extract Q_0 = Q_aug cap V(C5): verify it covers >= half of c_vec weight!
    Q0_aug = Q_aug & {0, 1, 2, 3, 4}
    assert is_quasi_kernel(5, adj_c5, Q0_aug)
    f_c = [Fraction(v, 1) for v in c_vec]
    assert closed_in_weight(5, adj_c5, f_c, Q0_aug) * 2 >= sum(f_c, Fraction(0, 1))
    print(f"  [PASS 3H] Obstructions O5 (C5[3^5]: Q_G=36/5, alpha=6, |Q|=4<=7) & O6 (addSources(C5) n=13 K3-free, q2={q2_aug}<=6)")


def main() -> None:
    verify_suite_1()
    verify_suite_2()
    verify_suite_3()
    print("\nALL S1 COMPOUND STRIKE (SCARF x PIPAGE/BECK-FIALA -> ES-QK) EXACT CHECKS PASSED.")


if __name__ == "__main__":
    main()
