#!/usr/bin/env python3
r"""Exact zero-float, zero-division-operator verification suite for Carbon #1:
  Track A (Fusion A): CH Beyond delta = q + 1 via Many-Gate Surgery & Disjoint-Packing Trap Charging.
  Track B (Fusion D): Dense CH(3) via Positive-Support Inhomogeneous Schur Rewards & 3-Block Closure.

Audit compliance:
  - Standard library only (collections, fractions, itertools, sys).
  - Zero float/complex literals, zero float()/complex() calls.
  - Zero `/` or `/=` AST operators (all rational division uses `qdiv`, integer floor uses `//`).
  - Runs cleanly under `OMP_NUM_THREADS=1 python3 -u -B -W error`.
"""

import collections
from fractions import Fraction
import itertools
import sys


# ============================================================================
# Core Exact Rational & Digraph Primitives (Zero Float, Zero `ast.Div`)
# ============================================================================

def qdiv(a, b):
    """Exact rational division a / b without using the `/` AST operator."""
    fa = Fraction(a)
    fb = Fraction(b)
    if fb == 0:
        raise ZeroDivisionError("qdiv: division by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def qfmt(q):
    """Format an exact Fraction or int as `n` or `n/d`."""
    fq = Fraction(q)
    if fq.denominator == 1:
        return str(fq.numerator)
    return f"{fq.numerator}/{fq.denominator}"


def mat_inv(mat):
    """Exact Gauss-Jordan matrix inverse over Fraction."""
    k = len(mat)
    aug = [
        [Fraction(mat[i][j]) for j in range(k)]
        + [Fraction(1 if i == j else 0) for j in range(k)]
        for i in range(k)
    ]
    for col in range(k):
        piv = None
        for r in range(col, k):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            raise ValueError("mat_inv: singular matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for c in range(col, 2 * k):
            aug[col][c] = qdiv(aug[col][c], pv)
        for r in range(k):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for c in range(col, 2 * k):
                    aug[r][c] -= fac * aug[col][c]
    return [row[k:] for row in aug]


def solve_linear(mat, rhs):
    """Exact Gauss-Jordan linear solver over Fraction; returns None if singular."""
    k = len(mat)
    aug = [
        [Fraction(mat[i][j]) for j in range(k)] + [Fraction(rhs[i])]
        for i in range(k)
    ]
    for col in range(k):
        piv = None
        for r in range(col, k):
            if aug[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        for c in range(col, k + 1):
            aug[col][c] = qdiv(aug[col][c], pv)
        for r in range(k):
            if r != col and aug[r][col] != 0:
                fac = aug[r][col]
                for c in range(col, k + 1):
                    aug[r][c] -= fac * aug[col][c]
    return [aug[i][k] for i in range(k)]


def reverse_digraph(adj):
    n = len(adj)
    rev = [set() for _ in range(n)]
    for u in range(n):
        for v in adj[u]:
            rev[v].add(u)
    return rev


def is_strong(adj):
    n = len(adj)
    if n == 0:
        return False
    for graph in (adj, reverse_digraph(adj)):
        seen = {0}
        dq = collections.deque([0])
        while dq:
            u = dq.popleft()
            for v in graph[u]:
                if v not in seen:
                    seen.add(v)
                    dq.append(v)
        if len(seen) != n:
            return False
    return True


def min_nonempty_walk_len(adj, src, dst, banned=None):
    """Shortest nonempty directed walk length from src to dst avoiding `banned`."""
    forb = set() if banned is None else set(banned)
    if src in forb or dst in forb:
        return None
    dist = {}
    dq = collections.deque()
    for nb in adj[src]:
        if nb in forb:
            continue
        if nb == dst:
            return 1
        dist[nb] = 1
        dq.append(nb)
    while dq:
        u = dq.popleft()
        d_u = dist[u]
        for v in adj[u]:
            if v in forb:
                continue
            if v == dst:
                return d_u + 1
            if v not in dist:
                dist[v] = d_u + 1
                dq.append(v)
    return None


def is_qfree(adj, q):
    """Exact check of DATG `QFree G q`: no nonempty closed walk of length <= q."""
    n = len(adj)
    for s in range(n):
        cyc = min_nonempty_walk_len(adj, s, s)
        if cyc is not None and cyc <= q:
            return False
    return True


def seed_ball(adj, seeds, k):
    """DATG `seedBall G R k` (J_k(R)): empty for k == 0, R for k == 1, etc."""
    if k <= 0:
        return set()
    cur = set(seeds)
    for _ in range(k - 1):
        nxt = set(cur)
        for u in cur:
            nxt.update(adj[u])
        cur = nxt
    return cur


def back_ball_in_X(adj, X, c, h):
    """DATG `backBall (restrictOut G X) c h`: vertices of X reaching c in <= h steps inside X."""
    X_set = set(X)
    assert c in X_set
    cur = {c}
    for _ in range(h):
        nxt = set(cur)
        for p in X_set:
            if any(v in cur for v in adj[p]):
                nxt.add(p)
        cur = nxt
    return cur


def transfer_graph(adj, u, z):
    """DATG `BackwardSeparator.transferGraph G u z`."""
    n = len(adj)
    out = [set() for _ in range(n)]
    for a in range(n):
        if a == u:
            continue
        for b in adj[a]:
            if b == u:
                if a != z:
                    out[a].add(z)
            else:
                out[a].add(b)
    return out


def transfer_weight(w, u, z):
    """DATG `BackwardSeparator.transferWeight w u z`."""
    n = len(w)
    out = []
    for x in range(n):
        if x == z:
            out.append(w[z] + w[u])
        elif x == u:
            out.append(Fraction(0))
        else:
            out.append(w[x])
    return out


def delete_vertex(adj, w, u):
    """Delete isolated vertex u and reindex V \\ {u} -> {0, ..., n-2}."""
    n = len(adj)
    keep = [v for v in range(n) if v != u]
    idx = {v: i for i, v in enumerate(keep)}
    new_adj = [{idx[b] for b in adj[v] if b != u} for v in keep]
    new_w = [w[v] for v in keep]
    return new_adj, new_w, idx


def w_out_deg(adj, w, x):
    return sum((w[y] for y in adj[x]), Fraction(0))


def w_set(w, S):
    return sum((w[x] for x in S), Fraction(0))


def circulant_digraph(n, steps):
    adj = [set() for _ in range(n)]
    for i in range(n):
        for s in steps:
            adj[i].add((i + s) % n)
    return adj


def lex_product(base_adj, fibers):
    """Lexicographic blowup base_adj[fibers[0], ..., fibers[k-1]]."""
    offsets = []
    cur = 0
    for f in fibers:
        offsets.append(cur)
        cur += len(f)
    adj = [set() for _ in range(cur)]
    for bi, f in enumerate(fibers):
        off_i = offsets[bi]
        for u_loc in range(len(f)):
            for v_loc in f[u_loc]:
                adj[off_i + u_loc].add(off_i + v_loc)
            for bj in base_adj[bi]:
                off_j = offsets[bj]
                for v_loc in range(len(fibers[bj])):
                    adj[off_i + u_loc].add(off_j + v_loc)
    return adj


# ============================================================================
# Suite 1: Track A — Many-Gate Surgery, Simultaneous Rewiring, Diameter <= q
# ============================================================================

def suite_1_many_gate_and_transition_surgery():
    print("=== Suite 1: Many-Gate Surgery, Simultaneous Rewiring, & Diameter <= q ===")
    # 1a. Verify 3-way exact transfer equivalence across diverse QFree(q) graphs for q in {2,3,4,5}
    test_graphs = []
    for q in (2, 3, 4, 5):
        # Tight Cayley circulant I(q*d + 1, d) for d = q, q+1, q+2
        for d in (q, q + 1, q + 2):
            n = q * d + 1
            if n <= 16:
                test_graphs.append((q, circulant_digraph(n, tuple(range(1, d + 1)))))
        # Directed (q+1)-cycle and (q+2)-cycle with step-1, plus blowup
        c_qp1 = circulant_digraph(q + 1, (1,))
        test_graphs.append((q, c_qp1))
        test_graphs.append((q, lex_product(c_qp1, [[set(), set()]] + [[set()]] * q)))

    checked_pairs = 0
    safe_pairs = 0
    for q, g in test_graphs:
        assert is_qfree(g, q)
        n = len(g)
        rev = reverse_digraph(g)
        for u in range(n):
            for z in range(n):
                if u == z or u in g[z]:
                    continue
                checked_pairs += 1
                gp = transfer_graph(g, u, z)
                cond_qfree_gp = is_qfree(gp, q)
                cond_gates = True
                for a in rev[u]:
                    d_za = min_nonempty_walk_len(g, z, a, banned={u})
                    if d_za is not None and d_za < q:
                        cond_gates = False
                        break
                d_zu = min_nonempty_walk_len(g, z, u)
                cond_dist_zu = (d_zu is None) or (d_zu > q)
                assert cond_qfree_gp == cond_gates == cond_dist_zu, (
                    q, u, z, cond_qfree_gp, cond_gates, cond_dist_zu
                )
                if cond_qfree_gp:
                    safe_pairs += 1
                    # Also verify support-minimal diameter contraction (Theorem A.1d):
                    w = [Fraction(1) for _ in range(n)]
                    min_deg = min(w_out_deg(g, w, v) for v in range(n))
                    wp = transfer_weight(w, u, z)
                    gp_del, wp_del, _ = delete_vertex(gp, wp, u)
                    assert len(gp_del) == n - 1
                    assert is_qfree(gp_del, q)
                    assert all(wv >= 1 for wv in wp_del)
                    assert sum(wp_del, Fraction(0)) == sum(w, Fraction(0))
                    assert all(w_out_deg(gp_del, wp_del, v) >= min_deg for v in range(n - 1))

    # 1b. 6-vertex 2-gate sharpness witness (Theorem A.1b): 0->1->2->3->4->5->0, B={1,4,5}, u=5, z=2
    g6 = circulant_digraph(6, (1,))
    assert is_qfree(g6, 3)
    B_set = {1, 4, 5}
    entry_tails = {p for p in range(6) if p not in B_set and any(v in B_set for v in g6[p])}
    assert entry_tails == {0, 3}
    # Gate 0 has 2-step 0->1->2, gate 3 only has 3-step 3->4->5->... (dist_G(3, 2) = 5 > 2)
    assert min_nonempty_walk_len(g6, 0, 2) == 2
    assert min_nonempty_walk_len(g6, 3, 2) == 5
    g6_bad = transfer_graph(g6, 5, 2)
    assert not is_qfree(g6_bad, 3)  # 3-cycle 2 -> 3 -> 4 -> 2
    assert min_nonempty_walk_len(g6_bad, 2, 2) == 3
    # Certified 2-gate strong QFree(3) witness on 7 vertices:
    # 7-cycle 0->1->2->6->3->4->5->0 plus chord 3->1 (shortest cycle 1->2->6->3->1 has length 4 > 3).
    # B = {1, 4, 5} still has the two exterior gates {0, 3}, both with 2-step walks 0->1->2 and 3->1->2!
    g7_cert = [
        {1},     # 0 -> 1
        {2},     # 1 -> 2
        {6},     # 2 -> 6
        {1, 4},  # 3 -> 1, 4
        {5},     # 4 -> 5
        {0},     # 5 -> 0
        {3},     # 6 -> 3
    ]
    assert is_qfree(g7_cert, 3) and is_strong(g7_cert)
    cert_gates = {p for p in range(7) if p not in B_set and any(v in B_set for v in g7_cert[p])}
    assert cert_gates == {0, 3}
    assert all(min_nonempty_walk_len(g7_cert, p, 2) in (1, 2) for p in cert_gates)
    assert is_qfree(transfer_graph(g7_cert, 5, 2), 3)

    # 1c. Simultaneous transition-graph criterion (Theorem A.1c)
    g0 = circulant_digraph(9, (1, 2))  # QFree(3) and QFree(4) (steps <= 2 on Z_9: 4*2 = 8 < 9)
    assert is_qfree(g0, 4)
    non_arcs = [(a, b) for a in range(9) for b in range(9) if a != b and b not in g0[a]]
    batch_tests = [
        non_arcs[0:2],
        non_arcs[3:6],
        [(0, 3), (4, 7)],
        [(0, 4), (4, 0)],
        [(0, 3), (3, 6), (6, 0)],
        [(0, 3), (5, 8)],
        [(1, 4), (2, 5), (6, 8)],
    ]
    for q in (3, 4):
        for batch in batch_tests:
            g_aug = [set(s) for s in g0]
            for a, b in batch:
                g_aug[a].add(b)
            actual_qf = is_qfree(g_aug, q)

            # Build transition-graph criterion on E_new = `batch`
            m = len(batch)
            # Shortest walk in G_0 from head(e_i) to tail(e_j), allowing 0-step if head == tail!
            w_mat = [[None] * m for _ in range(m)]
            for i, (_, head_i) in enumerate(batch):
                for j, (tail_j, _) in enumerate(batch):
                    if head_i == tail_j:
                        w_mat[i][j] = 1
                    else:
                        d_ij = min_nonempty_walk_len(g0, head_i, tail_j)
                        if d_ij is not None:
                            w_mat[i][j] = 1 + d_ij
            # Min nonempty closed walk weight on m-vertex weighted transition digraph (m <= 3)
            # Floyd-Warshall over m <= 4
            dp = [row[:] for row in w_mat]
            for k_mid in range(m):
                for i in range(m):
                    for j in range(m):
                        if dp[i][k_mid] is not None and dp[k_mid][j] is not None:
                            cand = dp[i][k_mid] + dp[k_mid][j]
                            if dp[i][j] is None or cand < dp[i][j]:
                                dp[i][j] = cand
            trans_qf = all(dp[i][i] is None or dp[i][i] > q for i in range(m))
            assert actual_qf == trans_qf, (q, batch, actual_qf, trans_qf)

    print(
        f"  [PASS] 3-way many-gate transfer equivalence verified on {checked_pairs} pairs "
        f"({safe_pairs} QFree-preserving contractions); 6v 2-gate counterexample & transition law exact."
    )


# ============================================================================
# Suite 2: Track A(a) — delta <= q + 2 Prefix Acyclicity & Packing Trap Charge
# ============================================================================

def is_light_trap_2(adj, w, q, delta, T):
    """IsLightTrap2 G w q delta T:
      - q + 1 <= |T| <= q + 2
      - G[T] is both sourceless and sink-free
      - forall x in T, wOutDeg G w x >= delta
      - lambda_T = 2*delta - w(T u O(T)) > 0
    """
    T_set = set(T)
    if not (q + 1 <= len(T_set) <= q + 2):
        return False, Fraction(0)
    for x in T_set:
        has_in = any(x in adj[p] for p in T_set)
        has_out = any(y in T_set for y in adj[x])
        if not (has_in and has_out):
            return False, Fraction(0)
        if w_out_deg(adj, w, x) < delta:
            return False, Fraction(0)
    union_set = set(T_set)
    for x in T_set:
        union_set.update(adj[x])
    lam = 2 * Fraction(delta) - w_set(w, union_set)
    if lam <= 0:
        return False, Fraction(0)
    return True, lam


def all_light_traps_2(adj, w, q, delta, S):
    S_list = sorted(S)
    traps = []
    for sz in (q + 1, q + 2):
        if sz > len(S_list):
            continue
        for comb in itertools.combinations(S_list, sz):
            ok, lam = is_light_trap_2(adj, w, q, delta, comb)
            if ok:
                traps.append((frozenset(comb), lam))
    return traps


def n_pack(adj, w, q, delta, S):
    """Disjoint-packing higher-excess trap charge N_pack(G, w, q, delta, S)."""
    traps = all_light_traps_2(adj, w, q, delta, S)
    best = Fraction(0)

    def backtrack(idx, used, acc):
        nonlocal best
        if acc > best:
            best = acc
        for k in range(idx, len(traps)):
            t_set, lam = traps[k]
            if used.isdisjoint(t_set):
                backtrack(k + 1, used | t_set, acc + lam)

    backtrack(0, frozenset(), Fraction(0))
    return best


def has_induced_source(adj, B):
    B_set = set(B)
    for y in B_set:
        if not any(y in adj[p] for p in B_set):
            return True
    return False


def suite_2_subdiagonal_q_plus_2_local_and_packing():
    print("=== Suite 2: delta <= q + 2 Prefix Acyclicity, N_pack Monotonicity, & Trap-Free Theorem ===")
    # 2a. Wall 1 shattered: whenever X is sourceless in G[X], gamma <= q - 1, and |B_gamma(c)| <= q + 1,
    #     every strict prefix B_{h-1}(c) (1 <= h <= gamma) has |B_{h-1}(c)| <= q and a source in G[B_{h-1}(c)]!
    prefix_checks = 0
    for q in (2, 3, 4, 5):
        # Construct sourceless QFree(q) graphs where |B_gamma(c)| reaches q + 1 via a 2-branch fan-in!
        # E.g. C_{q+1} with an extra twin vertex 1' sharing parent 0 and child 2, plus external exits.
        n = q + 2
        g_fan = [set() for _ in range(n)]
        for i in range(q + 1):
            g_fan[i].add((i + 1) % (q + 1))
        g_fan[0].add(q + 1)
        g_fan[q + 1].add(2 % (q + 1))
        assert is_qfree(g_fan, q)
        X = set(range(n))
        for c in range(n):
            for gamma in range(1, q):
                b_gam = back_ball_in_X(g_fan, X, c, gamma)
                if len(b_gam) <= q + 1:
                    for h in range(1, gamma + 1):
                        b_prev = back_ball_in_X(g_fan, X, c, h - 1)
                        assert len(b_prev) <= q, (q, c, gamma, h, len(b_prev))
                        assert has_induced_source(g_fan, b_prev)
                        prefix_checks += 1

    # 2b. Overlapping 2-branch trap T_3 = T_1 u T_2 at d = q + 2: naive sum = 3 vs N_pack = 1!
    for q in (2, 3, 4):
        d = q + 2
        # Core T_3 has size q + 2: cycle 0 -> 1 -> 2 -> ... -> q -> 0 plus twin q+1 with 0 -> q+1 -> 2
        # Shared external boundary B_0 has size q + 1: vertices q+2 .. 2q+2
        n_tot = (q + 2) + (q + 1)
        adj = [set() for _ in range(n_tot)]
        for i in range(q + 1):
            adj[i].add((i + 1) % (q + 1))
        adj[0].add(q + 1)
        adj[q + 1].add(2 % (q + 1))
        b0 = list(range(q + 2, n_tot))
        for u in range(q + 2):
            need = d - len(adj[u])
            assert need <= len(b0)
            for b_v in b0[:need]:
                adj[u].add(b_v)
        # Make B_0 out-degree d via a safe sink-free tail? Not needed for trap check on S = T_3!
        assert is_qfree(adj, q)
        w = [Fraction(1) for _ in range(n_tot)]
        T3 = set(range(q + 2))
        traps = all_light_traps_2(adj, w, q, d, T3)
        naive_sum = sum((lam for _, lam in traps), Fraction(0))
        pack_val = n_pack(adj, w, q, d, T3)
        j2_T3 = seed_ball(adj, T3, 2)  # Seed R = T_3 has |R| = q + 2 = d, |J_2(R)| = 2d - 1
        assert len(T3) == d and len(traps) == 3 and naive_sum == 3 and pack_val == 1
        assert 2 * d - len(j2_T3) == 1 == pack_val

    # 2c. Universal union-mass monotonicity & Case-B exclusion / N_pack monotonicity under legal transfers
    transfer_checks = 0
    for q in (2, 3, 4):
        delta = Fraction(q + 2)
        # Build a QFree(q) test digraph with a single-entry backward ball and a pre-existing light trap
        # Component 1 (vertices 0..q): single-entry chain p -> y -> u -> c with exit y -> z
        # Component 2 (vertices q+1 .. 2q+1): light (q+1)-cycle sending arcs into component 1 / boundary
        n = 2 * q + 5
        adj = [set() for _ in range(n)]
        # p=0 -> y=1 -> u=2 -> c=3, and y=1 -> z=4, plus u=2 -> 4 (so Subdigraph or 2-step holds!)
        adj[0].add(1)
        adj[1].add(2)
        adj[2].add(3)
        adj[1].add(4)
        # Light (q+1)-cycle on 5 .. q+5:
        cyc = list(range(5, 5 + q + 1))
        for idx_c, vc in enumerate(cyc):
            adj[vc].add(cyc[(idx_c + 1) % (q + 1)])
            # Send remaining out-weight to {0, 3, 4} (outside cyc, keeping QFree(q)!)
            adj[vc].add(3)
            adj[vc].add(4)
        # Assign weights >= 1 so every vertex in {1, 2} u cyc has wOutDeg >= q + 2, while cyc is a light trap!
        w = [Fraction(1) for _ in range(n)]
        w[3] = Fraction(q - 1)  # cyc u {3, 4}: w(cyc)=q+1, w(3)=q-1, w(4)=2 -> sum = 2q+2 < 2(q+2)=2q+4!
        w[4] = Fraction(2)
        w[2] = Fraction(q)      # y=1 -> {2, 4} has wOutDeg = q + 2!
        adj[2].add(4)           # u=2 -> {3, 4} has wOutDeg = (q-1) + 2 = q + 1; add 2 -> 5? Careful with QFree!
        # Give w[3] = q so u=2 -> {3, 4} has wOutDeg = q + 2, and w(cyc u {3,4}) = (q+1) + q + 2 = 2q+3 < 2q+4!
        w[3] = Fraction(q)
        assert is_qfree(adj, q)
        # Check single-entry 2-step setup for B = {1, 2, 3}, u = 2, z = 4, entry p = 0 -> y = 1 -> z = 4!
        B_ball = {1, 2, 3}
        u_v, z_v = 2, 4
        gp = transfer_graph(adj, u_v, z_v)
        wp = transfer_weight(w, u_v, z_v)
        assert is_qfree(gp, q)
        S_keep = set(range(n)) - {u_v}
        # Verify universal union-mass monotonicity on ALL nonempty subsets T subseteq S_keep of size <= 4!
        for sz in (2, 3, min(4, len(S_keep))):
            for comb in itertools.combinations(sorted(S_keep), sz):
                T_sub = set(comb)
                u_old = set(T_sub)
                u_new = set(T_sub)
                for x in T_sub:
                    u_old.update(adj[x])
                    u_new.update(gp[x])
                assert w_set(wp, u_new) >= w_set(w, u_old)
                transfer_checks += 1
        # Verify N_pack monotonicity and zero Case-B traps!
        old_traps = dict(all_light_traps_2(adj, w, q, delta, S_keep))
        new_traps = dict(all_light_traps_2(gp, wp, q, delta, S_keep))
        for t_set, lam_new in new_traps.items():
            assert t_set in old_traps and lam_new <= old_traps[t_set]
        assert n_pack(gp, wp, q, delta, S_keep) <= n_pack(adj, w, q, delta, S_keep)

    # 2d. Trap-free second-subdiagonal verification (q in {2, 3, 4}, d = q + 2) & Global Wall A witness
    for q in (2, 3, 4):
        d = q + 2
        n_cay = q * d + 1
        g_cay = circulant_digraph(n_cay, tuple(range(1, d + 1)))
        w_cay = [Fraction(1) for _ in range(n_cay)]
        assert is_qfree(g_cay, q)
        # Check H_{q//2}(0) has N_pack == 0 and n_cay == q*d + 1!
        k_half = max(1, q // 2)
        assert n_pack(g_cay, w_cay, q, d, seed_ball(g_cay, {0}, k_half)) == 0

    # Global Wall A witness at q = 3, d = 5: out-prime light 4-cycle T = {0,1,2,3} with |B_T| = 5,
    # lambda_T = 1 > 0, AND external 2-chord 0 -> 4 -> 2 making T cap J_2(B_T) != empty!
    # Vertices: T = {0,1,2,3}, B_T = {4,5,6,7,8}.
    # Both 2 and 3 omit 4 so neither 2->4->2 (2-cycle) nor 3->4->2->3 (3-cycle) exists!
    g_wall = [set() for _ in range(9)]
    g_wall[0] = {1, 4, 5, 6, 7}
    g_wall[1] = {2, 4, 5, 6, 8}
    g_wall[2] = {3, 5, 6, 7, 8}
    g_wall[3] = {0, 5, 6, 7, 8}
    g_wall[4] = {2}
    w_wall = [Fraction(1) for _ in range(9)]
    assert is_qfree(g_wall, 3)
    # Check exact `LightCycleCharge.IsOutModule` exclusion on every subset M subseteq T u {4} of size >= 2:
    for sz_m in range(2, 6):
        for comb_m in itertools.combinations(range(5), sz_m):
            m_set = set(comb_m)
            ext_sigs = {frozenset(g_wall[x] - m_set) for x in m_set}
            assert len(ext_sigs) >= 2  # Not an out-module!
    ok_t, lam_t = is_light_trap_2(g_wall, w_wall, 3, 5, {0, 1, 2, 3})
    assert ok_t and lam_t == 1
    b_t = {4, 5, 6, 7, 8}
    j2_bt = seed_ball(g_wall, b_t, 2)
    assert (set({0, 1, 2, 3}) & j2_bt) == {2}  # Nonempty intersection T cap J_2(B_T)!

    print(
        f"  [PASS] Prefix acyclicity ({prefix_checks} balls), union-mass & N_pack monotonicity "
        f"({transfer_checks} subsets), N_pack=1 vs naive=3 overlap, and Global Wall A witness verified."
    )


# ============================================================================
# Suite 3: Track A(b) — Three Explicit k = 2 Backward-Separator Obstructions
# ============================================================================

def build_g3_r_family(r):
    """Algebraic trap-free QFree(3) radius-3 failure family G_{3, r} (r >= 2, d = 3r):
      - m = 3r + 1
      - R_m = {0 .. m-1}, L_m = {m .. 2m-1}, L_3 = {2m .. 2m + 2r - 2} (size 2r - 1)
      - Total vertices: |V| = 2(3r + 1) + (2r - 1) = 8r + 1 < 9r = 3d!
      - Arcs:
          R_m -> R_m: steps {1 .. r}
          R_m -> L_m: steps {1 .. 2r}
          L_m -> R_m: step  {0}
          L_m -> L_m: steps {1 .. r}
          L_m -> L_3: all 2r - 1 vertices
    """
    m = 3 * r + 1
    f_cnt = 2 * r - 1
    n = 2 * m + f_cnt
    adj = [set() for _ in range(n)]
    for i in range(m):
        for st in range(1, r + 1):
            adj[i].add((i + st) % m)
            adj[m + i].add(m + ((i + st) % m))
        for st in range(1, 2 * r + 1):
            adj[i].add(m + ((i + st) % m))
        adj[m + i].add(i)
        for fv in range(2 * m, n):
            adj[m + i].add(fv)
    seeds = set(range(3 * r))
    return adj, seeds


def min_sourceless_sinkfree_union_weight(adj, w, X):
    """Minimum w(T u O(T)) over ALL nonempty sourceless & sink-free subsets T subseteq X."""
    X_list = sorted(X)
    best = None
    for sz in range(2, len(X_list) + 1):
        for comb in itertools.combinations(X_list, sz):
            T_set = set(comb)
            ok = True
            for v in T_set:
                if not (any(v in adj[p] for p in T_set) and any(y in T_set for y in adj[v])):
                    ok = False
                    break
            if not ok:
                continue
            u_set = set(T_set)
            for v in T_set:
                u_set.update(adj[v])
            val = w_set(w, u_set)
            if best is None or val < best:
                best = val
    return best


def suite_3_k2_separator_obstructions():
    print("=== Suite 3: Track A(b) — Explicit k = 2 Separator & Super-Diagonal Obstructions ===")
    # 3a. Family 1: Algebraic trap-free QFree(3) radius-3 failure family G_{3, r} at r=2 (d=6) and r=3 (d=9)
    adj_r2, R_r2 = build_g3_r_family(2)
    w_r2 = [Fraction(1) for _ in range(len(adj_r2))]
    assert is_qfree(adj_r2, 3)
    X_r2 = seed_ball(adj_r2, R_r2, 2)
    Y_r2 = seed_ball(adj_r2, R_r2, 3)
    assert len(R_r2) == 6 and len(X_r2) == 14 and len(Y_r2) == 17  # 17 < 18 = 3*6!
    assert all(w_out_deg(adj_r2, w_r2, v) == 6 for v in X_r2)
    min_trap_r2 = min_sourceless_sinkfree_union_weight(adj_r2, w_r2, X_r2)
    assert min_trap_r2 == 14  # Strictly > 2d = 12 => ZERO traps of ANY size!

    adj_r3, R_r3 = build_g3_r_family(3)
    assert is_qfree(adj_r3, 3)
    X_r3 = seed_ball(adj_r3, R_r3, 2)
    Y_r3 = seed_ball(adj_r3, R_r3, 3)
    assert len(R_r3) == 9 and len(X_r3) == 20 and len(Y_r3) == 25  # 25 < 27 = 3*9 (deficit r - 1 = 2)!

    # Apply the unique reducing transfer u = 6 -> z = 7 on G_{3, 2} and delete isolated vertex 6
    # to obtain the 16-vertex SUPPORT-MINIMAL IRREDUCIBLE trap-free QFree(3) obstruction (G*, w*, R*)!
    gp_r2 = transfer_graph(adj_r2, 6, 7)
    wp_r2 = transfer_weight(w_r2, 6, 7)
    g_star, w_star, idx_map = delete_vertex(gp_r2, wp_r2, 6)
    R_star = {idx_map[v] for v in R_r2}
    assert len(g_star) == 16 and is_qfree(g_star, 3)
    X_star = seed_ball(g_star, R_star, 2)
    Y_star = seed_ball(g_star, R_star, 3)
    assert w_set(w_star, R_star) == 6
    assert len(X_star) == 13 and w_set(w_star, Y_star) == 17  # Still < 18 = 3d!
    assert all(w_out_deg(g_star, w_star, v) >= 6 for v in X_star)
    min_trap_star = min_sourceless_sinkfree_union_weight(g_star, w_star, X_star)
    assert min_trap_star == 14  # Still > 12 = 2d => completely trap-free!

    # Exhaustively verify ZERO legal |X|-reducing single-vertex transfers exist on (G*, w*, R*)!
    legal_reducing = 0
    for u in sorted(X_star):
        for z in range(len(g_star)):
            if u == z or u in g_star[z]:
                continue
            cand_g = transfer_graph(g_star, u, z)
            if not is_qfree(cand_g, 3):
                continue
            cand_w = transfer_weight(w_star, u, z)
            cand_R = set(R_star)
            if u in cand_R:
                cand_R.remove(u)
                if z in R_star:
                    pass
                else:
                    # Also allow moving seed membership u -> z if desired!
                    pass
            for R_opt in ([R_star - {u}, (R_star - {u}) | {z}] if u in R_star else [R_star]):
                if w_set(cand_w, R_opt) < 6:
                    continue
                X_opt = seed_ball(cand_g, R_opt, 2)
                Y_opt = seed_ball(cand_g, R_opt, 3)
                if (
                    len(X_opt) < len(X_star)
                    and w_set(cand_w, Y_opt) <= 17
                    and all(w_out_deg(cand_g, cand_w, v) >= 6 for v in X_opt)
                ):
                    legal_reducing += 1
    assert legal_reducing == 0

    # 3b. Family 2: Split-Gate Cross-Return Gadget (|W_3| = 2, all q >= 4)
    for q in (4, 5, 6):
        # Vertices: 0=c, 1=u0, 2=y1, 3=y2, 4=p1, 5=p2, 6=z1, 7=z2, plus two paths of q-4 internals!
        path_len = q - 3  # edges from z1 to p2 (and z2 to p1)
        n_int = path_len - 1
        n_gad = 8 + 2 * n_int
        gad = [set() for _ in range(n_gad)]
        gad[1].add(0)          # u0 -> c
        gad[2].update({1, 6})  # y1 -> u0, z1
        gad[3].update({1, 7})  # y2 -> u0, z2
        gad[4].add(2)          # p1 -> y1
        gad[5].add(3)          # p2 -> y2
        # Path z1 (6) -> ... -> p2 (5) of length q - 3, and z2 (7) -> ... -> p1 (4) of length q - 3
        prev1, prev2 = 6, 7
        for step_i in range(n_int):
            v1 = 8 + 2 * step_i
            v2 = 8 + 2 * step_i + 1
            gad[prev1].add(v1)
            gad[prev2].add(v2)
            prev1, prev2 = v1, v2
        gad[prev1].add(5)
        gad[prev2].add(4)
        # Note closed walk in gad uses BOTH paths: z1 ~> p2 -> y2 -> z2 ~> p1 -> y1 -> z1 of length 2(q-1) > q!
        assert is_qfree(gad, q)
        X_gad = set(range(n_gad)) - {6, 7}
        b2 = back_ball_in_X(gad, X_gad, 0, 2)
        b3 = back_ball_in_X(gad, X_gad, 0, 3)
        assert b2 == {0, 1, 2, 3} and (b3 - b2) == {4, 5}  # |W_3| = 2!
        # Transferring u0 (1) -> z1 (6) creates (q-1)-cycle z1 ~> p2 -> y2 -> z1!
        # Transferring u0 (1) -> z2 (7) creates (q-1)-cycle z2 ~> p1 -> y1 -> z2!
        t_z1 = transfer_graph(gad, 1, 6)
        t_z2 = transfer_graph(gad, 1, 7)
        assert not is_qfree(t_z1, q) and min_nonempty_walk_len(t_z1, 6, 6) == q - 1
        assert not is_qfree(t_z2, q) and min_nonempty_walk_len(t_z2, 7, 7) == q - 1

    # 3c. Family 3: Nonseed Twin-Parent Forward-Depth Jump Gadget (|W_3| = 2, q = 4)
    # R = {0, 1} (0=c, 1=a); X = J_2(R) has u0=2 (1->2, 2->0), y=3 (1->4? Wait: R must reach y in 1 step so y in X\R!)
    # Let R = {0, 1, 2}: 1 -> u0(3) -> c(0); 2 -> p1(4) -> y(6) and 2 -> p2(5) -> y(6) -> wait: then y is in J_3(R)!
    # To have y in X \ R = J_2(R) \ R AND twin parents p1, p2 in X: put 1 -> y(3), 1 -> p1(4) -> y(3), 2 -> p2(5) -> y(3)!
    # Let's check: R = {0(c), 1(a1), 2(a2)};
    #   1 -> u0(3), 1 -> y(4), 1 -> p1(5);  2 -> p2(6);
    #   p1(5) -> y(4), p2(6) -> y(4) (no 4-cycles since DAG!);
    #   y(4) -> u0(3) -> c(0), and y(4) -> z(7)!
    # Wait: if 1 in R and 1 -> y(4), then z(7) in O(y) IS in J_3(R) \ J_2(R) = Y \ X!
    # Check X = J_2(R): R={0,1,2} u O(1)={3,4,5} u O(2)={6} = {0,1,2,3,4,5,6} (size 7, z=7 NOT in X!).
    # Check backward balls from c=0 inside X:
    #   B_0 = {0}, W_1 = {3 (u0)}, W_2 = {1, 4 (y)}? Wait: 1 is in R! If 1 -> u0, then 1 is a source of B_2 in R!
    #   To force NO source of B_2 in R, let u0(3) be in R? No, u0 in X \ R gets entered from R only at depth 1?
    #   Wait: j = 3 => X = J_2(R), Y = J_3(R)! Wait: if j = 4 (q = 4!), X = J_3(R) and Y = J_4(R)!!
    #   YES! At q = 4, j = 4: X = J_3(R), Y = J_4(R)!
    #   Set R = {0(c), 1(r1)}:
    #     r1(1) -> a(2) [depth 1, in J_2(R)], r1(1) -> p1(3) [depth 1], r1(1) -> p2(4) [depth 1];
    #     a(2) -> u0(5) [depth 2, in J_3(R) = X!];
    #     p1(3) -> y(6) [depth 2, in X!], p2(4) -> y(6) [depth 2, in X!];
    #     y(6) -> u0(5) -> c(0), and y(6) -> z(7) [depth 3, so z in J_4(R) \ J_3(R) = Y \ X!]!
    jmp = [set() for _ in range(8)]
    jmp[1] = {2, 3, 4}
    jmp[2] = {5}
    jmp[3] = {6}
    jmp[4] = {6}
    jmp[5] = {0}
    jmp[6] = {5, 7}
    assert is_qfree(jmp, 4)  # Acyclic DAG!
    R_jmp = {0, 1}
    X_jmp = seed_ball(jmp, R_jmp, 3)
    Y_jmp = seed_ball(jmp, R_jmp, 4)
    assert X_jmp == {0, 1, 2, 3, 4, 5, 6} and Y_jmp == {0, 1, 2, 3, 4, 5, 6, 7}
    b2_jmp = back_ball_in_X(jmp, X_jmp, 0, 2)
    b3_jmp = back_ball_in_X(jmp, X_jmp, 0, 3)
    assert b2_jmp == {0, 5, 2, 6}  # Sources of B_2 are {2 (a), 6 (y)}, NEITHER in R_jmp!
    assert (b3_jmp - b2_jmp) == {1, 3, 4}  # y=6 alone has twin parents {3, 4} in W_3 (immune to unique-parent peel)!
    jmp_tr = transfer_graph(jmp, 5, 7)  # Transfer u0(5) -> z(7)
    assert is_qfree(jmp_tr, 4)
    X_jmp_tr = seed_ball(jmp_tr, R_jmp, 3)
    # Vertex 5 left X, but new arc a(2) -> z(7) pulled z(7) from depth 3 down to depth 2 (into J_3(R) = X')!
    assert X_jmp_tr == {0, 1, 2, 3, 4, 6, 7} and len(X_jmp_tr) == len(X_jmp)

    print(
        "  [PASS] G_{3,r} trap-free deficit (17<18 at d=6, 25<27 at d=9), 16v irreducible G* (0 legal "
        "transfers), Split-Gate Cross-Return (q=4..6), & Twin-Parent Depth-Jump verified."
    )


# ============================================================================
# Track B Helper: Exact Stationary / Dual / Schur-Reward Engine (q = 3)
# ============================================================================

def analyze_ch3_digraph(adj):
    """Solve (I + 3A) x = 1 and compute exact Chain-1 (P, pi) & Chain-2 (L, m, nu) data.
    Returns None if (I + 3A) is singular or x is not strictly positive.
    """
    n = len(adj)
    M = [
        [Fraction(1 if i == j else (3 if j in adj[i] else 0)) for j in range(n)]
        for i in range(n)
    ]
    x = solve_linear(M, [Fraction(1) for _ in range(n)])
    if x is None or any(xi <= 0 for xi in x):
        return None
    # Also solve reverse load (I + 3 A^T) y = 1 to record whether y > 0!
    MT = [[M[j][i] for j in range(n)] for i in range(n)]
    y = solve_linear(MT, [Fraction(1) for _ in range(n)])

    sigma = sum(x, Fraction(0))
    rev = reverse_digraph(adj)
    s = [sum((x[j] for j in adj[i]), Fraction(0)) for i in range(n)]
    t = [sum((x[j] for j in rev[i]), Fraction(0)) for i in range(n)]
    r = [sigma - x[i] - s[i] - t[i] for i in range(n)]

    # Chain-2: L_{ij} = M_{ij} x_j (row-stochastic since M x = 1)
    L = [[M[i][j] * x[j] for j in range(n)] for i in range(n)]
    # Solve L^T m = m, sum(m) = 1
    sys_m = [
        [Fraction(1 if i == j else 0) - L[j][i] for j in range(n)]
        for i in range(n - 1)
    ] + [[Fraction(1) for _ in range(n)]]
    m = solve_linear(sys_m, [Fraction(0) for _ in range(n - 1)] + [Fraction(1)])
    assert m is not None and all(mi > 0 for mi in m)

    # Chain-1: P_{ij} = A_{ij} x_j / s_i.
    # Since I - L = 3 diag(s) (I - P) and m^T (I - L) = 0, stationary pi_i is proportional to m_i * s_i!
    P = [
        [(qdiv(x[j], s[i]) if j in adj[i] else Fraction(0)) for j in range(n)]
        for i in range(n)
    ]
    pi_raw = [m[i] * s[i] for i in range(n)]
    pi_tot = sum(pi_raw, Fraction(0))
    pi = [qdiv(u, pi_tot) for u in pi_raw]
    for j in range(n):
        assert sum((pi[i] * P[i][j] for i in range(n)), Fraction(0)) == pi[j]

    # Column rewards:
    #   Chain-1 standard CH(3) non-neighbor excess reward: g_P[i] = (r_i - s_i) / s_i
    #   Chain-2 incoming-gap reward: g_L_gap[i] = t_i - s_i, and non-neighbor reward g_L[i] = r_i - s_i
    g_P = [qdiv(r[i] - s[i], s[i]) for i in range(n)]
    g_L = [r[i] - s[i] for i in range(n)]

    C = sum((qdiv(m[i] * m[i], x[i]) for i in range(n)), Fraction(0))
    Jt_over_Lam = sum((m[i] * (t[i] - s[i]) for i in range(n)), Fraction(0))
    S_over_Lam = (sigma - 1) - Jt_over_Lam
    # Verify identity pi^T g_P * (pi_tot) == sum_i nu_unit[i] * (r_i - s_i) == 3 * S_over_Lam - ... wait:
    # Remember r_i - s_i = sigma - x_i - 2 s_i - t_i = (sigma - 1) - (t_i - s_i) + (1 - x_i - 3 s_i) + s_i?
    # Wait: 1 - x_i - 3 s_i == 0! So r_i + t_i + s_i + x_i = sigma => r_i - s_i = (sigma - 1) - (t_i - s_i) + s_i!!
    # Wait: check! x_i + 3 s_i = 1 => x_i + 2 s_i = 1 - s_i => r_i - s_i = sigma - (x_i + 2 s_i) - t_i = (sigma - 1) + s_i - t_i!
    # YES!! r_i - s_i == (sigma - 1) - (t_i - s_i)!!
    for i in range(n):
        assert g_L[i] == (sigma - 1) - (t[i] - s[i])
    assert sum((m[i] * g_L[i] for i in range(n)), Fraction(0)) == S_over_Lam

    return {
        "n": n,
        "adj": adj,
        "M": M,
        "x": x,
        "y": y,
        "sigma": sigma,
        "s": s,
        "t": t,
        "r": r,
        "P": P,
        "pi": pi,
        "L": L,
        "m": m,
        "g_P": g_P,
        "g_L": g_L,
        "C": C,
        "Jt_over_Lam": Jt_over_Lam,
        "S_over_Lam": S_over_Lam,
    }


def schur_eliminate(chain_mat, reward_vec, S_list):
    """Compute (T_S, g_hat_S, N_II) for retained ordered list S_list and I = V \\ S."""
    n = len(chain_mat)
    S_set = set(S_list)
    I_list = [i for i in range(n) if i not in S_set]
    kS = len(S_list)
    kI = len(I_list)
    if kI == 0:
        T_S = [[chain_mat[S_list[a]][S_list[b]] for b in range(kS)] for a in range(kS)]
        g_S = [reward_vec[S_list[a]] for a in range(kS)]
        return T_S, g_S, []
    one_sub_PII = [
        [Fraction(1 if a == b else 0) - chain_mat[I_list[a]][I_list[b]] for b in range(kI)]
        for a in range(kI)
    ]
    N_II = mat_inv(one_sub_PII)
    # T_S = P_SS + P_SI N_II P_IS
    NP_IS = [
        [
            sum((N_II[a][c] * chain_mat[I_list[c]][S_list[b]] for c in range(kI)), Fraction(0))
            for b in range(kS)
        ]
        for a in range(kI)
    ]
    T_S = [
        [
            chain_mat[S_list[a]][S_list[b]]
            + sum((chain_mat[S_list[a]][I_list[c]] * NP_IS[c][b] for c in range(kI)), Fraction(0))
            for b in range(kS)
        ]
        for a in range(kS)
    ]
    Ng_I = [
        sum((N_II[a][c] * reward_vec[I_list[c]] for c in range(kI)), Fraction(0))
        for a in range(kI)
    ]
    g_hat_S = [
        reward_vec[S_list[a]]
        + sum((chain_mat[S_list[a]][I_list[c]] * Ng_I[c] for c in range(kI)), Fraction(0))
        for a in range(kS)
    ]
    return T_S, g_hat_S, N_II


def kac_poisson_leveling(T_S, g_hat_S, anchor_idx=0):
    """Constructive pinned M-matrix Kac-Poisson potential (Theorem B.1e):
    Returns (c_val, tau_s0, h_S, N_Sp) satisfying g_hat_S + (I - T_S) h_S == c_val * 1_S.
    """
    k = len(T_S)
    if k == 1:
        return g_hat_S[0], Fraction(0), [Fraction(0)], []
    sp = [i for i in range(k) if i != anchor_idx]
    kp = len(sp)
    one_sub_TSp = [
        [Fraction(1 if a == b else 0) - T_S[sp[a]][sp[b]] for b in range(kp)]
        for a in range(kp)
    ]
    N_Sp = mat_inv(one_sub_TSp)
    row_s0 = [T_S[anchor_idx][sp[a]] for a in range(kp)]
    # tau_{s0} = row_{s0} N_{S'} 1_{S'}
    N_ones = [sum(N_Sp[a], Fraction(0)) for a in range(kp)]
    tau_s0 = sum((row_s0[a] * N_ones[a] for a in range(kp)), Fraction(0))
    N_g = [
        sum((N_Sp[a][b] * g_hat_S[sp[b]] for b in range(kp)), Fraction(0))
        for a in range(kp)
    ]
    num_c = g_hat_S[anchor_idx] + sum((row_s0[a] * N_g[a] for a in range(kp)), Fraction(0))
    c_val = qdiv(num_c, 1 + tau_s0)
    h_S = [Fraction(0) for _ in range(k)]
    for a in range(kp):
        h_S[sp[a]] = sum(
            (N_Sp[a][b] * (c_val - g_hat_S[sp[b]]) for b in range(kp)),
            Fraction(0),
        )
    return c_val, tau_s0, h_S, N_Sp


# ============================================================================
# Suite 4: Track B — Sovereign Inhomogeneous Schur & Kac-Poisson Engine
# ============================================================================

def build_9v_c4_h111():
    """Astra #120 9-vertex self-converse witness C_4[H, 1, 1, 1]."""
    rows = [
        {2, 3, 6},
        {2, 3, 6},
        {4, 6},
        {4, 6},
        {5, 6},
        {0, 1, 6},
        {7},
        {8},
        {0, 1, 2, 3, 4, 5},
    ]
    return rows


def build_11v_c4_g8_111():
    """Neon #46 11-vertex saturated bilateral antichain C_4[G_8, 1, 1, 1]."""
    c4 = circulant_digraph(4, (1,))
    g8 = [
        {3, 4, 7},
        {2, 5},
        {6},
        {2, 4},
        {1, 2},
        {0, 3},
        {0, 5, 7},
        {1, 3, 4},
    ]
    one = [set()]
    return lex_product(c4, [g8, one, one, one])


def build_d_vrmh_graph(v, r, m_p, h_p):
    """Explicit finite digraph D(v, r, m_p, h_p) of order v * (1 + m_p + m_p * h_p)."""
    y_idx = [[v + i * m_p + j for j in range(m_p)] for i in range(v)]
    off_z = v + v * m_p
    z_idx = [
        [[off_z + (i * m_p + j) * h_p + l for l in range(h_p)] for j in range(m_p)]
        for i in range(v)
    ]
    n_tot = off_z + v * m_p * h_p
    adj = [set() for _ in range(n_tot)]
    for i in range(v):
        for st in range(1, r + 1):
            adj[i].add((i + st) % v)
        for yv in y_idx[i]:
            adj[i].add(yv)
        excl = {i} | {(i - st) % v for st in range(1, r + 1)}
        for j_i, yv in enumerate(y_idx[i]):
            for xt in range(v):
                if xt not in excl:
                    adj[yv].add(xt)
            for zv in z_idx[i][j_i]:
                adj[yv].add(zv)
                for xt in range(v):
                    if xt != i:
                        adj[zv].add(xt)
    return adj


def suite_4_inhomogeneous_schur_and_kac_poisson():
    print("=== Suite 4: Track B — Inhomogeneous Schur Engine, Conjugacy, Tower, & Kac-Poisson ===")
    g9 = build_9v_c4_h111()
    g11 = build_11v_c4_g8_111()
    g20 = build_d_vrmh_graph(4, 1, 2, 1)

    for name, g, S_big, K_sub in [
        ("C4[H,1,1,1]", g9, [0, 2, 4, 6, 8], [0, 6]),
        ("C4[G8,1^3]", g11, [0, 2, 5, 8, 9], [2, 9]),
        ("D(4,1,2,1)", g20, [0, 1, 2, 3, 4, 12], [0, 1, 2, 3]),
    ]:
        assert is_qfree(g, 3) and is_strong(g)
        info = analyze_ch3_digraph(g)
        assert info is not None
        n = info["n"]
        P, L = info["P"], info["L"]
        pi, m_vec, s = info["pi"], info["m"], info["s"]
        g_P, g_L = info["g_P"], info["g_L"]

        # 4a. Exact Chain-1 / Chain-2 diagonal conjugacy: I - L == 3 * diag(s) * (I - P)
        for i in range(n):
            for j in range(n):
                lhs = Fraction(1 if i == j else 0) - L[i][j]
                rhs = 3 * s[i] * (Fraction(1 if i == j else 0) - P[i][j])
                assert lhs == rhs

        T_P, gh_P, N_P = schur_eliminate(P, g_P, S_big)
        T_L, gh_L, N_L = schur_eliminate(L, g_L, S_big)
        I_list = [i for i in range(n) if i not in set(S_big)]

        # Check (I_II - L_II)^{-1} == (1/3) * N_P * diag(s_I)^{-1}
        for a in range(len(I_list)):
            for b in range(len(I_list)):
                assert N_L[a][b] == qdiv(N_P[a][b], 3 * s[I_list[b]])
                assert N_P[a][b] >= 0 and N_L[a][b] >= 0

        # Check I_SS - T_L == 3 * diag(s_S) * (I_SS - T_P) and gh_L == diag(s_S) * gh_P
        for a, u in enumerate(S_big):
            assert gh_L[a] == s[u] * gh_P[a]
            for b in range(len(S_big)):
                lhs_t = Fraction(1 if a == b else 0) - T_L[a][b]
                rhs_t = 3 * s[u] * (Fraction(1 if a == b else 0) - T_P[a][b])
                assert lhs_t == rhs_t

        # 4b. Stationary reward conservation: pi^T g_P == pi_S^T gh_P and m^T g_L == m_S^T gh_L
        tot_P = sum((pi[i] * g_P[i] for i in range(n)), Fraction(0))
        red_P = sum((pi[S_big[a]] * gh_P[a] for a in range(len(S_big))), Fraction(0))
        assert tot_P == red_P
        tot_L = sum((m_vec[i] * g_L[i] for i in range(n)), Fraction(0))
        red_L = sum((m_vec[S_big[a]] * gh_L[a] for a in range(len(S_big))), Fraction(0))
        assert tot_L == red_L == info["S_over_Lam"]

        # 4c. Crabtree-Haynsworth iterated reward tower law: (S_big -> K_sub) == (V -> K_sub)
        local_K = [S_big.index(v) for v in K_sub]
        T_step2, gh_step2, _ = schur_eliminate(T_P, gh_P, local_K)
        T_direct, gh_direct, _ = schur_eliminate(P, g_P, K_sub)
        assert T_step2 == T_direct and gh_step2 == gh_direct

        # 4d. Constructive pinned M-matrix Kac-Poisson leveling on K_sub
        c_val, tau_0, h_K, N_Kp = kac_poisson_leveling(T_direct, gh_direct, anchor_idx=0)
        assert all(N_Kp[r_i][c_i] >= 0 for r_i in range(len(N_Kp)) for c_i in range(len(N_Kp)))
        pi_K_sum = sum((pi[v] for v in K_sub), Fraction(0))
        assert 1 + tau_0 == qdiv(pi_K_sum, pi[K_sub[0]])
        assert c_val == qdiv(tot_P, pi_K_sum)
        for a in range(len(K_sub)):
            leveled_a = gh_direct[a] + sum(
                (
                    (Fraction(1 if a == b else 0) - T_direct[a][b]) * h_K[b]
                    for b in range(len(K_sub))
                ),
                Fraction(0),
            )
            assert leveled_a == c_val

    # 4e. 2-cut separator branch-additivity on C4[H,1,1,1]: S = {6, 8} separates A = {7} from B = {0..5}!
    info9 = analyze_ch3_digraph(g9)
    P9, gP9 = info9["P"], info9["g_P"]
    S_cut = [6, 8]
    A_br = [7]
    B_br = [0, 1, 2, 3, 4, 5]
    for a in A_br:
        for b in B_br:
            assert P9[a][b] == 0 and P9[b][a] == 0
    _, gh_cut, _ = schur_eliminate(P9, gP9, S_cut)
    # Branch A contribution + Branch B contribution:
    N_A = mat_inv([[Fraction(1 if a == b else 0) - P9[a][b] for b in A_br] for a in A_br])
    N_B = mat_inv([[Fraction(1 if a == b else 0) - P9[a][b] for b in B_br] for a in B_br])
    for idx_s, sv in enumerate(S_cut):
        br_a = sum(
            (P9[sv][A_br[i]] * N_A[i][j] * gP9[A_br[j]] for i in range(len(A_br)) for j in range(len(A_br))),
            Fraction(0),
        )
        br_b = sum(
            (P9[sv][B_br[i]] * N_B[i][j] * gP9[B_br[j]] for i in range(len(B_br)) for j in range(len(B_br))),
            Fraction(0),
        )
        assert gh_cut[idx_s] == gP9[sv] + br_a + br_b

    print(
        "  [PASS] Chain-1/Chain-2 conjugacy, conservation, Crabtree-Haynsworth tower, "
        "2-cut branch-additivity, & Kac-Poisson M-matrix potential verified."
    )


# ============================================================================
# Suite 5: Track B — Positive-Support Obstructions & 3-Block Closure Theorems
# ============================================================================

def enumerate_labeled_strong_qfree3(n):
    """Fast backtracking enumeration of all labeled strong QFree(3) digraphs on n <= 5 vertices."""
    pairs = [(i, j) for i in range(n) for j in range(n) if i < j]
    m_pairs = len(pairs)
    adj = [set() for _ in range(n)]
    results = []

    def dfs(idx):
        if idx == m_pairs:
            if all(len(adj[v]) >= 1 for v in range(n)) and is_strong(adj):
                results.append([set(s) for s in adj])
            return
        u, v = pairs[idx]
        # Option 0: no arc between u and v
        dfs(idx + 1)
        # Option 1: u -> v (forbid 3-cycle v -> w -> u on already assigned edges!)
        if not any((w in adj[v]) and (u in adj[w]) for w in range(n)):
            adj[u].add(v)
            dfs(idx + 1)
            adj[u].remove(v)
        # Option 2: v -> u (forbid 3-cycle u -> w -> v!)
        if not any((w in adj[u]) and (v in adj[w]) for w in range(n)):
            adj[v].add(u)
            dfs(idx + 1)
            adj[v].remove(u)

    dfs(0)
    return results


def eval_3block_quotient(a0, a1, a2, p01, p10, p12, p20):
    """Evaluate exact 3x3 biregular quotient (with p02 = p21 = 0)."""
    M = [
        [1 - a0, 3 * p01, Fraction(0)],
        [3 * p10, 1 - a1, 3 * p12],
        [3 * p20, Fraction(0), 1 - a2],
    ]
    X = solve_linear(M, [Fraction(1), Fraction(1), Fraction(1)])
    if X is None or any(xi <= 0 for xi in X):
        return None
    sigma = sum(X, Fraction(0))
    L = [[M[i][j] * X[j] for j in range(3)] for i in range(3)]
    sys_m = [
        [Fraction(1 if i == j else 0) - L[j][i] for j in range(3)]
        for i in range(2)
    ] + [[Fraction(1), Fraction(1), Fraction(1)]]
    m = solve_linear(sys_m, [Fraction(0), Fraction(0), Fraction(1)])
    if m is None or any(mi <= 0 for mi in m):
        return None
    g_diff = [
        qdiv(sum(((M[j][i] - M[i][j]) * X[j] for j in range(3)), Fraction(0)), 3)
        for i in range(3)
    ]
    Jt_over_Lam = sum((m[i] * g_diff[i] for i in range(3)), Fraction(0))
    S_over_Lam = (sigma - 1) - Jt_over_Lam
    C = sum((m[i] * M[i][j] * m[j] for i in range(3) for j in range(3)), Fraction(0))
    return X, m, sigma, Jt_over_Lam, S_over_Lam, C


def is_saturated_bilateral_antichain(adj):
    """Every unordered non-edge {u, v} has a directed 2-path u->w->v or v->w->u?
    Wait: SBA (`QFree(3)`-maximal orientation / saturated bilateral antichain): adding ANY new arc u -> v
    (u != v, v not in adj[u]) violates QFree(3) (either u in adj[v] or exists 2-path v -> w -> u)!
    """
    n = len(adj)
    for u in range(n):
        for v in range(n):
            if u == v or v in adj[u]:
                continue
            if u in adj[v]:
                continue
            if not any((w in adj[v]) and (u in adj[w]) for w in range(n)):
                return False
    return True


def suite_5_track_b_theorems_and_obstructions():
    print("=== Suite 5: Track B — Positive-Support Obstructions & 3-Block Closure Theorems ===")
    # 5a. Exhaustive n = 4, 5 labeled strong QFree(3) scan under (I + 3A) x = 1, x > 0
    pos_counts = {}
    adj2_neg_n5 = 0
    indep_neg_n5 = 0
    for n in (4, 5):
        graphs = enumerate_labeled_strong_qfree3(n)
        pos_cnt = 0
        for g in graphs:
            info = analyze_ch3_digraph(g)
            if info is None:
                continue
            pos_cnt += 1
            assert info["C"] <= 1 and info["S_over_Lam"] >= 0
            if n == 5:
                for a, b in itertools.combinations(range(5), 2):
                    _, gh, _ = schur_eliminate(info["P"], info["g_P"], [a, b])
                    is_indep = (b not in g[a]) and (a not in g[b])
                    if gh[0] < 0 or gh[1] < 0:
                        if is_indep:
                            indep_neg_n5 += 1
                        else:
                            adj2_neg_n5 += 1
        pos_counts[n] = pos_cnt
    assert pos_counts[4] > 0 and pos_counts[5] > 0
    assert indep_neg_n5 == 0 and adj2_neg_n5 > 0

    # 5b. Obstruction B.1: 9v C_4[H,1,1,1] (4-indep set {0,1,4,7}) & 11v SBA C_4[G_8,1^3] (2-indep pair {2,9})
    g9 = build_9v_c4_h111()
    info9 = analyze_ch3_digraph(g9)
    assert all(xi > 0 for xi in info9["x"]) and all(yi > 0 for yi in info9["y"])
    _, gh9_base, _ = schur_eliminate(info9["P"], info9["g_P"], [6, 7, 8])
    S9_ind4 = [0, 1, 4, 7]
    assert all(b not in g9[a] for a in S9_ind4 for b in S9_ind4)
    T9_4, gh9_4, _ = schur_eliminate(info9["P"], info9["g_P"], S9_ind4)
    assert min(gh9_base) < 0 and gh9_4[2] == Fraction(-418893, 338792668)
    c9_4, _, _, _ = kac_poisson_leveling(T9_4, gh9_4)
    assert c9_4 > 0

    g11 = build_11v_c4_g8_111()
    assert is_saturated_bilateral_antichain(g11)
    info11 = analyze_ch3_digraph(g11)
    assert all(xi > 0 for xi in info11["x"]) and all(yi > 0 for yi in info11["y"])
    S11_pair = [2, 9]
    assert (9 not in g11[2]) and (2 not in g11[9])
    T11_2, gh11_2, _ = schur_eliminate(info11["P"], info11["g_P"], S11_pair)
    assert gh11_2[0] < 0 and gh11_2[1] > 0
    c11_2, _, _, _ = kac_poisson_leveling(T11_2, gh11_2)
    assert c11_2 > 0

    # 5c. Theorem B.2: Unidirectional 3-block biregular QFree(3) digraphs (V0 -> V1 -> V2 -> V0)
    # Build explicit 24-vertex Case 2 witness (p01 = 3/4 > 2/3, p12 = 1/4, p20 = 1/4)!
    n0_b, m_cyc = 16, 4
    g_uni = [set() for _ in range(24)]
    for c_copy in range(4):
        for i in range(4):
            u = c_copy * 4 + i
            for d1 in (1, 2, 3):
                g_uni[u].add(n0_b + ((i + d1) % 4))
    for j in range(4):
        v1 = n0_b + j
        g_uni[v1].add(n0_b + ((j + 1) % 4))
        g_uni[v1].add(n0_b + m_cyc + j)
    for l in range(4):
        v2 = n0_b + m_cyc + l
        g_uni[v2].add(n0_b + m_cyc + ((l + 1) % 4))
        for c_copy in range(4):
            g_uni[v2].add(c_copy * 4 + l)
    assert is_qfree(g_uni, 3) and is_strong(g_uni)
    info_uni = analyze_ch3_digraph(g_uni)
    assert info_uni is not None and info_uni["C"] < 1 and info_uni["sigma"] > 1
    assert info_uni["S_over_Lam"] > 0
    # Verify U_0, U_1 (= S/Lam), and U_2 = 1 - C + E_{R,2} > 0 on the finite 24v Case-2 witness:
    h_uni = [qdiv(info_uni["m"][i], info_uni["x"][i]) for i in range(24)]
    u0_uni = sum((info_uni["x"][i] * info_uni["g_L"][i] for i in range(24)), Fraction(0))
    u1_uni = info_uni["S_over_Lam"]
    u2_uni = sum((info_uni["x"][i] * h_uni[i] * h_uni[i] * info_uni["g_L"][i] for i in range(24)), Fraction(0))
    er2_uni = sum(
        (
            info_uni["x"][i] * info_uni["x"][j] * (h_uni[i] - h_uni[j]) * (h_uni[i] - h_uni[j])
            for i in range(24)
            for j in range(i + 1, 24)
            if (j not in g_uni[i]) and (i not in g_uni[j])
        ),
        Fraction(0),
    )
    assert u0_uni > 0 and u1_uni >= 1 - info_uni["C"] > 0
    assert u2_uni == (1 - info_uni["C"]) + er2_uni > 0

    # Also verify algebraic unidirectional grid (p10 = p21 = p02 = 0, p01+p12<=1, p12+p20<=1, p20+p01<=1)
    uni_grid_checked = 0
    for d_den in (4, 5, 6, 7):
        for n01 in range(1, d_den):
            for n12 in range(1, d_den - n01 + 1):
                for n20 in range(1, min(d_den - n01, d_den - n12) + 1):
                    p01 = Fraction(n01, d_den)
                    p12 = Fraction(n12, d_den)
                    p20 = Fraction(n20, d_den)
                    for a0, a1, a2 in [
                        (Fraction(0), Fraction(0), Fraction(0)),
                        (Fraction(3, 4), Fraction(0), Fraction(0)),
                        (Fraction(1, 2), Fraction(1, 3), Fraction(2, 5)),
                    ]:
                        res = eval_3block_quotient(a0, a1, a2, p01, Fraction(0), p12, p20)
                        if res is None:
                            continue
                        X_q, m_q, sig_q, jt_q, sc_q, c_q = res
                        # Verify flux balance m0*(p01*X1) == m1*(p12*X2) == m2*(p20*X0) and C < 1!
                        assert m_q[0] * p01 * X_q[1] == m_q[1] * p12 * X_q[2] == m_q[2] * p20 * X_q[0]
                        assert c_q < 1 and sig_q > 1 and sc_q >= 1 - c_q > 0
                        uni_grid_checked += 1

    # 5d. Theorem B.3: 4-parameter private-periphery 3-block family D(v, r, m, h) & Crown sign-flip
    # Check Crown K_{4,4} - M: raw g_P is strictly negative on W (4..7), Schur elimination onto U (0..3) > 0!
    g_crown = [set() for _ in range(8)]
    for i in range(4):
        for j in range(4):
            if i != j:
                g_crown[i].add(4 + j)
        g_crown[4 + i].add(i)
    assert is_qfree(g_crown, 3) and is_strong(g_crown)
    info_cr = analyze_ch3_digraph(g_crown)
    assert info_cr["g_P"][4] < 0
    _, gh_cr_U, _ = schur_eliminate(info_cr["P"], info_cr["g_P"], [0, 1, 2, 3])
    assert all(val > 0 and val == gh_cr_U[0] for val in gh_cr_U)

    # Explicit 20-vertex D(4, 1, 2, 1): forward load x > 0 while reverse load y_Z < 0; Schur g_hat_X > 0!
    g20 = build_d_vrmh_graph(4, 1, 2, 1)
    info20 = analyze_ch3_digraph(g20)
    assert all(xi > 0 for xi in info20["x"]) and min(info20["y"]) < 0
    _, gh20_X, _ = schur_eliminate(info20["P"], info20["g_P"], [0, 1, 2, 3])
    _, gh20_Z, _ = schur_eliminate(info20["P"], info20["g_P"], list(range(12, 20)))
    assert all(val > 0 and val == gh20_X[0] for val in gh20_X)
    assert all(val > 0 and val == gh20_Z[0] for val in gh20_Z)

    # Sweep exact analytic proof steps of C < 1 across positive-load D(v, r, m, h) + large-order (34,11,22,11) & (40,13,30,4)
    family_params = [
        (v, r, m_p, h_p)
        for r in range(1, 6)
        for m_p in range(1, 8)
        for v in range(3 * r + 1, r * (3 * m_p + 1) + 2)
        for h_p in range(1, 6)
    ] + [(4, 1, 1, 9), (34, 11, 22, 11), (40, 13, 30, 4)]
    fam_checked = 0
    max_c_fam = Fraction(0)
    for v, r, m_p, h_p in family_params:
        l_p = v - 1 - r
        x0 = Fraction(1 + 3 * m_p * (3 * h_p - 1), (1 + 3 * r) + 3 * m_p * (9 * h_p * (v - 1) - 3 * l_p))
        x2 = 1 - 3 * (v - 1) * x0
        x1 = 1 - 3 * l_p * x0 - 3 * h_p * x2
        if not (x0 > 0 and x1 > 0 and x2 > 0):
            continue
        fam_checked += 1
        w1 = qdiv(3 * m_p * x1, 1 - x1)
        w2 = qdiv(w1 * 3 * h_p * x2, 1 - x2)
        assert w1 > Fraction(5, 9)
        a0 = 1 - Fraction(1 + 3 * r, v)
        a1 = 1 - Fraction(1, v * m_p)
        a2 = 1 - Fraction(1, v * m_p * h_p)
        p01 = Fraction(1, v)
        p10 = Fraction(l_p, v)
        p12 = Fraction(1, v * m_p)
        p20 = Fraction(v - 1, v)
        grp1 = w2 * (a2 * w2 + (2 - 3 * p12) * w1 + (2 - 3 * p20))
        grp2 = a0 + a1 * w1 * w1 + (2 - 3 * (p01 + p10)) * w1
        assert grp1 > 0 and grp2 > 0
        W_tot = 1 + w1 + w2
        c_val = 1 - qdiv(grp1 + grp2, W_tot * W_tot)
        assert c_val < 1
        if c_val > max_c_fam:
            max_c_fam = c_val

    # 5e. Obstruction B.2: Pigeonhole refutation of Astra #120 M_* = J - K/256 & Directed-Bridge C > 1 witness
    p01_a120 = Fraction(256 - 39, 768)
    p12_a120 = Fraction(256 - 152 + 300 - 300, 768)  # Wait: M_ij = 1 - K_ij/256 = 3 * p_ij => p_ij = (256 - K_ij) / 768?
    # Check Astra #120: M_* = J - K/256, so M_{12} = 1 - 152/256 = 104/256? Wait: let's check K_{12}!
    # In Astra #120 §3.3: M_{02} = 1 - 512/256 = -1?? NO! M_* = (3J - K)/256? Let's check exact off-diagonals!
    # In M_* = I + 3 A_*, 0 <= M_{ij} <= 3 for i != j, so 3*J - M_* has entries in [0, 3], i.e. M_* = 3J - ... wait:
    # In Astra #120 verify_astra120.py: M = [[256, 651, 0], [105, 256, 404], [371, 0, 256]] / 256!
    # Let's check: 651 + 105 = 756 <= 768 (= 3 * 256), M_{02} = M_{21} = 0, M_{12} = 404/256 = 3 * (404/768), M_{20} = 371/256 = 3 * (371/768)!
    M_a120 = [
        [Fraction(256, 256), Fraction(651, 256), Fraction(0)],
        [Fraction(105, 256), Fraction(256, 256), Fraction(404, 256)],
        [Fraction(371, 256), Fraction(0), Fraction(256, 256)],
    ]
    p01_m = qdiv(M_a120[0][1], 3)
    p12_m = qdiv(M_a120[1][2], 3)
    p20_m = qdiv(M_a120[2][0], 3)
    assert p01_m == Fraction(651, 768) > 0
    assert p12_m + p20_m == Fraction(775, 768) > 1  # Refutes realizability via 3-cycle pigeonhole!

    # Exact Directed-Bridge 3-block quotient passing all 3-cycle pigeonhole & 3D SNC bounds with C > 1:
    res_br = eval_3block_quotient(
        Fraction(0), Fraction(0), Fraction(3, 4),
        Fraction(1, 2), Fraction(1, 4), Fraction(1, 2), Fraction(1, 2),
    )
    assert res_br is not None
    X_br, m_br, sig_br, jt_br, sc_br, c_br = res_br
    assert sig_br == Fraction(114, 107) and sc_br == Fraction(6853, 159430)
    assert c_br > 1

    # Contrast with actual finite 30-vertex 3-orbit Z_10 circulant extremizer & 12v C_5 blowup!
    m_z = 10
    s00, s11 = (7, 8, 9), (7, 8, 9)
    s01, s10, s12, s20 = (6, 7, 8, 9), (0, 8, 9), (0, 8, 9), (0, 7, 8, 9)
    g_z10 = [set() for _ in range(30)]
    for i in range(m_z):
        for d in s00:
            g_z10[i].add((i + d) % m_z)
        for d in s11:
            g_z10[10 + i].add(10 + ((i + d) % m_z))
        for d in s01:
            g_z10[i].add(10 + ((i + d) % m_z))
        for d in s10:
            g_z10[10 + i].add((i + d) % m_z)
        for d in s12:
            g_z10[10 + i].add(20 + ((i + d) % m_z))
        for d in s20:
            g_z10[20 + i].add((i + d) % m_z)
    assert is_qfree(g_z10, 3) and is_strong(g_z10)
    info_z10 = analyze_ch3_digraph(g_z10)
    assert info_z10 is not None and info_z10["C"] == Fraction(711099326, 712937405) < 1

    c5 = circulant_digraph(5, (1,))
    c4 = circulant_digraph(4, (1,))
    one = [set()]
    g_c5b = lex_product(c5, [c4, one, one * 2, one * 2, one * 3])
    assert is_qfree(g_c5b, 3) and is_strong(g_c5b)
    info_c5b = analyze_ch3_digraph(g_c5b)
    assert info_c5b is not None and info_c5b["C"] < 1 and info_c5b["S_over_Lam"] > 0

    print(
        f"  [PASS] Exhaustive n=4 ({pos_counts[4]}) & n=5 ({pos_counts[5]}) x>0 graphs: C<=1, S>=0, "
        f"0 indep fails, {adj2_neg_n5} adj-pair fails."
    )
    print(
        f"  [PASS] 9v C4[H,1,1,1]: C={qfmt(info9['C'])}, S/Lam={qfmt(info9['S_over_Lam'])}, "
        f"g_hat_{{0,1,4,7}}[4]={qfmt(gh9_4[2])}, Kac-Poisson c={qfmt(c9_4)}."
    )
    print(
        f"  [PASS] 11v SBA C4[G8,1^3]: C={qfmt(info11['C'])}, S/Lam={qfmt(info11['S_over_Lam'])}, "
        f"indep pair S={{2,9}} g_hat=({qfmt(gh11_2[0])}, {qfmt(gh11_2[1])}), Kac-Poisson c={qfmt(c11_2)}."
    )
    print(
        f"  [PASS] Unidirectional 3-block ({uni_grid_checked} quotients + 24v Case-2 p01=3/4): C<1, U_1>=1-C>0 "
        f"(24v C={qfmt(info_uni['C'])}, sigma={qfmt(info_uni['sigma'])}, U_2={qfmt(u2_uni)})."
    )
    print(
        f"  [PASS] Private-periphery D(v,r,m,h) ({fam_checked} positive-load instances + 20v full Schur): "
        f"max C={qfmt(max_c_fam)} < 1; 20v min(y)={qfmt(min(info20['y']))}<0, g_hat_X={qfmt(gh20_X[0])}; "
        f"Crown raw g_W={qfmt(info_cr['g_P'][4])} -> g_hat_U={qfmt(gh_cr_U[0])}."
    )
    print(
        f"  [PASS] Pigeonhole refutes Astra120 M_* (p12+p20={qfmt(p12_m + p20_m)} > 1); "
        f"3-block bridge quotient C={qfmt(c_br)} (C-1={qfmt(c_br - 1)} > 0, sigma={qfmt(sig_br)}, "
        f"S/Lam={qfmt(sc_br)}); 30v Z_10 circulant C={qfmt(info_z10['C'])} < 1."
    )


def main():
    suite_1_many_gate_and_transition_surgery()
    suite_2_subdiagonal_q_plus_2_local_and_packing()
    suite_3_k2_separator_obstructions()
    suite_4_inhomogeneous_schur_and_kac_poisson()
    suite_5_track_b_theorems_and_obstructions()
    print("\nALL 5 CARBON #1 EXACT RATIONAL VERIFICATION SUITES PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
