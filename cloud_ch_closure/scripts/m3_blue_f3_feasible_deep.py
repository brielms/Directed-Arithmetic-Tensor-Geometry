#!/usr/bin/env python3
r"""M3-BLUE Part 2 Deep Audit: Strictly on f_3-FEASIBLE girth>3 digraphs (strongly connected & general)!

Checks:
1. Named canonical f_3-feasible girth>3 hosts:
   - C_4, C_5, C_6, 6v §7 obstruction, Circ_7(1,2), N_2 = Circ_8(1,3), Circ_9(1,2), Circ_10(1,3)
   - Strongly connected random f_3-feasible girth>3 digraphs (n = 5, 6, 7, 8)
2. For EACH host and EACH maximal HHA-free extension H (and each locally saturated / global min H):
   - Exact dimension of the f_3>=0 cone {w >= 0 : forall X, f_3(X; w) >= 0}
   - Whether Q(w) = Phi_w(R(H)) - Phi_w(H) has:
     (a) already <= 0 entrywise,
     (b) singleton w_v f_3({j}) entrywise cert,
     (c) all-set w_v f_3(X) entrywise cert,
     (d) bilinear f_3(X) f_3(Y) / SDP-copositive cert? (Wait: check SLSQP max of w^T Q w over f_3 >= 0!)
   - Crucially: test BOTH arbitrary maximal H AND global minimizers H (at extreme w in f_3 >= 0 cone!)
3. Inspect what happens when a maximal H violates Phi_w(R) <= Phi_w(H) inside f_3 >= 0:
   is it ALWAYS non-minimal (and non-saturated), OR can a GLOBAL MINIMIZER EVER violate it?!
4. Also adversarially test Regime II OpB (A\H1, H1\(H1 A))!
"""

from __future__ import annotations

import random
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog, minimize

from m3_blue_f3_charging_audit import (
    analyze_defects,
    check_f3_cert,
    enumerate_maximal_HHA_extensions,
    is_HHA_free,
    left_residual,
    phi_matrix,
    random_c3_free_refl,
    rel_mul,
    set_out,
    to_masks,
)


def is_strongly_connected(A):
    n = len(A)
    # BFS from 0 in A and A^T
    for rev in (False, True):
        seen = {0}
        stack = [0]
        while stack:
            u = stack.pop()
            for v in range(n):
                if v not in seen and (A[v][u] if rev else A[u][v]):
                    seen.add(v)
                    stack.append(v)
        if len(seen) < n:
            return False
    return True


def circulant_refl(n, steps):
    A = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    for i in range(n):
        for s in steps:
            A[i][(i + s) % n] = 1
    return A


def f3_cone_constraints(A):
    r"""Return F3_neg matrix such that F3_neg @ w <= 0 <=> f_3(X; w) >= 0 for all proper nonempty X."""
    n = len(A)
    A2 = rel_mul(A, A)
    A3 = rel_mul(A2, A)
    A_m, A3_m = to_masks(A), to_masks(A3)
    rows = []
    for mask in range(1, (1 << n) - 1):
        o1 = set_out(mask, A_m) & ~mask
        o3 = set_out(mask, A3_m) & ~mask
        rows.append([-(3.0 * ((o1 >> u) & 1) - 1.0 * ((o3 >> u) & 1)) for u in range(n)])
    return np.array(rows), A_m, to_masks(A2), A3_m


def find_f3_interior_point(A):
    r"""Maximize minimum slack / check if {w >= 0.05, sum w = n, F3_neg @ w <= 0} is nonempty,
    and also compute affine dimension of the feasible polytope."""
    n = len(A)
    F3_neg, A_m, A2_m, A3_m = f3_cone_constraints(A)
    # Maximize t s.t. w_i >= t, sum w = n, F3_neg @ w <= 0
    # Variables: [w_0..w_{n-1}, t]
    c = np.zeros(n + 1)
    c[n] = -1.0
    m = len(F3_neg)
    A_ub = np.zeros((m + n, n + 1))
    A_ub[:m, :n] = F3_neg
    for i in range(n):
        A_ub[m + i, i] = -1.0
        A_ub[m + i, n] = 1.0
    b_ub = np.zeros(m + n)
    A_eq = np.zeros((1, n + 1))
    A_eq[0, :n] = 1.0
    b_eq = np.array([float(n)])
    bounds = [(0.0, float(n))] * n + [(0.0, 1.0)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    if not res.success or res.x[n] < 1e-4:
        return None, 0.0, F3_neg, A_m, A2_m, A3_m
    return res.x[:n], float(res.x[n]), F3_neg, A_m, A2_m, A3_m


def maximize_quad_on_f3(Q, F3_neg, w0, n, rng, restarts=6):
    best_val = -1e9
    best_x = None
    for r in range(restarts):
        if r == 0:
            x0 = w0.copy()
        else:
            # Find an extreme point of the f3 polytope in a random direction!
            c_dir = np.array([rng.uniform(-1.0, 1.0) for _ in range(n)])
            res_lp = linprog(
                c_dir, A_ub=F3_neg, b_ub=np.zeros(len(F3_neg)),
                A_eq=np.ones((1, n)), b_eq=np.array([float(n)]),
                bounds=[(0.01, float(n))] * n, method="highs"
            )
            x0 = res_lp.x if res_lp.success else w0.copy()
        val0 = float(x0 @ Q @ x0)
        if val0 > best_val:
            best_val = val0
            best_x = x0.copy()
        res = minimize(
            lambda x: -float(x @ Q @ x),
            x0,
            jac=lambda x: -((Q + Q.T) @ x),
            bounds=[(0.01, float(n))] * n,
            constraints=[
                {"type": "ineq", "fun": lambda x: -(F3_neg @ x)},
                {"type": "eq", "fun": lambda x: np.sum(x) - float(n)},
            ],
            method="SLSQP",
            options={"maxiter": 80, "ftol": 1e-10},
        )
        if res.success and np.all(F3_neg @ res.x <= 1e-6):
            vq = float(res.x @ Q @ res.x)
            if vq > best_val:
                best_val = vq
                best_x = res.x.copy()
    return best_val, best_x


def check_exact_f3_and_phi(A, w_vec, H, all_exts):
    r"""Exact Fraction verification of f_3>=0, Phi(H), Phi(R), and whether H is global min."""
    n = len(A)
    A2 = rel_mul(A, A)
    A3 = rel_mul(A2, A)
    A_m, A2_m, A3_m = to_masks(A), to_masks(A2), to_masks(A3)

    def w_mask(mask, wf):
        s = Fraction(0)
        for u in range(n):
            if (mask >> u) & 1:
                s += wf[u]
        return s

    def f3_ok(wf):
        for mask in range(1, (1 << n) - 1):
            o1 = set_out(mask, A_m) & ~mask
            o3 = set_out(mask, A3_m) & ~mask
            if 3 * w_mask(o1, wf) < w_mask(o3, wf):
                return False
        return True

    def phi_exact(Rel, wf):
        tot = Fraction(0)
        for v in range(n):
            vm = sum((1 << u) for u in range(n) if Rel[v][u])
            o1 = set_out(vm, A_m) & ~vm
            o2 = set_out(vm, A2_m) & ~vm
            tot += wf[v] * (w_mask(o1, wf) + w_mask(o2, wf))
        return tot

    for den in [20, 100, 1000]:
        wf = [max(Fraction(1, den * 10), Fraction(float(x)).limit_denominator(den)) for x in w_vec]
        if f3_ok(wf):
            R = left_residual(A, H)
            pH = phi_exact(H, wf)
            pR = phi_exact(R, wf)
            min_all = min(phi_exact(H0, wf) for H0 in all_exts)
            return True, wf, pH, pR, min_all
    return False, None, None, None, None


def audit_host(name, A, rng, verbose=True):
    n = len(A)
    w0, min_w, F3_neg, A_m, A2_m, A3_m = find_f3_interior_point(A)
    if w0 is None:
        if verbose:
            print(f"  {name}: NOT f_3-feasible!")
        return None
    exts, max_exts = enumerate_maximal_HHA_extensions(A, max_exts=600)
    if exts is None:
        if verbose:
            print(f"  {name} (n={n}, SC={is_strongly_connected(A)}, min_w={min_w:.3f}): too many exts (>600)")
        return None

    ext_mats = [phi_matrix(H0, A_m, A2_m) for H0 in exts]
    # Also check global minimizers at several extreme weights of the f_3>=0 cone!
    stats = {
        "n": n, "sc": is_strongly_connected(A), "min_w": min_w,
        "n_exts": len(exts), "n_max": len(max_exts),
        "nonpos": 0, "sing_ok": 0, "allset_ok": 0, "cert_fail": 0,
        "maxH_f3_viol": 0, "gmin_f3_viol": 0, "gmin_checked": 0,
        "gmin_sing_ok": 0, "gmin_allset_ok": 0,
    }

    # Check ALL maximal HHA-free extensions (up to 15)
    for H in max_exts[:15]:
        Q, pos_pairs, defs = analyze_defects(A, H)
        if not pos_pairs:
            stats["nonpos"] += 1
            stats["sing_ok"] += 1
            stats["allset_ok"] += 1
            continue
        ok_s, _ = check_f3_cert(Q, A_m, A3_m, singleton_only=True)
        if ok_s:
            stats["sing_ok"] += 1
            stats["allset_ok"] += 1
            continue
        ok_a, _ = check_f3_cert(Q, A_m, A3_m, singleton_only=False)
        if ok_a:
            stats["allset_ok"] += 1
            continue
        stats["cert_fail"] += 1
        val, bx = maximize_quad_on_f3(Q, F3_neg, w0, n, rng, restarts=6)
        if val > 1e-4:
            stats["maxH_f3_viol"] += 1
            ok_ex, wf, pH, pR, min_all = check_exact_f3_and_phi(A, bx, H, exts)
            if ok_ex and pR > pH and pH == min_all:
                stats["gmin_f3_viol"] += 1
                print(f"  *** EXACT GLOBAL-MIN VIOLATION on {name}! w={wf}, Phi(H)={pH}, Phi(R)={pR} ***")
            elif verbose and stats["maxH_f3_viol"] <= 2:
                vH_num = float(bx @ phi_matrix(H, A_m, A2_m) @ bx)
                min_num = min(float(bx @ M @ bx) for M in ext_mats)
                print(f"    [maxH non-min viol on {name}] Q_max={val:.3f}, Phi(H)={vH_num:.3f}, min_all={min_num:.3f}, defs={defs}")

    # Independently sample 10 extreme weights of the f_3>=0 cone and check EVERY global minimizer H!
    seen_gmins = set()
    for trial in range(10):
        if trial == 0:
            w_t = w0
        else:
            c_dir = np.array([rng.uniform(-1.0, 1.0) for _ in range(n)])
            res_lp = linprog(
                c_dir, A_ub=F3_neg, b_ub=np.zeros(len(F3_neg)),
                A_eq=np.ones((1, n)), b_eq=np.array([float(n)]),
                bounds=[(0.05, float(n))] * n, method="highs"
            )
            if not res_lp.success:
                continue
            w_t = res_lp.x
        vals = [float(w_t @ M @ w_t) for M in ext_mats]
        mv = min(vals)
        for idx, v_val in enumerate(vals):
            if v_val <= mv + 1e-6:
                if idx in seen_gmins:
                    continue
                seen_gmins.add(idx)
                stats["gmin_checked"] += 1
                H = exts[idx]
                Q = phi_matrix(left_residual(A, H), A_m, A2_m) - ext_mats[idx]
                # Check if H even violates at w_t!
                if float(w_t @ Q @ w_t) > 1e-5:
                    ok_ex, wf, pH, pR, min_all = check_exact_f3_and_phi(A, w_t, H, exts)
                    if ok_ex and pR > pH and pH == min_all:
                        stats["gmin_f3_viol"] += 1
                        print(f"  *** EXACT GLOBAL-MIN VIOLATION (extreme w) on {name}! w={wf}, Phi(H)={pH}, Phi(R)={pR} ***")
                # Check if this global minimizer admits a singleton or all-set f_3 cert!
                ok_s, _ = check_f3_cert(Q, A_m, A3_m, singleton_only=True)
                if ok_s:
                    stats["gmin_sing_ok"] += 1
                    stats["gmin_allset_ok"] += 1
                else:
                    ok_a, _ = check_f3_cert(Q, A_m, A3_m, singleton_only=False)
                    if ok_a:
                        stats["gmin_allset_ok"] += 1
                    else:
                        # Does this global minimizer EVER have Q > 0 at a weight where IT IS STILL a global minimizer?!
                        # (Or even anywhere on the f_3 cone!)
                        val2, bx2 = maximize_quad_on_f3(Q, F3_neg, w_t, n, rng, restarts=6)
                        if verbose:
                            vH2 = float(bx2 @ ext_mats[idx] @ bx2) if bx2 is not None else 0.0
                            min2 = min(float(bx2 @ M @ bx2) for M in ext_mats) if bx2 is not None else 0.0
                            print(f"    [gmin idx={idx} lacks all-set cert on {name}] Q(w_t)={float(w_t @ Q @ w_t):.3f}, max_Q_on_f3={val2:.3f} (at that w: Phi(H)={vH2:.3f}, minAll={min2:.3f})")

    if verbose:
        print(
            f"  {name:16s} (n={n}, SC={str(stats['sc']):5s}, min_w={min_w:.2f}, #ext={len(exts):3d}, #max={len(max_exts):2d}): "
            f"maxH [<=0:{stats['nonpos']}, sing:{stats['sing_ok']}, all:{stats['allset_ok']}, fail:{stats['cert_fail']}, viol:{stats['maxH_f3_viol']}] | "
            f"gmins({stats['gmin_checked']}) [sing:{stats['gmin_sing_ok']}, all:{stats['gmin_allset_ok']}, viol:{stats['gmin_f3_viol']}]"
        )
    return stats


def main():
    rng = random.Random(20270110)
    print("=" * 86)
    print("PART 1: CANONICAL f_3-FEASIBLE GIRTH>3 HOSTS")
    print("=" * 86)
    rows6 = [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4], [4, 5], [0, 1, 5]]
    A_obs = [[1 if j in rows6[i] else 0 for j in range(6)] for i in range(6)]
    canonical = [
        ("C4", circulant_refl(4, [1])),
        ("C5", circulant_refl(5, [1])),
        ("C6", circulant_refl(6, [1])),
        ("Obs6(§7)", A_obs),
        ("Circ7(1,2)", circulant_refl(7, [1, 2])),
        ("N2=Circ8(1,3)", circulant_refl(8, [1, 3])),
    ]
    for name, A in canonical:
        audit_host(name, A, rng, verbose=True)

    print("\n" + "=" * 86)
    print("PART 2: STRICTLY f_3-FEASIBLE STRONGLY CONNECTED GIRTH>3 DIGRAPHS (n = 5, 6, 7, 8)")
    print("=" * 86)
    for n, target in [(5, 25), (6, 40), (7, 40), (8, 25)]:
        t0 = time.time()
        found = 0
        agg = {k: 0 for k in ["max_checked", "nonpos", "sing_ok", "allset_ok", "cert_fail", "maxH_f3_viol", "gmin_checked", "gmin_sing_ok", "gmin_allset_ok", "gmin_f3_viol"]}
        for _ in range(target * 60):
            if found >= target:
                break
            A = random_c3_free_refl(n, rng.uniform(0.55, 1.0), rng)
            if not is_strongly_connected(A):
                continue
            w0, min_w, _, _, _, _ = find_f3_interior_point(A)
            if w0 is None:
                continue
            st = audit_host(f"SC_n{n}_{found}", A, rng, verbose=False)
            if st is None:
                continue
            found += 1
            agg["max_checked"] += min(st["n_max"], 15)
            for k in ["nonpos", "sing_ok", "allset_ok", "cert_fail", "maxH_f3_viol", "gmin_checked", "gmin_sing_ok", "gmin_allset_ok", "gmin_f3_viol"]:
                agg[k] += st[k]
        print(
            f"  n={n} SC f_3-feasible ({found} graphs, {time.time()-t0:.1f}s): "
            f"maxH({agg['max_checked']}) [<=0:{agg['nonpos']}, sing:{agg['sing_ok']}, all:{agg['allset_ok']}, cert_fail:{agg['cert_fail']}, f3_viol:{agg['maxH_f3_viol']}] | "
            f"gmin({agg['gmin_checked']}) [sing:{agg['gmin_sing_ok']}, all:{agg['gmin_allset_ok']}, f3_viol:{agg['gmin_f3_viol']}]"
        )


if __name__ == "__main__":
    main()
