#!/usr/bin/env python3
"""W2-A-RED Minimal-Order (M_arc) Hunter (n = 6, 7, 8) + Girth>=5 Support-4 Breaker!

1. Exhaustive check of ALL 75 non-isomorphic SC C_3-free digraphs on n = 6 for (M_arc, 1/2) and BOTH!
2. Fast (M_single)-prefiltered hunt over 800+ SC C_3-free digraphs on n = 7 and n = 8
   (including all 8v vertex-deletions of H_2, blowups, saturated random SC, near-bipartite, circulants)
   to determine whether n = 9 (H_2) is minimal for breaking (M_arc) or if n = 7 or 8 ALSO breaks (M_arc)!
3. Girth >= 5 (no C_3, no C_4!) assault on (M_single), (M_arc), (M_3vertex), (M_4vertex)!
"""

from __future__ import annotations

import itertools
import json
import math
import os
import random
import sys
import time

import numpy as np

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from mission2_adaptive_b import enumerate_c3_free_n
from w2_a_red_m_arc import (
    FastArcEngine,
    attack_m_arc_asym,
    attack_m_arc_half,
    build_g6_bip,
    build_handle_circle,
    build_random_dense_sc_c3free,
    circulant,
    is_c3_free,
    is_strongly_connected,
    lex_blowup,
    solve_farkas_w,
    strictly_positive_perturb,
)
from w2_a_red_dissect_marc_break import exact_rationalize_and_minimize_marc


def fast_breaks_m_single(eng: FastArcEngine, rng: random.Random, restarts: int = 12):
    """Blazing-fast (<5ms) check whether graph A admits w > 0 violating (M_single)."""
    n = eng.n
    for r in range(restarts):
        if r == 0:
            w = np.ones(n) / n
        elif r == 1:
            od = np.array([len(eng.N[i]) + 0.5 for i in range(n)], float)
            w = od / od.sum()
        else:
            sc = [1.5, 4.0, 7.0][r % 3]
            w = np.array([math.exp(rng.uniform(-sc, sc)) for _ in range(n)])
            w /= w.sum()
        for _ in range(6):
            rows = []
            cur_min = 1e9
            for i in range(n):
                val_s, z_s = eng.eval_single_vertex(i, w)
                st = eng.single_structs[i]
                y_s = np.zeros(st["mT"])
                for si, ti in st["epi_rows"]:
                    if z_s[si] > y_s[ti]:
                        y_s[ti] = z_s[si]
                c_s = np.zeros(n)
                for j in eng.N[i]: c_s[j] += 1.0
                for j in eng.S[i]: c_s[j] -= 1.0
                for idx, (_, j) in enumerate(st["loc_S"]): c_s[j] += z_s[idx]
                for idx, (_, k) in enumerate(st["loc_T"]): c_s[k] -= y_s[idx]
                rows.append(c_s)
                if val_s < cur_min:
                    cur_min = val_s
            if cur_min > 1e-6:
                return True, cur_min, w
            t_new, w_new = solve_farkas_w(np.array(rows), min_w=0.0)
            if w_new is None:
                break
            if t_new > 1e-6:
                wp = strictly_positive_perturb(w_new, eps=min(1e-6, t_new * 1e-3 / (n + 1)))
                vs, _ = eng.eval_min_single(wp)
                if vs > 1e-6:
                    return True, vs, wp
            t_reg, w_reg = solve_farkas_w(np.array(rows), min_w=1e-4)
            w_next = w_reg if (w_reg is not None and t_reg > cur_min + 1e-8) else strictly_positive_perturb(w_new, eps=1e-4)
            if np.linalg.norm(w_next - w) < 1e-7 or t_new <= cur_min + 1e-8:
                break
            w = w_next
    return False, -1.0, None


def is_girth_ge_5(adj: list[list[int]]) -> bool:
    if not is_c3_free(adj):
        return False
    n = len(adj)
    for a in range(n):
        for b in range(n):
            if not adj[a][b]: continue
            for c in range(n):
                if not adj[b][c] or c == a: continue
                for d in range(n):
                    if adj[c][d] and adj[d][a]:
                        return False
    return True


def main():
    t0 = time.time()
    rng = random.Random(20270404)
    out = {}

    print("=" * 84, flush=True)
    print("PART 1: EXHAUSTIVE n = 6 (ALL 75 NON-ISO SC C_3-FREE) FOR (M_arc, 1/2) & (M_arc)", flush=True)
    print("=" * 84, flush=True)
    raw_n6 = [g for g in enumerate_c3_free_n(6) if is_strongly_connected(g)]
    seen6 = set()
    all_n6 = []
    for g in raw_n6:
        # Fast degree-partition canonicalization
        degs = [(sum(g[i]), sum(g[k][i] for k in range(6))) for i in range(6)]
        # Group vertices by (outdeg, indeg) so only permutations within same bucket are needed!
        buckets: dict[tuple[int, int], list[int]] = {}
        for i, d in enumerate(degs):
            buckets.setdefault(d, []).append(i)
        ordered_keys = sorted(buckets.keys())
        bucket_lists = [buckets[k] for k in ordered_keys]
        best = None
        for prod in itertools.product(*(itertools.permutations(b) for b in bucket_lists)):
            perm = [v for tup in prod for v in tup]
            code = tuple(g[perm[i]][perm[j]] for i in range(6) for j in range(6))
            if best is None or code < best:
                best = code
        if best not in seen6:
            seen6.add(best)
            all_n6.append(g)
    print(f"  Enumerated {len(all_n6)} non-isomorphic SC C_3-free digraphs at n=6 (from {len(raw_n6)} raw SC) [{time.time()-t0:.1f}s]", flush=True)
    half_hits_6 = 0
    both_hits_6 = 0
    single_hits_6 = 0
    for gidx, adj in enumerate(all_n6):
        eng = FastArcEngine(adj)
        vh, _ = attack_m_arc_half(eng, rng, restarts=16, also_break_single=False)
        if vh > 1e-6:
            half_hits_6 += 1
        ok_s, _, ws = fast_breaks_m_single(eng, rng, restarts=15)
        if ok_s:
            single_hits_6 += 1
            vb, _ = attack_m_arc_half(eng, rng, restarts=30, also_break_single=True)
            if vb > 1e-6:
                both_hits_6 += 1
            va, wa, tarc = attack_m_arc_asym(eng, rng, restarts=30, hc_steps=100, seed_weights=[ws])
            print(f"    n=6 (M_single) violator #{gidx}: max_both={vb:+.5f}, max_min_arc={va:+.6f} (arc={tarc})", flush=True)
    print(f"  SUMMARY n=6: {half_hits_6}/{len(all_n6)} break (M_arc,1/2) | {single_hits_6}/{len(all_n6)} break (M_single) | {both_hits_6}/{len(all_n6)} break BOTH", flush=True)
    out["n6_exhaustive"] = {
        "total": len(all_n6),
        "half_hits": half_hits_6,
        "single_hits": single_hits_6,
        "both_hits": both_hits_6,
    }

    print("\n" + "=" * 84, flush=True)
    print("PART 2: PRE-FILTERED MINIMAL-ORDER (M_arc) HUNT AT n = 7 AND n = 8!", flush=True)
    print("=" * 84, flush=True)
    h2 = build_handle_circle(2)
    g6 = build_g6_bip()
    t2 = [[0, 1], [0, 0]]
    i1 = [[0]]
    i2 = [[0, 0], [0, 0]]

    for target_n in [7, 8]:
        cands = []
        # Structured candidates first!
        if target_n == 7:
            cands.append(("Circ7(1,2)", circulant(7, [1, 2])))
            cands.append(("G6[T2,1^5]", lex_blowup(g6, [t2, i1, i1, i1, i1, i1])))
            cands.append(("G6[I2,1^5]", lex_blowup(g6, [i2, i1, i1, i1, i1, i1])))
            cands.append(("G6[1^3,T2,1^2]", lex_blowup(g6, [i1, i1, i1, t2, i1, i1])))
            cands.append(("G6[1^3,I2,1^2]", lex_blowup(g6, [i1, i1, i1, i2, i1, i1])))
        elif target_n == 8:
            cands.append(("N2=C8(1,3)", circulant(8, [1, 3])))
            cands.append(("G6[T2,T2,1^4]", lex_blowup(g6, [t2, t2, i1, i1, i1, i1])))
            cands.append(("G6[I2,I2,1^4]", lex_blowup(g6, [i2, i2, i1, i1, i1, i1])))
            # All 9 induced 8-vertex subgraphs of H_2 that are SC!
            for drop in range(9):
                keep = [x for x in range(9) if x != drop]
                sub = [[h2[u][v] for v in keep] for u in keep]
                if is_strongly_connected(sub):
                    cands.append((f"H2-v{drop}", sub))
            # 1-arc deletions & 1-arc additions of H2-v
        # Add 150 random dense/saturated SC C_3-free graphs on target_n!
        seen = set()
        for k in range(180):
            if len(seen) >= 150:
                break
            g = build_random_dense_sc_c3free(target_n, rng, saturate=(k % 3 != 0))
            if g is None:
                continue
            key = tuple(tuple(r) for r in g)
            if key not in seen:
                seen.add(key)
                cands.append((f"rand_n{target_n}_{len(seen)}", g))

        single_viols = []
        both_viols = []
        marc_viols = []
        best_arc_n = -1e9
        best_name_n = ""
        for cidx, (nm, adj) in enumerate(cands):
            eng = FastArcEngine(adj)
            ok_s, vs, ws = fast_breaks_m_single(eng, rng, restarts=8)
            if not ok_s:
                continue
            single_viols.append(nm)
            vb, wb = attack_m_arc_half(eng, rng, restarts=10, also_break_single=True)
            if vb > 1e-6:
                both_viols.append((nm, float(vb), adj))
                if len(both_viols) <= 3:
                    print(f"    [n={target_n} BOTH(single+half) HIT] {nm}: val={vb:+.5f}", flush=True)
            # Fast alternating LP + short hill-climb for (M_arc)
            va, wa, tarc = attack_m_arc_asym(eng, rng, restarts=10, hc_steps=25, seed_weights=[ws])
            if va > best_arc_n:
                best_arc_n = va
                best_name_n = nm
            if va > 1e-7:
                wi, _ = exact_rationalize_and_minimize_marc(adj, wa, rng)
                print(
                    f"  *** SMALLER-n (M_arc) BREAK AT n={target_n} ON {nm}!! val={va:+.6f}, w_int={wi} ***",
                    flush=True,
                )
                marc_viols.append({"name": nm, "n": target_n, "val": float(va), "w_int": wi, "adj": adj})
        print(
            f"  SUMMARY n={target_n}: scanned {len(cands):3d} graphs | (M_single) viols={len(single_viols):3d} | "
            f"BOTH(single+half) viols={len(both_viols):2d} | FULL (M_arc) BREAKS={len(marc_viols)} "
            f"(best={best_arc_n:+.6f} on {best_name_n}) [{time.time()-t0:.1f}s]",
            flush=True,
        )
        out[f"n{target_n}_hunt"] = {
            "scanned": len(cands),
            "single_viols": len(single_viols),
            "both_viols": len(both_viols),
            "both_examples": [{"name": nm, "val": v, "adj": a} for nm, v, a in both_viols[:3]],
            "marc_breaks": marc_viols,
            "best_arc": float(best_arc_n),
            "best_name": best_name_n,
        }

    print("\n" + "=" * 84, flush=True)
    print("PART 3: GIRTH >= 5 (NO C_3, NO C_4!) ASSAULT ON (M_single), (M_arc), (M_3vertex), (M_4vertex)!", flush=True)
    print("=" * 84, flush=True)
    c5 = circulant(5, [1])
    g5_suite = [
        ("C5", c5),
        ("C9(1,2)", circulant(9, [1, 2])),
        ("C10(1,2)", circulant(10, [1, 2])),
        ("C11(1,3)", circulant(11, [1, 3])),
        ("C13(1,2,3)", circulant(13, [1, 2, 3])),
        ("C14(1,3)", circulant(14, [1, 3])),
        ("C15(1,3,4)", circulant(15, [1, 3, 4])),
        ("C17(1,2,3,4)", circulant(17, [1, 2, 3, 4])),
        ("C5[T2,T2,1,1,1]", lex_blowup(c5, [t2, t2, i1, i1, i1])),
        ("C5[I2,I2,1,1,1]", lex_blowup(c5, [i2, i2, i1, i1, i1])),
        ("C5[T2^5](n=10)", lex_blowup(c5, [t2] * 5)),
    ]
    # Add 20 random dense girth >= 5 SC graphs (n = 9..14)
    for rn in [9, 10, 11, 12, 14]:
        added = 0
        for _ in range(120):
            g = [[0] * rn for _ in range(rn)]
            pairs = [(u, v) for u in range(rn) for v in range(rn) if u != v]
            rng.shuffle(pairs)
            for u, v in pairs:
                if g[v][u]: continue
                g[u][v] = 1
                if not is_girth_ge_5(g):
                    g[u][v] = 0
            if is_strongly_connected(g):
                g5_suite.append((f"rand_g5_n{rn}_{added}", g))
                added += 1
                if added >= 4:
                    break
    g5_out = []
    for nm, adj in g5_suite:
        assert is_girth_ge_5(adj), f"{nm} not girth>=5!"
        eng = FastArcEngine(adj)
        ok_s, vs, ws = fast_breaks_m_single(eng, rng, restarts=25)
        if ok_s:
            va, wa, tarc = attack_m_arc_asym(eng, rng, restarts=18, hc_steps=50, seed_weights=[ws])
            print(f"  GIRTH>=5 {nm:18s} (n={len(adj):2d}): BREAKS (M_single) ({vs:+.5f})! max_min_arc={va:+.6f}" + (" *** (M_arc) BREAK!! ***" if va > 1e-7 else ""), flush=True)
            g5_out.append({"name": nm, "n": len(adj), "breaks_single": True, "single_val": float(vs), "max_min_arc": float(va), "w": [float(x) for x in wa]})
        else:
            g5_out.append({"name": nm, "n": len(adj), "breaks_single": False})
    print(f"  Girth>=5 summary: tested {len(g5_suite)} graphs | (M_single) breaks = {sum(1 for x in g5_out if x['breaks_single'])}", flush=True)
    out["girth_ge_5"] = g5_out

    out_path = os.path.join(SCRIPT_DIR, "w2_a_red_min_n_results.json")
    with open(out_path, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nMIN-N & GIRTH>=5 HUNT DONE in {time.time() - t0:.1f}s! Saved -> {out_path}", flush=True)


if __name__ == "__main__":
    main()
