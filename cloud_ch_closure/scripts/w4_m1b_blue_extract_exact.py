#!/usr/bin/env python3
"""W4-M1B-BLUE Helper: Extract clean exact rational AsymDomHallFlowCert certificates for
benchmarks (CE5, Q6, Q6_delboth, CE7, G6_bip, G8_marc, obs6op) and verify integer weights
for one-sided C1/C2 sharpness witnesses."""

from __future__ import annotations

import json
import os
from fractions import Fraction

from w4_m1b_blue_probe1 import (
    CE5_A, Q6_A, Q6_DELBOTH_A, CE7_A, G6_BIP_A, G8_MARC_A, OBS6_OP_A,
    build_asym_struct, solve_dual_asym_dom, solve_primal_lp,
)

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))


def round_rat(x: float, max_den: int = 10000) -> Fraction:
    return Fraction(x).limit_denominator(max_den)


def verify_exact_cert(name: str, A: list[list[int]], w: list[int],
                      p: list[Fraction], f: dict[tuple[tuple[int, int], tuple[int, int]], Fraction],
                      u: dict[tuple[int, int], Fraction]) -> Fraction:
    st = build_asym_struct(A)
    n = st["n"]
    assert sum(p) == Fraction(1) and all(pi >= 0 for pi in p)
    for k, v in f.items():
        assert v >= 0
        ik, e = k
        assert ik in st["Gamma_sym"] and e in st["Gamma_sym"][ik]
    for e, v in u.items():
        assert v >= 0 and e in st["E_sym"]
    # (S_sym)
    for ik in st["U_asym"]:
        i, k = ik
        out = sum((f.get((ik, e), Fraction(0)) for e in st["Gamma_sym"][ik]), Fraction(0))
        assert out <= p[i] * Fraction(w[k]), f"{name}: S_sym fail at {ik}: {out} > {p[i]*w[k]}"
    # (D_sym)
    for e in st["E_sym"]:
        a, b = e
        inflow = sum((f.get((ik, e), Fraction(0)) for ik in st["U_asym"] if e in st["Gamma_sym"][ik]), Fraction(0))
        ue = u.get(e, Fraction(0))
        assert inflow + ue >= p[a] * Fraction(w[b]), f"{name}: D_sym fail at {e}: {inflow}+{ue} < {p[a]*w[b]}"
    # Global pool balance
    dem_asym = sum((p[a] * Fraction(w[b]) for (a, b) in st["E_asym"]), Fraction(0))
    sup_asym = sum((p[i] * Fraction(w[k]) for (i, k) in st["C_asym"]), Fraction(0))
    sum_u = sum(u.values(), Fraction(0))
    bal = dem_asym + sum_u - sup_asym
    assert bal <= 0, f"{name}: pool balance fail: {bal} > 0"
    return bal


def extract_single_vertex_cert(name: str, A: list[list[int]], w: list[int], v_idx: int):
    n = len(A)
    fp = [1.0 if i == v_idx else 0.0 for i in range(n)]
    val, p_sol, f_sol, u_sol = solve_dual_asym_dom(A, [float(x) for x in w], fixed_p=fp)
    p_ex = [Fraction(1) if i == v_idx else Fraction(0) for i in range(n)]
    f_ex = {k: round_rat(v, 100) for k, v in f_sol.items() if round_rat(v, 100) > 0}
    u_ex = {k: round_rat(v, 100) for k, v in u_sol.items() if round_rat(v, 100) > 0}
    bal = verify_exact_cert(name, A, w, p_ex, f_ex, u_ex)
    print(f"  [EXACT 1v] {name:14s}: v={v_idx}, bal={bal}, |f|={len(f_ex)}, |u|={len(u_ex)}")
    return {
        "A": A, "w": w,
        "p": [[x.numerator, x.denominator] for x in p_ex],
        "f": [[ik[0], ik[1], e[0], e[1], v.numerator, v.denominator] for (ik, e), v in sorted(f_ex.items())],
        "u": [[e[0], e[1], v.numerator, v.denominator] for e, v in sorted(u_ex.items())],
        "bal": [bal.numerator, bal.denominator],
    }


def extract_general_cert(name: str, A: list[list[int]], w: list[int], fixed_p_frac: list[Fraction] | None = None):
    if fixed_p_frac is not None:
        fp = [float(x) for x in fixed_p_frac]
        val, p_sol, f_sol, u_sol = solve_dual_asym_dom(A, [float(x) for x in w], fixed_p=fp)
        p_ex = fixed_p_frac
    else:
        val, p_sol, f_sol, u_sol = solve_dual_asym_dom(A, [float(x) for x in w])
        p_ex = [round_rat(x, 10000) for x in p_sol]
        # normalize sum to 1
        sp = sum(p_ex)
        p_ex = [x / sp for x in p_ex]
        val, p_sol, f_sol, u_sol = solve_dual_asym_dom(A, [float(x) for x in w], fixed_p=[float(x) for x in p_ex])
    f_ex = {k: round_rat(v, 10000) for k, v in f_sol.items() if round_rat(v, 10000) > 0}
    u_ex = {k: round_rat(v, 10000) for k, v in u_sol.items() if round_rat(v, 10000) > 0}
    bal = verify_exact_cert(name, A, w, p_ex, f_ex, u_ex)
    print(f"  [EXACT]    {name:14s}: p={[str(x) for x in p_ex]}, bal={bal}, |f|={len(f_ex)}, |u|={len(u_ex)}")
    return {
        "A": A, "w": w,
        "p": [[x.numerator, x.denominator] for x in p_ex],
        "f": [[ik[0], ik[1], e[0], e[1], v.numerator, v.denominator] for (ik, e), v in sorted(f_ex.items())],
        "u": [[e[0], e[1], v.numerator, v.denominator] for e, v in sorted(u_ex.items())],
        "bal": [bal.numerator, bal.denominator],
    }


def main():
    certs = {}
    certs["CE5_w45679_v3"] = extract_single_vertex_cert("CE5_w45679_v3", CE5_A, [4, 5, 6, 7, 9], 3)
    certs["CE5_w45679_v1"] = extract_single_vertex_cert("CE5_w45679_v1", CE5_A, [4, 5, 6, 7, 9], 1)
    certs["CE5_w12346_v3"] = extract_single_vertex_cert("CE5_w12346_v3", CE5_A, [1, 2, 3, 4, 6], 3)
    certs["Q6_delboth_v2"] = extract_single_vertex_cert("Q6_delboth_v2", Q6_DELBOTH_A, [2, 5, 3, 3, 5, 4], 2)
    certs["CE7_v5"] = extract_single_vertex_cert("CE7_v5", CE7_A, [2, 1, 3, 5, 5, 7, 9], 5)
    certs["obs6op_v5"] = extract_single_vertex_cert("obs6op_v5", OBS6_OP_A, [14, 9, 4, 3, 11, 4], 5)
    certs["G6_bip_half_05"] = extract_general_cert(
        "G6_bip_half_05", G6_BIP_A, [3, 3, 3, 1, 1, 1],
        fixed_p_frac=[Fraction(1, 2), Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1, 2)],
    )
    certs["G8_marc_3v"] = extract_general_cert("G8_marc_3v", G8_MARC_A, [13, 20, 20, 4, 1, 1, 11, 11])

    out_path = os.path.join(SCRIPT_DIR, "w4_m1b_blue_certs.json")
    with open(out_path, "w") as f:
        json.dump(certs, f, indent=2)
    print(f"Saved exact rational certificates -> {out_path}")


if __name__ == "__main__":
    main()
