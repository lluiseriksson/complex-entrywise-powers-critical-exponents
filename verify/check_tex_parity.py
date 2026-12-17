"""Exact signed digit-for-digit parity and style gate between paper/main.tex and verify/verify_zero_float.py."""

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

from verify_zero_float import BERNSTEIN_K3_BETA2, PYTHAGOREAN_WITNESSES


def _fmt_gaussian(re: int, im: int) -> str:
    if im == 0:
        return str(re)
    sign = "+" if im > 0 else "-"
    return f"{re} {sign} {abs(im)}i"


def _fmt_frac(val) -> str:
    if hasattr(val, "numerator"):
        if val.denominator == 1:
            return str(val.numerator)
        if val.numerator < 0:
            return f"-\\frac{{{abs(val.numerator)}}}{{{val.denominator}}}"
        return f"\\frac{{{val.numerator}}}{{{val.denominator}}}"
    return str(val)


def _fmt_expanded_poly(coeffs: list) -> str:
    terms = []
    for deg in range(len(coeffs) - 1, 0, -1):
        c = coeffs[deg]
        if c == 0:
            continue
        terms.append(f"{c} w^{deg}" if deg > 1 else f"{c} w")
    return " + ".join(terms)


def check_tex_parity() -> None:
    tex_path = ROOT / "paper" / "main.tex"
    tex = tex_path.read_text(encoding="utf-8")

    # 1. Forbidden dashes, accented author name, and forbidden Lean phrasing
    for forbidden in ["--", "\u2014", "\u2013", "\u00ed", "\\'i", "axiom-free", "no axioms"]:
        assert forbidden not in tex, f"Forbidden string {forbidden!r} found in {tex_path}"
    assert "Lluis Eriksson" in tex, "Canonical ASCII author name 'Lluis Eriksson' missing"

    # 2. Extract Appendix A and Appendix B sections for localized signed matching
    app_a_idx = tex.index("\\label{app:witnesses}")
    app_b_idx = tex.index("\\label{app:bernstein}")
    app_a = tex[app_a_idx:app_b_idx]
    app_b = tex[app_b_idx:]

    # 3. Check exact SIGNED Pythagorean witness components, inner products, and squared norms in Appendix A
    for k, spec in PYTHAGOREAN_WITNESSES.items():
        for re, im in spec["v"]:
            entry_str = _fmt_gaussian(re, im)
            assert entry_str in app_a, f"Missing signed witness entry {entry_str!r} (k={k}) in Appendix A"
        ip_re, ip_im = spec["expected_ip"]
        re_str = _fmt_frac(ip_re)
        assert re_str in app_a, f"Missing signed ip real part {re_str!r} (k={k}) in Appendix A"
        if ip_im != 0:
            im_str = _fmt_frac(ip_im)
            if im_str.startswith("-"):
                expected_im = f"- {im_str[1:]} i" if "\\frac" in im_str else f"- {im_str[1:]}i"
            else:
                expected_im = f"+ {im_str} i" if "\\frac" in im_str else f"+ {im_str}i"
            assert expected_im in app_a, f"Missing signed ip imag part {expected_im!r} (k={k}) in Appendix A"
        nsq_str = _fmt_frac(spec["expected_norm_sq"])
        assert f"= {nsq_str}" in app_a, f"Missing exact norm_sq '= {nsq_str}' (k={k}) in Appendix A"

    # 4. Check complete ordered expanded Bernstein polynomials B_{4,1}..B_{4,4} in Appendix B
    for m in (1, 2, 3, 4):
        poly_str = _fmt_expanded_poly(BERNSTEIN_K3_BETA2[m])
        assert f"= {poly_str}" in app_b, f"Missing complete expanded B_{{4,{m}}}(w) in Appendix B: {poly_str!r}"

    print("TEX_PARITY_ALL_PASS")


if __name__ == "__main__":
    check_tex_parity()
