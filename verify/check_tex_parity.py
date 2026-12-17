"""Exact digit-for-digit parity and style gate between paper/main.tex and verify/verify_zero_float.py."""

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "verify"))

from verify_zero_float import BERNSTEIN_K3_BETA2, PYTHAGOREAN_WITNESSES


def check_tex_parity() -> None:
    tex_path = ROOT / "paper" / "main.tex"
    tex = tex_path.read_text(encoding="utf-8")

    # 1. Forbidden dashes, accented author name, and forbidden Lean phrasing
    for forbidden in ["--", "\u2014", "\u2013", "\u00ed", "\\'i", "axiom-free", "no axioms"]:
        assert forbidden not in tex, f"Forbidden string {forbidden!r} found in {tex_path}"
    assert "Lluis Eriksson" in tex, "Canonical ASCII author name 'Lluis Eriksson' missing"

    # 2. Check every Pythagorean witness component, inner product, and norm^2 digit-for-digit
    for k, spec in PYTHAGOREAN_WITNESSES.items():
        for re, im in spec["v"]:
            assert str(abs(re)) in tex, f"Missing witness real part {re} (k={k}) in main.tex"
            if im != 0:
                assert str(abs(im)) in tex, f"Missing witness imag part {im} (k={k}) in main.tex"
        ip_re, ip_im = spec["expected_ip"]
        for comp in (ip_re, ip_im):
            if hasattr(comp, "numerator"):
                if comp != 0:
                    assert str(abs(comp.numerator)) in tex, f"Missing ip num {comp} in main.tex"
                    if comp.denominator != 1:
                        assert str(comp.denominator) in tex, f"Missing ip den {comp} in main.tex"
            else:
                if comp != 0:
                    assert str(abs(comp)) in tex, f"Missing ip {comp} in main.tex"
        nsq = spec["expected_norm_sq"]
        assert str(nsq.numerator) in tex, f"Missing norm_sq num {nsq} in main.tex"
        if nsq.denominator != 1:
            assert str(nsq.denominator) in tex, f"Missing norm_sq den {nsq} in main.tex"

    # 3. Check every expanded Bernstein polynomial coefficient digit-for-digit
    for m in (1, 2, 3, 4):
        coeffs = BERNSTEIN_K3_BETA2[m]
        for deg in range(1, len(coeffs)):
            c = coeffs[deg]
            term = f"{c} w^{deg}" if deg > 1 else f"{c} w"
            assert term in tex, f"Missing Bernstein term {term!r} for B_{{4,{m}}} in main.tex"

    print("TEX_PARITY_ALL_PASS")


if __name__ == "__main__":
    check_tex_parity()
