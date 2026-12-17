"""Pytest verification suite with AST (0,0,0) zero-float audit and adversarial negative controls."""

import ast
from fractions import Fraction
from pathlib import Path
import sys

import pytest

REPO_ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402
import hp_check as hpc  # noqa: E402
import check_tex_parity as ctp  # noqa: E402


def test_tex_parity() -> None:
    """Verify exact digit-for-digit parity and style rules between paper/main.tex and code."""
    ctp.check_tex_parity()


def test_zero_float_ast_audit() -> None:
    """Strictly verify AST (0, 0, 0): zero float literals, zero float/math/numpy calls/imports."""
    src_path = REPO_ROOT / "verify" / "verify_zero_float.py"
    tree = ast.parse(src_path.read_text(encoding="utf-8"))

    forbidden_imports = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal", "sympy"}
    float_literals = 0
    forbidden_import_hits = 0
    float_calls = 0

    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_literals += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in forbidden_imports:
                    forbidden_import_hits += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in forbidden_imports:
                forbidden_import_hits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in {"float", "complex"}:
                float_calls += 1

    assert (float_literals, forbidden_import_hits, float_calls) == (0, 0, 0)


def test_zero_float_main_passes() -> None:
    res = vzf.verify_pythagorean_witnesses()
    assert res[3] == Fraction(32, 1)
    assert res[5] == Fraction(36864, 25)
    assert res[7] == Fraction(10616832, 221)
    vzf.verify_chu_vandermonde_lemma2()
    vzf.verify_exact_y_identity_and_dmodule()
    vzf.verify_bernstein_k3_beta2()
    vzf.verify_haynsworth_vanishing_moments()
    vzf.verify_threshold_comparisons()


def test_hp_50dps_passes() -> None:
    hpc.verify_lower_bound_50dps()
    hpc.verify_master_peeling_50dps()
    hpc.verify_exact_thresholds_n4_to_n7_50dps()


def test_negative_control_chu_vandermonde_below_threshold() -> None:
    """Adversarial control: below u + v = 2k - 2, the Chu-Vandermonde sum turns strictly positive."""
    for k in [2, 3, 4, 5]:
        v = Fraction(k - 2, 1) + Fraction(1, 2)
        u_below = Fraction(2 * k - 2, 1) - v - Fraction(1, 5)
        total = sum(
            Fraction(vzf.exact_comb(k, s), 1) / (vzf.exact_ff(u_below, s) * vzf.exact_ff(v, k - s))
            for s in range(k + 1)
        )
        assert total > Fraction(0, 1)


def test_negative_control_y_identity_fails_below_threshold() -> None:
    """Adversarial control: for m=2, j=4 (k=3), v = 1/2 < 1 violates |P_4(e^{i theta})| <= (u+v)_4."""
    u = Fraction(7, 2)
    v = Fraction(1, 2)
    s = u + v  # 4
    # Evaluate at w = -1 (y = 1):
    p_neg1 = sum(
        Fraction((-1) ** r * vzf.exact_comb(4, r), 1) * vzf.exact_ff(u, r) * vzf.exact_ff(v, 4 - r)
        for r in range(5)
    )
    D = vzf.exact_ff(s, 4)
    assert p_neg1 * p_neg1 > D * D


def test_negative_control_haynsworth_breaks_at_j_minus_m_plus_1() -> None:
    """Adversarial control: vanishing moment identity fails strictly at r = j - m + 1."""
    k, j, m = 4, 5, 3
    u = Fraction(7, 2)
    v = Fraction(5, 2)
    r_bad = j - m + 1  # 3
    val = sum(
        Fraction(vzf.exact_comb(j, i), 1) * vzf.exact_ff(Fraction(i, 1), r_bad)
        / (vzf.exact_ff(u, i) * vzf.exact_ff(v, j - i))
        for i in range(j + 1)
    )
    assert val != Fraction(0, 1)


def test_negative_control_pythagorean_witness_non_orthogonality_at_minus_k_minus_1() -> None:
    """Adversarial control: witness v is NOT orthogonal to u^{-(k+1)} (leading term is nonzero)."""
    for k, spec in vzf.PYTHAGOREAN_WITNESSES.items():
        n = spec["n"]
        us = [vzf.pythagorean_point(j) for j in range(n)]
        vs = [vzf.QComplex(Fraction(re, 1), Fraction(im, 1)) for re, im in spec["v"]]
        ip = vzf.QComplex(Fraction(0, 1), Fraction(0, 1))
        for j in range(n):
            ip = ip + vs[j].conj() * us[j].pow_int(-(k + 1))
        assert ip.norm_sq() > 0


def test_negative_control_dmodule_perturbation_nonzero() -> None:
    """Adversarial control: perturbing any coefficient in the exact y-identity breaks equality."""
    j = 4
    u = Fraction(5, 2)
    v = Fraction(3, 2)
    s = u + v
    # Check w = 2: RHS with r=4 perturbed by +1 must differ from LHS
    w = Fraction(2, 1)
    lhs = (
        sum(Fraction(vzf.exact_comb(j, r), 1) * vzf.exact_ff(u, r) * vzf.exact_ff(v, j - r) * (w ** r) for r in range(j + 1))
        * sum(Fraction(vzf.exact_comb(j, r), 1) * vzf.exact_ff(u, r) * vzf.exact_ff(v, j - r) * (w ** (-r)) for r in range(j + 1))
    )
    z = Fraction(2, 1) - w - Fraction(1, 1) / w
    rhs_bad = sum(
        Fraction((-1) ** r * vzf.exact_comb(j, r), 1)
        * vzf.exact_ff(s - r, j - r)
        * vzf.exact_ff(s - 2 * r, j - r)
        * vzf.exact_ff(u, r)
        * vzf.exact_ff(v, r)
        * (z ** r)
        for r in range(j + 1)
    ) + Fraction(1, 1) * (z ** 4)
    assert lhs != rhs_bad
