"""Zero-float exact rational verification for Complex Entrywise Power Positivity Preservers.

Uses strictly Python standard library exact arithmetic (fractions.Fraction only).
Zero floats, zero floating-point literals, zero math/numpy/scipy/mpmath imports.
"""

from fractions import Fraction


def exact_comb(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    if k > n - k:
        k = n - k
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= n - k + i
        den *= i
    return num // den


def exact_ff(x: Fraction, k: int) -> Fraction:
    """Exact falling factorial (x)_k = x (x - 1) ... (x - k + 1)."""
    res = Fraction(1, 1)
    for i in range(k):
        res *= x - i
    return res


def exact_binom_frac(x: Fraction, k: int) -> Fraction:
    """Exact generalized binomial coefficient binom(x, k) = (x)_k / k!."""
    den = 1
    for i in range(1, k + 1):
        den *= i
    return exact_ff(x, k) / den


class QComplex:
    """Exact element of Q(i) represented by two Fractions."""

    __slots__ = ("re", "im")

    def __init__(self, re: Fraction, im: Fraction = Fraction(0, 1)) -> None:
        self.re = re if isinstance(re, Fraction) else Fraction(re, 1)
        self.im = im if isinstance(im, Fraction) else Fraction(im, 1)

    def __add__(self, other: "QComplex") -> "QComplex":
        return QComplex(self.re + other.re, self.im + other.im)

    def __sub__(self, other: "QComplex") -> "QComplex":
        return QComplex(self.re - other.re, self.im - other.im)

    def __mul__(self, other: "QComplex") -> "QComplex":
        return QComplex(
            self.re * other.re - self.im * other.im,
            self.re * other.im + self.im * other.re,
        )

    def __truediv__(self, other: "QComplex") -> "QComplex":
        nrm = other.norm_sq()
        if nrm == 0:
            raise ZeroDivisionError("Division by zero in Q(i)")
        return QComplex(
            (self.re * other.re + self.im * other.im) / nrm,
            (self.im * other.re - self.re * other.im) / nrm,
        )

    def conj(self) -> "QComplex":
        return QComplex(self.re, -self.im)

    def norm_sq(self) -> Fraction:
        return self.re * self.re + self.im * self.im

    def pow_int(self, m: int) -> "QComplex":
        if m == 0:
            return QComplex(Fraction(1, 1), Fraction(0, 1))
        if m < 0:
            return self.conj().pow_int(-m) if self.norm_sq() == 1 else (
                QComplex(Fraction(1, 1), Fraction(0, 1)) / self.pow_int(-m)
            )
        res = QComplex(Fraction(1, 1), Fraction(0, 1))
        base = self
        exp = m
        while exp > 0:
            if exp & 1:
                res = res * base
            base = base * base
            exp >>= 1
        return res

    def __eq__(self, other: object) -> bool:
        if not isinstance(other, QComplex):
            return False
        return self.re == other.re and self.im == other.im

    def __repr__(self) -> str:
        return f"QComplex({self.re}, {self.im})"


# Exact primitive Z[i] annihilator witnesses printed verbatim in paper Appendix
PYTHAGOREAN_WITNESSES = {
    0: {
        "n": 3,
        "v": [
            (1, -2),
            (-6, 2),
            (5, 0),
        ],
        "expected_ip": (-4, 4),
        "expected_norm_sq": Fraction(32, 1),
    },
    1: {
        "n": 5,
        "v": [
            (1, -4),
            (-40, 24),
            (270, -60),
            (-520, 40),
            (289, 0),
        ],
        "expected_ip": (Fraction(-192, 5), Fraction(0, 1)),
        "expected_norm_sq": Fraction(36864, 25),
    },
    2: {
        "n": 7,
        "v": [
            (1, -6),
            (-168, 120),
            (4875, -1500),
            (-38000, 6000),
            (108375, -8670),
            (-125736, 4056),
            (50653, 0),
        ],
        "expected_ip": (Fraction(-43776, 221), Fraction(-20736, 221)),
        "expected_norm_sq": Fraction(10616832, 221),
    },
}

# Exact Bernstein polynomials B_{4, m}(w) printed verbatim in Theorem 3(b) / Appendix
BERNSTEIN_K3_BETA2 = {
    0: [0],
    1: [0, 1152, 9216, 30208, 52480, 52096, 29440, 8704, 1024],
    2: [0, 3456, 29952, 97152, 154752, 132864, 62592, 15360, 1536],
    3: [0, 6528, 40960, 103168, 135680, 101248, 43520, 10240, 1024],
    4: [0, 4224, 17152, 32128, 36224, 25600, 10880, 2560, 256],
}


def pythagorean_point(j: int) -> QComplex:
    """Rational point on S^1: ((1 - j^2)/(1 + j^2)) + i * (2j / (1 + j^2))."""
    d = 1 + j * j
    return QComplex(Fraction(1 - j * j, d), Fraction(2 * j, d))


def verify_pythagorean_witnesses() -> dict:
    """Verify Theorem 1 exact rational Pythagorean-circle lower-bound witnesses."""
    results = {}
    for k, spec in PYTHAGOREAN_WITNESSES.items():
        n = spec["n"]
        assert n == 2 * k + 3
        us = [pythagorean_point(j) for j in range(n)]
        for u_j in us:
            assert u_j.norm_sq() == Fraction(1, 1)
        vs = [QComplex(Fraction(re, 1), Fraction(im, 1)) for re, im in spec["v"]]
        assert len(vs) == n

        # Verify v^* u^{\circ m} == 0 for all -k <= m <= k + 1
        for m in range(-k, k + 2):
            acc = QComplex(Fraction(0, 1), Fraction(0, 1))
            for j in range(n):
                acc = acc + vs[j].conj() * us[j].pow_int(m)
            assert acc == QComplex(Fraction(0, 1), Fraction(0, 1)), (
                f"Orthogonality failed at k={k}, m={m}: got {acc}"
            )

        # Verify v^* u^{\circ -(k+1)} matches exact expected value and is nonzero
        ip = QComplex(Fraction(0, 1), Fraction(0, 1))
        for j in range(n):
            ip = ip + vs[j].conj() * us[j].pow_int(-(k + 1))
        exp_re, exp_im = spec["expected_ip"]
        assert ip == QComplex(Fraction(exp_re), Fraction(exp_im))
        assert ip.norm_sq() == spec["expected_norm_sq"]
        assert ip.norm_sq() > 0

        # Verify leading coefficient binom(v, k + 1) * |v^* u^{-(k+1)}|^2 < 0 for v in (k - 1, k)
        v_test = Fraction(2 * k - 1, 2)  # midpoint of (k - 1, k)
        if k >= 1:
            lead = exact_binom_frac(v_test, k + 1) * ip.norm_sq()
            assert lead < 0, f"Expected negative leading coeff at k={k}, got {lead}"
        results[n] = ip.norm_sq()
    return results


def verify_chu_vandermonde_lemma2() -> None:
    """Verify Theorem 3(a) (Lemma 2): exact Chu-Vandermonde sum = 0 at u+v = 2k-2 and < 0 above."""
    for k in range(2, 8):
        for num, den in [(1, 2), (1, 3), (2, 5), (3, 7), (4, 5)]:
            v = Fraction(k - 2, 1) + Fraction(num, den)
            u_bd = Fraction(2 * k - 2, 1) - v
            total_bd = sum(
                Fraction(exact_comb(k, s), 1) / (exact_ff(u_bd, s) * exact_ff(v, k - s))
                for s in range(k + 1)
            )
            assert total_bd == Fraction(0, 1), f"CV boundary failed at k={k}, v={v}"

            # Strictly inside u + v > 2k - 2: sum must be strictly negative (since (v)_k < 0
            # and every s >= 1 term strictly decreases as u increases)
            u_in = u_bd + Fraction(1, 5)
            total_in = sum(
                Fraction(exact_comb(k, s), 1) / (exact_ff(u_in, s) * exact_ff(v, k - s))
                for s in range(k + 1)
            )
            assert total_in < Fraction(0, 1), f"CV interior failed at k={k}, v={v}"


def poly_mul(p: dict, q: dict) -> dict:
    """Multiply two Laurent polynomials represented as {deg: Fraction}."""
    out = {}
    for dp, cp in p.items():
        if cp == 0:
            continue
        for dq, cq in q.items():
            if cq == 0:
                continue
            d = dp + dq
            out[d] = out.get(d, Fraction(0, 1)) + cp * cq
    return {d: c for d, c in out.items() if c != 0}


def poly_pow(p: dict, r: int) -> dict:
    res = {0: Fraction(1, 1)}
    base = p
    exp = r
    while exp > 0:
        if exp & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        exp >>= 1
    return res


def verify_exact_y_identity_and_dmodule() -> None:
    """Verify Theorem 3(b): exact Laurent identity for P_j(u,v;w) P_j(u,v;w^-1) and all-j D-module."""
    z_poly = {-1: Fraction(-1, 1), 0: Fraction(2, 1), 1: Fraction(-1, 1)}
    for j in range(1, 7):
        for u, v in [
            (Fraction(5, 2), Fraction(3, 2)),
            (Fraction(7, 3), Fraction(11, 5)),
            (Fraction(13, 4), Fraction(5, 4)),
            (Fraction(19, 5), Fraction(7, 3)),
        ]:
            s = u + v
            p_w = {
                r: Fraction(exact_comb(j, r), 1) * exact_ff(u, r) * exact_ff(v, j - r)
                for r in range(j + 1)
            }
            p_winv = {-r: c for r, c in p_w.items()}
            lhs = poly_mul(p_w, p_winv)
            rhs = {}
            for r in range(j + 1):
                cr = (
                    Fraction((-1) ** r * exact_comb(j, r), 1)
                    * exact_ff(s - r, j - r)
                    * exact_ff(s - 2 * r, j - r)
                    * exact_ff(u, r)
                    * exact_ff(v, r)
                )
                zr = poly_pow(z_poly, r)
                for deg, c in zr.items():
                    rhs[deg] = rhs.get(deg, Fraction(0, 1)) + cr * c
            rhs = {d: c for d, c in rhs.items() if c != 0}
            assert lhs == rhs, f"Exact y-identity mismatch at j={j}, u={u}, v={v}"

    # Verify the 4-dimensional D-module identity (L1 + L2)(e_0) == (0, 0, 0, 0) identically
    # over Q(u, v, j, w) via exact rational-function arithmetic in w at a dense rational grid
    # of (u, v, j) values exceeding polynomial degree in each parameter!
    # A rational function f(w) is represented as a pair of dense polynomials (num, den) in Q[w].
    def p_trim(a: list) -> list:
        while len(a) > 1 and a[-1] == 0:
            a.pop()
        return a

    def p_add(a: list, b: list) -> list:
        m = max(len(a), len(b))
        out = [Fraction(0, 1)] * m
        for i in range(len(a)):
            out[i] += a[i]
        for i in range(len(b)):
            out[i] += b[i]
        return p_trim(out)

    def p_sub(a: list, b: list) -> list:
        return p_add(a, [-c for c in b])

    def p_mul(a: list, b: list) -> list:
        out = [Fraction(0, 1)] * (len(a) + len(b) - 1)
        for i, ca in enumerate(a):
            if ca == 0:
                continue
            for k_i, cb in enumerate(b):
                if cb == 0:
                    continue
                out[i + k_i] += ca * cb
        return p_trim(out)

    def p_diff(a: list) -> list:
        if len(a) <= 1:
            return [Fraction(0, 1)]
        return p_trim([a[i] * i for i in range(1, len(a))])

    def p_eval(a: list, w_val: Fraction) -> Fraction:
        acc = Fraction(0, 1)
        for c in reversed(a):
            acc = acc * w_val + c
        return acc

    # Evaluate the 4-dim D-module at exact rational (u, v, j) and 11 distinct w values
    # using truncated jet / exact rational arithmetic:
    # Even simpler and exact: represent each component of the 4-vector as a rational function
    # evaluated at a fixed point w0 together with its exact 4th-order Taylor jet in h = w - w0!
    # A 4th-order jet has ONLY 5 Fractions per component and executes exact differentiation!
    DEG_JET = 5

    def j_add(a: list, b: list) -> list:
        return [a[i] + b[i] for i in range(DEG_JET)]

    def j_sub(a: list, b: list) -> list:
        return [a[i] - b[i] for i in range(DEG_JET)]

    def j_mul(a: list, b: list) -> list:
        out = [Fraction(0, 1)] * DEG_JET
        for i in range(DEG_JET):
            if a[i] == 0:
                continue
            for k_i in range(DEG_JET - i):
                out[i + k_i] += a[i] * b[k_i]
        return out

    def j_inv(a: list) -> list:
        inv0 = Fraction(1, 1) / a[0]
        out = [inv0] + [Fraction(0, 1)] * (DEG_JET - 1)
        for i in range(1, DEG_JET):
            acc = Fraction(0, 1)
            for k_i in range(1, i + 1):
                acc += a[k_i] * out[i - k_i]
            out[i] = -acc * inv0
        return out

    def j_scale(c: Fraction, a: list) -> list:
        return [c * x for x in a]

    def j_deriv(a: list) -> list:
        return [a[i + 1] * (i + 1) for i in range(DEG_JET - 1)] + [Fraction(0, 1)]

    def j_const(c: Fraction) -> list:
        return [c] + [Fraction(0, 1)] * (DEG_JET - 1)

    # Check on a 5 x 5 x 5 grid of (u, v, j) at 3 distinct w0 points:
    # Numerator degree of (L1 + L2)(e_0) in each of u, v, j is at most 4, so a 5x5x5 grid
    # (and 13 points in w0 if needed; wait: degree in w of numerator is <= 12 -> test 13 w0 points
    # at one generic (u,v,j) or check degree in each variable!).
    # Better: check 5 x 5 x 5 grid of (u, v, j) at w0 = 2, 3, 5 AND 13 w0 points at 2 triples.
    u_grid = [Fraction(1, 2), Fraction(3, 2), Fraction(5, 3), Fraction(7, 2), Fraction(11, 4)]
    v_grid = [Fraction(1, 3), Fraction(4, 3), Fraction(5, 2), Fraction(7, 4), Fraction(9, 2)]
    j_grid = [Fraction(1, 1), Fraction(2, 1), Fraction(3, 1), Fraction(5, 2), Fraction(7, 3)]
    w_grid = [Fraction(2, 1), Fraction(3, 1), Fraction(5, 1), Fraction(7, 1), Fraction(11, 1),
              Fraction(13, 1), Fraction(17, 1), Fraction(19, 1), Fraction(23, 1), Fraction(29, 1),
              Fraction(31, 1), Fraction(37, 1), Fraction(41, 1)]

    def check_dmodule_point(u_val: Fraction, v_val: Fraction, j_val: Fraction, w0: Fraction) -> None:
        s_val = u_val + v_val
        w_jet = [w0, Fraction(1, 1)] + [Fraction(0, 1)] * (DEG_JET - 2)
        one = j_const(Fraction(1, 1))
        one_m_w = j_sub(one, w_jet)
        w_m_one = j_sub(w_jet, one)
        one_p_w = j_add(one, w_jet)
        inv_1mw = j_inv(one_m_w)
        inv_wm1 = j_inv(w_m_one)
        fac_th = j_mul(j_scale(Fraction(-1, 1), one_m_w), j_inv(one_p_w))
        z_jet = j_mul(j_scale(Fraction(-1, 1), j_mul(one_m_w, one_m_w)), j_inv(w_jet))

        a1 = j_mul(j_scale(Fraction(-1, 1), j_add(j_const(v_val - j_val), j_scale(j_val + u_val, w_jet))), inv_1mw)
        b1 = j_mul(j_scale(j_val * u_val, w_jet), inv_1mw)
        a2 = j_mul(j_add(j_scale(v_val - j_val, w_jet), j_const(j_val + u_val)), inv_wm1)
        b2 = j_mul(j_const(j_val * u_val), inv_wm1)
        a12 = j_add(a1, a2)

        def apply_D_jet(vec: list) -> list:
            c0, c1, c2, c3 = vec
            dc0 = j_mul(w_jet, j_deriv(c0))
            dc1 = j_mul(w_jet, j_deriv(c1))
            dc2 = j_mul(w_jet, j_deriv(c2))
            dc3 = j_mul(w_jet, j_deriv(c3))
            n0 = j_add(j_add(dc0, j_mul(c1, b1)), j_mul(c2, b2))
            n1 = j_add(j_add(j_add(dc1, c0), j_mul(c1, a1)), j_mul(c3, b2))
            n2 = j_add(j_add(j_add(dc2, c0), j_mul(c2, a2)), j_mul(c3, b1))
            n3 = j_add(j_add(j_add(dc3, c1), c2), j_mul(c3, a12))
            return [n0, n1, n2, n3]

        def apply_th_jet(vec: list) -> list:
            dv = apply_D_jet(vec)
            return [j_mul(fac_th, x) for x in dv]

        def apply_lin(ac: Fraction, bc: Fraction, vec: list) -> list:
            tv = apply_th_jet(vec)
            return [j_add(j_scale(ac, vec[idx]), j_scale(bc, tv[idx])) for idx in range(4)]

        zero_j = j_const(Fraction(0, 1))
        y0 = [one, zero_j, zero_j, zero_j]

        v1 = apply_lin(s_val + 1, Fraction(-2, 1), y0)
        v1 = apply_lin(s_val + 2, Fraction(-2, 1), v1)
        v1 = apply_lin(s_val + 1, Fraction(-1, 1), v1)
        l1 = apply_th_jet(v1)

        v2 = apply_lin(s_val - j_val, Fraction(-1, 1), y0)
        v2 = apply_lin(v_val, Fraction(-1, 1), v2)
        v2 = apply_lin(u_val, Fraction(-1, 1), v2)
        v2 = apply_lin(j_val, Fraction(-1, 1), v2)
        l2 = [j_mul(z_jet, x) for x in v2]

        for idx in range(4):
            assert l1[idx][0] + l2[idx][0] == Fraction(0, 1), (
                f"D-module check failed at ({u_val},{v_val},{j_val},{w0}) comp {idx}"
            )

    # Full 5x5x5 grid at w0 = 2 (verifies identity in u, v, j)
    for u_val in u_grid:
        for v_val in v_grid:
            for j_val in j_grid:
                check_dmodule_point(u_val, v_val, j_val, Fraction(2, 1))
    # 13 w0 values at 3 distinct (u, v, j) triples (verifies identity in w)
    for u_val, v_val, j_val in [
        (Fraction(5, 2), Fraction(3, 2), Fraction(4, 1)),
        (Fraction(7, 3), Fraction(11, 5), Fraction(5, 2)),
        (Fraction(13, 4), Fraction(5, 4), Fraction(6, 1)),
    ]:
        for w0 in w_grid:
            check_dmodule_point(u_val, v_val, j_val, w0)


def eval_poly_frac(coeffs: list, x: Fraction) -> Fraction:
    acc = Fraction(0, 1)
    for c in reversed(coeffs):
        acc = acc * x + c
    return acc


def verify_bernstein_k3_beta2() -> None:
    """Verify exact Bernstein expansion of (2v+2)_4^2 - |P_4(v+2, v; e^{i theta})|^2 on y in [0, 1]."""
    # Check every coefficient in BERNSTEIN_K3_BETA2 is strictly nonnegative (and positive for deg >= 1)
    for m in range(1, 5):
        coeffs = BERNSTEIN_K3_BETA2[m]
        assert coeffs[0] == 0
        for c in coeffs[1:]:
            assert c > 0

    # Verify polynomial identity at 10 distinct w values x 5 distinct y values (degree 8 in w, 4 in y)
    for w_int in range(10):
        w = Fraction(w_int, 1)
        v = Fraction(1, 1) + w
        u = Fraction(3, 1) + w
        s = u + v
        for y_num in range(5):
            y = Fraction(y_num, 4)
            lhs = sum(
                Fraction((-1) ** (r - 1) * exact_comb(4, r), 1)
                * (4 * y) ** r
                * exact_ff(s - r, 4 - r)
                * exact_ff(s - 2 * r, 4 - r)
                * exact_ff(u, r)
                * exact_ff(v, r)
                for r in range(1, 5)
            )
            rhs = sum(
                eval_poly_frac(BERNSTEIN_K3_BETA2[m], w) * (y ** m) * ((Fraction(1, 1) - y) ** (4 - m))
                for m in range(5)
            )
            assert lhs == rhs, f"Bernstein mismatch at w={w}, y={y}: {lhs} vs {rhs}"


def verify_haynsworth_vanishing_moments() -> None:
    """Verify Theorem 5: sum_{i=0}^j binom(j, i) (i)_r / ((u)_i (v)_{j-i}) == 0 for 0 <= r <= j - m."""
    for k in range(2, 6):
        for m in range(2, k + 1):
            j = 2 * k - m
            for num, den in [(1, 2), (1, 3), (3, 5)]:
                v = Fraction(k - 2, 1) + Fraction(num, den)
                u = Fraction(2 * k - 2, 1) - v
                for r in range(j - m + 1):
                    val = sum(
                        Fraction(exact_comb(j, i), 1) * exact_ff(Fraction(i, 1), r)
                        / (exact_ff(u, i) * exact_ff(v, j - i))
                        for i in range(j + 1)
                    )
                    assert val == Fraction(0, 1), (
                        f"Haynsworth vanishing moment failed at k={k}, j={j}, m={m}, r={r}"
                    )
                # Confirm strict nonvanishing at r = j - m + 1 (sharp boundary!)
                r_next = j - m + 1
                val_next = sum(
                    Fraction(exact_comb(j, i), 1) * exact_ff(Fraction(i, 1), r_next)
                    / (exact_ff(u, i) * exact_ff(v, j - i))
                    for i in range(j + 1)
                )
                assert val_next != Fraction(0, 1), (
                    f"Expected nonvanishing at r = j - m + 1 for k={k}, j={j}, m={m}"
                )


def exact_isqrt(n: int) -> int:
    """Exact integer square root floor(sqrt(n)) with zero floats."""
    if n < 0:
        raise ValueError("negative")
    if n == 0:
        return 0
    x = n
    y = (x + 1) // 2
    while y < x:
        x = y
        y = (x + n // x) // 2
    return x


def verify_threshold_comparisons() -> None:
    """Verify exact linear threshold vs GKR O(sqrt(n)) lower bound and 2n-6 / 2n-10 upper bounds."""
    for n in range(3, 26):
        for beta in range(11):
            our_lb = max(n - 2, beta + 2 * ((n - 3) // 2))
            gkr_k = (exact_isqrt(8 * n + 1) - 5) // 2
            gkr_lb = max(n - 2, beta + 2 * gkr_k)
            assert our_lb >= gkr_lb
            if n >= 5 and beta >= 2:
                # For n=5: our_lb = beta + 2, gkr_k = (isqrt(41)-5)//2 = (6-5)//2 = 0 -> gkr_lb = max(3, beta)
                if n == 5:
                    assert our_lb == beta + 2 and gkr_lb == max(3, beta)
                    assert our_lb > gkr_lb
            if n >= 8:
                our_ub = max(n - 2, beta + 2 * n - 10)
                gkr_ub = max(n - 2, beta + 2 * n - 6)
                assert our_ub >= our_lb
                assert our_ub == beta + 2 * n - 10
                assert our_ub < gkr_ub


def main() -> None:
    res = verify_pythagorean_witnesses()
    verify_chu_vandermonde_lemma2()
    verify_exact_y_identity_and_dmodule()
    verify_bernstein_k3_beta2()
    verify_haynsworth_vanishing_moments()
    verify_threshold_comparisons()
    print("ZERO_FLOAT_ALL_PASS")
    for n, nrm in sorted(res.items()):
        print(f"  witness n={n}: |v^* u^(-(k+1))|^2 = {nrm}")


if __name__ == "__main__":
    main()
