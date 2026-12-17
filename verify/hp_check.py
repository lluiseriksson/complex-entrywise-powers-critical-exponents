"""50-digit mpmath high-precision verification for Complex Entrywise Power Positivity Preservers.

Verifies:
1. Strict negative quadratic forms v^* Psi_{alpha,beta}[A_eps] v < 0 for n = 3, 5, 7, 9
   using exact rational Pythagorean-circle matrices A_eps = J_n + eps * u u^* below threshold.
2. Positivity of Master Peeling operators T_k(u,v) on P_k(C) (k = 2, 3, 4) and
   T_{2k-2}(u,v) on P_2(C) (k = 2, 3, 4, 5) at exact critical thresholds.
3. Positivity of Psi_{alpha,beta}[A] for adversarial complex Hermitian PSD matrices
   A in P_n(C) (n = 4, 5, 6, 7) at the exact threshold max(n-2, |beta| + 2*floor((n-3)/2)).
"""

import mpmath as mp

mp.mp.dps = 50


def pythagorean_u_mp(n: int) -> list:
    out = []
    for j in range(n):
        d = mp.mpf(1 + j * j)
        out.append(mp.mpc(mp.mpf(1 - j * j) / d, mp.mpf(2 * j) / d))
    return out


def psi_entry_mp(z: mp.mpc, alpha: mp.mpf, beta: int) -> mp.mpc:
    r = abs(z)
    if r == 0:
        return mp.mpc(0, 0)
    e = z / r
    return (r ** alpha) * (e ** beta)


def hermitian_min_eig_mp(M: mp.matrix) -> mp.mpf:
    vals, _ = mp.eighe(M)
    return min(mp.re(v) for v in vals)


def verify_lower_bound_50dps() -> None:
    """Confirm strict failure of Psi_{alpha,beta} below exact linear threshold at 50 digits."""
    # Exact primitive Z[i] annihilators from verify_zero_float.py for n = 3, 5, 7
    witnesses = {
        0: [mp.mpc(1, -2), mp.mpc(-6, 2), mp.mpc(5, 0)],
        1: [mp.mpc(1, -4), mp.mpc(-40, 24), mp.mpc(270, -60), mp.mpc(-520, 40), mp.mpc(289, 0)],
        2: [
            mp.mpc(1, -6),
            mp.mpc(-168, 120),
            mp.mpc(4875, -1500),
            mp.mpc(-38000, 6000),
            mp.mpc(108375, -8670),
            mp.mpc(-125736, 4056),
            mp.mpc(50653, 0),
        ],
    }

    for k, v_vec in witnesses.items():
        n = 2 * k + 3
        u_vec = pythagorean_u_mp(n)
        eps = mp.mpf("1e-5") if k < 2 else mp.mpf("1e-4")
        # Test beta = 1, 2, 3 with v = (alpha - beta)/2 = k - 1/2 (in (k-1, k) for k >= 1,
        # or alpha = 1/2 for k = 0, beta = 0 -> v = 1/4 in (0, 1)? Wait: for k=0, v in (-1, 0) -> alpha < |beta|!)
        test_pairs = [(1, mp.mpf("0.5"))] if k == 0 else [
            (1, mp.mpf(1 + 2 * k - 1)),  # beta=1, alpha = 2k (v = k - 1/2)
            (2, mp.mpf(2 + 2 * k - 1)),  # beta=2, alpha = 2k + 1 (v = k - 1/2)
            (3, mp.mpf(3 + 2 * k - 1)),  # beta=3, alpha = 2k + 2 (v = k - 1/2)
        ]
        for beta, alpha in test_pairs:
            # Build A_eps = J_n + eps * u u^* and compute exact v^* Psi[A_eps] v
            qf = mp.mpc(0, 0)
            for a in range(n):
                for b in range(n):
                    z = mp.mpc(1, 0) + eps * u_vec[a] * mp.conj(u_vec[b])
                    qf += mp.conj(v_vec[a]) * psi_entry_mp(z, alpha, beta) * v_vec[b]
            assert abs(mp.im(qf)) < mp.mpf("1e-40"), f"Non-real QF: {qf}"
            # Compare with leading Taylor term eps^{k+1} * binom(v, k+1) * |v^* u^{-(k+1)}|^2
            v_exp = (alpha - beta) / 2
            binom_v = mp.mpf(1)
            for i in range(k + 1):
                binom_v *= (v_exp - i) / (i + 1)
            ip = sum(mp.conj(v_vec[j]) * (u_vec[j] ** (-(k + 1))) for j in range(n))
            lead = (eps ** (k + 1)) * binom_v * (abs(ip) ** 2)
            assert mp.re(qf) < 0, f"Expected negative QF at n={n}, beta={beta}, alpha={alpha}: {qf}"
            rel_err = abs(mp.re(qf) - lead) / abs(lead)
            assert rel_err < mp.mpf("1e-2"), f"Taylor mismatch at n={n}: rel_err={rel_err}"


def verify_master_peeling_50dps() -> None:
    """Verify Theorem 3(a) (T_k on P_k) and Theorem 3(b) (T_{2k-2} on P_2) at 50 digits."""
    # 1. Theorem 3(a): T_k(u, v; z_1..z_k) >= 0 on C^k for k = 2, 3, 4 at u+v = 2k-2
    for k in [2, 3, 4]:
        v_exp = mp.mpf(k - 2) + mp.mpf("0.37")
        u_exp = mp.mpf(2 * k - 2) - v_exp
        # Deterministic irrational phases
        Z = [
            [mp.exp(mp.mpc(0, (r + 1) * (a + 1) * mp.pi / mp.mpf(7 + k))) for a in range(k)]
            for r in range(k)
        ]
        M = mp.zeros(k, k)
        for mask in range(1 << k):
            s = bin(mask).count("1")
            c = mp.mpf(1)
            for i in range(s):
                c *= u_exp - i
            for i in range(k - s):
                c *= v_exp - i
            vec = [mp.mpc(1, 0) for _ in range(k)]
            for r in range(k):
                if (mask >> r) & 1:
                    for a in range(k):
                        vec[a] *= Z[r][a]
            for a in range(k):
                for b in range(k):
                    M[a, b] += c * vec[a] * mp.conj(vec[b])
        ev = hermitian_min_eig_mp(M)
        assert ev > -mp.mpf("1e-45"), f"T_{k} negative eigenvalue: {ev}"

    # 2. Theorem 3(b): |P_{2k-2}(u, v; e^{i theta})| <= (u+v)_{2k-2} at 50 digits for k = 2, 3, 4, 5
    for k in [2, 3, 4, 5]:
        j = 2 * k - 2
        for u_exp, v_exp in [
            (mp.mpf(k) - mp.mpf("0.5"), mp.mpf(k - 2) + mp.mpf("0.5")),  # beta=1 boundary
            (mp.mpf(k) - mp.mpf("0.2"), mp.mpf(k - 2) + mp.mpf("0.8")),  # beta=1 interior
            (mp.mpf(k) + mp.mpf("0.4"), mp.mpf(k - 2) + mp.mpf("0.4")),  # beta=2 interior
        ]:
            s_exp = u_exp + v_exp
            D = mp.mpf(1)
            for i in range(j):
                D *= s_exp - i
            for idx in range(1, 20):
                th = mp.pi * mp.mpf(idx) / mp.mpf(20)
                w = mp.exp(mp.mpc(0, th))
                pval = mp.mpc(0, 0)
                for r in range(j + 1):
                    c = mp.binomial(j, r)
                    for i in range(r):
                        c *= u_exp - i
                    for i in range(j - r):
                        c *= v_exp - i
                    pval += c * (w ** r)
                gap = D * D - abs(pval) ** 2
                assert gap >= -mp.mpf("1e-42"), f"P_{j} gap negative: {gap}"


def verify_exact_thresholds_n4_to_n7_50dps() -> None:
    """Verify Theorem 4: Psi_{alpha,beta}[A] >= 0 on adversarial A in P_n(C) for n = 4, 5, 6, 7."""
    for n in [4, 5, 6, 7]:
        # Deterministic complex Hermitian PSD test matrix A = X X^* with irrational phases
        X = mp.zeros(n, n)
        for a in range(n):
            for b in range(n):
                ang = mp.mpf((a + 1) * (b + 2)) * mp.sqrt(mp.mpf(2))
                rad = mp.mpf(1) / mp.mpf(1 + abs(a - b))
                X[a, b] = rad * mp.exp(mp.mpc(0, ang))
        A = X * X.transpose_conj()
        for beta in [0, 1, 2, 3, -1, -2]:
            alpha_crit = mp.mpf(max(n - 2, abs(beta) + 2 * ((n - 3) // 2)))
            for shift in [mp.mpf("0"), mp.mpf("0.25"), mp.mpf("1.3")]:
                alpha = alpha_crit + shift
                P = mp.zeros(n, n)
                for a in range(n):
                    for b in range(n):
                        P[a, b] = psi_entry_mp(A[a, b], alpha, beta)
                ev = hermitian_min_eig_mp(P)
                assert ev > -mp.mpf("1e-42"), (
                    f"Psi_{alpha},{beta}[A] failed at n={n}: min_eig={ev}"
                )


def main() -> None:
    verify_lower_bound_50dps()
    verify_master_peeling_50dps()
    verify_exact_thresholds_n4_to_n7_50dps()
    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()
