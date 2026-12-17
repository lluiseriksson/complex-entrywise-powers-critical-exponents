# Exact Linear Lower Bounds, Master Peeling Positivity, and Low-Order Resolution for Complex Entrywise Power Preservers

**Author:** Lluis Eriksson (2026)  
**License:** MIT

This repository contains the complete manuscript and multi-layer verification suite accompanying the paper *"Exact Linear Lower Bounds, Master Peeling Positivity, and Low-Order Resolution for Complex Entrywise Power Preservers"*, advancing Xingzhi Zhan's 2001 conjecture (recorded in Hiai, *Linear Algebra Appl.* 431 (2009), `arXiv:0709.1235`, Acknowledgments, p. 23) and Guillot, Khare, and Rajaratnam (`arXiv:1404.6839v1`, Theorem C, Corollaries 3.2 and 3.3).

## Summary of Proved Results

1. **Theorem 1 (Exact Linear Lower Bound, all $n \ge 3, \beta \in \mathbb{Z}$):** Upgrades the phase-dependent summand of the Guillot-Khare-Rajaratnam lower bound from $O(\sqrt{n})$ to the sharp linear bound $\max(n - 2, |\beta| + 2\lfloor(n - 3)/2\rfloor)$ via unit-circle Vandermonde collapse, with explicit rank-two witness matrices $A_\epsilon \in \mathbb{P}_n(\mathbb{Q}(i))$ (for positive rational $\epsilon$) built from rational Pythagorean unit-circle points.
2. **Theorem 2 (All-Dimension Even-to-Odd Lifting and Schur Strip Reduction, all $k \ge 2$):** Proves that sharp sufficiency on $\mathbb{P}_{2k}(\mathbb{C})$ automatically lifts to $\mathbb{P}_{2k+1}(\mathbb{C})$, and reduces sharp sufficiency on $\mathbb{P}_{2k}(\mathbb{C})$ to the two narrow strips $\beta \in \{1, 2\}$.
3. **Theorem 3 (Master Peeling Positivity at $m = k$ and $m = 2$, all $k \ge 2$):** Proves unconditional positivity of the multilinear peeling operator $T_k(u,v)$ on $\mathbb{P}_k(\mathbb{C})$ for all $k \ge 2$ and provides a self-contained four-dimensional $D$-module derivation of a terminating hypergeometric product identity for $|P_j(u,v;e^{i\theta})|^2$, resolving $T_{2k-2}(u,v)$ on $\mathbb{P}_2(\mathbb{C})$ across the critical boundary and the entire Zhan strip $\beta = 1$ for all $k \ge 2$, as well as on the $\beta = 2$ strip at $k = 3$ via explicit positive Bernstein polynomials.
4. **Theorem 4 (Complete Resolution for $n \le 7$, Improved All-Dimension Upper Bound for $n \ge 8$, and Inductive Reduction):** Completely determines $\mathcal{H}_n^{\mathbb{C}}(\beta)$ for all $n \in \{3, 4, 5, 6, 7\}$ and all $\beta \in \mathbb{Z}$, improves the all-dimension upper bound by $4$ from $|\beta| + 2n - 6$ to $|\beta| + 2n - 10$ for every $n \ge 8$, and reduces the full all-$n$ conjecture by induction on $k \ge 4$ to Conjecture 5.1 ($2 \le m \le k - 1$ on $\mathcal{S}_k^{(1)} \cup \mathcal{S}_k^{(2)}$, with $m = 2$ already settled on $\mathcal{S}_k^{(1)}$).
5. **Theorem 5 (Haynsworth Vanishing-Moment and Isotropic-Subspace Theorem, all $k \ge 2$):** Proves the exact vanishing-moment identities for $0 \le r \le j - m$ and (for real $u, v$) constructs a $2^{j-m}$-dimensional totally $C^{-1}$-isotropic subspace inside $\ker(Z)$.

## Repository Layout and Verification Layers

- `paper/main.tex` and `paper/main.pdf`: Complete self-contained LaTeX manuscript and compiled PDF.
- `verify/verify_zero_float.py`: Pure stdlib exact rational verification (`fractions.Fraction` only, AST `(0, 0, 0)` zero-float gate).
- `verify/hp_check.py`: 50-digit `mpmath` numerical confirmation (`mp.dps = 50`).
- `verify/check_tex_parity.py`: Exact digit-for-digit parity check between `paper/main.tex` and `verify/verify_zero_float.py`.
- `tests/test_suite.py`: `pytest -W error` suite including AST audit, TeX parity, and 5 adversarial negative controls.
- `lean/ComplexPowers.lean` and `lean/AuditAxioms.lean`: Lean 4.36.0 `Init`-only formalization (17 audited main theorem declarations over $\mathbb{Z}$ and $\mathbb{Z}[i]$ covering the exact algebraic, Gaussian-integer witness, doubled-coordinate threshold-shifting, Chu-Vandermonde, Bernstein, and Haynsworth polynomial cores; `-DwarningAsError=true`, zero `sorry`/`admit`/`native_decide`, standard axioms subset of `{propext, Quot.sound}`). Real-parameter extensions and analytic steps (Wirtinger differentiation, integral peeling, boundary continuity, and Grace-Walsh-Szego coincidence) are proved analytically in `paper/main.tex`.

## Reproducing All Checks

```bash
python verify/verify_zero_float.py
python verify/hp_check.py
python verify/check_tex_parity.py
pytest -v -W error tests/test_suite.py

cd lean
lake build
lake env lean AuditAxioms.lean
```
