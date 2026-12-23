# M08 OneVariable (Nehari's original theorem, `C₁ = 1`, quoted on p. 340)
1. `IsPolyLimit.mul`: a polynomial limit is bounded; if `|g| ≤ C`, `|h| ≤ D` and `p`, `q` are within `δ` of `g`, `h`, then `|g h - p q| ≤ (C + D + δ) δ` (`norm_mul_sub_mul_le`, used again in 4).
2. `isPolyLimit_of_differentiableOn`: `F` has a power series at 0 with radius at least `R` (`DifferentiableOn.hasFPowerSeriesOnBall` on a smaller ball `1 < R' < R`), whose partial sums converge uniformly on the closed unit disc (`HasFPowerSeriesOnBall.tendstoUniformlyOn`); they are polynomials.
3. `exists_isPolyLimit_mul_eq`. The set of `f` with the property is closed under products (`g = g₁ g₂`, `h = h₁ h₂`) and contains the constants (`g = h = c^{1/2}`). As `ℂ` is algebraically closed, `f = c ∏ (X - a)`, `|a| ≠ 1`, so it is enough to treat `X - a` (induction on the multiset of roots: `IsAlgClosed.splits`, `Polynomial.Splits.eq_prod_roots`).
   * `|a| > 1`: `z - a = -a (1 - z/a)`, `Re (1 - z/a) > 0` for `|z| < |a|`, so `s(z) = (1 - z/a)^{1/2}` (`Complex.cpow` on the slit plane) is holomorphic there; `g = h = √(-a) s`.
   * `|a| < 1`: `s(z) = (1 - conj a z)^{1/2}`, holomorphic for `|z| < 1/|a|` (everywhere if `a = 0`); `h = s`, `g = s · (z - a)/(1 - conj a z)`. `g h = z - a` and on the circle `|z - a| = |1 - conj a z|`, so `|g|² = |h|² = |z - a|`.
4. `eNorm_hankelForm_le_hankelNorm_mul`. A polynomial in the variables `Fin 1` is a polynomial `f(z)` in one variable (`MvPolynomial.uniqueAlgEquiv`). Let `M = ‖H_ψ‖ < ∞`.
   First `f` without zeros on the circle. Take `f = g h` as in 3 and polynomials `p`, `q` within `ε` of `g`, `h`. Then `|p|², |q|² ≤ |f| + K ε` and `|f - p q| ≤ K ε` on the circle, with `K` independent of `ε ≤ 1`. So `|H_ψ(f)| ≤ |H_ψ(p q)| + ‖ψ‖ K ε ≤ M (‖f‖₁ + K ε) + ‖ψ‖ K ε`, and `ε → 0`.
   General `f ≠ 0`: `f_r(z) = f(r z)` has no zeros on the circle for `r ≠ 1` close to 1, and `f_r → f` uniformly on the circle as `r → 1`; both sides are continuous. (`M = ∞`, `f ≠ 0`: clear.)
5. `nehari_theorem`: 4 and M03.2 give `symbolNorm ψ ≤ ‖H_ψ‖`; equality by M02.9; M03.3 gives `φ`.
6. `nehariConst_fin_one`: `≤`: `nehariConst_le_iff` and 5. `≥`: `one_le_nehariConst`. `weakFactConst_fin_one`: M07.8.

## Implementation notes
- The factorization is proved for the factors `X - a`, `|a| ≠ 1`, and for constants, and is stable under products.
- The zeros on the circle are removed by the dilations `f(r z)`, `r → 1`.
- A polynomial in the variables `Fin 1` is seen as a `Polynomial ℂ` through `Polynomial.aeval (X 0)`.
