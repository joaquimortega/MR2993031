# M04 Example and LowerBound (the Theorem, pp. 340–341)
The paper has `m = d/2`, variables `z_{2j-1}, z_{2j}`. Here the pairs are `z_{e(j,0)}, z_{e(j,1)}`, `j < m`, with `e` injective.

**Schur test.** For `a, b` with `K a b ≥ 0`: `|x_a y_b| K = (K^{1/2} |x_a| (v_b/u_a)^{1/2}) (K^{1/2} |y_b| (u_a/v_b)^{1/2})`. By Cauchy–Schwarz on `s ×ˢ t` (`Real.sum_mul_le_sqrt_mul_sqrt`, or `Finset.sum_mul_sq_le_sq_mul_sq`) the sum is at most the square root of
`∑_a |x_a|²/u_a ∑_b K v_b ≤ M ∑ |x_a|²` times the same for `y`. The case `M < 0`: if `s = ∅` both sides are 0; if `a ∈ s`, `0 ≤ ∑_b K v_b ≤ M u_a`, so `M ≥ 0`.

**The set `I`.** `pairExp e s = ∑_j single (e (j, s j)) 1`. Its value at `e (j, b)` is `1` if `s j = b`, else 0; it vanishes outside the range of `e`. So `pairExp` is injective. `pairPoly_eq_sum`: `Finset.prod_univ_sum`/`Fintype.piFinset`, or `Finset.prod_add` in the form `∏_j ∑_b F j b = ∑_s ∏_j F j (s j)` (`Fin.sum_univ_two`), and `∏ X = monomial (∑ single) 1`. `coeff_pairPoly`: from the sum and injectivity.

**Counting.** `card_filter_le_pairExp`. Let `α ≤ pairExp e s₀`, `A = {j | α (e (j, s₀ j)) = 1}`. Then `α = ∑_{j ∈ A} single (e (j, s₀ j)) 1`, `Ω(α) = α.degree = #A` (private `degree_eq_card`, `le_pairExp_iff`), and `α ≤ pairExp e s ↔ ∀ j ∈ A, s j = s₀ j`. The functions `s : Fin m → Fin 2` with prescribed values on `A` are `2^{m - #A}` (`Fintype.piFinset` with the singleton `{s₀ j}` for `j ∈ A` and `univ` otherwise, `Fintype.card_piFinset`, `Finset.prod_ite`).

**`sum_coeff_pairPoly_mul_le`** (`∑_k ρ_{jk} c_k = 2^{d/2-Ω(j)} 2^{-(d/2-Ω(j))/2} = 2^{d/4} c_j`). Nonzero terms have `α + β = pairExp e s` for a unique `s`, with `α ≤ pairExp e s`, `β = pairExp e s - α`, `|β| = m - |α|`. So the sum is at most `#{s | α ≤ pairExp e s} · 2^{-(m-|α|)/2}`, which is 0 or `2^{m-|α|} 2^{-(m-|α|)/2} = 2^{m/2} 2^{-|α|/2}`.

**Norms.** `eLpNorm_pairPoly_two`: M01.9: `‖f‖₂² = 2^m`. `hankelForm_pairPoly_self`: M01.9, the sum of `2^m` ones.
`hankelNorm_pairPoly`. `≤`: M02.2; by M02.3 and M01.9 `H_ψ(f g) = ∑_α ∑_β a_α b_β ρ_{α+β}`, `ρ ∈ {0, 1}`; Schur test with `u_α = v_α = 2^{-|α|/2}`, `M = 2^{m/2}` (both hypotheses are the previous sum, with `α + β = β + α`) and `‖f‖₂ = (∑|a_α|²)^{1/2}`. `≥` (remark on p. 341): `|H_ψ(f · 1)| = 2^m = 2^{m/2} ‖f‖₂ ‖1‖₂` and M02.1.

**`‖f‖₁`** ("an explicit computation"). `integral_norm_one_add_toCircle`: `|1 + e^{2πix}| = |e^{i(2πx + π)} - 1| = 2|cos πx|` (`Complex.norm_exp_I_mul_ofReal_sub_one`), `∫_{-1/2}^{1/2} 2 cos(πx) dx = 4/π` (`AddCircle.integral_haarAddCircle`, `AddCircle.intervalIntegral_preimage`, T = 1). `integral_norm_add_toCircle`: `|z₁ + z₂| = |1 + z₁⁻¹ z₂|`; Fubini and invariance of Haar measure: for fixed `x₀`, `∫ |1 + toCircle (x₁ - x₀)| dx₁ = 4/π` (`integral_sub_right_eq_self`; `Fin 2 → X ≃ X × X` by `measurePreserving_piFinTwo`).
`eLpNorm_pairPoly_one`: the function depends only on the variables in the range of `e`. The map `θ ↦ (j ↦ (b ↦ θ (e (j, b))))` takes `μ` to the product over `j` of the product measures of `Fin 2 → 𝕋`: composition with an injection preserves the measure (`measurePreserving_comp_embedding` in `Torus`, also used in M05) and `Measure.infinitePi_map_curry`. Then `∫ ∏_j F(x_j) = ∏_j ∫ F = (4/π)^m` (`integral_fintype_prod_eq_prod`, `infinitePi_eq_pi`).

**The lower bound.** `le_symbolNorm_pairPoly`: M03.2 with `p = f`: `2^m = |H_ψ(f)| ≤ symbolNorm ψ (4/π)^m`, so `symbolNorm ψ ≥ (π/2)^m`. `le_nehariConst_of_embedding`: M03.5: `(π/2)^m ≤ C 2^{m/2}`, and `(π/2)^m / 2^{m/2} = (π²/8)^{m/2}`.

**Weak factorization.** `eNorm_integral_mul_mul_conj_polyFun_le` (in `HankelForm`): for polynomials `g, h` it is `hankelNorm_pairPoly` and M02.1. Both sides are continuous in `(g, h) ∈ L² × L²`, because `f` is bounded, and the polynomials are dense in `H²`.
`weakNorm_pairPoly`. `≤`: `g₀ = f`, `h₀ = 1`, the others 0. `≥` (`|H_ψ(f)| = ‖H_ψ‖ ‖f‖₂`): let `f = ∑ g_j h_j` with `S = ∑ ‖g_j‖‖h_j‖`; if `S = ∞`, clear. Otherwise `∑ ∫ |g_j h_j| ≤ S < ∞`, so `2^m = ∫ f conj f = ∑_j ∫ g_j h_j conj f` (`integral_tsum`/`hasSum_integral_of_summable_integral_norm`), and `2^m ≤ 2^{m/2} S`.
`le_weakFactConst_of_embedding`: for `A` in the set, `f ∈ H¹`: `2^{m/2} = ‖f‖_{1,w} ≤ A (4/π)^m`, so `A ≥ (2^{1/2} π/4)^m = (π²/8)^{m/2}`. With `m = d/2` this is `(π²/8)^{d/4}`; the paper prints `d/2`.

**LowerBound.** `helsonPoly d = pairPoly (pairEmbedding d)` by `Fin.ext`. For even `d`, `((d/2 : ℕ) : ℝ) = d/2`. A function `ψ` equal a.e. to `polyFun f` is `polyLp 2 f` (M01.7). `symbolNorm ψ ≠ ∞`: `φ = ψ` is bounded.

## Implementation notes
- `schur_test` is stated for finite sums with a nonnegative real kernel and weights; Tau Ceti's Schur tests are for integral kernels without weights.
- Repeated computations are private lemmas of `Example`: `eNorm_two_pow`, `ofReal_two_rpow_ne_zero`, `ofReal_rpow_half_mul_self`, `pow_eq_sq_rpow_half`.
- `eNorm_integral_mul_mul_conj_polyFun_le`, `weakNorm_polyFun_le` and `eNorm_integral_mul_conj_polyFun_le_weakNorm` are in `HankelForm`; the last one gives the lower bound of `weakNorm_pairPoly`.
