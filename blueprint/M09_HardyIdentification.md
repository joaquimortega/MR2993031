# M09 HardyIdentification (the definitions of p. 339–340)
1. `mem_hardySpace_iff`. `→`: `f ↦ torusCoeff f n` is continuous on `L^q` (`ContinuousLinearMap.lpPairing` with the conjugate character) and vanishes on the polynomials if some `n i < 0` (`integral_torusChar`).
   `←`: `K = fejerKernel univ N` (finite `ι`), `m = fejerFactor univ N`, `T_N f = ∑_n m(n) f̂(n) χ_n`, a finite sum (`finite_fejerFactor_ne_zero`), continuous in `f ∈ L^q`.
   For a trigonometric polynomial `f = ∑ a_n χ_n`: `T_N f = ∫ K(t) (∑ a_n χ_n(t) χ_n) dt`, a Bochner integral in `L^q`, and `‖∑ a_n χ_n(t) χ_n‖_q = ‖f‖_q` (translation), so `‖T_N f‖_q ≤ ‖f‖_q` (`norm_integral_le_of_norm_le`, `∫ K = 1`). The trigonometric polynomials are dense in `L^q`, `q < ∞` (`UnitAddTorus.span_mFourierLp_closure_eq_top`, for `volume` with an instance local to that file: transport it with `torusMeasure_eq_pi`), so the bound holds for all `f`.
   `T_N χ_n = m(n) χ_n → χ_n`; by density and the uniform bound `T_N f → f` in `L^q` for all `f`. If `f̂(n) = 0` unless all `n i ≥ 0`, `T_N f` is a holomorphic polynomial. So `f` is in the closure.
2. `hasSum_norm_sq_torusCoeff`: the functions `polyLp 2 (monomial α 1)` are orthonormal and their span is dense in `H²`: `HilbertBasis.mk` in the space `hardySpace ι 2`, `lp.hasSum_norm`, `torusCoeff f (toFreq α) = ⟨z^α, f⟩`.
3. `existsUnique_mem_hardySpace_torusCoeff_eq`: the inverse of the same `HilbertBasis` (`lp`, `memℓp_gen_iff`), uniqueness by the injectivity of the coordinates.
4. `summable_and_differentiableOn_torusCoeff`: `|c_α| ≤ ‖f‖` and `∑_α ∏ r_i^{α i} ≤ ∏ 1/(1 - r_i) < ∞` for `r_i < 1` (the finite sums are bounded by products of finite geometric sums, `Finset.prod_univ_sum`). `DifferentiableOn`: `tendstoUniformlyOn_tsum` on `{|w i| < r i}`, `|z i| < r i < 1`, and `TendstoUniformlyOn.differentiableOn` of `TauCeti.Analysis.Complex.UniformLimit`.
   The statement is true for every `f ∈ L²`; for `f ∈ H²` the coefficients are all the Fourier coefficients. For infinitely many variables `mem_hardySpace_iff` is not proved: there `H^q` is the closure of the polynomials by definition.

## Implementation notes
- The description of `H^q` by Fourier coefficients is proved for finitely many variables only. The Fejér mean of a trigonometric polynomial is a Bochner integral of its translations in `L^q`, so it does not increase the norm; the density of the trigonometric polynomials gives the general case.
- The description of `H²` by the monomials holds for every index type.
- The holomorphy of the power series uses `TendstoUniformlyOn.differentiableOn` of Tau Ceti, since Mathlib's theorem on series (`differentiableOn_tsum_of_summable_norm`) is for one variable.
