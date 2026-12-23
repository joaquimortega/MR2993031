# M02 HankelForm
Write `‖f‖_q = eLpNorm (polyFun f) q μ`, finite for every `q`.

1. `enorm_hankelForm_mul_le`. If `‖f‖₂ = 0` or `‖g‖₂ = 0`, then `f = 0` or `g = 0` (M01.10) and the left side is 0. Otherwise let `a = ‖f‖₂.toReal > 0`, `b = ‖g‖₂.toReal > 0`, `f' = a⁻¹ • f`, `g' = b⁻¹ • g`; they are in the unit ball, `H_ψ(f' g') = a⁻¹ b⁻¹ H_ψ(f g)`, and the supremum gives `‖H_ψ(f g)‖ₑ ≤ a b ‖H_ψ‖`.
2. `hankelNorm_le_iff`: `→` by 1; `←`: `iSup_le` and `M * (x * y) ≤ M` for `x, y ≤ 1`.
3. `hankelForm_mul_eq_sum`: write `f = ∑ monomial α a_α`, `g = ∑ monomial β b_β`, multiply (`Finset.sum_mul_sum`, `monomial_mul`), linearity of `hankelForm ψ` (M01.8).
4. `enorm_le_hankelNorm`. `g = 1` has norm 1. For every polynomial `f`, `|⟨ψ, f⟩| ≤ ‖H_ψ‖ ‖f‖₂`. If `‖H_ψ‖ = ∞` there is nothing to prove. Otherwise by density take `f_n → ψ` in `L²`: `‖ψ‖² ≤ ‖H_ψ‖ ‖ψ‖`.
5. `hankelNorm_eq_zero`: `→` by 4; `←` is clear.
6. `hankelNorm_le_ofReal_iff`. `←`: 2, with `‖polyLp 2 f‖ = ‖f‖₂`. `→`: the bilinear form `(f, g) ↦ H_ψ(f g)` on the dense subspace `range (polyLp 2)` of `H²` is well defined, since `polyLp 2` is injective (M01.10), and bounded by `M`; extend it by continuity. A way without extension twice: for fixed `f`, `g ↦ H_ψ(f g)` is bounded by `M ‖f‖₂ ‖g‖₂`, so by Riesz and the density there is a unique `T f ∈ H²` with `H_ψ(f g) = ⟨T f, polyLp g⟩` and `‖T f‖ ≤ M ‖f‖₂`; `f ↦ T f` is conjugate linear, and it extends to `H²` (`LinearMap.extend`/`ContinuousLinearMap.extend`, or `DenseRange` with `LinearMap.extendOfNorm`). `B x y = ⟨T x, y⟩`.
   *Another way*: `LinearMap.mkContinuous₂` on the polynomials with the norm induced from `L²` and `ContinuousLinearMap.extend` twice. The implementer chooses.
7. `enorm_hankelForm_le_eLpNorm_top`: `‖∫ p conj φ‖ₑ ≤ ∫⁻ ‖p‖ₑ ‖φ‖ₑ ≤ ‖φ‖_∞ ‖p‖₁` (`enorm_integral_le_lintegral_enorm`, `ae_le_eLpNormEssSup`).
8. `eLpNorm_polyFun_mul_le`: Hölder with exponents 2, 2 (`eLpNorm_smul_le_mul_eLpNorm` or `ENNReal.lintegral_mul_le_Lp_mul_Lq`).
9. `hankelNorm_le_symbolNorm`: `le_iInf₂`; if `P₊ φ = ψ` then `H_ψ(f g) = H_φ(f g)` (M01.12), so by 7 and 8 `|H_ψ(f g)| ≤ ‖φ‖_∞ ‖f‖₂ ‖g‖₂`; use 2.
