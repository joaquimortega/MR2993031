/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import NehariPolydisc.WeakFactorization

/-!
# Nehari's original theorem

`C₁ = 1`. A polynomial `f` in one variable without zeros on the circle is a product `g h` with
`|g|² = |h|² = |f|` on the circle, where `g` and `h` are uniform limits of polynomials (F. Riesz).
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace Nehari

/-- A function on the circle that is a uniform limit of polynomials. -/
def IsPolyLimit (g : UnitAddCircle → ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ p : Polynomial ℂ, ∀ x, ‖g x - p.eval (AddCircle.toCircle x : ℂ)‖ ≤ ε

/-- A uniform limit of polynomials is bounded on the circle. -/
private theorem exists_bound_of_isPolyLimit {g : UnitAddCircle → ℂ}
    (hg : IsPolyLimit g) : ∃ C, ∀ x, ‖g x‖ ≤ C := by
  obtain ⟨p, hp⟩ := hg 1 one_pos
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    (f := fun z ↦ p.eval z) p.continuous.continuousOn
  refine ⟨1 + C, fun x ↦ ?_⟩
  have h1 := hC (AddCircle.toCircle x : ℂ) (by simp)
  have h2 := norm_le_insert' (g x) (p.eval (AddCircle.toCircle x : ℂ))
  linarith [hp x]

/-- If `a`, `b` are approximated within `ε` by `c`, `d`, then `a * b` is approximated by `c * d`. -/
private theorem norm_mul_sub_mul_le {a b c d : ℂ} {A B ε : ℝ} (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B)
    (hac : ‖a - c‖ ≤ ε) (hbd : ‖b - d‖ ≤ ε) : ‖a * b - c * d‖ ≤ (A + B + ε) * ε := by
  have hA : 0 ≤ A := (norm_nonneg _).trans ha
  have hε : 0 ≤ ε := (norm_nonneg _).trans hac
  have hd : ‖d‖ ≤ B + ε := (norm_le_insert b d).trans (add_le_add hb hbd)
  rw [show a * b - c * d = a * (b - d) + (a - c) * d by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc ‖a‖ * ‖b - d‖ + ‖a - c‖ * ‖d‖ ≤ A * ε + ε * (B + ε) := by gcongr
    _ = (A + B + ε) * ε := by ring

/-- The product of two uniform limits of polynomials is a uniform limit of polynomials. -/
theorem IsPolyLimit.mul {g h : UnitAddCircle → ℂ} (hg : IsPolyLimit g) (hh : IsPolyLimit h) :
    IsPolyLimit (g * h) := by
  intro ε hε
  obtain ⟨C, hC⟩ := exists_bound_of_isPolyLimit hg
  obtain ⟨D, hD⟩ := exists_bound_of_isPolyLimit hh
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  set δ := min 1 (ε / (C + D + 1))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  obtain ⟨p, hp⟩ := hg δ hδ
  obtain ⟨q, hq⟩ := hh δ hδ
  refine ⟨p * q, fun x ↦ ?_⟩
  rw [Polynomial.eval_mul]
  refine (norm_mul_sub_mul_le (hC x) (hD x) (hp x) (hq x)).trans ?_
  calc (C + D + δ) * δ ≤ (C + D + 1) * (ε / (C + D + 1)) := by
        gcongr
        exacts [min_le_left _ _, min_le_right _ _]
    _ = ε := mul_div_cancel₀ _ (by positivity)

/-- A function holomorphic near the closed disc is a uniform limit of polynomials. -/
theorem isPolyLimit_of_differentiableOn {F : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R)) :
    IsPolyLimit fun x ↦ F (AddCircle.toCircle x) := by
  intro ε hε
  obtain ⟨R₁, h1, h1R⟩ := exists_between hR
  obtain ⟨R₂, h2, h21⟩ := exists_between h1
  lift R₁ to NNReal using by linarith
  lift R₂ to NNReal using by linarith
  have hF' := (hF.mono (Metric.closedBall_subset_ball h1R)).hasFPowerSeriesOnBall
    (by exact_mod_cast (by linarith : (0 : ℝ) < R₁))
  have hu := hF'.tendstoUniformlyOn (r' := R₂) (by exact_mod_cast h21)
  obtain ⟨n, hn⟩ := ((Metric.tendstoUniformlyOn_iff.1 hu) ε hε).exists
  refine ⟨∑ k ∈ Finset.range n, Polynomial.monomial k ((cauchyPowerSeries F 0 R₁).coeff k),
    fun x ↦ ?_⟩
  have h3 := hn (AddCircle.toCircle x : ℂ) (by simpa using h2)
  rw [dist_eq_norm, zero_add, FormalMultilinearSeries.partialSum] at h3
  have h4 : (∑ k ∈ Finset.range n, Polynomial.monomial k ((cauchyPowerSeries F 0 R₁).coeff k)).eval
      (AddCircle.toCircle x : ℂ) =
      ∑ k ∈ Finset.range n, cauchyPowerSeries F 0 R₁ k fun _ ↦ (AddCircle.toCircle x : ℂ) := by
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Polynomial.eval_monomial, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul,
      mul_comm]
  rw [h4]
  exact h3.le

/-- `f = g h` on the circle with `g`, `h` uniform limits of polynomials and
`|g|² = |h|² = |f|`: the conclusion of the Riesz factorization. -/
private def HasRieszFactorization (f : Polynomial ℂ) : Prop :=
  ∃ g h : UnitAddCircle → ℂ, IsPolyLimit g ∧ IsPolyLimit h ∧ ∀ x,
      f.eval (AddCircle.toCircle x : ℂ) = g x * h x ∧
      ‖g x‖ ^ 2 = ‖f.eval (AddCircle.toCircle x : ℂ)‖ ∧
      ‖h x‖ ^ 2 = ‖f.eval (AddCircle.toCircle x : ℂ)‖

/-- The polynomials with a Riesz factorization are stable under products. -/
private theorem HasRieszFactorization.mul {f₁ f₂ : Polynomial ℂ}
    (h₁ : HasRieszFactorization f₁) (h₂ : HasRieszFactorization f₂) :
    HasRieszFactorization (f₁ * f₂) := by
  obtain ⟨g₁, k₁, hg₁, hk₁, h₁⟩ := h₁
  obtain ⟨g₂, k₂, hg₂, hk₂, h₂⟩ := h₂
  refine ⟨g₁ * g₂, k₁ * k₂, IsPolyLimit.mul hg₁ hg₂, IsPolyLimit.mul hk₁ hk₂, fun x ↦ ?_⟩
  obtain ⟨a₁, b₁, c₁⟩ := h₁ x
  obtain ⟨a₂, b₂, c₂⟩ := h₂ x
  refine ⟨?_, ?_, ?_⟩
  · rw [Polynomial.eval_mul, a₁, a₂, Pi.mul_apply, Pi.mul_apply]; ring
  · rw [Polynomial.eval_mul, Pi.mul_apply, norm_mul, norm_mul, mul_pow, b₁, b₂]
  · rw [Polynomial.eval_mul, Pi.mul_apply, norm_mul, norm_mul, mul_pow, c₁, c₂]

/-- Constant functions are uniform limits of polynomials. -/
private theorem isPolyLimit_const (c : ℂ) : IsPolyLimit fun _ ↦ c :=
  fun ε hε ↦ ⟨Polynomial.C c, fun x ↦ by simpa using hε.le⟩

/-- A constant has a Riesz factorization. -/
private theorem hasRieszFactorization_C (c : ℂ) : HasRieszFactorization (Polynomial.C c) := by
  refine ⟨fun _ ↦ c ^ (2⁻¹ : ℂ), fun _ ↦ c ^ (2⁻¹ : ℂ), isPolyLimit_const _,
    isPolyLimit_const _, fun x ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [Polynomial.eval_C, ← pow_two, Complex.cpow_ofNat_inv_pow]
  · rw [Polynomial.eval_C, ← norm_pow, Complex.cpow_ofNat_inv_pow]
  · rw [Polynomial.eval_C, ← norm_pow, Complex.cpow_ofNat_inv_pow]

/-- `(1 - b z)^{1/2}` is holomorphic for `|z| < 1/|b|`. -/
private theorem differentiableOn_sqrt_one_sub_mul {b : ℂ} {R : ℝ} (hb : ‖b‖ * R ≤ 1) :
    DifferentiableOn ℂ (fun z ↦ (1 - b * z) ^ (2⁻¹ : ℂ)) (Metric.ball 0 R) := by
  intro z hz
  have h1 : ‖b * z‖ < 1 := by
    rcases eq_or_ne b 0 with rfl | hb0
    · simp
    rw [norm_mul]
    exact (mul_lt_mul_of_pos_left (mem_ball_zero_iff.1 hz) (norm_pos_iff.2 hb0)).trans_le hb
  have h2 : 1 - b * z ∈ Complex.slitPlane := by
    left
    have := (Complex.abs_re_le_norm (b * z)).trans_lt h1
    simp only [Complex.sub_re, Complex.one_re]
    linarith [(abs_lt.1 this).2]
  have h3 : DifferentiableAt ℂ (fun z ↦ 1 - b * z) z := by fun_prop
  exact (h3.cpow_const h2).differentiableWithinAt

/-- `z - a`, `|a| < 1`, has a Riesz factorization: `h = (1 - ā z)^{1/2}` and
`g = h (z - a) / (1 - ā z)`. -/
private theorem hasRieszFactorization_X_sub_C_of_lt {a : ℂ} (ha : ‖a‖ < 1) :
    HasRieszFactorization (Polynomial.X - Polynomial.C a) := by
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 < R ∧ ‖conj a‖ * R < 1 := by
    rw [Complex.norm_conj]
    have h : Tendsto (fun R ↦ ‖a‖ * R) (𝓝[>] 1) (𝓝 (‖a‖ * 1)) :=
      (tendsto_const_nhds.mul tendsto_id).mono_left nhdsWithin_le_nhds
    rw [mul_one] at h
    obtain ⟨R, h1, h2⟩ := ((h.eventually_lt_const ha).and self_mem_nhdsWithin).exists
    exact ⟨R, h2, h1⟩
  have hs := differentiableOn_sqrt_one_sub_mul hR.le
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) R, 1 - conj a * z ≠ 0 := by
    intro z hz h0
    have h1 : ‖conj a * z‖ < 1 := by
      rw [norm_mul]
      refine lt_of_le_of_lt ?_ hR
      gcongr
      exact (mem_ball_zero_iff.1 hz).le
    rw [← sub_eq_zero.1 h0, norm_one] at h1
    exact lt_irrefl _ h1
  have hb : DifferentiableOn ℂ (fun z ↦ (z - a) / (1 - conj a * z)) (Metric.ball 0 R) :=
    DifferentiableOn.div (by fun_prop) (by fun_prop) hne
  refine ⟨_, _, isPolyLimit_of_differentiableOn hR1 (hs.mul hb),
    isPolyLimit_of_differentiableOn hR1 hs, fun x ↦ ?_⟩
  have hx : ‖(AddCircle.toCircle x : ℂ)‖ = 1 := Circle.norm_coe _
  have hx0 := hne (AddCircle.toCircle x : ℂ) (by simpa using hR1)
  set z := (AddCircle.toCircle x : ℂ)
  have h1 := Complex.cpow_ofNat_inv_pow (1 - conj a * z) 2
  have h2 : ‖z - a‖ = ‖1 - conj a * z‖ := by
    have h3 : 1 - conj a * z = z * conj (z - a) := by
      rw [map_sub, mul_sub, Complex.mul_conj', hx]
      push_cast
      ring
    rw [h3, norm_mul, hx, one_mul, Complex.norm_conj]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Pi.mul_apply]
  set w := (1 - conj a * z) ^ (2⁻¹ : ℂ)
  refine ⟨?_, ?_, ?_⟩
  · rw [show w * ((z - a) / (1 - conj a * z)) * w = w ^ 2 * ((z - a) / (1 - conj a * z)) by ring,
      h1, mul_div_cancel₀ _ hx0]
  · rw [← norm_pow, mul_pow, h1, norm_mul, norm_pow, norm_div, h2,
      div_self (norm_ne_zero_iff.2 hx0), one_pow, mul_one]
  · rw [← norm_pow, h1, h2]

/-- `z - a`, `|a| > 1`, has a Riesz factorization: `g = h = (-a (1 - z / a))^{1/2}`. -/
private theorem hasRieszFactorization_X_sub_C_of_gt {a : ℂ} (ha : 1 < ‖a‖) :
    HasRieszFactorization (Polynomial.X - Polynomial.C a) := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans ha)
  have hs := differentiableOn_sqrt_one_sub_mul (b := a⁻¹) (R := ‖a‖) (by
    rw [norm_inv, inv_mul_cancel₀ (norm_ne_zero_iff.2 ha0)])
  have hg := isPolyLimit_of_differentiableOn ha (hs.const_mul ((-a) ^ (2⁻¹ : ℂ)))
  refine ⟨_, _, hg, hg, fun x ↦ ?_⟩
  set z := (AddCircle.toCircle x : ℂ)
  have h1 : ((-a) ^ (2⁻¹ : ℂ) * (1 - a⁻¹ * z) ^ (2⁻¹ : ℂ)) ^ 2 = z - a := by
    rw [mul_pow, Complex.cpow_ofNat_inv_pow, Complex.cpow_ofNat_inv_pow]
    field_simp
    ring
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  refine ⟨?_, ?_, ?_⟩
  · rw [← pow_two, h1]
  · rw [← norm_pow, h1]
  · rw [← norm_pow, h1]

/-- `z - a` with `a` off the circle has a Riesz factorization. -/
private theorem hasRieszFactorization_X_sub_C {a : ℂ} (ha : ‖a‖ ≠ 1) :
    HasRieszFactorization (Polynomial.X - Polynomial.C a) :=
  ha.lt_or_gt.elim hasRieszFactorization_X_sub_C_of_lt hasRieszFactorization_X_sub_C_of_gt

/-- **Riesz factorization** of a polynomial without zeros on the circle. -/
theorem exists_isPolyLimit_mul_eq (f : Polynomial ℂ) (hf : ∀ z : ℂ, ‖z‖ = 1 → f.eval z ≠ 0) :
    ∃ g h : UnitAddCircle → ℂ, IsPolyLimit g ∧ IsPolyLimit h ∧ ∀ x,
      f.eval (AddCircle.toCircle x : ℂ) = g x * h x ∧
      ‖g x‖ ^ 2 = ‖f.eval (AddCircle.toCircle x : ℂ)‖ ∧
      ‖h x‖ ^ 2 = ‖f.eval (AddCircle.toCircle x : ℂ)‖ := by
  change HasRieszFactorization f
  rw [(IsAlgClosed.splits f).eq_prod_roots]
  refine (hasRieszFactorization_C _).mul ?_
  have hr : ∀ a ∈ f.roots, ‖a‖ ≠ 1 := fun a ha h ↦ hf a h (Polynomial.isRoot_of_mem_roots ha)
  generalize f.roots = m at hr ⊢
  induction m using Multiset.induction_on with
  | empty => simpa using hasRieszFactorization_C 1
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    exact (hasRieszFactorization_X_sub_C (hr a (Multiset.mem_cons_self a s))).mul
      (ih fun b hb ↦ hr b (Multiset.mem_cons_of_mem hb))

/-- A polynomial in one variable as a polynomial in the variables `Fin 1`. -/
private def ofUnivariate : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin 1) ℂ :=
  Polynomial.aeval (MvPolynomial.X 0)

/-- The values on the torus of a polynomial in one variable. -/
private theorem polyFun_ofUnivariate (f : Polynomial ℂ) (θ : Torus (Fin 1)) :
    polyFun (ofUnivariate f) θ = f.eval (AddCircle.toCircle (θ 0) : ℂ) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [polyFun, ofUnivariate, map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | monomial n a => simp [polyFun, ofUnivariate, Polynomial.aeval_monomial]

/-- Every polynomial in the variables `Fin 1` is a polynomial in one variable. -/
private theorem exists_ofUnivariate_eq (p : MvPolynomial (Fin 1) ℂ) : ∃ f, ofUnivariate f = p :=
  ⟨_, (MvPolynomial.uniqueAlgEquiv ℂ (Fin 1)).symm_apply_apply p⟩

section

variable {ι : Type*}

/-- The `L²` norm of a polynomial is at most its supremum on the torus. -/
private theorem norm_polyLp_le_of_forall_le {p : MvPolynomial ι ℂ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ θ, ‖polyFun p θ‖ ≤ C) : ‖polyLp 2 p‖ ≤ C := by
  rw [← ENNReal.ofReal_le_ofReal_iff hC0, ofReal_norm, eNorm_polyLp]
  refine (eLpNorm_le_of_ae_bound (measurable_polyFun p).aestronglyMeasurable
    (.of_forall hC)).trans ?_
  simp

/-- `H_ψ` is continuous for uniform convergence on the torus. -/
private theorem norm_hankelForm_sub_le_of_forall (ψ : Lp ℂ 2 (torusMeasure ι))
    {p r : MvPolynomial ι ℂ} {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ θ, ‖polyFun p θ - polyFun r θ‖ ≤ C) :
    ‖hankelForm ψ p - hankelForm ψ r‖ ≤ ‖ψ‖ * C := by
  rw [hankelForm_eq_inner, hankelForm_eq_inner, ← inner_sub_right, ← map_sub]
  refine (norm_inner_le_norm _ _).trans ?_
  gcongr
  exact norm_polyLp_le_of_forall_le hC0 fun θ ↦ by simpa [polyFun] using hC θ

/-- The square of the `L²` norm of a polynomial is the integral of `|p|²`. -/
private theorem norm_polyLp_sq_eq_integral (p : MvPolynomial ι ℂ) :
    ‖polyLp 2 p‖ ^ 2 = ∫ θ, ‖polyFun p θ‖ ^ 2 ∂torusMeasure ι := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_polyLp (q := 2) p] with θ hθ
  rw [hθ, inner_self_eq_norm_sq]

/-- `|H_ψ(p q)| ≤ M (‖f‖₁ + δ)` if `|p|²` and `|q|²` are at most `|f| + δ` and `‖H_ψ‖ ≤ M`. -/
private theorem norm_hankelForm_mul_le_integral {ψ : Lp ℂ 2 (torusMeasure ι)} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : hankelNorm ψ ≤ ENNReal.ofReal M) {f p q : MvPolynomial ι ℂ} {δ : ℝ}
    (hp : ∀ θ, ‖polyFun p θ‖ ^ 2 ≤ ‖polyFun f θ‖ + δ)
    (hq : ∀ θ, ‖polyFun q θ‖ ^ 2 ≤ ‖polyFun f θ‖ + δ) :
    ‖hankelForm ψ (p * q)‖ ≤ M * (∫ θ, ‖polyFun f θ‖ ∂torusMeasure ι + δ) := by
  have hint : Integrable (fun θ ↦ ‖polyFun f θ‖) (torusMeasure ι) :=
    (memLp_one_iff_integrable.1 (memLp_polyFun f 1)).norm
  have key {p : MvPolynomial ι ℂ} (hp : ∀ θ, ‖polyFun p θ‖ ^ 2 ≤ ‖polyFun f θ‖ + δ) :
      ‖polyLp 2 p‖ ^ 2 ≤ ∫ θ, ‖polyFun f θ‖ ∂torusMeasure ι + δ := by
    have h4 : ∫ θ, (‖polyFun f θ‖ + δ) ∂torusMeasure ι =
        ∫ θ, ‖polyFun f θ‖ ∂torusMeasure ι + δ := by
      rw [integral_add hint (integrable_const _)]
      simp
    rw [norm_polyLp_sq_eq_integral, ← h4]
    refine integral_mono_of_nonneg (.of_forall fun θ ↦ by positivity)
      (hint.add (integrable_const _)) (.of_forall hp)
  have h5 := eNorm_hankelForm_mul_le ψ p q
  rw [← eNorm_polyLp, ← eNorm_polyLp] at h5
  have h6 := h5.trans (mul_le_mul_left hM _)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul hM0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h6
  refine h6.trans ?_
  gcongr
  nlinarith [key hp, key hq, sq_nonneg (‖polyLp 2 p‖ - ‖polyLp 2 q‖)]

end

/-- A function close to `u` has a square of modulus not much bigger than that of `u`. -/
private theorem norm_sq_le_norm_sq_add {u v : ℂ} {ε : ℝ} (h : ‖u - v‖ ≤ ε) :
    ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 + (2 * ‖u‖ + ε) * ε := by
  have h1 : ‖v‖ ≤ ‖u‖ + ε := (norm_le_insert u v).trans (by gcongr)
  exact (pow_le_pow_left₀ (norm_nonneg v) h1 2).trans_eq (by ring)

/-- `|H_ψ(f)| ≤ M ‖f‖₁` for a polynomial `f` without zeros on the circle. -/
private theorem norm_hankelForm_le_of_eval_ne_zero {ψ : Lp ℂ 2 (torusMeasure (Fin 1))}
    {M : ℝ} (hM0 : 0 ≤ M) (hM : hankelNorm ψ ≤ ENNReal.ofReal M) {f : Polynomial ℂ}
    (hf : ∀ z : ℂ, ‖z‖ = 1 → f.eval z ≠ 0) :
    ‖hankelForm ψ (ofUnivariate f)‖ ≤
      M * ∫ θ, ‖polyFun (ofUnivariate f) θ‖ ∂torusMeasure (Fin 1) := by
  obtain ⟨g, h, hg, hh, hfgh⟩ := exists_isPolyLimit_mul_eq f hf
  obtain ⟨C, hC⟩ := exists_bound_of_isPolyLimit hg
  obtain ⟨D, hD⟩ := exists_bound_of_isPolyLimit hh
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  set I := ∫ θ, ‖polyFun (ofUnivariate f) θ‖ ∂torusMeasure (Fin 1)
  set K := 2 * C + 2 * D + 1
  have main : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ‖hankelForm ψ (ofUnivariate f)‖ ≤ M * (I + K * ε) + ‖ψ‖ * (K * ε) := by
    intro ε hε hε1
    obtain ⟨p, hp⟩ := hg ε hε
    obtain ⟨q, hq⟩ := hh ε hε
    have hsq {u v : ℂ} {B : ℝ} (hu : ‖u‖ ≤ B) (huv : ‖u - v‖ ≤ ε) (hB : 2 * B + 1 ≤ K) :
        ‖v‖ ^ 2 ≤ ‖u‖ ^ 2 + K * ε := by
      refine (norm_sq_le_norm_sq_add huv).trans ?_
      gcongr
      linarith
    have h1 := norm_hankelForm_mul_le_integral hM0 hM (f := ofUnivariate f)
      (p := ofUnivariate p) (q := ofUnivariate q)
      (δ := K * ε) (fun θ ↦ by
        rw [polyFun_ofUnivariate, polyFun_ofUnivariate, ← (hfgh (θ 0)).2.1]
        exact hsq (hC _) (hp _) (by simp only [K]; linarith)) (fun θ ↦ by
        rw [polyFun_ofUnivariate, polyFun_ofUnivariate, ← (hfgh (θ 0)).2.2]
        exact hsq (hD _) (hq _) (by simp only [K]; linarith))
    have h2 := norm_hankelForm_sub_le_of_forall ψ (p := ofUnivariate f)
      (r := ofUnivariate p * ofUnivariate q)
      (C := K * ε) (by positivity) (fun θ ↦ by
        rw [← map_mul, polyFun_ofUnivariate, polyFun_ofUnivariate, Polynomial.eval_mul,
          (hfgh (θ 0)).1]
        refine (norm_mul_sub_mul_le (hC _) (hD _) (hp _) (hq _)).trans ?_
        gcongr
        simp only [K]
        linarith)
    have h3 := norm_le_insert' (hankelForm ψ (ofUnivariate f))
      (hankelForm ψ (ofUnivariate p * ofUnivariate q))
    linarith
  have hlim : Tendsto (fun ε : ℝ ↦ M * (I + K * ε) + ‖ψ‖ * (K * ε)) (𝓝[>] 0) (𝓝 (M * I)) := by
    have : Continuous fun ε : ℝ ↦ M * (I + K * ε) + ‖ψ‖ * (K * ε) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ))] with ε hε
  exact main ε hε.1 hε.2

/-- The distance on the circle between a polynomial `f(z)` and its dilation `f(r z)`. -/
private theorem norm_eval_sub_eval_mul_le (f : Polynomial ℂ) (r : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖f.eval z - f.eval (r * z)‖ ≤
      ∑ k ∈ Finset.range (f.natDegree + 1), ‖f.coeff k‖ * |r ^ k - 1| := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  have h1 : f.coeff k * z ^ k - f.coeff k * (r * z) ^ k =
      f.coeff k * z ^ k * (((1 - r ^ k : ℝ)) : ℂ) := by push_cast; ring
  rw [h1, norm_mul, norm_mul, norm_pow, hz, one_pow, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_sub_comm]

/-- `|H_ψ(f)| ≤ M ‖f‖₁` for every polynomial `f`: the zeros on the circle are removed by the
dilations `f(r z)`, `r → 1`. -/
private theorem norm_hankelForm_ofUnivariate_le {ψ : Lp ℂ 2 (torusMeasure (Fin 1))}
    {M : ℝ} (hM0 : 0 ≤ M) (hM : hankelNorm ψ ≤ ENNReal.ofReal M) (f : Polynomial ℂ) :
    ‖hankelForm ψ (ofUnivariate f)‖ ≤
      M * ∫ θ, ‖polyFun (ofUnivariate f) θ‖ ∂torusMeasure (Fin 1) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp [hankelForm, polyFun]
  have hint (f : MvPolynomial (Fin 1) ℂ) :
      Integrable (fun θ ↦ ‖polyFun f θ‖) (torusMeasure (Fin 1)) :=
    (memLp_one_iff_integrable.1 (memLp_polyFun f 1)).norm
  let F (r : ℝ) : Polynomial ℂ := f.comp (Polynomial.C (r : ℂ) * Polynomial.X)
  have hF (r : ℝ) (z : ℂ) : (F r).eval z = f.eval (r * z) := by simp [F]
  let δ (r : ℝ) : ℝ := ∑ k ∈ Finset.range (f.natDegree + 1), ‖f.coeff k‖ * |r ^ k - 1|
  have hδ0 (r : ℝ) : 0 ≤ δ r := Finset.sum_nonneg fun k _ ↦ by positivity
  set I := ∫ θ, ‖polyFun (ofUnivariate f) θ‖ ∂torusMeasure (Fin 1)
  have main : ∀ᶠ r in 𝓝[≠] (1 : ℝ),
      ‖hankelForm ψ (ofUnivariate f)‖ ≤ M * (I + δ r) + ‖ψ‖ * δ r := by
    have hS : ((fun a : ℂ ↦ ‖a‖) '' (f.roots.toFinset : Set ℂ) \ {1}).Finite :=
      ((Finset.finite_toSet _).image _).subset Set.sdiff_subset
    have h1 : ∀ᶠ r in 𝓝[≠] (1 : ℝ), r ∉ (fun a : ℂ ↦ ‖a‖) '' (f.roots.toFinset : Set ℂ) \ {1} :=
      nhdsWithin_le_nhds (hS.isClosed.isOpen_compl.mem_nhds (by simp))
    have h2 : ∀ᶠ r in 𝓝[≠] (1 : ℝ), 0 < r := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    filter_upwards [h1, h2, self_mem_nhdsWithin] with r hr hr0 hr1
    have hz : ∀ z : ℂ, ‖z‖ = 1 → (F r).eval z ≠ 0 := by
      intro z hz h0
      rw [hF] at h0
      refine hr ⟨⟨r * z, ?_, ?_⟩, hr1⟩
      · simp [hf0, h0]
      · simp [hz, abs_of_pos hr0]
    have h3 := norm_hankelForm_le_of_eval_ne_zero hM0 hM hz
    have h4 (θ : Torus (Fin 1)) :
        ‖polyFun (ofUnivariate f) θ - polyFun (ofUnivariate (F r)) θ‖ ≤ δ r := by
      rw [polyFun_ofUnivariate, polyFun_ofUnivariate, hF]
      exact norm_eval_sub_eval_mul_le f r (Circle.norm_coe _)
    have h5 := norm_hankelForm_sub_le_of_forall ψ (hδ0 r) h4
    have h6 : ∫ θ, ‖polyFun (ofUnivariate (F r)) θ‖ ∂torusMeasure (Fin 1) ≤ I + δ r := by
      have h7 : ∫ θ, (‖polyFun (ofUnivariate f) θ‖ + δ r) ∂torusMeasure (Fin 1) = I + δ r := by
        rw [integral_add (hint _) (integrable_const _)]
        simp [I]
      rw [← h7]
      refine integral_mono (hint _) ((hint _).add (integrable_const _)) fun θ ↦ ?_
      have := norm_le_insert (polyFun (ofUnivariate f) θ) (polyFun (ofUnivariate (F r)) θ)
      linarith [h4 θ]
    have h8 := norm_le_insert' (hankelForm ψ (ofUnivariate f)) (hankelForm ψ (ofUnivariate (F r)))
    have h9 := h3.trans (mul_le_mul_of_nonneg_left h6 hM0)
    linarith
  have hlim : Tendsto (fun r : ℝ ↦ M * (I + δ r) + ‖ψ‖ * δ r) (𝓝[≠] 1) (𝓝 (M * I)) := by
    have : Continuous fun r : ℝ ↦ M * (I + δ r) + ‖ψ‖ * δ r := by fun_prop
    simpa [δ] using (this.tendsto 1).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim main

/-- The functional of a Hankel form in one variable, on `H¹`. -/
theorem eNorm_hankelForm_le_hankelNorm_mul (ψ : Lp ℂ 2 (torusMeasure (Fin 1)))
    (p : MvPolynomial (Fin 1) ℂ) :
    ‖hankelForm ψ p‖ₑ ≤ hankelNorm ψ * eLpNorm (polyFun p) 1 (torusMeasure (Fin 1)) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp [hankelForm, polyFun]
  rcases eq_or_ne (hankelNorm ψ) ∞ with hM | hM
  · rw [hM, ENNReal.top_mul ((eLpNorm_polyFun_eq_zero one_ne_zero).not.2 hp0)]
    exact le_top
  obtain ⟨f, rfl⟩ := exists_ofUnivariate_eq p
  have h := norm_hankelForm_ofUnivariate_le ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hM).ge f
  have h1 : eLpNorm (polyFun (ofUnivariate f)) 1 (torusMeasure (Fin 1)) =
      ENNReal.ofReal (∫ θ, ‖polyFun (ofUnivariate f) θ‖ ∂torusMeasure (Fin 1)) := by
    rw [eLpNorm_one_eq_lintegral_eNorm (measurable_polyFun _).aestronglyMeasurable,
      ofReal_integral_norm_eq_lintegral_eNorm (memLp_one_iff_integrable.1 (memLp_polyFun _ 1))]
  rw [h1, ← ENNReal.ofReal_toReal hM, ← ofReal_norm, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal h

/-- **Nehari's theorem** on the disc: a bounded Hankel form has a symbol `φ` with
`‖φ‖_∞ = ‖H_ψ‖`. -/
theorem nehari_theorem {ψ : Lp ℂ 2 (torusMeasure (Fin 1))} (hψ : ψ ∈ hardySpace (Fin 1) 2)
    (h : hankelNorm ψ ≠ ∞) :
    ∃ φ, rieszProjection (Fin 1) φ = ψ ∧ eLpNorm φ ∞ (torusMeasure (Fin 1)) = hankelNorm ψ := by
  have h1 : symbolNorm ψ = hankelNorm ψ := le_antisymm
    ((symbolNorm_le_iff hψ).2 (eNorm_hankelForm_le_hankelNorm_mul ψ)) (hankelNorm_le_symbolNorm ψ)
  rw [← h1] at h ⊢
  exact exists_rieszProjection_eq_and_eLpNorm_eq h

/-- `C₁ = 1`. -/
theorem nehariConst_fin_one : nehariConst (Fin 1) = 1 := by
  refine le_antisymm (nehariConst_le_iff.2 fun ψ hψ _ ↦ ?_) one_le_nehariConst
  rw [one_mul]
  exact (symbolNorm_le_iff hψ).2 (eNorm_hankelForm_le_hankelNorm_mul ψ)

/-- `A₁ = 1`. -/
theorem weakFactConst_fin_one : weakFactConst (Fin 1) = 1 := by
  rw [weakFactConst_eq_nehariConst, nehariConst_fin_one]

end Nehari
