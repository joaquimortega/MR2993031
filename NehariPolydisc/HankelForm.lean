/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import NehariPolydisc.Torus

/-!
# Bounded Hankel forms

The norm of a Hankel form, its matrix, its extension to `H² × H²`, and the trivial half of
Nehari's theorem: the form of a bounded function is bounded. Also the form of a polynomial on
products of functions of `H²` and its bound by the weak norm `‖·‖_{1,w}`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Nehari

variable {ι : Type*}

/-- Every nonzero polynomial is a multiple `a • f'` of a polynomial `f'` in the unit ball of
`H²`, with `|a| = ‖f‖₂`. -/
private theorem exists_normalize (f : MvPolynomial ι ℂ) (hf : f ≠ 0) :
    ∃ a : ℂ, a ≠ 0 ∧ ‖a‖ₑ = eLpNorm (polyFun f) 2 (torusMeasure ι) ∧
      eLpNorm (polyFun (a⁻¹ • f)) 2 (torusMeasure ι) ≤ 1 := by
  set A := eLpNorm (polyFun f) 2 (torusMeasure ι)
  have h0 : A ≠ 0 := fun h ↦ hf ((eLpNorm_polyFun_eq_zero two_ne_zero).mp h)
  have ht : A ≠ ∞ := eLpNorm_polyFun_ne_top f 2
  have hn : ‖((A.toReal : ℝ) : ℂ)‖ₑ = A := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ht]
  have h1 : ((A.toReal : ℝ) : ℂ) ≠ 0 := by
    simpa [ENNReal.toReal_eq_zero_iff] using ⟨h0, ht⟩
  refine ⟨_, h1, hn, ?_⟩
  rw [eLpNorm_polyFun_smul, eNorm_inv h1, hn, ENNReal.inv_mul_cancel h0 ht]

/-- The bound given by the norm of the form, for polynomials of any norm. -/
theorem eNorm_hankelForm_mul_le (ψ : Lp ℂ 2 (torusMeasure ι)) (f g : MvPolynomial ι ℂ) :
    ‖hankelForm ψ (f * g)‖ₑ ≤ hankelNorm ψ * (eLpNorm (polyFun f) 2 (torusMeasure ι) *
      eLpNorm (polyFun g) 2 (torusMeasure ι)) := by
  by_cases hf : f = 0
  · subst hf; simp [hankelForm, polyFun]
  by_cases hg : g = 0
  · subst hg; simp [hankelForm, polyFun]
  obtain ⟨a, ha, ha', hfa⟩ := exists_normalize f hf
  obtain ⟨b, hb, hb', hgb⟩ := exists_normalize g hg
  have h : ‖hankelForm ψ ((a⁻¹ • f) * (b⁻¹ • g))‖ₑ ≤ hankelNorm ψ :=
    le_iSup₂_of_le (a⁻¹ • f) (b⁻¹ • g) (le_iSup₂_of_le hfa hgb le_rfl)
  have he : hankelForm ψ (f * g) = a * b * hankelForm ψ ((a⁻¹ • f) * (b⁻¹ • g)) := by
    rw [smul_mul_smul_comm, hankelForm_smul]
    field_simp
  rw [he, eNorm_mul, eNorm_mul, ha', hb', mul_comm (hankelNorm ψ)]
  gcongr

/-- The class of the constant polynomial `1` has norm `1` in `L²`. -/
private theorem norm_polyLp_one : ‖polyLp 2 (1 : MvPolynomial ι ℂ)‖ = 1 := by
  rw [← toReal_eNorm, eNorm_polyLp, eLpNorm_polyFun_one _ two_ne_zero, ENNReal.toReal_one]

/-- The bound `‖H_ψ‖ ‖f‖₂ ‖g‖₂` for a bounded form, in real numbers. -/
private theorem norm_hankelForm_mul_le {ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : hankelNorm ψ ≠ ∞)
    (f g : MvPolynomial ι ℂ) :
    ‖hankelForm ψ (f * g)‖ ≤ (hankelNorm ψ).toReal * (‖polyLp 2 f‖ * ‖polyLp 2 g‖) := by
  have h := eNorm_hankelForm_mul_le ψ f g
  rw [← eNorm_polyLp, ← eNorm_polyLp] at h
  have := ENNReal.toReal_mono (by finiteness) h
  simpa only [ENNReal.toReal_mul, toReal_eNorm] using this

/-- `‖H_ψ‖ ≤ M` if and only if `|H_ψ(f g)| ≤ M ‖f‖₂ ‖g‖₂` for all polynomials `f`, `g`. -/
theorem hankelNorm_le_iff {ψ : Lp ℂ 2 (torusMeasure ι)} {M : ℝ≥0∞} :
    hankelNorm ψ ≤ M ↔ ∀ f g : MvPolynomial ι ℂ, ‖hankelForm ψ (f * g)‖ₑ ≤
      M * (eLpNorm (polyFun f) 2 (torusMeasure ι) * eLpNorm (polyFun g) 2 (torusMeasure ι)) := by
  constructor
  · intro h f g
    exact (eNorm_hankelForm_mul_le ψ f g).trans (by gcongr)
  · intro h
    refine iSup₂_le fun f g ↦ iSup₂_le fun hf hg ↦ (h f g).trans ?_
    calc _ ≤ M * (1 * 1) := by gcongr
      _ = M := by simp

/-- The matrix of the Hankel form: `H_ψ(f g) = ∑ a_α b_β H_ψ(z^(α + β))`. In the multiplicative
notation of the paper the multi-indices are the integers `∏ p_i ^ (α i)`. -/
theorem hankelForm_mul_eq_sum (ψ : Lp ℂ 2 (torusMeasure ι)) (f g : MvPolynomial ι ℂ) :
    hankelForm ψ (f * g) = ∑ α ∈ f.support, ∑ β ∈ g.support,
      f.coeff α * g.coeff β * hankelForm ψ (MvPolynomial.monomial (α + β) 1) := by
  conv_lhs => rw [f.as_sum, g.as_sum, Finset.sum_mul_sum]
  rw [hankelForm_eq_inner]
  simp only [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  rw [← hankelForm_eq_inner, ← hankelForm_smul, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

/-- A function `ψ` of `H²` with `|⟨p, ψ⟩| ≤ M ‖p‖₂` for all polynomials `p` has `‖ψ‖ ≤ M`. -/
private theorem norm_le_of_forall_hankelForm {ψ : Lp ℂ 2 (torusMeasure ι)}
    (hψ : ψ ∈ hardySpace ι 2) {M : ℝ} (h : ∀ p, ‖hankelForm ψ p‖ ≤ M * ‖polyLp 2 p‖) :
    ‖ψ‖ ≤ M := by
  have h2 := norm_inner_le_of_forall_polyLp (u := ψ) (M := M)
    (fun p ↦ by rw [← hankelForm_eq_inner]; exact h p) ψ hψ
  rw [inner_self_eq_norm_sq_to_K] at h2
  have h3 : ‖ψ‖ * ‖ψ‖ ≤ M * ‖ψ‖ := by simpa [pow_two] using h2
  rcases (norm_nonneg ψ).eq_or_lt with h0 | h0
  · have h4 : (0 : ℝ) ≤ M * ‖polyLp 2 (1 : MvPolynomial ι ℂ)‖ := (norm_nonneg _).trans (h 1)
    rw [← h0]; simpa [norm_polyLp_one] using h4
  · exact le_of_mul_le_mul_right h3 h0

/-- The norm of `ψ ∈ H²` is at most the norm of its Hankel form. -/
theorem eNorm_le_hankelNorm {ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2) :
    ‖ψ‖ₑ ≤ hankelNorm ψ := by
  by_cases ht : hankelNorm ψ = ∞
  · simp [ht]
  rw [← ofReal_norm, ← ENNReal.ofReal_toReal ht]
  refine ENNReal.ofReal_le_ofReal (norm_le_of_forall_hankelForm hψ fun p ↦ ?_)
  simpa [norm_polyLp_one] using norm_hankelForm_mul_le ht p 1

/-- A Hankel form with symbol in `H²` vanishes only for the symbol `0`. -/
theorem hankelNorm_eq_zero {ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2) :
    hankelNorm ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h
    have := eNorm_le_hankelNorm hψ
    rw [h] at this
    simpa using this
  · rintro rfl
    refine le_antisymm (hankelNorm_le_iff.mpr fun f g ↦ ?_) zero_le
    simp [hankelForm_eq_inner]

/-- Hölder's inequality for the functional of `φ`. -/
theorem eNorm_hankelForm_le_eLpNorm_top (φ : Lp ℂ 2 (torusMeasure ι)) (p : MvPolynomial ι ℂ) :
    ‖hankelForm φ p‖ₑ ≤ eLpNorm φ ∞ (torusMeasure ι) * eLpNorm (polyFun p) 1 (torusMeasure ι) := by
  unfold hankelForm
  rw [eLpNorm_one_eq_lintegral_eNorm (measurable_polyFun p).aestronglyMeasurable,
    ← lintegral_const_mul'' _ (measurable_polyFun p).aemeasurable.eNorm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_le_eLpNormEssSup (f := φ) (μ := torusMeasure ι)] with θ h
  rw [eNorm_mul, mul_comm, RCLike.eNorm_conj,
    eLpNorm_exponent_top (Lp.aestronglyMeasurable φ)]
  gcongr

/-- The Cauchy–Schwarz inequality `‖f g‖₁ ≤ ‖f‖₂ ‖g‖₂` for polynomials. -/
theorem eLpNorm_polyFun_mul_le (f g : MvPolynomial ι ℂ) :
    eLpNorm (polyFun (f * g)) 1 (torusMeasure ι) ≤
      eLpNorm (polyFun f) 2 (torusMeasure ι) * eLpNorm (polyFun g) 2 (torusMeasure ι) := by
  have : polyFun (f * g) = polyFun f • polyFun g := funext (polyFun_mul f g)
  rw [this]
  exact eLpNorm_smul_le_mul_eLpNorm (measurable_polyFun f).aestronglyMeasurable
    (measurable_polyFun g).aestronglyMeasurable

/-- The trivial half of Nehari's theorem: `‖H_ψ‖ ≤ ‖φ‖_∞` if `P₊ φ = ψ`. -/
theorem hankelNorm_le_symbolNorm (ψ : Lp ℂ 2 (torusMeasure ι)) :
    hankelNorm ψ ≤ symbolNorm ψ := by
  refine le_iInf₂ fun φ hφ ↦ hankelNorm_le_iff.mpr fun f g ↦ ?_
  rw [← hφ, hankelForm_rieszProjection]
  exact (eNorm_hankelForm_le_eLpNorm_top φ _).trans (by gcongr; exact eLpNorm_polyFun_mul_le f g)

/-- Every function `φ` with `P₊ φ = ψ` gives an upper bound for the minimal norm. -/
theorem symbolNorm_le_of_eq {φ ψ : Lp ℂ 2 (torusMeasure ι)} (h : rieszProjection ι φ = ψ) :
    symbolNorm ψ ≤ eLpNorm φ ∞ (torusMeasure ι) := iInf₂_le φ h

/-- The projection of a polynomial has a symbol of norm at most its supremum: the polynomial
itself. -/
theorem symbolNorm_polyLp_le (r : MvPolynomial ι ℂ) :
    symbolNorm (polyLp 2 r) ≤ eLpNorm (polyFun r) ∞ (torusMeasure ι) := by
  rw [← eLpNorm_congr_ae (coeFn_polyLp (q := 2) r)]
  exact symbolNorm_le_of_eq ((rieszProjection_eq_iff (polyLp_mem_hardySpace r)).mpr fun _ ↦ rfl)

/-- The Hankel form of a polynomial is bounded. -/
theorem hankelNorm_polyLp_ne_top (r : MvPolynomial ι ℂ) : hankelNorm (polyLp 2 r) ≠ ∞ := by
  refine ne_top_of_le_ne_top (memLp_polyFun r ∞).eLpNorm_ne_top
    ((hankelNorm_le_symbolNorm _).trans (symbolNorm_polyLp_le r))

/-! ### Extension to `H² × H²` -/

/-- A bilinear form on a space with dense image in `E`, bounded for the norm of `E`, extends to
`E × E` with the same bound. -/
private theorem exists_extend_bilin {V E : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup E] [NormedSpace ℂ E] (e : V →ₗ[ℂ] E)
    (he : DenseRange e) (b : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ x y, ‖b x y‖ ≤ M * (‖e x‖ * ‖e y‖)) :
    ∃ B : E →ₗ[ℂ] E →ₗ[ℂ] ℂ, (∀ x y, B (e x) (e y) = b x y) ∧
      ∀ x y, ‖B x y‖ ≤ M * (‖x‖ * ‖y‖) := by
  have h' : ∀ x y, ‖b x y‖ ≤ M * ‖e x‖ * ‖e y‖ := fun x y ↦ by rw [mul_assoc]; exact h x y
  let Φ : V →ₗ[ℂ] (E →L[ℂ] ℂ) :=
    { toFun := fun x ↦ (b x).extendOfNorm e
      map_add' := fun x y ↦ by
        refine LinearMap.extendOfNorm_unique he (M * ‖e x‖ + M * ‖e y‖) (fun z ↦ ?_) _ ?_
        · rw [map_add, add_mul]
          exact (norm_add_le _ _).trans (add_le_add (h' x z) (h' y z))
        · ext z
          simp [LinearMap.extendOfNorm_eq he ⟨_, h' x⟩, LinearMap.extendOfNorm_eq he ⟨_, h' y⟩]
      map_smul' := fun c x ↦ by
        refine LinearMap.extendOfNorm_unique he (M * ‖e (c • x)‖) (h' _) _ ?_
        ext z
        simp [LinearMap.extendOfNorm_eq he ⟨_, h' x⟩] }
  have hΦ : ∀ x y, Φ x (e y) = b x y := fun x y ↦ LinearMap.extendOfNorm_eq he ⟨_, h' x⟩ y
  have hΦn : ∀ x, ‖Φ x‖ ≤ M * ‖e x‖ := fun x ↦
    LinearMap.opNorm_extendOfNorm_le he (by positivity) (h' x)
  let B := Φ.extendOfNorm e
  have hB : ∀ x, B (e x) = Φ x := fun x ↦ LinearMap.extendOfNorm_eq he ⟨_, hΦn⟩ x
  refine ⟨(ContinuousLinearMap.coeLM ℂ).comp B.toLinearMap, fun x y ↦ ?_, fun x y ↦ ?_⟩
  · exact (congrArg (fun F : E →L[ℂ] ℂ ↦ F (e y)) (hB x)).trans (hΦ x y)
  · rw [← mul_assoc]
    exact (B x).le_of_opNorm_le (LinearMap.norm_extendOfNorm_apply_le he M hΦn x) y

/-- `H_ψ` extends to a bilinear form on `H² × H²` with bound `M` if and only if `‖H_ψ‖ ≤ M`. In
particular, `‖H_ψ‖` is finite if and only if `H_ψ` extends to a bounded form. -/
theorem hankelNorm_le_ofReal_iff {ψ : Lp ℂ 2 (torusMeasure ι)} {M : ℝ} (hM : 0 ≤ M) :
    hankelNorm ψ ≤ ENNReal.ofReal M ↔
      ∃ B : hardySpace ι 2 →ₗ[ℂ] hardySpace ι 2 →ₗ[ℂ] ℂ,
        (∀ f g : MvPolynomial ι ℂ, B ⟨polyLp 2 f, polyLp_mem_hardySpace f⟩
          ⟨polyLp 2 g, polyLp_mem_hardySpace g⟩ = hankelForm ψ (f * g)) ∧
        ∀ x y, ‖B x y‖ ≤ M * (‖x‖ * ‖y‖) := by
  have hiff : hankelNorm ψ ≤ ENNReal.ofReal M ↔
      ∀ f g, ‖hankelForm ψ (f * g)‖ ≤ M * (‖polyLp 2 f‖ * ‖polyLp 2 g‖) := by
    rw [hankelNorm_le_iff]
    refine forall₂_congr fun f g ↦ ?_
    rw [← eNorm_polyLp, ← eNorm_polyLp, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul hM,
      ENNReal.ofReal_le_ofReal_iff (by positivity)]
  rw [hiff]
  constructor
  · intro h
    let e : MvPolynomial ι ℂ →ₗ[ℂ] hardySpace ι 2 :=
      (polyLp 2).codRestrict _ polyLp_mem_hardySpace
    have he : DenseRange e := by
      rw [Metric.denseRange_iff]
      intro x ε hε
      obtain ⟨p, hp⟩ := exists_norm_sub_polyLp_lt x.property hε
      exact ⟨p, by rw [dist_eq_norm]; exact hp⟩
    obtain ⟨B, hB, hB'⟩ := exists_extend_bilin e he
      ((LinearMap.mul ℂ (MvPolynomial ι ℂ)).compr₂ ((innerSL ℂ ψ).toLinearMap ∘ₗ polyLp 2)) hM
      (fun f g ↦ by
        have := h f g
        rw [hankelForm_eq_inner] at this
        exact this)
    exact ⟨B, fun f g ↦ (hB f g).trans (hankelForm_eq_inner ψ (f * g)).symm, hB'⟩
  · rintro ⟨B, hB, hB'⟩ f g
    rw [← hB]
    exact hB' _ _

/-! ### Products of functions of `H²` and the weak norm -/

/-- For `g` in `L²` and a polynomial `r`, the functional `h ↦ ∫ g h conj r` on `L²` is an inner
product. -/
private theorem exists_inner_eq_integral (r : MvPolynomial ι ℂ) (g : Lp ℂ 2 (torusMeasure ι)) :
    ∃ u : Lp ℂ 2 (torusMeasure ι), ∀ h : Lp ℂ 2 (torusMeasure ι),
      ∫ θ, g θ * h θ * conj (polyFun r θ) ∂torusMeasure ι = inner ℂ u h := by
  obtain ⟨C, hC⟩ := exists_norm_polyFun_le r
  have hu : MemLp (fun θ ↦ conj (g θ) * polyFun r θ) 2 (torusMeasure ι) := by
    refine MemLp.of_le_mul (c := C) (Lp.memLp g)
      ((RCLike.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable g)).mul
        (measurable_polyFun r).aestronglyMeasurable) (.of_forall fun θ ↦ ?_)
    rw [norm_mul, RCLike.norm_conj, mul_comm]
    gcongr; exact hC θ
  refine ⟨hu.toLp, fun h ↦ ?_⟩
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with θ hθ
  rw [hθ, RCLike.inner_apply]
  simp only [map_mul, RCLike.conj_conj]
  ring

/-- The bound `‖H_r‖ ‖p‖₂ ‖q‖₂` for the form of `r` on polynomials, as an integral. -/
private theorem norm_integral_polyLp_mul_le (r p q : MvPolynomial ι ℂ) :
    ‖∫ θ, polyLp 2 p θ * polyLp 2 q θ * conj (polyFun r θ) ∂torusMeasure ι‖ ≤
      (hankelNorm (polyLp 2 r)).toReal * ‖polyLp 2 p‖ * ‖polyLp 2 q‖ := by
  have h1 : ∫ θ, polyLp 2 p θ * polyLp 2 q θ * conj (polyFun r θ) ∂torusMeasure ι =
      hankelForm (polyLp 2 r) (p * q) := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_polyLp (q := 2) p, coeFn_polyLp (q := 2) q, coeFn_polyLp (q := 2) r]
      with θ h1 h2 h3
    rw [h1, h2, h3, polyFun_mul]
  rw [h1, mul_assoc]
  exact norm_hankelForm_mul_le (hankelNorm_polyLp_ne_top r) p q

/-- The form of a polynomial symbol on products of functions of `H²`. -/
theorem eNorm_integral_mul_mul_conj_polyFun_le (r : MvPolynomial ι ℂ)
    {g h : Lp ℂ 2 (torusMeasure ι)} (hg : g ∈ hardySpace ι 2) (hh : h ∈ hardySpace ι 2) :
    ‖∫ θ, g θ * h θ * conj (polyFun r θ) ∂torusMeasure ι‖ₑ ≤
      hankelNorm (polyLp 2 r) * (‖g‖ₑ * ‖h‖ₑ) := by
  set N := (hankelNorm (polyLp 2 r)).toReal
  have hN' : hankelNorm (polyLp 2 r) = ENNReal.ofReal N :=
    (ENNReal.ofReal_toReal (hankelNorm_polyLp_ne_top r)).symm
  have h1 : ∀ (p : MvPolynomial ι ℂ), ∀ h ∈ hardySpace ι 2,
      ‖∫ θ, polyLp 2 p θ * h θ * conj (polyFun r θ) ∂torusMeasure ι‖ ≤
        N * ‖polyLp 2 p‖ * ‖h‖ := by
    intro p h hh
    obtain ⟨u, hu⟩ := exists_inner_eq_integral r (polyLp 2 p)
    rw [hu]
    exact norm_inner_le_of_forall_polyLp
      (fun q ↦ by rw [← hu]; exact norm_integral_polyLp_mul_le r p q) h hh
  have h2 : ‖∫ θ, g θ * h θ * conj (polyFun r θ) ∂torusMeasure ι‖ ≤ N * ‖h‖ * ‖g‖ := by
    obtain ⟨u, hu⟩ := exists_inner_eq_integral r h
    have hc : ∀ g : Lp ℂ 2 (torusMeasure ι),
        ∫ θ, g θ * h θ * conj (polyFun r θ) ∂torusMeasure ι = inner ℂ u g := fun g ↦ by
      rw [← hu]; simp only [mul_comm (g _)]
    rw [hc]
    refine norm_inner_le_of_forall_polyLp (fun q ↦ ?_) g hg
    rw [← hc]
    exact (h1 q h hh).trans_eq (by ring)
  rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, hN', ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (h2.trans_eq (by ring))

/-- The functional of a polynomial symbol is bounded by the weak norm. -/
theorem eNorm_integral_mul_conj_polyFun_le_weakNorm (r : MvPolynomial ι ℂ) (f : Torus ι → ℂ) :
    ‖∫ θ, f θ * conj (polyFun r θ) ∂torusMeasure ι‖ₑ ≤
      hankelNorm (polyLp 2 r) * weakNorm f := by
  by_cases hr : r = 0
  · subst hr; simp [polyFun]
  have hN0 : hankelNorm (polyLp 2 r) ≠ 0 := by
    rw [ne_eq, hankelNorm_eq_zero (polyLp_mem_hardySpace r), ← eNorm_eq_zero, eNorm_polyLp,
      eLpNorm_polyFun_eq_zero two_ne_zero]
    exact hr
  have hNt := hankelNorm_polyLp_ne_top r
  obtain ⟨C, hC⟩ := exists_norm_polyFun_le r
  rw [mul_comm, ← ENNReal.div_le_iff hN0 hNt]
  refine le_iInf₂ fun g h ↦ le_iInf₂ fun hg hh ↦ le_iInf fun hs ↦ ?_
  rw [ENNReal.div_le_iff hN0 hNt, mul_comm]
  by_cases hS : ∑' j, ‖g j‖ₑ * ‖h j‖ₑ = ∞
  · rw [hS, ENNReal.mul_top hN0]; exact le_top
  have h1 : ∫ θ, f θ * conj (polyFun r θ) ∂torusMeasure ι =
      ∑' j, ∫ θ, g j θ * h j θ * conj (polyFun r θ) ∂torusMeasure ι := by
    rw [← integral_tsum]
    · refine integral_congr_ae ?_
      filter_upwards [hs] with θ hθ
      exact (hθ.mul_right _).tsum_eq.symm
    · exact fun j ↦ ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)).mul
        (RCLike.continuous_conj.comp_aestronglyMeasurable
          (measurable_polyFun r).aestronglyMeasurable)
    · refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := C)) hS) ?_
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun j ↦ ?_
      calc _ ≤ ∫⁻ θ, ENNReal.ofReal C * ‖g j θ * h j θ‖ₑ ∂torusMeasure ι := by
            refine lintegral_mono fun θ ↦ ?_
            rw [eNorm_mul, RCLike.eNorm_conj, mul_comm, ← ofReal_norm (polyFun r θ)]
            gcongr; exact hC θ
        _ = ENNReal.ofReal C * ∫⁻ θ, ‖g j θ * h j θ‖ₑ ∂torusMeasure ι :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ _ := by gcongr; exact lintegral_eNorm_mul_le _ _
  rw [h1, ← ENNReal.tsum_mul_left]
  exact eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun j ↦
    eNorm_integral_mul_mul_conj_polyFun_le r (hg j) (hh j))

/-- The weak norm depends only on the class of the function for a.e. equality. -/
theorem weakNorm_congr {f g : Torus ι → ℂ} (h : f =ᵐ[torusMeasure ι] g) :
    weakNorm f = weakNorm g := by
  unfold weakNorm
  have : ∀ G H : ℕ → Lp ℂ 2 (torusMeasure ι),
      (∀ᵐ θ ∂torusMeasure ι, HasSum (fun j ↦ G j θ * H j θ) (f θ)) ↔
        ∀ᵐ θ ∂torusMeasure ι, HasSum (fun j ↦ G j θ * H j θ) (g θ) := fun G H ↦
    Filter.eventually_congr (by filter_upwards [h] with θ hθ; rw [hθ])
  simp only [this]

/-- The factorization `f · g` bounds the weak norm of a product of polynomials. -/
theorem weakNorm_polyFun_mul_le (f g : MvPolynomial ι ℂ) :
    weakNorm (polyFun (f * g)) ≤
      eLpNorm (polyFun f) 2 (torusMeasure ι) * eLpNorm (polyFun g) 2 (torusMeasure ι) := by
  refine (iInf₂_le (fun j ↦ if j = 0 then polyLp 2 f else 0) fun _ ↦ polyLp 2 g).trans ?_
  refine (iInf₂_le (fun j ↦ ?_) fun _ ↦ polyLp_mem_hardySpace g).trans ((iInf_le _ ?_).trans ?_)
  · dsimp only
    split_ifs
    exacts [polyLp_mem_hardySpace f, zero_mem _]
  · filter_upwards [coeFn_polyLp (q := 2) f, coeFn_polyLp (q := 2) g] with θ h1 h2
    rw [polyFun_mul]
    convert hasSum_single (f := fun j : ℕ ↦ (if j = 0 then polyLp 2 f else 0 :
      Lp ℂ 2 (torusMeasure ι)) θ * polyLp 2 g θ) 0 ?_ using 1
    · simp [h1, h2]
    · intro j hj
      simp [hj]
  · rw [tsum_eq_single 0 fun j hj ↦ by simp [hj]]
    simp [eNorm_polyLp]

/-- The factorization `p · 1` shows that `‖p‖_{1,w} ≤ ‖p‖₂`. -/
theorem weakNorm_polyFun_le (p : MvPolynomial ι ℂ) :
    weakNorm (polyFun p) ≤ eLpNorm (polyFun p) 2 (torusMeasure ι) := by
  simpa [eLpNorm_polyFun_one _ two_ne_zero] using weakNorm_polyFun_mul_le p 1

end Nehari
