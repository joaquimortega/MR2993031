/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import NehariPolydisc.HankelForm

/-!
# Symbols of minimal norm

By the Hahn–Banach theorem and the duality of `L¹` and `L^∞`, the minimal norm of a symbol of
`H_ψ` is the norm of `H_ψ` as a functional on the polynomials with the norm of `L¹`, and it is
attained.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Nehari

variable {ι : Type*}

/-- **Hahn–Banach.** A functional on the polynomials, bounded by `M` for the norm of `L¹`, is the
restriction of a linear functional on `L¹(𝕋^ι)` with the same bound. -/
private theorem exists_extension_lp_one (Λ : MvPolynomial ι ℂ →ₗ[ℂ] ℂ) (M : NNReal)
    (h : ∀ p, ‖Λ p‖ₑ ≤ M * eLpNorm (polyFun p) 1 (torusMeasure ι)) :
    ∃ L : Lp ℂ 1 (torusMeasure ι) →ₗ[ℂ] ℂ,
      (∀ p, L (polyLp 1 p) = Λ p) ∧ ∀ x, ‖L x‖ ≤ M * ‖x‖ := by
  let e := LinearEquiv.ofInjective (polyLp (ι := ι) 1) polyLp_injective
  obtain ⟨L, hL, hL'⟩ := Module.Dual.exists_extension_of_le_seminorm
    (LinearMap.range (polyLp (ι := ι) 1)) (Λ ∘ₗ e.symm.toLinearMap)
    (p := M • normSeminorm ℂ (Lp ℂ 1 (torusMeasure ι))) (by
      intro x
      obtain ⟨p, rfl⟩ := e.surjective x
      have h1 : ‖Λ p‖ₑ ≤ M * ‖polyLp 1 p‖ₑ := by rw [eNorm_polyLp]; exact h p
      have h2 : ‖Λ p‖₊ ≤ M * ‖polyLp 1 p‖₊ := by
        rw [← ENNReal.coe_le_coe, ENNReal.coe_mul]; exact h1
      simpa [e, NNReal.smul_def] using (show ‖Λ p‖ ≤ M * ‖polyLp 1 p‖ from h2))
  replace hL' : ∀ x, ‖L x‖ ≤ M * ‖x‖ := hL'
  have hLp : ∀ p, L (polyLp 1 p) = Λ p := by
    intro p
    have := hL (e p)
    simpa [e] using this
  exact ⟨L, hLp, hL'⟩

/-- A functional on `L¹(𝕋^ι)` is represented on `L²` by the inner product with a function of
`L²`. -/
private theorem exists_inner_eq_apply_inclLp (L : Lp ℂ 1 (torusMeasure ι) →ₗ[ℂ] ℂ) (M : NNReal)
    (hL' : ∀ x, ‖L x‖ ≤ M * ‖x‖) :
    ∃ φ : Lp ℂ 2 (torusMeasure ι), ∀ f, inner ℂ φ f = L (inclLp f) := by
  let ℓ : Lp ℂ 2 (torusMeasure ι) →L[ℂ] ℂ := LinearMap.mkContinuous
    { toFun := fun f ↦ L (inclLp f)
      map_add' := fun f g ↦ by
        rw [← map_add]
        congr 1
        refine Lp.ext ?_
        filter_upwards [coeFn_inclLp (f + g), coeFn_inclLp f, coeFn_inclLp g, Lp.coeFn_add f g,
          Lp.coeFn_add (inclLp f) (inclLp g)] with θ h1 h2 h3 h4 h5
        rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3]
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← map_smul]
        congr 1
        refine Lp.ext ?_
        filter_upwards [coeFn_inclLp (c • f), coeFn_inclLp f, Lp.coeFn_smul c f,
          Lp.coeFn_smul c (inclLp f)] with θ h1 h2 h3 h4
        rw [h1, h3, h4, Pi.smul_apply, Pi.smul_apply, h2] } (M : ℝ) (fun f ↦
          (hL' _).trans (by gcongr; exact norm_inclLp_le f))
  have hℓ : ∀ f, ℓ f = L (inclLp f) := fun f ↦ rfl
  refine ⟨(InnerProductSpace.toDual ℂ (Lp ℂ 2 (torusMeasure ι))).symm ℓ, fun f ↦ ?_⟩
  rw [InnerProductSpace.toDual_symm_apply, hℓ]

/-- If `|⟨φ, f⟩| ≤ M ‖f‖₁` for all `f` in `L²`, then `|φ| ≤ M` almost everywhere. -/
private theorem ae_norm_le_of_forall_inner {φ : Lp ℂ 2 (torusMeasure ι)} {M : NNReal}
    (h : ∀ f : Lp ℂ 2 (torusMeasure ι), ‖(inner ℂ φ f : ℂ)‖ ≤ M * ‖inclLp f‖) :
    ∀ᵐ θ ∂torusMeasure ι, ‖φ θ‖ ≤ (M : ℝ) := by
  have hφm : Measurable φ := (Lp.stronglyMeasurable φ).measurable
  have hφi : Integrable φ (torusMeasure ι) :=
    memLp_one_iff_integrable.mp ((Lp.memLp φ).mono_exponent one_le_two)
  refine ae_le_of_forall_setIntegral_le hφi.norm (integrable_const _) fun s hs _ ↦ ?_
  set g : Torus ι → ℂ := s.indicator fun θ ↦ φ θ / ‖φ θ‖ with hg
  have hgm : Measurable g :=
    (hφm.div (Complex.measurable_ofReal.comp hφm.norm)).indicator hs
  have hgb : ∀ θ, ‖g θ‖ ≤ s.indicator 1 θ := by
    intro θ
    by_cases hθ : θ ∈ s
    · simp only [hg, Set.indicator_of_mem hθ, norm_div, Complex.norm_real, norm_norm,
        Pi.one_apply]
      exact div_self_le_one _
    · simp [hg, hθ]
  have hgL : MemLp g 2 (torusMeasure ι) :=
    MemLp.of_bound hgm.aestronglyMeasurable 1 (.of_forall fun θ ↦
      (hgb θ).trans (Set.indicator_le_self' (by simp) θ))
  have h1 : (inner ℂ φ hgL.toLp : ℂ) = ((∫ θ in s, ‖φ θ‖ ∂torusMeasure ι : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal, ← integral_indicator hs]
    refine integral_congr_ae ?_
    filter_upwards [hgL.coeFn_toLp] with θ hθ
    rw [hθ, RCLike.inner_apply]
    by_cases hs' : θ ∈ s
    · simp only [hg, Set.indicator_of_mem hs']
      by_cases h0 : φ θ = 0
      · simp [h0]
      · have : (‖φ θ‖ : ℂ) ≠ 0 := by simpa using h0
        rw [div_mul_eq_mul_div, RCLike.mul_conj, div_eq_iff this, pow_two]
        rfl
    · simp [hg, hs']
  have h2 : ‖inclLp hgL.toLp‖ ≤ (torusMeasure ι).real s := by
    rw [Lp.norm_def, measureReal_def]
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    rw [eLpNorm_congr_ae ((coeFn_inclLp _).trans hgL.coeFn_toLp),
      eLpNorm_one_eq_lintegral_eNorm hgm.aestronglyMeasurable, ← lintegral_indicator_one hs]
    refine lintegral_mono fun θ ↦ ?_
    have := hgb θ
    by_cases hs' : θ ∈ s
    · rw [Set.indicator_of_mem hs'] at this ⊢
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.mpr this
    · simp [hg, hs']
  have h3 := h hgL.toLp
  rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h3
  rw [setIntegral_const, smul_eq_mul, mul_comm]
  exact h3.trans (by gcongr)

/-- **Duality.** A functional on the polynomials, bounded by `M` for the norm of `L¹(𝕋^ι)`, is
`p ↦ ⟨p, φ⟩` for a function `φ` with `‖φ‖_∞ ≤ M`. -/
theorem exists_symbol_of_forall_le (Λ : MvPolynomial ι ℂ →ₗ[ℂ] ℂ) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (h : ∀ p, ‖Λ p‖ₑ ≤ M * eLpNorm (polyFun p) 1 (torusMeasure ι)) :
    ∃ φ : Lp ℂ 2 (torusMeasure ι), eLpNorm φ ∞ (torusMeasure ι) ≤ M ∧
      ∀ p, hankelForm φ p = Λ p := by
  lift M to NNReal using hM
  obtain ⟨L, hLp, hL'⟩ := exists_extension_lp_one Λ M h
  obtain ⟨φ, hin⟩ := exists_inner_eq_apply_inclLp L M hL'
  refine ⟨φ, ?_, fun p ↦ ?_⟩
  swap
  · rw [hankelForm_eq_inner, hin, ← hLp]
    congr 1
    refine Lp.ext ?_
    exact (coeFn_inclLp _).trans ((coeFn_polyLp p).trans (coeFn_polyLp p).symm)
  have key := ae_norm_le_of_forall_inner (φ := φ) (M := M) fun f ↦ by
    rw [hin]; exact hL' _
  have := eLpNorm_le_of_ae_bound (p := ∞) (Lp.aestronglyMeasurable φ) key
  simpa using this

/-- `|H_ψ(p)| ≤ ‖φ‖_∞ ‖p‖₁` for the minimal norm of the symbols `φ` of `ψ`. -/
theorem eNorm_hankelForm_le_symbolNorm (ψ : Lp ℂ 2 (torusMeasure ι)) (p : MvPolynomial ι ℂ) :
    ‖hankelForm ψ p‖ₑ ≤ symbolNorm ψ * eLpNorm (polyFun p) 1 (torusMeasure ι) := by
  by_cases hp : p = 0
  · subst hp; simp [hankelForm, polyFun]
  have h0 : eLpNorm (polyFun p) 1 (torusMeasure ι) ≠ 0 := fun h ↦
    hp ((eLpNorm_polyFun_eq_zero one_ne_zero).mp h)
  have ht : eLpNorm (polyFun p) 1 (torusMeasure ι) ≠ ∞ := (memLp_polyFun p 1).eLpNorm_ne_top
  rw [← ENNReal.div_le_iff h0 ht]
  refine le_iInf₂ fun φ hφ ↦ ?_
  rw [ENNReal.div_le_iff h0 ht, ← hφ, hankelForm_rieszProjection]
  exact eNorm_hankelForm_le_eLpNorm_top φ p

/-- If `H_ψ` is bounded by `M` for the norm of `L¹`, then `ψ` has a symbol of norm at most
`M`. -/
private theorem exists_of_forall_le {ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2)
    {M : ℝ≥0∞}
    (hM : M ≠ ∞) (h : ∀ p, ‖hankelForm ψ p‖ₑ ≤ M * eLpNorm (polyFun p) 1 (torusMeasure ι)) :
    ∃ φ, rieszProjection ι φ = ψ ∧ eLpNorm φ ∞ (torusMeasure ι) ≤ M := by
  obtain ⟨φ, h1, h2⟩ := exists_symbol_of_forall_le
    ((innerSL ℂ ψ).toLinearMap ∘ₗ polyLp 2) hM (fun p ↦ by
      simpa [hankelForm_eq_inner] using h p)
  refine ⟨φ, (rieszProjection_eq_iff hψ).mpr fun p ↦ ?_, h1⟩
  rw [h2, hankelForm_eq_inner]
  rfl

/-- The minimal norm of a symbol is the norm of `H_ψ` as a functional on `H¹`. -/
theorem symbolNorm_le_iff {ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2) {M : ℝ≥0∞} :
    symbolNorm ψ ≤ M ↔
      ∀ p, ‖hankelForm ψ p‖ₑ ≤ M * eLpNorm (polyFun p) 1 (torusMeasure ι) := by
  refine ⟨fun h p ↦ (eNorm_hankelForm_le_symbolNorm ψ p).trans (by gcongr), fun h ↦ ?_⟩
  by_cases hM : M = ∞
  · simp [hM]
  obtain ⟨φ, h1, h2⟩ := exists_of_forall_le hψ hM h
  exact (symbolNorm_le_of_eq h1).trans h2

/-- The minimal norm is finite if and only if `ψ` is the projection of a bounded function. -/
theorem symbolNorm_ne_top_iff {ψ : Lp ℂ 2 (torusMeasure ι)} :
    symbolNorm ψ ≠ ∞ ↔ ∃ φ, rieszProjection ι φ = ψ ∧ eLpNorm φ ∞ (torusMeasure ι) ≠ ∞ := by
  simp only [symbolNorm, ← lt_top_iff_ne_top, iInf_lt_top, exists_prop]

/-- If `ψ` is the projection of a bounded function, there is one of minimal norm. -/
theorem exists_rieszProjection_eq_and_eLpNorm_eq {ψ : Lp ℂ 2 (torusMeasure ι)}
    (h : symbolNorm ψ ≠ ∞) :
    ∃ φ, rieszProjection ι φ = ψ ∧ eLpNorm φ ∞ (torusMeasure ι) = symbolNorm ψ := by
  obtain ⟨φ₀, h₀, -⟩ := symbolNorm_ne_top_iff.mp h
  have hψ : ψ ∈ hardySpace ι 2 := h₀ ▸ rieszProjection_mem φ₀
  obtain ⟨φ, h1, h2⟩ := exists_of_forall_le hψ h (eNorm_hankelForm_le_symbolNorm ψ)
  exact ⟨φ, h1, h2.antisymm (symbolNorm_le_of_eq h1)⟩

/-- The zero function has a symbol of norm `0`. -/
theorem symbolNorm_zero : symbolNorm (0 : Lp ℂ 2 (torusMeasure ι)) = 0 := by
  refine le_antisymm ((symbolNorm_le_of_eq (φ := 0) (map_zero _)).trans ?_) zero_le
  rw [eLpNorm_congr_ae (Lp.coeFn_zero ℂ 2 _)]
  simp

/-- The infimum in the definition of `C_d` is attained: the inequality holds with the constant
`C_d` itself. -/
theorem symbolNorm_le_nehariConst_mul {ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2)
    (h : hankelNorm ψ ≠ ∞) : symbolNorm ψ ≤ nehariConst ι * hankelNorm ψ := by
  by_cases h0 : hankelNorm ψ = 0
  · rw [(hankelNorm_eq_zero hψ).mp h0, symbolNorm_zero]; exact zero_le
  rw [← ENNReal.div_le_iff h0 h]
  exact le_sInf fun C hC ↦ (ENNReal.div_le_iff h0 h).mpr (hC ψ hψ h)

/-- `C_d ≤ C` if and only if the inequality of Nehari's theorem holds with the constant `C`. -/
theorem nehariConst_le_iff {C : ℝ≥0∞} :
    nehariConst ι ≤ C ↔
      ∀ ψ ∈ hardySpace ι 2, hankelNorm ψ ≠ ∞ → symbolNorm ψ ≤ C * hankelNorm ψ :=
  ⟨fun h _ hψ hb ↦ (symbolNorm_le_nehariConst_mul hψ hb).trans (by gcongr), fun h ↦ sInf_le h⟩

/-- The constant in Nehari's theorem is at least `1`. -/
theorem one_le_nehariConst : 1 ≤ nehariConst ι := by
  set ψ : Lp ℂ 2 (torusMeasure ι) := polyLp 2 1
  have hψ : ψ ∈ hardySpace ι 2 := polyLp_mem_hardySpace 1
  have h3 : hankelNorm ψ ≤ 1 := by
    refine (hankelNorm_le_symbolNorm ψ).trans ((symbolNorm_le_of_eq
      ((rieszProjection_eq_iff hψ).mpr fun _ ↦ rfl)).trans ?_)
    rw [eLpNorm_congr_ae (coeFn_polyLp 1), eLpNorm_polyFun_one _ ENNReal.top_ne_zero]
  have h4 := eNorm_hankelForm_le_symbolNorm ψ 1
  rw [eLpNorm_polyFun_one 1 one_ne_zero, mul_one, hankelForm_polyLp] at h4
  have h5 : (1 : ℝ≥0∞) ≤ symbolNorm ψ := by
    refine le_trans (le_of_eq ?_) h4
    classical
    have : (1 : MvPolynomial ι ℂ).support = {0} := MvPolynomial.support_one
    simp [this]
  calc 1 ≤ _ := h5
    _ ≤ _ := symbolNorm_le_nehariConst_mul hψ (h3.trans_lt ENNReal.one_lt_top).ne
    _ ≤ nehariConst ι * 1 := by gcongr
    _ = _ := mul_one _

end Nehari
