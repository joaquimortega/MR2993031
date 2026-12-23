/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import NehariPolydisc.HankelForm
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Exponent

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
restriction of a continuous linear functional on `L¹(𝕋^ι)` with the same bound. -/
private theorem exists_extension_lp_one (Λ : MvPolynomial ι ℂ →ₗ[ℂ] ℂ) (M : NNReal)
    (h : ∀ p, ‖Λ p‖ₑ ≤ M * eLpNorm (polyFun p) 1 (torusMeasure ι)) :
    ∃ L : Lp ℂ 1 (torusMeasure ι) →L[ℂ] ℂ, (∀ p, L (polyLp 1 p) = Λ p) ∧ ‖L‖ ≤ M := by
  let e := LinearEquiv.ofInjective (polyLp (ι := ι) 1) polyLp_injective
  have hb : ∀ x, ‖(Λ ∘ₗ e.symm.toLinearMap) x‖ ≤ M * ‖x‖ := by
    intro x
    obtain ⟨p, rfl⟩ := e.surjective x
    have h1 : ‖Λ p‖ₑ ≤ M * ‖polyLp 1 p‖ₑ := by rw [eNorm_polyLp]; exact h p
    have h2 := ENNReal.toReal_mono (by finiteness) h1
    simpa [e] using h2
  obtain ⟨L, hL, hL'⟩ := exists_extension_norm_eq _ ((Λ ∘ₗ e.symm.toLinearMap).mkContinuous M hb)
  refine ⟨L, fun p ↦ ?_, hL'.trans_le (LinearMap.mkContinuous_norm_le _ M.coe_nonneg _)⟩
  simpa [e] using hL (e p)

/-- If `|⟨φ, f⟩| ≤ M ‖f‖₁` for all `f` in `L²`, then `‖φ‖_∞ ≤ M`. -/
private theorem eLpNorm_top_le_of_forall_inner {φ : Lp ℂ 2 (torusMeasure ι)} {M : NNReal}
    (h : ∀ f : Lp ℂ 2 (torusMeasure ι),
      ‖(inner ℂ φ f : ℂ)‖ₑ ≤ M * eLpNorm f 1 (torusMeasure ι)) :
    eLpNorm φ ∞ (torusMeasure ι) ≤ M := by
  have hm : AEStronglyMeasurable (fun θ ↦ conj (φ θ)) (torusMeasure ι) :=
    RCLike.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable φ)
  rw [← eLpNorm_congr_norm_ae hm (Lp.aestronglyMeasurable φ)
    (.of_forall fun θ ↦ RCLike.norm_conj (φ θ))]
  refine hm.eLpNorm_top_le_of_forall_enorm_integral_mul_le fun g _ ↦ ?_
  have hg2 : MemLp g 2 (torusMeasure ι) :=
    (SimpleFunc.memLp_top g _).mono_exponent le_top
  have h1 : ∫ θ, conj (φ θ) * g θ ∂torusMeasure ι = inner ℂ φ hg2.toLp := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg2.coeFn_toLp] with θ hθ
    rw [hθ, RCLike.inner_apply, mul_comm]
  rw [h1, ← eLpNorm_congr_ae hg2.coeFn_toLp]
  exact h _

/-- **Duality.** A functional on the polynomials, bounded by `M` for the norm of `L¹(𝕋^ι)`, is
`p ↦ ⟨p, φ⟩` for a function `φ` with `‖φ‖_∞ ≤ M`. -/
theorem exists_symbol_of_forall_le (Λ : MvPolynomial ι ℂ →ₗ[ℂ] ℂ) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (h : ∀ p, ‖Λ p‖ₑ ≤ M * eLpNorm (polyFun p) 1 (torusMeasure ι)) :
    ∃ φ : Lp ℂ 2 (torusMeasure ι), eLpNorm φ ∞ (torusMeasure ι) ≤ M ∧
      ∀ p, hankelForm φ p = Λ p := by
  lift M to NNReal using hM
  obtain ⟨L, hLp, hL'⟩ := exists_extension_lp_one Λ M h
  -- On `L² ⊆ L¹` the functional is the inner product with a function `φ` of `L²`.
  let j : Lp ℂ 2 (torusMeasure ι) →L[ℂ] Lp ℂ 1 (torusMeasure ι) :=
    Lp.ofExponentLEL ℂ ℂ one_le_two
  let φ := (InnerProductSpace.toDual ℂ (Lp ℂ 2 (torusMeasure ι))).symm (L.comp j)
  have hin : ∀ f, inner ℂ φ f = L (j f) := fun f ↦ InnerProductSpace.toDual_symm_apply
  refine ⟨φ, eLpNorm_top_le_of_forall_inner fun f ↦ ?_, fun p ↦ ?_⟩
  · have h1 : eLpNorm (j f) 1 (torusMeasure ι) = eLpNorm f 1 (torusMeasure ι) := by
      rw [Lp.coeFn_ofExponentLEL]
    rw [hin, ← h1, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm (j f),
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (L.le_of_opNorm_le hL' _)
  · have h1 : j (polyLp 2 p) = polyLp 1 p := polyLp_eq_of_ae_eq (by
      rw [Lp.coeFn_ofExponentLEL]; exact coeFn_polyLp p)
    rw [hankelForm_eq_inner, hin, h1, hLp]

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
    simp [MvPolynomial.support_one]
  calc 1 ≤ _ := h5
    _ ≤ _ := symbolNorm_le_nehariConst_mul hψ (h3.trans_lt ENNReal.one_lt_top).ne
    _ ≤ nehariConst ι * 1 := by gcongr
    _ = _ := mul_one _

end Nehari
