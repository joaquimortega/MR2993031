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

/-- **Duality.** A functional on the polynomials, bounded by `M` for the norm of `L¹(𝕋^ι)`, is
`p ↦ ⟨p, φ⟩` for a function `φ` with `‖φ‖_∞ ≤ M`. -/
theorem exists_symbol_of_forall_le (Λ : MvPolynomial ι ℂ →ₗ[ℂ] ℂ) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (h : ∀ p, ‖Λ p‖ₑ ≤ M * eLpNorm (polyFun p) 1 (torusMeasure ι)) :
    ∃ φ : Lp ℂ 2 (torusMeasure ι), eLpNorm φ ∞ (torusMeasure ι) ≤ M ∧
      ∀ p, hankelForm φ p = Λ p := by
  sorry

/-- The minimal norm of a symbol is the norm of `H_ψ` as a functional on `H¹`. -/
theorem symbolNorm_le_iff {ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2) {M : ℝ≥0∞} :
    symbolNorm ψ ≤ M ↔
      ∀ p, ‖hankelForm ψ p‖ₑ ≤ M * eLpNorm (polyFun p) 1 (torusMeasure ι) := by
  sorry

theorem enorm_hankelForm_le_symbolNorm (ψ : Lp ℂ 2 (torusMeasure ι)) (p : MvPolynomial ι ℂ) :
    ‖hankelForm ψ p‖ₑ ≤ symbolNorm ψ * eLpNorm (polyFun p) 1 (torusMeasure ι) := by
  sorry

/-- If `ψ` is the projection of a bounded function, there is one of minimal norm. -/
theorem exists_rieszProjection_eq_and_eLpNorm_eq {ψ : Lp ℂ 2 (torusMeasure ι)}
    (h : symbolNorm ψ ≠ ∞) :
    ∃ φ, rieszProjection ι φ = ψ ∧ eLpNorm φ ∞ (torusMeasure ι) = symbolNorm ψ := by
  sorry

theorem symbolNorm_ne_top_iff {ψ : Lp ℂ 2 (torusMeasure ι)} :
    symbolNorm ψ ≠ ∞ ↔ ∃ φ, rieszProjection ι φ = ψ ∧ eLpNorm φ ∞ (torusMeasure ι) ≠ ∞ := by
  sorry

/-- The infimum in the definition of `C_d` is attained: the inequality holds with the constant
`C_d` itself. -/
theorem symbolNorm_le_nehariConst_mul {ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2)
    (h : hankelNorm ψ ≠ ∞) : symbolNorm ψ ≤ nehariConst ι * hankelNorm ψ := by
  sorry

theorem nehariConst_le_iff {C : ℝ≥0∞} :
    nehariConst ι ≤ C ↔
      ∀ ψ ∈ hardySpace ι 2, hankelNorm ψ ≠ ∞ → symbolNorm ψ ≤ C * hankelNorm ψ := by
  sorry

theorem one_le_nehariConst : 1 ≤ nehariConst ι := by
  sorry

end Nehari
