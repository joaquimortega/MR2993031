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
Nehari's theorem: the form of a bounded function is bounded.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Nehari

variable {ι : Type*}

/-- The bound given by the norm of the form, for polynomials of any norm. -/
theorem enorm_hankelForm_mul_le (ψ : Lp ℂ 2 (torusMeasure ι)) (f g : MvPolynomial ι ℂ) :
    ‖hankelForm ψ (f * g)‖ₑ ≤ hankelNorm ψ * (eLpNorm (polyFun f) 2 (torusMeasure ι) *
      eLpNorm (polyFun g) 2 (torusMeasure ι)) := by
  sorry

theorem hankelNorm_le_iff {ψ : Lp ℂ 2 (torusMeasure ι)} {M : ℝ≥0∞} :
    hankelNorm ψ ≤ M ↔ ∀ f g : MvPolynomial ι ℂ, ‖hankelForm ψ (f * g)‖ₑ ≤
      M * (eLpNorm (polyFun f) 2 (torusMeasure ι) * eLpNorm (polyFun g) 2 (torusMeasure ι)) := by
  sorry

/-- The matrix of the Hankel form: `H_ψ(f g) = ∑ a_α b_β H_ψ(z^(α + β))`. In the multiplicative
notation of the paper the multi-indices are the integers `∏ p_i ^ (α i)`. -/
theorem hankelForm_mul_eq_sum (ψ : Lp ℂ 2 (torusMeasure ι)) (f g : MvPolynomial ι ℂ) :
    hankelForm ψ (f * g) = ∑ α ∈ f.support, ∑ β ∈ g.support,
      f.coeff α * g.coeff β * hankelForm ψ (MvPolynomial.monomial (α + β) 1) := by
  sorry

theorem enorm_le_hankelNorm {ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2) :
    ‖ψ‖ₑ ≤ hankelNorm ψ := by
  sorry

theorem hankelNorm_eq_zero {ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2) :
    hankelNorm ψ = 0 ↔ ψ = 0 := by
  sorry

/-- `H_ψ` extends to a bilinear form on `H² × H²` with bound `M` if and only if `‖H_ψ‖ ≤ M`. In
particular, `‖H_ψ‖` is finite if and only if `H_ψ` extends to a bounded form. -/
theorem hankelNorm_le_ofReal_iff {ψ : Lp ℂ 2 (torusMeasure ι)} {M : ℝ} (hM : 0 ≤ M) :
    hankelNorm ψ ≤ ENNReal.ofReal M ↔
      ∃ B : hardySpace ι 2 →ₗ[ℂ] hardySpace ι 2 →ₗ[ℂ] ℂ,
        (∀ f g : MvPolynomial ι ℂ, B ⟨polyLp 2 f, polyLp_mem_hardySpace f⟩
          ⟨polyLp 2 g, polyLp_mem_hardySpace g⟩ = hankelForm ψ (f * g)) ∧
        ∀ x y, ‖B x y‖ ≤ M * (‖x‖ * ‖y‖) := by
  sorry

/-- Hölder's inequality for the functional of `φ`. -/
theorem enorm_hankelForm_le_eLpNorm_top (φ : Lp ℂ 2 (torusMeasure ι)) (p : MvPolynomial ι ℂ) :
    ‖hankelForm φ p‖ₑ ≤ eLpNorm φ ∞ (torusMeasure ι) * eLpNorm (polyFun p) 1 (torusMeasure ι) := by
  sorry

theorem eLpNorm_polyFun_mul_le (f g : MvPolynomial ι ℂ) :
    eLpNorm (polyFun (f * g)) 1 (torusMeasure ι) ≤
      eLpNorm (polyFun f) 2 (torusMeasure ι) * eLpNorm (polyFun g) 2 (torusMeasure ι) := by
  sorry

/-- The trivial half of Nehari's theorem: `‖H_ψ‖ ≤ ‖φ‖_∞` if `P₊ φ = ψ`. -/
theorem hankelNorm_le_symbolNorm (ψ : Lp ℂ 2 (torusMeasure ι)) :
    hankelNorm ψ ≤ symbolNorm ψ := by
  sorry

end Nehari
