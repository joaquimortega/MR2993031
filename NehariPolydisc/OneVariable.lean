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

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Nehari


/-- A function on the circle that is a uniform limit of polynomials. -/
def IsPolyLimit (g : UnitAddCircle → ℂ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ p : Polynomial ℂ, ∀ x, ‖g x - p.eval (AddCircle.toCircle x : ℂ)‖ ≤ ε

theorem IsPolyLimit.mul {g h : UnitAddCircle → ℂ} (hg : IsPolyLimit g) (hh : IsPolyLimit h) :
    IsPolyLimit (g * h) := by
  sorry

/-- A function holomorphic near the closed disc is a uniform limit of polynomials. -/
theorem isPolyLimit_of_differentiableOn {F : ℂ → ℂ} {R : ℝ} (hR : 1 < R)
    (hF : DifferentiableOn ℂ F (Metric.ball 0 R)) :
    IsPolyLimit fun x ↦ F (AddCircle.toCircle x) := by
  sorry

/-- **Riesz factorization** of a polynomial without zeros on the circle. -/
theorem exists_isPolyLimit_mul_eq (f : Polynomial ℂ) (hf : ∀ z : ℂ, ‖z‖ = 1 → f.eval z ≠ 0) :
    ∃ g h : UnitAddCircle → ℂ, IsPolyLimit g ∧ IsPolyLimit h ∧ ∀ x,
      f.eval (AddCircle.toCircle x : ℂ) = g x * h x ∧
      ‖g x‖ ^ 2 = ‖f.eval (AddCircle.toCircle x : ℂ)‖ ∧
      ‖h x‖ ^ 2 = ‖f.eval (AddCircle.toCircle x : ℂ)‖ := by
  sorry

/-- The functional of a Hankel form in one variable, on `H¹`. -/
theorem enorm_hankelForm_le_hankelNorm_mul (ψ : Lp ℂ 2 (torusMeasure (Fin 1)))
    (p : MvPolynomial (Fin 1) ℂ) :
    ‖hankelForm ψ p‖ₑ ≤ hankelNorm ψ * eLpNorm (polyFun p) 1 (torusMeasure (Fin 1)) := by
  sorry

/-- **Nehari's theorem** on the disc: a bounded Hankel form has a symbol `φ` with
`‖φ‖_∞ = ‖H_ψ‖`. -/
theorem nehari_theorem {ψ : Lp ℂ 2 (torusMeasure (Fin 1))} (hψ : ψ ∈ hardySpace (Fin 1) 2)
    (h : hankelNorm ψ ≠ ∞) :
    ∃ φ, rieszProjection (Fin 1) φ = ψ ∧ eLpNorm φ ∞ (torusMeasure (Fin 1)) = hankelNorm ψ := by
  sorry

/-- `C₁ = 1`. -/
theorem nehariConst_fin_one : nehariConst (Fin 1) = 1 := by
  sorry

/-- `A₁ = 1`. -/
theorem weakFactConst_fin_one : weakFactConst (Fin 1) = 1 := by
  sorry

end Nehari
