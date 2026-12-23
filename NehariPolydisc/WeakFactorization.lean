/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import NehariPolydisc.Approximation
public import NehariPolydisc.Symbol

/-!
# Nehari's theorem and weak factorization

"Nehari's theorem can be rephrased as saying that functions in `H¹` admit weak factorizations":
the two constants are equal, for every number of variables, and the qualitative statements are
equivalent.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Nehari

variable {ι : Type*}

theorem weakNorm_congr {f g : Torus ι → ℂ} (h : f =ᵐ[torusMeasure ι] g) :
    weakNorm f = weakNorm g := by
  sorry

/-- The factorization `f · 1`. -/
theorem weakNorm_polyFun_le (p : MvPolynomial ι ℂ) :
    weakNorm (polyFun p) ≤ eLpNorm (polyFun p) 2 (torusMeasure ι) := by
  sorry

theorem weakNorm_polyFun_mul_le (f g : MvPolynomial ι ℂ) :
    weakNorm (polyFun (f * g)) ≤
      eLpNorm (polyFun f) 2 (torusMeasure ι) * eLpNorm (polyFun g) 2 (torusMeasure ι) := by
  sorry

/-- `‖f‖₁ ≤ ‖f‖_{1,w}`. -/
theorem eLpNorm_one_le_weakNorm (f : Torus ι → ℂ) :
    eLpNorm f 1 (torusMeasure ι) ≤ weakNorm f := by
  sorry

/-- The weak norm is countably subadditive. -/
theorem weakNorm_le_tsum {F : ℕ → Torus ι → ℂ} {f : Torus ι → ℂ}
    (hf : ∀ᵐ θ ∂torusMeasure ι, HasSum (fun k ↦ F k θ) (f θ)) :
    weakNorm f ≤ ∑' k, weakNorm (F k) := by
  sorry

theorem weakNorm_add_le (f g : Torus ι → ℂ) : weakNorm (f + g) ≤ weakNorm f + weakNorm g := by
  sorry

theorem weakNorm_const_smul (c : ℂ) (hc : c ≠ 0) (f : Torus ι → ℂ) :
    weakNorm (c • f) = ‖c‖ₑ * weakNorm f := by
  sorry

/-- By the Hahn–Banach theorem a Hankel form of norm at most `1` gives the weak norm of a given
polynomial. -/
theorem exists_hankelNorm_le_one_and_eq_weakNorm (p : MvPolynomial ι ℂ) :
    ∃ ψ ∈ hardySpace ι 2, hankelNorm ψ ≤ 1 ∧ ‖hankelForm ψ p‖ₑ = weakNorm (polyFun p) := by
  sorry

theorem weakNorm_polyFun_le_nehariConst_mul (p : MvPolynomial ι ℂ) :
    weakNorm (polyFun p) ≤ nehariConst ι * eLpNorm (polyFun p) 1 (torusMeasure ι) := by
  sorry

theorem weakNorm_le_weakFactConst_mul {f : Lp ℂ 1 (torusMeasure ι)} (hf : f ∈ hardySpace ι 1) :
    weakNorm f ≤ weakFactConst ι * ‖f‖ₑ := by
  sorry

/-- A bound for the weak norm of the polynomials holds in `H¹`. -/
theorem weakFactConst_le_of_forall_polyFun {A : ℝ≥0∞}
    (h : ∀ p : MvPolynomial ι ℂ,
      weakNorm (polyFun p) ≤ A * eLpNorm (polyFun p) 1 (torusMeasure ι)) :
    weakFactConst ι ≤ A := by
  sorry

/-- **`A_d = C_d`**: the constant of weak factorization is the constant in Nehari's theorem. -/
theorem weakFactConst_eq_nehariConst : weakFactConst ι = nehariConst ι := by
  sorry

/-- If every bounded Hankel form has a bounded symbol, there is a constant. -/
theorem nehariConst_ne_top_of_forall
    (h : ∀ ψ ∈ hardySpace ι 2, hankelNorm ψ ≠ ∞ → symbolNorm ψ ≠ ∞) : nehariConst ι ≠ ∞ := by
  sorry

/-- If every function of `H¹` has a weak factorization, every bounded form has a bounded symbol. -/
theorem symbolNorm_ne_top_of_forall_weakNorm_ne_top
    (h : ∀ f ∈ hardySpace ι 1, weakNorm f ≠ ∞) {ψ : Lp ℂ 2 (torusMeasure ι)}
    (hψ : ψ ∈ hardySpace ι 2) (hb : hankelNorm ψ ≠ ∞) : symbolNorm ψ ≠ ∞ := by
  sorry

/-- **Nehari's theorem rephrased.** Every bounded Hankel form has a bounded symbol, if and only if
`C < ∞`, if and only if `A < ∞`, if and only if every function of `H¹` has a weak factorization. -/
theorem nehari_tfae : List.TFAE [
    ∀ ψ ∈ hardySpace ι 2, hankelNorm ψ ≠ ∞ →
      ∃ φ, rieszProjection ι φ = ψ ∧ eLpNorm φ ∞ (torusMeasure ι) ≠ ∞,
    nehariConst ι ≠ ∞,
    weakFactConst ι ≠ ∞,
    ∀ f ∈ hardySpace ι 1, weakNorm f ≠ ∞] := by
  sorry

end Nehari
