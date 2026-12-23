/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import NehariPolydisc.Example

/-!
# The Theorem of the paper

The lower bound `C_d ≥ (π²/8)^{d/4}` for even `d`, the same bound for the constant `A_d` of weak
factorization, and the remarks after the proof. The exponent `d/2` printed in the paper for `A_d`
is a misprint: the proof gives `d/4`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Nehari

variable {ι : Type*}

/-- The pairs of variables `(2j, 2j + 1)`, `j < ⌊d/2⌋`, among `d` variables. -/
def pairEmbedding (d : ℕ) : Fin (d / 2) × Fin 2 ↪ Fin d where
  toFun x := ⟨2 * x.1 + x.2, by omega⟩
  inj' := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [Prod.mk.injEq, Fin.ext_iff] at h ⊢
    omega

theorem helsonPoly_eq_pairPoly (d : ℕ) : helsonPoly d = pairPoly (pairEmbedding d) := by
  sorry

/-- **Theorem.** For even `d`, the constant `C_d` in Nehari's theorem is at least
`(π²/8)^{d/4}`. -/
theorem le_nehariConst {d : ℕ} (hd : Even d) :
    ENNReal.ofReal ((Real.pi ^ 2 / 8) ^ ((d : ℝ) / 4)) ≤ nehariConst (Fin d) := by
  sorry

/-- The bound for every `d`, with `⌊d/2⌋` pairs of variables. -/
theorem le_nehariConst_floor (d : ℕ) :
    ENNReal.ofReal ((Real.pi ^ 2 / 8) ^ (((d / 2 : ℕ) : ℝ) / 2)) ≤ nehariConst (Fin d) := by
  sorry

/-- **The constant `A_d` of weak factorization**, for even `d`. -/
theorem le_weakFactConst {d : ℕ} (hd : Even d) :
    ENNReal.ofReal ((Real.pi ^ 2 / 8) ^ ((d : ℝ) / 4)) ≤ weakFactConst (Fin d) := by
  sorry

section

variable {d : ℕ} {ψ : Lp ℂ 2 (torusMeasure (Fin d))}

/-- `‖H_ψ‖ = 2^{d/4}` for the form of the proof. -/
theorem hankelNorm_helsonPoly (hd : Even d)
    (hψ : ψ =ᵐ[torusMeasure (Fin d)] polyFun (helsonPoly d)) :
    hankelNorm ψ = ENNReal.ofReal (2 ^ ((d : ℝ) / 4)) := by
  sorry

/-- The bounded functions `φ` with `P₊ φ = ψ` have norm at least `(π/2)^{d/2}`. Together with
`hankelNorm_helsonPoly`, this is the quantitative content of the Theorem: it is about one form, and
it does not depend on whether `C_d` is finite. -/
theorem le_symbolNorm_helsonPoly (hd : Even d)
    (hψ : ψ =ᵐ[torusMeasure (Fin d)] polyFun (helsonPoly d)) :
    ENNReal.ofReal ((Real.pi / 2) ^ ((d : ℝ) / 2)) ≤ symbolNorm ψ ∧ symbolNorm ψ ≠ ∞ := by
  sorry

end

/-- `H_ψ(f) = 2^{d/2}`, `‖f‖₁ = (4/π)^{d/2}` and `‖f‖₂ = 2^{d/4}` for the polynomial (1). -/
theorem eLpNorm_helsonPoly {d : ℕ} (hd : Even d) :
    ∫ θ, polyFun (helsonPoly d) θ * conj (polyFun (helsonPoly d) θ) ∂torusMeasure (Fin d) =
        ((2 ^ ((d : ℝ) / 2) : ℝ) : ℂ) ∧
      eLpNorm (polyFun (helsonPoly d)) 1 (torusMeasure (Fin d)) =
        ENNReal.ofReal ((4 / Real.pi) ^ ((d : ℝ) / 2)) ∧
      eLpNorm (polyFun (helsonPoly d)) 2 (torusMeasure (Fin d)) =
        ENNReal.ofReal (2 ^ ((d : ℝ) / 4)) := by
  sorry

/-- `‖f‖_{1,w} = ‖f‖₂` for the polynomial (1): the factorization `f · 1` is optimal. -/
theorem weakNorm_helsonPoly (d : ℕ) :
    weakNorm (polyFun (helsonPoly d)) =
      eLpNorm (polyFun (helsonPoly d)) 2 (torusMeasure (Fin d)) := by
  sorry

end Nehari
