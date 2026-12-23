/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import NehariPolydisc.Approximation

/-!
# Hardy spaces in terms of Fourier and Taylor coefficients

In `Defs.lean` the space `H^q(𝔻^d)` is the closure of the polynomials in `L^q(𝕋^d)`. Here it is
proved that this is the space of the functions of `L^q` whose Fourier coefficients vanish outside
`ℕ^d`, and that `H²` corresponds to the holomorphic functions in the polydisc with square-summable
Taylor coefficients.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Nehari

variable {ι : Type*}

/-- The Fourier coefficient of frequency `n`. -/
def torusCoeff (f : Torus ι → ℂ) (n : ι →₀ ℤ) : ℂ :=
  ∫ θ, conj (torusChar n θ) * f θ ∂torusMeasure ι

/-- **`H^q(𝔻^d)` is the space of the functions of `L^q(𝕋^d)` with Fourier coefficients in
`ℕ^d`**, `1 ≤ q < ∞`. -/
theorem mem_hardySpace_iff [Finite ι] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : Lp ℂ q (torusMeasure ι)) :
    f ∈ hardySpace ι q ↔ ∀ n : ι →₀ ℤ, (∃ i, n i < 0) → torusCoeff f n = 0 := by
  sorry

/-- Parseval's identity in `H²`. -/
theorem hasSum_norm_sq_torusCoeff {f : Lp ℂ 2 (torusMeasure ι)} (hf : f ∈ hardySpace ι 2) :
    HasSum (fun α : ι →₀ ℕ ↦ ‖torusCoeff f (toFreq α)‖ ^ 2) (‖f‖ ^ 2) := by
  sorry

/-- Every square-summable family is the family of coefficients of a unique function of `H²`. -/
theorem existsUnique_mem_hardySpace_torusCoeff_eq {c : (ι →₀ ℕ) → ℂ}
    (hc : Summable fun α ↦ ‖c α‖ ^ 2) :
    ∃! f : Lp ℂ 2 (torusMeasure ι), f ∈ hardySpace ι 2 ∧ ∀ α, torusCoeff f (toFreq α) = c α := by
  sorry

/-- The power series with the coefficients of a function `f` of `H²(𝔻^d)` converges in the polydisc
to a holomorphic function. This is true for every `f` in `L²(𝕋^d)`, with its Fourier coefficients of
frequencies in `ℕ^d`. -/
theorem summable_and_differentiableOn_torusCoeff {d : ℕ} (f : Lp ℂ 2 (torusMeasure (Fin d))) :
    (∀ z : Fin d → ℂ, (∀ i, ‖z i‖ < 1) →
        Summable fun α : Fin d →₀ ℕ ↦ ‖torusCoeff f (toFreq α) * α.prod fun i k ↦ z i ^ k‖) ∧
      DifferentiableOn ℂ
        (fun z : Fin d → ℂ ↦ ∑' α : Fin d →₀ ℕ,
          torusCoeff f (toFreq α) * α.prod fun i k ↦ z i ^ k)
        {z | ∀ i, ‖z i‖ < 1} := by
  sorry

end Nehari
