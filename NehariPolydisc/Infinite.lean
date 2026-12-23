/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import NehariPolydisc.LowerBound
public import NehariPolydisc.Monotone
public import NehariPolydisc.WeakFactorization

/-!
# The infinite-dimensional polydisc

The answer to the question of Helson: there is no analogue of Nehari's theorem on `𝔻^∞`. The torus
`𝕋^∞` is `Torus ℕ`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Nehari


/-- The constants `C_d` tend to `∞`. -/
theorem tendsto_nehariConst :
    Filter.Tendsto (fun d : ℕ ↦ nehariConst (Fin d)) Filter.atTop (nhds ∞) := by
  sorry

theorem nehariConst_nat : nehariConst ℕ = ∞ := by
  sorry

/-- **There is no analogue of Nehari's theorem on the infinite-dimensional polydisc**: there is a
bounded Hankel form on `H²(𝔻^∞)` whose symbol is not the projection of a bounded function. -/
theorem exists_hankelNorm_ne_top_and_forall_eLpNorm_eq_top :
    ∃ ψ ∈ hardySpace ℕ 2, hankelNorm ψ ≠ ∞ ∧
      ∀ φ, rieszProjection ℕ φ = ψ → eLpNorm φ ∞ (torusMeasure ℕ) = ∞ := by
  sorry

/-- There is a function of `H¹(𝔻^∞)` without weak factorization. -/
theorem exists_mem_hardySpace_weakNorm_eq_top : ∃ f ∈ hardySpace ℕ 1, weakNorm f = ∞ := by
  sorry

end Nehari
