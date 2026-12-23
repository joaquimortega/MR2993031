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
  refine tendsto_nhds_top_mono ?_ (.of_forall le_nehariConst_floor)
  refine ENNReal.tendsto_ofReal_nhds_top.2
    (Filter.Tendsto.comp (g := fun x : ℝ ↦ (Real.pi ^ 2 / 8) ^ x)
      (tendsto_rpow_atTop_of_base_gt_one _ (by nlinarith [Real.pi_gt_three])) ?_)
  exact Filter.Tendsto.atTop_div_const two_pos (tendsto_natCast_atTop_atTop.comp
    (Nat.tendsto_div_const_atTop two_ne_zero))

/-- The constant `C_∞` is infinite. -/
theorem nehariConst_nat : nehariConst ℕ = ∞ :=
  top_le_iff.1 (le_of_tendsto' tendsto_nehariConst nehariConst_fin_le_nat)

/-- **There is no analogue of Nehari's theorem on the infinite-dimensional polydisc**: there is a
bounded Hankel form on `H²(𝔻^∞)` whose symbol is not the projection of a bounded function. -/
theorem exists_hankelNorm_ne_top_and_forall_eLpNorm_eq_top :
    ∃ ψ ∈ hardySpace ℕ 2, hankelNorm ψ ≠ ∞ ∧
      ∀ φ, rieszProjection ℕ φ = ψ → eLpNorm φ ∞ (torusMeasure ℕ) = ∞ := by
  by_contra! h
  have h12 := (nehari_tfae (ι := ℕ)).out 1 2
  exact h12.1 (fun ψ hψ hb ↦ h ψ hψ hb) nehariConst_nat

/-- There is a function of `H¹(𝔻^∞)` without weak factorization. -/
theorem exists_mem_hardySpace_weakNorm_eq_top : ∃ f ∈ hardySpace ℕ 1, weakNorm f = ∞ := by
  by_contra! h
  have h42 := (nehari_tfae (ι := ℕ)).out 4 2
  exact h42.1 h nehariConst_nat

end Nehari
