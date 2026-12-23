/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import NehariPolydisc.Symbol

/-!
# Dependence on the number of variables

A function of the variables `ι` is a function of more variables. The constant in Nehari's theorem
does not decrease when variables are added.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Nehari

variable {ι : Type*}

variable {κ : Type*} (e : ι ↪ κ)

/-- The projection of the torus `𝕋^κ` on `𝕋^ι` preserves the measure. -/
theorem measurePreserving_comp_embedding :
    MeasurePreserving (fun θ : Torus κ ↦ θ ∘ e) (torusMeasure κ) (torusMeasure ι) := by
  sorry

theorem polyFun_rename (p : MvPolynomial ι ℂ) (θ : Torus κ) :
    polyFun (MvPolynomial.rename e p) θ = polyFun p (θ ∘ e) := by
  sorry

theorem eLpNorm_polyFun_rename (p : MvPolynomial ι ℂ) (q : ℝ≥0∞) :
    eLpNorm (polyFun (MvPolynomial.rename e p)) q (torusMeasure κ) =
      eLpNorm (polyFun p) q (torusMeasure ι) := by
  sorry

/-- A function of the variables `ι` as a function of the variables `κ`. -/
def pullbackLp : Lp ℂ 2 (torusMeasure ι) →ₗᵢ[ℂ] Lp ℂ 2 (torusMeasure κ) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun θ : Torus κ ↦ θ ∘ e) (measurePreserving_comp_embedding e)

theorem pullbackLp_polyLp (p : MvPolynomial ι ℂ) :
    pullbackLp e (polyLp 2 p) = polyLp 2 (MvPolynomial.rename e p) := by
  sorry

theorem pullbackLp_mem_hardySpace {ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2) :
    pullbackLp e ψ ∈ hardySpace κ 2 := by
  sorry

/-- To put equal to `0` the variables outside `ι` does not increase the norm in `H²`. -/
theorem eLpNorm_polyFun_killCompl_le (p : MvPolynomial κ ℂ) :
    eLpNorm (polyFun (MvPolynomial.killCompl e.injective p)) 2 (torusMeasure ι) ≤
      eLpNorm (polyFun p) 2 (torusMeasure κ) := by
  sorry

/-- The functional of a function of the variables `ι` does not see the other variables. -/
theorem hankelForm_pullbackLp {ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2)
    (p : MvPolynomial κ ℂ) :
    hankelForm (pullbackLp e ψ) p = hankelForm ψ (MvPolynomial.killCompl e.injective p) := by
  sorry

theorem hankelNorm_pullbackLp {ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2) :
    hankelNorm (pullbackLp e ψ) = hankelNorm ψ := by
  sorry

theorem symbolNorm_le_symbolNorm_pullbackLp {ψ : Lp ℂ 2 (torusMeasure ι)}
    (hψ : ψ ∈ hardySpace ι 2) : symbolNorm ψ ≤ symbolNorm (pullbackLp e ψ) := by
  sorry

include e in
/-- The constant in Nehari's theorem does not decrease when variables are added. -/
theorem nehariConst_le_of_embedding : nehariConst ι ≤ nehariConst κ := by
  sorry

/-- `C_d` increases with `d`. -/
theorem monotone_nehariConst : Monotone fun d : ℕ ↦ nehariConst (Fin d) := by
  sorry

/-- `C_d ≤ C_∞`. -/
theorem nehariConst_fin_le_nat (d : ℕ) : nehariConst (Fin d) ≤ nehariConst ℕ := by
  sorry

end Nehari
