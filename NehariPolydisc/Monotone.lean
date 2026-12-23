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

## Implementation notes

`hankelForm_pullbackLp` holds for every `ψ ∈ L²`: a monomial with a variable outside `ι` is
treated by a translation in this variable, not by density of the polynomials in `H²`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Nehari

variable {ι : Type*}

variable {κ : Type*} (e : ι ↪ κ)

/-- A polynomial in the variables `ι`, seen as a polynomial in the variables `κ`, takes at `θ` the
value of the polynomial at the coordinates `θ ∘ e`. -/
theorem polyFun_rename (p : MvPolynomial ι ℂ) (θ : Torus κ) :
    polyFun (MvPolynomial.rename e p) θ = polyFun p (θ ∘ e) := by
  rw [polyFun, MvPolynomial.eval_rename]
  rfl

/-- Adding variables does not change the `L^q` norm of a polynomial. -/
theorem eLpNorm_polyFun_rename (p : MvPolynomial ι ℂ) (q : ℝ≥0∞) :
    eLpNorm (polyFun (MvPolynomial.rename e p)) q (torusMeasure κ) =
      eLpNorm (polyFun p) q (torusMeasure ι) := by
  rw [← eLpNorm_comp_measurePreserving (measurable_polyFun p).aestronglyMeasurable
    (measurePreserving_comp_embedding e)]
  congr 1
  ext θ
  exact polyFun_rename e p θ

/-- A function of the variables `ι` as a function of the variables `κ`. -/
def pullbackLp : Lp ℂ 2 (torusMeasure ι) →ₗᵢ[ℂ] Lp ℂ 2 (torusMeasure κ) :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun θ : Torus κ ↦ θ ∘ e) (measurePreserving_comp_embedding e)

/-- The function `pullbackLp e ψ` is represented by `θ ↦ ψ (θ ∘ e)`. -/
private theorem coeFn_pullbackLp (ψ : Lp ℂ 2 (torusMeasure ι)) :
    pullbackLp e ψ =ᵐ[torusMeasure κ] fun θ ↦ ψ (θ ∘ e) :=
  Lp.coeFn_compMeasurePreserving ψ (measurePreserving_comp_embedding e)

/-- On polynomials `pullbackLp` is the renaming of the variables. -/
theorem pullbackLp_polyLp (p : MvPolynomial ι ℂ) :
    pullbackLp e (polyLp 2 p) = polyLp 2 (MvPolynomial.rename e p) := by
  refine polyLp_eq_of_ae_eq ?_
  have h := (measurePreserving_comp_embedding e).quasiMeasurePreserving.ae
    (coeFn_polyLp (q := 2) p)
  filter_upwards [coeFn_pullbackLp e (polyLp 2 p), h] with θ h1 h2
  rw [h1, h2, polyFun_rename]

/-- A function of `H²` in the variables `ι` is in `H²` in the variables `κ`. -/
theorem pullbackLp_mem_hardySpace {ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2) :
    pullbackLp e ψ ∈ hardySpace κ 2 := by
  rw [hardySpace_eq] at hψ
  have hc : IsClosed (hardySpace κ 2 : Set (Lp ℂ 2 (torusMeasure κ))) :=
    Submodule.isClosed_topologicalClosure _
  refine closure_minimal (t := {ψ | pullbackLp e ψ ∈ hardySpace κ 2}) ?_
    (hc.preimage (pullbackLp e).continuous) hψ
  rintro _ ⟨p, rfl⟩
  rw [Set.mem_ofPred_eq, pullbackLp_polyLp]
  exact polyLp_mem_hardySpace _

/-- To put equal to `0` the variables outside `ι` does not increase the norm in `H²`. -/
theorem eLpNorm_polyFun_killCompl_le (p : MvPolynomial κ ℂ) :
    eLpNorm (polyFun (MvPolynomial.killCompl e.injective p)) 2 (torusMeasure ι) ≤
      eLpNorm (polyFun p) 2 (torusMeasure κ) := by
  classical
  rw [← eNorm_polyLp, ← eNorm_polyLp, ← ofReal_norm, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_)
  rw [norm_polyLp_two_sq, norm_polyLp_two_sq]
  simp only [MvPolynomial.coeff_killCompl]
  rw [← Finset.sum_image (g := Finsupp.mapDomain e) (f := fun γ ↦ ‖p.coeff γ‖ ^ 2)
    (Finsupp.mapDomain_injective e.injective).injOn]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
  intro γ hγ
  obtain ⟨α, hα, rfl⟩ := Finset.mem_image.1 hγ
  rw [MvPolynomial.mem_support_iff] at hα ⊢
  rwa [MvPolynomial.coeff_killCompl] at hα

/-- Change of variables `θ ↦ θ ∘ e` in the functional, for polynomials in the variables `ι`. -/
private theorem hankelForm_pullbackLp_rename (ψ : Lp ℂ 2 (torusMeasure ι))
    (p : MvPolynomial ι ℂ) :
    hankelForm (pullbackLp e ψ) (MvPolynomial.rename e p) = hankelForm ψ p := by
  simp only [hankelForm_eq_inner, ← pullbackLp_polyLp, LinearIsometry.inner_map_map]

/-- The functional of a function of the variables `ι` vanishes on the monomials that contain
another variable: a translation in this variable changes the sign of the monomial. -/
private theorem hankelForm_pullbackLp_monomial_eq_zero (ψ : Lp ℂ 2 (torusMeasure ι))
    {γ : κ →₀ ℕ} (hγ : ¬(γ.support : Set κ) ⊆ Set.range e) (c : ℂ) :
    hankelForm (pullbackLp e ψ) (MvPolynomial.monomial γ c) = 0 := by
  classical
  obtain ⟨k, hk, hke⟩ := Set.not_subset.1 hγ
  have hγk : toFreq γ k ≠ 0 := by simpa [toFreq] using hk
  let t : Torus κ := Pi.single k (((1 / 2 / (toFreq γ k : ℤ) : ℝ)) : UnitAddCircle)
  have ht : torusChar (toFreq γ) t = -1 := by
    have h1 : torusChar (toFreq γ) t = AddCircle.fourier (toFreq γ k) (t k) := by
      rw [torusChar, Finsupp.prod, Finset.prod_eq_single_of_mem k
        (Finsupp.mem_support_iff.2 hγk)]
      intro j _ hj
      simp [t, Pi.single_eq_of_ne hj]
    rw [h1]
    simpa [t] using AddCircle.fourier_add_half_inv_index hγk (one_pos : (0 : ℝ) < 1) 0
  have hte (θ : Torus κ) : (θ + t) ∘ e = θ ∘ e := by
    ext i
    have : e i ≠ k := fun h ↦ hke ⟨i, h⟩
    simp [t, Pi.single_eq_of_ne this]
  set F : Torus κ → ℂ := fun θ ↦ polyFun (MvPolynomial.monomial γ c) θ * conj (ψ (θ ∘ e))
  have h0 : hankelForm (pullbackLp e ψ) (MvPolynomial.monomial γ c) =
      ∫ θ, F θ ∂torusMeasure κ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_pullbackLp e ψ] with θ hθ
    rw [hθ]
  have hF (θ : Torus κ) : F (θ + t) = -F θ := by
    simp only [F, hte, polyFun_monomial, torusChar_apply_add, ht]
    ring
  have hFm : AEStronglyMeasurable F (torusMeasure κ) :=
    (measurable_polyFun _).aestronglyMeasurable.mul
      (Complex.continuous_conj.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable ψ).comp_measurePreserving
          (measurePreserving_comp_embedding e)))
  have h1 : ∫ θ, F (θ + t) ∂torusMeasure κ = ∫ θ, F θ ∂torusMeasure κ := by
    have hm := measurePreserving_add_right_torus t
    rw [← hm.map_eq] at hFm
    conv_rhs => rw [← hm.map_eq]
    exact (integral_map hm.measurable.aemeasurable hFm).symm
  simp only [hF, integral_neg] at h1
  rw [h0]
  exact self_eq_neg.1 h1.symm

/-- The functional of a function of the variables `ι` does not see the other variables. -/
theorem hankelForm_pullbackLp (ψ : Lp ℂ 2 (torusMeasure ι)) (p : MvPolynomial κ ℂ) :
    hankelForm (pullbackLp e ψ) p = hankelForm ψ (MvPolynomial.killCompl e.injective p) := by
  induction p using MvPolynomial.induction_on' with
  | add r s hr hs =>
    simp only [hankelForm_eq_inner, map_add, inner_add_right] at hr hs ⊢
    rw [hr, hs]
  | monomial γ c =>
    by_cases hγ : (γ.support : Set κ) ⊆ Set.range e
    · obtain ⟨α, rfl⟩ : ∃ α, Finsupp.mapDomain e α = γ :=
        ⟨_, Finsupp.mapDomain_comapDomain e e.injective γ hγ⟩
      rw [MvPolynomial.killCompl_monomial_mapDomain, ← MvPolynomial.rename_monomial,
        hankelForm_pullbackLp_rename]
    · rw [MvPolynomial.killCompl_monomial_eq_zero_of_not_subset _ _ hγ,
        hankelForm_pullbackLp_monomial_eq_zero e ψ hγ]
      simp [hankelForm, polyFun]

/-- Adding variables does not change the norm of the Hankel form. -/
theorem hankelNorm_pullbackLp (ψ : Lp ℂ 2 (torusMeasure ι)) :
    hankelNorm (pullbackLp e ψ) = hankelNorm ψ := by
  refine le_antisymm (hankelNorm_le_iff.2 fun f g ↦ ?_) (hankelNorm_le_iff.2 fun f g ↦ ?_)
  · rw [hankelForm_pullbackLp, map_mul]
    refine (eNorm_hankelForm_mul_le _ _ _).trans ?_
    gcongr <;> exact eLpNorm_polyFun_killCompl_le e _
  · have h := eNorm_hankelForm_mul_le (pullbackLp e ψ) (MvPolynomial.rename e f)
      (MvPolynomial.rename e g)
    rwa [← map_mul, hankelForm_pullbackLp_rename, eLpNorm_polyFun_rename,
      eLpNorm_polyFun_rename] at h

/-- Adding variables does not decrease the minimal norm of the symbols. -/
theorem symbolNorm_le_symbolNorm_pullbackLp {ψ : Lp ℂ 2 (torusMeasure ι)}
    (hψ : ψ ∈ hardySpace ι 2) : symbolNorm ψ ≤ symbolNorm (pullbackLp e ψ) := by
  refine (symbolNorm_le_iff hψ).2 fun p ↦ ?_
  have h := eNorm_hankelForm_le_symbolNorm (pullbackLp e ψ) (MvPolynomial.rename e p)
  rwa [hankelForm_pullbackLp_rename, eLpNorm_polyFun_rename] at h

include e in
/-- The constant in Nehari's theorem does not decrease when variables are added. -/
theorem nehariConst_le_of_embedding : nehariConst ι ≤ nehariConst κ := by
  refine nehariConst_le_iff.2 fun ψ hψ hb ↦ ?_
  refine (symbolNorm_le_symbolNorm_pullbackLp e hψ).trans ?_
  rw [← hankelNorm_pullbackLp e ψ] at hb ⊢
  exact symbolNorm_le_nehariConst_mul (pullbackLp_mem_hardySpace e hψ) hb

/-- `C_d` increases with `d`. -/
theorem monotone_nehariConst : Monotone fun d : ℕ ↦ nehariConst (Fin d) :=
  fun _ _ h ↦ nehariConst_le_of_embedding (Fin.castLEEmb h)

/-- `C_d ≤ C_∞`. -/
theorem nehariConst_fin_le_nat (d : ℕ) : nehariConst (Fin d) ≤ nehariConst ℕ :=
  nehariConst_le_of_embedding Fin.valEmbedding

end Nehari
