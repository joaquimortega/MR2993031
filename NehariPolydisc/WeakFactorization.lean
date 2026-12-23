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

## Implementation notes

Banach–Steinhaus is applied to a closed set of bilinear forms that is stable under sums and
multiples, because Lean finds no norm on a submodule of `Lp →L[ℂ] Lp →L[ℂ] ℂ`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Nehari

variable {ι : Type*}

/-- The factorization `f · g` bounds the weak norm of a product of polynomials. -/
theorem weakNorm_polyFun_mul_le (f g : MvPolynomial ι ℂ) :
    weakNorm (polyFun (f * g)) ≤
      eLpNorm (polyFun f) 2 (torusMeasure ι) * eLpNorm (polyFun g) 2 (torusMeasure ι) := by
  classical
  refine (iInf₂_le (fun j ↦ if j = 0 then polyLp 2 f else 0) fun _ ↦ polyLp 2 g).trans ?_
  refine (iInf₂_le (fun j ↦ ?_) fun _ ↦ polyLp_mem_hardySpace g).trans ((iInf_le _ ?_).trans ?_)
  · dsimp only
    split_ifs
    exacts [polyLp_mem_hardySpace f, zero_mem _]
  · filter_upwards [coeFn_polyLp (q := 2) f, coeFn_polyLp (q := 2) g] with θ h1 h2
    rw [polyFun_mul]
    convert hasSum_single (f := fun j : ℕ ↦ (if j = 0 then polyLp 2 f else 0 :
      Lp ℂ 2 (torusMeasure ι)) θ * polyLp 2 g θ) 0 ?_ using 1
    · simp [h1, h2]
    · intro j hj
      simp [hj]
  · rw [tsum_eq_single 0 fun j hj ↦ by simp [hj]]
    simp [eNorm_polyLp]

/-- `‖f‖₁ ≤ ‖f‖_{1,w}`. -/
theorem eLpNorm_one_le_weakNorm (f : Torus ι → ℂ) :
    eLpNorm f 1 (torusMeasure ι) ≤ weakNorm f := by
  refine le_iInf₂ fun g h ↦ le_iInf₂ fun _ _ ↦ le_iInf fun hf ↦ ?_
  have hm : AEStronglyMeasurable f (torusMeasure ι) :=
    aestronglyMeasurable_of_tendsto_ae Filter.atTop
      (fun n ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun j _ ↦
        (Lp.aestronglyMeasurable (g j)).mul (Lp.aestronglyMeasurable (h j)))
      (hf.mono fun θ hθ ↦ hθ.tendsto_sum_nat)
  rw [eLpNorm_one_eq_lintegral_eNorm hm]
  calc ∫⁻ θ, ‖f θ‖ₑ ∂torusMeasure ι
      ≤ ∫⁻ θ, ∑' j, ‖g j θ * h j θ‖ₑ ∂torusMeasure ι := by
        refine lintegral_mono_ae (hf.mono fun θ hθ ↦ ?_)
        rw [← hθ.tsum_eq]
        exact eNorm_tsum_le_tsum_eNorm
    _ = ∑' j, ∫⁻ θ, ‖g j θ * h j θ‖ₑ ∂torusMeasure ι := lintegral_tsum fun j ↦
        ((Lp.aestronglyMeasurable (g j)).mul (Lp.aestronglyMeasurable (h j))).eNorm
    _ ≤ ∑' j, ‖g j‖ₑ * ‖h j‖ₑ := tsum_le_tsum fun j ↦ lintegral_eNorm_mul_le (g j) (h j)

/-- A weak factorization with sum at most `weakNorm f + ε`. -/
private theorem exists_weakFactorization_lt {f : Torus ι → ℂ} (hf : weakNorm f ≠ ∞) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ g h : ℕ → Lp ℂ 2 (torusMeasure ι), (∀ j, g j ∈ hardySpace ι 2) ∧
      (∀ j, h j ∈ hardySpace ι 2) ∧
      (∀ᵐ θ ∂torusMeasure ι, HasSum (fun j ↦ g j θ * h j θ) (f θ)) ∧
      ∑' j, ‖g j‖ₑ * ‖h j‖ₑ < weakNorm f + ε := by
  have h1 : weakNorm f < weakNorm f + ε := ENNReal.lt_add_right hf hε
  conv_lhs at h1 => rw [weakNorm]
  simp only [iInf_lt_iff] at h1
  obtain ⟨g, h, hg, hh, hgh, hlt⟩ := h1
  exact ⟨g, h, hg, hh, hgh, hlt⟩

/-- The weak norm is countably subadditive. -/
theorem weakNorm_le_tsum {F : ℕ → Torus ι → ℂ} {f : Torus ι → ℂ}
    (hf : ∀ᵐ θ ∂torusMeasure ι, HasSum (fun k ↦ F k θ) (f θ)) :
    weakNorm f ≤ ∑' k, weakNorm (F k) := by
  rcases eq_or_ne (∑' k, weakNorm (F k)) ∞ with hS | hS
  · rw [hS]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  choose g h hg hh hgh hlt using fun k ↦ exists_weakFactorization_lt
    (ne_top_of_tsum_ne_top hS k) (ENNReal.coe_ne_zero.2 (hδ k).ne')
  let e := Nat.pairEquiv.symm
  have hle : ∑' i : ℕ × ℕ, ‖g i.1 i.2‖ₑ * ‖h i.1 i.2‖ₑ ≤ ∑' k, weakNorm (F k) + ε := by
    rw [tsum_prod (f := fun k j ↦ ‖g k j‖ₑ * ‖h k j‖ₑ)]
    calc ∑' k, ∑' j, ‖g k j‖ₑ * ‖h k j‖ₑ ≤ ∑' k, (weakNorm (F k) + δ k) :=
          tsum_le_tsum fun k ↦ (hlt k).le
      _ = ∑' k, weakNorm (F k) + ∑' k, (δ k : ℝ≥0∞) := tsum_add
      _ ≤ _ := by gcongr
  have hfin : ∑' i : ℕ × ℕ, ‖g i.1 i.2‖ₑ * ‖h i.1 i.2‖ₑ ≠ ∞ :=
    (hle.trans_lt (ENNReal.add_lt_top.2 ⟨hS.lt_top, ENNReal.coe_lt_top⟩)).ne
  have hae : ∀ᵐ θ ∂torusMeasure ι, ∑' i : ℕ × ℕ, ‖g i.1 i.2 θ * h i.1 i.2 θ‖ₑ < ∞ := by
    have hm (i : ℕ × ℕ) : AEMeasurable (fun θ ↦ ‖g i.1 i.2 θ * h i.1 i.2 θ‖ₑ) (torusMeasure ι) :=
      ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _)).eNorm
    refine ae_lt_top' (.tsum hm) ?_
    rw [lintegral_tsum hm]
    exact ((tsum_le_tsum fun i ↦ lintegral_eNorm_mul_le _ _).trans_lt hfin.lt_top).ne
  refine (iInf₂_le (fun n ↦ g (e n).1 (e n).2) (fun n ↦ h (e n).1 (e n).2)).trans ?_
  refine (iInf₂_le (fun n ↦ hg _ _) (fun n ↦ hh _ _)).trans ?_
  refine (iInf_le _ ?_).trans
    ((e.tsum_eq fun i : ℕ × ℕ ↦ ‖g i.1 i.2‖ₑ * ‖h i.1 i.2‖ₑ).trans_le hle)
  filter_upwards [hf, hae, ae_all_iff.2 hgh] with θ h1 h2 h3
  have h4 : Summable fun i : ℕ × ℕ ↦ g i.1 i.2 θ * h i.1 i.2 θ :=
    .of_norm (tsum_eNorm_ne_top_iff_summable_norm.1 h2.ne)
  have h5 := h4.hasSum.prod_fiberwise fun k ↦ h3 k
  rw [← h5.unique h1]
  exact (e.hasSum_iff (f := fun i : ℕ × ℕ ↦ g i.1 i.2 θ * h i.1 i.2 θ)).2 h4.hasSum

/-- The weak norm of `0` is `0`. -/
private theorem weakNorm_zero : weakNorm (0 : Torus ι → ℂ) = 0 := by
  have h := weakNorm_polyFun_le (ι := ι) 0
  have h0 : polyFun (0 : MvPolynomial ι ℂ) = (0 : Torus ι → ℂ) := by ext; simp [polyFun]
  rw [h0] at h
  simpa using h

/-- The weak norm satisfies the triangle inequality. -/
theorem weakNorm_add_le (f g : Torus ι → ℂ) : weakNorm (f + g) ≤ weakNorm f + weakNorm g := by
  let F : ℕ → Torus ι → ℂ := fun k ↦ if k = 0 then f else if k = 1 then g else 0
  have hF (k : ℕ) (hk : k ∉ Finset.range 2) : F k = 0 := by
    have := Finset.mem_range.not.1 hk
    simp only [F]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  refine (weakNorm_le_tsum (F := F) (.of_forall fun θ ↦ ?_)).trans_eq ?_
  · have h : HasSum (fun k ↦ F k θ) (∑ k ∈ Finset.range 2, F k θ) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by rw [hF k hk]; rfl
    simpa [Finset.sum_range_succ, F] using h
  · rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by rw [hF k hk, weakNorm_zero]]
    simp [Finset.sum_range_succ, F]

/-- One inequality of the homogeneity: multiply the first factors by `c`. -/
private theorem weakNorm_const_smul_le {c : ℂ} (hc : c ≠ 0) (f : Torus ι → ℂ) :
    weakNorm (c • f) ≤ ‖c‖ₑ * weakNorm f := by
  have h0 : ‖c‖ₑ ≠ 0 := by rwa [Ne, eNorm_eq_zero]
  rw [← ENNReal.div_le_iff' h0 (by finiteness)]
  refine le_iInf₂ fun g h ↦ le_iInf₂ fun hg hh ↦ le_iInf fun hf ↦ ?_
  rw [ENNReal.div_le_iff' h0 (by finiteness)]
  refine (iInf₂_le (fun j ↦ c • g j) h).trans ((iInf₂_le
    (fun j ↦ Submodule.smul_mem _ c (hg j)) hh).trans ((iInf_le _ ?_).trans_eq ?_))
  · filter_upwards [hf, ae_all_iff.2 fun j ↦ Lp.coeFn_smul c (g j)] with θ h1 h2
    refine (h1.mul_left c).congr_fun fun j ↦ ?_
    rw [h2, Pi.smul_apply, smul_eq_mul, mul_assoc]
  · simp_rw [eNorm_smul, mul_assoc]
    rw [ENNReal.tsum_mul_left]

/-- The weak norm is homogeneous. -/
theorem weakNorm_const_smul (c : ℂ) (f : Torus ι → ℂ) :
    weakNorm (c • f) = ‖c‖ₑ * weakNorm f := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, weakNorm_zero]
    simp
  refine le_antisymm (weakNorm_const_smul_le hc f) ?_
  have h := weakNorm_const_smul_le (inv_ne_zero hc) (c • f)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  calc ‖c‖ₑ * weakNorm f ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * weakNorm (c • f)) := by gcongr
    _ = ‖c * c⁻¹‖ₑ * weakNorm (c • f) := by rw [eNorm_mul, mul_assoc]
    _ = weakNorm (c • f) := by simp [hc]

/-- **Riesz step.** A linear functional on the polynomials that is bounded for the norm of `H²`
is `H_ψ` for some `ψ ∈ H²`. -/
private theorem exists_mem_hardySpace_hankelForm_eq (L : MvPolynomial ι ℂ →ₗ[ℂ] ℂ) (M : ℝ)
    (h : ∀ p, ‖L p‖ ≤ M * ‖polyLp 2 p‖) :
    ∃ ψ ∈ hardySpace ι 2, ∀ p, hankelForm ψ p = L p := by
  let V := LinearMap.range (polyLp (ι := ι) 2)
  let e := LinearEquiv.ofInjective (polyLp (ι := ι) 2) polyLp_injective
  let l : V →L[ℂ] ℂ := (L ∘ₗ e.symm.toLinearMap).mkContinuous M (by
    intro x
    obtain ⟨p, rfl⟩ := e.surjective x
    simpa [e] using h p)
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq V l
  refine ⟨rieszProjection ι ((InnerProductSpace.toDual ℂ _).symm g), rieszProjection_mem _,
    fun p ↦ ?_⟩
  rw [hankelForm_rieszProjection, hankelForm_eq_inner, InnerProductSpace.toDual_symm_apply]
  simpa [l, e] using hg (e p)

/-- **Hahn–Banach for a seminorm.** There is a linear functional bounded by the seminorm `N` that
takes the value `N p` at a given vector `p`. -/
private theorem exists_linearMap_norm_le_seminorm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (N : Seminorm ℂ V) (p : V) :
    ∃ L : V →ₗ[ℂ] ℂ, (∀ q, ‖L q‖ ≤ N q) ∧ L p = (N p : ℂ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, fun q ↦ by simp, by simp⟩
  let e := LinearEquiv.toSpanNonzeroSingleton ℂ V p hp
  let f : Module.Dual ℂ (Submodule.span ℂ {p}) := (N p : ℂ) • e.symm.toLinearMap
  obtain ⟨g, hg, hgN⟩ := Module.Dual.exists_extension_of_le_seminorm
    (Submodule.span ℂ {p}) f (p := N) (by
      intro x
      obtain ⟨c, rfl⟩ := e.surjective x
      have : ((e c : Submodule.span ℂ {p}) : V) = c • p := rfl
      rw [this, map_smul_eq_mul]
      simp [f, abs_of_nonneg (apply_nonneg N p), mul_comm])
  refine ⟨g, hgN, ?_⟩
  have h1 := hg (e 1)
  have h2 : ((e 1 : Submodule.span ℂ {p}) : V) = p := by
    change (1 : ℂ) • p = p
    simp
  rw [h2] at h1
  rw [h1]
  simp [f]

/-- The weak norm of a polynomial is finite. -/
private theorem weakNorm_polyFun_ne_top (p : MvPolynomial ι ℂ) : weakNorm (polyFun p) ≠ ∞ :=
  ne_top_of_le_ne_top (eLpNorm_polyFun_ne_top p 2) (weakNorm_polyFun_le p)

/-- The weak norm as a seminorm on the polynomials. -/
private def weakSeminorm (ι : Type*) : Seminorm ℂ (MvPolynomial ι ℂ) :=
  Seminorm.of (fun q ↦ (weakNorm (polyFun q)).toReal)
    (fun f g ↦ by
      have h1 : polyFun (f + g) = polyFun f + polyFun g := by ext; simp [polyFun]
      rw [h1, ← ENNReal.toReal_add (weakNorm_polyFun_ne_top f) (weakNorm_polyFun_ne_top g)]
      exact ENNReal.toReal_mono (by simp [weakNorm_polyFun_ne_top]) (weakNorm_add_le _ _))
    (fun c f ↦ by
      have h1 : polyFun (c • f) = c • polyFun f := by
        ext; simp [polyFun, MvPolynomial.smul_eval]
      rw [h1, weakNorm_const_smul]
      simp)

/-- The `H²` norm of a polynomial in `L^q`, as an element of `[0, ∞]`. -/
private theorem ofReal_norm_polyLp {q : ℝ≥0∞} [Fact (1 ≤ q)] (p : MvPolynomial ι ℂ) :
    ENNReal.ofReal ‖polyLp q p‖ = eLpNorm (polyFun p) q (torusMeasure ι) := by
  rw [ofReal_norm, eNorm_polyLp]

/-- By the Hahn–Banach theorem a Hankel form of norm at most `1` gives the weak norm of a given
polynomial. -/
theorem exists_hankelNorm_le_one_and_eq_weakNorm (p : MvPolynomial ι ℂ) :
    ∃ ψ ∈ hardySpace ι 2, hankelNorm ψ ≤ 1 ∧ ‖hankelForm ψ p‖ₑ = weakNorm (polyFun p) := by
  obtain ⟨L, hL, hLp⟩ := exists_linearMap_norm_le_seminorm (weakSeminorm ι) p
  have hN (q : MvPolynomial ι ℂ) : ENNReal.ofReal (weakSeminorm ι q) = weakNorm (polyFun q) :=
    ENNReal.ofReal_toReal (weakNorm_polyFun_ne_top q)
  have hL2 (q : MvPolynomial ι ℂ) : ‖L q‖ₑ ≤ weakNorm (polyFun q) := by
    rw [← ofReal_norm, ← hN]
    exact ENNReal.ofReal_le_ofReal (hL q)
  obtain ⟨ψ, hψ, hψL⟩ := exists_mem_hardySpace_hankelForm_eq L 1 fun q ↦ by
    rw [one_mul, ← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ofReal_norm_polyLp, ofReal_norm]
    exact (hL2 q).trans (weakNorm_polyFun_le q)
  refine ⟨ψ, hψ, hankelNorm_le_iff.2 fun f g ↦ ?_, ?_⟩
  · rw [hψL, one_mul]
    exact (hL2 _).trans (weakNorm_polyFun_mul_le f g)
  · rw [hψL, hLp, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (apply_nonneg (weakSeminorm ι) p), hN]

/-- The weak norm of a polynomial is at most `C ‖p‖₁`. -/
theorem weakNorm_polyFun_le_nehariConst_mul (p : MvPolynomial ι ℂ) :
    weakNorm (polyFun p) ≤ nehariConst ι * eLpNorm (polyFun p) 1 (torusMeasure ι) := by
  obtain ⟨ψ, hψ, h1, h2⟩ := exists_hankelNorm_le_one_and_eq_weakNorm p
  rw [← h2]
  refine (eNorm_hankelForm_le_symbolNorm ψ p).trans ?_
  gcongr
  exact (symbolNorm_le_nehariConst_mul hψ (h1.trans_lt ENNReal.one_lt_top).ne).trans
    (mul_le_of_le_one_right' h1)

/-- The infimum in the definition of `A` is attained. -/
theorem weakNorm_le_weakFactConst_mul {f : Lp ℂ 1 (torusMeasure ι)} (hf : f ∈ hardySpace ι 1) :
    weakNorm f ≤ weakFactConst ι * ‖f‖ₑ := by
  rcases eq_or_ne f 0 with rfl | h0
  · rw [weakNorm_congr (Lp.coeFn_zero ℂ 1 (torusMeasure ι)), weakNorm_zero]
    exact zero_le
  have hne : ‖f‖ₑ ≠ 0 := by rwa [Ne, eNorm_eq_zero]
  rw [← ENNReal.div_le_iff hne (by finiteness)]
  exact le_sInf fun A hA ↦ (ENNReal.div_le_iff hne (by finiteness)).2 (hA f hf)

/-- A series in `L¹` whose norms are summable converges almost everywhere to its sum. -/
private theorem ae_hasSum_of_hasSum_Lp_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {F : ℕ → Lp ℂ 1 μ} {f : Lp ℂ 1 μ} (hF : HasSum F f) (hsum : ∑' k, ‖F k‖ₑ ≠ ∞) :
    ∀ᵐ x ∂μ, HasSum (fun k ↦ F k x) (f x) := by
  have h1 : ∀ᵐ x ∂μ, ∑' k, ‖F k x‖ₑ < ∞ := by
    have hm (k : ℕ) : AEMeasurable (fun x ↦ ‖F k x‖ₑ) μ := (Lp.aestronglyMeasurable _).eNorm
    refine ae_lt_top' (.tsum hm) ?_
    rw [lintegral_tsum hm]
    simp_rw [← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable _), ← Lp.eNorm_def]
    exact hsum
  obtain ⟨ns, hns, h2⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hF.tendsto_sum_nat).exists_seq_tendsto_ae
  have h3 : ∀ᵐ x ∂μ, ∀ n, (∑ k ∈ Finset.range n, F k : Lp ℂ 1 μ) x =
      ∑ k ∈ Finset.range n, F k x :=
    ae_all_iff.2 fun n ↦ Lp.coeFn_fun_finsetSum _ _
  filter_upwards [h1, h2, h3] with x h1 h2 h3
  have h4 : Summable fun k ↦ F k x := .of_norm (tsum_eNorm_ne_top_iff_summable_norm.1 h1.ne)
  simp_rw [h3] at h2
  rw [← tendsto_nhds_unique (h4.hasSum.tendsto_sum_nat.comp hns.tendsto_atTop) h2]
  exact h4.hasSum

/-- A function of `H¹` is the sum of a series of polynomials, convergent in `L¹`, with sum of the
norms at most `‖f‖₁ + ε`. -/
private theorem exists_hasSum_polyLp {f : Lp ℂ 1 (torusMeasure ι)} (hf : f ∈ hardySpace ι 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ r : ℕ → MvPolynomial ι ℂ, HasSum (fun k ↦ polyLp 1 (r k)) f ∧
      ∑' k, ‖polyLp 1 (r k)‖ₑ ≤ ENNReal.ofReal (‖f‖ + ε) := by
  choose p hp using fun k : ℕ ↦ exists_norm_sub_polyLp_lt hf
    (show 0 < ε / 4 * (1 / 2) ^ k by positivity)
  let r : ℕ → MvPolynomial ι ℂ := fun k ↦ Nat.casesOn k (p 0) fun k ↦ p (k + 1) - p k
  have hr (n : ℕ) : ∑ k ∈ Finset.range (n + 1), r k = p n := by
    induction n with
    | zero => simp [r]
    | succ n ih => rw [Finset.sum_range_succ, ih]; simp [r]
  let b : ℕ → ℝ := fun k ↦ Nat.casesOn k (‖f‖ + ε / 4) fun k ↦ ε / 4 * (3 / 2) * (1 / 2) ^ k
  have hb (k : ℕ) : ‖polyLp 1 (r k)‖ ≤ b k := by
    cases k with
    | zero =>
      have h1 := hp 0
      have h2 := norm_le_insert f (polyLp 1 (p 0))
      simp only [r, b]
      rw [pow_zero, mul_one] at h1
      exact h2.trans (add_le_add_right h1.le _)
    | succ k =>
      have h1 := hp k
      have h2 := hp (k + 1)
      have h3 : polyLp 1 (r (k + 1)) = (f - polyLp 1 (p k)) - (f - polyLp 1 (p (k + 1))) := by
        simp only [r, map_sub]
        abel
      rw [h3]
      refine (norm_sub_le _ _).trans ?_
      simp only [b]
      rw [pow_succ] at h2
      linarith
  have hbs : HasSum b (‖f‖ + ε) := by
    rw [← hasSum_nat_add_iff' 1]
    have h1 := (hasSum_geometric_two).mul_left (ε / 4 * (3 / 2))
    convert h1 using 1
    simp [b]
    ring
  have hbn (k : ℕ) : 0 ≤ b k := (norm_nonneg _).trans (hb k)
  have hsum : Summable fun k ↦ ‖polyLp (ι := ι) 1 (r k)‖ :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb hbs.summable
  refine ⟨r, (hsum.of_norm.hasSum_iff_tendsto_nat).2
    ((Filter.tendsto_add_atTop_iff_nat 1).1 ?_), ?_⟩
  · have h1 (n : ℕ) : ∑ k ∈ Finset.range (n + 1), polyLp (ι := ι) 1 (r k) = polyLp 1 (p n) := by
      rw [← map_sum, hr]
    simp_rw [h1]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [norm_sub_rev _ f]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hp n).le) ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul (ε / 4)
  · simp_rw [← ofReal_norm]
    rw [← hbs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg hbn hbs.summable]
    exact tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (hb k)

/-- A bound for the weak norm of the polynomials holds in `H¹`. -/
theorem weakFactConst_le_of_forall_polyFun {A : ℝ≥0∞}
    (h : ∀ p : MvPolynomial ι ℂ,
      weakNorm (polyFun p) ≤ A * eLpNorm (polyFun p) 1 (torusMeasure ι)) :
    weakFactConst ι ≤ A := by
  rcases eq_or_ne A ∞ with rfl | hA
  · exact le_top
  refine sInf_le fun f hf ↦ ?_
  have key (ε : ℝ) (hε : 0 < ε) : weakNorm f ≤ A * ENNReal.ofReal (‖f‖ + ε) := by
    obtain ⟨r, hr, hS⟩ := exists_hasSum_polyLp hf hε
    have hae : ∀ᵐ θ ∂torusMeasure ι, HasSum (fun k ↦ polyFun (r k) θ) (f θ) := by
      filter_upwards [ae_hasSum_of_hasSum_Lp_one hr (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS),
        ae_all_iff.2 fun k ↦ coeFn_polyLp (q := 1) (r k)] with θ h1 h2
      simpa only [h2] using h1
    calc weakNorm f ≤ ∑' k, weakNorm (polyFun (r k)) := weakNorm_le_tsum hae
      _ ≤ ∑' k, A * ‖polyLp 1 (r k)‖ₑ := tsum_le_tsum fun k ↦ by
          rw [eNorm_polyLp]
          exact h _
      _ ≤ _ := by rw [ENNReal.tsum_mul_left]; gcongr
  have hlim : Filter.Tendsto (fun ε : ℝ ↦ A * ENNReal.ofReal (‖f‖ + ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (A * ‖f‖ₑ)) := by
    rw [← ofReal_norm]
    refine ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal ?_) (.inr hA)
    have : Continuous fun ε : ℝ ↦ ‖f‖ + ε := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ε hε using key ε hε)

/-- **`A_d = C_d`**: the constant of weak factorization is the constant in Nehari's theorem. -/
theorem weakFactConst_eq_nehariConst : weakFactConst ι = nehariConst ι := by
  refine le_antisymm (weakFactConst_le_of_forall_polyFun weakNorm_polyFun_le_nehariConst_mul) ?_
  refine nehariConst_le_iff.2 fun ψ hψ _ ↦ (symbolNorm_le_iff hψ).2 fun p ↦ ?_
  refine (eNorm_hankelForm_le_weakNorm ψ p).trans ?_
  have h1 := weakNorm_le_weakFactConst_mul (polyLp_mem_hardySpace (q := 1) p)
  rw [weakNorm_congr (coeFn_polyLp p), eNorm_polyLp] at h1
  calc _ ≤ hankelNorm ψ * (weakFactConst ι * eLpNorm (polyFun p) 1 (torusMeasure ι)) := by gcongr
    _ = _ := by ring

/-- **Uniform boundedness on a closed set stable under sums and multiples.** A family of
continuous linear functionals that is bounded at each point of such a set is uniformly bounded
there. -/
private theorem exists_forall_norm_apply_le_mul {F S : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (X : Set F) (h0 : (0 : F) ∈ X)
    (hadd : ∀ x ∈ X, ∀ y ∈ X, x + y ∈ X) (hsmul : ∀ (c : ℂ), ∀ x ∈ X, c • x ∈ X)
    (hX : IsClosed X) (T : S → F →ₗ[ℂ] ℂ) (hT : ∀ s, Continuous (T s))
    (h : ∀ x ∈ X, ∃ C, ∀ s, ‖T s x‖ ≤ C) :
    ∃ K, 0 ≤ K ∧ ∀ s, ∀ x ∈ X, ‖T s x‖ ≤ K * ‖x‖ := by
  let Y : Submodule ℂ F :=
    ⟨⟨⟨X, fun {a b} ha hb ↦ hadd a ha b hb⟩, h0⟩, fun c x hx ↦ hsmul c x hx⟩
  have hY : IsClosed (Y : Set F) := hX
  have : CompleteSpace Y := hY.completeSpace_coe
  obtain ⟨K, hK⟩ := banach_steinhaus
    (g := fun s ↦ (⟨T s, hT s⟩ : F →L[ℂ] ℂ).comp Y.subtypeL) fun x ↦ h x x.property
  exact ⟨max K 0, le_max_right _ _, fun s x hx ↦
    ContinuousLinearMap.le_of_opNorm_le _ ((hK s).trans (le_max_left _ _)) (⟨x, hx⟩ : Y)⟩

/-- Uniform boundedness for the bounded bilinear forms that satisfy given linear relations. -/
private theorem exists_forall_norm_bilin_le_mul {H S I : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (x y x' y' : I → H) (u v : S → H)
    (h : ∀ B : H →L[ℂ] H →L[ℂ] ℂ, (∀ i, B (x i) (y i) = B (x' i) (y' i)) →
      ∃ C, ∀ s, ‖B (u s) (v s)‖ ≤ C) :
    ∃ K, 0 ≤ K ∧ ∀ s, ∀ B : H →L[ℂ] H →L[ℂ] ℂ, (∀ i, B (x i) (y i) = B (x' i) (y' i)) →
      ‖B (u s) (v s)‖ ≤ K * ‖B‖ := by
  have hcont (x y : H) : Continuous fun B : H →L[ℂ] H →L[ℂ] ℂ ↦ B x y := by fun_prop
  have hXc : IsClosed {B : H →L[ℂ] H →L[ℂ] ℂ | ∀ i, B (x i) (y i) = B (x' i) (y' i)} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (hcont _ _) (hcont _ _)
  let T (s : S) : (H →L[ℂ] H →L[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun B ↦ B (u s) (v s)
      map_add' := fun A B ↦ rfl
      map_smul' := fun c B ↦ rfl }
  exact exists_forall_norm_apply_le_mul
    {B : H →L[ℂ] H →L[ℂ] ℂ | ∀ i, B (x i) (y i) = B (x' i) (y' i)}
    (fun i ↦ rfl)
    (fun A hA B hB i ↦ by simpa using congrArg₂ (· + ·) (hA i) (hB i))
    (fun c B hB i ↦ by simpa using congrArg (c * ·) (hB i)) hXc T (fun s ↦ hcont _ _) h

/-- A bounded bilinear form on `L² × L²` of Hankel type gives, on the polynomials `p` with
`‖p‖₁ ≤ 1`, uniformly bounded values `B(p, 1)`, if every bounded Hankel form has a bounded
symbol. -/
private theorem exists_forall_norm_bilin_polyLp_le
    (h : ∀ ψ ∈ hardySpace ι 2, hankelNorm ψ ≠ ∞ → symbolNorm ψ ≠ ∞)
    (B : Lp ℂ 2 (torusMeasure ι) →L[ℂ] Lp ℂ 2 (torusMeasure ι) →L[ℂ] ℂ)
    (hB : ∀ f g, B (polyLp 2 f) (polyLp 2 g) = B (polyLp 2 (f * g)) (polyLp 2 1)) :
    ∃ C, ∀ p : {p : MvPolynomial ι ℂ // eLpNorm (polyFun p) 1 (torusMeasure ι) ≤ 1},
      ‖B (polyLp 2 p.val) (polyLp 2 1)‖ ≤ C := by
  have h1 : ‖(polyLp 2 1 : Lp ℂ 2 (torusMeasure ι))‖ ≤ 1 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ofReal_norm_polyLp,
      eLpNorm_polyFun_one _ two_ne_zero, ENNReal.ofReal_one]
  obtain ⟨ψ, hψ, hψB⟩ := exists_mem_hardySpace_hankelForm_eq
    ((B.flip (polyLp 2 1)).toLinearMap ∘ₗ polyLp 2) ‖B‖ fun p ↦
      (B.le_opNorm₂ (polyLp 2 p) (polyLp 2 1)).trans (mul_le_of_le_one_right (by positivity) h1)
  replace hψB (p) : hankelForm ψ p = B (polyLp 2 p) (polyLp 2 1) := hψB p
  have hb : hankelNorm ψ ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ‖B‖))
      (hankelNorm_le_iff.2 fun f g ↦ ?_)
    rw [hψB, ← hB, ← ofReal_norm, ← ofReal_norm_polyLp, ← ofReal_norm_polyLp,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg B), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (B.le_opNorm₂ (polyLp 2 f) (polyLp 2 g))
  refine ⟨(symbolNorm ψ).toReal, fun p ↦ ?_⟩
  rw [← hψB, ← toReal_eNorm]
  refine ENNReal.toReal_mono (h ψ hψ hb) ((eNorm_hankelForm_le_symbolNorm ψ p.val).trans ?_)
  exact mul_le_of_le_one_right' p.property

/-- A bounded Hankel form as a bounded bilinear form on the whole of `L² × L²`. -/
private theorem exists_bilin_of_hankelNorm_ne_top {ψ : Lp ℂ 2 (torusMeasure ι)}
    (hb : hankelNorm ψ ≠ ∞) :
    ∃ B : Lp ℂ 2 (torusMeasure ι) →L[ℂ] Lp ℂ 2 (torusMeasure ι) →L[ℂ] ℂ,
      ‖B‖ ≤ (hankelNorm ψ).toReal ∧
        ∀ f g, B (polyLp 2 f) (polyLp 2 g) = hankelForm ψ (f * g) := by
  obtain ⟨B₀, hB₀, hB₀M⟩ := (hankelNorm_le_ofReal_iff (ψ := ψ) (M := (hankelNorm ψ).toReal)
    ENNReal.toReal_nonneg).1 (by rw [ENNReal.ofReal_toReal hb])
  let Q := (hardySpace ι 2).orthogonalProjectionOnto
  let B := LinearMap.mkContinuous₂ (B₀.compl₁₂ Q.toLinearMap Q.toLinearMap)
    (hankelNorm ψ).toReal fun x y ↦ by
      refine (hB₀M (Q x) (Q y)).trans ?_
      rw [← mul_assoc]
      gcongr
      · exact (hardySpace ι 2).norm_orthogonalProjectionOnto_apply_le x
      · exact (hardySpace ι 2).norm_orthogonalProjectionOnto_apply_le y
  have hQ (f : MvPolynomial ι ℂ) : Q (polyLp 2 f) = ⟨polyLp 2 f, polyLp_mem_hardySpace f⟩ :=
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨polyLp 2 f, polyLp_mem_hardySpace f⟩ : hardySpace ι 2)
  refine ⟨B, LinearMap.mkContinuous₂_norm_le _ ENNReal.toReal_nonneg _, fun f g ↦ ?_⟩
  change B₀ (Q (polyLp 2 f)) (Q (polyLp 2 g)) = _
  rw [hQ, hQ, hB₀]

/-- If every bounded Hankel form has a bounded symbol, there is a constant. -/
theorem nehariConst_ne_top_of_forall
    (h : ∀ ψ ∈ hardySpace ι 2, hankelNorm ψ ≠ ∞ → symbolNorm ψ ≠ ∞) : nehariConst ι ≠ ∞ := by
  obtain ⟨K, hK0, hK⟩ := exists_forall_norm_bilin_le_mul
    (x := fun i : MvPolynomial ι ℂ × MvPolynomial ι ℂ ↦
      (polyLp 2 i.1 : Lp ℂ 2 (torusMeasure ι)))
    (fun i ↦ polyLp 2 i.2) (fun i ↦ polyLp 2 (i.1 * i.2)) (fun _ ↦ polyLp 2 1)
    (fun p : {p : MvPolynomial ι ℂ // eLpNorm (polyFun p) 1 (torusMeasure ι) ≤ 1} ↦
      polyLp 2 p.val)
    (fun _ ↦ polyLp 2 1)
    fun B hB ↦ exists_forall_norm_bilin_polyLp_le h B fun f g ↦ hB (f, g)
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K))
    (nehariConst_le_iff.2 fun ψ hψ hb ↦ ?_)
  obtain ⟨B, hBn, hBP⟩ := exists_bilin_of_hankelNorm_ne_top hb
  rw [symbolNorm_le_iff hψ]
  intro p
  rcases eq_or_ne p 0 with rfl | hp
  · simp [hankelForm, polyFun]
  have hpos : 0 < ‖(polyLp 1 p : Lp ℂ 1 (torusMeasure ι))‖ :=
    norm_pos_iff.2 fun h0 ↦ hp (polyLp_injective (q := 1) (by simpa using h0))
  set c : ℂ := ((‖(polyLp 1 p : Lp ℂ 1 (torusMeasure ι))‖⁻¹ : ℝ) : ℂ) with hcdef
  have hc : eLpNorm (polyFun (c • p)) 1 (torusMeasure ι) ≤ 1 := by
    rw [← eNorm_polyLp, map_smul, ← ofReal_norm, norm_smul, hcdef, Complex.norm_real, norm_inv,
      norm_norm, inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]
  have h1 := (hK ⟨c • p, hc⟩ B fun i ↦ by rw [hBP, hBP, mul_one]).trans
    (mul_le_mul_of_nonneg_left hBn hK0)
  rw [hBP, mul_one, hankelForm_smul, hcdef, norm_mul, Complex.norm_real, norm_inv, norm_norm,
    inv_mul_le_iff₀ hpos] at h1
  rw [← ENNReal.ofReal_toReal hb, ← ofReal_norm_polyLp, ← ofReal_norm, ← ENNReal.ofReal_mul hK0,
    ← ENNReal.ofReal_mul (mul_nonneg hK0 ENNReal.toReal_nonneg)]
  exact ENNReal.ofReal_le_ofReal (h1.trans_eq (mul_comm _ _))

/-- The functional `f ↦ ∫ f conj r` on `H¹`, for a polynomial `r`. -/
private theorem exists_clm_integral_mul_conj (r : MvPolynomial ι ℂ) :
    ∃ T : hardySpace ι 1 →L[ℂ] ℂ, ∀ f : hardySpace ι 1,
      T f = ∫ θ, (f : Lp ℂ 1 (torusMeasure ι)) θ * conj (polyFun r θ) ∂torusMeasure ι := by
  obtain ⟨C, hC⟩ := exists_norm_polyFun_le r
  have hint (f : Lp ℂ 1 (torusMeasure ι)) :
      Integrable (fun θ ↦ f θ * conj (polyFun r θ)) (torusMeasure ι) :=
    (L1.integrable_coeFn f).mul_bdd (c := C)
      (Complex.continuous_conj.measurable.comp (measurable_polyFun r)).aestronglyMeasurable
      (.of_forall fun θ ↦ by simpa using hC θ)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ θ, (f : Lp ℂ 1 (torusMeasure ι)) θ * conj (polyFun r θ) ∂torusMeasure ι
      map_add' := fun f g ↦ by
        rw [← integral_add (hint _) (hint _)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (f : Lp ℂ 1 (torusMeasure ι)) g] with θ hθ
        simp only [Submodule.coe_add, hθ, Pi.add_apply]
        ring
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (f : Lp ℂ 1 (torusMeasure ι))] with θ hθ
        simp only [Submodule.coe_smul, hθ, Pi.smul_apply, smul_eq_mul]
        ring } C fun f ↦ ?_, fun f ↦ rfl⟩
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← Submodule.norm_coe, L1.norm_eq_integral_norm, ← integral_const_mul]
  refine integral_mono (hint _).norm ((L1.integrable_coeFn _).norm.const_mul _) fun θ ↦ ?_
  rw [norm_mul, mul_comm]
  gcongr
  simpa using hC θ

/-- If every function of `H¹` has a weak factorization, every bounded form has a bounded symbol. -/
theorem symbolNorm_ne_top_of_forall_weakNorm_ne_top
    (h : ∀ f ∈ hardySpace ι 1, weakNorm f ≠ ∞) {ψ : Lp ℂ 2 (torusMeasure ι)}
    (hψ : ψ ∈ hardySpace ι 2) (hb : hankelNorm ψ ≠ ∞) : symbolNorm ψ ≠ ∞ := by
  let R := {r : MvPolynomial ι ℂ // hankelNorm (polyLp 2 r) ≤ hankelNorm ψ}
  choose T hT using fun r : R ↦ exists_clm_integral_mul_conj r.val
  obtain ⟨K, hK⟩ := banach_steinhaus (g := T) fun f ↦ by
    refine ⟨(hankelNorm ψ * weakNorm (f : Lp ℂ 1 (torusMeasure ι))).toReal, fun r ↦ ?_⟩
    have := (eNorm_integral_mul_conj_polyFun_le_weakNorm r.val (f : Lp ℂ 1 (torusMeasure ι))).trans
      (mul_le_mul_left r.property _)
    rw [← toReal_eNorm, hT]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hb (h _ f.property)) this
  refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := K))
    ((symbolNorm_le_iff hψ).2 fun p ↦ ?_)
  rw [← ofReal_norm_polyLp, ← ofReal_norm, ← ENNReal.ofReal_mul' (norm_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨r, hr, hrp⟩ := exists_poly_hankelNorm_le_and_norm_sub_lt ψ p hε
  have h1 : hankelForm (polyLp 2 r) p = T ⟨r, hr⟩ ⟨polyLp 1 p, polyLp_mem_hardySpace p⟩ := by
    rw [hT]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_polyLp (q := 2) r, coeFn_polyLp (q := 1) p] with θ h h'
    rw [h, h']
  have h2 := (T ⟨r, hr⟩).le_of_opNorm_le (hK ⟨r, hr⟩) ⟨polyLp 1 p, polyLp_mem_hardySpace p⟩
  rw [← h1] at h2
  exact (norm_le_insert (hankelForm (polyLp 2 r) p) _).trans (add_le_add h2 hrp.le)

/-- **Nehari's theorem rephrased.** Every bounded Hankel form has a bounded symbol, if and only if
`C < ∞`, if and only if `A < ∞`, if and only if every function of `H¹` has a weak factorization. -/
theorem nehari_tfae : List.TFAE [
    ∀ ψ ∈ hardySpace ι 2, hankelNorm ψ ≠ ∞ →
      ∃ φ, rieszProjection ι φ = ψ ∧ eLpNorm φ ∞ (torusMeasure ι) ≠ ∞,
    nehariConst ι ≠ ∞,
    weakFactConst ι ≠ ∞,
    ∀ f ∈ hardySpace ι 1, weakNorm f ≠ ∞] := by
  tfae_have 1 → 2 := fun h ↦ nehariConst_ne_top_of_forall fun ψ hψ hb ↦
    symbolNorm_ne_top_iff.2 (h ψ hψ hb)
  tfae_have 2 → 3 := fun h ↦ by rwa [weakFactConst_eq_nehariConst]
  tfae_have 3 → 4 := fun h f hf ↦ ne_top_of_le_ne_top (ENNReal.mul_ne_top h (by finiteness))
    (weakNorm_le_weakFactConst_mul hf)
  tfae_have 4 → 1 := fun h ψ hψ hb ↦ symbolNorm_ne_top_iff.1
    (symbolNorm_ne_top_of_forall_weakNorm_ne_top h hψ hb)
  tfae_finish

end Nehari
