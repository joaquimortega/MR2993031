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

/-- The factorization `f · g` bounds the weak norm of a product of polynomials. -/
theorem weakNorm_polyFun_mul_le (f g : MvPolynomial ι ℂ) :
    weakNorm (polyFun (f * g)) ≤
      eLpNorm (polyFun f) 2 (torusMeasure ι) * eLpNorm (polyFun g) 2 (torusMeasure ι) := by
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
  have hae : ∀ᵐ θ ∂torusMeasure ι, Summable fun i : ℕ × ℕ ↦ ‖g i.1 i.2 θ * h i.1 i.2 θ‖ := by
    refine summable_norm_of_tsum_eLpNorm_ne_top le_rfl
      (ne_top_of_le_ne_top hfin (tsum_le_tsum fun i ↦ ?_))
    rw [eLpNorm_one_eq_lintegral_eNorm (f := fun θ ↦ g i.1 i.2 θ * h i.1 i.2 θ)
      ((Lp.aestronglyMeasurable _).mul (Lp.aestronglyMeasurable _))]
    exact lintegral_eNorm_mul_le _ _
  refine (iInf₂_le (fun n ↦ g (e n).1 (e n).2) (fun n ↦ h (e n).1 (e n).2)).trans ?_
  refine (iInf₂_le (fun n ↦ hg _ _) (fun n ↦ hh _ _)).trans ?_
  refine (iInf_le _ ?_).trans
    ((e.tsum_eq fun i : ℕ × ℕ ↦ ‖g i.1 i.2‖ₑ * ‖h i.1 i.2‖ₑ).trans_le hle)
  filter_upwards [hf, hae, ae_all_iff.2 hgh] with θ h1 h2 h3
  have h4 : Summable fun i : ℕ × ℕ ↦ g i.1 i.2 θ * h i.1 i.2 θ := .of_norm h2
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

/-- A function of `H¹` is the sum of a series of polynomials, convergent in `L¹`, with sum of the
norms at most `‖f‖₁ + ε`. -/
private theorem exists_hasSum_polyLp {f : Lp ℂ 1 (torusMeasure ι)} (hf : f ∈ hardySpace ι 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ r : ℕ → MvPolynomial ι ℂ, HasSum (fun k ↦ polyLp 1 (r k)) f ∧
      ∑' k, ‖polyLp 1 (r k)‖ₑ ≤ ENNReal.ofReal (‖f‖ + ε) := by
  rw [hardySpace_eq] at hf
  obtain ⟨v, hv, hvr, hv0, hvn⟩ := controlled_sum_of_mem_closure
    (s := (LinearMap.range (polyLp (ι := ι) 1)).toAddSubgroup) hf
    (b := fun k ↦ ε / 2 * (1 / 2) ^ k) fun k ↦ by positivity
  choose r hr using hvr
  obtain rfl : (fun k ↦ polyLp 1 (r k)) = v := funext hr
  let b : ℕ → ℝ := fun k ↦ (if k = 0 then ‖f‖ else 0) + ε / 2 * (1 / 2) ^ k
  have hb (k : ℕ) : ‖polyLp 1 (r k)‖ ≤ b k := by
    rcases k.eq_zero_or_pos with rfl | hk
    · rw [norm_neg_add, pow_zero] at hv0
      simp only [b, ite_true, pow_zero]
      exact (norm_le_insert' _ f).trans (by gcongr)
    · simpa [b, hk.ne'] using (hvn k hk).le
  have hbs : HasSum b (‖f‖ + ε) := by
    have h := (hasSum_ite_eq 0 ‖f‖).add (hasSum_geometric_two.mul_left (ε / 2))
    rwa [div_mul_cancel₀ ε two_ne_zero] at h
  have hsum : Summable fun k ↦ polyLp (ι := ι) 1 (r k) := .of_norm_bounded hbs.summable hb
  refine ⟨r, (hsum.hasSum_iff_tendsto_nat).2 ((Filter.tendsto_add_atTop_iff_nat 1).1 hv), ?_⟩
  simp_rw [← ofReal_norm]
  rw [← hbs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun k ↦ (norm_nonneg _).trans (hb k)) hbs.summable]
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
      filter_upwards [Lp.hasSum_coeFn_tsum (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hS),
        ae_all_iff.2 fun k ↦ coeFn_polyLp (q := 1) (r k)] with θ h1 h2
      rw [hr.tsum_eq] at h1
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

/-- **Uniform boundedness on a closed subspace.** A family of continuous linear functionals that is
bounded at each point of a closed subspace is uniformly bounded there. -/
private theorem exists_forall_norm_apply_le_mul {F S : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (Y : Submodule ℂ F) (hY : IsClosed (Y : Set F))
    (T : S → F →ₗ[ℂ] ℂ) (hT : ∀ s, Continuous (T s)) (h : ∀ x ∈ Y, ∃ C, ∀ s, ‖T s x‖ ≤ C) :
    ∃ K, 0 ≤ K ∧ ∀ s, ∀ x ∈ Y, ‖T s x‖ ≤ K * ‖x‖ := by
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
  let Y : Submodule ℂ (H →L[ℂ] H →L[ℂ] ℂ) :=
    { carrier := {B | ∀ i, B (x i) (y i) = B (x' i) (y' i)}
      zero_mem' := fun i ↦ rfl
      add_mem' := fun hA hB i ↦ by simpa using congrArg₂ (· + ·) (hA i) (hB i)
      smul_mem' := fun c B hB i ↦ by simpa using congrArg (c * ·) (hB i) }
  have hY : IsClosed (Y : Set (H →L[ℂ] H →L[ℂ] ℂ)) := by
    change IsClosed {B : H →L[ℂ] H →L[ℂ] ℂ | ∀ i, B (x i) (y i) = B (x' i) (y' i)}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (hcont _ _) (hcont _ _)
  let T (s : S) : (H →L[ℂ] H →L[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun B ↦ B (u s) (v s)
      map_add' := fun A B ↦ rfl
      map_smul' := fun c B ↦ rfl }
  exact exists_forall_norm_apply_le_mul Y hY T (fun s ↦ hcont _ _) fun B hB ↦ h B hB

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
  have hr : MemLp (fun θ ↦ conj (polyFun r θ)) ∞ (torusMeasure ι) := (memLp_polyFun r ∞).star
  refine ⟨((ContinuousLinearMap.mul ℂ ℂ).lpPairing (torusMeasure ι) ∞ 1 hr.toLp).comp
    (hardySpace ι 1).subtypeL, fun f ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.lpPairing_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hr.coeFn_toLp] with θ hθ
  rw [hθ, ContinuousLinearMap.mul_apply', mul_comm, Submodule.subtypeL_apply]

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
