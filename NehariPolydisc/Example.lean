/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import NehariPolydisc.Symbol

/-!
# The example

The Schur test, and the Hankel form of the polynomial `f = ∏ (z_{2j-1} + z_{2j})`: the norm of the
form is `2^{m/2}`, where `m` is the number of factors, and `‖f‖₁ = (4/π)^m`, `H_ψ(f) = 2^m`. The
variables are given by an embedding `e` of `Fin m × Fin 2` in `ι`, so the result can be used for
every number of variables.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Nehari

variable {ι : Type*}

/-- **The Schur test** for a finite matrix with nonnegative entries. -/
theorem schur_test {A B : Type*} (s : Finset A) (t : Finset B) {K : A → B → ℝ} {u : A → ℝ}
    {v : B → ℝ} {M : ℝ} (hK : ∀ a ∈ s, ∀ b ∈ t, 0 ≤ K a b) (hu : ∀ a ∈ s, 0 < u a)
    (hv : ∀ b ∈ t, 0 < v b) (h₁ : ∀ a ∈ s, ∑ b ∈ t, K a b * v b ≤ M * u a)
    (h₂ : ∀ b ∈ t, ∑ a ∈ s, K a b * u a ≤ M * v b) (x : A → ℂ) (y : B → ℂ) :
    ‖∑ a ∈ s, ∑ b ∈ t, x a * y b * K a b‖ ≤
      M * (√(∑ a ∈ s, ‖x a‖ ^ 2) * √(∑ b ∈ t, ‖y b‖ ^ 2)) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · simp
  have hM : 0 ≤ M := by
    refine nonneg_of_mul_nonneg_left (le_trans ?_ (h₁ a₀ ha₀)) (hu a₀ ha₀)
    exact Finset.sum_nonneg fun b hb ↦ mul_nonneg (hK _ ha₀ _ hb) (hv b hb).le
  have hP : ∑ p ∈ s ×ˢ t, (√(K p.1 p.2 * (v p.2 / u p.1)) * ‖x p.1‖) ^ 2 ≤
      M * ∑ a ∈ s, ‖x a‖ ^ 2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha ↦ ?_
    calc _ = ‖x a‖ ^ 2 / u a * ∑ b ∈ t, K a b * v b := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have := hK a ha b hb; have := hu a ha; have := hv b hb
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ ‖x a‖ ^ 2 / u a * (M * u a) := by
          have := hu a ha
          gcongr; exact h₁ a ha
      _ = _ := by have := (hu a ha).ne'; field_simp
  have hQ : ∑ p ∈ s ×ˢ t, (√(K p.1 p.2 * (u p.1 / v p.2)) * ‖y p.2‖) ^ 2 ≤
      M * ∑ b ∈ t, ‖y b‖ ^ 2 := by
    rw [Finset.sum_product_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb ↦ ?_
    calc _ = ‖y b‖ ^ 2 / v b * ∑ a ∈ s, K a b * u a := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have := hK a ha b hb; have := hu a ha; have := hv b hb
          rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      _ ≤ ‖y b‖ ^ 2 / v b * (M * v b) := by
          have := hv b hb
          gcongr; exact h₂ b hb
      _ = _ := by have := (hv b hb).ne'; field_simp
  calc _ ≤ ∑ a ∈ s, ∑ b ∈ t, ‖x a * y b * K a b‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ ↦ norm_sum_le _ _)
    _ = ∑ p ∈ s ×ˢ t, (√(K p.1 p.2 * (v p.2 / u p.1)) * ‖x p.1‖) *
          (√(K p.1 p.2 * (u p.1 / v p.2)) * ‖y p.2‖) := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun a ha ↦ Finset.sum_congr rfl fun b hb ↦ ?_
        have h1 := hK a ha b hb; have h2 := hu a ha; have h3 := hv b hb
        have : √(K a b * (v b / u a)) * √(K a b * (u a / v b)) = K a b := by
          rw [← Real.sqrt_mul (by positivity)]
          have : K a b * (v b / u a) * (K a b * (u a / v b)) = K a b ^ 2 := by field_simp
          rw [this, Real.sqrt_sq h1]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1]
        nth_rewrite 1 [← this]; ring
    _ ≤ √(M * ∑ a ∈ s, ‖x a‖ ^ 2) * √(M * ∑ b ∈ t, ‖y b‖ ^ 2) :=
        (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (by gcongr)
    _ = _ := by
        rw [Real.sqrt_mul hM, Real.sqrt_mul hM]
        linear_combination (√(∑ a ∈ s, ‖x a‖ ^ 2) * √(∑ b ∈ t, ‖y b‖ ^ 2)) *
          Real.mul_self_sqrt hM

variable {m : ℕ} (e : Fin m × Fin 2 ↪ ι)

/-- The product of the `m` factors `z_{e(j,0)} + z_{e(j,1)}`. -/
def pairPoly : MvPolynomial ι ℂ :=
  ∏ j, (MvPolynomial.X (e (j, 0)) + MvPolynomial.X (e (j, 1)))

/-- The multi-indices of the monomials of `pairPoly`: one variable of each pair. This is the set `I`
of the paper. -/
def pairExp (s : Fin m → Fin 2) : ι →₀ ℕ :=
  ∑ j, Finsupp.single (e (j, s j)) 1

/-- The multi-index of the choice `s` has exponent `1` at the chosen variable of each pair. -/
private theorem pairExp_apply (s : Fin m → Fin 2) (j : Fin m) (b : Fin 2) :
    pairExp e s (e (j, b)) = if s j = b then 1 else 0 := by
  classical
  simp only [pairExp, Finset.sum_apply', Finsupp.single_apply,
    e.injective.eq_iff, Prod.mk.injEq]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [hi]
  · simp

/-- The multi-index of a choice does not involve the other variables. -/
private theorem pairExp_apply_of_notMem (s : Fin m → Fin 2) {i : ι} (hi : i ∉ Set.range e) :
    pairExp e s i = 0 := by
  classical
  simp only [pairExp, Finset.sum_apply', Finsupp.single_apply]
  exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hi ⟨_, h⟩

/-- Different choices of one variable in each pair give different multi-indices. -/
theorem pairExp_injective : Function.Injective (pairExp e) := by
  intro s s' h
  ext1 j
  have := congrArg (fun α : ι →₀ ℕ ↦ α (e (j, s j))) h
  simp only [pairExp_apply] at this
  by_contra hne
  simp [Ne.symm hne] at this

/-- The expansion of the product: the sum of the monomials of the set `I`. -/
theorem pairPoly_eq_sum : pairPoly e = ∑ s, MvPolynomial.monomial (pairExp e s) 1 := by
  classical
  have h : ∀ j, (MvPolynomial.X (e (j, 0)) + MvPolynomial.X (e (j, 1)) : MvPolynomial ι ℂ) =
      ∑ b : Fin 2, MvPolynomial.X (e (j, b)) := fun j ↦ by rw [Fin.sum_univ_two]
  simp only [pairPoly, h, Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [MvPolynomial.X, pairExp]
  rw [MvPolynomial.monomial_sum_one]

/-- The coefficients `ρ_n` of the paper: the indicator function of the set `I`. -/
theorem coeff_pairPoly [DecidableEq ι] (γ : ι →₀ ℕ) :
    (pairPoly e).coeff γ = if γ ∈ Finset.univ.image (pairExp e) then 1 else 0 := by
  rw [pairPoly_eq_sum, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  split_ifs with h
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.mp h
    simp [(pairExp_injective e).eq_iff]
  · exact Finset.sum_eq_zero fun s _ ↦
      ite_eq_right fun hs ↦ h (Finset.mem_image.mpr ⟨s, by simp, hs⟩)

/-- Every element of `I` has `Ω = m`. -/
private theorem degree_pairExp (s : Fin m → Fin 2) : (pairExp e s).degree = m := by
  simp [pairExp, map_sum]

/-- If `α` divides the element `s₀` of `I`, then `α` divides the element `s` if and only if `s`
agrees with `s₀` on the pairs that `α` uses. -/
private theorem le_pairExp_iff {α : ι →₀ ℕ} {s₀ : Fin m → Fin 2} (h : α ≤ pairExp e s₀)
    (s : Fin m → Fin 2) : α ≤ pairExp e s ↔ ∀ j, α (e (j, s₀ j)) ≠ 0 → s j = s₀ j := by
  constructor
  · intro hs j hj
    have := hs (e (j, s₀ j))
    rw [pairExp_apply] at this
    by_contra hne
    exact hj (by simpa [hne] using this)
  · intro hs i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨⟨j, b⟩, rfl⟩ := hi
      have h1 := h (e (j, b))
      rw [pairExp_apply] at h1 ⊢
      by_cases h2 : s₀ j = b
      · subst h2
        by_cases h3 : α (e (j, s₀ j)) = 0
        · simp [h3]
        · rw [ite_eq_left (hs j h3)]; simpa using h1
      · rw [ite_eq_right h2] at h1; omega
    · have := h i
      rw [pairExp_apply_of_notMem e _ hi] at this ⊢
      exact this

/-- If `α` divides an element of `I`, then `Ω(α)` is the number of pairs that `α` uses. -/
private theorem degree_eq_card {α : ι →₀ ℕ} {s₀ : Fin m → Fin 2} (h : α ≤ pairExp e s₀) :
    α.degree = (Finset.univ.filter fun j ↦ α (e (j, s₀ j)) ≠ 0).card := by
  classical
  have h1 : α = ∑ j, Finsupp.single (e (j, s₀ j)) (α (e (j, s₀ j))) := by
    ext i
    simp only [Finset.sum_apply', Finsupp.single_apply]
    by_cases hi : i ∈ Set.range e
    · obtain ⟨⟨j, b⟩, rfl⟩ := hi
      simp only [e.injective.eq_iff, Prod.mk.injEq]
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hi]) (by simp)]
      by_cases h2 : s₀ j = b
      · simp [h2]
      · have := h (e (j, b)); rw [pairExp_apply, ite_eq_right h2] at this
        simp [h2]; omega
    · have := h i
      rw [pairExp_apply_of_notMem e _ hi] at this
      rw [Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ hi ⟨_, h⟩]; omega
  conv_lhs => rw [h1]
  rw [map_sum, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have := h (e (j, s₀ j)); rw [pairExp_apply, ite_eq_left rfl] at this
  simp only [Finsupp.degree_single]
  split_ifs <;> omega

open scoped Classical in
/-- The number of elements of `I` that are multiples of `α` is `2^{m - Ω(α)}`, if there is one. -/
theorem card_filter_le_pairExp (α : ι →₀ ℕ) (h : ∃ s, α ≤ pairExp e s) :
    (Finset.univ.filter fun s ↦ α ≤ pairExp e s).card = 2 ^ (m - α.degree) := by
  obtain ⟨s₀, h⟩ := h
  have h1 : (Finset.univ.filter fun s ↦ α ≤ pairExp e s) =
      Fintype.piFinset fun j ↦ if α (e (j, s₀ j)) ≠ 0 then {s₀ j} else Finset.univ := by
    ext s
    rw [Finset.mem_filter_univ, le_pairExp_iff e h, Fintype.mem_piFinset]
    refine forall_congr' fun j ↦ ?_
    split_ifs with hj <;> simp [hj]
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ j : Fin m, (if α (e (j, s₀ j)) ≠ 0 then {s₀ j} else Finset.univ).card =
      if α (e (j, s₀ j)) ≠ 0 then 1 else 2 := fun j ↦ by split_ifs <;> simp
  simp only [h2]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, degree_eq_card e h,
    Finset.filter_not, Finset.card_sdiff_of_subset (Finset.filter_subset _ _), Finset.card_univ,
    Fintype.card_fin]

/-- The count of the multiples of `α` in `I`, weighted by `2^{-(m - Ω(α))/2}`. -/
private theorem card_filter_mul_rpow_le (α : ι →₀ ℕ) [DecidablePred fun s ↦ α ≤ pairExp e s] :
    ((Finset.univ.filter fun s ↦ α ≤ pairExp e s).card : ℝ) *
        (2 : ℝ) ^ (-((m : ℝ) - α.degree) / 2) ≤
      (2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ (-(α.degree : ℝ) / 2) := by
  classical
  by_cases h : ∃ s, α ≤ pairExp e s
  · obtain ⟨s₀, h0⟩ := h
    have hd : α.degree ≤ m := by
      rw [degree_eq_card e h0]
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin m)) _
    have hc : (Finset.univ.filter fun s ↦ α ≤ pairExp e s).card = 2 ^ (m - α.degree) := by
      rw [← card_filter_le_pairExp e α ⟨s₀, h0⟩]
      congr
    rw [hc]
    push_cast
    rw [← Real.rpow_natCast, Nat.cast_sub hd, ← Real.rpow_add two_pos,
      ← Real.rpow_add two_pos]
    refine le_of_eq ?_
    congr 1; ring
  · have : (Finset.univ.filter fun s ↦ α ≤ pairExp e s) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; exact fun s _ hs ↦ h ⟨s, hs⟩
    rw [this, Finset.card_empty, Nat.cast_zero, zero_mul]
    positivity

/-- The sum of the Schur test, with the weights `c_α = 2^{-Ω(α)/2}`. -/
theorem sum_coeff_pairPoly_mul_le (α : ι →₀ ℕ) (t : Finset (ι →₀ ℕ)) :
    ∑ β ∈ t, ‖(pairPoly e).coeff (α + β)‖ * (2 : ℝ) ^ (-(β.degree : ℝ) / 2) ≤
      (2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ (-(α.degree : ℝ) / 2) := by
  classical
  set S := Finset.univ.filter fun s ↦ α ≤ pairExp e s with hS
  have hinj : Set.InjOn (fun s ↦ pairExp e s - α) (S : Set (Fin m → Fin 2)) := by
    intro s hs s' hs' h
    have h1 : α ≤ pairExp e s := by simpa [hS] using hs
    have h2 : α ≤ pairExp e s' := by simpa [hS] using hs'
    refine pairExp_injective e ?_
    rw [← tsub_add_cancel_of_le h1, ← tsub_add_cancel_of_le h2]
    exact congrArg (· + α) h
  have hterm : ∀ s ∈ S, (2 : ℝ) ^ (-((pairExp e s - α).degree : ℝ) / 2) =
      (2 : ℝ) ^ (-((m : ℝ) - α.degree) / 2) := by
    intro s hs
    have h1 : α ≤ pairExp e s := by simpa [hS] using hs
    have h2 : (pairExp e s - α).degree + α.degree = m := by
      rw [← map_add, tsub_add_cancel_of_le h1, degree_pairExp]
    have h3 : ((pairExp e s - α).degree : ℝ) = m - α.degree := by
      have : ((pairExp e s - α).degree : ℝ) + α.degree = m := by exact_mod_cast h2
      linarith
    rw [h3]
  calc _ = ∑ β ∈ t.filter (fun β ↦ α + β ∈ Finset.univ.image (pairExp e)),
        (2 : ℝ) ^ (-(β.degree : ℝ) / 2) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [coeff_pairPoly]
        split_ifs <;> simp
    _ ≤ ∑ β ∈ S.image fun s ↦ pairExp e s - α, (2 : ℝ) ^ (-(β.degree : ℝ) / 2) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun β hβ ↦ ?_) fun _ _ _ ↦ by positivity
        obtain ⟨-, h⟩ := Finset.mem_filter.mp hβ
        obtain ⟨s, -, hs⟩ := Finset.mem_image.mp h
        refine Finset.mem_image.mpr ⟨s, ?_, ?_⟩
        · simp [hS, hs]
        · simp [hs]
    _ = S.card * (2 : ℝ) ^ (-((m : ℝ) - α.degree) / 2) := by
        rw [Finset.sum_image hinj, Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := card_filter_mul_rpow_le e α

/-- `|1 + z|` at `z = e^{2πix}` is `2 |cos πx|`. -/
private theorem norm_one_add_toCircle (x : ℝ) :
    ‖1 + (AddCircle.toCircle (x : UnitAddCircle) : ℂ)‖ = 2 * |Real.cos (Real.pi * x)| := by
  set w : ℂ := (Real.pi : ℂ) * x with hw
  have h1 : (AddCircle.toCircle (x : UnitAddCircle) : ℂ) = Complex.exp (w * Complex.I) ^ 2 := by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, ← Complex.exp_natCast_mul]
    congr 1; push_cast; ring
  have h2 : ‖Complex.exp (w * Complex.I)‖ = 1 := by
    rw [hw, ← Complex.ofReal_mul]; exact Complex.norm_exp_ofReal_mul_I _
  have h3 : 1 + Complex.exp (w * Complex.I) ^ 2 =
      Complex.exp (w * Complex.I) * ((2 * Real.cos (Real.pi * x) : ℝ) : ℂ) := by
    have h4 : Complex.exp (w * Complex.I) * Complex.exp (-w * Complex.I) = 1 := by
      rw [← Complex.exp_add]; simp
    push_cast
    rw [← hw, Complex.two_cos, mul_add, h4]; ring
  rw [h1, h3, norm_mul, h2, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]

/-- The mean of `|1 + z|` on the circle is `4/π`. -/
theorem integral_norm_one_add_toCircle :
    ∫ x : UnitAddCircle, ‖1 + (AddCircle.toCircle x : ℂ)‖ ∂AddCircle.haarAddCircle =
      4 / Real.pi := by
  rw [AddCircle.integral_haarAddCircle, inv_one, one_smul,
    ← AddCircle.intervalIntegral_preimage 1 (-(1 / 2))]
  simp only [norm_one_add_toCircle]
  have h : ∀ x ∈ Set.uIcc (-(1 / 2) : ℝ) (-(1 / 2) + 1),
      2 * |Real.cos (Real.pi * x)| = 2 * Real.cos (Real.pi * x) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num)] at hx
    have := Real.pi_pos
    rw [abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hx.1], by nlinarith [hx.2]⟩)]
  rw [intervalIntegral.integral_congr h, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun y ↦ Real.cos y) Real.pi_ne_zero, integral_cos,
    show Real.pi * (-(1 / 2) + 1) = Real.pi / 2 by ring,
    show Real.pi * -(1 / 2) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two,
    smul_eq_mul]
  field_simp; norm_num

/-- The mean of `|z₁ + z₂|` on the torus is `4/π`. -/
theorem integral_norm_add_toCircle :
    ∫ x : Fin 2 → UnitAddCircle, ‖(AddCircle.toCircle (x 0) + AddCircle.toCircle (x 1) : ℂ)‖
      ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) = 4 / Real.pi := by
  have hc := continuous_toCircle_coe
  have hmp := measurePreserving_piFinTwo fun _ : Fin 2 ↦
    (AddCircle.haarAddCircle : Measure UnitAddCircle)
  have h1 := hmp.integral_comp (MeasurableEquiv.piFinTwo _).measurableEmbedding
    fun p : UnitAddCircle × UnitAddCircle ↦
      ‖(AddCircle.toCircle p.1 + AddCircle.toCircle p.2 : ℂ)‖
  have hcont : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
      ‖(AddCircle.toCircle p.1 + AddCircle.toCircle p.2 : ℂ)‖ :=
    ((hc.comp continuous_fst).add (hc.comp continuous_snd)).norm
  refine h1.trans ?_
  rw [integral_prod _ (hcont.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have h2 : ∀ x : UnitAddCircle, ∫ y : UnitAddCircle,
      ‖(AddCircle.toCircle x + AddCircle.toCircle y : ℂ)‖ ∂AddCircle.haarAddCircle =
        4 / Real.pi := by
    intro x
    rw [← integral_norm_one_add_toCircle, ← integral_sub_right_eq_self
      (fun y : UnitAddCircle ↦ ‖1 + (AddCircle.toCircle y : ℂ)‖) x]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have h3 : (AddCircle.toCircle y : ℂ) = AddCircle.toCircle x * AddCircle.toCircle (y - x) := by
      rw [← Circle.coe_mul, ← AddCircle.toCircle_add]; simp
    simp only
    rw [h3, show (AddCircle.toCircle x : ℂ) + AddCircle.toCircle x * AddCircle.toCircle (y - x) =
      AddCircle.toCircle x * (1 + AddCircle.toCircle (y - x)) by ring, norm_mul, Circle.norm_coe,
      one_mul]
  simp [h2]

/-- The value `H_ψ(f) = 2^m` for `ψ = f`. -/
theorem hankelForm_pairPoly_self :
    hankelForm (polyLp 2 (pairPoly e)) (pairPoly e) = 2 ^ m := by
  classical
  rw [hankelForm_polyLp]
  have h : (pairPoly e).support = Finset.univ.image (pairExp e) := by
    ext γ
    rw [MvPolynomial.mem_support_iff, coeff_pairPoly]
    split_ifs with h <;> simp [h]
  rw [h, Finset.sum_image (pairExp_injective e).injOn]
  simp [coeff_pairPoly]

/-- The norm of `f` in `H²` is `2^{m/2}`. -/
theorem eLpNorm_pairPoly_two :
    eLpNorm (polyFun (pairPoly e)) 2 (torusMeasure ι) = ENNReal.ofReal (2 ^ ((m : ℝ) / 2)) := by
  rw [← eNorm_polyLp, ← ofReal_norm]
  congr 1
  have h := hankelForm_pairPoly_self e
  rw [hankelForm_eq_inner, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖polyLp 2 (pairPoly e)‖ ^ 2 = (2 : ℝ) ^ m := by
    apply Complex.ofReal_injective; push_cast; exact h
  rw [← Real.sqrt_sq (norm_nonneg (polyLp 2 (pairPoly e))), h2, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  congr 1; ring

/-- `2^{m/2} · 2^{m/2} = 2^m`, in `[0, ∞]`. -/
private theorem ofReal_rpow_half_mul_self (m : ℕ) :
    ENNReal.ofReal (2 ^ ((m : ℝ) / 2)) * ENNReal.ofReal (2 ^ ((m : ℝ) / 2)) =
      ENNReal.ofReal (2 ^ m) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, add_halves, Real.rpow_natCast]

/-- The upper bound `‖H_ψ‖ ≤ 2^{m/2}` for `ψ = f`, by the Schur test. -/
private theorem hankelNorm_pairPoly_le :
    hankelNorm (polyLp 2 (pairPoly e)) ≤ ENNReal.ofReal (2 ^ ((m : ℝ) / 2)) := by
  classical
  refine hankelNorm_le_iff.mpr fun f g ↦ ?_
  have hρ : ∀ α β, hankelForm (polyLp 2 (pairPoly e)) (MvPolynomial.monomial (α + β) 1) =
      ((‖(pairPoly e).coeff (α + β)‖ : ℝ) : ℂ) := by
    intro α β
    rw [hankelForm_polyLp, MvPolynomial.support_monomial, ite_eq_right one_ne_zero,
      Finset.sum_singleton, coeff_pairPoly]
    split_ifs <;> simp
  rw [hankelForm_mul_eq_sum]
  simp only [hρ]
  have h := schur_test f.support g.support
    (K := fun α β ↦ ‖(pairPoly e).coeff (α + β)‖)
    (u := fun α ↦ (2 : ℝ) ^ (-(α.degree : ℝ) / 2)) (v := fun α ↦ (2 : ℝ) ^ (-(α.degree : ℝ) / 2))
    (fun _ _ _ _ ↦ norm_nonneg _) (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
    (fun α _ ↦ sum_coeff_pairPoly_mul_le e α _)
    (fun β _ ↦ by simpa only [add_comm] using sum_coeff_pairPoly_mul_le e β f.support)
    f.coeff g.coeff
  rw [← norm_polyLp_two_sq, ← norm_polyLp_two_sq, Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq (norm_nonneg _)] at h
  rw [← eNorm_polyLp, ← eNorm_polyLp, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
    ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h

/-- The norm of the Hankel form of `ψ = f` is `2^{m/2}`. -/
theorem hankelNorm_pairPoly :
    hankelNorm (polyLp 2 (pairPoly e)) = ENNReal.ofReal (2 ^ ((m : ℝ) / 2)) := by
  refine le_antisymm (hankelNorm_pairPoly_le e) ?_
  have h := eNorm_hankelForm_mul_le (polyLp 2 (pairPoly e)) (pairPoly e) 1
  rw [mul_one, hankelForm_pairPoly_self, eLpNorm_polyFun_one _ two_ne_zero, mul_one,
    eLpNorm_pairPoly_two] at h
  have h0 : ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) / 2)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have h1 : ‖(2 : ℂ) ^ m‖ₑ = ENNReal.ofReal (2 ^ m) := by rw [← ofReal_norm]; simp
  rw [h1, ← ofReal_rpow_half_mul_self] at h
  exact (ENNReal.mul_le_mul_iff_left h0 ENNReal.ofReal_ne_top).mp h

/-- The variables of the `m` pairs, as a point of `(𝕋²)^m`, are uniformly distributed. -/
private theorem measurePreserving_curry_comp :
    MeasurePreserving (fun θ : Torus ι ↦ Function.curry (θ ∘ e)) (torusMeasure ι)
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle) := by
  have h3 : MeasurePreserving (MeasurableEquiv.curry (Fin m) (Fin 2) UnitAddCircle)
      (torusMeasure (Fin m × Fin 2))
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle) := by
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    have := Measure.infinitePi_map_curry fun (_ : Fin m) (_ : Fin 2) ↦
      (AddCircle.haarAddCircle : Measure UnitAddCircle)
    simpa only [torusMeasure, Measure.infinitePi_eq_pi] using this
  exact h3.comp (measurePreserving_comp_embedding e)

/-- The norm of `f` in `H¹` is `(4/π)^m`. -/
theorem eLpNorm_pairPoly_one :
    eLpNorm (polyFun (pairPoly e)) 1 (torusMeasure ι) = ENNReal.ofReal ((4 / Real.pi) ^ m) := by
  let F : (Fin 2 → UnitAddCircle) → ℝ := fun x ↦
    ‖(AddCircle.toCircle (x 0) + AddCircle.toCircle (x 1) : ℂ)‖
  have hF : Continuous F :=
    ((continuous_toCircle_coe.comp (continuous_apply (A := fun _ : Fin 2 ↦ UnitAddCircle) 0)).add
    (continuous_toCircle_coe.comp (continuous_apply (A := fun _ : Fin 2 ↦ UnitAddCircle) 1))).norm
  let G : (Fin m → Fin 2 → UnitAddCircle) → ℝ := fun x ↦ ∏ j, F (x j)
  have hG : Continuous G := continuous_finsetProd _ fun j _ ↦ hF.comp (continuous_apply j)
  have h1 : ∀ θ, ‖polyFun (pairPoly e) θ‖ = G (Function.curry (θ ∘ e)) := by
    intro θ
    simp [polyFun, pairPoly, G, F, Function.curry, map_prod, norm_prod]
  have h2 := measurePreserving_curry_comp e
  rw [eLpNorm_one_eq_lintegral_eNorm (measurable_polyFun _).aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm
      (memLp_one_iff_integrable.mp (memLp_polyFun _ 1))]
  congr 1
  simp only [h1]
  have h4 : ∫ θ, G (Function.curry (θ ∘ e)) ∂torusMeasure ι = ∫ x, G x
      ∂(Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin 2 ↦ AddCircle.haarAddCircle) := by
    rw [← h2.map_eq, integral_map h2.measurable.aemeasurable]
    exact hG.measurable.aestronglyMeasurable
  rw [h4, integral_fintype_prod_eq_prod (fun _ : Fin m ↦ F)]
  simp only [F, integral_norm_add_toCircle, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A function `φ` with `P₊ φ = ψ` has norm at least `(π/2)^m`. -/
theorem le_symbolNorm_pairPoly :
    ENNReal.ofReal ((Real.pi / 2) ^ m) ≤ symbolNorm (polyLp 2 (pairPoly e)) := by
  have h := eNorm_hankelForm_le_symbolNorm (polyLp 2 (pairPoly e)) (pairPoly e)
  rw [hankelForm_pairPoly_self, eLpNorm_pairPoly_one,
    show ‖(2 : ℂ) ^ m‖ₑ = ENNReal.ofReal (2 ^ m) by rw [← ofReal_norm]; simp] at h
  have hp : (0 : ℝ) < (4 / Real.pi) ^ m := by have := Real.pi_pos; positivity
  rw [← ENNReal.div_le_iff (by simpa using hp) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_div_of_pos hp, ← div_pow] at h
  convert h using 3
  have := Real.pi_pos.ne'
  field_simp; norm_num

/-- `(π/2)^m / 2^{m/2} = (π²/8)^{m/2}`. -/
private theorem pi_div_two_pow_div (m : ℕ) : (Real.pi / 2) ^ m / 2 ^ ((m : ℝ) / 2) =
    (Real.pi ^ 2 / 8) ^ ((m : ℝ) / 2) := by
  have := Real.pi_pos
  rw [show (Real.pi / 2) ^ m = ((Real.pi / 2) ^ 2) ^ ((m : ℝ) / 2) by
    rw [← Real.rpow_natCast (Real.pi / 2) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast]; congr 1; push_cast; ring, ← Real.div_rpow (by positivity) zero_le_two]
  congr 1; ring

include e in
/-- The lower bound for the constant in Nehari's theorem, with `m` pairs of variables. -/
theorem le_nehariConst_of_embedding :
    ENNReal.ofReal ((Real.pi ^ 2 / 8) ^ ((m : ℝ) / 2)) ≤ nehariConst ι := by
  have h := (le_symbolNorm_pairPoly e).trans (symbolNorm_le_nehariConst_mul
    (polyLp_mem_hardySpace _) (by rw [hankelNorm_pairPoly]; exact ENNReal.ofReal_ne_top))
  have hp : (0 : ℝ) < 2 ^ ((m : ℝ) / 2) := by positivity
  rw [hankelNorm_pairPoly, ← ENNReal.div_le_iff (by simpa using hp) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_div_of_pos hp, pi_div_two_pow_div] at h
  exact h

/-- `‖f‖_{1,w} = ‖f‖₂ = 2^{m/2}`: the factorization `f · 1` is optimal. -/
theorem weakNorm_pairPoly :
    weakNorm (polyFun (pairPoly e)) = ENNReal.ofReal (2 ^ ((m : ℝ) / 2)) := by
  refine le_antisymm ((weakNorm_polyFun_le _).trans_eq (eLpNorm_pairPoly_two e)) ?_
  have h := eNorm_integral_mul_conj_polyFun_le_weakNorm (pairPoly e) (polyFun (pairPoly e))
  have h1 : ∫ θ, polyFun (pairPoly e) θ * conj (polyFun (pairPoly e) θ) ∂torusMeasure ι =
      2 ^ m := by
    rw [← hankelForm_pairPoly_self e]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_polyLp (q := 2) (pairPoly e)] with θ hθ
    rw [hθ]
  have h0 : ENNReal.ofReal ((2 : ℝ) ^ ((m : ℝ) / 2)) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have h2 : ‖(2 : ℂ) ^ m‖ₑ = ENNReal.ofReal (2 ^ ((m : ℝ) / 2)) *
      ENNReal.ofReal (2 ^ ((m : ℝ) / 2)) := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, add_halves,
      Real.rpow_natCast]; simp
  rw [h1, h2, hankelNorm_pairPoly] at h
  exact (ENNReal.mul_le_mul_iff_right h0 ENNReal.ofReal_ne_top).mp h

/-- `2^{m/2} / (4/π)^m = (π²/8)^{m/2}`. -/
private theorem two_rpow_div (m : ℕ) : (2 : ℝ) ^ ((m : ℝ) / 2) / (4 / Real.pi) ^ m =
    (Real.pi ^ 2 / 8) ^ ((m : ℝ) / 2) := by
  have := Real.pi_pos
  rw [show (4 / Real.pi) ^ m = ((4 / Real.pi) ^ 2) ^ ((m : ℝ) / 2) by
    rw [← Real.rpow_natCast (4 / Real.pi) 2, ← Real.rpow_mul (by positivity),
      ← Real.rpow_natCast]; congr 1; push_cast; ring, ← Real.div_rpow zero_le_two (by positivity)]
  congr 1; field_simp; norm_num

include e in
/-- The lower bound for the constant of weak factorization, with `m` pairs of variables. -/
theorem le_weakFactConst_of_embedding :
    ENNReal.ofReal ((Real.pi ^ 2 / 8) ^ ((m : ℝ) / 2)) ≤ weakFactConst ι := by
  refine le_sInf fun A hA ↦ ?_
  have h := hA _ (polyLp_mem_hardySpace (q := 1) (pairPoly e))
  have hp : (0 : ℝ) < (4 / Real.pi) ^ m := by have := Real.pi_pos; positivity
  rwa [weakNorm_congr (coeFn_polyLp _), weakNorm_pairPoly, eNorm_polyLp, eLpNorm_pairPoly_one,
    ← ENNReal.div_le_iff (by simpa using hp) ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_div_of_pos hp, two_rpow_div] at h

end Nehari
