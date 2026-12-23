/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import NehariPolydisc.HankelForm

/-!
# Fejér kernels and approximation of symbols

The products `∏ |1 + z_i|^{2N}`, normalized, are nonnegative trigonometric polynomials with mean
`1`. The averages of the translations of a function with these weights multiply its Fourier
coefficients by numbers that tend to `1`. With them a symbol `ψ` is approximated by polynomials
without increasing the norm of the Hankel form.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Nehari

variable {ι : Type*}

/-- The kernel `∏_{i ∈ s} |1 + z_i|^{2N} / binom(2N, N)`. -/
def fejerKernel (s : Finset ι) (N : ℕ) (t : Torus ι) : ℝ :=
  ∏ i ∈ s, ‖1 + (AddCircle.toCircle (t i) : ℂ)‖ ^ (2 * N) / N.centralBinom

open scoped Classical in
/-- The factor `∏_{i ∈ s} binom(2N, N + n_i) / binom(2N, N)` of the frequency `n`; it is `0` if a
variable outside `s` appears or if some `|n_i| > N`. -/
def fejerFactor (s : Finset ι) (N : ℕ) (n : ι →₀ ℤ) : ℝ :=
  if n.support ⊆ s ∧ ∀ i, |n i| ≤ N then
    ∏ i ∈ s, ((2 * N).choose ((N : ℤ) + n i).toNat : ℝ) / N.centralBinom else 0

/-- The kernel is nonnegative. -/
theorem fejerKernel_nonneg (s : Finset ι) (N : ℕ) (t : Torus ι) : 0 ≤ fejerKernel s N t :=
  Finset.prod_nonneg fun _ _ ↦ by positivity

/-- The kernel is measurable. -/
theorem measurable_fejerKernel (s : Finset ι) (N : ℕ) : Measurable (fejerKernel s N) := by
  have h : Measurable fun x : UnitAddCircle ↦ ‖1 + (AddCircle.toCircle x : ℂ)‖ :=
    (continuous_const.add continuous_toCircle_coe).norm.measurable
  exact Finset.measurable_fun_prod s fun i _ ↦
    ((h.comp (measurable_pi_apply i)).pow_const _).div_const _

/-- The kernel is bounded. -/
theorem exists_fejerKernel_le (s : Finset ι) (N : ℕ) : ∃ C, ∀ t, fejerKernel s N t ≤ C := by
  refine ⟨∏ _i ∈ s, 2 ^ (2 * N) / (N.centralBinom : ℝ), fun t ↦
    Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ ?_⟩
  gcongr
  refine (norm_add_le _ _).trans ?_
  norm_num

/-- The kernel is integrable. -/
theorem integrable_fejerKernel (s : Finset ι) (N : ℕ) :
    Integrable (fejerKernel s N) (torusMeasure ι) := by
  obtain ⟨C, hC⟩ := exists_fejerKernel_le s N
  exact .of_bound (measurable_fejerKernel s N).aestronglyMeasurable C (.of_forall fun t ↦ by
    rw [Real.norm_of_nonneg (fejerKernel_nonneg s N t)]; exact hC t)

/-- The kernel times a character is integrable. -/
theorem integrable_fejerKernel_mul_torusChar (s : Finset ι) (N : ℕ) (n : ι →₀ ℤ) :
    Integrable (fun t ↦ (fejerKernel s N t : ℂ) * torusChar n t) (torusMeasure ι) :=
  (integrable_fejerKernel s N).ofReal.mul_bdd (c := 1)
    (measurable_torusChar n).aestronglyMeasurable
    (.of_forall fun t ↦ (norm_torusChar n t).le)

/-- The binomial formula `|1 + z|^{2N} = ∑_{k ≤ 2N} binom(2N, k) z^{k - N}` on the circle. -/
private theorem norm_one_add_toCircle_pow (N : ℕ) (x : UnitAddCircle) :
    ((‖1 + (AddCircle.toCircle x : ℂ)‖ ^ (2 * N) : ℝ) : ℂ) = ∑ k ∈ Finset.range (2 * N + 1),
      ((2 * N).choose k : ℂ) * AddCircle.fourier ((k : ℤ) - N) x := by
  have hz : (AddCircle.toCircle x : ℂ) ≠ 0 := Circle.coe_ne_zero _
  have h1 : ((‖1 + (AddCircle.toCircle x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (AddCircle.toCircle x : ℂ)⁻¹ * (1 + (AddCircle.toCircle x : ℂ)) ^ 2 := by
    push_cast
    rw [← Complex.mul_conj', map_add, map_one, ← Circle.coe_inv_eq_conj, Circle.coe_inv]
    field_simp
    ring
  rw [pow_mul, Complex.ofReal_pow, h1, mul_pow, ← pow_mul, add_comm (1 : ℂ), add_pow,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_pow, mul_one, AddCircle.fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow,
    zpow_sub₀ hz, zpow_natCast, zpow_natCast, inv_pow]
  field_simp

/-- Expansion of the factor of a new variable `i` in the kernel: it shifts the frequency in the
variable `i`. -/
private theorem fejerKernel_insert_mul_torusChar [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∉ s) (N : ℕ) (n : ι →₀ ℤ) (t : Torus ι) :
    (fejerKernel (insert i s) N t : ℂ) * torusChar n t =
      ∑ k ∈ Finset.range (2 * N + 1), ((2 * N).choose k / N.centralBinom : ℂ) *
        ((fejerKernel s N t : ℂ) * torusChar (n + Finsupp.single i ((k : ℤ) - N)) t) := by
  have hsingle (k : ℤ) : torusChar (Finsupp.single i k) t = AddCircle.fourier k (t i) := by
    simp [torusChar, Finsupp.prod_single_index]
  rw [fejerKernel, Finset.prod_insert hi, ← fejerKernel, Complex.ofReal_mul,
    Complex.ofReal_div, norm_one_add_toCircle_pow, Finset.sum_div, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [torusChar_add, hsingle]
  push_cast
  ring

/-- The factor for one more variable `i` is the factor of `i` alone times the factor of the other
variables. -/
private theorem fejerFactor_insert [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s) (N : ℕ)
    (n : ι →₀ ℤ) : fejerFactor (insert i s) N n =
      (if |n i| ≤ N then ((2 * N).choose ((N : ℤ) + n i).toNat : ℝ) / N.centralBinom else 0) *
        fejerFactor s N (n.erase i) := by
  classical
  have h : (n.support ⊆ insert i s ∧ ∀ j, |n j| ≤ N) ↔
      |n i| ≤ N ∧ (n.erase i).support ⊆ s ∧ ∀ j, |n.erase i j| ≤ N := by
    rw [Finsupp.support_erase, ← Finset.subset_insert_iff, and_left_comm]
    refine and_congr_right' ⟨fun h ↦ ⟨h i, fun j ↦ ?_⟩, fun h j ↦ ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · simp
      · simpa [Finsupp.erase_ne hj] using h j
    · rcases eq_or_ne j i with rfl | hj
      · exact h.1
      · simpa [Finsupp.erase_ne hj] using h.2 j
  have h' : ∏ j ∈ s, ((2 * N).choose ((N : ℤ) + n.erase i j).toNat : ℝ) / N.centralBinom =
      ∏ j ∈ s, ((2 * N).choose ((N : ℤ) + n j).toNat : ℝ) / N.centralBinom :=
    Finset.prod_congr rfl fun j hj ↦ by rw [Finsupp.erase_ne (ne_of_mem_of_not_mem hj hi)]
  simp only [fejerFactor, h, h', ite_and, Finset.prod_insert hi]
  split_ifs <;> simp

/-- The recursion of the factors when a variable `i` is added: in the sum over the shifts of the
frequency only `k = N - n_i` contributes. -/
private theorem sum_choose_mul_fejerFactor [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (N : ℕ) (n : ι →₀ ℤ) :
    ∑ k ∈ Finset.range (2 * N + 1), ((2 * N).choose k / N.centralBinom : ℂ) *
        (fejerFactor s N (n + Finsupp.single i ((k : ℤ) - N)) : ℂ) =
      fejerFactor (insert i s) N n := by
  have hz (k : ℕ) (hk : n i + ((k : ℤ) - N) ≠ 0) :
      fejerFactor s N (n + Finsupp.single i ((k : ℤ) - N)) = 0 :=
    ite_eq_right fun h ↦ hi (h.1 (Finsupp.mem_support_iff.2 (by simpa using hk)))
  rw [fejerFactor_insert hi]
  split_ifs with hni
  swap
  · rw [zero_mul, Complex.ofReal_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have := Finset.mem_range.1 hk
    rw [abs_le, not_and_or] at hni
    rw [hz k (by omega), Complex.ofReal_zero, mul_zero]
  have h0 := abs_le.1 hni
  have hk : (((N : ℤ) - n i).toNat : ℤ) = N - n i := Int.toNat_of_nonneg (by omega)
  rw [Finset.sum_eq_single_of_mem ((N : ℤ) - n i).toNat (Finset.mem_range.2 (by omega))
    fun k _ hk' ↦ by rw [hz k (by omega), Complex.ofReal_zero, mul_zero]]
  have h1 : n + Finsupp.single i ((N : ℤ) - n i - N) = n.erase i := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [Finsupp.erase_ne hj, Finsupp.single_eq_of_ne hj]
  have h2 : (2 * N).choose ((N : ℤ) - n i).toNat = (2 * N).choose ((N : ℤ) + n i).toNat :=
    Nat.choose_symm_of_eq_add (by omega)
  rw [hk, h1, h2]
  push_cast
  rfl

/-- The Fourier coefficients of the kernel are the factors `fejerFactor`. -/
theorem integral_fejerKernel_mul_torusChar (s : Finset ι) (N : ℕ) (n : ι →₀ ℤ) :
    ∫ t, (fejerKernel s N t : ℂ) * torusChar n t ∂torusMeasure ι = fejerFactor s N n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    simp only [fejerKernel, Finset.prod_empty, Complex.ofReal_one, one_mul, integral_torusChar,
      fejerFactor, Finset.subset_empty, Finsupp.support_eq_empty]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  | insert i s hi ih =>
    simp_rw [fejerKernel_insert_mul_torusChar hi N n]
    rw [integral_finsetSum _ fun k _ ↦
      (integrable_fejerKernel_mul_torusChar _ _ _).const_mul _]
    simp_rw [integral_const_mul, ih]
    exact sum_choose_mul_fejerFactor hi N n

/-- The kernel has mean `1`. -/
theorem integral_fejerKernel (s : Finset ι) (N : ℕ) :
    ∫ t, fejerKernel s N t ∂torusMeasure ι = 1 := by
  have h := integral_fejerKernel_mul_torusChar s N 0
  have h1 : fejerFactor s N (0 : ι →₀ ℤ) = 1 := by
    rw [fejerFactor, ite_eq_left (by simp)]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simp [Nat.centralBinom, div_self, (Nat.choose_pos (by omega : N ≤ 2 * N)).ne']
  rw [h1] at h
  simp only [torusChar, Finsupp.prod_zero_index, mul_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- Only finitely many frequencies have a nonzero factor. -/
theorem finite_fejerFactor_ne_zero (s : Finset ι) (N : ℕ) :
    {n : ι →₀ ℤ | fejerFactor s N n ≠ 0}.Finite := by
  refine (Set.finite_coe_iff.1 (Finset.finite_toSet
    (s.finsupp fun _ ↦ Finset.Icc (-(N : ℤ)) N))).subset fun n hn ↦ ?_
  have h : n.support ⊆ s ∧ ∀ i, |n i| ≤ N := by
    by_contra h
    exact hn (ite_eq_right h)
  rw [Finset.mem_coe, Finset.mem_finsupp_iff]
  exact ⟨h.1, fun i _ ↦ Finset.mem_Icc.2 (abs_le.1 (h.2 i))⟩

/-- `binom(2N, N + k) / binom(2N, N)` tends to `1` as `N → ∞`. -/
private theorem tendsto_choose_add_div_centralBinom (k : ℕ) :
    Filter.Tendsto (fun N : ℕ ↦ ((2 * N).choose (N + k) : ℝ) / N.centralBinom)
      Filter.atTop (nhds 1) := by
  induction k with
  | zero =>
    refine tendsto_const_nhds.congr fun N ↦ ?_
    rw [add_zero, Nat.centralBinom, div_self]
    exact_mod_cast (Nat.choose_pos (by omega : N ≤ 2 * N)).ne'
  | succ k ih =>
    have h1 : Filter.Tendsto (fun N : ℕ ↦ ((N - k : ℕ) : ℝ) / (N + k + 1 : ℕ))
        Filter.atTop (nhds 1) := by
      have h2 : Filter.Tendsto (fun N : ℕ ↦ 1 - (2 * k + 1 : ℝ) / (N + k + 1 : ℕ))
          Filter.atTop (nhds (1 - 0)) := by
        refine tendsto_const_nhds.sub (Filter.Tendsto.div_atTop tendsto_const_nhds ?_)
        exact tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_mono
          (fun N ↦ by omega : ∀ N, N ≤ N + k + 1) Filter.tendsto_id)
      rw [sub_zero] at h2
      refine h2.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop k] with N hN
      rw [Nat.cast_sub hN]
      push_cast
      field_simp
      ring
    have h3 := ih.mul h1
    rw [one_mul] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop k] with N hN
    have h4 := Nat.choose_succ_right_eq (2 * N) (N + k)
    have h5 : ((2 * N).choose (N + k + 1) : ℝ) * (N + k + 1 : ℕ) =
        (2 * N).choose (N + k) * (N - k : ℕ) := by
      have : 2 * N - (N + k) = N - k := by omega
      rw [this] at h4
      exact_mod_cast h4
    have h6 : ((N + k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [← add_assoc, div_mul_div_comm, ← h5]
    field_simp

/-- The factor of a frequency in the variables `s` tends to `1` as `N → ∞`. -/
theorem tendsto_fejerFactor {s : Finset ι} {n : ι →₀ ℤ} (h : n.support ⊆ s) :
    Filter.Tendsto (fun N ↦ fejerFactor s N n) Filter.atTop (nhds 1) := by
  have h1 : Filter.Tendsto
      (fun N : ℕ ↦ ∏ i ∈ s, ((2 * N).choose (N + (n i).natAbs) : ℝ) / N.centralBinom)
      Filter.atTop (nhds 1) := by
    simpa using tendsto_finsetProd s fun i _ ↦
      tendsto_choose_add_div_centralBinom (n i).natAbs
  refine h1.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (n.support.sup fun i ↦ (n i).natAbs)] with N hN
  have h2 (i : ι) : (n i).natAbs ≤ N := by
    by_cases hi : i ∈ n.support
    · exact (Finset.le_sup (f := fun i ↦ (n i).natAbs) hi).trans hN
    · simp [Finsupp.notMem_support_iff.1 hi]
  have h3 (i : ι) : |n i| ≤ N := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h2 i
  rw [fejerFactor, ite_eq_left ⟨h, h3⟩]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  congr 2
  rcases le_total 0 (n i) with h4 | h4
  · congr 1
    omega
  · exact Nat.choose_symm_of_eq_add (by have := h2 i; omega)

/-- The polynomial with the coefficients of `ψ` multiplied by the factors of the kernel. -/
def fejerPoly (s : Finset ι) (N : ℕ) (ψ : Lp ℂ 2 (torusMeasure ι)) : MvPolynomial ι ℂ :=
  ∑ α ∈ ((finite_fejerFactor_ne_zero s N).preimage
      (f := toFreq) (Finsupp.mapRange_injective _ rfl Nat.cast_injective).injOn).toFinset,
    MvPolynomial.monomial α
      (fejerFactor s N (toFreq α) * conj (hankelForm ψ (MvPolynomial.monomial α 1)))

/-- The form of `fejerPoly` on a monomial is the form of `ψ`, multiplied by the factor. -/
theorem hankelForm_fejerPoly_monomial (s : Finset ι) (N : ℕ) (ψ : Lp ℂ 2 (torusMeasure ι))
    (γ : ι →₀ ℕ) : hankelForm (polyLp 2 (fejerPoly s N ψ)) (MvPolynomial.monomial γ 1) =
      fejerFactor s N (toFreq γ) * hankelForm ψ (MvPolynomial.monomial γ 1) := by
  classical
  have h1 : (fejerPoly s N ψ).coeff γ =
      fejerFactor s N (toFreq γ) * conj (hankelForm ψ (MvPolynomial.monomial γ 1)) := by
    rw [fejerPoly, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [Set.Finite.mem_toFinset, Set.mem_preimage, Set.mem_ofPred_eq, not_not] at h
      simp [h]
  rw [hankelForm_polyLp, MvPolynomial.support_monomial, ite_eq_right one_ne_zero,
    Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl, h1]
  simp

/-- The functional of a linear combination of monomials. -/
private theorem hankelForm_sum_smul_monomial (ψ : Lp ℂ 2 (torusMeasure ι))
    (S : Finset (ι →₀ ℕ)) (c : (ι →₀ ℕ) → ℂ) :
    hankelForm ψ (∑ α ∈ S, c α • MvPolynomial.monomial α 1) =
      ∑ α ∈ S, c α * hankelForm ψ (MvPolynomial.monomial α 1) := by
  simp only [hankelForm_eq_inner, map_sum, inner_sum, map_smul, inner_smul_right]

/-- A polynomial is the linear combination of its monomials. -/
theorem sum_coeff_smul_monomial (p : MvPolynomial ι ℂ) :
    ∑ α ∈ p.support, p.coeff α • MvPolynomial.monomial α (1 : ℂ) = p := by
  conv_rhs => rw [p.as_sum]
  simp [MvPolynomial.smul_monomial]

/-- The functional on a polynomial, expanded in the monomials. -/
private theorem hankelForm_eq_sum_coeff (ψ : Lp ℂ 2 (torusMeasure ι)) (p : MvPolynomial ι ℂ) :
    hankelForm ψ p = ∑ α ∈ p.support, p.coeff α * hankelForm ψ (MvPolynomial.monomial α 1) := by
  rw [← hankelForm_sum_smul_monomial, sum_coeff_smul_monomial]

/-- The translation by `t` as an operation on polynomials. -/
private def translatePoly (t : Torus ι) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.C (AddCircle.toCircle (t i) : ℂ) * MvPolynomial.X i

/-- The values of the translated polynomial are the translated values. -/
private theorem polyFun_translatePoly (t θ : Torus ι) (p : MvPolynomial ι ℂ) :
    polyFun (translatePoly t p) θ = polyFun p (θ + t) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [polyFun, translatePoly]
  | add p q hp hq =>
    simp only [polyFun, map_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p i hp =>
    simp only [polyFun, map_mul] at hp ⊢
    rw [hp]
    simp [translatePoly, AddCircle.toCircle_add, mul_comm]

/-- The translation multiplies each monomial by the value of its character. -/
private theorem translatePoly_monomial (t : Torus ι) (α : ι →₀ ℕ) :
    translatePoly t (MvPolynomial.monomial α 1) =
      torusChar (toFreq α) t • MvPolynomial.monomial α 1 := by
  refine polyLp_injective (q := 2) (polyLp_eq_of_ae_eq ((coeFn_polyLp _).trans (.of_eq ?_)))
  ext θ
  rw [polyFun_translatePoly, polyFun_monomial, MvPolynomial.smul_monomial, polyFun_monomial,
    torusChar_apply_add, one_mul, smul_eq_mul, mul_one, mul_comm]

/-- The functional on a translated polynomial, expanded in the monomials. -/
private theorem hankelForm_translatePoly (ψ : Lp ℂ 2 (torusMeasure ι)) (p : MvPolynomial ι ℂ)
    (t : Torus ι) : hankelForm ψ (translatePoly t p) = ∑ α ∈ p.support,
      p.coeff α * torusChar (toFreq α) t * hankelForm ψ (MvPolynomial.monomial α 1) := by
  conv_lhs => rw [← sum_coeff_smul_monomial p]
  simp only [map_sum, map_smul, translatePoly_monomial, smul_smul]
  exact hankelForm_sum_smul_monomial _ _ _

/-- The functional of `fejerPoly` is the average of the functional of `ψ` on the translations. -/
private theorem hankelForm_fejerPoly (s : Finset ι) (N : ℕ) (ψ : Lp ℂ 2 (torusMeasure ι))
    (p : MvPolynomial ι ℂ) : hankelForm (polyLp 2 (fejerPoly s N ψ)) p =
      ∫ t, (fejerKernel s N t : ℂ) * hankelForm ψ (translatePoly t p) ∂torusMeasure ι := by
  have h1 (t : Torus ι) : (fejerKernel s N t : ℂ) * hankelForm ψ (translatePoly t p) =
      ∑ α ∈ p.support, ((fejerKernel s N t : ℂ) * torusChar (toFreq α) t) *
        (p.coeff α * hankelForm ψ (MvPolynomial.monomial α 1)) := by
    rw [hankelForm_translatePoly, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun α _ ↦
    (integrable_fejerKernel_mul_torusChar _ _ _).mul_const _, hankelForm_eq_sum_coeff]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [integral_mul_const, integral_fejerKernel_mul_torusChar, hankelForm_fejerPoly_monomial]
  ring

/-- The `L^q` norm of a polynomial is invariant under translations. -/
private theorem eLpNorm_translatePoly (t : Torus ι) (p : MvPolynomial ι ℂ) (q : ℝ≥0∞) :
    eLpNorm (polyFun (translatePoly t p)) q (torusMeasure ι) =
      eLpNorm (polyFun p) q (torusMeasure ι) := by
  rw [← eLpNorm_comp_measurePreserving (measurable_polyFun p).aestronglyMeasurable
    (measurePreserving_add_right_torus t)]
  congr 1
  ext θ
  exact polyFun_translatePoly t θ p

/-- The integral of the kernel as a lower Lebesgue integral. -/
private theorem lintegral_ofReal_fejerKernel (s : Finset ι) (N : ℕ) :
    ∫⁻ t, ENNReal.ofReal (fejerKernel s N t) ∂torusMeasure ι = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_fejerKernel s N)
    (.of_forall (fejerKernel_nonneg s N)), integral_fejerKernel, ENNReal.ofReal_one]

/-- The average of the forms of the translations of `ψ`. -/
theorem hankelNorm_fejerPoly_le (s : Finset ι) (N : ℕ) (ψ : Lp ℂ 2 (torusMeasure ι)) :
    hankelNorm (polyLp 2 (fejerPoly s N ψ)) ≤ hankelNorm ψ := by
  refine hankelNorm_le_iff.2 fun f g ↦ ?_
  rw [hankelForm_fejerPoly]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  have h1 (t : Torus ι) : ‖(fejerKernel s N t : ℂ) * hankelForm ψ (translatePoly t (f * g))‖ₑ ≤
      ENNReal.ofReal (fejerKernel s N t) * (hankelNorm ψ *
        (eLpNorm (polyFun f) 2 (torusMeasure ι) * eLpNorm (polyFun g) 2 (torusMeasure ι))) := by
    rw [eNorm_mul, map_mul, ← ofReal_norm (fejerKernel s N t : ℂ), Complex.norm_real,
      Real.norm_of_nonneg (fejerKernel_nonneg s N t), ← eLpNorm_translatePoly t f,
      ← eLpNorm_translatePoly t g]
    gcongr
    exact eNorm_hankelForm_mul_le _ _ _
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_mul_const _ (measurable_fejerKernel s N).ennreal_ofReal,
    lintegral_ofReal_fejerKernel, one_mul]

/-- A symbol is approximated by polynomials, without increasing the norm of the Hankel form. -/
theorem exists_poly_hankelNorm_le_and_norm_sub_lt (ψ : Lp ℂ 2 (torusMeasure ι))
    (p : MvPolynomial ι ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : MvPolynomial ι ℂ, hankelNorm (polyLp 2 r) ≤ hankelNorm ψ ∧
      ‖hankelForm (polyLp 2 r) p - hankelForm ψ p‖ < ε := by
  classical
  let s := p.support.biUnion Finsupp.support
  have h : Filter.Tendsto (fun N ↦ hankelForm (polyLp 2 (fejerPoly s N ψ)) p) Filter.atTop
      (nhds (hankelForm ψ p)) := by
    simp_rw [hankelForm_eq_sum_coeff _ p, hankelForm_fejerPoly_monomial]
    refine tendsto_finsetSum _ fun α hα ↦ ?_
    have h1 : (toFreq α).support ⊆ s :=
      Finsupp.support_mapRange.trans (Finset.subset_biUnion_of_mem Finsupp.support hα)
    have h2 := (Complex.continuous_ofReal.tendsto _).comp (tendsto_fejerFactor h1)
    simpa using (h2.mul_const (hankelForm ψ (MvPolynomial.monomial α 1))).const_mul (p.coeff α)
  obtain ⟨N, hN⟩ := ((Metric.tendsto_nhds.1 h) ε hε).exists
  exact ⟨_, hankelNorm_fejerPoly_le s N ψ, by rwa [← dist_eq_norm]⟩

/-- **`H_ψ` is a functional of norm `‖H_ψ‖` for the norm `‖·‖_{1,w}`**, on the polynomials. -/
theorem eNorm_hankelForm_le_weakNorm (ψ : Lp ℂ 2 (torusMeasure ι)) (p : MvPolynomial ι ℂ) :
    ‖hankelForm ψ p‖ₑ ≤ hankelNorm ψ * weakNorm (polyFun p) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨r, hr, hrp⟩ := exists_poly_hankelNorm_le_and_norm_sub_lt ψ p (ε := ε) hε
  have h1 : hankelForm (polyLp 2 r) p =
      ∫ θ, polyFun p θ * conj (polyFun r θ) ∂torusMeasure ι := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_polyLp (q := 2) r] with θ h
    rw [h]
  have h2 := eNorm_integral_mul_conj_polyFun_le_weakNorm r (polyFun p)
  rw [← h1] at h2
  calc ‖hankelForm ψ p‖ₑ
      = ‖hankelForm (polyLp 2 r) p + -(hankelForm (polyLp 2 r) p - hankelForm ψ p)‖ₑ := by
        congr 1; ring
    _ ≤ ‖hankelForm (polyLp 2 r) p‖ₑ + ‖-(hankelForm (polyLp 2 r) p - hankelForm ψ p)‖ₑ :=
        eNorm_add_le _ _
    _ ≤ hankelNorm ψ * weakNorm (polyFun p) + ε := by
        gcongr
        · exact h2.trans (by gcongr)
        · rw [eNorm_neg, ← ofReal_norm]
          exact (ENNReal.ofReal_le_ofReal hrp.le).trans (by simp)

end Nehari
