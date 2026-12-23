/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import NehariPolydisc.Defs

/-!
# The torus, polynomials and Fourier coefficients

The characters of the torus are orthonormal; the holomorphic polynomials as elements of `L^q`; the
Riesz projection in terms of the functionals `H_ψ`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Nehari

variable {ι : Type*}

/-! ### Characters -/

/-- The character `∏ z_i ^ (n i)` of the torus. -/
def torusChar (n : ι →₀ ℤ) (θ : Torus ι) : ℂ :=
  n.prod fun i k ↦ AddCircle.fourier k (θ i)

/-- The frequency in `ι →₀ ℤ` of a multi-index. -/
def toFreq (α : ι →₀ ℕ) : ι →₀ ℤ :=
  α.mapRange (fun k : ℕ ↦ (k : ℤ)) rfl

/-- Different multi-indices have different frequencies. -/
theorem toFreq_injective : Function.Injective (toFreq (ι := ι)) :=
  Finsupp.mapRange_injective _ rfl Nat.cast_injective

/-- The coordinate `z = e^{2πix}` is a continuous function on the circle. -/
theorem continuous_toCircle_coe : Continuous fun x : UnitAddCircle ↦ (AddCircle.toCircle x : ℂ) :=
  continuous_induced_dom.comp AddCircle.continuous_toCircle

/-- For finitely many variables the measure of the torus is the usual product measure. -/
theorem torusMeasure_eq_pi [Fintype ι] :
    torusMeasure ι = Measure.pi fun _ ↦ AddCircle.haarAddCircle :=
  Measure.infinitePi_eq_pi _

/-- The characters are measurable functions on the torus. -/
theorem measurable_torusChar (n : ι →₀ ℤ) : Measurable (torusChar n) := by
  unfold torusChar Finsupp.prod
  exact Finset.measurable_fun_prod _ fun i _ ↦
    (AddCircle.fourier (n i)).continuous.measurable.comp (measurable_pi_apply i)

/-- The characters have modulus `1`. -/
theorem norm_torusChar (n : ι →₀ ℤ) (θ : Torus ι) : ‖torusChar n θ‖ = 1 := by
  simp [torusChar, Finsupp.prod, norm_prod, AddCircle.fourier_apply]

/-- The character of a sum of frequencies is the product of the characters. -/
theorem torusChar_add (m n : ι →₀ ℤ) (θ : Torus ι) :
    torusChar (m + n) θ = torusChar m θ * torusChar n θ :=
  Finsupp.prod_add_index' (fun _ ↦ AddCircle.fourier_zero) fun _ _ _ ↦ AddCircle.fourier_add

/-- The character of the opposite frequency is the complex conjugate. -/
theorem torusChar_neg (n : ι →₀ ℤ) (θ : Torus ι) : torusChar (-n) θ = conj (torusChar n θ) := by
  unfold torusChar
  rw [Finsupp.prod_neg_index (h := fun i k ↦ AddCircle.fourier k (θ i))
    fun _ ↦ AddCircle.fourier_zero]
  simp only [Finsupp.prod, map_prod, AddCircle.fourier_neg]

/-- A Fourier monomial on the circle is multiplicative. -/
private theorem fourier_apply_add (k : ℤ) (x y : UnitAddCircle) :
    AddCircle.fourier k (x + y) = AddCircle.fourier k x * AddCircle.fourier k y := by
  simp [AddCircle.fourier_apply, smul_add, AddCircle.toCircle_add]

/-- A character is multiplicative on the torus. -/
theorem torusChar_apply_add (n : ι →₀ ℤ) (θ t : Torus ι) :
    torusChar n (θ + t) = torusChar n θ * torusChar n t := by
  simp only [torusChar, Finsupp.prod, Pi.add_apply, fourier_apply_add, Finset.prod_mul_distrib]

/-- The measure of the torus is invariant under translations. -/
theorem measurePreserving_add_right_torus (t : Torus ι) :
    MeasurePreserving (fun θ ↦ θ + t) (torusMeasure ι) (torusMeasure ι) := by
  refine ⟨Measurable.of_eval fun i ↦ (measurable_pi_apply i).add_const _, ?_⟩
  unfold torusMeasure
  have := Measure.infinitePi_map_pi (fun _ : ι ↦ (AddCircle.haarAddCircle : Measure UnitAddCircle))
    (f := fun i x ↦ x + t i) (fun i ↦ measurable_id.add_const _)
  simp only [(measurePreserving_add_right (AddCircle.haarAddCircle : Measure UnitAddCircle)
    _).map_eq] at this
  exact this

/-- The integral of a character is `0`, except for the trivial one. -/
theorem integral_torusChar [DecidableEq ι] (n : ι →₀ ℤ) :
    ∫ θ, torusChar n θ ∂torusMeasure ι = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [torusChar]
  · obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra! H; exact h (Finsupp.ext H)
    set t : Torus ι := Pi.single i (((1 : ℝ) / 2 / (n i : ℝ) : ℝ) : UnitAddCircle) with ht
    have h1 : torusChar n t = -1 := by
      unfold torusChar Finsupp.prod
      rw [Finset.prod_eq_single i]
      · have := AddCircle.fourier_add_half_inv_index (T := (1 : ℝ)) hi one_pos 0
        simpa [ht] using this
      · intro j _ hj
        simp [ht, Pi.single_eq_of_ne hj, AddCircle.fourier_apply]
      · intro hh; exact absurd (Finsupp.notMem_support_iff.mp hh) hi
    have h2 : ∫ θ, torusChar n (θ + t) ∂torusMeasure ι = ∫ θ, torusChar n θ ∂torusMeasure ι := by
      have hm := measurePreserving_add_right_torus t
      rw [← integral_map hm.measurable.aemeasurable
        (measurable_torusChar n).aestronglyMeasurable, hm.map_eq]
    simp only [torusChar_apply_add, h1, mul_neg, mul_one, integral_neg] at h2
    exact self_eq_neg.mp h2.symm

/-! ### Polynomials on the torus -/

/-- On the torus a monomial is a multiple of the character of its frequency. -/
theorem polyFun_monomial (α : ι →₀ ℕ) (c : ℂ) (θ : Torus ι) :
    polyFun (MvPolynomial.monomial α c) θ = c * torusChar (toFreq α) θ := by
  unfold polyFun torusChar toFreq
  rw [MvPolynomial.eval_monomial,
    Finsupp.prod_mapRange_index (h := fun i k ↦ AddCircle.fourier k (θ i))
      fun _ ↦ AddCircle.fourier_zero]
  simp [Finsupp.prod, AddCircle.fourier_apply, AddCircle.toCircle_nsmul]

/-- A polynomial on the torus is a finite Fourier series with frequencies in `ℕ^ι`. -/
theorem polyFun_eq_sum (p : MvPolynomial ι ℂ) (θ : Torus ι) :
    polyFun p θ = ∑ α ∈ p.support, p.coeff α * torusChar (toFreq α) θ := by
  conv_lhs => rw [p.as_sum]
  simp only [← polyFun_monomial]
  exact map_sum _ _ _

/-- The values of a product of polynomials are the products of the values. -/
theorem polyFun_mul (f g : MvPolynomial ι ℂ) (θ : Torus ι) :
    polyFun (f * g) θ = polyFun f θ * polyFun g θ :=
  map_mul _ _ _

/-- Polynomials are measurable functions on the torus. -/
theorem measurable_polyFun (p : MvPolynomial ι ℂ) : Measurable (polyFun p) := by
  rw [funext (polyFun_eq_sum p)]
  exact Finset.measurable_fun_sum _ fun α _ ↦ (measurable_torusChar _).const_mul _

/-- Polynomials are bounded on the torus. -/
theorem exists_norm_polyFun_le (p : MvPolynomial ι ℂ) : ∃ C, ∀ θ, ‖polyFun p θ‖ ≤ C := by
  refine ⟨∑ α ∈ p.support, ‖p.coeff α‖, fun θ ↦ ?_⟩
  rw [polyFun_eq_sum]
  exact (norm_sum_le _ _).trans (by simp [norm_torusChar])

/-- Polynomials belong to every `L^q(𝕋^ι)`. -/
theorem memLp_polyFun (p : MvPolynomial ι ℂ) (q : ℝ≥0∞) :
    MemLp (polyFun p) q (torusMeasure ι) := by
  obtain ⟨C, hC⟩ := exists_norm_polyFun_le p
  exact MemLp.of_bound (measurable_polyFun p).aestronglyMeasurable C (.of_forall hC)

/-- The `L^q` norm of a polynomial on the torus is finite. -/
theorem eLpNorm_polyFun_ne_top (p : MvPolynomial ι ℂ) (q : ℝ≥0∞) :
    eLpNorm (polyFun p) q (torusMeasure ι) ≠ ∞ :=
  (memLp_polyFun p q).eLpNorm_ne_top

/-- The `L^q` norm of polynomials is homogeneous. -/
theorem eLpNorm_polyFun_smul (c : ℂ) (p : MvPolynomial ι ℂ) (q : ℝ≥0∞) :
    eLpNorm (polyFun (c • p)) q (torusMeasure ι) =
      ‖c‖ₑ * eLpNorm (polyFun p) q (torusMeasure ι) := by
  rw [← eLpNorm_const_smul]
  congr 1
  ext θ
  simp [polyFun, MvPolynomial.smul_eval]

/-- The constant polynomial `1` has norm `1` in every `L^q(𝕋^ι)`, `q ≠ 0`. -/
theorem eLpNorm_polyFun_one (q : ℝ≥0∞) (hq : q ≠ 0) :
    eLpNorm (polyFun (1 : MvPolynomial ι ℂ)) q (torusMeasure ι) = 1 := by
  have : polyFun (1 : MvPolynomial ι ℂ) = fun _ ↦ 1 := by ext θ; simp [polyFun]
  rw [this, eLpNorm_const _ hq (NeZero.ne _)]
  simp

/-- The holomorphic polynomials as elements of `L^q(𝕋^ι)`. -/
def polyLp (q : ℝ≥0∞) [Fact (1 ≤ q)] :
    MvPolynomial ι ℂ →ₗ[ℂ] Lp ℂ q (torusMeasure ι) where
  toFun p := (memLp_polyFun p q).toLp
  map_add' p r := by
    rw [← MemLp.toLp_add]
    congr 1
    ext θ
    simp [polyFun]
  map_smul' c p := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    congr 1
    ext θ
    simp [polyFun, MvPolynomial.smul_eval]

section

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The class of a polynomial in `L^q` is represented by the polynomial. -/
theorem coeFn_polyLp (p : MvPolynomial ι ℂ) : polyLp q p =ᵐ[torusMeasure ι] polyFun p :=
  MemLp.coeFn_toLp (memLp_polyFun p q)

/-- The norm of a polynomial in `L^q` is its `L^q` seminorm on the torus. -/
theorem eNorm_polyLp (p : MvPolynomial ι ℂ) :
    ‖polyLp q p‖ₑ = eLpNorm (polyFun p) q (torusMeasure ι) :=
  Lp.eNorm_toLp (memLp_polyFun p q)

/-- An element of `L^q` that is a.e. equal to a polynomial is the class of this polynomial. -/
theorem polyLp_eq_of_ae_eq {f : Lp ℂ q (torusMeasure ι)} {p : MvPolynomial ι ℂ}
    (h : f =ᵐ[torusMeasure ι] polyFun p) : f = polyLp q p :=
  Lp.ext (h.trans (coeFn_polyLp p).symm)

/-- `H^q` is the closure of the range of `polyLp`. -/
theorem hardySpace_eq : hardySpace ι q = (LinearMap.range (polyLp q)).topologicalClosure := by
  unfold hardySpace
  congr 1
  ext f
  constructor
  · rintro ⟨p, hp⟩; exact ⟨p, (polyLp_eq_of_ae_eq hp).symm⟩
  · rintro ⟨p, rfl⟩; exact ⟨p, coeFn_polyLp p⟩

/-- Polynomials belong to `H^q`. -/
theorem polyLp_mem_hardySpace (p : MvPolynomial ι ℂ) : polyLp q p ∈ hardySpace ι q := by
  rw [hardySpace_eq]
  exact Submodule.le_topologicalClosure _ ⟨p, rfl⟩

/-- Polynomials are dense in `H^q`. -/
theorem exists_norm_sub_polyLp_lt {f : Lp ℂ q (torusMeasure ι)} (hf : f ∈ hardySpace ι q) {ε : ℝ}
    (hε : 0 < ε) : ∃ p : MvPolynomial ι ℂ, ‖f - polyLp q p‖ < ε := by
  rw [hardySpace_eq, ← SetLike.mem_coe, Submodule.topologicalClosure_coe,
    Metric.mem_closure_iff] at hf
  obtain ⟨_, ⟨p, rfl⟩, h⟩ := hf ε hε
  exact ⟨p, by rwa [← dist_eq_norm]⟩

end

/-! ### The inclusion of `L²` in `L¹` -/

/-- A function of `L²(𝕋^ι)` as an element of `L¹(𝕋^ι)`. -/
def inclLp (f : Lp ℂ 2 (torusMeasure ι)) : Lp ℂ 1 (torusMeasure ι) :=
  ((Lp.memLp f).mono_exponent one_le_two).toLp

/-- The inclusion of `L²` in `L¹` does not change the function. -/
theorem coeFn_inclLp (f : Lp ℂ 2 (torusMeasure ι)) : inclLp f =ᵐ[torusMeasure ι] f :=
  MemLp.coeFn_toLp _

/-- The inclusion of `L²` in `L¹` of the probability space `𝕋^ι` is a contraction. -/
theorem norm_inclLp_le (f : Lp ℂ 2 (torusMeasure ι)) : ‖inclLp f‖ ≤ ‖f‖ := by
  rw [inclLp, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
    (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)

/-- The Cauchy–Schwarz inequality for the product of two functions of `L²`. -/
theorem lintegral_eNorm_mul_le (g h : Lp ℂ 2 (torusMeasure ι)) :
    ∫⁻ θ, ‖g θ * h θ‖ₑ ∂torusMeasure ι ≤ ‖g‖ₑ * ‖h‖ₑ := by
  have h1 := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    (Lp.aestronglyMeasurable g) (Lp.aestronglyMeasurable h)
  refine lintegral_eNorm_le_eLpNorm_one.trans (h1.trans_eq ?_)
  rw [Lp.eNorm_def, Lp.eNorm_def]

/-! ### Orthogonality and the functional `H_ψ` -/

/-- The functional `H_ψ` is the inner product with `ψ`. -/
theorem hankelForm_eq_inner (ψ : Lp ℂ 2 (torusMeasure ι)) (p : MvPolynomial ι ℂ) :
    hankelForm ψ p = inner ℂ ψ (polyLp 2 p) := by
  rw [L2.inner_def]
  unfold hankelForm
  refine integral_congr_ae ?_
  filter_upwards [coeFn_polyLp (q := 2) p] with θ h
  rw [h, RCLike.inner_apply]

/-- `H_ψ` is linear: it commutes with multiplication by constants. -/
theorem hankelForm_smul (ψ : Lp ℂ 2 (torusMeasure ι)) (c : ℂ) (p : MvPolynomial ι ℂ) :
    hankelForm ψ (c • p) = c * hankelForm ψ p := by
  simp only [hankelForm_eq_inner, map_smul, inner_smul_right]

/-- `H_ψ` is additive in the symbol `ψ`, here for differences. -/
theorem hankelForm_sub (ψ ψ' : Lp ℂ 2 (torusMeasure ι)) (p : MvPolynomial ι ℂ) :
    hankelForm (ψ - ψ') p = hankelForm ψ p - hankelForm ψ' p := by
  simp only [hankelForm_eq_inner, inner_sub_left]

open scoped Classical in
/-- Monomials with different exponents are orthogonal in `L²(𝕋^ι)`. -/
private theorem inner_monomial (α β : ι →₀ ℕ) (a b : ℂ) :
    inner ℂ (polyLp 2 (MvPolynomial.monomial β b)) (polyLp 2 (MvPolynomial.monomial α a)) =
      if α = β then a * conj b else 0 := by
  rw [← hankelForm_eq_inner]
  unfold hankelForm
  have : ∀ᵐ θ ∂torusMeasure ι, polyFun (MvPolynomial.monomial α a) θ *
      conj (polyLp 2 (MvPolynomial.monomial β b) θ) =
      a * conj b * torusChar (toFreq α + -toFreq β) θ := by
    filter_upwards [coeFn_polyLp (q := 2) (MvPolynomial.monomial β b)] with θ h
    rw [h, polyFun_monomial, polyFun_monomial, torusChar_add, torusChar_neg, map_mul]
    ring
  rw [integral_congr_ae this, integral_const_mul, integral_torusChar]
  simp only [← sub_eq_add_neg, sub_eq_zero, toFreq_injective.eq_iff]
  split_ifs <;> simp

/-- The functional of a polynomial, in terms of the coefficients. -/
theorem hankelForm_polyLp (r p : MvPolynomial ι ℂ) :
    hankelForm (polyLp 2 r) p = ∑ α ∈ p.support, p.coeff α * conj (r.coeff α) := by
  classical
  rw [hankelForm_eq_inner]
  conv_lhs => rw [p.as_sum, r.as_sum]
  simp only [map_sum, sum_inner, inner_sum, inner_monomial]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · simp [MvPolynomial.notMem_support_iff.mp h]

/-- Parseval's identity for polynomials. -/
theorem norm_polyLp_two_sq (p : MvPolynomial ι ℂ) :
    ‖polyLp 2 p‖ ^ 2 = ∑ α ∈ p.support, ‖p.coeff α‖ ^ 2 := by
  have h := hankelForm_polyLp p p
  rw [hankelForm_eq_inner, inner_self_eq_norm_sq_to_K] at h
  simp only [RCLike.mul_conj] at h
  exact_mod_cast h

/-- A polynomial with norm `0` in `L²` is `0`. -/
private theorem polyLp_two_eq_zero {p : MvPolynomial ι ℂ} (h : polyLp 2 p = 0) : p = 0 := by
  have h2 := norm_polyLp_two_sq p
  rw [h, norm_zero, zero_pow two_ne_zero, eq_comm,
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity] at h2
  ext α
  by_cases hα : α ∈ p.support
  · simpa using h2 α hα
  · simpa using hα

/-- A polynomial that vanishes almost everywhere on the torus is `0`. -/
theorem eLpNorm_polyFun_eq_zero {q : ℝ≥0∞} (hq : q ≠ 0) {p : MvPolynomial ι ℂ} :
    eLpNorm (polyFun p) q (torusMeasure ι) = 0 ↔ p = 0 := by
  rw [eLpNorm_eq_zero_iff hq]
  constructor
  · intro h
    refine polyLp_two_eq_zero (Lp.ext ?_)
    exact (coeFn_polyLp p).trans (h.trans (Lp.coeFn_zero ℂ 2 _).symm)
  · rintro rfl
    exact .of_forall fun θ ↦ by simp [polyFun]

/-- A polynomial is determined by its class in `L^q(𝕋^ι)`. -/
theorem polyLp_injective {q : ℝ≥0∞} [Fact (1 ≤ q)] :
    Function.Injective (polyLp (ι := ι) q) := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  have h : eLpNorm (polyFun p) q (torusMeasure ι) = 0 := by rw [← eNorm_polyLp, hp]; simp
  exact (eLpNorm_polyFun_eq_zero (zero_lt_one.trans_le Fact.out).ne').mp h

/-- If `H_ψ` vanishes on the polynomials, then `ψ` is orthogonal to `H²`. -/
theorem mem_orthogonal_of_forall {ψ : Lp ℂ 2 (torusMeasure ι)} (h : ∀ p, hankelForm ψ p = 0) :
    ψ ∈ (hardySpace ι 2)ᗮ := by
  rw [hardySpace_eq, Submodule.orthogonal_closure, Submodule.mem_orthogonal']
  rintro _ ⟨p, rfl⟩
  rw [← hankelForm_eq_inner, h]

/-- A bound `M ‖p‖₂` for the inner products with the polynomials holds on all of `H²`. -/
theorem norm_inner_le_of_forall_polyLp {u : Lp ℂ 2 (torusMeasure ι)} {M : ℝ}
    (h : ∀ p, ‖(inner ℂ u (polyLp 2 p) : ℂ)‖ ≤ M * ‖polyLp 2 p‖) :
    ∀ x ∈ hardySpace ι 2, ‖(inner ℂ u x : ℂ)‖ ≤ M * ‖x‖ := by
  intro x hx
  rw [hardySpace_eq] at hx
  refine closure_minimal (t := {x : Lp ℂ 2 (torusMeasure ι) | ‖(inner ℂ u x : ℂ)‖ ≤ M * ‖x‖})
    ?_ ?_ hx
  · rintro _ ⟨p, rfl⟩
    exact h p
  · exact isClosed_le (by fun_prop) (by fun_prop)

/-- Two functions of `H²` with the same functional on the polynomials are equal. -/
theorem hardySpace_ext {ψ ψ' : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2)
    (hψ' : ψ' ∈ hardySpace ι 2) (h : ∀ p, hankelForm ψ p = hankelForm ψ' p) : ψ = ψ' := by
  have h1 : ψ - ψ' ∈ (hardySpace ι 2)ᗮ :=
    mem_orthogonal_of_forall fun p ↦ by rw [hankelForm_sub, h, sub_self]
  have h2 := (Submodule.mem_orthogonal _ _).mp h1 _ (Submodule.sub_mem _ hψ hψ')
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h2)

/-- The values of the Riesz projection are in `H²`. -/
theorem rieszProjection_mem (φ : Lp ℂ 2 (torusMeasure ι)) :
    rieszProjection ι φ ∈ hardySpace ι 2 :=
  Submodule.starProjection_apply_mem _ _

/-- The Riesz projection does not change the functional on the polynomials. -/
theorem hankelForm_rieszProjection (φ : Lp ℂ 2 (torusMeasure ι)) (p : MvPolynomial ι ℂ) :
    hankelForm (rieszProjection ι φ) p = hankelForm φ p := by
  have h := (Submodule.mem_orthogonal' _ _).mp
    (Submodule.sub_starProjection_mem_orthogonal (K := hardySpace ι 2) φ) _
    (polyLp_mem_hardySpace p)
  rw [inner_sub_left, sub_eq_zero] at h
  rw [hankelForm_eq_inner, hankelForm_eq_inner, h]
  rfl

/-- `P₊ φ = ψ` means that `φ` and `ψ` define the same functional on the polynomials. -/
theorem rieszProjection_eq_iff {φ ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2) :
    rieszProjection ι φ = ψ ↔ ∀ p, hankelForm φ p = hankelForm ψ p :=
  ⟨fun h p ↦ by rw [← h, hankelForm_rieszProjection], fun h ↦
    hardySpace_ext (rieszProjection_mem φ) hψ fun p ↦ by rw [hankelForm_rieszProjection, h]⟩

/-! ### Embeddings of the variables -/

variable {κ : Type*} (e : ι ↪ κ)

/-- The projection of the torus `𝕋^κ` on `𝕋^ι` preserves the measure. -/
theorem measurePreserving_comp_embedding :
    MeasurePreserving (fun θ : Torus κ ↦ θ ∘ e) (torusMeasure κ) (torusMeasure ι) := by
  classical
  have hm : Measurable fun θ : Torus κ ↦ θ ∘ e :=
    Measurable.of_eval fun i ↦ measurable_pi_apply (e i)
  refine ⟨hm, ?_⟩
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hpre : (fun θ : Torus κ ↦ θ ∘ e) ⁻¹' ((s : Set ι).pi t) =
      ((s.map e : Finset κ) : Set κ).pi (Function.extend e t fun _ ↦ Set.univ) := by
    ext θ
    simp [Set.mem_pi, e.injective.extend_apply]
  rw [Measure.map_apply hm (.pi s.countable_toSet ht), hpre, torusMeasure,
    Measure.infinitePi_pi]
  · simp [Finset.prod_map, e.injective.extend_apply]
  · intro k hk
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hk
    rw [e.injective.extend_apply]; exact ht i hi

end Nehari
