/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import NehariPolydisc.Approximation
import TauCeti.Analysis.Complex.UniformLimit

/-!
# Hardy spaces in terms of Fourier and Taylor coefficients

In `Defs.lean` the space `H^q(𝔻^d)` is the closure of the polynomials in `L^q(𝕋^d)`. Here it is
proved that this is the space of the functions of `L^q` whose Fourier coefficients vanish outside
`ℕ^d`, and that `H²` corresponds to the holomorphic functions in the polydisc with square-summable
Taylor coefficients.

## Implementation notes

The description of `H^q` by Fourier coefficients is proved for finitely many variables only. The
Fejér mean of a trigonometric polynomial is a Bochner integral of its translations in `L^q`, so
it does not increase the norm; the density of the trigonometric polynomials gives the general case.
The description of `H²` by the monomials holds for every index type. The holomorphy of the power
series uses `TendstoUniformlyOn.differentiableOn` of Tau Ceti, since Mathlib's theorem on series is
for one variable.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace Nehari

variable {ι : Type*}

/-- The Fourier coefficient of frequency `n`. -/
def torusCoeff (f : Torus ι → ℂ) (n : ι →₀ ℤ) : ℂ :=
  ∫ θ, conj (torusChar n θ) * f θ ∂torusMeasure ι

section

variable {q : ℝ≥0∞} [Fact (1 ≤ q)]

/-- The characters belong to every `L^q(𝕋^ι)`. -/
private theorem memLp_torusChar (n : ι →₀ ℤ) (q : ℝ≥0∞) : MemLp (torusChar n) q (torusMeasure ι) :=
  .of_bound (measurable_torusChar n).aestronglyMeasurable 1
    (.of_forall fun θ ↦ (norm_torusChar n θ).le)

/-- The characters as elements of `L^q(𝕋^ι)`. -/
private def charLp (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ι →₀ ℤ) : Lp ℂ q (torusMeasure ι) :=
  (memLp_torusChar n q).toLp

/-- The class of a character in `L^q` is represented by the character. -/
private theorem coeFn_charLp (n : ι →₀ ℤ) : charLp q n =ᵐ[torusMeasure ι] torusChar n :=
  MemLp.coeFn_toLp _

/-- A function of `L^q`, `q ≥ 1`, is integrable. -/
private theorem integrable_coeFn_lp (f : Lp ℂ q (torusMeasure ι)) : Integrable f (torusMeasure ι) :=
  (Lp.memLp f).integrable Fact.out

/-- The Fourier coefficient of frequency `n` as a continuous linear functional on `L^q`. -/
private def coeffCLM (q : ℝ≥0∞) [Fact (1 ≤ q)] (n : ι →₀ ℤ) :
    Lp ℂ q (torusMeasure ι) →L[ℂ] ℂ := by
  have hint (f : Lp ℂ q (torusMeasure ι)) :
      Integrable (fun θ ↦ conj (torusChar n θ) * f θ) (torusMeasure ι) :=
    (integrable_coeFn_lp f).bdd_mul (c := 1)
      (Complex.continuous_conj.measurable.comp (measurable_torusChar n)).aestronglyMeasurable
      (.of_forall fun θ ↦ by simp [norm_torusChar])
  refine LinearMap.mkContinuous
    { toFun := fun f ↦ torusCoeff f n
      map_add' := fun f g ↦ ?_
      map_smul' := fun c f ↦ ?_ } 1 fun f ↦ ?_
  · rw [torusCoeff, torusCoeff, torusCoeff, ← integral_add (hint f) (hint g)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add f g] with θ hθ
    rw [hθ, Pi.add_apply, mul_add]
  · rw [torusCoeff, torusCoeff, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c f] with θ hθ
    rw [hθ, Pi.smul_apply, smul_eq_mul]
    ring
  · change ‖torusCoeff f n‖ ≤ 1 * ‖f‖
    rw [one_mul, torusCoeff]
    refine (norm_integral_le_integral_norm _).trans ?_
    have h1 : ∫ θ, ‖conj (torusChar n θ) * f θ‖ ∂torusMeasure ι = ∫ θ, ‖f θ‖ ∂torusMeasure ι := by
      simp [norm_torusChar]
    rw [h1, integral_norm_eq_lintegral_eNorm (Lp.aestronglyMeasurable f), Lp.norm_def,
      ← eLpNorm_one_eq_lintegral_eNorm (Lp.aestronglyMeasurable f)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
      (eLpNorm_le_eLpNorm_of_exponent_le Fact.out)

/-- The functional `coeffCLM` computes the Fourier coefficient. -/
private theorem coeffCLM_apply (n : ι →₀ ℤ) (f : Lp ℂ q (torusMeasure ι)) :
    coeffCLM q n f = torusCoeff f n := rfl

/-- The characters are orthonormal for the Fourier coefficients. -/
private theorem torusCoeff_charLp [DecidableEq ι] (m n : ι →₀ ℤ) :
    torusCoeff (charLp q m) n = if m = n then 1 else 0 := by
  have : torusCoeff (charLp q m) n = ∫ θ, torusChar (-n + m) θ ∂torusMeasure ι := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_charLp (q := q) m] with θ hθ
    rw [hθ, torusChar_add, torusChar_neg]
  rw [this, integral_torusChar]
  simp only [neg_add_eq_zero, eq_comm]

/-- The translations do not change the norm of a trigonometric polynomial. -/
private theorem norm_sum_translate_charLp (s : Finset (ι →₀ ℤ)) (a : (ι →₀ ℤ) → ℂ) (t : Torus ι) :
    ‖∑ n ∈ s, (a n * torusChar n t) • charLp q n‖ = ‖∑ n ∈ s, a n • charLp q n‖ := by
  have key (b : (ι →₀ ℤ) → ℂ) : (∑ n ∈ s, b n • charLp q n : Lp ℂ q (torusMeasure ι))
      =ᵐ[torusMeasure ι] fun θ ↦ ∑ n ∈ s, b n * torusChar n θ := by
    classical
    induction s using Finset.induction_on with
    | empty =>
      filter_upwards with θ
      simp
    | insert m s hm ih =>
      rw [Finset.sum_insert hm]
      filter_upwards [Lp.coeFn_add (b m • charLp q m) (∑ n ∈ s, b n • charLp q n), ih,
        Lp.coeFn_smul (b m) (charLp q m), coeFn_charLp (q := q) m] with θ h1 h2 h3 h4
      rw [h1, Pi.add_apply, h2, h3, Pi.smul_apply, h4, Finset.sum_insert hm, smul_eq_mul]
  rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (key _), eLpNorm_congr_ae (key _),
    ← eLpNorm_comp_measurePreserving (g := fun θ ↦ ∑ n ∈ s, a n * torusChar n θ)
      (Finset.measurable_fun_sum s fun n _ ↦
        (measurable_torusChar n).const_mul _).aestronglyMeasurable
      (measurePreserving_add_right_torus t)]
  congr 2
  ext θ
  exact Finset.sum_congr rfl fun n _ ↦ by
    simp only [torusChar_apply_add]; ring

/-- The Fejér means do not increase the norm of a trigonometric polynomial: the mean is a Bochner
integral of translations. -/
private theorem norm_sum_fejerFactor_le (F : Finset ι) (N : ℕ) (s : Finset (ι →₀ ℤ))
    (a : (ι →₀ ℤ) → ℂ) :
    ‖∑ n ∈ s, (a n * fejerFactor F N n) • charLp q n‖ ≤ ‖∑ n ∈ s, a n • charLp q n‖ := by
  obtain ⟨C, hC⟩ := exists_fejerKernel_le F N
  have hK : Integrable (fejerKernel F N) (torusMeasure ι) :=
    .of_bound (measurable_fejerKernel F N).aestronglyMeasurable C (.of_forall fun t ↦ by
      rw [Real.norm_of_nonneg (fejerKernel_nonneg F N t)]; exact hC t)
  have hKn (n : ι →₀ ℤ) :
      Integrable (fun t ↦ (fejerKernel F N t : ℂ) * torusChar n t) (torusMeasure ι) :=
    hK.ofReal.mul_bdd (c := 1) (measurable_torusChar n).aestronglyMeasurable
      (.of_forall fun θ ↦ (norm_torusChar n θ).le)
  have h1 : ∑ n ∈ s, (a n * fejerFactor F N n) • charLp q n =
      ∫ t, (fejerKernel F N t : ℂ) • ∑ n ∈ s, (a n * torusChar n t) • charLp q n
        ∂torusMeasure ι := by
    have h2 (t : Torus ι) : (fejerKernel F N t : ℂ) • ∑ n ∈ s,
        (a n * torusChar n t) • charLp q n =
        ∑ n ∈ s, ((fejerKernel F N t : ℂ) * torusChar n t) • (a n • charLp q n) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [smul_smul, smul_smul]
      congr 1
      ring
    simp_rw [h2]
    rw [integral_finsetSum _ fun n _ ↦ (hKn n).smul_const _]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_smul_const, integral_fejerKernel_mul_torusChar, smul_smul, mul_comm]
  rw [h1]
  refine (norm_integral_le_of_norm_le (hK.mul_const ‖∑ n ∈ s, a n • charLp q n‖)
    (.of_forall fun t ↦ ?_)).trans_eq ?_
  · rw [norm_smul, norm_sum_translate_charLp, Complex.norm_real,
      Real.norm_of_nonneg (fejerKernel_nonneg F N t)]
  · rw [integral_mul_const, integral_fejerKernel, one_mul]

/-- The trigonometric polynomials are dense in `L^q`, `q < ∞`. -/
private theorem topologicalClosure_span_charLp [Finite ι] (hq : q ≠ ∞) :
    (Submodule.span ℂ (Set.range (charLp (ι := ι) q))).topologicalClosure = ⊤ := by
  have := Fintype.ofFinite ι
  have h := @UnitAddTorus.span_mFourierLp_closure_eq_top ι _ q _ hq
  have key : ∀ μ : Measure (Torus ι), ∀ _ : IsProbabilityMeasure μ,
      μ = Measure.pi (fun _ ↦ AddCircle.haarAddCircle) →
      ∀ hm : ∀ n : ι →₀ ℤ, MemLp (torusChar n) q μ,
      (Submodule.span ℂ (Set.range fun n ↦ (hm n).toLp)).topologicalClosure = ⊤ := by
    rintro μ _ rfl hm
    rw [← top_le_iff, ← h]
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro _ ⟨n, rfl⟩
    refine ⟨Finsupp.equivFunOnFinite.symm n, ?_⟩
    refine Lp.ext ((MemLp.coeFn_toLp _).trans ?_)
    refine EventuallyEq.trans (.of_eq ?_) (UnitAddTorus.coeFn_mFourierLp q n).symm
    ext θ
    simp [torusChar, UnitAddTorus.mFourier, Finsupp.prod_fintype]
  exact key _ inferInstance torusMeasure_eq_pi _

/-- The Fejér mean `f ↦ ∑ m(n) f̂(n) χ_n` as an operator on `L^q`. -/
private def fejerCLM (q : ℝ≥0∞) [Fact (1 ≤ q)] (F : Finset ι) (N : ℕ) :
    Lp ℂ q (torusMeasure ι) →L[ℂ] Lp ℂ q (torusMeasure ι) :=
  ∑ n ∈ (finite_fejerFactor_ne_zero F N).toFinset,
    (fejerFactor F N n : ℂ) • (coeffCLM q n).smulRight (charLp q n)

/-- The Fejér mean in terms of the Fourier coefficients. -/
private theorem fejerCLM_apply (F : Finset ι) (N : ℕ) (f : Lp ℂ q (torusMeasure ι)) :
    fejerCLM q F N f = ∑ n ∈ (finite_fejerFactor_ne_zero F N).toFinset,
      (fejerFactor F N n * torusCoeff f n) • charLp q n := by
  simp [fejerCLM, _root_.sum_apply, smul_smul, coeffCLM_apply]

/-- The Fejér mean multiplies a character by the factor of its frequency. -/
private theorem fejerCLM_charLp (F : Finset ι) (N : ℕ) (n : ι →₀ ℤ) :
    fejerCLM q F N (charLp q n) = (fejerFactor F N n : ℂ) • charLp q n := by
  classical
  rw [fejerCLM_apply]
  simp only [torusCoeff_charLp, mul_ite, mul_one, mul_zero, ite_smul, zero_smul]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at h
    simp [h]

/-- The Fejér means are contractions of `L^q`. -/
private theorem norm_fejerCLM_apply_le [Finite ι] (hq : q ≠ ∞) (F : Finset ι) (N : ℕ)
    (f : Lp ℂ q (torusMeasure ι)) : ‖fejerCLM q F N f‖ ≤ ‖f‖ := by
  have hf : f ∈ closure (Submodule.span ℂ (Set.range (charLp (ι := ι) q)) : Set _) := by
    have : f ∈ (Submodule.span ℂ (Set.range (charLp (ι := ι) q))).topologicalClosure := by
      rw [topologicalClosure_span_charLp hq]; trivial
    exact this
  refine closure_minimal (s := (Submodule.span ℂ (Set.range (charLp (ι := ι) q)) : Set _))
    (t := {f | ‖fejerCLM q F N f‖ ≤ ‖f‖}) (fun g hg ↦ ?_)
    (isClosed_le (by fun_prop) continuous_norm) hf
  obtain ⟨c, rfl⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 hg
  change ‖fejerCLM q F N (∑ n ∈ c.support, c n • charLp q n)‖ ≤
    ‖∑ n ∈ c.support, c n • charLp q n‖
  rw [map_sum]
  simp_rw [map_smul, fejerCLM_charLp, smul_smul]
  exact norm_sum_fejerFactor_le F N _ _

/-- The Fejér means of `f ∈ L^q` converge to `f` in `L^q`. -/
private theorem tendsto_fejerCLM [Fintype ι] (hq : q ≠ ∞) (f : Lp ℂ q (torusMeasure ι)) :
    Tendsto (fun N ↦ fejerCLM q Finset.univ N f) atTop (𝓝 f) := by
  have hspan (g) (hg : g ∈ Submodule.span ℂ (Set.range (charLp (ι := ι) q))) :
      Tendsto (fun N ↦ fejerCLM q Finset.univ N g) atTop (𝓝 g) := by
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨n, rfl⟩ := hx
      simp_rw [fejerCLM_charLp]
      have h1 : Tendsto (fun N ↦ (fejerFactor Finset.univ N n : ℂ)) atTop (𝓝 1) :=
        (Complex.continuous_ofReal.tendsto _).comp
          (tendsto_fejerFactor (Finset.subset_univ n.support))
      simpa using h1.smul_const (charLp q n)
    | zero => simp
    | add x y _ _ hx hy => simpa using hx.add hy
    | smul c x _ hx => simpa using hx.const_smul c
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hf : f ∈ (Submodule.span ℂ (Set.range (charLp (ι := ι) q))).topologicalClosure := by
    rw [topologicalClosure_span_charLp hq]; trivial
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 hf (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 (hspan g hg) (ε / 3) (by positivity)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have h1 := norm_fejerCLM_apply_le hq Finset.univ N (f - g)
  rw [map_sub, ← dist_eq_norm, ← dist_eq_norm] at h1
  have h2 := hN₀ N hN
  have h3 := dist_triangle4 (fejerCLM q Finset.univ N f) (fejerCLM q Finset.univ N g) g f
  rw [dist_comm g f] at h3
  linarith

/-- In `L^q` the monomial `z^α` is the character of the frequency `α`. -/
private theorem polyLp_monomial_eq_charLp (α : ι →₀ ℕ) :
    polyLp q (MvPolynomial.monomial α 1) = charLp q (toFreq α) := by
  refine Lp.ext ((coeFn_polyLp _).trans
    (EventuallyEq.trans (.of_eq ?_) (coeFn_charLp _).symm))
  ext θ
  simp [polyFun_monomial]

end

/-- **`H^q(𝔻^d)` is the space of the functions of `L^q(𝕋^d)` with Fourier coefficients in
`ℕ^d`**, `1 ≤ q < ∞`. -/
theorem mem_hardySpace_iff [Finite ι] {q : ℝ≥0∞} [Fact (1 ≤ q)] (hq : q ≠ ∞)
    (f : Lp ℂ q (torusMeasure ι)) :
    f ∈ hardySpace ι q ↔ ∀ n : ι →₀ ℤ, (∃ i, n i < 0) → torusCoeff f n = 0 := by
  classical
  have := Fintype.ofFinite ι
  constructor
  · intro hf n ⟨i, hi⟩
    rw [hardySpace_eq] at hf
    refine closure_minimal (t := {f | coeffCLM q n f = 0}) ?_
      (isClosed_eq (by fun_prop) continuous_const) hf
    rintro _ ⟨p, rfl⟩
    rw [Set.mem_ofPred_eq, p.as_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    have h1 : (MvPolynomial.monomial α (p.coeff α) : MvPolynomial ι ℂ) =
        p.coeff α • MvPolynomial.monomial α 1 := by simp [MvPolynomial.smul_monomial]
    rw [h1, map_smul, map_smul, polyLp_monomial_eq_charLp, coeffCLM_apply,
      torusCoeff_charLp, ite_eq_right, smul_zero]
    rintro rfl
    simp [toFreq] at hi
    omega
  · intro h
    have hc : IsClosed (hardySpace ι q : Set (Lp ℂ q (torusMeasure ι))) :=
      Submodule.isClosed_topologicalClosure _
    refine hc.mem_of_tendsto (tendsto_fejerCLM hq f) (.of_forall fun N ↦ ?_)
    rw [fejerCLM_apply]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    by_cases hn : ∃ i, n i < 0
    · simp [h n hn]
    · push Not at hn
      have h1 : n = toFreq (n.mapRange Int.toNat rfl) := by
        ext i
        simp [toFreq, hn i]
      rw [h1, ← polyLp_monomial_eq_charLp]
      exact Submodule.smul_mem _ _ (polyLp_mem_hardySpace _)

/-- The monomial `z^α` as an element of the Hilbert space `H²`. -/
private def monomialHardy (α : ι →₀ ℕ) : hardySpace ι 2 :=
  ⟨polyLp 2 (MvPolynomial.monomial α 1), polyLp_mem_hardySpace _⟩

/-- The Fourier coefficient of frequency `α ∈ ℕ^ι` is the inner product with `z^α`. -/
private theorem torusCoeff_toFreq_eq_inner (f : Lp ℂ 2 (torusMeasure ι)) (α : ι →₀ ℕ) :
    torusCoeff f (toFreq α) = inner ℂ (polyLp 2 (MvPolynomial.monomial α 1)) f := by
  rw [L2.inner_def, torusCoeff]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_polyLp (q := 2) (MvPolynomial.monomial α (1 : ℂ))] with θ hθ
  rw [hθ, polyFun_monomial, one_mul, RCLike.inner_apply, mul_comm]

/-- The monomials are orthonormal in `H²`. -/
private theorem orthonormal_monomialHardy : Orthonormal ℂ (monomialHardy (ι := ι)) := by
  classical
  rw [orthonormal_iff_ite]
  intro α β
  change inner ℂ (polyLp 2 (MvPolynomial.monomial α 1)) (polyLp 2 (MvPolynomial.monomial β 1)) = _
  rw [← hankelForm_eq_inner, hankelForm_polyLp, MvPolynomial.support_monomial,
    ite_eq_right one_ne_zero, Finset.sum_singleton, MvPolynomial.coeff_monomial,
    MvPolynomial.coeff_monomial, ite_eq_left rfl, one_mul]
  split_ifs <;> simp

/-- The monomials span a dense subspace of `H²`. -/
private theorem span_monomialHardy_dense :
    ⊤ ≤ (Submodule.span ℂ (Set.range (monomialHardy (ι := ι)))).topologicalClosure := by
  intro f _
  change f ∈ closure _
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_norm_sub_polyLp_lt f.property hε
  refine ⟨⟨polyLp 2 p, polyLp_mem_hardySpace p⟩, ?_, by rwa [dist_eq_norm]⟩
  have h : (⟨polyLp 2 p, polyLp_mem_hardySpace p⟩ : hardySpace ι 2) =
      ∑ α ∈ p.support, p.coeff α • monomialHardy α := by
    refine Subtype.ext ?_
    conv_lhs => simp only []; rw [p.as_sum]
    rw [map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [Submodule.coe_smul, monomialHardy, ← map_smul]
    simp [MvPolynomial.smul_monomial]
  rw [h]
  exact Submodule.sum_mem _ fun α _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨α, rfl⟩)

/-- The Hilbert basis of the monomials in `H²`. -/
private def monomialBasis (ι : Type*) : HilbertBasis (ι →₀ ℕ) ℂ (hardySpace ι 2) :=
  .mk orthonormal_monomialHardy span_monomialHardy_dense

/-- The coordinates in the basis of monomials are the Fourier coefficients. -/
private theorem monomialBasis_repr (f : hardySpace ι 2) (α : ι →₀ ℕ) :
    (monomialBasis ι).repr f α = torusCoeff (f : Lp ℂ 2 (torusMeasure ι)) (toFreq α) := by
  rw [HilbertBasis.repr_apply_apply, monomialBasis, HilbertBasis.coe_mk, torusCoeff_toFreq_eq_inner]
  rfl

/-- Parseval's identity in `H²`. -/
theorem hasSum_norm_sq_torusCoeff {f : Lp ℂ 2 (torusMeasure ι)} (hf : f ∈ hardySpace ι 2) :
    HasSum (fun α : ι →₀ ℕ ↦ ‖torusCoeff f (toFreq α)‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := 2) (by simp) ((monomialBasis ι).repr ⟨f, hf⟩)
  simp only [monomialBasis_repr, LinearIsometryEquiv.norm_map, ENNReal.toReal_ofNat] at h
  exact_mod_cast h

/-- Every square-summable family is the family of coefficients of a unique function of `H²`. -/
theorem existsUnique_mem_hardySpace_torusCoeff_eq {c : (ι →₀ ℕ) → ℂ}
    (hc : Summable fun α ↦ ‖c α‖ ^ 2) :
    ∃! f : Lp ℂ 2 (torusMeasure ι), f ∈ hardySpace ι 2 ∧ ∀ α, torusCoeff f (toFreq α) = c α := by
  have hc2 : Memℓp c 2 := (memℓp_gen_iff (by simp)).2 (by simpa using hc)
  let f := (monomialBasis ι).repr.symm ⟨c, hc2⟩
  refine ⟨f, ⟨f.property, fun α ↦ ?_⟩, ?_⟩
  · rw [← monomialBasis_repr]
    simp [f]
  · rintro g ⟨hg, hgc⟩
    have h1 : (⟨g, hg⟩ : hardySpace ι 2) = f := by
      refine (monomialBasis ι).repr.injective (lp.ext (funext fun α ↦ ?_))
      rw [monomialBasis_repr, hgc]
      simp [f]
    exact congrArg Subtype.val h1

/-- The Fourier coefficients of `f ∈ L²` of frequencies in `ℕ^ι` are bounded by `‖f‖`. -/
private theorem norm_torusCoeff_toFreq_le (f : Lp ℂ 2 (torusMeasure ι)) (α : ι →₀ ℕ) :
    ‖torusCoeff f (toFreq α)‖ ≤ ‖f‖ := by
  rw [torusCoeff_toFreq_eq_inner]
  refine (norm_inner_le_norm _ _).trans ?_
  have : ‖polyLp 2 (MvPolynomial.monomial α (1 : ℂ))‖ = 1 :=
    (orthonormal_monomialHardy (ι := ι)).1 α
  rw [this, one_mul]

/-- The geometric series in several variables converges. -/
private theorem summable_prod_pow {d : ℕ} {r : Fin d → ℝ} (h0 : ∀ i, 0 ≤ r i) (h1 : ∀ i, r i < 1) :
    Summable fun α : Fin d →₀ ℕ ↦ ∏ i, r i ^ α i := by
  classical
  refine summable_of_sum_le (c := ∏ i, (1 - r i)⁻¹)
    (fun α ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (h0 i) _) fun s ↦ ?_
  let n := s.sup fun α ↦ ∑ i, α i
  have hs : s.map (Finsupp.equivFunOnFinite.toEmbedding) ⊆
      Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1) := by
    intro f hf
    obtain ⟨α, hα, rfl⟩ := Finset.mem_map.1 hf
    rw [Fintype.mem_piFinset]
    intro i
    have h2 : ∑ i, α i ≤ n := Finset.le_sup (f := fun α : Fin d →₀ ℕ ↦ ∑ i, α i) hα
    have h3 : α i ≤ ∑ i, α i := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    simp only [Finset.mem_range]
    exact Nat.lt_succ_of_le (h3.trans h2)
  calc ∑ α ∈ s, ∏ i, r i ^ α i
      = ∑ f ∈ s.map (Finsupp.equivFunOnFinite.toEmbedding), ∏ i, r i ^ f i := by
        rw [Finset.sum_map]; rfl
    _ ≤ ∑ f ∈ Fintype.piFinset fun _ : Fin d ↦ Finset.range (n + 1), ∏ i, r i ^ f i :=
        Finset.sum_le_sum_of_subset_of_nonneg hs fun f _ _ ↦
          Finset.prod_nonneg fun i _ ↦ pow_nonneg (h0 i) _
    _ = ∏ i, ∑ k ∈ Finset.range (n + 1), r i ^ k := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ i, (1 - r i)⁻¹ := by
        gcongr with i
        · exact fun i _ ↦ Finset.sum_nonneg fun k _ ↦ pow_nonneg (h0 i) _
        rw [← tsum_geometric_of_lt_one (h0 i) (h1 i)]
        exact (summable_geometric_of_lt_one (h0 i) (h1 i)).sum_le_tsum _
          fun k _ ↦ pow_nonneg (h0 i) _

/-- A power series in `d` variables with bounded coefficients converges absolutely in the polydisc
to a holomorphic function. -/
private theorem differentiableOn_tsum_of_bounded_coeff {d : ℕ} {c : (Fin d →₀ ℕ) → ℂ} {M : ℝ}
    (hc : ∀ α, ‖c α‖ ≤ M) :
    (∀ z : Fin d → ℂ, (∀ i, ‖z i‖ < 1) →
        Summable fun α : Fin d →₀ ℕ ↦ ‖c α * α.prod fun i k ↦ z i ^ k‖) ∧
      DifferentiableOn ℂ (fun z : Fin d → ℂ ↦ ∑' α : Fin d →₀ ℕ, c α * α.prod fun i k ↦ z i ^ k)
        {z | ∀ i, ‖z i‖ < 1} := by
  have hprod (z : Fin d → ℂ) (α : Fin d →₀ ℕ) : (α.prod fun i k ↦ z i ^ k) = ∏ i, z i ^ α i :=
    Finsupp.prod_fintype _ _ (by simp)
  have hbd (r : Fin d → ℝ) (z : Fin d → ℂ) (hz : ∀ i, ‖z i‖ ≤ r i) (α : Fin d →₀ ℕ) :
      ‖c α * α.prod fun i k ↦ z i ^ k‖ ≤ M * ∏ i, r i ^ α i := by
    rw [hprod, norm_mul, norm_prod]
    have hM : 0 ≤ M := (norm_nonneg _).trans (hc α)
    simp only [norm_pow]
    gcongr with i
    · exact hc α
    · exact hz i
  refine ⟨fun z hz ↦ .of_nonneg_of_le (fun _ ↦ norm_nonneg _) (hbd _ z fun _ ↦ le_rfl)
    ((summable_prod_pow (fun _ ↦ norm_nonneg _) hz).mul_left M), fun z hz ↦ ?_⟩
  choose r hr hr1 using fun i ↦ exists_between (hz i)
  have hU : IsOpen {w : Fin d → ℂ | ∀ i, ‖w i‖ < r i} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const
  have h := (tendstoUniformlyOn_tsum (f := fun (α : Fin d →₀ ℕ) (w : Fin d → ℂ) ↦
      c α * α.prod fun i k ↦ w i ^ k)
    ((summable_prod_pow (fun i ↦ (norm_nonneg _).trans (hr i).le) hr1).mul_left M)
    (s := {w : Fin d → ℂ | ∀ i, ‖w i‖ < r i})
    fun α w hw ↦ hbd r w (fun i ↦ (hw i).le) α).differentiableOn
    (.of_forall fun s ↦ .fun_sum fun α _ ↦ by
      simp only [hprod]
      exact Differentiable.differentiableOn (by fun_prop)) hU
  exact (h.differentiableAt (hU.mem_nhds hr)).differentiableWithinAt

/-- The power series with the coefficients of a function `f` of `H²(𝔻^d)` converges in the polydisc
to a holomorphic function. This is true for every `f` in `L²(𝕋^d)`, with its Fourier coefficients of
frequencies in `ℕ^d`. -/
theorem summable_and_differentiableOn_torusCoeff {d : ℕ} (f : Lp ℂ 2 (torusMeasure (Fin d))) :
    (∀ z : Fin d → ℂ, (∀ i, ‖z i‖ < 1) →
        Summable fun α : Fin d →₀ ℕ ↦ ‖torusCoeff f (toFreq α) * α.prod fun i k ↦ z i ^ k‖) ∧
      DifferentiableOn ℂ
        (fun z : Fin d → ℂ ↦ ∑' α : Fin d →₀ ℕ,
          torusCoeff f (toFreq α) * α.prod fun i k ↦ z i ^ k)
        {z | ∀ i, ‖z i‖ < 1} :=
  differentiableOn_tsum_of_bounded_coeff (norm_torusCoeff_toFreq_le f)

end Nehari
