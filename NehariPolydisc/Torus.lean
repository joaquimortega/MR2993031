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

/-- For finitely many variables the measure of the torus is the usual product measure. -/
theorem torusMeasure_eq_pi [Fintype ι] :
    torusMeasure ι = Measure.pi fun _ ↦ AddCircle.haarAddCircle := by
  sorry

theorem measurable_torusChar (n : ι →₀ ℤ) : Measurable (torusChar n) := by
  sorry

theorem norm_torusChar (n : ι →₀ ℤ) (θ : Torus ι) : ‖torusChar n θ‖ = 1 := by
  sorry

theorem torusChar_add (m n : ι →₀ ℤ) (θ : Torus ι) :
    torusChar (m + n) θ = torusChar m θ * torusChar n θ := by
  sorry

theorem torusChar_neg (n : ι →₀ ℤ) (θ : Torus ι) : torusChar (-n) θ = conj (torusChar n θ) := by
  sorry

/-- A character is multiplicative on the torus. -/
theorem torusChar_apply_add (n : ι →₀ ℤ) (θ t : Torus ι) :
    torusChar n (θ + t) = torusChar n θ * torusChar n t := by
  sorry

/-- The integral of a character is `0`, except for the trivial one. -/
theorem integral_torusChar [DecidableEq ι] (n : ι →₀ ℤ) :
    ∫ θ, torusChar n θ ∂torusMeasure ι = if n = 0 then 1 else 0 := by
  sorry

/-- The measure of the torus is invariant under translations. -/
theorem measurePreserving_add_right_torus (t : Torus ι) :
    MeasurePreserving (fun θ ↦ θ + t) (torusMeasure ι) (torusMeasure ι) := by
  sorry

/-! ### Polynomials on the torus -/

theorem polyFun_monomial (α : ι →₀ ℕ) (c : ℂ) (θ : Torus ι) :
    polyFun (MvPolynomial.monomial α c) θ = c * torusChar (toFreq α) θ := by
  sorry

theorem polyFun_eq_sum (p : MvPolynomial ι ℂ) (θ : Torus ι) :
    polyFun p θ = ∑ α ∈ p.support, p.coeff α * torusChar (toFreq α) θ := by
  sorry

theorem measurable_polyFun (p : MvPolynomial ι ℂ) : Measurable (polyFun p) := by
  sorry

theorem exists_norm_polyFun_le (p : MvPolynomial ι ℂ) : ∃ C, ∀ θ, ‖polyFun p θ‖ ≤ C := by
  sorry

theorem memLp_polyFun (p : MvPolynomial ι ℂ) (q : ℝ≥0∞) : MemLp (polyFun p) q (torusMeasure ι) := by
  sorry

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

theorem coeFn_polyLp (p : MvPolynomial ι ℂ) : polyLp q p =ᵐ[torusMeasure ι] polyFun p :=
  MemLp.coeFn_toLp (memLp_polyFun p q)

theorem enorm_polyLp (p : MvPolynomial ι ℂ) :
    ‖polyLp q p‖ₑ = eLpNorm (polyFun p) q (torusMeasure ι) := by
  sorry

theorem polyLp_eq_of_ae_eq {f : Lp ℂ q (torusMeasure ι)} {p : MvPolynomial ι ℂ}
    (h : f =ᵐ[torusMeasure ι] polyFun p) : f = polyLp q p := by
  sorry

/-- `H^q` is the closure of the range of `polyLp`. -/
theorem hardySpace_eq : hardySpace ι q = (LinearMap.range (polyLp q)).topologicalClosure := by
  sorry

theorem polyLp_mem_hardySpace (p : MvPolynomial ι ℂ) : polyLp q p ∈ hardySpace ι q := by
  sorry

theorem exists_norm_sub_polyLp_lt {f : Lp ℂ q (torusMeasure ι)} (hf : f ∈ hardySpace ι q) {ε : ℝ}
    (hε : 0 < ε) : ∃ p : MvPolynomial ι ℂ, ‖f - polyLp q p‖ < ε := by
  sorry

end

/-! ### Orthogonality and the functional `H_ψ` -/

theorem hankelForm_eq_inner (ψ : Lp ℂ 2 (torusMeasure ι)) (p : MvPolynomial ι ℂ) :
    hankelForm ψ p = inner ℂ ψ (polyLp 2 p) := by
  sorry

/-- The functional of a polynomial, in terms of the coefficients. -/
theorem hankelForm_polyLp (r p : MvPolynomial ι ℂ) :
    hankelForm (polyLp 2 r) p = ∑ α ∈ p.support, p.coeff α * conj (r.coeff α) := by
  sorry

theorem norm_polyLp_two_sq (p : MvPolynomial ι ℂ) :
    ‖polyLp 2 p‖ ^ 2 = ∑ α ∈ p.support, ‖p.coeff α‖ ^ 2 := by
  sorry

/-- A polynomial that vanishes almost everywhere on the torus is `0`. -/
theorem eLpNorm_polyFun_eq_zero {q : ℝ≥0∞} (hq : q ≠ 0) {p : MvPolynomial ι ℂ} :
    eLpNorm (polyFun p) q (torusMeasure ι) = 0 ↔ p = 0 := by
  sorry

theorem hardySpace_ext {ψ ψ' : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2)
    (hψ' : ψ' ∈ hardySpace ι 2) (h : ∀ p, hankelForm ψ p = hankelForm ψ' p) : ψ = ψ' := by
  sorry

theorem hankelForm_rieszProjection (φ : Lp ℂ 2 (torusMeasure ι)) (p : MvPolynomial ι ℂ) :
    hankelForm (rieszProjection ι φ) p = hankelForm φ p := by
  sorry

/-- `P₊ φ = ψ` means that `φ` and `ψ` define the same functional on the polynomials. -/
theorem rieszProjection_eq_iff {φ ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2) :
    rieszProjection ι φ = ψ ↔ ∀ p, hankelForm φ p = hankelForm ψ p := by
  sorry

theorem rieszProjection_mem (φ : Lp ℂ 2 (torusMeasure ι)) :
    rieszProjection ι φ ∈ hardySpace ι 2 := by
  sorry

end Nehari
