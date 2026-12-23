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

theorem fejerKernel_nonneg (s : Finset ι) (N : ℕ) (t : Torus ι) : 0 ≤ fejerKernel s N t := by
  sorry

theorem measurable_fejerKernel (s : Finset ι) (N : ℕ) : Measurable (fejerKernel s N) := by
  sorry

theorem exists_fejerKernel_le (s : Finset ι) (N : ℕ) : ∃ C, ∀ t, fejerKernel s N t ≤ C := by
  sorry

theorem integral_fejerKernel_mul_torusChar (s : Finset ι) (N : ℕ) (n : ι →₀ ℤ) :
    ∫ t, (fejerKernel s N t : ℂ) * torusChar n t ∂torusMeasure ι = fejerFactor s N n := by
  sorry

theorem integral_fejerKernel (s : Finset ι) (N : ℕ) :
    ∫ t, fejerKernel s N t ∂torusMeasure ι = 1 := by
  sorry

theorem finite_fejerFactor_ne_zero (s : Finset ι) (N : ℕ) :
    {n : ι →₀ ℤ | fejerFactor s N n ≠ 0}.Finite := by
  sorry

theorem tendsto_fejerFactor {s : Finset ι} {n : ι →₀ ℤ} (h : n.support ⊆ s) :
    Filter.Tendsto (fun N ↦ fejerFactor s N n) Filter.atTop (nhds 1) := by
  sorry

/-- The polynomial with the coefficients of `ψ` multiplied by the factors of the kernel. -/
def fejerPoly (s : Finset ι) (N : ℕ) (ψ : Lp ℂ 2 (torusMeasure ι)) : MvPolynomial ι ℂ :=
  ∑ α ∈ ((finite_fejerFactor_ne_zero s N).preimage
      (f := toFreq) (Finsupp.mapRange_injective _ rfl Nat.cast_injective).injOn).toFinset,
    MvPolynomial.monomial α
      (fejerFactor s N (toFreq α) * conj (hankelForm ψ (MvPolynomial.monomial α 1)))

theorem hankelForm_fejerPoly_monomial (s : Finset ι) (N : ℕ) (ψ : Lp ℂ 2 (torusMeasure ι))
    (γ : ι →₀ ℕ) : hankelForm (polyLp 2 (fejerPoly s N ψ)) (MvPolynomial.monomial γ 1) =
      fejerFactor s N (toFreq γ) * hankelForm ψ (MvPolynomial.monomial γ 1) := by
  sorry

/-- The average of the forms of the translations of `ψ`. -/
theorem hankelNorm_fejerPoly_le (s : Finset ι) (N : ℕ) (ψ : Lp ℂ 2 (torusMeasure ι)) :
    hankelNorm (polyLp 2 (fejerPoly s N ψ)) ≤ hankelNorm ψ := by
  sorry

/-- A symbol is approximated by polynomials, without increasing the norm of the Hankel form. -/
theorem exists_poly_hankelNorm_le_and_norm_sub_lt (ψ : Lp ℂ 2 (torusMeasure ι))
    (p : MvPolynomial ι ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : MvPolynomial ι ℂ, hankelNorm (polyLp 2 r) ≤ hankelNorm ψ ∧
      ‖hankelForm (polyLp 2 r) p - hankelForm ψ p‖ < ε := by
  sorry

/-- The form of a polynomial symbol on products of functions of `H²`. -/
theorem enorm_integral_mul_mul_conj_polyFun_le (r : MvPolynomial ι ℂ)
    {g h : Lp ℂ 2 (torusMeasure ι)} (hg : g ∈ hardySpace ι 2) (hh : h ∈ hardySpace ι 2) :
    ‖∫ θ, g θ * h θ * conj (polyFun r θ) ∂torusMeasure ι‖ₑ ≤
      hankelNorm (polyLp 2 r) * (‖g‖ₑ * ‖h‖ₑ) := by
  sorry

/-- The functional of a polynomial symbol is bounded by the weak norm. -/
theorem enorm_integral_mul_conj_polyFun_le_weakNorm (r : MvPolynomial ι ℂ) (f : Torus ι → ℂ) :
    ‖∫ θ, f θ * conj (polyFun r θ) ∂torusMeasure ι‖ₑ ≤
      hankelNorm (polyLp 2 r) * weakNorm f := by
  sorry

/-- **`H_ψ` is a functional of norm `‖H_ψ‖` for the norm `‖·‖_{1,w}`**, on the polynomials. -/
theorem enorm_hankelForm_le_weakNorm {ψ : Lp ℂ 2 (torusMeasure ι)} (hψ : ψ ∈ hardySpace ι 2)
    (p : MvPolynomial ι ℂ) : ‖hankelForm ψ p‖ₑ ≤ hankelNorm ψ * weakNorm (polyFun p) := by
  sorry

end Nehari
