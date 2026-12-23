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
  sorry

variable {m : ℕ} (e : Fin m × Fin 2 ↪ ι)

/-- The product of the `m` factors `z_{e(j,0)} + z_{e(j,1)}`. -/
def pairPoly : MvPolynomial ι ℂ :=
  ∏ j, (MvPolynomial.X (e (j, 0)) + MvPolynomial.X (e (j, 1)))

/-- The multi-indices of the monomials of `pairPoly`: one variable of each pair. This is the set `I`
of the paper. -/
def pairExp (s : Fin m → Fin 2) : ι →₀ ℕ :=
  ∑ j, Finsupp.single (e (j, s j)) 1

theorem pairExp_injective : Function.Injective (pairExp e) := by
  sorry

theorem pairPoly_eq_sum : pairPoly e = ∑ s, MvPolynomial.monomial (pairExp e s) 1 := by
  sorry

/-- The coefficients `ρ_n` of the paper. -/
theorem coeff_pairPoly [DecidableEq ι] (γ : ι →₀ ℕ) :
    (pairPoly e).coeff γ = if γ ∈ Finset.univ.image (pairExp e) then 1 else 0 := by
  sorry

open scoped Classical in
/-- The number of elements of `I` that are multiples of `α` is `2^{m - Ω(α)}`, if there is one. -/
theorem card_filter_le_pairExp (α : ι →₀ ℕ) (h : ∃ s, α ≤ pairExp e s) :
    (Finset.univ.filter fun s ↦ α ≤ pairExp e s).card = 2 ^ (m - α.degree) := by
  sorry

/-- The sum of the Schur test, with the weights `c_α = 2^{-Ω(α)/2}`. -/
theorem sum_coeff_pairPoly_mul_le (α : ι →₀ ℕ) (t : Finset (ι →₀ ℕ)) :
    ∑ β ∈ t, ‖(pairPoly e).coeff (α + β)‖ * (2 : ℝ) ^ (-(β.degree : ℝ) / 2) ≤
      (2 : ℝ) ^ ((m : ℝ) / 2) * (2 : ℝ) ^ (-(α.degree : ℝ) / 2) := by
  sorry

/-- The norm of `f` in `H²` is `2^{m/2}`. -/
theorem eLpNorm_pairPoly_two :
    eLpNorm (polyFun (pairPoly e)) 2 (torusMeasure ι) = ENNReal.ofReal (2 ^ ((m : ℝ) / 2)) := by
  sorry

/-- The value `H_ψ(f) = 2^m` for `ψ = f`. -/
theorem hankelForm_pairPoly_self :
    hankelForm (polyLp 2 (pairPoly e)) (pairPoly e) = 2 ^ m := by
  sorry

/-- The norm of the Hankel form of `ψ = f` is `2^{m/2}`. -/
theorem hankelNorm_pairPoly :
    hankelNorm (polyLp 2 (pairPoly e)) = ENNReal.ofReal (2 ^ ((m : ℝ) / 2)) := by
  sorry

/-- The mean of `|1 + z|` on the circle is `4/π`. -/
theorem integral_norm_one_add_toCircle :
    ∫ x : UnitAddCircle, ‖1 + (AddCircle.toCircle x : ℂ)‖ ∂AddCircle.haarAddCircle =
      4 / Real.pi := by
  sorry

/-- The mean of `|z₁ + z₂|` on the torus is `4/π`. -/
theorem integral_norm_add_toCircle :
    ∫ x : Fin 2 → UnitAddCircle, ‖(AddCircle.toCircle (x 0) + AddCircle.toCircle (x 1) : ℂ)‖
      ∂(Measure.pi fun _ ↦ AddCircle.haarAddCircle) = 4 / Real.pi := by
  sorry

/-- The norm of `f` in `H¹` is `(4/π)^m`. -/
theorem eLpNorm_pairPoly_one :
    eLpNorm (polyFun (pairPoly e)) 1 (torusMeasure ι) = ENNReal.ofReal ((4 / Real.pi) ^ m) := by
  sorry

/-- A function `φ` with `P₊ φ = ψ` has norm at least `(π/2)^m`. -/
theorem le_symbolNorm_pairPoly :
    ENNReal.ofReal ((Real.pi / 2) ^ m) ≤ symbolNorm (polyLp 2 (pairPoly e)) := by
  sorry

include e in
/-- The lower bound for the constant in Nehari's theorem, with `m` pairs of variables. -/
theorem le_nehariConst_of_embedding :
    ENNReal.ofReal ((Real.pi ^ 2 / 8) ^ ((m : ℝ) / 2)) ≤ nehariConst ι := by
  sorry

/-- The form of `ψ = f` on products of functions of `H²`. -/
theorem enorm_integral_mul_mul_conj_pairPoly_le {g h : Lp ℂ 2 (torusMeasure ι)}
    (hg : g ∈ hardySpace ι 2) (hh : h ∈ hardySpace ι 2) :
    ‖∫ θ, g θ * h θ * conj (polyFun (pairPoly e) θ) ∂torusMeasure ι‖ₑ ≤
      ENNReal.ofReal (2 ^ ((m : ℝ) / 2)) * (‖g‖ₑ * ‖h‖ₑ) := by
  sorry

/-- `‖f‖_{1,w} = ‖f‖₂ = 2^{m/2}`: the factorization `f · 1` is optimal. -/
theorem weakNorm_pairPoly :
    weakNorm (polyFun (pairPoly e)) = ENNReal.ofReal (2 ^ ((m : ℝ) / 2)) := by
  sorry

include e in
/-- The lower bound for the constant of weak factorization, with `m` pairs of variables. -/
theorem le_weakFactConst_of_embedding :
    ENNReal.ofReal ((Real.pi ^ 2 / 8) ^ ((m : ℝ) / 2)) ≤ weakFactConst ι := by
  sorry

end Nehari
