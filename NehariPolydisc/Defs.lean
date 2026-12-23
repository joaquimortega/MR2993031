/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Nehari's theorem on the polydisc: definitions

J. Ortega-Cerdà, K. Seip, *A lower bound in Nehari's theorem on the polydisc*, J. Anal. Math. 118
(2012), 339–342.

The torus is `ι → ℝ/ℤ`, with `ι = Fin d` for `𝕋^d` and `ι = ℕ` for `𝕋^∞`; its coordinates are `z_i
= e^{2πi θ_i}`. Norms and constants have values in `[0, ∞]`, so no theorem about the validity of
Nehari's theorem is needed in order to define the constants `C_d` and `A_d`.
-/

@[expose] public noncomputable section

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace Nehari

/-! ### The torus and the holomorphic polynomials -/

/-- The torus `𝕋^ι`; the point `θ` has the coordinates `z_i = e^{2πi θ_i}`. -/
abbrev Torus (ι : Type*) : Type _ := ι → UnitAddCircle

/-- The normalized Lebesgue measure of the torus `𝕋^ι`. -/
def torusMeasure (ι : Type*) : Measure (Torus ι) :=
  Measure.infinitePi fun _ ↦ AddCircle.haarAddCircle

instance (ι : Type*) : IsProbabilityMeasure (torusMeasure ι) := by
  unfold torusMeasure; infer_instance

variable {ι : Type*}

/-- The values on the torus of a holomorphic polynomial. -/
def polyFun (p : MvPolynomial ι ℂ) (θ : Torus ι) : ℂ :=
  MvPolynomial.eval (fun i ↦ (AddCircle.toCircle (θ i) : ℂ)) p

/-! ### Hardy spaces and Hankel forms -/

/-- The Hardy space `H^q(𝔻^ι)`, `1 ≤ q < ∞`, as a subspace of `L^q(𝕋^ι)`: the closure of the
holomorphic polynomials. -/
def hardySpace (ι : Type*) (q : ℝ≥0∞) [Fact (1 ≤ q)] : Submodule ℂ (Lp ℂ q (torusMeasure ι)) :=
  Submodule.topologicalClosure
    { carrier := {f | ∃ p : MvPolynomial ι ℂ, f =ᵐ[torusMeasure ι] polyFun p}
      zero_mem' := ⟨0, by
        filter_upwards [Lp.coeFn_zero ℂ q (torusMeasure ι)] with θ h
        rw [h]
        simp [polyFun]⟩
      add_mem' := by
        rintro f g ⟨p, hp⟩ ⟨r, hr⟩
        refine ⟨p + r, ?_⟩
        filter_upwards [Lp.coeFn_add f g, hp, hr] with θ h h₁ h₂
        rw [h, Pi.add_apply, h₁, h₂]
        simp [polyFun]
      smul_mem' := by
        rintro c f ⟨p, hp⟩
        refine ⟨c • p, ?_⟩
        filter_upwards [Lp.coeFn_smul c f, hp] with θ h h₁
        rw [h, Pi.smul_apply, h₁]
        simp [polyFun, MvPolynomial.smul_eval] }

instance (q : ℝ≥0∞) [Fact (1 ≤ q)] : CompleteSpace (hardySpace ι q) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The Riesz projection `P₊`: the orthogonal projection of `L²(𝕋^ι)` onto `H²(𝔻^ι)`. -/
def rieszProjection (ι : Type*) :
    Lp ℂ 2 (torusMeasure ι) →L[ℂ] Lp ℂ 2 (torusMeasure ι) :=
  (hardySpace ι 2).starProjection

/-- The linear functional `H_ψ(p) = ⟨p, ψ⟩` on the holomorphic polynomials. The Hankel form of `ψ`
is `(f, g) ↦ H_ψ(f g)`. -/
def hankelForm (ψ : Lp ℂ 2 (torusMeasure ι)) (p : MvPolynomial ι ℂ) : ℂ :=
  ∫ θ, polyFun p θ * conj (ψ θ) ∂torusMeasure ι

/-- The norm `‖H_ψ‖` of the Hankel form: the supremum of `|H_ψ(f g)|` over the polynomials `f`, `g`
in the unit ball of `H²`. The form is bounded if it is not `∞`. -/
def hankelNorm (ψ : Lp ℂ 2 (torusMeasure ι)) : ℝ≥0∞ :=
  ⨆ (f : MvPolynomial ι ℂ) (g : MvPolynomial ι ℂ)
    (_ : eLpNorm (polyFun f) 2 (torusMeasure ι) ≤ 1)
    (_ : eLpNorm (polyFun g) 2 (torusMeasure ι) ≤ 1), ‖hankelForm ψ (f * g)‖ₑ

/-! ### The constant in Nehari's theorem -/

/-- The minimal norm `‖φ‖_∞` of the functions `φ` with `P₊ φ = ψ`; it is `∞` if `ψ` is not the
projection of a bounded function. -/
def symbolNorm (ψ : Lp ℂ 2 (torusMeasure ι)) : ℝ≥0∞ :=
  ⨅ (φ : Lp ℂ 2 (torusMeasure ι)) (_ : rieszProjection ι φ = ψ), eLpNorm φ ∞ (torusMeasure ι)

/-- The constant `C_d` of the paper for `ι = Fin d`, and `C_∞` for `ι = ℕ`: the smallest `C` in
`[0, ∞]` such that `‖φ‖_∞ ≤ C ‖H_ψ‖` for every bounded Hankel form `H_ψ`, where `φ` has minimal norm
among the functions with `P₊ φ = ψ`. -/
def nehariConst (ι : Type*) : ℝ≥0∞ :=
  sInf {C | ∀ ψ ∈ hardySpace ι 2, hankelNorm ψ ≠ ∞ → symbolNorm ψ ≤ C * hankelNorm ψ}

/-! ### Weak factorization -/

/-- The norm `‖f‖_{1,w}`: the infimum of `∑ ‖g_j‖₂ ‖h_j‖₂` over the weak factorizations
`f = ∑ g_j h_j` with `g_j`, `h_j` in `H²`. It is `∞` if there is none with a finite sum. -/
def weakNorm (f : Torus ι → ℂ) : ℝ≥0∞ :=
  ⨅ (g : ℕ → Lp ℂ 2 (torusMeasure ι)) (h : ℕ → Lp ℂ 2 (torusMeasure ι))
    (_ : ∀ j, g j ∈ hardySpace ι 2) (_ : ∀ j, h j ∈ hardySpace ι 2)
    (_ : ∀ᵐ θ ∂torusMeasure ι, HasSum (fun j ↦ g j θ * h j θ) (f θ)), ∑' j, ‖g j‖ₑ * ‖h j‖ₑ

/-- The constant `A_d` of the paper for `ι = Fin d`: the smallest `A` in `[0, ∞]` such that
`‖f‖_{1,w} ≤ A ‖f‖₁` for every `f` in `H¹`. -/
def weakFactConst (ι : Type*) : ℝ≥0∞ :=
  sInf {A | ∀ f ∈ hardySpace ι 1, weakNorm f ≤ A * ‖f‖ₑ}

/-! ### The example -/

/-- The polynomial (1) of the paper, `f(z) = (z₁ + z₂)(z₃ + z₄) ⋯`, with `⌊d/2⌋` factors. The
variables are numbered from `0`. -/
def helsonPoly (d : ℕ) : MvPolynomial (Fin d) ℂ :=
  ∏ j : Fin (d / 2), (MvPolynomial.X ⟨2 * j, by omega⟩ + MvPolynomial.X ⟨2 * j + 1, by omega⟩)

end Nehari
