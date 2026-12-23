# Formalization of Ortega-Cerdà and Seip, *A lower bound in Nehari's theorem on the polydisc* (2012)

A Lean 4 / Mathlib formalization of

> J. Ortega-Cerdà, K. Seip, *A lower bound in Nehari's theorem on the polydisc*, J. Anal. Math. **118** (2012), 339–342. [doi:10.1007/s11854-012-0038-y](https://doi.org/10.1007/s11854-012-0038-y). MR2993031.

Page numbers are those of the journal. The formalization was directed by one of the authors.

A Hankel form on `H²(𝔻^d)` is `H_ψ(fg) = ⟨fg, ψ⟩`. If `ψ` is the Riesz projection of a bounded function `φ`, then `‖H_ψ‖ ≤ ‖φ‖_∞`. Nehari's theorem is the converse for `d = 1`, with a `φ` such that `‖φ‖_∞ = ‖H_ψ‖`. For `d` variables let `C_d` be the smallest constant `C` such that every bounded form `H_ψ` has such a `φ` with `‖φ‖_∞ ≤ C ‖H_ψ‖`. The paper proves that `C_d ≥ (π²/8)^{d/4}` for even `d`, so there is no such theorem in infinitely many variables. This answers a question of Helson.

## What is proved

Everything that the paper claims, with complete proofs: no `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`, and **no hypothesis taken from the literature**.

| Paper | Lean (namespace `Nehari`) | File |
|---|---|---|
| **Theorem**, p. 340: `C_d ≥ (π²/8)^{d/4}`, `d` even | `le_nehariConst`; for every `d`: `le_nehariConst_floor` | `LowerBound.lean` |
| its content for one form: `‖H_ψ‖ = 2^{d/4}`, `‖φ‖_∞ ≥ (π/2)^{d/2}` | `hankelNorm_helsonPoly`, `le_symbolNorm_helsonPoly` | `LowerBound.lean` |
| p. 341: `H_ψ(f) = 2^{d/2}`, `‖f‖₁ = (4/π)^{d/2}`, `‖f‖₂ = 2^{d/4}`; the Schur test | `integral_helsonPoly_mul_conj`, `eLpNorm_helsonPoly_one`, `eLpNorm_helsonPoly_two`, `schur_test` | `LowerBound.lean`, `Example.lean` |
| p. 341: `‖f‖_{1,w} = ‖f‖₂` | `weakNorm_helsonPoly` | `LowerBound.lean` |
| p. 340: `A_d ≥ (π²/8)^{d/4}` (the paper prints `d/2`) | `le_weakFactConst` | `LowerBound.lean` |
| p. 340: `C_d` increases with `d`, `C_d ≤ C_∞` | `monotone_nehariConst`, `nehariConst_fin_le_nat` | `Monotone.lean` |
| p. 340 and abstract: **no Nehari theorem on `𝔻^∞`** | `exists_hankelNorm_ne_top_and_forall_eLpNorm_eq_top`, `nehariConst_nat`, `tendsto_nehariConst` | `Infinite.lean` |
| p. 340: `‖f‖_{1,w}` is a norm | `weakNorm_add_le`, `weakNorm_const_smul`, `eLpNorm_one_le_weakNorm` | `WeakFactorization.lean` |
| p. 340: "Nehari's theorem can be rephrased" with weak factorization | `weakFactConst_eq_nehariConst` (`A_d = C_d`), `nehari_tfae` | `WeakFactorization.lean` |
| p. 340: Nehari's original theorem, `C₁ = 1` | `nehari_theorem`, `nehariConst_fin_one`, `weakFactConst_fin_one` | `OneVariable.lean` |
| p. 340: there is a `φ` of minimal norm, and a smallest constant | `exists_rieszProjection_eq_and_eLpNorm_eq`, `symbolNorm_le_nehariConst_mul` | `Symbol.lean` |
| pp. 339–340: `H_ψ` on `H² × H²`; for finite `d`, `H^q` by Fourier coefficients and `H²` by Taylor coefficients | `hankelNorm_le_ofReal_iff`, `mem_hardySpace_iff`, `existsUnique_mem_hardySpace_torusCoeff_eq`, `summable_and_differentiableOn_torusCoeff` | `HankelForm.lean`, `HardyIdentification.lean` |

**The quoted theorem for `d ≥ 2`.** The introduction quotes Nehari's theorem on `𝔻^d`, `d ≥ 2`, from Ferguson–Lacey and Lacey–Terwilleger. A gap was found later in the proofs, and two preprints of December 2026 ([arXiv:2612.24626](https://arxiv.org/abs/2612.24626), [arXiv:2612.27073](https://arxiv.org/abs/2612.27073)) announce that the theorem is false for every `d ≥ 2`, that is `C_d = ∞`. We have not checked them. Nothing here depends on this: `C_d` is defined as an element of `[0, ∞]`, and the second line of the table is a statement about one explicit form, true whether or not `C_d` is finite.

**Not proved:** the quoted theorem for `d ≥ 2`, and its failure.

The corrections and clarifications are in [`NOTEBOOK.md`](NOTEBOOK.md), and in the corrected paper [`fixed/nehari_polydisc_fixed.pdf`](fixed/nehari_polydisc_fixed.pdf).

## Statements

- `Torus ι` is `ι → ℝ/ℤ` with the normalized measure `torusMeasure ι`; `ι = Fin d` is `𝕋^d` and `ι = ℕ` is `𝕋^∞`. `polyFun p` is a holomorphic polynomial on the torus.
- `hardySpace ι q` is the closure of the polynomials in `L^q`; `rieszProjection ι` is the orthogonal projection of `L²` onto `H²`. For finite `d` the usual description of `H^q(𝔻^d)`, `1 ≤ q < ∞`, by Fourier coefficients is proved (`mem_hardySpace_iff`); for `𝔻^∞` the closure is the definition.
- `hankelForm ψ p = ⟨p, ψ⟩`; `hankelNorm ψ` is the norm of the form `(f, g) ↦ H_ψ(fg)` for the norm of `H²`; `symbolNorm ψ` is the minimal `‖φ‖_∞` with `P₊φ = ψ`; `nehariConst ι` is `C_d` or `C_∞`.
- `weakNorm f` is `‖f‖_{1,w}` and `weakFactConst ι` is `A_d`. `helsonPoly d` is the polynomial (1), `(z₁ + z₂)(z₃ + z₄)⋯`.
- Multi-indices are used in place of Helson's multiplicative notation with primes. Other choices: [`blueprint/README.md`](blueprint/README.md).

## Repository

| Path | Content |
|---|---|
| `NehariPolydisc/` | the formalization |
| `NehariPolydiscChallenge.lean`, `NehariPolydiscSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | design and one detailed proof document per part |
| `reviews/` | independent reviews of the blueprint and of the statements |
| `NOTEBOOK.md` | mistakes, clarifications and simplifications found in the paper |
| `fixed/` | the corrected paper (the TeX and the red-marked version are kept locally) |

## Checks

- `lake build NehariPolydisc`: no errors, no warnings (Mathlib standard linter set).
- Axioms: `propext`, `Classical.choice`, `Quot.sound`.
- `lake comparator` accepts the 29 main theorems of [`comparator/config.json`](comparator/config.json) against `NehariPolydiscChallenge.lean`, which depends only on Mathlib. The log is [`comparator/last_run.log`](comparator/last_run.log), the instructions are in [`comparator/README.md`](comparator/README.md).
- `blueprint/QUALITY_PASS.md` has the details, and a list of general lemmas that could go to a library.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893`, AnalysisToolkit `v0.3.0` (a library by the author who directed the formalization; Mathlib and Tau Ceti come through it).

```sh
lake exe cache get
lake build NehariPolydisc
```
