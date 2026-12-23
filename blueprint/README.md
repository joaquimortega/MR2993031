# Blueprint: A lower bound in Nehari's theorem on the polydisc (MR2993031)

J. Ortega-Cerdà, K. Seip, J. Anal. Math. 118 (2012), 339–342. The journal PDF is the source. Library `NehariPolydisc`, namespace `Nehari`.
Each `Mxx_*.md` gives the detailed proof of one group of files; the statements are in the Lean files, with the same names.

## Modules and dependencies
| Doc | Lean file | Content | Depends on |
|---|---|---|---|
| – | `Defs` | torus, `H^q`, `P₊`, `H_ψ`, `‖H_ψ‖`, `C_d`, `‖·‖_{1,w}`, `A_d`, polynomial (1) | Mathlib |
| M01 | `Torus` | characters, orthogonality, polynomials in `L^q`, `P₊` by functionals, projection on fewer variables | `Defs` |
| M02 | `HankelForm` | bound, matrix, extension to `H² × H²`, trivial half of Nehari, form of a polynomial symbol on `‖·‖_{1,w}` | `Torus` |
| M03 | `Symbol` | Hahn–Banach and `(L¹)* = L^∞`: minimal symbols; `C` is attained | `HankelForm` |
| M04 | `Example`, `LowerBound` | Schur test, the example, **the Theorem**, bound for `A_d`, remarks after the proof | `Symbol` |
| M05 | `Monotone` | `C_d` increases with `d`, `C_d ≤ C_∞` | `Symbol` |
| M06 | `Approximation` | Fejér kernels; `H_ψ` is bounded for `‖·‖_{1,w}` | `HankelForm` |
| M07 | `WeakFactorization`, `Infinite` | `A = C`; qualitative statements; **no Nehari theorem on `𝔻^∞`** | `Approximation`, `Symbol`; `Infinite` also `LowerBound`, `Monotone` |
| M08 | `OneVariable` | Riesz factorization, Nehari's theorem for `d = 1`, `C₁ = A₁ = 1` | `WeakFactorization` |
| M09 | `HardyIdentification` | `H^q` by Fourier coefficients; `H²` and Taylor coefficients | `Approximation` |

## Choices
- **Index type.** Everything is for `ι → ℝ/ℤ` with any type `ι`; the paper is `ι = Fin d` and `ι = ℕ` (`𝔻^∞`). The measure is `Measure.infinitePi`, equal to the usual product for finite `ι` (`torusMeasure_eq_pi`).
- **Bookkeeping.** Multi-indices `ι →₀ ℕ` replace the integers `∏ p_i^{ν_i}` of Helson's multiplicative notation. `Ω(j)` is `α.degree`, "`j` divides `n`" is `α ≤ γ`, `ρ_{jk}` is the coefficient of `z^(α+β)`. The paper says that the primes are only bookkeeping.
- **`C_d`, `A_d` in `[0, ∞]`.** The definition does not need that Nehari's theorem holds in `d` variables. No result is taken as a hypothesis. In 2026 two preprints announced that Nehari's theorem fails for every `d ≥ 2` (NOTEBOOK A.2), that is `C_d = ∞`; the Theorem stays true as stated, and `hankelNorm_helsonPoly`, `le_symbolNorm_helsonPoly` give its content for one form.
- **`H^q`** is the closure of the polynomials; M09 proves the description by Fourier coefficients (finite `ι`) and by Taylor coefficients (`H²`).
- **Bounded functions** `φ` are elements of `L²` with `eLpNorm φ ∞ < ∞`, so `P₊ φ` makes sense without a change of space.
- `‖f‖_{1,w}`: the series `∑ g_j h_j` converges to `f` almost everywhere. If `∑ ‖g_j‖‖h_j‖ < ∞` this is the same as convergence in `L¹`; if the sum is infinite the factorization does not count in the infimum.

## Statements that differ from the paper
1. `A_d ≥ (π²/8)^{d/4}`: the paper prints `d/2`, the proof gives `d/4` (NOTEBOOK A.1).
2. `H_ψ(f g) = ∑ a_α b_β conj(ρ_{α+β})`: the paper omits the conjugate (NOTEBOOK B.1); `ρ` is real in the example.
3. The Theorem holds for even `d ≥ 0`; `le_nehariConst_floor` is for every `d`.

## Not formalized
The theorem of Ferguson–Lacey (`d = 2`) and Lacey–Terwilleger (`d > 2`): it is only quoted in the introduction, it is not used, and two preprints of 2026, not checked here, announce that it is false. Nor their failure for `2 ≤ d < ∞`, which is not in the paper.
