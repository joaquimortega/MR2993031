# Quality pass (Tau Ceti filters)

Final pass (2026-12-23) on the finished formalization, with the criteria Q1–Q6 of `GUIDE_quality.md`, in two parts by independent agents.

## Mechanical checks on the final tree
* `scripts/lbuild NehariPolydisc NehariPolydiscChallenge NehariPolydiscSolution`: success; the only warnings are the 29 intended `sorry`s of `NehariPolydiscChallenge.lean`.
* `#lint in NehariPolydisc` (14 linters): no error.
* Axioms of all the constants of the project modules (437): `propext`, `Classical.choice`, `Quot.sound` only.
* `scripts/check_constants.sh`: the constants of `NehariPolydiscChallenge.lean` are equal to those of the project. `lake comparator`: see `comparator/last_run.log`.
* No `sorry`, `axiom`, `native_decide`, `set_option` or `nolint` in `NehariPolydisc/`. 12 files, about 3800 lines.
* `scripts/check_statements.py` was used at every merge. The reviewed statements did not change; from `polyLp` and two lemmas on it an unused instance argument `[Fact (1 ≤ q)]` was removed.

## Q1–Q6
* **Q1, library duplicates: changed.** Tau Ceti: inclusions between the `L^p` spaces, the bound for `‖·‖_∞` by duality, uniform limits of holomorphic functions. Mathlib: images of `Measure.infinitePi`, sums of series in `L^p` almost everywhere, approximation of a point of a closure by a series, the pairing of `L^p` and `L^q`, the norm of `e^{it} - 1`. The search was by name and shape, not exhaustive. Kept: `schur_test` (the Schur tests of Tau Ceti are for integral kernels, without weights) and `measurePreserving_add_right_torus` (Tau Ceti has it in a module that is not compiled in the shared store).
* **Q2, project duplicates: changed.** The translation by half a period, the integrability of the Fejér kernels, the weak norm of a product of polynomials are now one lemma each.
* **Q3, hypotheses and imports: changed.** See above; five unneeded `classical`s were removed.
* **Q4, proofs: changed.** No proof has more than 60 lines.
* **Q5, names and docstrings: changed.** Every declaration has a docstring, private ones included.
* **Q6, blueprint: changed.** M01–M09 describe the final proofs.

## Candidates for the library
General lemmas that could go to a common library; (p) marks private ones. That they are missing from Mathlib and Tau Ceti was only checked by name and shape.

| Name | File | Statement |
|---|---|---|
| `schur_test` | Example | weighted Schur test for finite matrices with nonnegative entries |
| `exists_extend_bilin` (p) | HankelForm | extension of a bounded bilinear form from a dense range |
| `eLpNorm_top_le_of_forall_inner` (p) | Symbol | bound for `‖·‖_∞` by duality with `L¹`, tested on `L²` |
| `measurePreserving_comp_embedding` | Torus | the projection of the infinite torus on some of its variables preserves the measure |
| `torusChar_single_half` | Torus | translation by half a period changes the sign of a character |
| `exists_isPolyLimit_mul_eq` | OneVariable | F. Riesz: a polynomial without zeros on the circle is `g h` with `\|g\|² = \|h\|² = \|f\|` there |
| `isPolyLimit_of_differentiableOn` | OneVariable | a function holomorphic near the closed disc is a uniform limit of polynomials on the circle |
| `norm_one_add_toCircle_pow` (p) | Approximation | Fourier expansion of `\|1 + z\|^{2N}` on the circle |
| `tendsto_choose_add_div_centralBinom` (p) | Approximation | `binom(2N, N+k) / binom(2N, N) → 1` |
| `exists_linearMap_norm_le_seminorm` (p) | WeakFactorization | Hahn–Banach: a functional bounded by a seminorm that attains it at a given vector |
| `exists_forall_norm_apply_le_mul` (p) | WeakFactorization | uniform boundedness on a closed subspace of a Banach space |
| `summable_prod_pow` (p) | HardyIdentification | the geometric series in several variables converges |
| `differentiableOn_tsum_of_bounded_coeff` (p) | HardyIdentification | a power series with bounded coefficients is holomorphic in the polydisc |
| `topologicalClosure_span_charLp` (p) | HardyIdentification | the characters span a dense subspace of `L^q` of the torus, `1 ≤ q < ∞`, finitely many variables |
| `tendsto_fejerCLM` (p) | HardyIdentification | Fejér means converge in `L^q`, `1 ≤ q < ∞` |
