# Review 1, referee B: M05–M09

Scope: `Monotone`, `Approximation`, `WeakFactorization`, `Infinite`, `OneVariable`, `HardyIdentification` and `blueprint/M05`–`M09`, on the scaffold in the main folder. `Defs`, `Torus`, `HankelForm`, `Symbol`, `Example`, `LowerBound` were read and used as black boxes. The paper was read from the text of the PDF, not from the page images. Finding A.1 of referee A (theorems that move to `Torus` and `HankelForm`, names with `eNorm`) is not repeated.

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| M05 Monotone | true; two hypotheses can go (4) | correct and complete |
| M06 Approximation | true; one unused hypothesis (1) | correct and complete |
| M07 WeakFactorization | true; one hypothesis can go (4) | correct; 9 does not elaborate as described (3) |
| M07 Infinite | accept | correct and complete |
| M08 OneVariable | accept | correct and complete; two names do not exist (5) |
| M09 HardyIdentification | true; one unused hypothesis (1) | 1–3 correct; 4 cites a lemma that does not apply (2) |

**No blocker. No false statement.** Three majors: 1, 2, 3.

## Compiled proofs
All the files compile with `scripts/lbuild --file`, without errors, warnings or `sorry`. At the end of each file, `example : type_of% @Nehari.x := …` checks that the statement is the one of the library.

| File | Content |
|---|---|
| `rvB_1` | `enorm_hankelForm_le_weakNorm` without `hψ` (M06.9); `weakNorm_const_smul` for `c = 0` (superseded by `rvB_10`) |
| `rvB_2` | Riesz lemma `rvB_exists_mem_hardySpace`; M07.4, M07.9, M07.10, `nehari_tfae`; the two existence theorems of `Infinite` |
| `rvB_3` | M09.4, without `hf` |
| `rvB_4` | M09.1, `mem_hardySpace_iff` |
| `rvB_5` | M06.1–M06.8 |
| `rvB_6` | M08.1–M08.4 |
| `rvB_7` | `eLpNorm_one_le_weakNorm`, `weakNorm_le_tsum`, `weakFactConst_le_of_forall_polyFun`, `weakFactConst_eq_nehariConst` |
| `rvB_8` | M05.1, M05.4–M05.8; M05.5 and M05.6 for every `ψ ∈ L²` |
| `rvB_9` | M09.2, M09.3; `weakNorm_polyFun_mul_le`, M07.5, M07.6; `tendsto_nehariConst`, `nehariConst_nat` |
| `rvB_10` | M05.2, M05.3; `weakNorm_add_le`, `weakNorm_const_smul` for every `c`; M08.5, M08.6 |

**Unproved in my scope: nothing, except `weakNorm_congr` and `weakNorm_polyFun_le`, which I used as black boxes; referee A reports them proved in `rvA_8`.**
**What this means.** The files import the scaffold, so a proof may use another library statement that is still a `sorry` there; `#print axioms` shows `sorryAx` until the proofs are put together. I extracted the library theorems that each proof uses. Inside M05–M09 there is no circle. Outside, they use only theorems of `Torus`, `HankelForm`, `Symbol` and `le_nehariConst_floor`, all in the list of referee A, whose files I did not run again. For `rvB_6` the extraction was incomplete (a timeout in the copy used for it) and I looked at its uses by hand: only `Torus` and `enorm_hankelForm_mul_le`.

## Findings
**1. Major. Two unused hypotheses.** They would give linter warnings, and `GUIDE_impl.md` tells the implementer to stop on them.
- `enorm_hankelForm_le_weakNorm`: `hψ` is not used (nor in the written proof M06.9). Fix: `(ψ : Lp ℂ 2 (torusMeasure ι)) (p : MvPolynomial ι ℂ) : …`; in M07.8 write `ψ p`.
- `summable_and_differentiableOn_of_mem_hardySpace`: `hf` is not used, since `|f̂(α)| ≤ ‖f‖₂` for every `f ∈ L²`. Fix: `(f : Lp ℂ 2 (torusMeasure (Fin d)))`, name `summable_and_differentiableOn_torusCoeff`, docstring "The power series with the Fourier coefficients of `f ∈ L²` at the frequencies of `ℕ^d` (that is, of `P₊ f`) converges in the polydisc to a holomorphic function". Change the name in `challenge.json` (line 11) and in the challenge file.

**2. Major (proof M09.4). `differentiableOn_tsum_of_summable_norm` is for functions of one variable** (`U : Set ℂ`), so it does not apply on `Fin d → ℂ`. Fix: `tendstoUniformlyOn_tsum` on `{|w i| < r i}` with `|z i| < r i < 1`, and `TendstoUniformlyOn.differentiableOn` of `TauCeti.Analysis.Complex.UniformLimit`, which holds in every complex normed space; add this import. For `∑_α ∏ r_i^{α i} < ∞` I found no ready lemma: `summable_of_sum_le` and `Finset.prod_univ_sum` on boxes (`rvB_summable_prod_pow`).

**3. Major (proof M07.9). The closed subspace `X` has no norm instance.** For `X : Submodule ℂ (Lp →L[ℂ] Lp →L[ℂ] ℂ)` Lean does not find `SeminormedAddCommGroup X`, and `banach_steinhaus` cannot be applied; this is the same trouble that M07.9 mentions for the double dual. The mathematics is correct. Fix: a lemma for a general Banach space `F` and a closed set `X ⊆ F` stable under sums and multiples, with conclusion `∃ K ≥ 0, ∀ s, ∀ x ∈ X, ‖T s x‖ ≤ K ‖x‖` (`rvB_uniform_bound`); then its version for bilinear forms (`rvB_uniform_bound_bilin`). The rest of 9 is as written.

**4. Minor. Hypotheses that can be removed, with a small change of the proof.**
- `weakNorm_const_smul`: `hc : c ≠ 0`. For `c = 0` both sides are 0, also if `weakNorm f = ∞`. Fix: remove `hc`; the case `c = 0` is `weakNorm 0 = 0`. Then M07.4 needs no case distinction.
- `hankelForm_pullbackLp`, `hankelNorm_pullbackLp`: `hψ`. If `z^γ` has a variable `k` outside `range e`, the translation in `θ k` that changes the sign of `z^γ` leaves `ψ(θ ∘ e)` fixed, so the integral is 0; otherwise `z^γ` comes from `ι` and M05.1 applies. No density argument is needed. Fix: `(ψ : Lp ℂ 2 (torusMeasure ι))`.
- In `symbolNorm_le_symbolNorm_pullbackLp` keep `hψ`: the proof uses it through `symbolNorm_le_iff`.

**5. Minor. Names.**
- Do not exist: `MvPolynomial.finOneEquiv` (use `MvPolynomial.uniqueAlgEquiv`, or `Polynomial.aeval (X 0)` as in `rvB_6`), `Polynomial.eq_prod_roots_of_splits_id` (`Polynomial.Splits.eq_prod_roots` with `IsAlgClosed.splits`), `Submodule.orthogonalProjection` (`orthogonalProjectionOnto`), `MeasurePreserving.integral_comp''`, `ContinuousLinearMap.sum_apply` (`_root_.sum_apply`).
- Changed: `Finset.prod_le_prod` is now the lemma for ordered monoids; for nonnegative reals use `Finset.prod_le_prod₀`. `ENNReal.tsum_add`, `ENNReal.tsum_prod`, `ENNReal.ne_top_of_tsum_ne_top` are now without `ENNReal`. `Set.diff_subset` is `Set.sdiff_subset`, `push_neg` is `push Not`, `continuous_subtype_val` is `continuous_subtypeVal`.
- `List.TFAE.out` counts from 1.
Fix: add them to `GUIDE_impl.md`, correct M08.3, M08.4.

**6. Minor. M09.1, contraction.** Only the version for trigonometric polynomials should stay in the text. The mean is a Bochner integral in `L^q` of translations, `∑ a_n m(n) χ_n = ∫ K(t) (∑ a_n χ_n(t) χ_n) dt`, and `‖∑ a_n χ_n(t) χ_n‖ = ‖∑ a_n χ_n‖`; so the bound is `norm_integral_le_of_norm_le` and `∫ K = 1`. No Tonelli, no Jensen, no joint measurability, and the expansion of `K_N` is not needed. Fix: replace the first argument by this one (`rvB_norm_fejer_le`).

**7. Minor. M09.1, density.** `volume` in `UnitAddTorus.span_mFourierLp_closure_eq_top` comes from an instance that is local to that file. Fix: say that the result must be transported to `Measure.pi fun _ ↦ AddCircle.haarAddCircle`, as in `rvB_span_charLp`.

**8. Minor. Steps to add to the text.**
- M07.2: `eLpNorm` is now `∞` for a function that is not a.e. measurable. A factorization makes `f` a.e. measurable (limit of the partial sums); without one the right side is `∞`.
- M07.4: the case `p = 0`, where the span of `p` is 0: take `L = 0`.
- M07.4 and M07.9 use the same Riesz step. Fix: one lemma, "a linear `L` on the polynomials with `|L p| ≤ M ‖p‖₂` is `H_ψ` for some `ψ ∈ H²`" (`rvB_exists_mem_hardySpace`).
- M08.4: no measurability of `g`, `h` is needed if one compares with polynomials only: `|g_n|² ≤ |p| + Kε` on the circle.

**9. Minor. M06.2 is shorter by induction on `s`**, for all frequencies `n` at the same time: the factor of a new variable `i` changes `n` to `n + (k - N) e_i`, and only `k = N - n i` counts. No finite product of integrals is needed (`rvB_integral_fejerKernel_mul_torusChar`).

**10. Minor, optional. `mem_hardySpace_iff` is only for finite `ι`.** This covers `𝔻^d`, but the paper also uses `𝔻^∞`. I expect the statement to be true for `ι = ℕ` (kernels with `s ↑ ℕ`), but the density of the trigonometric polynomials is then not in Mathlib, and I did not prove it. Fix: leave the statement, and say in the docstring and in the README that for `ℕ` the definition as a closure is used without this description.

## Checks without findings
- **`∞ · 0`.** M06.8: `‖H_r‖ = 0` gives `r = 0`, and `‖H_r‖ < ∞` always. M07.6: `‖f‖₁ = 0` gives `weakNorm f = 0`. M08.4: `‖H_ψ‖ = ∞` with `p = 0` gives `0 ≤ 0`.
- **Degenerate cases.** `N = 0`, `s = ∅`: kernel and factor are 1 at the frequency 0. `ι` empty: the conditions of `mem_hardySpace_iff` are empty and `H^q = L^q`, one-dimensional. `d = 0` in M09.4 is included in the compiled proof.
- **Type `ι`.** M05–M08 and M09.2, M09.3 hold for every `ι`, also uncountable; no proof uses the topology of the torus.
- **Hypotheses that are needed.** `q ≠ ∞` in `mem_hardySpace_iff` (for `q = ∞` the closure is smaller), `n.support ⊆ s` in `tendsto_fejerFactor`.
- **`exists_isPolyLimit_mul_eq`.** The conclusion is also true with zeros on the circle (`(1 - z/a)^{1/2}`, `|a| = 1`, has an absolutely convergent series on the closed disc), but this needs one more estimate. The hypothesis is natural and M08.4 removes the zeros by dilation; keep it.
- **Fidelity.** `monotone_nehariConst`, `nehariConst_fin_le_nat`: "`C_d` clearly increases", `C_d ≤ C_∞`. `nehari_tfae`, `weakFactConst_eq_nehariConst`: "can be rephrased". `Infinite`: the negative answer to the question of Helson. `nehariConst_fin_one`: "`C₁ = 1`". Notebook B.3, B.4, B.5 agree with the proofs.
- **Dependencies.** The table of the README agrees with the imports, apart from the changes of finding A.1 of referee A and the new import of finding 2.
