# Review 1, referee A: Defs, M01–M04, main statements, notebook

Read: the PDF (page images), the notebook, blueprint README and M01–M04, all Lean statement files. M05–M09 were read only for the fidelity of the statements in `challenge.json`.

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| Defs | accept | – |
| M01 Torus | accept, all proved | complete |
| M02 HankelForm | accept, all proved | complete |
| M03 Symbol | accept, all proved | complete, one simplification (6) |
| M04 Example, LowerBound | true, all proved; change the module structure (1) | complete, except (1) and (7) |
| Main statements | faithful | – |
| Notebook | A.1 correct as mathematics, wording to change (2); A.2 wrong attribution (3) | – |

No blocker. No false statement was found.

## Compiled proofs
**Every theorem of `Torus`, `HankelForm`, `Symbol`, `Example`, `LowerBound` that has a `sorry` is proved in scratch.** The files contain no `sorry`; they compile with `scripts/lbuild --file` without errors or warnings. Each file takes from the library only statements that are proved in a file with a smaller number (checked with a small metaprogram), so there is no circle. At the end of each file `example : type_of% @Nehari.x := @RvA.x` checks that the statement is the one of the library.

| File | Content |
|---|---|
| `scratch/rvA_1.lean` | `#check` of the Mathlib names cited in M01–M04 |
| `scratch/rvA_2.lean` | Torus, first part: characters, integral, translations, `polyFun`, `polyLp`, `hardySpace_eq`, density |
| `scratch/rvA_3.lean` | Torus, second part: orthogonality, `hankelForm_polyLp`, `hardySpace_ext`, Riesz projection |
| `scratch/rvA_4.lean` | HankelForm, except `hankelNorm_le_ofReal_iff` |
| `scratch/rvA_5.lean` | Symbol, complete (Hahn–Banach and duality included) |
| `scratch/rvA_6.lean` | Example: Schur test, set `I`, counting, `sum_coeff_pairPoly_mul_le` |
| `scratch/rvA_7.lean` | Example: `4/π`, all norms, `le_symbolNorm_pairPoly`, `le_nehariConst_of_embedding`; also `measurePreserving_comp_embedding` (M05) |
| `scratch/rvA_8.lean` | `hankelNorm_le_ofReal_iff`; weak norm of the example; LowerBound, complete; also `enorm_integral_mul_mul_conj_polyFun_le`, `enorm_integral_mul_conj_polyFun_le_weakNorm` (M06), `weakNorm_congr`, `weakNorm_polyFun_le` (M07) |

## Findings
**1. Major (structure). `Example` needs results that are placed in later modules.** `eLpNorm_pairPoly_one` needs `measurePreserving_comp_embedding` (`Monotone`). `le_weakFactConst_of_embedding` needs `weakNorm_congr` (`WeakFactorization`), because `weakNorm` is applied to the representative of `polyLp 1 f`; M04 does not mention this step. `weakNorm_pairPoly` needs `weakNorm_polyFun_le` (`WeakFactorization`) and the special case of two theorems of `Approximation`. As it is, the implementer must write copies.
Fix: move `measurePreserving_comp_embedding` to `Torus`; move `enorm_integral_mul_mul_conj_polyFun_le`, `enorm_integral_mul_conj_polyFun_le_weakNorm`, `weakNorm_congr`, `weakNorm_polyFun_le` to the end of `HankelForm` (their proofs use only `Torus` and `HankelForm`, see `rvA_8`); delete `enorm_integral_mul_mul_conj_pairPoly_le`. Then `weakNorm_pairPoly` is a few lines. Correct M04–M07 and the table of the README.

**2. Major (text only). Notebook A.1 says more than what is known.** Recomputed: `2^{d/4} (π/4)^{d/2} = (π²/8)^{d/4}`; numerically 1.1107, 1.2337, 1.3703 for `d = 2, 4, 6`, against 1.2337, 1.5220, 1.8777 for the printed `(π²/8)^{d/2}`. So "our proof shows" is wrong with `d/2` and right with `d/4`. But the notebook says "the exponent must be `d/4`" under "Mistakes", and this suggests that the printed inequality is false. That is not proved, and by A.2 `A_d = ∞` for `d ≥ 2` if the preprints are right, and then the printed inequality is true.
Fix: "The proof gives the exponent `d/4`, not `d/2`: … We do not say that the printed inequality is false; the argument does not prove it (if A.2 is right, `A_d = ∞` and it holds trivially)." The same in the header of `LowerBound.lean` ("a misprint: the proof gives `d/4`") and in the README, point 1. The preprint (TeX, line 128) has the same `d/2`.

**3. Major (text only). Notebook A.2: wrong attribution.** The abstract of arXiv:2612.24626 (Limani, Perfekt, Rydhe) claims the failure only on the **bidisc**. The abstract of arXiv:2612.27073 (Ma, Lu, Zu) claims it for every finite dimension `≥ 2`. The case `d > 2` also follows from `d = 2` by the results of this project (`nehari_tfae` and `monotone_nehariConst`).
Fix: say this. README, "Choices", has the same sentence in short form. arXiv:2101.00763 is cited correctly; its abstract says that the counterexample is to a proof, and that the theorem on the bidisc remained open. I read only the abstracts.

**4. Minor. Names after the renaming in Mathlib (2026-11-06): `enorm` is now `eNorm` in names of theorems.** The project has `enorm_polyLp`, `enorm_hankelForm_mul_le`, `enorm_le_hankelNorm`, `enorm_hankelForm_le_symbolNorm`, and others in M06 and M08. None is in `challenge.json`. Fix: rename them to `eNorm_…` before the implementation.

**5. Minor. Names cited in the blueprint.**
- Do not exist: `ENNReal.sInf_mul` (M03.5; use `ENNReal.div_le_iff` and `le_sInf`, as in `rvA_5`), `Finset.sum_mul_le_sqrt_mul_sqrt` (M04; it is `Real.sum_mul_le_sqrt_mul_sqrt`).
- Deprecated: `Lp.enorm_toLp`, `enorm_integral_le_lintegral_enorm` (now with `eNorm`).
- Deprecated or absent names that an implementer will try: `if_pos`, `if_neg` (`ite_eq_left`, `ite_eq_right`), `measurable_pi_lambda` (`Measurable.of_eval`), `Set.mem_setOf_eq` (`Set.mem_ofPred_eq`), `ENNReal.tsum_le_tsum` (`tsum_le_tsum`), `Complex.exp_nat_mul` (`Complex.exp_natCast_mul`), `continuous_finset_prod` (`continuous_finsetProd`), `Finsupp.finset_sum_apply` (`Finset.sum_apply'`).
- `eLpNorm` is now `∞` for a function that is not a.e. strongly measurable, and `eLpNorm_exponent_top`, `eLpNorm_one_eq_lintegral_eNorm` have a measurability hypothesis. No statement is affected: `eLpNorm` is applied to polynomials and to elements of `L^p`, except in `eLpNorm_one_le_weakNorm`, where a finite right side gives measurability.
Fix: put this list in `GUIDE_impl.md`.

**6. Minor. M03.1 can be shorter.** Instead of `E = {|φ| > M'}` and a limit `M' → M`: for every measurable `s` test with `g = 1_s φ/|φ|`; this gives `∫_s |φ| ≤ M μ(s)`, and `ae_le_of_forall_setIntegral_le` gives `|φ| ≤ M` a.e. (`rvA_5`).

**7. Minor. M04, Schur test, case `M < 0`.** The sentence "or a sum that is `≥ 0` and `< 0`" is not clear. Better: if `s = ∅` both sides are 0; if `a ∈ s`, then `0 ≤ ∑_b K v_b ≤ M u_a`, so `M ≥ 0`. The case `t = ∅` needs nothing special.

**8. Minor. `hardySpace`, docstring.** For `q = ∞` the closure of the polynomials in `L^∞` is the polydisc algebra, not `H^∞`. The project never uses `q = ∞`. Fix: "The Hardy space `H^q(𝔻^ι)`, `1 ≤ q < ∞`, …; for `q = ∞` this closure is smaller than `H^∞`".

**9. Minor. `eLpNorm_helsonPoly`** is a conjunction of three facts, and the first is not an `eLpNorm`. Fix: three theorems, for example `integral_helsonPoly_mul_conj`, `eLpNorm_helsonPoly_one`, `eLpNorm_helsonPoly_two`; change `challenge.json`.

**10. Minor. Notebook B.6 is not a clarification of the paper.** The paper defines `c_j` only for the `j` that divide a number in `I`, and says "for such `j`". The equality is correct as printed. Fix: move it to C as a remark on the Lean version (all `α`, with `≤`).

**11. Minor. Missing clarification.** The definition of `C_d` uses "`φ` has minimal `L^∞` norm"; that a minimal `φ` exists needs an argument (duality `L^1`–`L^∞`). Lean: `exists_rieszProjection_eq_and_eLpNorm_eq`. Add it to B.

**12. Minor. Useful lemma.** `symbolNorm (polyLp 2 r) ≤ eLpNorm (polyFun r) ∞`, and so `hankelNorm (polyLp 2 r) ≠ ∞`, is used in several places (`rvA_8`: `symbolNorm_polyLp_le`, `hankelNorm_polyLp_ne_top`). Add both to `HankelForm`.

## Checks without findings
- **Definitions.** `torusMeasure` is the normalized measure, with product σ-algebra for every `ι`; for infinite `ι` no proof uses continuity on the torus. `hankelForm ψ p = ∫ p conj ψ` is `⟨p, ψ⟩` of the paper. `symbolNorm` over `φ ∈ L²` loses nothing, since bounded functions are in `L²`. `weakNorm`: if `∑ ‖g_j‖‖h_j‖ < ∞` the series converges absolutely a.e. and in `L¹`, otherwise the value is `∞`, so the choice of a.e. convergence is harmless.
- **`∞ · 0`.** In `nehariConst`, `C = ∞` is in the set: `‖H_ψ‖ = 0` implies `ψ = 0` and `symbolNorm 0 = 0`. In the inequalities with `‖p‖₁` or `‖p‖₂`, a zero norm implies `p = 0`. The infima that define `C_d` and `A_d` are attained.
- **Degenerate cases.** `ι` empty, `d = 0`, `m = 0`: all norms and constants are 1 and the statements hold.
- **Hypotheses.** I found none that can be removed in M01–M04. `hd : Even d` is needed for the exponent `d/4`; `le_nehariConst_floor` covers odd `d`.
- **Fidelity.** `le_nehariConst` is the Theorem (also for `d = 0`). `hankelNorm_helsonPoly`, `eLpNorm_helsonPoly`, `weakNorm_helsonPoly` are the claims of p. 341. `hankelNorm_le_ofReal_iff` is "extends to a bounded form on `H² × H²`". `monotone_nehariConst`, `nehariConst_fin_le_nat`, `exists_hankelNorm_ne_top_and_forall_eLpNorm_eq_top` are the paragraph on `𝔻^∞`. `nehari_theorem`, `nehariConst_fin_one` are `C_1 = 1`. `weakFactConst_eq_nehariConst`, `nehari_tfae` are the "rephrasing". The M09 statements justify the definition of `H^q`. All 27 names of `challenge.json` exist, and so do the Lean names cited in the notebook.
- **Numerics.** Norm of the matrix `ρ_{α+β}`: 1.41421, 2, 2.82843 for `d = 2, 4, 6`, equal to `2^{d/4}`. Mean of `|1 + z|`: 1.27324 = `4/π`.
- **Notebook, other items.** B.1, B.2 (the PDF has "with `f_j, g_j` in `H²`"), B.3, B.4, B.5, B.7, B.8, C.1 are correct. C.2 is correct: `(1 + w)/|1 + w|` has the coefficients `2/π` at the frequencies 0 and 1, and the other frequencies of `z₁^{1-n} z₂^n` are not in `ℕ²`.
