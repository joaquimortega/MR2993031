# Final review (rv2): MR2993031

## Verdict

**The formalization is faithful. No blocker.** The definitions say what the paper means, no theorem is made trivial or weaker by a junk value, and every claim
of the paper outside the README's "Not proved" line has a matching statement. The mathematics of the notebook is correct. The corrected paper needs two
changes before it is sent to the authors (findings 1 and 2). The rest is minor.

The review was made at commit `82e6ff6`, while the quality branches `qual/qA` and `qual/qB` were still open. The checks of Lean files must be repeated after
they are merged.

## Findings

### Major

**1. Corrected paper, p. 340 of the journal, the definition of `C_d` (CHANGES row 3).** The new sentence "A `$\varphi$` of minimal norm exists by the
Hahn–Banach theorem and the duality of `$L^1$` and `$L^\infty$`" has no hypothesis. It is false for a `$\psi$` that is not the projection of a bounded
function, and according to the note at the end such `$\psi$` with `$H_\psi$` bounded exist for `$d\ge2$`. The Lean statement
(`exists_rieszProjection_eq_and_eLpNorm_eq`) has the hypothesis `symbolNorm ψ ≠ ∞`.
Replacement:

> If $\psi=P_+\varphi$ for some bounded function $\varphi$, then there is such a $\varphi$ of minimal norm, by the Hahn--Banach theorem and the duality of
> $L^1$ and $L^\infty$.

**2. Corrected paper, introduction, p. 339.** The abstract is changed to "was stated to hold", but the introduction still says without any mark that Nehari's
theorem, with the results of [1] and [5], "says that `$H_\psi$` extends to a bounded form ... if and only if `$\psi=P_+\varphi$`". A reader of the body does
not learn that the note at the end contradicts this sentence.
Replacement (one marked insertion): after "in the general case" add

> (see, however, the note at the end of the paper)

### Minor

**3. Corrected paper, abstract (CHANGES row 1).** "By theorems of ... Nehari's theorem (...) was stated to hold" is not correct English: a theorem is not
stated "by theorems". Replacement for the first sentence:

> Ferguson and Lacey ($d=2$) and Lacey and Terwilleger ($d>2$) stated that Nehari's theorem (i.e., if $H_\psi$ is a bounded Hankel form on $H^2(\D^d)$ with
> analytic symbol $\psi$, then there is a function $\varphi$ in $L^\infty(\T^d)$ such that $\psi$ is the Riesz projection of $\varphi$) holds on the polydisc
> $\D^d$ for $d>1$; see the note at the end of the paper.

**4. Corrected paper p. 340 (row 5) and NOTEBOOK B.3.** No reason is given for "the minimal norm of `$\varphi$` does not decrease"; the reasons given are
for the norm of the form only. Replacement in the paper:

> (a function $\psi$ of $d$ variables is also a function of $d+1$ variables; setting $z_{d+1}=0$ is multiplicative on the polynomials and does not increase
> the norm in $H^2$, so that $\|H_\psi\|$ is the same; and if $P_+\varphi=\psi$ on $\T^{d+1}$, then the mean of $\varphi$ over $z_{d+1}$ is a symbol of
> $\psi$ on $\T^d$ with no larger norm)

Replacement in NOTEBOOK B.3, from "The norm of the form" to "does not decrease.":

> The norm of the form does not change, because setting `z_{d+1} = 0` in a holomorphic polynomial is multiplicative and does not increase the norm in `H²`.
> The minimal norm of `φ` does not decrease, because the mean over `z_{d+1}` of a symbol in `d + 1` variables is a symbol in `d` variables with no larger norm.

**5. Corrected paper, after the Theorem (row 4).** "For odd `$d$` we have `$C_d\ge C_{d-1}$`" uses `$C_0$` for `$d=1$`, which the paper does not define.
Replacement: "For odd $d\ge3$ we have $C_d\ge C_{d-1}$, as explained below."

**6. Corrected paper, note at the end.** NOTEBOOK A.2 and the README say that the two preprints have not been checked; the note, which carries the authors'
names, does not. This is for the authors to decide. Proposal: after "`$C_d=A_d=\infty$` for `$d\ge2$`." add "We have not checked these preprints." (or delete
the corresponding reservation once they have). Also replace "The proof shows, whether or not $C_d$ is finite, that" by "For even $d$ the proof shows,
whether or not $C_d$ is finite, that".

**7. `fixed/CHANGES.md` and `make_fixed.py`.** Some differences from the journal have no mark: the e-mail addresses and the line with the date of reception
are omitted, and the three footnotes are joined into one. No formula is affected. Add to the header of `CHANGES.md` (through `make_fixed.py`):

> Not marked: the layout, the three footnotes of the first page (joined into one), and the e-mail addresses and date of reception (omitted).

**8. NOTEBOOK, headings of A and B.** The classification is not quite right. A.2 is not an established mistake of this paper: it concerns a quoted theorem
and rests on preprints that were not checked. B.1 (missing complex conjugate) and B.2 (`f_j, g_j` for `g_j, h_j`) are real, harmless slips, not
clarifications. Proposal: heading "A. Mistakes, and the status of the quoted theorem"; add after the heading of B: "B.1 and B.2 are small slips; the other
entries are clarifications."

**9. NOTEBOOK A.2, the sentence in parentheses.** "That the case `d = 2` implies `d > 2`" does not say which case. Replacement:

> (The failure for `d = 2` implies the failure for every `d > 2`, by `nehari_tfae` and `monotone_nehariConst`.)

**10. README, "Checks".** `@MAIN@` is an unfilled placeholder: replace it by `29`. `blueprint/QUALITY_PASS.md` does not exist at this commit: write it, or
delete the line. Both must be done before publication.

**11. README, introduction.** "let `C_d` be the smallest constant with `‖φ‖_∞ ≤ C_d ‖H_ψ‖`" does not say which `φ`. Replacement:

> let `C_d` be the smallest constant `C` such that every bounded form `H_ψ` has such a `φ` with `‖φ‖_∞ ≤ C ‖H_ψ‖`.

**12. README, "What is proved".** The claim of the paper that `‖f‖_{1,w}` is a norm (p. 340, "we get an alternate norm") is proved but is not in the
table. Add to the row of p. 340 on weak factorization: `weakNorm_add_le`, `weakNorm_const_smul`, `eLpNorm_one_le_weakNorm`.

**13. README, "Building".** "a library of the same author" has no clear antecedent. Replacement: "a library by the author who directed the formalization".

**14. `blueprint/README.md`.** "the paper forgets the conjugate": replace by "the paper omits the conjugate". "and it is false according to the preprints of
2026": replace by "and two preprints of 2026, not checked here, announce that it is false".

**15. Tracked files that only make sense inside the project.** `blueprint/GUIDE_impl.md`, `GUIDE_quality.md`, `GUIDE_review.md` are instructions to the
workers (worktrees, locks, referee letters), and `scripts/setup_packages.sh` has default paths of one machine. Proposal: remove the three guides from the
repository, and make the two default paths in the script relative or required variables.

## Checked without findings

**Paper.** All four page images of the journal PDF.

**Definitions.** Normalized measure (`infinitePi` of Haar, equal to the product for finite index); `H^q` as closure of polynomials; `P₊`; `H_ψ`; `‖H_ψ‖`
(supremum over polynomials in the unit ball); `symbolNorm` (empty infimum is `∞`, which is right); `C_d` (`∞` always belongs to the set; `∞·0 = 0` is
harmless because `‖H_ψ‖ = 0` forces `ψ = 0`); `‖·‖_{1,w}` (unconditional a.e. convergence agrees with `L¹` convergence when the sum of norms is finite);
`A_d`; polynomial (1) (`⌊d/2⌋` pairs; `d = 0` gives `1`; the statements that need even `d` assume it). When `C_d = ∞` the Theorem is trivially true; this is
disclosed, and `le_symbolNorm_helsonPoly` with `hankelNorm_helsonPoly` carries the content for one form, with `symbolNorm ψ ≠ ∞`.

**Statements and coverage.** The 29 statements of the challenge file against the paper; the README table line by line (pages, exponents, names; `schur_test`
exists); the names cited in the notebook exist. `scratch/rv2_ax.lean`: the 29 theorems use only `propext`, `Classical.choice`, `Quot.sound`. No `sorry`
or `set_option` in `NehariPolydisc/`. The comparator log is newer than the last change of the Lean sources.

**Computations.** `2^{d/4}(π/4)^{d/2} = (π²/8)^{d/4}` (A.1 is right, and it is fair: the printed inequality is not claimed to be false).
`‖f‖₁ = (4/π)^{d/2}`, `‖f‖₂ = 2^{d/4}`, `H_ψ(f) = 2^{d/2}`, the Schur sum. B.1, B.2, B.5, B.6, B.7, B.8. B.4: the Lean proof does use the uniform
boundedness principle. C.2: for one pair, `f/|f| = z₁ (1+w)/|1+w|` with `w = z₂ z̄₁`; the coefficients of `w⁰` and `w¹` are `2/π` and they are the only
analytic ones, so `P₊((π/2) f/|f|) = f`; the pairs are independent. C.2 and C.3 are right.

**Corrected paper.** The clean and marked PDFs against the journal, page by page and formula by formula: apart from the points in finding 7, all changes are
marked and have a reason (`d/4`, the two conjugates, `g_j, h_j`, the added sentences and references). No new error in a formula.

**Not checked.** The arXiv statements of A.2 (checked by the coordinator). No fresh build of the whole project or new comparator run.
