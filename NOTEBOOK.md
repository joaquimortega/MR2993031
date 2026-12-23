# Notebook: mistakes, clarifications and simplifications
J. Ortega-Cerdà, K. Seip, *A lower bound in Nehari's theorem on the polydisc*, J. Anal. Math. 118 (2012), 339–342. Pages of the journal. "Lean" gives the name of the corresponding statement (namespace `Nehari`).

## A. Mistakes
**A.1 (p. 340, bound for `A_d`).** The paper says "Our proof shows that we also have `A_d ≥ (π²/8)^{d/2}`". The exponent must be `d/4`. The proof gives `‖f‖_{1,w} = ‖f‖₂ = 2^{d/4}` and `‖f‖₁ = (4/π)^{d/2}`, so `A_d ≥ 2^{d/4} (π/4)^{d/2} = (π²/8)^{d/4}`. This agrees with the Theorem, because `A_d = C_d` (B.5). Lean: `le_weakFactConst`, `weakFactConst_eq_nehariConst`.

**A.2 (pp. 339–340, the quoted theorem for `d ≥ 2`).** The paper quotes Nehari's theorem on `𝔻^d` for `d = 2` (Ferguson and Lacey) and `d > 2` (Lacey and Terwilleger). A gap was found later in the proofs (I. Holmes, S. Treil, A. Volberg, *Dyadic bi-parameter repeated commutator and dyadic product BMO*, arXiv:2101.00763). In December 2026 two preprints announced that the theorem is **false for every `d ≥ 2`**: A. Limani, K.-M. Perfekt, E. Rydhe, arXiv:2612.24626, and T. Ma, Y. Lu, C. Zu, arXiv:2612.27073. We have not checked these preprints. If they are right, `C_d = A_d = ∞` for `d ≥ 2`.
The Theorem of the paper does not use the quoted result. If `C_d` is defined as the smallest constant in `[0, ∞]`, the Theorem is true in any case, and the proof gives more than the Theorem says: one explicit form with `‖H_ψ‖ = 2^{d/4}`, for which every bounded `φ` with `P₊φ = ψ` has `‖φ‖_∞ ≥ (π/2)^{d/2}`. This statement does not depend on whether `C_d` is finite. Lean: `nehariConst` has values in `[0, ∞]`; `hankelNorm_helsonPoly`, `le_symbolNorm_helsonPoly`. The case `d = 1` is true and is proved here (`nehari_theorem`, `nehariConst_fin_one`).

## B. Clarifications
**B.1 (p. 340, matrix of the form).** With `H_ψ(fg) = ⟨fg, ψ⟩` (p. 339) and `ρ_n` the coefficients of `ψ`, the formula is `H_ψ(fg) = ∑ conj(ρ_{jk}) a_j b_k`; also `H_ψ(f) = ∑ a_n conj(ρ_n)` on p. 341. In the example `ρ_n` is real. Lean: `hankelForm_mul_eq_sum`, `hankelForm_polyLp`.

**B.2 (p. 340, weak factorization).** "`f = ∑ g_j h_j` with `f_j, g_j` in `H²`" should be "with `g_j, h_j` in `H²`".

**B.3 (p. 340, "`C_d` clearly increases with `d`").** The proof: a function `ψ` of `d` variables is a function of `d + 1` variables. The norm of the form does not change, because for holomorphic polynomials to put `z_{d+1} = 0` is multiplicative and does not increase the norm in `H²`; the minimal norm of `φ` does not decrease. "Increases" means "does not decrease". Lean: `monotone_nehariConst`, `hankelNorm_pullbackLp`.

**B.4 (p. 340, `C_∞`).** That there is a constant `C_∞` if Nehari's theorem holds on the infinite-dimensional polydisc needs an argument (uniform boundedness principle). Lean: `nehariConst_ne_top_of_forall`; the conclusion is `exists_hankelNorm_ne_top_and_forall_eLpNorm_eq_top`.

**B.5 (p. 340, "Nehari's theorem can be rephrased").** The exact statement is `A_d = C_d` for every `d`, also `d = ∞`. In one direction one needs that `H_ψ` is a bounded functional for `‖·‖_{1,w}`: this is not immediate, since a weak factorization converges only in `L¹` and `ψ` is only in `H²`. We approximate `ψ` by polynomials with Fejér kernels, which do not increase `‖H_ψ‖`. Lean: `weakFactConst_eq_nehariConst`, `enorm_hankelForm_le_weakNorm`, `nehari_tfae`.

**B.6 (p. 341, Schur test).** The equality `∑_k ρ_{jk} c_k = 2^{d/4} c_j` is for `j` that divides some number in `I`; for the other `j` the left side is 0. Lean: `sum_coeff_pairPoly_mul_le`, `schur_test`.

**B.7 (p. 341, `‖f‖₁`).** The "explicit computation": the pairs of variables are independent, `|z₁ + z₂| = |1 + z̄₁z₂|`, and the mean of `|1 + e^{it}| = 2|cos(t/2)|` is `4/π`. Lean: `eLpNorm_pairPoly_one`.

**B.8 (abstract).** "grows at least exponentially with `d`": the Theorem is for even `d`; for odd `d` use B.3, or the same example with `(d-1)/2` pairs. Lean: `le_nehariConst_floor`.

## C. Remarks and simplifications
**C.1.** The primes are not necessary: multi-indices give the same sums, with `Ω(j)` the degree.

**C.2.** For the form of the proof the bound `(π/2)^{d/2}` is attained: `φ = (π/2)^{d/2} f/|f|` has `P₊φ = f`. So this example gives exactly the ratio `(π²/8)^{d/4}`. (Not formalized.)
