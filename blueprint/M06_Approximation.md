# M06 Approximation
This part is not in the paper: the paper uses without comment that `H_ψ` is a bounded functional for `‖·‖_{1,w}`. For general `ψ ∈ H²` this needs an approximation, since `∑ g_j h_j` converges only in `L¹`.

1. `fejerKernel` is a finite product of nonnegative measurable bounded factors.
2. `integral_fejerKernel_mul_torusChar`: the integral of `K χ_n` is `fejerFactor s N n`. For `z = toCircle x`: `|1+z|^{2N} = ((1+z)(1+z⁻¹))^N = z^{-N}(1+z)^{2N} = ∑_{k=0}^{2N} binom(2N,k) z^{k-N}`. Induction on `s`, for all frequencies `n` at once. `s = ∅`: `integral_torusChar`. Adding `i ∉ s`: the new factor of `K` shifts the frequency in the variable `i` by `k - N`, so `∫ K_{s∪i} χ_n = ∑_k binom(2N,k)/binom(2N,N) · fejerFactor s N (n + (k-N) e_i)`. In this sum only `k = N - n_i` can be nonzero, and then `n + (k-N) e_i` is `n` with the variable `i` erased; `fejerFactor (s∪i) N n` is the factor of `i` alone times that of the erased frequency. `integrable_fejerKernel`: `K` is bounded and measurable.
3. `integral_fejerKernel`: `n = 0` in 2. `finite_fejerFactor_ne_zero`: `n.support ⊆ s` and `|n i| ≤ N` (`Set.Finite` of `Finsupp` in a box: `Finsupp.finite…` or the image of `Fintype.piFinset`). `tendsto_fejerFactor`: for fixed `k`, `binom(2N, N+k)/binom(2N, N) = ∏_{j=1}^{|k|} (N-j+1)/(N+j) → 1` (induction on `|k|`, symmetry `binom(2N, N+k) = binom(2N, N-k)`), and `|n i| ≤ N` for large `N`.
4. `fejerPoly`: `r = ∑ m(α) conj(H_ψ(z^α)) z^α` with `m = fejerFactor` real. `hankelForm_fejerPoly_monomial`: M01.9: `H_r(z^γ) = conj(r̂(γ)) = m(γ) H_ψ(z^γ)`.
5. `hankelNorm_fejerPoly_le`. For `t ∈ 𝕋^ι` and a polynomial `f` let `f_t` be obtained by replacing `z_i` with `z_i(t) z_i` (an algebra homomorphism); then `polyFun f_t θ = polyFun f (θ + t)`, `(f g)_t = f_t g_t`, `‖f_t‖₂ = ‖f‖₂` (invariance of the measure), and the monomial `z^α` is multiplied by `χ_α(t)`. By linearity and 2, 4: `H_r(p) = ∫ K(t) H_ψ(p_t) dt` (finite sum over the coefficients of `p`). Hence `|H_r(f g)| ≤ ∫ K(t) |H_ψ(f_t g_t)| dt ≤ ‖H_ψ‖ ‖f‖₂ ‖g‖₂ ∫ K = ‖H_ψ‖ ‖f‖₂ ‖g‖₂`.
6. `exists_poly_hankelNorm_le_and_norm_sub_lt`: `s` is the union of the supports of the exponents of `p`; `H_r(p) - H_ψ(p) = ∑_{α ∈ supp p} p̂(α)(m(α) - 1) H_ψ(z^α) → 0` as `N → ∞`.
7. (In `HankelForm`.) `eNorm_integral_mul_mul_conj_polyFun_le`: true for polynomials by the definition of `‖H_r‖`, and both sides are continuous in `L² × L²` because `r` is bounded.
8. (In `HankelForm`.) `eNorm_integral_mul_conj_polyFun_le_weakNorm`: if `f = ∑ g_j h_j` with finite sum `S`: `∫ f conj r = ∑ ∫ g_j h_j conj r`, so `≤ ‖H_r‖ S` by 7. Infimum over the factorizations; if `‖H_r‖ = 0` then `r = 0`, and `‖H_r‖ < ∞` always, as `r` is bounded.
9. `eNorm_hankelForm_le_weakNorm`: for `ε > 0` take `r` from 6: `|H_ψ(p)| ≤ |H_r(p)| + ε ≤ ‖H_r‖ ‖p‖_{1,w} + ε ≤ ‖H_ψ‖ ‖p‖_{1,w} + ε`; `H_r(p) = ∫ p conj r`. If the product on the right is `∞`, clear.

## Implementation notes
- The Fourier coefficients of the kernel are computed by induction on the set of variables, for all frequencies at the same time (`fejerFactor_insert`); no product of integrals is needed.
- Items 7 and 8 are in `HankelForm.lean`.
- `integrable_fejerKernel`, `integrable_fejerKernel_mul_torusChar` and `sum_coeff_smul_monomial` are public, since `HardyIdentification` uses them.
