# M01 Torus
Notation `μ = torusMeasure ι = infinitePi haar`, `χ_n = torusChar n`, `z_i(θ) = toCircle (θ i)`.

1. `torusMeasure_eq_pi`: `Measure.infinitePi_eq_pi`.
2. `measurable_torusChar`: `Finsupp.prod` is a finite product; `AddCircle.fourier k` is continuous on the circle and `θ ↦ θ i` is measurable. For infinite `ι` do not use continuity on the torus. `norm_torusChar`: `norm_prod`, each factor has norm 1 (`Circle.norm_coe` after `fourier_apply`).
3. `torusChar_add`: `Finsupp.prod_add_index'` with `fourier_zero`, `fourier_add`. `torusChar_neg`: `Finsupp.prod_neg_index`, `fourier_neg`, `map_prod`. `torusChar_apply_add`: `Finsupp.prod_mul`, and `fourier k (x + y) = fourier k x * fourier k y` (`fourier_apply`, `smul_add`, `toCircle_add`).
4. `measurePreserving_add_right_torus`: `Measure.infinitePi_map_pi` with the maps `x ↦ x + t i`, which preserve Haar measure (`map_add_right_eq_self`). Hence the instance `(torusMeasure ι).IsAddRightInvariant`.
5. `torusChar_single_half`: if `n i ≠ 0` and `t = Pi.single i (1/(2 n i))`, then `χ_n(t) = -1` (`fourier_add_half_inv_index` says it for `fourier`). `integral_torusChar`. `n = 0`: integral of 1 in a probability space. `n ≠ 0`: by 3, `χ_n(θ + t) = -χ_n(θ)`, so `∫ χ_n = 0` (`integral_eq_zero_of_add_right_eq_neg`).
6. `polyFun_monomial`: `MvPolynomial.eval_monomial`; `Finsupp.prod_mapRange_index`; `fourier (k:ℤ) x = (toCircle x)^k` (`fourier_apply`, `toCircle_nsmul`). `polyFun_eq_sum`: `MvPolynomial.as_sum` / `eval_eq'`-type lemma and 6. Measurability and boundedness by `C = ∑ ‖coeff‖` follow. `memLp_polyFun`: `MemLp.of_bound` in a finite measure. `polyFun_one`: the polynomial `1` has the value `1`.
7. `eNorm_polyLp`: `Lp.eNorm_toLp`. `polyLp_eq_of_ae_eq`: `Lp.ext`. `hardySpace_eq`: both are topological closures of the same submodule: `{f | ∃ p, f =ᵐ polyFun p} = range polyLp`. `polyLp_mem_hardySpace`: `Submodule.le_topologicalClosure`. `exists_norm_sub_polyLp_lt`: `Metric.mem_closure_iff`.
8. `hankelForm_eq_inner`: `L2.inner_def`, `inner ℂ a b = b * conj a` for `ℂ` (`RCLike.inner_apply`), `coeFn_polyLp`.
9. `hankelForm_polyLp`: by linearity (inner product, finite sums) and `∫ χ_α conj χ_β = ∫ χ_{α-β} = [α = β]`, with `toFreq` injective. `norm_polyLp_two_sq`: the case `r = p` of 9 and `inner_self_eq_norm_sq_to_K`.
10. `eLpNorm_polyFun_eq_zero`: `eLpNorm_eq_zero_iff` gives `polyFun p = 0` a.e.; then `polyLp 2 p = 0`, and by 9 all coefficients vanish. The converse is clear.
11. `hardySpace_ext`: `ψ - ψ'` is in `H²` and orthogonal to the range of `polyLp 2` (by 8), which is dense in `H²`; so it is orthogonal to itself (`Submodule.mem_orthogonal`, `Submodule.orthogonal_closure`).
12. `rieszProjection_mem`: `Submodule.starProjection_apply_mem`. `hankelForm_rieszProjection`: `φ - P φ ⟂ H²` (`Submodule.sub_starProjection_mem_orthogonal`) and 8. `rieszProjection_eq_iff`: `→` by the previous one; `←` by 11.

## Implementation notes
- The inclusion of `L²` in `L¹` is Tau Ceti's `MeasureTheory.Lp.ofExponentLEL`; there is no project definition for it.
- `lintegral_eNorm_mul_le` (`∫ ‖g h‖ ≤ ‖g‖₂ ‖h‖₂`) is in `Torus`; `HankelForm` and `WeakFactorization` use it.
- `measurePreserving_comp_embedding` (used by `Example` and `Monotone`) is Mathlib's `Measure.map_infinitePi_infinitePi_of_inj`.
- `polyLp` is defined for every `q`; only the lemmas about norms and `H^q` need `[Fact (1 ≤ q)]`.
