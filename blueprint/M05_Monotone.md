# M05 Monotone ("`C_d` clearly increases with `d`", p. 340)
`e : ι ↪ κ`, `J ψ = ψ(θ ∘ e)`.

1. `measurePreserving_comp_embedding` (in `Torus`): `Measure.map_infinitePi_infinitePi_of_inj`.
2. `polyFun_rename`: `MvPolynomial.eval_rename`. `eLpNorm_polyFun_rename`: `eLpNorm_comp_measurePreserving` with 1.
3. `pullbackLp_polyLp`: `Lp.ext`, `Lp.coeFn_compMeasurePreserving`, 2. `pullbackLp_mem_hardySpace`: `J` is continuous and maps polynomials to polynomials: `Submodule.topologicalClosure`, `map_mem_closure`.
4. `killCompl` puts equal to 0 the variables outside `range e`. `coeff (killCompl p) α = coeff p (α.mapDomain e)`. By M01.9 `‖killCompl p‖₂² = ∑_α |p̂(mapDomain e α)|² ≤ ∑_γ |p̂(γ)|²`, as `mapDomain e` is injective.
5. `hankelForm_pullbackLp`: it is enough to take a monomial `p`. If its variables are in `range e`, it is a renaming and `J` preserves inner products. If it has a variable `k ∉ range e`, the right side is `0` (`killCompl`), and the translation by half a period in the variable `k` (`torusChar_single_half`) changes the sign of the monomial and does not change `Jψ`, so the left side is `0`.
6. `hankelNorm_pullbackLp`. `≤`: `killCompl` is multiplicative, so `H_{Jψ}(f g) = H_ψ(f' g')`, `f' = killCompl f`, and 4. `≥`: `H_ψ(f g) = H_{Jψ}(rename f · rename g)` as `killCompl ∘ rename = id` (`killCompl_rename_app`), and 2.
7. `symbolNorm_le_symbolNorm_pullbackLp`: M03.2: `|H_ψ(p)| = |H_{Jψ}(rename p)| ≤ symbolNorm (Jψ) ‖rename p‖₁ = symbolNorm (Jψ) ‖p‖₁`.
8. `nehariConst_le_of_embedding`: M03.5 (`nehariConst_le_iff`): `symbolNorm ψ ≤ symbolNorm (Jψ) ≤ C_κ ‖H_{Jψ}‖ = C_κ ‖H_ψ‖`. The last two: `Fin.castLEEmb` and `Fin.valEmbedding`.

## Implementation notes
- `hankelForm_pullbackLp` holds for every `ψ ∈ L²`: a monomial with a variable outside `ι` is treated by a translation in this variable, not by density of the polynomials in `H²`.
