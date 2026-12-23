# M05 Monotone ("`C_d` clearly increases with `d`", p. 340)
`e : ι ↪ κ`, `J ψ = ψ(θ ∘ e)`.

1. `measurePreserving_comp_embedding`: `Measure.eq_infinitePi`: for a finite set `s ⊆ ι` and measurable `t_i`, the preimage of `∏_{i∈s} t_i` is the cylinder over `s.map e`; `Measure.infinitePi_pi`. (Or `infinitePi_map_restrict'` for `range e` and `infinitePi_map_piCongrLeft`.)
2. `polyFun_rename`: `MvPolynomial.eval_rename`. `eLpNorm_polyFun_rename`: `eLpNorm_comp_measurePreserving` with 1.
3. `pullbackLp_polyLp`: `Lp.ext`, `Lp.coeFn_compMeasurePreserving`, 2. `pullbackLp_mem_hardySpace`: `J` is continuous and maps polynomials to polynomials: `Submodule.topologicalClosure`, `map_mem_closure`.
4. `killCompl` puts equal to 0 the variables outside `range e`. `coeff (killCompl p) α = coeff p (α.mapDomain e)`. By M01.9 `‖killCompl p‖₂² = ∑_α |p̂(mapDomain e α)|² ≤ ∑_γ |p̂(γ)|²`, as `mapDomain e` is injective.
5. `hankelForm_pullbackLp`: for `ψ = polyLp r` both sides are `∑ p̂(e α) conj r̂(α)` (M01.9, `coeff_rename_mapDomain`, `coeff_rename_eq_zero`). Both are continuous in `ψ`, and the polynomials are dense in `H²`.
6. `hankelNorm_pullbackLp`. `≤`: `killCompl` is multiplicative, so `H_{Jψ}(f g) = H_ψ(f' g')`, `f' = killCompl f`, and 4. `≥`: `H_ψ(f g) = H_{Jψ}(rename f · rename g)` as `killCompl ∘ rename = id` (`killCompl_rename_app`), and 2.
7. `symbolNorm_le_symbolNorm_pullbackLp`: M03.2: `|H_ψ(p)| = |H_{Jψ}(rename p)| ≤ symbolNorm (Jψ) ‖rename p‖₁ = symbolNorm (Jψ) ‖p‖₁`.
8. `nehariConst_le_of_embedding`: M03.5 (`nehariConst_le_iff`): `symbolNorm ψ ≤ symbolNorm (Jψ) ≤ C_κ ‖H_{Jψ}‖ = C_κ ‖H_ψ‖`. The last two: `Fin.castLEEmb` and `Fin.valEmbedding`.
