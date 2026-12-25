# Proving the height base change (`Matveev/Cited/HeightBaseChange.lean`)

Goal: replace the two pinned `sorry`s `logHeight₁_ringHom` and `wLen_ringHom` by proofs
(plan 2026-11-28, after the audit `cited-audit.md`). Both statements stay as they are.

Route: **ideal norms, not ramification**. We work with `Algebra K L := f.toAlgebra`.
* For `x = a/n` (`a ∈ 𝓞 K`, `n ∈ ℕ`), `mulHeight₁ x = mulHeight ![a, n]`
  (`mulHeight₁_div_eq_mulHeight`). Its finite part is `1/N(span{a, n})`
  (`absNorm_mul_finprod_finitePlace_eq_one`), and `N_L(span_L{a, n}) = N_K(span_K{a, n})^{[L:K]}`
  (`Ideal.absNorm_algebraMap`, with `span (f '' s) = (span s).map`).
* Infinite part: over each `v`, the places `w ∣ v` have `Σ mult w = [L:K]·mult v`, by
  `InfinitePlace.unramifiedPlacesOver_ncard_add_eq_finrank` (`#unram + 2#ram = [L:K]`). Unramified
  means `mult w = mult v`. Ramified means `w` complex over a real `v`, which happens only when `v`
  is real.

Steps (`Matveev/HeightBaseChange/…`, each with `lake build` green):
* H1 ✅ (`Matveev/HeightBaseChange.lean`) `sum_mult_fiber`: `Σ_{w : w.comap (algebraMap K L) = v} mult w = [L:K]·mult v`; then
  `prod_infinitePlace_comap`: `∏_w g(w.comap)^{mult w} = (∏_v g(v)^{mult v})^{[L:K]}`.
* H2 ✅ `mulHeight₁_algebraMap`: `mulHeight₁ (algebraMap K L x) = mulHeight₁ x ^ [L:K]`.
* H3 ✅ (`logHeight₁_ringHom'`; the cited `sorry` is discharged) `logHeight₁_ringHom` from H2 and `[L:ℚ] = [L:K][K:ℚ]`.
* W1 ✅ (`Matveev/WLenBaseChange.lean`, `wLen_smul`) `wLen (c • p) = wLen p` for `c ≠ 0` (product formula), to reduce to integral `p`.
* W2 ✅ (`wLen_algebraMap_int`, `wLen_ringHom'`; the cited `sorry` is discharged) `wLen_ringHom`: the infinite part by H1, the finite part by the ideal norm as in H2;
  `p = 0` separately.
