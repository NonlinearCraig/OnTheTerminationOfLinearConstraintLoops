module

public import Matveev.WeightedLength
public import Matveev.HeightBaseChange
public import Matveev.WLenBaseChange

/-!
# Heights under a finite extension of number fields (formerly cited, now proved)

✅ Both statements are **proved** (2026-11-28): `logHeight₁_ringHom` in
`Matveev/HeightBaseChange.lean` and `wLen_ringHom` in `Matveev/WLenBaseChange.lean`, via ideal
norms (plan `docs/blueprint/height-base-change.md`). The file keeps its place and its statements.

For an embedding `f : K →+* L` of number fields, the places of `L` above
a place `v` of `K` have local degrees summing to `[L : K]`, and `|f x|_w = |x|_v^{[L_w:K_v]}` in
the normalization of `Height.AdmissibleAbsValues`. Hence the (unnormalized) heights multiply by
`[L : K]`. We state this in terms of `ℚ`-degrees:
* `logHeight₁_ringHom`: `[K:ℚ]·logHeight₁ (f x) = [L:ℚ]·logHeight₁ x`;
* `wLen_ringHom`: `wLen w (f ∘ p) ^ [K:ℚ] = wLen w p ^ [L:ℚ]`, for the weighted lengths of §13
  (the weights act at the archimedean places, which restrict to archimedean places).

Classical (e.g. Bombieri–Gubler, *Heights in Diophantine Geometry*, Prop. 1.5.13 and §1.6).
Mathlib v4.36 defines heights over a fixed field only (`Height.logHeight₁`) and has
`absLogHeight₁` without the comparison.
-/

@[expose] public section

open Height

namespace Matveev

/-- **Base change of the height**: `[K:ℚ] logHeight₁ (f x) = [L:ℚ] logHeight₁ x`
(`HeightBaseChange.logHeight₁_ringHom'`). -/
theorem logHeight₁_ringHom {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) (x : K) :
    (Module.finrank ℚ K : ℝ) * logHeight₁ (f x) = Module.finrank ℚ L * logHeight₁ x := by
  exact HeightBaseChange.logHeight₁_ringHom' f x

/-- **Base change of the weighted length**: `‖f ∘ p‖_w^{[K:ℚ]} = ‖p‖_w^{[L:ℚ]}`
(`HeightBaseChange.wLen_ringHom'`). -/
theorem wLen_ringHom {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) {U : Type*} [Fintype U] (w : U → ℝ) (p : U → K) :
    wLen w (fun u ↦ f (p u)) ^ Module.finrank ℚ K = wLen w p ^ Module.finrank ℚ L := by
  exact HeightBaseChange.wLen_ringHom' f w p

end Matveev
