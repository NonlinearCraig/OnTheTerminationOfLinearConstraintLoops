module

public import Matveev.BlichfeldtProof

/-!
# Blichfeldt's theorem, counting form ([M] §10)

✅ **Formerly cited, now proved** (`Matveev/BlichfeldtProof.lean`, 2026-11-28). Blichfeldt's
theorem (Cassels, *An introduction to the geometry of numbers*, Ch. 3, Theorem 1; [M] §10 cites
it as [7]). Let `Λ ⊆ ℝⁿ` be a lattice of covolume `d` and `S` a bounded measurable set. Then some
translate `Λ + v₀` meets `S` in at least `vol(S)/d` points.

Here `Λ ⊇ ℤⁿ` has finite index `N = [Λ : ℤⁿ]`, so `d = 1/N` and the bound is `N vol(S)`. [M]
states it with a strict `>`; the `≥` form suffices for §10, where it gives
`|L₀| ≥ (½nη)^{−κ}(N/Ω) Lⁿ`.
-/

@[expose] public section

open MeasureTheory

namespace Matveev

/-- **Blichfeldt** (counting form; proved in `Matveev/BlichfeldtProof.lean`). -/
theorem blichfeldt_count {ι : Type*} [Fintype ι] (Λ : AddSubgroup (ι → ℝ))
    (hΛ : intLattice ι ≤ Λ) (hN : (intLattice ι).relIndex Λ ≠ 0) (S : Set (ι → ℝ))
    (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) :
    ∃ (v₀ : ι → ℝ) (P : Finset (ι → ℝ)), (↑P ⊆ S) ∧ (∀ p ∈ P, p - v₀ ∈ Λ) ∧
      ((intLattice ι).relIndex Λ : ENNReal) * volume S ≤ P.card :=
  BlichfeldtProof.blichfeldt_count' Λ hΛ hN S hS hSb

end Matveev
