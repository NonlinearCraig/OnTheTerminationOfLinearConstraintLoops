module

public import Matveev.AuxSystem
public import Matveev.Split18
set_option linter.unusedSectionVars false

/-!
# Changing the base point `v₀` within its coset

Blueprint M6c7b8 (the open point of 7d). [M] chooses `v₀` *after* solving (9.9) for `s = 0`:
"We denote by `v₀` a vector in the space of multipowers corresponding to some non-zero value of
`p(l)`" ([M] end of §15). In our setup the coefficients (9.8) depend on `v₀`, but only mildly:
* the shift `w₀ = v₀ − [Nv₀]/N` of (9.7) depends only on `v₀ mod (1/N)ℤⁿ ⊇ 𝓜ₙ`
  (`shift_eq_of_sub_mem`), so the integer coordinates `k = N(l − w₀)` do not change
  (`kInt_rebase`);
* the exponential part `ᾱ^{x(l − v₀)}` changes by the common factor `ᾱ^{x(v₀ − v₀')}`
  (`coeff_rebase`).
So the equations (9.9) for `s = 0` hold for `v₀'` iff they hold for `v₀` (`coeff_rebase_sum`).
-/

@[expose] public section

open Finset

namespace Matveev

variable {K : Type*} [Field K] {σ : K →+* ℂ} {ι : Type*} [Fintype ι] {α : ι → K} {ℓ : ι → ℂ}

/-- The shift `w₀` depends only on the coset of `v₀` modulo `Λ`. -/
lemma shift_eq_of_sub_mem {Λ : AddSubgroup (ι → ℝ)} {v₀ v₀' : ι → ℝ} (hv : v₀' - v₀ ∈ Λ)
    (hN : (intLattice ι).relIndex Λ ≠ 0) :
    shift ((intLattice ι).relIndex Λ) v₀' = shift ((intLattice ι).relIndex Λ) v₀ := by
  funext j
  set N := (intLattice ι).relIndex Λ
  obtain ⟨k, hk⟩ := nsmul_mem_intLattice hv j
  simp only [Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul] at hk
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  have e : (N : ℝ) * v₀' j = (N : ℝ) * v₀ j + k := by rw [← hk]; ring
  unfold shift
  rw [e, round_add_intCast]
  push_cast
  field_simp
  linarith

/-- The integer coordinates `k = N(l − w₀)` do not change with `v₀` in its coset. -/
lemma kInt_rebase {l v₀ v₀' : ι → ℝ} (hl : l - v₀ ∈ fracMult σ α ℓ)
    (hl' : l - v₀' ∈ fracMult σ α ℓ) (hv : v₀' - v₀ ∈ fracMult σ α ℓ)
    (hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0) : kInt hl' hN = kInt hl hN := by
  funext j
  have h1 := kInt_spec hl' hN j
  have h2 := kInt_spec hl hN j
  rw [shift_eq_of_sub_mem hv hN] at h1
  exact_mod_cast h1.symm.trans h2

/-- **The coefficients (9.8) for another base point**: they change by a common factor. -/
lemma coeff_rebase [CharZero K] [DecidableEq ι] (H : ℕ) (hH : 1 ≤ H) (L₀ S : ℕ) (b : ι → ℤ)
    (j₀ : ι) {v₀ v₀' : ι → ℝ} (𝓛 : Finset (ι → ℝ)) (h𝓛 : ∀ l ∈ 𝓛, l - v₀ ∈ fracMult σ α ℓ)
    (h𝓛' : ∀ l ∈ 𝓛, l - v₀' ∈ fracMult σ α ℓ) (hv : v₀ - v₀' ∈ fracMult σ α ℓ)
    (hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0) (x : ℤ) (m : ι → ℕ)
    (u : Fin (L₀ + 1) × {l // l ∈ 𝓛}) :
    coeff H hH L₀ S b j₀ v₀' 𝓛 h𝓛' hN x m u =
      coeff H hH L₀ S b j₀ v₀ 𝓛 h𝓛 hN x m u *
        expPart σ α ℓ (AddSubgroup.zsmul_mem _ hv x) := by
  have hv' : v₀' - v₀ ∈ fracMult σ α ℓ := by
    have := neg_mem hv; rwa [neg_sub] at this
  unfold coeff expVec
  rw [kInt_rebase (h𝓛 u.2.1 u.2.2) (h𝓛' u.2.1 u.2.2) hv' hN]
  rw [expPart_add_eq σ α ℓ (AddSubgroup.zsmul_mem _ (h𝓛 u.2.1 u.2.2) x)
    (AddSubgroup.zsmul_mem _ hv x) (AddSubgroup.zsmul_mem _ (h𝓛' u.2.1 u.2.2) x)
    (by rw [← smul_add]; congr 1; abel)]
  ring

/-- The equations (9.9) for `s = 0` do not depend on the base point within its coset. -/
lemma coeff_rebase_sum [CharZero K] [DecidableEq ι] (H : ℕ) (hH : 1 ≤ H) (L₀ S : ℕ)
    (b : ι → ℤ) (j₀ : ι) {v₀ v₀' : ι → ℝ} (𝓛 : Finset (ι → ℝ))
    (h𝓛 : ∀ l ∈ 𝓛, l - v₀ ∈ fracMult σ α ℓ) (h𝓛' : ∀ l ∈ 𝓛, l - v₀' ∈ fracMult σ α ℓ)
    (hv : v₀ - v₀' ∈ fracMult σ α ℓ) (hN : (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0)
    (x : ℤ) (m : ι → ℕ) (p : Fin (L₀ + 1) × {l // l ∈ 𝓛} → K)
    (h : ∑ u, coeff H hH L₀ S b j₀ v₀ 𝓛 h𝓛 hN x m u * p u = 0) :
    ∑ u, coeff H hH L₀ S b j₀ v₀' 𝓛 h𝓛' hN x m u * p u = 0 := by
  simp_rw [coeff_rebase H hH L₀ S b j₀ 𝓛 h𝓛 h𝓛' hv hN x m]
  have e : ∑ u, coeff H hH L₀ S b j₀ v₀ 𝓛 h𝓛 hN x m u *
      expPart σ α ℓ (AddSubgroup.zsmul_mem _ hv x) * p u =
      expPart σ α ℓ (AddSubgroup.zsmul_mem _ hv x) *
        ∑ u, coeff H hH L₀ S b j₀ v₀ 𝓛 h𝓛 hN x m u * p u := by
    rw [mul_sum]; exact sum_congr rfl fun u _ ↦ by ring
  rw [e, h, mul_zero]

end Matveev
