module

public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Algebra.Order.Round
public import Matveev.FracMult

/-!
# The objects of [M] §9, for `s = 0`

Blueprint M6c3c2 (see `docs/blueprint/m6c.md` for the plan and the design decisions).

* `Mset n M = {m ∈ ℕⁿ : Σ m ≤ M}`: the multi-indices `m̃' = (m₀, …, m_{n−1})` with
  `‖m̃'‖ ≤ M`. Its size is at most `C(M + n, n) ≤ (M + n)ⁿ/n!` (`card_Mset_le`), which is the
  bound used for the number of equations `I` in (15.8).
* `nsmul_mem_intLattice`: `N·𝓜ₙ ⊆ ℤⁿ` for a lattice `𝓜ₙ ⊇ ℤⁿ` of index `N` (Lagrange; this is
  [M]'s `Nλ(μ) ∈ ℤⁿ`, (10.1)).
* `shift w₀` (9.7): `w₀ = v₀ − [Nv₀]/N` satisfies `|w₀,j| ≤ 1/(2N)` (`abs_shift_le`), and
  `N(l − w₀) ∈ ℤⁿ` whenever `l − v₀ ∈ 𝓜ₙ` (`nsmul_sub_shift_mem`).
-/

@[expose] public section

open Finset

namespace Matveev

/-- The multi-indices `m ∈ ℕⁿ` with `Σ_j m_j ≤ M`. -/
def Mset (n M : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ ↦ range (M + 1)).filter fun m ↦ ∑ j, m j ≤ M

lemma mem_Mset {n M : ℕ} {m : Fin n → ℕ} : m ∈ Mset n M ↔ ∑ j, m j ≤ M := by
  simp only [Mset, mem_filter, Fintype.mem_piFinset, mem_range, and_iff_right_iff_imp]
  intro h j
  exact Nat.lt_succ_of_le ((single_le_sum (fun i _ ↦ Nat.zero_le (m i)) (mem_univ j)).trans h)

/-- `|{m ∈ ℕⁿ : Σ m ≤ M}| ≤ C(M + n, n)` (stars and bars, with a slack coordinate). -/
lemma card_Mset_le_choose (n M : ℕ) : (Mset n M).card ≤ (M + n).choose n := by
  classical
  let f : (Fin n → ℕ) → (Fin (n + 1) →₀ ℕ) := fun m ↦
    Finsupp.equivFunOnFinite.symm (Fin.snoc m (M - ∑ j, m j))
  have hsum : ∀ m ∈ Mset n M, ∑ i, (Fin.snoc m (M - ∑ j, m j) : Fin (n + 1) → ℕ) i = M := by
    intro m hm
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have := mem_Mset.mp hm
    omega
  have hmaps : ∀ m ∈ Mset n M, f m ∈ (univ : Finset (Fin (n + 1))).finsuppAntidiag M := by
    intro m hm
    rw [mem_finsuppAntidiag]
    refine ⟨?_, subset_univ _⟩
    simpa [f] using hsum m hm
  have hinj : Set.InjOn f (Mset n M) := by
    intro m _ m' _ h
    funext j
    have := congrArg (fun g : Fin (n + 1) →₀ ℕ ↦ g (Fin.castSucc j)) h
    simpa [f] using this
  have h := card_le_card_of_injOn f hmaps hinj
  rw [card_finsuppAntidiag_nat_eq_choose, card_univ, Fintype.card_fin] at h
  calc (Mset n M).card ≤ (n + 1 + M - 1).choose M := h
    _ = (M + n).choose n := by
        rw [show n + 1 + M - 1 = M + n by omega, Nat.choose_symm_add]

/-- `|{m ∈ ℕⁿ : Σ m ≤ M}| ≤ (M + n)ⁿ/n!`. -/
lemma card_Mset_le (n M : ℕ) : ((Mset n M).card : ℝ) ≤ ((M : ℝ) + n) ^ n / n.factorial := by
  have h := card_Mset_le_choose n M
  calc ((Mset n M).card : ℝ) ≤ ((M + n).choose n : ℝ) := by exact_mod_cast h
    _ ≤ (((M + n : ℕ) : ℝ) ^ n) / n.factorial := Nat.choose_le_pow_div n (M + n)
    _ = ((M : ℝ) + n) ^ n / n.factorial := by push_cast; ring

/-- **`N·𝓜ₙ ⊆ ℤⁿ`**: if `ℤⁿ ⊆ Λ` has index `N`, then `N • l ∈ ℤⁿ` for `l ∈ Λ`. -/
lemma nsmul_mem_intLattice {ι : Type*} {Λ : AddSubgroup (ι → ℝ)} {l : ι → ℝ} (hl : l ∈ Λ) :
    (intLattice ι).relIndex Λ • l ∈ intLattice ι :=
  AddSubgroup.nsmul_relIndex_mem (intLattice ι) hl

/-- The shift `w₀ = v₀ − [Nv₀]/N` of (9.7) (`[·]` the nearest integer). -/
noncomputable def shift {ι : Type*} (N : ℕ) (v₀ : ι → ℝ) : ι → ℝ :=
  fun j ↦ v₀ j - round ((N : ℝ) * v₀ j) / N

/-- `|w₀,j| ≤ 1/(2N)` (9.7). -/
lemma abs_shift_le {ι : Type*} {N : ℕ} (hN : 0 < N) (v₀ : ι → ℝ) (j : ι) :
    |shift N v₀ j| ≤ 1 / (2 * N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h := abs_sub_round ((N : ℝ) * v₀ j)
  have e : shift N v₀ j = ((N : ℝ) * v₀ j - round ((N : ℝ) * v₀ j)) / N := by
    unfold shift; field_simp
  rw [e, abs_div, abs_of_pos hN0, div_le_div_iff₀ hN0 (by positivity)]
  nlinarith

/-- `N(l − w₀) ∈ ℤⁿ` whenever `l − v₀ ∈ Λ`, `Λ ⊇ ℤⁿ` of index `N`. -/
lemma nsmul_sub_shift_mem {ι : Type*} {Λ : AddSubgroup (ι → ℝ)} {l v₀ : ι → ℝ}
    (hl : l - v₀ ∈ Λ) (hN : (intLattice ι).relIndex Λ ≠ 0) (j : ι) :
    ∃ k : ℤ, ((intLattice ι).relIndex Λ : ℝ) *
      (l j - shift ((intLattice ι).relIndex Λ) v₀ j) = k := by
  set N := (intLattice ι).relIndex Λ
  obtain ⟨k, hk⟩ := nsmul_mem_intLattice hl j
  refine ⟨k + round ((N : ℝ) * v₀ j), ?_⟩
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  simp only [Pi.smul_apply, Pi.sub_apply, nsmul_eq_mul] at hk
  unfold shift
  push_cast
  rw [← hk]
  field_simp
  ring

end Matveev
