import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A strict sign prefix followed by zeros survives positive filtering. -/

namespace SLC.Paper.Signs

open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {m : ℕ}

/-- One strict sign up to a cut, then all zero. Either part can be empty. -/
def Signed (m : ℕ) (t : ℕ → K) : Prop :=
  ∃ σ : K, (σ = 1 ∨ σ = -1) ∧ ∃ p ≤ m,
    (∀ i < p, 0 < σ * t i) ∧ ∀ i, p ≤ i → i < m → t i = 0

theorem Signed.filter (hm : 2 ≤ m) {t : ℕ → K} (h : Signed (3*m-2) t)
    (c : Fin (2*m-1) → K) (h0 : c ⟨0, by omega⟩ = 1) (hn : ∀ j, 0 ≤ c j) :
    Signed m (fun i => ∑ j, c j * t (i+j.val)) := by
  obtain ⟨σ, hσ, p, hp, pos, vanish⟩ := h
  refine ⟨σ, hσ, min p m, min_le_right _ _, ?_, ?_⟩
  · intro i hi
    dsimp only
    rw [mul_sum]
    apply sum_pos'
    · intro j _
      rw [mul_left_comm]
      apply mul_nonneg (hn _)
      by_cases hit : i+j.val < p
      · exact (pos _ hit).le
      · rw [vanish _ (by omega) (by omega), mul_zero]
    · refine ⟨⟨0, by omega⟩, mem_univ _, ?_⟩
      rw [h0, one_mul]
      exact pos _ (by simp only [Nat.add_zero]; omega)
  · intro i hi hi'
    apply sum_eq_zero
    intro j _
    rw [vanish (i+j.val) (by omega) (by omega), mul_zero]

end SLC.Paper.Signs
