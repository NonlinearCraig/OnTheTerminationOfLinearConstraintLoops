import SLC.PhysicalReserveCore

/-!
# Budget increments of a complete round

The departure from P and the return from Q each count as a nonwaiting
edge. Both have weight zero. The charged index for an edge of the trial
is its position after removing the initial waits.
-/

namespace SLC.PhysicalReserve

open SLC.Physical SLC.Reserves SLC.Blocks
open SLC.Budgets (Mark)

variable {A : Schedule} {i j l k : ℕ}

private theorem charge_next (h : A.active i j = k) (g : A.active i (j+1) = k+1) :
    A.charge i (j+1) = A.charge i j + (1 + 3 * A.W i k) := by
  rw [Schedule.charge,Schedule.charge,h,g,Finset.sum_range_succ]

private theorem charge_same (h : A.active i (j+1) = A.active i j) :
    A.charge i (j+1) = A.charge i j := by
  rw [Schedule.charge,Schedule.charge,h]

theorem budget_P (hj : j < A.waits i) :
    A.budget true i (j+1) = A.budget true i j + 2 ∧
    A.budget false i (j+1) = A.budget false i j - 1 := by
  have len := A.len_eq i
  have non : 1 ≤ nonwaiting (A.n i) := by unfold nonwaiting; omega
  have c := charge_same (A := A) (i := i) (j := j)
    (by unfold Schedule.active Schedule.pDone Schedule.qDone; omega)
  simp [Schedule.budget,Schedule.bonus,Schedule.pDone,Schedule.qDone,c,
    show ¬ A.waits i < j+1 by omega,show ¬ A.waits i < j by omega,
    show ¬ A.len i ≤ j+1 by omega,show ¬ A.len i ≤ j by omega]
  omega

theorem budget_trial (hj : A.waits i ≤ j)
    (he : j < A.waits i + nonwaiting (A.n i) - 1) :
    A.budget true i (j+1) =
      A.budget true i j + (-1 + (if j-A.waits i = 0 then 3 else 0) -
        3 * (A.W i (j-A.waits i) : ℤ)) ∧
    A.budget false i (j+1) =
      A.budget false i j + (-1 - 3 * (A.W i (j-A.waits i) : ℤ)) := by
  have len := A.len_eq i
  have c := charge_next (A := A) (i := i) (j := j) (k := j-A.waits i)
    (by unfold Schedule.active Schedule.pDone Schedule.qDone; omega)
    (by unfold Schedule.active Schedule.pDone Schedule.qDone; omega)
  simp [Schedule.budget,Schedule.bonus,Schedule.pDone,Schedule.qDone,c,
    show A.waits i < j+1 by omega,
    show ¬ A.len i ≤ j+1 by omega,show ¬ A.len i ≤ j by omega]
  split_ifs <;> omega

theorem budget_Q (hj : A.waits i + nonwaiting (A.n i) - 1 ≤ j)
    (he : j+1 < A.len i) :
    A.budget true i (j+1) = A.budget true i j - 1 ∧
    A.budget false i (j+1) = A.budget false i j + 2 := by
  have len := A.len_eq i
  have non : 2 ≤ nonwaiting (A.n i) := by unfold nonwaiting; omega
  have c := charge_same (A := A) (i := i) (j := j)
    (by unfold Schedule.active Schedule.pDone Schedule.qDone; omega)
  simp [Schedule.budget,Schedule.bonus,Schedule.pDone,Schedule.qDone,c,
    show A.waits i < j+1 by omega,show A.waits i < j by omega,
    show ¬ A.len i ≤ j+1 by omega,show ¬ A.len i ≤ j by omega]
  omega

theorem budget_return (he : j+1 = A.len i)
    (hz : A.W i (nonwaiting (A.n i)-1) = 0) :
    A.budget true i (j+1) = A.budget true i j - 1 ∧
    A.budget false i (j+1) = A.budget false i j + 2 := by
  have len := A.len_eq i
  have non : 2 ≤ nonwaiting (A.n i) := by unfold nonwaiting; omega
  have c := charge_next (A := A) (i := i) (j := j) (k := nonwaiting (A.n i)-1)
    (by unfold Schedule.active Schedule.pDone Schedule.qDone; omega)
    (by unfold Schedule.active Schedule.pDone Schedule.qDone; omega)
  rw [hz] at c
  simp [Schedule.budget,Schedule.bonus,Schedule.pDone,Schedule.qDone,c,
    show A.waits i < j+1 by omega,show A.waits i < j by omega,
    show A.len i ≤ j+1 by omega,show ¬ A.len i ≤ j by omega]
  omega


variable {R : Type} [Fintype R] {a : R} {w : List (Letter R)}

theorem scheduled_length (h : Single a A.p A.e A.r (A.n i) w) :
    (full (A.waits i) w).length = A.len i := by
  rw [full_length,A.len_eq,← h.length]
  omega

theorem budget_step (h : Single a A.p A.e A.r (A.n i) w)
    (hw : ∀ k, A.W i k = (core w k).weight.toNat)
    (idx : j < (full (A.waits i) w).length) :
    let x := core (full (A.waits i) w) j
    let o := (full (A.waits i) w)[j]
    A.budget true i (j+1) = A.budget true i j + charge x o .P ∧
    A.budget false i (j+1) = A.budget false i j + charge x o .Q := by
  have len := h.length
  have endPos := scheduled_length (A := A) (i := i) h
  dsimp only
  by_cases hj : j < A.waits i
  · obtain ⟨eq,mark⟩ := before idx hj
    obtain ⟨x,y⟩ := budget_P hj
    simp [Physical.charge,eq,mark,zero_weight,x,y]
    omega
  by_cases he : j < A.waits i + w.length
  · obtain ⟨eq,letter⟩ := middle idx (by omega) he
    obtain ⟨x,y⟩ := budget_trial (A := A) (i := i) (j := j) (by omega) (by omega)
    have cost := h.measured (j := j-A.waits i) (by omega)
    rw [hw,cost] at x y
    rw [eq,letter]
    simp only [Physical.charge,h.mark,x,y]
    by_cases isFirst : j - A.waits i = 0 <;> simp [isFirst]
  · obtain ⟨eq,mark⟩ := h.after idx (by omega)
    have q : A.budget true i (j+1) = A.budget true i j - 1 ∧
        A.budget false i (j+1) = A.budget false i j + 2 := by
      by_cases last : j+1 = A.len i
      · apply budget_return last
        rw [hw,← len,Nat.add_sub_cancel,h.at_end,zero_weight]
        rfl
      · exact budget_Q (by omega) (by omega)
    simp [Physical.charge,eq,mark,zero_weight,q.1,q.2]
    omega

end SLC.PhysicalReserve
