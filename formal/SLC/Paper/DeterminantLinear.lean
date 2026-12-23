import SLC.Paper.DeterminantRecurrence
import SLC.Paper.TimedRowsAffine

/-!
# Linear equations determining the sign of a determinant

There is one scalar q and one matrix B per stage. At stage t+1 the
trace row first determines the scalar, because its multiplier t+1 is
nonzero. The other rows then determine the full next matrix.
-/

namespace SLC.Determinant

open Matrix

variable {r : ℕ} (U : Matrix (Fin r) (Fin r) ℤ)
  {K : Type} [Field K]

structure Recurrence (z : Fin (r+1) → K) (Y : Fin (r+1) → Fin r → Fin r → K) : Prop where
  start : z 0 = 1
  identity : ∀ i j, Y 0 i j = if i = j then 1 else 0
  scalar : ∀ t : Fin r, ((t.val : K)+1) * z t.succ =
    ∑ j, ∑ i, (U i j : K) * Y t.castSucc j i
  matrix : ∀ (t : Fin r) (i j : Fin r),
    Y t.succ i j + (∑ l, (U l j : K) * Y t.castSucc i l) =
      if i = j then z t.succ else 0

noncomputable def scalars (K : Type) [Field K] (t : Fin (r+1)) : K := (q U t.val : K)

noncomputable def matrices (K : Type) [Field K] (t : Fin (r+1)) (i j : Fin r) : K :=
  (B U t.val i j : K)

theorem recurrence (K : Type) [Field K] :
    Recurrence U (scalars U K) (matrices U K) where
  start := by simp [scalars,q_zero]
  identity i j := by simp [matrices,B_zero,apply_ite Int.cast]
  scalar t := by
    have e := congrArg (Int.cast : ℤ → K) (q_step U t.val)
    simpa only [scalars,matrices,Int.cast_mul,Int.cast_add,Int.cast_natCast,Int.cast_one,
      Int.cast_sum,Fin.val_succ,Fin.val_castSucc] using e
  matrix t i j := by
    have e := congrArg (Int.cast : ℤ → K) (B_step U t.val i j)
    simpa only [scalars,matrices,Int.cast_mul,Int.cast_add,Int.cast_sum,apply_ite Int.cast,
      Int.cast_zero,Fin.val_succ,Fin.val_castSucc] using e

variable {U} [LinearOrder K] [IsStrictOrderedRing K]

theorem Recurrence.unique {z z' : Fin (r+1) → K} {Y Y' : Fin (r+1) → Fin r → Fin r → K}
    (h : Recurrence U z Y) (g : Recurrence U z' Y') (t : Fin (r+1)) :
    z t = z' t ∧ Y t = Y' t := by
  induction t using Fin.induction with
  | zero =>
    exact ⟨h.start.trans g.start.symm,funext fun i => funext fun j =>
      (h.identity i j).trans (g.identity i j).symm⟩
  | succ t ih =>
    have scalar : z t.succ = z' t.succ := by
      apply mul_left_cancel₀ (add_pos_of_nonneg_of_pos (Nat.cast_nonneg t.val) zero_lt_one).ne'
      rw [h.scalar,g.scalar,ih.2]
    refine ⟨scalar,?_⟩
    funext i j
    have eq := h.matrix t i j
    rw [ih.2,scalar,← g.matrix t i j] at eq
    exact add_right_cancel eq

theorem Recurrence.last {z : Fin (r+1) → K} {Y : Fin (r+1) → Fin r → Fin r → K}
    (h : Recurrence U z Y) : z (Fin.last r) = (U.det : K) := by
  rw [(h.unique (recurrence U K) _).1,scalars,Fin.val_last,q_last]

/-- True asks for strict positivity. False asks for the complementary sign. -/
def Answer (side : Bool) (z : ℤ) : Prop := if side then 0 < z else z ≤ 0

/-- The last row is an inequality. Its feasibility is opposite to the desired
threshold answer. Integrality gives the gap between zero and one. -/
def FinalRow (side : Bool) (z : K) : Prop :=
  (if side then z else -z) ≤ (if side then 0 else -1)

theorem finalRow_cast (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (side : Bool) (z : ℤ) : FinalRow side (z : K) ↔ ¬ Answer side z := by
  cases side
  · simp only [FinalRow,Answer,Bool.false_eq_true,if_false,neg_le_neg_iff,not_le]
    rw [← Int.cast_one (R := K),Int.cast_le]
    omega
  · simp [FinalRow,Answer]

end SLC.Determinant
