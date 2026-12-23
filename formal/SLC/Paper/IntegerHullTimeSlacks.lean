import SLC.Paper.IntegerHullTimeLift
import SLC.Paper.IntegerHullComplete
import SLC.Paper.CentralSlacks

/-!
# Central windows and restoration for Theorem 42

Only Lemma 33 is needed to interface with the full set of rows.
On the supported rows the binomial construction gives a single
integral trajectory at some small scale. Restoration can change
that trajectory separately for each requested finite length.
-/

namespace SLC.IntegerHull.Runtime
open Separations

variable {n r b : ℕ}

def Unbounded {X : Type} (R : X → X → Prop) := ∀ l, ∃ x, PathFrom R x l

/-- The exact inputs needed from the central-slack argument. -/
structure Control (P : Rows n r) (I : Type) [Fintype I] where
  index : I → Fin r
  count : Fintype.card I ≤ r
  windows : Unbounded (Over ℚ P) → ∃ U : ℚ,
    Long (rows (fun i => P.A (index i))) (rows (fun i => P.B (index i)))
      (fun i => (P.rhs (index i):ℚ)) U
  restore : ∀ (q l : ℕ) (x : ℕ → Vec n),
    (∀ t < l, ∀ i, (q:ℚ) * P.rhs (index i) ≤
      rows P.A (index i) (castVec (x t)) + rows P.B (index i) (castVec (x (t+1)))) →
    ∃ z, PathFrom (Grid.OnGrid P q) z l

/-- Instantiation from both parts of Lemma 33, including J empty. -/
theorem control (P : Rows n r) : ∃ (I : Type) (_ : Fintype I), Nonempty (Control P I) := by
  classical
  let A := rows P.A
  let B := rows P.B
  let c (i) := (P.rhs i:ℚ)
  let I := {i : Fin r // Slacks.Supported A B i}
  have size : Fintype.card I ≤ r := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective)
  refine ⟨I,inferInstance,⟨⟨Subtype.val,size,?_,?_⟩⟩⟩
  · intro long
    obtain ⟨D,U,trim⟩ := Slacks.central A B c
    refine ⟨U,fun l => ?_⟩
    obtain ⟨_,x,_,path⟩ := long (D+l+D)
    exact ⟨fun t => x (D+t),fun t ht i =>
      trim x (D+l+D) path (D+t) (by omega) (by omega) i.val i.property⟩
  · intro q l x hx
    obtain ⟨u,hu⟩ := Slacks.extend_integer A B (fun i => (q:ℚ) * P.rhs i) l x
      (fun t ht i hi => hx t ht ⟨i,hi⟩)
    refine ⟨_,u,rfl,fun t ht i => ?_⟩
    rw [Rows.lhs_eq,← Int.cast_le (R := ℚ)]
    push_cast
    exact hu t ht i

def timeExponent (n r b : ℕ) := (1 + columns n r + (b+1)) * columns n r

theorem short_scale {s : ℕ} (hs : s ≤ r) (n b : ℕ) :
    Box.radius (columns n s) (2 * 2^b) ≤ 2 ^ timeExponent n r b := by
  let m := columns n r
  have le : columns n s ≤ m :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_succ hs))) _
  have lt : columns n s < 2^m := le.trans_lt Nat.lt_two_pow_self
  have bound : 2 * columns n s * (2 * 2^b) + 1 ≤ 2^(1+m+(b+1)) := by
    rw [pow_add,pow_add 2 1 m,pow_one,pow_succ 2 b,mul_comm (2^b) 2]
    exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left lt (by decide))
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  rw [timeExponent,pow_mul]
  exact (Nat.pow_le_pow_left bound _).trans
    (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) le)

/-- A single denominator works for all the finite path lengths. -/
theorem time_scale (P : Rows n r) (h : Box.Height P (2^b))
    (long : Unbounded (Over ℚ P)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2 ^ timeExponent n r b ∧ Unbounded (Grid.OnGrid P q) := by
  obtain ⟨I,inst,⟨ctrl⟩⟩ := control P
  obtain ⟨U,windows⟩ := ctrl.windows long
  obtain ⟨q,hq,small,x,path⟩ := integral_run _ _ _ (Nat.pow_pos (by decide))
    (fun i => (h (ctrl.index i)).2.1) (fun i => (h (ctrl.index i)).2.2)
    (fun i => (h (ctrl.index i)).1) windows
  exact ⟨q,hq,small.trans (short_scale ctrl.count n b),fun l =>
    ctrl.restore q l x (fun t _ i => path t i)⟩

end SLC.IntegerHull.Runtime
