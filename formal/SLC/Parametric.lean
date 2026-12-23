import SLC.GridRows
import SLC.RowMatrices
import Mathlib.Tactic.FieldSimp

/-!
# The parameter and the grid in Theorem 9

These results hold for every fixed signed selector graph. They make no
assumption that the graph simulates a particular machine.
-/

namespace SLC

namespace Coding

private theorem pack_pr (n : ℕ) (f : ℕ → ℕ → ℕ)
    (h : ∀ j < n, Primrec fun p => f p j) :
    Primrec fun p => pack n (f p) := by
  induction n generalizing f with
  | zero => exact Primrec.const _
  | succ n ih =>
    exact Primrec₂.natPair.comp (h 0 (by omega))
      (ih (fun p j => f p (j+1)) fun j hj => h (j+1) (by omega))

private def ValuePR (f : ℕ → ℤ) : Prop :=
  (Primrec fun p => (f p).toNat) ∧ (Primrec fun p => (-(f p)).toNat)

private theorem value_const (c : ℤ) : ValuePR fun _ => c :=
  ⟨Primrec.const _, Primrec.const _⟩

private theorem value_plus (c : ℤ) : ValuePR fun p => c + (p : ℤ) := by
  have pos := Primrec.nat_add.comp (Primrec.const c.toNat) Primrec.id
  have neg : Primrec fun _ : ℕ => (-c).toNat := Primrec.const _
  constructor
  · exact (Primrec.nat_sub.comp pos neg).of_eq fun p => by simp only [id]; omega
  · exact (Primrec.nat_sub.comp neg pos).of_eq fun p => by simp only [id]; omega

private theorem vec_pr {d : ℕ} (v : ℕ → Vec d)
    (h : ∀ i, ValuePR fun p => v p i) :
    Primrec fun p => vecCode (v p) := by
  unfold vecCode
  apply pack_pr
  intro j hj
  simp only [dif_pos hj]
  exact Primrec₂.natPair.comp (h ⟨j,hj⟩).1 (h ⟨j,hj⟩).2

private theorem matrix_pr {d r : ℕ} (A : ℕ → Fin r → Vec d)
    (h : ∀ i j, ValuePR fun p => A p i j) :
    Primrec fun p => matrixCode (A p) := by
  unfold matrixCode
  apply pack_pr
  intro i hi
  simp only [dif_pos hi]
  exact vec_pr (fun p => A p ⟨i,hi⟩) (h ⟨i,hi⟩)

end Coding

namespace Grid

variable {m d v k r n : ℕ}

/-- The numerator convention agrees with evaluating the actual rational
inequalities at x / q, y / q. -/
theorem grid_iff (P : Rows n r) {q : ℕ} (hq : 0 < q) (x y : Vec n) :
    OnGrid P q x y ↔ ∀ i, (P.rhs i : ℚ) ≤
      (∑ j, (P.A i j : ℚ) * (x j / (q : ℚ))) +
      ∑ j, (P.B i j : ℚ) * (y j / (q : ℚ)) := by
  have h : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  apply forall_congr'
  intro i
  rw [P.lhs_eq, ← Int.cast_le (R := ℚ), ← mul_le_mul_iff_right₀ h (b := (P.rhs i : ℚ))]
  simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, mul_add, Finset.mul_sum]
  have cancel (a b : ℚ) : (q : ℚ) * (a * (b / q)) = a * b := by field_simp
  simp only [cancel]

namespace System

variable (S : System v m d k)

theorem coefficients (p : ℕ) :
    (S.withCode p).compile.rhs = (S.withCode 0).compile.rhs ∧
    (S.withCode p).compile.B = (S.withCode 0).compile.B ∧
    ∀ i j, (S.withCode p).compile.A i j = (S.withCode 0).compile.A i j +
      if i = 0 ∧ j = 0 then (p : ℤ) else 0 := by
  obtain ⟨rhs, lhs⟩ := S.one_entry p
  refine ⟨rhs, ?_, ?_⟩
  · funext i j
    simp [Rows.B, lhs]
  intro i j
  unfold Rows.A
  rw [lhs]
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp [Rows.unitVec, hi, hj]

theorem code_pr : Primrec fun p => (S.withCode p).compile.toInput := by
  have ha : Primrec fun p => Coding.matrixCode (S.withCode p).compile.A := by
    apply Coding.matrix_pr
    intro i j
    have eqn : (fun p => (S.withCode p).compile.A i j) =
        fun p : ℕ => (S.withCode 0).compile.A i j + if i = 0 ∧ j = 0 then (p : ℤ) else 0 :=
      funext fun p => (S.coefficients p).2.2 i j
    rw [eqn]
    by_cases eq : i = 0 ∧ j = 0
    · simp only [if_pos eq]
      exact Coding.value_plus _
    · simp only [if_neg eq, add_zero]
      exact Coding.value_const _
  have hb : Primrec fun p => Coding.matrixCode (S.withCode p).compile.B := by
    simp only [fun p => (S.coefficients p).2.1]
    exact Primrec.const _
  have hr : Primrec fun p => Coding.vecCode (S.withCode p).compile.rhs := by
    simp only [fun p => (S.coefficients p).1]
    exact Primrec.const _
  exact (Primrec.const _).pair ((Primrec.const _).pair (ha.pair (hb.pair hr)))

theorem family_upper :
    Source.Sigma2 fun p => Nontermination (S.withCode p).compile.Step :=
  Coding.uniform_upper.preimage
    ⟨_, S.code_pr.to_comp, fun p => (S.withCode p).compile.decode_nt.symm⟩

end System
end Grid
end SLC
