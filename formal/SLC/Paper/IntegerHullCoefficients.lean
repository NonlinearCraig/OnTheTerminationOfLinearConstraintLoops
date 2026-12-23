import SLC.Paper.IntegerHullWidth

/-!
# Coefficients of the auxiliary loop

After substituting the point list, the new coefficients are signed
unit entries and the negatives of the original left sides evaluated
at the chosen integer points. Bound these entries directly, without
constructing an inequality description of the entire integer hull.
-/

namespace SLC.IntegerHull.Box

open Finset
variable {n r b w : ℕ} {I : Type}

def auxExponent (n b w : ℕ) := 2*n + b + w

private theorem dot_bound (a x : Vec n) (ha : ∀ j, (a j).natAbs ≤ 2^b)
    (hx : ∀ j, (x j).natAbs < 2^w) :
    |∑ j, a j * x j| ≤ (n:ℤ) * 2^b * 2^w := by
  calc
    _ ≤ ∑ j, |a j * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, (2:ℤ)^b * 2^w := by
      apply sum_le_sum
      intro j _
      rw [abs_mul]
      have h₁ : |a j| ≤ ((2^b:ℕ):ℤ) := by have := ha j; exact abs_le.mpr (by omega)
      have h₂ : |x j| ≤ ((2^w:ℕ):ℤ) := by have := hx j; exact abs_le.mpr (by omega)
      push_cast at h₁ h₂
      exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
    _ = _ := by simp [mul_assoc]

theorem lhs_bound (P : Rows n r) (height : Height P (2^b)) {z : ZEdge n}
    (fits : Fits w z) (i : Fin r) :
    (P.lhs i z).natAbs ≤ 2 ^ auxExponent n b w := by
  have hi := height i
  have small : |P.lhs i z| ≤ ((2*n * 2^b * 2^w:ℕ):ℤ) := by
    rw [show z = (z.1,z.2) from rfl,Rows.lhs_eq]
    apply (abs_add_le _ _).trans
    apply le_trans (add_le_add (dot_bound _ _ hi.2.1 fits.1) (dot_bound _ _ hi.2.2 fits.2))
    push_cast
    exact le_of_eq (by ring)
  have hn : (P.lhs i z).natAbs ≤ 2*n * 2^b * 2^w := by
    have := abs_le.mp small
    omega
  rw [auxExponent,pow_add,pow_add]
  exact hn.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le))

def Entry (H : ℕ) (q : ℚ) := ∃ z : ℤ, z.natAbs ≤ H ∧ (z:ℚ) = q

theorem Entry.neg {H : ℕ} {q : ℚ} (h : Entry H q) : Entry H (-q) := by
  obtain ⟨z,b,rfl⟩ := h
  exact ⟨-z,by simpa using b,by simp⟩

def basis [DecidableEq I] : Fin n ⊕ I → Aux.State n I :=
  Sum.elim (fun j => (castVec (Rows.unitVec j),0))
    (fun k => (0,fun i => if k = i then 1 else 0))

variable [Fintype I] [DecidableEq I]

private theorem offset_left (v : I → ZEdge n) (j : Fin n) :
    Aux.offset (fun i => liftPair (v i)) (basis (.inl j)) = 0 := by
  simp [Aux.offset,basis]

private theorem offset_right (v : I → ZEdge n) (k : I) :
    Aux.offset (fun i => liftPair (v i)) (basis (.inr k)) = liftPair (v k) := by
  simp [Aux.offset,basis,ite_smul]

theorem coefficients (P : Rows n r) (height : Height P (2^b))
    (v : I → ZEdge n) (fits : ∀ i, Fits w (v i)) :
    let H := 2 ^ auxExponent n b w
    ∀ i : Aux.Index r I, Entry H (Aux.rhs 1 i) ∧
      ∀ j : Fin n ⊕ I, Entry H (Aux.A P (fun t => liftPair (v t)) i (basis j)) ∧
        Entry H (Aux.B P i (basis j)) := by
  intro H
  have pos : 1 ≤ H := Nat.pow_pos (by decide)
  have old : 2^b ≤ H := Nat.pow_le_pow_right (by decide) (by unfold auxExponent; omega)
  have zero : Entry H 0 := ⟨0,by simp,by simp⟩
  have one : Entry H 1 := ⟨1,pos,by simp⟩
  have coord (k : I) (j : Fin n ⊕ I) : Entry H (Aux.coord k (basis j)) := by
    cases j with
    | inl => exact zero
    | inr l =>
      change Entry H (if l = k then 1 else 0)
      split
      · exact one
      · exact zero
  have mass (j : Fin n ⊕ I) : Entry H (Aux.mass (basis j)) := by
    cases j with
    | inl => simpa [Aux.mass,basis] using zero
    | inr => simpa [Aux.mass,basis] using one
  rintro (k|_|_|k|k|i)
  · exact ⟨zero,fun j => ⟨coord k j,zero⟩⟩
  · exact ⟨one,fun j => ⟨mass j,zero⟩⟩
  · exact ⟨one.neg,fun j => ⟨(mass j).neg,zero⟩⟩
  · exact ⟨zero,fun j => ⟨coord k j,(coord k j).neg⟩⟩
  · exact ⟨zero,fun j => ⟨(coord k j).neg,coord k j⟩⟩
  refine ⟨zero,?_⟩
  intro j
  change Entry H (form P i (((basis j).1,0) - Aux.offset (fun k => liftPair (v k)) (basis j))) ∧
    Entry H (form P i (0,(basis j).1))
  cases j with
  | inl j =>
    rw [offset_left,sub_zero]
    change Entry H (form P i (liftPair (Rows.unitVec j,0))) ∧
      Entry H (form P i (liftPair (0,Rows.unitVec j)))
    rw [form_lift,form_lift]
    exact ⟨⟨_,((height i).2.1 j).trans old,rfl⟩,⟨_,((height i).2.2 j).trans old,rfl⟩⟩
  | inr k =>
    rw [offset_right]
    change Entry H (form P i (0 - liftPair (v k))) ∧ Entry H (form P i 0)
    rw [zero_sub,map_neg,form_lift,map_zero]
    exact ⟨(show Entry H (P.lhs i (v k)) from ⟨_,lhs_bound P height (fits k) i,rfl⟩).neg,zero⟩

end SLC.IntegerHull.Box
