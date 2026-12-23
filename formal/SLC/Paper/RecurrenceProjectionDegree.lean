import SLC.Paper.RecurrenceProjectionRing
import Mathlib.Algebra.Polynomial.BigOperators

/-! # Lemma 66, degree estimates for projection and multiplier -/

namespace SLC.RecurrenceProjection

open Matrix Polynomial Finset

variable {K : Type} [CommRing K] {m n r d a b c : ℕ}

theorem degree_mul {L : Matrix (Fin m) (Fin r) K[X]} {W : Matrix (Fin r) (Fin n) K[X]}
    (hL : ∀ i j, (L i j).natDegree ≤ a) (hW : ∀ i j, (W i j).natDegree ≤ b)
    (i : Fin m) (j : Fin n) : ((L*W) i j).natDegree ≤ a+b := by
  rw [Matrix.mul_apply]
  apply natDegree_sum_le_of_forall_le
  exact fun k _ => natDegree_mul_le.trans (Nat.add_le_add (hL i k) (hW k j))

theorem degree_det {M : Matrix (Fin r) (Fin r) K[X]}
    (h : ∀ i j, (M i j).natDegree ≤ d) : M.det.natDegree ≤ r*d := by
  rw [Matrix.det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast,zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  simpa only [card_univ,Fintype.card_fin,smul_eq_mul] using
    (sum_le_card_nsmul univ (fun i => (M (σ i) i).natDegree) d (fun i _ => h _ _))

theorem degree_minor {P : Matrix (Fin m) (Fin n) K[X]}
    (h : ∀ i j, (P i j).natDegree ≤ d) (J : Fin r → Fin m) (I : Fin r → Fin n) :
    (P.submatrix J I).det.natDegree ≤ r*d :=
  degree_det (fun i j => h (J i) (I j))

theorem degree_adjugate {M : Matrix (Fin r) (Fin r) K[X]}
    (h : ∀ i j, (M i j).natDegree ≤ d) (i j : Fin r) :
    (M.adjugate i j).natDegree ≤ r*d := by
  rw [adjugate_apply]
  apply degree_det
  intro k l
  rw [updateRow_apply]
  split
  · simp [Pi.single_apply]
    split <;> simp
  · exact h k l

theorem degree_select (J : Fin r → Fin m) (i : Fin r) (j : Fin m) :
    (select K[X] J i j).natDegree ≤ 0 := by
  simp only [select,Matrix.submatrix_apply,id_eq,Matrix.one_apply]
  split <;> simp

variable (L : Matrix (Fin m) (Fin r) K[X]) (W : Matrix (Fin r) (Fin n) K[X])
  (Y : Matrix (Fin n) (Fin r) K[X])

theorem degree_multiplier (hL : ∀ i j, (L i j).natDegree ≤ a)
    (hW : ∀ i j, (W i j).natDegree ≤ b) (hY : ∀ i j, (Y i j).natDegree ≤ c)
    (J : Fin r → Fin m) (I : Fin r → Fin n) (i : Fin n) (j : Fin m) :
    (multiplier L W Y J I i j).natDegree ≤ r*b + (c + r*a) := by
  have h : ∀ i j, ((L.submatrix J id).adjugate i j).natDegree ≤ r*a :=
    degree_adjugate (fun k l => hL (J k) l)
  rw [multiplier,Matrix.smul_apply,smul_eq_mul]
  exact natDegree_mul_le.trans (Nat.add_le_add (degree_minor hW id I)
    (degree_mul (degree_mul hY h) (degree_select J) i j))

/-- One projection works simultaneously for every minor of the specified order.
A nonzero determinant is needed only for the subsequent recurrence argument. -/
def BoundedProjection (P : Matrix (Fin m) (Fin n) K[X]) (r dR dZ : ℕ) : Prop :=
  ∃ R : Matrix (Fin n) (Fin n) K[X], (∀ i j, (R i j).natDegree ≤ dR) ∧
    ∀ (J : Fin r → Fin m) (I : Fin r → Fin n),
      ∃ Z : Matrix (Fin n) (Fin m) K[X], Projects P R Z (P.submatrix J I).det ∧
        ∀ i j, (Z i j).natDegree ≤ dZ

theorem of_factorization {P : Matrix (Fin m) (Fin n) K[X]}
    (hP : P = L*W) (inv : W*Y = 1) (hL : ∀ i j, (L i j).natDegree ≤ a)
    (hW : ∀ i j, (W i j).natDegree ≤ b) (hY : ∀ i j, (Y i j).natDegree ≤ c) :
    BoundedProjection P r (c+b) (r*b + (c+r*a)) :=
  ⟨projection W Y,degree_mul hY hW,fun J I =>
    ⟨multiplier L W Y J I,projects L W Y hP inv J I,degree_multiplier L W Y hL hW hY J I⟩⟩

end SLC.RecurrenceProjection
