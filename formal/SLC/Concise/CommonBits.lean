import SLC.Concise.PromisedInput
import SLC.Paper.BoundedGraphReduction

/-!
# Bit bounds on the bounded tape side of the common-matrix construction

The padded system has a fixed number of entries for fixed Q and b.
The exponent coeffBits Q b s is affine in the tape length s.
-/

namespace SLC.CommonMatrix
open Isolation Bit Separations.Sync BoundedGraph BoundedGraph.Tape

variable {n r d t : ℕ} {C : ℤ}

theorem pad_height (n : ℕ) (hc : 1 ≤ C) : Height (pad n) C := by
  have hz : (0 : ℤ) ≤ C := by omega
  simp only [Height,pad,rows_A,rows_B,rows_rhs,Fin.forall_fin_add,Fin.append_left,
    Fin.append_right,Pi.zero_apply,Pi.neg_apply,abs_neg,abs_zero,hz,true_and,and_true]
  simp [Rows.unitVec,apply_ite abs]
  intro i j
  split <;> assumption

theorem join_height {P : Rows n r} {R : Rows d t}
    (hp : Height P C) (hr : Height R C) (hc : 0 ≤ C) : Height (join P R) C := by
  unfold Height
  rw [Fin.forall_fin_add]
  constructor
  · intro i
    simp only [join,rows_rhs,rows_A,rows_B,diag,Fin.append_left]
    refine ⟨(hp i).1,?_⟩
    rw [Fin.forall_fin_add]
    simp only [Fin.append_left,Fin.append_right,Pi.zero_apply,abs_zero,hc,and_self,
      implies_true,and_true]
    exact (hp i).2
  · intro i
    simp only [join,rows_rhs,rows_A,rows_B,diag,Fin.append_right]
    refine ⟨(hr i).1,?_⟩
    rw [Fin.forall_fin_add]
    simp only [Fin.append_left,Fin.append_right,Pi.zero_apply,abs_zero,hc,and_self,
      implies_true,true_and]
    exact (hr i).2

theorem fixed_dimension {Q b : ℕ} (T : Machine Q b) :
    ∃ (n r t : ℕ) (M : Fin n → Vec n) (P : ℕ → Rows n r) (i : Fin n),
      Two M P i ∧ ∀ (s : ℕ) (init : Config Q b s), ∃ R : Rows n t,
      One M R (Reset.Accepts (Next T) (End T) init) ∧
      Height R (4*relax Q b s) ∧ 4*relax Q b s < (2 : ℤ)^coeffBits Q b s ∧
      (¬Reset.Accepts (Next T) (End T) init ↔ ¬Coding.NT R.toInput) := by
  let D := Fintype.card (Col Q b)
  let H := Fintype.card (Row Q b)
  obtain ⟨n,r,M,P,i,h⟩ := two_padded D
  refine ⟨n+D,r,((n+n)+(n+n))+H,diag M (0 : Fin D → Vec D),P,i,h,?_⟩
  intro s init
  obtain ⟨R,_,real,det,ht,le,_,_,acc,_⟩ := reductions T init
  have hc : 1 ≤ 4*relax Q b s := by
    have u := big_enough Q b s
    have v := init.1.1.isLt
    unfold Tape.radius at u
    omega
  have e := acc.trans ((runs (pad n) R).trans (and_iff_right (padding_runs n))).symm
  exact ⟨join (pad n) R,⟨determined R det,bounded M R real,e⟩,
    join_height (pad_height n hc) ht (by omega),le,
    not_congr (e.trans (Rows.decode_nt _).symm)⟩

end SLC.CommonMatrix
