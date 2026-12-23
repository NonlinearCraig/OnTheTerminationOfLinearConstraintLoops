import SLC.Concise.BitBound
import SLC.Concise.BitFibre
import SLC.Concise.BitLinear
import SLC.Paper.SeparationProduct

/-!
# A common fixed integer matrix in Theorem 65

The bit family occupies the first block so that its parameter stays
in the top-left entry. The bounded deterministic family occupies the
second block. The reference matrix acts by zero on the bounded block.
Both coordinates of an unused block are constrained at both endpoints.
-/

namespace SLC.CommonMatrix

open Finset Isolation Bit Separations.Sync

variable {n d r s : ℕ}

def join (P : Rows n r) (Q : Rows d s) : Rows (n+d) (r+s) :=
  rows (diag P.A Q.A) (diag P.B Q.B) (Fin.append P.rhs Q.rhs)

theorem split_fe (P : Rows n r) (Q : Rows d s) (x y : W (n+d)) :
    FE (join P Q) x y ↔ FE P (left x) (left y) ∧ FE Q (right x) (right y) :=
  over_iff ⟨n,r,P⟩ ⟨d,s,Q⟩ x y

theorem split_step (P : Rows n r) (Q : Rows d s) (x y : Vec (n+d)) :
    (join P Q).Step x y ↔ P.Step (left x) (left y) ∧ Q.Step (right x) (right y) := by
  rw [cast_iff,split_fe,cast_iff,cast_iff]
  rfl

theorem runs (P : Rows n r) (Q : Rows d s) :
    Nontermination (join P Q).Step ↔ Nontermination P.Step ∧ Nontermination Q.Step := by
  constructor
  · rintro ⟨_,x,_,h⟩
    exact ⟨⟨_,fun t => left (x t),rfl,fun t => ((split_step P Q _ _).mp (h t)).1⟩,
      ⟨_,fun t => right (x t),rfl,fun t => ((split_step P Q _ _).mp (h t)).2⟩⟩
  · rintro ⟨⟨_,x,_,a⟩,⟨_,y,_,b⟩⟩
    refine ⟨_,fun t => Fin.append (x t) (y t),rfl,fun t => ?_⟩
    rw [split_step,left_pair,left_pair,right_pair,right_pair]
    exact ⟨a t,b t⟩

def pad (d : ℕ) : Rows d ((d+d)+(d+d)) :=
  let both := Fin.append (Rows.unitVec (d := d)) (fun i => -Rows.unitVec i)
  rows (Fin.append both 0) (Fin.append 0 both) 0

theorem empty_block (x y : W d) : FE (pad d) x y ↔ x = 0 ∧ y = 0 := by
  rw [matrix_iff]
  simp only [pad,rows_rhs,rows_A,rows_B,Fin.forall_fin_add,Fin.append_left,
    Fin.append_right,Pi.zero_apply,Int.cast_zero,zero_mul,sum_const_zero,zero_add,
    add_zero,Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib]
  have unit (a : W d) (i : Fin d) :
      (∑ j, (Rows.unitVec i j : ℝ) * a j) = a i := by
    simp [Rows.unitVec,ite_mul]
  simp only [unit,neg_nonneg]
  constructor
  · rintro ⟨⟨a,b⟩,c,e⟩
    exact ⟨funext fun i => le_antisymm (b i) (a i), funext fun i => le_antisymm (e i) (c i)⟩
  · rintro ⟨rfl,rfl⟩
    simp

theorem empty_step (x y : Vec d) : (pad d).Step x y ↔ x = 0 ∧ y = 0 := by
  have eq (a : Vec d) : Bit.cast a = 0 ↔ a = 0 := by
    simp [funext_iff,Bit.cast]
  rw [cast_iff,empty_block,eq,eq]

theorem padding_runs (d : ℕ) : Nontermination (pad d).Step :=
  ⟨0,fun _ => 0,rfl,fun _ => (empty_step _ _).mpr ⟨rfl,rfl⟩⟩

theorem determined (P : Rows d s) (det : Deterministic P) :
    Deterministic (join (pad n) P) := by
  intro x y z ay az
  rw [split_step,empty_step] at ay az
  have hl := ay.1.2.trans az.1.2.symm
  have hr := det _ _ _ ay.2 az.2
  apply funext
  rw [Fin.forall_fin_add]
  exact ⟨fun i => congrFun hl i,fun i => congrFun hr i⟩

theorem close {M : Fin n → Vec n} {N : Fin d → Vec d} (P : Rows n r) (Q : Rows d s)
    {C : ℝ} (h : CloseTo M C (FE P)) (k : CloseTo N C (FE Q)) :
    CloseTo (diag M N) C (FE (join P Q)) := by
  intro x y e
  obtain ⟨a,b⟩ := (split_fe P Q x y).mp e
  simp only [action,Separations.Sync.diag,Fin.forall_fin_add,Fin.append_left,Fin.append_right,
    Fin.sum_univ_add,Pi.zero_apply,Int.cast_zero,zero_mul,sum_const_zero,zero_add,add_zero]
  exact ⟨h _ _ a,k _ _ b⟩

theorem close_pad (M : Fin d → Vec d) {C : ℝ} (hc : 0 ≤ C) :
    CloseTo M C (FE (pad d)) := by
  intro x y h i
  obtain ⟨rfl,rfl⟩ := (empty_block _ _).mp h
  simpa [action] using hc

theorem bounded (M : Fin n → Vec n) (P : Rows d s) (b : Bounded ℝ P) :
    ∃ C, 0 ≤ C ∧ CloseTo (diag M (0 : Fin d → Vec d)) C (FE (join (pad n) P)) := by
  obtain ⟨C,hc,bd⟩ := b
  refine ⟨C,hc,close _ _ (close_pad M hc) ?_⟩
  intro x y e i
  simpa [action] using (bd x y e i).2

theorem segment (P : Rows n r) (i : Fin n) (h : Segment (FE P) i) (d : ℕ) :
    Segment (FE (join P (pad d))) (Fin.castAdd d i) := by
  rintro x ⟨z,hz⟩
  rw [split_fe,empty_block] at hz
  obtain ⟨a,z₀,ha⟩ := h (left x) ⟨left z,hz.1⟩
  refine ⟨Fin.append a 0,by rw [Fin.append_left,z₀],fun y => ?_⟩
  rw [split_fe,empty_block]
  change FE P (Bit.cast (left x)) (left y) ∧ _ ↔ _
  rw [ha,hz.2.1]
  simp only [true_and,Fin.forall_fin_add,Fin.append_left,Fin.append_right,
    Pi.zero_apply,Int.cast_zero,ne_eq,Fin.castAdd_inj]
  constructor
  · rintro ⟨⟨lo,hi,rest⟩,e⟩
    exact ⟨lo,hi,rest,fun j _ => congrFun e j⟩
  · rintro ⟨lo,hi,rest,b⟩
    refine ⟨⟨lo,hi,rest⟩,funext fun j => b j ?_⟩
    intro eq
    have v := congrArg Fin.val eq
    simp only [Fin.val_natAdd,Fin.val_castAdd] at v
    omega

end SLC.CommonMatrix
