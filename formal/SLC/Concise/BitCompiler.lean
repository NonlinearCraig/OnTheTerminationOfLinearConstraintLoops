import SLC.Concise.BitBody
import SLC.Concise.BitBound
import SLC.Concise.BitFibre

/-! # Compiling the bit construction to parameterized integer matrices -/

namespace SLC.Bit
open Grid Rows Isolation
noncomputable section

variable {n r m d v k : ℕ}

/-- The bit at the target occurs only in the two interval rows. -/
def Free (P : Rows n r) (i : Fin n) : Prop :=
  ∃ a b : Fin r, a ≠ b ∧ P.rhs a = 0 ∧ P.rhs b = -1 ∧
    (∀ j, P.A a j = 0 ∧ P.A b j = 0 ∧ P.B a j = unitVec i j ∧ P.B b j = -unitVec i j) ∧
    ∀ j, j ≠ a → j ≠ b → P.B j i = 0

def Binary (P : Rows n r) : Prop :=
  ∀ {x y z w}, P.Step x y → P.Step x z → P.Step x w → y = z ∨ y = w ∨ z = w

theorem binary_of_segment {P : Rows n r} {i : Fin n} (h : Segment (FE P) i) : Binary P := by
  intro x y z w hy hz hw
  obtain ⟨a,_,fixed⟩ := h x ⟨cast y,(cast_iff P x y).mp hy⟩
  have part (u : Vec n) (e : P.Step x u) :
      (u i = 0 ∨ u i = 1) ∧ ∀ j, j ≠ i → u j = a j := by
    obtain ⟨lo,hi,v⟩ := (fixed _).mp ((cast_iff P _ _).mp e)
    simp only [cast] at lo hi v
    have l : 0 ≤ u i := by exact_mod_cast lo
    have t : u i ≤ 1 := by exact_mod_cast hi
    exact ⟨by omega,fun j hj => by exact_mod_cast v j hj⟩
  have same {u t : Vec n} (eu : P.Step x u) (et : P.Step x t) (eq : u i = t i) : u = t := by
    funext j
    by_cases e : j = i
    · exact e.symm ▸ eq
    · exact ((part _ eu).2 j e).trans ((part _ et).2 j e).symm
  have yb := (part _ hy).1
  have zb := (part _ hz).1
  have wb := (part _ hw).1
  have e : y i = z i ∨ y i = w i ∨ z i = w i := by omega
  exact e.imp (same hy hz) (fun e => e.imp (same hy hw) (same hz hw))

private theorem pack_pr (n : ℕ) (f : ℕ → ℕ → ℕ)
    (h : ∀ i < n, Primrec fun p => f p i) :
    Primrec fun p => Coding.pack n (f p) := by
  induction n generalizing f with
  | zero => exact Primrec.const _
  | succ n ih =>
    exact Primrec₂.natPair.comp (h 0 (by omega))
      (ih (fun p j => f p (j+1)) fun j hj => h (j+1) (by omega))

/-- The complete encoding is primitive recursive whenever the single
variable coefficient is p at row and column zero. -/
theorem one_entry_pr (P : ℕ → Rows (n+1) (r+1))
    (val : ∀ p, (P p).A 0 0 = (p : ℤ))
    (fixed : ∀ p, (P p).rhs = (P 0).rhs ∧ (P p).B = (P 0).B ∧
      ∀ i j, ¬(i = 0 ∧ j = 0) → (P p).A i j = (P 0).A i j) :
    Primrec fun p => (P p).toInput := by
  have a : Primrec fun p => Coding.matrixCode (P p).A := by
    unfold Coding.matrixCode
    apply pack_pr
    intro i hi
    simp only [dif_pos hi,Coding.vecCode]
    apply pack_pr
    intro j hj
    simp only [dif_pos hj]
    by_cases eq : (⟨i,hi⟩ : Fin (r+1)) = 0 ∧ (⟨j,hj⟩ : Fin (n+1)) = 0
    · simp only [eq.1,eq.2,val]
      exact Primrec₂.natPair.comp
        (Primrec.id.of_eq (by intro p; simp))
        ((Primrec.const 0).of_eq (by intro p; omega))
    · simp only [fun p => (fixed p).2.2 _ _ eq]
      exact Primrec.const _
  have b : Primrec fun p => Coding.matrixCode (P p).B := by
    simp only [fun p => (fixed p).2.1]
    exact Primrec.const _
  have c : Primrec fun p => Coding.vecCode (P p).rhs := by
    simp only [fun p => (fixed p).1]
    exact Primrec.const _
  exact (Primrec.const _).pair ((Primrec.const _).pair (a.pair (b.pair c)))

variable (S : System v m d k) (R : Rows (size m d) r)

def front (p : ℕ) : Form (size m d) :=
  (p : ℤ) • src 0 - src (yi S.c) + src (yi S.a)

def compile (p : ℕ) : Rows (size m d) (r+3) :=
  ⟨Fin.cons (front S p) (Fin.cons (dst eta) (Fin.cons (-dst eta) R.lhs)),
    Fin.cons 0 (Fin.cons 0 (Fin.cons (-1) R.rhs))⟩

theorem compile_iff {l : Fin m → Bool} (eq : ∀ x y, FE R x y ↔ Body S l x y) (p : ℕ) :
    FE (K := ℝ) (compile S R p) = Edge S l p := by
  funext x y
  apply propext
  unfold FE
  rw [Fin.forall_fin_succ]
  simp only [compile,Fin.cons_zero,Fin.cons_succ]
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,front,map_add,map_sub,map_zsmul,
    zsmul_eq_mul,eval_src,eval_dst,map_neg,Int.cast_zero,Int.cast_neg,
    Int.cast_one,Int.cast_natCast,neg_le_neg_iff]
  change (0 ≤ (p : ℝ) * x 0 - pos x S.c + pos x S.a ∧
    0 ≤ y eta ∧ y eta ≤ 1 ∧ FE R x y) ↔ _
  rw [eq,Edge]
  exact and_congr_left' (by constructor <;> intro h <;> linarith)

private theorem front_eval (p : ℕ) (x y : Vec (size m d)) :
    front S p (x,y) = (p : ℤ) * x 0 - pos x S.c + pos x S.a := by
  simp [front,src,pos]

theorem free (h : ∀ j, R.B j eta = 0) (p : ℕ) : Free (compile S R p) eta := by
  refine ⟨Fin.succ 0,Fin.succ (Fin.succ 0),?_,rfl,rfl,?_,?_⟩
  · exact fun e => (Fin.succ_ne_zero _) (Fin.succ_injective _ e).symm
  · intro j
    have eq : unitVec j (eta : Fin (size m d)) = unitVec eta j := by simp [unitVec,eq_comm]
    simp only [A,B,compile,Fin.cons_succ,Fin.cons_zero,AddMonoidHom.neg_apply,
      dst,AddMonoidHom.mk'_apply,eq,Pi.zero_apply,neg_zero,and_self]
  · intro j ne ne'
    cases j using Fin.cases with
    | zero =>
      change front S p (0,unitVec eta) = 0
      simp [front_eval,pos]
    | succ j =>
      cases j using Fin.cases with
      | zero => exact (ne rfl).elim
      | succ j =>
        cases j using Fin.cases with
        | zero => exact (ne' rfl).elim
        | succ j =>
          simpa only [B,compile,Fin.cons_succ] using h j

theorem matrices : Family.Matrices (compile S R) := by
  have value (p) : (compile S R p).A 0 0 = (p : ℤ) := by
    change front S p (unitVec 0,0) = _
    have hz (i : Fin d) : (0 : Fin (size m d)) ≠ yi i := (Fin.succ_ne_zero _).symm
    simp [front_eval,pos,unitVec,hz]
  have fixed (p) : (compile S R p).rhs = (compile S R 0).rhs ∧
      (compile S R p).B = (compile S R 0).B ∧
      ∀ i j, ¬ (i = 0 ∧ j = 0) → (compile S R p).A i j = (compile S R 0).A i j := by
    refine ⟨rfl,?_,?_⟩
    · funext i j
      cases i using Fin.cases with
      | zero => simp [B,compile,front_eval]
      | succ i => simp only [B,compile,Fin.cons_succ]
    · intro i j ne
      cases i using Fin.cases with
      | zero =>
        have nj : j ≠ 0 := fun e => ne ⟨rfl,e⟩
        simp [A,compile,front_eval,unitVec,nj]
      | succ i => simp only [A,compile,Fin.cons_succ]
  exact ⟨value,fixed,one_entry_pr _ value fixed⟩

end
end SLC.Bit
