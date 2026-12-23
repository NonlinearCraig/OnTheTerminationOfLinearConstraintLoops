import SLC.Paper.SmallRowsEval
import SLC.Paper.SmallRowsHeight
import SLC.Paper.ThreeClock

/-!
# Theorem 67, single-path linear integer systems

Any enumeration of the finite rows and columns gives the same reduction.
Both the coefficient bounds and the branching bound refer to the final
ordinary integer matrices.
-/

namespace RC3.SmallRows
open SLC SLC.Budgets Finset

variable {V : Type} [Fintype V] [DecidableEq V] (step : Table V) (P Q : V)
    {d r : ℕ} (σ : Col V ≃ Fin d) (ρ : Index V ≃ Fin r)

def out (x : Vec d) : Form V := fun j => x (σ j)
def into (x : Form V) : Vec d := fun j => x (σ.symm j)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem out_into (x : Form V) : out σ (into σ x) = x := by
  funext j
  simp [out,into]

omit [Fintype V] [DecidableEq V] in
@[simp] theorem into_out (x : Vec d) : into σ (out σ x) = x := by
  funext j
  simp [out,into]

def rows : Rows d r where
  lhs i := AddMonoidHom.mk' (fun z : Vec d × Vec d =>
    eval (A step P Q (ρ.symm i)) (out σ z.1) + eval (B (ρ.symm i)) (out σ z.2)) (by
      intro x y
      simp only [eval,out,Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,sum_add_distrib]
      omega)
  rhs i := rhs (ρ.symm i)

omit [Fintype V] in
@[simp] theorem out_unit (j : Fin d) : out σ (Rows.unitVec j) = unit (σ.symm j) := by
  funext k
  simp [out,Rows.unitVec,unit,Equiv.eq_symm_apply,eq_comm]

theorem matrix_A (i : Fin r) (j : Fin d) :
    (rows step P Q σ ρ).A i j = A step P Q (ρ.symm i) (σ.symm j) := by
  change eval _ (out σ (Rows.unitVec j)) + eval _ 0 = _
  simp

theorem matrix_B (i : Fin r) (j : Fin d) :
    (rows step P Q σ ρ).B i j = B (ρ.symm i) (σ.symm j) := by
  change eval _ 0 + eval _ (out σ (Rows.unitVec j)) = _
  simp

theorem rows_step (x y : Vec d) :
    (rows step P Q σ ρ).Step x y ↔ MatrixStep step P Q (out σ x) (out σ y) := by
  constructor
  · intro h j
    have eq : rhs (ρ.symm (ρ j)) ≤
        eval (A step P Q (ρ.symm (ρ j))) (out σ x) +
        eval (B (ρ.symm (ρ j))) (out σ y) := h (ρ j)
    simpa using eq
  · exact fun h i => h (ρ.symm i)

theorem encoding : Encoding step P Q (rows step P Q σ ρ).Step
    (fun e x => into σ (put e x)) where
  unique := by
    intro e f x y h
    exact put_unique (by simpa using congrArg (out σ) h)
  iff x y := by
    rw [rows_step,(exact_matrix step P Q).iff]
    constructor
    · rintro ⟨e,f,a,b,h,k,m⟩
      exact ⟨e,f,a,b,by rw [← h,into_out],by rw [← k,into_out],m⟩
    · rintro ⟨e,f,a,b,rfl,rfl,m⟩
      exact ⟨e,f,a,b,out_into _ _,out_into _ _,m⟩

def Bounded (H : Rows d r) : Prop :=
  (∀ i j, |H.A i j| ≤ 3) ∧ (∀ i j, |H.B i j| ≤ 3) ∧ (∀ i, |H.rhs i| ≤ 1)

def Binary {T : Type} (R : T → T → Prop) : Prop :=
  ∀ ⦃x y z w⦄, R x y → R x z → R x w → y = z ∨ y = w ∨ z = w

theorem bounds (small : ∀ u b, SmallDelta (step u b).2) :
    Bounded (rows step P Q σ ρ) ∧ Binary (rows step P Q σ ρ).Step := by
  refine ⟨⟨?_,?_,fun i => rhs_le (ρ.symm i)⟩,?_⟩
  · intro i j
    rw [matrix_A]
    exact A_le step P Q small _ _
  · intro i j
    rw [matrix_B]
    exact B_le _ _
  · exact fun _ _ _ _ => (encoding step P Q σ ρ).two_successors

theorem reduce (pq : P ≠ Q) (hp : step P false = (P,idle))
    (hq : step Q false = (Q,idle)) (back : step Q true = (P,idle))
    (small : ∀ u b, SmallDelta (step u b).2) :
    ∃ (d r : ℕ) (H : Rows d r), Bounded H ∧ Binary H.Step ∧
      (Walk (Edge step) (P,blank) (Q,blank) ↔ Cycle H.Step) ∧
      (Cycle H.Step ↔ Nontermination H.Step) := by
  let col := Fintype.equivFin (Col V)
  let idx := Fintype.equivFin (Index V)
  obtain ⟨h,g⟩ := bounds step P Q col idx small
  exact ⟨_,_,_,h,g,(encoding step P Q col idx).equivalences pq hp hq back⟩

open SLC.Machine

/-- Direct machine-to-matrix statement with unrestricted integer starts. -/
theorem halting {L : Type} [Fintype L] [DecidableEq L] (M : L → Instr L)
    (pc : L) (a b : ℕ) :
    ∃ (d r : ℕ) (H : Rows d r), Bounded H ∧ Binary H.Step ∧
      (Halts M ⟨pc,Normalize.input a b⟩ ↔ Cycle H.Step) ∧
      (Cycle H.Step ↔ Nontermination H.Step) ∧ (Coding.NT H.toInput ↔ Nontermination H.Step) := by
  obtain ⟨d,r,H,h,g,e,k⟩ := reduce (RC3.step M pc a b) RC3.P RC3.Q
    (by intro eq; cases eq) rfl rfl rfl (offsets M pc a b)
  exact ⟨d,r,H,h,g,(reduction M pc a b).symm.trans e,k,H.decode_nt⟩

end RC3.SmallRows
