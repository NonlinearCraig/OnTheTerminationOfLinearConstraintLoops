import SLC.Numbering
import SLC.Direct
import SLC.Blocks
import SLC.RowMatrices
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod

/-!
# Compiling a two-counter instance to one integer system

All vertex numbers are built explicitly from the supplied numbering of
the source labels. In particular a program on `Fin n` needs only the
identity numbering. The compiler uses no test of whether the machine
halts. The semantic equivalences below leave the computability proof
for the whole source-to-target coding as a separate obligation.
-/

namespace SLC.DirectRows

open SLC.Machine (Instr Label Cmd Halts)
open SLC.Machine.Normalize (program initial)
open SLC.Control (Hub dispatch)
open SLC.Blocks (Vertex Stage root compile)
open SLC.Budgets (Cycle Walk)
open SLC.Numeric (zero wait_zero)

variable {L H : Type} {n : ℕ}

private def plus {A B : Type} {a b : ℕ} (i : A ≃ Fin a) (j : B ≃ Fin b) :
    (A ⊕ B) ≃ Fin (a+b) :=
  (Equiv.sumCongr i j).trans finSumFinEquiv

private def times {A B : Type} {a b : ℕ} (i : A ≃ Fin a) (j : B ≃ Fin b) :
    (A × B) ≃ Fin (a*b) :=
  (Equiv.prodCongr i j).trans finProdFinEquiv

private def labelParts (L : Type) (a b : ℕ) :
    Label L a b ≃ (Fin a ⊕ Fin b ⊕ L ⊕ Fin 3) where
  toFun
    | .first i => .inl i
    | .second i => .inr (.inl i)
    | .orig i => .inr (.inr (.inl i))
    | .clearFirst => .inr (.inr (.inr 0))
    | .clearSecond => .inr (.inr (.inr 1))
    | .stop => .inr (.inr (.inr 2))
  invFun
    | .inl i => .first i
    | .inr (.inl i) => .second i
    | .inr (.inr (.inl i)) => .orig i
    | .inr (.inr (.inr i)) => ![.clearFirst, .clearSecond, .stop] i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (i | i | i | i)
    · rfl
    · rfl
    · rfl
    · fin_cases i <;> rfl

def labels (σ : L ≃ Fin n) (a b : ℕ) : Label L a b ≃ Fin (a+(b+(n+3))) :=
  (labelParts L a b).trans (plus (Equiv.refl _) (plus (Equiv.refl _) (plus σ (Equiv.refl _))))

private def cmd : Cmd ≃ Fin 4 where
  toFun
    | .inc => 0
    | .dec => 1
    | .test => 2
    | .idle => 3
  invFun := ![.inc, .dec, .test, .idle]
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def hubParts (L : Type) :
    Hub L ≃ (Bool ⊕ L × Fin 4 ⊕ L × (Bool → Cmd) × Fin 4 ⊕ Bool × Fin 4) where
  toFun
    | .P => .inl false
    | .Q => .inl true
    | .main i p => .inr (.inl (i,p))
    | .second i c p => .inr (.inr (.inl (i,c,p)))
    | .ab p => .inr (.inr (.inr (false,p)))
    | .a p => .inr (.inr (.inr (true,p)))
  invFun
    | .inl false => .P
    | .inl true => .Q
    | .inr (.inl (i,p)) => .main i p
    | .inr (.inr (.inl (i,c,p))) => .second i c p
    | .inr (.inr (.inr (false,p))) => .ab p
    | .inr (.inr (.inr (true,p))) => .a p
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (i | ⟨i,p⟩ | ⟨i,c,p⟩ | ⟨i,p⟩)
    · cases i <;> rfl
    · rfl
    · rfl
    · cases i <;> rfl

def hubs (σ : L ≃ Fin n) : Hub L ≃ Fin (2+(n*4+(n*(16*4)+2*4))) :=
  let actions := (Equiv.boolArrowEquivProd Cmd).trans (times cmd cmd)
  (hubParts L).trans (plus finTwoEquiv.symm (plus (times σ (Equiv.refl _))
    (plus (times σ (times actions (Equiv.refl _))) (times finTwoEquiv.symm (Equiv.refl _)))))

private def stages : Stage ≃ Fin 8 where
  toFun
    | .second => 0
    | .third => 1
    | .fourth => 2
    | .fifth => 3
    | .sixth => 4
    | .seventh => 5
    | .eighth => 6
    | .loop => 7
  invFun := ![.second, .third, .fourth, .fifth, .sixth, .seventh, .eighth, .loop]
  left_inv := by intro x; cases x <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

private def vertexParts (H : Type) : Vertex H ≃ (H ⊕ H × Bool × Stage) where
  toFun
    | .root h => .inl h
    | .inside h b s => .inr (h,b,s)
  invFun
    | .inl h => .root h
    | .inr (h,b,s) => .inside h b s
  left_inv := by intro x; cases x <;> rfl
  right_inv := by rintro (h | ⟨h,b,s⟩) <;> rfl

def vertices (σ : H ≃ Fin n) : Vertex H ≃ Fin (n+n*(2*8)) :=
  (vertexParts H).trans (plus σ (times σ (times finTwoEquiv.symm stages)))

/-- The two waits and the return preserve zero. The other edge from P
enters a private preparation vertex, which rules out the shortcut. -/
theorem ports (M : L → Instr L) (pc : L) :
    Numbering.Ports (compile (dispatch M pc)) (root .P) (root .Q) := by
  refine ⟨(by intro h; cases h), ⟨false, rfl, wait_zero⟩, ⟨false, rfl, wait_zero⟩,
    ⟨true, rfl, wait_zero⟩, ?_⟩
  rintro ⟨b, h, _⟩
  cases b <;> cases h

def rows (σ : L ≃ Fin n) (M : L → Instr L) (pc : L) (a b : ℕ) :=
  Numbering.rows (vertices (hubs (labels σ a b)))
    (compile (dispatch (program M pc) (initial pc a b))) (root .P) (root .Q)

/-- Produce the five natural numbers for dimensions, matrices and bound. -/
def input (σ : L ≃ Fin n) (M : L → Instr L) (pc : L) (a b : ℕ) : Coding.Input :=
  (rows σ M pc a b).toInput

variable (σ : L ≃ Fin n) (M : L → Instr L) (pc : L) (a b : ℕ)

/-- The entire control compilation, including the normalized input,
the private vertices, the budget equations and the selector equations. -/
theorem block_to_input :
    (Walk (Blocks.Block Numeric.Step (dispatch (program M pc) (initial pc a b)))
      (.P,zero) (.Q,zero) ↔ Cycle (Coding.system (input σ M pc a b)).Step) ∧
    (Cycle (Coding.system (input σ M pc a b)).Step ↔ Coding.NT (input σ M pc a b)) := by
  let f := dispatch (program M pc) (initial pc a b)
  have first := Blocks.walk_iff Numeric.Step f .P .Q zero zero
  obtain ⟨middle, last⟩ := Numbering.reduction (vertices (hubs (labels σ a b))) (compile f)
    (ports (program M pc) (initial pc a b))
  unfold input
  rw [Rows.decode_nt, Rows.decode_step]
  exact ⟨first.symm.trans middle, last⟩

/-- Three successors of one integer state must contain a repeated state. -/
theorem two_successors {x y z w : Vec (input σ M pc a b).1}
    (hy : (Coding.system (input σ M pc a b)).Step x y)
    (hz : (Coding.system (input σ M pc a b)).Step x z)
    (hw : (Coding.system (input σ M pc a b)).Step x w) :
    y = z ∨ y = w ∨ z = w := by
  unfold input at hy hz hw
  rw [Rows.decode_step] at hy hz hw
  exact Numbering.two_successors (vertices (hubs (labels σ a b)))
    (compile (dispatch (program M pc) (initial pc a b))) (root .P) (root .Q) hy hz hw

/-- Semantic part of Theorem 6. Arbitrary nonnegative initial values
are executed by the compiled initialization chain. -/
theorem reduction :
    (Halts M ⟨pc, Machine.Normalize.input a b⟩ ↔
      Cycle (Coding.system (input σ M pc a b)).Step) ∧
    (Cycle (Coding.system (input σ M pc a b)).Step ↔ Coding.NT (input σ M pc a b)) := by
  obtain ⟨edge, nt⟩ := block_to_input σ M pc a b
  exact ⟨(Direct.block_reduction M pc a b).symm.trans edge, nt⟩

theorem halts_iff :
    Halts M ⟨pc, Machine.Normalize.input a b⟩ ↔ Coding.NT (input σ M pc a b) :=
  (reduction σ M pc a b).1.trans (reduction σ M pc a b).2

end SLC.DirectRows
