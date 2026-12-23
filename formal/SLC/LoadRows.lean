import SLC.LoadControl
import SLC.DirectRows

/-!
For a fixed program, all dimensions and the numbering of the finite
graph are independent of the input. The only dependence on the input
is affine in a few additive constants.
-/
namespace SLC.Load

open SLC.Machine SLC.Numeric SLC.Blocks SLC.Control
open SLC.Budgets (Cycle Walk)

variable {L : Type}

def edges (M : L → Instr L) (pc : L) (a : ℕ) :=
  compile (table M pc a)

theorem ports (M : L → Instr L) (pc : L) (a : ℕ) :
    Numbering.Ports (edges M pc a) (root (.inr .P)) (root (.inr .Q)) := by
  refine ⟨(by intro h; cases h), ⟨false, rfl, wait_zero⟩, ⟨false, rfl, wait_zero⟩,
    ⟨true, rfl, wait_zero⟩, ?_⟩
  rintro ⟨b, h, _⟩
  cases b <;> cases h

theorem target (M : L → Instr L) (pc : L)
    (v : Vertex (Place L)) (b : Bool) (a : ℕ) :
    (edges M pc a v b).1 = (edges M pc 0 v b).1 := by
  cases v with
  | root h =>
    rcases h with (c|e)
    · cases c <;> rfl
    · cases e <;> first | rfl | cases b <;> rfl
  | inside h t s =>
    rcases h with (c|e)
    · cases c <;> cases s <;> cases b <;> rfl
    · cases e <;> first | rfl | cases t <;> cases s <;> cases b <;> rfl

private def Aff (f : ℕ → Offset) : Prop :=
  ∀ i a, Numbering.offset (f a) i = Numbering.offset (f 0) i +
    (a : ℤ) * (Numbering.offset (f 1) i - Numbering.offset (f 0) i)

private lemma constant (c : Offset) : Aff (fun _ => c) := by
  intro i a
  simp

private lemma fixed {f : ℕ → Offset} (h : ∀ a, f a = f 0) : Aff f := by
  have eq : f = (fun _ => f 0) := funext h
  rw [eq]
  exact constant _

private lemma boot_aff : Aff boot := by
  intro i a
  fin_cases i <;> simp [Numbering.offset, boot, capacity, encode, Normalize.input] <;> ring

private lemma up_aff : Aff fun a => up 1 (1-capacity a) := by
  intro i a
  fin_cases i <;> simp [Numbering.offset, up, capacity]
  ring

private lemma down_first : Aff fun a => down 1 0 (capacity a - 1 : ℤ) 1 := by
  intro i a
  fin_cases i <;> simp [Numbering.offset, down, capacity]
  ring

private lemma down_last : Aff fun a => down (-2) 1 (-1) (1-capacity a) := by
  intro i a
  fin_cases i <;> simp [Numbering.offset, down, capacity]
  ring

set_option maxHeartbeats 650000 in
private lemma edges_aff (M : L → Instr L) (pc : L) (v : Vertex (Place L)) (b : Bool) :
    Aff (fun a => (edges M pc a v b).2) := by
  cases v with
  | root h =>
    rcases h with (c|e)
    · cases c
      · exact constant (up 0 1)
      · exact down_first
    · cases e <;> try exact fixed (fun _ => rfl)
      cases b
      · exact constant wait
      · exact boot_aff
  | inside h t s =>
    rcases h with (c|e)
    · cases c
      · cases s <;> cases b <;> try exact fixed (fun _ => rfl)
        all_goals exact up_aff
      · cases s <;> cases b <;> try exact fixed (fun _ => rfl)
        all_goals exact down_last
    · cases e <;> try exact fixed (fun _ => rfl)
      cases t
      · cases s <;> cases b <;> exact constant wait
      · cases s <;> cases b <;> exact boot_aff

theorem affine (M : L → Instr L) (pc : L) (v : Vertex (Place L)) (b : Bool)
    (i : Fin 14) (a : ℕ) :
    Numbering.offset (edges M pc a v b).2 i =
      Numbering.offset (edges M pc 0 v b).2 i +
        (a : ℤ) * (Numbering.offset (edges M pc 1 v b).2 i -
          Numbering.offset (edges M pc 0 v b).2 i) :=
  edges_aff M pc v b i a

variable {n : ℕ}

abbrev VertexFor (L : Type) := Vertex (Place (Label L 0 0))

def rows (σ : VertexFor L ≃ Fin n) (M : L → Instr L) (pc : L) (a : ℕ) :=
  Numbering.rows σ (edges (cleared M pc) (.orig pc) a) (root (.inr .P)) (root (.inr .Q))

def input (σ : VertexFor L ≃ Fin n) (M : L → Instr L) (pc : L) (a : ℕ) : Coding.Input :=
  (rows σ M pc a).toInput

variable (σ : VertexFor L ≃ Fin n) (M : L → Instr L) (pc : L) (a : ℕ)

theorem reduction :
    (Halts M ⟨pc, Normalize.input a 0⟩ ↔ Cycle (Coding.system (input σ M pc a)).Step) ∧
    (Cycle (Coding.system (input σ M pc a)).Step ↔ Coding.NT (input σ M pc a)) := by
  let f := table (cleared M pc) (.orig pc) a
  have edge := Blocks.walk_iff Numeric.Step f (.inr .P) (.inr .Q) Numeric.zero Numeric.zero
  obtain ⟨middle,last⟩ := Numbering.reduction σ _ (ports (cleared M pc) (.orig pc) a)
  unfold input
  rw [Rows.decode_nt, Rows.decode_step]
  exact ⟨(halts_iff M pc a).symm.trans (edge.symm.trans middle),last⟩

theorem two_successors {x y z w : Vec (input σ M pc a).1}
    (hy : (Coding.system (input σ M pc a)).Step x y)
    (hz : (Coding.system (input σ M pc a)).Step x z)
    (hw : (Coding.system (input σ M pc a)).Step x w) :
    y = z ∨ y = w ∨ z = w := by
  unfold input at hy hz hw
  rw [Rows.decode_step] at hy hz hw
  exact Numbering.two_successors σ (edges (cleared M pc) (.orig pc) a)
    (root (.inr .P)) (root (.inr .Q)) hy hz hw

end SLC.Load
