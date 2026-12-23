import SLC.Paper.ThreeClockMachine

/-!
# Appendix B, Theorem 67: halting and mutual reachability

Normalize the input machine by loading the two initial counters and
clearing them before the final label. Only this normalization is used
from the four-clock development. The walk itself uses three clocks.
-/

namespace SLC.Machine

deriving instance DecidableEq for Label

end SLC.Machine

namespace RC3

open SLC.Machine
open SLC.Budgets (Walk)

variable {L : Type}

abbrev Node (L : Type) (a b : Nat) := Vertex (Hub (Label L a b))

def P {a b : Nat} : Node L a b := .hub .P
def Q {a b : Nat} : Node L a b := .hub .Q

def step (M : L → Instr L) (pc : L) (a b : Nat) :
    Node L a b → Bool → Node L a b × D :=
  control (table (Normalize.program M pc) (Normalize.initial pc a b))

variable (M : L → Instr L) (pc : L) (a b : Nat)

theorem offsets (v : Node L a b) (c : Bool) : SmallDelta (step M pc a b v c).2 :=
  small_control _ _ _ _

theorem waits :
    step M pc a b P false = (P,idle) ∧
    step M pc a b Q false = (Q,idle) ∧
    step M pc a b Q true = (P,idle) :=
  ⟨rfl,rfl,rfl⟩

theorem endpoint_edges :
    Edge (step M pc a b) (P,blank) (P,blank) ∧
    Edge (step M pc a b) (Q,blank) (Q,blank) ∧
    Edge (step M pc a b) (Q,blank) (P,blank) :=
  ⟨⟨false,rfl,ok_blank,ok_blank,idle_blank⟩,
    ⟨false,rfl,ok_blank,ok_blank,idle_blank⟩,
    ⟨true,rfl,ok_blank,ok_blank,idle_blank⟩⟩

/-- Arbitrary initial registers, no promise that the source machine clears them. -/
theorem reduction :
    Walk (Edge (step M pc a b)) (P,blank) (Q,blank) ↔
    Halts M ⟨pc,Normalize.input a b⟩ := by
  refine (exact_iff (Normalize.program M pc) (Normalize.initial pc a b)).trans ?_
  have h := Normalize.load_A M pc b a (Nat.le_refl a)
  rw [Nat.sub_self] at h
  have zeros : Normalize.input 0 0 = (fun _ => 0) := by funext i; cases i <;> rfl
  rw [zeros] at h
  exact h.trans (Normalize.clear_iff pc _)

/-- The finite graph, including the two exact waits and the return edge. -/
theorem theorem67 [Fintype L] [DecidableEq L] :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (s : V → Bool → V × D) (p q : V),
      p ≠ q ∧ s p false = (p,idle) ∧ s q false = (q,idle) ∧ s q true = (p,idle) ∧
      (∀ u c, SmallDelta (s u c).2) ∧
      (Halts M ⟨pc,Normalize.input a b⟩ ↔
        Walk (Edge s) (p,blank) (q,blank) ∧ Walk (Edge s) (q,blank) (p,blank)) := by
  refine ⟨Node L a b,inferInstance,inferInstance,step M pc a b,P,Q,
    (by intro eq; cases eq),rfl,rfl,rfl,offsets M pc a b,?_⟩
  have back := (endpoint_edges M pc a b).2.2
  exact ⟨fun h => ⟨(reduction M pc a b).mpr h,.cons back (.nil _)⟩,
    fun h => (reduction M pc a b).mp h.1⟩

end RC3
