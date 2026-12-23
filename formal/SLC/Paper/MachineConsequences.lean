import SLC.Paper.IterationMachine
import SLC.Paper.StackConsequences

/-!
# From a finite tape machine to two families of linear constraints

The machine, blank and output states fix one model and both finite row
templates. The initial tape supplies only the four-vector. No complexity
claim for a binary encoding is made here.
-/

namespace SLC.StackConsequences

open Bellman FlowRows StackCode SingleStart SignalBridge

/-- The same readout controls both path length and the existence of a
ranking. The arbitrary initial tape may include an arbitrary control. -/
theorem finite_machine {α σ : Type} [Fintype α] [Fintype σ] [Nonempty σ]
    (blank : α) (p : Program α σ) (out : σ → Prop) :
    ∃ (N : Model ℚ 4) (a : Four) (L : ℕ) (T U : Finset (Row N → ℚ))
      (v : Tape α σ → Four), Prob a ∧ 2 ≤ L ∧ ∀ t, Cube (v t) ∧
        Properties N a T U L (v t) (Iteration.emitted blank p out t) := by
  obtain ⟨N,a,C,δ,v,hc,hp,hd,enc⟩ := Iteration.fixed_machine blank p out
  obtain ⟨T,U,h⟩ := combine N a hp C hc _ (Rat.cast_pos.mpr hd)
  refine ⟨N,a,C+2,T,U,v,hp,by omega,fun t => ?_⟩
  obtain ⟨cube,_,signal⟩ := enc t
  exact ⟨cube,h _ cube _ signal⟩

/-- Even with arbitrary dependence on the stationary data, a first
component decreasing on every edge exists exactly for finite output. -/
def First (E : Point 4 → Point 4 → Prop) : Prop :=
  ∃ (f : ℝ → ℝ → GatedRows.Pair 4 → ℝ) (p q c β : ℝ),
    let F := fun x : X 4 => f x.h x.s x.y + p*x.p + q*x.q + c*x.c
    ∀ x z, E x z → 1 ≤ F x.1 + β*x.2 - (F z.1 + β*z.2)

/-- The rank in the positive case is rational and has one component. -/
def One (E : Point 4 → Point 4 → Prop) : Prop :=
  ∃ B : ℕ, ∀ x z, E x z →
    0 ≤ x.1.c + B*x.1.q ∧ 1 ≤ x.1.c + B*x.1.q - (z.1.c+B*z.1.q)

theorem dichotomy {E : Point 4 → Point 4 → Prop} {O : ℕ → Prop}
    (h : Outcome E O) :
    (One E ↔ ∃ N, ∀ j ≥ N, ¬ O j) ∧ (First E ↔ One E) := by
  have one : One E → First E := by
    rintro ⟨B,ok⟩
    refine ⟨fun _ _ _ => 0,0,B,1,0,?_⟩
    intro F x z e
    dsimp [F]
    linarith only [(ok x z e).2]
  have finite : First E → ∃ N, ∀ j ≥ N, ¬ O j := by
    rintro ⟨f,p,q,c,β,drop⟩
    by_contra! inf
    exact h.2.2.1 inf f p q c β drop
  exact ⟨⟨finite ∘ one,h.2.1⟩,⟨h.2.1 ∘ finite,one⟩⟩

end SLC.StackConsequences
