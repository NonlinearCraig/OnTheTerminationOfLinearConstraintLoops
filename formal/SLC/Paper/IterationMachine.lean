import SLC.Paper.IterationTape
import SLC.Paper.StackCodeAlphabet

/-!
# A fixed iteration for any specified finite one-tape machine

The map, readout and positive separation parameters are fixed before
the input tape or horizon is chosen. Encoding size and the computational
complexity of producing the initial tape are separate issues.
-/

namespace SLC.Iteration
open Bellman StackCode

theorem fixed_machine {α σ : Type} [Fintype α] [Fintype σ] [Nonempty σ]
    (blank : α) (p : Program α σ) (out : σ → Prop) :
    ∃ (M : Model ℚ 4) (μ : Z) (C : ℕ) (δ : ℚ) (v : Tape α σ → Z),
      0 < C ∧ Prob μ ∧ 0 < δ ∧ ∀ t : Tape α σ, Cube (v t) ∧
      (∀ j : ℕ, dot μ ((F M)^[j] (v t)) < (F M)^[j] (v t) 2 ↔ emitted blank p out t j) ∧
      SignalBridge.Encodes M (v t) μ 2 (emitted blank p out t) (C : ℝ) (δ : ℝ) := by
  obtain ⟨m,k,e,hb,hk,km,marks⟩ := exists_codec blank out
  obtain ⟨M,μ,C,h,pr,d,s⟩ :=
    tape_iteration e p (show m+1 < m+2 by omega) hk km out marks
  rw [hb] at s
  exact ⟨M,μ,C,margin m (m+2) k,tapePoint e (m+2),h,pr,d,s⟩

end SLC.Iteration
