import SLC.Paper.IterationStack
import SLC.Paper.StackCodeTape

/-!
# One-tape computations and a fixed rational Bellman model

Each tape gives two initial stack codes. The readout at every iterate,
including the initial one, records exactly the output state predicate.
-/

namespace SLC.Iteration

open Bellman StackCode PiecewiseMap

variable {m B k : ℕ} {α σ : Type} (e : Codec m α σ) (p : Program α σ)

def emitted (blank : α) (p : Program α σ) (out : σ → Prop) (t : Tape α σ) (j : ℕ) : Prop :=
  out ((advance blank p)^[j] t).state

theorem tape_output (hb : m+1 < B) (out : σ → Prop)
    (marks : ∀ q a, out q ↔ k ≤ (e.mark q a).val) (t : Tape α σ) :
    output hb (e.table p B) k (e.encodeTape t) = emitted e.blank p out t := by
  funext j
  apply propext
  rw [output,e.iter_stacks p hb]
  exact (marks _ ((advance e.blank p)^[j] t).head).symm

def tapePoint (B : ℕ) (t : Tape α σ) : Z := start (state B (e.encodeTape t))

theorem tape_iteration (hb : m+1 < B) (hk : 1 ≤ k) (km : k ≤ m) (out : σ → Prop)
    (marks : ∀ q a, out q ↔ k ≤ (e.mark q a).val) :
    ∃ (M : Model ℚ 4) (μ : Z) (C : ℕ), 0 < C ∧ Prob μ ∧ 0 < margin m B k ∧
      ∀ t : Tape α σ, Cube (tapePoint e B t) ∧
      (∀ j : ℕ, dot μ ((F M)^[j] (tapePoint e B t)) < (F M)^[j] (tapePoint e B t) 2 ↔
        emitted e.blank p out t j) ∧
      SignalBridge.Encodes M (tapePoint e B t) μ 2 (emitted e.blank p out t)
        (C : ℝ) (margin m B k : ℝ) := by
  obtain ⟨M,μ,C,h,pr,d,u⟩ := stack_iteration hb (e.table p B) hk km
  refine ⟨M,μ,C,h,pr,d,fun t => ?_⟩
  rw [← tape_output e p hb out marks t]
  exact u (e.encodeTape t)

end SLC.Iteration
