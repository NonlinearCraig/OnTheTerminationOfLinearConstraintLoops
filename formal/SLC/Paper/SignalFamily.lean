import SLC.Consequences
import SLC.ConsequencesCertificates
import SLC.Paper.FixedSignal

/-!
# The fixed family of Theorem 56, with an effective two-number parameter

All constraints except the initial-vector parameter are fixed. The varying
rational is read as a pair of natural numbers. The constructed instances
always have positive denominators. The same pair works on all three domains.
-/

namespace SLC.Sweep
open Bellman FlowRows SignalBridge StackConsequences SingleStart Consequences

abbrev Relation := Point 4 → Point 4 → Prop
abbrev Parameter := ℕ × ℕ

def clock (E : Relation) : Prop :=
  ∀ x z, E x z → 0 ≤ x.1.c ∧ 1 ≤ x.1.c - z.1.c

def stops (E : Relation) : Prop :=
  ∀ w : ℕ → Point 4, (w 0).2 = 0 → ¬ ∀ t, E (w t) (w (t+1))

structure Spec (E : ℕ → Relation) : Prop where
  verify : ∀ p, clock (E p) ↔ Source.Diverges p 0
  synthesize : ∀ p, StackConsequences.One (E p) ↔ Source.SomeDivergence p
  collapse : ∀ p, First (E p) ↔ StackConsequences.One (E p)
  terminates : ∀ p, stops (E p)

theorem specification {O : ℕ → ℕ → Prop} {E : ℕ → Relation}
    (src : SourceOutput O) (result : ∀ p, Outcome (E p) (O p)) : Spec E := by
  refine ⟨fun p => (result p).1.trans (src p).2,
    fun p => (dichotomy (result p)).1.trans (src p).1,
    fun p => (dichotomy (result p)).2,?_⟩
  intro p w start infinite
  let k := 2*⌊(w 0).1.c / 2⌋₊ + 1
  exact Nat.not_succ_le_self k ((result p).2.2.2 w (k+1) start (fun t _ => infinite t))

variable {O : ℕ → ℕ → Prop} (s : SignalData O)
namespace SignalData

def param (p : ℕ) : Parameter := (s.f p,s.g p)
theorem effective : Primrec s.param := s.num_pr.pair s.den_pr

def loop (T : Finset (Row s.M → ℚ)) (D : ℝ → Prop) (z : Parameter) : Relation :=
  Live s.M T (vector z.1 z.2) s.μ 2 D (s.C+2)

/-- The witness for the fixed family can be found with a primitive recursive
change of parameter, before the domain or ranking depth is specified. -/
theorem three (src : SourceOutput O) :
    ∃ T, Spec (s.loop T onZ ∘ s.param) ∧ Spec (s.loop T onQ ∘ s.param) ∧
      Spec (s.loop T onR ∘ s.param) := by
  obtain ⟨_,T,h⟩ := combine s.M s.μ s.prob s.C s.positive _ (Rat.cast_pos.mpr s.gap)
  have u (p : ℕ) := (h _ (s.cube p) _ (s.signal p)).2.2
  exact ⟨T,specification src (fun p => (u p).1),specification src (fun p => (u p).2.1),
    specification src (fun p => (u p).2.2)⟩

end SignalData

theorem fixed_family :
    ∃ (O : ℕ → ℕ → Prop) (s : SignalData O) (T : Finset (Row s.M → ℚ)),
      Primrec s.param ∧ (∀ p, 0 < (s.param p).2) ∧
      Spec (s.loop T onZ ∘ s.param) ∧ Spec (s.loop T onQ ∘ s.param) ∧
      Spec (s.loop T onR ∘ s.param) := by
  obtain ⟨O,h,⟨s⟩⟩ := fixed_signal
  obtain ⟨T,spec⟩ := s.three h
  exact ⟨O,s,T,s.effective,s.denom,spec⟩

namespace Spec
variable {E : ℕ → Relation}

theorem clock_iff (s : Spec E) {α : Type} [Primcodable α] (P : α → Prop) :
    (REPred fun x => ¬P x) ↔ P ≤₀ (fun p => clock (E p)) := by
  have e : (fun p => clock (E p)) = fun p => Source.Diverges p 0 :=
    funext fun p => propext (s.verify p)
  rw [e,Source.zero_complete]

theorem one_iff (s : Spec E) {α : Type} [Primcodable α] (P : α → Prop) :
    Source.Sigma2 P ↔ P ≤₀ (fun p => StackConsequences.One (E p)) := by
  have e : (fun p => StackConsequences.One (E p)) = Source.SomeDivergence :=
    funext fun p => propext (s.synthesize p)
  rw [e,Source.complete]

theorem no_enumeration (s : Spec E) : ¬ REPred fun p => StackConsequences.One (E p) :=
  fun h => Source.neither_re.1 (re_preimage
    ⟨id,Computable.id,fun p => (s.synthesize p).symm⟩ h)

theorem fails (s : Spec E) {β : Type} [Primcodable β] {valid : ℕ × β → Prop}
    (checker : REPred valid) (sound : ∀ p w, valid (p,w) → StackConsequences.One (E p)) :
    ∃ p, StackConsequences.One (E p) ∧ ∀ w, ¬valid (p,w) :=
  incomplete (fun cert => s.no_enumeration (certifiable_iff.mp cert)) checker sound

end Spec
end SLC.Sweep
