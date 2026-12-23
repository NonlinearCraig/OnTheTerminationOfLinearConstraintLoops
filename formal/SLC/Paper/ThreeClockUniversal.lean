import SLC.Paper.ThreeClockFamily
import SLC.Theorem6

/-!
# Every recursively enumerable predicate is realized by three-clock graphs

Compile one universal machine for the predicate, then vary its initial
registers. The vertex count, endpoints, successor and numerical offsets
are all primitive recursive in the original input.
-/

namespace RC3

open SLC SLC.Machine

theorem machine_family {L : Type} [Fintype L] (M : L → Instr L) (pc : L)
    {a b : ℕ → ℕ} (ha : Primrec a) (hb : Primrec b) :
    ∃ f : Family, ∀ n, f.Valid n ∧
      (Halts M ⟨pc,Normalize.input (a n) (b n)⟩ ↔ f.Reaches n) := by
  let σ := Fintype.equivFin (Node L 2 2)
  exact ⟨Template.family σ M pc ha hb, fun n =>
    ⟨Template.family_valid σ M pc ha hb n,(Template.family_iff σ M pc ha hb n).symm⟩⟩

theorem realize {U : ℕ → Prop} (hu : REPred U) :
    ∃ f : Family, ∀ n, f.Valid n ∧ (U n ↔ f.Reaches n) := by
  obtain ⟨R,L,fr,fl,de,M,pc,i,hr⟩ := Universal.realize hu
  obtain ⟨K,fk,P,q,enc,henc,hp⟩ := Prime.compile M pc i
  obtain ⟨f,hf⟩ := machine_family P q henc (Primrec.const 0)
  exact ⟨f,fun n => ⟨(hf n).1,(hr n).symm.trans ((hp n).trans (hf n).2)⟩⟩

theorem complete_domain :
    ∃ f : Family, (∀ n, f.Valid n) ∧ Conditional.REComplete f.Reaches := by
  obtain ⟨u,hu⟩ := Conditional.complete_domain
  obtain ⟨f,hf⟩ := realize hu.1
  have eq : Conditional.Domain u = f.Reaches := funext fun n => propext (hf n).2
  exact ⟨f,fun n => (hf n).1,eq ▸ hu⟩

end RC3
