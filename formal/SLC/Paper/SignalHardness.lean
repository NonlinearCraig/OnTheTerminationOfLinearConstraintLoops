import SLC.Paper.SignalLate

/-!
# Theorem 56 and Corollary 61 on the effective fourteen-variable family

The parameter of the fixed template is a pair of natural numbers. In
addition to hardness on that parameter space we give exact completeness
on the subfamily indexed by source programs. This statement does not
identify the template code with a general-purpose matrix serialization.
-/

namespace SLC.Sweep
open StackConsequences SignalBridge Bellman FlowRows

def readClock (j : Fin 14) : ℚ := if j = 4 then 1 else 0

theorem clock_rank (E : Relation) : Ranks E readClock 0 ↔ clock E := by
  have eval (x : SingleStart.Point 4) : slope readClock (coord x) = x.1.c := by
    simp [slope,Chain.row_apply,readClock,StackConsequences.coord,Fin.sum_univ_succ]
  simp only [Ranks,clock,eval,Rat.cast_zero,add_zero]

def finiteRank (E : Relation) := ∃ d, Has E d

def affineRank (E : Relation) := ∃ a b, Ranks E a b

namespace Spec
variable {E : ℕ → Relation} (h : Spec E)

include h

theorem fixed (p d : ℕ) (pos : 0 < d) : Has (E p) d ↔ Source.SomeDivergence p :=
  (Iff.intro (fun a => (h.collapse p).mp (has_first a))
    (fun a => one_has a d pos)).trans (h.synthesize p)

theorem finite (p : ℕ) : finiteRank (E p) ↔ Source.SomeDivergence p := by
  constructor
  · rintro ⟨d,a⟩
    exact (h.synthesize p).mp ((h.collapse p).mp (has_first a))
  · exact fun a => ⟨1,(h.fixed p 1 (by decide)).mpr a⟩

theorem affine (p : ℕ) : affineRank (E p) ↔ Source.SomeDivergence p := by
  constructor
  · rintro ⟨a,b,rank⟩
    exact (h.fixed p 1 (by decide)).mp
      ⟨1,by decide,le_rfl,fun _ => a,fun _ => b,ranks_iff.mp rank⟩
  · exact fun a => one_ranks ((h.synthesize p).mpr a)

theorem synthesis_complete (d : ℕ) (pos : 0 < d) :
    Family.SigmaComplete (fun p => Has (E p) d) ∧
    Family.SigmaComplete (fun z : ℕ × ℕ => Has (E z.1) (z.2+1)) ∧
    Family.SigmaComplete (fun p => finiteRank (E p)) := by
  have core : Family.SigmaComplete Source.SomeDivergence :=
    ⟨Source.membership,fun q => Source.hardness q⟩
  have a : (fun p => Has (E p) d) = Source.SomeDivergence := funext fun p =>
    propext (h.fixed p d pos)
  have b : (fun p => finiteRank (E p)) = Source.SomeDivergence :=
    funext fun p => propext (h.finite p)
  rw [a,b]
  exact ⟨core,⟨Source.Sigma2.preimage core.1
    ⟨Prod.fst,Computable.fst,fun z => h.fixed _ _ (Nat.succ_pos z.2)⟩,
    fun q => (Source.hardness q).trans
      ⟨fun p => (p,0),Computable.id.pair (Computable.const 0),
        fun p => (h.fixed p 1 (by decide)).symm⟩⟩,core⟩

theorem verification_complete {α : Type} [Primcodable α] (P : α → Prop) :
    (REPred fun x => ¬ P x) ↔ P ≤₀ (fun p => Ranks (E p) readClock 0) := by
  simp_rw [clock_rank]
  exact h.clock_iff P

/-- A checker need only be computably enumerable. The missed instance
has a one-component ranking and all of its prescribed runs stop. -/
theorem corollary61 {β : Type} [Primcodable β] {valid : ℕ × β → Prop}
    (check : REPred valid) (sound : ∀ p w, valid (p,w) → affineRank (E p)) :
    ∃ p, stops (E p) ∧ affineRank (E p) ∧ ∀ w, ¬valid (p,w) := by
  obtain ⟨p,hp,bad⟩ := h.fails check (fun p w ok =>
    (h.synthesize p).mpr ((h.affine p).mp (sound p w ok)))
  exact ⟨p,h.terminates p,one_ranks hp,bad⟩

end Spec

/-- The reduction maps to a pair of natural numbers specifying the only
varying rational in the fixed linear template. Both tests return the same
pair regardless of the depth or state domain. -/
structure Reductions (E : Parameter → Relation) : Prop where
  fixed : ∀ d : ℕ, 0 < d → Source.SomeDivergence ≤₀ (fun z => Has (E z) d)
  supplied : Source.SomeDivergence ≤₀ (fun z : Parameter × ℕ => Has (E z.1) (z.2+1))
  unrestricted : Source.SomeDivergence ≤₀ (fun z => finiteRank (E z))
  verify : (fun p => Source.Diverges p 0) ≤₀ (fun z => Ranks (E z) readClock 0)

theorem reductions {E : Parameter → Relation} {f : ℕ → Parameter} (eff : Computable f)
    (h : Spec (E ∘ f)) : Reductions E :=
  ⟨fun d hd => ⟨f,eff,fun p => (h.fixed p d hd).symm⟩,
    ⟨fun p => (f p,0),eff.pair (Computable.const 0),fun p => (h.fixed p 1 (by decide)).symm⟩,
    ⟨f,eff,fun p => (h.finite p).symm⟩,
    ⟨f,eff,fun p => (h.verify p).symm.trans (clock_rank _).symm⟩⟩

/-- The same fixed table works with onZ, onQ and onR. -/
theorem theorem56_family :
    ∃ (O : ℕ → ℕ → Prop) (s : SignalData O) (U : Finset (Row s.M → ℚ)),
      Primrec s.param ∧ (∀ p, 0 < (s.param p).2) ∧
      ∀ D : ℝ → Prop, (∀ n : ℕ, D n) →
        Reductions (s.loop U D) ∧ Spec (s.loop U D ∘ s.param) ∧
        UnboundedHeight (s.loop U D ∘ s.param) := by
  obtain ⟨O,s,U,eff,den,spec⟩ := corollary60
  exact ⟨O,s,U,eff,den,fun D hd => ⟨reductions eff.to_comp (spec D hd).1,spec D hd⟩⟩

theorem corollary61 :
    ∃ (O : ℕ → ℕ → Prop) (s : SignalData O) (U : Finset (Row s.M → ℚ)),
      Primrec s.param ∧ ∀ D : ℝ → Prop, (∀ n : ℕ, D n) →
        ∀ (β : Type) [Primcodable β] (valid : Parameter × β → Prop), REPred valid →
          (∀ z w, valid (z,w) → affineRank (s.loop U D z)) →
          ∃ p, stops (s.loop U D (s.param p)) ∧ affineRank (s.loop U D (s.param p)) ∧
            ∀ w, ¬ valid (s.param p,w) := by
  obtain ⟨O,s,U,eff,_,spec⟩ := theorem56_family
  refine ⟨O,s,U,eff,fun D hd β _ valid re sound => ?_⟩
  have pulled : REPred fun z : ℕ × β => valid (s.param z.1,z.2) :=
    Consequences.re_preimage
      ⟨fun z => (s.param z.1,z.2),(eff.to_comp.comp Computable.fst).pair Computable.snd,
        fun _ => Iff.rfl⟩ re
  exact (spec D hd).2.1.corollary61 pulled (fun p w => sound (s.param p) w)

end SLC.Sweep
