import SLC.Conditional
import SLC.Family

/-! # The two source classes in Theorem 56

The same program parameter serves both problems. Failure of the clock
test is convergence at zero, and synthesis asks for divergence somewhere.
-/

namespace SLC.OutputSource
open Nat.Partrec (Code)
open Encodable Denumerable

theorem convergence : Conditional.REComplete (fun p => ¬Source.Diverges p 0) := by
  simp only [Source.Diverges,not_not]
  refine ⟨(Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0)).dom_re,?_⟩
  obtain ⟨u,h⟩ := Conditional.complete_domain
  let t (n : ℕ) := (ofNat Code u).eval n.unpair.1
  have ht : Partrec t :=
    Code.eval_part.comp (Computable.const _) (Computable.fst.comp Computable.unpair)
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp ht)
  have r : Conditional.Domain u ≤₀ fun p => ((ofNat Code p).eval 0).Dom := by
    refine ⟨fun n => encode (c.curry n),
      Computable.encode.comp (Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.id),
      fun n => ?_⟩
    change Conditional.Domain u n ↔ ((ofNat Code (encode (c.curry n))).eval 0).Dom
    rw [ofNat_encode,Code.eval_curry,hc]
    simp [t,Conditional.Domain]
  intro α inst Q q
  exact (h.2 q).trans r

theorem synthesis : Family.SigmaComplete Source.SomeDivergence :=
  ⟨Source.membership,fun q => Source.hardness q⟩

theorem verification {α : Type} [Primcodable α] {P : α → Prop} (h : REPred fun a => ¬P a) :
    P ≤₀ fun p => Source.Diverges p 0 := by
  obtain ⟨f,hf,r⟩ := convergence.2 h
  exact ⟨f,hf,fun a => by simpa only [not_not] using not_congr (r a)⟩

end SLC.OutputSource
