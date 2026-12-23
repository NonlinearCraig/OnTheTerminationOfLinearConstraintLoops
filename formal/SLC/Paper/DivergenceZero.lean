import SLC.Source

/-!
# The fixed-input divergence problem in Theorem 56

Compile a semidecision procedure for the complement after adjoining a
dummy input and specializing the instance. The resulting program has
the same divergence behavior on every input, including zero.
-/

namespace SLC.Source
open Nat.Partrec (Code)
open Encodable Denumerable

variable {α : Type} [Primcodable α] {P : α → Prop}

/-- The universal quantifier ranges over the finite time budget of the evaluator. -/
theorem zero_pi1 :
    ∃ R : ℕ × ℕ → Prop, ComputablePred R ∧ ∀ p, Diverges p 0 ↔ ∀ t, R (p,t) := by
  let b : ℕ × ℕ → Bool := fun a => (Code.evaln a.2 (ofNat Code a.1) 0).isSome
  have hb : Computable b := Primrec.option_isSome.to_comp.comp
    (Code.primrec_evaln.to_comp.comp ((Computable.snd.pair
      ((Computable.ofNat Code).comp Computable.fst)).pair (Computable.const 0)))
  have dec : ComputablePred fun a => b a = true :=
    ComputablePred.computable_iff.mpr ⟨b,hb,rfl⟩
  exact ⟨_,dec.not,fun p => by simp only [Diverges,halts_iff,not_exists,b]⟩

/-- Halting of the decoded program on the input zero is enumerable. -/
theorem zero_membership : REPred fun p => ¬ Diverges p 0 := by
  have h : REPred fun p => ((ofNat Code p).eval 0).Dom :=
    (Code.eval_part.comp (Computable.ofNat Code) (Computable.const 0)).dom_re
  exact h.of_eq fun _ => not_not.symm

theorem uniform_program (h : REPred fun x => ¬ P x) :
    ∃ f : α → ℕ, Primrec f ∧ ∀ x e, Diverges (f x) e ↔ P x := by
  have lifted : REPred fun p : α × ℕ => ¬ P p.1 := Partrec.comp h Computable.fst
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.bind_decode₂_iff.mp lifted)
  refine ⟨fun x => encode (c.curry (encode x)),
    Primrec.encode.comp (Code.primrec₂_curry.comp (Primrec.const c) Primrec.encode),?_⟩
  intro x e
  have pair : Nat.pair (encode x) e = encode (x,e) := by simp [encode_prod_val]
  unfold Diverges
  rw [ofNat_encode,Code.eval_curry,pair,hc]
  simp only [encodek₂,Part.coe_some,Part.bind_some]
  change (¬ ∃ _ : ¬ P x, True) ↔ P x
  simp

theorem zero_hardness (h : REPred fun x => ¬ P x) : P ≤₀ (fun p => Diverges p 0) := by
  obtain ⟨f,hf,eq⟩ := uniform_program h
  exact ⟨f,hf.to_comp,fun x => (eq x 0).symm⟩

theorem zero_complete : (REPred fun x => ¬ P x) ↔ P ≤₀ (fun p => Diverges p 0) := by
  refine ⟨zero_hardness,?_⟩
  rintro ⟨f,hf,spec⟩
  have h : REPred fun x => ¬ Diverges (f x) 0 := Partrec.comp zero_membership hf
  exact h.of_eq fun x => not_congr (spec x).symm

theorem zero_not_re : ¬ REPred fun p => Diverges p 0 := by
  intro h
  apply ComputablePred.halting_problem_not_re 0
  have h' : REPred fun c : Code => Diverges (encode c) 0 := Partrec.comp h Computable.encode
  exact h'.of_eq fun c => by rw [Diverges,ofNat_encode]

theorem zero_undecidable : ¬ ComputablePred fun p => Diverges p 0 :=
  fun h => zero_not_re h.to_re

end SLC.Source
