import Mathlib.Computability.Reduce
import Mathlib.Computability.Halting

/-!
# The source problem for repeated simulations

For equation `eq:source2` we use mathlib's universal partial recursive
evaluator. Natural numbers code programs via its denumerable encoding.
The transfer to a fixed register machine and its simulation by loops
are separate obligations.
-/

namespace SLC.Source

open Nat.Partrec (Code)
open Encodable Denumerable

variable {α β : Type} [Primcodable α] [Primcodable β]

/-- The arithmetical class with a total computable matrix. -/
def Sigma2 (P : α → Prop) : Prop :=
  ∃ R : (α × ℕ) × ℕ → Prop, ComputablePred R ∧
    ∀ u, P u ↔ ∃ e, ∀ j, R ((u, e), j)

def Diverges (p e : ℕ) : Prop := ¬ ((ofNat Code p).eval e).Dom

def SomeDivergence (p : ℕ) : Prop := ∃ e, Diverges p e

/-- A computation halts iff some bounded evaluation succeeds. -/
theorem halts_iff (c : Code) (e : ℕ) :
    (c.eval e).Dom ↔ ∃ j, (Code.evaln j c e).isSome = true := by
  simp only [Part.dom_iff_mem, Code.evaln_complete, Option.isSome_iff_exists, Option.mem_def]
  exact exists_comm

private theorem bounded_eval {t : α → ℕ} {c : α → Code} {e : α → ℕ}
    (ht : Computable t) (hc : Computable c) (he : Computable e) :
    ComputablePred fun a => (Code.evaln (t a) (c a) (e a)).isSome = true :=
  ComputablePred.computable_iff.mpr
    ⟨_, Primrec.option_isSome.to_comp.comp
          (Code.primrec_evaln.to_comp.comp ((ht.pair hc).pair he)), rfl⟩

theorem membership : Sigma2 SomeDivergence := by
  refine ⟨fun a => ¬ (Code.evaln a.2 (ofNat Code a.1.1) a.1.2).isSome = true,
    (bounded_eval Computable.snd
      ((Computable.ofNat Code).comp (Computable.fst.comp Computable.fst))
      (Computable.snd.comp Computable.fst)).not, ?_⟩
  intro p
  simp only [SomeDivergence, Diverges, halts_iff, not_exists]

/-- Search for the first failed test, then specialize the universal
program to the parameter u. The same code must work for all inputs e. -/
theorem search_code {R : (α × ℕ) × ℕ → Prop} (h : ComputablePred R) :
    ∃ f : α → ℕ, Computable f ∧
      ∀ u e, Diverges (f u) e ↔ ∀ j, R ((u, e), j) := by
  obtain ⟨b, hb, hb'⟩ := ComputablePred.computable_iff.mp h.not
  have test (a) : true = b a ↔ ¬ R a := by
    rw [eq_comm]
    exact (Iff.of_eq (congrFun hb' a)).symm
  let search (a : α × ℕ) := Nat.rfind fun j => Part.some (b (a,j))
  have hs : Partrec search := Partrec.rfind hb.to₂.partrec₂
  obtain ⟨c, hc⟩ := Code.exists_code.mp (Partrec.bind_decode₂_iff.mp hs)
  refine ⟨fun u => encode (c.curry (encode u)),
    Computable.encode.comp
      (Code.primrec₂_curry.to_comp.comp (Computable.const c) Computable.encode), ?_⟩
  intro u e
  have pair : Nat.pair (encode u) e = encode (u,e) := by simp [encode_prod_val]
  unfold Diverges
  rw [ofNat_encode, Code.eval_curry, pair, hc]
  simp only [encodek₂, Part.coe_some, Part.bind_some]
  change ¬ (search (u,e)).Dom ↔ _
  simp only [search, Nat.rfind_dom, Part.mem_some_iff, Part.some_dom, implies_true, and_true,
    test, not_exists, not_not]

theorem hardness {P : α → Prop} (h : Sigma2 P) : P ≤₀ SomeDivergence := by
  obtain ⟨R, hr, spec⟩ := h
  obtain ⟨f, hf, hf'⟩ := search_code hr
  exact ⟨f, hf, fun u => (spec u).trans (exists_congr fun e => (hf' u e).symm)⟩

/-- Computable preimages preserve this arithmetical class. -/
theorem Sigma2.preimage {P : α → Prop} {Q : β → Prop} (h : Sigma2 Q) (red : P ≤₀ Q) :
    Sigma2 P := by
  obtain ⟨R, hr, hR⟩ := h
  obtain ⟨f, hf, spec⟩ := red
  let g : (α × ℕ) × ℕ → (β × ℕ) × ℕ := fun a => ((f a.1.1, a.1.2), a.2)
  have hg : Computable g :=
    ((hf.comp (Computable.fst.comp Computable.fst)).pair
      (Computable.snd.comp Computable.fst)).pair Computable.snd
  obtain ⟨b, hb, eb⟩ := ComputablePred.computable_iff.mp hr
  refine ⟨fun a => R (g a), ?_, fun u => (spec u).trans (hR _)⟩
  exact ComputablePred.computable_iff.mpr ⟨_, hb.comp hg, funext fun a => congrFun eb (g a)⟩

/-- Membership and hardness together characterize every computable
many-one preimage of the natural-number source problem. -/
theorem complete {P : α → Prop} : Sigma2 P ↔ P ≤₀ SomeDivergence :=
  ⟨hardness, membership.preimage⟩

private theorem re_preimage {P : α → Prop} {Q : β → Prop}
    (red : P ≤₀ Q) (hq : REPred Q) : REPred P := by
  obtain ⟨f, hf, h⟩ := red
  have re : REPred fun a => Q (f a) := Partrec.comp hq hf
  exact re.of_eq fun a => (h a).symm

private theorem halts_sigma2 : Sigma2 (fun c : Code => (c.eval 0).Dom) := by
  refine ⟨fun a => (Code.evaln a.1.2 a.1.1 0).isSome = true,
    bounded_eval (Computable.snd.comp Computable.fst)
      (Computable.fst.comp Computable.fst) (Computable.const 0), ?_⟩
  intro c
  simp only [halts_iff, forall_const]

private theorem diverges_sigma2 : Sigma2 (fun c : Code => ¬ (c.eval 0).Dom) := by
  refine ⟨fun a => ¬ (Code.evaln a.2 a.1.1 0).isSome = true,
    (bounded_eval Computable.snd
      (Computable.fst.comp Computable.fst) (Computable.const 0)).not, ?_⟩
  intro c
  simp only [halts_iff, not_exists, exists_const]

/-- Neither side can be recognized by enumerating finite certificates. -/
theorem neither_re : (¬ REPred SomeDivergence) ∧
    (¬ REPred fun p => ¬ SomeDivergence p) := by
  constructor
  · intro h
    exact ComputablePred.halting_problem_not_re 0 (re_preimage (hardness diverges_sigma2) h)
  · intro h
    obtain ⟨f, hf, spec⟩ := hardness halts_sigma2
    exact ComputablePred.halting_problem_not_re 0
      (re_preimage ⟨f, hf, fun c => not_congr (spec c)⟩ h)

theorem undecidable : ¬ ComputablePred SomeDivergence :=
  fun h => neither_re.1 h.to_re

end SLC.Source
