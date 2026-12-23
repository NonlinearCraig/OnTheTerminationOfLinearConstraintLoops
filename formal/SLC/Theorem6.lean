import SLC.LoadRows
import SLC.AffineRows
import SLC.Prime
import SLC.Universal

/-!
# Theorem 6. Undecidable termination with at most two successors

We use one fixed universal program and a fixed-size graph for loading
its input. Only numeric entries vary. This avoids having to translate
arbitrary variable-size instruction tables to natural numbers. No
oracle for the source machine, or computability of a varying family of
finite type enumerations, is assumed.
-/

namespace SLC

open SLC.Machine SLC.Budgets

namespace Load

theorem input_pr {L : Type} {v : ℕ} (σ : VertexFor L ≃ Fin v)
    (M : L → Instr L) (pc : L) : Primrec (input σ M pc) :=
  AffineRows.input_pr σ (edges (cleared M pc) (.orig pc)) _ _
    (target _ _) (affine _ _)

end Load

namespace DirectTheorem

def Binary (p : Coding.Input) : Prop :=
  ∀ x y z w, (Coding.system p).Step x y → (Coding.system p).Step x z →
    (Coding.system p).Step x w → y = z ∨ y = w ∨ z = w

def HasCycle (p : Coding.Input) : Prop := Cycle (Coding.system p).Step

private theorem dimensions {d r : ℕ} (P Q : Rows d r) :
    P.toInput.1 = Q.toInput.1 ∧ P.toInput.2.1 = Q.toInput.2.1 := ⟨rfl,rfl⟩

theorem fixed_size {K : Type} {v : ℕ} (σ : Load.VertexFor K ≃ Fin v)
    (P : K → Instr K) (q : K) (i j : ℕ) :
    (Load.input σ P q i).1 = (Load.input σ P q j).1 ∧
      (Load.input σ P q i).2.1 = (Load.input σ P q j).2.1 :=
  dimensions (Load.rows σ P q i) (Load.rows σ P q j)

theorem binary {K : Type} {v : ℕ} (σ : Load.VertexFor K ≃ Fin v)
    (P : K → Instr K) (q : K) (i : ℕ) : Binary (Load.input σ P q i) :=
  fun _ _ _ _ => Load.two_successors σ P q i

/-- Every recursively enumerable predicate has a primitive recursive
reduction with fixed dimensions. The same family witnesses both cycle
existence and nontermination. -/
theorem realize {D : ℕ → Prop} (hD : REPred D) :
    ∃ f : ℕ → Coding.Input, Primrec f ∧ ∀ n,
      (f n).1 = (f 0).1 ∧ (f n).2.1 = (f 0).2.1 ∧ Binary (f n) ∧
      (D n ↔ HasCycle (f n)) ∧ (HasCycle (f n) ↔ Coding.NT (f n)) := by
  obtain ⟨R,L,fr,fl,de,M,pc,i,hr⟩ := Universal.realize hD
  obtain ⟨K,fk,P,q,enc,henc,hp⟩ := Prime.compile M pc i
  let σ := Fintype.equivFin (Load.VertexFor K)
  refine ⟨fun n => Load.input σ P q (enc n), (Load.input_pr σ P q).comp henc, ?_⟩
  intro n
  obtain ⟨first,last⟩ := Load.reduction σ P q (enc n)
  have dims := fixed_size σ P q (enc n) (enc 0)
  exact ⟨dims.1,dims.2,binary σ P q (enc n),
    (hr n).symm.trans ((hp n).trans first),last⟩

/-- A certificate enumerator for termination cannot even be correct
just on the binary-branching instances, regardless of how it behaves
on the other encodings. -/
theorem no_enumerator :
    ¬ ∃ T : Coding.Input → Prop, REPred T ∧
      ∀ p, Binary p → (T p ↔ ¬ Coding.NT p) := by
  rintro ⟨T,hT,spec⟩
  obtain ⟨u,hu⟩ := Conditional.complete_domain
  obtain ⟨f,hf,hs⟩ := realize hu.1
  have re : REPred fun n => T (f n) := Partrec.comp hT hf.to_comp
  apply hu.undecidable
  refine ComputablePred.computable_iff_re_compl_re'.2 ⟨hu.1, re.of_eq ?_⟩
  intro n
  obtain ⟨_,_,bin,hc,hn⟩ := hs n
  rw [spec (f n) bin, ← hn, ← hc]

theorem unrestricted : ¬ ComputablePred (fun p => ¬ Coding.NT p) :=
  fun h => no_enumerator ⟨_, h.to_re, fun _ _ => Iff.rfl⟩

end DirectTheorem

open DirectTheorem

/-- Theorem 6 with both the promise and the cycle equivalence explicit. -/
theorem theorem6 :
    (¬ ∃ T : Coding.Input → Prop, ComputablePred T ∧ ∀ p, Binary p → (T p ↔ ¬ Coding.NT p)) ∧
    ∃ f : ℕ → Coding.Input, Primrec f ∧ Conditional.REComplete (fun n => HasCycle (f n)) ∧
      ∀ n, Binary (f n) ∧ (HasCycle (f n) ↔ Coding.NT (f n)) := by
  constructor
  · rintro ⟨T,hT,correct⟩
    exact no_enumerator ⟨T,hT.to_re,correct⟩
  obtain ⟨u,hu⟩ := Conditional.complete_domain
  obtain ⟨f,hf,hs⟩ := DirectTheorem.realize hu.1
  refine ⟨f,hf,?_,fun n => ⟨(hs n).2.2.1,(hs n).2.2.2.2⟩⟩
  have eq : Conditional.Domain u = fun n => HasCycle (f n) :=
    funext fun n => propext (hs n).2.2.2.1
  exact eq ▸ hu

end SLC
