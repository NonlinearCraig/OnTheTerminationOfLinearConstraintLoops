import SLC.Paper.SmallRowsCoefficients
import SLC.Paper.ThreeClockUniversal

/-!
# Theorem 67, undecidability for small single-polyhedron inputs

The reductions use the variable-size matrix encoding from SLC.Coding.
They land on systems with at most two integer successors from *each*
source and preserve halting as a positive cycle. The last theorem rules
out even a total computable predicate required to decide termination
only on this promised class.
-/

namespace RC3
open SLC SLC.Budgets SmallRows

/-- The promise concerns the actual decoded rows. -/
def SmallInput (p : Coding.Input) : Prop :=
  Bounded (Coding.system p) ∧ Binary (Coding.system p).Step

theorem decoded {d r : ℕ} (H : Rows d r) : Coding.system H.toInput = H := by
  have eq : (Coding.system H.toInput).lhs = H.lhs := by
    funext i
    apply AddMonoidHom.ext
    rintro ⟨x,y⟩
    change Coding.dot (Coding.pick (Coding.matrixCode H.A) i.val) x +
      Coding.dot (Coding.pick (Coding.matrixCode H.B) i.val) y = H.lhs i (x,y)
    rw [H.lhs_eq]
    change (∑ j, Coding.vec d (Coding.pick (Coding.matrixCode H.A) i.val) j * x j) +
      (∑ j, Coding.vec d (Coding.pick (Coding.matrixCode H.B) i.val) j * y j) = _
    rw [Coding.matrix_code,Coding.matrix_code]
  have e : (Coding.system H.toInput).rhs = H.rhs := Coding.vec_code _
  exact congrArg₂ Rows.mk eq e

namespace Family
open Primrec

variable (f : Family) (n : ℕ)

noncomputable def compile :
    Rows (columns.size (f.v n)) (indices.size (f.v n)) :=
  rows (f.step n) (f.P n) (f.Q n) (columns.enum _) (indices.enum _)

noncomputable def code : Coding.Input := (f.compile n).toInput

theorem rowA (i : Fin (indices.size (f.v n))) (j : Fin (columns.size (f.v n))) :
    A (f.s n) (f.p n) (f.q n) (indices.get (f.v n) i.val) (columns.get (f.v n) j.val) =
      (f.compile n).A i j := by
  rw [compile,matrix_A,indices.lookup,columns.lookup,A_erase]

theorem rowB (i : Fin (indices.size (f.v n))) (j : Fin (columns.size (f.v n))) :
    B (indices.get (f.v n) i.val) (columns.get (f.v n) j.val) = (f.compile n).B i j := by
  rw [compile,matrix_B,indices.lookup,columns.lookup,B_erase]

theorem rowRhs (i : Fin (indices.size (f.v n))) :
    rhs (indices.get (f.v n) i.val) = (f.compile n).rhs i := by
  rw [indices.lookup,rhs_erase]
  rfl

theorem code_pr : Primrec f.code := by
  have d := columns.size_pr.comp f.v_pr
  have r := indices.size_pr.comp f.v_pr
  have hi : Primrec fun z : (ℕ × ℕ) × ℕ => indices.get (f.v z.1.1) z.1.2 :=
    indices.get_pr.comp (f.v_pr.comp (fst.comp fst)) (snd.comp fst)
  have hj : Primrec fun z : (ℕ × ℕ) × ℕ => columns.get (f.v z.1.1) z.2 :=
    columns.get_pr.comp (f.v_pr.comp (fst.comp fst)) snd
  have ha : Primrec fun n => Coding.matrixCode (f.compile n).A :=
    PR.matrix_pr (f := fun n i j => A (f.s n) (f.p n) (f.q n)
      (indices.get (f.v n) i) (columns.get (f.v n) j))
      d r (PR.A_pr f (fst.comp fst) hi hj) f.rowA
  have hb : Primrec fun n => Coding.matrixCode (f.compile n).B :=
    PR.matrix_pr (f := fun n i j => B (indices.get (f.v n) i) (columns.get (f.v n) j))
      d r (PR.B_pr hi hj) f.rowB
  have hc : Primrec fun n => Coding.vecCode (f.compile n).rhs :=
    PR.vec_pr (f := fun n i => rhs (indices.get (f.v n) i)) r
      (Primrec₂.mk (PR.rhs_pr (indices.get_pr.comp (f.v_pr.comp fst) snd))) f.rowRhs
  exact d.pair (r.pair (ha.pair (hb.pair hc)))

theorem reduction (h : f.Valid n) :
    SmallInput (f.code n) ∧
    (f.Reaches n ↔ Cycle (Coding.system (f.code n)).Step) ∧
    (Cycle (Coding.system (f.code n)).Step ↔ Coding.NT (f.code n)) := by
  obtain ⟨pq,hp,hq,back,small⟩ := h
  unfold SmallInput Coding.NT code
  rw [decoded]
  exact ⟨bounds _ _ _ _ _ small,
    (encoding _ _ _ _ _).equivalences pq hp hq back⟩

theorem nontermination_iff (h : f.Valid n) :
    f.Reaches n ↔ Coding.NT (f.code n) :=
  (f.reduction n h).2.1.trans (f.reduction n h).2.2

end Family

theorem realize_small {U : ℕ → Prop} (hu : REPred U) :
    ∃ g : ℕ → Coding.Input, Primrec g ∧ ∀ n, SmallInput (g n) ∧
      (U n ↔ Cycle (Coding.system (g n)).Step) ∧
      (Cycle (Coding.system (g n)).Step ↔ Coding.NT (g n)) := by
  obtain ⟨f,hf⟩ := realize hu
  refine ⟨f.code,f.code_pr,fun n => ?_⟩
  obtain ⟨bound,cyc,inf⟩ := f.reduction n (hf n).1
  exact ⟨bound,(hf n).2.trans cyc,inf⟩

theorem small_complete :
    ∃ g : ℕ → Coding.Input, Primrec g ∧ (∀ n, SmallInput (g n)) ∧
      Conditional.REComplete (fun n => Coding.NT (g n)) := by
  obtain ⟨f,hf,hr⟩ := complete_domain
  have eq : f.Reaches = fun n => Coding.NT (f.code n) :=
    funext fun n => propext (f.nontermination_iff n (hf n))
  exact ⟨_,f.code_pr,fun n => (f.reduction n (hf n)).1,eq ▸ hr⟩

theorem undecidable_nontermination :
    ¬ ∃ D : Coding.Input → Prop, ComputablePred D ∧
      ∀ x, SmallInput x → (D x ↔ Coding.NT x) := by
  rintro ⟨D,hD,h⟩
  obtain ⟨g,hg,hb,c⟩ := small_complete
  exact c.undecidable (ComputablePred.computable_of_manyOneReducible
    ⟨g,hg.to_comp,fun n => (h _ (hb n)).symm⟩ hD)

theorem undecidable_termination :
    ¬ ∃ D : Coding.Input → Prop, ComputablePred D ∧
      ∀ x, SmallInput x → (D x ↔ ¬ Coding.NT x) := by
  rintro ⟨D,hD,h⟩
  exact undecidable_nontermination
    ⟨fun x => ¬ D x,hD.not,fun x hx => (not_congr (h x hx)).trans not_not⟩

/-- The decider may even diverge outside the promised class. -/
theorem undecidable_on_promise :
    ¬ ∃ D : Coding.Input →. Bool, Partrec D ∧
      ∀ x, SmallInput x → (¬ Coding.NT x → true ∈ D x) ∧ (Coding.NT x → false ∈ D x) := by
  classical
  rintro ⟨D,hD,h⟩
  obtain ⟨g,hg,hb,c⟩ := small_complete
  have d : ComputablePred (fun n => ¬ Coding.NT (g n)) := by
    refine ⟨inferInstance,(hD.comp hg.to_comp).of_eq_tot ?_⟩
    intro n
    by_cases e : Coding.NT (g n)
    · simpa [e] using (h _ (hb n)).2 e
    · simpa [e] using (h _ (hb n)).1 e
  exact c.undecidable (d.not.of_eq fun _ => not_not)

end RC3
