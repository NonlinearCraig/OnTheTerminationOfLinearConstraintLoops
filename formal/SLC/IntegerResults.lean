import SLC.Theorem6
import SLC.Corollary16

/-!
# Unpacked statements of the main integer results

In this file the branching promise and every condition on the family
are visible in the conclusions. A constant grid run uses the same
integer numerator at each time.
-/

namespace SLC

theorem theorem6_explicit :
    (¬ ∃ T : Coding.Input → Prop, ComputablePred T ∧ ∀ p,
      (∀ x y z w, (Coding.system p).Step x y → (Coding.system p).Step x z →
        (Coding.system p).Step x w → y = z ∨ y = w ∨ z = w) → (T p ↔ ¬Coding.NT p)) ∧
    ∀ D : ℕ → Prop, REPred D → ∃ f : ℕ → Coding.Input, Primrec f ∧ ∀ n,
      (f n).1 = (f 0).1 ∧ (f n).2.1 = (f 0).2.1 ∧
      (∀ x y z w, (Coding.system (f n)).Step x y → (Coding.system (f n)).Step x z →
        (Coding.system (f n)).Step x w → y = z ∨ y = w ∨ z = w) ∧
      (D n ↔ Budgets.Cycle (Coding.system (f n)).Step) ∧
      (Budgets.Cycle (Coding.system (f n)).Step ↔ Coding.NT (f n)) :=
  ⟨theorem6.1,fun _ => DirectTheorem.realize⟩

theorem theorem9_explicit :
    ∃ (n m : ℕ) (A : ℕ → Rows (n+1) (m+1)),
      (∀ p, (A p).A 0 0 = (p : ℤ)) ∧
      (∀ p, (A p).rhs = (A 0).rhs ∧ (A p).B = (A 0).B ∧
        ∀ i j, ¬(i = 0 ∧ j = 0) → (A p).A i j = (A 0).A i j) ∧
      Primrec (fun p => (A p).toInput) ∧
      Family.SigmaComplete (fun p => Nontermination (A p).Step) ∧
      Family.PiComplete (fun p => ¬Nontermination (A p).Step) ∧
      ∀ p, (Nontermination (A p).Step ↔ Source.SomeDivergence p) ∧
        (∀ x y z w, (A p).Step x y → (A p).Step x z → (A p).Step x w →
          y = z ∨ y = w ∨ z = w) ∧
        (∀ l, ∃ x, PathFrom (A p).Step x l) ∧
        (∃ x y z w, (A p).Step x y ∧ (A p).Step z w ∧ y - x = -(w - z) ∧ y ≠ x) ∧
        ¬Budgets.Cycle (A p).Step ∧
        ∀ q : ℕ, 2 ≤ q → ∃ x, Grid.OnGrid (A p) q x x := by
  obtain ⟨n,m,A,h,exactRun⟩ := Repeated.realization
  refine ⟨n,m,A,h.matrices.value,h.matrices.fixed,h.matrices.primitive,h.nontermination,
    h.termination,fun p => ?_⟩
  have H := h.members p
  refine ⟨exactRun p,fun _ _ _ _ => H.binary,H.lengths,H.opposite,H.acyclic,fun q hq => ?_⟩
  obtain ⟨x,hx⟩ := H.grid q hq
  exact ⟨x,(Grid.grid_iff (A p) (show 0 < q by omega) x x).mpr hx⟩

end SLC
