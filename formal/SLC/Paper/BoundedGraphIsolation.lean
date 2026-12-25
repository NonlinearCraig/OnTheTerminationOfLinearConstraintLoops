import SLC.Paper.BoundedGraph
import SLC.Paper.Isolation
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Bounded polyhedra and the reduction in Corollary 44

Apply the bounded construction of Proposition 43. The target has no
multiphase affine ranking of any finite depth, even though a terminating
instance admits a natural-valued longest-path rank on all its states.
-/

namespace SLC.BoundedGraph

open Isolation

variable {d r : ℕ} {P : Rows d r} {K : Type}
  [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

omit [Archimedean K] in
theorem extend_edge {x y : Vec d} (e : P.Step x y) :
    FE P (fun i => (x i : K)) (fun i => (y i : K)) := by
  rw [matrix_iff]
  intro i
  have h := e i
  rw [P.lhs_eq] at h
  exact_mod_cast h

theorem integer_box (h : Bounded K P) : ∃ B, Boxed P B := by
  obtain ⟨M,_,bounds⟩ := h
  obtain ⟨B,lt⟩ := exists_nat_gt M
  have down (u : ℤ) (hu : |(u : K)| ≤ M) : |u| ≤ (B : ℤ) := by
    exact_mod_cast hu.trans lt.le
  refine ⟨B,fun x y e => ?_⟩
  have both := bounds _ _ (extend_edge (K := K) e)
  exact ⟨fun i => down _ (both i).1,fun i => down _ (both i).2⟩

theorem bounded_threshold (h : Bounded K P) :
    ∃ B, Boxed P B ∧
      (FiniteTime P.Step ↔ Cap P.Step (S d B)) ∧
      (¬ Nontermination P.Step ↔ Cap P.Step (S d B)) ∧
      (Nontermination P.Step ↔ Budgets.Cycle P.Step) := by
  obtain ⟨B,hB⟩ := integer_box h
  exact ⟨B,hB,(corollary49 hB).2.2.2⟩

theorem bounded_time (h : Bounded K P) :
    ¬ Nontermination P.Step ↔ FiniteTime P.Step := by
  obtain ⟨_,box⟩ := integer_box h
  exact terminates_iff box

/-- The reduction used for hardness. No assumption that P is nonempty.
The quantitative bounds on the size of Q are those of Proposition 43. -/
theorem corollary44 (h : Bounded K P) :
    ∃ (n m : ℕ) (Q : Rows n m), n ≤ d+4 ∧ m ≤ r+14 ∧
      Bounded K Q ∧ (Deterministic P → Deterministic Q) ∧ Isolates P Q ∧
      (FiniteTime P.Step ↔ ¬ Nontermination Q.Step ∧ ¬ Ranking.HasDepth Q.Step) ∧
      (FiniteTime P.Step ↔ FiniteTime Q.Step) := by
  obtain ⟨n,m,Q,hn,hm,iso,preserve⟩ := bounded_version P K
  obtain ⟨bound,det⟩ := preserve h
  have eq : FiniteTime P.Step ↔ ¬ Nontermination Q.Step :=
    (bounded_time h).symm.trans (not_congr iso.same.symm)
  exact ⟨n,m,Q,hn,hm,bound,det,iso,eq.trans (and_iff_left iso.unrankable).symm,
    eq.trans (bounded_time bound)⟩

end SLC.BoundedGraph
