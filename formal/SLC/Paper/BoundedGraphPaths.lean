import SLC.Budgets
import SLC.Paths
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find

/-!
# Finite path bounds for Corollaries 44 and 49

Endpoints are counted along a path of edges. A repetition gives a
cycle reachable from the same starting point. The resulting infinite
execution starts at that point too, without assuming determinism.
-/

namespace SLC.BoundedGraph

open Budgets (Walk Cycle)

variable {X I : Type} {R : X → X → Prop} {x y : X} {n k : ℕ}

def Cap (R : X → X → Prop) (k : ℕ) : Prop := ∀ x n, PathFrom R x n → n ≤ k

def FiniteTime (R : X → X → Prop) : Prop := ∃ k, Cap R k

def ReachesCycle (R : X → X → Prop) (x : X) : Prop :=
  ∃ p q, Walk R x p ∧ R p q ∧ Walk R q p

theorem truncate (h : PathFrom R x n) (hk : k ≤ n) : PathFrom R x k := by
  obtain ⟨w,h0,e⟩ := h
  exact ⟨w,h0,fun i hi => e i (hi.trans_le hk)⟩

theorem prepend (e : R x y) (h : PathFrom R y n) : PathFrom R x (n+1) := by
  obtain ⟨w,rfl,steps⟩ := h
  refine ⟨fun i => match i with | 0 => x | t+1 => w t,rfl,?_⟩
  rintro (_|t) ht
  · exact e
  · exact steps t (by omega)

theorem cap_iff : Cap R k ↔ ∀ x, ¬ PathFrom R x (k+1) := by
  constructor
  · exact fun h x p => (Nat.not_succ_le_self k) (h x _ p)
  · intro h x n p
    by_contra bad
    exact h x (truncate p (by omega))

theorem no_run (h : FiniteTime R) : ¬ Nontermination R := by
  obtain ⟨k,hk⟩ := h
  rintro ⟨x,r⟩
  exact cap_iff.mp hk x (run_deep R r _)

/-- Every source in a terminating graph of bounded height has an exact
natural rank, the maximum number of remaining edges. -/
theorem exact_rank (h : Cap R k) :
    ∃ r : X → ℕ, (∀ x, r x ≤ k) ∧ (∀ x n, PathFrom R x n ↔ n ≤ r x) ∧
      ∀ x y, R x y → r y < r x := by
  classical
  have short (x : X) : ∃ i, ¬ PathFrom R x (i+1) := ⟨k,cap_iff.mp h x⟩
  let r (x : X) := Nat.find (short x)
  have maximal (x : X) : PathFrom R x (r x) := by
    cases hx : r x with
    | zero => exact ⟨fun _ => x,rfl,fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ t =>
      exact not_not.mp (Nat.find_min (short x) (show t < r x by omega))
  have spec (x : X) (n : ℕ) : PathFrom R x n ↔ n ≤ r x := by
    refine ⟨fun p => ?_,truncate (maximal x)⟩
    by_contra bad
    exact Nat.find_spec (short x) (truncate p (show r x+1 ≤ n by omega))
  exact ⟨r,fun x => h _ _ (maximal x),spec,
    fun x y e => (spec x _).mp (prepend e (maximal y))⟩

theorem between {w : ℕ → X} (path : ∀ t < n, R (w t) (w (t+1)))
    {i j : ℕ} (h : i ≤ j) (hj : j ≤ n) : Walk R (w i) (w j) := by
  induction h with
  | refl => exact .nil _
  | @step j lt ih =>
    have append {a b c : X} (p : Walk R a b) (e : R b c) : Walk R a c := by
      induction p with
      | nil => exact .cons e (.nil _)
      | cons edge _ rec => exact .cons edge (rec e)
    exact append (ih (by omega)) (path j hj)

theorem reachable_cycle [Fintype I] (enum : I → X) (h : PathFrom R x n)
    (size : Fintype.card I ≤ n) (pos : 0 < n)
    (boxed : ∀ u v, R u v → (∃ i, enum i = u) ∧ ∃ i, enum i = v) :
    ReachesCycle R x := by
  obtain ⟨w,rfl,path⟩ := h
  have exists_index (j : Fin (n+1)) : ∃ i, enum i = w j.val := by
    cases j with
    | mk t ht =>
      cases t with
      | zero => exact (boxed _ _ (path 0 pos)).1
      | succ t => exact (boxed _ _ (path t (by omega))).2
  choose index eq using exists_index
  obtain ⟨i,j,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt index
    (by rw [Fintype.card_fin]; omega)
  have hit : w i.val = w j.val := (eq i).symm.trans ((congrArg enum same).trans (eq j))
  have repeat_at {a b : ℕ} (lt : a < b) (le : b ≤ n) (e : w a = w b) :
      ReachesCycle R (w 0) := by
    refine ⟨w a,w (a+1),between path (Nat.zero_le a) (by omega),path a (by omega),?_⟩
    exact e.symm ▸ between path lt le
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact repeat_at lt (Nat.le_of_lt_succ j.isLt) hit
  · exact repeat_at lt (Nat.le_of_lt_succ i.isLt) hit.symm

theorem cycle_run (h : ReachesCycle R x) : RunFrom R x := by
  obtain ⟨p,q,initial,e,back⟩ := h
  apply run_of_progress R (fun y => Walk R y p) _ x initial
  intro y hy
  cases hy with
  | nil => exact ⟨q,e,back⟩
  | cons u v => exact ⟨_,u,v⟩

theorem from_iff [Fintype I] (enum : I → X)
    (boxed : ∀ u v, R u v → (∃ i, enum i = u) ∧ ∃ i, enum i = v)
    (size : Fintype.card I ≤ n) (pos : 0 < n) :
    PathFrom R x n ↔ RunFrom R x :=
  ⟨fun p => cycle_run (reachable_cycle enum p size pos boxed),fun h => run_deep R h n⟩

theorem finite_iff [Fintype I] (enum : I → X)
    (boxed : ∀ u v, R u v → (∃ i, enum i = u) ∧ ∃ i, enum i = v)
    (size : Fintype.card I ≤ k+1) :
    (FiniteTime R ↔ Cap R k) ∧ (¬ Nontermination R ↔ Cap R k) ∧
    (Nontermination R ↔ Cycle R) := by
  have cut : ¬ Nontermination R → Cap R k :=
    fun h => cap_iff.mpr fun u p => h ⟨u,(from_iff enum boxed size (Nat.succ_pos k)).mp p⟩
  refine ⟨⟨cut ∘ no_run,fun h => ⟨k,h⟩⟩,
    ⟨cut,fun h => no_run ⟨k,h⟩⟩,⟨?_,?_⟩⟩
  · rintro ⟨u,run⟩
    obtain ⟨p,q,_,e,back⟩ := reachable_cycle enum (run_deep R run _) size (Nat.succ_pos k) boxed
    exact ⟨p,q,e,back⟩
  · rintro ⟨p,q,e,back⟩
    exact ⟨p,cycle_run ⟨p,q,.nil _,e,back⟩⟩

end SLC.BoundedGraph
