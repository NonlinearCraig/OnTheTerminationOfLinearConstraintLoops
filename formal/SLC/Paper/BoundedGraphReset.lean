import SLC.Paper.BoundedGraphPaths
import Mathlib.Data.Fintype.Prod

/-!
# The accepting reset in Theorem 32

Take a finite transition system. A countdown forbids infinite
unrelated computations. Only an accepting configuration can reset,
and a reset restores the entire start configuration and its budget.
The shortest accepting path fits in the budget by deleting repetitions.
-/

namespace SLC.BoundedGraph.Reset

open Budgets (Walk Cycle)

variable {X : Type} {R : X → X → Prop} {A : X → Prop} {x y : X} {n H : ℕ}

def Hit (R : X → X → Prop) (A : X → Prop) (x : X) (n : ℕ) : Prop :=
  ∃ w : ℕ → X, w 0 = x ∧ (∀ i < n, R (w i) (w (i+1))) ∧ A (w n)

def Accepts (R : X → X → Prop) (A : X → Prop) (x : X) : Prop := ∃ n, Hit R A x n

theorem accepts_iff : Accepts R A x ↔ ∃ z, Walk R x z ∧ A z := by
  constructor
  · rintro ⟨n,w,rfl,h,done⟩
    exact ⟨w n,between h (Nat.zero_le n) le_rfl,done⟩
  · rintro ⟨z,h,done⟩
    induction h with
    | nil => exact ⟨0,fun _ => _,rfl,fun _ t => absurd t (Nat.not_lt_zero _),done⟩
    | @cons x y z e _ ih =>
      obtain ⟨n,w,rfl,h,last⟩ := ih done
      refine ⟨n+1,fun t => match t with | 0 => x | k+1 => w k,rfl,?_,last⟩
      rintro (_|k) t
      · exact e
      · exact h k (by omega)

/-- Splice out a loop without changing the starting or accepting state. -/
private theorem delete_loop {w : ℕ → X} (e : ∀ i < n, R (w i) (w (i+1)))
    (last : A (w n)) {i j : ℕ} (ij : i < j) (jn : j ≤ n) (eq : w i = w j) :
    ∃ m < n, Hit R A (w 0) m := by
  let v := fun t => if t ≤ i then w t else w (t + (j-i))
  have after (t : ℕ) (g : i ≤ t) : v t = w (t + (j-i)) := by
    unfold v
    split
    · rw [show t = i by omega,show i+(j-i) = j by omega]
      exact eq
    · rfl
  refine ⟨n-(j-i),by omega,v,if_pos (Nat.zero_le i),?_,?_⟩
  · intro t ht
    by_cases lt : t < i
    · rw [show v t = w t from if_pos lt.le, show v (t+1) = w (t+1) from if_pos lt]
      exact e t (by omega)
    · rw [after t (by omega),after (t+1) (by omega),
        show t+1+(j-i) = t+(j-i)+1 by omega]
      exact e _ (by omega)
  · rw [after _ (by omega), Nat.sub_add_cancel (by omega)]
    exact last

theorem short [Fintype X] (h : Accepts R A x) : ∃ n < Fintype.card X, Hit R A x n := by
  classical
  let n := Nat.find h
  have best : Hit R A x n := Nat.find_spec h
  refine ⟨n,?_,best⟩
  obtain ⟨w,h0,e,last⟩ := best
  by_contra bad
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n+1) => w i.val) (by rw [Fintype.card_fin]; omega)
  have shorter : ∃ m < n, Hit R A (w 0) m := by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact delete_loop e last lt (Nat.le_of_lt_succ j.isLt) eq
    · exact delete_loop e last lt (Nat.le_of_lt_succ i.isLt) eq.symm
  rw [h0] at shorter
  obtain ⟨m,hm,hit⟩ := shorter
  exact Nat.find_min h hm hit

abbrev State (X : Type) (H : ℕ) := X × Fin (H+1)

def start (x : X) (H : ℕ) : State X H := (x,⟨H,Nat.lt_succ_self _⟩)

def Edge (R : X → X → Prop) (A : X → Prop) (x : X) (H : ℕ)
    (u v : State X H) : Prop :=
  (A u.1 ∧ v = start x H) ∨ (R u.1 v.1 ∧ v.2.val + 1 = u.2.val)

theorem deterministic (det : ∀ x y z, R x y → R x z → y = z)
    (final : ∀ x y, A x → ¬ R x y) {u v w : State X H}
    (f : Edge R A x H u v) (g : Edge R A x H u w) : v = w := by
  rcases f with ⟨a,h⟩|⟨e,h⟩ <;> rcases g with ⟨b,k⟩|⟨d,k⟩
  · exact h.trans k.symm
  · exact False.elim (final _ _ a d)
  · exact False.elim (final _ _ b e)
  · exact Prod.ext (det _ _ _ e d) (Fin.ext (by omega))

/-- Every infinite tail meets an accepting state. The next edge restarts
the original computation, even if the initial countdown was arbitrary. -/
theorem restart {u : State X H} (h : RunFrom (Edge R A x H) u) :
    Accepts R A u.1 ∧ RunFrom (Edge R A x H) (start x H) := by
  generalize hs : u.2.val = k
  induction k generalizing u with
  | _ =>
    obtain ⟨w,rfl,path⟩ := h
    have tail : RunFrom (Edge R A x H) (w 1) := ⟨fun i => w (i+1),rfl,fun i => path (i+1)⟩
    rcases path 0 with ⟨a,eq⟩|⟨e,dec⟩
    · exact ⟨accepts_iff.mpr ⟨_,.nil _,a⟩,eq ▸ tail⟩
    · simp only [Nat.zero_add] at dec
      first
      | omega
      | rename_i k ih
        obtain ⟨acc,run⟩ := ih tail (by omega)
        obtain ⟨z,reach,done⟩ := accepts_iff.mp acc
        exact ⟨accepts_iff.mpr ⟨z,.cons e reach,done⟩,run⟩

theorem repeat_accept (len : n ≤ H) (h : Hit R A x n) : Cycle (Edge R A x H) := by
  obtain ⟨w,rfl,e,last⟩ := h
  let z (t : ℕ) : State X H := (w t,⟨H-t,by omega⟩)
  have steps (t : ℕ) (ht : t < n) : Edge R A (w 0) H (z t) (z (t+1)) :=
    Or.inr ⟨e t ht,show H-(t+1)+1 = H-t by omega⟩
  exact ⟨z n,z 0,.inl ⟨last,rfl⟩,between steps (Nat.zero_le n) le_rfl⟩

theorem reduction [Fintype X] (big : Fintype.card X ≤ H) :
    (Accepts R A x ↔ Nontermination (Edge R A x H)) ∧
    (Accepts R A x ↔ Cycle (Edge R A x H)) ∧
    (¬ Accepts R A x ↔ FiniteTime (Edge R A x H)) := by
  have all := finite_iff (R := Edge R A x H) (id : State X H → State X H)
    (fun u v _ => ⟨⟨u,rfl⟩,v,rfl⟩) (Nat.le_succ _)
  have eq : Accepts R A x ↔ Nontermination (Edge R A x H) := by
    constructor
    · intro h
      obtain ⟨_,len,hit⟩ := short h
      exact all.2.2.mpr (repeat_accept (len.le.trans big) hit)
    · rintro ⟨u,run⟩
      exact (restart (restart run).2).1
  exact ⟨eq,eq.trans all.2.2,(not_congr eq).trans (all.2.1.trans all.1.symm)⟩

end SLC.BoundedGraph.Reset
