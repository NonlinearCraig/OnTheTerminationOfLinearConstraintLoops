import SLC.Blocks
import SLC.PhysicalBudgets

/-!
# Exact words of the compiled controller

A list of letters can itself serve as the data state for the generic
block compiler. Each edge consumes its first letter. Reachability with
an empty list at the final root thus forces the entire specified word,
including the number of loop iterations.
-/

namespace SLC.ControlWords

open SLC.Blocks (Trace Shape word Vertex root compile Block)
open SLC.Budgets (Walk)
open SLC.RoundGraph (Positive)

variable {H O V X : Type}

def Drives (g : V → Bool → V × O) : V → List O → V → Prop :=
  Trace fun v o u => ∃ b, g v b = (u,o)

inductive BlockPath (f : H → Bool → H × Shape O) : H → List O → H → Prop
  | nil (u : H) : BlockPath f u [] u
  | cons {u v : H} {w : List O} (b : Bool) (k : ℕ)
      (tail : BlockPath f (f u b).1 w v) :
      BlockPath f u (word (f u b).2 k ++ w) v

variable {D : X → O → X → Prop} {g : V → Bool → V × O} {f : H → Bool → H × Shape O}
variable {u v : V} {x y : X} {w : List O}

private theorem append_iff {s t : List O} :
    Trace D x (s ++ t) y ↔ ∃ z, Trace D x s z ∧ Trace D z t y := by
  induction s generalizing x with
  | nil => simp [Trace]
  | cons o s ih =>
    simp only [List.cons_append, Trace, ih]
    exact ⟨fun ⟨u,h,z,a,b⟩ => ⟨z,⟨u,h,a⟩,b⟩,fun ⟨z,⟨u,h,a⟩,b⟩ => ⟨u,h,z,a,b⟩⟩

theorem drives_append {s t : List O} :
    Drives g u (s ++ t) v ↔ ∃ z, Drives g u s z ∧ Drives g z t v :=
  append_iff

theorem Drives.walk (h : Drives g u w v) (tr : Trace D x w y) :
    Walk (Blocks.Edge D g) (u,x) (v,y) := by
  induction w generalizing u x with
  | nil =>
    change u = v at h
    change x = y at tr
    subst u x
    exact .nil _
  | cons o w ih =>
    obtain ⟨s,⟨b,he⟩,t⟩ := h
    obtain ⟨z,step,a⟩ := tr
    exact .cons ⟨b,congrArg Prod.fst he,by rw [he]; exact step⟩ (ih t a)

theorem Drives.positive (h : Drives g u w v) (tr : Trace D x w y) (ne : w ≠ []) :
    Positive (Blocks.Edge D g) (u,x) (v,y) := by
  cases w with
  | nil => exact (ne rfl).elim
  | cons o w =>
    obtain ⟨s,⟨b,he⟩,t⟩ := h
    obtain ⟨z,step,a⟩ := tr
    exact ⟨_,⟨b,congrArg Prod.fst he,by rw [he]; exact step⟩,Drives.walk t a⟩

theorem walk_iff (D : X → O → X → Prop) (g : V → Bool → V × O)
    (u v : V) (x y : X) :
    Walk (Blocks.Edge D g) (u,x) (v,y) ↔
      ∃ w, Drives g u w v ∧ Trace D x w y := by
  have extract {a b : V × X} (path : Walk (Blocks.Edge D g) a b) :
      ∃ w, Drives g a.1 w b.1 ∧ Trace D a.2 w b.2 := by
    induction path with
    | nil => exact ⟨[],rfl,rfl⟩
    | @cons a c b e _ ih =>
      obtain ⟨i,eq,step⟩ := e
      obtain ⟨t,ctl,tr⟩ := ih
      exact ⟨(g a.1 i).2 :: t,⟨_,⟨i,Prod.ext eq rfl⟩,ctl⟩,⟨_,step,tr⟩⟩
  exact ⟨extract,fun ⟨_,ctl,tr⟩ => ctl.walk tr⟩

theorem positive_iff (D : X → O → X → Prop) (g : V → Bool → V × O)
    (u v : V) (x y : X) :
    Positive (Blocks.Edge D g) (u,x) (v,y) ↔
      ∃ w, w ≠ [] ∧ Drives g u w v ∧ Trace D x w y := by
  constructor
  · rintro ⟨⟨c,z⟩,⟨i,eq,step⟩,path⟩
    obtain ⟨t,ctl,tr⟩ := (walk_iff D g c v z y).mp path
    exact ⟨(g u i).2 :: t,List.cons_ne_nil _ _,⟨_,⟨i,Prod.ext eq rfl⟩,ctl⟩,⟨_,step,tr⟩⟩
  · exact fun ⟨_,ne,ctl,tr⟩ => ctl.positive tr ne

theorem BlockPath.walk {h q : H} (path : BlockPath f h w q) (tr : Trace D x w y) :
    Walk (Block D f) (h,x) (q,y) := by
  induction path generalizing x with
  | nil =>
    change x = y at tr
    subst x
    exact .nil _
  | cons b k _ ih =>
    obtain ⟨z,left,right⟩ := append_iff.mp tr
    exact .cons ⟨b,k,rfl,left⟩ (ih right)

theorem block_walk_iff (D : X → O → X → Prop) (f : H → Bool → H × Shape O)
    (h q : H) (x y : X) :
    Walk (Block D f) (h,x) (q,y) ↔
      ∃ w, BlockPath f h w q ∧ Trace D x w y := by
  have extract {a b : H × X} (path : Walk (Block D f) a b) :
      ∃ w, BlockPath f a.1 w b.1 ∧ Trace D a.2 w b.2 := by
    induction path with
    | nil => exact ⟨[],.nil _,rfl⟩
    | @cons a c b e _ ih =>
      obtain ⟨i,k,eq,tr⟩ := e
      obtain ⟨t,ctl,tail⟩ := ih
      rw [← eq] at ctl
      exact ⟨_,.cons i k ctl,append_iff.mpr ⟨_,tr,tail⟩⟩
  exact ⟨extract,fun ⟨_,ctl,tr⟩ => ctl.walk tr⟩

private def consume (s : List O) (o : O) (t : List O) : Prop := s = o :: t

private theorem trace_consume (s w t : List O) : Trace consume s w t ↔ s = w ++ t := by
  induction w generalizing s with
  | nil => rfl
  | cons o w ih =>
    simp only [Trace,consume,ih,List.cons_append]
    exact ⟨fun ⟨a,e,f⟩ => e.trans (congrArg (o :: ·) f),fun h => ⟨_,h,rfl⟩⟩

/-- Word equality is preserved even for an empty path or a path
containing multiple consecutive variable-length slots. -/
theorem drives_iff (f : H → Bool → H × Shape O) (u : H) (w : List O) (v : H) :
    Drives (compile f) (root u) w (root v) ↔ BlockPath f u w v := by
  have h := Blocks.walk_iff consume f u v w []
  rw [walk_iff,block_walk_iff] at h
  simpa only [trace_consume,List.append_nil,exists_and_right,exists_eq_right'] using h

theorem compiled_walk_iff (D : X → O → X → Prop) (f : H → Bool → H × Shape O)
    (h q : H) (x y : X) :
    Walk (Blocks.Edge D (compile f)) (root h,x) (root q,y) ↔
      ∃ w, BlockPath f h w q ∧ Trace D x w y := by
  rw [walk_iff]
  exact exists_congr fun t => and_congr_left' (drives_iff f h t q)

theorem compiled_positive_iff (D : X → O → X → Prop) (f : H → Bool → H × Shape O)
    (h q : H) (x y : X) :
    Positive (Blocks.Edge D (compile f)) (root h,x) (root q,y) ↔
      ∃ w, w ≠ [] ∧ BlockPath f h w q ∧ Trace D x w y := by
  rw [positive_iff]
  exact exists_congr fun t => and_congr_right' (and_congr_left' (drives_iff f h t q))

section Physical

open SLC.Physical

variable {R : Type} {a : R} {p : ℕ}
variable {g : V → Bool → V × Letter R} {f : H → Bool → H × Shape (Letter R)}
variable {w : List (Letter R)} {s t : State R}

theorem core_walk_iff (a : R) (p : ℕ) (B : ℤ) (f : H → Bool → H × Shape (Letter R))
    (u v : H) (s t : Core R) :
    Walk (Blocks.Edge (Core.Step a p B) (compile f)) (root u,s) (root v,t) ↔
      ∃ w, BlockPath f u w v ∧ Trace (Core.Step a p B) s w t :=
  compiled_walk_iff _ _ _ _ _ _

variable [Fintype R]

theorem positive (ctl : Drives g u w v) (tr : Trace (State.Step a p) s w t) (ne : w ≠ []) :
    Positive (Edge a p g) (u,s) (v,t) :=
  ctl.positive tr ne

theorem state_positive_iff (a : R) (p : ℕ) (f : H → Bool → H × Shape (Letter R))
    (u v : H) (s t : State R) :
    Positive (Edge a p (compile f)) (root u,s) (root v,t) ↔
      ∃ w, w ≠ [] ∧ BlockPath f u w v ∧ Trace (State.Step a p) s w t :=
  compiled_positive_iff _ _ _ _ _ _

theorem state_walk_iff (a : R) (p : ℕ) (f : H → Bool → H × Shape (Letter R))
    (u v : H) (s t : State R) :
    Walk (Edge a p (compile f)) (root u,s) (root v,t) ↔
      ∃ w, BlockPath f u w v ∧ Trace (State.Step a p) s w t :=
  compiled_walk_iff _ _ _ _ _ _

/-- Recover the actual emitted word of a finite physical path between
two roots, shared by the control, full state and core state traces. -/
theorem of_emits {x : ℕ → Vertex H × State R} {h q : H}
    (em : PhysicalBudgets.Emits a p (compile f) x w)
    (first : (x 0).1 = root h) (last : (x w.length).1 = root q) :
    BlockPath f h w q ∧ Trace (State.Step a p) (x 0).2 w (x w.length).2 ∧
    Trace (Core.Step a p (x 0).2.B) (x 0).2.core w (x w.length).2.core := by
  obtain ⟨ctl,full,core,_⟩ := em.traces
  rw [first,last] at ctl
  exact ⟨(drives_iff _ _ _ _).mp ctl,full,core⟩

end Physical

end SLC.ControlWords
