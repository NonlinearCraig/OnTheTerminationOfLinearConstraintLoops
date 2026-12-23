import SLC.DirectRows
import SLC.ControlWords

/-!
Adapted from the project's research/lean54-extra/Extra/FalsePath.lean.

# Counting the edges of the four-clock graph in Example 5

The existing block compiler proves reachability. Here we retain the length of the
walk, including all private vertices, and keep the endpoints fixed when adding
the two budgets and the integer edge indicators.
-/

namespace SLC.Example5

open SLC.Numeric SLC.Blocks

variable {X V H : Type} {R : X → X → Prop} {x y z : X} {n m : ℕ}

/-- The third and fourth arguments are the endpoints, and the second counts edges. -/
inductive Timed (R : X → X → Prop) : ℕ → X → X → Prop where
  | nil (a : X) : Timed R 0 a a
  | cons {n : ℕ} {a b c : X} : R a b → Timed R n b c → Timed R (n+1) a c

theorem Timed.append (first : Timed R n x y) (second : Timed R m y z) :
    Timed R (n+m) x z := by
  induction first with
  | nil => simpa using second
  | cons h _ ih =>
    rw [Nat.succ_add]
    exact .cons h (ih second)

theorem Timed.map {Y : Type} {T : Y → Y → Prop} (g : X → Y)
    (f : ∀ a b, R a b → T (g a) (g b)) (p : Timed R n x y) : Timed T n (g x) (g y) := by
  induction p with
  | nil => exact .nil _
  | cons h _ ih => exact .cons (f _ _ h) ih

theorem Timed.path (p : Timed R n x y) :
    ∃ w : ℕ → X, w 0 = x ∧ w n = y ∧ ∀ j < n, R (w j) (w (j+1)) := by
  induction p with
  | nil a => exact ⟨fun _ => a, rfl, rfl, by simp⟩
  | @cons k a b c h _ ih =>
    obtain ⟨w,h0,hk,hs⟩ := ih
    refine ⟨fun j => Nat.casesOn (motive := fun _ => X) j a w, rfl, hk, ?_⟩
    rintro (_|j) hj
    · change R a (w 0)
      rwa [h0]
    · exact hs _ (Nat.lt_of_succ_lt_succ hj)

private theorem expand {f : V → Bool → V × Offset} {v w : V} {l : List Offset} {s t : State}
    (drive : ControlWords.Drives f v l w) (tr : Trace Numeric.Step s l t) :
    Timed (Numeric.Edge f) l.length (v,s) (w,t) := by
  induction l generalizing v s with
  | nil =>
    change v = w at drive
    change s = t at tr
    subst w t
    exact .nil _
  | cons a l ih =>
    obtain ⟨u,⟨b,eq⟩,tail⟩ := drive
    obtain ⟨r,e,rest⟩ := tr
    exact .cons ⟨b,congrArg Prod.fst eq,by rw [eq]; exact e⟩ (ih tail rest)

theorem of_word (f : H → Bool → H × Shape Offset) (q : H) (b : Bool) (k : ℕ)
    {s t : State} (h : Trace Numeric.Step s (word (f q b).2 k) t) :
    Timed (Numeric.Edge (compile f)) (word (f q b).2 k).length
      (root q,s) (root (f q b).1,t) := by
  apply expand _ h
  apply (ControlWords.drives_iff _ _ _ _).mpr
  have ctl : ControlWords.BlockPath f q (word (f q b).2 k ++ []) (f q b).1 :=
    .cons b k (.nil _)
  simpa using ctl

end SLC.Example5
