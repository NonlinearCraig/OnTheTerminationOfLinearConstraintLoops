import SLC.BlockWords
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

/-!
Finite binary control implementing each of the three word shapes.

Internal vertices record the source label and the chosen branch. This
keeps the initialization chain and each slot private. A slot has a
compulsory first edge, a repetition vertex with two choices, and three
tail edges. All other internal choices have identical outcomes.
-/

namespace SLC.Blocks

open SLC.Budgets (Walk)

variable {H O X V : Type}

inductive Stage
  | second | third | fourth | fifth | sixth | seventh | eighth | loop
  deriving DecidableEq, Fintype

inductive Vertex (H : Type)
  | root (h : H)
  | inside (h : H) (b : Bool) (s : Stage)
  deriving DecidableEq, Fintype

abbrev root (h : H) := Vertex.root h

def Edge (R : X → O → X → Prop) (g : V → Bool → V × O) (x y : V × X) : Prop :=
  ∃ b, (g x.1 b).1 = y.1 ∧ R x.2 (g x.1 b).2 y.2

private def enter (h : H) (b : Bool) (q : H) : Shape O → Vertex H × O
  | .single a => (root q, a)
  | .init a .. => (.inside h b .second, a)
  | .slot a .. => (.inside h b .loop, a)

/-- The last three initialization positions are reused as tail indices.
Unused positions have a default letter. They are unreachable from roots. -/
private def letter : Shape O → Stage → O
  | .single a, _ => a
  | .init _ a b c d e f g, s =>
    match s with
    | .second => a
    | .third => b
    | .fourth => c
    | .fifth => d
    | .sixth => e
    | .seventh => f
    | .eighth => g
    | .loop => a
  | .slot _ body x y z, s =>
    match s with
    | .sixth => x
    | .seventh => y
    | .eighth => z
    | _ => body

private def advance (h : H) (b : Bool) (q : H) (a : Stage → O) :
    Stage → Bool → Vertex H × O
  | .second, _ => (.inside h b .third, a .second)
  | .third, _ => (.inside h b .fourth, a .third)
  | .fourth, _ => (.inside h b .fifth, a .fourth)
  | .fifth, _ => (.inside h b .sixth, a .fifth)
  | .sixth, _ => (.inside h b .seventh, a .sixth)
  | .seventh, _ => (.inside h b .eighth, a .seventh)
  | .eighth, _ => (root q, a .eighth)
  | .loop, true => (.inside h b .loop, a .loop)
  | .loop, false => (.inside h b .seventh, a .sixth)

def compile (f : H → Bool → H × Shape O) : Vertex H → Bool → Vertex H × O
  | .root h, b => enter h b (f h b).1 (f h b).2
  | .inside h b s, c => advance h b (f h b).1 (letter (f h b).2) s c

private def Drives (g : V → Bool → V × O) : V → List O → V → Prop
  | v, [], w => v = w
  | v, a::as, w => ∃ b, (g v b).2 = a ∧ Drives g (g v b).1 as w

private lemma drive_trace {g : V → Bool → V × O} {R : X → O → X → Prop}
    {v w : V} {x y : X} {as : List O}
    (ctl : Drives g v as w) (tr : Trace R x as y) :
    Walk (Edge R g) (v,x) (w,y) := by
  induction as generalizing v x with
  | nil =>
    change v = w at ctl
    change x = y at tr
    subst w y
    exact .nil _
  | cons a as ih =>
    obtain ⟨b, eq, rest⟩ := ctl
    obtain ⟨z, step, tail⟩ := tr
    rw [← eq] at step
    exact .cons ⟨b, rfl, step⟩ (ih rest tail)

private lemma drives_word (f : H → Bool → H × Shape O) (h : H) (b : Bool) (k : Nat) :
    Drives (compile f) (root h) (word (f h b).2 k) (root (f h b).1) := by
  cases hs : (f h b).2 with
  | single a =>
    refine ⟨b, ?_, ?_⟩ <;> simp [compile, root, hs, enter, Drives]
  | init a c d e i j l m =>
    refine ⟨b, ?_, ?_⟩ <;> simp [compile, root, hs, enter, Drives, advance, letter]
  | slot a body x y z =>
    refine ⟨b, ?_, ?_⟩
    · simp [compile, hs, enter]
    simp only [root, compile, hs, enter]
    induction k with
    | zero =>
      refine ⟨false, ?_, ?_⟩ <;> simp [compile, hs, Drives, advance, letter]
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      refine ⟨true, ?_, ?_⟩ <;> simp [compile, hs, advance, letter, ih]

private lemma append {A : Type} {R : A → A → Prop} {x y z : A}
    (p : Walk R x y) (q : Walk R y z) : Walk R x z := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

private theorem expand {f : H → Bool → H × Shape O} {R : X → O → X → Prop}
    {x y : H × X} (w : Walk (Block R f) x y) :
    Walk (Edge R (compile f)) (root x.1, x.2) (root y.1, y.2) := by
  induction w with
  | nil => exact .nil _
  | @cons x y z e _ ih =>
    obtain ⟨b,k,eq,tr⟩ := e
    have w := drive_trace (drives_word f x.1 b k) tr
    rw [eq] at w
    exact append w ih

/-- Remaining actions on reaching a private vertex. Only the repetition
vertex can still change the word length. -/
private def rest (a : Stage → O) : Stage → Nat → List O
  | .second, _ => [a .second, a .third, a .fourth, a .fifth, a .sixth, a .seventh, a .eighth]
  | .third, _ => [a .third, a .fourth, a .fifth, a .sixth, a .seventh, a .eighth]
  | .fourth, _ => [a .fourth, a .fifth, a .sixth, a .seventh, a .eighth]
  | .fifth, _ => [a .fifth, a .sixth, a .seventh, a .eighth]
  | .sixth, _ => [a .sixth, a .seventh, a .eighth]
  | .seventh, _ => [a .seventh, a .eighth]
  | .eighth, _ => [a .eighth]
  | .loop, k => List.replicate k (a .loop) ++ [a .sixth, a .seventh, a .eighth]

private def Suffix (R : X → O → X → Prop) (f : H → Bool → H × Shape O)
    (y : H × X) : Vertex H → X → Prop
  | .root h, x => Walk (Block R f) (h,x) y
  | .inside h b s, x => ∃ k z,
      Trace R x (rest (letter (f h b).2) s k) z ∧ Walk (Block R f) ((f h b).1,z) y

private lemma pull {R : X → O → X → Prop} {f : H → Bool → H × Shape O}
    {v : Vertex H} {x z : X} {y : H × X} {c : Bool}
    (e : R x (compile f v c).2 z) (t : Suffix R f y (compile f v c).1 z) :
    Suffix R f y v x := by
  cases v with
  | root h =>
    cases hs : (f h c).2 with
    | single a =>
      simp only [compile, hs, enter, root, Suffix] at e t
      refine Walk.cons (y := ((f h c).1,z)) ⟨c, 0, rfl, ?_⟩ t
      change Trace R x (word (f h c).2 0) z
      rw [hs]
      exact ⟨z, e, rfl⟩
    | init a b d i j k l m =>
      simp only [compile, hs, enter, Suffix] at e t
      obtain ⟨_, w, tr, tail⟩ := t
      refine Walk.cons (y := ((f h c).1,w)) ⟨c, 0, rfl, ?_⟩ tail
      change Trace R x (word (f h c).2 0) w
      rw [hs]
      exact ⟨z, e, tr⟩
    | slot a body l m n =>
      simp only [compile, hs, enter, Suffix] at e t
      obtain ⟨k, w, tr, tail⟩ := t
      refine Walk.cons (y := ((f h c).1,w)) ⟨c, k, rfl, ?_⟩ tail
      change Trace R x (word (f h c).2 k) w
      rw [hs]
      exact ⟨z, e, tr⟩
  | inside h b s =>
    cases s with
    | eighth => exact ⟨0, z, ⟨z, e, rfl⟩, t⟩
    | loop =>
      cases c with
      | false =>
        obtain ⟨_, w, tr, tail⟩ := t
        exact ⟨0, w, ⟨z, e, tr⟩, tail⟩
      | true =>
        obtain ⟨k, w, tr, tail⟩ := t
        refine ⟨k+1, w, ?_, tail⟩
        rw [rest, List.replicate_succ, List.cons_append]
        exact ⟨z, e, tr⟩
    | _ =>
      obtain ⟨_, w, tr, tail⟩ := t
      exact ⟨0, w, ⟨z, e, tr⟩, tail⟩

private lemma contract {R : X → O → X → Prop} {f : H → Bool → H × Shape O}
    {x y : Vertex H × X} (w : Walk (Edge R (compile f)) x y) {q : H} (hy : y.1 = root q) :
    Suffix R f (q,y.2) x.1 x.2 := by
  induction w with
  | nil => rw [hy]; exact Walk.nil _
  | @cons x z y step _ ih =>
    obtain ⟨b,hb,e⟩ := step
    apply pull (c := b) e
    rw [hb]
    exact ih hy

/-- The graph compiler preserves and reflects reachability, including
the full numerical endpoint. This theorem has no assumption on R. -/
theorem walk_iff (R : X → O → X → Prop) (f : H → Bool → H × Shape O)
    (h q : H) (x y : X) :
    Walk (Edge R (compile f)) (root h,x) (root q,y) ↔ Walk (Block R f) (h,x) (q,y) :=
  ⟨fun w => contract w rfl, fun w => expand w⟩

end SLC.Blocks
