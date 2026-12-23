import SLC.Paper.StackCodeTape
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option

/-!
# A finite single-tape implementation of a synchronous local rule

At each sweep the machine reads its control and the first column of a
nonempty word. The selected local rule uses three neighboring columns.
The output is shifted one square to the right, so a read never destroys
an unread column. A new final column allows counters to grow by one.
The return scan stops at the blank left behind by the first move.
-/

namespace SLC.Sweep
open StackCode

abbrev Local (A : Type) := A → A → A → A
abbrev Rule (A L : Type) := L → A → L × Local A
abbrev Control (A L : Type) := L ⊕ (L × Local A × A × A) ⊕ (L × Local A × A) ⊕ L
abbrev Board (A L : Type) := Tape (Option A) (Control A L)

variable {A L : Type} (z o : A) (r : Rule A L) (O : L → Prop)

def scan (q : L) (f : Local A) (a b : A) : Control A L := .inr (.inl (q,f,a,b))
def last (q : L) (f : Local A) (a : A) : Control A L := .inr (.inr (.inl (q,f,a)))
def back (q : L) : Control A L := .inr (.inr (.inr q))

def machine : Program (Option A) (Control A L)
  | .inl q, some x => (scan (r q x).1 (r q x).2 o x,none,.right)
  | .inl q, none => (.inl q,none,.stay)
  | .inr (.inl (q,f,a,b)), some c => (scan q f b c,some (f a b c),.right)
  | .inr (.inl (q,f,a,b)), none => (last q f b,some (f a b z),.right)
  | .inr (.inr (.inl (q,f,b))), _ => (back q,some (f b z z),.left)
  | .inr (.inr (.inr q)), some c => (back q,some c,.left)
  | .inr (.inr (.inr q)), none => (.inl q,none,.right)

def light : Control A L → Prop
  | .inl q => O q
  | .inr _ => False

def move : Board A L → Board A L := advance none (machine z o r)

def showWord (pad : List (Option A)) (q : Control A L) (w : List A) : Board A L :=
  ⟨pad,q,(w.map some).headD none,(w.map some).tail⟩

def update (f : Local A) (a b : A) : List A → List A
  | [] => [f a b z,f b z z]
  | c::cs => f a b c :: update f b c cs

/-- Start in a non-emitting control and reach a specified configuration.
The destination is excluded from the silence requirement. -/
inductive Quiet : Board A L → Board A L → Prop where
  | done (x) : Quiet x x
  | more {x y : Board A L} : ¬ light O x.state → Quiet (move z o r x) y → Quiet x y

theorem Quiet.duration {x y : Board A L} (h : Quiet z o r O x y) :
    ∃ n : ℕ, (move z o r)^[n] x = y ∧
      ∀ i < n, ¬ light O ((move z o r)^[i] x).state := by
  induction h with
  | done x => exact ⟨0,rfl,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | more silent _ ih =>
    obtain ⟨n,e,p⟩ := ih
    refine ⟨n+1,by rw [Function.iterate_succ_apply,e],?_⟩
    rintro (_|i) hi
    · exact silent
    · rw [Function.iterate_succ_apply]
      exact p i (Nat.lt_of_succ_lt_succ hi)

variable (pad : List (Option A)) (q : L)

theorem rewind (l : List A) (c : A) (rs : List A) :
    Quiet z o r O ⟨l.map some ++ none::pad,back q,some c,rs.map some⟩
      (showWord (none::pad) (.inl q) (l.reverse ++ c::rs)) := by
  induction l generalizing c rs with
  | nil =>
    refine .more (fun h => False.elim h) ?_
    refine .more (fun h => False.elim h) ?_
    exact .done _
  | cons a l ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    exact .more (fun h => False.elim h) (ih a (c::rs))

theorem sweep (f : Local A) (a b : A) (l rs : List A) :
    Quiet z o r O (showWord (l.map some ++ none::pad) (scan q f a b) rs)
      (showWord (none::pad) (.inl q) (l.reverse ++ update z f a b rs)) := by
  induction rs generalizing a b l with
  | nil =>
    refine .more (fun h => False.elim h) ?_
    refine .more (fun h => False.elim h) ?_
    exact rewind z o r O pad q l (f a b z) [f b z z]
  | cons c cs ih =>
    have h := ih b c (f a b c::l)
    rw [List.reverse_cons,List.append_assoc,List.singleton_append] at h
    exact .more (fun h => False.elim h) h

theorem cycle (a : A) (rs : List A) :
    Quiet z o r O (move z o r (showWord pad (.inl q) (a::rs)))
      (showWord (none::pad) (.inl (r q a).1) (update z (r q a).2 o a rs)) :=
  sweep z o r O pad (r q a).1 (r q a).2 o a [] rs

end SLC.Sweep
