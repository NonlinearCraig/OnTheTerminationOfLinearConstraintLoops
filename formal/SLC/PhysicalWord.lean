import SLC.Physical
import SLC.TrialClock
import SLC.CountPulse
import SLC.Control

/-! Synchronized finite words. The clock, counter, sign and pulse
projections of each instruction share the same number of edges. -/
namespace SLC.Physical

open SLC.TrialProgram (Cell)
open SLC.Machine (Pair)
open SLC.TrialClock (Mode)
open SLC.Blocks
open SLC.Phases (Phase)
open SLC.CountPulse (Act)
open SLC.Budgets (Mark)
open List (replicate)

variable {R : Type}

structure Pattern (R : Type) where
  d : Cell R → Bool → Bool → Pair
  sign : ℤ
  tick : ℤ

def Pattern.letter (f : Pattern R) (o : Numeric.Offset) (first last : Bool) : Letter R :=
  ⟨o,fun j => f.d j first last, if first then f.sign else 1, f.tick, .other⟩

def decorate (f : Pattern R) : Shape Numeric.Offset → Shape (Letter R)
  | .slot a b c d e => .slot (f.letter a true false) (f.letter b false false)
     (f.letter c false false) (f.letter d false false) (f.letter e false true)
  | _ => .single (wait R .other 0)

def shape (m : Mode) (p : Phase) (f : Pattern R) :=
  decorate f (Control.mapped p (TrialClock.shape m))

def strip (m : Mode) (p : Phase) (f : Pattern R) (r : ℕ) := word (shape m p f) r

def row (r : ℕ) (a b c : ℤ) : List ℤ := a :: (replicate r b ++ [b,b,c])

def Pattern.c (f : Pattern R) (j : Cell R) (r : ℕ) :=
  row r (f.d j true false).c (f.d j false false).c (f.d j false true).c

def Pattern.r (f : Pattern R) (j : Cell R) (k : ℕ) :=
  row k (f.d j true false).r (f.d j false false).r (f.d j false true).r

theorem strip_timer (m : Mode) (p : Phase) (f : Pattern R) (r : ℕ) :
    (strip m p f r).map Letter.timer = TrialClock.slot m p r := by
  cases m <;> simp [strip, shape, TrialClock.slot, TrialClock.shape, TrialClock.pattern,
    Control.mapped, decorate, word, Pattern.letter]

theorem strip_length (m : Mode) (p : Phase) (f : Pattern R) (r : ℕ) :
    (strip m p f r).length = r+4 := by
  rw [← List.length_map (f := Letter.timer), strip_timer, TrialClock.slot_length]

theorem strip_data (m : Mode) (p : Phase) (f : Pattern R) (j : Cell R) (r : ℕ) :
    (strip m p f r).map (fun e => (e.delta j).c) = f.c j r ∧
    (strip m p f r).map (fun e => (e.delta j).r) = f.r j r := by
  cases m <;> simp [strip, shape, TrialClock.shape, TrialClock.pattern, Control.mapped, decorate,
    word, Pattern.letter, Pattern.c, Pattern.r, row]

theorem strip_sign (m : Mode) (p : Phase) (f : Pattern R) (r : ℕ) :
    (strip m p f r).map Letter.sign = f.sign :: replicate (r+3) 1 := by
  have h : replicate (r+3) (1:ℤ) = replicate r 1 ++ [1,1,1] :=
    (List.replicate_append_replicate (a := (1:ℤ)) (n := r) (m := 3)).symm
  cases m <;> simp [strip,shape,TrialClock.shape,TrialClock.pattern,Control.mapped,
    decorate,word,Pattern.letter,h]

theorem strip_other (m : Mode) (p : Phase) (f : Pattern R) (r : ℕ) :
    ∀ e ∈ strip m p f r, e.mark = .other ∧ e.tick = f.tick := by
  cases m <;> simp [strip,shape,TrialClock.shape,TrialClock.pattern,Control.mapped,
    decorate,word,Pattern.letter] <;> grind

theorem strip_ticks (m : Mode) (p : Phase) (f : Pattern R) (r : ℕ) :
    (strip m p f r).map Letter.tick = replicate (r+4) f.tick := by
  rw [← strip_length m p f r]
  exact List.map_eq_replicate_iff.mpr (fun e he => (strip_other m p f r e he).2)

section Grow

variable [DecidableEq R]

def grow (o : TrialProgram.Op R) (second : Bool) : Pattern R :=
  ⟨fun j => Control.delta
    (if second then .second (TrialProgram.cmd o j) else .first (TrialProgram.cmd o j)),
    if second then 1 else TrialProgram.sign o, 0⟩

theorem grow_data (o : TrialProgram.Op R) (j : Cell R) (b : Bool) (r : ℕ) :
    let op := if b then Control.Op.second (TrialProgram.cmd o j)
      else Control.Op.first (TrialProgram.cmd o j)
    (grow o b).c j r = Control.cWord (r+4) op ∧
    (grow o b).r j r = Control.rWord (r+4) op :=
  Control.delta_word r _

end Grow

def delta (a : Act) (j : Cell R) (second first : Bool) : Pair :=
  let d : ℤ := if first && !second then 1 else 0
  let s : ℤ := if second then 1 else -1
  match j with
  | .scratch i =>
    match a with
    | .inc k => if i = k then ⟨d,-d⟩ else ⟨0,0⟩
    | .dec k => if i = k then ⟨-d,d⟩ else ⟨0,0⟩
    | .empty k => if i = k then ⟨0,s⟩ else ⟨0,0⟩
    | .full k => if i = k then ⟨s,0⟩ else ⟨0,0⟩
    | .idle => ⟨0,0⟩
  | _ => ⟨0,0⟩

def pulse (a : Act) (second : Bool) (tick : ℤ) : Pattern R :=
  ⟨fun j first _ => delta a j second first,1,tick⟩

def finish (drain : Bool) : Pattern R :=
  ⟨fun _ _ _ => ⟨0, if drain then -1 else 0⟩,1,0⟩

def warm (R : Type) : Shape Numeric.Offset → Shape (Letter R)
  | .init a b c d e f g h =>
    let plain : Numeric.Offset → Letter R := fun o => ⟨o,fun _ => ⟨0,0⟩,1,0,.other⟩
    .init ⟨a,fun _ => ⟨0,4⟩,1,0,.P⟩ (plain b) (plain c) (plain d)
      (plain e) (plain f) (plain g) (plain h)
  | _ => .single (wait R .P 0)

end SLC.Physical
