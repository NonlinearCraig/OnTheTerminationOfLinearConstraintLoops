import SLC.TrialProgramCore
import SLC.UniversalPrefix

/-!
# The finite, binary control of one growing trial

The labels and their outgoing operations do not mention the parameter, the
bound on inputs, the chosen input or the length of a computation prefix.
The list on a completed run records the operations actually executed.
-/

namespace SLC.TrialProgram

open Register (Instr)
open Universal (advance Steps valid pairInput)

variable {R L : Type} {n : ℕ}

structure Program (R L : Type) (n : ℕ) where
  M : L → Instr R L
  pc : L
  a : R
  f : R
  distinct : a ≠ f
  order : Fin n ≃ Cell R

inductive Label (L : Type) (n : ℕ) where
  | selectE
  | selectD
  | transfer
  | sim (q : L)
  | exec (q : L)
  | clear (i : Fin n)
  | bridge
  | stop
  deriving Fintype

def clearAt (k : ℕ) (hk : k ≤ n) : Label L n :=
  match k with
  | 0 => .bridge
  | j+1 => .clear ⟨j,hk⟩

inductive Inst : Instr R L → Op R → L → Prop
  | inc {i q} : Inst (.inc i q) (.inc i) q
  | zero {i z q} : Inst (.branch i z q) (.test i) z
  | pos {i z q} : Inst (.branch i z q) (.dec i) q

inductive Arc (P : Program R L n) : Label L n → Op R → Label L n → Prop
  | moreE : Arc P .selectE (.choose P.f) .selectE
  | endE : Arc P .selectE .idle .selectD
  | moreD : Arc P .selectD .load .selectD
  | endD : Arc P .selectD .idle .transfer
  | move : Arc P .transfer (.move P.a) .transfer
  | claim : Arc P .transfer .claim (.sim P.pc)
  | exit {q} : Arc P (.sim q) .idle (clearAt n le_rfl)
  | enter {q} : P.M q ≠ .halt → Arc P (.sim q) .idle (.exec q)
  | execute {q o q'} : Inst (P.M q) o q' → Arc P (.exec q) o (.sim q')
  | down {i} : Arc P (.clear i) (.down (P.order i)) (.clear i)
  | leave {i} : Arc P (.clear i) (.leave (P.order i)) (clearAt i.val i.isLt.le)
  | bridge : Arc P .bridge .bridge .stop

/-- The finite lookup table has two positions per label. An unavailable
branch denotes no outgoing operation. -/
def branch (P : Program R L n) (v : Label L n) (b : Bool) : Option (Op R × Label L n) :=
  match v with
  | .selectE => if b then some (.choose P.f,.selectE) else some (.idle,.selectD)
  | .selectD => if b then some (.load,.selectD) else some (.idle,.transfer)
  | .transfer => if b then some (.move P.a,.transfer) else some (.claim,.sim P.pc)
  | .sim q =>
    if b then match P.M q with
      | .halt => none
      | _ => some (.idle,.exec q)
    else some (.idle,clearAt n le_rfl)
  | .exec q =>
    match P.M q with
    | .halt => none
    | .inc i t => some (.inc i,.sim t)
    | .branch i z t => if b then some (.dec i,.sim t) else some (.test i,.sim z)
  | .clear i => if b then some (.down (P.order i),.clear i)
    else some (.leave (P.order i),clearAt i.val i.isLt.le)
  | .bridge => some (.bridge,.stop)
  | .stop => none

variable {P : Program R L n} {v u : Label L n} {o : Op R}

theorem arc_iff : Arc P v o u ↔ ∃ b, branch P v b = some (o,u) := by
  constructor
  · intro h
    cases h with
    | @enter q hn =>
      refine ⟨true,?_⟩
      cases he : P.M q <;> first | contradiction | simp [branch,he]
    | @execute q o l h =>
      cases he : P.M q <;> rw [he] at h <;> cases h
      · exact ⟨false, by simp [branch,he]⟩
      · exact ⟨false, by simp [branch,he]⟩
      · exact ⟨true, by simp [branch,he]⟩
    | _ => first | exact ⟨true,rfl⟩ | exact ⟨false,rfl⟩
  · rintro ⟨b,h⟩
    cases v with
    | sim q =>
      cases b
      · cases h; exact .exit
      · cases he : P.M q <;> simp [branch,he] at h
        all_goals obtain ⟨rfl,rfl⟩ := h; exact .enter (by rw [he]; nofun)
    | exec q =>
      cases he : P.M q <;> cases b <;> simp [branch,he] at h
      all_goals
        obtain ⟨rfl,rfl⟩ := h
        apply Arc.execute
        rw [he]
        constructor
    | _ => cases b <;> cases h <;> constructor

/-- The four counters below are observations of a word. They do not
extend the register set or the finite control. -/
structure Stats where
  e : ℕ
  d : ℕ
  t : ℕ
  s : ℕ
  deriving DecidableEq

def note (o : Op R) (b : Stats) : Stats :=
  match o with
  | .choose _ => {b with e := b.e+1}
  | .load => {b with d := b.d+1}
  | .inc _ | .dec _ | .test _ => {b with t := b.t+1}
  | .down _ => {b with s := b.s+1}
  | _ => b

def stats : List (Op R) → Stats
  | [] => ⟨0,0,0,0⟩
  | o :: w => note o (stats w)

variable [DecidableEq R] {p B : ℕ} {x y : Store R} {w : List (Op R)}

inductive Run (P : Program R L n) (p B : ℕ) :
    Label L n → Store R → List (Op R) → Store R → Prop
  | done {x : Store R} : Run P p B .stop x [] x
  | more {v u : Label L n} {o : Op R} {x : Store R} {w : List (Op R)} {y : Store R} :
      Arc P v o u → Legal P.a p B o x →
      Run P p B u (next o x) w y → Run P p B v x (o::w) y

/-- The capacity at the start of each pair leaves room for a genuine
increment. Every actual operation admits the two prescribed slots. -/
inductive Slots (P : Program R L n) (p B : ℕ) :
    ℕ → Label L n → Store R → List (Op R) → Store R → Prop
  | done {j : ℕ} {x : Store R} : Slots P p B j .stop x [] x
  | more {v u : Label L n} {o : Op R} {x : Store R} {w : List (Op R)} {y : Store R} {j : ℕ} :
      Arc P v o u → MicroGuards P.a p B (4+2*j) o x →
      (∀ i, Machine.Transfer (4+2*j) (4+2*j+1) (Machine.encode (4+2*j) (x i))
        (Machine.encode (4+2*j+2) (next o x i)) (cmd o i)) →
      Slots P p B (j+1) u (next o x) w y → Slots P p B j v x (o::w) y

theorem slots_iff (j : ℕ) (hx : ∀ i, x i ≤ j) :
    Slots P p B j v x w y ↔ Run P p B v x w y := by
  have small (z : Store R) (k : ℕ) (a : Op R) (bound : ∀ i, z i ≤ k) (ok : ready a z) :
      ∀ i, next a z i ≤ k+1 :=
    fun i => (Machine.Effect.bound (effect_next ok i)).trans (Nat.succ_le_succ (bound i))
  constructor
  · intro path
    induction path with
    | done => exact .done
    | @more v u o x w y j arc guard transfer _ ih =>
      have spec := (transfer_iff P.a p B (4+2*j) o x _
        (by omega) (fun i => by have := hx i; omega)).mp ⟨guard,transfer⟩
      exact .more arc spec.1 (ih (small x j o hx spec.1.1))
  · intro path
    induction path generalizing j with
    | done => exact .done
    | @more v u o x w y arc legal _ ih =>
      have spec := (transfer_iff P.a p B (4+2*j) o x _
        (by omega) (fun i => by have := hx i; omega)).mpr ⟨legal,rfl⟩
      exact .more arc spec.1 spec.2 (ih (j+1) (small x j o hx legal.1))

end SLC.TrialProgram
