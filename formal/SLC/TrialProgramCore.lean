import SLC.Machine
import SLC.Pulses
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Fin

/-!
# Growing register operations during a trial

The program counter and clocks are separate. A raw counter changes only on
the very first edge of a growing operation. Its complement may change at
every edge. The code inequality is evaluated at every source, with negative
sign only on the first edge claiming that the transfer has finished.
-/

namespace SLC.TrialProgram

open Machine (Cmd Effect Transfer Pair encode)
open Clocks (change)
open List (replicate)

/-- Three distinct scratch registers are reserved for the equal-length calls. -/
inductive Cell (R : Type) where
  | reg (i : R)
  | alpha
  | c
  | scratch (i : Fin 3)
  deriving DecidableEq, Fintype

abbrev Store (R : Type) := Cell R → ℕ

inductive Op (R : Type) where
  | choose (i : R)
  | load
  | move (i : R)
  | claim
  | inc (i : R)
  | dec (i : R)
  | test (i : R)
  | down (j : Cell R)
  | leave (j : Cell R)
  | idle
  | bridge
  deriving Fintype

variable {R : Type} [DecidableEq R]

def cmd (o : Op R) (j : Cell R) : Cmd :=
  match o with
  | .choose i => if j = .reg i ∨ j = .alpha then .inc else .idle
  | .load => if j = .c then .inc else .idle
  | .move i => if j = .reg i then .inc else if j = .c then .dec else .idle
  | .claim => if j = .c then .test else .idle
  | .inc i => if j = .reg i then .inc else .idle
  | .dec i => if j = .reg i then .dec else .idle
  | .test i => if j = .reg i then .test else .idle
  | .down k => if j = k then .dec else .idle
  | .leave k => if j = k then .test else .idle
  | .idle | .bridge => .idle

def sign : Op R → ℤ
  | .claim => -1
  | _ => 1

def ready (o : Op R) (x : Store R) : Prop :=
  match o with
  | .move _ => 0 < x .c
  | .claim => x .c = 0
  | .dec i => 0 < x (.reg i)
  | .test i => x (.reg i) = 0
  | .down j => 0 < x j
  | .leave j => x j = 0
  | _ => True

def next (o : Op R) (x : Store R) : Store R :=
  match o with
  | .choose i => Function.update (Function.update x (.reg i) (x (.reg i)+1)) .alpha (x .alpha+1)
  | .load => Function.update x .c (x .c+1)
  | .move i => Function.update (Function.update x (.reg i) (x (.reg i)+1)) .c (x .c-1)
  | .inc i => Function.update x (.reg i) (x (.reg i)+1)
  | .dec i => Function.update x (.reg i) (x (.reg i)-1)
  | .down j => Function.update x j (x j-1)
  | _ => x

def Guard (a : R) (p B : ℕ) (w : ℤ) (x : Store R) : Prop :=
  x .alpha ≤ B ∧ (x .c : ℤ) - x (.reg a) ≤ p * w

def Legal (a : R) (p B : ℕ) (o : Op R) (x : Store R) : Prop :=
  ready o x ∧ Guard a p B (sign o) x ∧ Guard a p B 1 (next o x)

theorem effect_next {o : Op R} {x : Store R} (h : ready o x) (j : Cell R) :
    Effect (cmd o j) (x j) (next o x j) := by
  cases o <;> simp only [cmd, next, ready, Function.update_apply] at h ⊢ <;>
    (try split_ifs) <;> simp only [Effect] <;> first | rfl | grind

theorem effects_iff (o : Op R) (x y : Store R) :
    (∀ j, Effect (cmd o j) (x j) (y j)) ↔ ready o x ∧ y = next o x := by
  refine ⟨fun h => ?_, ?_⟩
  · have ok : ready o x := by
      cases o with
      | move i => have := h .c; simp [cmd,Effect,ready] at *; omega
      | claim => exact (show x .c = 0 from (by simpa [cmd,Effect] using (h .c).1))
      | dec i => have := h (.reg i); simp [cmd,Effect,ready] at *; omega
      | test i => have he := h (.reg i); simp [cmd, Effect] at he; exact he.1
      | down j => have := h j; simp [cmd,Effect,ready] at *; omega
      | leave j => have he := h j; simp [cmd, Effect] at he; exact he.1
      | _ => trivial
    refine ⟨ok, ?_⟩
    funext j
    have h₁ := h j
    have h₂ := effect_next ok j
    cases e : cmd o j <;> simp only [e,Effect] at h₁ h₂ <;> omega
  · rintro ⟨h,rfl⟩
    exact effect_next h

/-- Both slots' raw counter words from `Machine.Transfer`. -/
def raw (n : ℕ) : Cmd → List ℤ
  | .inc => change n 1 0 ++ change (n+1) 0 0
  | .dec => change n (-1) 0 ++ change (n+1) 0 0
  | .test => replicate n 0 ++ replicate (n+1) 0
  | .idle => change n 0 0 ++ change (n+1) 0 0

private theorem after_first {c d : ℕ} {u : Cmd} (h : Effect u c d)
    {n : ℕ} (hn : 4 ≤ n) (k : ℕ) :
    (c : ℤ) + ((raw n u).take (k+1)).sum = d := by
  have ordinary (v : ℤ) : change n v 0 ++ change (n+1) 0 0 = v :: replicate (2*n) 0 := by
    have z (t : ℕ) : (0 : ℤ) :: replicate t 0 = replicate (t+1) 0 := (List.replicate_succ).symm
    have one : [(0:ℤ)] = replicate 1 0 := rfl
    simp only [change, Int.natCast_zero, one, List.replicate_append_replicate,
      List.cons_append, z]
    congr 2
    omega
  cases u with
  | inc | dec | idle =>
    simp only [raw,ordinary,List.take_succ_cons,List.sum_cons,List.take_replicate]
    simp [Effect] at h ⊢
    omega
  | test =>
    simp [raw,Effect] at h ⊢
    omega

/-- Signed inequality and the bound on alpha at the source of every
microstep. The first edge is part of the first growing slot. -/
def MicroGuards (a : R) (p B n : ℕ) (o : Op R) (x : Store R) : Prop :=
  ∀ t < n+(n+1),
    let z := fun j => (x j : ℤ) + ((raw n (cmd o j)).take t).sum
    z .alpha ≤ (B : ℤ) ∧ z .c - z (.reg a) ≤ (p : ℤ) * (if t = 0 then sign o else 1)

theorem guards_iff {a : R} {p B n : ℕ} {o : Op R} {x : Store R}
    (hn : 4 ≤ n) (ok : ready o x) :
    MicroGuards a p B n o x ↔ Guard a p B (sign o) x ∧ Guard a p B 1 (next o x) := by
  have hs (j : Cell R) (k : ℕ) := after_first (effect_next ok j) hn k
  constructor
  · intro h
    exact ⟨by simpa [Guard] using h 0 (by omega), by simpa [Guard,hs] using h 1 (by omega)⟩
  · rintro ⟨h₁,h₂⟩ (_|t) _
    · simpa [Guard] using h₁
    · simpa [Guard,hs] using h₂

/-- Exact slot lengths and capacity slack suffice to implement a legal
operation at the level of all counter/complement pairs. -/
theorem transfer_iff (a : R) (p B n : ℕ) (o : Op R) (x : Store R) (y : Cell R → Pair)
    (hn : 4 ≤ n) (hx : ∀ j, x j < n) :
    (MicroGuards a p B n o x ∧ ∀ j, Transfer n (n+1) (encode n (x j)) (y j) (cmd o j)) ↔
      Legal a p B o x ∧ y = fun j => encode (n+2) (next o x j) := by
  constructor
  · rintro ⟨g,t⟩
    have r (j) := (Machine.transfer_spec hn (hx j) _ _).mp (t j)
    obtain ⟨ok,e⟩ := (effects_iff o x (fun j => (y j).c.toNat)).mp (fun j => (r j).1)
    refine ⟨⟨ok,(guards_iff hn ok).mp g⟩,?_⟩
    funext j
    exact (r j).2.trans (congrArg (encode (n+2)) (congrFun e j))
  · rintro ⟨⟨ok,g⟩,rfl⟩
    refine ⟨(guards_iff hn ok).mpr g,fun j => ?_⟩
    rw [Machine.transfer_spec hn (hx j)]
    simpa only [encode,Int.toNat_natCast,and_true] using effect_next ok j

end SLC.TrialProgram
