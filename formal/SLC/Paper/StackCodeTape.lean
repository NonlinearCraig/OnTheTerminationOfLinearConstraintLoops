import SLC.Paper.StackCode

/-!
# One-tape machines on the two stacks of Lemma 46

A tape is represented by two lists of symbols nearest first, the scanned
symbol and the current control. Missing cells on either side are blank.
The rule table always reads exactly three padded digits.
-/

namespace SLC.StackCode

variable {m B : ℕ} {α σ : Type}

def digit (m n : ℕ) : Digit m := ⟨n % (m+1),Nat.mod_lt _ (Nat.succ_pos _)⟩

theorem digit_val (a : Digit m) : digit m a.val = a :=
  Fin.ext (Nat.mod_eq_of_lt a.isLt)

abbrev Rule (m : ℕ) := Digit m → Digit m → Digit m → Move m

def lookup (m B : ℕ) (R : Rule m) : Table m B :=
  fun a b => R (digit m a.val) (digit m (b.val / B)) (digit m (b.val % B))

theorem lookup_eq (hb : m+1 < B) (R : Rule m) (s t : Stack m) :
    lookup m B R (index hb 1 s) (index hb 2 t) =
      R (top s) (top t) (top t.tail) := by
  have eq : word B 2 t = (top t.tail).val + B * (top t).val := by
    simp [word,Nat.mul_comm,Nat.add_comm]
  have l := (top t.tail).isLt.trans hb
  have w : word B 1 s = (top s).val := by simp [word]
  simp only [lookup,index,w,eq,Nat.add_mul_div_left _ _ (show 0 < B by omega),
    Nat.div_eq_of_lt l,zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt l,digit_val]

inductive Direction where
  | left | right | stay

structure Tape (α σ : Type) where
  left : List α
  state : σ
  head : α
  right : List α

abbrev Program (α σ : Type) := σ → α → σ × α × Direction

def advance (blank : α) (p : Program α σ) (t : Tape α σ) : Tape α σ :=
  let (q,a,d) := p t.state t.head
  match d with
  | .left => ⟨t.left.tail,q,t.left.headD blank,a::t.right⟩
  | .right => ⟨a::t.left,q,t.right.headD blank,t.right.tail⟩
  | .stay => ⟨t.left,q,a,t.right⟩

/-- The state decoder is applied only to the marked head. -/
structure Codec (m : ℕ) (α σ : Type) where
  blank : α
  plain : α → Digit m
  mark : σ → α → Digit m
  read : Digit m → α
  control : Digit m → σ
  empty : read 0 = blank
  plain_ok : ∀ a, read (plain a) = a
  mark_ok : ∀ q a, read (mark q a) = a
  control_ok : ∀ q a, control (mark q a) = q

namespace Codec

variable (e : Codec m α σ) (p : Program α σ)

def encodeTape (t : Tape α σ) : Stack m × Stack m :=
  (t.left.map e.plain,e.mark t.state t.head :: t.right.map e.plain)

def rule : Rule m := fun l c r =>
  let (q,a,d) := p (e.control c) (e.read c)
  match d with
  | .left => .left (e.plain a) (e.mark q (e.read l))
  | .right => .right (e.plain a) (e.mark q (e.read r))
  | .stay => .stay (e.mark q a)

def table (B : ℕ) : Table m B := lookup m B (rule e p)

theorem read_top (s : List α) : e.read (top (s.map e.plain)) = s.headD e.blank := by
  cases s <;> simp [top,e.empty,e.plain_ok,List.headD]

theorem step_stacks (hb : m+1 < B) (t : Tape α σ) :
    next hb (table e p B) (encodeTape e t).1 (encodeTape e t).2 =
      encodeTape e (advance e.blank p t) := by
  rw [next,table,lookup_eq hb]
  rcases h : p t.state t.head with ⟨q,a,d⟩
  have read (a : α) (s : List α) (q : σ) :
      top (e.mark q a :: s.map e.plain) = e.mark q a := rfl
  simp only [encodeTape,rule,read,e.mark_ok,e.control_ok,h,List.tail_cons,
    e.read_top,advance]
  cases d <;> simp [move]

theorem iter_stacks (hb : m+1 < B) (t : Tape α σ) (j : ℕ) :
    (fun s => next hb (table e p B) s.1 s.2)^[j] (encodeTape e t) =
      encodeTape e ((advance e.blank p)^[j] t) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,Function.iterate_succ_apply']
    exact step_stacks _ _ _ _

def point (B : ℕ) (t : Tape α σ) : ℚ × ℚ :=
  (code B (encodeTape e t).1,code B (encodeTape e t).2)

theorem simulation (hb : m+1 < B) (t : Tape α σ) (j : ℕ) :
    (fun s => step m B (table e p B) s.1 s.2)^[j] (point e B t) =
      point e B ((advance e.blank p)^[j] t) := by
  unfold point
  rw [iterate_code hb,e.iter_stacks p hb]

/-- A single threshold and a single strictly positive gap work for all
tapes and times, without any halting assumption. -/
theorem gap (hb : m + 1 < B) {k : ℕ} (hk : 1 ≤ k) (km : k ≤ m) (out : σ → Prop)
    (marks : ∀ q a, out q ↔ k ≤ (e.mark q a).val) :
    0 < tau m B k ∧ tau m B k < 1 ∧ 0 < margin m B k ∧
    ∀ (t : Tape α σ) (j : ℕ),
      let y := (fun s => step m B (table e p B) s.1 s.2)^[j] (point e B t)
      let q := ((advance e.blank p)^[j] t).state
      (out q → margin m B k ≤ y.2 - tau m B k) ∧
      (¬out q → y.2 - tau m B k ≤ -margin m B k) := by
  refine ⟨(probability hb hk km).1,(probability hb hk km).2,(separation hb k).1,?_⟩
  intro t j
  rw [simulation e p hb]
  let t' := (advance e.blank p)^[j] t
  obtain ⟨yes,no⟩ := threshold hb k (encodeTape e t').2
  exact ⟨fun h => yes ((marks _ t'.head).mp h),
    fun h => no (lt_of_not_ge fun le => h ((marks _ t'.head).mpr le))⟩

end Codec
end SLC.StackCode
