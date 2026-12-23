import SLC.Paper.TilingPromise
import SLC.Paper.TimedRowsSize

/-!
# Finite integer rows for the tiling reduction

A row stores the coefficients on both states, its offset, and a proved
upper bound on their magnitudes. Appending lists conjoins constraints.
-/

namespace SLC.Tiling

open SLC.TimedRows

abbrev Col (b : ℕ) := Fin 14 ⊕ Fin b ⊕ Fin b

variable {b : ℕ}

def pack (x : State b) : Col b → ℤ
  | .inl i => ![x.t,x.clock.h,x.clock.p,x.clock.q,x.A,x.C,x.z,x.δ,
      x.row.a,x.row.f,x.row.l,x.col.a,x.col.f,x.col.l] i
  | .inr (.inl i) => x.u i
  | .inr (.inr i) => x.v i

def unpack (v : Col b → ℤ) : State b :=
  ⟨v (.inl 0),⟨v (.inl 1),v (.inl 2),v (.inl 3)⟩,
    v (.inl 4),v (.inl 5),v (.inl 6),v (.inl 7),
    ⟨v (.inl 8),v (.inl 9),v (.inl 10)⟩,⟨v (.inl 11),v (.inl 12),v (.inl 13)⟩,
    fun i => v (.inr (.inl i)),fun i => v (.inr (.inr i))⟩

@[simp] theorem unpack_pack (x : State b) : unpack (pack x) = x := rfl

@[simp] theorem pack_unpack (v : Col b → ℤ) : pack (unpack v) = v := by
  funext i
  rcases i with (j|j|j)
  · fin_cases j <;> rfl
  all_goals rfl

theorem col_count (b : ℕ) : Fintype.card (Col b) = 14 + 2*b := by
  simp [Col,two_mul]

/-- false is the source, true is the target. -/
def atSide (s : Bool) (x y : State b) := if s then y else x

def joined (x y : State b) (i : Bool × Col b) : ℤ := pack (atSide i.1 x y) i.2

structure Lin (b : ℕ) where
  form : Form (Bool × Col b)
  mag : ℕ
  bound : form.Small mag

namespace Lin

def cn (z : ℤ) : Lin b := ⟨Form.num z,z.natAbs,Form.small_num z⟩
def var (s : Bool) (i : Col b) : Lin b := ⟨Form.var (s,i),1,Form.small_var _⟩
def add (a c : Lin b) : Lin b := ⟨a.form.add c.form,a.mag+c.mag,a.bound.add c.bound⟩
def sub (a c : Lin b) : Lin b := ⟨a.form.sub c.form,a.mag+c.mag,a.bound.sub c.bound⟩
def mul (z : ℤ) (a : Lin b) : Lin b := ⟨Form.scale z a.form,z.natAbs*a.mag,a.bound.scale z⟩

def weighted (a : Fin b → ℤ) (s : Bool) (i : Fin b → Col b) (hi : Function.Injective i)
    (n : ℕ) (hn : ∀ j, (a j).natAbs ≤ n) : Lin b :=
  ⟨Form.weighted a (fun j => (s,i j)),n,Form.small_weighted hn
    (fun _ _ h => hi (congrArg Prod.snd h))⟩

def eval (f : Lin b) (x y : State b) : ℤ := f.form.eval (joined x y)

variable (x y : State b)

@[simp] theorem eval_cn (z : ℤ) : (cn z).eval x y = z := by simp [eval,cn]
@[simp] theorem eval_var (s : Bool) (i : Col b) : (var s i).eval x y = pack (atSide s x y) i := by
  simp [eval,var,joined]
@[simp] theorem eval_add (a c : Lin b) : (a.add c).eval x y = a.eval x y + c.eval x y := by
  simp [eval,add]
@[simp] theorem eval_sub (a c : Lin b) : (a.sub c).eval x y = a.eval x y - c.eval x y := by
  simp [eval,sub]
@[simp] theorem eval_mul (z : ℤ) (a : Lin b) : (mul z a).eval x y = z*a.eval x y := by
  simp [eval,mul]
@[simp] theorem eval_weighted (a : Fin b → ℤ) (s : Bool) (i : Fin b → Col b)
    (hi : Function.Injective i) (n : ℕ) (hn : ∀ j, (a j).natAbs ≤ n) :
    (weighted a s i hi n hn).eval x y = ∑ j, a j * pack (atSide s x y) (i j) := by
  simp [eval,weighted,joined]

end Lin

abbrev Family (b : ℕ) := List (Lin b)

namespace Family

open Lin

def le (a c : Lin b) : Family b := [a.sub c]
def eq (a c : Lin b) : Family b := le a c ++ le c a
def within (a c s : Lin b) : Family b := le a (c.add s) ++ le c (a.add s)
def binary (a : Lin b) : Family b := le (cn 0) a ++ le a (cn 1)
def every (f : Fin b → Family b) : Family b := (List.finRange b).flatMap f

def Holds (x y : State b) (r : Family b) := ∀ l ∈ r, l.eval x y ≤ 0

def Fits (h : ℕ) (r : Family b) := ∀ l ∈ r, l.mag ≤ h

variable (x y : State b) (h : ℕ)

@[simp] theorem holds_append (r t : Family b) :
    Holds x y (r ++ t) ↔ Holds x y r ∧ Holds x y t := by
  simp [Holds,or_imp,forall_and]

@[simp] theorem holds_le (a c : Lin b) : Holds x y (le a c) ↔ a.eval x y ≤ c.eval x y := by
  simp [Holds,le]

@[simp] theorem holds_eq (a c : Lin b) : Holds x y (eq a c) ↔ a.eval x y = c.eval x y := by
  simp only [eq,holds_append,holds_le]
  omega

@[simp] theorem holds_within (a c s : Lin b) :
    Holds x y (within a c s) ↔ near (a.eval x y) (c.eval x y) (s.eval x y) := by
  simp [within,near]

@[simp] theorem holds_binary (a : Lin b) : Holds x y (binary a) ↔ bit (a.eval x y) := by
  simp [binary,bit]

@[simp] theorem holds_every (f : Fin b → Family b) :
    Holds x y (every f) ↔ ∀ j, Holds x y (f j) := by
  constructor
  · intro g j r hr
    exact g r (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,hr⟩)
  · intro g r hr
    obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hr
    exact g j r h

@[simp] theorem fits_append (r t : Family b) :
    Fits h (r ++ t) ↔ Fits h r ∧ Fits h t := by simp [Fits,or_imp,forall_and]

@[simp] theorem fits_le (a c : Lin b) : Fits h (le a c) ↔ a.mag+c.mag ≤ h := by
  simp [Fits,le,sub]

@[simp] theorem fits_every (f : Fin b → Family b) :
    Fits h (every f) ↔ ∀ j, Fits h (f j) := by
  constructor
  · intro g j r hr
    exact g r (List.mem_flatMap.mpr ⟨j,List.mem_finRange _,hr⟩)
  · intro g r hr
    obtain ⟨j,_,hr'⟩ := List.mem_flatMap.mp hr
    exact g j r hr'

theorem every_length (f : Fin b → Family b) {n : ℕ} (hf : ∀ j, (f j).length = n) :
    (every f).length = b*n := by
  have aux (l : List (Fin b)) : (l.flatMap f).length = l.length * n := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih,hf,Nat.add_mul,Nat.add_comm]
  simpa [every] using aux (List.finRange b)

end Family
end SLC.Tiling
