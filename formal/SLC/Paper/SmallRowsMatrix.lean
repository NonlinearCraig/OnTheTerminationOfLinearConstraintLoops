import SLC.Paper.SmallRowsChoice
import SLC.RowMatrices
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.DeriveFintype

/-!
# Explicit coefficient arrays for the three-clock reduction

Columns are the outgoing edge indicators, thirteen numerical coordinates
and two budgets. The six free velocity columns (three at each endpoint)
have no sign condition. The two occurrences of the mass are kept separate.
-/

namespace RC3.SmallRows
open SLC Finset

inductive Axis
  | x0 | v0 | y0 | x1 | v1 | y1 | x2 | v2 | y2 | c0 | r0 | c1 | r1
  deriving DecidableEq, Fintype

open Axis

def coord (x : X) : Axis → ℤ
  | x0 => x.i.x
  | v0 => x.i.v
  | y0 => x.i.y
  | x1 => x.j.x
  | v1 => x.j.v
  | y1 => x.j.y
  | x2 => x.k.x
  | v2 => x.k.v
  | y2 => x.k.y
  | c0 => x.z.c
  | r0 => x.z.r
  | c1 => x.w.c
  | r1 => x.w.r

def decodeX (x : Axis → ℤ) : X :=
  ⟨⟨x x0,x v0,x y0⟩,⟨x x1,x v1,x y1⟩,⟨x x2,x v2,x y2⟩,
    ⟨x c0,x r0⟩,⟨x c1,x r1⟩⟩

@[simp] theorem decodeX_coord (x : X) : decodeX (coord x) = x := rfl
@[simp] theorem coord_decodeX (x : Axis → ℤ) : coord (decodeX x) = x := by
  funext j
  cases j <;> rfl

def offset (d : D) : Axis → ℤ
  | x0 | v0 => d.i.a
  | y0 => d.i.b
  | x1 | v1 => d.j.a
  | y1 => d.j.b
  | x2 | v2 => d.k.a
  | y2 => d.k.b
  | c0 => d.z.c
  | r0 => d.z.r
  | c1 => d.w.c
  | r1 => d.w.r

theorem small_offset {d : D} (h : SmallDelta d) (i : Axis) : Small (offset d i) := by
  obtain ⟨a,b,c,e,f,g,j,k,l,m⟩ := h
  cases i <;> simp only [offset] <;> assumption

/-- Fixed strictly off-diagonal part of the update. -/
def shear (x : Axis → ℤ) : Axis → ℤ
  | x0 => 2*x v0
  | x1 => 2*x v1
  | x2 => 2*x v2
  | _ => 0

theorem square_zero (x : Axis → ℤ) : shear (shear x) = 0 := by
  funext j
  cases j <;> simp [shear]

/-- Explicit basis of the image over ℤ. The map to the image from three
integer coordinates is injective, including the factor of two. -/
def imageAt (a b c : ℤ) : Axis → ℤ
  | x0 => 2*a
  | x1 => 2*b
  | x2 => 2*c
  | _ => 0

theorem three_generators (x : Axis → ℤ) :
    (∃ y, shear y = x) ↔ ∃ a b c, imageAt a b c = x := by
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y v0,y v1,y v2,by funext i; cases i <;> rfl⟩
  · rintro ⟨a,b,c,rfl⟩
    refine ⟨coord ⟨⟨0,a,0⟩,⟨0,b,0⟩,⟨0,c,0⟩,rz,rz⟩,?_⟩
    funext i
    cases i <;> rfl

theorem independent {a b c u v w : ℤ} (h : imageAt a b c = imageAt u v w) :
    a = u ∧ b = v ∧ c = w := by
  have e := congrFun h x0
  have f := congrFun h x1
  have g := congrFun h x2
  simp only [imageAt] at e f g
  omega

theorem numerical (x : X) (d : D) (i : Axis) :
    coord (adv x d) i = coord x i + shear (coord x) i + offset d i := by
  cases i <;> simp [adv,power,cp,rp,coord,offset,shear]

def guarded : Axis → Bool
  | v0 | v1 | v2 => false
  | _ => true

abbrev Pick (V : Type) := V × Bool
abbrev Col (V : Type) := Pick V ⊕ Axis ⊕ Bool
abbrev Form (V : Type) := Col V → ℤ
abbrev Equation (V : Type) := Bool ⊕ V ⊕ Axis ⊕ Bool
abbrev Index (V : Type) := (Bool × Col V) ⊕ (Bool × Equation V)

variable {V : Type} [DecidableEq V] (step : Table V) (P Q : V)

def sel (x : Form V) (e : Pick V) : ℤ := x (.inl e)
def read (x : Form V) : Cash :=
  (decodeX (fun a => x (.inr (.inl a))),x (.inr (.inr false)),x (.inr (.inr true)))

def put (e : Pick V) (x : Cash) : Form V
  | .inl f => if f = e then 1 else 0
  | .inr (.inl a) => coord x.1 a
  | .inr (.inr false) => x.2.1
  | .inr (.inr true) => x.2.2

omit [DecidableEq V] in
theorem coords (x : Form V) (a : Axis) :
    coord (read x).1 a = x (.inr (.inl a)) := by cases a <;> rfl

@[simp] theorem read_put (e : Pick V) (x : Cash) : read (put e x) = x := rfl

theorem put_unique {e f : Pick V} {x y : Cash} (h : put e x = put f y) :
    e = f ∧ x = y := by
  have eq := congrArg read h
  rw [read_put,read_put] at eq
  have he := congrFun h (.inl e)
  by_cases ef : e = f
  · exact ⟨ef,eq⟩
  · simp [put,ef] at he

def unit (c : Col V) : Form V := fun j => if j = c then 1 else 0
def data (a : Axis) : Form V := unit (.inr (.inl a))
def money (b : Bool) : Form V := unit (.inr (.inr b))

def guard : Col V → Form V
  | .inr (.inl a) => if guarded a then data a else 0
  | j => unit j

def sumMass : Form V :=
  data x0 + data y0 + data x1 + data y1 + data x2 + data y2 +
    data c0 + data r0 + data c1 + data r1

def rowShear : Axis → Form V
  | x0 => (2 : ℤ) • data v0
  | x1 => (2 : ℤ) • data v1
  | x2 => (2 : ℤ) • data v2
  | _ => 0

def select (f : Pick V → ℤ) : Form V
  | .inl e => f e
  | .inr _ => 0

def count : Form V := select (fun _ => 1)
def flow (s : Pick V → V) (v : V) : Form V := select (fun e => if s e = v then 1 else 0)
def label (a : Axis) : Form V := select (fun e => offset (step e.1 e.2).2 a)
def mark (b : Bool) : V := if b then Q else P

def left : Equation V → Form V
  | .inl false => count
  | .inl true => 0
  | .inr (.inl v) => flow (target step) v
  | .inr (.inr (.inl a)) => -(data a + rowShear a + label step a)
  | .inr (.inr (.inr b)) =>
    (3 : ℤ) • sumMass - money b - (3 : ℤ) • unit (.inl (mark P Q b,false))

def right : Equation V → Form V
  | .inl false => 0
  | .inl true => count
  | .inr (.inl v) => -(flow Prod.fst v)
  | .inr (.inr (.inl a)) => data a
  | .inr (.inr (.inr b)) => (3 : ℤ) • sumMass + money b

def constant : Equation V → ℤ
  | .inl _ => 1
  | .inr (.inr (.inr _)) => -1
  | _ => 0

def sign (b : Bool) (f : Form V) : Form V := if b then -f else f

def A : Index V → Form V
  | .inl (false,j) => guard j
  | .inl (true,_) => 0
  | .inr (b,j) => sign b (left step P Q j)

def B : Index V → Form V
  | .inl (false,_) => 0
  | .inl (true,j) => guard j
  | .inr (b,j) => sign b (right j)

def rhs : Index V → ℤ
  | .inl _ => 0
  | .inr (b,j) => if b then -(constant j) else constant j

end RC3.SmallRows

