import SLC.Paper.TimedRowsData
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Integer finite rows for Lemma 53

The affine form has a genuine coefficient vector and a constant term.
The compilations below use only integer arithmetic on explicit data.
-/

namespace SLC.TimedRows

structure Form (C : Type) where
  coeff : C → ℤ
  offset : ℤ

namespace Form

variable {C I : Type}

def num (c : ℤ) : Form C := ⟨fun _ => 0,c⟩

def var [DecidableEq C] (i : C) : Form C :=
  ⟨fun j => if i = j then 1 else 0,0⟩

def add (f g : Form C) : Form C := ⟨fun j => f.coeff j + g.coeff j, f.offset + g.offset⟩

def sub (f g : Form C) : Form C := ⟨fun j => f.coeff j - g.coeff j, f.offset - g.offset⟩

def scale (a : ℤ) (f : Form C) : Form C := ⟨fun j => a*f.coeff j,a*f.offset⟩

def weighted [Fintype I] [DecidableEq C] (a : I → ℤ) (col : I → C) : Form C :=
  ⟨fun j => ∑ i, a i * (var (col i)).coeff j,0⟩

variable {K : Type} [CommRing K] [Fintype C]

def eval (f : Form C) (x : C → K) : K :=
  (∑ i, (f.coeff i : K)*x i) + f.offset

@[simp] theorem eval_num (a : ℤ) (x : C → K) : (num a).eval x = (a : K) := by
  simp [eval,num]

@[simp] theorem eval_var [DecidableEq C] (i : C) (x : C → K) : (var i).eval x = x i := by
  simp [eval,var,ite_mul]

@[simp] theorem eval_add (f g : Form C) (x : C → K) :
    (f.add g).eval x = f.eval x + g.eval x := by
  simp only [eval,add,Int.cast_add,add_mul,Finset.sum_add_distrib]
  ring

@[simp] theorem eval_sub (f g : Form C) (x : C → K) :
    (f.sub g).eval x = f.eval x - g.eval x := by
  simp only [eval,sub,Int.cast_sub,sub_mul,Finset.sum_sub_distrib]
  ring

@[simp] theorem eval_scale (a : ℤ) (f : Form C) (x : C → K) :
    (scale a f).eval x = (a : K) * f.eval x := by
  simp only [eval,scale,Int.cast_mul,mul_add,Finset.mul_sum,mul_assoc]

@[simp] theorem eval_weighted [Fintype I] [DecidableEq C] (a : I → ℤ) (col : I → C) (x : C → K) :
    (weighted a col).eval x = ∑ i, (a i : K) * x (col i) := by
  simp only [weighted,eval,Int.cast_zero,add_zero,Int.cast_sum,Int.cast_mul,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_assoc,← Finset.mul_sum]
  have v := eval_var (col i) x
  simp only [eval, show (var (col i)).offset = 0 from rfl, Int.cast_zero,add_zero] at v
  rw [v]

end Form

/-- The matrix and offset of the update, and the matrix and offsets of
the guard. The convention for each guard row g is g.eval x ≤ 0. -/
structure Program (C R : Type) where
  update : C → Form C
  guard : R → Form C

namespace Program

variable {K C R : Type} [CommRing K] [LinearOrder K] [Fintype C] (P : Program C R)

def Edge (x y : C → K) : Prop :=
  (∀ r, (P.guard r).eval x ≤ 0) ∧ ∀ c, y c = (P.update c).eval x

theorem deterministic {x y z : C → K} (h : P.Edge x y) (g : P.Edge x z) : y = z :=
  funext fun c => (h.2 c).trans (g.2 c).symm

end Program

end SLC.TimedRows
