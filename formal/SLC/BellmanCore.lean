import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-!
# Finite nonnegative maxima in the binary threshold construction

Row i has count i + 1 actions. Their number need not be the same at
all coordinates. All coefficients and states belong to the same ordered
field, in particular the construction can be carried out over the rationals.
-/

namespace SLC.Bellman

open Finset

abbrev V (K : Type) (r : ℕ) := Fin r → K

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {r : ℕ}

def dot (m x : V K r) : K := ∑ i, m i * x i

def CubeAt (h : K) (x : V K r) : Prop := ∀ i, 0 ≤ x i ∧ x i ≤ h

def MassAt (h : K) (m : V K r) : Prop := (∀ i, 0 ≤ m i) ∧ ∑ i, m i ≤ h

abbrev Cube (x : V K r) := CubeAt 1 x

abbrev Mass (m : V K r) := MassAt 1 m

def Prob (m : V K r) : Prop := (∀ i, 0 ≤ m i) ∧ ∑ i, m i = 1

structure Model (K : Type) [Field K] [LinearOrder K] (r : ℕ) where
  count : Fin r → ℕ
  row : (i : Fin r) → Fin (count i + 1) → V K r
  valid : ∀ i a, Mass (row i a)

variable {m v x y μ : V K r}

omit [IsStrictOrderedRing K] in
theorem Prob.mass (hm : Prob μ) : Mass μ := ⟨hm.1,hm.2.le⟩

theorem MassAt.le {h : K} (hm : MassAt h m) (i : Fin r) : m i ≤ h :=
  (single_le_sum (f := m) (fun j _ => hm.1 j) (mem_univ i)).trans hm.2

theorem Prob.le_one (hm : Prob μ) (i : Fin r) : μ i ≤ 1 := hm.mass.le i

theorem Prob.eq (hm : Prob μ) (h : Mass m) (he : μ ≤ m) : m = μ := by
  funext i
  refine le_antisymm ?_ (he i)
  by_contra! hi
  have lt : ∑ j, μ j < ∑ j, m j :=
    sum_lt_sum (fun j _ => he j) ⟨i, mem_univ _, hi⟩
  exact (not_lt_of_ge (h.2.trans hm.2.ge)) lt

theorem dot_nonneg (h : Mass m) (hv : Cube v) : 0 ≤ dot m v :=
  sum_nonneg fun i _ => mul_nonneg (h.1 i) (hv i).1

theorem dot_mono (h : Mass m) (hxy : x ≤ y) : dot m x ≤ dot m y :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hxy i) (h.1 i)

theorem dot_le_one (h : Mass m) (hv : Cube v) : dot m v ≤ 1 := by
  refine le_trans (b := ∑ i, m i) (sum_le_sum fun i _ => ?_) h.2
  exact mul_le_of_le_one_right (h.1 i) (hv i).2

variable (A : Model K r)

def F (x : V K r) : V K r := fun i =>
  univ.sup' univ_nonempty fun a => dot (A.row i a) x

omit [IsStrictOrderedRing K] in
theorem max_row (x : V K r) (i : Fin r) :
    ∃ a, F A x i = dot (A.row i a) x := by
  obtain ⟨a,_,h⟩ := exists_mem_eq_sup' univ_nonempty (fun a => dot (A.row i a) x)
  exact ⟨a,h⟩

omit [IsStrictOrderedRing K] in
theorem row_le (x : V K r) (i : Fin r) (a : Fin (A.count i+1)) :
    dot (A.row i a) x ≤ F A x i :=
  le_sup' (fun b => dot (A.row i b) x) (mem_univ a)

theorem monotone : Monotone (F A) := by
  intro x y h i
  obtain ⟨a,e⟩ := max_row A x i
  rw [e]
  exact (dot_mono (A.valid i a) h).trans (row_le A y i a)

theorem preserves (hv : Cube v) : Cube (F A v) := by
  intro i
  obtain ⟨a,e⟩ := max_row A v i
  rw [e]
  exact ⟨dot_nonneg (A.valid i a) hv,dot_le_one (A.valid i a) hv⟩

theorem iter_cube (hv : Cube v) (n : ℕ) : Cube ((F A)^[n] v) := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact preserves A ih

abbrev Weights := (i : Fin r) → Fin (A.count i+1) → K

def Flow (m m' : V K r) : Prop :=
  ∃ w : Weights A, (∀ i a, 0 ≤ w i a) ∧ (∀ i, ∑ a, w i a = m i) ∧
    (∀ j, m' j = ∑ i, ∑ a, w i a * A.row i a j)

/-- Only local variables are existentially quantified. Both source and
target are required to obey the bounds at the given scale. -/
structure Scaled (h : K) (x m x' m' : V K r) : Prop where
  src : CubeAt h x ∧ MassAt h m
  dst : CubeAt h x' ∧ MassAt h m'
  lower : ∀ i a, dot (A.row i a) x ≤ x' i
  flow : Flow A m m'

abbrev Q (x m x' m' : V K r) := Scaled A 1 x m x' m'

end SLC.Bellman
