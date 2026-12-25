import SLC.Paper.Transfer
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.Module.Submodule.LinearMap
import SLC.Paper.Faces
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Option

/-! Rational feasibility and validity for arbitrary finite linear
observations of a prefix. A total sequence is used for both fields.
Only the real maps need a support bound. -/

namespace SLC.Prefix
open Finset Chain Transfer

abbrev Stream (n : ℕ) (K : Type) := ℕ → Fin n → K
def lift {n : ℕ} (u : Stream n ℚ) : Stream n ℝ := fun t => up (u t)

structure Form (n N : ℕ) where
  rat : Stream n ℚ →ₗ[ℚ] ℚ
  real : Stream n ℝ →ₗ[ℝ] ℝ
  cast : ∀ u, real (lift u) = (rat u : ℝ)
  localize : ∀ u v, (∀ i ≤ N, u i = v i) → real u = real v

variable {n N : ℕ}

namespace Form
noncomputable section

def value (a : Fin n → ℚ) (t : ℕ) (ht : t ≤ N) : Form n N where
  rat := (row a).comp (LinearMap.proj (φ := fun _ => Fin n → _) t)
  real := (row (up a)).comp (LinearMap.proj (φ := fun _ => Fin n → _) t)
  cast u := row_up a (u t)
  localize _ _ h := congrArg (row (up a)) (h t ht)

def plus (a b : Form n N) : Form n N where
  rat := a.rat + b.rat
  real := a.real + b.real
  cast u := by simp [a.cast,b.cast]
  localize u v h := by simp only [LinearMap.add_apply,a.localize u v h,b.localize u v h]

def neg (a : Form n N) : Form n N where
  rat := -a.rat
  real := -a.real
  cast u := by simp [a.cast]
  localize u v h := by simp only [LinearMap.neg_apply,a.localize u v h]

private def injectAt (t : ℕ) : (Fin n → ℝ) →ₗ[ℝ] Stream n ℝ where
  toFun x i := if t = i then x else 0
  map_add' x y := by funext i; by_cases h : t = i <;> simp [h]
  map_smul' c x := by funext i; by_cases h : t = i <;> simp [h]

theorem cancel (a : Form n N) (h : ∀ x, a.rat x = 0) (u : Stream n ℝ) :
    a.real u = 0 := by
  let v := ∑ i ∈ range (N+1), injectAt i (u i)
  have eq : a.real u = a.real v := by
    refine a.localize u v (fun i hi => ?_)
    simp [v,sum_apply,injectAt,show i < N+1 by omega]
  rw [eq]
  unfold v
  rw [map_sum]
  apply sum_eq_zero
  intro i _
  change (a.real.comp (injectAt i)) (u i) = 0
  apply vanish
  intro x
  let w : Stream n ℚ := fun j => if i = j then x else 0
  have hw : injectAt i (up x) = lift w := by
    funext j k
    by_cases e : i = j <;> simp [w,injectAt,lift,up,e]
  rw [LinearMap.comp_apply,hw,a.cast,h,Rat.cast_zero]

variable {I : Type} [Fintype I]
def combination (A : I → Form n N) (w : I → ℚ) : Form n N where
  rat := ∑ i, w i • (A i).rat
  real := ∑ i, (w i : ℝ) • (A i).real
  cast u := by simp [LinearMap.sum_apply,fun i => (A i).cast u]
  localize u v h := by
    simp only [LinearMap.sum_apply,LinearMap.smul_apply]
    exact sum_congr rfl fun i _ => congrArg _ ((A i).localize u v h)

theorem feasible (A : I → Form n N) (c : I → ℚ) (u : Stream n ℝ)
    (h : ∀ i, (c i : ℝ) ≤ (A i).real u) :
    ∃ x, ∀ i, c i ≤ (A i).rat x := by
  by_contra none
  obtain ⟨w,nonneg,zero,pos⟩ := (SLC.Paper.farkas (fun i => (A i).rat) c).mp none
  have e := (combination A w).cancel (fun x => by
    simpa only [combination,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using zero x) u
  have pos' := (Rat.cast_pos (K := ℝ)).mpr pos
  simp only [Rat.cast_sum,Rat.cast_mul] at pos'
  apply pos'.not_ge
  calc
    _ ≤ ∑ i, (w i : ℝ) * (A i).real u :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (Rat.cast_nonneg.mpr (nonneg i))
    _ = 0 := by
      simpa only [combination,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] using e

theorem valid (A : I → Form n N) (c : I → ℚ) (L : Form n N) (d : ℚ)
    (bound : ∀ x, (∀ i, c i ≤ (A i).rat x) → d ≤ L.rat x)
    (u : Stream n ℝ) (h : ∀ i, (c i : ℝ) ≤ (A i).real u) : (d : ℝ) ≤ L.real u := by
  by_contra! bad
  obtain ⟨b,lb,ub⟩ := exists_rat_btwn bad
  let M : Option I → Form n N := fun i => Option.elim i L.neg A
  let rhs : Option I → ℚ := fun i => Option.elim i (-b) c
  have pass : ∀ i, (rhs i : ℝ) ≤ (M i).real u := by
    rintro (_|i)
    · change ((-b : ℚ) : ℝ) ≤ -L.real u
      rw [Rat.cast_neg]
      exact neg_le_neg lb.le
    · exact h i
  obtain ⟨x,hx⟩ := feasible M rhs u pass
  have hz : -b ≤ -L.rat x := hx none
  exact (Rat.cast_lt.mp ub).not_ge ((bound x (fun i => hx (some i))).trans (neg_le_neg_iff.mp hz))

end
end Form
end SLC.Prefix
