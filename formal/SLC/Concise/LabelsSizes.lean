import SLC.Concise.LabelsInvariant
import SLC.Paper.IntegerHullWidth

/-!
# Bounds for the first n observations

The height parameters b and m bound the magnitudes in the cleared
inequalities and the integral matrix by 2^b and 2^m. The formulas
below are explicit polynomials in input widths and dimension.
-/

namespace SLC.Labels
open Finset IntegerHull.Box

variable {n r b m w : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)

def Small (w : ℕ) (z : ℤ) : Prop := |z| ≤ (2:ℤ)^w

def FitsVec (w : ℕ) (x : Vec n) : Prop := ∀ j, Small w (x j)

def MatrixSize (m : ℕ) : Prop := ∀ i j, Small m (M (Rows.unitVec j) i)

def growth (n b m : ℕ) := 2*n + b + m + 2

theorem small_iff {x : ℤ} : Small w x ↔ x.natAbs ≤ 2^w := by
  have e : (↑((2:ℕ)^w) : ℤ) = (2:ℤ)^w := by simp
  unfold Small
  rw [← e,abs_le]
  omega

theorem Small.widen {x : ℤ} {a : ℕ} (h : Small w x) (le : w ≤ a) : Small a x :=
  le_trans h (pow_le_pow_right₀ (by decide : (1:ℤ) ≤ 2) le)

theorem Small.add {x y : ℤ} (hx : Small w x) (hy : Small w y) :
    Small (w+1) (x+y) := by
  refine (abs_add_le _ _).trans ?_
  rw [pow_succ,mul_two]
  exact add_le_add hx hy

theorem Small.sub {x y : ℤ} (hx : Small w x) (hy : Small w y) :
    Small (w+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add (by simpa only [Small,abs_neg] using hy)

theorem sum_bound (a x : Vec n) (ha : FitsVec b a) (hx : FitsVec w x) :
    Small (w+b+n) (∑ j, a j * x j) := by
  have size : (n:ℤ) ≤ 2^n := by exact_mod_cast (@Nat.lt_two_pow_self n).le
  calc
    _ ≤ ∑ j, |a j * x j| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin n, (2:ℤ)^b * 2^w := by
      refine sum_le_sum fun j _ => ?_
      rw [abs_mul]
      exact mul_le_mul (ha j) (hx j) (abs_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [pow_add,pow_add,mul_comm ((2:ℤ)^w),mul_comm _ ((2:ℤ)^n)]
      exact mul_le_mul_of_nonneg_right size (by positivity)

theorem mapped (hm : MatrixSize M m) {x : Vec n} (hx : FitsVec w x) :
    FitsVec (w+m+n) (M x) := by
  intro i
  let F : Vec n →+ ℤ := (AddMonoidHom.mk' (fun a => M a i)
    (by intro y z; exact congrFun (map_add M y z) i))
  change Small _ (F x)
  rw [expansion]
  simpa only [mul_comm] using
    sum_bound (fun k => F (Rows.unitVec k)) x (hm i) hx

theorem iterated (hm : MatrixSize M m) {x : Vec n} (hx : FitsVec w x) (j : ℕ) :
    FitsVec (w + j*(m+n)) (power M j x) := by
  induction j generalizing w x with
  | zero => simpa
  | succ j ih =>
    rw [power_succ,show w + (j+1)*(m+n) = (w+m+n)+j*(m+n) by ring]
    exact ih (mapped M hm hx)

theorem observed_size (hp : Height P (2^b)) (hm : MatrixSize M m)
    {x : Vec n} (hx : FitsVec w x) (i : Fin r) :
    Small (w + growth n b m) (observe P M i x) := by
  rw [observe]
  split
  · rw [J_apply,Rows.lhs_eq]
    have a := sum_bound (P.A i) x
      (b := b) (fun j => small_iff.mpr ((hp i).2.1 j)) hx
    have c := sum_bound (P.B i) (M x)
      (b := b) (fun j => small_iff.mpr ((hp i).2.2 j)) (mapped M hm hx)
    unfold growth
    exact ((a.widen (a := w+m+n+b+n) (by omega)).add c).widen (by omega)
  · change |(0 : ℤ)| ≤ _
    rw [abs_zero]; positivity

theorem offset_size (hm : MatrixSize M m)
    {x y : Vec n} (hx : FitsVec w x) (hy : FitsVec w y) :
    FitsVec (w+m+n+1) (y-M x) := by
  intro i
  exact ((hy i).widen (by omega : w ≤ w+m+n)).sub (mapped M hm hx i)

end SLC.Labels
