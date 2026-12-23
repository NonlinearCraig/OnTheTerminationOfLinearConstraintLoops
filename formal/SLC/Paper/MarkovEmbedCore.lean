import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Theorem 51, positive doubly stochastic embedding

A signed block and its negative have zero row and column sums. Scaling
these perturbations preserves strict positivity. The paired differences
evolve by the original matrix with a uniform positive factor at each step.
-/

namespace SLC.MarkovEmbed

open Matrix Finset

variable {I : Type} [Fintype I]

/-- Maximum norm of a nonempty finite rational family. -/
def radius [Nonempty I] (v : I → ℚ) : ℚ :=
  univ.sup' univ_nonempty fun i => |v i|

theorem radius_bound [Nonempty I] (v : I → ℚ) (i : I) : |v i| ≤ radius v :=
  le_sup' (fun j => |v j|) (mem_univ i)

theorem radius_nonneg [Nonempty I] (v : I → ℚ) : 0 ≤ radius v := by
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (abs_nonneg _).trans (radius_bound v i)

def factor (d : ℕ) (r : ℚ) : ℚ := 1 / (2 * (d : ℚ) * (1+r))

theorem factor_pos {d : ℕ} {r : ℚ} (hd : 0 < d) (hr : 0 ≤ r) : 0 < factor d r := by
  exact div_pos zero_lt_one (mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr hd))
    (add_pos_of_pos_of_nonneg zero_lt_one hr))

theorem bounds {d : ℕ} {r x : ℚ} (hd : 0 < d) (h : |x| ≤ r) :
    1 / (2 * (d : ℚ)) ≤ 1 / (d : ℚ) + factor d r * x ∧
    1 / (d : ℚ) + factor d r * x ≤ 3 / (2 * (d : ℚ)) := by
  have p : 0 < (d : ℚ) := Nat.cast_pos.mpr hd
  have s : 0 < 1+r := add_pos_of_pos_of_nonneg zero_lt_one ((abs_nonneg _).trans h)
  obtain ⟨l,u⟩ := abs_le.mp h
  unfold factor
  constructor <;> field_simp <;> linarith

/-- Pair each coordinate with its opposite across the two halves. -/
def block (A : Matrix I I ℚ) : Matrix (I ⊕ I) (I ⊕ I) ℚ :=
  Matrix.of fun i j => match i, j with
    | .inl k, .inl l | .inr k, .inr l => A k l
    | .inl k, .inr l | .inr k, .inl l => -A k l

def split (w : I → ℚ) : I ⊕ I → ℚ := Sum.elim w (fun i => -w i)
def diff (v : I ⊕ I → ℚ) : I → ℚ := fun i => v (.inl i) - v (.inr i)

theorem block_row (A : Matrix I I ℚ) (i : I ⊕ I) : ∑ j, block A i j = 0 := by
  cases i <;> simp [Fintype.sum_sum_type,block]

theorem block_col (A : Matrix I I ℚ) (j : I ⊕ I) : ∑ i, block A i j = 0 := by
  cases j <;> simp [Fintype.sum_sum_type,block]

theorem split_sum (w : I → ℚ) : ∑ i, split w i = 0 := by
  simp [Fintype.sum_sum_type,split]

/-- The order of the Markov matrix. -/
abbrev dim (I : Type) [Fintype I] : ℕ := Fintype.card (I ⊕ I)

variable [Nonempty I]

theorem dim_pos (I : Type) [Fintype I] [Nonempty I] : 0 < dim I :=
  Fintype.card_pos

def alpha (A : Matrix I I ℚ) : ℚ := factor (dim I) (radius (fun ij : I × I => A ij.1 ij.2))
def beta (w : I → ℚ) : ℚ := factor (dim I) (radius w)

theorem alpha_pos (A : Matrix I I ℚ) : 0 < alpha A :=
  factor_pos (dim_pos I) (radius_nonneg _)

theorem beta_pos (w : I → ℚ) : 0 < beta w :=
  factor_pos (dim_pos I) (radius_nonneg _)

def matrix (A : Matrix I I ℚ) : Matrix (I ⊕ I) (I ⊕ I) ℚ :=
  Matrix.of fun i j => 1 / (dim I : ℚ) + alpha A * block A i j

def start (w : I → ℚ) : I ⊕ I → ℚ :=
  fun i => 1 / (dim I : ℚ) + beta w * split w i

theorem entry_bounds (A : Matrix I I ℚ) (i j : I ⊕ I) :
    1 / (2 * (dim I : ℚ)) ≤ matrix A i j ∧ matrix A i j ≤ 3 / (2 * (dim I : ℚ)) := by
  apply bounds (dim_pos I)
  cases i with
  | inl k | inr k =>
    cases j with
    | inl l | inr l =>
      simpa only [block,Matrix.of_apply,abs_neg] using
        radius_bound (fun ij : I × I => A ij.1 ij.2) (k,l)

theorem start_bounds (w : I → ℚ) (i : I ⊕ I) :
    1 / (2 * (dim I : ℚ)) ≤ start w i ∧ start w i ≤ 3 / (2 * (dim I : ℚ)) := by
  apply bounds (dim_pos I)
  cases i with
  | inl k | inr k => simpa [split] using radius_bound w k

theorem entry_pos (A : Matrix I I ℚ) (i j : I ⊕ I) : 0 < matrix A i j := by
  exact lt_of_lt_of_le (div_pos zero_lt_one (mul_pos zero_lt_two
    (Nat.cast_pos.mpr (dim_pos I)))) (entry_bounds A i j).1

theorem start_pos (w : I → ℚ) (i : I ⊕ I) : 0 < start w i := by
  exact lt_of_lt_of_le (div_pos zero_lt_one (mul_pos zero_lt_two
    (Nat.cast_pos.mpr (dim_pos I)))) (start_bounds w i).1

private theorem normalized (z : I ⊕ I → ℚ) (c : ℚ) (hz : ∑ i, z i = 0) :
    ∑ i, (1 / (dim I : ℚ) + c * z i) = 1 := by
  have p : (dim I : ℚ) ≠ 0 := (Nat.cast_pos.mpr (dim_pos I)).ne'
  rw [sum_add_distrib,← mul_sum,hz,mul_zero,add_zero,sum_const,card_univ,nsmul_eq_mul]
  change (dim I : ℚ) * (1 / (dim I : ℚ)) = 1
  field_simp

theorem row_sum (A : Matrix I I ℚ) (i : I ⊕ I) : ∑ j, matrix A i j = 1 :=
  normalized _ _ (block_row A i)

theorem col_sum (A : Matrix I I ℚ) (j : I ⊕ I) : ∑ i, matrix A i j = 1 :=
  normalized _ _ (block_col A j)

theorem start_sum (w : I → ℚ) : ∑ i, start w i = 1 :=
  normalized _ _ (split_sum w)

theorem diff_start (w : I → ℚ) : diff (start w) = (2 * beta w) • w := by
  funext i
  simp [diff,start,split]
  ring

/-- No assumption on v is needed. The uniform part cancels and the two
opposite copies give the factor 2. -/
theorem diff_step (A : Matrix I I ℚ) (v : I ⊕ I → ℚ) :
    diff (matrix A *ᵥ v) = (2 * alpha A) • (A *ᵥ diff v) := by
  funext i
  simp only [diff,Matrix.mulVec,dotProduct,Pi.smul_apply,smul_eq_mul]
  rw [← sum_sub_distrib,Fintype.sum_sum_type,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp [matrix,block]
  ring

variable [DecidableEq I]

theorem diff_orbit (A : Matrix I I ℚ) (w : I → ℚ) (j : ℕ) :
    diff ((matrix A ^ j) *ᵥ start w) = (2 * beta w * (2 * alpha A)^j) • ((A ^ j) *ᵥ w) := by
  induction j with
  | zero => simp [diff_start]
  | succ j ih =>
    rw [pow_succ',pow_succ' A,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,diff_step,
      ih,Matrix.mulVec_smul,smul_smul,pow_succ]
    congr 1
    ring

end SLC.MarkovEmbed
