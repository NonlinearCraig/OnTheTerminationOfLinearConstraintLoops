import SLC.Concise.PeriodGrowth
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Pi

/-!
# The real generalized eigenspaces in Lemma 73

Expanding iterates directly avoids choosing a Jordan basis. One real vector
per guessed positive root suffices. All rows use the same sum of vectors.
-/

namespace SLC.PeriodShift
open Finset RegularSigns

variable {Y : Type} [AddCommGroup Y] [Module ℝ Y] {r : ℝ} {D k : ℕ}

noncomputable def chain (A : Y →ₗ[ℝ] Y) (r : ℝ) (y : Y) : ℕ → Y
  | 0 => y
  | j+1 => A (chain A r y j) - r • chain A r y j

/-- Binomial weight including the normalization at degree k. -/
noncomputable def coeff (r : ℝ) (t k : ℕ) := r^t * (t.choose k : ℝ) * (r⁻¹)^k

theorem coeff_step (hr : 0 < r) (t j : ℕ) :
    coeff r (t+1) (j+1) = r * coeff r t (j+1) + coeff r t j := by
  simp only [coeff,Nat.choose_succ_succ',Nat.cast_add,pow_succ]
  have h := mul_inv_cancel₀ hr.ne'
  calc
    _ = r * (r^t * (t.choose (j+1) : ℝ) * (r⁻¹^j * r⁻¹)) +
      (r * r⁻¹) * (r^t * (t.choose j : ℝ) * (r⁻¹)^j) := by ring
    _ = _ := by rw [h,one_mul]

theorem coeff_base (r : ℝ) (t : ℕ) : coeff r (t+1) 0 = r * coeff r t 0 := by
  simp [coeff,pow_succ,mul_comm]

variable (A : Y →ₗ[ℝ] Y) (g : Y →ₗ[ℝ] ℝ)

private theorem shift_sum (y : Y) (hr : 0 < r) (nilp : chain A r y (D+1) = 0)
    (t : ℕ) :
    (∑ j ∈ range (D+1), coeff r (t+1) j • chain A r y j) =
      A (∑ j ∈ range (D+1), coeff r t j • chain A r y j) := by
  have step (j : ℕ) : A (coeff r t j • chain A r y j) =
      (r * coeff r t j) • chain A r y j + coeff r t j • chain A r y (j+1) := by
    rw [map_smul,chain,smul_sub,smul_smul,mul_comm]
    rw [add_comm,sub_add_cancel]
  rw [map_sum]
  simp only [step,sum_add_distrib]
  rw [sum_range_succ',sum_range_succ',sum_range_succ]
  simp only [coeff_step hr,coeff_base,add_smul,sum_add_distrib,nilp,smul_zero,add_zero]
  exact add_right_comm _ _ _

theorem jordan (y : Y) (hr : 0 < r) (nilp : chain A r y (D+1) = 0) (t : ℕ) :
    A^[t] y = ∑ j ∈ range (D+1), coeff r t j • chain A r y j := by
  induction t with
  | zero =>
    rw [sum_range_succ']
    simp [coeff,chain]
  | succ t ih =>
    rw [Function.iterate_succ_apply',ih,shift_sum A y hr nilp]

noncomputable def termAt (r : ℝ) (y : Y) (j : ℕ) : ℕ → ℝ :=
  wave r j (fun _ => r⁻¹^j * g (chain A r y j))

theorem row_jordan (y : Y) (hr : 0 < r) (nilp : chain A r y (D+1) = 0) (t : ℕ) :
    g (A^[t] y) = ∑ j ∈ range (D+1), termAt A g r y j t := by
  rw [jordan A y hr nilp,map_sum]
  exact sum_congr rfl fun _ _ => by simp only [termAt,wave,map_smul,smul_eq_mul,coeff,mul_assoc]

theorem other_orders {R : ℝ} (hR : 0 < R) (hr : 0 < r) (y : Y) (j : ℕ)
    (ord : g (chain A r y j) ≠ 0 → Earlier r j R k) :
    Minor R k (termAt A g r y j) := by
  by_cases h : g (chain A r y j) = 0
  · have z : termAt A g r y j = fun _ => 0 := by funext t; simp [termAt,wave,h]
    rw [z]
    exact Minor.zero hR k
  exact wave_minor hr (ord h) (fun _ => le_rfl)

theorem positive_root (y : Y) (hr : 0 < r) (nilp : chain A r y (D+1) = 0)
    (hk : k ≤ D) (pos : 0 < g (chain A r y k))
    (above : ∀ j ≤ D, k < j → g (chain A r y j) = 0) :
    Margin r k (fun t => g (A^[t] y)) := by
  simp only [row_jordan A g y hr nilp]
  refine sum_positive hr _ (termAt A g r y)
    (mem_range.mpr (Nat.lt_succ_of_le hk))
    (wave_positive hr k (mul_pos (by positivity) pos)) ?_
  intro j hj ne
  apply other_orders A g hr hr y
  intro nz
  have up := Nat.le_of_lt_succ (mem_range.mp hj)
  exact Or.inr ⟨rfl,lt_of_le_of_ne (le_of_not_gt fun gt => nz (above j up gt)) ne⟩

/-- The selected vectors solve the real systems at the given roots. Terms
above the row's guessed pair vanish. -/
theorem real_dominance (roots : Finset ℝ) (w : ℝ → Y)
    (positive : ∀ q ∈ roots, 0 < q)
    (nilp : ∀ q ∈ roots, chain A q (w q) (D+1) = 0)
    (mem : r ∈ roots) (hk : k ≤ D) (pos : 1 ≤ g (chain A r (w r) k))
    (support : ∀ q ∈ roots, ∀ j ≤ D,
      (r < q ∨ (q = r ∧ k < j)) → g (chain A q (w q) j) = 0) :
    Margin r k (fun t => ∑ q ∈ roots, g (A^[t] (w q))) := by
  have hr := positive r mem
  refine sum_positive hr roots (fun q t => g (A^[t] (w q))) mem
    (positive_root A g _ hr (nilp r mem) hk (zero_lt_one.trans_le pos)
      (fun j hj gt => support r mem _ hj (.inr ⟨rfl,gt⟩))) ?_
  intro q hq ne
  have h := positive q hq
  simp only [row_jordan A g (w q) h (nilp q hq)]
  refine Minor.sum hr _ (termAt A g q (w q)) fun j hj =>
    other_orders A g hr h _ _ ?_
  intro nz
  exact .inl (lt_of_le_of_ne (le_of_not_gt fun gt =>
    nz (support _ hq _ (Nat.le_of_lt_succ (mem_range.mp hj)) (.inl gt))) ne)

end SLC.PeriodShift
