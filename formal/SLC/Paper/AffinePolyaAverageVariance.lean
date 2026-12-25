import SLC.Paper.AffinePolyaAverage
import Mathlib.Analysis.Real.Sqrt

/-!
# Midpoint objective in Lemma 26

The second moment of 2j-N follows by one Pascal recurrence. Completing
a square turns it into the mean absolute deviation bound at one half.
-/

namespace SLC.Saturated.Averaging
open Finset
noncomputable section

def moment (N : ℕ) (f : ℕ → ℝ) := ∑ i ∈ range (N+1), (N.choose i : ℝ)*f i

theorem mass (N : ℕ) : (∑ i ∈ range (N+1), (N.choose i : ℝ)) = 2^N := by
  exact_mod_cast Nat.sum_range_choose N

theorem pascal (N : ℕ) (f : ℕ → ℝ) :
    moment (N+1) f = moment N (fun i => f i + f (i+1)) := by
  have shift :
      (∑ i ∈ range (N+1), (N.choose (i+1) : ℝ) * f (i+1)) + f 0 = moment N f := by
    have tmp := sum_range_succ' (fun i => (N.choose i : ℝ) * f i) (N+1)
    rw [sum_range_succ,Nat.choose_succ_self,Nat.cast_zero,zero_mul,add_zero,
      Nat.choose_zero_right,Nat.cast_one,one_mul] at tmp
    exact tmp.symm
  unfold moment at *
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ',Nat.cast_add,add_mul,mul_add,
    Nat.choose_zero_right,Nat.cast_one,one_mul,sum_add_distrib]
  linarith only [shift]

theorem variance (N : ℕ) :
    moment N (fun i => (2*(i : ℝ)-N)^2) = N*2^N := by
  induction N with
  | zero => simp [moment]
  | succ N ih =>
    rw [pascal]
    have eq (i : ℕ) :
        (2*(i : ℝ)-↑(N+1 : ℕ))^2 + (2*↑(i+1 : ℕ)-↑(N+1 : ℕ))^2 =
        2*(2*(i : ℝ)-N)^2 + 2 := by push_cast; ring
    simp only [moment,eq,mul_add,mul_left_comm _ (2 : ℝ),sum_add_distrib,
      ← mul_sum,← sum_mul,mass] at *
    rw [ih,Nat.cast_succ,pow_succ]
    ring

def midpointMean (N : ℕ) (f : ℝ → ℝ) := moment N (fun i => f (node N i)) / 2^N

theorem midpoint_error {N : ℕ} (hN : 0 < N) {H : ℝ} (nn : 0 ≤ H)
    (f : ℝ → ℝ)
    (lip : ∀ t ∈ Set.Icc (0 : ℝ) 1, |f t - f (1/2)| ≤ H*|t-1/2|) :
    |midpointMean N f - f (1/2)| ≤ H/(2*Real.sqrt N) := by
  have np : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have sp := Real.sqrt_pos.mpr np
  have single (i : ℕ) (hi : i ∈ range (N+1)) :
      4*(N : ℝ)*Real.sqrt N * |f (node N i) - f (1/2)| ≤ H*((2*i-N : ℝ)^2 + N) := by
    have mem : node N i ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (Nat.cast_nonneg _) np.le,
        (div_le_one np).mpr (Nat.cast_le.mpr (Nat.le_of_lt_succ (mem_range.mp hi)))⟩
    have eq : |(2 : ℝ)*i-N| = 2*N*|node N i-1/2| := by
      rw [show (2 : ℝ)*i-N = 2*N*(node N i-1/2) by unfold node; field_simp,
        abs_mul,abs_of_pos (by positivity : (0 : ℝ) < 2*N)]
    have sq := sq_nonneg (|(2 : ℝ)*i-N| - Real.sqrt N)
    rw [sub_sq,sq_abs,Real.sq_sqrt np.le,eq] at sq
    apply (mul_le_mul_of_nonneg_left (lip _ mem) (by positivity :
      0 ≤ 4*(N : ℝ)*Real.sqrt N)).trans
    linarith only [mul_le_mul_of_nonneg_left sq nn]
  have total := sum_le_sum (s := range (N+1)) fun j hj =>
    mul_le_mul_of_nonneg_left (single j hj) (Nat.cast_nonneg (α := ℝ) (N.choose j))
  have v := variance N
  unfold moment at v
  simp only [mul_left_comm _ (4*(N : ℝ)*Real.sqrt N),mul_left_comm _ H,mul_add,
    sum_add_distrib,← mul_sum,← sum_mul,mass,v] at total
  have expr : midpointMean N f - f (1/2) =
      (∑ j ∈ range (N+1), (N.choose j : ℝ)*(f (node N j)-f (1/2))) / 2^N := by
    simp only [midpointMean,moment,mul_sub,sum_sub_distrib,← sum_mul,mass]
    field_simp
  rw [expr,abs_div,abs_of_pos (by positivity : (0 : ℝ) < 2^N)]
  apply le_trans (div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity))
  simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ np
  linarith only [total]

open Polynomial

def objective (D : ℕ) (b : ℕ → ℝ → ℝ) (u : ℝ) :=
  (sample D b u).eval 1 / 2^D

theorem objective_lip {D : ℕ} {b : ℕ → ℝ → ℝ} {H : ℝ} (g : Control D b H)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |objective D b t - objective D b (1/2)| ≤ H*|t-1/2| := by
  have mid : (1/2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  simp only [objective,sample,encode,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    one_pow,mul_one,← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (by positivity : (0 : ℝ) < 2^D)]
  rw [div_le_iff₀ (by positivity)]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i ∈ range (D+1), (D.choose i : ℝ) * (H*|t-1/2|) := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (g.lip i (Nat.le_of_lt_succ (mem_range.mp hi)) _ ht _ mid) (Nat.cast_nonneg _)
    _ = _ := by rw [← sum_mul,mass,mul_comm]

theorem midpoint_formula (N D : ℕ) (b : ℕ → ℝ → ℝ) :
    (average N D b).eval 1 / 2^(N+D) = midpointMean N (objective D b) := by
  simp only [average,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,mul_one,
    midpointMean,moment,objective,div_eq_mul_inv,← mul_assoc,← sum_mul,pow_add]
  rw [mul_inv_rev,mul_assoc]

theorem objective_error {N D : ℕ} {b : ℕ → ℝ → ℝ} {H : ℝ} (hN : 0 < N)
    (g : Control D b H) :
    |(average N D b).eval 1 / 2^(N+D) - objective D b (1/2)| ≤ H/(2*Real.sqrt N) := by
  rw [midpoint_formula]
  exact midpoint_error hN g.nonneg (objective D b) (objective_lip g)

end
end SLC.Saturated.Averaging
