import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Scalar estimates for periodic solutions (Lemma 74)

These bounds work for arbitrary complex scalars. The unit circle case uses
a single period and the other cases use a maximum on the finite orbit.
-/

namespace SLC.PeriodHeight

variable {s : ℕ} {a c : ℕ → ℂ} {z : ℂ} {C : ℝ}

/-- A periodic orbit attains its maximum at a successor index. -/
theorem maximum (hs : 0 < s) (per : ∀ i, a (i+s) = a i) :
    ∃ j : ℕ, ∀ i, ‖a i‖ ≤ ‖a (j+1)‖ := by
  obtain ⟨j,_,h⟩ := Finset.exists_max_image (Finset.range s) (fun t => ‖a (t+1)‖)
    ⟨0, Finset.mem_range.mpr hs⟩
  refine ⟨j, fun i => ?_⟩
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases hi : i < s
    · cases i with
      | zero =>
        have hh := h (s-1) (Finset.mem_range.mpr (show s-1 < s by omega))
        rw [Nat.sub_add_cancel hs, ← Nat.zero_add s, per] at hh
        exact hh
      | succ i => exact h i (Finset.mem_range.mpr (by omega))
    · have h' := ih (i-s) (by omega)
      conv_lhs => rw [← Nat.sub_add_cancel (Nat.le_of_not_gt hi), per]
      exact h'

theorem off_circle (hs : 0 < s) (per : ∀ i, a (i+s) = a i)
    (rec : ∀ i, a (i+1) = z * a i + c i) (hc : ∀ i, ‖c i‖ ≤ C)
    (hz : ‖z‖ ≠ 1) (i : ℕ) :
    ‖a i‖ ≤ C / |‖z‖ - 1| := by
  obtain ⟨j,hj⟩ := maximum hs per
  apply (hj i).trans
  rw [le_div_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hz))]
  rcases lt_or_gt_of_ne hz with h | h
  · rw [abs_of_neg (sub_neg.mpr h)]
    have h₁ : ‖a (j+1)‖ ≤ ‖z‖ * ‖a (j+1)‖ + C := by
      calc
        _ = ‖z * a j + c j‖ := congrArg norm (rec j)
        _ ≤ ‖z * a j‖ + ‖c j‖ := norm_add_le _ _
        _ ≤ _ := by rw [norm_mul]; exact add_le_add (mul_le_mul_of_nonneg_left (hj j)
          (norm_nonneg _)) (hc j)
    linarith
  · rw [abs_of_pos (sub_pos.mpr h)]
    have h₁ : ‖z‖ * ‖a (j+1)‖ ≤ ‖a (j+1)‖ + C := by
      rw [← norm_mul, show z * a (j+1) = a (j+1+1) - c (j+1) by rw [rec (j+1),add_sub_cancel_right]]
      exact (norm_sub_le _ _).trans (add_le_add (hj _) (hc _))
    linarith

theorem iterate (rec : ∀ i, a (i+1) = z * a i + c i) (hc : ∀ i, ‖c i‖ ≤ C)
    (hz : ‖z‖ = 1) (i k : ℕ) :
    ‖a (i+k) - z^k * a i‖ ≤ k * C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc,rec, pow_succ']
    rw [show z * a (i+k) + c (i+k) - z * z^k * a i =
      z * (a (i+k) - z^k * a i) + c (i+k) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,hz,one_mul,Nat.cast_succ,add_mul,one_mul]
    exact add_le_add ih (hc _)

theorem unit_circle (per : ∀ i, a (i+s) = a i)
    (rec : ∀ i, a (i+1) = z * a i + c i) (hc : ∀ i, ‖c i‖ ≤ C)
    (hz : ‖z‖ = 1) (hn : z^s ≠ 1) (i : ℕ) :
    ‖a i‖ ≤ (s * C) / ‖z^s - 1‖ := by
  have h := iterate rec hc hz i s
  rw [per,norm_sub_rev,← one_mul (a i)] at h
  rw [le_div_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn)),mul_comm,← norm_mul, sub_mul]
  simpa using h

end SLC.PeriodHeight
