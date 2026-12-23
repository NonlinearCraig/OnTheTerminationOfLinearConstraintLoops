import SLC.Concise.HeightBits

/-!
# Separating the scalar denominators in Lemma 74

The off-circle input is a polynomial equation with a nonzero integral
constant coefficient and bounded sum of absolute nonconstant coefficients.
For a diagonal entry on the unit circle we isolate the separation estimate
for powers (the number-theoretic input) from the elementary growth argument.
-/

namespace SLC.PeriodHeight

open Finset

variable {n s b h l k : ℕ} {x : ℝ} {z : ℂ}

/-- A stripped integral polynomial and its coefficient budget. -/
def RootData (h : ℕ) (x : ℝ) : Prop :=
  ∃ (m : ℕ) (c : ℤ) (a : Fin m → ℤ), c ≠ 0 ∧
    (∑ j, |(a j : ℝ)|) ≤ 2^h ∧
    (c : ℝ) + ∑ j, (a j : ℝ) * x^(j.val+1) = 0

/-- Reciprocal root bound for the factor after removing powers of X. -/
theorem reciprocal (p : RootData h x) : 1 ≤ (2:ℝ)^h * |x| := by
  obtain ⟨m,c,a,hc,ha,eq⟩ := p
  by_cases hx : |x| ≤ 1
  · have val : (1:ℝ) ≤ |(c:ℝ)| := by
      have : (1:ℤ) ≤ |c| := by have hc' := abs_pos.mpr hc; omega
      exact_mod_cast this
    have eq' : (c:ℝ) = -∑ j, (a j : ℝ) * x^(j.val+1) := eq_neg_of_add_eq_zero_left eq
    rw [eq',abs_neg] at val
    apply val.trans
    calc
      _ ≤ ∑ j, |(a j:ℝ) * x^(j.val+1)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |(a j:ℝ)| * |x| := by
        apply sum_le_sum
        intro j _
        rw [abs_mul,abs_pow,pow_succ]
        exact mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hx)) (abs_nonneg _)
      _ = (∑ j, |(a j:ℝ)|) * |x| := (sum_mul _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (abs_nonneg _)
  · exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (le_of_not_ge hx)

theorem radial (hz : ‖z‖ ≤ 2^b) (p : RootData h (‖z‖^2 - 1)) :
    1 ≤ (2:ℝ)^(h+b+1) * |‖z‖ - 1| := by
  have h1 : (1:ℝ) ≤ 2^b := one_le_pow₀ (by norm_num)
  have h2 : ‖z‖ + 1 ≤ (2:ℝ)^(b+1) := by rw [pow_succ]; linarith
  have hr := reciprocal p
  rw [show ‖z‖^2 - 1 = (‖z‖+1) * (‖z‖-1) by ring, abs_mul,
      abs_of_nonneg (show 0 ≤ ‖z‖ + 1 by positivity), ← mul_assoc] at hr
  rw [Nat.add_assoc, pow_add]
  exact hr.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h2 (by positivity)) (abs_nonneg _))

/-- The two unit-circle inputs. Period one requires ordinary separation
from one. For longer periods the exponent k is due to the external
estimate for a linear form in logarithms. -/
def UnitData (s h k : ℕ) (z : ℂ) : Prop :=
  (s = 1 → 1 ≤ (2:ℝ)^h * ‖z - 1‖) ∧
  (2 ≤ s → 1 ≤ (s:ℝ)^k * ‖z^s - 1‖)

theorem powers (hs : 2 ≤ s) (hl : s ≤ 2^l) (p : UnitData s h k z) :
    (s:ℝ) ≤ 2^(l * (k+1)) * ‖z^s - 1‖ := by
  have hh : (s:ℝ) ≤ 2^l := by exact_mod_cast hl
  have hb := mul_le_mul_of_nonneg_left (p.2 hs) (Nat.cast_nonneg s : (0:ℝ) ≤ s)
  rw [mul_one, ← mul_assoc, ← pow_succ'] at hb
  rw [pow_mul]
  exact hb.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hh _) (norm_nonneg _))

theorem diagonal (hs : 0 < s) (hl : s ≤ 2^l) (hz : ‖z‖ ≤ 2^b)
    (off : ‖z‖ ≠ 1 → RootData h (‖z‖^2 - 1))
    (on : ‖z‖ = 1 → UnitData s h k z) :
    Gap s (2^(h+b+1+l*(k+1))) z := by
  constructor
  · intro ne
    exact (radial hz (off ne)).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (by omega)) (abs_nonneg _))
  · intro eq
    rcases eq_or_ne s 1 with rfl | ne
    · rw [Nat.cast_one,pow_one]
      exact ((on eq).1 rfl).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (norm_nonneg _))
    · exact (powers (by omega) hl (on eq)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (by omega)) (norm_nonneg _))

end SLC.PeriodHeight
