import SLC.Concise.HeightTriangular

/-!
# Explicit binary bounds for periodic solutions

Given a dyadic bound on the scalar responses, the exponent below is
polynomial in the input widths and dimension. In particular it contains
no factor linear in the period.
-/

namespace SLC.PeriodHeight

variable {n s d b w u : ℕ}

theorem growth (hn : n ≤ 2^d) :
    1 + (2:ℝ)^w * (n * 2^b + 1) ≤ 2^(w+d+b+2) := by
  have hn' : (n:ℝ) ≤ 2^d := by exact_mod_cast hn
  have hm := mul_le_mul_of_nonneg_right hn' (show 0 ≤ (2:ℝ)^b from by positivity)
  have hl : (1:ℝ) ≤ 2^d * 2^b :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
  have hz : (1:ℝ) ≤ 2^w * (2^d * 2^b) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hl
  calc
    _ ≤ 1 + (2:ℝ)^w * (2^d * 2^b + 2^d * 2^b) := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hm hl) (by positivity))
    _ ≤ (2:ℝ)^w * (2^d * 2^b) + 2^w * (2^d * 2^b + 2^d * 2^b) := add_le_add hz le_rfl
    _ ≤ 2^(w+d+b+2) := by simp only [pow_add]; linarith

variable {D : Fin n → Fin n → ℂ} {y e : ℕ → Fin n → ℂ}

theorem dyadic (hs : 0 < s) (hn : n ≤ 2^d)
    (tri : ∀ i j, j < i → D i j = 0)
    (hd : ∀ i j, ‖D i j‖ ≤ 2^b) (he : ∀ t i, ‖e t i‖ ≤ 2^u)
    (gap : ∀ i, Gap s (2^w) (D i i)) (per : ∀ t, y (t+s) = y t)
    (rec : ∀ t i, y (t+1) i = (∑ j, D i j * y t j) + e t i)
    (t : ℕ) (i : Fin n) : ‖y t i‖ ≤ 2^(u + (w+d+b+2)*n) := by
  apply (triangular hs (by positivity) (by positivity) (by positivity) tri hd he gap per rec t i).trans
  rw [pow_add, pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (growth hn) n) (by positivity)

end SLC.PeriodHeight
