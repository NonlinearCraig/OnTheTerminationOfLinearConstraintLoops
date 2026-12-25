module

public import Matveev.MatveevConstants
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Numerics of the reduction of the contract to Matveev's Corollary 2.3

Blueprint M6a, step 6. With `C₁(m, χ) = (1/χ)(e m/2)^χ 30^{m+3} m^{3.5}`:

* complex case (`num_complex`): if `m + d = n + 1`, `m ≥ 1`, then
  `C₁(m, χ) · π · 6.25^d + log 2 · 6.25^n ≤ 3 · 30^{n+4} (n+1)^{5.5}`;
  the extra term `π` is `A₀` for `ln(−1) = πi`, `6.25 = 1/0.16` pays for the `d` dropped terms
  with `ln α_j = 0`, and `log 2 · 6.25^n` for `|Λ'| ≤ (3/2)|Λ|`;
* real case (`num_real`): if `m + d = n`, `m ≥ 1`, then
  `C₁(m, 1) · 6.25^d + log 2 · 6.25^n ≤ 1.4 · 30^{n+3} n^{4.5}`;
* the trivial case `|Λ| ≥ 1/3` (`big_complex`, `big_real`).
-/

@[expose] public section

open Real

namespace Matveev

lemma rpow_five_half (x : ℝ) (hx : 0 < x) : x ^ (5.5 : ℝ) = x ^ (3.5 : ℝ) * x ^ 2 := by
  rw [show (5.5 : ℝ) = 3.5 + ((2 : ℕ) : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_natCast]

lemma rpow_four_half (x : ℝ) (hx : 0 < x) : x ^ (4.5 : ℝ) = x ^ (3.5 : ℝ) * x := by
  rw [show (4.5 : ℝ) = 3.5 + ((1 : ℕ) : ℝ) by norm_num, Real.rpow_add hx, Real.rpow_natCast,
    pow_one]

lemma C1_one (m : ℕ) (hm : 1 ≤ m) :
    C1 m 1 = exp 1 / 2 * 30 ^ (m + 3) * (m : ℝ) ^ (4.5 : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  rw [C1, rpow_four_half _ hm0]
  push_cast
  ring

/-- `C₁(m, χ) ≤ (e²/4) 30^{m+3} m^{5.5}` for `m ≥ 1`. -/
lemma C1_le_quarter {m χ : ℕ} (hm : 1 ≤ m) (hχ : χ = 1 ∨ χ = 2) :
    C1 m χ ≤ exp 1 ^ 2 / 4 * 30 ^ (m + 3) * (m : ℝ) ^ (5.5 : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he : (2 : ℝ) < exp 1 := by have := exp_one_gt_d9; linarith
  have hZ : (0 : ℝ) ≤ 30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ) := by positivity
  rw [rpow_five_half _ hm0]
  rcases hχ with rfl | rfl
  · have key : exp 1 * m / 2 ≤ exp 1 ^ 2 / 4 * (m : ℝ) ^ 2 := by
      have h2 : 2 ≤ exp 1 * m := by nlinarith
      have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ exp 1 * m)
      nlinarith
    calc C1 m 1 = (exp 1 * m / 2) * (30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ)) := by
          rw [C1]; push_cast; ring
      _ ≤ (exp 1 ^ 2 / 4 * (m : ℝ) ^ 2) * (30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ)) :=
          mul_le_mul_of_nonneg_right key hZ
      _ = _ := by ring
  · have key : 1 / 2 * (exp 1 * m / 2) ^ 2 ≤ exp 1 ^ 2 / 4 * (m : ℝ) ^ 2 := by nlinarith
    calc C1 m 2 = (1 / 2 * (exp 1 * m / 2) ^ 2) * (30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ)) := by
          rw [C1]; push_cast; ring
      _ ≤ (exp 1 ^ 2 / 4 * (m : ℝ) ^ 2) * (30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ)) :=
          mul_le_mul_of_nonneg_right key hZ
      _ = _ := by ring

/-- `C₁(m, χ) ≤ (e²/8) 30^{m+3} m^{5.5}` for `m ≥ 2`. -/
lemma C1_le_eighth {m χ : ℕ} (hm : 2 ≤ m) (hχ : χ = 1 ∨ χ = 2) :
    C1 m χ ≤ exp 1 ^ 2 / 8 * 30 ^ (m + 3) * (m : ℝ) ^ (5.5 : ℝ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have he : (2 : ℝ) < exp 1 := by have := exp_one_gt_d9; linarith
  have hZ : (0 : ℝ) ≤ 30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ) := by positivity
  rw [rpow_five_half _ hm0]
  rcases hχ with rfl | rfl
  · have key : exp 1 * m / 2 ≤ exp 1 ^ 2 / 8 * (m : ℝ) ^ 2 := by
      have h4 : 4 ≤ exp 1 * m := by nlinarith
      have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ exp 1 * m)
      nlinarith
    calc C1 m 1 = (exp 1 * m / 2) * (30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ)) := by
          rw [C1]; push_cast; ring
      _ ≤ (exp 1 ^ 2 / 8 * (m : ℝ) ^ 2) * (30 ^ (m + 3) * (m : ℝ) ^ (3.5 : ℝ)) :=
          mul_le_mul_of_nonneg_right key hZ
      _ = _ := by ring
  · exact le_of_eq (by rw [C1]; push_cast; ring)

/-- `30^a 6.25^d · 30 ≤ 30^{a+d} · 6.25` for `d ≥ 1`. -/
lemma pow_mix {a d k : ℕ} (hd : 1 ≤ d) (h : a + d = k) :
    (30 : ℝ) ^ a * 6.25 ^ d * 30 ≤ 30 ^ k * 6.25 := by
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  subst h
  have h1 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 6.25) (by norm_num : (6.25 : ℝ) ≤ 30) d'
  calc (30 : ℝ) ^ a * 6.25 ^ (d' + 1) * 30 = (30 ^ a * 30 * 6.25) * 6.25 ^ d' := by ring
    _ ≤ (30 ^ a * 30 * 6.25) * 30 ^ d' := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 30 ^ (a + (d' + 1)) * 6.25 := by ring

lemma six_pow_le (n : ℕ) : (6.25 : ℝ) ^ n ≤ 30 ^ n :=
  pow_le_pow_left₀ (by norm_num) (by norm_num) n

/-- **Complex case numerics.** -/
theorem num_complex {n m d : ℕ} (hn : 1 ≤ n) (hmd : m + d = n + 1) (hm : 1 ≤ m) {χ : ℕ}
    (hχ : χ = 1 ∨ χ = 2) :
    C1 m χ * π * 6.25 ^ d + log 2 * 6.25 ^ n ≤ 3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ) := by
  have he := exp_one_lt_d9
  have he' := exp_one_gt_d9
  have hpi := pi_lt_d2
  have hl2 := log_two_lt_d9
  have hl20 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
  have hNr : (1 : ℝ) ≤ N ^ (5.5 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hmN : (m : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : m ≤ n + 1)
  have hmr : (m : ℝ) ^ (5.5 : ℝ) ≤ N ^ (5.5 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hmN (by norm_num)
  set W : ℝ := 30 ^ (n + 4) * N ^ (5.5 : ℝ) with hW
  have h30 : (30 : ℝ) ^ (n + 4) = 30 ^ n * 810000 := by rw [pow_add]; norm_num
  have hlog : log 2 * 6.25 ^ n ≤ 0.01 * W := by
    have h1 := six_pow_le n
    have h2 : (0 : ℝ) ≤ 30 ^ n := by positivity
    have h3 : 30 ^ n * 810000 ≤ 30 ^ (n + 4) * N ^ (5.5 : ℝ) := by
      rw [← h30]; exact le_mul_of_one_le_right (by positivity) hNr
    rw [hW]; nlinarith
  have hπ0 : (0 : ℝ) < π := pi_pos
  have he2 : exp 1 ^ 2 < 7.39 := by nlinarith
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · -- no dropped term
    obtain rfl : m = n + 1 := by omega
    have hC := C1_le_eighth (m := n + 1) (by omega) hχ
    push_cast at hC
    rw [← hN] at hC
    have hC' : C1 (n + 1) χ * π ≤ exp 1 ^ 2 / 8 * W * π := by
      rw [hW]; refine mul_le_mul_of_nonneg_right ?_ hπ0.le
      calc C1 (n + 1) χ ≤ exp 1 ^ 2 / 8 * 30 ^ (n + 1 + 3) * N ^ (5.5 : ℝ) := hC
        _ = _ := by ring
    have hW0 : 0 ≤ W := by positivity
    have : exp 1 ^ 2 / 8 * W * π ≤ 2.91 * W := by
      have : exp 1 ^ 2 / 8 * π ≤ 2.91 := by nlinarith
      nlinarith
    rw [pow_zero, mul_one]
    linarith
  · have hC := C1_le_quarter hm hχ
    have hmix := pow_mix (a := m + 3) (d := d) (k := n + 4) hd (by omega)
    have h30m : (0 : ℝ) ≤ 30 ^ (m + 3) := by positivity
    have hW0 : 0 ≤ W := by positivity
    -- `C₁ 6.25^d ≤ (e²/4) (6.25/30) W`
    have h1 : C1 m χ * 6.25 ^ d ≤ exp 1 ^ 2 / 4 * (6.25 / 30) * W := by
      have hC2 : C1 m χ ≤ exp 1 ^ 2 / 4 * 30 ^ (m + 3) * N ^ (5.5 : ℝ) :=
        hC.trans (mul_le_mul_of_nonneg_left hmr (by positivity))
      have h6 : (0 : ℝ) ≤ 6.25 ^ d := by positivity
      have hmix' : (30 : ℝ) ^ (m + 3) * 6.25 ^ d ≤ 30 ^ (n + 4) * (6.25 / 30) := by
        have := hmix; linarith
      calc C1 m χ * 6.25 ^ d ≤ (exp 1 ^ 2 / 4 * 30 ^ (m + 3) * N ^ (5.5 : ℝ)) * 6.25 ^ d :=
            mul_le_mul_of_nonneg_right hC2 h6
        _ = exp 1 ^ 2 / 4 * N ^ (5.5 : ℝ) * (30 ^ (m + 3) * 6.25 ^ d) := by ring
        _ ≤ exp 1 ^ 2 / 4 * N ^ (5.5 : ℝ) * (30 ^ (n + 4) * (6.25 / 30)) :=
            mul_le_mul_of_nonneg_left hmix' (by positivity)
        _ = _ := by rw [hW]; ring
    have h2 : C1 m χ * π * 6.25 ^ d ≤ exp 1 ^ 2 / 4 * (6.25 / 30) * W * π := by
      calc C1 m χ * π * 6.25 ^ d = (C1 m χ * 6.25 ^ d) * π := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 hπ0.le
    have : exp 1 ^ 2 / 4 * (6.25 / 30) * W * π ≤ 1.3 * W := by
      have : exp 1 ^ 2 / 4 * (6.25 / 30) * π ≤ 1.3 := by nlinarith
      nlinarith
    linarith

/-- **Real case numerics.** -/
theorem num_real {n m d : ℕ} (hn : 1 ≤ n) (hmd : m + d = n) (hm : 1 ≤ m) :
    C1 m 1 * 6.25 ^ d + log 2 * 6.25 ^ n ≤ 1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) := by
  have he := exp_one_lt_d9
  have hl2 := log_two_lt_d9
  have hl20 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hNr : (1 : ℝ) ≤ (n : ℝ) ^ (4.5 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hmr : (m : ℝ) ^ (4.5 : ℝ) ≤ (n : ℝ) ^ (4.5 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast (by omega : m ≤ n)) (by norm_num)
  set W : ℝ := 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) with hW
  have hW0 : 0 ≤ W := by positivity
  have h30 : (30 : ℝ) ^ (n + 3) = 30 ^ n * 27000 := by rw [pow_add]; norm_num
  have hlog : log 2 * 6.25 ^ n ≤ 0.001 * W := by
    have h1 := six_pow_le n
    have h2 : (0 : ℝ) ≤ 30 ^ n := by positivity
    have h3 : 30 ^ n * 27000 ≤ 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) := by
      rw [← h30]; exact le_mul_of_one_le_right (by positivity) hNr
    rw [hW]; nlinarith
  have hC : C1 m 1 ≤ exp 1 / 2 * 30 ^ (m + 3) * (n : ℝ) ^ (4.5 : ℝ) := by
    rw [C1_one m hm]
    exact mul_le_mul_of_nonneg_left hmr (by positivity)
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · obtain rfl : m = n := by omega
    rw [pow_zero, mul_one]
    have : exp 1 / 2 * 30 ^ (m + 3) * (m : ℝ) ^ (4.5 : ℝ) ≤ 1.36 * W := by
      rw [hW, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  · have hmix := pow_mix (a := m + 3) (d := d) (k := n + 3) hd (by omega)
    have hmix' : (30 : ℝ) ^ (m + 3) * 6.25 ^ d ≤ 30 ^ (n + 3) * (6.25 / 30) := by
      have := hmix; linarith
    have h6 : (0 : ℝ) ≤ 6.25 ^ d := by positivity
    have h1 : C1 m 1 * 6.25 ^ d ≤ exp 1 / 2 * (6.25 / 30) * W := by
      calc C1 m 1 * 6.25 ^ d ≤ (exp 1 / 2 * 30 ^ (m + 3) * (n : ℝ) ^ (4.5 : ℝ)) * 6.25 ^ d :=
            mul_le_mul_of_nonneg_right hC h6
        _ = exp 1 / 2 * (n : ℝ) ^ (4.5 : ℝ) * (30 ^ (m + 3) * 6.25 ^ d) := by ring
        _ ≤ exp 1 / 2 * (n : ℝ) ^ (4.5 : ℝ) * (30 ^ (n + 3) * (6.25 / 30)) :=
            mul_le_mul_of_nonneg_left hmix' (by positivity)
        _ = _ := by rw [hW]; ring
    have : exp 1 / 2 * (6.25 / 30) * W ≤ 0.3 * W :=
      mul_le_mul_of_nonneg_right (by norm_num; linarith) hW0
    linarith

/-- The trivial case, complex: the contract's bound exceeds `2 > log 3`. -/
lemma big_complex (n : ℕ) :
    2 ≤ 3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ) * 0.16 ^ n := by
  have h1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (5.5 : ℝ) :=
    Real.one_le_rpow (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith) (by norm_num)
  have h2 : (1 : ℝ) ≤ 30 ^ n * 0.16 ^ n := by
    rw [← mul_pow]; exact one_le_pow₀ (by norm_num)
  have h3 : (30 : ℝ) ^ (n + 4) = 30 ^ n * 810000 := by rw [pow_add]; norm_num
  rw [h3]
  have h4 : (0 : ℝ) ≤ 30 ^ n * 0.16 ^ n := by positivity
  nlinarith

/-- The trivial case, real. -/
lemma big_real {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ 1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * 0.16 ^ n := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (4.5 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
  have h2 : (1 : ℝ) ≤ 30 ^ n * 0.16 ^ n := by
    rw [← mul_pow]; exact one_le_pow₀ (by norm_num)
  have h3 : (30 : ℝ) ^ (n + 3) = 30 ^ n * 27000 := by rw [pow_add]; norm_num
  rw [h3]
  have h4 : (0 : ℝ) ≤ 30 ^ n * 0.16 ^ n := by positivity
  nlinarith

end Matveev
