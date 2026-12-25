module

public import Matveev.Thm21Numerics
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# The numerics of (19.1) ([M] §20)

Blueprint M6c7e2. The pure inequalities in `n` (and `ν`) to which (19.1) reduces (see `m6c.md`):
* `num191_lt` (`ν < n`): `((ν+1)!)²(3e³)^ν·5e³(n+1) < 2^{n+2}DC·6^{ν+1}n^{5ν+5}` for `C ≥ 15`;
* `num191_eq0` (`ν = n`, `T_S = 0`):
  `(n+1)!n!(n+1)(n+4)(2e³)ⁿξ₀(n) < 2^{n+2}C6ⁿn^{5n}` for `C ≥ 4.4n + 7`;
* `num191_eq1` (`ν = n`, `T_S ≥ 1`): `(n+1)!n!(2e³)^{n+1} < 2^{n+2}6ⁿn^{5n+2}`.
-/

@[expose] public section

open Real

namespace Matveev

lemma exp_three_lt : exp 3 < 20.1 := by
  have h := Real.exp_one_lt_d9
  have h0 := exp_pos 1
  have e : exp 3 = exp 1 * exp 1 * exp 1 := by
    rw [← exp_add, ← exp_add]; norm_num
  rw [e]
  have h1 : exp 1 * exp 1 < 2.7182818286 * 2.7182818286 := mul_lt_mul'' h h h0.le h0.le
  have h2 : exp 1 * exp 1 * exp 1 < 2.7182818286 * 2.7182818286 * 2.7182818286 :=
    mul_lt_mul'' h1 h (by positivity) h0.le
  linarith

lemma factorial_le_pow_of_le {k n : ℕ} (h : k ≤ n) : (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
  have h1 : k.factorial ≤ k ^ k := Nat.factorial_le_pow k
  have h2 : k ^ k ≤ n ^ k := Nat.pow_le_pow_left h k
  exact_mod_cast h1.trans h2

/-- **(19.1) for `ν < n`**, the numerical core. -/
lemma num191_lt {n ν : ℕ} (hn : 2 ≤ n) (hν : ν < n) {C D : ℝ} (hC : 15 ≤ C) (hD : 1 ≤ D) :
    ((ν + 1).factorial : ℝ) ^ 2 * (3 * exp 3) ^ ν * (5 * exp 3 * ((n : ℝ) + 1)) <
      2 ^ (n + 2) * D * C * 6 ^ (ν + 1) * (n : ℝ) ^ (5 * ν + 5) := by
  set t : ℝ := (n : ℝ) with ht
  have ht2 : (2 : ℝ) ≤ t := by rw [ht]; exact_mod_cast hn
  have he := exp_three_lt
  have he0 := exp_pos 3
  have hf : ((ν + 1).factorial : ℝ) ^ 2 ≤ t ^ (2 * ν + 2) := by
    have := factorial_le_pow_of_le (show ν + 1 ≤ n by omega)
    rw [show 2 * ν + 2 = (ν + 1) * 2 by ring, pow_mul]
    exact pow_le_pow_left₀ (by positivity) this 2
  have h3 : (3 * exp 3) ^ ν ≤ 60.3 ^ ν := pow_le_pow_left₀ (by positivity) (by linarith) ν
  have h5 : 5 * exp 3 * (t + 1) ≤ 100.5 * (t + 1) := by nlinarith
  have h2n : (8 : ℝ) * 2 ^ ν ≤ 2 ^ (n + 2) := by
    calc (8 : ℝ) * 2 ^ ν = 2 ^ (ν + 3) := by ring
      _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have ht8 : (8 : ℝ) ≤ t ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ht2 3; norm_num at this; linarith
  have ht3 : (8 : ℝ) ^ ν ≤ (t ^ 3) ^ ν := pow_le_pow_left₀ (by norm_num) ht8 ν
  have htt : 8 / 3 * (t + 1) ≤ t ^ 3 := by nlinarith [sq_nonneg (t - 2)]
  have hsplit : t ^ (5 * ν + 5) = t ^ (2 * ν + 2) * (t ^ 3) ^ ν * t ^ 3 := by
    rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
  have hpos : 0 < t ^ (2 * ν + 2) := by positivity
  calc ((ν + 1).factorial : ℝ) ^ 2 * (3 * exp 3) ^ ν * (5 * exp 3 * (t + 1))
      ≤ t ^ (2 * ν + 2) * 60.3 ^ ν * (100.5 * (t + 1)) := by gcongr
    _ < t ^ (2 * ν + 2) * 96 ^ ν * (1920 * (t + 1)) := by
        have h96 : (60.3 : ℝ) ^ ν ≤ 96 ^ ν := pow_le_pow_left₀ (by norm_num) (by norm_num) ν
        have hpos' : (0 : ℝ) < 60.3 ^ ν := by positivity
        have : (100.5 : ℝ) * (t + 1) < 1920 * (t + 1) := by nlinarith
        calc t ^ (2 * ν + 2) * 60.3 ^ ν * (100.5 * (t + 1))
            ≤ t ^ (2 * ν + 2) * 96 ^ ν * (100.5 * (t + 1)) := by gcongr
          _ < t ^ (2 * ν + 2) * 96 ^ ν * (1920 * (t + 1)) := by
              have : 0 < t ^ (2 * ν + 2) * 96 ^ ν := by positivity
              exact mul_lt_mul_of_pos_left (by linarith) this
    _ = (8 * 2 ^ ν) * 1 * 15 * (6 * 6 ^ ν) * (t ^ (2 * ν + 2) * 8 ^ ν * (8 / 3 * (t + 1))) := by
        rw [show (96 : ℝ) ^ ν = 2 ^ ν * 6 ^ ν * 8 ^ ν by
          rw [← mul_pow, ← mul_pow]; norm_num]
        ring
    _ ≤ 2 ^ (n + 2) * D * C * 6 ^ (ν + 1) * (t ^ (2 * ν + 2) * (t ^ 3) ^ ν * t ^ 3) := by
        rw [show (6 : ℝ) ^ (ν + 1) = 6 * 6 ^ ν by ring]
        gcongr
    _ = 2 ^ (n + 2) * D * C * 6 ^ (ν + 1) * t ^ (5 * ν + 5) := by rw [hsplit]

/-- `n⁵ ≤ 6ⁿ` for `n ≥ 4`. -/
lemma pow_five_le_six_pow : ∀ m : ℕ, (m + 4) ^ 5 ≤ 6 ^ (m + 4) := by
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
    have h : (m + 5) ^ 5 + (5 * m ^ 5 + 95 * m ^ 4 + 710 * m ^ 3 + 2590 * m ^ 2 + 4555 * m + 3019)
        = 6 * (m + 4) ^ 5 := by ring
    have : 6 ^ (m + 1 + 4) = 6 * 6 ^ (m + 4) := by ring
    rw [show m + 1 + 4 = m + 5 by ring, show 6 ^ (m + 5) = 6 * 6 ^ (m + 4) by ring]
    omega

lemma factorial_succ_le (n : ℕ) : ((n + 1).factorial : ℝ) ≤ ((n : ℝ) + 1) * (n : ℝ) ^ n := by
  rw [Nat.factorial_succ]; push_cast
  have := factorial_le_pow_of_le (le_refl n)
  exact mul_le_mul_of_nonneg_left this (by positivity)

/-- **(19.1) for `ν = n`, `T_S ≥ 1`**, the numerical core. -/
lemma num191_eq1 {n : ℕ} (hn : 2 ≤ n) :
    ((n + 1).factorial : ℝ) * n.factorial * (2 * exp 3) ^ (n + 1) <
      2 ^ (n + 2) * 6 ^ n * (n : ℝ) ^ (5 * n + 2) := by
  have he := exp_three_lt
  have he0 := exp_pos 3
  have h2e : (2 * exp 3) ^ (n + 1) ≤ 40.2 ^ (n + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  rcases Nat.lt_or_ge n 3 with h | h
  · have : n = 2 := by omega
    subst this
    have : (2 * exp 3) ^ 3 ≤ 40.2 ^ 3 := h2e
    norm_num [Nat.factorial] at this ⊢
    linarith
  · set t : ℝ := (n : ℝ) with ht
    have ht3 : (3 : ℝ) ≤ t := by rw [ht]; exact_mod_cast h
    have hf1 := factorial_succ_le n
    have hf2 := factorial_le_pow_of_le (le_refl n)
    have h27 : (27 : ℝ) ^ n ≤ (t ^ 3) ^ n := by
      refine pow_le_pow_left₀ (by norm_num) ?_ n
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3) ht3 3; norm_num at this; linarith
    have h8 : (8 : ℝ) ≤ 8 ^ n := by
      calc (8 : ℝ) = 8 ^ 1 := by norm_num
        _ ≤ 8 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    have hsplit : t ^ (5 * n + 2) = t ^ n * t ^ n * (t ^ 3) ^ n * t ^ 2 := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; ring_nf
    have hpow : (324 : ℝ) ^ n = 8 ^ n * 40.5 ^ n := by rw [← mul_pow]; norm_num
    have h40 : (40.2 : ℝ) ^ n ≤ 40.5 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
    have hA : 0 < t ^ n := by positivity
    calc ((n + 1).factorial : ℝ) * n.factorial * (2 * exp 3) ^ (n + 1)
        ≤ ((t + 1) * t ^ n) * t ^ n * 40.2 ^ (n + 1) := by gcongr
      _ = t ^ n * t ^ n * (40.2 * (t + 1)) * 40.2 ^ n := by ring
      _ < t ^ n * t ^ n * (32 * t ^ 2) * 40.5 ^ n := by
          have h1 : 40.2 * (t + 1) < 32 * t ^ 2 := by nlinarith
          have h2 : 0 < (40.2 : ℝ) ^ n := by positivity
          calc t ^ n * t ^ n * (40.2 * (t + 1)) * 40.2 ^ n
              < t ^ n * t ^ n * (32 * t ^ 2) * 40.2 ^ n := by
                have : 0 < t ^ n * t ^ n := by positivity
                exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 this) h2
            _ ≤ t ^ n * t ^ n * (32 * t ^ 2) * 40.5 ^ n := by gcongr
      _ = (t ^ n * t ^ n * t ^ 2 * 40.5 ^ n) * 32 := by ring
      _ ≤ (t ^ n * t ^ n * t ^ 2 * 40.5 ^ n) * (4 * 8 ^ n) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 4 * (8 ^ n * 40.5 ^ n) * (t ^ n * t ^ n * t ^ 2) := by ring
      _ = 4 * (2 ^ n * 6 ^ n * 27 ^ n) * (t ^ n * t ^ n * t ^ 2) := by
          rw [show (8 : ℝ) ^ n * 40.5 ^ n = 2 ^ n * 6 ^ n * 27 ^ n by
            rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num]
      _ = 4 * (2 ^ n * 6 ^ n) * (t ^ n * t ^ n * 27 ^ n * t ^ 2) := by ring
      _ ≤ 4 * (2 ^ n * 6 ^ n) * (t ^ n * t ^ n * (t ^ 3) ^ n * t ^ 2) := by gcongr
      _ = 2 ^ (n + 2) * 6 ^ n * t ^ (5 * n + 2) := by rw [hsplit]; ring

lemma xi0_le_sq {n κ : ℕ} (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) :
    xi0 n κ ≤ 3.1 ^ n * (n : ℝ) ^ 2 / 2 := by
  unfold xi0
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h31 : (0 : ℝ) < 3.1 ^ n := by positivity
  rcases hκ with rfl | rfl
  · simp only [pow_one, Nat.cast_one, div_one]
    have : (n : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by nlinarith
    calc 3.1 ^ n * (n : ℝ) = 3.1 ^ n * n := rfl
      _ ≤ 3.1 ^ n * ((n : ℝ) ^ 2 / 2) := mul_le_mul_of_nonneg_left this h31.le
      _ = _ := by ring
  · norm_num

/-- **(19.1) for `ν = n`, `T_S = 0`**, the numerical core. -/
lemma num191_eq0 {n κ : ℕ} (hn : 2 ≤ n) (hκ : κ = 1 ∨ κ = 2) {C : ℝ}
    (hC : 4.4 * (n : ℝ) + 7 ≤ C) :
    ((n + 1).factorial : ℝ) * n.factorial * ((n : ℝ) + 1) * ((n : ℝ) + 4) * (2 * exp 3) ^ n *
      xi0 n κ < 2 ^ (n + 2) * C * 6 ^ n * (n : ℝ) ^ (5 * n) := by
  have he := exp_three_lt
  have he0 := exp_pos 3
  have h2e : (2 * exp 3) ^ n ≤ 40.2 ^ n := pow_le_pow_left₀ (by positivity) (by linarith) _
  have hxi := xi0_le_sq hn hκ
  have hxi0 : 0 ≤ xi0 n κ := (xi0_pos n κ hκ).le
  rcases Nat.lt_or_ge n 4 with h | h
  · rcases (show n = 2 ∨ n = 3 by omega) with rfl | rfl
    · have hl : ((2 + 1).factorial : ℝ) * (2 : ℕ).factorial * ((2 : ℕ) + 1 : ℝ) *
          ((2 : ℕ) + 4 : ℝ) * (2 * exp 3) ^ 2 * xi0 2 κ ≤ 216 * 40.2 ^ 2 * (3.1 ^ 2 * 4 / 2) := by
        have : xi0 2 κ ≤ 3.1 ^ 2 * 4 / 2 := by have := hxi; norm_num at this ⊢; linarith
        norm_num [Nat.factorial] at h2e this ⊢
        nlinarith
      have hr : 2 ^ (2 + 2) * 15.8 * 6 ^ 2 * ((2 : ℕ) : ℝ) ^ (5 * 2) ≤
          2 ^ (2 + 2) * C * 6 ^ 2 * ((2 : ℕ) : ℝ) ^ (5 * 2) := by
        have : (15.8 : ℝ) ≤ C := by norm_num at hC ⊢; linarith
        gcongr
      have : (216 : ℝ) * 40.2 ^ 2 * (3.1 ^ 2 * 4 / 2) < 2 ^ (2 + 2) * 15.8 * 6 ^ 2 *
          ((2 : ℕ) : ℝ) ^ (5 * 2) := by norm_num
      exact lt_of_le_of_lt hl (lt_of_lt_of_le this hr)
    · have hl : ((3 + 1).factorial : ℝ) * (3 : ℕ).factorial * ((3 : ℕ) + 1 : ℝ) *
          ((3 : ℕ) + 4 : ℝ) * (2 * exp 3) ^ 3 * xi0 3 κ ≤
          4032 * 40.2 ^ 3 * (3.1 ^ 3 * 9 / 2) := by
        have : xi0 3 κ ≤ 3.1 ^ 3 * 9 / 2 := by have := hxi; norm_num at this ⊢; linarith
        norm_num [Nat.factorial] at h2e this ⊢
        nlinarith
      have hr : 2 ^ (3 + 2) * 20.2 * 6 ^ 3 * ((3 : ℕ) : ℝ) ^ (5 * 3) ≤
          2 ^ (3 + 2) * C * 6 ^ 3 * ((3 : ℕ) : ℝ) ^ (5 * 3) := by
        have : (20.2 : ℝ) ≤ C := by norm_num at hC ⊢; linarith
        gcongr
      have : (4032 : ℝ) * 40.2 ^ 3 * (3.1 ^ 3 * 9 / 2) < 2 ^ (3 + 2) * 20.2 * 6 ^ 3 *
          ((3 : ℕ) : ℝ) ^ (5 * 3) := by norm_num
      exact lt_of_le_of_lt hl (lt_of_lt_of_le this hr)
  · set t : ℝ := (n : ℝ) with ht
    have ht4 : (4 : ℝ) ≤ t := by rw [ht]; exact_mod_cast h
    have hf1 := factorial_succ_le n
    have hf2 := factorial_le_pow_of_le (le_refl n)
    have hC' : (24 : ℝ) ≤ C := by linarith
    have h64 : (64 : ℝ) ^ n ≤ (t ^ 3) ^ n := by
      refine pow_le_pow_left₀ (by norm_num) ?_ n
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) ht4 3; norm_num at this; linarith
    have h5 : t ^ 5 ≤ 6 ^ n := by
      have := pow_five_le_six_pow (n - 4)
      rw [show n - 4 + 4 = n by omega] at this
      rw [ht]; exact_mod_cast this
    have hpoly : (t + 1) * (t + 1) * (t + 4) * t ^ 2 ≤ 4 * t ^ 5 := by
      have a1 : (t + 1) * (t + 1) ≤ 1.5625 * t ^ 2 := by nlinarith
      have a2 : t + 4 ≤ 2 * t := by linarith
      have h0 : 0 ≤ t ^ 2 := sq_nonneg t
      have h5' : 0 ≤ t ^ 5 := by positivity
      calc (t + 1) * (t + 1) * (t + 4) * t ^ 2 ≤ (1.5625 * t ^ 2) * (2 * t) * t ^ 2 := by
            gcongr
        _ = 3.125 * t ^ 5 := by ring
        _ ≤ 4 * t ^ 5 := by linarith
    have hsplit : t ^ (5 * n) = t ^ n * t ^ n * (t ^ 3) ^ n := by
      rw [← pow_mul, ← pow_add, ← pow_add]; ring_nf
    have hA : 0 < t ^ n * t ^ n := by positivity
    have hB : (0 : ℝ) < 124.62 ^ n := by positivity
    calc ((n + 1).factorial : ℝ) * n.factorial * (t + 1) * (t + 4) * (2 * exp 3) ^ n * xi0 n κ
        ≤ ((t + 1) * t ^ n) * t ^ n * (t + 1) * (t + 4) * 40.2 ^ n * (3.1 ^ n * t ^ 2 / 2) := by
          gcongr
      _ = t ^ n * t ^ n * ((t + 1) * (t + 1) * (t + 4) * t ^ 2) * 124.62 ^ n / 2 := by
          rw [show (124.62 : ℝ) ^ n = 40.2 ^ n * 3.1 ^ n by rw [← mul_pow]; norm_num]; ring
      _ ≤ t ^ n * t ^ n * (4 * 6 ^ n) * 124.62 ^ n / 2 := by
          have := mul_le_mul_of_nonneg_left (hpoly.trans (by linarith : 4 * t ^ 5 ≤ 4 * 6 ^ n))
            hA.le
          have := mul_le_mul_of_nonneg_right this hB.le
          linarith
      _ < 4 * 2 ^ n * C * 6 ^ n * (t ^ n * t ^ n * 64 ^ n) := by
          have e : (2 : ℝ) ^ n * 6 ^ n * 64 ^ n = 768 ^ n := by
            rw [← mul_pow, ← mul_pow]; norm_num
          have h768 : (6 : ℝ) ^ n * 124.62 ^ n ≤ 768 ^ n := by
            rw [← mul_pow]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) n
          have h6 : (0 : ℝ) < 6 ^ n := by positivity
          have key : t ^ n * t ^ n * (4 * 6 ^ n) * 124.62 ^ n / 2 ≤
              t ^ n * t ^ n * (2 * 768 ^ n) := by
            have : t ^ n * t ^ n * (4 * 6 ^ n) * 124.62 ^ n / 2 =
                t ^ n * t ^ n * (2 * (6 ^ n * 124.62 ^ n)) := by ring
            rw [this]; gcongr
          have key2 : t ^ n * t ^ n * (2 * 768 ^ n) < 4 * 2 ^ n * C * 6 ^ n * (t ^ n * t ^ n * 64 ^ n) := by
            have : 4 * 2 ^ n * C * 6 ^ n * (t ^ n * t ^ n * 64 ^ n) =
                t ^ n * t ^ n * (4 * C * 768 ^ n) := by rw [← e]; ring
            rw [this]
            have h7 : (0 : ℝ) < 768 ^ n := by positivity
            have : 2 * 768 ^ n < 4 * C * 768 ^ n := by nlinarith
            exact mul_lt_mul_of_pos_left this hA
          linarith
      _ ≤ 4 * 2 ^ n * C * 6 ^ n * (t ^ n * t ^ n * (t ^ 3) ^ n) := by
          have : 0 ≤ 4 * 2 ^ n * C * 6 ^ n := by positivity
          gcongr
      _ = 2 ^ (n + 2) * C * 6 ^ n * t ^ (5 * n) := by rw [hsplit]; ring

end Matveev
