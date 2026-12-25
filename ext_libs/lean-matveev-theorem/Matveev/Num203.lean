module

public import Matveev.Num191
public import Matveev.Cited.MatveevProp192
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# (20.3), the numerical part

Blueprint M6c7f3. `C(ν)² ≤ (8n/3)^ν(ν!)³2ⁿ` (`C192_sq_le`, by the log-convexity
`Γ(ν/2 + 1)² ≤ ν!`), and then `g(n, ν) ≤ ½(4e²)^{n−ν}` (`g203_le`).
-/

@[expose] public section

open Real

namespace Matveev

/-- `Γ(ν/2 + 1)² ≤ ν!` (log-convexity of `Γ` between `1` and `ν + 1`). -/
lemma Gamma_half_sq_le (ν : ℕ) : Real.Gamma ((ν : ℝ) / 2 + 1) ^ 2 ≤ ν.factorial := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 1) (t := (ν : ℝ) + 1)
    (a := 1 / 2) (b := 1 / 2) one_pos (by positivity) (by norm_num) (by norm_num) (by norm_num)
  rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * ((ν : ℝ) + 1) = (ν : ℝ) / 2 + 1 by ring, Real.Gamma_one,
    Real.one_rpow, one_mul, Real.Gamma_nat_eq_factorial] at h
  have h0 : 0 ≤ Real.Gamma ((ν : ℝ) / 2 + 1) := (Real.Gamma_pos_of_pos (by positivity)).le
  calc Real.Gamma ((ν : ℝ) / 2 + 1) ^ 2 ≤ (((ν.factorial : ℝ)) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ h0 h 2
    _ = ν.factorial := by
        rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- `C(ν)² ≤ (8n/3)^ν(ν!)³2ⁿ`. -/
lemma C192_sq_le (n ν : ℕ) : C192 n ν ^ 2 ≤ (8 * n / 3) ^ ν * (ν.factorial : ℝ) ^ 3 * 2 ^ n := by
  have hpi := Real.pi_gt_three
  have hpi0 := Real.pi_pos
  have hr : ((2 * (n : ℝ) / Real.pi) ^ ((ν : ℝ) / 2)) ^ 2 = (2 * (n : ℝ) / Real.pi) ^ ν := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    rw [show (ν : ℝ) / 2 * ((2 : ℕ) : ℝ) = (ν : ℕ) by push_cast; ring, Real.rpow_natCast]
  have hs : Real.sqrt (n.choose ν : ℝ) ^ 2 = n.choose ν := Real.sq_sqrt (Nat.cast_nonneg _)
  have hG := Gamma_half_sq_le ν
  have hc : (n.choose ν : ℝ) ≤ 2 ^ n := by exact_mod_cast Nat.choose_le_two_pow n ν
  have hq : (2 * (n : ℝ) / Real.pi) ^ ν ≤ (2 * (n : ℝ) / 3) ^ ν := by
    gcongr
  have e : C192 n ν ^ 2 = 4 ^ ν * (2 * (n : ℝ) / Real.pi) ^ ν *
      Real.Gamma ((ν : ℝ) / 2 + 1) ^ 2 * (ν.factorial : ℝ) ^ 2 * n.choose ν := by
    unfold C192
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hr, hs, ← pow_mul, mul_comm ν 2, pow_mul]
    norm_num
  rw [e]
  have hf : (0 : ℝ) ≤ ν.factorial := Nat.cast_nonneg _
  calc 4 ^ ν * (2 * (n : ℝ) / Real.pi) ^ ν * Real.Gamma ((ν : ℝ) / 2 + 1) ^ 2 *
        (ν.factorial : ℝ) ^ 2 * n.choose ν
      ≤ 4 ^ ν * (2 * (n : ℝ) / 3) ^ ν * ν.factorial * (ν.factorial : ℝ) ^ 2 * 2 ^ n := by
        gcongr
    _ = (8 * n / 3) ^ ν * (ν.factorial : ℝ) ^ 3 * 2 ^ n := by
        rw [show (8 * (n : ℝ) / 3) = 4 * (2 * n / 3) by ring, mul_pow]; ring

/-- `q = 8e⁶/(27n⁴)` satisfies `q^ν ≤ 8` for `1 ≤ ν < n`. -/
lemma q203_pow_le (n ν : ℕ) (hn : 2 ≤ n) (hνn : ν < n) (hν : 1 ≤ ν) :
    (8 * exp 6 / (27 * (n : ℝ) ^ 4)) ^ ν ≤ 8 := by
  have he3 := exp_three_lt
  have he6 : exp 6 < 404.01 := by
    have : exp 6 = exp 3 ^ 2 := by rw [← exp_natCast_mul]; norm_num
    rw [this]; nlinarith [exp_pos 3]
  have he0 := exp_pos 6
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with h | h | h
  · subst h
    obtain rfl : ν = 1 := by omega
    rw [pow_one, div_le_iff₀ (by norm_num)]; norm_num; linarith
  · subst h
    have hq : 8 * exp 6 / (27 * ((3 : ℕ) : ℝ) ^ 4) ≤ 1.5 := by
      rw [div_le_iff₀ (by norm_num)]; norm_num; linarith
    calc (8 * exp 6 / (27 * ((3 : ℕ) : ℝ) ^ 4)) ^ ν ≤ 1.5 ^ ν := by gcongr
      _ ≤ 1.5 ^ 2 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ ≤ 8 := by norm_num
  · have hn4 : (256 : ℝ) ≤ (n : ℝ) ^ 4 := by
      have : (4 : ℝ) ≤ n := by exact_mod_cast h
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) this 4; norm_num at this; linarith
    have hq : 8 * exp 6 / (27 * (n : ℝ) ^ 4) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc (8 * exp 6 / (27 * (n : ℝ) ^ 4)) ^ ν ≤ 1 := pow_le_one₀ (by positivity) hq
      _ ≤ 8 := by norm_num

/-- **(20.3), numerical part**: `C(ν)(ν+1)!·5e³(e³/(3n⁵))^ν/(2^{n+3}n²) ≤ ½(4e²)^{n−ν}`
for `1 ≤ ν < n`. -/
theorem g203_le (n ν : ℕ) (hn : 2 ≤ n) (hν : 1 ≤ ν) (hνn : ν < n) :
    C192 n ν * (ν + 1).factorial *
        (5 * exp 3 * (exp 3 / (3 * (n : ℝ) ^ 5)) ^ ν / (2 ^ (n + 3) * (n : ℝ) ^ 2)) ≤
      1 / 2 * (4 * exp 1 ^ 2) ^ (n - ν) := by
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hC0 : 0 ≤ C192 n ν := by
    unfold C192
    have : 0 < Real.Gamma ((ν : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have : 0 ≤ (2 * (n : ℝ) / Real.pi) ^ ((ν : ℝ) / 2) :=
      Real.rpow_nonneg (by have := Real.pi_pos; positivity) _
    positivity
  set E : ℝ := exp 3 / (3 * (n : ℝ) ^ 5) with hE
  set q : ℝ := 8 * exp 6 / (27 * (n : ℝ) ^ 4) with hq
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  -- the square of the left-hand side
  have hCsq := C192_sq_le n ν
  have hf1 : (ν.factorial : ℝ) ^ 3 ≤ ((n : ℝ) ^ 3) ^ ν := by
    rw [← pow_mul, mul_comm 3 ν, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (factorial_le_pow_of_le hνn.le) 3
  have hf2 : ((ν + 1).factorial : ℝ) ^ 2 ≤ ((n : ℝ) ^ 2) ^ ν * (n : ℝ) ^ 2 := by
    rw [← pow_mul, ← pow_add, mul_comm 2 ν, ← add_one_mul, pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (factorial_le_pow_of_le hνn) 2
  have hL : (C192 n ν * (ν + 1).factorial * (5 * exp 3 * E ^ ν / (2 ^ (n + 3) * (n : ℝ) ^ 2))) ^ 2
      ≤ ((8 * n / 3) ^ ν * ((n : ℝ) ^ 3) ^ ν * 2 ^ n) * (((n : ℝ) ^ 2) ^ ν * (n : ℝ) ^ 2) *
        (5 * exp 3 * E ^ ν / (2 ^ (n + 3) * (n : ℝ) ^ 2)) ^ 2 := by
    rw [mul_pow, mul_pow]
    gcongr
    calc C192 n ν ^ 2 ≤ (8 * n / 3) ^ ν * (ν.factorial : ℝ) ^ 3 * 2 ^ n := hCsq
      _ ≤ _ := by gcongr
  have e6 : exp 6 = exp 3 ^ 2 := by rw [← exp_natCast_mul]; norm_num
  have eL : ((8 * n / 3) ^ ν * ((n : ℝ) ^ 3) ^ ν * 2 ^ n) * (((n : ℝ) ^ 2) ^ ν * (n : ℝ) ^ 2) *
        (5 * exp 3 * E ^ ν / (2 ^ (n + 3) * (n : ℝ) ^ 2)) ^ 2 =
      25 * exp 6 * q ^ ν / (64 * 2 ^ n * (n : ℝ) ^ 2) := by
    have hqE : (8 * n / 3) * (n : ℝ) ^ 3 * (n : ℝ) ^ 2 * E ^ 2 = q := by
      rw [hE, hq, e6]; field_simp; ring
    have hqν' : q ^ ν = (8 * n / 3) ^ ν * ((n : ℝ) ^ 3) ^ ν * ((n : ℝ) ^ 2) ^ ν * (E ^ ν) ^ 2 := by
      rw [← hqE]; ring_nf
    rw [hqν', e6]
    field_simp
    ring
  rw [eL] at hL
  refine hL.trans ?_
  -- compare with `(½(4e²)^{n−ν})² ≥ 4e⁴`
  have hqν := q203_pow_le n ν hn hνn hν
  have hk : 1 ≤ n - ν := by omega
  have he1 := exp_one_gt_d9
  have he1' := exp_one_lt_d9
  have h4 : 1 ≤ 4 * exp 1 ^ 2 := by nlinarith
  have hR : 4 * exp 1 ^ 2 ≤ (4 * exp 1 ^ 2) ^ (n - ν) := le_self_pow₀ h4 (by omega)
  have h2n : (4 : ℝ) ≤ 2 ^ n := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have hn2 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have e6' : exp 6 = exp 1 ^ 6 := by rw [← exp_natCast_mul]; norm_num
  have hd : (1024 : ℝ) ≤ 64 * 2 ^ n * (n : ℝ) ^ 2 := by nlinarith
  calc 25 * exp 6 * q ^ ν / (64 * 2 ^ n * (n : ℝ) ^ 2) ≤ 25 * exp 6 * 8 / 1024 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have := exp_pos 6
        nlinarith [mul_le_mul_of_nonneg_left hqν (by positivity : (0 : ℝ) ≤ 25 * exp 6)]
    _ ≤ (1 / 2 * (4 * exp 1 ^ 2)) ^ 2 := by
        rw [e6']
        have hx : exp 1 ^ 2 ≤ 7.39 := by nlinarith
        have hx0 : 0 < exp 1 ^ 2 := by positivity
        have : exp 1 ^ 6 = (exp 1 ^ 2) ^ 2 * exp 1 ^ 2 := by ring
        rw [this]
        nlinarith [mul_pos hx0 hx0]
    _ ≤ (1 / 2 * (4 * exp 1 ^ 2) ^ (n - ν)) ^ 2 := by gcongr

end Matveev
