module

public import Matveev.BinomialPoly
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# A common multiple of `x + 1, …, x + k`

Blueprint C1, last part (Baker, *Transcendental Number Theory*, Ch. 3, Lemma 1:
`v(x; k) = lcm(x+1, …, x+k) ≤ (c (x+k)/k)^{2k}`). We use the common multiple

`V(x; k) = C(x + k, k) · lcm(1, …, k)`        (`binomCommonMultiple`),

which is as good for Baker's purposes:

* `add_dvd_binomCommonMultiple`: each `x + i` (`1 ≤ i ≤ k`) divides `V(x; k)`. By Kummer's
  theorem, if `p^e ∣ x + i` then `C(x+k, k)` has at least `e − ⌊log_p k⌋` carries, and
  `ν_p lcm(1..k) = ⌊log_p k⌋`.
* `log_binomCommonMultiple_le`: `log V(x; k) ≤ k (log((x+k)/k) + 8)`, from
  `C(x+k, k) ≤ (e(x+k)/k)^k` and Chebyshev's `log lcm(1..k) = ψ(k) ≤ (log 4 + 4) k`.

Together with `exists_pow_mul_binomDelta_eq` this gives the integrality statement of Baker's
Lemma 1 with a denominator of the right size.
-/

@[expose] public section

open Nat Finset

namespace Matveev

/-- **Kummer's bound.** If `1 ≤ i ≤ k` and `p` is prime, then
`ν_p(x + i) ≤ ν_p C(x + k, k) + ⌊log_p k⌋`. -/
lemma factorization_add_le (x k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) {p : ℕ} (hp : p.Prime) :
    (x + i).factorization p ≤ ((x + k).choose k).factorization p + p.log k := by
  set e := (x + i).factorization p
  set f := p.log k
  set b := max e (p.log (x + k)) + 1
  rw [factorization_choose' hp (show p.log (x + k) < b by omega)]
  suffices h : Ioc f e ⊆ (Ico 1 b).filter (fun j ↦ p ^ j ≤ k % p ^ j + x % p ^ j) by
    have := card_le_card h
    rw [Nat.card_Ioc] at this
    omega
  intro j hj
  rw [mem_Ioc] at hj
  rw [mem_filter, mem_Ico]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  have hP : 0 < p ^ j := pow_pos hp.pos j
  have hkP : k < p ^ j :=
    (lt_pow_succ_log_self hp.one_lt k).trans_le (Nat.pow_le_pow_right hp.pos (by omega))
  have hdvd : p ^ j ∣ x + i := (hp.pow_dvd_iff_le_factorization (by omega)).mpr hj.2
  rw [Nat.mod_eq_of_lt hkP]
  have hr : x % p ^ j < p ^ j := Nat.mod_lt _ hP
  have h2 : p ^ j ∣ x % p ^ j + i := by
    have := Nat.div_add_mod x (p ^ j)
    have h3 : x + i = p ^ j * (x / p ^ j) + (x % p ^ j + i) := by omega
    rw [h3] at hdvd
    exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hdvd
  obtain ⟨c, hc⟩ := h2
  rcases c with _ | _ | c
  · simp at hc; omega
  · simp at hc; omega
  · nlinarith

/-- Baker's common multiple `V(x; k) = C(x + k, k) · lcm(1, …, k)` of `x + 1, …, x + k`. -/
def binomCommonMultiple (x k : ℕ) : ℕ := (x + k).choose k * Nat.lcmUpto k

lemma binomCommonMultiple_pos (x k : ℕ) : 0 < binomCommonMultiple x k :=
  Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.lcmUpto_pos k)

/-- Each `x + i` with `1 ≤ i ≤ k` divides `V(x; k)`. -/
theorem add_dvd_binomCommonMultiple (x k i : ℕ) (hi1 : 1 ≤ i) (hik : i ≤ k) :
    x + i ∣ binomCommonMultiple x k := by
  have h0 : (x + k).choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
  rw [binomCommonMultiple, ← Nat.factorization_le_iff_dvd (by omega)
    (mul_ne_zero h0 (Nat.lcmUpto_ne_zero k))]
  intro p
  rw [Nat.factorization_mul h0 (Nat.lcmUpto_ne_zero k), add_apply]
  by_cases hp : p.Prime
  · rw [Nat.factorization_lcmUpto k hp]
    exact factorization_add_le x k i hi1 hik hp
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- **Size of the common multiple.** For `k ≥ 1`, `log V(x; k) ≤ k (log((x+k)/k) + 8)`. -/
theorem log_binomCommonMultiple_le (x k : ℕ) (hk : 1 ≤ k) :
    Real.log (binomCommonMultiple x k) ≤ k * (Real.log ((x + k) / k) + 8) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hxk : (0 : ℝ) < x + k := by positivity
  -- `C(x+k, k) ≤ ((x+k)/k)^k e^k`
  have hchoose : (((x + k).choose k : ℕ) : ℝ) ≤ ((x + k) / k : ℝ) ^ k * Real.exp k := by
    have h1 : (((x + k).choose k : ℕ) : ℝ) ≤ ((x + k : ℕ) : ℝ) ^ k / k.factorial :=
      Nat.choose_le_pow_div k (x + k)
    have h2 : (k : ℝ) ^ k / k.factorial ≤ Real.exp k :=
      Real.pow_div_factorial_le_exp (k : ℝ) hk0.le k
    calc (((x + k).choose k : ℕ) : ℝ) ≤ ((x + k : ℕ) : ℝ) ^ k / k.factorial := h1
      _ = ((x + k) / k : ℝ) ^ k * ((k : ℝ) ^ k / k.factorial) := by
          push_cast
          rw [div_pow]
          field_simp
      _ ≤ ((x + k) / k : ℝ) ^ k * Real.exp k := by gcongr
  have hc0 : (0 : ℝ) < ((x + k).choose k : ℕ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hlogc : Real.log (((x + k).choose k : ℕ) : ℝ) ≤ k * Real.log ((x + k) / k) + k := by
    have := Real.log_le_log hc0 hchoose
    rwa [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp] at this
  -- `log lcm(1..k) = ψ(k) ≤ (log 4 + 4) k ≤ 7k`
  have hlcm : Real.log (Nat.lcmUpto k : ℝ) ≤ 7 * k := by
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    have h := Chebyshev.psi_le_const_mul_self (x := (k : ℝ)) hk0.le
    have h4 : Real.log 4 ≤ 3 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4); linarith
    nlinarith
  rw [binomCommonMultiple, Nat.cast_mul, Real.log_mul hc0.ne'
    (by exact_mod_cast (Nat.lcmUpto_pos k).ne')]
  linarith

/-- **Baker's Lemma 1, integrality with a small denominator.** For `x ∈ ℕ` and `k ≥ 1`,
`V(x; k)^m Δ(x; k, l, m)` is a natural number, where `log V(x; k) ≤ k (log((x+k)/k) + 8)`. -/
theorem exists_binomCommonMultiple_pow_mul_binomDelta_eq (R : Type*) [Field R] [CharZero R]
    (k l m x : ℕ) :
    ∃ n : ℕ, (binomCommonMultiple x k : R) ^ m * binomDelta R k l m x = n :=
  exists_pow_mul_binomDelta_eq k l m x _ fun i hi ↦ by
    simpa [add_assoc] using add_dvd_binomCommonMultiple x k (i + 1) (by omega) (by omega)

end Matveev
