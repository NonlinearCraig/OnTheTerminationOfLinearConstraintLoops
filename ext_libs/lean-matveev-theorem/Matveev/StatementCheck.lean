module

public import Matveev.StatementSigned
public import Matveev.HeightBaseChange

/-!
# Checks for readers of `Matveev/Statement.lean`

Nothing in the proof of Matveev's theorem uses this file. It is for a reader who wants to know whether
the contract says what the literature says (`docs/blueprint/statement-review.md`):

* the constants, written without real exponents (`C_eq`, `CReal_eq`);
* the height: the sum over places (`logHeight₁_eq_places`), the comparison with Mathlib's *absolute*
  height (`logHeight₁_eq_finrank_mul`), and its values at rational numbers, square roots of two and
  roots of unity;
* Theorem 9.4 of Bugeaud–Mignotte–Siksek in its own form, with the absolute height, a maximum and
  `B = max |bⱼ|`, deduced from the contract (`bms`, `bms_real`);
* an example with numbers: `2 ^ a * 3 ^ b - 1` (`two_three`).
-/

@[expose] public section

open NumberField Height Real Finset

namespace Matveev.StatementCheck

/-! ### The constants -/

/-- `C(n) = 3 · 30^(n+4) · (n+1)^5 · √(n+1)`. -/
theorem C_eq (n : ℕ) : C n = 3 * 30 ^ (n + 4) * (((n : ℝ) + 1) ^ 5 * √((n : ℝ) + 1)) := by
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [C, show (5.5 : ℝ) = ((5 : ℕ) : ℝ) + 1 / 2 by norm_num, rpow_add h, rpow_natCast, sqrt_eq_rpow]

/-- `C_ℝ(n) = 1.4 · 30^(n+3) · n^4 · √n` for `n ≥ 1`. -/
theorem CReal_eq {n : ℕ} (hn : 0 < n) :
    CReal n = 1.4 * 30 ^ (n + 3) * ((n : ℝ) ^ 4 * √(n : ℝ)) := by
  have h : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [CReal, show (4.5 : ℝ) = ((4 : ℕ) : ℝ) + 1 / 2 by norm_num, rpow_add h, rpow_natCast,
    sqrt_eq_rpow]

/-! ### The height -/

variable {K : Type*} [Field K] [NumberField K]

/-- `logHeight₁ x` is the sum of `log⁺ |x|_v` over the places of `K`, real places counted once and
complex ones twice. It is not divided by the degree. (Mathlib's `NumberField.logHeight₁_eq`.) -/
theorem logHeight₁_eq_places (x : K) :
    logHeight₁ x =
      (∑ v : InfinitePlace K, v.mult * log⁺ (v x)) + ∑ᶠ v : FinitePlace K, log⁺ (v x) :=
  NumberField.logHeight₁_eq x

/-- `logHeight₁ x = D · h(x)`, with `D = [K : ℚ]` and `h` Mathlib's absolute logarithmic height, which is
computed in the field `ℚ(x)`. -/
theorem logHeight₁_eq_finrank_mul (x : K) :
    logHeight₁ x = Module.finrank ℚ K * absLogHeight₁ x := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {x}) :=
    IntermediateField.adjoin.finiteDimensional hx
  have : NumberField (IntermediateField.adjoin ℚ {x}) := {}
  set d : ℝ := (Module.finrank ℚ (IntermediateField.adjoin ℚ {x}) : ℝ) with hd
  have hd0 : d ≠ 0 := by
    have : 0 < Module.finrank ℚ (IntermediateField.adjoin ℚ {x}) := Module.finrank_pos
    rw [hd]
    positivity
  have key := HeightBaseChange.logHeight₁_ringHom'
    (algebraMap (IntermediateField.adjoin ℚ {x}) K) (IntermediateField.AdjoinSimple.gen ℚ x)
  rw [IntermediateField.AdjoinSimple.algebraMap_gen] at key
  have habs : absLogHeight₁ x = d⁻¹ * logHeight₁ (IntermediateField.AdjoinSimple.gen ℚ x) := by
    rw [absLogHeight₁, absMulHeight₁, dite_eq_left hx,
      log_rpow (lt_of_lt_of_le one_pos (one_le_mulHeight₁ _)), ← logHeight₁_eq_log_mulHeight₁]
  rw [habs, ← mul_assoc, mul_comm _ d⁻¹, mul_assoc, ← key, ← hd, ← mul_assoc, inv_mul_cancel₀ hd0,
    one_mul]

/-- For a rational number in lowest terms, the height is `log max (|numerator|, denominator)`. -/
theorem logHeight₁_rat (q : ℚ) : logHeight₁ q = log (max q.num.natAbs q.den : ℕ) :=
  Rat.logHeight₁_eq_log_max q

/-- If `x² = 2` in a number field of degree `D`, then `logHeight₁ x = (D/2) log 2`. So the absolute height is
`(1/2) log 2`, as it should be. -/
theorem logHeight₁_sqrt_two (x : K) (hx : x ^ 2 = 2) :
    logHeight₁ x = Module.finrank ℚ K / 2 * log 2 := by
  have h2 : logHeight₁ (2 : K) = Module.finrank ℚ K * log 2 := by
    have h := HeightBaseChange.logHeight₁_ringHom' (algebraMap ℚ K) 2
    have hq : logHeight₁ (2 : ℚ) = log 2 := by
      have := Rat.logHeight₁_natCast 2
      simpa using this
    rw [map_ofNat, hq, Module.finrank_self, Nat.cast_one, one_mul] at h
    exact h
  have h := logHeight₁_pow x 2
  rw [hx, h2] at h
  push_cast at h
  linarith

/-- Roots of unity have height `0`. -/
theorem logHeight₁_root_of_unity (x : K) {m : ℕ} (hm : 0 < m) (hx : x ^ m = 1) :
    logHeight₁ x = 0 := by
  have h := logHeight₁_pow x m
  rw [hx, logHeight₁_one] at h
  have hm' : (m : ℝ) ≠ 0 := by positivity
  simpa [hm'] using h.symm

/-! ### Theorem 9.4 of Bugeaud–Mignotte–Siksek, in its own form -/

private lemma abs_le_sup {n : ℕ} (b : Fin n → ℤ) (i : Fin n) :
    (|b i| : ℝ) ≤ ((univ.sup fun j ↦ (b j).natAbs : ℕ) : ℝ) := by
  have h : (b i).natAbs ≤ univ.sup fun j ↦ (b j).natAbs :=
    le_sup (f := fun j ↦ (b j).natAbs) (mem_univ i)
  calc (|b i| : ℝ) = (((b i).natAbs : ℕ) : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
    _ ≤ _ := by exact_mod_cast h

/-- **BMS, Theorem 9.4**, general case: `h` is the absolute logarithmic height, `log` is the principal branch,
`Aⱼ ≥ max {D h(αⱼ), |log αⱼ|, 0.16}`, `B = max |bⱼ|` and `Λ = α₁^b₁ ⋯ αₙ^bₙ − 1 ≠ 0` in `ℂ`. -/
theorem bms (σ : K →+* ℂ) {n : ℕ} (hn : 1 ≤ n) (α : Fin n → K) (hα : ∀ j, α j ≠ 0) (b : Fin n → ℤ)
    (A : Fin n → ℝ) (D : ℕ) (hD : D = Module.finrank ℚ K)
    (hA : ∀ j, max (max (D * absLogHeight₁ (α j)) ‖Complex.log (σ (α j))‖) 0.16 ≤ A j)
    (B : ℕ) (hB : B = univ.sup fun j ↦ (b j).natAbs)
    (Λ : ℂ) (hΛ : Λ = (∏ j, σ (α j) ^ b j) - 1) (hΛ0 : Λ ≠ 0) :
    log ‖Λ‖ > -3 * 30 ^ (n + 4) * ((n : ℝ) + 1) ^ (5.5 : ℝ) * (D : ℝ) ^ 2 * (1 + log D)
      * (1 + log (n * B)) * ∏ j, A j := by
  subst hD hB
  simp only [max_le_iff] at hA
  have hσ : σ (∏ j, α j ^ b j) = ∏ j, σ (α j) ^ b j := by
    rw [map_prod]
    exact prod_congr rfl fun j _ ↦ map_zpow₀ σ _ _
  have h := matveev σ hn α hα b A
    (fun j ↦ ⟨(logHeight₁_eq_finrank_mul (α j)).trans_le (hA j).1.1, (hA j).1.2, (hA j).2⟩)
    _ (abs_le_sup b) (fun h1 ↦ hΛ0 (by rw [hΛ, ← hσ, h1, map_one, sub_self]))
  simp only [C] at h
  rw [hσ, ← hΛ] at h
  refine lt_of_eq_of_lt ?_ h
  ring

/-- **BMS, Theorem 9.4**, real case, for a real embedding and nonzero `αⱼ` of either sign. The hypothesis has
`|log αⱼ|` with the principal (complex) logarithm, as in BMS. `matveev_real_signed` asks less of a negative
`αⱼ`: it has `|log |αⱼ||`. -/
theorem bms_real (σ : K →+* ℝ) {n : ℕ} (hn : 1 ≤ n) (α : Fin n → K) (hα : ∀ j, α j ≠ 0)
    (b : Fin n → ℤ) (A : Fin n → ℝ) (D : ℕ) (hD : D = Module.finrank ℚ K)
    (hA : ∀ j, max (max (D * absLogHeight₁ (α j)) ‖Complex.log (σ (α j))‖) 0.16 ≤ A j)
    (B : ℕ) (hB : B = univ.sup fun j ↦ (b j).natAbs)
    (Λ : ℝ) (hΛ : Λ = (∏ j, σ (α j) ^ b j) - 1) (hΛ0 : Λ ≠ 0) :
    log |Λ| > -1.4 * 30 ^ (n + 3) * (n : ℝ) ^ (4.5 : ℝ) * (D : ℝ) ^ 2 * (1 + log D)
      * (1 + log B) * ∏ j, A j := by
  subst hD hB
  simp only [max_le_iff] at hA
  have hσ : σ (∏ j, α j ^ b j) = ∏ j, σ (α j) ^ b j := by
    rw [map_prod]
    exact prod_congr rfl fun j _ ↦ map_zpow₀ σ _ _
  have hlog : ∀ x : ℝ, |log x| ≤ ‖Complex.log (x : ℂ)‖ := fun x ↦ by
    have h := Complex.abs_re_le_norm (Complex.log (x : ℂ))
    rwa [Complex.log_re, Complex.norm_real, Real.norm_eq_abs, log_abs] at h
  have h := matveev_real_signed σ hn α hα b A
    (fun j ↦ ⟨(logHeight₁_eq_finrank_mul (α j)).trans_le (hA j).1.1, (hlog _).trans (hA j).1.2,
      (hA j).2⟩)
    _ (abs_le_sup b) (fun h1 ↦ hΛ0 (by rw [hΛ, ← hσ, h1, map_one, sub_self]))
  simp only [CReal] at h
  rw [hσ, ← hΛ] at h
  refine lt_of_eq_of_lt ?_ h
  ring

/-! ### An example with numbers -/

/-- For integers `a`, `b` that are not both `0`:
`log |2^a · 3^b − 1| > −1.4 · 30^5 · 2^4.5 · (1 + log max(|a|, |b|)) · log 2 · log 3`. -/
theorem two_three (a b : ℤ) (h : (2 : ℚ) ^ a * 3 ^ b ≠ 1) :
    -(1.4 * 30 ^ 5 * 2 ^ (4.5 : ℝ) * (1 + log (max |a| |b| : ℤ)) * (log 2 * log 3))
      < log |(2 : ℝ) ^ a * 3 ^ b - 1| := by
  have hl2 : (0.16 : ℝ) ≤ log 2 := by have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hl23 : log 2 ≤ log 3 := log_le_log (by norm_num) (by norm_num)
  have hq2 : logHeight₁ (2 : ℚ) = log 2 := by simpa using Rat.logHeight₁_natCast 2
  have hq3 : logHeight₁ (3 : ℚ) = log 3 := by simpa using Rat.logHeight₁_natCast 3
  have key := matveev_real (algebraMap ℚ ℝ) (n := 2) (by norm_num) ![2, 3]
    (by intro i; fin_cases i <;> simp) ![a, b] ![log 2, log 3]
    (by
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero, map_ofNat, hq2]
        exact ⟨le_rfl, (abs_of_nonneg (by linarith)).le, hl2⟩
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_ofNat, hq3]
        exact ⟨le_rfl, (abs_of_nonneg (by linarith)).le, by linarith⟩)
    ((max |a| |b| : ℤ) : ℝ)
    (by
      intro i
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        exact_mod_cast le_max_left |a| |b|
      · simp only [Fin.mk_one, Matrix.cons_val_one]
        exact_mod_cast le_max_right |a| |b|)
    (by simpa [Fin.prod_univ_two] using h)
  simp only [CReal, Module.finrank_self, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    map_mul, map_zpow₀, map_ofNat, Nat.cast_one, log_one, add_zero, one_pow, mul_one,
    Nat.cast_ofNat] at key
  exact key

end Matveev.StatementCheck
