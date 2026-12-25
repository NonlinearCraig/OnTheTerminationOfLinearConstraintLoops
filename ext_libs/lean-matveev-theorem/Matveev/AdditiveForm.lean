module

public import Matveev.Cor23
public import Matveev.RealReduction
public import Matveev.StatementCheck

/-!
# Matveev's Corollary 2.3 in full

`matveev_additive` is [M], Corollary 2.3, with both branches of the minimum in (2.6),

`C₁(n, χ) = min {χ⁻¹ (en/2)^χ 30^{n+3} n^{3.5}, 2^{6n+20}}`,

with the logarithms on arbitrary branches, also if `σ(K) ⊆ ℝ`, and with `B = max |b_j|`.
([M] has a weighted `B`, at most this one.) `matveev_cor23`, from which the contract is proved, has only the first
branch, and real logarithms if `σ(K) ⊆ ℝ`.

* `two_Cn_le_two_pow`: the second branch of (21.7), `2 C(n, χ) max{1, n/6} C₀(n, 1) ≤ 2^{6n+20}` for `n ≥ 2`.
* `cor23_of_const`: the proof of `matveev_cor23`, with the constant as a parameter.
* `reduce` (`Matveev/RealReduction.lean`) removes the conditions on the logarithms.
-/

@[expose] public section

open NumberField Height Real Finset

namespace Matveev

/-! ### The second branch of (21.7) -/

/-- The polynomial side of `two_Cn_le_two_pow`. -/
noncomputable def polyB (x : ℝ) : ℝ :=
  x * (2 * x + 5) * (x + 2) * (x + 1) * max 1 (x / 6) * (7.15 * x + 7) * (6.2832 * x + 47.2)

lemma polyB_succ {x : ℝ} (hx : 12 ≤ x) : polyB (x + 1) ≤ 2.16 * polyB x := by
  obtain ⟨t, rfl⟩ : ∃ t, x = 12 + t := ⟨x - 12, by ring⟩
  have ht : 0 ≤ t := by linarith
  unfold polyB
  rw [max_eq_right (by linarith), max_eq_right (by linarith), ← sub_nonneg]
  ring_nf
  positivity

lemma polyB_le (m : ℕ) (hm : 2 ≤ m) : polyB m ≤ 281000 * 2.1653 ^ m := by
  rcases Nat.lt_or_ge m 12 with h | h
  · interval_cases m <;> norm_num [polyB, max_def]
  · induction m, h using Nat.le_induction with
    | base => norm_num [polyB, max_def]
    | succ k hk ih =>
      have hk' : (12 : ℝ) ≤ k := by exact_mod_cast hk
      have h1 := polyB_succ hk'
      have h2 := ih (by omega)
      have h3 : (0 : ℝ) < 2.1653 ^ k := by positivity
      push_cast
      rw [pow_succ]
      nlinarith

set_option maxHeartbeats 1000000 in
-- one chain of explicit estimates
/-- The second branch of (21.7): `2 C(n, χ) max{1, n/6} C₀(n, 1) ≤ 2^{6n+20}` for `n ≥ 2`. -/
theorem two_Cn_le_two_pow {m χ : ℕ} (hm : 2 ≤ m) (hχ : χ = 1 ∨ χ = 2) :
    2 * Cn m χ * max 1 ((m : ℝ) / 6) * C0 m 1 ≤ 2 ^ (6 * m + 20) := by
  set x : ℝ := (m : ℝ) with hxdef
  have hx2 : (2 : ℝ) ≤ x := by rw [hxdef]; exact_mod_cast hm
  have hx0 : 0 < x := by linarith
  have he1 := exp_one_lt_d9
  have he2 := exp_one_gt_d9
  have he0 : 0 < exp 1 := exp_pos 1
  set F : ℝ := (1 / (χ : ℝ)) * (exp 1 * x / 2) ^ χ with hF
  have hF0 : 0 ≤ F := by rw [hF]; positivity
  have hFle : F ≤ exp 1 ^ 2 * x ^ 2 / 8 := by
    rw [hF]
    rcases hχ with rfl | rfl
    · rw [Nat.cast_one, pow_one, div_one, one_mul]
      have h1 : 4 ≤ exp 1 * x := by nlinarith
      nlinarith [mul_pos he0 hx0]
    · push_cast
      apply le_of_eq
      ring
  set M : ℝ := max 1 (x / 6) with hM
  have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  set c0 : ℝ := C0 m 1 with hc0
  have hc0' : c0 ≤ 7.15 * x + 7 := by
    rw [hc0, C0_one m (by omega)]
    have := log_le_half x hx0
    rw [← hxdef]; linarith
  have hc00 : 0 ≤ c0 := le_trans (by norm_num) (C0_one_ge m (by omega))
  set K : ℝ := 16 * (1 / (m.factorial : ℝ)) * exp 1 ^ m * (2 * x + 1 + 2 * χ) * (x + 2) *
    (4 ^ (m + 1) * (x + 1) ^ (m + 1)) with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hCn : Cn m χ = F * K := by
    have hχ0 : (χ : ℝ) ≠ 0 := by rcases hχ with rfl | rfl <;> norm_num
    rw [Cn, hF, hK, mul_pow]
    field_simp
    rw [hxdef]
    ring
  have hst := Stirling.le_factorial_stirling m
  rw [← hxdef] at hst
  have hsq : 0 < √(2 * π * x) := Real.sqrt_pos.mpr (by positivity)
  have hfact : 1 / (m.factorial : ℝ) ≤ exp 1 ^ m / (√(2 * π * x) * x ^ m) := by
    rw [div_pow] at hst
    have hpos : 0 < √(2 * π * x) * (x ^ m / exp 1 ^ m) := by positivity
    calc 1 / (m.factorial : ℝ) ≤ 1 / (√(2 * π * x) * (x ^ m / exp 1 ^ m)) :=
          one_div_le_one_div_of_le hpos hst
      _ = exp 1 ^ m / (√(2 * π * x) * x ^ m) := by field_simp
  have hsp := succ_pow_le m (by omega)
  rw [← hxdef] at hsp
  have hχ5 : 2 * x + 1 + 2 * (χ : ℝ) ≤ 2 * x + 5 := by
    rcases hχ with rfl | rfl <;> norm_num <;> linarith
  set Q : ℝ := (2 * x + 5) * (x + 2) * (x + 1) with hQ
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hKle : K ≤ 64 * exp 1 * (4 * exp 1 ^ 2) ^ m * Q / √(2 * π * x) := by
    calc K ≤ 16 * (exp 1 ^ m / (√(2 * π * x) * x ^ m)) * exp 1 ^ m * (2 * x + 5) * (x + 2) *
          (4 ^ (m + 1) * (exp 1 * (x + 1) * x ^ m)) := by
          rw [hK]
          gcongr
      _ = 64 * exp 1 * (4 * exp 1 ^ 2) ^ m * Q / √(2 * π * x) := by
          rw [mul_pow, ← pow_mul, pow_succ, hQ]
          field_simp
          ring
  -- `1/√y ≤ (y + c²)/(2cy)` with `c = 6.87`
  have hroot : 1 / √(2 * π * x) ≤ (6.2832 * x + 47.2) / (86.32 * x) := by
    have hy : √(2 * π * x) ^ 2 = 2 * π * x := Real.sq_sqrt (by positivity)
    have hpi1 := pi_gt_d4
    have hpi2 := pi_lt_d4
    rw [div_le_div_iff₀ hsq (by positivity), one_mul]
    have hamgm : 2 * 6.87 * √(2 * π * x) ≤ √(2 * π * x) ^ 2 + 6.87 ^ 2 := by
      nlinarith [sq_nonneg (√(2 * π * x) - 6.87)]
    rw [hy] at hamgm
    -- multiply by `√y`: `2 c y ≤ (y + c²) √y`
    have h2 : 2 * 6.87 * (2 * π * x) ≤ (2 * π * x + 6.87 ^ 2) * √(2 * π * x) := by
      have := mul_le_mul_of_nonneg_right hamgm hsq.le
      have hself : √(2 * π * x) * √(2 * π * x) = 2 * π * x := Real.mul_self_sqrt (by positivity)
      calc 2 * 6.87 * (2 * π * x) = 2 * 6.87 * (√(2 * π * x) * √(2 * π * x)) := by rw [hself]
        _ = 2 * 6.87 * √(2 * π * x) * √(2 * π * x) := by ring
        _ ≤ _ := this
    have h3 : 86.32 * x ≤ 2 * 6.87 * (2 * π * x) := by nlinarith
    have h4 : 2 * π * x + 6.87 ^ 2 ≤ 6.2832 * x + 47.2 := by nlinarith
    exact h3.trans (h2.trans (mul_le_mul_of_nonneg_right h4 hsq.le))
  have he3 : exp 1 ^ 3 ≤ 20.08554 := by
    calc exp 1 ^ 3 ≤ 2.7182818286 ^ 3 := by gcongr
      _ ≤ 20.08554 := by norm_num
  have h64 : (4 * exp 1 ^ 2) ^ m * 2.1653 ^ m ≤ 64 ^ m := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith) m
  have hpoly := polyB_le m hm
  rw [← hxdef] at hpoly
  have hE : (0 : ℝ) ≤ (4 * exp 1 ^ 2) ^ m := by positivity
  have hpB0 : 0 ≤ polyB x := by unfold polyB; positivity
  rw [hCn]
  calc 2 * (F * K) * M * c0
      ≤ 2 * (exp 1 ^ 2 * x ^ 2 / 8 * (64 * exp 1 * (4 * exp 1 ^ 2) ^ m * Q / √(2 * π * x))) * M *
          (7.15 * x + 7) := by gcongr
    _ = 16 * exp 1 ^ 3 * (4 * exp 1 ^ 2) ^ m * x ^ 2 * Q * M * (7.15 * x + 7) *
          (1 / √(2 * π * x)) := by ring
    _ ≤ 16 * exp 1 ^ 3 * (4 * exp 1 ^ 2) ^ m * x ^ 2 * Q * M * (7.15 * x + 7) *
          ((6.2832 * x + 47.2) / (86.32 * x)) := by gcongr
    _ = exp 1 ^ 3 * (16 / 86.32) * (4 * exp 1 ^ 2) ^ m * polyB x := by
        rw [polyB, hQ, hM]
        field_simp
    _ ≤ 20.08554 * (16 / 86.32) * (4 * exp 1 ^ 2) ^ m * (281000 * 2.1653 ^ m) := by gcongr
    _ = 20.08554 * (16 / 86.32) * 281000 * ((4 * exp 1 ^ 2) ^ m * 2.1653 ^ m) := by ring
    _ ≤ 2 ^ 20 * 64 ^ m := by
        have : (0 : ℝ) ≤ (4 * exp 1 ^ 2) ^ m * 2.1653 ^ m := by positivity
        have h5 : (20.08554 : ℝ) * (16 / 86.32) * 281000 ≤ 2 ^ 20 := by norm_num
        gcongr
    _ = 2 ^ (6 * m + 20) := by
        rw [pow_add, pow_mul, show (2 : ℝ) ^ 6 = 64 by norm_num]
        ring

/-! ### Corollary 2.3 -/

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 1000000 in
-- one assembly of explicit facts
/-- Corollary 2.3 with any constant `C` that satisfies the two conditions used in its proof (the proof is that of
`matveev_cor23`). -/
theorem cor23_of_const (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (C : ℝ) (hC : 24300 * 30 ^ Fintype.card ι ≤ C)
    (hC2 : 2 ≤ Fintype.card ι →
      2 * Cn (Fintype.card ι) (chi σ) * max 1 ((Fintype.card ι : ℝ) / 6) * C0 (Fintype.card ι) 1 ≤ C)
    (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hℓ0 : ∀ j, ℓ j ≠ 0)
    (hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0)
    (b : ι → ℤ) (A : ι → ℝ)
    (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j ∧ 0.16 ≤ A j)
    (B : ℝ) (hB : ∀ j, (|b j| : ℝ) ≤ B) (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) :
    -(C * (Module.finrank ℚ K : ℝ) ^ 2 *
        log (exp 1 * Module.finrank ℚ K) * log (exp 1 * B) * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  set D : ℝ := (Module.finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast Module.finrank_pos
  have hD0 : (0 : ℝ) < D := by linarith
  set m := Fintype.card ι with hm
  set Ω := ∏ j, A j with hΩ
  have hA16 : ∀ j, 0.16 ≤ A j := fun j ↦ (hA j).2.2
  have hA0 : ∀ j, 0 < A j := fun j ↦ (by norm_num : (0 : ℝ) < 0.16).trans_le (hA16 j)
  have hΩ0 : 0 < Ω := prod_pos fun j _ ↦ hA0 j
  have hΩm : (0.16 : ℝ) ^ m ≤ Ω := by
    have := pow_card_le_prod_real (univ : Finset ι) A (by norm_num) (fun j _ ↦ hA16 j)
    rwa [card_univ] at this
  have h6Ω : 1 ≤ 6.25 ^ m * Ω := by
    have : (6.25 : ℝ) ^ m * 0.16 ^ m = 1 := by rw [← mul_pow]; norm_num
    calc (1 : ℝ) = 6.25 ^ m * 0.16 ^ m := this.symm
      _ ≤ 6.25 ^ m * Ω := mul_le_mul_of_nonneg_left hΩm (by positivity)
  -- `n ≥ 1` and `B ≥ 1`
  obtain ⟨j₁, hj₁⟩ : ∃ j, b j ≠ 0 := by
    by_contra h
    push Not at h
    exact hΛ (by simp [h])
  have hm1 : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨j₁⟩
  have hB1 : (1 : ℝ) ≤ B :=
    (by exact_mod_cast Int.one_le_abs hj₁ : (1 : ℝ) ≤ |(b j₁ : ℝ)|).trans (hB j₁)
  have hB0 : (0 : ℝ) < B := by linarith
  set LD := log (exp 1 * D) with hLD
  set LB := log (exp 1 * B) with hLB
  have hLD1 : 1 ≤ LD := by
    rw [hLD, log_exp_one_mul hD0]; have := log_nonneg hD1; linarith
  have hLB1 : 1 ≤ LB := by
    rw [hLB, log_exp_one_mul hB0]; have := log_nonneg hB1; linarith
  have hχ := chi_eq_one_or_two σ
  have hC1 : 24300 * 30 ^ m ≤ C := hC
  have hC0 : 0 ≤ C := le_trans (by positivity) hC1
  have hl2 := log_two_lt_d9
  have hl20 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hD2 : D ≤ D ^ 2 := by nlinarith
  -- the right-hand side is at least `24300 · 30^n · D Ω`
  have hR : 24300 * 30 ^ m * (D * Ω) ≤ C * D ^ 2 * LD * LB * Ω := by
    have h1 : D * Ω ≤ D ^ 2 * LD * LB * Ω := by
      have : D ≤ D ^ 2 * LD * LB := by
        have : 1 ≤ LD * LB := one_le_mul_of_one_le_of_one_le hLD1 hLB1
        nlinarith
      exact mul_le_mul_of_nonneg_right this hΩ0.le
    calc 24300 * 30 ^ m * (D * Ω) ≤ C * (D ^ 2 * LD * LB * Ω) :=
          mul_le_mul hC1 h1 (by positivity) hC0
      _ = _ := by ring
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · -- `n = 1`: `|Λ| ≥ |ln α|`
    have hm1' : m = 1 := by omega
    obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.mp hm1'
    have hsum : ∀ f : ι → ℂ, ∑ i, f i = f j := fun f ↦ by
      rw [Fintype.sum_eq_single j (fun i hi ↦ absurd (hj i) hi)]
    have hbj : b j ≠ 0 := by rwa [← hj j₁]
    have hΩj : Ω = A j := by
      rw [hΩ, Fintype.prod_eq_single j (fun i hi ↦ absurd (hj i) hi)]
    have hlv := liouville_form σ α ℓ hℓ (fun _ ↦ 1) A (fun i ↦ (hA i).1)
      (by rw [hsum]; simpa using hℓ0 j)
    have hsumR : ∑ i, A i = A j := Fintype.sum_eq_single j (fun i hi ↦ absurd (hj i) hi)
    simp only [Int.cast_one, abs_one, one_mul] at hlv
    rw [hsumR, hsum] at hlv
    rw [hsum]
    rw [← hD] at hlv
    have hge : log ‖ℓ j‖ ≤ log ‖(b j : ℂ) * ℓ j‖ := by
      rw [norm_mul, Complex.norm_intCast]
      refine log_le_log (norm_pos_iff.mpr (hℓ0 j)) ?_
      have : (1 : ℝ) ≤ |(b j : ℝ)| := by exact_mod_cast Int.one_le_abs hbj
      nlinarith [norm_nonneg (ℓ j)]
    have hfin : (D + 1) * log 2 + A j < 24300 * 30 ^ m * (D * Ω) := by
      rw [hΩj, hm1', pow_one]
      have := hA0 j
      have := hA16 j
      nlinarith
    linarith
  · -- `n ≥ 2`
    by_cases hsmall : B < 1.5 * D * LD
    · -- Liouville
      have hlv := liouville_form σ α ℓ hℓ b A (fun i ↦ (hA i).1) hΛ
      rw [← hD] at hlv
      have hsumA := sum_le_prod A hA16
      rw [← hm, ← hΩ] at hsumA
      have hbA : ∑ j, |(b j : ℝ)| * A j ≤ B * (m * 6.25 ^ m * Ω) := by
        calc ∑ j, |(b j : ℝ)| * A j ≤ ∑ j, B * A j :=
              sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hB j) (hA0 j).le
          _ = B * ∑ j, A j := by rw [mul_sum]
          _ ≤ B * (m * 6.25 ^ m * Ω) := mul_le_mul_of_nonneg_left hsumA hB0.le
      -- `6.25^n (1.4 + 1.5 n) ≤ 1.4 · 30^n`
      have hbern : (1.4 : ℝ) + 1.5 * m ≤ 1.4 * 4.8 ^ m := by
        have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 3.8) m
        norm_num at this
        nlinarith
      have h30 : (6.25 : ℝ) ^ m * 4.8 ^ m = 30 ^ m := by rw [← mul_pow]; norm_num
      have hX : ((D + 1) * log 2 + ∑ j, |(b j : ℝ)| * A j) ≤
          1.4 * 30 ^ m * (LD * (D * Ω)) := by
        have e1 : (D + 1) * log 2 ≤ 1.4 * D * (6.25 ^ m * Ω) := by nlinarith
        have e2 : B * (m * 6.25 ^ m * Ω) ≤ 1.5 * D * LD * m * (6.25 ^ m * Ω) := by
          have := mul_le_mul_of_nonneg_right hsmall.le
            (by positivity : (0 : ℝ) ≤ m * 6.25 ^ m * Ω)
          nlinarith
        have e3 : 1.4 * D * (6.25 ^ m * Ω) + 1.5 * D * LD * m * (6.25 ^ m * Ω) ≤
            LD * D * Ω * (6.25 ^ m * (1.4 + 1.5 * m)) := by
          have : 1.4 * D * (6.25 ^ m * Ω) ≤ 1.4 * LD * D * (6.25 ^ m * Ω) := by
            have : 0 ≤ 1.4 * D * (6.25 ^ m * Ω) := by positivity
            nlinarith
          nlinarith
        have e4 : LD * D * Ω * (6.25 ^ m * (1.4 + 1.5 * m)) ≤
            LD * D * Ω * (1.4 * 30 ^ m) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [← h30]
          calc (6.25 : ℝ) ^ m * (1.4 + 1.5 * m) ≤ 6.25 ^ m * (1.4 * 4.8 ^ m) :=
                mul_le_mul_of_nonneg_left hbern (by positivity)
            _ = 1.4 * (6.25 ^ m * 4.8 ^ m) := by ring
        nlinarith
      have hY : 1.4 * 30 ^ m * (LD * (D * Ω)) < C * D ^ 2 * LD * LB * Ω := by
        have hLD0 : 0 < LD := by linarith
        have hpos : 0 < 30 ^ m * (LD * (D * Ω)) := by positivity
        have h1 : LD * (D * Ω) ≤ D ^ 2 * LD * LB * Ω := by
          have hDL : D ≤ D ^ 2 * LB := hD2.trans (le_mul_of_one_le_right (by positivity) hLB1)
          calc LD * (D * Ω) ≤ LD * (D ^ 2 * LB * Ω) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hDL hΩ0.le) hLD0.le
            _ = D ^ 2 * LD * LB * Ω := by ring
        calc 1.4 * 30 ^ m * (LD * (D * Ω)) < 24300 * 30 ^ m * (LD * (D * Ω)) := by
              nlinarith
          _ ≤ C * (D ^ 2 * LD * LB * Ω) :=
              mul_le_mul hC1 h1 (by positivity) hC0
          _ = C * D ^ 2 * LD * LB * Ω := by ring
      linarith
    · -- Theorem 2.2
      push Not at hsmall
      have : Nonempty ι := ⟨j₁⟩
      obtain ⟨j₀, -, hj₀⟩ := exists_max_image univ A univ_nonempty
      have hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀ := fun j ↦
        mul_le_mul (hB j) (hj₀ j (mem_univ j)) (hA0 j).le hB0.le
      have h22 := matveev_thm22 σ α ℓ hℓ hℓ0 hreal b A hA j₀ B hB1 hBw hΛ
      rw [← hD, ← hm, ← hΩ] at h22
      have hW := W0_le hB1 hD1 hsmall
      rw [← hLB] at hW
      have hW0 := W0_nonneg hB1 hD1 (D := D)
      have hC0D := C0_le m hm1 hD1
      rw [← hLD] at hC0D
      have hC00 := C0_nonneg m hm1 hD1
      have h217 := hC2 hm2
      have hCn0 := Cn_nonneg m (chi σ)
      have hM0 : (0 : ℝ) ≤ max 1 ((m : ℝ) / 6) := le_trans zero_le_one (le_max_left _ _)
      have hT0 : 0 ≤ D ^ 2 * Ω := by positivity
      have hcmp : Cn m (chi σ) * max 1 ((m : ℝ) / 6) * C0 m D * W0 B D * D ^ 2 * Ω ≤
          C * D ^ 2 * LD * LB * Ω := by
        calc Cn m (chi σ) * max 1 ((m : ℝ) / 6) * C0 m D * W0 B D * D ^ 2 * Ω
            = (Cn m (chi σ) * max 1 ((m : ℝ) / 6)) * C0 m D * W0 B D * (D ^ 2 * Ω) := by ring
          _ ≤ (Cn m (chi σ) * max 1 ((m : ℝ) / 6)) * (C0 m 1 * LD) * (2 * LB) * (D ^ 2 * Ω) := by
              have hX0 : 0 ≤ Cn m (chi σ) * max 1 ((m : ℝ) / 6) := mul_nonneg hCn0 hM0
              have hside : 0 ≤ Cn m (chi σ) * max 1 ((m : ℝ) / 6) * (C0 m 1 * LD) :=
                mul_nonneg hX0 (mul_nonneg (by linarith [C0_one_ge m hm1]) (by linarith))
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (mul_le_mul_of_nonneg_left hC0D hX0) hW hW0 hside) hT0
          _ = (2 * Cn m (chi σ) * max 1 ((m : ℝ) / 6) * C0 m 1) * (D ^ 2 * LD * LB * Ω) := by
              ring
          _ ≤ C * (D ^ 2 * LD * LB * Ω) :=
              mul_le_mul_of_nonneg_right h217 (by positivity)
          _ = _ := by ring
      linarith

/-- `C₁(n, χ)` of [M] (2.6), with both branches. -/
noncomputable def C1min (m χ : ℕ) : ℝ := min (C1 m χ) (2 ^ (6 * m + 20))

lemma C1min_ge {m χ : ℕ} (hm : 1 ≤ m) (hχ : χ = 1 ∨ χ = 2) : 24300 * 30 ^ m ≤ C1min m χ := by
  refine le_min (C1_ge hm hχ) ?_
  have h : (30 : ℝ) ^ m ≤ 64 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
  calc (24300 : ℝ) * 30 ^ m ≤ 2 ^ 20 * 64 ^ m := by gcongr; norm_num
    _ = 2 ^ (6 * m + 20) := by
        rw [pow_add, pow_mul, show (2 : ℝ) ^ 6 = 64 by norm_num]; ring

/-- Dropping terms costs `6.25` each, and the constant gains at least `30`. -/
lemma C1min_drop {m n χ : ℕ} (hmn : m ≤ n) :
    C1min m χ * 6.25 ^ (n - m) ≤ C1min n χ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [Nat.add_sub_cancel_left]
  have hle : (m : ℝ) ≤ ((m + k : ℕ) : ℝ) := by exact_mod_cast hmn
  have hχ0 : (0 : ℝ) ≤ 1 / (χ : ℝ) := by positivity
  refine le_min ?_ ?_
  · calc C1min m χ * 6.25 ^ k ≤ C1 m χ * 30 ^ k :=
          mul_le_mul (min_le_left _ _) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
            (by positivity) (C1_nonneg _ _)
      _ = (1 / (χ : ℝ)) * (exp 1 * m / 2) ^ χ * 30 ^ (m + k + 3) * (m : ℝ) ^ (3.5 : ℝ) := by
          rw [C1, show m + k + 3 = m + 3 + k by ring, pow_add _ (m + 3) k]; ring
      _ ≤ C1 (m + k) χ := by
          rw [C1]
          gcongr
  · calc C1min m χ * 6.25 ^ k ≤ 2 ^ (6 * m + 20) * 64 ^ k :=
          mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ (by norm_num) (by norm_num) k)
            (by positivity) (by positivity)
      _ = 2 ^ (6 * (m + k) + 20) := by
          rw [show 6 * (m + k) + 20 = 6 * m + 20 + 6 * k by ring, pow_add _ (6 * m + 20),
            pow_mul (2 : ℝ) 6 k, show (2 : ℝ) ^ 6 = 64 by norm_num]

/-- **Matveev 2000, Corollary 2.3**, for any logarithms `ℓ_j ≠ 0` of `σ α_j`, with both branches of (2.6). -/
theorem matveev_additive_of_le (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (b : ι → ℤ) (A : ι → ℝ)
    (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j ∧ 0.16 ≤ A j)
    (B : ℝ) (hB : ∀ j, (|b j| : ℝ) ≤ B) (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) :
    -(C1min (Fintype.card ι) (chi σ) * (Module.finrank ℚ K : ℝ) ^ 2 *
        log (exp 1 * Module.finrank ℚ K) * log (exp 1 * B) * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  set D : ℝ := (Module.finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast Module.finrank_pos
  obtain ⟨j₁, hj₁⟩ : ∃ j, b j ≠ 0 := by
    by_contra h
    push Not at h
    exact hΛ (by simp [h])
  have hB1 : (1 : ℝ) ≤ B :=
    (by exact_mod_cast Int.one_le_abs hj₁ : (1 : ℝ) ≤ |(b j₁ : ℝ)|).trans (hB j₁)
  have hA0 : ∀ j, 0 < A j := fun j ↦ (by norm_num : (0 : ℝ) < 0.16).trans_le (hA j).2.2
  have hP0 : 0 < ∏ j, A j := prod_pos fun j _ ↦ hA0 j
  have hLD : 0 < log (exp 1 * D) := by
    rw [log_exp_one_mul (by linarith)]; have := log_nonneg hD1; linarith
  have hLB : 0 < log (exp 1 * B) := by
    rw [log_exp_one_mul (by linarith)]; have := log_nonneg hB1; linarith
  have hχ := chi_eq_one_or_two σ
  have hn1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j₁⟩
  have hCpos : 0 < C1min (Fintype.card ι) (chi σ) :=
    lt_of_lt_of_le (by positivity) (C1min_ge hn1 hχ)
  rcases reduce σ α ℓ hℓ b hΛ with h | ⟨s, α', ℓ', h1, h2, h3, h4, h5, h6, h7⟩
  · refine lt_trans (neg_lt_zero.mpr ?_) h
    positivity
  · -- Corollary 2.3 for the terms in `s`
    have hsum : ∑ j : s, (b j : ℂ) * ℓ' j = ∑ j ∈ s, (b j : ℂ) * ℓ' j :=
      sum_coe_sort s fun j ↦ (b j : ℂ) * ℓ' j
    have hs : 1 ≤ s.card := by
      rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
      rintro rfl
      exact h6 (by simp)
    have key := cor23_of_const σ (ι := s) (C1min s.card (chi σ))
      (by rw [Fintype.card_coe]; exact C1min_ge hs hχ)
      (fun hm ↦ by
        rw [Fintype.card_coe] at hm ⊢
        exact le_min (two_Cn_le_C1 hm hχ) (two_Cn_le_two_pow hm hχ))
      (fun j ↦ α' j) (fun j ↦ ℓ' j) (fun j ↦ h1 j) (fun j ↦ h2 j j.2) (fun h j ↦ h3 h j)
      (fun j ↦ b j) (fun j ↦ A j)
      (fun j ↦ ⟨(h4 j).trans_le (hA j).1, (h5 j).trans (hA j).2.1, (hA j).2.2⟩) B (fun j ↦ hB j)
      (by rw [hsum]; exact h6)
    rw [hsum, prod_coe_sort s A] at key
    have hprod : ∏ j ∈ s, A j ≤ (∏ j, A j) * 6.25 ^ (Fintype.card ι - s.card) := by
      rw [← prod_mul_prod_compl s A, mul_assoc]
      refine le_mul_of_one_le_right (prod_pos fun j _ ↦ hA0 j).le ?_
      have hc : (0.16 : ℝ) ^ (Fintype.card ι - s.card) ≤ ∏ j ∈ sᶜ, A j := by
        rw [← card_compl]
        exact pow_card_le_prod_real sᶜ A (by norm_num) (fun j _ ↦ (hA j).2.2)
      calc (1 : ℝ) = 0.16 ^ (Fintype.card ι - s.card) * 6.25 ^ (Fintype.card ι - s.card) := by
            rw [← mul_pow]; norm_num
        _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)
    have hcard : s.card ≤ Fintype.card ι := card_le_univ s
    have hCs : 0 < C1min s.card (chi σ) := lt_of_lt_of_le (by positivity) (C1min_ge hs hχ)
    have hCP : C1min s.card (chi σ) * ∏ j ∈ s, A j ≤
        C1min (Fintype.card ι) (chi σ) * ∏ j, A j := by
      calc C1min s.card (chi σ) * ∏ j ∈ s, A j
          ≤ C1min s.card (chi σ) * ((∏ j, A j) * 6.25 ^ (Fintype.card ι - s.card)) := by gcongr
        _ = C1min s.card (chi σ) * 6.25 ^ (Fintype.card ι - s.card) * ∏ j, A j := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (C1min_drop hcard) hP0.le
    have hT : 0 ≤ D ^ 2 * log (exp 1 * D) * log (exp 1 * B) := by positivity
    have hcmp := mul_le_mul_of_nonneg_right hCP hT
    have hlog : log ‖∑ j ∈ s, (b j : ℂ) * ℓ' j‖ ≤ log ‖∑ j, (b j : ℂ) * ℓ j‖ :=
      log_le_log (norm_pos_iff.mpr h6) h7
    refine lt_of_le_of_lt ?_ (key.trans_le hlog)
    nlinarith

/-- **Matveev 2000, Corollary 2.3**, in the form in which the
[Tau Ceti roadmap](https://github.com/TauCetiProject/TauCetiRoadmap) (Apache-2.0,
`DiophantineApproximationAndTranscendence`, `Transcendence.LogarithmicForms.matveev`) states it as a target. The
statement is theirs. -/
theorem matveev_additive {n : ℕ} (_hn : 1 ≤ n) {K : Type*} [Field K] [NumberField K] (ι : K →+* ℂ)
    (α : Fin n → K) (l : Fin n → ℂ) (hl : ∀ j, Complex.exp (l j) = ι (α j)) (_hl0 : ∀ j, l j ≠ 0)
    (b : Fin n → ℤ) (hΛ : ∑ j, (b j : ℂ) * l j ≠ 0) (A : Fin n → ℝ)
    (hA : ∀ j, max (Module.finrank ℚ K * absLogHeight₁ (α j)) (max ‖l j‖ 0.16) ≤ A j)
    (κ : ℕ) [Decidable (∀ x : K, (ι x).im = 0)]
    (hκ : κ = if ∀ x : K, (ι x).im = 0 then 1 else 2) :
    -(min ((1 / (κ : ℝ)) * (Real.exp 1 * n / 2) ^ κ * 30 ^ (n + 3) * (n : ℝ) ^ (3.5 : ℝ))
          (2 ^ (6 * n + 20))) * (Module.finrank ℚ K : ℝ) ^ 2 * (∏ j, A j) *
        Real.log (Real.exp 1 * Module.finrank ℚ K) *
        Real.log (Real.exp 1 * ((Finset.univ.sup fun j ↦ (b j).natAbs : ℕ) : ℝ)) <
      Real.log ‖∑ j, (b j : ℂ) * l j‖ := by
  have hχ : κ = chi ι := by
    rw [hκ, chi]
    split_ifs <;> rfl
  subst hχ
  simp only [max_le_iff] at hA
  have h := matveev_additive_of_le ι α l hl b A
    (fun j ↦ ⟨(StatementCheck.logHeight₁_eq_finrank_mul (α j)).trans_le (hA j).1, (hA j).2.1,
      (hA j).2.2⟩) ((univ.sup fun j ↦ (b j).natAbs : ℕ) : ℝ)
    (fun i ↦ by
      have h : (b i).natAbs ≤ univ.sup fun j ↦ (b j).natAbs :=
        le_sup (f := fun j ↦ (b j).natAbs) (mem_univ i)
      calc (|b i| : ℝ) = (((b i).natAbs : ℕ) : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
        _ ≤ _ := by exact_mod_cast h) hΛ
  rw [Fintype.card_fin, C1min, C1] at h
  refine lt_of_eq_of_lt ?_ h
  ring

end Matveev
