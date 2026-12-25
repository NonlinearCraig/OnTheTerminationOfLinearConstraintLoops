module

public import Matveev.Baker.Lemma7Numerics

/-!
# Baker's Chapter 3: the choice of parameters

Blueprint C11b. We take `m = 4D + 5`, `J_max = a(m − 1)`, `M = 8(N+1)m`, `k = W = 2^{aM}`,
`L = 2^{a(M − 2m)}` and `Y_c = (L+1)^{N+1}(L+2)`, and show that the numerical conditions of
`lemma7` (`HN1`, `HN9`, the bound on `Y_c`) and of `exists_int_relation`
(`(N+1) L B_ℓ < 2πk`, and the range of `l`) hold as soon as `a` exceeds four explicit
constants (`params_ok`); such `a` exist (`exists_a`).

The key estimate is for `HN9`: every term on the left is at most `C9 · W^{2N+4}`
(`L + 2 ≤ W`, `Y_c ≤ W^{N+2}`, `a ≤ W`), while the right side is at least
`2^{aJ} T = 2^{aM + (a−1)J} ≥ 2^a W^{2N+4}` once `a ≥ M(2N+3) + 2`.
-/

@[expose] public section

open Real Finset

namespace Matveev.Baker

/-- The size constant of the left side of (N9), per unit `W^{2N+4}`. -/
noncomputable def C9 (N D M : ℕ) (g cP Ga : ℝ) : ℝ :=
  (M + 1) * log 2 + (N + 1) * log Ga +
    (D : ℝ) ^ (N + 2) * ((N + 3) * g + g * cP + (M + 6) * log 2 + (N + 1) * log Ga) +
    ((N + 3) * g + g * cP + 2)

/-- The range of the vanishing at `l/k` given by `lemma7` covers what `exists_int_relation`
needs. -/
lemma lrange_ok {N L h : ℕ} (hh : 1 ≤ h) :
    (L + 1) ^ (N + 1) * (h * (L + 1) + 1) ≤ h * ((L + 1) ^ (N + 1) * (L + 2)) := by
  rw [mul_left_comm]
  refine Nat.mul_le_mul_left _ ?_
  have : h * (L + 2) = h * (L + 1) + h := by ring
  omega

/-- Large enough `a` exist. -/
lemma exists_a (n₀ : ℕ) (c₂ c₃ c₄ : ℝ) :
    ∃ a : ℕ, n₀ ≤ a ∧ c₂ < a ∧ c₃ ≤ a ∧ c₄ < a := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max (max c₂ c₃) c₄)
  refine ⟨max n n₀, le_max_right _ _, ?_, ?_, ?_⟩ <;>
  · have : (n : ℝ) ≤ (max n n₀ : ℕ) := by exact_mod_cast le_max_left _ _
    have := le_max_left (max c₂ c₃) c₄
    have := le_max_right (max c₂ c₃) c₄
    have := le_max_left c₂ c₃
    have := le_max_right c₂ c₃
    linarith

set_option maxHeartbeats 1000000 in
-- one long chain of explicit estimates
/-- **The parameters of Theorem 3.1** (blueprint C11b). -/
theorem params_ok {N D a m Jmax Yc : ℕ} {CK Ga g Bℓ Bd Hα : ℝ}
    (hGa : 1 ≤ Ga) (hg : 0 ≤ g) (hcP : 0 ≤ cP6 N CK Ga)
    (hm : m = 4 * D + 5) (hJ : Jmax = a * (m - 1))
    (hYc : Yc = (2 ^ (a * (mexp N m - 2 * m)) + 1) ^ (N + 1) *
      (2 ^ (a * (mexp N m - 2 * m)) + 2))
    (ha1 : mexp N m * (2 * N + 3) + 2 ≤ a)
    (ha2 : 2 * (18 * ((D : ℝ) + 1) + Q6 D N CK Ga g Bℓ Bd Hα) < a)
    (ha3 : 2 * (7 + (N + 1) * Bℓ) ≤ (a : ℝ))
    (ha4 : C9 N D (mexp N m) g (cP6 N CK Ga) Ga < a) :
    1 ≤ a ∧ 2 ≤ m ∧ 1 ≤ Jmax ∧ Jmax ≤ a * (m - 1) ∧
    (2 * ((D : ℝ) + 1) * ((a + 1) * log 2 + 8) + Q6 D N CK Ga g Bℓ Bd Hα < m * a * log 2) ∧
    ((Yc : ℝ) ≤ ((2 ^ (a * mexp N m) : ℕ) : ℝ) * 2 ^ (a * (Jmax + 1))) ∧
    (Z9 N ((D * (2 ^ (a * mexp N m) * D) ^ (N + 1) : ℕ) : ℝ) (a * mexp N m : ℕ)
          (2 ^ (a * (mexp N m - 2 * m)) : ℕ) Yc (2 ^ (a * mexp N m) : ℕ) g
          (cP6 N CK Ga) Ga +
        (N + 3) * g + g * ((2 ^ (a * mexp N m) : ℕ) : ℝ) * cP6 N CK Ga + 2 <
      (2 : ℝ) ^ (a * Jmax) * ((2 ^ (a * mexp N m - Jmax) : ℕ) : ℝ) *
        (m * a * log 2 - 6 * log 2 - (N + 1) * Bℓ)) ∧
    (((N : ℝ) + 1) * ((2 ^ (a * (mexp N m - 2 * m)) : ℕ) : ℝ) * Bℓ <
      2 * Real.pi * ((2 ^ (a * mexp N m) : ℕ) : ℝ)) := by
  have hMm : mexp N m = 8 * (N + 1) * m := rfl
  obtain ⟨M, hM⟩ : ∃ M, M = mexp N m := ⟨_, rfl⟩
  rw [← hM] at hYc ha1 ha4 ⊢
  have hm2 : 2 ≤ m := by omega
  have hM2m : 2 * m ≤ M := by rw [hM, hMm]; nlinarith
  have hM1 : 1 ≤ M := by omega
  have ha : 1 ≤ a := by omega
  have hJa : a ≤ Jmax := by rw [hJ]; exact Nat.le_mul_of_pos_right a (by omega)
  have hJ1 : 1 ≤ Jmax := ha.trans hJa
  have hl2 := log_two_lt_one
  have hl2' : 1 / 2 ≤ log (2 : ℝ) := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at this ⊢; linarith
  have hlG : 0 ≤ log Ga := log_nonneg hGa
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have haX : (a : ℝ) / 2 ≤ a * log 2 := by
    have : (a : ℝ) * (1 / 2) ≤ a * log 2 := mul_le_mul_of_nonneg_left (by linarith) ha0
    linarith
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hmaX : (a : ℝ) * log 2 ≤ m * a * log 2 := by
    rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) hm1
  -- (N1)
  have HN1 : 2 * ((D : ℝ) + 1) * ((a + 1) * log 2 + 8) + Q6 D N CK Ga g Bℓ Bd Hα <
      m * a * log 2 := by
    rw [hm]; push_cast
    have h1 : 0 ≤ (D : ℝ) * (a * log 2) := by positivity
    have h2 : (D : ℝ) * log 2 ≤ D := mul_le_of_le_one_right (Nat.cast_nonneg _) hl2.le
    linarith
  -- the bracket of (N9)
  have hbr : 1 ≤ (m : ℝ) * a * log 2 - 6 * log 2 - (N + 1) * Bℓ := by linarith
  -- the scale `W = 2^{aM}` and `L`
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = (2 : ℝ) ^ (a * M) := ⟨_, rfl⟩
  obtain ⟨Lr, hLr⟩ : ∃ Lr : ℝ, Lr = (2 : ℝ) ^ (a * (M - 2 * m)) := ⟨_, rfl⟩
  have hkc : ((2 ^ (a * M) : ℕ) : ℝ) = W := by rw [hW]; push_cast; rfl
  have hLc : ((2 ^ (a * (M - 2 * m)) : ℕ) : ℝ) = Lr := by rw [hLr]; push_cast; rfl
  have hWL : W = Lr * 2 ^ (a * (2 * m)) := by
    rw [hW, hLr, ← pow_add, ← mul_add, Nat.sub_add_cancel hM2m]
  have h2a : (2 : ℝ) ^ a ≤ 2 ^ (a * (2 * m)) :=
    pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right a (by omega))
  have h4 : (4 : ℝ) ≤ 2 ^ (a * (2 * m)) := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (a * (2 * m)) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
  have hLr1 : 1 ≤ Lr := by rw [hLr]; exact one_le_pow₀ (by norm_num)
  have hL2W : Lr + 2 ≤ W := by
    rw [hWL]; nlinarith
  have hW1 : 1 ≤ W := by linarith
  have hW0 : 0 < W := by linarith
  have ha2a : (a : ℝ) < 2 ^ a := by exact_mod_cast Nat.lt_two_pow_self
  have haW : (a : ℝ) ≤ W := by
    rw [hW]
    exact ha2a.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right a hM1))
  -- `Y_c ≤ W^{N+2}`
  have hYr : (Yc : ℝ) = (Lr + 1) ^ (N + 1) * (Lr + 2) := by
    rw [hYc, ← hLc]; push_cast; ring
  have hY0 : (0 : ℝ) ≤ Yc := Nat.cast_nonneg _
  have hYW : (Yc : ℝ) ≤ W ^ (N + 2) := by
    rw [hYr, pow_succ W]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) _) hL2W (by linarith)
      (by positivity)
  refine ⟨ha, hm2, hJ1, hJ.le, HN1, ?_, ?_, ?_⟩
  · -- `Y_c ≤ k 2^{a(J+1)}`
    rw [hkc]
    have hMN : M * (N + 1) ≤ Jmax + 1 := by
      have : M * (N + 1) ≤ M * (2 * N + 3) := Nat.mul_le_mul_left _ (by omega)
      omega
    calc (Yc : ℝ) ≤ W ^ (N + 2) := hYW
      _ = W * 2 ^ (a * (M * (N + 1))) := by
          rw [hW, ← pow_mul, ← pow_add]; congr 1; ring
      _ ≤ W * 2 ^ (a * (Jmax + 1)) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ hMN)) hW0.le
  · -- (N9)
    rw [hkc, hLc]
    have hDp : ((D * (2 ^ (a * M) * D) ^ (N + 1) : ℕ) : ℝ) = (D : ℝ) ^ (N + 2) * W ^ (N + 1) := by
      rw [hW]; push_cast; ring
    rw [hDp]
    set e : ℝ := ((a * M : ℕ) : ℝ) with he
    set cP := cP6 N CK Ga with hcPdef
    set Y : ℝ := (Yc : ℝ) with hY
    have heW : e ≤ M * W := by
      rw [he]; push_cast; rw [mul_comm]
      exact mul_le_mul_of_nonneg_left haW (Nat.cast_nonneg _)
    have he0 : 0 ≤ e := Nat.cast_nonneg _
    set V : ℝ := W ^ (2 * N + 4) with hV
    have hWk : ∀ i j : ℕ, i ≤ j → W ^ i ≤ W ^ j := fun i j hij ↦ pow_le_pow_right₀ hW1 hij
    have hV3 : W ^ (N + 1) * W ^ (N + 3) = V := by rw [hV, ← pow_add]; ring_nf
    have hW2V : W ^ 2 ≤ V := hWk _ _ (by omega)
    have hW3V : W ^ (N + 3) ≤ V := hWk _ _ (by omega)
    have h1V : 1 ≤ V := one_le_pow₀ hW1
    have hWN3 : W ≤ W ^ (N + 3) := by simpa using hWk 1 (N + 3) (by omega)
    have h1N3 : 1 ≤ W ^ (N + 3) := one_le_pow₀ hW1
    have hWN2 : W ≤ W ^ (N + 2) := by simpa using hWk 1 (N + 2) (by omega)
    have h1N2 : 1 ≤ W ^ (N + 2) := one_le_pow₀ hW1
    have hYL : Y * Lr ≤ W ^ (N + 3) := by
      calc Y * Lr ≤ W ^ (N + 2) * W := mul_le_mul hYW (by linarith) (by linarith) (by positivity)
        _ = W ^ (N + 3) := by ring
    have hYk : Y / W ≤ W ^ (N + 2) := (div_le_self hY0 hW1).trans hYW
    have hYk0 : 0 ≤ Y / W := div_nonneg hY0 hW0.le
    -- the terms
    have t1 : (Lr + 1) * ((e + 1) * log 2) ≤ (M + 1) * log 2 * V := by
      have : (Lr + 1) * (e + 1) ≤ (M + 1) * V := by
        calc (Lr + 1) * (e + 1) ≤ W * ((M + 1) * W) :=
              mul_le_mul (by linarith) (by linarith [show ((M : ℝ) + 1) * W = M * W + W by ring])
                (by linarith) (by linarith)
          _ = (M + 1) * W ^ 2 := by ring
          _ ≤ (M + 1) * V := mul_le_mul_of_nonneg_left hW2V (by positivity)
      have hl0 : 0 ≤ log (2 : ℝ) := log_two_pos'.le
      calc (Lr + 1) * ((e + 1) * log 2) = ((Lr + 1) * (e + 1)) * log 2 := by ring
        _ ≤ ((M + 1) * V) * log 2 := mul_le_mul_of_nonneg_right this hl0
        _ = _ := by ring
    have t2 : (N + 1) * (Y * Lr) * log Ga ≤ (N + 1) * log Ga * V := by
      have : Y * Lr ≤ V := hYL.trans hW3V
      have : (N + 1) * (Y * Lr) ≤ (N + 1) * V := mul_le_mul_of_nonneg_left this (by positivity)
      calc (N + 1) * (Y * Lr) * log Ga ≤ ((N + 1) * V) * log Ga :=
            mul_le_mul_of_nonneg_right this hlG
        _ = _ := by ring
    have s1 : (N + 3) * g ≤ (N + 3) * g * W ^ (N + 3) :=
      le_mul_of_one_le_right (by positivity) h1N3
    have s2 : g * W * cP ≤ g * cP * W ^ (N + 3) := by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_left hWN3 (by positivity)
    have s3 : (Lr + 1) * (log 2 * (e + 5 + Y / W)) ≤ (M + 6) * log 2 * W ^ (N + 3) := by
      have hS : e + 5 + Y / W ≤ (M + 6) * W ^ (N + 2) := by
        have : (M : ℝ) * W ≤ M * W ^ (N + 2) := mul_le_mul_of_nonneg_left hWN2 (by positivity)
        linarith
      have hl0 : 0 ≤ log (2 : ℝ) := log_two_pos'.le
      calc (Lr + 1) * (log 2 * (e + 5 + Y / W)) ≤ W * (log 2 * ((M + 6) * W ^ (N + 2))) :=
            mul_le_mul (by linarith) (mul_le_mul_of_nonneg_left hS hl0) (by positivity)
              (by linarith)
        _ = (M + 6) * log 2 * W ^ (N + 3) := by ring
    have s4 : (N + 1) * (Y * Lr) * log Ga ≤ (N + 1) * log Ga * W ^ (N + 3) := by
      have : (N + 1) * (Y * Lr) ≤ (N + 1) * W ^ (N + 3) :=
        mul_le_mul_of_nonneg_left hYL (by positivity)
      calc (N + 1) * (Y * Lr) * log Ga ≤ ((N + 1) * W ^ (N + 3)) * log Ga :=
            mul_le_mul_of_nonneg_right this hlG
        _ = _ := by ring
    have t3 : (D : ℝ) ^ (N + 2) * W ^ (N + 1) * ((N + 3) * g + g * W * cP +
        (Lr + 1) * (log 2 * (e + 5 + Y / W)) + (N + 1) * (Y * Lr) * log Ga) ≤
        (D : ℝ) ^ (N + 2) * ((N + 3) * g + g * cP + (M + 6) * log 2 + (N + 1) * log Ga) * V := by
      rw [← hV3]
      have hX : (N + 3) * g + g * W * cP + (Lr + 1) * (log 2 * (e + 5 + Y / W)) +
          (N + 1) * (Y * Lr) * log Ga ≤
          ((N + 3) * g + g * cP + (M + 6) * log 2 + (N + 1) * log Ga) * W ^ (N + 3) := by
        linear_combination s1 + s2 + s3 + s4
      have hP : 0 ≤ (D : ℝ) ^ (N + 2) * W ^ (N + 1) := by positivity
      calc _ ≤ (D : ℝ) ^ (N + 2) * W ^ (N + 1) *
            (((N + 3) * g + g * cP + (M + 6) * log 2 + (N + 1) * log Ga) * W ^ (N + 3)) :=
            mul_le_mul_of_nonneg_left hX hP
        _ = _ := by ring
    have t4 : (N + 3) * g + g * W * cP + 2 ≤ ((N + 3) * g + g * cP + 2) * V := by
      have : g * W * cP ≤ g * cP * V := by
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_left (hWN3.trans hW3V) (by positivity)
      have h' : (N + 3) * g + 2 ≤ ((N + 3) * g + 2) * V :=
        le_mul_of_one_le_right (by positivity) h1V
      linear_combination this + h'
    have hLHS : Z9 N ((D : ℝ) ^ (N + 2) * W ^ (N + 1)) e Lr Y W g cP Ga +
        (N + 3) * g + g * W * cP + 2 ≤ C9 N D M g cP Ga * V := by
      unfold Z9 C9
      linear_combination t1 + t2 + t3 + t4
    -- the right side
    have hexp : a * M * (2 * N + 4) + a ≤ a * Jmax + (a * M - Jmax) := by
      have hJM : Jmax ≤ a * M := by rw [hJ]; exact Nat.mul_le_mul_left _ (by omega)
      have hsplit : a * Jmax = Jmax + (a - 1) * Jmax := by
        conv_lhs => rw [show a = (a - 1) + 1 by omega]
        ring
      have hbig : a * (M * (2 * N + 3) + 1) ≤ (a - 1) * Jmax := by
        rw [mul_comm a]
        exact Nat.mul_le_mul (by omega) hJa
      have hid : a * M * (2 * N + 4) + a = a * M + a * (M * (2 * N + 3) + 1) := by ring
      omega
    have hR : 2 ^ a * V ≤ (2 : ℝ) ^ (a * Jmax) * ((2 ^ (a * M - Jmax) : ℕ) : ℝ) := by
      push_cast
      rw [← pow_add, hV, hW, ← pow_mul, ← pow_add]
      refine pow_le_pow_right₀ (by norm_num) ?_
      rw [show a * M * (2 * N + 4) + a = a + a * M * (2 * N + 4) by ring] at hexp
      exact hexp
    have hV0 : 0 < V := by linarith
    have hRpos : 0 ≤ (2 : ℝ) ^ (a * Jmax) * ((2 ^ (a * M - Jmax) : ℕ) : ℝ) := by positivity
    calc _ ≤ C9 N D M g cP Ga * V := hLHS
      _ < 2 ^ a * V := mul_lt_mul_of_pos_right (ha4.trans ha2a) hV0
      _ ≤ (2 : ℝ) ^ (a * Jmax) * ((2 ^ (a * M - Jmax) : ℕ) : ℝ) := hR
      _ ≤ _ := le_mul_of_one_le_right hRpos hbr
  · -- `(N+1) L B_ℓ < 2πk`
    rw [hkc, hLc]
    have hNB : ((N : ℝ) + 1) * Bℓ < 2 ^ a := by linarith
    have hLr0 : 0 < Lr := by linarith
    calc ((N : ℝ) + 1) * Lr * Bℓ = Lr * (((N : ℝ) + 1) * Bℓ) := by ring
      _ < Lr * 2 ^ a := mul_lt_mul_of_pos_left hNB hLr0
      _ ≤ Lr * 2 ^ (a * (2 * m)) := mul_le_mul_of_nonneg_left h2a hLr0.le
      _ = W := hWL.symm
      _ ≤ 2 * Real.pi * W := le_mul_of_one_le_left hW0.le (by linarith [Real.two_le_pi])

end Matveev.Baker
