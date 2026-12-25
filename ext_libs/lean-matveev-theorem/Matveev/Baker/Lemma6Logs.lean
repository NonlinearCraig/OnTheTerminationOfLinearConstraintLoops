module

public import Matveev.Baker.Lemma6Step

/-!
# Baker's Chapter 3 Lemma 6: logarithmic bounds for the step quantities

Blueprint C8c, stage 3b. Generic upper bounds for the logarithms of `stBound`, `supB`, `epsB`,
`houseBound3` and for `liouV`, in terms of one "logarithmic scale" `Λ ≥ 1` bounding
`log T`, `log (L+1)`, `log (L₋₁+1)` and `log B_c`. These are the inputs of the numerics for
Baker's parameters (`Lemma6Numerics.lean`).
-/

@[expose] public section

open Real Finset

namespace Matveev.Baker

lemma log_two_lt_one : log 2 < 1 := by
  have := log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith

lemma log_two_pos' : 0 < log (2 : ℝ) := log_pos (by norm_num)

/-- `log (T+1) ≤ T`. -/
lemma log_natCast_add_one_le (T : ℕ) : log ((T : ℝ) + 1) ≤ T := by
  have := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < T + 1); linarith

/-- `log T! ≤ T log T`. -/
lemma log_factorial_le (T : ℕ) : log (T.factorial : ℝ) ≤ T * log T := by
  rw [← log_pow]
  exact log_le_log (by exact_mod_cast Nat.factorial_pos T)
    (by exact_mod_cast Nat.factorial_le_pow T)

/-- `log (#box) ≤ (N+3) Λ`. -/
lemma log_card_box3_le {N La L : ℕ} {Λ : ℝ} (hLa : log ((La : ℝ) + 1) ≤ Λ)
    (hL' : log ((L : ℝ) + 1) ≤ Λ) : log ((box3 N La L).card : ℝ) ≤ (N + 3) * Λ := by
  rw [card_box3]
  push_cast
  rw [log_mul (by positivity) (by positivity), log_pow]
  push_cast
  have h0 : 0 ≤ log ((L : ℝ) + 1) :=
    log_nonneg (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  nlinarith

/-- **Size of one term, logarithmically**:
`log stBound ≤ 8 T Λ + (R + L₋₁ + h + 2)(L+1) log 2 + R W_b`. -/
lemma log_stBound_le {La L h T : ℕ} {Bc R Wb Λ : ℝ} (hL : 1 ≤ L) (hB : 1 ≤ Bc) (hR : 0 ≤ R)
    (hΛ : 1 ≤ Λ) (hT : log T ≤ Λ) (hL' : log ((L : ℝ) + 1) ≤ Λ) (hBc : log Bc ≤ Λ) :
    log (stBound La L h T Bc R Wb) ≤ 8 * T * Λ + (R + La + h + 2) * (L + 1) * log 2 + R * Wb := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hB0 : 0 < Bc := by linarith
  have hLB : 1 ≤ (L : ℝ) * Bc := by nlinarith
  unfold stBound
  rw [max_eq_left hLB, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow, log_exp,
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow]
  push_cast
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have hl2 := log_two_lt_one
  have hl20 := log_two_pos'
  have e1 := log_natCast_add_one_le T
  have e2 : log (T.factorial : ℝ) ≤ T * Λ :=
    (log_factorial_le T).trans (mul_le_mul_of_nonneg_left hT hT0)
  have hlogL : log (L : ℝ) ≤ Λ := (log_le_log (by linarith) (by linarith)).trans hL'
  have hlogB0 : 0 ≤ log Bc := log_nonneg hB
  have e3 : (T : ℝ) * (log L + log Bc) ≤ T * (2 * Λ) :=
    mul_le_mul_of_nonneg_left (by linarith) hT0
  have e4 : (T : ℝ) * (log 2 + log ((L : ℝ) + 1) + 2 * log Bc) ≤ T * (3 * Λ + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) hT0
  have hceil : (⌈R⌉₊ : ℝ) ≤ R + 1 := (Nat.ceil_lt_add_one hR).le
  have e5 : ((⌈R⌉₊ : ℝ) + La + h + 1) * (L + 1) * log 2 ≤ (R + La + h + 2) * (L + 1) * log 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      hl20.le
  have e6 : (T : ℝ) * 1 ≤ T * Λ := mul_le_mul_of_nonneg_left hΛ hT0
  nlinarith

/-- `log supB ≤ (N+3) Λ + log P + 8 T Λ + (R + L₋₁ + h + 2)(L+1) log 2 + R W_b`. -/
lemma log_supB_le {N La L h T P : ℕ} {Bc R Wb Λ : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L) (hB : 1 ≤ Bc)
    (hR : 0 ≤ R) (hW : 0 ≤ Wb) (hΛ : 1 ≤ Λ) (hT : log T ≤ Λ) (hL' : log ((L : ℝ) + 1) ≤ Λ)
    (hLa : log ((La : ℝ) + 1) ≤ Λ) (hBc : log Bc ≤ Λ) :
    log (supB N La L h T P Bc R Wb) ≤ (N + 3) * Λ + log P + 8 * T * Λ +
      (R + La + h + 2) * (L + 1) * log 2 + R * Wb := by
  have hSt := one_le_stBound La L h T hB (mul_nonneg hR hW) (R := R)
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hc : (0 : ℝ) < (box3 N La L).card := by
    rw [card_box3]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  unfold supB
  rw [log_mul hc.ne' (by positivity), log_mul (by positivity) (by positivity)]
  have := log_card_box3_le (N := N) hLa hL'
  have := log_stBound_le (La := La) (h := h) (Wb := Wb) hL hB hR hΛ hT hL' hBc
  linarith

/-- `log epsB ≤ (N+3) Λ + log P + log stBound + 2 + R₁ L + log δ'`. -/
lemma log_epsB_le {N La L h T R₁ P : ℕ} {Bc Wb δ' Λ : ℝ} (hP : 1 ≤ P) (hL : 1 ≤ L)
    (hR₁ : 1 ≤ R₁) (hB : 1 ≤ Bc) (hW : 0 ≤ Wb) (hδ : 0 < δ') (hL' : log ((L : ℝ) + 1) ≤ Λ)
    (hLa : log ((La : ℝ) + 1) ≤ Λ) :
    log (epsB N La L h T R₁ P Bc Wb δ') ≤ (N + 3) * Λ + log P +
      log (stBound La L h T Bc R₁ Wb) + 2 + R₁ * L + log δ' := by
  have hSt := one_le_stBound La L h T hB (mul_nonneg (Nat.cast_nonneg R₁) hW) (R := R₁)
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hR1 : (1 : ℝ) ≤ R₁ := by exact_mod_cast hR₁
  have hc : (0 : ℝ) < (box3 N La L).card := by
    rw [card_box3]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
  unfold epsB
  rw [log_mul (by positivity) (by positivity), log_mul hc.ne' (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_exp]
  have := log_card_box3_le (N := N) hLa hL'
  have h2 := log_two_lt_one
  have hRL : log ((R₁ : ℝ) * L) ≤ R₁ * L := log_le_self (by positivity)
  rw [log_mul (by positivity) (by positivity)] at hRL
  linarith

/-- `log bakerQB ≤ m₀ Λ + m₀ log V + (l + L₋₁ + h + 1)(L+1) log 2 + m₀ Λ`. -/
lemma log_bakerQB_le {La L h l m₀ V : ℕ} {Λ : ℝ} (hV : 1 ≤ V) (hm₀ : log m₀ ≤ Λ)
    (hL' : log ((L : ℝ) + 1) ≤ Λ) :
    log (bakerQB La L h l m₀ V : ℝ) ≤ m₀ * Λ + m₀ * log V +
      (l + La + h + 1) * (L + 1) * log 2 + m₀ * Λ := by
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV
  unfold bakerQB
  push_cast
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow]
  push_cast
  have h0 : (0 : ℝ) ≤ m₀ := Nat.cast_nonneg m₀
  have e1 : log (m₀.factorial : ℝ) ≤ m₀ * Λ :=
    (log_factorial_le m₀).trans (mul_le_mul_of_nonneg_left hm₀ h0)
  have e2 : (m₀ : ℝ) * log ((L : ℝ) + 1) ≤ m₀ * Λ := mul_le_mul_of_nonneg_left hL' h0
  linarith

/-- `log houseBound3 ≤ 7 T Λ + T log V_R + (R + L₋₁ + h + 1)(L+1) log 2 + (N+1) R L log G_α`. -/
lemma log_houseBound3_le {N La L h R T : ℕ} {Ga Gb Λ : ℝ} (hGa : 1 ≤ Ga) (hGb : 1 ≤ Gb)
    (hΛ : 1 ≤ Λ) (hT : log T ≤ Λ) (hL' : log ((L : ℝ) + 1) ≤ Λ) (hGbΛ : log Gb ≤ Λ) :
    log (houseBound3 N Ga Gb La L h R T) ≤ 7 * T * Λ + T * log (V3 R La h) +
      (R + La + h + 1) * (L + 1) * log 2 + (N + 1) * (R * L) * log Ga := by
  have hV1 : 1 ≤ V3 R La h := V3_pos R La h
  have hQB : (0 : ℝ) < bakerQB La L h R T (V3 R La h) := by
    have : 0 < bakerQB La L h R T (V3 R La h) := by
      unfold bakerQB
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos T)
        (Nat.pow_pos (V3_pos R La h))) (Nat.pow_pos two_pos)) (Nat.pow_pos (Nat.succ_pos L))
    exact_mod_cast this
  have hGb0 : 0 < Gb := by linarith
  have hGa0 : 0 < Ga := by linarith
  unfold houseBound3
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul hQB.ne' (by positivity), log_pow, log_pow,
    log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)]
  push_cast
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have e0 := log_natCast_add_one_le T
  have e1 := log_bakerQB_le (La := La) (L := L) (h := h) (l := R) hV1 hT hL'
  have hl2 := log_two_lt_one
  have hlogG0 : 0 ≤ log Gb := log_nonneg hGb
  have e2 : (T : ℝ) * log Gb ≤ T * Λ := mul_le_mul_of_nonneg_left hGbΛ hT0
  have e3 : (T : ℝ) * (log 2 + log ((L : ℝ) + 1) + log Gb) ≤ T * (1 + 2 * Λ) :=
    mul_le_mul_of_nonneg_left (by linarith) hT0
  have e4 : (T : ℝ) * 1 ≤ T * Λ := mul_le_mul_of_nonneg_left hΛ hT0
  nlinarith

/-- `V ≤ T B_d + D((N+3)Λ + log P + 5 T Λ + T log V₁ + (R₁ + L₋₁ + h + 1)(L+1) log 2)
+ R₁ L H_α + T H_β + T log V₁`. -/
lemma liouV_le {D N La L h R₁ T P : ℕ} {Bd Hα Hβ Λ : ℝ} (hL : 1 ≤ L) (hP : 1 ≤ P) (hΛ : 1 ≤ Λ)
    (hT : log T ≤ Λ) (hL' : log ((L : ℝ) + 1) ≤ Λ) (hLa : log ((La : ℝ) + 1) ≤ Λ) :
    liouV D N La L h R₁ T P Bd Hα Hβ ≤ T * Bd + D * ((N + 3) * Λ + log P + 5 * T * Λ +
      T * log (V3 R₁ La h) + (R₁ + La + h + 1) * (L + 1) * log 2) + R₁ * L * Hα + T * Hβ +
      T * log (V3 R₁ La h) := by
  have hV1 : 1 ≤ V3 R₁ La h := V3_pos R₁ La h
  have hQB : 0 < bakerQB La L h R₁ T (V3 R₁ La h) := by
    unfold bakerQB
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos T)
      (Nat.pow_pos (V3_pos R₁ La h))) (Nat.pow_pos two_pos)) (Nat.pow_pos (Nat.succ_pos L))
  have hc : 0 < (box3 N La L).card := by rw [card_box3]; positivity
  have hnat : 1 ≤ (box3 N La L).card * P * (T + 1) * bakerQB La L h R₁ T (V3 R₁ La h) *
      (2 * L) ^ T := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hnatr : (1 : ℝ) ≤ (((box3 N La L).card * P * (T + 1) * bakerQB La L h R₁ T (V3 R₁ La h) *
      (2 * L) ^ T : ℕ) : ℝ) := by exact_mod_cast hnat
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hQBr : (0 : ℝ) < bakerQB La L h R₁ T (V3 R₁ La h) := by exact_mod_cast hQB
  have hcr : (0 : ℝ) < (box3 N La L).card := by exact_mod_cast hc
  have hlog : log ((((box3 N La L).card * P * (T + 1) * bakerQB La L h R₁ T (V3 R₁ La h) *
      (2 * L) ^ T : ℕ) : ℝ)) ≤ (N + 3) * Λ + log P + 5 * T * Λ + T * log (V3 R₁ La h) +
        (R₁ + La + h + 1) * (L + 1) * log 2 := by
    push_cast
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul hcr.ne' (by positivity), log_pow,
      log_mul (by positivity) (by positivity)]
    have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
    have e0 := log_natCast_add_one_le T
    have e1 := log_bakerQB_le (La := La) (L := L) (h := h) (l := R₁) hV1 hT hL'
    have e2 := log_card_box3_le (N := N) hLa hL'
    have hl2 := log_two_lt_one
    have hlogL : log (L : ℝ) ≤ Λ := (log_le_log (by linarith) (by linarith)).trans hL'
    have e3 : (T : ℝ) * (log 2 + log L) ≤ T * (1 + Λ) :=
      mul_le_mul_of_nonneg_left (by linarith) hT0
    have e4 : (T : ℝ) * 1 ≤ T * Λ := mul_le_mul_of_nonneg_left hΛ hT0
    nlinarith
  unfold liouV
  rw [max_eq_left hnatr]
  have := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg D)
  have hRL : ((R₁ * L : ℕ) : ℝ) * Hα = R₁ * L * Hα := by push_cast; ring
  linarith

/-- `log V(l; L₋₁ + h) ≤ (L₋₁ + h)(log((l + L₋₁ + h)/(L₋₁ + h)) + 8)`. -/
lemma log_V3_le (l La h : ℕ) (hk : 1 ≤ La + h) :
    log (V3 l La h : ℝ) ≤ (La + h) * (log ((l + (La + h)) / (La + h)) + 8) := by
  have := log_binomCommonMultiple_le l (La + h) hk
  push_cast at this
  exact this

end Matveev.Baker
