module

public import Matveev.Baker.Lemma6Logs

/-!
# Baker's Chapter 3 Lemma 6: the numerics for Baker's parameters

Blueprint C8c, stage 3c. Parameters (with `n = N + 1`, `D = [K:ℚ]`):
`t = 2^a`, `M = mexp N m = 8 n m`, `k = t^M`, `L = t^{M−2m}`, `L₋₁ = h − 1`,
step `K → K+1`: `R₀ = h t^K` points, orders `2s → s` with `s = 2^{aM − (K+1)}`, new points
`R₁ = R₀ t`, Schwarz radius `R = R₀ t^{m+1}`.

With the unit `U = R₀ s` every loss is `≤ c U`; the gain is `U (m a − 2) log 2`. The main loss
is `(D+1) s log V_{R₁} ≤ 2(D+1)((a+1) log 2 + 8) U` (`log_V3_step_le`); everything else is
`≤ Q6 · U` provided `K + 1 ≤ a(m−1)` (so `t^{m+1} L ≤ s`) and `M a log 2 ≤ h`. The condition
on `m, a` is `HN1 : 2(D+1)((a+1) log 2 + 8) + Q6 < m a log 2`, and the condition on the
approximation is `log δ' + h t^K k · Cδ6 ≤ 0` (`lemma6_numerics`).
-/

@[expose] public section

open Real Finset

namespace Matveev.Baker

/-- Baker's `M = 8 n m` (`n = N + 1`). -/
def mexp (N m : ℕ) : ℕ := 8 * (N + 1) * m

/-- The constant in `log P ≤ g h k · cP6` for Siegel's bound `P`. -/
noncomputable def cP6 (N : ℕ) (CK Ga : ℝ) : ℝ := N + 31 + log (max 1 CK) + (N + 1) * log Ga

/-- All the losses of (N1) other than the main one, per unit `U`. -/
noncomputable def Q6 (D N : ℕ) (CK Ga g Bℓ Bd Hα : ℝ) : ℝ :=
  (D + 1) * (N + 12 + 2 * cP6 N CK Ga) * g + (4 * D + 8) * log 2 + (N + 1) * Bℓ + Bd + Hα

/-- The constant for the approximation condition `log δ' + h t^K k · Cδ6 ≤ 0`. -/
noncomputable def Cδ6 (N m a : ℕ) (CK Ga g Bℓ : ℝ) : ℝ :=
  (N + 19 + 2 * cP6 N CK Ga) * g + 7 * log 2 + (N + 1) * Bℓ + log (N + 1) + 7 +
    (2 * m + 1) * a * log 2

lemma cP6_nonneg (N : ℕ) {CK Ga : ℝ} (hGa : 1 ≤ Ga) : 0 ≤ cP6 N CK Ga := by
  unfold cP6
  have := log_nonneg (le_max_left 1 CK)
  have := log_nonneg hGa
  positivity

/-- **The main loss**: `log V(h t^{K+1}; 2h − 1) ≤ 2 h t^K ((a+1) log 2 + 8)`. -/
lemma log_V3_step_le {h a K : ℕ} (hh : 1 ≤ h) :
    log (V3 (h * 2 ^ (a * K) * 2 ^ a) (h - 1) h : ℝ) ≤
      2 * ((h : ℝ) * 2 ^ (a * K)) * ((a + 1) * log 2 + 8) := by
  have hV := log_V3_le (h * 2 ^ (a * K) * 2 ^ a) (h - 1) h (by omega)
  have hc : ((h - 1 : ℕ) : ℝ) + h = 2 * h - 1 := by
    rw [Nat.cast_sub hh, Nat.cast_one]; ring
  rw [hc] at hV
  push_cast at hV
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast hh
  set y : ℝ := 2 ^ (a * K) with hy
  set z : ℝ := 2 ^ a with hz
  have hy1 : 1 ≤ y := one_le_pow₀ (by norm_num)
  have hz1 : 1 ≤ z := one_le_pow₀ (by norm_num)
  have hyK : (a : ℝ) * K + 1 ≤ y := by
    have : a * K < 2 ^ (a * K) := Nat.lt_two_pow_self
    have : ((a * K : ℕ) : ℝ) + 1 ≤ ((2 ^ (a * K) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; exact this
  have hl2 := log_two_pos'
  have hc1 : (h : ℝ) ≤ 2 * h - 1 := by linarith
  have hc0 : 0 < 2 * (h : ℝ) - 1 := by linarith
  -- the ratio
  have hratio : ((h : ℝ) * y * z + (2 * h - 1)) / (2 * h - 1) ≤ 2 * y * z := by
    rw [div_le_iff₀ hc0]
    have hyz : (0 : ℝ) ≤ y * z := mul_nonneg (by linarith) (by linarith)
    have h1 : (h : ℝ) * y * z ≤ (2 * h - 1) * (y * z) := by nlinarith
    have h2 : (2 * (h : ℝ) - 1) ≤ (2 * h - 1) * (y * z) := by
      nlinarith [one_le_mul_of_one_le_of_one_le hy1 hz1]
    nlinarith
  have hlog : log (((h : ℝ) * y * z + (2 * h - 1)) / (2 * h - 1)) ≤
      log 2 + a * K * log 2 + a * log 2 := by
    refine (log_le_log (by positivity) hratio).trans (le_of_eq ?_)
    rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity), hy, hz,
      log_pow, log_pow]
    push_cast; ring
  have hlog0 : 0 ≤ log (((h : ℝ) * y * z + (2 * h - 1)) / (2 * h - 1)) :=
    log_nonneg (by
      rw [le_div_iff₀ hc0]
      have : (0 : ℝ) ≤ h * y * z := by positivity
      linarith)
  have hstep : log 2 + a * K * log 2 + a * log 2 + 8 ≤ y * ((a + 1) * log 2 + 8) := by
    have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have e1 : ((a : ℝ) * K + 1) * ((a + 1) * log 2 + 8) ≤ y * ((a + 1) * log 2 + 8) :=
      mul_le_mul_of_nonneg_right hyK (by positivity)
    have e2 : 0 ≤ (a : ℝ) * K * (a * log 2 + 8) := by positivity
    nlinarith
  calc log (V3 (h * 2 ^ (a * K) * 2 ^ a) (h - 1) h : ℝ)
      ≤ (2 * h - 1) * (log (((h : ℝ) * y * z + (2 * h - 1)) / (2 * h - 1)) + 8) := hV
    _ ≤ (2 * h) * (log (((h : ℝ) * y * z + (2 * h - 1)) / (2 * h - 1)) + 8) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ (2 * h) * (log 2 + a * K * log 2 + a * log 2 + 8) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ 2 * h * (y * ((a + 1) * log 2 + 8)) := by gcongr
    _ = _ := by ring

/-- Exponent bookkeeping for Baker's parameters (`W = a M`, `u = a m`). -/
lemma params_nat {N a m K : ℕ} (h : ℕ) (ha : 1 ≤ a) (hm : 2 ≤ m) (hK : K + 1 ≤ a * (m - 1)) :
    2 ^ (a * (mexp N m - 2 * m)) + 1 ≤ 2 ^ (a * mexp N m) ∧
    2 ^ (a * mexp N m - (K + 1)) ≤ 2 ^ (a * mexp N m) ∧
    2 * 2 ^ (a * mexp N m - (K + 1)) ≤ 2 ^ (a * mexp N m) ∧
    (2 ^ a) ^ (m + 1) * 2 ^ (a * (mexp N m - 2 * m)) ≤ 2 ^ (a * mexp N m - (K + 1)) ∧
    h * 2 ^ (a * mexp N m) ≤ 2 * (h * 2 ^ (a * K) * 2 ^ (a * mexp N m - (K + 1))) := by
  have hw8 : a * mexp N m = 8 * (N + 1) * (a * m) := by unfold mexp; ring
  have hwu : 8 * (a * m) ≤ a * mexp N m := by
    rw [hw8]; exact Nat.mul_le_mul_right _ (by omega)
  have hLe : a * (mexp N m - 2 * m) = a * mexp N m - 2 * (a * m) := by
    rw [Nat.mul_sub, show a * (2 * m) = 2 * (a * m) by ring]
  have hm1 : a * (m - 1) = a * m - a := Nat.mul_sub_one a m
  have ham : a ≤ a * m := Nat.le_mul_of_pos_right a (by omega)
  have hm1' : a * (m + 1) = a * m + a := by ring
  have hKa : K ≤ a * K := Nat.le_mul_of_pos_left K ha
  have h2K : 2 ^ K ≤ 2 ^ (a * K) := Nat.pow_le_pow_right two_pos hKa
  rw [hm1] at hK
  rw [hLe, ← pow_mul, hm1']
  generalize 2 ^ (a * K) = y at *
  generalize a * mexp N m = W at *
  generalize a * m = u at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · calc 2 ^ (W - 2 * u) + 1 ≤ 2 ^ (W - 2 * u) * 2 := by
          have := Nat.one_le_two_pow (n := W - 2 * u); omega
      _ = 2 ^ (W - 2 * u + 1) := (pow_succ _ _).symm
      _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos (by omega)
  · exact Nat.pow_le_pow_right two_pos (by omega)
  · calc 2 * 2 ^ (W - (K + 1)) = 2 ^ (W - (K + 1) + 1) := by rw [pow_succ]; ring
      _ ≤ 2 ^ W := Nat.pow_le_pow_right two_pos (by omega)
  · rw [← pow_add]
    exact Nat.pow_le_pow_right two_pos (by omega)
  · have h2 : 2 ^ W = 2 * (2 ^ K * 2 ^ (W - (K + 1))) := by
      rw [← pow_add, ← pow_succ']; congr 1; omega
    rw [h2]
    calc h * (2 * (2 ^ K * 2 ^ (W - (K + 1)))) = 2 * (h * 2 ^ K * 2 ^ (W - (K + 1))) := by ring
      _ ≤ _ := by gcongr

set_option maxHeartbeats 1000000 in
-- one large linear combination of explicit bounds
/-- **The numerics of Baker's Chapter 3 Lemma 6.** For Baker's parameters, conditions (N1),
(N3) and the smallness `R₁ L δ' ≤ 1` of `proxVanish_step_explicit` hold at every step
`K + 1 ≤ a(m−1)`, provided `HN1` (a condition on `m, a` only) and the approximation
condition `log δ' + h t^K k · Cδ6 ≤ 0`. -/
theorem lemma6_numerics {N D a m h K P : ℕ} {La L s R₀ t : ℕ}
    (hLa : La = h - 1) (hL : L = 2 ^ (a * (mexp N m - 2 * m)))
    (hs : s = 2 ^ (a * mexp N m - (K + 1))) (hR₀ : R₀ = h * 2 ^ (a * K)) (ht : t = 2 ^ a)
    (ha : 1 ≤ a) (hm : 2 ≤ m) (hh : 1 ≤ h) (hK : K + 1 ≤ a * (m - 1))
    (hkh : ((a * mexp N m : ℕ) : ℝ) * log 2 ≤ h)
    {Bc Bℓ Bd Hα Hβ g δ' CK Ga : ℝ} (hg : 1 ≤ g) (hB : 1 ≤ Bc) (hBcg : log Bc ≤ g * h)
    (hBℓ : 0 ≤ Bℓ) (hBd : 0 ≤ Bd) (hHα : 0 ≤ Hα) (hHβ : Hβ ≤ g * h) (hGa : 1 ≤ Ga)
    (hP : 1 ≤ P) (hlogP : log P ≤ g * h * 2 ^ (a * mexp N m) * cP6 N CK Ga)
    (HN1 : 2 * (D + 1) * ((a + 1) * log 2 + 8) + Q6 D N CK Ga g Bℓ Bd Hα < m * a * log 2)
    (hδ : 0 < δ')
    (Hδ : log δ' + h * 2 ^ (a * K) * 2 ^ (a * mexp N m) * Cδ6 N m a CK Ga g Bℓ ≤ 0) :
    (log (supB N La L h s P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ)) +
        liouV D N La L h (R₀ * t) s P Bd Hα Hβ + log 4 < R₀ * s * (m * log t - log 4)) ∧
    (s * log (N + 1) + log (epsB N La L h (2 * s) (R₀ * t) P Bc ((N + 1) * L * Bℓ) δ') +
        log s + (s + 1) * log R₀ + R₀ * s * (log 8 + 1 + (m + 1) * log t) +
        liouV D N La L h (R₀ * t) s P Bd Hα Hβ + log 4 < 0) ∧
    ((R₀ * t : ℕ) : ℝ) * L * δ' ≤ 1 := by
  obtain ⟨hLk, hsk, h2sk, htL, hF3⟩ := params_nat (N := N) h ha hm hK
  rw [← hL] at hLk htL
  rw [← hs] at htL hsk h2sk hF3
  rw [← hR₀] at hF3
  rw [← ht] at htL
  -- natural-number facts
  have hL1 : 1 ≤ L := hL ▸ Nat.one_le_two_pow
  have hs1 : 1 ≤ s := hs ▸ Nat.one_le_two_pow
  have ht2 : 2 ≤ t := ht ▸ (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha)
  have hhR₀ : h ≤ R₀ := hR₀ ▸ Nat.le_mul_of_pos_right h (Nat.two_pow_pos _)
  have hR₀t : R₀ * t = h * 2 ^ (a * K) * 2 ^ a := by rw [hR₀, ht]
  -- real facts
  set k : ℝ := 2 ^ (a * mexp N m) with hk
  have hk1 : 1 ≤ k := one_le_pow₀ (by norm_num)
  have hl2 := log_two_pos'
  have hl21 := log_two_lt_one
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hhR₀r : (h : ℝ) ≤ R₀ := by exact_mod_cast hhR₀
  have hLkr : (L : ℝ) + 1 ≤ k := by
    have : ((L + 1 : ℕ) : ℝ) ≤ ((2 ^ (a * mexp N m) : ℕ) : ℝ) := by exact_mod_cast hLk
    push_cast at this; exact this
  have hskr : (s : ℝ) ≤ k := by
    have : ((s : ℕ) : ℝ) ≤ ((2 ^ (a * mexp N m) : ℕ) : ℝ) := by exact_mod_cast hsk
    push_cast at this; exact this
  have h2skr : ((2 * s : ℕ) : ℝ) ≤ k := by
    have : ((2 * s : ℕ) : ℝ) ≤ ((2 ^ (a * mexp N m) : ℕ) : ℝ) := by exact_mod_cast h2sk
    push_cast at this ⊢; exact this
  have htLr : (t : ℝ) ^ (m + 1) * L ≤ s := by exact_mod_cast htL
  have hF3r : (h : ℝ) * k ≤ 2 * (R₀ * s) := by
    have : ((h * 2 ^ (a * mexp N m) : ℕ) : ℝ) ≤ ((2 * (R₀ * s) : ℕ) : ℝ) := by
      exact_mod_cast hF3
    push_cast at this; exact this
  have hR₀k : (R₀ : ℝ) = h * 2 ^ (a * K) := by rw [hR₀]; push_cast; ring
  have hlogk : log k ≤ h := by rw [hk, log_pow]; exact hkh
  have hLar : (La : ℝ) + 1 = h := by rw [hLa, Nat.cast_sub hh, Nat.cast_one]; ring
  have hlogt : log (t : ℝ) = a * log 2 := by rw [ht]; push_cast; rw [log_pow]
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have hlog8 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  have htm : (4 : ℝ) ≤ (t : ℝ) ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (t : ℝ) ^ 2 := by gcongr
      _ ≤ (t : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  -- the logarithmic scale `Λ = g h`
  have hgh : (h : ℝ) ≤ g * h := le_mul_of_one_le_left (by linarith) hg
  have hΛ1 : 1 ≤ g * h := one_le_mul_of_one_le_of_one_le hg hhr
  have hlogs : log (s : ℝ) ≤ g * h :=
    ((log_le_log (by linarith) hskr).trans hlogk).trans hgh
  have hlog2s : log ((2 * s : ℕ) : ℝ) ≤ g * h :=
    ((log_le_log (by push_cast; linarith) h2skr).trans hlogk).trans hgh
  have hlogL : log ((L : ℝ) + 1) ≤ g * h :=
    ((log_le_log (by linarith) hLkr).trans hlogk).trans hgh
  have hlogLa : log ((La : ℝ) + 1) ≤ g * h := by
    rw [hLar]; exact (log_le_self (by linarith)).trans hgh
  have hlogBc : log Bc ≤ g * h := hBcg
  -- the unit `U = R₀ s`
  have hR₀0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  have hU1 : (1 : ℝ) ≤ R₀ * s := one_le_mul_of_one_le_of_one_le (by linarith) hsr
  have hR₀1 : (1 : ℝ) ≤ R₀ := by linarith
  have hhU : (h : ℝ) ≤ R₀ * s := hhR₀r.trans (le_mul_of_one_le_right hR₀0 hsr)
  have hsU : (s : ℝ) ≤ R₀ * s := le_mul_of_one_le_left (by linarith) hR₀1
  have hshU : (s : ℝ) * h ≤ R₀ * s := by
    rw [mul_comm (R₀ : ℝ)]; exact mul_le_mul_of_nonneg_left hhR₀r (by linarith)
  have hRL : (R₀ : ℝ) * t ^ (m + 1) * L ≤ R₀ * s := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htLr hR₀0
  have ht1m : (t : ℝ) ≤ (t : ℝ) ^ (m + 1) := by
    calc (t : ℝ) = t ^ 1 := (pow_one _).symm
      _ ≤ t ^ (m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hR₁r : ((R₀ * t : ℕ) : ℝ) = R₀ * t := by push_cast; ring
  have hR₁R : ((R₀ * t : ℕ) : ℝ) ≤ R₀ * t ^ (m + 1) := by
    rw [hR₁r]; exact mul_le_mul_of_nonneg_left ht1m hR₀0
  have hR₁1 : 1 ≤ R₀ * t := Nat.mul_pos (by omega) (by omega)
  have hR₁L : ((R₀ * t : ℕ) : ℝ) * L ≤ R₀ * s :=
    (mul_le_mul_of_nonneg_right hR₁R (by linarith)).trans hRL
  have hRbig : 2 * (h : ℝ) + 1 ≤ R₀ * t ^ (m + 1) := by
    have h4 : (4 : ℝ) * t ≤ t ^ (m + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right htm (by linarith)
    have := mul_le_mul hhR₀r (show (8 : ℝ) ≤ t ^ (m + 1) by linarith) (by norm_num) hR₀0
    linarith
  have hW0 : (0 : ℝ) ≤ (N + 1) * L * Bℓ := by positivity
  -- the Liouville exponent and the main loss
  have hV := liouV_le (D := D) (N := N) (La := La) (L := L) (h := h) (R₁ := R₀ * t) (T := s)
    (P := P) (Bd := Bd) (Hα := Hα) (Hβ := Hβ) hL1 hP hΛ1 hlogs hlogL hlogLa
  have hV3 : log (V3 (R₀ * t) La h : ℝ) ≤ 2 * (R₀ : ℝ) * ((a + 1) * log 2 + 8) := by
    rw [hR₀t, hLa, hR₀k]; exact log_V3_step_le hh
  have T9 : (s : ℝ) * log (V3 (R₀ * t) La h) ≤ 2 * ((a + 1) * log 2 + 8) * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hV3 (by linarith : (0 : ℝ) ≤ s)
    linarith
  -- the losses, each `≤ c · U`
  have hg0 : (0 : ℝ) ≤ g := by linarith
  have hcP := cP6_nonneg N (CK := CK) hGa
  have T1 : ((N : ℝ) + 3) * (g * h) ≤ (N + 3) * g * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hhU (by positivity : (0 : ℝ) ≤ (N + 3) * g); linarith
  have T2 : log (P : ℝ) ≤ 2 * g * cP6 N CK Ga * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hF3r (by positivity : (0 : ℝ) ≤ g * cP6 N CK Ga)
    linarith
  have T3 : (s : ℝ) * (g * h) ≤ g * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hshU hg0; linarith
  have hRL4 : ∀ X : ℝ, X ≤ R₀ * t ^ (m + 1) →
      (X + La + h + 2) * (L + 1) * log 2 ≤ 4 * log 2 * (R₀ * s) := by
    intro X hX
    have e1 : X + La + h + 2 ≤ 2 * (R₀ * t ^ (m + 1)) := by linarith
    have e2 : (L : ℝ) + 1 ≤ 2 * L := by linarith
    have e3 : (X + La + h + 2) * (L + 1) ≤ 2 * (R₀ * t ^ (m + 1)) * (2 * L) :=
      mul_le_mul e1 e2 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right e3 hl2.le
    have := mul_le_mul_of_nonneg_left hRL (by positivity : (0 : ℝ) ≤ 4 * log 2)
    linarith
  have T4 := hRL4 _ le_rfl
  have T8 : (((R₀ * t : ℕ) : ℝ) + La + h + 1) * (L + 1) * log 2 ≤ 4 * log 2 * (R₀ * s) := by
    have := hRL4 _ hR₁R
    have e : (((R₀ * t : ℕ) : ℝ) + La + h + 1) * (L + 1) * log 2 ≤
        (((R₀ * t : ℕ) : ℝ) + La + h + 2) * (L + 1) * log 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        hl2.le
    linarith
  have T5 : (R₀ : ℝ) * t ^ (m + 1) * ((N + 1) * L * Bℓ) ≤ (N + 1) * Bℓ * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hRL (by positivity : (0 : ℝ) ≤ (N + 1) * Bℓ); linarith
  have T5' : ((R₀ * t : ℕ) : ℝ) * ((N + 1) * L * Bℓ) ≤ (N + 1) * Bℓ * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hR₁L (by positivity : (0 : ℝ) ≤ (N + 1) * Bℓ); linarith
  have T6 : (s : ℝ) * Bd ≤ Bd * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hsU hBd; linarith
  have T10 : ((R₀ * t : ℕ) : ℝ) * L * Hα ≤ Hα * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hR₁L hHα; linarith
  have T11 : (s : ℝ) * Hβ ≤ g * (R₀ * s) := by
    have := mul_le_mul_of_nonneg_left hHβ (by linarith : (0 : ℝ) ≤ s); linarith
  have T7 : (D : ℝ) * ((N + 3) * (g * h) + log P + 5 * s * (g * h) +
      s * log (V3 (R₀ * t) La h) + (((R₀ * t : ℕ) : ℝ) + La + h + 1) * (L + 1) * log 2) ≤
      D * (((N + 3) * g + 2 * g * cP6 N CK Ga + 5 * g + 2 * ((a + 1) * log 2 + 8) +
        4 * log 2) * (R₀ * s)) :=
    mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg D)
  have hU0 : (0 : ℝ) < R₀ * s := by linarith
  have HN1U := mul_lt_mul_of_pos_left HN1 hU0
  simp only [Q6, cP6] at HN1U T2 T7
  have hDg : (0 : ℝ) ≤ D * g * (R₀ * s) := by positivity
  have hlU : (0 : ℝ) ≤ log 2 * (R₀ * s) := by positivity
  have hlU' : log 2 ≤ log 2 * (R₀ * s) := le_mul_of_one_le_right hl2.le hU1
  -- (N1)
  have hM := log_supB_le (N := N) (La := La) (L := L) (h := h) (T := s) (P := P) (Bc := Bc)
    (R := (R₀ : ℝ) * t ^ (m + 1)) (Wb := (N + 1) * L * Bℓ) (Λ := g * h) hP hL1 hB
    (by positivity) hW0 hΛ1 hlogs hlogL hlogLa hlogBc
  have hN1 : log (supB N La L h s P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ)) +
      liouV D N La L h (R₀ * t) s P Bd Hα Hβ + log 4 < R₀ * s * (m * log t - log 4) := by
    rw [hlog4, hlogt]
    linarith only [hM, hV, T1, T2, T3, T4, T5, T6, T9, T10, T11, T7, HN1U, hDg, hlU, hlU']
  refine ⟨hN1, ?_, ?_⟩
  · -- (N3)
    have hE := log_epsB_le (N := N) (La := La) (L := L) (h := h) (T := 2 * s) (R₁ := R₀ * t)
      (P := P) (Bc := Bc) (Wb := (N + 1) * L * Bℓ) (δ' := δ') (Λ := g * h) hP hL1 hR₁1 hB hW0
      hδ hlogL hlogLa
    have hSt := log_stBound_le (La := La) (L := L) (h := h) (T := 2 * s) (Bc := Bc)
      (R := ((R₀ * t : ℕ) : ℝ)) (Wb := (N + 1) * L * Bℓ) (Λ := g * h) hL1 hB (Nat.cast_nonneg _)
      hΛ1 hlog2s hlogL hlogBc
    have h2s : ((2 * s : ℕ) : ℝ) = 2 * s := by push_cast; ring
    rw [h2s] at hSt
    have T4' := hRL4 _ hR₁R
    have hMb1 : 1 ≤ supB N La L h s P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ) := by
      have hc : (1 : ℝ) ≤ (box3 N La L).card := by
        rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
      exact one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
        (by exact_mod_cast hP) (one_le_stBound _ _ _ _ hB (by positivity)))
    have hlogMb := log_nonneg hMb1
    have e1 : (s : ℝ) * log ((N : ℝ) + 1) ≤ log ((N : ℝ) + 1) * (R₀ * s) := by
      have := mul_le_mul_of_nonneg_right hsU (log_nonneg
        (show (1 : ℝ) ≤ (N : ℝ) + 1 by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]))
      linarith
    have e2 : log (s : ℝ) ≤ R₀ * s := by
      have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < s); linarith
    have e3 : ((s : ℝ) + 1) * log R₀ ≤ 2 * (R₀ * s) := by
      have h1 : log (R₀ : ℝ) ≤ R₀ := log_le_self hR₀0
      have h2 : 0 ≤ log (R₀ : ℝ) := log_nonneg (by linarith)
      have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ s + 1)
      have h4 := mul_le_mul_of_nonneg_right hsr hR₀0
      linarith
    have hC0 : 0 ≤ Cδ6 N m a CK Ga g Bℓ := by
      unfold Cδ6
      have := log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)] :
        (1 : ℝ) ≤ (N : ℝ) + 1)
      positivity
    have hUC : (R₀ : ℝ) * s * Cδ6 N m a CK Ga g Bℓ ≤ R₀ * k * Cδ6 N m a CK Ga g Bℓ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hskr hR₀0) hC0
    have Hδ' : log δ' + R₀ * k * Cδ6 N m a CK Ga g Bℓ ≤ 0 := by rw [hR₀k]; exact Hδ
    simp only [Cδ6, cP6] at hUC Hδ'
    rw [hlog8, hlogt, hlog4]
    rw [hlog4, hlogt] at hN1
    linarith only [hE, hSt, T1, T2, T3, T4', T5', hR₁L, hN1, hlogMb, e1, e2, e3, hUC, Hδ', hU1,
      hlU]
  · -- the smallness `R₁ L δ' ≤ 1`
    set Y : ℝ := R₀ * k
    have hY : (R₀ : ℝ) * s ≤ Y := mul_le_mul_of_nonneg_left hskr hR₀0
    have hC1 : 1 ≤ Cδ6 N m a CK Ga g Bℓ := by
      unfold Cδ6
      have := log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)] :
        (1 : ℝ) ≤ (N : ℝ) + 1)
      have : (0 : ℝ) ≤ (N + 19 + 2 * cP6 N CK Ga) * g := by positivity
      have : (0 : ℝ) ≤ (2 * m + 1) * a * log 2 := by positivity
      linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ N + 1) hBℓ]
    have Hδ' : log δ' + Y * Cδ6 N m a CK Ga g Bℓ ≤ 0 := by
      simp only [Y]; rw [hR₀k]; exact Hδ
    have hY0 : 0 ≤ Y := by linarith
    have hδle : δ' ≤ exp (-Y) := by
      rw [← exp_log hδ]
      have := le_mul_of_one_le_right hY0 hC1
      exact exp_le_exp.mpr (by linarith)
    have hYe : Y * exp (-Y) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      linarith [add_one_le_exp Y]
    calc ((R₀ * t : ℕ) : ℝ) * L * δ' ≤ Y * δ' :=
          mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ ≤ Y * exp (-Y) := mul_le_mul_of_nonneg_left hδle hY0
      _ ≤ 1 := hYe

end Matveev.Baker
