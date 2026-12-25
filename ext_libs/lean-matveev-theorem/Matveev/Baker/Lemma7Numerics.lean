module

public import Matveev.Baker.Lemma7
public import Matveev.Baker.Lemma6Numerics

/-!
# Baker's Chapter 3 Lemma 7: numerics

Blueprint C9e, part C. Bounds of the form `X ≤ exp(h · c)` for the quantities of
`ξFrac_eq_zero`, with `c` independent of `h` (and of `B`):

* `fracScale ≤ exp(h Zs)`, `fracHouse ≤ exp(h Zh)` (points `l ≤ h Y_c`);
* the Schwarz term `≤ exp(h (…) − U (m a − 6) log 2 + …)` with `U = R₀ T = h 2^{aJ} T`;
* the two `δ'`-terms `≤ δ' exp(h CE)`, `δ' exp(h CF)`.
-/

@[expose] public section

open Real Finset

namespace Matveev.Baker

lemma le_exp_of_log_le {X B : ℝ} (hX : 0 < X) (h : log X ≤ B) : X ≤ exp B := by
  rw [← exp_log hX]; exact exp_le_exp.mpr h

/-- `log fracScale ≤ (L+1)(e+1) h log 2 + (N+1) l L log G`. -/
lemma log_fracScale_le {N e h L l δ : ℕ} {G : ℝ} (hδ : 0 < δ) (hδG : (δ : ℝ) ≤ G) :
    log (fracScale N e h L l δ : ℝ) ≤
      (L + 1) * ((e + 1) * h * log 2) + (N + 1) * (l * L) * log G := by
  have hT : (twoFact h : ℝ) ≤ 2 ^ h := by exact_mod_cast twoFact_le h
  have hT0 : (0 : ℝ) < twoFact h := by exact_mod_cast twoFact_pos h
  have hδ0 : (0 : ℝ) < δ := by exact_mod_cast hδ
  unfold fracScale
  push_cast
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow,
    log_mul (by positivity) (by positivity), log_pow, log_pow]
  have h1 : log (twoFact h : ℝ) ≤ h * log 2 := by
    rw [← log_pow]; exact log_le_log hT0 hT
  have h2 : log (δ : ℝ) ≤ log G := log_le_log hδ0 hδG
  have hl2 := log_two_pos'
  push_cast
  have e1 : ((L : ℝ) + 1) * (h * (e * log 2) + log (twoFact h)) ≤
      (L + 1) * ((e + 1) * h * log 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  have e2 : ((N : ℝ) + 1) * (l * L) * log δ ≤ (N + 1) * (l * L) * log G :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  nlinarith

/-- `log fracA ≤ (L+1) log 2 · (e h + h + (l/k + L₋₁ + 1) + h + 1)`. -/
lemma log_fracA_le (e h l La L : ℕ) :
    log (fracA e h l La L) ≤
      (L + 1) * (log 2 * (e * h + h + ((l : ℝ) / 2 ^ e + La + 1) + h + 1)) := by
  unfold fracA
  rw [log_pow, log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, log_pow]
  have hc : (⌈(l : ℝ) / 2 ^ e + La⌉₊ : ℝ) ≤ (l : ℝ) / 2 ^ e + La + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hl2 := log_two_pos'
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith

/-- The Liouville exponent per unit `h`: `Z9 = Zs + D' Zh` (`D'` the degree bound of `K'`). -/
noncomputable def Z9 (N : ℕ) (Dp e L Yc k g cP Ga : ℝ) : ℝ :=
  ((L + 1) * ((e + 1) * log 2) + (N + 1) * (Yc * L) * log Ga) +
    Dp * ((N + 3) * g + g * k * cP + (L + 1) * (log 2 * (e + 5 + Yc / k)) +
      (N + 1) * (Yc * L) * log Ga)

/-- The constant of the interpolation-error term (C9d) per unit `h`. -/
noncomputable def CE9 (N : ℕ) (L T ρ m a k g cP Bℓ : ℝ) : ℝ :=
  log 2 + T * log (N + 1) + (N + 3) * g + g * k * cP + 8 * T * g +
    ρ * L * (8 * log 2 + (N + 1) * Bℓ + 1) + 2 + T + ρ + T * ρ +
    T * ρ * (3 * log 2 + 1 + (m + 1) * (a * log 2))

/-- The constant of the proxy-error term (C9c) per unit `h`. -/
noncomputable def CF9 (N : ℕ) (L Yc k g cP Bℓ : ℝ) : ℝ :=
  (N + 3) * g + g * k * cP + (Yc / k + 4) * ((L + 1) * log 2) + Yc / k * ((N + 1) * L * Bℓ) +
    log 2 + Yc / k * L

lemma log_three_lt_two : log (3 : ℝ) < 2 := by
  have := log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3) (by norm_num); linarith

set_option maxHeartbeats 2000000 in
-- one large combination of explicit bounds
/-- **Numerics of Baker's Lemma 7.** For Baker's parameters at the last extrapolation stage
`J ≤ a(m−1)` (`R₀ = h 2^{aJ}` points, `T = 2^{aM−J}` orders) and the points `l ≤ h Y_c`
(`Y_c ≤ k 2^{a(J+1)}`), the hypotheses of `ξFrac_eq_zero` hold, provided
`HN9 : Z9 + (N+3) g + g k cP6 + 2 < 2^{aJ} T ((m a − 6) log 2 − (N+1) B_ℓ)`
(parameters only) and `Hδ9 : log δ' + h (Z9 + CE9 + CF9 + 4) ≤ 0`. -/
theorem lemma7_numerics {N D a m h J Yc l P δa : ℕ} {La L T R₀ t e k : ℕ}
    (hLa : La = h - 1) (hL : L = 2 ^ (a * (mexp N m - 2 * m)))
    (hT : T = 2 ^ (a * mexp N m - J)) (hR₀ : R₀ = h * 2 ^ (a * J)) (ht : t = 2 ^ a)
    (he : e = a * mexp N m) (hk : k = 2 ^ e)
    (ha : 1 ≤ a) (hm : 2 ≤ m) (hh : 1 ≤ h) (hJ1 : 1 ≤ J) (hJ : J ≤ a * (m - 1))
    (hkh : ((a * mexp N m : ℕ) : ℝ) * log 2 ≤ h)
    {Bc Bℓ g δ' CK Ga : ℝ} (hδa : 0 < δa) (hδGa : (δa : ℝ) ≤ Ga) (hg : 1 ≤ g) (hB : 1 ≤ Bc)
    (hBcg : log Bc ≤ g * h) (hBℓ : 0 ≤ Bℓ) (hP : 1 ≤ P)
    (hlogP : log P ≤ g * h * 2 ^ (a * mexp N m) * cP6 N CK Ga) (hGa : 1 ≤ Ga)
    (hl : l ≤ h * Yc) (hYc : (Yc : ℝ) ≤ (k : ℝ) * 2 ^ (a * (J + 1)))
    (HN9 : Z9 N ((D * (k * D) ^ (N + 1) : ℕ) : ℝ) e L Yc k g (cP6 N CK Ga) Ga +
        (N + 3) * g + g * k * cP6 N CK Ga + 2 <
      (2 : ℝ) ^ (a * J) * T * (m * a * log 2 - 6 * log 2 - (N + 1) * Bℓ))
    (hδ : 0 < δ')
    (Hδ9 : log δ' + h * (Z9 N ((D * (k * D) ^ (N + 1) : ℕ) : ℝ) e L Yc k g (cP6 N CK Ga) Ga +
        CE9 N L T ((2 : ℝ) ^ (a * J)) m a k g (cP6 N CK Ga) Bℓ +
        CF9 N L Yc k g (cP6 N CK Ga) Bℓ + 4) ≤ 0) :
    fracScale N e h L l δa * (smallFracBound N La L h T T t m R₀ P Bc Bℓ δ' +
        fracErrBound N La L h k l P Bℓ δ') *
      fracHouse N e h l La L P Ga ^ (D * (k * D) ^ (N + 1)) < 1 ∧
    (R₀ : ℝ) * L * δ' ≤ 1 ∧ (l : ℝ) / k ≤ R₀ * t ∧ (l : ℝ) / k * L * δ' ≤ 1 := by
  -- natural-number facts (`params_nat` at the step `J − 1 → J`)
  obtain ⟨hLk, hTk, -, htL, -⟩ := params_nat (N := N) (K := J - 1) h ha hm (by omega)
  rw [show J - 1 + 1 = J by omega] at hTk htL
  rw [← hL] at hLk htL
  rw [← hT] at hTk htL
  rw [← ht] at htL
  rw [← he, ← hk] at hLk hTk
  have hL1 : 1 ≤ L := hL ▸ Nat.one_le_two_pow
  have hT1 : 1 ≤ T := hT ▸ Nat.one_le_two_pow
  have ht2 : 2 ≤ t := ht ▸ (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha)
  have hhR₀ : h ≤ R₀ := hR₀ ▸ Nat.le_mul_of_pos_right h (Nat.two_pow_pos _)
  -- real facts
  set ρ : ℝ := (2 : ℝ) ^ (a * J) with hρ
  set D' : ℕ := D * (k * D) ^ (N + 1) with hD'
  set cP := cP6 N CK Ga with hcPdef
  have hcP : 0 ≤ cP := cP6_nonneg N hGa
  have hl2 := log_two_pos'
  have hl21 := log_two_lt_one
  have hρ1 : 1 ≤ ρ := one_le_pow₀ (by norm_num)
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hTr : (1 : ℝ) ≤ T := by exact_mod_cast hT1
  have htr : (2 : ℝ) ≤ t := by exact_mod_cast ht2
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hR₀ρ : (R₀ : ℝ) = h * ρ := by rw [hR₀, hρ]; push_cast; ring
  have hkr : (k : ℝ) = 2 ^ (a * mexp N m) := by rw [hk, he]; push_cast; ring
  have hk1 : (1 : ℝ) ≤ k := by rw [hkr]; exact one_le_pow₀ (by norm_num)
  have hLkr : (L : ℝ) + 1 ≤ k := by exact_mod_cast hLk
  have hTkr : (T : ℝ) ≤ k := by exact_mod_cast hTk
  have htLr : (t : ℝ) ^ (m + 1) * L ≤ T := by exact_mod_cast htL
  have hlogk : log (k : ℝ) ≤ h := by rw [hkr, log_pow]; exact hkh
  have her : (e : ℝ) * log 2 ≤ h := by
    have : (e : ℝ) = ((a * mexp N m : ℕ) : ℝ) := by rw [he]
    rw [this]; exact hkh
  have hLar : (La : ℝ) + 1 = h := by rw [hLa, Nat.cast_sub hh, Nat.cast_one]; ring
  have hlogt : log (t : ℝ) = a * log 2 := by rw [ht]; push_cast; rw [log_pow]
  have hlog8 : log (8 : ℝ) = 3 * log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow]; norm_num
  have hlog4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; norm_num
  have htm : (4 : ℝ) ≤ (t : ℝ) ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (t : ℝ) ^ 2 := by gcongr
      _ ≤ (t : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  have hgh : (h : ℝ) ≤ g * h := le_mul_of_one_le_left (by linarith) hg
  have hΛ1 : 1 ≤ g * h := one_le_mul_of_one_le_of_one_le hg hhr
  have hlogL : log ((L : ℝ) + 1) ≤ g * h :=
    ((log_le_log (by linarith) hLkr).trans hlogk).trans hgh
  have hlogLa : log ((La : ℝ) + 1) ≤ g * h := by
    rw [hLar]; exact (log_le_self (by linarith)).trans hgh
  have hlogT : log (T : ℝ) ≤ g * h := ((log_le_log (by linarith) hTkr).trans hlogk).trans hgh
  have hlr : (l : ℝ) ≤ h * Yc := by exact_mod_cast hl
  have hYc0 : (0 : ℝ) ≤ Yc := Nat.cast_nonneg _
  have hk0 : (0 : ℝ) < k := by linarith
  have hlk : (l : ℝ) / k ≤ h * (Yc / k) := by
    rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hlr hk0.le
  have hlk0 : (0 : ℝ) ≤ (l : ℝ) / k := by positivity
  have hGa0 : 0 ≤ log Ga := log_nonneg hGa
  have hDp0 : (0 : ℝ) ≤ D' := Nat.cast_nonneg _
  -- the unit `U = R₀ T = h ρ T`
  have hR₀0 : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
  have hRL : (R₀ : ℝ) * t ^ (m + 1) * L ≤ R₀ * T := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htLr hR₀0
  have ht1m : (t : ℝ) ≤ (t : ℝ) ^ (m + 1) := by
    calc (t : ℝ) = t ^ 1 := (pow_one _).symm
      _ ≤ t ^ (m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have hhR₀r : (h : ℝ) ≤ R₀ := by exact_mod_cast hhR₀
  have hRbig : 2 * (h : ℝ) + 1 ≤ R₀ * t ^ (m + 1) := by
    have h4 : (4 : ℝ) * t ≤ t ^ (m + 1) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right htm (by linarith)
    have := mul_le_mul hhR₀r (show (8 : ℝ) ≤ t ^ (m + 1) by linarith) (by norm_num) hR₀0
    linarith
  have hW0 : (0 : ℝ) ≤ (N + 1) * L * Bℓ := by positivity
  -- (S) and (H): the Liouville factor `fracScale · fracHouse^{D'} ≤ exp(h Z9)`
  set Zs : ℝ := (L + 1) * ((e + 1) * log 2) + (N + 1) * (Yc * L) * log Ga with hZs
  set Zh : ℝ := (N + 3) * g + g * k * cP + (L + 1) * (log 2 * (e + 5 + Yc / k)) +
    (N + 1) * (Yc * L) * log Ga with hZh
  have hS : log (fracScale N e h L l δa : ℝ) ≤ h * Zs := by
    refine (log_fracScale_le hδa hδGa).trans ?_
    have e1 : ((N : ℝ) + 1) * (l * L) * log Ga ≤ (N + 1) * ((h * Yc) * L) * log Ga := by gcongr
    rw [hZs]; linarith only [e1]
  have hH : log (fracHouse N e h l La L P Ga) ≤ h * Zh := by
    have hc : (0 : ℝ) < (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    have hA1 := one_le_fracA e h l La L
    unfold fracHouse
    rw [log_mul hc.ne' (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow]
    have e1 := log_card_box3_le (N := N) hlogLa hlogL
    have e2 := log_fracA_le e h l La L
    have hke : (2 : ℝ) ^ e = k := by rw [hk]; push_cast; ring
    rw [hke] at e2
    have e3 : (L + 1) * (log 2 * (e * h + h + ((l : ℝ) / k + La + 1) + h + 1)) ≤
        h * ((L + 1) * (log 2 * (e + 5 + Yc / k))) := by
      have : (e : ℝ) * h + h + ((l : ℝ) / k + La + 1) + h + 1 ≤ h * (e + 5 + Yc / k) := by
        linarith only [hlk, hLar, hhr]
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this hl2.le)
        (by positivity : (0 : ℝ) ≤ L + 1)
      linarith
    have e4 : (((N + 1) * (l * L) : ℕ) : ℝ) * log Ga ≤ h * ((N + 1) * (Yc * L) * log Ga) := by
      push_cast
      have : ((N : ℝ) + 1) * (l * L) * log Ga ≤ (N + 1) * ((h * Yc) * L) * log Ga := by gcongr
      linarith
    have e5 : log (P : ℝ) ≤ h * (g * k * cP) := by rw [hkr]; linarith
    have e6 : ((N : ℝ) + 3) * (g * h) = h * ((N + 3) * g) := by ring
    rw [hZh]; linarith only [e1, e2, e3, e4, e5, e6]
  have hH1 : 1 ≤ fracHouse N e h l La L P Ga := by
    have hc : (1 : ℝ) ≤ (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hP) (one_le_mul_of_one_le_of_one_le (one_le_fracA _ _ _ _ _)
        (one_le_pow₀ hGa)))
  have hC0 : (0 : ℝ) < fracScale N e h L l δa := by
    have : 0 < fracScale N e h L l δa := by
      unfold fracScale
      exact Nat.mul_pos (Nat.pow_pos (Nat.mul_pos (Nat.pow_pos (Nat.two_pow_pos e))
        (twoFact_pos h))) (Nat.pow_pos hδa)
    exact_mod_cast this
  have hLiou : (fracScale N e h L l δa : ℝ) * fracHouse N e h l La L P Ga ^ D' ≤
      exp (h * Z9 N (D' : ℝ) e L Yc k g cP Ga) := by
    have e1 := le_exp_of_log_le hC0 hS
    have e2 : fracHouse N e h l La L P Ga ^ D' ≤ exp (D' * (h * Zh)) := by
      rw [← exp_log (by positivity : 0 < fracHouse N e h l La L P Ga ^ D'), log_pow]
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hH hDp0)
    calc _ ≤ exp (h * Zs) * exp (D' * (h * Zh)) :=
          mul_le_mul e1 e2 (by positivity) (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; unfold Z9; rw [← hZs, ← hZh]; ring
  -- common facts for the error terms
  set Z := Z9 N (D' : ℝ) e L Yc k g cP Ga with hZdef
  set CE := CE9 N L T ρ m a k g cP Bℓ with hCEdef
  set CF := CF9 N L Yc k g cP Bℓ with hCFdef
  have hN1 : 0 ≤ log ((N : ℝ) + 1) :=
    log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hZ0 : 0 ≤ Z := by rw [hZdef]; unfold Z9; positivity
  have hCE0 : 0 ≤ CE := by rw [hCEdef]; unfold CE9; positivity
  have hCF0 : 0 ≤ CF := by rw [hCFdef]; unfold CF9; positivity
  have hlogP' : log (P : ℝ) ≤ h * (g * k * cP) := by rw [hkr]; linarith
  have hh0 : (0 : ℝ) < h := by linarith
  have hlog3 := log_three_lt_two
  have hU : (R₀ : ℝ) * T = h * (ρ * T) := by rw [hR₀ρ]; ring
  -- (A₁) the Schwarz term: `exp(h Z) · A₁ < 1/3`
  set Mb := supB N La L h 0 P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ) with hMb
  have hM := log_supB_le (N := N) (La := La) (L := L) (h := h) (T := 0) (P := P) (Bc := Bc)
    (R := (R₀ : ℝ) * t ^ (m + 1)) (Wb := (N + 1) * L * Bℓ) (Λ := g * h) hP hL1 hB
    (by positivity) hW0 hΛ1 (by simp; linarith) hlogL hlogLa hBcg
  push_cast at hM
  have hMb1 : 1 ≤ Mb := by
    have hc : (1 : ℝ) ≤ (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact one_le_mul_of_one_le_of_one_le hc (one_le_mul_of_one_le_of_one_le
      (by exact_mod_cast hP) (one_le_stBound _ _ _ _ hB (by positivity)))
  have hRL4 : ∀ X : ℝ, X ≤ R₀ * t ^ (m + 1) →
      (X + La + h + 2) * (L + 1) * log 2 ≤ 4 * log 2 * (R₀ * T) := by
    intro X hX
    have e1 : X + La + h + 2 ≤ 2 * (R₀ * t ^ (m + 1)) := by linarith
    have e2 : (L : ℝ) + 1 ≤ 2 * L := by linarith
    have e3 : (X + La + h + 2) * (L + 1) ≤ 2 * (R₀ * t ^ (m + 1)) * (2 * L) :=
      mul_le_mul e1 e2 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right e3 hl2.le
    have := mul_le_mul_of_nonneg_left hRL (by positivity : (0 : ℝ) ≤ 4 * log 2)
    linarith
  have T4 := hRL4 _ le_rfl
  have T5 : (R₀ : ℝ) * t ^ (m + 1) * ((N + 1) * L * Bℓ) ≤ (N + 1) * Bℓ * (R₀ * T) := by
    have := mul_le_mul_of_nonneg_left hRL (by positivity : (0 : ℝ) ≤ (N + 1) * Bℓ); linarith
  have hq0 : (0 : ℝ) < 4 / (t : ℝ) ^ m := by positivity
  set A₁ := Mb * (4 / (t : ℝ) ^ m) ^ (R₀ * T) with hA₁
  have hA₁0 : 0 < A₁ := by rw [hA₁]; have : (0 : ℝ) < Mb := by linarith
                           positivity
  have hlogA₁ : log A₁ = log Mb + R₀ * T * (2 * log 2 - m * (a * log 2)) := by
    rw [hA₁, log_mul (by linarith) (by positivity), log_pow, log_div (by norm_num) (by positivity),
      log_pow, hlog4, hlogt]
    push_cast; ring
  have HN9h := mul_lt_mul_of_pos_left HN9 hh0
  have hE1 : h * Z + log A₁ < -log 3 := by
    rw [hlogA₁]
    have e1 : ((N : ℝ) + 3) * (g * h) = h * ((N + 3) * g) := by ring
    have e2 : (R₀ : ℝ) * T * (2 * log 2 - m * (a * log 2)) =
        h * (ρ * T * (2 * log 2 - m * (a * log 2))) := by rw [hU]; ring
    have e3 : 4 * log 2 * (R₀ * T) = h * (ρ * T * (4 * log 2)) := by rw [hU]; ring
    have e4 : (N + 1) * Bℓ * (R₀ * T) = h * (ρ * T * ((N + 1) * Bℓ)) := by rw [hU]; ring
    have e5 : h * (ρ * T * (m * a * log 2 - 6 * log 2 - (N + 1) * Bℓ)) =
        h * (ρ * T * (m * (a * log 2))) - h * (ρ * T * (6 * log 2)) -
          h * (ρ * T * ((N + 1) * Bℓ)) := by ring
    linarith only [hM, T4, T5, hlogP', HN9h, e1, e2, e3, e4, e5, hhr, hlog3]
  -- (A₂) the interpolation-error term: `≤ δ' exp(h CE)`
  set ε := epsB N La L h T R₀ P Bc ((N + 1) * L * Bℓ) δ' with hεdef
  have hR₀1 : 1 ≤ R₀ := le_trans hh hhR₀
  have hε := log_epsB_le (N := N) (La := La) (L := L) (h := h) (T := T) (R₁ := R₀) (P := P)
    (Bc := Bc) (Wb := (N + 1) * L * Bℓ) (δ' := δ') (Λ := g * h) hP hL1 hR₀1 hB hW0 hδ hlogL
    hlogLa
  have hSt := log_stBound_le (La := La) (L := L) (h := h) (T := T) (Bc := Bc) (R := (R₀ : ℝ))
    (Wb := (N + 1) * L * Bℓ) (Λ := g * h) hL1 hB hR₀0 hΛ1 hlogT hlogL hBcg
  have hε0 : 0 < ε := by
    rw [hεdef]; unfold epsB
    have hS1 := one_le_stBound La L h T hB (R := (R₀ : ℝ)) (mul_nonneg hR₀0 hW0)
      (Wb := (N + 1) * L * Bℓ)
    have hc : (0 : ℝ) < (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    have : (0 : ℝ) < stBound La L h T Bc R₀ ((N + 1) * L * Bℓ) := by linarith
    have : (0 : ℝ) < R₀ := by exact_mod_cast hR₀1
    positivity
  set c8 : ℝ := 8 * exp 1 * (t : ℝ) ^ (m + 1) with hc8
  set A₂ := 2 * (((N : ℝ) + 1) ^ T * ε * T * R₀ * (R₀ * c8 ^ R₀) ^ T) with hA₂
  have hR₀pos : (0 : ℝ) < R₀ := by exact_mod_cast hR₀1
  have hlogA₂ : log A₂ = log 2 + (T * log ((N : ℝ) + 1) + log ε + log T + log R₀ +
      T * (log R₀ + R₀ * (3 * log 2 + 1 + (m + 1) * (a * log 2)))) := by
    have hlc : log c8 = 3 * log 2 + 1 + (m + 1) * (a * log 2) := by
      rw [hc8, log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
        log_exp, log_pow, hlog8, hlogt]
      push_cast; ring
    rw [hA₂, log_mul (by norm_num) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity), log_pow, log_pow,
      log_mul (by positivity) (by positivity), log_pow, hlc]
  have f6 : ((R₀ : ℝ) + La + h + 2) * (L + 1) * log 2 ≤ h * (8 * log 2 * ρ * L) := by
    have e1 : (R₀ : ℝ) + La + h + 2 ≤ 4 * R₀ := by linarith
    have e2 : (L : ℝ) + 1 ≤ 2 * L := by linarith
    have e3 : ((R₀ : ℝ) + La + h + 2) * (L + 1) ≤ 4 * R₀ * (2 * L) :=
      mul_le_mul e1 e2 (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_right e3 hl2.le
    have e4 : 4 * (R₀ : ℝ) * (2 * L) * log 2 = h * (8 * log 2 * ρ * L) := by rw [hR₀ρ]; ring
    linarith
  have f1 : (T : ℝ) * log ((N : ℝ) + 1) ≤ h * (T * log ((N : ℝ) + 1)) :=
    le_mul_of_one_le_left (by positivity) hhr
  have f2 : log (T : ℝ) ≤ h * T := by
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T)
    have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ T) hhr
    linarith
  have f3 : log (R₀ : ℝ) ≤ h * ρ := by rw [← hR₀ρ]; exact log_le_self hR₀0
  have f4 : (T : ℝ) * log R₀ ≤ h * (T * ρ) := by
    have := mul_le_mul_of_nonneg_left f3 (by linarith : (0 : ℝ) ≤ T); linarith
  have f5 : (T : ℝ) * (R₀ * (3 * log 2 + 1 + (m + 1) * (a * log 2))) =
      h * (T * ρ * (3 * log 2 + 1 + (m + 1) * (a * log 2))) := by rw [hR₀ρ]; ring
  have f7 : (R₀ : ℝ) * ((N + 1) * L * Bℓ) = h * (ρ * L * ((N + 1) * Bℓ)) := by rw [hR₀ρ]; ring
  have f8 : (R₀ : ℝ) * L = h * (ρ * L) := by rw [hR₀ρ]; ring
  have f9 : log 2 ≤ h * log 2 := le_mul_of_one_le_left hl2.le hhr
  have f11 : ((N : ℝ) + 3) * (g * h) = h * ((N + 3) * g) := by ring
  have f12 : 8 * (T : ℝ) * (g * h) = h * (8 * T * g) := by ring
  have hE2 : log A₂ ≤ log δ' + h * CE := by
    rw [hlogA₂, hCEdef]
    unfold CE9
    linarith only [hε, hSt, f1, f2, f3, f4, f5, f6, f7, f8, f9, f11, f12, hlogP', hhr]
  -- (A₃) the proxy-error term: `≤ δ' exp(h CF)`
  have hE3 : fracErrBound N La L h k l P Bℓ δ' ≤ δ' * exp (h * CF) := by
    have hc : (0 : ℝ) < (box3 N La L).card := by
      rw [card_box3]; exact_mod_cast Nat.pos_of_ne_zero (by positivity)
    have hcard := log_card_box3_le (N := N) hlogLa hlogL
    set x : ℝ := (l : ℝ) / k * L with hx
    have hx0 : 0 ≤ x := by positivity
    have hxe : x ≤ exp x := by linarith [add_one_le_exp x]
    set E : ℕ := (⌈(l : ℝ) / k⌉₊ + La + h + 1) * (L + 1) with hE
    set F : ℝ := (l : ℝ) / k * ((N + 1) * L * Bℓ) with hF
    have hY : (box3 N La L).card * (P * (2 ^ E * exp F)) * (2 * x) ≤
        exp (log ((box3 N La L).card : ℝ) + log P + E * log 2 + F + log 2 + x) := by
      have h2E : (2 : ℝ) ^ E = exp (E * log 2) := by
        rw [← log_pow, exp_log (by positivity)]
      have hP0 : (0 : ℝ) < P := by exact_mod_cast hP
      rw [exp_add, exp_add, exp_add, exp_add, exp_add, exp_log hc, exp_log hP0,
        exp_log (by norm_num : (0 : ℝ) < 2), ← h2E]
      have hb : (0 : ℝ) ≤ (box3 N La L).card * P * 2 ^ E * exp F * 2 := by positivity
      calc (box3 N La L).card * (P * (2 ^ E * exp F)) * (2 * x)
          = ((box3 N La L).card * P * 2 ^ E * exp F * 2) * x := by ring
        _ ≤ ((box3 N La L).card * P * 2 ^ E * exp F * 2) * exp x :=
            mul_le_mul_of_nonneg_left hxe hb
    have hEb : (E : ℝ) * log 2 ≤ h * ((Yc / k + 4) * ((L + 1) * log 2)) := by
      have hceil : (⌈(l : ℝ) / k⌉₊ : ℝ) ≤ (l : ℝ) / k + 1 :=
        (Nat.ceil_lt_add_one hlk0).le
      have e1 : (⌈(l : ℝ) / k⌉₊ : ℝ) + La + h + 1 ≤ h * (Yc / k + 4) := by
        have : (0 : ℝ) ≤ h * (Yc / k) := by positivity
        linarith
      rw [hE]; push_cast
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e1
        (by positivity : (0 : ℝ) ≤ L + 1)) hl2.le
      linarith
    have hFb : F ≤ h * (Yc / k * ((N + 1) * L * Bℓ)) := by
      rw [hF]
      have := mul_le_mul_of_nonneg_right hlk hW0
      linarith
    have hxb : x ≤ h * (Yc / k * L) := by
      rw [hx]
      have := mul_le_mul_of_nonneg_right hlk (by linarith : (0 : ℝ) ≤ L)
      linarith
    have heq : fracErrBound N La L h k l P Bℓ δ' =
        δ' * ((box3 N La L).card * (P * (2 ^ E * exp F)) * (2 * x)) := by
      unfold fracErrBound; rw [hx, hE, hF]; ring
    rw [heq]
    refine mul_le_mul_of_nonneg_left (hY.trans (exp_le_exp.mpr ?_)) hδ.le
    rw [hCFdef]; unfold CF9
    linarith only [hcard, hlogP', hEb, hFb, f9, hxb, f11]
  -- combination
  have hδle : log δ' ≤ -(h * (Z + CE + CF + 4)) := by linarith only [Hδ9]
  have h13 : exp (-log 3) = 1 / 3 := by rw [exp_neg, exp_log (by norm_num)]; norm_num
  have hP1 : exp (h * Z) * A₁ < 1 / 3 := by
    rw [← exp_log hA₁0, ← exp_add, ← h13]; exact exp_lt_exp.mpr hE1
  have hP2 : exp (h * Z) * A₂ < 1 / 3 := by
    have hA₂0 : 0 < A₂ := by rw [hA₂]; positivity
    rw [← exp_log hA₂0, ← exp_add, ← h13]
    refine exp_lt_exp.mpr ?_
    have h0 : 0 ≤ h * CF := by positivity
    have h1 : h * (Z + CE + CF + 4) = h * Z + h * CE + h * CF + 4 * h := by ring
    linarith only [hE2, hδle, h0, h1, hhr, hlog3]
  have hP3 : exp (h * Z) * fracErrBound N La L h k l P Bℓ δ' < 1 / 3 := by
    calc exp (h * Z) * fracErrBound N La L h k l P Bℓ δ'
        ≤ exp (h * Z) * (δ' * exp (h * CF)) :=
          mul_le_mul_of_nonneg_left hE3 (exp_pos _).le
      _ = exp (h * Z + log δ' + h * CF) := by
          rw [exp_add, exp_add, exp_log hδ]; ring
      _ < 1 / 3 := by
          rw [← h13]; refine exp_lt_exp.mpr ?_
          have h0 : 0 ≤ h * CE := by positivity
          have h1 : h * (Z + CE + CF + 4) = h * Z + h * CE + h * CF + 4 * h := by ring
          linarith only [hδle, h0, h1, hhr, hlog3]
  have hErr0 : 0 ≤ fracErrBound N La L h k l P Bℓ δ' := by
    unfold fracErrBound; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hsum : smallFracBound N La L h T T t m R₀ P Bc Bℓ δ' = A₁ + A₂ := by
      unfold smallFracBound; rfl
    rw [hsum]
    have hA₂0 : 0 ≤ A₂ := by rw [hA₂]; positivity
    calc (fracScale N e h L l δa : ℝ) * (A₁ + A₂ + fracErrBound N La L h k l P Bℓ δ') *
          fracHouse N e h l La L P Ga ^ D'
        = ((fracScale N e h L l δa : ℝ) * fracHouse N e h l La L P Ga ^ D') *
            (A₁ + A₂ + fracErrBound N La L h k l P Bℓ δ') := by ring
      _ ≤ exp (h * Z) * (A₁ + A₂ + fracErrBound N La L h k l P Bℓ δ') :=
          mul_le_mul_of_nonneg_right hLiou (by positivity)
      _ = exp (h * Z) * A₁ + exp (h * Z) * A₂ +
            exp (h * Z) * fracErrBound N La L h k l P Bℓ δ' := by ring
      _ < 1 := by linarith only [hP1, hP2, hP3]
  · -- `R₀ L δ' ≤ 1`
    have hY : (R₀ : ℝ) * L ≤ h * CE := by
      rw [f8, hCEdef]; unfold CE9
      have : 0 ≤ ρ * L * (8 * log 2 + (N + 1) * Bℓ) := by positivity
      have h1 : ρ * L ≤ CE9 N L T ρ m a k g cP Bℓ := by
        unfold CE9
        have : (0 : ℝ) ≤ log 2 + T * log ((N : ℝ) + 1) + (N + 3) * g + g * k * cP + 8 * T * g +
            2 + T + ρ + T * ρ + T * ρ * (3 * log 2 + 1 + (m + 1) * (a * log 2)) := by positivity
        have : ρ * L * (8 * log 2 + (N + 1) * Bℓ + 1) =
            ρ * L * (8 * log 2 + (N + 1) * Bℓ) + ρ * L := by ring
        linarith
      unfold CE9 at h1
      exact mul_le_mul_of_nonneg_left h1 hh0.le
    have hδ1 : δ' ≤ exp (-(h * CE)) := by
      rw [← exp_log hδ]; refine exp_le_exp.mpr ?_
      have : 0 ≤ h * Z := by positivity
      have : 0 ≤ h * CF := by positivity
      linarith
    have hye : h * CE * exp (-(h * CE)) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      linarith [add_one_le_exp (h * CE)]
    calc (R₀ : ℝ) * L * δ' ≤ h * CE * δ' := mul_le_mul_of_nonneg_right hY hδ.le
      _ ≤ h * CE * exp (-(h * CE)) := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ ≤ 1 := hye
  · -- `l/k ≤ R₀ t`
    have hYk : (Yc : ℝ) / k ≤ ρ * t := by
      rw [div_le_iff₀ hk0, ht, hρ]
      push_cast
      calc (Yc : ℝ) ≤ k * 2 ^ (a * (J + 1)) := hYc
        _ = 2 ^ (a * J) * 2 ^ a * k := by rw [mul_add, mul_one, pow_add]; ring
    calc (l : ℝ) / k ≤ h * (Yc / k) := hlk
      _ ≤ h * (ρ * t) := mul_le_mul_of_nonneg_left hYk hh0.le
      _ = R₀ * t := by rw [hR₀ρ]; ring
  · -- `(l/k) L δ' ≤ 1`
    have hY : (l : ℝ) / k * L ≤ h * CF := by
      have h1 : (Yc : ℝ) / k * L ≤ CF := by
        rw [hCFdef]; unfold CF9
        have : (0 : ℝ) ≤ (N + 3) * g + g * k * cP + (Yc / k + 4) * ((L + 1) * log 2) +
            Yc / k * ((N + 1) * L * Bℓ) + log 2 := by positivity
        linarith
      have := mul_le_mul_of_nonneg_right hlk (by linarith : (0 : ℝ) ≤ L)
      have := mul_le_mul_of_nonneg_left h1 hh0.le
      linarith
    have hδ1 : δ' ≤ exp (-(h * CF)) := by
      rw [← exp_log hδ]; refine exp_le_exp.mpr ?_
      have : 0 ≤ h * Z := by positivity
      have : 0 ≤ h * CE := by positivity
      linarith
    have hye : h * CF * exp (-(h * CF)) ≤ 1 := by
      rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)]
      linarith [add_one_le_exp (h * CF)]
    calc (l : ℝ) / k * L * δ' ≤ h * CF * δ' := mul_le_mul_of_nonneg_right hY hδ.le
      _ ≤ h * CF * exp (-(h * CF)) := mul_le_mul_of_nonneg_left hδ1 (by positivity)
      _ ≤ 1 := hye

end Matveev.Baker
