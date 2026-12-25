module

public import Matveev.Baker.Lemma6Ch3

/-!
# Baker's Chapter 3 Lemma 6: one step with explicit bounds

Blueprint C8c, stage 3a. We instantiate `proxVanish_step_of_exp` with explicit quantities:

* `supB`: the size `M` of `f_{m₀, m}` on `|z| ≤ R` (`norm_fG_box3_le_stBound`, built from the
  term bound `stBound`, with the frequency bound `W_b = (N+1) L B_ℓ` from the logs);
* `epsB`: the proxy error `ε` at the points `l ≤ R₁` (`norm_fG_box3_sub_proxy_le`);
* `liouV`: the Liouville exponent `V` (`exp_neg_liouV_le`, from `exp_neg_le_norm_proxy` and the
  place-wise height bound `logHeight₁_ξ3_le_places`).

With the points `1, …, R₀`, `R₁ = R₀ t`, `ρ = R₁` and the Schwarz radius `R = R₀ t^{m+1}`, the step
(`proxVanish_step_explicit`) reduces to two real inequalities between logarithms:

* (N1) `log M + V + log 4 < R₀ s (m log t − log 4)` (the Schwarz term);
* (N3) `s log(N+1) + log ε + log s + (s+1) log R₀ + R₀ s (log 8 + 1 + (m+1) log t) + V + log 4 < 0`
  (the interpolation error, using `R₀! ≥ R₀^{R₀} e^{−R₀}`; it also gives `ε < e^{−V}/4`).
-/

@[expose] public section

open Real Metric Finset Height

namespace Matveev.Baker

/-- The size of one term of `f_{m₀, m}` on `|z| ≤ R` for `m₀ + |m| ≤ T`
(`Data.norm_termG_box3_le_of`, with `m₀` replaced by `T`). -/
noncomputable def stBound (La L h T : ℕ) (Bc R Wb : ℝ) : ℝ :=
  (T + 1) * T.factorial * max ((L : ℝ) * Bc) 1 ^ T * 2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) *
    (2 * (L + 1) * Bc ^ 2) ^ T * exp (R * Wb)

lemma one_le_stBound (La L h T : ℕ) {Bc R Wb : ℝ} (hB : 1 ≤ Bc) (hRW : 0 ≤ R * Wb) :
    1 ≤ stBound La L h T Bc R Wb := by
  have h1 : (1 : ℝ) ≤ T + 1 := by linarith [(Nat.cast_nonneg T : (0 : ℝ) ≤ T)]
  have h2 : (1 : ℝ) ≤ T.factorial := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero T)
  have h3 : (1 : ℝ) ≤ max ((L : ℝ) * Bc) 1 ^ T := one_le_pow₀ (le_max_right _ _)
  have h4 : (1 : ℝ) ≤ 2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) := one_le_pow₀ (by norm_num)
  have h5 : (1 : ℝ) ≤ (2 * (L + 1) * Bc ^ 2) ^ T := by
    refine one_le_pow₀ ?_
    have : (1 : ℝ) ≤ Bc ^ 2 := one_le_pow₀ hB
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  have h6 : 1 ≤ exp (R * Wb) := one_le_exp hRW
  unfold stBound
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5) h6

lemma stBound_mono {La L h T T' : ℕ} {Bc R R' Wb : ℝ} (hB : 1 ≤ Bc) (hW : 0 ≤ Wb)
    (hT : T ≤ T') (hR : R ≤ R') :
    stBound La L h T Bc R Wb ≤ stBound La L h T' Bc R' Wb := by
  unfold stBound
  have e1 : ((T : ℝ) + 1) ≤ T' + 1 := by exact_mod_cast Nat.add_le_add_right hT 1
  have e2 : (T.factorial : ℝ) ≤ T'.factorial := by exact_mod_cast Nat.factorial_le hT
  have e3 : max ((L : ℝ) * Bc) 1 ^ T ≤ max ((L : ℝ) * Bc) 1 ^ T' :=
    pow_le_pow_right₀ (le_max_right _ _) hT
  have e4 : (2 : ℝ) ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) ≤ 2 ^ ((⌈R'⌉₊ + La + h + 1) * (L + 1)) :=
    pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ (by have := Nat.ceil_mono hR; omega))
  have e5 : (2 * ((L : ℝ) + 1) * Bc ^ 2) ^ T ≤ (2 * (L + 1) * Bc ^ 2) ^ T' := by
    refine pow_le_pow_right₀ ?_ hT
    have : (1 : ℝ) ≤ Bc ^ 2 := one_le_pow₀ hB
    have : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    nlinarith
  have e6 : exp (R * Wb) ≤ exp (R' * Wb) := exp_le_exp.mpr (mul_le_mul_of_nonneg_right hR hW)
  gcongr ?_ * ?_ * ?_ * ?_ * ?_ * ?_

lemma termBound_le_stBound {La L h T m₀ : ℕ} {Bc R Wb : ℝ} (hm₀ : m₀ ≤ T) :
    (m₀ + 1) * m₀.factorial * max ((L : ℝ) * Bc) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) * (2 * (L + 1) * Bc ^ 2) ^ T * exp (R * Wb) ≤
      stBound La L h T Bc R Wb := by
  unfold stBound
  have e1 : ((m₀ : ℝ) + 1) ≤ T + 1 := by exact_mod_cast Nat.add_le_add_right hm₀ 1
  have e2 : (m₀.factorial : ℝ) ≤ T.factorial := by exact_mod_cast Nat.factorial_le hm₀
  have e3 : max ((L : ℝ) * Bc) 1 ^ m₀ ≤ max ((L : ℝ) * Bc) 1 ^ T :=
    pow_le_pow_right₀ (le_max_right _ _) hm₀
  gcongr ?_ * ?_ * ?_ * _ * _ * _

/-- The size bound `M = #box · P · stBound` for `f_{m₀, m}` on `|z| ≤ R`. -/
noncomputable def supB (N La L h T P : ℕ) (Bc R Wb : ℝ) : ℝ :=
  (box3 N La L).card * (P * stBound La L h T Bc R Wb)

/-- The proxy error bound `ε` at the points `l ≤ R₁`, orders `≤ T`. -/
noncomputable def epsB (N La L h T R₁ P : ℕ) (Bc Wb δ' : ℝ) : ℝ :=
  (box3 N La L).card * (P * stBound La L h T Bc R₁ Wb) * (2 * exp 1 * (R₁ * L * δ'))

/-- The Liouville exponent `V` for the proxies at `l ≤ R₁`, orders `≤ T`. -/
noncomputable def liouV (D N La L h R₁ T P : ℕ) (Bd Hα Hβ : ℝ) : ℝ :=
  T * Bd + (D * log (max (((box3 N La L).card * P * (T + 1) *
    bakerQB La L h R₁ T (V3 R₁ La h) * (2 * L) ^ T : ℕ) : ℝ) 1) +
    (((R₁ * L : ℕ) : ℝ) * Hα + T * Hβ)) + T * log (V3 R₁ La h)

/-- `X < e^{−V}/4` from `log X + V + log 4 < 0`. -/
lemma lt_exp_neg_div_four {X V : ℝ} (hX : 0 < X) (h : log X + V + log 4 < 0) :
    X < exp (-V) / 4 := by
  rw [show exp (-V) / 4 = exp (-V - log 4) by rw [exp_sub, exp_log (by norm_num)]]
  calc X = exp (log X) := (exp_log hX).symm
    _ < _ := exp_lt_exp.mpr (by linarith)

/-- `(8 R₀ c)^{R₀} / (R₀−1)! ≤ R₀ (8 e c)^{R₀}`, from `R₀^{R₀} ≤ e^{R₀} R₀!`. -/
lemma pow_div_factorial_pred_le {R₀ : ℕ} (hR₀ : 1 ≤ R₀) {c : ℝ} (hc : 0 ≤ c) :
    (8 * (R₀ * c)) ^ R₀ / ((R₀ - 1).factorial : ℝ) ≤ R₀ * (8 * exp 1 * c) ^ R₀ := by
  have hf : (0 : ℝ) < (R₀ - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have hfac : ((R₀.factorial : ℕ) : ℝ) = R₀ * (R₀ - 1).factorial := by
    rw [← Nat.mul_factorial_pred (by omega : R₀ ≠ 0)]; push_cast; ring
  have hst := pow_div_factorial_le_exp (R₀ : ℝ) (Nat.cast_nonneg R₀) R₀
  rw [div_le_iff₀ (by rw [hfac]; positivity), hfac] at hst
  rw [div_le_iff₀ hf]
  have he : exp 1 ^ R₀ = exp (R₀ : ℝ) := by rw [← exp_natCast_mul, mul_one]
  calc (8 * (R₀ * c)) ^ R₀ = (R₀ : ℝ) ^ R₀ * (8 * c) ^ R₀ := by rw [← mul_pow]; ring
    _ ≤ exp R₀ * (R₀ * (R₀ - 1).factorial) * (8 * c) ^ R₀ := by gcongr
    _ = R₀ * (8 * exp 1 * c) ^ R₀ * (R₀ - 1).factorial := by
        rw [show (8 * exp 1 * c) = exp 1 * (8 * c) by ring, mul_pow (exp 1), he]; ring

namespace Data

variable {N : ℕ} (D : Data N)

/-- **Size of the auxiliary function** with the frequency bound `|W_i| ≤ W_b`:
`|f_{m₀, m}(z)| ≤ #box · P · stBound` on `|z| ≤ R`. -/
theorem norm_fG_box3_le_stBound {La L h : ℕ} {Bc P R Wb : ℝ} (hB : 1 ≤ Bc)
    (hβ : ∀ r, ‖D.β r‖ ≤ Bc) (hβ₀ : ‖D.β₀‖ ≤ Bc) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ Bc) (p : Idx3 N → ℂ)
    (hp : ∀ i ∈ box3 N La L, ‖p i‖ ≤ P) (hW : ∀ i ∈ box3 N La L, ‖D.W (0, lam3 i)‖ ≤ Wb)
    {T m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T) (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖D.fG (box3 N La L) p (F3 ℂ h) lam3 m₀ m z‖ ≤
      (box3 N La L).card * (P * stBound La L h T Bc R Wb) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun i hi ↦ ?_
  rw [norm_mul]
  have ht := D.norm_termG_box3_le_of (h := h) hB hβ hβ₀ hℓ hm hR hz hi (hW i hi)
  exact mul_le_mul (hp i hi) (ht.trans (termBound_le_stBound (by omega)))
    (norm_nonneg _) ((norm_nonneg _).trans (hp i hi))

end Data

namespace AlgData

variable {K : Type*} [Field K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ} {ℓ : Fin N → ℂ}

variable [NumberField K]

/-- **The Liouville bound with an explicit exponent** for the proxies at `l ≤ R₁`,
`m₀ + |m| ≤ T`: `e^{−V} ≤ |∏ ℓ^m| |σ ξ|` with `V = liouV`. -/
theorem exp_neg_liouV_le (p : Idx3 N → ℤ) {La L h R₁ T P : ℕ} (hL : 1 ≤ L)
    {Bd Hα Hβ : ℝ} (hBd : 0 ≤ Bd) (hℓ0 : ∀ r, ℓ r ≠ 0) (hlog : ∀ r, |log ‖ℓ r‖| ≤ Bd)
    (hHα : logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r) ≤ Hα)
    (hHβ₀ : logHeight₁ A.β₀ ≤ Hβ) (hHβ : ∀ r, logHeight₁ (A.β r) ≤ Hβ)
    (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P) {l m₀ : ℕ} {m : Fin N → ℕ} (hl : l ≤ R₁)
    (hm : m₀ + ∑ r, m r ≤ T) (hξ : A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l ≠ 0) :
    exp (-liouV (Module.finrank ℚ K) N La L h R₁ T P Bd Hα Hβ) ≤
      ‖∏ r, ℓ r ^ m r‖ * ‖σ (A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l)‖ := by
  have hV1 : 1 ≤ V3 l La h := V3_pos l La h
  have hH := A.logHeight₁_ξ3_le_places p m (h := h) (l := l) (m₀ := m₀)
    (fun a ha j hj ↦ dvd_V3 ha hj) hp
  have hnat : (box3 N La L).card * P * (m₀ + 1) * bakerQB La L h l m₀ (V3 l La h) *
        (2 * L) ^ (∑ r, m r) ≤
      (box3 N La L).card * P * (T + 1) * bakerQB La L h R₁ T (V3 R₁ La h) * (2 * L) ^ T := by
    have h1 : m₀ + 1 ≤ T + 1 := by omega
    have h2 := bakerQB_le_bakerQB (La := La) (L := L) (h := h) hl (show m₀ ≤ T by omega)
    have h3 : (2 * L) ^ (∑ r, m r) ≤ (2 * L) ^ T := Nat.pow_le_pow_right (by omega) (by omega)
    gcongr
  have hαs : 0 ≤ logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r) :=
    add_nonneg (zero_le_logHeight₁ _) (sum_nonneg fun r _ ↦ zero_le_logHeight₁ _)
  have hHβ0 : 0 ≤ Hβ := (zero_le_logHeight₁ _).trans hHβ₀
  have hβs : (m₀ : ℝ) * logHeight₁ A.β₀ + ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ T * Hβ := by
    have e1 : (m₀ : ℝ) * logHeight₁ A.β₀ ≤ m₀ * Hβ :=
      mul_le_mul_of_nonneg_left hHβ₀ (Nat.cast_nonneg _)
    have e2 : ∑ r, (m r : ℝ) * logHeight₁ (A.β r) ≤ ∑ r, (m r : ℝ) * Hβ :=
      sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hHβ r) (Nat.cast_nonneg _)
    have e3 : ((m₀ + ∑ r, m r : ℕ) : ℝ) ≤ T := by exact_mod_cast hm
    push_cast at e3
    rw [← sum_mul] at e2
    nlinarith
  have hlL : (((l * L : ℕ) : ℝ)) ≤ ((R₁ * L : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_right L hl
  have hlogmax : log (max (((box3 N La L).card * P * (m₀ + 1) * bakerQB La L h l m₀ (V3 l La h) *
        (2 * L) ^ (∑ r, m r) : ℕ) : ℝ) 1) ≤
      log (max (((box3 N La L).card * P * (T + 1) * bakerQB La L h R₁ T (V3 R₁ La h) *
        (2 * L) ^ T : ℕ) : ℝ) 1) :=
    log_le_log (lt_of_lt_of_le one_pos (le_max_right _ _))
      (max_le_max (by exact_mod_cast hnat) le_rfl)
  have hHb : logHeight₁ (((V3 l La h : ℕ) : K) ^ m₀ * A.ξG (box3 N La L) p (F3 K h) lam3 m₀ m l) ≤
      Module.finrank ℚ K * log (max (((box3 N La L).card * P * (T + 1) *
        bakerQB La L h R₁ T (V3 R₁ La h) * (2 * L) ^ T : ℕ) : ℝ) 1) +
        (((R₁ * L : ℕ) : ℝ) * Hα + T * Hβ) := by
    refine hH.trans ?_
    have := mul_le_mul_of_nonneg_left hlogmax (Nat.cast_nonneg (Module.finrank ℚ K))
    have := mul_le_mul hlL hHα hαs (Nat.cast_nonneg _)
    linarith
  have hE := exp_neg_le_norm_proxy (σ := σ) p hBd hℓ0 hlog hm hV1 hHb hξ
  refine le_trans (exp_le_exp.mpr ?_) hE
  have hlogV : log (V3 l La h : ℝ) ≤ log (V3 R₁ La h : ℝ) :=
    log_le_log (by exact_mod_cast V3_pos l La h) (by exact_mod_cast V3_mono hl)
  have hlogV0 : 0 ≤ log (V3 l La h : ℝ) := log_nonneg (by exact_mod_cast hV1)
  have hm₀ : (m₀ : ℝ) ≤ T := by exact_mod_cast (show m₀ ≤ T by omega)
  have : (m₀ : ℝ) * log (V3 l La h) ≤ T * log (V3 R₁ La h) :=
    mul_le_mul hm₀ hlogV hlogV0 (Nat.cast_nonneg _)
  unfold liouV
  linarith

/-- **Baker's Chapter 3 Lemma 6, one step, explicit.** With the points `1, …, R₀`, new points
`≤ R₁ = R₀ t`, orders `2s → s`, the Schwarz radius `R = R₀ t^{m+1}`, and `M = supB`,
`ε = epsB`, `V = liouV`: if (N1) and (N3) hold, the proxies vanish at the new points. -/
theorem proxVanish_step_explicit {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    {La L h : ℕ} (hL : 1 ≤ L) {Bc Bℓ Bd Hα Hβ δ' : ℝ} (hB : 1 ≤ Bc)
    (hβc : ∀ r, ‖σ (A.β r)‖ ≤ Bc) (hβ₀c : ‖σ A.β₀‖ ≤ Bc) (hℓc : ∀ r, ‖ℓ r‖ ≤ Bc)
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ)
    (hBd : 0 ≤ Bd) (hℓ0 : ∀ r, ℓ r ≠ 0) (hlog : ∀ r, |log ‖ℓ r‖| ≤ Bd)
    (hHα : logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r) ≤ Hα)
    (hHβ₀ : logHeight₁ A.β₀ ≤ Hβ) (hHβ : ∀ r, logHeight₁ (A.β r) ≤ Hβ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hδ : 0 < δ')
    {p : Idx3 N → ℤ} {P : ℕ} (hP : 1 ≤ P) (hp : ∀ i ∈ box3 N La L, (p i).natAbs ≤ P)
    {R₀ s t m : ℕ} (hR₀ : 1 ≤ R₀) (hs : 1 ≤ s) (ht : 2 ≤ t) (hm : 2 ≤ m)
    (hvan : A.ProxVanish La L h p R₀ (2 * s))
    (hsmall : ((R₀ * t : ℕ) : ℝ) * L * δ' ≤ 1)
    (N1 : log (supB N La L h s P Bc (R₀ * t ^ (m + 1)) ((N + 1) * L * Bℓ)) +
        liouV (Module.finrank ℚ K) N La L h (R₀ * t) s P Bd Hα Hβ + log 4 <
        R₀ * s * (m * log t - log 4))
    (N3 : s * log (N + 1) + log (epsB N La L h (2 * s) (R₀ * t) P Bc ((N + 1) * L * Bℓ) δ') +
        log s + (s + 1) * log R₀ + R₀ * s * (log 8 + 1 + (m + 1) * log t) +
        liouV (Module.finrank ℚ K) N La L h (R₀ * t) s P Bd Hα Hβ + log 4 < 0) :
    A.ProxVanish La L h p (R₀ * t) s := by
  set Wb : ℝ := (N + 1) * L * Bℓ with hWb
  set V := liouV (Module.finrank ℚ K) N La L h (R₀ * t) s P Bd Hα Hβ with hV
  set Mb := supB N La L h s P Bc (R₀ * t ^ (m + 1)) Wb with hMb
  set ε := epsB N La L h (2 * s) (R₀ * t) P Bc Wb δ' with hε
  have hBℓ0 : 0 ≤ Bℓ := (norm_nonneg _).trans hlt
  have hWb0 : 0 ≤ Wb := by positivity
  have ht0 : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hR₀r : (1 : ℝ) ≤ R₀ := by exact_mod_cast hR₀
  have hsr : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have htm : (4 : ℝ) ≤ (t : ℝ) ^ m := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ (t : ℝ) ^ 2 := by gcongr
      _ ≤ (t : ℝ) ^ m := pow_le_pow_right₀ (by linarith) hm
  have htm1 : (t : ℝ) ^ (m + 1) = t ^ m * t := pow_succ _ _
  have hW : ∀ i ∈ box3 N La L, ‖(A.toData σ ℓ).W (0, lam3 i)‖ ≤ Wb := fun i hi ↦ by
    obtain ⟨-, hi2⟩ := mem_box3.mp hi
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact norm_W_le_of_logs hℓB hlt ⟨h1, h2⟩
  have hcard : (1 : ℝ) ≤ (box3 N La L).card := by
    rw [card_box3]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hpc : ∀ i ∈ box3 N La L, ‖(p i : ℂ)‖ ≤ (P : ℝ) := fun i hi ↦ by
    rw [Complex.norm_intCast]
    have : ((p i).natAbs : ℝ) ≤ P := by exact_mod_cast hp i hi
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  have hpr : ∀ i ∈ box3 N La L, ((p i).natAbs : ℝ) ≤ (P : ℝ) := fun i hi ↦ by
    exact_mod_cast hp i hi
  have hSt1 := one_le_stBound La L h s hB (R := (R₀ : ℝ) * t ^ (m + 1))
    (mul_nonneg (by positivity) hWb0)
  have hMb1 : 1 ≤ Mb :=
    one_le_mul_of_one_le_of_one_le hcard (one_le_mul_of_one_le_of_one_le hPr hSt1)
  have hε0 : 0 < ε := by
    have hS := one_le_stBound La L h (2 * s) hB (R := ((R₀ * t : ℕ) : ℝ))
      (mul_nonneg (Nat.cast_nonneg _) hWb0)
    have hR₁0 : (0 : ℝ) < ((R₀ * t : ℕ) : ℝ) := by
      have : 0 < R₀ * t := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    exact mul_pos (mul_pos (by linarith) (mul_pos (by linarith) (by linarith)))
      (mul_pos (mul_pos two_pos (exp_pos 1)) (mul_pos (mul_pos hR₁0 (by linarith)) hδ))
  -- the logarithmic nonnegativity facts
  have hlogN : 0 ≤ log ((N : ℝ) + 1) := log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hlogs : 0 ≤ log (s : ℝ) := log_nonneg hsr
  have hlogR₀ : 0 ≤ log (R₀ : ℝ) := log_nonneg hR₀r
  have hlogt : 0 ≤ log (t : ℝ) := log_nonneg (by linarith)
  have hlog8 : 0 ≤ log (8 : ℝ) := log_nonneg (by norm_num)
  have hrest : 0 ≤ s * log ((N : ℝ) + 1) + log s + (s + 1) * log R₀ +
      R₀ * s * (log 8 + 1 + (m + 1) * log t) := by positivity
  refine proxVanish_step_of_exp (σ := σ) (ℓ := ℓ) (R₁ := R₀ * t) (T' := s) (s := s)
    (ρ := (R₀ : ℝ) * t) (R := (R₀ : ℝ) * t ^ (m + 1)) (M := Mb)
    (ε := ε) (V := V) hvan (by omega) hR₀ (by positivity)
    (le_mul_of_one_le_right (by positivity) (by linarith)) (by push_cast; rfl)
    (by
      rw [htm1]
      have h0 : 0 < (R₀ : ℝ) * t := by positivity
      nlinarith [mul_le_mul_of_nonneg_left htm h0.le])
    (by
      rw [htm1]
      exact one_le_mul_of_one_le_of_one_le hR₀r
        (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)))
    hMb1 hε0.le ?_ ?_ ?_ ?_ ?_ ?_
  · -- the size on the disc
    intro m₀ m' hm' z hz
    exact (A.toData σ ℓ).norm_fG_box3_le_stBound hB hβc hβ₀c hℓc _ hpc hW hm' (by positivity)
      (mem_closedBall_zero_iff.mp hz)
  · -- the proxy error
    intro l hl m₀ m' hm'
    have hlr : (l : ℝ) ≤ ((R₀ * t : ℕ) : ℝ) := by exact_mod_cast hl
    have hsl : (l : ℝ) * L * δ' ≤ 1 :=
      le_trans (by gcongr) hsmall
    refine (norm_fG_box3_sub_proxy_le hℓ hℓn hB hβc hβ₀c hℓc p hpr hm' l hΛ hsl hW).trans ?_
    have hS := (termBound_le_stBound (La := La) (L := L) (h := h) (Bc := Bc) (R := (l : ℝ))
      (Wb := Wb) (show m₀ ≤ 2 * s by omega)).trans (stBound_mono hB hWb0 le_rfl hlr)
    have hSt0 : 0 ≤ stBound La L h (2 * s) Bc ((R₀ * t : ℕ) : ℝ) Wb :=
      zero_le_one.trans (one_le_stBound _ _ _ _ hB (mul_nonneg (Nat.cast_nonneg _) hWb0))
    have hlL : (l : ℝ) * L * δ' ≤ ((R₀ * t : ℕ) : ℝ) * L * δ' := by gcongr
    rw [hε]
    unfold epsB
    rw [mul_assoc ((box3 N La L).card : ℝ)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity))
      (mul_le_mul_of_nonneg_left hlL (by positivity)) (by positivity)
      (mul_nonneg (by positivity) hSt0)) (by positivity)
  · -- the Liouville bound
    intro l _ hl1 m₀ m' hm' hne
    exact exp_neg_liouV_le p hL hBd hℓ0 hlog hHα hHβ₀ hHβ hp hl1 hm' hne
  · -- (N1): the Schwarz term
    have hRt0 : 0 < (R₀ : ℝ) * t := by positivity
    have hden : 0 < (R₀ : ℝ) * t ^ (m + 1) - R₀ * t := by
      rw [htm1]
      linarith [mul_lt_mul_of_pos_left (show (1 : ℝ) < t ^ m by linarith) hRt0]
    have hq0 : 0 ≤ 2 * ((R₀ : ℝ) * t) / (R₀ * t ^ (m + 1) - R₀ * t) :=
      div_nonneg (by positivity) hden.le
    have hMb0 : 0 < Mb := by linarith
    have hq : 2 * ((R₀ : ℝ) * t) / (R₀ * t ^ (m + 1) - R₀ * t) ≤ 4 / (t : ℝ) ^ m := by
      rw [div_le_div_iff₀ hden (by positivity), htm1]
      have : 0 ≤ (R₀ : ℝ) * t * ((t : ℝ) ^ m - 2) := by
        have : (0 : ℝ) ≤ (t : ℝ) ^ m - 2 := by linarith
        positivity
      linarith
    have hX0 : 0 < Mb * (4 / (t : ℝ) ^ m) ^ (R₀ * s) := by
      have : 0 < 4 / (t : ℝ) ^ m := by positivity
      positivity
    have hlogX : log (Mb * (4 / (t : ℝ) ^ m) ^ (R₀ * s)) =
        log Mb + R₀ * s * (log 4 - m * log t) := by
      rw [log_mul (by positivity) (by positivity), log_pow, log_div (by norm_num) (by positivity),
        log_pow]
      push_cast; ring
    calc Mb * (2 * ((R₀ : ℝ) * t) / (R₀ * t ^ (m + 1) - R₀ * t)) ^ (R₀ * s)
        ≤ Mb * (4 / (t : ℝ) ^ m) ^ (R₀ * s) := by gcongr
      _ < exp (-V) / 4 := lt_exp_neg_div_four hX0 (by rw [hlogX]; linarith)
  · -- (N3): the interpolation error
    set c : ℝ := (t : ℝ) ^ (m + 1)
    have hc0 : 0 ≤ c := by positivity
    have hfd := pow_div_factorial_pred_le hR₀ hc0
    have hf : (0 : ℝ) < (R₀ - 1).factorial := by exact_mod_cast Nat.factorial_pos _
    have hE : ((N : ℝ) + 1) ^ s * ε * s * R₀ * (8 * (R₀ * c)) ^ (s * R₀) /
          ((R₀ - 1).factorial) ^ s ≤
        ((N : ℝ) + 1) ^ s * ε * s * R₀ * (R₀ * (8 * exp 1 * c) ^ R₀) ^ s := by
      rw [mul_comm s R₀, pow_mul, mul_div_assoc, ← div_pow]
      gcongr
    have hX0 : 0 < ((N : ℝ) + 1) ^ s * ε * s * R₀ * (R₀ * (8 * exp 1 * c) ^ R₀) ^ s := by
      positivity
    have hlogX : log (((N : ℝ) + 1) ^ s * ε * s * R₀ * (R₀ * (8 * exp 1 * c) ^ R₀) ^ s) =
        s * log ((N : ℝ) + 1) + log ε + log s + (s + 1) * log R₀ +
          R₀ * s * (log 8 + 1 + (m + 1) * log t) := by
      have hc : log (8 * exp 1 * c) = log 8 + 1 + (m + 1) * log t := by
        rw [log_mul (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
          log_exp, log_pow]
        push_cast; ring
      rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_pow, log_pow, log_mul (by positivity) (by positivity), log_pow, hc]
      ring
    exact lt_of_le_of_lt hE (lt_exp_neg_div_four hX0 (by rw [hlogX]; linarith))
  · -- `ε < e^{−V}/4`
    exact lt_exp_neg_div_four hε0 (by linarith)

end AlgData

end Matveev.Baker
