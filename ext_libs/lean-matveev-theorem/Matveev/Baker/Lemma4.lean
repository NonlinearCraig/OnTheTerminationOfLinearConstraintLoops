module

public import Matveev.Baker.Extrapolation
public import Matveev.Baker.LiouvilleBox
public import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Baker's Lemma 4 (extrapolation) with Baker's parameters

Blueprint B4. Baker's parameters are real powers of `h`; we take `h = t^k` with `k = 8n`, so that
they become integer powers of `t` (Baker only needs one sufficiently large `h`):

* `L = h^{2 − 1/(4n)} = t^{2k−2}` (the box `[0, L]^{N+2}`, `N = n − 1`),
* `R_J = h^{1 + J/(8n)} = t^{k+J}` (the points `1, …, R_J`),
* `S_J = h²/2^J = ⌊t^{2k}/2^J⌋` (the total orders),
* coefficients `|p(j)| ≤ e^{h³} = exp(t^{3k})`.

**Lemma 4** (`lemma4`): for `t` large enough (depending only on the data), if `f_m` vanishes at
`1, …, t^k` for all orders `≤ t^{2k}`, then it vanishes at `1, …, t^{k+J}` for all orders
`≤ ⌊t^{2k}/2^J⌋`, for every `J ≤ k²`.

The induction step (`lemma4_step`) applies `vanishes_step` with `ρ = t^{k+J+1}`,
`R = t^{k+J+2}`, multiplicity `s = ⌊t^{2k}/2^{J+1}⌋`, the size bound `norm_f_box_le_exp` and the
Liouville bound `log_norm_f_box_ge`. The numerics (`lemma4_numerics`): both bounds are
`O(t^{3k+J})`, while the Schwarz gain is `R_J · s · log((t−1)/2) ≫ t^{3k+J} log t`.
-/

@[expose] public section

open Real Filter Height Metric

namespace Matveev.Baker

/-- **The numerical heart of Lemma 4.** With `x ≥ 1`, `L = x^{2k−2}`, `0 ≤ T ≤ x^{2k}`,
`l ≤ x^{k+J+1}`, `log P ≤ x^{3k}` and `Λ = log(4B² · 2x^{3k+J})`, the sum of the
logarithmic size bound and the Liouville bound is at most a constant times `x^{3k+J}`. -/
lemma lemma4_numerics {N k J : ℕ} (hk : 1 ≤ k) {x B Dd L T l P : ℝ} (hx : 1 ≤ x) (hB : 1 ≤ B)
    (hD : 0 ≤ Dd) (hL : L = x ^ (2 * k - 2)) (hT0 : 0 ≤ T) (hT : T ≤ x ^ (2 * k))
    (hl : l ≤ x ^ (k + J + 1)) (hP : log P ≤ x ^ (3 * k)) :
    ((N : ℝ) + 3 + 2 * T + L) * log (4 * B ^ 2 * (2 * x ^ (3 * k + J))) + log P +
        2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + J + 2) +
      (2 * T * B + Dd * (((N : ℝ) + 3 + 2 * T + L) * log (4 * B ^ 2 * (2 * x ^ (3 * k + J))) +
        log P) + l * L * ((N : ℝ) + 1) * B) ≤
      ((1 + Dd) * (((N : ℝ) + 6) * (8 * B ^ 2 + ((3 * k + J : ℕ) : ℝ)) + 1) +
        4 * ((N : ℝ) + 1) * B ^ 2 + 2 * B + ((N : ℝ) + 1) * B) * x ^ (3 * k + J) := by
  set e := 3 * k + J with he
  set Λ := log (4 * B ^ 2 * (2 * x ^ e)) with hΛ_def
  set A := (N : ℝ) + 3 + 2 * T + L with hA_def
  have hx0 : 0 ≤ x := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx
  have hL0 : 0 ≤ L := hL ▸ pow_nonneg hx0 _
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  -- `Λ ≤ (8B² + e) x`
  have hΛ0 : 0 ≤ Λ := log_nonneg (by nlinarith [hpow1 e, one_le_pow₀ hB (n := 2)])
  have hΛ : Λ ≤ (8 * B ^ 2 + e) * x := by
    rw [hΛ_def, show 4 * B ^ 2 * (2 * x ^ e) = (8 * B ^ 2) * x ^ e by ring,
      log_mul (by positivity) (by have := hpow1 e; positivity), log_pow]
    have h1 : log (8 * B ^ 2) ≤ 8 * B ^ 2 := log_le_self (by positivity)
    have h3 : (e : ℝ) * log x ≤ e * x :=
      mul_le_mul_of_nonneg_left (log_le_self hx0) (Nat.cast_nonneg _)
    have h4 : 8 * B ^ 2 ≤ 8 * B ^ 2 * x := le_mul_of_one_le_right (by positivity) hx
    nlinarith
  -- `A = N + 3 + 2T + L ≤ (N + 6) x^{2k}`
  have hA : A ≤ ((N : ℝ) + 6) * x ^ (2 * k) := by
    have h1 := hpow1 (2 * k)
    have h2 : L ≤ x ^ (2 * k) := hL ▸ hmono _ _ (by omega)
    nlinarith
  have hA0 : 0 ≤ A := by positivity
  have p1 : A * Λ ≤ ((N : ℝ) + 6) * (8 * B ^ 2 + e) * x ^ e := by
    calc A * Λ ≤ (((N : ℝ) + 6) * x ^ (2 * k)) * ((8 * B ^ 2 + e) * x) :=
          mul_le_mul hA hΛ hΛ0 (by positivity)
      _ = ((N : ℝ) + 6) * (8 * B ^ 2 + e) * x ^ (2 * k + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hmono _ _ (by omega)) (by positivity)
  have p2 : log P ≤ x ^ e := hP.trans (hmono _ _ (by omega))
  have p3 : (L + 1) * x ^ (k + J + 2) ≤ 2 * x ^ e := by
    have h1 : L + 1 ≤ 2 * x ^ (2 * k - 2) := by rw [hL]; linarith [hpow1 (2 * k - 2)]
    calc (L + 1) * x ^ (k + J + 2) ≤ 2 * x ^ (2 * k - 2) * x ^ (k + J + 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 2 * x ^ e := by rw [mul_assoc, ← pow_add]; congr 2; omega
  have p4 : T ≤ x ^ e := hT.trans (hmono _ _ (by omega))
  have p5 : l * L ≤ x ^ e := by
    calc l * L ≤ x ^ (k + J + 1) * x ^ (2 * k - 2) := by
          rw [hL]; exact mul_le_mul_of_nonneg_right hl (pow_nonneg hx0 _)
      _ = x ^ (3 * k + J - 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ x ^ e := hmono _ _ (by omega)
  have h1D : 0 ≤ 1 + Dd := by linarith
  calc A * Λ + log P + 2 * ((N : ℝ) + 1) * (L + 1) * B ^ 2 * x ^ (k + J + 2) +
        (2 * T * B + Dd * (A * Λ + log P) + l * L * ((N : ℝ) + 1) * B)
      = (1 + Dd) * (A * Λ) + (1 + Dd) * log P +
          2 * ((N : ℝ) + 1) * B ^ 2 * ((L + 1) * x ^ (k + J + 2)) + 2 * B * T +
          ((N : ℝ) + 1) * B * (l * L) := by ring
    _ ≤ (1 + Dd) * (((N : ℝ) + 6) * (8 * B ^ 2 + e) * x ^ e) + (1 + Dd) * x ^ e +
          2 * ((N : ℝ) + 1) * B ^ 2 * (2 * x ^ e) + 2 * B * x ^ e +
          ((N : ℝ) + 1) * B * x ^ e :=
        add_le_add (add_le_add (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left p1 h1D) (mul_le_mul_of_nonneg_left p2 h1D))
          (mul_le_mul_of_nonneg_left p3 (by positivity)))
          (mul_le_mul_of_nonneg_left p4 (by positivity)))
          (mul_le_mul_of_nonneg_left p5 (by positivity))
    _ = _ := by ring

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

/-- **Baker's Lemma 4, one step, with Baker's parameters.** For `t` large enough, if `f_m`
vanishes at `1, …, t^{k+J}` for all orders `≤ ⌊t^{2k}/2^J⌋`, then it vanishes at
`1, …, t^{k+J+1}` for all orders `≤ ⌊t^{2k}/2^{J+1}⌋`. -/
theorem lemma4_step (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {k : ℕ} (hk : 1 ≤ k) (J : ℕ) {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ p : Idx N → ℤ,
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) →
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ (k + J))
        (t ^ (2 * k) / 2 ^ J) →
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ (k + J + 1))
        (t ^ (2 * k) / 2 ^ (J + 1)) := by
  set Dd : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hDd
  set C : ℝ := (1 + Dd) * (((N : ℝ) + 6) * (8 * B ^ 2 + ((3 * k + J : ℕ) : ℝ)) + 1) +
    4 * ((N : ℝ) + 1) * B ^ 2 + 2 * B + ((N : ℝ) + 1) * B with hC
  have hev1 : ∀ᶠ t : ℕ in atTop, 2 ^ (J + 2) ≤ t := eventually_ge_atTop _
  have hev2 : ∀ᶠ t : ℕ in atTop, 4 ≤ t := eventually_ge_atTop _
  have hev3 : ∀ᶠ t : ℕ in atTop, 2 * exp (2 ^ (J + 2) * C) + 1 < (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [hev1, hev2, hev3] with t ht1 ht2 ht3
  intro p hp hvan
  have hD : 0 ≤ Dd := Nat.cast_nonneg _
  have hB0 : 0 ≤ B := by linarith
  set x : ℝ := ((t : ℕ) : ℝ) with hx_def
  have hx4 : 4 ≤ x := by rw [hx_def]; exact_mod_cast ht2
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hmono : ∀ a b : ℕ, a ≤ b → x ^ a ≤ x ^ b := fun a b h ↦ pow_le_pow_right₀ hx1 h
  have hpow1 : ∀ a : ℕ, 1 ≤ x ^ a := fun a ↦ one_le_pow₀ hx1
  -- the coefficient bound
  set Pn : ℕ := ⌊exp (x ^ (3 * k))⌋₊ with hPn
  have hPn1 : 1 ≤ Pn := Nat.le_floor (by simpa using one_le_exp (by positivity))
  have hPnle : (Pn : ℝ) ≤ exp (x ^ (3 * k)) := Nat.floor_le (exp_pos _).le
  have hPn0 : (0 : ℝ) < Pn := by exact_mod_cast hPn1
  have hlogP : log Pn ≤ x ^ (3 * k) := by
    simpa using log_le_log hPn0 hPnle
  have hpP : ∀ j ∈ box N (t ^ (2 * k - 2)), (p j).natAbs ≤ Pn :=
    fun j hj ↦ Nat.le_floor (hp j hj)
  -- the parameters
  set e := 3 * k + J with he
  set X : ℝ := 2 * x ^ e with hX
  have hLcast : ((t ^ (2 * k - 2) : ℕ) : ℝ) = x ^ (2 * k - 2) := by push_cast; rfl
  have hscast_le : ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) ≤ x ^ (2 * k) := by
    have : t ^ (2 * k) / 2 ^ (J + 1) ≤ t ^ (2 * k) := Nat.div_le_self _ _
    have h' : ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) ≤ ((t ^ (2 * k) : ℕ) : ℝ) := by
      exact_mod_cast this
    rw [hx_def]; simpa using h'
  have hLX : ((t ^ (2 * k - 2) : ℕ) : ℝ) + 1 ≤ X := by
    rw [hLcast, hX]; linarith [hmono (2 * k - 2) e (by omega), hpow1 e]
  have hTX : ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) + 1 ≤ X := by
    rw [hX]; linarith [hmono (2 * k) e (by omega), hpow1 e]
  have hRX : x ^ (k + J + 2) ≤ X := by
    rw [hX]; linarith [hmono (k + J + 2) e (by omega), hpow1 e]
  -- the lower bound for `s = ⌊t^{2k}/2^{J+1}⌋`
  have hs_lower : x ^ (2 * k) / 2 ^ (J + 2) ≤ ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) := by
    have h1 := Nat.lt_mul_div_succ (b := 2 ^ (J + 1)) (t ^ (2 * k)) (by positivity)
    have h2 : 2 * 2 ^ (J + 1) ≤ t ^ (2 * k) := by
      calc 2 * 2 ^ (J + 1) = 2 ^ (J + 2) := by ring
        _ ≤ t := ht1
        _ ≤ t ^ (2 * k) := Nat.le_self_pow (by omega) t
    have h1' : (x ^ (2 * k)) < 2 ^ (J + 1) * (((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) + 1) := by
      rw [hx_def]; exact_mod_cast h1
    have h2' : 2 * 2 ^ (J + 1) ≤ x ^ (2 * k) := by rw [hx_def]; exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    have : (2 : ℝ) ^ (J + 2) = 2 * 2 ^ (J + 1) := by ring
    rw [this]
    nlinarith
  -- `Lg = log((x−1)/2) > 2^{J+2} C`
  set Lg := log ((x - 1) / 2) with hLg_def
  have hLg : 2 ^ (J + 2) * C < Lg := by
    rw [hLg_def, ← log_exp (2 ^ (J + 2) * C)]
    exact log_lt_log (exp_pos _) (by linarith)
  have hC0 : 0 ≤ C := by positivity
  have hLg0 : 0 ≤ Lg := (by positivity : (0 : ℝ) ≤ 2 ^ (J + 2) * C).trans hLg.le
  refine Data.vanishes_step hvan (s := t ^ (2 * k) / 2 ^ (J + 1)) ?_ (ρ := x ^ (k + J + 1))
    (R := x ^ (k + J + 2))
    (M := exp ((N + 3 + 2 * ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) +
      ((t ^ (2 * k - 2) : ℕ) : ℝ)) * log (4 * B ^ 2 * X) + log Pn +
        2 * (N + 1) * (((t ^ (2 * k - 2) : ℕ) : ℝ) + 1) * B ^ 2 * x ^ (k + J + 2)))
    (by positivity) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [pow_succ, ← Nat.div_div_eq_div_mul]
    omega
  · push_cast; exact hmono _ _ (by omega)
  · push_cast; exact le_rfl
  · have h := pow_pos hx0 (k + J + 1)
    rw [show x ^ (k + J + 2) = x ^ (k + J + 1) * x from pow_succ _ _]
    nlinarith
  · refine one_le_exp (add_nonneg (add_nonneg (mul_nonneg (by positivity)
      (log_nonneg (by nlinarith [hpow1 e, one_le_pow₀ hB (n := 2)]))) (log_nonneg (by
        exact_mod_cast hPn1))) (by positivity))
  · intro m₀ m hm z hz
    rw [mem_closedBall, dist_zero_right] at hz
    exact (A.toData σ ℓ).norm_f_box_le_exp hB hβc hβ₀c hℓc _ hPn0
      (fun j hj ↦ by
        rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
        exact_mod_cast hpP j hj) hm (hpow1 _) hLX hTX hRX hz
  · intro l hl0 hl1 m₀ m hm hf
    have hlX : (l : ℝ) + 1 ≤ X := by
      have : (l : ℝ) ≤ x ^ (k + J + 1) := by rw [hx_def]; exact_mod_cast hl1
      rw [hX]; linarith [hmono (k + J + 1) e (by omega), hpow1 e]
    have hV := log_norm_f_box_ge hℓ hℓn hrel hB hlogℓ hα hαn hβ hβ₀ Pn hPn1 p hpP hLX hTX hlX
      hm hf
    have hnum := lemma4_numerics (N := N) (J := J) hk hx1 hB hD hLcast
      (Nat.cast_nonneg _) hscast_le (l := (l : ℝ)) (by rw [hx_def]; exact_mod_cast hl1) hlogP
    -- the gain
    have hgain : C * x ^ e < ((t ^ (k + J) * (t ^ (2 * k) / 2 ^ (J + 1)) : ℕ) : ℝ) * Lg := by
      have hxe : x ^ (k + J) * x ^ (2 * k) = x ^ e := by rw [← pow_add]; congr 1; omega
      calc C * x ^ e < x ^ e * Lg / 2 ^ (J + 2) := by
            rw [lt_div_iff₀ (by positivity)]
            have := mul_lt_mul_of_pos_left hLg (pow_pos hx0 e)
            calc C * x ^ e * 2 ^ (J + 2) = x ^ e * (2 ^ (J + 2) * C) := by ring
              _ < x ^ e * Lg := this
        _ = x ^ (k + J) * (x ^ (2 * k) / 2 ^ (J + 2)) * Lg := by rw [← hxe]; ring
        _ ≤ x ^ (k + J) * ((t ^ (2 * k) / 2 ^ (J + 1) : ℕ) : ℝ) * Lg := by gcongr
        _ = _ := by rw [hx_def]; push_cast; ring
    have hq : 2 * x ^ (k + J + 1) / (x ^ (k + J + 2) - x ^ (k + J + 1)) = exp (-Lg) := by
      rw [exp_neg, hLg_def, exp_log (by linarith)]
      have : x ^ (k + J + 2) - x ^ (k + J + 1) = x ^ (k + J + 1) * (x - 1) := by ring
      rw [this]
      field_simp
    rw [hq, ← exp_natCast_mul, ← exp_add]
    refine lt_of_lt_of_eq (exp_lt_exp.mpr ?_) (exp_log (norm_pos_iff.mpr hf))
    simp only [hX, he, hDd] at hV hnum hgain ⊢
    linarith

/-- **Baker's Lemma 4** (with `h = t^k`, `k = 8n` in Baker's application). Let `B ≥ 1` bound
the data: `|σ β_r|, |σ β₀|, |ℓ_r|, |log|ℓ_r||` and the heights `h(α_r), h(αₙ), h(β_r), h(β₀)`.
Then for every large enough `t`: if `p` has `|p(j)| ≤ exp(t^{3k})` on the box `[0, t^{2k−2}]^{N+2}`
and `f_m` vanishes at `1, …, t^k` for all orders `≤ t^{2k}` (Baker's Lemma 2), then for every
`J ≤ k²`, `f_m` vanishes at `1, …, t^{k+J}` for all orders `≤ ⌊t^{2k}/2^J⌋`. -/
theorem lemma4 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    {k : ℕ} (hk : 1 ≤ k) {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B) :
    ∀ᶠ t : ℕ in atTop, ∀ p : Idx N → ℤ,
      (∀ j ∈ box N (t ^ (2 * k - 2)), ((p j).natAbs : ℝ) ≤ exp ((t : ℝ) ^ (3 * k))) →
      (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ)) (t ^ k)
        (t ^ (2 * k)) →
      ∀ J ≤ k ^ 2, (A.toData σ ℓ).Vanishes (box N (t ^ (2 * k - 2))) (fun j ↦ (p j : ℂ))
        (t ^ (k + J)) (t ^ (2 * k) / 2 ^ J) := by
  have h := (eventually_all_finset (Finset.range (k ^ 2))).mpr fun J _ ↦
    lemma4_step hℓ hℓn hrel hk J hB hβc hβ₀c hℓc hlogℓ hα hαn hβ hβ₀
  filter_upwards [h] with t ht p hp h0
  exact Data.vanishes_of_steps (fun J ↦ t ^ (k + J)) (fun J ↦ t ^ (2 * k) / 2 ^ J)
    (by simpa using h0) (fun K hK ↦ ht K (Finset.mem_range.mpr hK) p hp)

end AlgData

end Matveev.Baker
