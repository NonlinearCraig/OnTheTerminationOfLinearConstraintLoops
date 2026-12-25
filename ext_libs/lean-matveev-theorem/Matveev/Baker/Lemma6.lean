module

public import Matveev.Baker.Lemma6Numerics

/-!
# Baker's Chapter 3 Lemma 6 (extrapolation), assembled

Blueprint C8, complete. With Baker's parameters (`t = 2^a`, `M = 8 n m`, `k = t^M`,
`L = t^{M−2m}`, `L₋₁ = h − 1`), Siegel's lemma (`exists_p_proxies_vanish`, with `R = h`,
`T = k`) gives integers `p`, not all zero, with `log |p| ≤ g h k · cP6`, such that the proxies
vanish at `1 ≤ l ≤ h`, `m₀ + |m| ≤ k`. Then `proxVanish_step_explicit` and `lemma6_numerics`
extrapolate, step by step for `J ≤ J_max ≤ a(m−1)`:

`ξ_{m₀, m}(l) = 0` for `1 ≤ l ≤ h t^J`, `m₀ + |m| ≤ k / 2^J`

(`lemma6`), under the conditions `HN1` on `m, a` and `log δ' + h t^{J_max} k · Cδ6 ≤ 0` on the
approximation `|ℓ̃ₙ − ℓₙ| ≤ δ'`.
-/

@[expose] public section

open Real Finset Height NumberField

namespace Matveev.Baker

/-- **Siegel's bound for the coefficients, logarithmically**: `1 ≤ P` and `log P ≤ g h k cP6`
for the bound `P` of `exists_p_proxies_vanish` with `R = h`, `T = k`. -/
lemma siegelP_bound {N a m h La L : ℕ} {Ga Gb CK g : ℝ} (hLa : La = h - 1)
    (hL : L = 2 ^ (a * (mexp N m - 2 * m))) (ha : 1 ≤ a) (hm : 2 ≤ m) (hh : 1 ≤ h)
    (hkh : ((a * mexp N m : ℕ) : ℝ) * log 2 ≤ h) (hg : 1 ≤ g) (hGa : 1 ≤ Ga) (hGb : 1 ≤ Gb)
    (hGbg : log Gb ≤ g * h) :
    1 ≤ ((La : ℝ) + 1) * ((L : ℝ) + 1) ^ (N + 2) *
        max 1 (CK * houseBound3 N Ga Gb La L h h (2 ^ (a * mexp N m))) ∧
    log (((La : ℝ) + 1) * ((L : ℝ) + 1) ^ (N + 2) *
        max 1 (CK * houseBound3 N Ga Gb La L h h (2 ^ (a * mexp N m)))) ≤
      g * h * 2 ^ (a * mexp N m) * cP6 N CK Ga := by
  obtain ⟨hLk, -, -, -, -⟩ := params_nat (N := N) (K := 0) h ha hm (by
    have : a ≤ a * (m - 1) := Nat.le_mul_of_pos_right a (by omega)
    omega)
  rw [← hL] at hLk
  have hkk : (((2 ^ (a * mexp N m) : ℕ)) : ℝ) = (2 : ℝ) ^ (a * mexp N m) := by push_cast; ring
  rw [← hkk]
  set k : ℕ := 2 ^ (a * mexp N m) with hk
  set HB := houseBound3 N Ga Gb La L h h k with hHB
  have hHB1 : 1 ≤ HB := one_le_houseBound3 hGa hGb La L h h k
  have hLar : (La : ℝ) + 1 = h := by rw [hLa, Nat.cast_sub hh, Nat.cast_one]; ring
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hLr : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hkr : ((L : ℝ) + 1) ≤ k := by exact_mod_cast hLk
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hlogk : log (k : ℝ) ≤ h := by rw [hk]; push_cast; rw [log_pow]; exact hkh
  have hgh : (h : ℝ) ≤ g * h := le_mul_of_one_le_left (by linarith) hg
  have hΛ1 : 1 ≤ g * h := one_le_mul_of_one_le_of_one_le hg hhr
  have hlogL : log ((L : ℝ) + 1) ≤ g * h :=
    ((log_le_log (by linarith) hkr).trans hlogk).trans hgh
  have hlogk' : log (k : ℝ) ≤ g * h := hlogk.trans hgh
  have hmax1 : 1 ≤ max 1 (CK * HB) := le_max_left _ _
  refine ⟨?_, ?_⟩
  · rw [hLar]
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hhr (one_le_pow₀ (by linarith))) hmax1
  have hmaxle : max 1 (CK * HB) ≤ max 1 CK * HB :=
    max_le (one_le_mul_of_one_le_of_one_le (le_max_left _ _) hHB1)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))
  have hlogmax : log (max 1 (CK * HB)) ≤ log (max 1 CK) + log HB := by
    rw [← log_mul (by positivity) (by linarith)]
    exact log_le_log (by linarith) hmaxle
  have hHBb := log_houseBound3_le (N := N) (La := La) (L := L) (h := h) (R := h) (T := k)
    (Λ := g * h) hGa hGb hΛ1 hlogk' hlogL hGbg
  have hl2 := log_two_lt_one
  have hl20 := log_two_pos'
  -- `log V(h; 2h − 1) ≤ 18 h`
  have hV : log (V3 h La h : ℝ) ≤ 18 * h := by
    have hV0 := log_V3_le h La h (by omega)
    rw [show (La : ℝ) + h = 2 * h - 1 by linarith] at hV0
    have hc0 : (0 : ℝ) < 2 * h - 1 := by linarith
    have hr : ((h : ℝ) + (2 * h - 1)) / (2 * h - 1) ≤ 2 := by
      rw [div_le_iff₀ hc0]; linarith
    have hl := log_le_log (by positivity) hr
    have hl0 : 0 ≤ log (((h : ℝ) + (2 * h - 1)) / (2 * h - 1)) :=
      log_nonneg (by rw [le_div_iff₀ hc0]; linarith)
    have e : (2 * (h : ℝ) - 1) * (log (((h : ℝ) + (2 * h - 1)) / (2 * h - 1)) + 8) ≤
        (2 * h - 1) * 9 := mul_le_mul_of_nonneg_left (by linarith) hc0.le
    linarith
  have hkV : (k : ℝ) * log (V3 h La h) ≤ 18 * (h * k) := by
    have := mul_le_mul_of_nonneg_left hV (by linarith : (0 : ℝ) ≤ k); linarith
  have h3 : ((h : ℝ) + La + h + 1) * (L + 1) * log 2 ≤ 3 * (h * k) := by
    rw [show (h : ℝ) + La + h + 1 = 3 * h by linarith]
    have e1 := mul_le_mul_of_nonneg_left hkr (by positivity : (0 : ℝ) ≤ 3 * h)
    have e2 : 3 * (h : ℝ) * (L + 1) * log 2 ≤ 3 * h * (L + 1) :=
      mul_le_of_le_one_right (by positivity) hl2.le
    linarith
  have hlGa : 0 ≤ log Ga := log_nonneg hGa
  have F1 : g * h ≤ g * h * k := le_mul_of_one_le_right (by linarith) hk1
  have F2 : (h : ℝ) * k ≤ g * h * k := by
    have := mul_le_mul_of_nonneg_right hgh (by linarith : (0 : ℝ) ≤ k); linarith
  have h4 : ((N : ℝ) + 1) * (h * L) * log Ga ≤ (N + 1) * log Ga * (g * h * k) := by
    have e1 : (h : ℝ) * L ≤ g * h * k :=
      (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans F2
    have := mul_le_mul_of_nonneg_left e1 (by positivity : (0 : ℝ) ≤ (N + 1) * log Ga)
    linarith
  have hlc : 0 ≤ log (max 1 CK) := log_nonneg (le_max_left _ _)
  have F3 : log (max 1 CK) ≤ log (max 1 CK) * (g * h * k) :=
    le_mul_of_one_le_right hlc (by linarith)
  have F4 : ((N : ℝ) + 2) * log ((L : ℝ) + 1) ≤ (N + 2) * (g * h * k) :=
    mul_le_mul_of_nonneg_left (hlogL.trans F1) (by positivity)
  have hlogh : log (h : ℝ) ≤ g * h * k := (log_le_self (by linarith)).trans (hgh.trans F1)
  have F5 : 7 * (k : ℝ) * (g * h) = 7 * (g * h * k) := by ring
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_pow,
    hLar]
  push_cast
  unfold cP6
  linarith

/-- **The counting condition** of Siegel's lemma for Baker's parameters, from `D + N + 2 ≤ a m`. -/
lemma count_ok {N D a m h La L : ℕ} (hLa : La = h - 1) (hL : L = 2 ^ (a * (mexp N m - 2 * m)))
    (hh : 1 ≤ h) (hu : D + N + 2 ≤ a * m) :
    2 * (h * (2 ^ (a * mexp N m) + 1) ^ (N + 1) * D) ≤ (La + 1) * (L + 1) ^ (N + 2) := by
  have hLa1 : La + 1 = h := by omega
  rw [hLa1, hL]
  have hw8 : a * mexp N m = 8 * (N + 1) * (a * m) := by unfold mexp; ring
  have hLe : a * (mexp N m - 2 * m) = a * mexp N m - 2 * (a * m) := by
    rw [Nat.mul_sub, show a * (2 * m) = 2 * (a * m) by ring]
  rw [hLe]
  generalize a * mexp N m = W at *
  generalize a * m = u at *
  have hV' : W - 2 * u = (8 * N + 6) * u := by
    have : 8 * (N + 1) * u = (8 * N + 6) * u + 2 * u := by ring
    omega
  rw [hV']
  have hexp : D + 1 + (W + 1) * (N + 1) ≤ (8 * N + 6) * u * (N + 2) := by
    rw [hw8]; nlinarith [Nat.zero_le (N * u)]
  have h2D : 2 * D ≤ 2 ^ (D + 1) := by
    have := Nat.lt_two_pow_self (n := D); rw [pow_succ]; omega
  have hW1 : (2 ^ W + 1) ^ (N + 1) ≤ 2 ^ ((W + 1) * (N + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := W); omega) _
  calc 2 * (h * (2 ^ W + 1) ^ (N + 1) * D) = h * ((2 * D) * (2 ^ W + 1) ^ (N + 1)) := by ring
    _ ≤ h * (2 ^ (D + 1) * 2 ^ ((W + 1) * (N + 1))) := by gcongr
    _ = h * 2 ^ (D + 1 + (W + 1) * (N + 1)) := by rw [← pow_add]
    _ ≤ h * 2 ^ ((8 * N + 6) * u * (N + 2)) := by gcongr
    _ = h * (2 ^ ((8 * N + 6) * u)) ^ (N + 2) := by rw [pow_mul]
    _ ≤ h * (2 ^ ((8 * N + 6) * u) + 1) ^ (N + 2) := by gcongr; omega

lemma Cδ6_nonneg (N m a : ℕ) {CK Ga g Bℓ : ℝ} (hGa : 1 ≤ Ga) (hg : 0 ≤ g) (hBℓ : 0 ≤ Bℓ) :
    0 ≤ Cδ6 N m a CK Ga g Bℓ := by
  unfold Cδ6
  have := cP6_nonneg N (CK := CK) hGa
  have := log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)] : (1 : ℝ) ≤ (N : ℝ) + 1)
  have := log_two_pos'
  positivity

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ}

/-- **Baker's Chapter 3 Lemma 6.** For Baker's parameters (`t = 2^a`, `M = 8(N+1)m`, `k = t^M`,
`L = t^{M−2m}`, `L₋₁ = h − 1`), assuming `h ≥ M log t`, the size conditions `log B_c`,
`log G_β`, `H_β ≤ g h`, the condition `HN1` on `m, a` and the approximation condition
`log δ' + h t^{J_max} k · Cδ6 ≤ 0`, there are integers `p(i)`, not all zero on the box, with
`|p| ≤ P`, `log P ≤ g h k · cP6`, such that for every `J ≤ J_max ≤ a(m−1)` all the proxies
vanish: `ξ_{m₀, m}(l) = 0` for `1 ≤ l ≤ h t^J`, `m₀ + |m| ≤ k/2^J`. -/
theorem lemma6 {ℓn : ℂ}
    (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r)) (hℓn : Complex.exp ℓn = σ A.αn)
    {Bc Bℓ Bd Hα Hβ g δ' : ℝ} (hB : 1 ≤ Bc)
    (hβc : ∀ r, ‖σ (A.β r)‖ ≤ Bc) (hβ₀c : ‖σ A.β₀‖ ≤ Bc) (hℓc : ∀ r, ‖ℓ r‖ ≤ Bc)
    (hℓB : ∀ r, ‖ℓ r‖ ≤ Bℓ) (hlt : ‖σ A.β₀ + ∑ r, σ (A.β r) * ℓ r‖ ≤ Bℓ)
    (hBd : 0 ≤ Bd) (hℓ0 : ∀ r, ℓ r ≠ 0) (hlog : ∀ r, |log ‖ℓ r‖| ≤ Bd)
    (hHα : logHeight₁ A.αn + ∑ r, logHeight₁ (A.α r) ≤ Hα)
    (hHβ₀ : logHeight₁ A.β₀ ≤ Hβ) (hHβ : ∀ r, logHeight₁ (A.β r) ≤ Hβ)
    (hΛ : ‖(σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) - ℓn‖ ≤ δ') (hδ : 0 < δ')
    {δa δb : ℕ} (hδa : 0 < δa) (hδb : 0 < δb) {Ga Gb : ℝ}
    (hGa : 1 ≤ Ga) (hδGa : (δa : ℝ) ≤ Ga) (hGb : 1 ≤ Gb) (hδGb : (δb : ℝ) ≤ Gb)
    (iα : ∀ r, IsIntegral ℤ ((δa : K) * A.α r)) (iαn : IsIntegral ℤ ((δa : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δb : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δb : K) * A.β₀))
    (gα : ∀ r, house ((δa : K) * A.α r) ≤ Ga) (gαn : house ((δa : K) * A.αn) ≤ Ga)
    (gβ : ∀ r, house ((δb : K) * A.β r) ≤ Gb) (gβ₀ : house ((δb : K) * A.β₀) ≤ Gb)
    {a m h Jmax : ℕ} (ha : 1 ≤ a) (hm : 2 ≤ m) (hh : 1 ≤ h) (hJ : Jmax ≤ a * (m - 1))
    (hkh : ((a * mexp N m : ℕ) : ℝ) * log 2 ≤ h) (hg : 1 ≤ g)
    (hBcg : log Bc ≤ g * h) (hGbg : log Gb ≤ g * h) (hHβg : Hβ ≤ g * h)
    (HN1 : 2 * (Module.finrank ℚ K + 1) * ((a + 1) * log 2 + 8) +
      Q6 (Module.finrank ℚ K) N (siegelConst K) Ga g Bℓ Bd Hα < m * a * log 2)
    (Hδ : log δ' + h * 2 ^ (a * Jmax) * 2 ^ (a * mexp N m) *
      Cδ6 N m a (siegelConst K) Ga g Bℓ ≤ 0) :
    ∃ p : Idx3 N → ℤ, ∃ P : ℕ,
      (∃ i ∈ box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m))), p i ≠ 0) ∧
      1 ≤ P ∧ log P ≤ g * h * 2 ^ (a * mexp N m) * cP6 N (siegelConst K) Ga ∧
      (∀ i ∈ box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m))), (p i).natAbs ≤ P) ∧
      ∀ J ≤ Jmax, A.ProxVanish (h - 1) (2 ^ (a * (mexp N m - 2 * m))) h p
        (h * 2 ^ (a * J)) (2 ^ (a * mexp N m - J)) := by
  classical
  set D := Module.finrank ℚ K with hD
  have hBℓ : 0 ≤ Bℓ := (norm_nonneg _).trans hlt
  have hHα0 : 0 ≤ Hα := (add_nonneg (zero_le_logHeight₁ _)
    (sum_nonneg fun r _ ↦ zero_le_logHeight₁ _)).trans hHα
  have hl2 := log_two_lt_one
  have hl20 := log_two_pos'
  -- `a m ≥ D + N + 2`, from `HN1`
  have hu : D + N + 2 ≤ a * m := by
    have hcP := cP6_nonneg N (CK := siegelConst K) hGa
    have hX : (D : ℝ) + N + 2 ≤ (D + 1) * (N + 12 + 2 * cP6 N (siegelConst K) Ga) := by
      have : (0 : ℝ) ≤ D * (N + 11 + 2 * cP6 N (siegelConst K) Ga) := by positivity
      nlinarith
    have hXg : (D + 1) * (N + 12 + 2 * cP6 N (siegelConst K) Ga) ≤
        (D + 1) * (N + 12 + 2 * cP6 N (siegelConst K) Ga) * g :=
      le_mul_of_one_le_right (by positivity) hg
    have hQ : (D : ℝ) + N + 2 ≤ Q6 D N (siegelConst K) Ga g Bℓ Bd Hα := by
      unfold Q6
      have : (0 : ℝ) ≤ (4 * D + 8) * log 2 := by positivity
      have : (0 : ℝ) ≤ (N + 1) * Bℓ := by positivity
      linarith
    have h0 : (0 : ℝ) ≤ 2 * (D + 1) * ((a + 1) * log 2 + 8) := by positivity
    have hma : (m : ℝ) * a * log 2 ≤ m * a :=
      mul_le_of_le_one_right (by positivity) hl2.le
    have : ((D + N + 2 : ℕ) : ℝ) < ((m * a : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.mp this
    rw [mul_comm] at this
    omega
  -- Siegel's lemma
  obtain ⟨p, hp0, hpb, hvan0⟩ := exists_p_proxies_vanish (A := A) hδa hδb hGa hδGa hGb hδGb
    iα iαn iβ iβ₀ gα gαn gβ gβ₀ (h - 1) (2 ^ (a * (mexp N m - 2 * m))) h h (2 ^ (a * mexp N m))
    (count_ok rfl rfl hh hu)
  obtain ⟨hPr1, hlogPr⟩ := siegelP_bound (N := N) (CK := siegelConst K) (La := h - 1)
    (L := 2 ^ (a * (mexp N m - 2 * m))) rfl rfl ha hm hh hkh hg hGa hGb hGbg
  set Preal := (((h - 1 : ℕ) : ℝ) + 1) * (((2 ^ (a * (mexp N m - 2 * m)) : ℕ) : ℝ) + 1) ^ (N + 2) *
    max 1 (siegelConst K * houseBound3 N Ga Gb (h - 1) (2 ^ (a * (mexp N m - 2 * m))) h h
      (2 ^ (a * mexp N m))) with hPreal
  set P := ⌊Preal⌋₊ with hPdef
  have hP1 : 1 ≤ P := Nat.le_floor (by push_cast; exact hPr1)
  have hlogP : log P ≤ g * h * 2 ^ (a * mexp N m) * cP6 N (siegelConst K) Ga :=
    (log_le_log (by exact_mod_cast hP1) (Nat.floor_le (by linarith))).trans hlogPr
  have hpP : ∀ i ∈ box3 N (h - 1) (2 ^ (a * (mexp N m - 2 * m))), (p i).natAbs ≤ P :=
    fun i _ ↦ Nat.le_floor (by rw [Nat.cast_natAbs, Int.cast_abs]; exact hpb i)
  refine ⟨p, P, hp0, hP1, hlogP, hpP, ?_⟩
  -- the extrapolation, by induction on `J`
  have hL1 : 1 ≤ 2 ^ (a * (mexp N m - 2 * m)) := Nat.one_le_two_pow
  have ht2 : 2 ≤ 2 ^ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha
  have hC0 := Cδ6_nonneg N m a (CK := siegelConst K) (g := g) hGa (by linarith) hBℓ
  have hw : a * (m - 1) ≤ a * mexp N m := Nat.mul_le_mul_left a
    ((Nat.sub_le m 1).trans (by unfold mexp; exact Nat.le_mul_of_pos_left m (by positivity)))
  intro J
  induction J with
  | zero =>
    intro _
    have e : h * 2 ^ (a * 0) = h := by simp
    rw [e, Nat.sub_zero]
    exact hvan0
  | succ J ih =>
    intro hJ1
    have hvanJ := ih (by omega)
    have hK : J + 1 ≤ a * (m - 1) := by omega
    have HδJ : log δ' + h * 2 ^ (a * J) * 2 ^ (a * mexp N m) *
        Cδ6 N m a (siegelConst K) Ga g Bℓ ≤ 0 := by
      have e1 : (2 : ℝ) ^ (a * J) ≤ 2 ^ (a * Jmax) :=
        pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left a (by omega))
      have e2 : (h : ℝ) * 2 ^ (a * J) * 2 ^ (a * mexp N m) * Cδ6 N m a (siegelConst K) Ga g Bℓ ≤
          h * 2 ^ (a * Jmax) * 2 ^ (a * mexp N m) * Cδ6 N m a (siegelConst K) Ga g Bℓ := by
        gcongr
      linarith
    obtain ⟨N1, N3, hsm⟩ := lemma6_numerics (N := N) (D := D) (K := J) (P := P)
      (La := h - 1) (L := 2 ^ (a * (mexp N m - 2 * m))) (s := 2 ^ (a * mexp N m - (J + 1)))
      (R₀ := h * 2 ^ (a * J)) (t := 2 ^ a) rfl rfl rfl rfl rfl ha hm hh hK hkh hg hB hBcg hBℓ
      hBd hHα0 hHβg hGa hP1 hlogP HN1 hδ HδJ
    have h2s : 2 * 2 ^ (a * mexp N m - (J + 1)) = 2 ^ (a * mexp N m - J) := by
      rw [← pow_succ']; congr 1; omega
    have hR : h * 2 ^ (a * J) * 2 ^ a = h * 2 ^ (a * (J + 1)) := by
      rw [mul_add, mul_one, pow_add, mul_assoc]
    rw [← hR]
    refine proxVanish_step_explicit hℓ hℓn hL1 hB hβc hβ₀c hℓc hℓB hlt hBd hℓ0 hlog hHα hHβ₀
      hHβ hΛ hδ hP1 hpP (R₀ := h * 2 ^ (a * J)) (s := 2 ^ (a * mexp N m - (J + 1)))
      (t := 2 ^ a) (m := m) (Nat.mul_pos (by omega) (Nat.two_pow_pos _)) Nat.one_le_two_pow ht2
      hm (by rw [h2s]; exact hvanJ) hsm N1 N3

end AlgData

end Matveev.Baker
