module

public import Matveev.Baker.Lemma5
public import Matveev.Baker.Extraction
public import Matveev.IndependentLogs

/-!
# Baker's final step (Ch. 2, §5): the contradiction

Blueprint B8. Suppose `log αₙ = β₀ + Σ_r β_r log α_r` with `α_r, αₙ, β_r, β₀` algebraic and the
logarithms `ℓ_0, …, ℓ_{N−1}, ℓₙ` linearly independent over `ℚ`. With Baker's parameters
(`h = t^k`, `k ≥ 2N + 8`; Baker: `k = 8(N+1)`) and `t` large, Lemmas 2, 4 and 5 give integers
`p(j)`, not all zero on the box `[0, L]^{N+2}` (`L = t^{2k−2}`), with
`φ(z) = Σ_j p(j) z^{j₀} e^{z W_j}` and `|φ^{(n)}(0)| ≤ exp(−t^{k²})` for `n ≤ t^{k²}`.

Pick a nonzero term `i₀` with the largest power `k₀ = (i₀)₀` of `z`. The frequencies
`W_j = Σ_r j_r ℓ_r + jₙ ℓₙ` depend only on `(j_r, jₙ)`, injectively (independence of the logs), and
two different ones are at least `sep = ½ exp(−(D log 2 + L Σ h(α)))` apart (Baker's Lemma 6). The
extraction (`Baker/Extraction.lean`) gives

`sep^{deg W} ≤ |p(i₀)| k₀! ∏ |c₀ − ψ|^{k₀+1} = |Σ_n W_n φ^{(n)}(0)|`
`  ≤ (deg W + 1)(1 + A)^{deg W} e^{−t^{k²}}`,

with `deg W ≤ 2(L+1)^{N+3}` and `A = (N+1) L B`. Taking logarithms, `t^{k²}` would be at most
`C t^{(2k−2)(N+4)}`, which is false for large `t` since `(2k−2)(N+4) < k²` (`lemma8_numerics`).
-/

@[expose] public section

open Real Filter Height NumberField Polynomial

namespace Matveev.Baker

/-- `(2k−2)(N+4) + 1 ≤ k²` for `k ≥ 2N + 8`. -/
lemma lemma8_exponent {N k : ℕ} (hk : 2 * N + 8 ≤ k) : (2 * k - 2) * (N + 4) + 1 ≤ k ^ 2 := by
  obtain ⟨k1, rfl⟩ : ∃ k1, k = k1 + 1 := ⟨k - 1, by omega⟩
  rw [show 2 * (k1 + 1) - 2 = 2 * k1 by omega]
  nlinarith

/-- The constant in `lemma8_numerics`. -/
noncomputable def lemma8Const (N : ℕ) (B D : ℝ) : ℝ := 2 ^ (N + 4) * (2 * (N + 1) * B + 2 + D)

/-- **The numerical heart of Lemma 8.** With `L = x^{2k−2} ≥ 1`, `0 ≤ Dg ≤ 2(L+1)^{N+3}`,
`B ≥ 1` and `D ≥ 0`:
`log(Dg + 1) + Dg (log(1 + (N+1)LB) + log 2 + D log 2 + L(N+1)B) ≤ C x^{(2k−2)(N+4)}`. -/
lemma lemma8_numerics {N k : ℕ} {x B D Dg : ℝ} (hx : 1 ≤ x) (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hDg0 : 0 ≤ Dg) (hDg : Dg ≤ 2 * (x ^ (2 * k - 2) + 1) ^ (N + 3)) :
    log (Dg + 1) + Dg * (log (1 + (N + 1) * x ^ (2 * k - 2) * B) +
        (log 2 + D * log 2 + x ^ (2 * k - 2) * ((N + 1) * B))) ≤
      lemma8Const N B D * x ^ ((2 * k - 2) * (N + 4)) := by
  unfold lemma8Const
  set L := x ^ (2 * k - 2) with hL_def
  have hL1 : 1 ≤ L := one_le_pow₀ hx
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB0 : 0 ≤ B := by linarith
  have hlog2 : log 2 ≤ 1 := by
    have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  have hlog2' : 0 ≤ log 2 := log_nonneg (by norm_num)
  -- `Dg ≤ 2^{N+4} L^{N+3}`
  have hDg' : Dg ≤ 2 ^ (N + 4) * L ^ (N + 3) := by
    refine hDg.trans ?_
    calc 2 * (L + 1) ^ (N + 3) ≤ 2 * (2 * L) ^ (N + 3) := by gcongr; linarith
      _ = 2 ^ (N + 4) * L ^ (N + 3) := by rw [mul_pow, pow_succ 2 (N + 3)]; ring
  -- the bracket is at most `(2(N+1)B + 1 + D) L`
  have h1 : log (1 + (N + 1) * L * B) ≤ (N + 1) * L * B := by
    have := log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (N + 1) * L * B); linarith
  have hDl : D * log 2 ≤ D := by nlinarith
  have hbr : log (1 + (N + 1) * L * B) + (log 2 + D * log 2 + L * ((N + 1) * B)) ≤
      (2 * (N + 1) * B + 1 + D) * L := by
    have hDL : D ≤ D * L := le_mul_of_one_le_right hD hL1
    have hNL : (N + 1) * L * B = L * ((N + 1) * B) := by ring
    nlinarith
  have hbr0 : 0 ≤ log (1 + (N + 1) * L * B) + (log 2 + D * log 2 + L * ((N + 1) * B)) := by
    have hnn : 0 ≤ ((N : ℝ) + 1) * L * B :=
      mul_nonneg (mul_nonneg (by positivity) (by linarith)) hB0
    have h0 := log_nonneg (by linarith : (1 : ℝ) ≤ 1 + (N + 1) * L * B)
    have h3 : 0 ≤ L * ((N + 1) * B) := by nlinarith
    linarith [mul_nonneg hD hlog2']
  have hlogDg : log (Dg + 1) ≤ Dg := by
    have := log_le_sub_one_of_pos (by linarith : (0 : ℝ) < Dg + 1); linarith
  have hLpow : L ^ (N + 3) * L = x ^ ((2 * k - 2) * (N + 4)) := by
    rw [← pow_succ, hL_def, ← pow_mul]
  calc log (Dg + 1) + Dg * (log (1 + (N + 1) * L * B) + (log 2 + D * log 2 + L * ((N + 1) * B)))
      ≤ Dg * L + Dg * ((2 * (N + 1) * B + 1 + D) * L) := by
        have : Dg ≤ Dg * L := le_mul_of_one_le_right hDg0 hL1
        nlinarith [mul_le_mul_of_nonneg_left hbr hDg0]
    _ = Dg * ((2 * (N + 1) * B + 2 + D) * L) := by ring
    _ ≤ (2 ^ (N + 4) * L ^ (N + 3)) * ((2 * (N + 1) * B + 2 + D) * L) :=
        mul_le_mul_of_nonneg_right hDg' (by positivity)
    _ = 2 ^ (N + 4) * (2 * (N + 1) * B + 2 + D) * (L ^ (N + 3) * L) := by ring
    _ = _ := by rw [hLpow]

namespace AlgData

variable {K : Type*} [Field K] [NumberField K] {N : ℕ} {A : AlgData K N} {σ : K →+* ℂ}
  {ℓ : Fin N → ℂ} {ℓn : ℂ}

/-- The integer coefficients of `W_j − W_{j'}` on the logarithms `(ℓ_r)_r, ℓₙ`. -/
def freqDiff (j j' : Idx N) : Fin (N + 1) → ℤ :=
  Fin.snoc (fun r ↦ (j.2.1 r : ℤ) - j'.2.1 r) ((j.2.2 : ℤ) - j'.2.2)

omit [NumberField K] in
lemma W_sub_W (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) (j j' : Idx N) :
    (A.toData σ ℓ).W j - (A.toData σ ℓ).W j' =
      ∑ i, (freqDiff j j' i : ℂ) * (Fin.snoc ℓ ℓn : Fin (N + 1) → ℂ) i := by
  rw [W_eq hrel, W_eq hrel, Fin.sum_univ_castSucc]
  simp only [freqDiff, Fin.snoc_castSucc, Fin.snoc_last]
  push_cast
  rw [← sub_eq_zero]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

lemma freqDiff_ne_zero {j j' : Idx N} (h : j.2 ≠ j'.2) : freqDiff j j' ≠ 0 := by
  intro h0
  apply h
  refine Prod.ext (funext fun r ↦ ?_) ?_
  · have := congrFun h0 r.castSucc
    simp only [freqDiff, Fin.snoc_castSucc, Pi.zero_apply] at this
    omega
  · have := congrFun h0 (Fin.last N)
    simp only [freqDiff, Fin.snoc_last, Pi.zero_apply] at this
    omega

lemma natAbs_freqDiff_le {L : ℕ} {j j' : Idx N} (hj : j ∈ box N L) (hj' : j' ∈ box N L)
    (i : Fin (N + 1)) : (freqDiff j j' i).natAbs ≤ L := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  obtain ⟨-, h1', h2'⟩ := mem_box.mp hj'
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simp only [freqDiff, Fin.snoc_last]; omega
  · simp only [freqDiff, Fin.snoc_castSucc]; have := h1 r; have := h1' r; omega

/-- **Separation of the frequencies** (Baker's Lemma 6): two distinct frequencies `W_j ≠ W_{j'}` on
the box are at least `½ exp(−(D log 2 + L Σ_i h(α_i)))` apart. -/
lemma sep_le_norm_W_sub (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (hind : LinearIndependent ℚ (Fin.snoc ℓ ℓn : Fin (N + 1) → ℂ)) {L : ℕ} {j j' : Idx N}
    (hj : j ∈ box N L) (hj' : j' ∈ box N L)
    (hne : (A.toData σ ℓ).W j ≠ (A.toData σ ℓ).W j') :
    1 / 2 * exp (-(Module.finrank ℚ K * log 2 +
        L * ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i))) ≤
      ‖(A.toData σ ℓ).W j - (A.toData σ ℓ).W j'‖ := by
  have h2 : j.2 ≠ j'.2 := by
    intro h; apply hne; rw [W_eq hrel, W_eq hrel, h]
  rw [W_sub_W hrel]
  refine half_mul_exp_le_norm_sum σ _ _ (fun i ↦ ?_) hind (freqDiff_ne_zero h2)
    (natAbs_freqDiff_le hj hj')
  refine Fin.lastCases ?_ (fun r ↦ ?_) i
  · simpa using hℓn
  · simpa using hℓ r

omit [NumberField K] in
/-- **Injectivity of the frequencies**: `W_j = W_{j'}` forces `(j_r, jₙ) = (j'_r, j'ₙ)`. -/
lemma eq_of_W_eq (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (hind : LinearIndependent ℚ (Fin.snoc ℓ ℓn : Fin (N + 1) → ℂ)) {j j' : Idx N}
    (h : (A.toData σ ℓ).W j = (A.toData σ ℓ).W j') : j.2 = j'.2 := by
  by_contra h2
  exact sum_intCast_mul_ne_zero hind (freqDiff_ne_zero h2) (by rw [← W_sub_W hrel, h, sub_self])

omit [NumberField K] in
lemma norm_W_le {B : ℝ} (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r) (hℓc : ∀ r, ‖ℓ r‖ ≤ B)
    (hℓnc : ‖ℓn‖ ≤ B) {L : ℕ} {j : Idx N} (hj : j ∈ box N L) :
    ‖(A.toData σ ℓ).W j‖ ≤ (N + 1) * L * B := by
  obtain ⟨-, h1, h2⟩ := mem_box.mp hj
  have hB : 0 ≤ B := (norm_nonneg _).trans hℓnc
  rw [W_eq hrel]
  refine (norm_add_le _ _).trans ?_
  have hs : ‖∑ r, (j.2.1 r : ℂ) * ℓ r‖ ≤ N * (L * B) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ r, ‖(j.2.1 r : ℂ) * ℓ r‖ ≤ ∑ _r : Fin N, (L : ℝ) * B := by
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [norm_mul, Complex.norm_natCast]
          exact mul_le_mul (by exact_mod_cast h1 r) (hℓc r) (norm_nonneg _) (Nat.cast_nonneg _)
      _ = N * (L * B) := by simp
  have hn : ‖(j.2.2 : ℂ) * ℓn‖ ≤ L * B := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (by exact_mod_cast h2) hℓnc (norm_nonneg _) (Nat.cast_nonneg _)
  nlinarith

set_option maxHeartbeats 1000000 in
-- The proof assembles Lemmas 2–6 and the extraction in one long argument.
/-- **Baker's theorem, the contradiction** (Ch. 2, §5). Suppose `log αₙ = β₀ + Σ_r β_r log α_r`
(`hrel`) with all the numbers in a number field `K`, the logarithms `ℓ_0, …, ℓ_{N−1}, ℓₙ` linearly
independent over `ℚ`, `δ` a common denominator with house bound `G`, and `B` a bound for the
sizes and heights of the data. This is impossible. -/
theorem lemma8 (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
    (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
    (hind : LinearIndependent ℚ (Fin.snoc ℓ ℓn : Fin (N + 1) → ℂ))
    {δ : ℕ} (hδ : 0 < δ) {G : ℝ} (hG : 1 ≤ G) (hδG : (δ : ℝ) ≤ G)
    (iα : ∀ r, IsIntegral ℤ ((δ : K) * A.α r)) (iαn : IsIntegral ℤ ((δ : K) * A.αn))
    (iβ : ∀ r, IsIntegral ℤ ((δ : K) * A.β r)) (iβ₀ : IsIntegral ℤ ((δ : K) * A.β₀))
    (gα : ∀ r, house ((δ : K) * A.α r) ≤ G) (gαn : house ((δ : K) * A.αn) ≤ G)
    (gβ : ∀ r, house ((δ : K) * A.β r) ≤ G) (gβ₀ : house ((δ : K) * A.β₀) ≤ G)
    {B : ℝ} (hB : 1 ≤ B) (hβc : ∀ r, ‖σ (A.β r)‖ ≤ B)
    (hβ₀c : ‖σ A.β₀‖ ≤ B) (hℓc : ∀ r, ‖ℓ r‖ ≤ B) (hℓnc : ‖ℓn‖ ≤ B)
    (hlogℓ : ∀ r, |log ‖ℓ r‖| ≤ B)
    (hα : ∀ r, logHeight₁ (A.α r) ≤ B) (hαn : logHeight₁ A.αn ≤ B)
    (hβ : ∀ r, logHeight₁ (A.β r) ≤ B) (hβ₀ : logHeight₁ A.β₀ ≤ B)
    {k : ℕ} (hk : 2 * N + 8 ≤ k) : False := by
  classical
  set D : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hD_def
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hev := lemma2_to_lemma5 hℓ hℓn hrel hδ hG hδG iα iαn iβ iβ₀ gα gαn gβ gβ₀ hB hβc hβ₀c hℓc
    hlogℓ hα hαn hβ hβ₀ (by omega : 2 * N + 5 ≤ k)
  have hev1 : ∀ᶠ t : ℕ in atTop, 2 ^ (N + 4) ≤ t := eventually_ge_atTop _
  have hev2 : ∀ᶠ t : ℕ in atTop, lemma8Const N B D < (t : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  obtain ⟨t, ⟨p, hp0, -, hder⟩, ht1, ht2⟩ := (hev.and (hev1.and hev2)).exists
  have ht0 : 1 ≤ t := le_trans (Nat.one_le_two_pow) ht1
  set L := t ^ (2 * k - 2) with hL_def
  set S := box N L
  set Wf := (A.toData σ ℓ).W
  -- `φ` as an exponential polynomial
  have hφ := (A.toData σ ℓ).f_zero_zero S (fun j ↦ (p j : ℂ))
  -- the extracted term: largest power of `z` among the nonzero terms
  obtain ⟨i₀, hi₀, hmax⟩ := Finset.exists_max_image (S.filter fun j ↦ p j ≠ 0) (fun j ↦ j.1)
    (by obtain ⟨j, hj, hpj⟩ := hp0; exact ⟨j, Finset.mem_filter.mpr ⟨hj, hpj⟩⟩)
  obtain ⟨hi₀S, hpi₀⟩ := Finset.mem_filter.mp hi₀
  have hk' : ∀ j ∈ S, (p j : ℂ) ≠ 0 → j.1 ≤ i₀.1 := fun j hj hpj ↦
    hmax j (Finset.mem_filter.mpr ⟨hj, by exact_mod_cast hpj⟩)
  have hinj : ∀ j ∈ S, Wf j = Wf i₀ → j.1 = i₀.1 → j = i₀ := fun j _ hW h1 ↦
    Prod.ext h1 (eq_of_W_eq hrel hind hW)
  have hext := extraction S (fun j ↦ (p j : ℂ)) (fun j ↦ j.1) Wf hi₀S hk' hinj
  simp only at hext
  set Ψ := (S.image Wf).erase (Wf i₀) with hΨ
  set Wp := extractPoly (Wf i₀) i₀.1 Ψ
  set Dg := Wp.natDegree with hDg_def
  -- sizes
  have hcardΨ : Ψ.card ≤ (L + 1) ^ (N + 2) :=
    (Finset.card_erase_le).trans (Finset.card_image_le.trans (card_box N L).le)
  have hk₀ : i₀.1 ≤ L := (mem_box.mp hi₀S).1
  have hDgle : Dg ≤ 2 * (L + 1) ^ (N + 3) := by
    rw [hDg_def, natDegree_extractPoly]
    calc i₀.1 + (i₀.1 + 1) * Ψ.card ≤ L + (L + 1) * (L + 1) ^ (N + 2) := by gcongr
      _ ≤ 2 * (L + 1) ^ (N + 3) := by
          have hM : 1 ≤ (L + 1) ^ (N + 2) := Nat.one_le_pow _ _ (by omega)
          rw [pow_succ (L + 1) (N + 2)]; nlinarith
  have hDgt : Dg ≤ t ^ (k ^ 2) := by
    refine hDgle.trans ?_
    have hL1 : L + 1 ≤ 2 * L := by have := Nat.one_le_pow (2 * k - 2) t ht0; omega
    calc 2 * (L + 1) ^ (N + 3) ≤ 2 * (2 * L) ^ (N + 3) := by gcongr
      _ = 2 ^ (N + 4) * L ^ (N + 3) := by rw [mul_pow, pow_succ 2 (N + 3)]; ring
      _ ≤ t * L ^ (N + 3) := Nat.mul_le_mul_right _ ht1
      _ = t ^ ((2 * k - 2) * (N + 3) + 1) := by rw [hL_def, ← pow_mul, pow_succ, mul_comm]
      _ ≤ t ^ (k ^ 2) := Nat.pow_le_pow_right ht0 (by
          have := lemma8_exponent hk; nlinarith)
  -- the bound `A` on the roots
  set Ar : ℝ := (N + 1) * L * B with hAr_def
  have hroots : ∀ ψ ∈ Ψ, ‖ψ‖ ≤ Ar := fun ψ hψ ↦ by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase hψ)
    exact norm_W_le hrel hℓc hℓnc hj
  have hcoeff := fun n ↦ norm_coeff_extractPoly_le (k₀ := i₀.1)
    (norm_W_le hrel hℓc hℓnc hi₀S) hroots n
  rw [← natDegree_extractPoly] at hcoeff
  -- upper bound for the extracted quantity
  have hupper : ‖∑ n ∈ Finset.range (Dg + 1), Wp.coeff n *
      iteratedDeriv n (fun z ↦ ∑ j ∈ S, (p j : ℂ) * (z ^ j.1 * Complex.exp (z * Wf j))) 0‖ ≤
      (Dg + 1) * ((1 + Ar) ^ Dg * exp (-(t : ℝ) ^ (k ^ 2))) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.range (Dg + 1), ‖Wp.coeff n *
          iteratedDeriv n (fun z ↦ ∑ j ∈ S, (p j : ℂ) * (z ^ j.1 * Complex.exp (z * Wf j))) 0‖
        ≤ ∑ _n ∈ Finset.range (Dg + 1), (1 + Ar) ^ Dg * exp (-(t : ℝ) ^ (k ^ 2)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn' : n ≤ t ^ (k ^ 2) :=
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)).trans hDgt
          rw [norm_mul, ← hφ]
          exact mul_le_mul (hcoeff n) (hder n hn') (norm_nonneg _)
            (pow_nonneg (by positivity) _)
      _ = _ := by simp
  -- lower bound for the extracted quantity
  set sep : ℝ := 1 / 2 * exp (-(D * log 2 +
    L * ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i))) with hsep
  have hsep0 : 0 < sep := by positivity
  have hsep1 : sep ≤ 1 := by
    have : exp (-(D * log 2 + L * ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i)))
        ≤ 1 := exp_le_one_iff.mpr (by
          have := log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
          have : 0 ≤ ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i) :=
            Finset.sum_nonneg fun _ _ ↦ zero_le_logHeight₁ _
          have : (0 : ℝ) ≤ L := Nat.cast_nonneg _
          nlinarith)
    rw [hsep]; linarith
  have hlower : sep ^ Dg ≤ ‖(p i₀ : ℂ) * (i₀.1.factorial : ℂ) *
      (∏ ψ ∈ Ψ, (Wf i₀ - ψ)) ^ (i₀.1 + 1)‖ := by
    rw [norm_mul, norm_mul, norm_pow, norm_prod, Complex.norm_natCast, Complex.norm_intCast]
    have hp1 : (1 : ℝ) ≤ |(p i₀ : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hpi₀
    have hf1 : (1 : ℝ) ≤ i₀.1.factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hprod : sep ^ Ψ.card ≤ ∏ ψ ∈ Ψ, ‖Wf i₀ - ψ‖ := by
      rw [← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ hsep0.le) fun ψ hψ ↦ ?_
      obtain ⟨hne, hψS⟩ := Finset.mem_erase.mp hψ
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hψS
      have := sep_le_norm_W_sub hℓ hℓn hrel hind hi₀S hj (Ne.symm hne)
      simpa [hsep, hD_def] using this
    have hexp : Ψ.card * (i₀.1 + 1) ≤ Dg := by
      rw [hDg_def, natDegree_extractPoly]; nlinarith
    calc sep ^ Dg ≤ sep ^ (Ψ.card * (i₀.1 + 1)) := pow_le_pow_of_le_one hsep0.le hsep1 hexp
      _ = (sep ^ Ψ.card) ^ (i₀.1 + 1) := pow_mul _ _ _
      _ ≤ (∏ ψ ∈ Ψ, ‖Wf i₀ - ψ‖) ^ (i₀.1 + 1) := pow_le_pow_left₀ (by positivity) hprod _
      _ ≤ |(p i₀ : ℝ)| * i₀.1.factorial * (∏ ψ ∈ Ψ, ‖Wf i₀ - ψ‖) ^ (i₀.1 + 1) := by
          have h0 : 0 ≤ (∏ ψ ∈ Ψ, ‖Wf i₀ - ψ‖) ^ (i₀.1 + 1) := by positivity
          nlinarith [mul_le_mul hp1 hf1 zero_le_one (by positivity)]
  -- compare
  have hmain : sep ^ Dg ≤ (Dg + 1) * ((1 + Ar) ^ Dg * exp (-(t : ℝ) ^ (k ^ 2))) := by
    rw [← hext] at hlower
    exact hlower.trans hupper
  have hA0 : 0 ≤ Ar := by positivity
  -- take logarithms
  have hlog := log_le_log (by positivity) hmain
  have hR : log ((Dg + 1) * ((1 + Ar) ^ Dg * exp (-(t : ℝ) ^ (k ^ 2)))) =
      log (Dg + 1) + (Dg * log (1 + Ar) + -(t : ℝ) ^ (k ^ 2)) := by
    rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_pow, log_exp]
  rw [log_pow, hR] at hlog
  have hlogsep : log sep = -(log 2 + (D * log 2 +
      L * ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i))) := by
    rw [hsep, log_mul (by norm_num) (exp_pos _).ne', log_exp, one_div, log_inv]
    ring
  have hsumh : ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i) ≤ (N + 1) * B := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    have : ∑ r, logHeight₁ (A.α r) ≤ N * B := by
      simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ hα r
    linarith
  have hx1 : (1 : ℝ) ≤ t := by exact_mod_cast ht0
  have hLcast : ((L : ℕ) : ℝ) = (t : ℝ) ^ (2 * k - 2) := by rw [hL_def]; push_cast; rfl
  have hDgR : (Dg : ℝ) ≤ 2 * ((t : ℝ) ^ (2 * k - 2) + 1) ^ (N + 3) := by
    rw [← hLcast]; exact_mod_cast hDgle
  have hnum := lemma8_numerics (N := N) (k := k) hx1 hB hD (Nat.cast_nonneg Dg) hDgR
  have hLB : (L : ℝ) * ∑ i, logHeight₁ ((Fin.snoc A.α A.αn : Fin (N + 1) → K) i) ≤
      (L : ℝ) * ((N + 1) * B) := mul_le_mul_of_nonneg_left hsumh (Nat.cast_nonneg _)
  -- `t^{k²} ≥ t · t^{(2k−2)(N+4)} > C t^{(2k−2)(N+4)}`
  have hpowE : (t : ℝ) * (t : ℝ) ^ ((2 * k - 2) * (N + 4)) ≤ (t : ℝ) ^ (k ^ 2) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (lemma8_exponent hk)
  have hE1 : (1 : ℝ) ≤ (t : ℝ) ^ ((2 * k - 2) * (N + 4)) := one_le_pow₀ hx1
  have hC : lemma8Const N B D * (t : ℝ) ^ ((2 * k - 2) * (N + 4)) <
      (t : ℝ) * (t : ℝ) ^ ((2 * k - 2) * (N + 4)) :=
    mul_lt_mul_of_pos_right ht2 (by positivity)
  rw [hLcast] at hLB hlogsep
  have hDg0 : (0 : ℝ) ≤ Dg := Nat.cast_nonneg _
  have hkey : (Dg : ℝ) * log sep ≥
      -((Dg : ℝ) * (log 2 + D * log 2 + (t : ℝ) ^ (2 * k - 2) * ((N + 1) * B))) := by
    rw [hlogsep]
    nlinarith [mul_le_mul_of_nonneg_left hLB hDg0]
  rw [hAr_def, hLcast] at hlog
  linarith only [hlog, hkey, hnum, hC, hpowE]

end AlgData

end Matveev.Baker
