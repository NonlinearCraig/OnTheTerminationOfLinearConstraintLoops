module

public import Matveev.Thm21Numerics
public import Matveev.ReduceField
public import Matveev.Cited.MatveevProp51
public import Matveev.CramerCoeffs
public import Matveev.LiouvilleForm

/-!
# Matveev's Theorem 2.1, by induction on `n` ([M] §§6–7)

Blueprint M6c1 (`docs/blueprint/m6c.md`). `K ⊂ ℂ` of degree `D`, `ln α_j` linearly independent
over `ℤ`, `A_j ≥ max{D h(α_j), |ln α_j|}`, `b_{j₀} ≠ 0`, `B ≥ 1` with `|b_j| A_j ≤ B A_{j₀}`,
and real `ln α_j` if `χ = 1` (`hreal`; [M] §3 assumes this, see `m6c.md` M6c7b6).
Then `ln |Λ| > −C(n) C₀ W₀ D² Ω` (`matveev_thm21`).

The proof is by strong induction on `n` (`thm21_step`):

* **`n = 1`** ([M] Lemma 6.3): `|Λ| ≥ |ln α₁|`, Liouville, and (5.2) for `ν = 1`
  (`n_one_numeric`).
* **Liouville reduction** ([M] §6). If `(D + 1) ln 2 + Σ |b_j| A_j` is below the target,
  `liouville_form` suffices. Otherwise `C(n) C₀ W₀ D² Ω ≤ 2n B A_{j₀}`, using
  `T ≥ 2(D + 1) ln 2` (`T21_ge`, from (5.2)). This is the form of (6.1)–(6.4) used here.
* **Reducible forms** ([M] Lemma 7.1, `lemma71`). Here `b ∈ ⟨Z₁, …, Z_r⟩_ℚ` with (7.3).
  `cramer_coeffs` gives `c₀ b = Σ c_i Z_i` with small `c`. Then `c₀ Λ = Σ c_i ln β_i` with
  `β_i = α^{Z_i}`, `A'_i = ‖Z_i‖_A`, `r` independent logarithms, so Theorem 2.1 for `r` applies,
  with the constants in `lemma71_numeric`.
* **Irreducible forms**: `matveev_irreducible` (`Matveev/ReduceField.lean`), from
  `matveev_irreducible_core` (`Matveev/Core.lean`, [M] §§8–20), over `ℚ(α)` or `ℚ(α, i)` (M6c7).

(5.2) is `matveev_prop51`, from (5.1) (`matveev_prop51_index`, [M] Prop. 5.1 = [5] Thm 6.2).
-/

@[expose] public section

open NumberField Height Real Finset Module

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

/-- Theorem 2.1 for `n` logarithms indexed by `Fin n`. -/
def Thm21Fin (σ : K →+* ℂ) (n : ℕ) : Prop :=
  ∀ (α : Fin n → K) (ℓ : Fin n → ℂ), (∀ j, Complex.exp (ℓ j) = σ (α j)) →
    LinearIndependent ℤ ℓ → (chi σ = 1 → ∀ j, (ℓ j).im = 0) →
    ∀ (b : Fin n → ℤ) (A : Fin n → ℝ), (∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j) →
    ∀ (j₀ : Fin n), b j₀ ≠ 0 → ∀ (B : ℝ), 1 ≤ B → (∀ j, (|b j| : ℝ) * A j ≤ B * A j₀) →
    -(Cn n (chi σ) * C0 n (finrank ℚ K) * W0 B (finrank ℚ K) *
        (finrank ℚ K : ℝ) ^ 2 * ∏ j, A j) < log ‖∑ j, (b j : ℂ) * ℓ j‖

/-- For independent logarithms and `b ≠ 0`, `Λ ≠ 0`. -/
lemma sum_ne_zero_of_indep {ι : Type*} [Fintype ι] (ℓ : ι → ℂ) (hind : LinearIndependent ℤ ℓ)
    (b : ι → ℤ) (j₀ : ι) (hb : b j₀ ≠ 0) : ∑ j, (b j : ℂ) * ℓ j ≠ 0 := by
  intro h
  exact hb (Fintype.linearIndependent_iff.mp hind b (by simpa [zsmul_eq_mul] using h) j₀)

set_option maxHeartbeats 400000 in
-- one assembly of explicit facts
/-- **[M] Lemma 7.1**: a reducible form, from Theorem 2.1 for fewer logarithms. -/
theorem lemma71 (σ : K →+* ℂ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → K) (ℓ : ι → ℂ) (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j))
    (hind : LinearIndependent ℤ ℓ) (hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0) (b : ι → ℤ)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j)
    (j₀ : ι) (hbj₀ : b j₀ ≠ 0) (B : ℝ) (hB1 : 1 ≤ B) (hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀)
    (hL : Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) (finrank ℚ K) *
        W0 B (finrank ℚ K) * (finrank ℚ K : ℝ) ^ 2 * ∏ j, A j ≤
        2 * Fintype.card ι * (B * A j₀))
    (hred : Reducible b A) (IH : ∀ r < Fintype.card ι, Thm21Fin σ r) :
    -(Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) (finrank ℚ K) *
        W0 B (finrank ℚ K) * (finrank ℚ K : ℝ) ^ 2 * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  set D : ℝ := (finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast finrank_pos
  have hχ := chi_eq_one_or_two σ
  have hA0 : ∀ j, 0 < A j := fun j ↦
    lt_of_lt_of_le (norm_pos_iff.mpr (hind.ne_zero j)) (hA j).2
  have hΛ := sum_ne_zero_of_indep ℓ hind b j₀ hbj₀
  obtain ⟨r, Z, hrn, hZ, ⟨m₀, m, hm₀, hrel⟩, hprod⟩ := hred
  set X : Fin r → ℝ := fun i ↦ ∑ j, |(Z i j : ℝ)| * A j with hXdef
  obtain ⟨J, c₀, c, hj₀J, hJcard, hc₀, hrel', hdet, hci⟩ :=
    cramer_coeffs Z hZ b m₀ m hm₀ hrel j₀ hbj₀ A hA0 X (fun i ↦ le_refl _) (B * A j₀) hBw
  have hr1 : 1 ≤ r := by rw [← hJcard]; exact card_pos.mpr ⟨j₀, hj₀J⟩
  obtain ⟨k, hk⟩ : ∃ k, Fintype.card ι = r + k := ⟨Fintype.card ι - r, by omega⟩
  have hk1 : 1 ≤ k := by omega
  have hkk : Fintype.card ι - r = k := by omega
  -- the coordinates `J' = J ∖ {j₀}`
  set J' := J.erase j₀ with hJ'
  have hJ'card : J'.card = r - 1 := by rw [card_erase_of_mem hj₀J, hJcard]
  have hprodJ : ∏ j ∈ J, A j = A j₀ * ∏ j ∈ J', A j := (mul_prod_erase J A hj₀J).symm
  have hΩJ0 : 0 < ∏ j ∈ J', A j := prod_pos fun j _ ↦ hA0 j
  have h2 := matveev_prop51 σ (ι := J') (fun j ↦ α j) (fun j ↦ ℓ j) (fun j ↦ hℓ j)
    (hind.comp (fun j : J' ↦ (j : ι)) Subtype.val_injective) (fun j ↦ A j) (fun j ↦ hA j)
  rw [Fintype.card_coe, hJ'card, prod_coe_sort J' A, ← hD] at h2
  have h3 := matveev_prop51 σ α ℓ hℓ hind A hA
  rw [← hD] at h3
  -- the numbers `β_i = α^{Z_i}` with logarithms `Z_i · ln α`
  have hα0 : ∀ j, α j ≠ 0 := fun j h ↦ by
    have := hℓ j; rw [h, map_zero] at this; exact Complex.exp_ne_zero _ this
  set β : Fin r → K := fun i ↦ ∏ j, α j ^ Z i j with hβ
  set ℓβ : Fin r → ℂ := fun i ↦ ∑ j, (Z i j : ℂ) * ℓ j with hℓβdef
  have hℓβ : ∀ i, Complex.exp (ℓβ i) = σ (β i) := by
    intro i
    simp only [hℓβdef, hβ]
    rw [Complex.exp_sum, map_prod]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [Complex.exp_intCast_mul, hℓ j, map_zpow₀]
  have hAβ : ∀ i, logHeight₁ (β i) ≤ X i ∧ ‖ℓβ i‖ ≤ X i := by
    intro i
    constructor
    · calc logHeight₁ (β i) ≤ ∑ j, logHeight₁ (α j ^ Z i j) := logHeight₁_prod_le _ _
        _ = ∑ j, |(Z i j : ℝ)| * logHeight₁ (α j) := by
            refine sum_congr rfl fun j _ ↦ ?_
            rw [logHeight₁_zpow, Nat.cast_natAbs, Int.cast_abs]
        _ ≤ X i := sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hA j).1 (abs_nonneg _)
    · calc ‖ℓβ i‖ ≤ ∑ j, ‖(Z i j : ℂ) * ℓ j‖ := norm_sum_le _ _
        _ = ∑ j, |(Z i j : ℝ)| * ‖ℓ j‖ := by
            refine sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, Complex.norm_intCast]
        _ ≤ X i := sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hA j).2 (abs_nonneg _)
  have hindβ : LinearIndependent ℤ ℓβ := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h1 : ∑ j, (∑ i, g i * Z i j) • ℓ j = 0 := by
      rw [← hg]
      simp only [hℓβdef, zsmul_eq_mul, mul_sum, Int.cast_sum, Int.cast_mul, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    have h2' := Fintype.linearIndependent_iff.mp hind _ h1
    refine Fintype.linearIndependent_iff.mp hZ g ?_
    funext j
    simpa [Finset.sum_apply] using h2' j
  -- an index `i₀` with `c_{i₀} Z_{i₀, j₀} ≠ 0`
  have hrelj : ∀ j, c₀ * b j = ∑ i, c i * Z i j := by
    intro j; have := congrFun hrel' j; simpa [Finset.sum_apply] using this
  obtain ⟨i₀, -, hi₀⟩ : ∃ i ∈ univ, c i * Z i j₀ ≠ 0 :=
    exists_ne_zero_of_sum_ne_zero (by rw [← hrelj j₀]; exact mul_ne_zero hc₀ hbj₀)
  have hci₀ : c i₀ ≠ 0 := left_ne_zero_of_mul hi₀
  have hXi₀ : A j₀ ≤ X i₀ := by
    have hz : (1 : ℝ) ≤ |(Z i₀ j₀ : ℝ)| := by exact_mod_cast Int.one_le_abs (right_ne_zero_of_mul hi₀)
    calc A j₀ ≤ |(Z i₀ j₀ : ℝ)| * A j₀ := le_mul_of_one_le_left (hA0 j₀).le hz
      _ ≤ X i₀ := single_le_sum (f := fun j ↦ |(Z i₀ j : ℝ)| * A j)
          (fun j _ ↦ mul_nonneg (abs_nonneg _) (hA0 j).le) (mem_univ j₀)
  -- the height parameter of the reduced form
  set P := ∏ i, X i with hPdef
  set ΩJ := ∏ j ∈ J', A j with hΩJdef
  have hX0 : ∀ i, 0 ≤ X i := fun i ↦ sum_nonneg fun j _ ↦ mul_nonneg (abs_nonneg _) (hA0 j).le
  have hP0 : 0 ≤ P := prod_nonneg fun i _ ↦ hX0 i
  set B' := max 1 (r * B * P / (A j₀ * ΩJ)) with hB'
  have hB'1 : 1 ≤ B' := le_max_left _ _
  have hBw' : ∀ i, (|c i| : ℝ) * X i ≤ B' * X i₀ := by
    intro i
    have h1 := hci i
    rw [hprodJ] at h1
    have h4 : |(c i : ℝ)| * X i ≤ r * B * P / (A j₀ * ΩJ) * A j₀ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos (hA0 j₀) hΩJ0)]
      calc |(c i : ℝ)| * X i * (A j₀ * ΩJ) ≤ r * (B * A j₀) * P := h1
        _ = r * B * P * A j₀ := by ring
    calc (|c i| : ℝ) * X i = |(c i : ℝ)| * X i := by push_cast; rfl
      _ ≤ r * B * P / (A j₀ * ΩJ) * A j₀ := h4
      _ ≤ B' * X i₀ := mul_le_mul (le_max_right _ _) hXi₀ (hA0 j₀).le (by linarith)
  -- Theorem 2.1 for the `r` numbers `β_i`
  have hrealβ : chi σ = 1 → ∀ i, (ℓβ i).im = 0 := fun h i ↦ by
    simp [hℓβdef, Complex.im_sum, Complex.mul_im, hreal h]
  have hIH := IH r hrn β ℓβ hℓβ hindβ hrealβ c X hAβ i₀ hci₀ B' hB'1 hBw'
  rw [← hD] at hIH
  have hsum : ∑ i, (c i : ℂ) * ℓβ i = c₀ * ∑ j, (b j : ℂ) * ℓ j := by
    simp only [hℓβdef, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    have := hrelj j
    have hc : ((c₀ * b j : ℤ) : ℂ) = ((∑ i, c i * Z i j : ℤ) : ℂ) := by rw [this]
    push_cast at hc
    rw [← mul_assoc, hc, sum_mul]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hsum, norm_mul, Complex.norm_intCast,
    log_mul (by exact_mod_cast abs_pos.mpr hc₀ |>.ne') (norm_ne_zero_iff.mpr hΛ)] at hIH
  -- the constants
  have hc₀1 : (1 : ℝ) ≤ |(c₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hc₀
  have h1 : P ≤ 1 / 2 * (4 * exp 1 ^ 2) ^ k * ∏ j, A j := by rw [← hkk]; exact hprod
  have h5 : |(c₀ : ℝ)| * (A j₀ * ΩJ) ≤ P := by rw [← hprodJ]; exact hdet
  have hΩ0 : 0 ≤ ∏ j, A j := prod_nonneg fun j _ ↦ (hA0 j).le
  have hnum := lemma71_numeric hχ hk hr1 hk1 hD1 hB1 (hA0 j₀) hΩJ0 hP0 hΩ0 h1 h2 h3 hL hc₀1
    h5 hB'1 le_rfl
  linarith

set_option maxHeartbeats 400000 in
-- one assembly of explicit facts
/-- The inductive step of Theorem 2.1 (see the module docstring). -/
theorem thm21_step (σ : K →+* ℂ) {ι : Type*} [Fintype ι]
    (α : ι → K) (ℓ : ι → ℂ) (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j))
    (hind : LinearIndependent ℤ ℓ) (hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0) (b : ι → ℤ)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j)
    (j₀ : ι) (hbj₀ : b j₀ ≠ 0) (B : ℝ) (hB1 : 1 ≤ B) (hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀)
    (IH : ∀ r < Fintype.card ι, Thm21Fin σ r) :
    -(Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) (finrank ℚ K) *
        W0 B (finrank ℚ K) * (finrank ℚ K : ℝ) ^ 2 * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  set D : ℝ := (finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast finrank_pos
  have hχ := chi_eq_one_or_two σ
  have hA0 : ∀ j, 0 < A j := fun j ↦
    lt_of_lt_of_le (norm_pos_iff.mpr (hind.ne_zero j)) (hA j).2
  have hΛ := sum_ne_zero_of_indep ℓ hind b j₀ hbj₀
  have hn1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j₀⟩
  have h51 := matveev_prop51 σ α ℓ hℓ hind A hA
  rw [← hD] at h51
  rcases eq_or_lt_of_le hn1 with h1 | h2
  · -- `n = 1` ([M] Lemma 6.3)
    have hall : ∀ j, j = j₀ := fun j ↦ (Fintype.card_le_one_iff.mp h1.symm.le) j j₀
    have hsum1 : ∀ f : ι → ℂ, ∑ j, f j = f j₀ := fun f ↦
      Fintype.sum_eq_single j₀ fun j hj ↦ absurd (hall j) hj
    have hprod1 : ∏ j, A j = A j₀ :=
      Fintype.prod_eq_single j₀ fun j hj ↦ absurd (hall j) hj
    have hℓ0 : ℓ j₀ ≠ 0 := hind.ne_zero j₀
    have hlv := liouville_form σ α ℓ hℓ (fun _ ↦ 1) A (fun j ↦ (hA j).1)
      (by rw [hsum1]; simpa using hℓ0)
    rw [hsum1 (fun j ↦ ((1 : ℤ) : ℂ) * ℓ j),
      Fintype.sum_eq_single j₀ (fun j hj ↦ absurd (hall j) hj)] at hlv
    simp only [Int.cast_one, one_mul, abs_one] at hlv
    rw [← hD] at hlv
    rw [← h1, hprod1] at h51
    have hnum := n_one_numeric hχ hD1 hB1 h51
    have hb1 : (1 : ℝ) ≤ |(b j₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hbj₀
    have hge : log ‖ℓ j₀‖ ≤ log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
      rw [hsum1, norm_mul, Complex.norm_intCast]
      refine log_le_log (norm_pos_iff.mpr hℓ0) ?_
      nlinarith [norm_nonneg (ℓ j₀)]
    rw [← h1, hprod1]
    linarith
  -- `n ≥ 2`: the Liouville reduction
  have hn2 : 2 ≤ Fintype.card ι := h2
  by_cases hlv : (D + 1) * log 2 + ∑ j, |(b j : ℝ)| * A j <
      Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) D * W0 B D * D ^ 2 * ∏ j, A j
  · have := liouville_form σ α ℓ hℓ b A (fun j ↦ (hA j).1) hΛ
    rw [← hD] at this
    linarith
  push Not at hlv
  have hT2 := T21_ge hn1 hχ hD1 hB1 (prod_nonneg fun j _ ↦ (hA0 j).le) h51
  have hsb : ∑ j, |(b j : ℝ)| * A j ≤ Fintype.card ι * (B * A j₀) := by
    have := sum_le_sum (fun j (_ : j ∈ univ) ↦ hBw j)
    rwa [sum_const, card_univ, nsmul_eq_mul] at this
  have hL99 : 0.99 * (Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) D * W0 B D * D ^ 2 *
      ∏ j, A j) ≤ Fintype.card ι * (B * A j₀) := by linarith
  have hT0 : 0 ≤ 100 * (D + 1) * log 2 := by
    have := log_pos one_lt_two; have : 0 ≤ D + 1 := by linarith
    positivity
  have hL : Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) D * W0 B D * D ^ 2 * ∏ j, A j ≤
      2 * Fintype.card ι * (B * A j₀) := by linarith
  by_cases hred : Reducible b A
  · exact lemma71 σ α ℓ hℓ hind hreal b A hA j₀ hbj₀ B hB1 hBw hL hred IH
  · exact matveev_irreducible σ α ℓ hℓ hind hreal b A hA j₀ hbj₀ B hB1 hBw hn2 hL99 hred

/-- Theorem 2.1 for every `n` (indexed by `Fin n`), by strong induction. -/
theorem thm21_fin (σ : K →+* ℂ) (n : ℕ) : Thm21Fin σ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro α ℓ hℓ hind hreal b A hA j₀ hbj₀ B hB1 hBw
  have := thm21_step σ α ℓ hℓ hind hreal b A hA j₀ hbj₀ B hB1 hBw
    (fun r hr ↦ ih r (by simpa using hr))
  simpa using this

/-- **Matveev 2000, Theorem 2.1** (p. 1219). `K ⊂ ℂ` of degree `D`, `α_j ∈ K` with fixed
logarithms `ln α_j` linearly independent over `ℤ`, `A_j ≥ max{D h(α_j), |ln α_j|}` (2.1),
`b_{j₀} ≠ 0`, and `B ≥ 1` with `|b_j| A_j ≤ B A_{j₀}` ((1.3); `j₀` plays the role of [M]'s
`n`). If `σ(K) ⊆ ℝ` (`χ = 1`), the `ln α_j` are real (as [M] §3 assumes). Then
`ln |Λ| > −C(n) C₀ W₀ D² Ω` (2.3), with the constants (2.2). Proved from
`matveev_irreducible` and (5.2) (`matveev_prop51`). -/
theorem matveev_thm21 (σ : K →+* ℂ)
    {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0)
    (b : ι → ℤ) (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j)
    (j₀ : ι) (hbj₀ : b j₀ ≠ 0) (B : ℝ) (hB1 : 1 ≤ B) (hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀) :
    -(Cn (Fintype.card ι) (chi σ) * C0 (Fintype.card ι) (Module.finrank ℚ K) *
        W0 B (Module.finrank ℚ K) * (Module.finrank ℚ K : ℝ) ^ 2 * ∏ j, A j)
      < log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  let e := Fintype.equivFin ι
  have h := thm21_fin σ (Fintype.card ι) (fun k ↦ α (e.symm k)) (fun k ↦ ℓ (e.symm k))
    (fun k ↦ hℓ _) (hind.comp e.symm e.symm.injective) (fun h k ↦ hreal h _)
    (fun k ↦ b (e.symm k))
    (fun k ↦ A (e.symm k)) (fun k ↦ hA _) (e j₀) (by simpa using hbj₀) B hB1
    (fun k ↦ by simpa using hBw (e.symm k))
  rw [Equiv.prod_comp e.symm A, Equiv.sum_comp e.symm (fun j ↦ (b j : ℂ) * ℓ j)] at h
  exact h

end Matveev
