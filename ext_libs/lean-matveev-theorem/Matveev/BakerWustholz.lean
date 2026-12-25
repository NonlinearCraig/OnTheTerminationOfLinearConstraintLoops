module

public import Matveev.AdditiveForm

/-!
# The Baker–Wüstholz theorem, from Matveev's

A. Baker, G. Wüstholz, *Logarithmic forms and group varieties*, J. reine angew. Math. **442** (1993), 19–62: an explicit
lower bound for linear forms in logarithms, with the constant
`C(n, d) = 18 (n+1)! n^{n+1} (32d)^{n+2} log(2nd)`.

The definitions `BakerWustholz.C` and `BakerWustholz.modifiedHeight`, and the statement of `bakerWustholz`, are those of the problem
`bakerWustholz_linearForms_logs` of [leanprover/lean-eval](https://github.com/leanprover/lean-eval)
(`LeanEval/NumberTheory/BakerWustholz.lean`, submitted by Ralf Stephan, Apache-2.0). Solutions of it, not public as of
2026-12-01, were accepted there from 2026-09-21 on; see `docs/related-work.md`. They were not used here.

The proof is not that of Baker and Wüstholz. It deduces the bound from Matveev's Theorem 2.2 (`matveev_thm22`):

* `reduce` drops the zero logarithms, and makes the others real if the field is real;
* if one logarithm is left, or if `B ≤ d² 32^{n+2}`, Liouville's inequality is enough (`liouville_form`);
* if not, `matveev_thm22` is enough: `W₀ ≤ 2 log B`, `C₀(n, d) ≤ C₀(n, 1) + 3 log d`, (21.7) and
  `C1_le_BW`: `C₁(n, χ) ≤ 18 (n+1)! n^{n+1} 32^{n+2} log 4` for `n ≥ 2`.

(Corollary 2.3 itself would not do for `n = 2`: its constant has `log(ed) log(eB)`, which is larger than
`log(4d) log B` for large `d`.)
-/

@[expose] public section

open NumberField Height Real Finset

namespace BakerWustholz

/-- The Baker–Wüstholz constant
`C(n, d) = 18 · (n + 1)! · n^{n+1} · (32 d)^{n+2} · log (2nd)`. (From lean-eval.) -/
noncomputable def C (n d : ℕ) : ℝ :=
  18 * (n + 1).factorial * (n : ℝ) ^ (n + 1) *
    (32 * (d : ℝ)) ^ (n + 2) * Real.log (2 * n * d)

/-- The modified height `h'(α) = max(h(α), |log φ(α)| / d, 1 / d)` where
`h(α) := logHeight₁ α / d` is the normalized logarithmic Weil height. (From lean-eval.) -/
noncomputable def modifiedHeight
    {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ) (α : K) : ℝ :=
  let d : ℝ := Module.finrank ℚ K
  max (Height.logHeight₁ α / d) (max (‖Complex.log (φ α)‖ / d) (1 / d))

end BakerWustholz

namespace Matveev

/-- The part of the Baker–Wüstholz constant without the degree: `18 (n+1)! n^{n+1} 32^{n+2}`. -/
noncomputable def KBW (n : ℕ) : ℝ := 18 * (n + 1).factorial * (n : ℝ) ^ (n + 1) * 32 ^ (n + 2)

lemma KBW_nonneg (n : ℕ) : 0 ≤ KBW n := by unfold KBW; positivity

lemma KBW_mono {m n : ℕ} (hm : 1 ≤ m) (h : m ≤ n) : KBW m ≤ KBW n := by
  unfold KBW
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmn : (m : ℝ) ≤ n := by exact_mod_cast h
  have h1 : ((m + 1).factorial : ℝ) ≤ (n + 1).factorial := by
    exact_mod_cast Nat.factorial_le (by omega)
  have h2 : (m : ℝ) ^ (m + 1) ≤ (n : ℝ) ^ (n + 1) :=
    (pow_le_pow_left₀ (by linarith) hmn _).trans
      (pow_le_pow_right₀ (hm1.trans hmn) (by omega))
  have h3 : (32 : ℝ) ^ (m + 2) ≤ 32 ^ (n + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  gcongr

/-- `KBW n ≥ 36 n 32^{n+2}`. -/
lemma KBW_ge (n : ℕ) (hn : 1 ≤ n) : 36 * n * 32 ^ (n + 2) ≤ KBW n := by
  unfold KBW
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (2 : ℝ) ≤ (n + 1).factorial := by
    have : Nat.factorial 2 ≤ (n + 1).factorial := Nat.factorial_le (by omega)
    exact_mod_cast this
  have h2 : (n : ℝ) ≤ (n : ℝ) ^ (n + 1) := le_self_pow₀ hn1 (by omega)
  calc 36 * (n : ℝ) * 32 ^ (n + 2) = 18 * 2 * n * 32 ^ (n + 2) := by ring
    _ ≤ 18 * (n + 1).factorial * (n : ℝ) ^ (n + 1) * 32 ^ (n + 2) := by gcongr

/-- `C₁(n, χ) ≤ 18 (n+1)! n^{n+1} 32^{n+2} log 4` for `n ≥ 2`. -/
lemma C1_le_BW {m χ : ℕ} (hm : 2 ≤ m) (hχ : χ = 1 ∨ χ = 2) : C1 m χ ≤ KBW m * log 4 := by
  set x : ℝ := (m : ℝ) with hx
  have hx2 : (2 : ℝ) ≤ x := by rw [hx]; exact_mod_cast hm
  have hx0 : 0 < x := by linarith
  have he1 := exp_one_lt_d9
  have he2 := exp_one_gt_d9
  have he0 : 0 < exp 1 := exp_pos 1
  have hl4 : (1.386 : ℝ) ≤ log 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    have := log_two_gt_d9
    push_cast
    linarith
  have hFle : (1 / (χ : ℝ)) * (exp 1 * x / 2) ^ χ ≤ 0.92364 * x ^ 2 := by
    rcases hχ with rfl | rfl
    · rw [Nat.cast_one, pow_one, div_one, one_mul]
      nlinarith
    · push_cast
      have : exp 1 ^ 2 ≤ 7.38906 := by nlinarith
      nlinarith [sq_nonneg x]
  -- `x^{3.5} ≤ 0.7072 x^4`
  have h35 : x ^ (3.5 : ℝ) ≤ 0.7072 * x ^ 4 := by
    have h1 : x ^ (3.5 : ℝ) = x ^ 3 * √x := by
      rw [show (3.5 : ℝ) = ((3 : ℕ) : ℝ) + 1 / 2 by norm_num, rpow_add hx0, rpow_natCast,
        sqrt_eq_rpow]
    have h2 : √x ≤ 0.7072 * x := by
      rw [sqrt_le_left (by positivity)]
      nlinarith
    rw [h1]
    calc x ^ 3 * √x ≤ x ^ 3 * (0.7072 * x) := by gcongr
      _ = 0.7072 * x ^ 4 := by ring
  have h30 : (30 : ℝ) ^ (m + 3) = 30 * 30 ^ (m + 2) := by ring
  -- `19.6 x^6 30^{m+2} ≤ 24.948 (m+1)! x^{m+1} 32^{m+2}`
  have hkey : 19.6 * x ^ 6 * 30 ^ (m + 2) ≤
      24.948 * ((m + 1).factorial : ℝ) * x ^ (m + 1) * 32 ^ (m + 2) := by
    rcases Nat.lt_or_ge m 5 with h | h
    · have : m = 2 ∨ m = 3 ∨ m = 4 := by omega
      rcases this with rfl | rfl | rfl <;> norm_num [hx, Nat.factorial]
    · have h1 : x ^ 6 ≤ x ^ (m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      have h2 : (1 : ℝ) ≤ (m + 1).factorial := by exact_mod_cast Nat.factorial_pos (m + 1)
      have h3 : (30 : ℝ) ^ (m + 2) ≤ 32 ^ (m + 2) := by gcongr; norm_num
      calc 19.6 * x ^ 6 * 30 ^ (m + 2) ≤ 24.948 * x ^ (m + 1) * 32 ^ (m + 2) := by
            gcongr
            norm_num
        _ = 24.948 * 1 * x ^ (m + 1) * 32 ^ (m + 2) := by ring
        _ ≤ _ := by gcongr
  rw [C1, ← hx, h30]
  calc 1 / (χ : ℝ) * (exp 1 * x / 2) ^ χ * (30 * 30 ^ (m + 2)) * x ^ (3.5 : ℝ)
      ≤ 0.92364 * x ^ 2 * (30 * 30 ^ (m + 2)) * (0.7072 * x ^ 4) := by gcongr
    _ = (0.92364 * 30 * 0.7072) * (x ^ 6 * 30 ^ (m + 2)) := by ring
    _ ≤ 19.6 * (x ^ 6 * 30 ^ (m + 2)) := by gcongr; norm_num
    _ = 19.6 * x ^ 6 * 30 ^ (m + 2) := by ring
    _ ≤ 24.948 * ((m + 1).factorial : ℝ) * x ^ (m + 1) * 32 ^ (m + 2) := hkey
    _ = 18 * (m + 1).factorial * x ^ (m + 1) * 32 ^ (m + 2) * 1.386 := by ring
    _ ≤ 18 * (m + 1).factorial * x ^ (m + 1) * 32 ^ (m + 2) * log 4 := by gcongr
    _ = KBW m * log 4 := by rw [KBW]

lemma one_le_prod_real {ι : Type*} (s : Finset ι) (A : ι → ℝ) (hA : ∀ j, 1 ≤ A j) :
    1 ≤ ∏ j ∈ s, A j :=
  prod_induction A (fun x ↦ 1 ≤ x) (fun _ _ ↦ one_le_mul_of_one_le_of_one_le) le_rfl fun j _ ↦ hA j

lemma le_prod_of_one_le {ι : Type*} [Fintype ι] (A : ι → ℝ) (hA : ∀ j, 1 ≤ A j) (j : ι) :
    A j ≤ ∏ i, A i := by
  classical
  rw [← mul_prod_erase univ A (mem_univ j)]
  exact le_mul_of_one_le_right (by linarith [hA j]) (one_le_prod_real _ A hA)

variable {K : Type*} [Field K] [NumberField K]

set_option maxHeartbeats 2000000 in
-- one assembly of explicit facts
/-- The bound for nonzero logarithms (real ones if the field is real), with `A_j = d h'_j ≥ 1`. -/
lemma bw_core (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hℓ0 : ∀ j, ℓ j ≠ 0)
    (hreal : chi σ = 1 → ∀ j, (ℓ j).im = 0) (b : ι → ℤ) (A : ι → ℝ)
    (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j ∧ 1 ≤ A j)
    (B : ℝ) (hB2 : 2 ≤ B) (hB : ∀ j, (|b j| : ℝ) ≤ B) (hΛ : ∑ j, (b j : ℂ) * ℓ j ≠ 0) :
    -(KBW (Fintype.card ι) * (Module.finrank ℚ K : ℝ) ^ 2 *
        (log (2 * Fintype.card ι) + log (Module.finrank ℚ K)) * log B * ∏ j, A j)
      ≤ log ‖∑ j, (b j : ℂ) * ℓ j‖ := by
  classical
  set D : ℝ := (Module.finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast Module.finrank_pos
  have hD0 : 0 < D := by linarith
  set m := Fintype.card ι with hm
  set Ω := ∏ j, A j with hΩ
  have hA1 : ∀ j, 1 ≤ A j := fun j ↦ (hA j).2.2
  have hΩj : ∀ j, A j ≤ Ω := le_prod_of_one_le A hA1
  obtain ⟨j₁, hj₁⟩ : ∃ j, b j ≠ 0 := by
    by_contra h
    push Not at h
    exact hΛ (by simp [h])
  have hΩ1 : 1 ≤ Ω := (hA1 j₁).trans (hΩj j₁)
  have hm1 : 1 ≤ m := Fintype.card_pos_iff.mpr ⟨j₁⟩
  have hm1' : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have hl2 := log_two_lt_d9
  have hl2' := log_two_gt_d9
  have hlD : 0 ≤ log D := log_nonneg hD1
  have hlB : log 2 ≤ log B := log_le_log (by norm_num) hB2
  have hl2m : log 2 ≤ log (2 * m) := log_le_log (by norm_num) (by linarith)
  have hKge := KBW_ge m hm1
  have hK0 := KBW_nonneg m
  set T : ℝ := 32 ^ (m + 2) with hT
  have hT1 : (32768 : ℝ) ≤ T := by
    rw [hT]
    calc (32768 : ℝ) = 32 ^ 3 := by norm_num
      _ ≤ 32 ^ (m + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  -- the right-hand side is at least `17 m T D² Ω`
  have hR : 17 * m * T * D ^ 2 * Ω ≤ KBW m * D ^ 2 * (log (2 * m) + log D) * log B * Ω := by
    have h1 : (0.48 : ℝ) ≤ (log (2 * m) + log D) * log B := by
      have : (0.693 : ℝ) ≤ log (2 * m) + log D := by linarith
      have : (0.693 : ℝ) ≤ log B := by linarith
      nlinarith
    have h2 : 17 * m * T ≤ KBW m * ((log (2 * m) + log D) * log B) := by
      calc 17 * (m : ℝ) * T ≤ 36 * m * T * 0.48 := by
            have : 0 ≤ (m : ℝ) * T := by positivity
            nlinarith
        _ ≤ KBW m * ((log (2 * m) + log D) * log B) :=
            mul_le_mul hKge h1 (by norm_num) hK0
    have h3 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ D ^ 2 * Ω)
    calc 17 * m * T * D ^ 2 * Ω = 17 * m * T * (D ^ 2 * Ω) := by ring
      _ ≤ _ := h3
      _ = _ := by ring
  have hDΩ : (D + 1) * log 2 ≤ m * T * D ^ 2 * Ω := by
    have h1 : (D + 1) * log 2 ≤ 2 * D ^ 2 := by nlinarith
    have h2 : (2 : ℝ) ≤ m * T := by nlinarith
    calc (D + 1) * log 2 ≤ 2 * D ^ 2 := h1
      _ ≤ m * T * D ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ ≤ m * T * D ^ 2 * Ω := le_mul_of_one_le_right (by positivity) hΩ1
  rcases Nat.lt_or_ge m 2 with hm2 | hm2
  · -- one logarithm: `|Λ| ≥ |ℓ|`
    obtain ⟨j, hj⟩ := Fintype.card_eq_one_iff.mp (show Fintype.card ι = 1 by omega)
    have hsum : ∀ f : ι → ℂ, ∑ i, f i = f j := fun f ↦ by
      rw [Fintype.sum_eq_single j (fun i hi ↦ absurd (hj i) hi)]
    have hbj : b j ≠ 0 := by rwa [← hj j₁]
    have hlv := liouville_form σ α ℓ hℓ (fun _ ↦ 1) A (fun i ↦ (hA i).1)
      (by rw [hsum]; simpa using hℓ0 j)
    have hsumR : ∑ i, A i = A j := Fintype.sum_eq_single j (fun i hi ↦ absurd (hj i) hi)
    simp only [Int.cast_one, abs_one, one_mul] at hlv
    rw [hsumR, hsum, ← hD] at hlv
    rw [hsum]
    have hge : log ‖ℓ j‖ ≤ log ‖(b j : ℂ) * ℓ j‖ := by
      rw [norm_mul, Complex.norm_intCast]
      refine log_le_log (norm_pos_iff.mpr (hℓ0 j)) ?_
      have : (1 : ℝ) ≤ |(b j : ℝ)| := by exact_mod_cast Int.one_le_abs hbj
      nlinarith [norm_nonneg (ℓ j)]
    have hAj : A j ≤ m * T * D ^ 2 * Ω := by
      refine (hΩj j).trans (le_mul_of_one_le_left (by linarith) ?_)
      have : (1 : ℝ) ≤ D ^ 2 := one_le_pow₀ hD1
      have h2 : (1 : ℝ) ≤ m * T := by nlinarith
      exact one_le_mul_of_one_le_of_one_le h2 this
    nlinarith
  · by_cases hsmall : B ≤ D ^ 2 * T
    · -- Liouville
      have hlv := liouville_form σ α ℓ hℓ b A (fun i ↦ (hA i).1) hΛ
      rw [← hD] at hlv
      have hbA : ∑ j, |(b j : ℝ)| * A j ≤ m * T * D ^ 2 * Ω := by
        calc ∑ j, |(b j : ℝ)| * A j ≤ ∑ _j : ι, (D ^ 2 * T) * Ω :=
              sum_le_sum fun j _ ↦ mul_le_mul ((hB j).trans hsmall) (hΩj j)
                (by linarith [hA1 j]) (by positivity)
          _ = m * T * D ^ 2 * Ω := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
      nlinarith
    · -- Theorem 2.2
      push Not at hsmall
      have hB1 : 1 ≤ B := by linarith
      have hB0 : 0 < B := by linarith
      have : Nonempty ι := ⟨j₁⟩
      obtain ⟨j₀, -, hj₀⟩ := exists_max_image univ A univ_nonempty
      have hA0 : ∀ j, 0 < A j := fun j ↦ by linarith [hA1 j]
      have hBw : ∀ j, (|b j| : ℝ) * A j ≤ B * A j₀ := fun j ↦
        mul_le_mul (hB j) (hj₀ j (mem_univ j)) (hA0 j).le hB0.le
      have h22 := matveev_thm22 σ α ℓ hℓ hℓ0 hreal b A
        (fun j ↦ ⟨(hA j).1, (hA j).2.1, by linarith [hA1 j]⟩) j₀ B hB1 hBw hΛ
      rw [← hD, ← hm, ← hΩ] at h22
      have hχ := chi_eq_one_or_two σ
      have hC217 := two_Cn_le_C1 hm2 hχ
      have hC1 := C1_le_BW hm2 hχ
      have hCn0 := Cn_nonneg m (chi σ)
      set M : ℝ := max 1 ((m : ℝ) / 6) with hM
      have hM0 : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
      have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
      have hlm : 0 ≤ log (m : ℝ) := log_nonneg hm1'
      have hl4 : log 4 ≤ log (2 * m) := log_le_log (by norm_num) (by linarith)
      have hl4' : log 4 ≤ 1.4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; linarith
      -- `W₀ ≤ 2 log B`
      have hx : 1 + log D ≤ D := by have := log_le_sub_one_of_pos hD0; linarith
      have hLD : log (exp 1 * D) = 1 + log D := log_exp_one_mul hD0
      have hW : W0 B D ≤ 2 * log B := by
        rw [W0, hLD]
        have h1 : 1.5 * exp 1 * B * D * (1 + log D) ≤ B * B := by
          have he := exp_one_lt_d9
          have h2 : 1.5 * exp 1 * D * (1 + log D) ≤ D ^ 2 * T := by
            calc 1.5 * exp 1 * D * (1 + log D) ≤ 1.5 * 2.7182818286 * D * D := by gcongr
              _ = 4.0774227429 * D ^ 2 := by ring
              _ ≤ T * D ^ 2 := by gcongr; linarith
              _ = D ^ 2 * T := by ring
          calc 1.5 * exp 1 * B * D * (1 + log D) = B * (1.5 * exp 1 * D * (1 + log D)) := by ring
            _ ≤ B * B := by gcongr; linarith
        calc log (1.5 * exp 1 * B * D * (1 + log D)) ≤ log (B * B) :=
              log_le_log (by positivity) h1
          _ = 2 * log B := by rw [log_mul hB0.ne' hB0.ne']; ring
      have hW0 := W0_nonneg hB1 hD1
      -- `C₀(n, d) ≤ C₀(n, 1) + 3 log d`
      have hC0 : C0 m D ≤ C0 m 1 + 3 * log D := by
        rw [C0_eq m hm1 hD1, C0_one m hm1]
        have : log (1 + log D) ≤ log D := log_le_log (by linarith) hx
        linarith
      have hC00 := C0_nonneg m hm1 hD1
      have hC015 : 15 ≤ C0 m 1 := by rw [C0_one m hm1]; nlinarith
      -- `2 Cn M C₀ ≤ K (log 2m + log d)`
      have hmain : 2 * Cn m (chi σ) * M * C0 m D ≤ KBW m * (log (2 * m) + log D) := by
        have h1 : 2 * Cn m (chi σ) * M * C0 m 1 ≤ KBW m * log (2 * m) :=
          hC217.trans (hC1.trans (mul_le_mul_of_nonneg_left hl4 hK0))
        have hY0 : 0 ≤ 2 * Cn m (chi σ) * M := by positivity
        have h2 : 2 * Cn m (chi σ) * M * 3 ≤ KBW m := by
          have h3 : 2 * Cn m (chi σ) * M * 15 ≤ KBW m * 1.4 :=
            (mul_le_mul_of_nonneg_left hC015 hY0).trans
              (hC217.trans (hC1.trans (mul_le_mul_of_nonneg_left hl4' hK0)))
          nlinarith
        have h4 := mul_le_mul_of_nonneg_right h2 hlD
        calc 2 * Cn m (chi σ) * M * C0 m D
            ≤ 2 * Cn m (chi σ) * M * (C0 m 1 + 3 * log D) := mul_le_mul_of_nonneg_left hC0 hY0
          _ = 2 * Cn m (chi σ) * M * C0 m 1 + 2 * Cn m (chi σ) * M * 3 * log D := by ring
          _ ≤ KBW m * log (2 * m) + KBW m * log D := add_le_add h1 h4
          _ = _ := by ring
      have hcmp : Cn m (chi σ) * M * C0 m D * W0 B D * D ^ 2 * Ω ≤
          KBW m * D ^ 2 * (log (2 * m) + log D) * log B * Ω := by
        have hZ : 0 ≤ Cn m (chi σ) * M * C0 m D := by positivity
        have hlB0 : 0 ≤ log B := by linarith
        calc Cn m (chi σ) * M * C0 m D * W0 B D * D ^ 2 * Ω
            ≤ Cn m (chi σ) * M * C0 m D * (2 * log B) * D ^ 2 * Ω := by gcongr
          _ = 2 * Cn m (chi σ) * M * C0 m D * (log B * D ^ 2 * Ω) := by ring
          _ ≤ KBW m * (log (2 * m) + log D) * (log B * D ^ 2 * Ω) :=
              mul_le_mul_of_nonneg_right hmain (by positivity)
          _ = _ := by ring
      linarith

set_option maxHeartbeats 1000000 in
-- one assembly of explicit facts
/-- **The Baker–Wüstholz theorem**, as stated in lean-eval (see the file docstring). -/
theorem bakerWustholz
    {n : ℕ} (hn : 0 < n)
    {K : Type*} [Field K] [NumberField K] (φ : K →+* ℂ)
    (α : Fin n → K) (hα : ∀ i, α i ≠ 0)
    (b : Fin n → ℤ) {B : ℕ} (hB : 2 ≤ B) (hbB : ∀ i, (b i).natAbs ≤ B)
    (hΛ_ne_zero : (∑ i, (b i : ℂ) * Complex.log (φ (α i))) ≠ 0) :
    Real.log ‖∑ i, (b i : ℂ) * Complex.log (φ (α i))‖
      ≥ -(BakerWustholz.C n (Module.finrank ℚ K)
          * max (Real.log B) (1 / (Module.finrank ℚ K : ℝ))
          * ∏ i, BakerWustholz.modifiedHeight φ (α i)) := by
  classical
  set D : ℝ := (Module.finrank ℚ K : ℝ) with hD
  have hD1 : (1 : ℝ) ≤ D := by rw [hD]; exact_mod_cast Module.finrank_pos
  have hD0 : 0 < D := by linarith
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hB2 : (2 : ℝ) ≤ B := by exact_mod_cast hB
  have hlB : 0 < log (B : ℝ) := log_pos (by linarith)
  have hlD : 0 ≤ log D := log_nonneg hD1
  have hbB' : ∀ i, (|b i| : ℝ) ≤ B := fun i ↦ by
    have : (((b i).natAbs : ℕ) : ℝ) ≤ B := by exact_mod_cast hbB i
    rwa [Nat.cast_natAbs, Int.cast_abs] at this
  have hℓ : ∀ i, Complex.exp (Complex.log (φ (α i))) = φ (α i) := fun i ↦
    Complex.exp_log (by rw [Ne, map_eq_zero]; exact hα i)
  set A : Fin n → ℝ := fun i ↦ D * BakerWustholz.modifiedHeight φ (α i) with hA
  have hAi : ∀ i, logHeight₁ (α i) ≤ A i ∧ ‖Complex.log (φ (α i))‖ ≤ A i ∧ 1 ≤ A i := by
    intro i
    have h1 := le_max_left (logHeight₁ (α i) / D) (max (‖Complex.log (φ (α i))‖ / D) (1 / D))
    have h2 := le_max_right (logHeight₁ (α i) / D) (max (‖Complex.log (φ (α i))‖ / D) (1 / D))
    have h3 := (le_max_left (‖Complex.log (φ (α i))‖ / D) (1 / D)).trans h2
    have h4 := (le_max_right (‖Complex.log (φ (α i))‖ / D) (1 / D)).trans h2
    exact ⟨(div_le_iff₀' hD0).mp h1, (div_le_iff₀' hD0).mp h3, (div_le_iff₀' hD0).mp h4⟩
  have hPA : ∏ i, A i = D ^ n * ∏ i, BakerWustholz.modifiedHeight φ (α i) := by
    rw [hA, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hPA1 : 1 ≤ ∏ i, A i := one_le_prod_real _ A fun i ↦ (hAi i).2.2
  have hl2n : log (2 * n * D) = log (2 * n) + log D := log_mul (by positivity) hD0.ne'
  have hl2n0 : 0 ≤ log (2 * (n : ℝ)) := log_nonneg (by linarith)
  -- the right-hand side in terms of `A`
  have hRHS : KBW n * D ^ 2 * (log (2 * n) + log D) * log B * ∏ i, A i ≤
      BakerWustholz.C n (Module.finrank ℚ K) * max (log B) (1 / D) *
        ∏ i, BakerWustholz.modifiedHeight φ (α i) := by
    have hh0 : 0 ≤ ∏ i, BakerWustholz.modifiedHeight φ (α i) := by
      have : 0 < D ^ n := by positivity
      by_contra h
      push Not at h
      nlinarith
    have hC : BakerWustholz.C n (Module.finrank ℚ K) =
        KBW n * D ^ (n + 2) * (log (2 * n) + log D) := by
      rw [BakerWustholz.C, ← hD, KBW, mul_pow, hl2n]
      ring
    rw [hC, hPA]
    calc KBW n * D ^ 2 * (log (2 * n) + log D) * log B *
          (D ^ n * ∏ i, BakerWustholz.modifiedHeight φ (α i))
        = KBW n * D ^ (n + 2) * (log (2 * n) + log D) * log B *
          ∏ i, BakerWustholz.modifiedHeight φ (α i) := by ring
      _ ≤ KBW n * D ^ (n + 2) * (log (2 * n) + log D) * max (log B) (1 / D) *
          ∏ i, BakerWustholz.modifiedHeight φ (α i) := by
          have hX : 0 ≤ KBW n * D ^ (n + 2) * (log (2 * n) + log D) :=
            mul_nonneg (mul_nonneg (KBW_nonneg n) (by positivity)) (by linarith)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hX) hh0
  refine le_trans (neg_le_neg hRHS) ?_
  rcases reduce φ α (fun i ↦ Complex.log (φ (α i))) hℓ b hΛ_ne_zero with
    h | ⟨s, α', ℓ', h1, h2, h3, h4, h5, h6, h7⟩
  · refine le_trans (neg_nonpos.mpr ?_) h.le
    have := KBW_nonneg n
    have : 0 ≤ log (2 * (n : ℝ)) + log D := by linarith
    positivity
  · have hsum : ∑ j : s, (b j : ℂ) * ℓ' j = ∑ j ∈ s, (b j : ℂ) * ℓ' j :=
      sum_coe_sort s fun j ↦ (b j : ℂ) * ℓ' j
    have hs : 1 ≤ s.card := by
      rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
      rintro rfl
      exact h6 (by simp)
    have hsn : s.card ≤ n := by simpa using card_le_univ s
    have key := bw_core φ (ι := s) (fun j ↦ α' j) (fun j ↦ ℓ' j) (fun j ↦ h1 j)
      (fun j ↦ h2 j j.2) (fun h j ↦ h3 h j) (fun j ↦ b j) (fun j ↦ A j)
      (fun j ↦ ⟨(h4 j).trans_le (hAi j).1, (h5 j).trans (hAi j).2.1, (hAi j).2.2⟩) B hB2
      (fun j ↦ hbB' j) (by rw [hsum]; exact h6)
    rw [hsum, prod_coe_sort s A, Fintype.card_coe, ← hD] at key
    have hlog : log ‖∑ j ∈ s, (b j : ℂ) * ℓ' j‖ ≤ log ‖∑ j, (b j : ℂ) * Complex.log (φ (α j))‖ :=
      log_le_log (norm_pos_iff.mpr h6) h7
    refine le_trans (neg_le_neg ?_) (key.trans hlog)
    have hPs : ∏ j ∈ s, A j ≤ ∏ j, A j := by
      rw [← prod_mul_prod_compl s A]
      exact le_mul_of_one_le_right (prod_nonneg fun j _ ↦ by linarith [(hAi j).2.2])
        (one_le_prod_real _ A fun j ↦ (hAi j).2.2)
    have hPs0 : 0 ≤ ∏ j ∈ s, A j := prod_nonneg fun j _ ↦ by linarith [(hAi j).2.2]
    have hs1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs
    have hsn' : (s.card : ℝ) ≤ n := by exact_mod_cast hsn
    have hls : log (2 * (s.card : ℝ)) ≤ log (2 * n) := log_le_log (by linarith) (by linarith)
    have hls0 : 0 ≤ log (2 * (s.card : ℝ)) := log_nonneg (by linarith)
    have hKm := KBW_mono hs hsn
    have hK0 := KBW_nonneg s.card
    have hK0n := KBW_nonneg n
    gcongr

end Matveev
