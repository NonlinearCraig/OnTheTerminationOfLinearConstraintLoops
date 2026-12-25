module

public import Matveev.Baker.ValuesBakerPlaces

/-!
# Size of Baker's Chapter 3 auxiliary function on discs

Blueprint C6 (Baker, *Transcendental Number Theory*, Ch. 3, Lemma 5, first part). For the
Chapter 3 function with factors `Δ(z + λ₋₁; h)^{λ₀+1}` on the box `[0, L₋₁] × [0, L]^{N+2}`:

* `norm_eval_QP_bakerF_le`: `|Q_{c, F, m}(z)| ≤ (m+1) m! C^m 2^{(⌈R⌉ + a + h + 1) l}` for
  `|z| ≤ R`, `|c| ≤ C`, `C ≥ 1` (from `QP_eq_sum` and `norm_binomDelta_le`);
* `norm_fG_box3_le`: for `|z| ≤ R`, with data bounded by `B ≥ 1`, coefficients by `P` and total
  order `m₀ + Σ m ≤ T`,

  `|f_{m₀, m}(z)| ≤ #box · P · (m₀+1) m₀! max(LB, 1)^{m₀} 2^{(⌈R⌉ + L₋₁ + h + 1)(L+1)}
                       · (2(L+1)B²)^T · e^{2(N+1)(L+1)B² R}`.

Also `map_bakerF`: the factors over `K` map to the factors over `ℂ`, so the values of
`ValuesGen.lean` (stated with `(F i).map σ`) are values of this function.
-/

@[expose] public section

open Real Polynomial Finset

namespace Matveev.Baker

/-- The factors over a field map to the factors over any other field of characteristic zero. -/
lemma map_bakerF {K L : Type*} [Field K] [Field L] [CharZero K] [CharZero L] (σ : K →+* L)
    (h a l : ℕ) : (bakerF h a l : Polynomial K).map σ = bakerF h a l := by
  rw [bakerF, bakerF, taylor_apply, taylor_apply, Polynomial.map_comp, Polynomial.map_pow,
    binomPoly, binomPoly, Polynomial.map_mul, Polynomial.map_prod]
  simp [map_natCast, map_inv₀]

/-- `|Q_{c, F, m}(z)| ≤ (m+1) m! C^m 2^{(⌈R⌉ + a + h + 1) l}` for `F = Δ(X + a; h)^l`. -/
lemma norm_eval_QP_bakerF_le (c z : ℂ) (h a l m : ℕ) {C R : ℝ} (hc : ‖c‖ ≤ C) (hC : 1 ≤ C)
    (hz : ‖z‖ ≤ R) :
    ‖(QP c (bakerF h a l) m).eval z‖ ≤
      (m + 1) * m.factorial * C ^ m * 2 ^ ((⌈R⌉₊ + a + h + 1) * l) := by
  rw [eval_QP_bakerF]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ μ ∈ range (m + 1), ‖(m.choose μ : ℂ) * c ^ (m - μ) *
      (μ.factorial * binomDelta ℂ h l μ (z + a))‖ ≤
      m.factorial * C ^ m * 2 ^ ((⌈R⌉₊ + a + h + 1) * l) := by
    intro μ hμ
    have hμ' : μ ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hμ)
    have hΔ := norm_binomDelta_le h l μ (z + a)
    have hceil : ⌈‖z + a‖⌉₊ ≤ ⌈R⌉₊ + a := by
      have : ‖z + (a : ℂ)‖ ≤ R + a := (norm_add_le _ _).trans (by
        rw [Complex.norm_natCast]; linarith)
      have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
      calc ⌈‖z + a‖⌉₊ ≤ ⌈R + (a : ℝ)⌉₊ := Nat.ceil_mono this
        _ = ⌈R⌉₊ + a := Nat.ceil_add_natCast hR0 a
    have hΔ' : ‖binomDelta ℂ h l μ (z + a)‖ ≤ 2 ^ ((⌈R⌉₊ + a + h + 1) * l) :=
      hΔ.trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (by omega)))
    have hch : ((m.choose μ : ℕ) : ℝ) * (μ.factorial : ℕ) ≤ m.factorial := by
      have h1 := Nat.choose_mul_factorial_mul_factorial hμ'
      have h2 : m.choose μ * μ.factorial ≤ m.factorial := by
        calc m.choose μ * μ.factorial ≤ m.choose μ * μ.factorial * (m - μ).factorial :=
              Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
          _ = m.factorial := h1
      exact_mod_cast h2
    have hcpow : ‖c‖ ^ (m - μ) ≤ C ^ m :=
      (pow_le_pow_left₀ (norm_nonneg _) hc _).trans (pow_le_pow_right₀ hC (Nat.sub_le _ _))
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    calc ((m.choose μ : ℕ) : ℝ) * ‖c‖ ^ (m - μ) * ((μ.factorial : ℕ) * ‖binomDelta ℂ h l μ (z + a)‖)
        = (((m.choose μ : ℕ) : ℝ) * (μ.factorial : ℕ)) * ‖c‖ ^ (m - μ) *
            ‖binomDelta ℂ h l μ (z + a)‖ := by ring
      _ ≤ m.factorial * C ^ m * 2 ^ ((⌈R⌉₊ + a + h + 1) * l) := by gcongr
  calc ∑ μ ∈ range (m + 1), _ ≤ ∑ _μ ∈ range (m + 1),
        m.factorial * C ^ m * 2 ^ ((⌈R⌉₊ + a + h + 1) * l) := sum_le_sum hterm
    _ = _ := by simp; ring

namespace Data

variable {N : ℕ} (D : Data N)

/-- **Size of Baker's Chapter 3 auxiliary function on discs.** -/
theorem norm_fG_box3_le {La L h : ℕ} {B P R : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) (p : Idx3 N → ℂ)
    (hp : ∀ i ∈ box3 N La L, ‖p i‖ ≤ P) {T m₀ : ℕ} {m : Fin N → ℕ} (hm : m₀ + ∑ r, m r ≤ T)
    (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖D.fG (box3 N La L) p (F3 ℂ h) lam3 m₀ m z‖ ≤ (box3 N La L).card *
      (P * ((m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1))) * (2 * (L + 1) * B ^ 2) ^ T *
        exp (2 * (N + 1) * (L + 1) * B ^ 2 * R)) := by
  have hB0 : 0 ≤ B := by linarith
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ box3 N La L, ‖p i * D.termG (F3 ℂ h) lam3 i m₀ m z‖ ≤
      P * ((m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1))) * (2 * (L + 1) * B ^ 2) ^ T *
        exp (2 * (N + 1) * (L + 1) * B ^ 2 * R) := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
    have hj : ((0 : ℕ), lam3 i) ∈ box N L := by
      obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
      exact mem_box.mpr ⟨Nat.zero_le _, h1, h2⟩
    have hc : ‖D.c (0, lam3 i)‖ ≤ max ((L : ℝ) * B) 1 := by
      obtain ⟨-, -, h2⟩ := mem_box.mp hi2
      rw [c, norm_mul, Complex.norm_natCast]
      refine le_trans ?_ (le_max_left _ _)
      exact mul_le_mul (by exact_mod_cast h2) hβ₀ (norm_nonneg _) (Nat.cast_nonneg _)
    have hQ := norm_eval_QP_bakerF_le (D.c (0, lam3 i)) z h i.1 (i.2.1 + 1) m₀ hc
      (le_max_right _ _) hz
    have hQ' : ‖(QP (D.c (0, lam3 i)) (F3 ℂ h i) m₀).eval z‖ ≤
        (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
          2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) := by
      refine hQ.trans ?_
      gcongr
      · norm_num
      · obtain ⟨h0, -, -⟩ := mem_box.mp hi2
        omega
    have hP := D.norm_P_le hB hβ hℓ hj m (T := T) (by omega)
    have hW := D.norm_W_le hB hβ hβ₀ hℓ hj
    have hexp : ‖Complex.exp (z * D.W (0, lam3 i))‖ ≤ exp (2 * (N + 1) * (L + 1) * B ^ 2 * R) :=
      (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (by
        rw [norm_mul]
        calc ‖z‖ * ‖D.W (0, lam3 i)‖ ≤ R * (2 * (N + 1) * (L + 1) * B ^ 2) :=
              mul_le_mul hz hW (norm_nonneg _) hR
          _ = _ := by ring))
    rw [termG, norm_mul, norm_mul, norm_mul]
    have hQnn : (0 : ℝ) ≤ (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) := by positivity
    have hPnn : 0 ≤ P := (norm_nonneg _).trans (hp i hi)
    calc ‖p i‖ * (‖(QP (D.c (0, lam3 i)) (F3 ℂ h i) m₀).eval z‖ * ‖D.P (0, lam3 i) m‖ *
          ‖Complex.exp (z * D.W (0, lam3 i))‖)
        ≤ P * (((m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
            2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1))) * (2 * (L + 1) * B ^ 2) ^ T *
            exp (2 * (N + 1) * (L + 1) * B ^ 2 * R)) := by
          gcongr
          exact hp i hi
      _ = _ := by ring
  calc ∑ i ∈ box3 N La L, ‖p i * D.termG (F3 ℂ h) lam3 i m₀ m z‖
      ≤ ∑ _i ∈ box3 N La L, P * ((m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
          2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1))) * (2 * (L + 1) * B ^ 2) ^ T *
          exp (2 * (N + 1) * (L + 1) * B ^ 2 * R) := sum_le_sum hterm
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- **Size of one term** of Baker's Chapter 3 auxiliary function on `|z| ≤ R`. -/
theorem norm_termG_box3_le {La L h : ℕ} {B R : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) {T m₀ : ℕ} {m : Fin N → ℕ}
    (hm : m₀ + ∑ r, m r ≤ T) (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) {i : Idx3 N}
    (hi : i ∈ box3 N La L) :
    ‖D.termG (F3 ℂ h) lam3 i m₀ m z‖ ≤
      (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) * (2 * (L + 1) * B ^ 2) ^ T *
        exp (2 * (N + 1) * (L + 1) * B ^ 2 * R) := by
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
  have hj : ((0 : ℕ), lam3 i) ∈ box N L := by
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact mem_box.mpr ⟨Nat.zero_le _, h1, h2⟩
  have hc : ‖D.c (0, lam3 i)‖ ≤ max ((L : ℝ) * B) 1 := by
    obtain ⟨-, -, h2⟩ := mem_box.mp hi2
    rw [c, norm_mul, Complex.norm_natCast]
    refine le_trans ?_ (le_max_left _ _)
    exact mul_le_mul (by exact_mod_cast h2) hβ₀ (norm_nonneg _) (Nat.cast_nonneg _)
  have hQ := norm_eval_QP_bakerF_le (D.c (0, lam3 i)) z h i.1 (i.2.1 + 1) m₀ hc
    (le_max_right _ _) hz
  have hQ' : ‖(QP (D.c (0, lam3 i)) (F3 ℂ h i) m₀).eval z‖ ≤
      (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) := by
    refine hQ.trans ?_
    gcongr
    · norm_num
    · obtain ⟨h0, -, -⟩ := mem_box.mp hi2
      omega
  have hP := D.norm_P_le hB hβ hℓ hj m (T := T) (by omega)
  have hW := D.norm_W_le hB hβ hβ₀ hℓ hj
  have hexp : ‖Complex.exp (z * D.W (0, lam3 i))‖ ≤ exp (2 * (N + 1) * (L + 1) * B ^ 2 * R) :=
    (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (by
      rw [norm_mul]
      calc ‖z‖ * ‖D.W (0, lam3 i)‖ ≤ R * (2 * (N + 1) * (L + 1) * B ^ 2) :=
            mul_le_mul hz hW (norm_nonneg _) hR
        _ = _ := by ring))
  rw [termG, norm_mul, norm_mul]
  gcongr

/-- **Size of one term, with a given frequency bound** `|W_i| ≤ Wb` (for instance from
`AlgData.norm_W_le_of_logs`, independent of the size of the `β`'s). -/
theorem norm_termG_box3_le_of {La L h : ℕ} {B R Wb : ℝ} (hB : 1 ≤ B) (hβ : ∀ r, ‖D.β r‖ ≤ B)
    (hβ₀ : ‖D.β₀‖ ≤ B) (hℓ : ∀ r, ‖D.ℓ r‖ ≤ B) {T m₀ : ℕ} {m : Fin N → ℕ}
    (hm : m₀ + ∑ r, m r ≤ T) (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) {i : Idx3 N}
    (hi : i ∈ box3 N La L) (hW : ‖D.W (0, lam3 i)‖ ≤ Wb) :
    ‖D.termG (F3 ℂ h) lam3 i m₀ m z‖ ≤
      (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) * (2 * (L + 1) * B ^ 2) ^ T * exp (R * Wb) := by
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨hi1, hi2⟩ := mem_box3.mp hi
  have hj : ((0 : ℕ), lam3 i) ∈ box N L := by
    obtain ⟨-, h1, h2⟩ := mem_box.mp hi2
    exact mem_box.mpr ⟨Nat.zero_le _, h1, h2⟩
  have hc : ‖D.c (0, lam3 i)‖ ≤ max ((L : ℝ) * B) 1 := by
    obtain ⟨-, -, h2⟩ := mem_box.mp hi2
    rw [c, norm_mul, Complex.norm_natCast]
    refine le_trans ?_ (le_max_left _ _)
    exact mul_le_mul (by exact_mod_cast h2) hβ₀ (norm_nonneg _) (Nat.cast_nonneg _)
  have hQ := norm_eval_QP_bakerF_le (D.c (0, lam3 i)) z h i.1 (i.2.1 + 1) m₀ hc
    (le_max_right _ _) hz
  have hQ' : ‖(QP (D.c (0, lam3 i)) (F3 ℂ h i) m₀).eval z‖ ≤
      (m₀ + 1) * m₀.factorial * max ((L : ℝ) * B) 1 ^ m₀ *
        2 ^ ((⌈R⌉₊ + La + h + 1) * (L + 1)) := by
    refine hQ.trans ?_
    gcongr
    · norm_num
    · obtain ⟨h0, -, -⟩ := mem_box.mp hi2
      omega
  have hP := D.norm_P_le hB hβ hℓ hj m (T := T) (by omega)
  have hexp : ‖Complex.exp (z * D.W (0, lam3 i))‖ ≤ exp (R * Wb) :=
    (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr (by
      rw [norm_mul]; exact mul_le_mul hz hW (norm_nonneg _) hR))
  rw [termG, norm_mul, norm_mul]
  gcongr

end Data

end Matveev.Baker
