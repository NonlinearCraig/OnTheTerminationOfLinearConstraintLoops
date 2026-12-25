module

public import Matveev.AuxHyp

/-!
# Bounds on the exponents ([M] (10.2), (10.3), §§15, 17)

Blueprint M6c4e, item 4. Under `AuxSetup.Hyp`, for `λ = 2^{−s}(l − v₀)`:
* `|λ_j| ≤ L/a_j` (`abs_lam_le`);
* `|χ̃_j(λ)ℓ_j/b_{j₀}| ≤ L(1 + B)`, so `|β(λ)| ≤ (n − 1)L(1 + B)` (`norm_beta_le`): the `x` of
  `binom_jet`;
* `|β(λ) + v_s·ℓ| ≤ 2^{−s}L/η + (L/a_{j₀})|Λ|` (`norm_expo_le`): the exponents of
  `f_s = e^{ζ v_s·ℓ}Ψ_s`, which give the factor `e^{η^{−1}2^{−s}L|ζ|}` on the circle;
* `|v_s·ℓ| ≤ 2^{−s}L/η` and `|λ·ℓ| ≤ 2·2^{−s}L/η`.
-/

@[expose] public section

open Real Finset

namespace Matveev

namespace AuxSetup

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : AuxSetup K ι} {a : ι → ℝ}

lemma dot_smul (A : AuxSetup K ι) (c : ℝ) (t : ι → ℝ) : A.dot (c • t) = c * A.dot t := by
  unfold dot; rw [mul_sum]; refine sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring

lemma dot_add (A : AuxSetup K ι) (t t' : ι → ℝ) : A.dot (t + t') = A.dot t + A.dot t' := by
  unfold dot; rw [← sum_add_distrib]; refine sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.add_apply]; push_cast; ring

lemma dot_sub (A : AuxSetup K ι) (t t' : ι → ℝ) : A.dot (t - t') = A.dot t - A.dot t' := by
  unfold dot; rw [← sum_sub_distrib]; refine sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.sub_apply]; push_cast; ring

lemma two_pow_inv_le (s : ℕ) : ((2 : ℝ) ^ s)⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

lemma one_le_abs_b (A : AuxSetup K ι) : (1 : ℝ) ≤ |(A.b A.j₀ : ℝ)| := by
  have h : (1 : ℤ) ≤ |A.b A.j₀| := Int.one_le_abs A.hb
  exact_mod_cast h

/-- `|λ_j| ≤ L/a_j`. -/
lemma Hyp.abs_lam_le (hA : A.Hyp a) (s : ℕ) (u : {l // l ∈ A.L₀}) (j : ι) :
    |A.lam s u j| ≤ A.P.L / a j := by
  have h2 := two_pow_inv_le s
  have h20 : 0 ≤ ((2 : ℝ) ^ s)⁻¹ := by positivity
  have hl := hA.hbox u.1 u.2 j
  have hv := hA.hbox A.v₀ hA.hv₀ j
  have e : A.lam s u j = ((2 : ℝ) ^ s)⁻¹ * (u.1 j - A.v₀ j) := by
    unfold lam; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have ha := hA.ha j
  rw [e, abs_mul, abs_of_nonneg h20]
  have hs : |u.1 j - A.v₀ j| ≤ A.P.L / a j := by
    calc |u.1 j - A.v₀ j| ≤ |u.1 j| + |A.v₀ j| := abs_sub _ _
      _ ≤ A.P.L / (2 * a j) + A.P.L / (2 * a j) := add_le_add hl hv
      _ = A.P.L / a j := by field_simp; ring
  have h0 : 0 ≤ |u.1 j - A.v₀ j| := abs_nonneg _
  nlinarith

/-- `|χ̃_j(λ)ℓ_j/b_{j₀}| ≤ L(1 + B)`. -/
lemma Hyp.norm_chi_le (hA : A.Hyp a) (s : ℕ) (u : {l // l ∈ A.L₀}) (j : ι) :
    ‖((A.chiT (A.lam s u) j : ℝ) : ℂ) * A.ℓ j / A.b A.j₀‖ ≤ A.P.L * (1 + A.P.B) := by
  have hb1 := A.one_le_abs_b
  have ha := hA.ha j
  have ha0 := hA.ha A.j₀
  have hlj := hA.abs_lam_le s u j
  have hl0 := hA.abs_lam_le s u A.j₀
  have hbB := hA.hbB j
  have hℓ := hA.haℓ j
  have hL : 0 ≤ A.P.L := A.hP.L_nonneg
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast]
  rw [div_le_iff₀ (by linarith)]
  have hchi : |A.chiT (A.lam s u) j| ≤
      |(A.b A.j₀ : ℝ)| * |A.lam s u j| + |(A.b j : ℝ)| * |A.lam s u A.j₀| := by
    unfold chiT
    calc |(A.b A.j₀ : ℝ) * A.lam s u j - A.b j * A.lam s u A.j₀|
        ≤ |(A.b A.j₀ : ℝ) * A.lam s u j| + |(A.b j : ℝ) * A.lam s u A.j₀| := abs_sub _ _
      _ = _ := by rw [abs_mul, abs_mul]
  -- `|λ_j|a_j ≤ L` and `|b_j|a_j|λ_{j₀}| ≤ BL`
  have h1 : |A.lam s u j| * a j ≤ A.P.L := by
    rw [le_div_iff₀ ha] at hlj; exact hlj
  have h2 : |(A.b j : ℝ)| * a j * |A.lam s u A.j₀| ≤ A.P.B * A.P.L := by
    have h3 : |A.lam s u A.j₀| * a A.j₀ ≤ A.P.L := by
      rw [le_div_iff₀ ha0] at hl0; exact hl0
    calc |(A.b j : ℝ)| * a j * |A.lam s u A.j₀| ≤ A.P.B * a A.j₀ * |A.lam s u A.j₀| :=
          mul_le_mul_of_nonneg_right hbB (abs_nonneg _)
      _ = A.P.B * (|A.lam s u A.j₀| * a A.j₀) := by ring
      _ ≤ A.P.B * A.P.L := mul_le_mul_of_nonneg_left h3 (by linarith [A.hP.hB])
  have hchi0 : 0 ≤ |A.chiT (A.lam s u) j| := abs_nonneg _
  calc |A.chiT (A.lam s u) j| * ‖A.ℓ j‖ ≤ |A.chiT (A.lam s u) j| * a j :=
        mul_le_mul_of_nonneg_left hℓ hchi0
    _ ≤ (|(A.b A.j₀ : ℝ)| * |A.lam s u j| + |(A.b j : ℝ)| * |A.lam s u A.j₀|) * a j :=
        mul_le_mul_of_nonneg_right hchi ha.le
    _ = |(A.b A.j₀ : ℝ)| * (|A.lam s u j| * a j) + |(A.b j : ℝ)| * a j * |A.lam s u A.j₀| := by
        ring
    _ ≤ |(A.b A.j₀ : ℝ)| * A.P.L + A.P.B * A.P.L := by
        have := mul_le_mul_of_nonneg_left h1 (abs_nonneg ((A.b A.j₀ : ℝ)))
        linarith
    _ ≤ A.P.L * (1 + A.P.B) * |(A.b A.j₀ : ℝ)| := by
        have hBL : 0 ≤ A.P.B * A.P.L := by have := A.hP.hB; positivity
        nlinarith

/-- `|β(λ)| ≤ (n − 1)L(1 + B)`. -/
theorem Hyp.norm_beta_le (hA : A.Hyp a) (s : ℕ) (u : {l // l ∈ A.L₀}) :
    ‖A.beta (A.lam s u)‖ ≤ ((A.P.n : ℝ) - 1) * (A.P.L * (1 + A.P.B)) := by
  rw [beta_eq]
  refine (norm_sum_le _ _).trans ?_
  have hcard : (Fintype.card A.Jdx : ℝ) = (A.P.n : ℝ) - 1 := by
    rw [Fintype.card_coe, card_erase_of_mem (mem_univ _), card_univ, hA.hn]
    have : 1 ≤ Fintype.card ι := by have := A.hP.hn; rw [hA.hn] at this; omega
    push_cast [this]; ring
  calc ∑ j : A.Jdx, ‖((A.chiT (A.lam s u) j : ℝ) : ℂ) * A.ℓ j / A.b A.j₀‖
      ≤ ∑ _j : A.Jdx, A.P.L * (1 + A.P.B) := sum_le_sum fun j _ ↦ hA.norm_chi_le s u j
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, hcard]

/-- `|2^{−s}l·ℓ| ≤ 2^{−s}L/η`. -/
lemma Hyp.norm_dot_l_le (hA : A.Hyp a) (s : ℕ) (u : {l // l ∈ A.L₀}) :
    ‖A.dot (((2 : ℝ) ^ s)⁻¹ • u.1)‖ ≤ ((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta) := by
  rw [dot_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (hA.hW0 u.1 u.2) (by positivity)

/-- `|v_s·ℓ| ≤ 2^{−s}L/η`. -/
lemma Hyp.norm_dot_vs_le (hA : A.Hyp a) (s : ℕ) :
    ‖A.dot (A.vs s)‖ ≤ ((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta) :=
  hA.norm_dot_l_le s ⟨A.v₀, hA.hv₀⟩

/-- `|λ·ℓ| ≤ 2·2^{−s}L/η`. -/
lemma Hyp.norm_dot_lam_le (hA : A.Hyp a) (s : ℕ) (u : {l // l ∈ A.L₀}) :
    ‖A.dot (A.lam s u)‖ ≤ 2 * (((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta)) := by
  have e : A.dot (A.lam s u) = A.dot (((2 : ℝ) ^ s)⁻¹ • u.1) - A.dot (A.vs s) := by
    unfold lam vs; rw [dot_sub]
  rw [e, two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hA.norm_dot_l_le s u) (hA.norm_dot_vs_le s))

/-- **The exponents of `f_s`**: `|β(λ) + v_s·ℓ| ≤ 2^{−s}L/η + (L/a_{j₀})|Λ|`. -/
theorem Hyp.norm_expo_le (hA : A.Hyp a) (s : ℕ) (u : {l // l ∈ A.L₀}) :
    ‖A.beta (A.lam s u) + A.dot (A.vs s)‖ ≤
      ((2 : ℝ) ^ s)⁻¹ * (A.P.L / A.P.eta) + A.P.L / a A.j₀ * ‖A.Lam‖ := by
  have e : A.beta (A.lam s u) + A.dot (A.vs s) =
      A.dot (((2 : ℝ) ^ s)⁻¹ • u.1) - (A.lam s u A.j₀ : ℂ) * A.Lam / A.b A.j₀ := by
    have h1 : A.dot (A.lam s u) = A.dot (((2 : ℝ) ^ s)⁻¹ • u.1) - A.dot (A.vs s) := by
      unfold lam vs; rw [dot_sub]
    simp only [beta, beta.j₀]
    rw [h1]; ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add (hA.norm_dot_l_le s u) ?_)
  have hb1 := A.one_le_abs_b
  have hl0 := hA.abs_lam_le s u A.j₀
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_intCast,
    div_le_iff₀ (by linarith)]
  have hΛ := norm_nonneg A.Lam
  have hL : 0 ≤ A.P.L / a A.j₀ * ‖A.Lam‖ := by
    have := A.hP.L_nonneg; have := hA.ha A.j₀; positivity
  calc |A.lam s u A.j₀| * ‖A.Lam‖ ≤ A.P.L / a A.j₀ * ‖A.Lam‖ :=
        mul_le_mul_of_nonneg_right hl0 hΛ
    _ ≤ A.P.L / a A.j₀ * ‖A.Lam‖ * |(A.b A.j₀ : ℝ)| := le_mul_of_one_le_right hL hb1

end AuxSetup

end Matveev
