module

public import Matveev.ApproxSchwarz

/-!
# The Schwarz lemma with approximate zeros, sharp form

Blueprint C7, sharpened for C8. In `ApproxSchwarz.lean` the factor `1/Π_a` was bounded near `a`
by `2^{s(|Z|−1)}`, using only `|z − b| ≥ ½`. That loses a factor of size `R^{s|Z|}`, which for
Baker's parameters costs a `log log B` in the final exponent. Here we keep the distances:

* `norm_hermiteG_le_sharp`: for `|z − a| ≤ ½`, `|1/Π_a(z)| ≤ g_a := ∏_{b ≠ a} (2/|a − b|)^s`
  (since `|z − b| ≥ |a − b|/2` for `1`-separated points);
* `norm_hermite_le_of`: if `|1/Π_a| ≤ g_a` near each `a`, then on `|z| ≤ R`
  `|T(z)| ≤ ε s (8R)^s (2R)^{s(|Z|−1)} Σ_a g_a`;
* `norm_le_of_approx_zeros_of`: the approximate Schwarz lemma with this `E`.

For consecutive integer points the product `∏_{b≠a} |a − b|` is a product of factorials, which
cancels the growth (`ApproxSchwarzNat.lean`).
-/

@[expose] public section

open Metric Polynomial Finset

namespace Matveev

variable {f : ℂ → ℂ} {Z : Finset ℂ} {s : ℕ}

/-- The sharp bound `g_a = ∏_{b ∈ Z, b ≠ a} (2/|a − b|)^s` for `|1/Π_a|` near `a`. -/
noncomputable def hermiteGBound (Z : Finset ℂ) (s : ℕ) (a : ℂ) : ℝ :=
  ∏ b ∈ Z.erase a, (2 / ‖a - b‖) ^ s

lemma hermiteGBound_nonneg (Z : Finset ℂ) (s : ℕ) (a : ℂ) : 0 ≤ hermiteGBound Z s a :=
  prod_nonneg fun _ _ ↦ by positivity

/-- **Sharp bound for `G_a`.** For `|z − a| ≤ ½`, `|G_a(z)| ≤ ∏_{b ≠ a} (2/|a − b|)^s`. -/
lemma norm_hermiteG_le_sharp (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) {z : ℂ}
    (hz : ‖z - a‖ ≤ 1 / 2) : ‖hermiteG Z s a z‖ ≤ hermiteGBound Z s a := by
  have hab : ∀ b ∈ Z.erase a, 1 ≤ ‖a - b‖ := fun b hb ↦ by
    obtain ⟨hba, hbZ⟩ := mem_erase.mp hb
    exact hsep a ha b hbZ (Ne.symm hba)
  have hb : ∀ b ∈ Z.erase a, (‖a - b‖ / 2) ^ s ≤ ‖((X - C b) ^ s).eval z‖ := fun b hb' ↦ by
    rw [eval_pow, eval_sub, eval_X, eval_C, norm_pow]
    refine pow_le_pow_left₀ (by have := hab b hb'; positivity) ?_ _
    have h1 := hab b hb'
    have h2 := norm_sub_le_norm_sub_add_norm_sub a z b
    rw [norm_sub_rev a z] at h2
    linarith
  have hpos : 0 < ∏ b ∈ Z.erase a, (‖a - b‖ / 2) ^ s :=
    prod_pos fun b hb' ↦ by have := hab b hb'; positivity
  have hprod : ∏ b ∈ Z.erase a, (‖a - b‖ / 2) ^ s ≤ ‖(hermitePi Z s a).eval z‖ := by
    rw [hermitePi, eval_prod, norm_prod]
    exact prod_le_prod₀ (fun b hb' ↦ by have := hab b hb'; positivity) hb
  rw [hermiteG, norm_inv]
  calc ‖(hermitePi Z s a).eval z‖⁻¹ ≤ (∏ b ∈ Z.erase a, (‖a - b‖ / 2) ^ s)⁻¹ :=
        inv_anti₀ hpos hprod
    _ = hermiteGBound Z s a := by
        rw [hermiteGBound, ← prod_inv_distrib]
        refine prod_congr rfl fun b _ ↦ ?_
        rw [← inv_pow, inv_div]

/-- Cauchy's estimate for `G_a` at `a`, from any bound `Gm` on the disc `|z − a| ≤ ½`. -/
lemma norm_iteratedDeriv_hermiteG_le_of (hsep : Separated Z) {a : ℂ} (ha : a ∈ Z) {Gm : ℝ}
    (hG : ∀ z, ‖z - a‖ ≤ 1 / 2 → ‖hermiteG Z s a z‖ ≤ Gm) (j : ℕ) :
    ‖iteratedDeriv j (hermiteG Z s a) a‖ ≤ j.factorial * Gm * 2 ^ j := by
  have hdiff : DifferentiableOn ℂ (hermiteG Z s a) (closure (ball a (1 / 2))) := by
    rw [closure_ball a (by norm_num)]
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    exact (analyticAt_hermiteG s hsep ha (by linarith)).differentiableAt.differentiableWithinAt
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j
    (by norm_num : (0 : ℝ) < 1 / 2) hdiff.diffContOnCl fun z hz ↦ hG z (by
      rw [mem_sphere, dist_eq_norm] at hz; rw [hz])
  refine h.trans (le_of_eq ?_)
  rw [one_div, inv_pow, div_inv_eq_mul]

/-- The Taylor coefficients of `f · G_a` at `a`, from a Cauchy bound for `G_a`. -/
lemma norm_coeff_hermiteT_le_of (hf : Differentiable ℂ f) (hsep : Separated Z) {a : ℂ}
    (ha : a ∈ Z) {ε Gm : ℝ} (hε : 0 ≤ ε) (hGm : 0 ≤ Gm)
    (hGd : ∀ j, ‖iteratedDeriv j (hermiteG Z s a) a‖ ≤ j.factorial * Gm * 2 ^ j)
    (hsmall : ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε) {n : ℕ} (hn : n < s) :
    ‖iteratedDeriv n (fun z ↦ f z * hermiteG Z s a z) a / n.factorial‖ ≤ ε * Gm * 4 ^ n := by
  have hG : AnalyticAt ℂ (hermiteG Z s a) a := analyticAt_hermiteG s hsep ha (by simp)
  rw [iteratedDeriv_fun_mul (hf.analyticAt a).contDiffAt hG.contDiffAt, norm_div,
    Complex.norm_natCast]
  have hn0 : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_le_iff₀ hn0]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ i ∈ range (n + 1), ‖(n.choose i : ℂ) * iteratedDeriv i f a *
      iteratedDeriv (n - i) (hermiteG Z s a) a‖ ≤ ε * Gm * 2 ^ n * n.factorial := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have h1 := hsmall i (by omega)
    have h2 := hGd (n - i)
    have h3 : ((n.choose i : ℕ) : ℝ) * ((n - i).factorial : ℕ) ≤ n.factorial := by
      have := Nat.choose_mul_factorial_mul_factorial hi'
      have h4 : n.choose i * (n - i).factorial ≤ n.factorial := by
        calc n.choose i * (n - i).factorial ≤ n.choose i * i.factorial * (n - i).factorial := by
              gcongr; exact Nat.le_mul_of_pos_right _ i.factorial_pos
          _ = n.factorial := this
      exact_mod_cast h4
    have h5 : (2 : ℝ) ^ (n - i) ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n i)
    calc ((n.choose i : ℕ) : ℝ) * ‖iteratedDeriv i f a‖ *
          ‖iteratedDeriv (n - i) (hermiteG Z s a) a‖
        ≤ ((n.choose i : ℕ) : ℝ) * ε * (((n - i).factorial : ℕ) * Gm * 2 ^ (n - i)) := by
          gcongr
      _ = ε * Gm * 2 ^ (n - i) * (((n.choose i : ℕ) : ℝ) * ((n - i).factorial : ℕ)) := by ring
      _ ≤ ε * Gm * 2 ^ n * n.factorial := by gcongr
  calc ∑ i ∈ range (n + 1), _ ≤ ∑ _i ∈ range (n + 1), ε * Gm * 2 ^ n * n.factorial :=
        sum_le_sum hterm
    _ = (n + 1) * (ε * Gm * 2 ^ n * n.factorial) := by simp
    _ ≤ 2 ^ n * (ε * Gm * 2 ^ n * n.factorial) := by
        gcongr
        exact_mod_cast Nat.lt_two_pow_self
    _ = ε * Gm * 4 ^ n * n.factorial := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

/-- **Size of the interpolant, sharp form.** If `|G_a| ≤ g_a` on `|z − a| ≤ ½` for each `a ∈ Z`,
then on `|z| ≤ R`: `|T(z)| ≤ ε s (8R)^s (2R)^{s(|Z|−1)} Σ_a g_a`. -/
theorem norm_hermite_le_of (hf : Differentiable ℂ f) (hsep : Separated Z) {ε R : ℝ}
    (hε : 0 ≤ ε) (hR : 1 ≤ R) (hZ : ∀ a ∈ Z, ‖a‖ ≤ R) (g : ℂ → ℝ) (hg0 : ∀ a ∈ Z, 0 ≤ g a)
    (hg : ∀ a ∈ Z, ∀ z, ‖z - a‖ ≤ 1 / 2 → ‖hermiteG Z s a z‖ ≤ g a)
    (hsmall : ∀ a ∈ Z, ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(hermite f Z s).eval z‖ ≤
      ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * ∑ a ∈ Z, g a := by
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hzb : ∀ b ∈ Z, ‖z - b‖ ≤ 2 * R := fun b hb ↦
    (norm_sub_le z b).trans (by linarith [hZ b hb])
  have hterm : ∀ a ∈ Z, ‖(hermitePi Z s a).eval z * (hermiteT f Z s a).eval (z - a)‖ ≤
      ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * g a := by
    intro a ha
    have hPi : ‖(hermitePi Z s a).eval z‖ ≤ (2 * R) ^ (s * (Z.card - 1)) := by
      rw [hermitePi, eval_prod, norm_prod]
      calc ∏ b ∈ Z.erase a, ‖((X - C b) ^ s).eval z‖ ≤ ∏ _b ∈ Z.erase a, (2 * R) ^ s :=
            prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun b hb ↦ by
              rw [eval_pow, eval_sub, eval_X, eval_C, norm_pow]
              exact pow_le_pow_left₀ (norm_nonneg _) (hzb b (mem_of_mem_erase hb)) _
        _ = (2 * R) ^ (s * (Z.card - 1)) := by
            rw [prod_const, card_erase_of_mem ha, ← pow_mul]
    have hGd := norm_iteratedDeriv_hermiteG_le_of hsep ha (hg a ha)
    have ht : ‖(hermiteT f Z s a).eval (z - a)‖ ≤ s * (ε * g a * (8 * R) ^ s) := by
      rw [hermiteT, taylorPoly, eval_finsetSum]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ n ∈ range s, ‖(C (iteratedDeriv n (fun z ↦ f z * hermiteG Z s a z) a /
            n.factorial) * X ^ n).eval (z - a)‖
          ≤ ∑ _n ∈ range s, ε * g a * (8 * R) ^ s := sum_le_sum fun n hn ↦ by
            have hn' := mem_range.mp hn
            rw [eval_mul, eval_C, eval_pow, eval_X, norm_mul, norm_pow]
            have h1 := norm_coeff_hermiteT_le_of hf hsep ha hε (hg0 a ha) hGd (hsmall a ha) hn'
            have h2 : ‖z - a‖ ^ n ≤ (2 * R) ^ n := pow_le_pow_left₀ (norm_nonneg _) (hzb a ha) _
            have hεg : 0 ≤ ε * g a := mul_nonneg hε (hg0 a ha)
            calc _ ≤ ε * g a * 4 ^ n * (2 * R) ^ n := by gcongr
              _ = ε * g a * (8 * R) ^ n := by
                  rw [show (8 : ℝ) * R = 4 * (2 * R) by ring, mul_pow (4 : ℝ) (2 * R)]; ring
              _ ≤ ε * g a * (8 * R) ^ s :=
                  mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hn'.le) hεg
        _ = s * (ε * g a * (8 * R) ^ s) := by simp
    rw [norm_mul]
    calc ‖(hermitePi Z s a).eval z‖ * ‖(hermiteT f Z s a).eval (z - a)‖
        ≤ (2 * R) ^ (s * (Z.card - 1)) * (s * (ε * g a * (8 * R) ^ s)) :=
          mul_le_mul hPi ht (norm_nonneg _) (by positivity)
      _ = ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * g a := by ring
  rw [hermite, eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ Z, ‖(hermitePi Z s a * (hermiteT f Z s a).comp (X - C a)).eval z‖
      ≤ ∑ a ∈ Z, ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * g a :=
        sum_le_sum fun a ha ↦ by simpa [eval_mul, eval_comp] using hterm a ha
    _ = _ := by rw [mul_sum]

/-- **The Schwarz lemma with approximate zeros, sharp form.** As `norm_le_of_approx_zeros`, with
`E = ε s (8R)^s (2R)^{s(|Z|−1)} Σ_a g_a` for any bounds `g_a` of `|1/Π_a|` near `a`. -/
theorem norm_le_of_approx_zeros_of {f : ℂ → ℂ} (hf : Differentiable ℂ f) {Z : Finset ℂ}
    (hsep : Separated Z) {s : ℕ} {ε ρ R M : ℝ} (hε : 0 ≤ ε) (hρ : 0 < ρ) (hρR : 3 * ρ < R)
    (hR : 1 ≤ R) (hM : 1 ≤ M) (hZ : ∀ a ∈ Z, ‖a‖ ≤ ρ) (g : ℂ → ℝ) (hg0 : ∀ a ∈ Z, 0 ≤ g a)
    (hg : ∀ a ∈ Z, ∀ z, ‖z - a‖ ≤ 1 / 2 → ‖hermiteG Z s a z‖ ≤ g a)
    (hsmall : ∀ a ∈ Z, ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖f w‖ ≤ (M + ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * ∑ a ∈ Z, g a) *
        (2 * ρ / (R - ρ)) ^ (Z.card * s) +
      ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * ∑ a ∈ Z, g a := by
  set E := ε * s * (8 * R) ^ s * (2 * R) ^ (s * (Z.card - 1)) * ∑ a ∈ Z, g a with hE
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hE0 : 0 ≤ E := mul_nonneg (by positivity) (sum_nonneg hg0)
  have hZR : ∀ a ∈ Z, ‖a‖ ≤ R := fun a ha ↦ (hZ a ha).trans (by linarith)
  have hT : ∀ z : ℂ, ‖z‖ ≤ R → ‖(hermite f Z s).eval z‖ ≤ E := fun z hz ↦
    norm_hermite_le_of hf hsep hε hR hZR g hg0 hg hsmall hz
  set g' : ℂ → ℂ := fun z ↦ f z - (hermite f Z s).eval z
  have hg' : Differentiable ℂ g' := hf.sub (hermite f Z s).differentiable
  have hgw := norm_le_of_zeros' (f := g') (c := 0) (w := w) hρ hρR (by linarith : 1 ≤ M + E)
    (fun z _ ↦ hg'.analyticAt z)
    (fun z hz ↦ by
      have hz' : ‖z‖ ≤ R := by simpa using hz
      exact (norm_sub_le _ _).trans (add_le_add (hbound z hz) (hT z hz')))
    (by simpa using hw) Z (fun a ha ↦ by simpa using hZ a ha) (fun _ ↦ s)
    (fun a ha ↦ natCast_le_analyticOrderAt_of_iteratedDeriv' hg'
      fun m hm ↦ iteratedDeriv_sub_hermite_eq_zero s hf hsep ha hm)
  rw [sum_const, smul_eq_mul] at hgw
  have hfw : f w = g' w + (hermite f Z s).eval w := by simp [g']
  rw [hfw]
  exact (norm_add_le _ _).trans (add_le_add hgw (hT w (hw.trans (by linarith))))

end Matveev
