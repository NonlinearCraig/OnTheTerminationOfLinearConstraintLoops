module

public import Matveev.ApproxSchwarzSharp

/-!
# The Schwarz lemma with approximate zeros at the points `1, …, R₀`

Blueprint C7, the form used in C8. For the consecutive integers `Z = {1, …, R₀}`,

`∏_{r' ≠ r} |r − r'| = (r − 1)! (R₀ − r)! ≥ (R₀ − 1)!/2^{R₀−1}`        (`prod_dist_eq`),

so the sharp bound `g_r = ∏_{r' ≠ r} (2/|r − r'|)^s` is at most `(4^{R₀−1}/(R₀−1)!)^s`
(`hermiteGBound_natPoints_le`), and the approximate Schwarz lemma holds with

`E = ε s R₀ (8R)^{s R₀} / ((R₀ − 1)!)^s`        (`norm_le_of_approx_zeros_nat`).

The factorial cancels the growth of `(8R)^{s R₀}` up to `(8eR/R₀)^{s R₀}`, which is what Baker's
effective argument needs.
-/

@[expose] public section

open Metric Polynomial Finset

namespace Matveev

/-- The distance `|r − r'|` between natural numbers. -/
def natGap (r r' : ℕ) : ℕ := if r' < r then r - r' else r' - r

lemma natGap_cast (r r' : ℕ) : ‖(r : ℂ) - r'‖ = (natGap r r' : ℝ) := by
  have : (r : ℂ) - r' = (((r : ℝ) - r' : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_real, Real.norm_eq_abs, natGap]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h.le)), Nat.cast_sub h.le]
  · have h' : r ≤ r' := Nat.le_of_not_lt h
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast h')), Nat.cast_sub h']
    ring

/-- `∏_{r' ∈ [1, R₀], r' ≠ r} |r − r'| = (r − 1)! (R₀ − r)!`. -/
lemma prod_natGap_eq {R₀ r : ℕ} (hr1 : 1 ≤ r) (hrR : r ≤ R₀) :
    ∏ r' ∈ (Icc 1 R₀).erase r, natGap r r' = (r - 1).factorial * (R₀ - r).factorial := by
  have hsplit : (Icc 1 R₀).erase r = Ico 1 r ∪ Ioc r R₀ := by
    ext x; simp only [mem_erase, mem_Icc, mem_union, mem_Ico, mem_Ioc]; omega
  have hdisj : Disjoint (Ico 1 r) (Ioc r R₀) := by
    rw [disjoint_left]; intro x hx hx'; simp only [mem_Ico, mem_Ioc] at hx hx'; omega
  rw [hsplit, prod_union hdisj]
  have h1 : ∏ x ∈ Ico 1 r, natGap r x = (r - 1).factorial := by
    have e : ∏ x ∈ Ico 1 r, natGap r x = ∏ x ∈ Ico 1 r, (r - x) :=
      prod_congr rfl fun x hx ↦ by
        simp only [mem_Ico] at hx
        simp [natGap, hx.2]
    have hrefl := prod_range_reflect (fun j ↦ j + 1) (r - 1)
    rw [prod_range_add_one_eq_factorial] at hrefl
    rw [e, prod_Ico_eq_prod_range, ← hrefl]
    refine prod_congr rfl fun k hk ↦ ?_
    rw [mem_range] at hk
    omega
  have h2 : ∏ x ∈ Ioc r R₀, natGap r x = (R₀ - r).factorial := by
    have e : ∏ x ∈ Ioc r R₀, natGap r x = ∏ x ∈ Ioc r R₀, (x - r) :=
      prod_congr rfl fun x hx ↦ by
        simp only [mem_Ioc] at hx
        simp [natGap, show ¬ x < r by omega]
    have hI : Ioc r R₀ = Ico (r + 1) (R₀ + 1) := by
      ext x; simp only [mem_Ioc, mem_Ico]; omega
    rw [e, hI, prod_Ico_eq_prod_range, show R₀ + 1 - (r + 1) = R₀ - r by omega,
      ← prod_range_add_one_eq_factorial]
    refine prod_congr rfl fun k _ ↦ ?_
    omega
  rw [h1, h2]

/-- `(R₀ − 1)! ≤ 2^{R₀−1} (r − 1)! (R₀ − r)!`. -/
lemma factorial_le_two_pow_mul {R₀ r : ℕ} (hr1 : 1 ≤ r) (hrR : r ≤ R₀) :
    (R₀ - 1).factorial ≤ 2 ^ (R₀ - 1) * ((r - 1).factorial * (R₀ - r).factorial) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show r - 1 ≤ R₀ - 1 by omega)
  rw [show R₀ - 1 - (r - 1) = R₀ - r by omega] at h
  calc (R₀ - 1).factorial = (R₀ - 1).choose (r - 1) * ((r - 1).factorial * (R₀ - r).factorial) := by
        rw [← h]; ring
    _ ≤ 2 ^ (R₀ - 1) * ((r - 1).factorial * (R₀ - r).factorial) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)

/-- The points `1, …, R₀` as a finite set of complex numbers. -/
noncomputable def natPoints (R₀ : ℕ) : Finset ℂ := (Icc 1 R₀).image fun r : ℕ ↦ (r : ℂ)

lemma card_natPoints (R₀ : ℕ) : (natPoints R₀).card = R₀ := by
  rw [natPoints, card_image_of_injective _ Nat.cast_injective, Nat.card_Icc, Nat.add_sub_cancel]

lemma separated_natPoints' (R₀ : ℕ) : Separated (natPoints R₀) := by
  intro a ha b hb hab
  obtain ⟨r₁, -, rfl⟩ := mem_image.mp ha
  obtain ⟨r₂, -, rfl⟩ := mem_image.mp hb
  have hne : (r₁ : ℤ) - r₂ ≠ 0 := by
    intro h; apply hab; congr 1; omega
  have : ((r₁ : ℂ) - r₂) = (((r₁ : ℤ) - r₂ : ℤ) : ℂ) := by push_cast; ring
  rw [this, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hne

/-- **The sharp bound at consecutive integers**: `g_r ≤ (4^{R₀−1}/(R₀−1)!)^s`. -/
lemma hermiteGBound_natPoints_le (R₀ s : ℕ) {a : ℂ} (ha : a ∈ natPoints R₀) :
    hermiteGBound (natPoints R₀) s a ≤ ((4 : ℝ) ^ (R₀ - 1) / (R₀ - 1).factorial) ^ s := by
  classical
  obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
  rw [mem_Icc] at hr
  have herase : (natPoints R₀).erase (r : ℂ) = ((Icc 1 R₀).erase r).image fun r : ℕ ↦ (r : ℂ) := by
    rw [natPoints, image_erase Nat.cast_injective]
  rw [hermiteGBound, herase, prod_image fun x _ y _ h ↦ Nat.cast_injective h, prod_pow]
  refine pow_le_pow_left₀ (prod_nonneg fun _ _ ↦ by positivity) ?_ _
  simp only [natGap_cast]
  rw [prod_div_distrib, prod_const, card_erase_of_mem (by simp; omega), Nat.card_Icc,
    Nat.add_sub_cancel, ← Nat.cast_prod, prod_natGap_eq hr.1 hr.2]
  have hfac := factorial_le_two_pow_mul hr.1 hr.2
  have hpos : (0 : ℝ) < ((r - 1).factorial * (R₀ - r).factorial : ℕ) := by positivity
  have hfac' : ((R₀ - 1).factorial : ℝ) ≤
      2 ^ (R₀ - 1) * ((r - 1).factorial * (R₀ - r).factorial : ℕ) := by
    exact_mod_cast hfac
  rw [div_le_div_iff₀ hpos (by positivity)]
  calc (2 : ℝ) ^ (R₀ - 1) * ((R₀ - 1).factorial : ℝ)
      ≤ 2 ^ (R₀ - 1) * (2 ^ (R₀ - 1) * ((r - 1).factorial * (R₀ - r).factorial : ℕ)) := by gcongr
    _ = (4 : ℝ) ^ (R₀ - 1) * ((r - 1).factorial * (R₀ - r).factorial : ℕ) := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

/-- **The Schwarz lemma with approximate zeros at `1, …, R₀`.** With
`E = ε s R₀ (8R)^{s R₀}/((R₀−1)!)^s`, for `|w| ≤ ρ`, `R₀ ≤ ρ`, `3ρ < R`, `R ≥ 1`:
`|f(w)| ≤ (M + E)(2ρ/(R − ρ))^{R₀ s} + E`. -/
theorem norm_le_of_approx_zeros_nat {f : ℂ → ℂ} (hf : Differentiable ℂ f) {R₀ s : ℕ}
    (hR₀ : 1 ≤ R₀) {ε ρ R M : ℝ} (hε : 0 ≤ ε) (hρ : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ)
    (hρR : 3 * ρ < R) (hR : 1 ≤ R) (hM : 1 ≤ M)
    (hsmall : ∀ r : ℕ, 1 ≤ r → r ≤ R₀ → ∀ m < s, ‖iteratedDeriv m f r‖ ≤ ε)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R, ‖f z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖f w‖ ≤ (M + ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s) *
        (2 * ρ / (R - ρ)) ^ (R₀ * s) +
      ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s := by
  set Z := natPoints R₀
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hZ : ∀ a ∈ Z, ‖a‖ ≤ ρ := fun a ha ↦ by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
    rw [mem_Icc] at hr
    rw [Complex.norm_natCast]; exact (Nat.cast_le.mpr hr.2).trans hR₀ρ
  have hsm : ∀ a ∈ Z, ∀ m < s, ‖iteratedDeriv m f a‖ ≤ ε := fun a ha m hm ↦ by
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ha
    rw [mem_Icc] at hr
    exact hsmall r hr.1 hr.2 m hm
  have h := norm_le_of_approx_zeros_of hf (separated_natPoints' R₀) hε hρ hρR hR hM hZ
    (hermiteGBound Z s) (fun a _ ↦ hermiteGBound_nonneg Z s a)
    (fun a ha z hz ↦ norm_hermiteG_le_sharp (separated_natPoints' R₀) ha hz) hsm hbound hw
  rw [card_natPoints] at h
  -- compare the two error terms
  set E₁ := ε * s * (8 * R) ^ s * (2 * R) ^ (s * (R₀ - 1)) * ∑ a ∈ Z, hermiteGBound Z s a
  set E₂ := ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s
  have hfact : (0 : ℝ) < ((R₀ - 1).factorial : ℝ) ^ s := by positivity
  have hsum : ∑ a ∈ Z, hermiteGBound Z s a ≤
      R₀ * ((4 : ℝ) ^ (R₀ - 1) / (R₀ - 1).factorial) ^ s := by
    calc ∑ a ∈ Z, hermiteGBound Z s a ≤ ∑ _a ∈ Z, ((4 : ℝ) ^ (R₀ - 1) / (R₀ - 1).factorial) ^ s :=
          sum_le_sum fun a ha ↦ hermiteGBound_natPoints_le R₀ s ha
      _ = _ := by rw [sum_const, card_natPoints, nsmul_eq_mul]
  have hE : E₁ ≤ E₂ := by
    have hpre : 0 ≤ ε * s * (8 * R) ^ s * (2 * R) ^ (s * (R₀ - 1)) := by positivity
    calc E₁ ≤ ε * s * (8 * R) ^ s * (2 * R) ^ (s * (R₀ - 1)) *
          (R₀ * ((4 : ℝ) ^ (R₀ - 1) / (R₀ - 1).factorial) ^ s) :=
          mul_le_mul_of_nonneg_left hsum hpre
      _ = E₂ := by
          have e1 : (8 * R) ^ s * (2 * R) ^ (s * (R₀ - 1)) * ((4 : ℝ) ^ (R₀ - 1)) ^ s =
              (8 * R) ^ (s * R₀) := by
            obtain ⟨n, hn⟩ : ∃ n, R₀ = n + 1 := ⟨R₀ - 1, by omega⟩
            rw [hn, Nat.add_sub_cancel, ← pow_mul, mul_comm n s, mul_assoc, ← mul_pow,
              show (2 * R * 4 : ℝ) = 8 * R by ring, ← pow_add, Nat.mul_succ, add_comm]
          rw [div_pow,
            show E₂ = ε * s * R₀ * (8 * R) ^ (s * R₀) / ((R₀ - 1).factorial) ^ s from rfl,
            ← e1]
          field_simp
  have hq : 0 ≤ (2 * ρ / (R - ρ)) ^ (R₀ * s) := pow_nonneg (div_nonneg (by linarith)
    (by linarith)) _
  calc ‖f w‖ ≤ (M + E₁) * (2 * ρ / (R - ρ)) ^ (R₀ * s) + E₁ := h
    _ ≤ (M + E₂) * (2 * ρ / (R - ρ)) ^ (R₀ * s) + E₂ := by gcongr

end Matveev
