module

public import Matveev.Lemma161
public import Matveev.SmallCircleIneq

/-!
# [M] Lemma 16.1 (16.3): the ratio `P(z)/P(ξ)` on the small circles

Blueprint `docs/blueprint/small-circle.md`. Proves the formerly cited `lemma161_small_circle`:
for the progression `c_k = (k − (X−1)/2)δ`, real `z ∉ {c_k}`, `d = min_k |z − c_k|`,
`r = ½ min(δ, d)` and `|ξ − c_k| = r`,
`|P(z)| ≤ (2e z₀/(δX))^X |P(ξ)|`, `z₀ = max(|z|, ½δX)`.

* `lo_le_norm_apPc`: `|P(ξ)| ≥ r δ^{X−1} lo(a, b, r/δ)` with `a ≤ b` the numbers of nodes on the
  two sides of `c_k`. Only the real part of `ξ` is used; the nodes at the same distance on both
  sides are paired: `|τ + m||τ − m| = m² − τ²`.
* `norm_apPc_le_near`: `|P(z)| ≤ d δ^{X−1} ∏_{m<X−1}(m + 1 + d/δ)` with `d = |z − c_{j₀}|`.
* `norm_apPc_le_pow`: `|P(z)| ≤ z₀^X` (from (16.2)'s first step).
* Then `d < δ` uses `F_le` and `d ≥ δ` uses `G_le` (`Matveev/SmallCircleIneq.lean`); the one
  exception `X = 2`, `k ∈ {0,1}` of `F_le` is checked by hand.
-/

@[expose] public section

open Finset Real

namespace Matveev

namespace SmallCircle

/-- Split a product over `range X` at `k`, reflecting the part below `k`. -/
lemma prod_range_split {M : Type*} [CommMonoid M] (f : ℕ → M) {X k : ℕ} (hk : k < X) :
    ∏ j ∈ range X, f j =
      (∏ m ∈ range k, f (k - 1 - m)) * f k * ∏ m ∈ range (X - 1 - k), f (k + 1 + m) := by
  rw [← prod_range_mul_prod_Ico f (show k + 1 ≤ X by omega), prod_range_succ,
    ← prod_range_reflect f k, prod_Ico_eq_prod_range, show X - (k + 1) = X - 1 - k by omega]

lemma apPt_sub (X : ℕ) (δ : ℝ) (i j : ℕ) :
    apPt X δ i - apPt X δ j = ((i : ℝ) - j) * δ := by unfold apPt; ring

/-- The paired product, `δ = 1`: `∏_{m<p}|τ+m+1| ∏_{m<q}|τ−m−1| ≥ lo(p, q, ρ)` for `p ≤ q`. -/
lemma lo_le_prod_of_le {p q : ℕ} (hpq : p ≤ q) {τ ρ : ℝ} (hτ : |τ| ≤ ρ) (hρ : ρ < 1) :
    lo p q ρ ≤ (∏ m ∈ range p, |τ + ((m : ℝ) + 1)|) * ∏ m ∈ range q, |τ - ((m : ℝ) + 1)| := by
  unfold lo
  rw [← prod_range_mul_prod_Ico _ hpq, ← mul_assoc, ← prod_mul_distrib]
  have hρ0 : 0 ≤ ρ := (abs_nonneg τ).trans hτ
  have hτ' := abs_le.mp hτ
  refine mul_le_mul (prod_le_prod₀ (fun m _ ↦ ?_) fun m _ ↦ ?_)
    (prod_le_prod₀ (fun m _ ↦ ?_) fun m _ ↦ ?_) (prod_nonneg fun m _ ↦ ?_)
    (prod_nonneg fun m _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  · have : (0 : ℝ) ≤ m := m.cast_nonneg; nlinarith
  · rw [← abs_mul]
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [show (τ + ((m : ℝ) + 1)) * (τ - ((m : ℝ) + 1)) = -(((m : ℝ) + 1) ^ 2 - τ ^ 2) by ring,
      abs_neg, abs_of_nonneg (by nlinarith)]
    nlinarith
  · have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith
  · rw [abs_sub_comm, abs_of_nonneg (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)]
    linarith
  · have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith

/-- The paired product, `δ = 1`, any `p, q`. -/
lemma lo_le_prod {p q : ℕ} {τ ρ : ℝ} (hτ : |τ| ≤ ρ) (hρ : ρ < 1) :
    lo (min p q) (max p q) ρ ≤
      (∏ m ∈ range p, |τ + ((m : ℝ) + 1)|) * ∏ m ∈ range q, |τ - ((m : ℝ) + 1)| := by
  rcases le_total p q with h | h
  · rw [min_eq_left h, max_eq_right h]; exact lo_le_prod_of_le h hτ hρ
  · rw [min_eq_right h, max_eq_left h, mul_comm]
    have := lo_le_prod_of_le h (τ := -τ) (by rwa [abs_neg]) hρ
    convert this using 2 <;> refine prod_congr rfl fun m _ ↦ ?_
    · rw [← abs_neg]; congr 1; ring
    · rw [← abs_neg]; congr 1; ring

/-- **Lower bound on a small circle**: `|P(ξ)| ≥ r δ^{X−1} lo(a, b, r/δ)`. -/
theorem lo_le_norm_apPc (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : k < X) {ξ : ℂ} {r : ℝ}
    (hrδ : r ≤ δ / 2) (hξ : ‖ξ - (apPt X δ k : ℂ)‖ = r) :
    r * δ ^ (X - 1) * lo (min k (X - 1 - k)) (max k (X - 1 - k)) (r / δ) ≤ ‖apPc X δ ξ‖ := by
  set t := ξ.re - apPt X δ k with ht
  have hr0 : 0 ≤ r := hξ ▸ norm_nonneg _
  have htr : |t| ≤ r := by
    rw [← hξ, ht]
    have := Complex.abs_re_le_norm (ξ - (apPt X δ k : ℂ))
    simpa using this
  have hre : ∀ j, |t + (apPt X δ k - apPt X δ j)| ≤ ‖ξ - (apPt X δ j : ℂ)‖ := fun j ↦ by
    have := Complex.abs_re_le_norm (ξ - (apPt X δ j : ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at this
    rw [ht]; convert this using 2; ring
  unfold apPc
  rw [norm_prod, prod_range_split _ hk, hξ]
  -- the factors below and above `k`
  have hlow : ∀ m ∈ range k, δ * |t / δ + ((m : ℝ) + 1)| ≤ ‖ξ - (apPt X δ (k - 1 - m) : ℂ)‖ :=
    fun m hm ↦ by
      have hmk : m < k := mem_range.mp hm
      refine le_trans (le_of_eq ?_) (hre _)
      have hc : ((k - 1 - m : ℕ) : ℝ) = (k : ℝ) - 1 - m := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [apPt_sub, hc, ← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ]
      congr 1; field_simp; ring
  have hhigh : ∀ m ∈ range (X - 1 - k),
      δ * |t / δ - ((m : ℝ) + 1)| ≤ ‖ξ - (apPt X δ (k + 1 + m) : ℂ)‖ := fun m _ ↦ by
    refine le_trans (le_of_eq ?_) (hre _)
    rw [apPt_sub, ← abs_of_pos hδ, ← abs_mul, abs_of_pos hδ]
    congr 1; push_cast; field_simp; ring
  have hP := lo_le_prod (p := k) (q := X - 1 - k) (τ := t / δ) (ρ := r / δ)
    (by rw [abs_div, abs_of_pos hδ]; exact div_le_div_of_nonneg_right htr hδ.le)
    (by rw [div_lt_one hδ]; linarith)
  have hL := prod_le_prod₀ (fun m _ ↦ by positivity) hlow
  have hH := prod_le_prod₀ (fun m _ ↦ by positivity) hhigh
  rw [prod_mul_distrib, prod_const, card_range] at hL hH
  have hX : X - 1 = k + (X - 1 - k) := by omega
  calc r * δ ^ (X - 1) * lo (min k (X - 1 - k)) (max k (X - 1 - k)) (r / δ)
      ≤ r * δ ^ (X - 1) * ((∏ m ∈ range k, |t / δ + ((m : ℝ) + 1)|) *
          ∏ m ∈ range (X - 1 - k), |t / δ - ((m : ℝ) + 1)|) := by gcongr
    _ = (δ ^ k * ∏ m ∈ range k, |t / δ + ((m : ℝ) + 1)|) * r *
          (δ ^ (X - 1 - k) * ∏ m ∈ range (X - 1 - k), |t / δ - ((m : ℝ) + 1)|) := by
        rw [hX, pow_add]; ring_nf; rw [← hX]
    _ ≤ _ := by
        gcongr

/-- **Upper bound near a node**: `|P(z)| ≤ d δ^{X−1} ∏_{m<X−1}(m + 1 + d/δ)`, `d = |z − c_{j₀}|`. -/
theorem norm_apPc_le_near (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {j₀ : ℕ} (hj : j₀ < X) (z : ℂ) :
    ‖apPc X δ z‖ ≤ ‖z - (apPt X δ j₀ : ℂ)‖ * δ ^ (X - 1) *
      ∏ m ∈ range (X - 1), ((m : ℝ) + 1 + ‖z - (apPt X δ j₀ : ℂ)‖ / δ) := by
  set d := ‖z - (apPt X δ j₀ : ℂ)‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hfac : ∀ j, ‖z - (apPt X δ j : ℂ)‖ ≤ d + |apPt X δ j₀ - apPt X δ j| := fun j ↦ by
    calc ‖z - (apPt X δ j : ℂ)‖ = ‖(z - (apPt X δ j₀ : ℂ)) + ((apPt X δ j₀ - apPt X δ j : ℝ) : ℂ)‖ := by
          push_cast; ring_nf
      _ ≤ d + ‖((apPt X δ j₀ - apPt X δ j : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = _ := by rw [Complex.norm_real, Real.norm_eq_abs]
  unfold apPc
  rw [norm_prod, prod_range_split _ hj]
  set e := d / δ
  have hlow : ∀ m ∈ range j₀, ‖z - (apPt X δ (j₀ - 1 - m) : ℂ)‖ ≤ δ * ((m : ℝ) + 1 + e) :=
    fun m hm ↦ by
      have hm' : m < j₀ := mem_range.mp hm
      refine (hfac _).trans (le_of_eq ?_)
      have hc : ((j₀ - 1 - m : ℕ) : ℝ) = (j₀ : ℝ) - 1 - m := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [apPt_sub, hc, abs_mul, abs_of_pos hδ,
        show (j₀ : ℝ) - ((j₀ : ℝ) - 1 - m) = m + 1 by ring,
        abs_of_nonneg (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)]
      simp only [e]; field_simp; ring
  have hhigh : ∀ m ∈ range (X - 1 - j₀),
      ‖z - (apPt X δ (j₀ + 1 + m) : ℂ)‖ ≤ δ * ((m : ℝ) + 1 + e) := fun m _ ↦ by
    refine (hfac _).trans (le_of_eq ?_)
    rw [apPt_sub, abs_mul, abs_of_pos hδ]
    push_cast
    rw [show (j₀ : ℝ) - (j₀ + 1 + m) = -(m + 1) by ring, abs_neg,
      abs_of_nonneg (by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith)]
    simp only [e]; field_simp; ring
  have he0 : 0 ≤ e := by positivity
  have hL := prod_le_prod₀ (fun m _ ↦ norm_nonneg _) hlow
  have hH := prod_le_prod₀ (fun m _ ↦ norm_nonneg _) hhigh
  rw [prod_mul_distrib, prod_const, card_range] at hL hH
  -- `∏_{m<q}(m+1+e) ≤ ∏_{p≤m<p+q}(m+1+e)`
  set p := j₀
  set q := X - 1 - j₀
  have hshift : ∏ m ∈ range q, ((m : ℝ) + 1 + e) ≤ ∏ m ∈ Ico p (p + q), ((m : ℝ) + 1 + e) := by
    rw [prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
    refine prod_le_prod₀ (fun m _ ↦ by positivity) fun m _ ↦ ?_
    push_cast; have : (0 : ℝ) ≤ p := p.cast_nonneg; linarith
  have hX : X - 1 = p + q := by omega
  rw [hX, ← prod_range_mul_prod_Ico _ (Nat.le_add_right p q), pow_add]
  calc (∏ m ∈ range p, ‖z - (apPt X δ (p - 1 - m) : ℂ)‖) * d *
        ∏ m ∈ range q, ‖z - (apPt X δ (p + 1 + m) : ℂ)‖
      ≤ (δ ^ p * ∏ m ∈ range p, ((m : ℝ) + 1 + e)) * d *
          (δ ^ q * ∏ m ∈ range q, ((m : ℝ) + 1 + e)) := by
        gcongr
    _ ≤ (δ ^ p * ∏ m ∈ range p, ((m : ℝ) + 1 + e)) * d *
          (δ ^ q * ∏ m ∈ Ico p (p + q), ((m : ℝ) + 1 + e)) := by
        gcongr
    _ = _ := by ring

/-- `|P(z)| ≤ z₀^X` for real `|z| ≤ z₀`, `z₀ ≥ ½δX`. -/
theorem norm_apPc_le_pow (X : ℕ) {δ : ℝ} (hδ : 0 < δ) {z z₀ : ℝ} (hz : |z| ≤ z₀)
    (hz₀ : (X : ℝ) / 2 * δ ≤ z₀) : ‖apPc X δ (z : ℂ)‖ ≤ z₀ ^ X := by
  have hreal : ‖apPc X δ (z : ℂ)‖ = |apP X δ z| := by
    unfold apPc apP
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast; rfl
  rw [hreal]
  refine (abs_apP_le X hδ hz₀ hz).trans ?_
  have hz0 : 0 ≤ z₀ := (abs_nonneg z).trans hz
  have hP0 : 0 ≤ apP X δ z₀ := prod_nonneg fun k hk ↦ by
    have := apPt_le_max X hδ (mem_range.mp hk); nlinarith
  refine (mul_self_le_mul_self_iff hP0 (pow_nonneg hz0 X)).mpr ?_
  rw [apP_mul_apP_neg_sq, ← mul_pow,
    show (z₀ * z₀) ^ X = ∏ _k ∈ range X, z₀ ^ 2 by rw [prod_const, card_range]; ring]
  refine prod_le_prod₀ (fun k hk ↦ ?_) fun k _ ↦ by nlinarith [sq_nonneg (apPt X δ k)]
  have h1 := apPt_le_max X hδ (mem_range.mp hk)
  have h2 := neg_le_apPt X hδ (mem_range.mp hk)
  nlinarith

/-- The polynomial inequality for `X = 2` far from the nodes. -/
lemma x2_poly {s : ℝ} (h1 : 1 / 4 < s) (h2 : s ≤ 1 / 2) :
    2 * (1 + 2 * s) ≤ 7.29 * (1 / 2 + 2 * s) ^ 2 * (1 - s) := by
  nlinarith [mul_nonneg (sub_pos.2 h1).le (sub_nonneg.2 h2), mul_pos (sub_pos.2 h1) (sub_pos.2 h1)]

/-- `X = 2`: `2(1+2s)δ² ≤ E z₀²(1−s)` from `z₀ ≥ δ` and (`s ≤ ¼` or `z₀ ≥ δ(½+2s)`). -/
lemma x2_key {δ s z₀ E : ℝ} (hδ : 0 < δ) (_hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) (hz : δ ≤ z₀)
    (hcase : s ≤ 1 / 4 ∨ δ * (1 / 2 + 2 * s) ≤ z₀) (hE : 7.29 ≤ E) :
    2 * (1 + 2 * s) * δ ^ 2 ≤ E * z₀ ^ 2 * (1 - s) := by
  have hzz : δ ^ 2 ≤ z₀ ^ 2 := pow_le_pow_left₀ hδ.le hz 2
  have hE0 : 0 ≤ E := by linarith
  rcases le_or_gt s (1 / 4) with h4 | h4
  · have h3 : 2 * (1 + 2 * s) ≤ 7.29 * (3 / 4) := by linarith
    have h34 : (3 / 4 : ℝ) ≤ 1 - s := by linarith
    calc 2 * (1 + 2 * s) * δ ^ 2 ≤ (7.29 * (3 / 4)) * δ ^ 2 :=
          mul_le_mul_of_nonneg_right h3 (sq_nonneg δ)
      _ ≤ (E * (1 - s)) * z₀ ^ 2 :=
          mul_le_mul (mul_le_mul hE h34 (by norm_num) hE0) hzz (sq_nonneg _)
            (mul_nonneg hE0 (by linarith))
      _ = _ := by ring
  · have hfar : δ * (1 / 2 + 2 * s) ≤ z₀ := hcase.resolve_left (by linarith)
    have hsq : (δ * (1 / 2 + 2 * s)) ^ 2 ≤ z₀ ^ 2 := pow_le_pow_left₀ (by positivity) hfar 2
    calc 2 * (1 + 2 * s) * δ ^ 2 ≤ 7.29 * (1 / 2 + 2 * s) ^ 2 * (1 - s) * δ ^ 2 :=
          mul_le_mul_of_nonneg_right (x2_poly h4 hs1) (sq_nonneg δ)
      _ = 7.29 * (1 - s) * (δ * (1 / 2 + 2 * s)) ^ 2 := by ring
      _ ≤ E * (1 - s) * z₀ ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hE (by linarith)) hsq (sq_nonneg _)
            (mul_nonneg hE0 (by linarith))
      _ = _ := by ring

/-- **[M] Lemma 16.1, (16.3)**. -/
theorem small_circle (X : ℕ) (hX : 1 ≤ X) {δ : ℝ} (hδ : 0 < δ) {z : ℝ}
    (hz : ∀ k < X, z ≠ apPt X δ k) (k : ℕ) (hk : k < X) {ξ : ℂ}
    (hξ : ‖ξ - (apPt X δ k : ℂ)‖ =
      1 / 2 * min δ ((range X).inf' (nonempty_range_iff.mpr (by omega)) fun j ↦ |z - apPt X δ j|)) :
    ‖apPc X δ (z : ℂ)‖ ≤
      (2 * Real.exp 1 * max |z| ((X : ℝ) / 2 * δ) / (δ * X)) ^ X * ‖apPc X δ ξ‖ := by
  set d := (range X).inf' (nonempty_range_iff.mpr (by omega)) fun j ↦ |z - apPt X δ j| with hd
  obtain ⟨j₀, hj₀, hdj⟩ := exists_mem_eq_inf' (nonempty_range_iff.mpr (by omega : X ≠ 0))
    fun j ↦ |z - apPt X δ j|
  rw [← hd] at hdj
  have hj₀X : j₀ < X := mem_range.mp hj₀
  have hdle : ∀ j < X, d ≤ |z - apPt X δ j| := fun j hj ↦ inf'_le _ (mem_range.mpr hj)
  have hd0 : 0 < d := by rw [hdj]; exact abs_pos.mpr (sub_ne_zero.mpr (hz j₀ hj₀X))
  set z₀ := max |z| ((X : ℝ) / 2 * δ) with hz₀def
  have hz₀ : (X : ℝ) / 2 * δ ≤ z₀ := le_max_right _ _
  have hzz : |z| ≤ z₀ := le_max_left _ _
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hz₀0 : 0 < z₀ := lt_of_lt_of_le (by positivity) hz₀
  set r := 1 / 2 * min δ d with hr
  have hrδ : r ≤ δ / 2 := by rw [hr]; have := min_le_left δ d; linarith
  have hD := lo_le_norm_apPc X hδ hk hrδ hξ
  set a := min k (X - 1 - k)
  set b := max k (X - 1 - k)
  have hab : a ≤ b := min_le_max
  have hab1 : a + b + 1 = X := by
    have := min_add_max k (X - 1 - k); omega
  -- the target factor
  set T := (2 * exp 1 * z₀ / (δ * X)) ^ X with hT
  have hTe : exp 1 ^ X ≤ T := by
    rw [hT]
    gcongr
    rw [le_div_iff₀ (by positivity)]
    nlinarith [exp_pos 1]
  have hPξ0 : 0 ≤ ‖apPc X δ ξ‖ := norm_nonneg _
  have hz_c : ‖(z : ℂ) - (apPt X δ j₀ : ℂ)‖ = d := by
    rw [hdj, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  rcases lt_or_ge d δ with hdδ | hdδ
  · -- `d < δ`: `r = d/2`
    have hrd : r = d / 2 := by rw [hr, min_eq_right hdδ.le]; ring
    set s := r / δ with hs
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 / 2 := by rw [hs, div_le_iff₀ hδ]; linarith
    have hds : d / δ = 2 * s := by rw [hs, hrd]; field_simp
    have hN := norm_apPc_le_near X hδ hj₀X (z : ℂ)
    rw [hz_c, hds] at hN
    have hXab : X - 1 = a + b := by omega
    rw [hXab] at hN hD
    by_cases h01 : a = 0 ∧ b = 1
    · -- the exception `X = 2`
      obtain ⟨ha0, hb1⟩ := h01
      have hX2 : X = 2 := by omega
      rw [ha0, hb1] at hN hD
      subst hX2
      simp only [zero_add, range_one, prod_singleton, Nat.cast_zero, pow_one] at hN
      have hlo : lo 0 1 s = 1 - s := by simp [lo]
      rw [hlo] at hD
      simp only [zero_add, pow_one] at hD
      -- `z₀ ≥ δ`, and `s ≤ 1/4` or `z₀ ≥ δ/2 + d`
      have hc0 : apPt 2 δ 0 = -(δ / 2) := by unfold apPt; norm_num; ring
      have hc1 : apPt 2 δ 1 = δ / 2 := by unfold apPt; norm_num; ring
      have hd0' := hdle 0 (by norm_num)
      have hd1' := hdle 1 (by norm_num)
      rw [hc0] at hd0'
      rw [hc1] at hd1'
      have hcase : s ≤ 1 / 4 ∨ δ / 2 + d ≤ z₀ := by
        rcases le_or_gt (δ / 2) |z| with hzδ | hzδ
        · right
          rcases le_or_gt 0 z with hz0 | hz0
          · rw [abs_of_nonneg hz0] at hzδ
            rw [abs_of_nonneg (by linarith)] at hd1'
            have := le_abs_self z; linarith
          · rw [abs_of_neg hz0] at hzδ
            rw [abs_of_nonpos (by linarith)] at hd0'
            have := neg_abs_le z; linarith [neg_le_abs z]
        · left
          rw [hs, hrd, div_div, div_le_iff₀ (by positivity)]
          have := abs_lt.mp hzδ
          rcases le_or_gt 0 z with hz0 | hz0
          · rw [abs_of_nonpos (by linarith)] at hd1'; linarith
          · rw [abs_of_nonneg (by linarith)] at hd0'; linarith
      have hz₀δ : δ ≤ z₀ := by
        have : (2 : ℝ) / 2 * δ = δ := by ring
        push_cast at hz₀; linarith
      have he := exp_one_gt
      have he2 : (7.29 : ℝ) ≤ exp 1 ^ 2 := by nlinarith
      have hcase' : s ≤ 1 / 4 ∨ δ * (1 / 2 + 2 * s) ≤ z₀ := by
        have hd2 : d = 2 * s * δ := by rw [← hds]; field_simp
        rcases hcase with h | h
        · exact Or.inl h
        · right; rw [hd2] at h; linarith
      have hkey := x2_key hδ hs0 hs1 hz₀δ hcase' he2
      have hT2 : T = exp 1 ^ 2 * z₀ ^ 2 / δ ^ 2 := by
        rw [hT]; push_cast; field_simp
      rw [hT2]
      have hrds : r = s * δ := by rw [hs]; field_simp
      calc ‖apPc 2 δ (z : ℂ)‖ ≤ d * δ * (1 + 2 * s) := hN
        _ = s * (2 * (1 + 2 * s) * δ ^ 2) := by
            rw [show d = 2 * s * δ by rw [← hds]; field_simp]; ring
        _ ≤ s * (exp 1 ^ 2 * z₀ ^ 2 * (1 - s)) := mul_le_mul_of_nonneg_left hkey hs0
        _ = exp 1 ^ 2 * z₀ ^ 2 / δ ^ 2 * (s * δ * δ * (1 - s)) := by field_simp
        _ ≤ exp 1 ^ 2 * z₀ ^ 2 / δ ^ 2 * ‖apPc 2 δ ξ‖ := by
            gcongr
            rw [← hrds]; exact hD
    · have hF := F_le hab h01 hs0 hs1
      rw [hab1] at hF
      have hlo0 : 0 ≤ lo a b s := lo_nonneg hs0 (by linarith)
      calc ‖apPc X δ (z : ℂ)‖
          ≤ d * δ ^ (a + b) * ∏ m ∈ range (a + b), ((m : ℝ) + 1 + 2 * s) := hN
        _ = r * δ ^ (a + b) * (2 * ∏ m ∈ range (a + b), ((m : ℝ) + 1 + 2 * s)) := by
            rw [hrd]; ring
        _ ≤ r * δ ^ (a + b) * (exp 1 ^ X * lo a b s) := by gcongr
        _ = exp 1 ^ X * (r * δ ^ (a + b) * lo a b s) := by ring
        _ ≤ T * ‖apPc X δ ξ‖ := by
            gcongr
  · -- `d ≥ δ`: `r = δ/2`
    have hrd : r = δ / 2 := by rw [hr, min_eq_left hdδ]; ring
    have hs : r / δ = 1 / 2 := by rw [hrd]; field_simp
    rw [hs] at hD
    have hG := G_le hab
    rw [hab1] at hG
    have hN := norm_apPc_le_pow X hδ hzz hz₀
    have hlo0 : 0 ≤ lo a b (1 / 2) := lo_nonneg (by norm_num) (by norm_num)
    have hXab : X - 1 + 1 = X := by omega
    -- `T δ^X g(X) = z₀^X`
    have hTg : T * (δ ^ X * g X) = z₀ ^ X := by
      rw [hT, g, ← mul_pow, ← mul_pow]
      congr 1
      field_simp
    calc ‖apPc X δ (z : ℂ)‖ ≤ z₀ ^ X := hN
      _ = T * (δ ^ X * g X) := hTg.symm
      _ ≤ T * (δ ^ X * (lo a b (1 / 2) / 2)) := by
          have := g_pos (u := X) (by omega)
          gcongr
          linarith
      _ = T * (r * δ ^ (X - 1) * lo a b (1 / 2)) := by
          have hpow : δ ^ X = δ * δ ^ (X - 1) := by rw [← pow_succ', hXab]
          rw [hrd, hpow]; ring
      _ ≤ T * ‖apPc X δ ξ‖ := by gcongr

end SmallCircle

end Matveev
