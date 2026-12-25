module

public import Mathlib.NumberTheory.NumberField.House
public import Mathlib.NumberTheory.NumberField.Norm
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Algebraic.Integral
public import Matveev.HeightArith
public import Matveev.KummerField

/-!
# Sized algebraic numbers

Blueprint C11a. In Baker's Theorem 3.1 the coefficients `β` are measured by a common
denominator and a bound for the houses: `x ∈ K` is *sized by `(δ, G)`* (`Sized δ G x`) if
`δ ∈ ℕ`, `0 < δ ≤ G`, `δ x` is an algebraic integer and `house (δ x) ≤ G`.

* bounds: `‖σ x‖ ≤ G` (`Sized.norm_le`), `house x ≤ G`, and
  `logHeight₁ x ≤ 2 D log G` (`Sized.logHeight₁_le`, `D = [K : ℚ]`);
* closure: `0`, `1`, integers, `−x`, `x + y` (`(δ₁δ₂, 2G₁G₂)`, or `(δ, G₁ + G₂)` for a common
  `δ`), `x y` (`(δ₁δ₂, G₁G₂)`), integer multiples, larger denominators, and inverses
  (`Sized.inv`: `x⁻¹` is sized by `(δ', G^D)`, via `N(y) = y z` for the algebraic integer
  `y = δ x`, with `|N(y)| ≤ house(y)^D` and `house z ≤ house(y)^{D−1}`);
* existence: every finite family has a common size (`exists_sized_finset`).
-/

@[expose] public section

open NumberField Height Real Module

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

/-- `x` is sized by `(δ, G)`: `0 < δ ≤ G`, `δ x` is an algebraic integer, `house (δ x) ≤ G`. -/
def Sized (δ : ℕ) (G : ℝ) (x : K) : Prop :=
  0 < δ ∧ (δ : ℝ) ≤ G ∧ IsIntegral ℤ ((δ : K) * x) ∧ house ((δ : K) * x) ≤ G

lemma house_neg' (x : K) : house (-x) = house x := by
  simp only [house, map_neg, norm_neg]

/-- For an algebraic integer `y ≠ 0` there are `N ∈ ℤ ∖ {0}` and an algebraic integer `z`
with `N = y z`, `|N| ≤ house(y)^D` and `house z ≤ house(y)^{D − 1}` (`N` is the norm of `y`). -/
theorem exists_int_eq_mul {y : K} (hy : IsIntegral ℤ y) (hy0 : y ≠ 0) :
    ∃ (N : ℤ) (z : K), N ≠ 0 ∧ (N : K) = y * z ∧ IsIntegral ℤ z ∧
      house z ≤ house y ^ (finrank ℚ K - 1) ∧ |(N : ℝ)| ≤ house y ^ finrank ℚ K := by
  set Y : 𝓞 K := ⟨y, hy⟩
  have hY0 : Y ≠ 0 := fun h ↦ hy0 (congrArg Subtype.val h)
  set N : ℤ := Algebra.norm ℤ Y with hN
  have hN0 : N ≠ 0 := Algebra.norm_ne_zero_iff.mpr hY0
  obtain ⟨Z, hZ⟩ : Y ∣ algebraMap ℤ (𝓞 K) N := by
    have := Algebra.dvd_algebraMap_intNorm_self ℤ (𝓞 K) Y
    rwa [Algebra.intNorm_eq_norm] at this
  have hZK : (N : K) = y * (Z : K) := by
    have h1 := congrArg (algebraMap (𝓞 K) K) hZ
    rw [algebraMap_int_eq, eq_intCast, map_intCast, map_mul] at h1
    exact h1
  -- `|N| = |Algebra.norm ℚ y|`
  have hc : ((Algebra.norm ℚ y : ℚ) : ℝ) = (N : ℝ) := by
    rw [show Algebra.norm ℚ y = Algebra.norm ℚ (Y : K) from rfl, ← Algebra.coe_norm_int,
      Rat.cast_intCast]
  have hnorm : ∀ τ : K →+* ℂ, |(N : ℝ)| ≤ ‖τ y‖ * house y ^ (finrank ℚ K - 1) := by
    intro τ
    have := norm_norm_le_norm_mul_house_pow y τ
    rwa [← Rat.norm_cast_real, Real.norm_eq_abs, hc] at this
  have hτN : ∀ τ : K →+* ℂ, |(N : ℝ)| = ‖τ y‖ * ‖τ (Z : K)‖ := by
    intro τ
    rw [← norm_mul, ← map_mul, ← hZK, map_intCast, Complex.norm_intCast]
  refine ⟨N, Z, hN0, hZK, Z.isIntegral_coe, ?_, ?_⟩
  · refine house_le_of (pow_nonneg (house_nonneg _) _) fun τ ↦ ?_
    have hτ : 0 < ‖τ y‖ := norm_pos_iff.mpr ((map_ne_zero τ).mpr hy0)
    have h1 := hnorm τ
    rw [hτN τ] at h1
    exact le_of_mul_le_mul_left h1 hτ
  · obtain ⟨τ⟩ : Nonempty (K →+* ℂ) := inferInstance
    have hD : 1 ≤ finrank ℚ K := finrank_pos
    calc |(N : ℝ)| ≤ ‖τ y‖ * house y ^ (finrank ℚ K - 1) := hnorm τ
      _ ≤ house y * house y ^ (finrank ℚ K - 1) :=
          mul_le_mul_of_nonneg_right (norm_embedding_le_house y τ) (pow_nonneg (house_nonneg _) _)
      _ = house y ^ finrank ℚ K := by rw [← pow_succ', Nat.sub_add_cancel hD]

/-- `D h(y) ≤ D log G` for an algebraic integer `y` with `house y ≤ G`, `1 ≤ G`: the finite
places contribute nothing. -/
theorem logHeight₁_le_of_isIntegral {y : K} (hy : IsIntegral ℤ y) {G : ℝ} (hG : 1 ≤ G)
    (hyG : house y ≤ G) : logHeight₁ y ≤ finrank ℚ K * log G := by
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ v : FinitePlace K, log⁺ (v y) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ by
      have h1 : v y ≤ 1 := by
        have := FinitePlace.norm_le_one K v.maximalIdeal (⟨y, hy⟩ : 𝓞 K)
        rwa [FinitePlace.norm_embedding_eq] at this
      rw [posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg v y)]
      exact h1
  rw [hfin, add_zero]
  have hlogG : 0 ≤ log G := log_nonneg hG
  calc ∑ v : InfinitePlace K, (v.mult : ℝ) * log⁺ (v y)
      ≤ ∑ v : InfinitePlace K, (v.mult : ℝ) * log G := by
        refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have hv : v y ≤ G := by
          rw [← InfinitePlace.norm_embedding_eq]
          exact (norm_embedding_le_house y _).trans hyG
        rw [posLog_apply]
        refine max_le hlogG ?_
        rcases (apply_nonneg v y).eq_or_lt with h0 | h0
        · rw [← h0, log_zero]; exact hlogG
        · exact log_le_log h0 hv
    _ = finrank ℚ K * log G := by
        rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

namespace Sized

variable {δ δ₁ δ₂ c : ℕ} {G G' G₁ G₂ Gc : ℝ} {x y : K}

lemma one_le (h : Sized δ G x) : 1 ≤ G :=
  (Nat.one_le_cast.mpr h.1).trans h.2.1

lemma mono (h : Sized δ G x) (hG : G ≤ G') : Sized δ G' x :=
  ⟨h.1, h.2.1.trans hG, h.2.2.1, h.2.2.2.trans hG⟩

/-- Every conjugate of a sized number is at most `G`. -/
lemma norm_le (h : Sized δ G x) (σ : K →+* ℂ) : ‖σ x‖ ≤ G := by
  have h1 := (norm_embedding_le_house ((δ : K) * x) σ).trans h.2.2.2
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast] at h1
  exact (le_mul_of_one_le_left (norm_nonneg _) (Nat.one_le_cast.mpr h.1)).trans h1

lemma house_le (h : Sized δ G x) : house x ≤ G :=
  house_le_of (zero_le_one.trans h.one_le) h.norm_le

/-- `D h(x) ≤ 2 D log G`. -/
theorem logHeight₁_le (h : Sized δ G x) : logHeight₁ x ≤ 2 * finrank ℚ K * log G := by
  have hδ : (δ : K) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
  have e : x = ((δ : K) * x) * (δ : K)⁻¹ := by field_simp
  have h1 := logHeight₁_le_of_isIntegral h.2.2.1 h.one_le h.2.2.2
  have h2 := logHeight₁_natCast_le (K := K) δ
  rw [totalWeight_eq_finrank] at h2
  have h3 : log δ ≤ log G := log_le_log (Nat.cast_pos.mpr h.1) h.2.1
  have h4 : (finrank ℚ K : ℝ) * log δ ≤ finrank ℚ K * log G :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  calc logHeight₁ x = logHeight₁ (((δ : K) * x) * (δ : K)⁻¹) := by rw [← e]
    _ ≤ logHeight₁ ((δ : K) * x) + logHeight₁ ((δ : K)⁻¹) := logHeight₁_mul_le _ _
    _ = logHeight₁ ((δ : K) * x) + logHeight₁ (δ : K) := by rw [logHeight₁_inv]
    _ ≤ 2 * finrank ℚ K * log G := by linarith

lemma zero : Sized 1 1 (0 : K) :=
  ⟨one_pos, by simp, by simpa using isIntegral_zero, by
    have := house_intCast (K := K) 0
    simp only [Int.cast_zero, abs_zero] at this
    simp [this]⟩

lemma intCast (z : ℤ) : Sized 1 (max 1 |(z : ℝ)|) (z : K) := by
  refine ⟨one_pos, by simp, ?_, ?_⟩
  · rw [Nat.cast_one, one_mul]; exact isIntegral_intCast z
  · rw [Nat.cast_one, one_mul, house_intCast]
    push_cast
    exact le_max_right _ _

lemma one : Sized 1 1 (1 : K) := by
  simpa using intCast (K := K) 1

lemma natCast (n : ℕ) : Sized 1 (max 1 n) (n : K) := by
  simpa using intCast (K := K) n

lemma neg (h : Sized δ G x) : Sized δ G (-x) :=
  ⟨h.1, h.2.1, by rw [mul_neg]; exact h.2.2.1.neg, by rw [mul_neg, house_neg']; exact h.2.2.2⟩

/-- A larger denominator `c δ`. -/
lemma den_mul (h : Sized δ G x) (hc : 0 < c) (hcG : (c : ℝ) ≤ Gc) :
    Sized (c * δ) (Gc * G) x := by
  have hGc : 1 ≤ Gc := (Nat.one_le_cast.mpr hc).trans hcG
  have e : ((c * δ : ℕ) : K) * x = (c : K) * ((δ : K) * x) := by push_cast; ring
  refine ⟨Nat.mul_pos hc h.1, ?_, ?_, ?_⟩
  · push_cast
    exact mul_le_mul hcG h.2.1 (Nat.cast_nonneg _) (by linarith)
  · rw [e]; exact (isIntegral_natCast c).mul h.2.2.1
  · rw [e, house_nat_mul]
    exact mul_le_mul hcG h.2.2.2 (house_nonneg _) (by linarith)

/-- Sum with a common denominator. -/
lemma add_same (h₁ : Sized δ G₁ x) (h₂ : Sized δ G₂ y) : Sized δ (G₁ + G₂) (x + y) := by
  have hG₂ := h₂.one_le
  refine ⟨h₁.1, by linarith [h₁.2.1], ?_, ?_⟩
  · rw [mul_add]; exact h₁.2.2.1.add h₂.2.2.1
  · rw [mul_add]; exact (house_add_le _ _).trans (add_le_add h₁.2.2.2 h₂.2.2.2)

/-- Sum: `x + y` is sized by `(δ₁ δ₂, 2 G₁ G₂)`. -/
lemma add (h₁ : Sized δ₁ G₁ x) (h₂ : Sized δ₂ G₂ y) : Sized (δ₁ * δ₂) (2 * G₁ * G₂) (x + y) := by
  have a := h₁.den_mul h₂.1 h₂.2.1
  have b := h₂.den_mul h₁.1 h₁.2.1
  rw [mul_comm δ₂ δ₁, mul_comm G₂ G₁] at a
  refine (a.add_same b).mono (le_of_eq ?_)
  ring

lemma sub (h₁ : Sized δ₁ G₁ x) (h₂ : Sized δ₂ G₂ y) : Sized (δ₁ * δ₂) (2 * G₁ * G₂) (x - y) := by
  rw [sub_eq_add_neg]; exact h₁.add h₂.neg

/-- Product: `x y` is sized by `(δ₁ δ₂, G₁ G₂)`. -/
lemma mul (h₁ : Sized δ₁ G₁ x) (h₂ : Sized δ₂ G₂ y) : Sized (δ₁ * δ₂) (G₁ * G₂) (x * y) := by
  have e : ((δ₁ * δ₂ : ℕ) : K) * (x * y) = ((δ₁ : K) * x) * ((δ₂ : K) * y) := by push_cast; ring
  have hG₁ := h₁.one_le
  refine ⟨Nat.mul_pos h₁.1 h₂.1, ?_, ?_, ?_⟩
  · push_cast
    exact mul_le_mul h₁.2.1 h₂.2.1 (Nat.cast_nonneg _) (by linarith)
  · rw [e]; exact h₁.2.2.1.mul h₂.2.2.1
  · rw [e]
    exact (house_mul_le _ _).trans
      (mul_le_mul h₁.2.2.2 h₂.2.2.2 (house_nonneg _) (by linarith))

/-- Integer multiples. -/
lemma intCast_mul (h : Sized δ G x) (z : ℤ) : Sized δ (max 1 |(z : ℝ)| * G) ((z : K) * x) := by
  simpa only [one_mul] using (intCast (K := K) z).mul h

/-- **Inverse.** A nonzero `x` sized by `(δ, G)` has `x⁻¹` sized by `(δ', G^D)`. -/
theorem inv (h : Sized δ G x) (hx : x ≠ 0) : ∃ δ' : ℕ, Sized δ' (G ^ finrank ℚ K) x⁻¹ := by
  have hδ : (δ : K) ≠ 0 := Nat.cast_ne_zero.mpr h.1.ne'
  have hy0 : (δ : K) * x ≠ 0 := mul_ne_zero hδ hx
  have hG := h.one_le
  have hD : 1 ≤ finrank ℚ K := finrank_pos
  obtain ⟨N, z, hN0, hNz, hz, hzh, hNh⟩ := exists_int_eq_mul h.2.2.1 hy0
  have hhy := h.2.2.2
  -- `N x⁻¹ = δ z`
  have key : (N : K) * x⁻¹ = (δ : K) * z := by
    rw [hNz]; field_simp
  have hGD : G ^ (finrank ℚ K - 1) * G = G ^ finrank ℚ K := by
    rw [← pow_succ, Nat.sub_add_cancel hD]
  have hzG : house z ≤ G ^ (finrank ℚ K - 1) :=
    hzh.trans (pow_le_pow_left₀ (house_nonneg _) hhy _)
  have hδz : house ((δ : K) * z) ≤ G ^ finrank ℚ K := by
    rw [house_nat_mul, ← hGD, mul_comm]
    exact mul_le_mul hzG h.2.1 (Nat.cast_nonneg _) (by positivity)
  refine ⟨N.natAbs, Int.natAbs_pos.mpr hN0, ?_, ?_, ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    exact hNh.trans (pow_le_pow_left₀ (house_nonneg _) hhy _)
  · rcases Int.natAbs_eq N with hN | hN
    · rw [show ((N.natAbs : ℕ) : K) = (N : K) by rw [hN]; simp, key]
      exact (isIntegral_natCast δ).mul hz
    · rw [show ((N.natAbs : ℕ) : K) = -(N : K) by
          conv_rhs => rw [hN]
          simp, neg_mul, key]
      exact ((isIntegral_natCast δ).mul hz).neg
  · rcases Int.natAbs_eq N with hN | hN
    · rw [show ((N.natAbs : ℕ) : K) = (N : K) by rw [hN]; simp, key]
      exact hδz
    · rw [show ((N.natAbs : ℕ) : K) = -(N : K) by
          conv_rhs => rw [hN]
          simp, neg_mul, key, house_neg']
      exact hδz

end Sized

/-- Every element of `K` is sized by some `(δ, G)`. -/
theorem exists_sized (x : K) : ∃ (δ : ℕ) (G : ℝ), Sized δ G x := by
  have halg : IsAlgebraic ℤ x := IsFractionRing.isAlgebraic_iff ℤ ℚ K |>.mpr (.of_finite ℚ x)
  obtain ⟨m, s, hm, hs⟩ := halg.exists_nsmul_eq (𝓞 K)
  have hmx : (m : K) * x = (s : K) := by rw [← nsmul_eq_mul]; exact hs
  refine ⟨m, max m (house ((m : K) * x)), Nat.pos_of_ne_zero hm, le_max_left _ _, ?_,
    le_max_right _ _⟩
  rw [hmx]; exact s.isIntegral_coe

/-- Every finite family in `K` has a common size. -/
theorem exists_sized_finset {ι : Type*} (s : Finset ι) (f : ι → K) :
    ∃ (δ : ℕ) (G : ℝ), 0 < δ ∧ (δ : ℝ) ≤ G ∧ ∀ i ∈ s, Sized δ G (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 1, one_pos, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨δ, G, hδ, hδG, hs⟩ := ih
    obtain ⟨δa, Ga, hfa⟩ := exists_sized (f a)
    refine ⟨δa * δ, Ga * G, Nat.mul_pos hfa.1 hδ, ?_, fun i hi ↦ ?_⟩
    · push_cast
      exact mul_le_mul hfa.2.1 hδG (Nat.cast_nonneg _) (zero_le_one.trans hfa.one_le)
    · rcases Finset.mem_insert.mp hi with rfl | hi
      · have := hfa.den_mul hδ hδG
        rwa [mul_comm δ δa, mul_comm G Ga] at this
      · exact (hs i hi).den_mul hfa.1 hfa.2.1

end Matveev
