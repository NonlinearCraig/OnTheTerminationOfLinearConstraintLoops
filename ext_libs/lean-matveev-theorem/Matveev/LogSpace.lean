module

public import Matveev.PlaceSum
public import Matveev.InterpDet
public import Matveev.MahlerBound
public import Matveev.SmallKernel
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A Euclidean norm on the logarithmic space ([M] §5, (5.4))

Let `γ ∈ K*` and `exp ℓ = σ γ`. The vector of `γ` has the coordinates `√(m_v) ln|γ|_v` at the infinite places
(`m_v` is `1` or `2`), `ln|γ|_v` at the finite places of a set `T`, and `½ Im ℓ` (`vec`). Its norm satisfies

* `‖·‖² ≤ (9/4) max{D h(γ), |ℓ|}²` (`norm_vec_sq_le`);
* `‖·‖² ≥ 0.9/(D³ (1 + ln D)²)` if `ℓ ≠ 0` and `γ` is a unit outside `T` (`le_norm_vec_sq`).

[M] (5.4) uses the same norm, with `Im ℓ` in place of `½ Im ℓ`. The lower bound comes from (5.3), in the form
`D h(γ) ≥ 1/(1.5 D (1 + ln D))` unless `γ` is a root of unity, and `|ℓ| ≥ π/(D(1 + ln D))` if it is one:

* if `γ` is a unit, `2D h(γ) = Σ |ln|γ|_v|` over `D` infinite places, and Cauchy–Schwarz gives `‖·‖² ≥ 4D h(γ)²`;
* otherwise `|ln|γ|_v| ≥ ln 2` for a finite place `v`. If there are two of them, `‖·‖² ≥ 2 ln² 2`, and if there is
  only one, the product formula gives `‖·‖² ≥ (1 + 1/D) ln² 2`.
-/

@[expose] public section

open Finset Height AdmissibleAbsValues

namespace Matveev.LogSpace

variable {K : Type*} [Field K] [NumberField K]

/-- A sum over the places, when `f` vanishes at the finite places outside `T`. -/
lemma placeSum_eq (T : Finset (nonarchAbsVal (K := K))) (f : AbsoluteValue K ℝ → ℝ)
    (hf : ∀ v : nonarchAbsVal (K := K), v ∉ T → f v.val = 0) :
    placeSum f = ∑ v : NumberField.InfinitePlace K, v.mult * f v.val + ∑ v : T, f v.1.val := by
  rw [placeSum, NumberField.sum_archAbsVal_eq,
    finsum_eq_sum_of_support_subset (s := T) _ fun v hv ↦ by
      by_contra h
      exact hv (hf v h), ← Finset.sum_coe_sort T]
  simp only [nsmul_eq_mul]

lemma log_le_logHeight_infinite (v : NumberField.InfinitePlace K) (x : K) :
    Real.log (v.val x) ≤ logHeight₁ x := by
  have h1 : Real.log (v.val x) ≤ Real.posLog (v.val x) := by
    rw [Real.posLog_def]; exact le_max_right _ _
  have h2 : Real.posLog (v.val x) ≤ v.mult * Real.posLog (v.val x) :=
    le_mul_of_one_le_left Real.posLog_nonneg (by exact_mod_cast NumberField.InfinitePlace.mult_pos)
  have h3 : v.mult * Real.posLog (v.val x) ≤
      ∑ w : NumberField.InfinitePlace K, w.mult * Real.posLog (w.val x) :=
    single_le_sum (f := fun w : NumberField.InfinitePlace K ↦ w.mult * Real.posLog (w.val x))
      (fun w _ ↦ mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg) (mem_univ v)
  have h4 : 0 ≤ ∑ᶠ w : NumberField.FinitePlace K, Real.posLog (w x) :=
    finsum_nonneg fun w ↦ Real.posLog_nonneg
  have h5 := NumberField.logHeight₁_eq x
  simp only [NumberField.InfinitePlace.coe_apply] at h5
  linarith

lemma log_le_logHeight_finite (v : nonarchAbsVal (K := K)) {x : K} (hx : x ≠ 0) :
    Real.log (v.val x) ≤ logHeight₁ x := by
  have h1 : Real.log (v.val x) ≤ Real.posLog (v.val x) := by
    rw [Real.posLog_def]; exact le_max_right _ _
  have hfin : (Function.support fun w : nonarchAbsVal (K := K) ↦ Real.posLog (w.val x)).Finite :=
    FinNA.comp hx (φ := Real.posLog) (by simp)
  have h3 : Real.posLog (v.val x) ≤ ∑ᶠ w : nonarchAbsVal (K := K), Real.posLog (w.val x) :=
    single_le_finsum v hfin fun w ↦ Real.posLog_nonneg
  have h4 : 0 ≤ ((archAbsVal (K := K)).map fun w ↦ Real.posLog (w x)).sum :=
    Multiset.sum_nonneg fun y hy ↦ by
      obtain ⟨w, -, rfl⟩ := Multiset.mem_map.mp hy
      exact Real.posLog_nonneg
  have h5 := Height.logHeight₁_eq x
  linarith

lemma abs_log_le_infinite (v : NumberField.InfinitePlace K) (x : K) :
    |Real.log (v.val x)| ≤ logHeight₁ x := by
  refine abs_le'.mpr ⟨log_le_logHeight_infinite v x, ?_⟩
  have := log_le_logHeight_infinite v x⁻¹
  rwa [map_inv₀, Real.log_inv, logHeight₁_inv] at this

lemma abs_log_le_finite (v : nonarchAbsVal (K := K)) {x : K} (hx : x ≠ 0) :
    |Real.log (v.val x)| ≤ logHeight₁ x := by
  refine abs_le'.mpr ⟨log_le_logHeight_finite v hx, ?_⟩
  have := log_le_logHeight_finite v (inv_ne_zero hx)
  rwa [map_inv₀, Real.log_inv, logHeight₁_inv] at this

/-- `Σ_v (ln|x|_v)² ≤ 2 (D h(x))²`. -/
lemma placeSum_sq_le {x : K} (hx : x ≠ 0) :
    placeSum (fun v ↦ Real.log (v x) ^ 2) ≤ 2 * logHeight₁ x ^ 2 := by
  have hle : ∀ y : ℝ, |y| ≤ logHeight₁ x → y ^ 2 ≤ logHeight₁ x * |y| := by
    intro y hy
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right hy (abs_nonneg y)
  have h := InterpDet.placeSum_mono_places (K := K)
    (f := fun v ↦ Real.log (v x) ^ 2) (g := fun v ↦ logHeight₁ x * |Real.log (v x)|)
    (FinNA.comp hx (φ := fun y ↦ Real.log y ^ 2) (by simp))
    ((FinNA.comp hx (φ := fun y ↦ |Real.log y|) (by simp)).const_mul _)
    (fun v hv ↦ by
      obtain ⟨u, rfl⟩ := NumberField.isInfinitePlace_iff v |>.mp
        (NumberField.mem_multisetInfinitePlace.mp hv)
      exact hle _ (abs_log_le_infinite u x))
    (fun v ↦ hle _ (abs_log_le_finite v hx))
  rw [placeSum_const_mul, placeSum_abs_log hx] at h
  linarith

/-- A nonzero logarithm at a finite place is at least `ln 2`. -/
lemma log_two_le (v : nonarchAbsVal (K := K)) {x : K} (hx : x ≠ 0) (hv : Real.log (v.val x) ≠ 0) :
    Real.log 2 ≤ |Real.log (v.val x)| := by
  obtain ⟨w, hw⟩ : ∃ w : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K),
      NumberField.place (NumberField.FinitePlace.embedding w) = v.val := v.prop
  have hval : ∀ y : K, v.val y = ‖NumberField.FinitePlace.embedding (K := K) w y‖ := fun y ↦ by
    rw [← hw]; rfl
  have key : ∀ y : K, 1 < v.val y → Real.log 2 ≤ Real.log (v.val y) := by
    intro y hy
    refine Real.log_le_log (by norm_num) ?_
    rw [hval] at hy ⊢
    exact NumberField.FinitePlace.two_le_norm_of_one_lt_norm (K := K) (x := NumberField.FinitePlace.embedding w y) (h := hy)
  have hpos : 0 < v.val x := v.val.pos hx
  rcases lt_trichotomy (v.val x) 1 with h | h | h
  · have h1 : 1 < v.val x⁻¹ := by
      rw [map_inv₀]
      exact (one_lt_inv₀ hpos).mpr h
    have h2 := key _ h1
    rw [map_inv₀, Real.log_inv] at h2
    exact h2.trans (neg_le_abs _)
  · exact absurd (by rw [h, Real.log_one]) hv
  · exact (key x h).trans (le_abs_self _)

variable (T : Finset (nonarchAbsVal (K := K)))

/-- The logarithmic vector of `γ`, see the module docstring; `y` is `Im ℓ`. -/
noncomputable def vec (γ : K) (y : ℝ) :
    EuclideanSpace ℝ (NumberField.InfinitePlace K ⊕ (T ⊕ Unit)) :=
  WithLp.toLp 2 (Sum.elim (fun v ↦ √(v.mult : ℝ) * Real.log (v.val γ))
    (Sum.elim (fun v ↦ Real.log (v.1.val γ)) fun _ ↦ y / 2))

lemma norm_vec_sq (γ : K) (y : ℝ) : ‖vec T γ y‖ ^ 2 =
    ∑ v : NumberField.InfinitePlace K, v.mult * Real.log (v.val γ) ^ 2 +
      ∑ v : T, Real.log (v.1.val γ) ^ 2 + y ^ 2 / 4 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [vec, Sum.elim_inl, Sum.elim_inr, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
    univ_unique, sum_singleton, div_pow]
  norm_num
  ring

/-- The upper bound for the norm. -/
lemma norm_vec_sq_le {γ : K} (hγ : γ ≠ 0) (hT : ∀ v : nonarchAbsVal (K := K), v ∉ T → v.val γ = 1)
    (ℓ : ℂ) {A : ℝ} (h1 : logHeight₁ γ ≤ A) (h2 : ‖ℓ‖ ≤ A) : ‖vec T γ ℓ.im‖ ^ 2 ≤ 9 / 4 * A ^ 2 := by
  have h3 := placeSum_sq_le hγ
  rw [placeSum_eq T _ fun v hv ↦ by rw [hT v hv]; simp] at h3
  rw [norm_vec_sq]
  have h4 : logHeight₁ γ ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (zero_le_logHeight₁ _) h1 2
  have h5 : ℓ.im ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm ℓ).trans h2) 2
  linarith

/-- The lower bound for the norm. -/
lemma le_norm_vec_sq (σ : K →+* ℂ) {γ : K}
    (hT : ∀ v : nonarchAbsVal (K := K), v ∉ T → v.val γ = 1) (ℓ : ℂ)
    (hℓ : Complex.exp ℓ = σ γ) (hℓ0 : ℓ ≠ 0) :
    0.9 / ((Module.finrank ℚ K : ℝ) ^ 3 * (1 + Real.log (Module.finrank ℚ K)) ^ 2) ≤
      ‖vec T γ ℓ.im‖ ^ 2 := by
  have hγ : γ ≠ 0 := fun h ↦ by
    rw [h, map_zero] at hℓ
    exact Complex.exp_ne_zero _ hℓ
  set D : ℝ := ((Module.finrank ℚ K : ℕ) : ℝ) with hD
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := K))
  set L := 1 + Real.log D with hL
  have hL1 : 1 ≤ L := by have := Real.log_nonneg hD1; linarith
  set a := ∑ v : NumberField.InfinitePlace K, v.mult * Real.log (v.val γ) ^ 2 with ha
  set f := ∑ v : T, Real.log (v.1.val γ) ^ 2 with hf
  have ha0 : 0 ≤ a := sum_nonneg fun v _ ↦ by positivity
  have hf0 : 0 ≤ f := sum_nonneg fun v _ ↦ by positivity
  have hmult : ∑ v : NumberField.InfinitePlace K, (v.mult : ℝ) = D := by
    rw [hD]
    exact_mod_cast NumberField.InfinitePlace.sum_mult_eq (K := K)
  -- Cauchy–Schwarz over the infinite places
  have hCS : ∀ x : NumberField.InfinitePlace K → ℝ,
      (∑ v : NumberField.InfinitePlace K, v.mult * x v) ^ 2 ≤
        D * ∑ v : NumberField.InfinitePlace K, v.mult * x v ^ 2 := by
    intro x
    rw [← hmult]
    refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun v _ ↦ Nat.cast_nonneg _)
      (fun v _ ↦ by positivity) (fun v _ ↦ le_of_eq (by ring))
  rw [norm_vec_sq, ← ha, ← hf]
  classical
  by_cases hroot : ∃ n, 0 < n ∧ γ ^ n = 1
  · -- a root of unity
    obtain ⟨n, hn, hx⟩ := hroot
    have h1 := MahlerBound.pi_le_of_root_of_unity σ γ ℓ hℓ hℓ0 hn hx
    rw [← hD, ← hL] at h1
    have hre : ℓ.re = 0 := by
      have h2 : ‖σ γ‖ = 1 := by
        refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne').mp ?_
        rw [← norm_pow, ← map_pow, hx, map_one, norm_one]
      rw [← hℓ, Complex.norm_exp] at h2
      exact (Real.exp_eq_one_iff _).mp h2
    have hn2 : ‖ℓ‖ ^ 2 = ℓ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, hre]
      ring
    have h3 : 9 ≤ (D * L) ^ 2 * ℓ.im ^ 2 := by
      rw [← hn2, ← mul_pow]
      have : 3 ≤ D * L * ‖ℓ‖ := by linarith [Real.pi_gt_three]
      nlinarith
    have h4 : 9 ≤ D ^ 3 * L ^ 2 * ℓ.im ^ 2 := by
      have e : D ^ 3 * L ^ 2 * ℓ.im ^ 2 = D * ((D * L) ^ 2 * ℓ.im ^ 2) := by ring
      rw [e]
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have h5 : 0 ≤ (a + f) * (D ^ 3 * L ^ 2) := by positivity
    linarith
  · push Not at hroot
    by_cases hunit : ∀ v : T, Real.log (v.1.val γ) = 0
    · -- a unit
      have h1 := MahlerBound.need_le_logHeight γ hγ fun n hn ↦ hroot n hn
      rw [MahlerBound.need, ← hD, ← hL] at h1
      have h2 := placeSum_abs_log hγ
      rw [placeSum_eq T _ fun v hv ↦ by rw [hT v hv]; simp] at h2
      simp only [hunit, abs_zero, sum_const_zero, add_zero] at h2
      have h3 := hCS fun v ↦ |Real.log (v.val γ)|
      rw [h2] at h3
      simp only [sq_abs] at h3
      rw [← ha] at h3
      have h4 : 1 ≤ 1.5 * D * L * logHeight₁ γ := by
        rw [div_le_iff₀ (by positivity)] at h1
        linarith
      have h5 : 1 ≤ 2.25 * (D ^ 2 * L ^ 2) * logHeight₁ γ ^ 2 := by
        have e : 2.25 * (D ^ 2 * L ^ 2) * logHeight₁ γ ^ 2 = (1.5 * D * L * logHeight₁ γ) ^ 2 := by
          ring
        rw [e]
        exact one_le_pow₀ h4
      rw [div_le_iff₀ (by positivity)]
      have h6 : D ^ 2 * L ^ 2 * (2 * logHeight₁ γ) ^ 2 ≤ D ^ 2 * L ^ 2 * (D * a) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      have h7 : 0 ≤ (f + ℓ.im ^ 2 / 4) * (D ^ 3 * L ^ 2) := by positivity
      nlinarith
    · -- not a unit
      push Not at hunit
      obtain ⟨v₀, hv₀⟩ := hunit
      have hl2 := Real.log_two_gt_d9
      have hbig : 0.48 ≤ Real.log (v₀.1.val γ) ^ 2 := by
        rw [← sq_abs]
        have := log_two_le v₀.1 hγ hv₀
        nlinarith
      have hv₀f : Real.log (v₀.1.val γ) ^ 2 ≤ f :=
        single_le_sum (f := fun v : T ↦ Real.log (v.1.val γ) ^ 2) (fun v _ ↦ sq_nonneg _)
          (mem_univ v₀)
      have hmain : 0.48 * (D + 1) ≤ D * (a + f) := by
        by_cases hone : ∃ v : T, v ≠ v₀ ∧ Real.log (v.1.val γ) ≠ 0
        · obtain ⟨v, hne, hv⟩ := hone
          have hbig' : 0.48 ≤ Real.log (v.1.val γ) ^ 2 := by
            rw [← sq_abs]
            have := log_two_le v.1 hγ hv
            nlinarith
          have h2 : Real.log (v.1.val γ) ^ 2 + Real.log (v₀.1.val γ) ^ 2 ≤ f := by
            rw [hf, ← sum_pair (f := fun w : T ↦ Real.log (w.1.val γ) ^ 2) hne]
            exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun w _ _ ↦ sq_nonneg _
          nlinarith
        · push Not at hone
          have h2 := placeSum_log hγ
          rw [placeSum_eq T _ fun v hv ↦ by rw [hT v hv]; simp,
            sum_eq_single (f := fun v : T ↦ Real.log (v.1.val γ)) v₀ (fun v _ hne ↦ hone v hne)
              (fun h ↦ absurd (mem_univ _) h)] at h2
          have h3 := hCS fun v ↦ Real.log (v.val γ)
          rw [← ha] at h3
          have h4 : (∑ v : NumberField.InfinitePlace K, v.mult * Real.log (v.val γ)) ^ 2 =
              Real.log (v₀.1.val γ) ^ 2 := by
            have : ∑ v : NumberField.InfinitePlace K, v.mult * Real.log (v.val γ) =
                -Real.log (v₀.1.val γ) := by linarith
            rw [this, neg_sq]
          rw [h4] at h3
          nlinarith
      rw [div_le_iff₀ (by positivity)]
      have h5 : D ≤ D ^ 2 * L ^ 2 := by nlinarith [mul_self_nonneg (L - 1)]
      have h6 : 0.96 ≤ (a + f) * (D ^ 3 * L ^ 2) := by
        have e : (a + f) * (D ^ 3 * L ^ 2) = D * (a + f) * (D ^ 2 * L ^ 2) := by ring
        rw [e]
        have h7 : 1 ≤ D ^ 2 * L ^ 2 := hD1.trans h5
        nlinarith
      have h7 : 0 ≤ ℓ.im ^ 2 / 4 * (D ^ 3 * L ^ 2) := by positivity
      linarith

end Matveev.LogSpace
