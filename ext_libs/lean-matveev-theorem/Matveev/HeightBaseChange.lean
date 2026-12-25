module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.RingTheory.Ideal.Norm.RelNorm

/-!
# Base change of heights: the infinite places

Blueprint `docs/blueprint/height-base-change.md`, step H1. For an extension `L/K` of number
fields, the infinite places `w` of `L` over a place `v` of `K` have `Σ mult w = [L:K]·mult v`
(`sum_mult_fiber`), so products over the infinite places of `L` of functions of `w|_K` are the
`[L:K]`-th powers of the products over `K` (`prod_infinitePlace_comap`).
-/

@[expose] public section

open Finset

namespace Matveev

namespace HeightBaseChange

open NumberField NumberField.InfinitePlace

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

lemma liesOver_iff_comap (w : InfinitePlace L) (v : InfinitePlace K) :
    w.LiesOver v ↔ w.comap (algebraMap K L) = v := by
  rw [InfinitePlace.LiesOver, AbsoluteValue.liesOver_iff]
  constructor
  · intro h; ext x
    rw [comap_apply]
    exact (congrArg (fun u : AbsoluteValue K ℝ ↦ u x) h).symm.trans rfl |>.symm
  · intro h; subst h; ext x; rfl

variable [NumberField K] [NumberField L]

open scoped Classical in
/-- `Σ_{w ∣ v} mult w = [L:K]·mult v`. -/
lemma sum_mult_fiber (v : InfinitePlace K) :
    ∑ w ∈ univ.filter (fun w : InfinitePlace L ↦ w.comap (algebraMap K L) = v), w.mult =
      Module.finrank K L * v.mult := by
  classical
  have key := unramifiedPlacesOver_ncard_add_eq_finrank L v
  set s := univ.filter (fun w : InfinitePlace L ↦ w.comap (algebraMap K L) = v)
  have hu : (unramifiedPlacesOver L v).ncard = (s.filter fun w ↦ w.IsUnramified K).card := by
    rw [← Set.ncard_coe_finset]; congr 1
    ext w; simp [s, unramifiedPlacesOver, liesOver_iff_comap]
  have hr : (ramifiedPlacesOver L v).ncard = (s.filter fun w ↦ ¬ w.IsUnramified K).card := by
    rw [← Set.ncard_coe_finset]; congr 1
    ext w; simp [s, ramifiedPlacesOver, liesOver_iff_comap, IsRamified]
  rw [hu, hr] at key
  rw [← sum_filter_add_sum_filter_not s fun w ↦ w.IsUnramified K]
  have h1 : ∑ w ∈ s.filter (fun w ↦ w.IsUnramified K), w.mult =
      (s.filter fun w ↦ w.IsUnramified K).card * v.mult := by
    rw [card_eq_sum_ones, sum_mul, one_mul]
    refine sum_congr rfl fun w hw ↦ ?_
    simp only [mem_filter, s, mem_univ, true_and] at hw
    rw [← hw.1]; exact hw.2.symm
  have h2 : ∑ w ∈ s.filter (fun w ↦ ¬ w.IsUnramified K), w.mult =
      (s.filter fun w ↦ ¬ w.IsUnramified K).card * 2 := by
    rw [card_eq_sum_ones, sum_mul, one_mul]
    refine sum_congr rfl fun w hw ↦ ?_
    simp only [mem_filter, s, mem_univ, true_and] at hw
    exact mult_isComplex ⟨w, (isRamified_iff.1 hw.2).1⟩
  rw [h1, h2]
  rcases v.isReal_or_isComplex with hv | hv
  · rw [mult, ite_eq_left hv] at *; linarith
  · have h0 : (s.filter fun w ↦ ¬ w.IsUnramified K).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]
      intro w hw hram
      simp only [s, mem_filter, mem_univ, true_and] at hw
      have := (isRamified_iff.1 hram).2
      rw [hw] at this
      exact not_isReal_iff_isComplex.mpr hv this
    rw [h0] at key ⊢
    rw [mult, ite_eq_right (not_isReal_iff_isComplex.mpr hv)]
    linarith

/-- `∏_w g(w|_K)^{mult w} = (∏_v g(v)^{mult v})^{[L:K]}`. -/
lemma prod_infinitePlace_comap {M : Type*} [CommMonoid M] (g : InfinitePlace K → M) :
    ∏ w : InfinitePlace L, g (w.comap (algebraMap K L)) ^ w.mult =
      (∏ v : InfinitePlace K, g v ^ v.mult) ^ Module.finrank K L := by
  classical
  rw [← prod_fiberwise univ (fun w : InfinitePlace L ↦ w.comap (algebraMap K L)), ← prod_pow]
  refine prod_congr rfl fun v _ ↦ ?_
  have : ∏ w ∈ univ.filter (fun w : InfinitePlace L ↦ w.comap (algebraMap K L) = v),
      g (w.comap (algebraMap K L)) ^ w.mult =
      ∏ w ∈ univ.filter (fun w : InfinitePlace L ↦ w.comap (algebraMap K L) = v), g v ^ w.mult :=
    prod_congr rfl fun w hw ↦ by rw [(mem_filter.1 hw).2]
  rw [this, prod_pow_eq_pow_sum, sum_mult_fiber, ← pow_mul, mul_comm]

/-- `[L:K] = [𝓞 L : 𝓞 K]`. -/
lemma finrank_ringOfIntegers : Module.finrank (𝓞 K) (𝓞 L) = Module.finrank K L :=
  (IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L).symm

open Height in
/-- **H2**: `H(x)` over `L` is `H(x)^{[L:K]}` (`H = mulHeight₁`). -/
theorem mulHeight₁_algebraMap (x : K) :
    mulHeight₁ (algebraMap K L x) = mulHeight₁ x ^ Module.finrank K L := by
  classical
  obtain ⟨n, hn, a, ha, -⟩ := exists_nat_ne_zero_exists_integer_mul_eq_and_absNorm_span_eq_pow x
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  set t : Fin 2 → 𝓞 K := ![a, (n : 𝓞 K)] with ht
  set t' : Fin 2 → 𝓞 L := fun i ↦ algebraMap (𝓞 K) (𝓞 L) (t i) with ht'
  have hx : x = (a : K) / n := by rw [← ha]; field_simp
  have hxL : algebraMap K L x = ((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L) : L) / n := by
    rw [hx, map_div₀, map_natCast]; rfl
  have eK : ![(a : K), (n : K)] = fun i ↦ (t i : K) := by
    funext i; fin_cases i <;> simp [t]
  have eL : ![((algebraMap (𝓞 K) (𝓞 L) a : 𝓞 L) : L), (n : L)] = fun i ↦ (t' i : L) := by
    funext i; fin_cases i <;> simp [t', t]
  have h0K : (fun i ↦ (t i : K)) ≠ 0 := fun h ↦ hnK (by simpa [t] using congrFun h 1)
  have h0L : (fun i ↦ (t' i : L)) ≠ 0 := fun h ↦ hnL (by simpa [t', t] using congrFun h 1)
  rw [hxL, hx, mulHeight₁_div_eq_mulHeight, mulHeight₁_div_eq_mulHeight, eK, eL,
    NumberField.mulHeight_eq h0K, NumberField.mulHeight_eq h0L]
  -- the infinite part
  have hinf : ∏ w : InfinitePlace L, (⨆ i, w (t' i : L)) ^ w.mult =
      (∏ v : InfinitePlace K, (⨆ i, v (t i : K)) ^ v.mult) ^ Module.finrank K L := by
    rw [← prod_infinitePlace_comap (L := L) fun v : InfinitePlace K ↦ ⨆ i, v (t i : K)]
    rfl
  -- the finite part
  have hfK := absNorm_mul_finprod_finitePlace_eq_one (x := t) (fun h ↦ h0K (by
    funext i; simp [h]))
  have hfL := absNorm_mul_finprod_finitePlace_eq_one (x := t') (fun h ↦ h0L (by
    funext i; simp [h]))
  have hspan : Ideal.span (Set.range t') = (Ideal.span (Set.range t)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  rw [hspan, Ideal.absNorm_algebraMap, finrank_ringOfIntegers] at hfL
  set N := (Ideal.span (Set.range t)).absNorm with hN
  have hN0 : (N : ℝ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hfK; exact zero_ne_one hfK
  have hFK : ∏ᶠ v : FinitePlace K, ⨆ i, v (t i : K) = (N : ℝ)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right (by exact_mod_cast hfK)
  have hFL : ∏ᶠ w : FinitePlace L, ⨆ i, w (t' i : L) = ((N : ℝ) ^ Module.finrank K L)⁻¹ := by
    exact eq_inv_of_mul_eq_one_right (by exact_mod_cast hfL)
  rw [hinf, hFK, hFL, mul_pow, inv_pow]

open Height in
/-- **H3**: `[K:ℚ]·h₁(f x) = [L:ℚ]·h₁(x)` for an embedding `f : K →+* L` of number fields. -/
theorem logHeight₁_ringHom' {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    (f : K →+* L) (x : K) :
    (Module.finrank ℚ K : ℝ) * logHeight₁ (f x) = Module.finrank ℚ L * logHeight₁ x := by
  let := f.toAlgebra
  have h := mulHeight₁_algebraMap (K := K) (L := L) x
  have e : f x = algebraMap K L x := rfl
  rw [e, logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, h, Real.log_pow,
    ← Module.finrank_mul_finrank ℚ K L]
  push_cast; ring

end HeightBaseChange

end Matveev
