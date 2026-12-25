module

public import Matveev.WeightedLength
public import Matveev.HeightBaseChange
public import Mathlib.RingTheory.Algebraic.Denominator

/-!
# Base change of the weighted length

Blueprint `docs/blueprint/height-base-change.md`, steps W1–W2.
* W1 `wLen_smul`: `‖c p‖_w = ‖p‖_w` for `c ≠ 0` (product formula).
* W2 `wLen_algebraMap_int`: for `t ∈ (𝓞 K)^J ∖ 0`, `‖t‖_w` over `L` is `‖t‖_w^{[L:K]}`. The infinite
  part follows from `prod_infinitePlace_comap`, and the finite part is `1/N(span t)` with
  `N_L = N_K^{[L:K]}`.
* `wLen_ringHom'`: `‖f ∘ p‖_w^{[K:ℚ]} = ‖p‖_w^{[L:ℚ]}`, by scaling `p` to an integral vector.
-/

@[expose] public section

open Height AdmissibleAbsValues Real Finset Function NumberField

namespace Matveev

namespace HeightBaseChange

variable {J : Type*} [Fintype J]

/-- `‖c a‖^{(v)}_w = v(c)·‖a‖^{(v)}_w`. -/
lemma wArch_smul {K : Type*} [Field K] (w : J → ℝ) (v : AbsoluteValue K ℝ) (c : K) (a : J → K) :
    wArch w v (fun j ↦ c * a j) = v c * wArch w v a := by
  unfold wArch
  rw [← sqrt_sq (v.nonneg c), ← sqrt_mul (sq_nonneg _), mul_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ ?_
  rw [map_mul]; ring

/-- **W1**: `‖c a‖_w = ‖a‖_w` for `c ≠ 0`. -/
lemma wLen_smul {K : Type*} [Field K] [AdmissibleAbsValues K] (w : J → ℝ) {c : K} (hc : c ≠ 0)
    (a : J → K) : wLen w (fun j ↦ c * a j) = wLen w a := by
  rcases eq_or_ne a 0 with rfl | ha
  · congr 1; funext j; simp
  unfold wLen
  have hA : archAbsVal.map (fun v ↦ wArch w v fun j ↦ c * a j) =
      archAbsVal.map (fun v ↦ v c * wArch w v a) :=
    Multiset.map_congr rfl fun v _ ↦ wArch_smul w v c a
  have hF : (fun v : nonarchAbsVal ↦ ⨆ j, v.val (c * a j)) =
      fun v ↦ v.val c * ⨆ j, v.val (a j) := by
    funext v
    simp_rw [map_mul]
    rw [Real.mul_iSup_of_nonneg (v.val.nonneg c)]
  rw [hA, Multiset.prod_map_mul, hF,
    finprod_mul_distrib (hasFiniteMulSupport hc) (hasFiniteMulSupport_iSup ha)]
  have hpf := product_formula hc
  calc (archAbsVal.map fun v ↦ v c).prod * (archAbsVal.map fun v ↦ wArch w v a).prod *
        ((∏ᶠ v : nonarchAbsVal, v.val c) * ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (a j))
      = ((archAbsVal.map fun v ↦ v c).prod * ∏ᶠ v : nonarchAbsVal, v.val c) *
        ((archAbsVal.map fun v ↦ wArch w v a).prod *
          ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (a j)) := by ring
    _ = _ := by rw [hpf, one_mul]

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]

/-- **W2**: `‖t‖_w` over `L` is `‖t‖_w^{[L:K]}` for a nonzero integral vector `t`. -/
lemma wLen_algebraMap_int (w : J → ℝ) (t : J → 𝓞 K) (ht : t ≠ 0) :
    wLen w (fun j ↦ ((algebraMap (𝓞 K) (𝓞 L) (t j) : 𝓞 L) : L)) =
      wLen w (fun j ↦ (t j : K)) ^ Module.finrank K L := by
  classical
  set t' : J → 𝓞 L := fun j ↦ algebraMap (𝓞 K) (𝓞 L) (t j) with ht'
  have ht'0 : t' ≠ 0 := by
    intro h; apply ht; funext j
    have := congrFun h j
    simp only [t', Pi.zero_apply] at this
    exact (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L)) (by rw [this, Pi.zero_apply, map_zero])
  unfold wLen
  rw [NumberField.prod_archAbsVal_eq, NumberField.prod_archAbsVal_eq]
  -- the infinite part
  have hinf : ∏ v : InfinitePlace L, wArch w v.val (fun j ↦ (t' j : L)) ^ v.mult =
      (∏ v : InfinitePlace K, wArch w v.val (fun j ↦ (t j : K)) ^ v.mult) ^
        Module.finrank K L := by
    rw [← prod_infinitePlace_comap (L := L) fun v : InfinitePlace K ↦
      wArch w v.val (fun j ↦ (t j : K))]
    rfl
  -- the finite part
  have hfK := absNorm_mul_finprod_finitePlace_eq_one (x := t) ht
  have hfL := absNorm_mul_finprod_finitePlace_eq_one (x := t') ht'0
  have hspan : Ideal.span (Set.range t') =
      (Ideal.span (Set.range t)).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  rw [hspan, Ideal.absNorm_algebraMap, finrank_ringOfIntegers] at hfL
  set N := (Ideal.span (Set.range t)).absNorm with hN
  have hFK : ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val ((t j : K)) = (N : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by exact_mod_cast hfK)
  have hFL : ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val ((t' j : L)) = ((N : ℝ) ^ Module.finrank K L)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by exact_mod_cast hfL)
  rw [hinf, hFK, hFL, mul_pow, inv_pow]

omit [Algebra K L] in
/-- **`‖f ∘ p‖_w^{[K:ℚ]} = ‖p‖_w^{[L:ℚ]}`** for an embedding `f : K →+* L` of number fields. -/
theorem wLen_ringHom' (f : K →+* L) (w : J → ℝ) (p : J → K) :
    wLen w (fun j ↦ f (p j)) ^ Module.finrank ℚ K = wLen w p ^ Module.finrank ℚ L := by
  classical
  let := f.toAlgebra
  have hd : 0 < Module.finrank K L := Module.finrank_pos
  have hdeg : Module.finrank ℚ L = Module.finrank ℚ K * Module.finrank K L :=
    (Module.finrank_mul_finrank ℚ K L).symm
  suffices h : wLen w (fun j ↦ f (p j)) = wLen w p ^ Module.finrank K L by
    rw [h, ← pow_mul, mul_comm, hdeg]
  rcases eq_or_ne p 0 with rfl | hp
  · have : (fun j ↦ f ((0 : J → K) j)) = 0 := by funext j; simp
    rw [this, wLen_zero w (archAbsVal_ne_zero L), wLen_zero w (archAbsVal_ne_zero K),
      zero_pow hd.ne']
  -- scale `p` to an integral vector
  set n : ℕ := ∏ j, Algebra.natDenominator (p j) with hndef
  have hn : n ≠ 0 := prod_ne_zero_iff.mpr fun j _ ↦
    IsAlgebraic.natDenominator_ne_zero
      ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (.of_finite ℚ (p j)))
  have hint : ∀ j, IsIntegral ℤ ((n : K) * p j) := fun j ↦ by
    have := (Algebra.natDenominator_dvd_iff (x := p j) (n := n)).mp
      (by rw [hndef]; exact dvd_prod_of_mem (fun i ↦ Algebra.natDenominator (p i)) (mem_univ j))
    rwa [nsmul_eq_mul] at this
  set t : J → 𝓞 K := fun j ↦ ⟨(n : K) * p j, hint j⟩ with htdef
  have hnK : (n : K) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have ht : t ≠ 0 := by
    intro h
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hp
    have := congrArg (fun x : 𝓞 K ↦ (x : K)) (congrFun h j)
    change (n : K) * p j = 0 at this
    exact hj ((mul_eq_zero.mp this).resolve_left hnK)
  have hK : wLen w p = wLen w (fun j ↦ (t j : K)) := (wLen_smul w hnK p).symm
  have hL : wLen w (fun j ↦ f (p j)) =
      wLen w (fun j ↦ ((algebraMap (𝓞 K) (𝓞 L) (t j) : 𝓞 L) : L)) := by
    rw [← wLen_smul w hnL]
    congr 1; funext j
    change _ = f ((n : K) * p j)
    rw [map_mul, map_natCast]
  rw [hL, hK, wLen_algebraMap_int w t ht]

end HeightBaseChange

end Matveev
