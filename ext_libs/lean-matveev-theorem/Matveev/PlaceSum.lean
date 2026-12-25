module

public import Matveev.WeightedLength
public import Mathlib.Analysis.SpecialFunctions.Log.PosLog

/-!
# Sums over all places, and the height of the exponential part ([M] (15.6))

Blueprint M6c3c2, item 3. For a field with admissible absolute values (a number field), write
`Σ_v f(v) = Σ_{v arch} f(v) + Σ_{v nonarch} f(v)` (archimedean places with multiplicity;
`placeSum`). Then:

* `Σ_v ln v(a) = 0` for `a ≠ 0` (the product formula; `placeSum_log`);
* `Σ_v |ln v(a)| = 2 · logHeight₁ a` (`placeSum_abs_log`);
* `logHeight γ = Σ_v ln max_t v(γ_t)` for a nonzero vector `γ` (`logHeight_eq_placeSum`).

**[M] (15.6)** (`logHeight_le_of_log_eq`). Let `γ_t ∈ K^*` be numbers with
`ln v(γ_t) = Σ_j μ_{t,j} ln v(α_j)` at every place, and `|μ_{t,j} + c_j| ≤ R_j`. Then
`logHeight (γ_t)_t ≤ Σ_j 2R_j · logHeight₁ α_j`. Indeed
`max_t Σ_j μ_{t,j} ln v(α_j) ≤ Σ_j (R_j |ln v(α_j)| − c_j ln v(α_j))` at each place, and the
terms with `c_j` add up to `0` by the product formula. For the exponential part
`γ_l = ᾱ^{x(l − v₀)}`, `l ∈ 𝓛₀ ⊆ 𝒲₀`, one takes `c = x v₀` and `R_j = |x|L/(2A_j)`, which gives
`logHeight ≤ n|x|L` since `logHeight₁ α_j ≤ A_j`.
-/

@[expose] public section

open Height AdmissibleAbsValues Real Finset Function

namespace Matveev

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

/-- The sum over all places, `Σ_{v arch} f(v) + Σ_{v nonarch} f(v)` (archimedean places with
multiplicity). -/
noncomputable def placeSum (f : AbsoluteValue K ℝ → ℝ) : ℝ :=
  (archAbsVal.map f).sum + ∑ᶠ v : nonarchAbsVal, f v.val

/-- `f` vanishes at all but finitely many nonarchimedean places. -/
def FinNA (f : AbsoluteValue K ℝ → ℝ) : Prop :=
  HasFiniteSupport fun v : nonarchAbsVal ↦ f v.val

lemma FinNA.add {f g : AbsoluteValue K ℝ → ℝ} (hf : FinNA f) (hg : FinNA g) :
    FinNA (fun v ↦ f v + g v) :=
  (Set.Finite.union hf hg).subset (support_add _ _)

lemma FinNA.const_mul {f : AbsoluteValue K ℝ → ℝ} (c : ℝ) (hf : FinNA f) :
    FinNA (fun v ↦ c * f v) :=
  Set.Finite.subset hf (support_mul_subset_right _ _)

lemma FinNA.sum {ι : Type*} (s : Finset ι) {F : ι → AbsoluteValue K ℝ → ℝ}
    (h : ∀ j ∈ s, FinNA (F j)) : FinNA (fun v ↦ ∑ j ∈ s, F j v) := by
  classical
  induction s using Finset.induction with
  | empty => simp [FinNA, HasFiniteSupport]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun j hj ↦ h j (mem_insert_of_mem hj))

/-- A function of `v(a)` that vanishes at `v(a) = 1` has finite support. -/
lemma FinNA.comp {a : K} (ha : a ≠ 0) {φ : ℝ → ℝ} (hφ : φ 1 = 0) :
    FinNA (fun v ↦ φ (v a)) := by
  refine Set.Finite.subset (hasFiniteMulSupport ha) fun v hv ↦ ?_
  simp only [mem_support, mem_mulSupport] at hv ⊢
  intro h; rw [h] at hv; exact hv hφ

lemma placeSum_add {f g : AbsoluteValue K ℝ → ℝ} (hf : FinNA f) (hg : FinNA g) :
    placeSum (fun v ↦ f v + g v) = placeSum f + placeSum g := by
  unfold placeSum
  rw [Multiset.sum_map_add, finsum_add_distrib hf hg]
  ring

lemma placeSum_const_mul (c : ℝ) (f : AbsoluteValue K ℝ → ℝ) :
    placeSum (fun v ↦ c * f v) = c * placeSum f := by
  simp only [placeSum, Multiset.sum_map_mul_left, mul_add, mul_finsum]

lemma placeSum_sum {ι : Type*} (s : Finset ι) {F : ι → AbsoluteValue K ℝ → ℝ}
    (h : ∀ j ∈ s, FinNA (F j)) :
    placeSum (fun v ↦ ∑ j ∈ s, F j v) = ∑ j ∈ s, placeSum (F j) := by
  classical
  induction s using Finset.induction with
  | empty => simp [placeSum]
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [placeSum_add (h a (mem_insert_self a s))
        (FinNA.sum s fun j hj ↦ h j (mem_insert_of_mem hj)),
      ih fun j hj ↦ h j (mem_insert_of_mem hj)]

lemma placeSum_mono {f g : AbsoluteValue K ℝ → ℝ} (hf : FinNA f) (hg : FinNA g)
    (h : ∀ v, f v ≤ g v) : placeSum f ≤ placeSum g := by
  unfold placeSum
  exact add_le_add (Multiset.sum_map_le_sum_map _ _ fun v _ ↦ h v)
    (finsum_le_finsum hf hg fun v ↦ h v.val)

/-- **The product formula**: `Σ_v ln v(a) = 0` for `a ≠ 0`. -/
lemma placeSum_log {a : K} (ha : a ≠ 0) : placeSum (fun v ↦ log (v a)) = 0 := by
  have h := product_formula ha
  have h0 : ∀ x ∈ archAbsVal.map (· a), x ≠ 0 := by
    intro x hx
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (AbsoluteValue.pos v ha).ne'
  have hA : (archAbsVal.map (· a)).prod ≠ 0 := left_ne_zero_of_mul_eq_one h
  have hF : ∏ᶠ v : nonarchAbsVal, v.val a ≠ 0 := right_ne_zero_of_mul_eq_one h
  have hl := congrArg log h
  rw [log_one, log_mul hA hF, log_multiset_prod h0,
    log_finprod (f := fun v : nonarchAbsVal ↦ v.val a) fun v ↦ AbsoluteValue.pos v.val ha,
    Multiset.map_map] at hl
  exact hl

/-- `Σ_v |ln v(a)| = 2 logHeight₁ a`. -/
lemma placeSum_abs_log {a : K} (ha : a ≠ 0) :
    placeSum (fun v ↦ |log (v a)|) = 2 * logHeight₁ a := by
  have e : ∀ v : AbsoluteValue K ℝ, |log (v a)| = 2 * log⁺ (v a) + (-1) * log (v a) := by
    intro v
    have := half_mul_log_add_log_abs (x := v a)
    linarith
  have hP : FinNA fun v : AbsoluteValue K ℝ ↦ log⁺ (v a) := FinNA.comp ha (by simp)
  have hL : FinNA fun v : AbsoluteValue K ℝ ↦ log (v a) := FinNA.comp ha log_one
  simp_rw [e]
  rw [placeSum_add (hP.const_mul 2) (hL.const_mul (-1)), placeSum_const_mul, placeSum_const_mul,
    placeSum_log ha, logHeight₁_eq]
  unfold placeSum
  ring

/-- `logHeight γ = Σ_v ln max_t v(γ_t)` for `γ ≠ 0`. -/
lemma logHeight_eq_placeSum {T : Type*} [Finite T] {γ : T → K} (hγ : γ ≠ 0) :
    logHeight γ = placeSum (fun v ↦ log (⨆ t, v (γ t))) := by
  obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hγ
  have : Nonempty T := ⟨t₀⟩
  have hpos : ∀ v : AbsoluteValue K ℝ, 0 < ⨆ t, v (γ t) := fun v ↦
    lt_of_lt_of_le (v.pos ht₀) (Finite.le_ciSup_of_le t₀ le_rfl)
  have h0 : ∀ x ∈ archAbsVal.map (fun v ↦ ⨆ t, v (γ t)), x ≠ 0 := by
    intro x hx
    obtain ⟨v, -, rfl⟩ := Multiset.mem_map.mp hx
    exact (hpos v).ne'
  have H : mulHeight γ ≠ 0 := mulHeight_ne_zero γ
  rw [mulHeight_eq hγ] at H
  rw [logHeight_eq_log_mulHeight, mulHeight_eq hγ, log_mul (left_ne_zero_of_mul H)
      (right_ne_zero_of_mul H), log_multiset_prod h0,
    log_finprod (f := fun v : nonarchAbsVal ↦ ⨆ t, v.val (γ t)) fun v ↦ hpos v.val,
    Multiset.map_map]
  rfl

/-- **[M] (15.6)**: if `ln v(γ_t) = Σ_j μ_{t,j} ln v(α_j)` at every place and
`|μ_{t,j} + c_j| ≤ R_j`, then `logHeight (γ_t)_t ≤ Σ_j 2R_j logHeight₁ α_j`. -/
theorem logHeight_le_of_log_eq {T : Type*} [Finite T] [Nonempty T] {ι : Type*} [Fintype ι]
    (α : ι → K) (hα : ∀ j, α j ≠ 0) (γ : T → K) (hγ : ∀ t, γ t ≠ 0) (μ : T → ι → ℝ)
    (hμ : ∀ t (v : AbsoluteValue K ℝ), log (v (γ t)) = ∑ j, μ t j * log (v (α j)))
    (c R : ι → ℝ) (hR : ∀ t j, |μ t j + c j| ≤ R j) :
    logHeight γ ≤ ∑ j, R j * (2 * logHeight₁ (α j)) := by
  obtain ⟨t₀⟩ := ‹Nonempty T›
  have hγ0 : γ ≠ 0 := fun h ↦ hγ t₀ (by rw [h]; rfl)
  rw [logHeight_eq_placeSum hγ0]
  set B : AbsoluteValue K ℝ → ℝ := fun v ↦
    ∑ j, (R j * |log (v (α j))| + (-c j) * log (v (α j))) with hB
  have hpt : ∀ v : AbsoluteValue K ℝ, log (⨆ t, v (γ t)) ≤ B v := by
    intro v
    have hpos : 0 < ⨆ t, v (γ t) :=
      lt_of_lt_of_le (v.pos (hγ t₀)) (Finite.le_ciSup_of_le t₀ le_rfl)
    rw [log_le_iff_le_exp hpos]
    refine ciSup_le fun t ↦ ?_
    rw [← exp_log (v.pos (hγ t)), exp_le_exp, hμ t v]
    refine sum_le_sum fun j _ ↦ ?_
    have h2 : |μ t j + c j| * |log (v (α j))| ≤ R j * |log (v (α j))| :=
      mul_le_mul_of_nonneg_right (hR t j) (abs_nonneg _)
    have h1 : (μ t j + c j) * log (v (α j)) ≤ R j * |log (v (α j))| := by
      rw [← abs_mul] at h2; exact (le_abs_self _).trans h2
    nlinarith
  have hFγ : FinNA fun v : AbsoluteValue K ℝ ↦ log (⨆ t, v (γ t)) := by
    refine Set.Finite.subset (hasFiniteMulSupport_iSup hγ0) fun v hv ↦ ?_
    simp only [mem_support, mem_mulSupport] at hv ⊢
    intro h; rw [h] at hv; exact hv log_one
  have hFj : ∀ j ∈ (univ : Finset ι), FinNA fun v : AbsoluteValue K ℝ ↦
      R j * |log (v (α j))| + (-c j) * log (v (α j)) := fun j _ ↦
    ((FinNA.comp (hα j) (φ := fun x ↦ |log x|) (by simp)).const_mul (R j)).add
      ((FinNA.comp (hα j) (φ := log) log_one).const_mul (-c j))
  calc placeSum (fun v ↦ log (⨆ t, v (γ t))) ≤ placeSum B :=
        placeSum_mono hFγ (FinNA.sum univ hFj) hpt
    _ = ∑ j, placeSum (fun v ↦ R j * |log (v (α j))| + (-c j) * log (v (α j))) :=
        placeSum_sum univ hFj
    _ = ∑ j, R j * (2 * logHeight₁ (α j)) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [placeSum_add ((FinNA.comp (hα j) (φ := fun x ↦ |log x|) (by simp)).const_mul (R j))
            ((FinNA.comp (hα j) (φ := log) log_one).const_mul (-c j)),
          placeSum_const_mul, placeSum_const_mul, placeSum_abs_log (hα j), placeSum_log (hα j)]
        ring

end Matveev
