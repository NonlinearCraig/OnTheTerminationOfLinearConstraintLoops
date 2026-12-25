module

public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.MvPolynomial
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.FiniteSupport.Basic

/-!
# Weighted lengths of vectors over a number field ([M] §13)

Blueprint M6c3a. [M] §13 measures a vector `a ∈ K^J` by weighted lengths at all places:
`‖a‖^{(σ)} = (Σ_j |a_j|²_σ q²_j)^{1/2}` at the archimedean places `σ ≤ D` and
`‖a‖^{(σ)} = max_j |a_j|_σ` at the finite places. The length is `‖a‖ = (∏_σ ‖a‖^{(σ)})^{1/D}`.
In [M]'s application (15.1) the weights are trivial at the finite places and equal at all
archimedean places, and that is all we model: one weight `w_j > 0` per coordinate.

We use Mathlib's admissible absolute values (`Height.AdmissibleAbsValues`), like `mulHeight`:
`archAbsVal` (archimedean, with multiplicity) and `nonarchAbsVal`. `wLen w a` is the **`D`-th
power** of [M]'s length, a product over the places. Then:

* **(13.3)** `|a · p|_σ ≤ ‖a‖^{(σ)}_w ‖p‖^{(σ)}_{w⁻¹}` (`abv_dot_le_wArch`, Cauchy–Schwarz) and
  `|a · p|_σ ≤ max_j |a_j|_σ max_j |p_j|_σ` at the finite places (`abv_dot_le_iSup`);
* **Lemma 13.2** `‖δε‖_w ≤ H(δ) ‖ε‖_w` (`wLen_mul_le`), where `H = mulHeight` is the
  multiplicative height of the vector `δ`, `H(δ) = exp(D h({δ_j}))` in [M]'s notation.
-/

@[expose] public section

open Height AdmissibleAbsValues Real Finset Function

namespace Matveev

variable {K : Type*} [Field K] {J : Type*} [Fintype J]

/-- The weighted Euclidean length `(Σ_j (v(a_j) w_j)²)^{1/2}` at an absolute value `v`. -/
noncomputable def wArch (w : J → ℝ) (v : AbsoluteValue K ℝ) (a : J → K) : ℝ :=
  √(∑ j, (v (a j) * w j) ^ 2)

lemma wArch_nonneg (w : J → ℝ) (v : AbsoluteValue K ℝ) (a : J → K) : 0 ≤ wArch w v a :=
  sqrt_nonneg _

lemma wArch_zero (w : J → ℝ) (v : AbsoluteValue K ℝ) : wArch w v (0 : J → K) = 0 := by
  simp [wArch]

/-- `‖δε‖^{(v)}_w ≤ max_j v(δ_j) · ‖ε‖^{(v)}_w`. -/
lemma wArch_mul_le (w : J → ℝ) (v : AbsoluteValue K ℝ) (δ ε : J → K) :
    wArch w v (δ * ε) ≤ (⨆ j, v (δ j)) * wArch w v ε := by
  unfold wArch
  have hM : 0 ≤ ⨆ j, v (δ j) := Real.iSup_nonneg_of_nonnegHomClass v _
  rw [← sqrt_sq hM, ← sqrt_mul (sq_nonneg _), mul_sum]
  refine sqrt_le_sqrt (sum_le_sum fun j _ ↦ ?_)
  have hj : v (δ j) ≤ ⨆ j, v (δ j) := Finite.le_ciSup_of_le j le_rfl
  rw [Pi.mul_apply, map_mul, mul_assoc, mul_pow, ← sq_abs (v (δ j))]
  have h0 : 0 ≤ v (δ j) := v.nonneg _
  have : |v (δ j)| ^ 2 ≤ (⨆ j, v (δ j)) ^ 2 := by
    rw [abs_of_nonneg h0]; exact pow_le_pow_left₀ h0 hj 2
  exact mul_le_mul_of_nonneg_right this (sq_nonneg _)

/-- **[M] (13.3)** at an archimedean place (Cauchy–Schwarz):
`v(Σ a_j p_j) ≤ ‖a‖^{(v)}_w ‖p‖^{(v)}_{w⁻¹}` for weights `w_j > 0`. -/
lemma abv_dot_le_wArch (w : J → ℝ) (hw : ∀ j, 0 < w j) (v : AbsoluteValue K ℝ) (a p : J → K) :
    v (∑ j, a j * p j) ≤ wArch w v a * wArch (fun j ↦ (w j)⁻¹) v p := by
  calc v (∑ j, a j * p j) ≤ ∑ j, v (a j * p j) := v.sum_le _ _
    _ = ∑ j, (v (a j) * w j) * (v (p j) * (w j)⁻¹) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [map_mul]; field_simp [(hw j).ne']
    _ ≤ _ := sum_mul_le_sqrt_mul_sqrt _ _ _

/-- **[M] (13.3)** at a nonarchimedean place: `v(Σ a_j p_j) ≤ max_j v(a_j) · max_j v(p_j)`. -/
lemma abv_dot_le_iSup {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (a p : J → K) :
    v (∑ j, a j * p j) ≤ (⨆ j, v (a j)) * ⨆ j, v (p j) := by
  have h := IsNonarchimedean.apply_sum_le (l := fun j ↦ a j * p j) hv (s := univ)
  refine h.trans ?_
  rcases isEmpty_or_nonempty J with hJ | hJ
  · simp
  have : Nonempty (univ : Finset J) := ⟨⟨hJ.some, mem_univ _⟩⟩
  refine ciSup_le fun i ↦ ?_
  rw [map_mul]
  exact mul_le_mul (Finite.le_ciSup_of_le i.1 le_rfl) (Finite.le_ciSup_of_le i.1 le_rfl)
    (v.nonneg _) (Real.iSup_nonneg_of_nonnegHomClass v _)

variable [AdmissibleAbsValues K]

/-- The weighted length `∏_{σ ≤ D} ‖a‖^{(σ)}_w · ∏_{σ > D} max_j |a_j|_σ`: the `D`-th power of
[M]'s `‖a‖_𝒬` (§13), for weights trivial at the finite places. -/
noncomputable def wLen (w : J → ℝ) (a : J → K) : ℝ :=
  (archAbsVal.map fun v ↦ wArch w v a).prod * ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (a j)

lemma wLen_nonneg (w : J → ℝ) (a : J → K) : 0 ≤ wLen w a := by
  unfold wLen
  refine mul_nonneg (Multiset.prod_map_nonneg fun v _ ↦ wArch_nonneg w v a)
    (finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)

omit [Fintype J] in
lemma hasFiniteMulSupport_iSup [Finite J] {x : J → K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal ↦ ⨆ i, v.val (x i)).HasFiniteMulSupport := by
  have : Nonempty {j // x j ≠ 0} := nonempty_subtype.mpr <| ne_iff.mp hx
  suffices (fun v : nonarchAbsVal ↦ ⨆ i : {j // x j ≠ 0}, v.val (x i)).HasFiniteMulSupport by
    convert! this with v
    obtain ⟨i, hi⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have : Nonempty J := .intro i
    refine le_antisymm (ciSup_le fun j ↦ ?_) (ciSup_le fun ⟨j, hj⟩ ↦ Finite.le_ciSup_of_le j le_rfl)
    rcases eq_or_ne (x j) 0 with h | h
    · rw [h, v.val.map_zero]
      exact Real.iSup_nonneg' ⟨⟨i, hi⟩, v.val.nonneg ..⟩
    · exact Finite.le_ciSup_of_le ⟨j, h⟩ le_rfl
  fun_prop (disch := grind)

/-- `‖0‖_w = 0` when there are archimedean places. -/
lemma wLen_zero (w : J → ℝ) (h : archAbsVal (K := K) ≠ 0) : wLen w (0 : J → K) = 0 := by
  unfold wLen
  obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero h
  rw [Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨v, hv, wArch_zero w v⟩), zero_mul]

/-- **[M] Lemma 13.2**: `‖δε‖_w ≤ H(δ) ‖ε‖_w`, with `H` the multiplicative height of the
vector `δ` (all places). -/
theorem wLen_mul_le (w : J → ℝ) (h : archAbsVal (K := K) ≠ 0) (δ ε : J → K) :
    wLen w (δ * ε) ≤ mulHeight δ * wLen w ε := by
  rcases eq_or_ne (δ * ε) 0 with h0 | h0
  · rw [h0, wLen_zero w h]
    exact mul_nonneg (mulHeight_pos δ).le (wLen_nonneg w ε)
  have hδ : δ ≠ 0 := by rintro rfl; simp at h0
  have hε : ε ≠ 0 := by rintro rfl; simp at h0
  have : Nonempty J := .intro (ne_iff.mp hδ).choose
  rw [mulHeight_eq hδ]
  unfold wLen
  have hA : (archAbsVal.map fun v ↦ wArch w v (δ * ε)).prod ≤
      (archAbsVal.map fun v ↦ ⨆ j, v (δ j)).prod * (archAbsVal.map fun v ↦ wArch w v ε).prod := by
    rw [← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ wArch_nonneg w v _)
      fun v _ ↦ wArch_mul_le w v δ ε
  have hF : ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val ((δ * ε) j) ≤
      (∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (δ j)) * ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (ε j) := by
    rw [← finprod_mul_distrib (hasFiniteMulSupport_iSup hδ) (hasFiniteMulSupport_iSup hε)]
    refine finprod_le_finprod₀ (hasFiniteMulSupport_iSup h0)
      (fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _)
      ((hasFiniteMulSupport_iSup hδ).mul (hasFiniteMulSupport_iSup hε)) fun v ↦ ?_
    refine ciSup_le fun j ↦ ?_
    rw [Pi.mul_apply, map_mul]
    exact mul_le_mul (Finite.le_ciSup_of_le j le_rfl) (Finite.le_ciSup_of_le j le_rfl)
      (v.val.nonneg _) (Real.iSup_nonneg_of_nonnegHomClass v.val _)
  have hF0 : 0 ≤ ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val ((δ * ε) j) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg_of_nonnegHomClass v.val _
  have hA0 : 0 ≤ (archAbsVal.map fun v ↦ ⨆ j, v (δ j)).prod *
      (archAbsVal.map fun v ↦ wArch w v ε).prod :=
    mul_nonneg (Multiset.prod_map_nonneg fun v _ ↦ Real.iSup_nonneg_of_nonnegHomClass v _)
      (Multiset.prod_map_nonneg fun v _ ↦ wArch_nonneg w v _)
  calc (archAbsVal.map fun v ↦ wArch w v (δ * ε)).prod *
        ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val ((δ * ε) j)
      ≤ ((archAbsVal.map fun v ↦ ⨆ j, v (δ j)).prod * (archAbsVal.map fun v ↦ wArch w v ε).prod) *
        ((∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (δ j)) * ∏ᶠ v : nonarchAbsVal, ⨆ j, v.val (ε j)) :=
        mul_le_mul hA hF hF0 hA0
    _ = _ := by ring

end Matveev

namespace Matveev

/-- A number field has archimedean places: `archAbsVal ≠ 0`. -/
lemma archAbsVal_ne_zero (K : Type*) [Field K] [NumberField K] : archAbsVal (K := K) ≠ 0 := by
  intro h
  have := NumberField.totalWeight_pos K
  simp [totalWeight, h] at this

end Matveev
