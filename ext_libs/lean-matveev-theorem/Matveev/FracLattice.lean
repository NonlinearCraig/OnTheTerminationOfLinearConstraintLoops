module

public import Matveev.PlaceSum
public import Matveev.FracMult
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Northcott
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# The lattice of fractional multipowers has finite index over `ℤⁿ`

Let `α_j ∈ K` with logarithms `ℓ_j` (`exp ℓ_j = σ α_j`), linearly independent over `ℤ`. [M] §10 and [5] work in
the extended logarithmic space, with coordinates `ln|·|_v` at all the places and a logarithm at `σ`. There the
logarithms of the numbers of `K` form a lattice, so that

* vectors that are independent over `ℤ` are independent over `ℝ` (`eq_zero_of_null`);
* the lattice `𝓜ₙ` of fractional multipowers contains `ℤⁿ` with finite index (`relIndex_ne_zero`).

Both follow from Northcott's theorem (in Mathlib): only finitely many `z ∈ ℂ` of bounded modulus are logarithms
of `σ γ` with `γ ∈ K` of bounded height (`finite_logs`).
-/

@[expose] public section

open Finset Height

namespace Matveev.FracLattice

variable {K : Type*} [Field K] [NumberField K]

/-- The height of a fractional power: `D h(γ) ≤ Σ |l_k| D h(α_k)`. -/
lemma logHeight_le {ι : Type*} [Fintype ι] (α : ι → K) (hα : ∀ k, α k ≠ 0) {γ : K} (hγ : γ ≠ 0)
    (l : ι → ℝ)
    (hlog : ∀ v : AbsoluteValue K ℝ, Real.log (v γ) = ∑ k, l k * Real.log (v (α k))) :
    logHeight₁ γ ≤ ∑ k, |l k| * logHeight₁ (α k) := by
  have hfin : ∀ k ∈ (univ : Finset ι), FinNA fun v : AbsoluteValue K ℝ ↦
      |l k| * |Real.log (v (α k))| := fun k _ ↦
    (FinNA.comp (hα k) (φ := fun y ↦ |Real.log y|) (by simp)).const_mul _
  have h := placeSum_mono (FinNA.comp hγ (φ := fun y ↦ |Real.log y|) (by simp)) (FinNA.sum univ hfin)
    fun v ↦ by
      rw [hlog v]
      refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun k _ ↦ abs_mul _ _)
  rw [placeSum_abs_log hγ, placeSum_sum univ hfin] at h
  simp only [placeSum_const_mul, placeSum_abs_log (hα _)] at h
  have e : ∑ k, |l k| * (2 * logHeight₁ (α k)) = 2 * ∑ k, |l k| * logHeight₁ (α k) := by
    rw [mul_sum]
    exact sum_congr rfl fun k _ ↦ by ring
  rw [e] at h
  linarith

/-- Finitely many logarithms of bounded modulus of one number. -/
lemma finite_exp_eq (c : ℂ) (B : ℝ) : {z : ℂ | Complex.exp z = c ∧ ‖z‖ ≤ B}.Finite := by
  rcases Set.eq_empty_or_nonempty {z : ℂ | Complex.exp z = c ∧ ‖z‖ ≤ B} with h | ⟨z₀, hz₀, hB₀⟩
  · rw [h]; exact Set.finite_empty
  have hfin : (Set.Icc (-⌈B⌉) ⌈B⌉ : Set ℤ).Finite := Set.finite_Icc _ _
  refine (hfin.image fun n : ℤ ↦ z₀ + n * (2 * Real.pi * Complex.I)).subset ?_
  rintro z ⟨hz, hzB⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hz.trans hz₀.symm)
  refine ⟨n, ?_, hn.symm⟩
  have h1 : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ ≤ 2 * B := by
    have : (n : ℂ) * (2 * Real.pi * Complex.I) = z - z₀ := by rw [hn]; ring
    rw [this]
    exact (norm_sub_le _ _).trans (by linarith)
  have h2 : ‖(n : ℂ) * (2 * Real.pi * Complex.I)‖ = |(n : ℝ)| * (2 * Real.pi) := by
    simp [abs_of_pos Real.pi_pos]
  rw [h2] at h1
  have h3 : |(n : ℝ)| ≤ B := by
    have := abs_nonneg (n : ℝ)
    nlinarith [Real.pi_gt_three]
  obtain ⟨h4, h5⟩ := abs_le.mp (h3.trans (Int.le_ceil B))
  exact ⟨by exact_mod_cast h4, by exact_mod_cast h5⟩

/-- **Discreteness of the logarithms**: finitely many `z` of bounded modulus are logarithms of `σ γ` with
`γ ∈ K` of bounded height. -/
theorem finite_logs (σ : K →+* ℂ) (B : ℝ) :
    {z : ℂ | ‖z‖ ≤ B ∧ ∃ γ : K, logHeight₁ γ ≤ B ∧ Complex.exp z = σ γ}.Finite := by
  have hK : {γ : K | logHeight₁ γ ≤ B}.Finite := Northcott.finite_le B
  refine (hK.biUnion fun γ _ ↦ finite_exp_eq (σ γ) B).subset ?_
  rintro z ⟨hz, γ, hγ, he⟩
  exact Set.mem_biUnion hγ ⟨he, hz⟩

variable {ι : Type*} [Fintype ι] (σ : K →+* ℂ) (α : ι → K) (ℓ : ι → ℂ)

omit [NumberField K] [Fintype ι] in
lemma ne_zero_of_exp (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (j : ι) : α j ≠ 0 := fun h ↦ by
  have := hℓ j
  rw [h, map_zero] at this
  exact Complex.exp_ne_zero _ this

/-- A fractional multipower in a box has its logarithm in a fixed finite set. -/
lemma mem_logs (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) {l : ι → ℝ} (hl : l ∈ fracMult σ α ℓ)
    (l' : ι → ℝ) (hl' : ∀ j, |l' j| ≤ 1) (hs : ∑ j, (l j : ℂ) * ℓ j = ∑ j, (l' j : ℂ) * ℓ j)
    (hv : ∀ v : AbsoluteValue K ℝ,
      ∑ j, l j * Real.log (v (α j)) = ∑ j, l' j * Real.log (v (α j))) :
    ∑ j, (l j : ℂ) * ℓ j ∈ {z : ℂ | ‖z‖ ≤ ∑ j, (‖ℓ j‖ + logHeight₁ (α j)) ∧
      ∃ γ : K, logHeight₁ γ ≤ ∑ j, (‖ℓ j‖ + logHeight₁ (α j)) ∧ Complex.exp z = σ γ} := by
  have hh : ∀ j, 0 ≤ logHeight₁ (α j) := fun j ↦ zero_le_logHeight₁ _
  obtain ⟨γ, hγ0, he, hlog⟩ := hl
  refine ⟨?_, γ, ?_, he⟩
  · rw [hs]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    nlinarith [hl' j, norm_nonneg (ℓ j), hh j]
  · refine (logHeight_le α (ne_zero_of_exp σ α ℓ hℓ) hγ0 l' fun v ↦ (hlog v).trans (hv v)).trans
      (sum_le_sum fun j _ ↦ ?_)
    nlinarith [hl' j, norm_nonneg (ℓ j), hh j]

/-- **`ℤ`-independent logarithms are `ℝ`-independent in the extended logarithmic space.** -/
theorem eq_zero_of_null (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    (l : ι → ℝ) (hs : ∑ j, (l j : ℂ) * ℓ j = 0)
    (hv : ∀ v : AbsoluteValue K ℝ, ∑ j, l j * Real.log (v (α j)) = 0) : l = 0 := by
  -- the integer vectors near the multiples of `l`
  set b : ℕ → ι → ℤ := fun m j ↦ round (m * l j) with hb
  set Z : Set ℂ := {z : ℂ | ‖z‖ ≤ ∑ j, (‖ℓ j‖ + logHeight₁ (α j)) ∧
      ∃ γ : K, logHeight₁ γ ≤ ∑ j, (‖ℓ j‖ + logHeight₁ (α j)) ∧ Complex.exp z = σ γ} with hZ
  have hZf : Z.Finite := finite_logs σ _
  set f : (ι → ℤ) → ℂ := fun k ↦ ∑ j, (k j : ℂ) * ℓ j with hf
  have hfinj : Function.Injective f := by
    intro k k' hkk
    have h0 : ∑ j, (k j - k' j) • ℓ j = 0 := by
      simp only [zsmul_eq_mul, Int.cast_sub, sub_mul, sum_sub_distrib]
      exact sub_eq_zero.mpr hkk
    funext j
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hind _ h0 j)
  have hbZ : ∀ m, f (b m) ∈ Z := by
    intro m
    have hmem : (fun j ↦ (b m j : ℝ)) ∈ fracMult σ α ℓ :=
      intLattice_le_fracMult σ α ℓ hℓ fun j ↦ ⟨b m j, rfl⟩
    have h := mem_logs σ α ℓ hℓ hmem (fun j ↦ (b m j : ℝ) - m * l j) ?_ ?_ ?_
    · simp only [Complex.ofReal_intCast] at h
      exact h
    · intro j
      have := abs_sub_round ((m : ℝ) * l j)
      rw [abs_sub_comm] at this
      exact this.trans (by norm_num)
    · have : ∑ j, ((m : ℂ) * (l j : ℂ)) * ℓ j = 0 := by
        simp only [mul_assoc, ← mul_sum, hs, mul_zero]
      push_cast
      simp only [sub_mul, sum_sub_distrib, this, sub_zero]
    · intro v
      have : ∑ j, ((m : ℝ) * l j) * Real.log (v (α j)) = 0 := by
        simp only [mul_assoc, ← mul_sum, hv, mul_zero]
      simp only [sub_mul, sum_sub_distrib, this, sub_zero]
  have hfinite : (Set.range b).Finite := by
    refine Set.Finite.of_finite_image (f := f) (hZf.subset ?_) hfinj.injOn
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    exact hbZ m
  funext j
  by_contra hj
  have hj' : 0 < |l j| := abs_pos.mpr hj
  obtain ⟨B, hB⟩ := (hfinite.image fun k ↦ |(k j : ℝ)|).bddAbove
  obtain ⟨m, hm⟩ := exists_nat_gt ((B + 1) / |l j|)
  rw [div_lt_iff₀ hj'] at hm
  have h1 : |(b m j : ℝ)| ≤ B := hB ⟨b m, ⟨m, rfl⟩, rfl⟩
  have h2 : |(m : ℝ) * l j - b m j| ≤ 1 / 2 := abs_sub_round _
  have h3 : |(m : ℝ) * l j| ≤ |(m : ℝ) * l j - b m j| + |(b m j : ℝ)| := by
    have := abs_add_le ((m : ℝ) * l j - b m j) (b m j)
    simpa using this
  rw [abs_mul, Nat.abs_cast] at h3
  linarith

/-- Two fractional multipowers with the same logarithm are equal. -/
theorem eq_of_sum_eq (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ)
    {l l' : ι → ℝ} (hl : l - l' ∈ fracMult σ α ℓ)
    (hs : ∑ j, (l j : ℂ) * ℓ j = ∑ j, (l' j : ℂ) * ℓ j) : l = l' := by
  obtain ⟨γ, -, he, hlog⟩ := hl
  have h0 : ∑ j, ((l - l') j : ℂ) * ℓ j = 0 := by
    simp only [Pi.sub_apply, Complex.ofReal_sub, sub_mul, sum_sub_distrib, hs, sub_self]
  have hγ : γ = 1 := by
    rw [h0, Complex.exp_zero] at he
    exact σ.injective (he.symm.trans (map_one σ).symm)
  refine sub_eq_zero.mp (eq_zero_of_null σ α ℓ hℓ hind _ h0 fun v ↦ ?_)
  rw [← hlog v, hγ, map_one, Real.log_one]

/-- **The index `N = [𝓜ₙ : ℤⁿ]` is finite.** -/
theorem relIndex_ne_zero (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hind : LinearIndependent ℤ ℓ) :
    (intLattice ι).relIndex (fracMult σ α ℓ) ≠ 0 := by
  set Λ := fracMult σ α ℓ with hΛ
  set S : Set (ι → ℝ) := {l | l ∈ Λ ∧ ∀ j, |l j| ≤ 1} with hS
  have hSf : S.Finite := by
    refine Set.Finite.of_finite_image (f := fun l ↦ ∑ j, (l j : ℂ) * ℓ j)
      ((finite_logs σ (∑ j, (‖ℓ j‖ + logHeight₁ (α j)))).subset ?_) ?_
    · rintro _ ⟨l, ⟨hl, hl1⟩, rfl⟩
      exact mem_logs σ α ℓ hℓ hl l hl1 rfl fun _ ↦ rfl
    · intro l hl l' hl' h
      exact eq_of_sum_eq σ α ℓ hℓ hind (Λ.sub_mem hl.1 hl'.1) h
  have : Finite S := hSf
  have hfin : Finite (Λ ⧸ (intLattice ι).addSubgroupOf Λ) := by
    refine Finite.of_surjective
      (fun s : S ↦ (QuotientAddGroup.mk ⟨s.1, s.2.1⟩ : Λ ⧸ (intLattice ι).addSubgroupOf Λ)) ?_
    intro q
    obtain ⟨⟨l, hl⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hint : (fun j ↦ ((⌊l j⌋ : ℤ) : ℝ)) ∈ intLattice ι := fun j ↦ ⟨_, rfl⟩
    have hint' := intLattice_le_fracMult σ α ℓ hℓ hint
    refine ⟨⟨l - fun j ↦ ((⌊l j⌋ : ℤ) : ℝ), Λ.sub_mem hl hint', fun j ↦ ?_⟩, ?_⟩
    · show |l j - ⌊l j⌋| ≤ 1
      rw [abs_of_nonneg (by linarith [Int.floor_le (l j)])]
      linarith [Int.lt_floor_add_one (l j)]
    · rw [QuotientAddGroup.eq]
      show -(l - fun j ↦ ((⌊l j⌋ : ℤ) : ℝ)) + l ∈ intLattice ι
      simpa using hint
  exact AddSubgroup.index_ne_zero_of_finite

end Matveev.FracLattice
