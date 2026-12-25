module

public import Matveev.LogSpace
public import Matveev.FracLattice
public import Matveev.MatveevConstants
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Small integer relations among logarithms ([M] (21.5))

Combines `SmallKernel.small_kernel` with the norm of `LogSpace`. The vectors are `u_j = vec (α_j) (Im ℓ_j)`, with
`‖u_j‖² ≤ (9/4) A_j²`, and `Γ` consists of the integer vectors `x` with `Σ x_j ℓ_j = 0`. For the other integer vectors
`‖Σ x_j u_j‖² ≥ 0.9/R`, `R = D³ ln²(eD)`. With `ε² = (3n/16)(r + 2)/r` this gives

`∏ X_i ≤ ½(r + 2) ((5/6)(1 + 2/r) n R)^{r/2} A₁ ⋯ Aₙ`,

and `½(r + 2) ((5/6)(1 + 2/r))^{r/2} ≤ 4 √n` for `n > r ≥ 1` (`numeric`).
-/

@[expose] public section

open Finset Height Module

namespace Matveev.SmallRelations

section Numerics

/-- `¼(r + 2)² ((5/6)(1 + 2/r))^r ≤ 16 n`. -/
lemma numeric {r n : ℕ} (hr : 1 ≤ r) (hn : r + 1 ≤ n) :
    ((r : ℝ) + 2) ^ 2 / 4 * (5 / 6 * (1 + 2 / r)) ^ r ≤ 16 * n := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hnr : (r : ℝ) + 1 ≤ n := by exact_mod_cast hn
  -- `(1 + 2/r)^r ≤ e²`
  have h1 : (1 + 2 / (r : ℝ)) ^ r ≤ 7.4 := by
    have h2 : (1 : ℝ) + 2 / r ≤ Real.exp (2 / r) := by
      have := Real.add_one_le_exp (2 / (r : ℝ))
      linarith
    have h3 : Real.exp (2 / (r : ℝ)) ^ r = Real.exp 1 ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
      congr 1
      field_simp
      norm_num
    have h4 := pow_le_pow_left₀ (by positivity) h2 r
    rw [h3] at h4
    have h5 := Real.exp_one_lt_d9
    have h6 := Real.exp_pos (1 : ℝ)
    nlinarith
  -- Bernoulli
  have h2 : 1 + (r : ℝ) * 0.2 ≤ 1.2 ^ r := by
    have := one_add_mul_le_pow (a := (0.2 : ℝ)) (by norm_num) r
    norm_num at this ⊢
    linarith
  have e : (5 / 6 * (1 + 2 / (r : ℝ))) ^ r * 1.2 ^ r = (1 + 2 / (r : ℝ)) ^ r := by
    rw [← mul_pow]
    congr 1
    ring
  set x := (5 / 6 * (1 + 2 / (r : ℝ))) ^ r with hx
  have hx0 : 0 ≤ x := by positivity
  have h3 : x * (1 + (r : ℝ) * 0.2) ≤ 7.4 :=
    (mul_le_mul_of_nonneg_left h2 hx0).trans (e.le.trans h1)
  have h4 : ((r : ℝ) + 2) ^ 2 / 4 * 7.4 ≤ 16 * (r + 1) * (1 + r * 0.2) := by nlinarith
  have h5 : 0 < 1 + (r : ℝ) * 0.2 := by positivity
  refine le_trans ?_ (by linarith : 16 * ((r : ℝ) + 1) ≤ 16 * n)
  refine le_of_mul_le_mul_right ?_ h5
  calc ((r : ℝ) + 2) ^ 2 / 4 * x * (1 + r * 0.2) = ((r : ℝ) + 2) ^ 2 / 4 * (x * (1 + r * 0.2)) := by
        ring
    _ ≤ ((r : ℝ) + 2) ^ 2 / 4 * 7.4 := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ _ := h4

end Numerics

section Rank

/-- The rank over `ℤ` and over `ℚ`. -/
lemma finrank_int_span {ι : Type*} [Finite ι] (v : ι → ℂ) :
    finrank ℤ (Submodule.span ℤ (Set.range v)) = finrank ℚ (Submodule.span ℚ (Set.range v)) := by
  have hfgZ : Module.Finite ℤ (Submodule.span ℤ (Set.range v)) :=
    Module.Finite.span_of_finite ℤ (Set.finite_range v)
  have hfgQ : Module.Finite ℚ (Submodule.span ℚ (Set.range v)) :=
    Module.Finite.span_of_finite ℚ (Set.finite_range v)
  apply le_antisymm
  · set b := Module.finBasis ℤ (Submodule.span ℤ (Set.range v)) with hb
    have h1 : LinearIndependent ℤ fun i ↦ (b i : ℂ) :=
      b.linearIndependent.map' (Submodule.subtype _) (Submodule.ker_subtype _)
    have h2 : LinearIndependent ℚ fun i ↦ (b i : ℂ) :=
      (LinearIndependent.iff_fractionRing ℤ ℚ).mp h1
    have hmem : ∀ i, (b i : ℂ) ∈ Submodule.span ℚ (Set.range v) := fun i ↦ by
      have : Submodule.span ℤ (Set.range v) ≤
          (Submodule.span ℚ (Set.range v)).restrictScalars ℤ :=
        Submodule.span_le.mpr Submodule.subset_span
      exact this (b i).2
    have h3 : LinearIndependent ℚ fun i ↦ (⟨b i, hmem i⟩ : Submodule.span ℚ (Set.range v)) :=
      LinearIndependent.of_comp (Submodule.subtype _) h2
    have := h3.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this
  · obtain ⟨f, hf, -, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ (Set.range v)
    have h1 : LinearIndependent ℤ f := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr hind
    have h2 : LinearIndependent ℤ fun i ↦
        (⟨f i, Submodule.subset_span (hf i)⟩ : Submodule.span ℤ (Set.range v)) :=
      LinearIndependent.of_comp (Submodule.subtype _) h1
    have := h2.fintype_card_le_finrank
    rwa [Fintype.card_fin] at this

variable {ι : Type*} [Fintype ι]

/-- The group of the integer relations, in `ℝ^ι`. -/
def relGroup (ℓ : ι → ℂ) : AddSubgroup (ι → ℝ) where
  carrier := {x | x ∈ intLattice ι ∧ ∑ j, (x j : ℂ) * ℓ j = 0}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨add_mem ha hb, ?_⟩
    simp only [Pi.add_apply, Complex.ofReal_add, add_mul, sum_add_distrib, ha', hb', add_zero]
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    refine ⟨neg_mem ha, ?_⟩
    simp only [Pi.neg_apply, Complex.ofReal_neg, neg_mul, sum_neg_distrib, ha', neg_zero]

/-- The inclusion `ℤ^ι → ℝ^ι`. -/
def castMap (ι : Type*) : (ι → ℤ) →ₗ[ℤ] (ι → ℝ) where
  toFun x j := x j
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp

omit [Fintype ι] in
lemma castMap_injective : Function.Injective (castMap ι) := by
  intro x y h
  funext j
  have := congrFun h j
  exact Int.cast_injective this

/-- `rank Γ = n − r`. -/
lemma finrank_relGroup (ℓ : ι → ℂ) :
    finrank ℝ (Submodule.span ℝ (relGroup ℓ : Set (ι → ℝ))) =
      Fintype.card ι - finrank ℚ (Submodule.span ℚ (Set.range ℓ)) := by
  classical
  -- the map `x ↦ Σ x_j ℓ_j` on `ℤ^ι`
  set φ : (ι → ℤ) →ₗ[ℤ] ℂ := Fintype.linearCombination ℤ ℓ with hφ
  have hφa : ∀ x, φ x = ∑ j, (x j : ℂ) * ℓ j := fun x ↦ by
    rw [hφ, Fintype.linearCombination_apply]
    exact sum_congr rfl fun j _ ↦ zsmul_eq_mul _ _
  set M : Submodule ℤ (ι → ℝ) := (LinearMap.ker φ).map (castMap ι) with hM
  have hcar : (M : Set (ι → ℝ)) = relGroup ℓ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun j ↦ ⟨y j, rfl⟩, ?_⟩
      have := LinearMap.mem_ker.mp hy
      rw [hφa] at this
      rw [← this]
      exact sum_congr rfl fun j _ ↦ by simp [castMap]
    · rintro ⟨hx, hx'⟩
      choose y hy using hx
      refine ⟨y, LinearMap.mem_ker.mpr ?_, ?_⟩
      · rw [hφa, ← hx']
        refine sum_congr rfl fun j _ ↦ ?_
        rw [hy j, Complex.ofReal_intCast]
      · funext j
        exact (hy j).symm
  have hspan : Submodule.span ℤ (relGroup ℓ : Set (ι → ℝ)) = M := by
    rw [← hcar, Submodule.span_eq]
  -- discreteness
  have hdisc : DiscreteTopology (Submodule.span ℤ (relGroup ℓ : Set (ι → ℝ))) := by
    have hle : Submodule.span ℤ (relGroup ℓ : Set (ι → ℝ)) ≤
        Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) := by
      refine Submodule.span_le.mpr fun x hx ↦ ?_
      obtain ⟨hx, -⟩ := hx
      rw [SetLike.mem_coe, (Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ]
      intro j
      obtain ⟨k, hk⟩ := hx j
      exact ⟨k, by simp [hk]⟩
    have h0 : DiscreteTopology (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι))) := inferInstance
    exact DiscreteTopology.of_subset h0 hle
  have h1 := Real.finrank_eq_int_finrank_of_discrete hdisc
  rw [Set.finrank, Set.finrank, hspan] at h1
  rw [h1, hM,
    ← (Submodule.equivMapOfInjective (castMap ι) castMap_injective (LinearMap.ker φ)).finrank_eq]
  have h2 := LinearMap.finrank_range_add_finrank_ker φ
  have h3 : LinearMap.range φ = Submodule.span ℤ (Set.range ℓ) :=
    Fintype.range_linearCombination ℤ ℓ
  rw [Module.finrank_fintype_fun_eq_card, h3, finrank_int_span] at h2
  omega

end Rank

variable {K : Type*} [Field K] [NumberField K]

/-- **[M] (21.5).** -/
theorem small_relations (σ : K →+* ℂ) {ι : Type*} [Fintype ι] (α : ι → K) (ℓ : ι → ℂ)
    (hℓ : ∀ j, Complex.exp (ℓ j) = σ (α j)) (hℓ0 : ∀ j, ℓ j ≠ 0)
    (A : ι → ℝ) (hA : ∀ j, logHeight₁ (α j) ≤ A j ∧ ‖ℓ j‖ ≤ A j)
    (r : ℕ) (hr : finrank ℚ (Submodule.span ℚ (Set.range ℓ)) = r)
    (hrn : r < Fintype.card ι) :
    ∃ (m : Fin (Fintype.card ι - r) → ι → ℤ) (X : Fin (Fintype.card ι - r) → ℝ),
      LinearIndependent ℤ m ∧ (∀ i, ∑ j, (m i j : ℂ) * ℓ j = 0) ∧
      (∀ i, 0 ≤ X i) ∧ (∀ i j, (|m i j| : ℝ) * A j ≤ X i) ∧
      ∏ i, X i ≤ Crel (Fintype.card ι) r (finrank ℚ K) * ∏ j, A j := by
  classical
  set n := Fintype.card ι with hn
  set D : ℝ := ((finrank ℚ K : ℕ) : ℝ) with hD
  have hD1 : 1 ≤ D := Nat.one_le_cast.mpr (finrank_pos (R := ℚ) (M := K))
  have hL : 0 ≤ Real.log D := Real.log_nonneg hD1
  set R := D ^ 3 * (1 + Real.log D) ^ 2 with hR
  have hR0 : 0 < R := by positivity
  have hA0 : ∀ j, 0 < A j := fun j ↦ (norm_pos_iff.mpr (hℓ0 j)).trans_le (hA j).2
  have hα := FracLattice.ne_zero_of_exp σ α ℓ hℓ
  have hn0 : 0 < n := by omega
  have hr1 : 1 ≤ r := by
    obtain ⟨j⟩ : Nonempty ι := Fintype.card_pos_iff.mp hn0
    by_contra hcon
    have h0 : finrank ℚ (Submodule.span ℚ (Set.range ℓ)) = 0 := by omega
    have hfg : Module.Finite ℚ (Submodule.span ℚ (Set.range ℓ)) :=
      Module.Finite.span_of_finite ℚ (Set.finite_range ℓ)
    have hbot := Submodule.finrank_eq_zero.mp h0
    have : ℓ j ∈ Submodule.span ℚ (Set.range ℓ) := Submodule.subset_span ⟨j, rfl⟩
    rw [hbot, Submodule.mem_bot] at this
    exact hℓ0 j this
  -- the finite places
  have hTfin : (⋃ j, Function.support fun v : AdmissibleAbsValues.nonarchAbsVal (K := K) ↦
      Real.log (v.val (α j))).Finite :=
    Set.finite_iUnion fun j ↦ FinNA.comp (hα j) (φ := Real.log) Real.log_one
  set T := hTfin.toFinset with hTdef
  have hT : ∀ v : AdmissibleAbsValues.nonarchAbsVal (K := K), v ∉ T → ∀ j, v.val (α j) = 1 := by
    intro v hv j
    by_contra hne
    refine hv (hTfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨j, ?_⟩))
    rw [Function.mem_support]
    exact Real.log_ne_zero_of_pos_of_ne_one (v.val.pos (hα j)) hne
  set u : ι → EuclideanSpace ℝ (NumberField.InfinitePlace K ⊕ (T ⊕ Unit)) :=
    fun j ↦ LogSpace.vec T (α j) (ℓ j).im with hu
  have hub : ∀ j, ‖u j‖ ^ 2 ≤ 9 / 4 * A j ^ 2 := fun j ↦
    LogSpace.norm_vec_sq_le T (hα j) (fun v hv ↦ hT v hv j) (ℓ j) (hA j).1 (hA j).2
  -- integer combinations
  have hcomb : ∀ x : ι → ℤ, SmallKernel.comb u (fun j ↦ (x j : ℝ)) =
      LogSpace.vec T (∏ j, α j ^ x j) (∑ j, (x j : ℂ) * ℓ j).im := by
    intro x
    have hlog : ∀ v : AbsoluteValue K ℝ, Real.log (v (∏ j, α j ^ x j)) =
        ∑ j, (x j : ℝ) * Real.log (v (α j)) := by
      intro v
      rw [map_prod, Real.log_prod (fun j _ ↦ by
        rw [map_zpow₀]; exact zpow_ne_zero _ (v.pos (hα j)).ne')]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [map_zpow₀, Real.log_zpow]
    ext c
    rw [SmallKernel.comb_apply, WithLp.ofLp_sum, Finset.sum_apply]
    rcases c with v | v | v
    · simp only [hu, LogSpace.vec, WithLp.ofLp_smul, Pi.smul_apply, Sum.elim_inl, smul_eq_mul, hlog,
        mul_sum]
      exact sum_congr rfl fun j _ ↦ by ring
    · simp only [hu, LogSpace.vec, WithLp.ofLp_smul, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr,
        smul_eq_mul, hlog]
    · simp only [hu, LogSpace.vec, WithLp.ofLp_smul, Pi.smul_apply, Sum.elim_inr, smul_eq_mul,
        Complex.im_sum, sum_div]
      refine sum_congr rfl fun j _ ↦ ?_
      have : ((x j : ℂ) * ℓ j).im = (x j : ℝ) * (ℓ j).im := by
        rw [← Complex.ofReal_intCast, Complex.im_ofReal_mul]
      rw [this]
      ring
  have hexp : ∀ x : ι → ℤ, Complex.exp (∑ j, (x j : ℂ) * ℓ j) = σ (∏ j, α j ^ x j) := by
    intro x
    rw [Complex.exp_sum, map_prod]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [Complex.exp_intCast_mul, hℓ j, map_zpow₀]
  have hprodT : ∀ x : ι → ℤ, ∀ v : AdmissibleAbsValues.nonarchAbsVal (K := K), v ∉ T →
      v.val (∏ j, α j ^ x j) = 1 := by
    intro x v hv
    rw [map_prod]
    refine prod_eq_one fun j _ ↦ ?_
    rw [map_zpow₀, hT v hv j, one_zpow]
  -- the group of relations
  set Γ := relGroup ℓ with hΓdef
  have hΓ : Γ ≤ intLattice ι := fun x hx ↦ hx.1
  have hΓ0 : ∀ γ ∈ Γ, SmallKernel.comb u γ = 0 := by
    rintro γ ⟨hγ, hγ0⟩
    choose x hx using hγ
    obtain rfl : γ = fun j ↦ (x j : ℝ) := funext hx
    simp only [Complex.ofReal_intCast] at hγ0
    have h1 : ∏ j, α j ^ x j = 1 := by
      refine σ.injective ?_
      rw [← hexp, hγ0, Complex.exp_zero, map_one]
    rw [hcomb, hγ0, h1, ← norm_eq_zero, ← sq_eq_zero_iff, LogSpace.norm_vec_sq]
    simp
  set δ := √(0.9 / R) with hδdef
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ2 : δ ^ 2 = 0.9 / R := Real.sq_sqrt (by positivity)
  have hsep : ∀ x ∈ intLattice ι, x ∉ Γ → δ ≤ ‖SmallKernel.comb u x‖ := by
    intro y hy hyΓ
    have hy' := hy
    choose x hx using hy
    obtain rfl : y = fun j ↦ (x j : ℝ) := funext hx
    have hne : ∑ j, (x j : ℂ) * ℓ j ≠ 0 := fun h0 ↦ hyΓ ⟨hy', by
      simp only [Complex.ofReal_intCast]; exact h0⟩
    rw [hcomb]
    refine Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩
    exact LogSpace.le_norm_vec_sq T σ (hprodT x) _ (hexp x) hne
  -- the small relations
  have hrank : finrank ℝ (Submodule.span ℝ (Γ : Set (ι → ℝ))) = n - r := by
    rw [hΓdef, finrank_relGroup, hr]
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set ε := √(3 * n / 16 * ((r + 2) / r)) with hεdef
  have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  have hε2 : ε ^ 2 = 3 * n / 16 * ((r + 2) / r) := Real.sq_sqrt (by positivity)
  obtain ⟨m, hm, hmΓ, hP⟩ := SmallKernel.small_kernel A hA0 u hub hδ Γ hΓ hΓ0 hsep hrank hε
  rw [← hn, show n - (n - r) = r by omega] at hP
  have hmint : ∀ i j, ∃ k : ℤ, m i j = k := fun i ↦ (hmΓ i).1
  choose m' hm' using hmint
  refine ⟨m', fun i ↦ ‖fun j ↦ m i j * A j‖, ?_, fun i ↦ ?_, fun i ↦ norm_nonneg _, fun i j ↦ ?_, ?_⟩
  · have h1 : LinearIndependent ℤ m := hm.restrict_scalars (by
      intro a b hab
      simpa using hab)
    have h2 : m = fun i ↦ castMap ι (m' i) := by
      funext i j
      exact hm' i j
    rw [h2] at h1
    exact LinearIndependent.of_comp (castMap ι) h1
  · have h1 := (hmΓ i).2
    simp only [hm', Complex.ofReal_intCast] at h1
    exact h1
  · have h1 := norm_le_pi_norm (fun j ↦ m i j * A j) j
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hA0 j), hm'] at h1
    exact h1
  · set P := ∏ i, ‖fun j ↦ m i j * A j‖ with hPdef
    set Ω := ∏ j, A j with hΩdef
    have hΩ : 0 < Ω := prod_pos fun j _ ↦ hA0 j
    have e1 : 1 - 9 / 4 * (n : ℝ) / (12 * ε ^ 2) = 2 / (r + 2) := by
      rw [hε2]
      have : (r : ℝ) ≠ 0 := by positivity
      field_simp
      ring
    rw [e1] at hP
    have hP' : P ≤ (r + 2) / 2 * (2 * ε / δ) ^ r * Ω := by
      have h2 : (0 : ℝ) < 2 / (r + 2) := by positivity
      refine le_of_mul_le_mul_left ?_ h2
      refine hP.trans (le_of_eq ?_)
      field_simp
    refine hP'.trans (mul_le_mul_of_nonneg_right ?_ hΩ.le)
    have hlogD : Real.log (Real.exp 1 * D) = 1 + Real.log D := by
      rw [Real.log_mul (Real.exp_pos 1).ne' (by linarith), Real.log_exp]
    have e2 : (2 * ε / δ) ^ 2 = 5 / 6 * (1 + 2 / r) * (n * R) := by
      rw [div_pow, mul_pow, hδ2, hε2]
      field_simp
      ring
    have hCrel : Crel n r D = 4 * √n * √((n * R) ^ r) := by
      rw [Crel, hlogD]
    rw [hCrel]
    refine le_of_sq_le_sq ?_ (by positivity)
    have e3 : ((r + 2) / 2 * (2 * ε / δ) ^ r : ℝ) ^ 2 =
        ((r : ℝ) + 2) ^ 2 / 4 * (5 / 6 * (1 + 2 / r)) ^ r * (n * R) ^ r := by
      rw [mul_pow, ← pow_mul, mul_comm r 2, pow_mul, e2, mul_pow]
      ring
    have e4 : (4 * √(n : ℝ) * √((n * R) ^ r)) ^ 2 = 16 * n * (n * R) ^ r := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hnR.le, Real.sq_sqrt (by positivity)]
      norm_num
    rw [e3, e4]
    exact mul_le_mul_of_nonneg_right (numeric hr1 hrn) (by positivity)

end Matveev.SmallRelations
