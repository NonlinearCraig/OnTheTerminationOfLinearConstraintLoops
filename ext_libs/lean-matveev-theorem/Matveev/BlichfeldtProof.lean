module

public import Matveev.FracMult
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.MeasureTheory.Integral.Average

/-!
# Proof of Blichfeldt's theorem, counting form

Proves `Matveev.blichfeldt_count` (formerly a cited 📌 `sorry` in `Matveev/Cited/Blichfeldt.lean`).

* `exists_count_basis`: for the lattice `L = span ℤ (range b)` with fundamental domain `F`, the
  count `c(x) = #{g ∈ L : x - g ∈ S}` has `∫_F c = vol S` (`IsAddFundamentalDomain.lintegral_eq_tsum'`),
  so by the first moment method some `x` has `c(x) ≥ vol S / vol F`.
* `blichfeldt_count'`: `Λ ⊇ ℤⁿ` of index `N` is discrete (`N Λ ⊆ ℤⁿ`) and spanning, so it is a
  `ℤ`-lattice. Its fundamental domain has volume `covolume Λ = covolume ℤⁿ / N = 1/N`
  (`ZLattice.covolume_div_covolume_eq_relIndex`).
-/

@[expose] public section

open MeasureTheory Module Submodule ZSpan

namespace Matveev

namespace BlichfeldtProof

variable {ι : Type*} [Fintype ι]

/-- Averaging the lattice point count over a fundamental domain of `span ℤ (range b)`. -/
lemma exists_count_basis (b : Basis ι ℝ (ι → ℝ)) {S : Set (ι → ℝ)}
    (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) :
    ∃ (v₀ : ι → ℝ) (P : Finset (ι → ℝ)), (↑P ⊆ S) ∧
      (∀ p ∈ P, p - v₀ ∈ span ℤ (Set.range b)) ∧
      volume S ≤ P.card * volume (fundamentalDomain b) := by
  classical
  set L := span ℤ (Set.range b) with hLdef
  set F := fundamentalDomain b with hFdef
  have hF := ZSpan.isAddFundamentalDomain b (volume : Measure (ι → ℝ))
  have : MeasurableVAdd L (ι → ℝ) := (inferInstance : MeasurableVAdd L.toAddSubgroup (ι → ℝ))
  have : VAddInvariantMeasure L (ι → ℝ) volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup (ι → ℝ) volume)
  set c : (ι → ℝ) → ENNReal := fun x ↦ ∑' g : L, S.indicator 1 ((-g) +ᵥ x) with hc
  have hmeas : ∀ g : L, Measurable fun x : ι → ℝ ↦ S.indicator (1 : (ι → ℝ) → ENNReal) ((-g) +ᵥ x) :=
    fun g ↦ (measurable_one.indicator hS).comp (measurable_const_add _)
  have hint : ∫⁻ x in F, c x = volume S := by
    rw [← lintegral_indicator_one hS, hF.lintegral_eq_tsum', lintegral_tsum
      fun g ↦ (hmeas g).aemeasurable]
  have hF0 : volume F ≠ 0 := measure_fundamentalDomain_ne_zero b
  have hFtop : volume F ≠ ⊤ := (fundamentalDomain_isBounded b).measure_lt_top.ne
  have hStop : volume S ≠ ⊤ := hSb.measure_lt_top.ne
  obtain ⟨v, hv⟩ := exists_laverage_le (μ := volume.restrict F) (f := c)
    (by rwa [Ne, Measure.restrict_eq_zero]) (by rw [hint]; exact hStop)
  rw [laverage_eq, hint, Measure.restrict_apply_univ] at hv
  -- the points counted by `c v`
  set A : Set (ι → ℝ) := (fun y ↦ -y + v) ⁻¹' S ∩ L with hA
  obtain ⟨R, hR⟩ := hSb.subset_closedBall 0
  have hAb : Bornology.IsBounded ((fun y : ι → ℝ ↦ -y + v) ⁻¹' S) := by
    refine (Metric.isBounded_closedBall (x := (0 : ι → ℝ)) (r := R + ‖v‖)).subset fun y hy ↦ ?_
    have h1 := hR hy
    rw [Metric.mem_closedBall, dist_zero_right] at h1 ⊢
    calc ‖y‖ = ‖-(-y + v) + v‖ := by congr 1; abel
      _ ≤ ‖-(-y + v)‖ + ‖v‖ := norm_add_le _ _
      _ ≤ R + ‖v‖ := by rw [norm_neg]; gcongr
  have hAfin : A.Finite := setFinite_inter b hAb
  set Af := hAfin.toFinset with hAf
  refine ⟨v, Af.image fun y ↦ -y + v, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
    exact ((Set.Finite.mem_toFinset _).mp hy).1
  · intro p hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hp
    have : y ∈ L := ((Set.Finite.mem_toFinset _).mp hy).2
    rw [show -y + v - v = -y by abel]
    exact L.neg_mem this
  · have hcard : (Af.image fun y ↦ -y + v).card = Af.card :=
      Finset.card_image_of_injective _ fun y z h ↦ neg_injective (add_right_cancel h)
    have hcv : c v = Af.card := by
      have e1 : c v = ∑' x : ι → ℝ, A.indicator 1 x := by
        rw [hc]
        simp only
        rw [show (fun g : L ↦ S.indicator (1 : (ι → ℝ) → ENNReal) ((-g) +ᵥ v)) =
            fun g : L ↦ (fun x : ι → ℝ ↦ S.indicator 1 (-x + v)) g by
          funext g; simp [Submodule.vadd_def]]
        refine (tsum_subtype (L : Set (ι → ℝ)) (fun x : ι → ℝ ↦ S.indicator 1 (-x + v))).trans ?_
        congr 1; funext x
        by_cases hx : x ∈ L <;> by_cases hs : -x + v ∈ S <;>
          simp [hA, hx, hs, Set.indicator]
      rw [e1, tsum_eq_sum (s := Af) fun x hx ↦ Set.indicator_of_notMem (by simpa [hAf] using hx) _]
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Set.indicator_of_mem ((Set.Finite.mem_toFinset _).mp hx)]
      simp
    rw [hcard, ← hcv]
    exact (ENNReal.div_le_iff hF0 hFtop).mp hv

/-- `ℤⁿ` is the `ℤ`-span of the standard basis. -/
lemma span_basisFun_eq_intLattice :
    (span ℤ (Set.range (Pi.basisFun ℝ ι))).toAddSubgroup = intLattice ι := by
  ext x
  rw [Submodule.mem_toAddSubgroup, Basis.mem_span_iff_repr_mem]
  constructor
  · intro h j
    obtain ⟨k, hk⟩ := h j
    exact ⟨k, by simpa using hk.symm⟩
  · intro h j
    obtain ⟨k, hk⟩ := h j
    exact ⟨k, by simpa using hk.symm⟩

/-- **Blichfeldt**, counting form. -/
theorem blichfeldt_count' (Λ : AddSubgroup (ι → ℝ))
    (hΛ : intLattice ι ≤ Λ) (hN : (intLattice ι).relIndex Λ ≠ 0) (S : Set (ι → ℝ))
    (hS : MeasurableSet S) (hSb : Bornology.IsBounded S) :
    ∃ (v₀ : ι → ℝ) (P : Finset (ι → ℝ)), (↑P ⊆ S) ∧ (∀ p ∈ P, p - v₀ ∈ Λ) ∧
      ((intLattice ι).relIndex Λ : ENNReal) * volume S ≤ P.card := by
  classical
  set N := (intLattice ι).relIndex Λ with hNdef
  set L₁ := span ℤ (Set.range (Pi.basisFun ℝ ι)) with hL₁
  set L : Submodule ℤ (ι → ℝ) := AddSubgroup.toIntSubmodule Λ with hLdef
  have hL₁L : L₁ ≤ L := fun x hx ↦ hΛ (by rw [← span_basisFun_eq_intLattice]; exact hx)
  have hmem : ∀ x : L, N • (x : ι → ℝ) ∈ L₁ := fun x ↦ by
    have : N • (x : ι → ℝ) ∈ intLattice ι :=
      AddSubgroup.nsmul_relIndex_mem (intLattice ι) (x.2 : (x : ι → ℝ) ∈ Λ)
    rw [← span_basisFun_eq_intLattice] at this
    exact this
  have : DiscreteTopology L := by
    refine DiscreteTopology.of_continuous_injective
      (f := fun x : L ↦ (⟨N • (x : ι → ℝ), hmem x⟩ : L₁)) ?_ ?_
    · exact (continuous_subtypeVal.const_smul N).subtype_mk _
    · intro x y h
      have h' := congrArg Subtype.val h
      simp only at h'
      ext1
      exact smul_right_injective _ hN h'
  have : IsZLattice ℝ L :=
    ⟨eq_top_iff.mpr ((IsZLattice.span_top (L := L₁)).symm.le.trans (span_mono hL₁L))⟩
  set b := (IsZLattice.basis L).ofZLatticeBasis ℝ L with hb
  have hbL : span ℤ (Set.range b) = L := (IsZLattice.basis L).ofZLatticeBasis_span ℝ
  obtain ⟨v₀, P, hPS, hPv, hvol⟩ := exists_count_basis b hS hSb
  refine ⟨v₀, P, hPS, fun p hp ↦ ?_, ?_⟩
  · have := hPv p hp
    rw [hbL] at this
    exact this
  -- `vol F = 1/N`
  have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₁ (span ℤ (Set.range b))
    (hbL ▸ hL₁L)
  have e1 : (span ℤ (Set.range b)).toAddSubgroup = Λ := by rw [hbL]; rfl
  rw [e1, hL₁, span_basisFun_eq_intLattice, ← hNdef] at hcov
  have hc1 : ZLattice.covolume L₁ = 1 := by
    rw [ZLattice.covolume_eq_measure_fundamentalDomain L₁ volume
      (ZSpan.isAddFundamentalDomain _ volume), measureReal_def, fundamentalDomain_pi_basisFun,
      volume_pi, Measure.pi_pi]
    simp
  rw [← hL₁, hc1, ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain b volume)] at hcov
  have hFtop : volume (fundamentalDomain b) ≠ ⊤ := (fundamentalDomain_isBounded b).measure_lt_top.ne
  have hNR : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hFr : volume.real (fundamentalDomain b) = (N : ℝ)⁻¹ := by
    rw [← hcov, one_div, inv_inv]
  have hF : volume (fundamentalDomain b) = (N : ENNReal)⁻¹ := by
    rw [← ENNReal.ofReal_toReal hFtop, ← measureReal_def, hFr, ENNReal.ofReal_inv_of_pos
      (by positivity), ENNReal.ofReal_natCast]
  rw [hF] at hvol
  calc (N : ENNReal) * volume S ≤ N * (P.card * (N : ENNReal)⁻¹) := by gcongr
    _ = P.card := by
      rw [mul_comm, mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast hN)
        (ENNReal.natCast_ne_top N), mul_one]

end BlichfeldtProof

end Matveev
