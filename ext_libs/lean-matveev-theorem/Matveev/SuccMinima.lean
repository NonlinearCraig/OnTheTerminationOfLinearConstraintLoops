module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Topology.Bases

/-!
# Successive minima, by packing

A form of Minkowski's second theorem for a discrete subgroup `Γ`, not necessarily of full rank, of a
real vector space `E` of dimension `n`.

Let `B ⊆ E` be open and convex. A set `S` is a *packing* modulo `Γ` if no two points of `S` differ by an
element of `Γ ∖ 0`. Let `m_1, …, m_k` (`k` the rank of `Γ`) attain the successive minima
`λ_1 ≤ … ≤ λ_k` of `Γ` with respect to a function `g` such that `g(x − y) < t` for `x, y ∈ tB`. Then for all
large `t` there is a packing `S ⊆ tB` with

`vol S ≥ λ_1 ⋯ λ_k t^{n−k} vol B`   (`exists_minima`).

For `k = n` this is the upper bound in Minkowski's second theorem, since a packing has at most the covolume
of `Γ` as its volume. The proof is a variant of the classical argument, which compares the volumes of the images of `tB` in a torus at
consecutive minima (for the theorem, [M] refers to Cassels, *An introduction to the geometry of numbers*, Ch. VIII,
which we did not have). It keeps a set instead of a measure on a torus. While `t` grows from `λ_j` to `λ_{j+1}`, points of
`tB` can only differ by elements of `Γ` in `V = ⟨m_1, …, m_j⟩`. So it is enough to expand the packing by `t/λ_j` in a
complement of `V`, and to translate each fibre parallel to `V` in order to stay inside `tB`
(`shear_step`). The translation is constant on countably many pieces.
-/

@[expose] public section

open MeasureTheory Module Set
open scoped Pointwise

namespace Matveev.SuccMinima

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- No two points of `S` differ by a nonzero element of `Γ`. -/
def Packing (Γ : AddSubgroup E) (S : Set E) : Prop := ∀ x ∈ S, ∀ y ∈ S, x - y ∈ Γ → x = y

/-- The map that is the identity on `V` and multiplies by `d` on the complement `W`. -/
noncomputable def shear {V W : Submodule ℝ E} (h : IsCompl V W) (d : ℝ) : E →ₗ[ℝ] E :=
  LinearMap.id + (d - 1) • W.projection V h.symm

lemma det_shear {V W : Submodule ℝ E} (h : IsCompl V W) (d : ℝ) :
    LinearMap.det (shear h d) = d ^ finrank ℝ W := by
  set e := Submodule.prodEquivOfIsCompl V W h with he
  have key : shear h d = (e : (V × W) →ₗ[ℝ] E) ∘ₗ
      (LinearMap.prodMap LinearMap.id (d • LinearMap.id)) ∘ₗ (e.symm : E →ₗ[ℝ] (V × W)) := by
    ext x
    obtain ⟨⟨v, w⟩, rfl⟩ := e.surjective x
    have h1 : W.projection V h.symm (e (v, w)) = w := by
      rw [he, Submodule.coe_prodEquivOfIsCompl', map_add,
        Submodule.projection_apply_of_mem_right h.symm v.2, zero_add,
        Submodule.projection_apply_left h.symm w]
    simp only [shear, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, h1,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, LinearMap.prodMap_apply]
    rw [he, Submodule.coe_prodEquivOfIsCompl', Submodule.coe_prodEquivOfIsCompl']
    simp only [Submodule.coe_smul]
    module
  rw [key, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, one_mul, LinearMap.det_smul,
    LinearMap.det_id, mul_one]

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Expansion of a packing** transversally to `V`, see the module docstring. -/
theorem shear_step {B : Set E} (hBo : IsOpen B) (hBc : Convex ℝ B) (Γ : AddSubgroup E) {s t : ℝ}
    (hs : 0 < s) (hst : s ≤ t) (V : Submodule ℝ E)
    (hV : ∀ x ∈ t • B, ∀ y ∈ t • B, x - y ∈ Γ → x - y ∈ V) {S : Set E} (hS : MeasurableSet S)
    (hSB : S ⊆ s • B) (hpack : Packing Γ S) :
    ∃ S' : Set E, MeasurableSet S' ∧ S' ⊆ t • B ∧ Packing Γ S' ∧
      ENNReal.ofReal ((t / s) ^ (finrank ℝ E - finrank ℝ V)) * μ S ≤ μ S' := by
  obtain ⟨W, hVW⟩ := V.exists_isCompl
  have hdim : finrank ℝ W = finrank ℝ E - finrank ℝ V := by
    have := Submodule.finrank_add_eq_of_isCompl hVW
    omega
  set c := t / s with hc
  have hc1 : 1 ≤ c := by rw [hc, one_le_div hs]; exact hst
  have hc0 : 0 < c := by linarith
  set P := W.projection V hVW.symm with hP
  have hPc : Continuous P := P.continuous_of_finiteDimensional
  set L := shear hVW c⁻¹ with hL
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hLa : ∀ x, L x = x + (c⁻¹ - 1) • P x := fun x ↦ rfl
  have hPV : ∀ v ∈ V, P v = 0 := fun v hv ↦ Submodule.projection_apply_of_mem_right hVW.symm hv
  have hPP : ∀ x, P (P x) = P x := fun x ↦
    Submodule.projection_apply_of_mem_left hVW.symm (Submodule.projection_apply_mem hVW.symm x)
  have hPx : ∀ x, x - P x ∈ V := fun x ↦ by
    rw [← Submodule.projection_apply_eq_zero_iff hVW.symm, map_sub]
    change P x - P (P x) = 0
    rw [hPP, sub_self]
  have hsB : IsOpen (s • B) := hBo.smul₀ hs.ne'
  set v : ℕ → V := TopologicalSpace.denseSeq V with hv
  have hvd : DenseRange v := TopologicalSpace.denseRange_denseSeq V
  set a : ℕ → Set E := fun m ↦ {w | w + (v m : E) ∈ s • B} with ha
  have haM : ∀ m, MeasurableSet (a m) := fun m ↦
    (hsB.preimage (continuous_id.add continuous_const)).measurableSet
  set T : ℕ → Set E := fun m ↦ P ⁻¹' (disjointed a m) with hT
  have hTM : ∀ m, MeasurableSet (T m) := fun m ↦
    hPc.measurable (MeasurableSet.disjointed haM m)
  have hTdis : ∀ m m' x, x ∈ disjointed a m → x ∈ disjointed a m' → m = m' := by
    intro m m' x hx hx'
    by_contra hne
    exact Set.disjoint_left.mp (disjoint_disjointed a hne) hx hx'
  have hTcov : s • B ⊆ ⋃ m, T m := by
    intro x hx
    have h1 : ∃ m, P x + (v m : E) ∈ s • B := by
      have hO : IsOpen {u : V | P x + (u : E) ∈ s • B} :=
        hsB.preimage (continuous_const.add continuous_subtypeVal)
      have hne : ({u : V | P x + (u : E) ∈ s • B}).Nonempty :=
        ⟨⟨x - P x, hPx x⟩, by simpa using hx⟩
      obtain ⟨m, hm⟩ := hvd.exists_mem_open hO hne
      exact ⟨m, hm⟩
    obtain ⟨m, hm⟩ := h1
    have h2 : P x ∈ ⋃ m, disjointed a m := by
      rw [iUnion_disjointed]
      exact mem_iUnion.mpr ⟨m, hm⟩
    obtain ⟨m', hm'⟩ := mem_iUnion.mp h2
    exact mem_iUnion.mpr ⟨m', hm'⟩
  -- the inverse of the map `x ↦ x + (c − 1)(P x + v_m)`
  set Ψ : ℕ → E → E := fun m y ↦ L (y + -((c - 1) • (v m : E))) with hΨ
  have hPΨ : ∀ m y, P (Ψ m y) = c⁻¹ • P y := by
    intro m y
    have h1 : P (y + -((c - 1) • (v m : E))) = P y := by
      rw [map_add, map_neg, map_smul, hPV _ (v m).2, smul_zero, neg_zero, add_zero]
    simp only [hΨ, hLa, map_add P, map_smul P, hPP]
    rw [map_neg, map_smul, hPV _ (v m).2]
    module
  have hΨeq : ∀ m y, y = Ψ m y + (c - 1) • (P (Ψ m y) + (v m : E)) := by
    intro m y
    rw [hPΨ]
    have h1 : P (y + -((c - 1) • (v m : E))) = P y := by
      rw [map_add, map_neg, map_smul, hPV _ (v m).2, smul_zero, neg_zero, add_zero]
    simp only [hΨ, hLa, h1]
    have h2 : (c - 1) • c⁻¹ • P y = (1 - c⁻¹) • P y := by
      rw [smul_smul]
      congr 1
      field_simp
    rw [smul_add, h2]
    module
  set S' : Set E := ⋃ m, Ψ m ⁻¹' (S ∩ T m) with hS'
  have hΨm : ∀ m, Measurable (Ψ m) := fun m ↦
    (hLc.comp (continuous_id.add continuous_const)).measurable
  have hS'm : ∀ m, MeasurableSet (Ψ m ⁻¹' (S ∩ T m)) := fun m ↦ hΨm m (hS.inter (hTM m))
  have hS't : S' ⊆ t • B := by
    intro y hy
    obtain ⟨m, hy1, hy2⟩ := mem_iUnion.mp hy
    obtain ⟨b1, hb1, e1⟩ := hSB hy1
    have h2 : P (Ψ m y) + (v m : E) ∈ s • B := disjointed_subset a m hy2
    obtain ⟨b2, hb2, e2⟩ := h2
    have hb : c⁻¹ • b1 + (1 - c⁻¹) • b2 ∈ B :=
      hBc hb1 hb2 (by positivity) (by rw [sub_nonneg]; exact inv_le_one_of_one_le₀ hc1) (by ring)
    refine ⟨_, hb, ?_⟩
    simp only at e1 e2
    rw [hΨeq m y, ← e2, ← e1]
    have ht : t = c * s := by rw [hc]; field_simp
    have h3 : c * s * c⁻¹ = s := by field_simp
    have h4 : c * s * (1 - c⁻¹) = (c - 1) * s := by field_simp
    show t • (c⁻¹ • b1 + (1 - c⁻¹) • b2) = s • b1 + (c - 1) • (s • b2)
    rw [ht, smul_add, smul_smul, smul_smul, smul_smul, h3, h4]
  refine ⟨S', MeasurableSet.iUnion hS'm, hS't, ?_, ?_⟩
  · intro y hy y' hy' hyy
    have hyV := hV y (hS't hy) y' (hS't hy') hyy
    obtain ⟨m, hy1, hy2⟩ := mem_iUnion.mp hy
    obtain ⟨m', hy1', hy2'⟩ := mem_iUnion.mp hy'
    have hPy : P y = P y' := by
      have := hPV _ hyV
      rw [map_sub] at this
      exact sub_eq_zero.mp this
    have hPe : P (Ψ m y) = P (Ψ m' y') := by rw [hPΨ, hPΨ, hPy]
    have hmm : m = m' := by
      refine hTdis m m' (P (Ψ m y)) hy2 ?_
      rw [hPe]
      exact hy2'
    subst hmm
    have hd : Ψ m y - Ψ m y' = y - y' := by
      have h1 := hΨeq m y
      have h2 := hΨeq m y'
      rw [hPe] at h1
      calc Ψ m y - Ψ m y' = (Ψ m y + (c - 1) • (P (Ψ m y') + (v m : E))) -
            (Ψ m y' + (c - 1) • (P (Ψ m y') + (v m : E))) := by abel
        _ = y - y' := by rw [← h1, ← h2]
    have := hpack _ hy1 _ hy1' (by rw [hd]; exact hyy)
    rw [hΨeq m y, hΨeq m y', this]
  · have hdisj : Pairwise (Function.onFun Disjoint fun m ↦ Ψ m ⁻¹' (S ∩ T m)) := by
      intro m m' hne
      refine Set.disjoint_left.mpr fun y hy hy' ↦ hne ?_
      refine hTdis m m' (c⁻¹ • P y) ?_ ?_
      · rw [← hPΨ m y]; exact hy.2
      · rw [← hPΨ m' y]; exact hy'.2
    have hdet : LinearMap.det L ≠ 0 := by
      rw [hL, det_shear]
      positivity
    have hvol : ∀ m, μ (Ψ m ⁻¹' (S ∩ T m)) =
        ENNReal.ofReal (c ^ (finrank ℝ E - finrank ℝ V)) * μ (S ∩ T m) := by
      intro m
      have e1 : Ψ m ⁻¹' (S ∩ T m) =
          (fun y ↦ y + -((c - 1) • (v m : E))) ⁻¹' (L ⁻¹' (S ∩ T m)) := rfl
      rw [e1, measure_preimage_add_right, Measure.addHaar_preimage_linearMap μ hdet, hL, det_shear, hdim,
        inv_pow, inv_inv, abs_of_pos (by positivity)]
    rw [hS', measure_iUnion hdisj hS'm]
    simp only [hvol]
    rw [ENNReal.tsum_mul_left]
    gcongr
    calc μ S ≤ μ (⋃ m, S ∩ T m) := by
          refine measure_mono fun x hx ↦ ?_
          obtain ⟨m, hm⟩ := mem_iUnion.mp (hTcov (hSB hx))
          exact mem_iUnion.mpr ⟨m, hx, hm⟩
      _ ≤ ∑' m, μ (S ∩ T m) := measure_iUnion_le _

/-- **Minkowski's second theorem, packing form**, see the module docstring. -/
theorem exists_minima {B : Set E} (hBo : IsOpen B) (hBc : Convex ℝ B) (Γ : AddSubgroup E) (g : E → ℝ)
    (hg : ∀ t : ℝ, 0 < t → ∀ x ∈ t • B, ∀ y ∈ t • B, x - y ∈ Γ → g (x - y) < t)
    (hgpos : ∀ γ ∈ Γ, γ ≠ 0 → 0 < g γ) (hgfin : ∀ R : ℝ, {γ | γ ∈ Γ ∧ g γ ≤ R}.Finite)
    {k : ℕ} (hk : finrank ℝ (Submodule.span ℝ (Γ : Set E)) = k) :
    ∃ m : Fin k → E, LinearIndependent ℝ m ∧ (∀ i, m i ∈ Γ) ∧ ∃ t₀ : ℝ, ∀ t ≥ t₀,
      ∃ S : Set E, MeasurableSet S ∧ S ⊆ t • B ∧ Packing Γ S ∧
        ENNReal.ofReal ((∏ i, g (m i)) * t ^ (finrank ℝ E - k)) * μ B ≤ μ S := by
  have hkn : k ≤ finrank ℝ E := by rw [← hk]; exact Submodule.finrank_le _
  -- the least value of `g` outside a subspace
  have hmin : ∀ U : Submodule ℝ E, (∃ γ ∈ Γ, γ ∉ U) →
      ∃ γ ∈ Γ, γ ∉ U ∧ ∀ γ' ∈ Γ, γ' ∉ U → g γ ≤ g γ' := by
    rintro U ⟨γ₀, hγ₀, hU₀⟩
    have hfin : {γ | (γ ∈ Γ ∧ g γ ≤ g γ₀) ∧ γ ∉ U}.Finite := (hgfin (g γ₀)).subset fun γ h ↦ h.1
    obtain ⟨γ, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := hfin.exists_minimalFor g _ ⟨γ₀, ⟨⟨hγ₀, le_rfl⟩, hU₀⟩⟩
    refine ⟨γ, h1, h3, fun γ' h1' h3' ↦ ?_⟩
    rcases le_total (g γ) (g γ') with h | h
    · exact h
    · exact h4 ⟨⟨h1', h.trans h2⟩, h3'⟩ h
  have main : ∀ j ≤ k, ∃ m : Fin j → E, LinearIndependent ℝ m ∧ (∀ i, m i ∈ Γ) ∧ ∃ s : ℝ, 0 < s ∧
      (∀ γ ∈ Γ, γ ∉ Submodule.span ℝ (range m) → s ≤ g γ) ∧
      ∃ S : Set E, MeasurableSet S ∧ S ⊆ s • B ∧ Packing Γ S ∧
        ENNReal.ofReal ((∏ i, g (m i)) * s ^ (finrank ℝ E - j)) * μ B ≤ μ S := by
    intro j
    induction j with
    | zero =>
      intro _
      obtain ⟨s, hs, hsg⟩ : ∃ s : ℝ, 0 < s ∧ ∀ γ ∈ Γ, γ ≠ 0 → s ≤ g γ := by
        by_cases h : ∃ γ ∈ Γ, γ ∉ (⊥ : Submodule ℝ E)
        · obtain ⟨γ, h1, h2, h3⟩ := hmin ⊥ h
          refine ⟨g γ, hgpos γ h1 fun h0 ↦ h2 (by rw [h0]; exact zero_mem _), fun γ' h4 h5 ↦ ?_⟩
          exact h3 γ' h4 fun h6 ↦ h5 ((Submodule.mem_bot ℝ).mp h6)
        · push Not at h
          refine ⟨1, one_pos, fun γ h1 h2 ↦ absurd ((Submodule.mem_bot ℝ).mp (h γ h1)) h2⟩
      refine ⟨Fin.elim0, linearIndependent_empty_type, fun i ↦ i.elim0, s, hs, ?_, s • B,
        (hBo.smul₀ hs.ne').measurableSet, Subset.rfl, ?_, ?_⟩
      · intro γ h1 h2
        refine hsg γ h1 fun h0 ↦ h2 (by rw [h0]; exact zero_mem _)
      · intro x hx y hy hxy
        by_contra hne
        exact absurd (hg s hs x hx y hy hxy) (not_lt.mpr (hsg _ hxy (sub_ne_zero.mpr hne)))
      · rw [Measure.addHaar_smul, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Nat.sub_zero,
          abs_of_pos (pow_pos hs _)]
    | succ j ih =>
      intro hj
      obtain ⟨m, hm, hmΓ, s, hs, hsg, S, hSm, hSB, hSp, hSv⟩ := ih (by omega)
      have hrank : finrank ℝ (Submodule.span ℝ (range m)) = j := by
        rw [finrank_span_eq_card hm, Fintype.card_fin]
      have hex : ∃ γ ∈ Γ, γ ∉ Submodule.span ℝ (range m) := by
        by_contra! hcon
        have : Submodule.span ℝ (Γ : Set E) ≤ Submodule.span ℝ (range m) :=
          Submodule.span_le.mpr hcon
        have := Submodule.finrank_mono this
        omega
      obtain ⟨γ, hγΓ, hγU, hγmin⟩ := hmin _ hex
      have hst : s ≤ g γ := hsg γ hγΓ hγU
      have ht : 0 < g γ := hs.trans_le hst
      obtain ⟨S', hS'm, hS'B, hS'p, hS'v⟩ := shear_step μ hBo hBc Γ hs hst
        (Submodule.span ℝ (range m)) (fun x hx y hy hxy ↦ by
          by_contra hU
          exact absurd (hg _ ht x hx y hy hxy) (not_lt.mpr (hγmin _ hxy hU))) hSm hSB hSp
      refine ⟨Fin.snoc m γ, linearIndependent_finSnoc.mpr ⟨hm, hγU⟩, ?_, g γ, ht, ?_, S', hS'm, hS'B,
        hS'p, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun i ↦ ?_) i
        · rw [Fin.snoc_last]; exact hγΓ
        · rw [Fin.snoc_castSucc]; exact hmΓ i
      · intro γ' h1 h2
        refine hγmin γ' h1 fun h3 ↦ h2 (Submodule.span_mono ?_ h3)
        rintro _ ⟨i, rfl⟩
        exact ⟨i.castSucc, by rw [Fin.snoc_castSucc]⟩
      · refine le_trans ?_ hS'v
        refine le_trans (le_of_eq ?_) (mul_le_mul_right hSv _)
        rw [hrank, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        congr 2
        have e1 : finrank ℝ E - j = (finrank ℝ E - (j + 1)) + 1 := by omega
        rw [e1, div_pow, pow_succ (g γ)]
        field_simp
  obtain ⟨m, hm, hmΓ, s, hs, hsg, S, hSm, hSB, hSp, hSv⟩ := main k le_rfl
  refine ⟨m, hm, hmΓ, s, fun t hst ↦ ?_⟩
  have hrank : finrank ℝ (Submodule.span ℝ (range m)) = k := by
    rw [finrank_span_eq_card hm, Fintype.card_fin]
  have hspan : Submodule.span ℝ (range m) = Submodule.span ℝ (Γ : Set E) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_mono ?_) (by rw [hrank, hk])
    rintro _ ⟨i, rfl⟩
    exact hmΓ i
  obtain ⟨S', hS'm, hS'B, hS'p, hS'v⟩ := shear_step μ hBo hBc Γ hs hst
    (Submodule.span ℝ (range m)) (fun x _ y _ hxy ↦ by
      rw [hspan]
      exact Submodule.subset_span hxy) hSm hSB hSp
  refine ⟨S', hS'm, hS'B, hS'p, le_trans ?_ hS'v⟩
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hSv _)
  rw [hrank, ← mul_assoc, ← ENNReal.ofReal_mul (by have := hs.trans_le hst; positivity)]
  congr 2
  rw [div_pow]
  field_simp

end Matveev.SuccMinima
