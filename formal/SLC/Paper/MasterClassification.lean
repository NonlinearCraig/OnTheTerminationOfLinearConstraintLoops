import SLC.Theorem9
import SLC.IntegerResults
import SLC.Corollary16
import SLC.Sharp
import SLC.Paper.ComplexityClasses
import SLC.Paper.ConcreteCostModel
import SLC.Paper.DecisionComplexity
import SLC.Paper.ChainSubset
import SLC.Paper.SubsetCodes
import SLC.Paper.SubsetPairs
import SLC.Paper.Theorem45Complete
import SLC.Paper.Tiling
import SLC.Paper.Lemma30Complete
import SLC.Paper.Lemma33Complete
import SLC.Routes.RationalStabilization

/-!
# Master Classification Theorems (Theorems 1, 17, and 29)

This module assembles the paper's flagship classification results into unified
serialized theorems in `namespace SLC.Master`:

1. **Theorem 29 (`theorem29_reduction_polyBounded`, `theorem29_coNPHard`, `theorem29_complete`)**:
   - Canonical self-delimiting binary serializer `encodeSSInstance` / `decodeSSInstance`
     for `SSInstance = SLC.SubsetRows.FiniteInstance`, with round-trip decoding,
     injectivity, and converse bit-width bounds (`I.n ≤ L` and `I.Fits L`).
   - Explicit `Polynomial ℕ` output bit-length bounds in `L = (encodeSSInstance I).length`
     for both `encLoopPacked I.toLoop` and `encLoopPacked (depthLoop I)`.
   - Full semantic equivalences across `ℤ`, `ℚ`, `ℝ` for runtime and depth, plus
     `CoNPHard` and `CoNPComplete` bridges.

2. **Theorem 1 (`theorem1_part_i`, `theorem1_part_ii`, `theorem1_complete`)**:
   - Part (i): `Σ⁰₂`-completeness of integer nontermination, `Π⁰₂`-completeness of
     integer termination, the restricted 1-parameter family of Theorem 9, and
     impossibility of sound and complete c.e. finite certificates (`Corollary 16`).
   - Part (ii): `NP`-completeness of rational and real nontermination (`ratNontermLang`,
     `realNontermLang`) and `coNP`-completeness of rational and real termination
     (`ratTermLang = co ratNontermLang`, `realTermLang = co realNontermLang`).

3. **Theorem 17 (`Theorem17Classification`, `theorem17_complete`, `theorem17_exponential_bounds`)**:
   - All 6 rows × 2 columns = 12 cells of the classification table in `classification.tex`,
     including fixed-dimension bounded deterministic `PSPACE`-hardness (`boundedDetFiniteRuntimeLang`),
     binary threshold `EXPTIME`-completeness (Theorem 45), and binary integer runtime
     `coNEXPTIME`-completeness (Theorem 48 square tiling).
   - Unconditional worst-case `2^{Θ_n(L)}` lower bounds in every fixed dimension `n ≥ 2`
     across `ℤ`, `ℚ`, `ℝ` (Theorem 36) and `2^{poly(L)}` upper bounds (Theorem 32 & Lemma 33).
   - Instantiation on the concrete non-degenerate computational model `Concrete.wordCostModel`.
-/

namespace SLC.Master

open SLC.Complexity
open SLC.Complexity.Decision

/-! ## 1. Canonical Subset-Sum Serializer & Theorem 29 Complete Package -/

/-- Canonical self-delimiting binary serializer for `SSInstance`. -/
def encodeSSInstance (I : SSInstance) : Word :=
  pair (unary I.n) (pair (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a)))

/-- Total inverse decoder for `encodeSSInstance`. -/
def decodeSSInstance (w : Word) : Option SSInstance :=
  match unpair w with
  | some (wn, rest) =>
    match decodeUnary wn, unpair rest with
    | some n, some (wt, wa) =>
      match decodeNat wt, decodeList decodeNat wa with
      | some target, some as =>
        if hlen : as.length = n then
          some ⟨n, fun i => as[i.val]'(hlen ▸ i.isLt), target⟩
        else none
      | _, _ => none
    | _, _ => none
  | none => none

private theorem list_ofFn_getElem_nat {n : ℕ} (l : List ℕ) (hl : l.length = n) :
    List.ofFn (fun j : Fin n => l[j.val]'(hl ▸ j.isLt)) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i _ _
    simp

@[simp] theorem decodeSSInstance_encodeSSInstance (I : SSInstance) :
    decodeSSInstance (encodeSSInstance I) = some I := by
  unfold decodeSSInstance encodeSSInstance
  simp only [unpair_pair, decodeUnary_unary, decodeNat_encodeNat,
    decodeList_encodeList decodeNat_encodeNat]
  have hlen : (List.ofFn I.a).length = I.n := List.length_ofFn
  rw [dif_pos hlen]
  congr 1
  cases I with
  | mk n a target =>
    dsimp only at hlen ⊢
    congr 1
    funext i
    simp

theorem decodeSSInstance_eq_some_iff (w : Word) (I : SSInstance) :
    decodeSSInstance w = some I ↔ w = encodeSSInstance I := by
  constructor
  · intro hw
    unfold decodeSSInstance at hw
    cases hu0 : unpair w with
    | none => simp [hu0] at hw
    | some p0 =>
      rcases p0 with ⟨wn, rest⟩
      simp only [hu0] at hw
      cases hdn : decodeUnary wn with
      | none => simp [hdn] at hw
      | some n =>
        cases hu1 : unpair rest with
        | none => simp [hdn, hu1] at hw
        | some p1 =>
          rcases p1 with ⟨wt, wa⟩
          simp only [hdn, hu1] at hw
          cases hdt : decodeNat wt with
          | none => simp [hdt] at hw
          | some target =>
            cases hdl : decodeList decodeNat wa with
            | none => simp [hdt, hdl] at hw
            | some as =>
              simp only [hdt, hdl] at hw
              split at hw
              · rename_i hlen
                obtain rfl := Option.some.inj hw
                have hwp := pair_of_unpair hu0
                have hrp := pair_of_unpair hu1
                have hwn := (decodeUnary_eq_some_iff wn n).mp hdn
                have hwt := (decodeNat_eq_some_iff wt target).mp hdt
                have hwa := (decodeList_eq_some_iff decodeNat_eq_some_iff wa as).mp hdl
                unfold encodeSSInstance
                dsimp only
                rw [list_ofFn_getElem_nat as hlen, ← hwn, ← hwt, ← hwa, ← hrp, ← hwp]
              · simp at hw
  · rintro rfl
    exact decodeSSInstance_encodeSSInstance I

theorem encodeSSInstance_injective : Function.Injective encodeSSInstance := by
  intro I₁ I₂ h
  have hd := congrArg decodeSSInstance h
  rw [decodeSSInstance_encodeSSInstance, decodeSSInstance_encodeSSInstance] at hd
  exact Option.some.inj hd

/-- Converse bit-width bounds for `encodeSSInstance I`: `I.n ≤ L` and `I.Fits L`. -/
theorem encodeSSInstance_converse_bounds (I : SSInstance) :
    let L := (encodeSSInstance I).length
    I.n ≤ L ∧ I.Fits L := by
  intro L
  have hn : I.n ≤ L := by
    simp only [L, encodeSSInstance, length_pair, length_unary]
    omega
  have ht_len : (encodeNat I.target).length ≤ L := by
    simp only [L, encodeSSInstance, length_pair]
    omega
  have ht : I.target < 2 ^ L :=
    (lt_two_pow_length_encodeNat I.target).trans_le
      (Nat.pow_le_pow_right (by decide) ht_len)
  have ha : ∀ i : Fin I.n, I.a i < 2 ^ L := by
    intro i
    have hi_mem : I.a i ∈ List.ofFn I.a := by
      rw [List.mem_ofFn]
      exact ⟨i, rfl⟩
    have hi_list : (encodeNat (I.a i)).length ≤
        (encodeList encodeNat (List.ofFn I.a)).length :=
      mem_length_le_encodeList (enc := encodeNat) hi_mem
    have hlist_L : (encodeList encodeNat (List.ofFn I.a)).length ≤ L := by
      simp only [L, encodeSSInstance, length_pair]
      omega
    exact (lt_two_pow_length_encodeNat (I.a i)).trans_le
      (Nat.pow_le_pow_right (by decide) (hi_list.trans hlist_L))
  exact ⟨hn, ha, ht⟩

/-- Explicit polynomial bounding `(encLoopPacked I.toLoop).length` in `(encodeSSInstance I).length`. -/
noncomputable def theorem29TimeOutPoly : Polynomial ℕ :=
  packedRowsSizePoly.comp
    (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 7 * Polynomial.X + Polynomial.C 19)

/-- Explicit polynomial bounding `(encLoopPacked (depthLoop I)).length` in `(encodeSSInstance I).length`. -/
noncomputable def theorem29DepthOutPoly : Polynomial ℕ :=
  packedRowsSizePoly.comp
    (Polynomial.C 4 * Polynomial.X ^ 2 + Polynomial.C 7 * Polynomial.X + Polynomial.C 20)

theorem length_encLoopPacked_toLoop_le_poly (I : SSInstance) :
    (encLoopPacked I.toLoop).length ≤
      theorem29TimeOutPoly.eval (encodeSSInstance I).length := by
  set L := (encodeSSInstance I).length
  obtain ⟨hn, hfits⟩ := encodeSSInstance_converse_bounds I
  obtain ⟨hdim_eq, hcount_eq⟩ := SLC.SubsetRows.dimensions I.n
  have hsq : I.n * I.n ≤ L * L := Nat.mul_le_mul hn hn
  have hL : I.n ≤ L * L := hn.trans (Nat.le_mul_self L)
  have h4L : 4 * L * L = 4 * (L * L) := by ring
  have hdim_le : SLC.SubsetRows.dimension I.n ≤ 4 * L * L + 16 := by
    unfold SLC.SubsetRows.dimension
    omega
  have hcount_le : SLC.SubsetRows.count I.n ≤ 4 * L * L + 16 := by
    unfold SLC.SubsetRows.count
    omega
  have hwidth_le : SLC.SubsetRows.FiniteInstance.width I.n L ≤ 7 * L + 3 := by
    unfold SLC.SubsetRows.FiniteInstance.width
    omega
  have hA : ∀ i j, (I.toLoop.data.A i j).natAbs < 2 ^ (7 * L + 3) := by
    intro i j
    have hb := I.entry_bound hfits i (some (.inl j))
    change ((SLC.SubsetRows.asRows I.data).A i j).natAbs < _
    rw [SLC.SubsetRows.asRows_A]
    exact hb.trans_le (Nat.pow_le_pow_right (by decide) hwidth_le)
  have hB : ∀ i j, (I.toLoop.data.B i j).natAbs < 2 ^ (7 * L + 3) := by
    intro i j
    have hb := I.entry_bound hfits i (some (.inr j))
    change ((SLC.SubsetRows.asRows I.data).B i j).natAbs < _
    rw [SLC.SubsetRows.asRows_B]
    exact hb.trans_le (Nat.pow_le_pow_right (by decide) hwidth_le)
  have hc : ∀ i, (I.toLoop.data.rhs i).natAbs < 2 ^ (7 * L + 3) := by
    intro i
    exact (I.entry_bound hfits i none).trans_le (Nat.pow_le_pow_right (by decide) hwidth_le)
  have hpoly := length_encodePackedRows_le_poly I.toLoop.data hdim_le hcount_le hA hB hc
  refine hpoly.trans_eq ?_
  rw [theorem29TimeOutPoly, Polynomial.eval_comp]
  congr 1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

theorem length_encLoopPacked_depthLoop_le_poly (I : SSInstance) :
    (encLoopPacked (depthLoop I)).length ≤
      theorem29DepthOutPoly.eval (encodeSSInstance I).length := by
  set L := (encodeSSInstance I).length
  obtain ⟨hn, hfits⟩ := encodeSSInstance_converse_bounds I
  have ha : ∀ i < I.data.n, I.data.a i < 2 ^ L := by
    intro i hi
    simpa [SLC.SubsetRows.FiniteInstance.data, SLC.SubsetRows.finite,
      show i < I.n from hi] using hfits.1 ⟨i, hi⟩
  have hlen := length_encLoopPacked_depthLoop_le I L ha hfits.2
  obtain ⟨hdim_eq, hcount_eq⟩ := SLC.SubsetRows.dimensions I.n
  have hsq : I.n * I.n ≤ L * L := Nat.mul_le_mul hn hn
  have hL : I.n ≤ L * L := hn.trans (Nat.le_mul_self L)
  have h4L : 4 * L * L = 4 * (L * L) := by ring
  have hdim_le : SLC.SubsetRows.dimension I.n ≤ 4 * L * L + 16 := by
    unfold SLC.SubsetRows.dimension
    omega
  have hopt_le : Fintype.card (Option (SLC.SubsetRows.Row I.n)) ≤ 4 * L * L + 16 := by
    rw [Fintype.card_option, hcount_eq]
    omega
  have hmax_le : max (SLC.SubsetRows.dimension I.n)
      (Fintype.card (Option (SLC.SubsetRows.Row I.n))) + (6 * I.n + L + 4) ≤
      4 * L ^ 2 + 7 * L + 20 := by
    have hm : max (SLC.SubsetRows.dimension I.n)
        (Fintype.card (Option (SLC.SubsetRows.Row I.n))) ≤ 4 * L * L + 16 :=
      max_le hdim_le hopt_le
    nlinarith
  refine hlen.trans ?_
  rw [theorem29DepthOutPoly, Polynomial.eval_comp]
  apply monotone_eval_nat packedRowsSizePoly
  refine hmax_le.trans_eq ?_
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]

/-- **Theorem 29 (Semantic Equivalences & Polynomial Bit-Width Bounds)** for every
finite Subset-Sum instance `I`. -/
theorem theorem29_reduction_polyBounded (I : SSInstance) :
    ((∃ k, SLC.Chain.Cone.RationalDepth (SLC.SubsetRows.Depth.U I.data)
      (SLC.SubsetRows.Depth.V I.data) (SLC.SubsetRows.Depth.H I.data) k) ↔ ¬ I.Yes) ∧
    ((∃ k, SLC.Chain.Cone.RealDepth (SLC.SubsetRows.Depth.U I.data)
      (SLC.SubsetRows.Depth.V I.data) (SLC.SubsetRows.Depth.H I.data) k) ↔ ¬ I.Yes) ∧
    ((∃ k, SLC.Chain.Cone.IntegerDepth (SLC.SubsetRows.Depth.U I.data)
      (SLC.SubsetRows.Depth.V I.data) (SLC.SubsetRows.Depth.H I.data) k) ↔ ¬ I.Yes) ∧
    (SLC.SubsetRows.Depth.Time ℚ I.data ↔ ¬ I.Yes) ∧
    (SLC.SubsetRows.Depth.Time ℝ I.data ↔ ¬ I.Yes) ∧
    (depthLoop I ∈ SLC.Separations.C2 ↔ ¬ I.Yes) ∧
    (SLC.Saturated.FiniteDepth (ratA (depthLoop I).data) (ratB (depthLoop I).data)
      (ratC (depthLoop I).data) ↔ ¬ I.Yes) ∧
    (SLC.Saturated.FiniteDepth (realA (depthLoop I).data) (realB (depthLoop I).data)
      (realC (depthLoop I).data) ↔ ¬ I.Yes) ∧
    (SLC.Saturated.FiniteTime (ratA I.toLoop.data) (ratB I.toLoop.data)
      (ratC I.toLoop.data) ↔ ¬ I.Yes) ∧
    (SLC.Saturated.FiniteTime (realA I.toLoop.data) (realB I.toLoop.data)
      (realC I.toLoop.data) ↔ ¬ I.Yes) ∧
    SLC.CoverDecision.Both ℚ (SLC.Separations.Over ℚ (depthLoop I).data) (¬ I.Yes) ∧
    SLC.CoverDecision.Both ℝ (SLC.Separations.Over ℝ (depthLoop I).data) (¬ I.Yes) ∧
    (encLoopPacked I.toLoop).length ≤
      theorem29TimeOutPoly.eval (encodeSSInstance I).length ∧
    (encLoopPacked (depthLoop I)).length ≤
      theorem29DepthOutPoly.eval (encodeSSInstance I).length := by
  have h29 := SLC.SubsetRows.Depth.theorem29_reduction I.data
  have hy := I.yes_iff
  have hc2 : depthLoop I ∈ SLC.Separations.C2 ↔ ¬ I.Yes := depthLoop_in_C2 I
  have hcd := depthLoop_coverDecision I
  have hfdrat : SLC.Saturated.FiniteDepth (ratA (depthLoop I).data) (ratB (depthLoop I).data)
      (ratC (depthLoop I).data) ↔ ¬ I.Yes := by
    have h19 := SLC.Chain.theorem19
      (fun i => SLC.Chain.row (ratA (depthLoop I).data i))
      (fun i => SLC.Chain.row (ratB (depthLoop I).data i))
      (ratC (depthLoop I).data)
    have hEdge : SLC.Chain.Edge
        (fun i => SLC.Chain.row (ratA (depthLoop I).data i))
        (fun i => SLC.Chain.row (ratB (depthLoop I).data i))
        (ratC (depthLoop I).data) = SLC.Separations.Over ℚ (depthLoop I).data :=
      SLC.IntegerHull.relation_eq_over (depthLoop I).data
    rw [hEdge] at h19
    have hrank : SLC.Saturated.FiniteDepth (ratA (depthLoop I).data) (ratB (depthLoop I).data)
        (ratC (depthLoop I).data) ↔
        SLC.Chain.HasRanking ℚ (SLC.Separations.Over ℚ (depthLoop I).data) := by
      rw [← SLC.IntegerHull.depth_exists_iff_finiteDepth]
      constructor
      · rintro ⟨k, a, b, h⟩; exact ⟨k + 1, Nat.succ_pos k, a, b, h⟩
      · rintro ⟨d, hd, a, b, h⟩
        cases d with
        | zero => omega
        | succ k => exact ⟨k, a, b, h⟩
    exact hrank.trans (h19.1.symm.trans hcd.1.1)
  have hfdreal : SLC.Saturated.FiniteDepth (realA (depthLoop I).data) (realB (depthLoop I).data)
      (realC (depthLoop I).data) ↔ ¬ I.Yes := by
    have hcast := SLC.Saturated.finiteDepth_cast (ratA (depthLoop I).data)
      (ratB (depthLoop I).data) (ratC (depthLoop I).data)
    rw [cast_ratA_eq_realA, cast_ratB_eq_realB, cast_ratC_eq_realC] at hcast
    exact hcast.symm.trans hfdrat
  have hftrat : SLC.Saturated.FiniteTime (ratA I.toLoop.data) (ratB I.toLoop.data)
      (ratC I.toLoop.data) ↔ ¬ I.Yes := by
    have hrel : SLC.Saturated.relation (ratA I.toLoop.data) (ratB I.toLoop.data)
        (ratC I.toLoop.data) = SLC.SubsetRows.Relation (K := ℚ) I.data := by
      rw [SLC.IntegerHull.relation_eq_over]
      exact SLC.SubsetRows.asRows_over ℚ I.data
    have htime : SLC.Saturated.FiniteTime (ratA I.toLoop.data) (ratB I.toLoop.data)
        (ratC I.toLoop.data) ↔ SLC.SubsetRows.Depth.Time ℚ I.data := by
      dsimp only [SLC.Saturated.FiniteTime, SLC.SubsetRows.Depth.Time]
      rw [hrel]
      rfl
    exact htime.trans (h29.2.2.2.1.trans (not_congr hy))
  have hftreal : SLC.Saturated.FiniteTime (realA I.toLoop.data) (realB I.toLoop.data)
      (realC I.toLoop.data) ↔ ¬ I.Yes := by
    have hcast := SLC.Saturated.finiteTime_cast (ratA I.toLoop.data)
      (ratB I.toLoop.data) (ratC I.toLoop.data)
    rw [cast_ratA_eq_realA, cast_ratB_eq_realB, cast_ratC_eq_realC] at hcast
    exact hcast.symm.trans hftrat
  exact ⟨h29.1.trans (not_congr hy),
    h29.2.1.trans (not_congr hy),
    h29.2.2.1.trans (not_congr hy),
    h29.2.2.2.1.trans (not_congr hy),
    h29.2.2.2.2.trans (not_congr hy),
    hc2, hfdrat, hfdreal, hftrat, hftreal, hcd.1, hcd.2,
    length_encLoopPacked_toLoop_le_poly I,
    length_encLoopPacked_depthLoop_le_poly I⟩

/-- **Theorem 29 (`coNP`-hardness package)** on serialized `encodeSSInstance` / `encLoopPacked`. -/
theorem theorem29_coNPHard (M : CostModel)
    (hNP_SS : NPHard M (SubsetSumLang encodeSSInstance))
    (g_time : Word → Word) (p_time : M.Program) (t_time : ℕ → ℕ)
    (ht_time : PolyTime t_time) (hcomp_time : Computes M p_time g_time t_time)
    (hg_time_valid : ∀ I : SSInstance, g_time (encodeSSInstance I) = encLoopPacked I.toLoop)
    (hg_time_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encodeSSInstance I) →
      g_time x = encLoopPacked trivialC1Loop)
    (g_depth : Word → Word) (p_depth : M.Program) (t_depth : ℕ → ℕ)
    (ht_depth : PolyTime t_depth) (hcomp_depth : Computes M p_depth g_depth t_depth)
    (hg_depth_valid : ∀ I : SSInstance, g_depth (encodeSSInstance I) = encLoopPacked (depthLoop I))
    (hg_depth_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encodeSSInstance I) →
      g_depth x = encLoopPacked trivialC1Loop) :
    CoNPHard M fieldFiniteTimeRatLang ∧
    CoNPHard M fieldFiniteTimeRealLang ∧
    CoNPHard M fieldFiniteDepthRatLang ∧
    CoNPHard M fieldFiniteDepthRealLang ∧
    CoNPHard M ratCoverLang ∧
    CoNPHard M realCoverLang ∧
    CoNPHard M ratDTILang ∧
    CoNPHard M realDTILang := by
  have htime := theorem27_time_coNPHard M encodeSSInstance encodeSSInstance_injective
    hNP_SS g_time p_time t_time ht_time hcomp_time hg_time_valid hg_time_bad
  have hdepth := prop21_theorem27_depth_coNPHard M encodeSSInstance encodeSSInstance_injective
    hNP_SS g_depth p_depth t_depth ht_depth hcomp_depth hg_depth_valid hg_depth_bad
  exact ⟨htime.1, htime.2, hdepth.1, hdepth.2.1, hdepth.2.2.1, hdepth.2.2.2.1,
    hdepth.2.2.2.2.1, hdepth.2.2.2.2.2⟩

/-- **Theorem 29 Complete**: semantic reductions across `ℤ`, `ℚ`, `ℝ`, polynomial bit-width
bounds on `encodeSSInstance`, and `coNP`-completeness for all 8 field depth/time/cover/DTI
languages. -/
theorem theorem29_complete (M : CostModel)
    (hNP_SS : NPHard M (SubsetSumLang encodeSSInstance))
    (g_time : Word → Word) (p_time : M.Program) (t_time : ℕ → ℕ)
    (ht_time : PolyTime t_time) (hcomp_time : Computes M p_time g_time t_time)
    (hg_time_valid : ∀ I : SSInstance, g_time (encodeSSInstance I) = encLoopPacked I.toLoop)
    (hg_time_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encodeSSInstance I) →
      g_time x = encLoopPacked trivialC1Loop)
    (g_depth : Word → Word) (p_depth : M.Program) (t_depth : ℕ → ℕ)
    (ht_depth : PolyTime t_depth) (hcomp_depth : Computes M p_depth g_depth t_depth)
    (hg_depth_valid : ∀ I : SSInstance, g_depth (encodeSSInstance I) = encLoopPacked (depthLoop I))
    (hg_depth_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encodeSSInstance I) →
      g_depth x = encLoopPacked trivialC1Loop)
    (hMem_time : InCoNP M fieldFiniteTimeRatLang)
    (hMem_depth : InCoNP M fieldFiniteDepthRatLang) :
    (∀ I : SSInstance,
      ((∃ k, SLC.Chain.Cone.RationalDepth (SLC.SubsetRows.Depth.U I.data)
        (SLC.SubsetRows.Depth.V I.data) (SLC.SubsetRows.Depth.H I.data) k) ↔ ¬ I.Yes) ∧
      ((∃ k, SLC.Chain.Cone.RealDepth (SLC.SubsetRows.Depth.U I.data)
        (SLC.SubsetRows.Depth.V I.data) (SLC.SubsetRows.Depth.H I.data) k) ↔ ¬ I.Yes) ∧
      ((∃ k, SLC.Chain.Cone.IntegerDepth (SLC.SubsetRows.Depth.U I.data)
        (SLC.SubsetRows.Depth.V I.data) (SLC.SubsetRows.Depth.H I.data) k) ↔ ¬ I.Yes) ∧
      (SLC.SubsetRows.Depth.Time ℚ I.data ↔ ¬ I.Yes) ∧
      (SLC.SubsetRows.Depth.Time ℝ I.data ↔ ¬ I.Yes) ∧
      (encLoopPacked I.toLoop).length ≤
        theorem29TimeOutPoly.eval (encodeSSInstance I).length ∧
      (encLoopPacked (depthLoop I)).length ≤
        theorem29DepthOutPoly.eval (encodeSSInstance I).length) ∧
    CoNPComplete M fieldFiniteTimeRatLang ∧
    CoNPComplete M fieldFiniteTimeRealLang ∧
    CoNPComplete M fieldFiniteDepthRatLang ∧
    CoNPComplete M fieldFiniteDepthRealLang ∧
    CoNPComplete M ratCoverLang ∧
    CoNPComplete M realCoverLang ∧
    CoNPComplete M ratDTILang ∧
    CoNPComplete M realDTILang := by
  have hhard := theorem29_coNPHard M hNP_SS g_time p_time t_time ht_time hcomp_time
    hg_time_valid hg_time_bad g_depth p_depth t_depth ht_depth hcomp_depth
    hg_depth_valid hg_depth_bad
  have htimeC := theorem27_time_coNPComplete M hMem_time hhard.1
  have hdepthC := prop21_theorem27_depth_coNPComplete M hMem_depth hhard.2.2.1
  refine ⟨fun I => ?_, htimeC.1, htimeC.2, hdepthC.1, hdepthC.2.1,
    hdepthC.2.2.1, hdepthC.2.2.2.1, hdepthC.2.2.2.2.1, hdepthC.2.2.2.2.2⟩
  have h := theorem29_reduction_polyBounded I
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-! ## 2. Serialized Field Termination Languages & Theorem 1 Complete -/

/-- Rational nontermination on serialized `Rows n r` (`decodePackedRows`). -/
def ratNontermLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧ Nontermination (SLC.Separations.Over ℚ P)

/-- Real nontermination on serialized `Rows n r` (`decodePackedRows`). -/
def realNontermLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧ Nontermination (SLC.Separations.Over ℝ P)

/-- Rational termination (`co ratNontermLang`, so invalid words trivially terminate). -/
def ratTermLang : Lang := co ratNontermLang

/-- Real termination (`co realNontermLang`, so invalid words trivially terminate). -/
def realTermLang : Lang := co realNontermLang

private theorem packedRows_exists_loop_iff' (w : Word) (Q : SLC.Separations.Loop → Prop) :
    (∃ (n r : ℕ) (P : Rows n r), decodePackedRows w = some ⟨n, r, P⟩ ∧ Q ⟨n, r, P⟩) ↔
    (∃ L : SLC.Separations.Loop, w = encLoopPacked L ∧ Q L) := by
  constructor
  · rintro ⟨n, r, P, hw, hQ⟩
    exact ⟨⟨n, r, P⟩, (decodePackedRows_eq_some_iff w ⟨n, r, P⟩).mp hw, hQ⟩
  · rintro ⟨L, rfl, hQ⟩
    exact ⟨L.dim, L.rows, L.data, decodePackedRows_encodePackedRows L.dim L.rows L.data, hQ⟩

theorem ratNontermLang_encodePackedRows {n r : ℕ} (P : Rows n r) :
    ratNontermLang (encodePackedRows ⟨n, r, P⟩) ↔
      Nontermination (SLC.Separations.Over ℚ P) := by
  constructor
  · rintro ⟨n', r', P', hdec, hnt⟩
    rw [decodePackedRows_encodePackedRows] at hdec
    cases Option.some.inj hdec
    exact hnt
  · intro hnt
    exact ⟨n, r, P, decodePackedRows_encodePackedRows n r P, hnt⟩

theorem realNontermLang_encodePackedRows {n r : ℕ} (P : Rows n r) :
    realNontermLang (encodePackedRows ⟨n, r, P⟩) ↔
      Nontermination (SLC.Separations.Over ℝ P) := by
  constructor
  · rintro ⟨n', r', P', hdec, hnt⟩
    rw [decodePackedRows_encodePackedRows] at hdec
    cases Option.some.inj hdec
    exact hnt
  · intro hnt
    exact ⟨n, r, P, decodePackedRows_encodePackedRows n r P, hnt⟩

theorem ratTermLang_encodePackedRows {n r : ℕ} (P : Rows n r) :
    ratTermLang (encodePackedRows ⟨n, r, P⟩) ↔
      ¬ Nontermination (SLC.Separations.Over ℚ P) :=
  not_congr (ratNontermLang_encodePackedRows P)

theorem realTermLang_encodePackedRows {n r : ℕ} (P : Rows n r) :
    realTermLang (encodePackedRows ⟨n, r, P⟩) ↔
      ¬ Nontermination (SLC.Separations.Over ℝ P) :=
  not_congr (realNontermLang_encodePackedRows P)

theorem ratNontermLang_eq_loop : ratNontermLang = LoopNT_Rat encLoopPacked := by
  funext w
  exact propext (packedRows_exists_loop_iff' w (fun L => Nontermination (SLC.Separations.Over ℚ L.data)))

theorem realNontermLang_eq_loop : realNontermLang = LoopNT_Real encLoopPacked := by
  funext w
  exact propext (packedRows_exists_loop_iff' w (fun L => Nontermination (SLC.Separations.Over ℝ L.data)))

theorem ratTermLang_eq_loop : ratTermLang = LoopTerm_Rat encLoopPacked := by
  unfold ratTermLang LoopTerm_Rat
  rw [ratNontermLang_eq_loop]

theorem realTermLang_eq_loop : realTermLang = LoopTerm_Real encLoopPacked := by
  unfold realTermLang LoopTerm_Real
  rw [realNontermLang_eq_loop]

/-- **Theorem 1(i)** (Integer states): `Σ⁰₂`-completeness of nontermination,
`Π⁰₂`-completeness of termination, the restricted 1-parameter family of Theorem 9,
and impossibility of sound and complete c.e. finite certificates. -/
theorem theorem1_part_i :
    SLC.Family.SigmaComplete SLC.Coding.NT ∧
    SLC.Family.PiComplete (fun z => ¬ SLC.Coding.NT z) ∧
    (¬ SLC.Consequences.Certifiable SLC.Coding.NT) ∧
    (¬ SLC.Consequences.Certifiable fun z => ¬ SLC.Coding.NT z) ∧
    ∃ (n m : ℕ) (A : ℕ → Rows (n + 1) (m + 1)),
      SLC.Family.Specification A ∧
      (¬ SLC.Consequences.Certifiable fun p => Nontermination (A p).Step) ∧
      (¬ SLC.Consequences.Certifiable fun p => ¬ Nontermination (A p).Step) := by
  obtain ⟨hSig, hPi⟩ := SLC.theorem1_integer
  obtain ⟨hNoY, hNoN, n, m, A, hSpec, hFamNoY, hFamNoN⟩ := SLC.no_certificates
  exact ⟨hSig, hPi, hNoY, hNoN, n, m, A, hSpec, hFamNoY, hFamNoN⟩

/-- **Theorem 1(ii) Hardness**: `NP`-hardness of rational/real nontermination and
`coNP`-hardness of rational/real termination under polynomial-time many-one reductions. -/
theorem theorem1_part_ii_hard (M : CostModel)
    (hNP_SS : NPHard M (SubsetSumLang encodeSSInstance))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance, g (encodeSSInstance I) = encLoopPacked I.toLoop)
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encodeSSInstance I) →
      g x = encLoopPacked trivialC1Loop) :
    NPHard M ratNontermLang ∧
    NPHard M realNontermLang ∧
    CoNPHard M ratTermLang ∧
    CoNPHard M realTermLang := by
  have h := theorem1_13_loop_npHard M encodeSSInstance encLoopPacked
    encodeSSInstance_injective encLoopPacked_injective hNP_SS g p t ht hcomp hg_valid hg_bad
  rw [← ratNontermLang_eq_loop, ← realNontermLang_eq_loop,
    ← ratTermLang_eq_loop, ← realTermLang_eq_loop] at h
  exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- **Theorem 1(ii)** (Rational and real states): `NP`-completeness of nontermination and
`coNP`-completeness of termination (`co` duality on `ratTermLang = co ratNontermLang`). -/
theorem theorem1_part_ii (M : CostModel)
    (hNP_SS : NPHard M (SubsetSumLang encodeSSInstance))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance, g (encodeSSInstance I) = encLoopPacked I.toLoop)
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encodeSSInstance I) →
      g x = encLoopPacked trivialC1Loop)
    (hNP_rat : InNP M ratNontermLang)
    (hNP_real : InNP M realNontermLang) :
    NPComplete M ratNontermLang ∧
    NPComplete M realNontermLang ∧
    CoNPComplete M ratTermLang ∧
    CoNPComplete M realTermLang := by
  obtain ⟨hrat_h, hreal_h, _, _⟩ := theorem1_part_ii_hard M hNP_SS g p t ht hcomp hg_valid hg_bad
  have hrat_c : NPComplete M ratNontermLang := ⟨hNP_rat, hrat_h⟩
  have hreal_c : NPComplete M realNontermLang := ⟨hNP_real, hreal_h⟩
  exact ⟨hrat_c, hreal_c,
    (coNPComplete_co_iff_npComplete M).mpr hrat_c,
    (coNPComplete_co_iff_npComplete M).mpr hreal_c⟩

/-- **Theorem 1 Complete**: combined statement of Theorem 1(i) (integer arithmetical
hierarchy completeness, Theorem 9 restricted family, and certificate impossibility)
and Theorem 1(ii) (rational and real `NP`/`coNP`-completeness). -/
theorem theorem1_complete (M : CostModel)
    (hNP_SS : NPHard M (SubsetSumLang encodeSSInstance))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance, g (encodeSSInstance I) = encLoopPacked I.toLoop)
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encodeSSInstance I) →
      g x = encLoopPacked trivialC1Loop)
    (hNP_rat : InNP M ratNontermLang)
    (hNP_real : InNP M realNontermLang) :
    (SLC.Family.SigmaComplete SLC.Coding.NT ∧
     SLC.Family.PiComplete (fun z => ¬ SLC.Coding.NT z) ∧
     (¬ SLC.Consequences.Certifiable SLC.Coding.NT) ∧
     (¬ SLC.Consequences.Certifiable fun z => ¬ SLC.Coding.NT z) ∧
     ∃ (n m : ℕ) (A : ℕ → Rows (n + 1) (m + 1)),
       SLC.Family.Specification A ∧
       (¬ SLC.Consequences.Certifiable fun p => Nontermination (A p).Step) ∧
       (¬ SLC.Consequences.Certifiable fun p => ¬ Nontermination (A p).Step)) ∧
    (NPComplete M ratNontermLang ∧
     NPComplete M realNontermLang ∧
     CoNPComplete M ratTermLang ∧
     CoNPComplete M realTermLang) :=
  ⟨theorem1_part_i, theorem1_part_ii M hNP_SS g p t ht hcomp hg_valid hg_bad hNP_rat hNP_real⟩

/-! ## 3. Serialized Languages for Rows 2, 5, and 6 of Theorem 17 -/

/-! ### Row 2: Termination and `D = ∞` over `ℚ` and `ℝ` (`DP`-complete) -/

/-- Rational termination without finite ranking depth (`ratTermLang ∧ co fieldFiniteDepthRatLang`). -/
def ratTermInfDepthLang : Lang :=
  fun w => ratTermLang w ∧ ¬ fieldFiniteDepthRatLang w

/-- Real termination without finite ranking depth (`realTermLang ∧ co fieldFiniteDepthRealLang`). -/
def realTermInfDepthLang : Lang :=
  fun w => realTermLang w ∧ ¬ fieldFiniteDepthRealLang w

theorem ratTermInfDepthLang_inDP (M : CostModel)
    (hNP_rat : InNP M ratNontermLang)
    (hCoNP_depth : InCoNP M fieldFiniteDepthRatLang) :
    InDP M ratTermInfDepthLang := by
  refine ⟨co fieldFiniteDepthRatLang, ratTermLang, hCoNP_depth, ?_, fun x => and_comm⟩
  simpa [InCoNP, ratTermLang, co_co] using hNP_rat

theorem realTermInfDepthLang_inDP (M : CostModel)
    (hNP_real : InNP M realNontermLang)
    (hCoNP_depth : InCoNP M fieldFiniteDepthRealLang) :
    InDP M realTermInfDepthLang := by
  refine ⟨co fieldFiniteDepthRealLang, realTermLang, hCoNP_depth, ?_, fun x => and_comm⟩
  simpa [InCoNP, realTermLang, co_co] using hNP_real

private theorem fieldFiniteDepthRatLang_loop_iff (L : SLC.Separations.Loop) :
    fieldFiniteDepthRatLang (encLoopPacked L) ↔ L ∈ SLC.Separations.C2 := by
  rw [fieldFiniteDepthRatLang_eq_loop]
  constructor
  · rintro ⟨L', heq, hL'⟩
    obtain rfl := encLoopPacked_injective heq
    exact hL'
  · intro hL
    exact ⟨L, rfl, hL⟩

private theorem fieldFiniteDepthRealLang_loop_iff (L : SLC.Separations.Loop) :
    fieldFiniteDepthRealLang (encLoopPacked L) ↔ L ∈ SLC.Separations.C2 := by
  rw [← fieldFiniteDepthRatLang_eq_real]
  exact fieldFiniteDepthRatLang_loop_iff L

private theorem ratTermInfDepthLang_loop_iff (L : SLC.Separations.Loop) :
    ratTermInfDepthLang (encLoopPacked L) ↔
      L ∈ SLC.SubsetRows.level 3 \ SLC.SubsetRows.level 1 := by
  change (ratTermLang (encodePackedRows ⟨L.dim, L.rows, L.data⟩) ∧
    ¬ fieldFiniteDepthRatLang (encLoopPacked L)) ↔ _
  rw [ratTermLang_encodePackedRows, fieldFiniteDepthRatLang_loop_iff]
  rfl

private theorem realTermInfDepthLang_loop_iff (L : SLC.Separations.Loop) :
    realTermInfDepthLang (encLoopPacked L) ↔
      L ∈ SLC.SubsetRows.level 2 \ SLC.SubsetRows.level 1 := by
  change (realTermLang (encodePackedRows ⟨L.dim, L.rows, L.data⟩) ∧
    ¬ fieldFiniteDepthRealLang (encLoopPacked L)) ↔ _
  rw [realTermLang_encodePackedRows, fieldFiniteDepthRealLang_loop_iff]
  rfl

theorem theorem17_row2_fields_dpHard (M : CostModel)
    (hNP_SS : NPHard M (SubsetSumLang encodeSSInstance))
    (hCoNP_SS : CoNPHard M (SubsetSumNoLang encodeSSInstance))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I J : SSInstance,
      g (pair (encodeSSInstance I) (encodeSSInstance J)) =
        encLoopPacked (SLC.SubsetRows.pairLoop I J 1))
    (hg_bad : ∀ z : Word, (¬ ∃ I J : SSInstance, z = pair (encodeSSInstance I) (encodeSSInstance J)) →
      g z = encLoopPacked trivialC1Loop) :
    DPHard M ratTermInfDepthLang ∧ DPHard M realTermInfDepthLang := by
  have hred_rat : PolyReducible M
      (Wedge (SubsetSumLang encodeSSInstance) (SubsetSumNoLang encodeSSInstance))
      ratTermInfDepthLang := by
    refine ⟨g, p, t, ht, hcomp, fun z => ?_⟩
    by_cases hz : ∃ I J : SSInstance, z = pair (encodeSSInstance I) (encodeSSInstance J)
    · obtain ⟨I, J, rfl⟩ := hz
      rw [wedge_pair, subsetSumLang_iff encodeSSInstance_injective I,
        subsetSumNoLang_iff encodeSSInstance_injective J, hg_valid I J,
        ratTermInfDepthLang_loop_iff]
      exact (SLC.SubsetRows.pairs I J 1 3 (by decide)).symm
    · rw [hg_bad z hz, ratTermInfDepthLang_loop_iff]
      constructor
      · rintro ⟨u, v, rfl, ⟨I, rfl, _⟩, ⟨J, rfl, _⟩⟩
        exact absurd ⟨I, J, rfl⟩ hz
      · intro hdiff
        exact False.elim (trivialC1_not_diff 1 3 hdiff)
  have hred_real : PolyReducible M
      (Wedge (SubsetSumLang encodeSSInstance) (SubsetSumNoLang encodeSSInstance))
      realTermInfDepthLang := by
    refine ⟨g, p, t, ht, hcomp, fun z => ?_⟩
    by_cases hz : ∃ I J : SSInstance, z = pair (encodeSSInstance I) (encodeSSInstance J)
    · obtain ⟨I, J, rfl⟩ := hz
      rw [wedge_pair, subsetSumLang_iff encodeSSInstance_injective I,
        subsetSumNoLang_iff encodeSSInstance_injective J, hg_valid I J,
        realTermInfDepthLang_loop_iff]
      exact (SLC.SubsetRows.pairs I J 1 2 (by decide)).symm
    · rw [hg_bad z hz, realTermInfDepthLang_loop_iff]
      constructor
      · rintro ⟨u, v, rfl, ⟨I, rfl, _⟩, ⟨J, rfl, _⟩⟩
        exact absurd ⟨I, J, rfl⟩ hz
      · intro hdiff
        exact False.elim (trivialC1_not_diff 1 2 hdiff)
  exact ⟨dpHard_of_wedge M hNP_SS hCoNP_SS hred_rat,
    dpHard_of_wedge M hNP_SS hCoNP_SS hred_real⟩

/-! ### Threshold Serialization (`encodeRowsThreshold`) for Rows 5 & 6 -/

/-- Canonical serializer for a loop together with a binary threshold `k : ℕ`. -/
def encodeRowsThreshold (X : (Σ n r : ℕ, Rows n r) × ℕ) : Word :=
  pair (encodePackedRows X.1) (encodeNat X.2)

/-- Total inverse decoder for `encodeRowsThreshold`. -/
def decodeRowsThreshold (w : Word) : Option ((Σ n r : ℕ, Rows n r) × ℕ) :=
  match unpair w with
  | some (wp, wk) =>
    match decodePackedRows wp, decodeNat wk with
    | some X, some k => some (X, k)
    | _, _ => none
  | none => none

@[simp] theorem decodeRowsThreshold_encodeRowsThreshold (X : (Σ n r : ℕ, Rows n r) × ℕ) :
    decodeRowsThreshold (encodeRowsThreshold X) = some X := by
  rcases X with ⟨⟨n, r, P⟩, k⟩
  unfold decodeRowsThreshold encodeRowsThreshold
  simp [unpair_pair, decodeNat_encodeNat]

theorem decodeRowsThreshold_eq_some_iff (w : Word) (X : (Σ n r : ℕ, Rows n r) × ℕ) :
    decodeRowsThreshold w = some X ↔ w = encodeRowsThreshold X := by
  constructor
  · intro hw
    unfold decodeRowsThreshold at hw
    cases hu : unpair w with
    | none => simp [hu] at hw
    | some p =>
      rcases p with ⟨wp, wk⟩
      simp only [hu] at hw
      cases hdp : decodePackedRows wp with
      | none => simp [hdp] at hw
      | some P =>
        cases hdk : decodeNat wk with
        | none => simp [hdp, hdk] at hw
        | some k =>
          simp only [hdp, hdk, Option.some.injEq] at hw
          obtain rfl := hw
          rw [pair_of_unpair hu, (decodePackedRows_eq_some_iff wp P).mp hdp,
            (decodeNat_eq_some_iff wk k).mp hdk]
          rfl
  · rintro rfl
    exact decodeRowsThreshold_encodeRowsThreshold X

theorem encodeRowsThreshold_injective : Function.Injective encodeRowsThreshold := by
  intro X₁ X₂ h
  have hd := congrArg decodeRowsThreshold h
  rw [decodeRowsThreshold_encodeRowsThreshold, decodeRowsThreshold_encodeRowsThreshold] at hd
  exact Option.some.inj hd

/-! ### Row 5 (`D ≤ k`, binary `k`) & Row 6 Fields (`T ≤ k`, binary `k`) via Theorem 45 -/

/-- Rational depth threshold language (`1 ≤ k` and positive depth `≤ k` over `ℚ`). -/
def ratDepthLeLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    decodeRowsThreshold w = some (⟨n, r, P⟩, k) ∧
    1 ≤ k ∧ SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) k

/-- Real depth threshold language (`1 ≤ k` and positive depth `≤ k` over `ℝ`). -/
def realDepthLeLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    decodeRowsThreshold w = some (⟨n, r, P⟩, k) ∧
    1 ≤ k ∧ SLC.IntegerHull.RealDepth P k

/-- Integer depth threshold language (`1 ≤ k` and positive integer depth `≤ k`). -/
def intDepthLeLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    decodeRowsThreshold w = some (⟨n, r, P⟩, k) ∧
    1 ≤ k ∧ SLC.IntegerHull.IntegerRank P.Step (k - 1)

/-- Rational runtime threshold language (`T_ℚ(P) ≤ k`, i.e., all rational paths have length `≤ k`). -/
def ratTimeLeLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    decodeRowsThreshold w = some (⟨n, r, P⟩, k) ∧
    ∀ x l, PathFrom (SLC.Separations.Over ℚ P) x l → l ≤ k

/-- Real runtime threshold language (`T_ℝ(P) ≤ k`, i.e., all real paths have length `≤ k`). -/
def realTimeLeLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    decodeRowsThreshold w = some (⟨n, r, P⟩, k) ∧
    ∀ x l, PathFrom (SLC.Separations.Over ℝ P) x l → l ≤ k

/-- Integer runtime threshold language (`T_ℤ(P) ≤ k`, i.e., all integer paths have length `≤ k`). -/
def intTimeLeLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    decodeRowsThreshold w = some (⟨n, r, P⟩, k) ∧
    ∀ x l, PathFrom P.Step x l → l ≤ k

theorem ratDepthLeLang_eq_real : ratDepthLeLang = realDepthLeLang := by
  funext w
  apply propext
  constructor <;> rintro ⟨n, r, P, k, hw, hk, h⟩
  · have hiff := SLC.IntegerHull.real_iff P (k - 1)
    rw [Nat.sub_add_cancel hk] at hiff
    exact ⟨n, r, P, k, hw, hk, hiff.mp h⟩
  · have hiff := SLC.IntegerHull.real_iff P (k - 1)
    rw [Nat.sub_add_cancel hk] at hiff
    exact ⟨n, r, P, k, hw, hk, hiff.mpr h⟩

theorem ratTimeLeLang_eq_real : ratTimeLeLang = realTimeLeLang := by
  funext w
  apply propext
  have hcast : ∀ {n r : ℕ} (P : Rows n r) (k : ℕ),
      (∀ x l, PathFrom (SLC.Separations.Over ℚ P) x l → l ≤ k) ↔
      (∀ x l, PathFrom (SLC.Separations.Over ℝ P) x l → l ≤ k) := by
    intro n r P k
    have htr := SLC.Transfer.runtime_iff (ratA P) (ratB P) (ratC P) k
    rw [SLC.Dual.runtime_iff, SLC.Dual.runtime_iff,
      ← SLC.Dual.all_lengths_iff, ← SLC.Dual.all_lengths_iff] at htr
    have hQ : SLC.Chain.Edge (SLC.Transfer.ratRows (ratA P))
        (SLC.Transfer.ratRows (ratB P)) (ratC P) = SLC.Separations.Over ℚ P := by
      funext x y
      simp [SLC.Chain.Edge, SLC.Transfer.ratRows, SLC.Chain.row_apply, ratA, ratB, ratC,
        SLC.IntegerHull.ratA, SLC.IntegerHull.ratB, SLC.IntegerHull.ratC, SLC.Separations.Over]
    have hR : SLC.Chain.Edge (SLC.Transfer.realRows (ratA P))
        (SLC.Transfer.realRows (ratB P)) (SLC.Transfer.realRhs (ratC P)) =
        SLC.Separations.Over ℝ P := by
      funext x y
      simp [SLC.Chain.Edge, SLC.Transfer.realRows, SLC.Transfer.realRhs, SLC.Transfer.up,
        SLC.Chain.row_apply, ratA, ratB, ratC, SLC.IntegerHull.ratA, SLC.IntegerHull.ratB,
        SLC.IntegerHull.ratC, SLC.Separations.Over]
    rw [hQ, hR] at htr
    exact htr
  constructor <;> rintro ⟨n, r, P, k, hw, h⟩
  · exact ⟨n, r, P, k, hw, (hcast P k).mp h⟩
  · exact ⟨n, r, P, k, hw, (hcast P k).mpr h⟩

/-- Binary-horizon acceptance language for a fixed one-tape machine `(blank, p, out)`. -/
def emittedThresholdLang {α σ : Type} (blank : α) (p : SLC.StackCode.Program α σ)
    (out : σ → Prop) (encTape : SLC.StackCode.Tape α σ → Word) : Lang :=
  fun w => ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ),
    w = pair (encTape t) (encodeNat k) ∧ 1 ≤ k ∧ SLC.Iteration.emitted blank p out t (k + 1)

private theorem maxRuntime_le_iff_all_paths {α : Type} [Nonempty α]
    {R : α → α → Prop} {k : ℕ} (hk : 1 ≤ k)
    (hprom : SLC.Theorem45.maxRuntime R = k ∨ SLC.Theorem45.maxRuntime R = k + 1) :
    SLC.Theorem45.maxRuntime R ≤ k ↔ ∀ x l, PathFrom R x l → l ≤ k := by
  let S : Set ℕ := { l : ℕ | ∃ z, PathFrom R z l }
  have hne : S.Nonempty := ⟨0, Classical.arbitrary α, fun _ => Classical.arbitrary α,
    rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hpos : 0 < SLC.Theorem45.maxRuntime R := by
    rcases hprom with h | h <;> omega
  have hbdd : BddAbove S := by
    by_contra hnb
    have hz : SLC.Theorem45.maxRuntime R = 0 := Nat.sSup_of_not_bddAbove hnb
    omega
  constructor
  · intro hle x l hl
    exact (le_csSup hbdd ⟨x, hl⟩).trans hle
  · intro hall
    exact csSup_le hne fun l ⟨x, hx⟩ => hall x l hx

/-- **Theorem 45 `EXPTIME`-hardness transfer** for `intDepthLeLang`, `ratDepthLeLang`,
`realDepthLeLang`, `ratTimeLeLang`, and `realTimeLeLang`. -/
theorem theorem45_exptimeHard (M : CostModel) {α σ : Type} [Fintype α] [Fintype σ] [Nonempty σ]
    (blank : α) (pm : SLC.StackCode.Program α σ) (out : σ → Prop)
    (encTape : SLC.StackCode.Tape α σ → Word) (hinjTape : Function.Injective encTape)
    (hExpHard : EXPTIMEHard M (emittedThresholdLang blank pm out encTape))
    (r_time r_depth : ℕ)
    (compile : SLC.StackCode.Tape α σ → ℕ → Rows 9 r_time × Rows 10 r_depth)
    (h45 : ∀ (t : SLC.StackCode.Tape α σ) (k : ℕ), 1 ≤ k →
      let P_time := (compile t k).1
      let P_depth := (compile t k).2
      (SLC.Theorem45.maxRuntime_ℚ P_time = k ∨ SLC.Theorem45.maxRuntime_ℚ P_time = k + 1) ∧
      (SLC.Theorem45.maxRuntime_ℝ P_time = k ∨ SLC.Theorem45.maxRuntime_ℝ P_time = k + 1) ∧
      (SLC.Iteration.emitted blank pm out t (k + 1) ↔ SLC.Theorem45.maxRuntime_ℚ P_time ≤ k) ∧
      (SLC.Iteration.emitted blank pm out t (k + 1) ↔ SLC.Theorem45.maxRuntime_ℝ P_time ≤ k) ∧
      (SLC.Iteration.emitted blank pm out t (k + 1) ↔
        SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) k) ∧
      (SLC.Iteration.emitted blank pm out t (k + 1) ↔
        SLC.IntegerHull.RealDepth P_depth k) ∧
      (SLC.Iteration.emitted blank pm out t (k + 1) ↔
        SLC.IntegerHull.IntegerRank P_depth.Step (k - 1)))
    (g_depth : Word → Word) (p_depth : M.Program) (t_depth : ℕ → ℕ)
    (ht_depth : PolyTime t_depth) (hcomp_depth : Computes M p_depth g_depth t_depth)
    (hg_depth_valid : ∀ (t : SLC.StackCode.Tape α σ) (k : ℕ), 1 ≤ k →
      g_depth (pair (encTape t) (encodeNat k)) =
        encodeRowsThreshold (⟨10, r_depth, (compile t k).2⟩, k))
    (hg_depth_bad : ∀ x : Word,
      (¬ ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ),
        x = pair (encTape t) (encodeNat k) ∧ 1 ≤ k) →
      g_depth x = [])
    (g_time : Word → Word) (p_time : M.Program) (t_time : ℕ → ℕ)
    (ht_time : PolyTime t_time) (hcomp_time : Computes M p_time g_time t_time)
    (hg_time_valid : ∀ (t : SLC.StackCode.Tape α σ) (k : ℕ), 1 ≤ k →
      g_time (pair (encTape t) (encodeNat k)) =
        encodeRowsThreshold (⟨9, r_time, (compile t k).1⟩, k))
    (hg_time_bad : ∀ x : Word,
      (¬ ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ),
        x = pair (encTape t) (encodeNat k) ∧ 1 ≤ k) →
      g_time x = []) :
    EXPTIMEHard M intDepthLeLang ∧
    EXPTIMEHard M ratDepthLeLang ∧
    EXPTIMEHard M realDepthLeLang ∧
    EXPTIMEHard M ratTimeLeLang ∧
    EXPTIMEHard M realTimeLeLang := by
  have hnil_dec : decodeRowsThreshold [] = none := by
    simp [decodeRowsThreshold, unpair]
  have h_intD : EXPTIMEHard M intDepthLeLang := by
    refine EXPTIMEHard.of_reducible M hExpHard ⟨g_depth, p_depth, t_depth, ht_depth, hcomp_depth, fun x => ?_⟩
    by_cases hx : ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ),
        x = pair (encTape t) (encodeNat k) ∧ 1 ≤ k
    · obtain ⟨t, k, rfl, hk⟩ := hx
      rw [hg_depth_valid t k hk]
      have hspec := (h45 t k hk).2.2.2.2.2.2
      constructor
      · rintro ⟨t', k', heq, _, hem⟩
        obtain ⟨hp1, hp2⟩ := pair_inj heq
        obtain rfl := hinjTape hp1
        obtain rfl := encodeNat_injective hp2
        exact ⟨10, r_depth, (compile t k).2, k,
          decodeRowsThreshold_encodeRowsThreshold _, hk, hspec.mp hem⟩
      · rintro ⟨n, r, P, k', hdec, _, hrk⟩
        rw [decodeRowsThreshold_encodeRowsThreshold] at hdec
        cases Option.some.inj hdec
        exact ⟨t, k, rfl, hk, hspec.mpr hrk⟩
    · rw [hg_depth_bad x hx]
      constructor
      · rintro ⟨t, k, heq, hk, _⟩
        exact absurd ⟨t, k, heq, hk⟩ hx
      · rintro ⟨n, r, P, k, hbad, _⟩
        rw [hnil_dec] at hbad
        simp at hbad
  have h_ratD : EXPTIMEHard M ratDepthLeLang := by
    refine EXPTIMEHard.of_reducible M hExpHard ⟨g_depth, p_depth, t_depth, ht_depth, hcomp_depth, fun x => ?_⟩
    by_cases hx : ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ),
        x = pair (encTape t) (encodeNat k) ∧ 1 ≤ k
    · obtain ⟨t, k, rfl, hk⟩ := hx
      rw [hg_depth_valid t k hk]
      have hspec := (h45 t k hk).2.2.2.2.1
      constructor
      · rintro ⟨t', k', heq, _, hem⟩
        obtain ⟨hp1, hp2⟩ := pair_inj heq
        obtain rfl := hinjTape hp1
        obtain rfl := encodeNat_injective hp2
        exact ⟨10, r_depth, (compile t k).2, k,
          decodeRowsThreshold_encodeRowsThreshold _, hk, hspec.mp hem⟩
      · rintro ⟨n, r, P, k', hdec, _, hdep⟩
        rw [decodeRowsThreshold_encodeRowsThreshold] at hdec
        cases Option.some.inj hdec
        exact ⟨t, k, rfl, hk, hspec.mpr hdep⟩
    · rw [hg_depth_bad x hx]
      constructor
      · rintro ⟨t, k, heq, hk, _⟩
        exact absurd ⟨t, k, heq, hk⟩ hx
      · rintro ⟨n, r, P, k, hbad, _⟩
        rw [hnil_dec] at hbad
        simp at hbad
  have h_realD : EXPTIMEHard M realDepthLeLang := by
    simpa only [ratDepthLeLang_eq_real] using h_ratD
  have h_ratT : EXPTIMEHard M ratTimeLeLang := by
    refine EXPTIMEHard.of_reducible M hExpHard ⟨g_time, p_time, t_time, ht_time, hcomp_time, fun x => ?_⟩
    by_cases hx : ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ),
        x = pair (encTape t) (encodeNat k) ∧ 1 ≤ k
    · obtain ⟨t, k, rfl, hk⟩ := hx
      rw [hg_time_valid t k hk]
      have h45tk := h45 t k hk
      have hspec : SLC.Iteration.emitted blank pm out t (k + 1) ↔
          ∀ x l, PathFrom (SLC.Separations.Over ℚ (compile t k).1) x l → l ≤ k :=
        h45tk.2.2.1.trans (maxRuntime_le_iff_all_paths hk h45tk.1)
      constructor
      · rintro ⟨t', k', heq, _, hem⟩
        obtain ⟨hp1, hp2⟩ := pair_inj heq
        obtain rfl := hinjTape hp1
        obtain rfl := encodeNat_injective hp2
        exact ⟨9, r_time, (compile t k).1, k,
          decodeRowsThreshold_encodeRowsThreshold _, hspec.mp hem⟩
      · rintro ⟨n, r, P, k', hdec, hall⟩
        rw [decodeRowsThreshold_encodeRowsThreshold] at hdec
        cases Option.some.inj hdec
        exact ⟨t, k, rfl, hk, hspec.mpr hall⟩
    · rw [hg_time_bad x hx]
      constructor
      · rintro ⟨t, k, heq, hk, _⟩
        exact absurd ⟨t, k, heq, hk⟩ hx
      · rintro ⟨n, r, P, k, hbad, _⟩
        rw [hnil_dec] at hbad
        simp at hbad
  have h_realT : EXPTIMEHard M realTimeLeLang := by
    simpa only [ratTimeLeLang_eq_real] using h_ratT
  exact ⟨h_intD, h_ratD, h_realD, h_ratT, h_realT⟩

/-! ### Row 6 Integer (`T ≤ k`, binary `k`, `coNEXPTIME`-complete) via Theorem 48 -/

private def encodeBool (b : Bool) : Word := [b]
private def decodeBool : Word → Option Bool
  | [b] => some b
  | _ => none

@[simp] private theorem decodeBool_encodeBool (b : Bool) : decodeBool (encodeBool b) = some b := by
  cases b <;> rfl

private theorem decodeBool_eq_some_iff (w : Word) (b : Bool) :
    decodeBool w = some b ↔ w = encodeBool b := by
  constructor
  · intro h
    cases w with
    | nil => simp [decodeBool] at h
    | cons x xs =>
      cases xs with
      | nil => simp [decodeBool] at h; subst h; rfl
      | cons _ _ => simp [decodeBool] at h
  · rintro rfl
    exact decodeBool_encodeBool b

/-- Canonical serializer for a square-tiling table `Tiling.Table b`. -/
def encodeTilingTable {b : ℕ} (T : SLC.Tiling.Table b) : Word :=
  pair (encodeNat T.corner.val)
    (pair
      (encodeList (fun row : List Bool => encodeList encodeBool row)
        (List.ofFn fun i : Fin b => List.ofFn fun j : Fin b => T.H i j))
      (encodeList (fun row : List Bool => encodeList encodeBool row)
        (List.ofFn fun i : Fin b => List.ofFn fun j : Fin b => T.V i j)))

private def decodeBoolMatrix (b : ℕ) (w : Word) : Option (Fin b → Fin b → Bool) :=
  match decodeList (decodeList decodeBool) w with
  | some rows =>
    if hlen : rows.length = b then
      if hrows : ∀ i : Fin b, (rows[i.val]'(by omega)).length = b then
        some (fun i j => (rows[i.val]'(by omega))[j.val]'(by have := hrows i; omega))
      else none
    else none
  | none => none

@[simp] private theorem decodeBoolMatrix_encode {b : ℕ} (M : Fin b → Fin b → Bool) :
    decodeBoolMatrix b
      (encodeList (fun row : List Bool => encodeList encodeBool row)
        (List.ofFn fun i : Fin b => List.ofFn fun j : Fin b => M i j)) = some M := by
  unfold decodeBoolMatrix
  have hdec1 : ∀ row : List Bool,
      decodeList decodeBool (encodeList encodeBool row) = some row :=
    decodeList_encodeList decodeBool_encodeBool
  rw [decodeList_encodeList hdec1]
  dsimp only
  have hlen : (List.ofFn fun i : Fin b => List.ofFn fun j : Fin b => M i j).length = b :=
    List.length_ofFn
  have hrows : ∀ i : Fin b,
      ((List.ofFn fun i : Fin b => List.ofFn fun j : Fin b => M i j)[i.val]'(by rw [hlen]; exact i.isLt)).length = b := by
    intro i; simp
  rw [dif_pos hlen, dif_pos hrows]
  congr 1
  funext i j
  simp

private theorem decodeBoolMatrix_eq_some_iff {b : ℕ} (w : Word) (M : Fin b → Fin b → Bool) :
    decodeBoolMatrix b w = some M ↔
      w = encodeList (fun row : List Bool => encodeList encodeBool row)
        (List.ofFn fun i : Fin b => List.ofFn fun j : Fin b => M i j) := by
  constructor
  · intro hw
    unfold decodeBoolMatrix at hw
    cases hdl : decodeList (decodeList decodeBool) w with
    | none => simp [hdl] at hw
    | some rows =>
      simp only [hdl] at hw
      split at hw
      · rename_i hlen
        split at hw
        · rename_i hrows
          obtain rfl := Option.some.inj hw
          have hdec1 : ∀ u (xs : List Bool),
              decodeList decodeBool u = some xs ↔ u = encodeList encodeBool xs :=
            fun u xs => decodeList_eq_some_iff decodeBool_eq_some_iff u xs
          have hw_eq := (decodeList_eq_some_iff hdec1 w rows).mp hdl
          have hrows_eq : List.ofFn (fun i : Fin b => List.ofFn fun j : Fin b =>
              (rows[i.val]'(by omega))[j.val]'(by have := hrows i; omega)) = rows := by
            apply List.ext_getElem
            · simp [hlen]
            · intro i _ hi2
              simp only [List.getElem_ofFn]
              apply List.ext_getElem
              · simp [hrows ⟨i, hlen ▸ hi2⟩]
              · intro j _ _; simp
          rw [hrows_eq, hw_eq]
        · simp at hw
      · simp at hw
  · rintro rfl
    exact decodeBoolMatrix_encode M

/-- Total inverse decoder for `encodeTilingTable`. -/
def decodeTilingTable (b : ℕ) (w : Word) : Option (SLC.Tiling.Table b) :=
  match unpair w with
  | some (wc, rest) =>
    match decodeNat wc, unpair rest with
    | some c, some (wh, wv) =>
      match decodeBoolMatrix b wh, decodeBoolMatrix b wv with
      | some H, some V =>
        if hc : c < b then some ⟨H, V, ⟨c, hc⟩⟩ else none
      | _, _ => none
    | _, _ => none
  | none => none

@[simp] theorem decodeTilingTable_encodeTilingTable {b : ℕ} (T : SLC.Tiling.Table b) :
    decodeTilingTable b (encodeTilingTable T) = some T := by
  unfold decodeTilingTable encodeTilingTable
  simp only [unpair_pair, decodeNat_encodeNat, decodeBoolMatrix_encode]
  rw [dif_pos T.corner.isLt]

theorem decodeTilingTable_eq_some_iff {b : ℕ} (w : Word) (T : SLC.Tiling.Table b) :
    decodeTilingTable b w = some T ↔ w = encodeTilingTable T := by
  constructor
  · intro hw
    unfold decodeTilingTable at hw
    cases hu0 : unpair w with
    | none => simp [hu0] at hw
    | some p0 =>
      rcases p0 with ⟨wc, rest⟩
      simp only [hu0] at hw
      cases hdc : decodeNat wc with
      | none => simp [hdc] at hw
      | some c =>
        cases hu1 : unpair rest with
        | none => simp [hdc, hu1] at hw
        | some p1 =>
          rcases p1 with ⟨wh, wv⟩
          simp only [hdc, hu1] at hw
          cases hdh : decodeBoolMatrix b wh with
          | none => simp [hdh] at hw
          | some H =>
            cases hdv : decodeBoolMatrix b wv with
            | none => simp [hdh, hdv] at hw
            | some V =>
              simp only [hdh, hdv] at hw
              split at hw
              · obtain rfl := Option.some.inj hw
                rw [pair_of_unpair hu0, pair_of_unpair hu1,
                  (decodeNat_eq_some_iff wc c).mp hdc,
                  (decodeBoolMatrix_eq_some_iff wh H).mp hdh,
                  (decodeBoolMatrix_eq_some_iff wv V).mp hdv]
                rfl
              · simp at hw
  · rintro rfl
    exact decodeTilingTable_encodeTilingTable T

/-- Canonical binary serializer for square-tiling instances `(W, T)` with binary side `W`. -/
def encodeTilingInstance {b : ℕ} (X : ℕ × SLC.Tiling.Table b) : Word :=
  pair (encodeNat X.1) (encodeTilingTable X.2)

/-- Total inverse decoder for `encodeTilingInstance`. -/
def decodeTilingInstance (b : ℕ) (w : Word) : Option (ℕ × SLC.Tiling.Table b) :=
  match unpair w with
  | some (ww, wt) =>
    match decodeNat ww, decodeTilingTable b wt with
    | some W, some T => some (W, T)
    | _, _ => none
  | none => none

@[simp] theorem decodeTilingInstance_encodeTilingInstance {b : ℕ}
    (W : ℕ) (T : SLC.Tiling.Table b) :
    decodeTilingInstance b (encodeTilingInstance (W, T)) = some (W, T) := by
  unfold decodeTilingInstance encodeTilingInstance
  simp [unpair_pair, decodeNat_encodeNat, decodeTilingTable_encodeTilingTable]

theorem decodeTilingInstance_eq_some_iff {b : ℕ} (w : Word) (X : ℕ × SLC.Tiling.Table b) :
    decodeTilingInstance b w = some X ↔ w = encodeTilingInstance X := by
  constructor
  · intro hw
    unfold decodeTilingInstance at hw
    cases hu : unpair w with
    | none => simp [hu] at hw
    | some p =>
      rcases p with ⟨ww, wt⟩
      simp only [hu] at hw
      cases hdw : decodeNat ww with
      | none => simp [hdw] at hw
      | some W =>
        cases hdt : decodeTilingTable b wt with
        | none => simp [hdw, hdt] at hw
        | some T =>
          simp only [hdw, hdt, Option.some.injEq] at hw
          obtain rfl := hw
          rw [pair_of_unpair hu, (decodeNat_eq_some_iff ww W).mp hdw,
            (decodeTilingTable_eq_some_iff wt T).mp hdt]
          rfl
  · rintro rfl
    exact decodeTilingInstance_encodeTilingInstance X.1 X.2

/-- Square-tiling language (`2 ≤ W` and `Tiled T W`) with binary side `W`. -/
def tiledLang (b : ℕ) : Lang :=
  fun w => ∃ (W : ℕ) (T : SLC.Tiling.Table b),
    decodeTilingInstance b w = some (W, T) ∧ 2 ≤ W ∧ SLC.Tiling.Tiled T W

/-- Compiled integer `Rows` matrix for Theorem 48 (`SLC.Tiling.code T W`). -/
def tilingRows {b : ℕ} (T : SLC.Tiling.Table b) (W : ℕ) :
    Rows (SLC.Tiling.dim b) (SLC.Tiling.rowCount b) :=
  SLC.Separations.Sync.rows
    (SLC.Tiling.M T W false) (SLC.Tiling.M T W true) (SLC.Tiling.rhs T W)

theorem tilingRows_step_eq {b : ℕ} (T : SLC.Tiling.Table b) (W : ℕ) :
    (tilingRows T W).Step = (SLC.Coding.system (SLC.Tiling.code T W)).Step := by
  funext x y
  apply propext
  change (∀ i, (tilingRows T W).rhs i ≤ (tilingRows T W).lhs i (x, y)) ↔
    (SLC.Coding.system (SLC.Tiling.code T W)).Step x y
  unfold SLC.Tiling.code
  rw [SLC.Coding.encode_iff]
  apply forall_congr'
  intro i
  rw [(tilingRows T W).lhs_eq]
  simp [tilingRows, SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B,
    SLC.Separations.Sync.rows_rhs]

private theorem all_paths_le_iff_not_path_succ {α : Type} (R : α → α → Prop) (k : ℕ) :
    (∀ x l, PathFrom R x l → l ≤ k) ↔ ¬ SLC.TimedRows.Path R (k + 1) := by
  constructor
  · rintro hall ⟨u, hu⟩
    have hp : PathFrom R (u 0) (k + 1) := ⟨u, rfl, hu⟩
    have hle := hall (u 0) (k + 1) hp
    omega
  · intro hno x l ⟨u, _, hu⟩
    by_contra hgt
    have hk : k + 1 ≤ l := by omega
    exact hno ⟨u, fun j hj => hu j (hj.trans_le hk)⟩

theorem intTimeLeLang_tilingRows_iff {b : ℕ} (T : SLC.Tiling.Table b) {W : ℕ} (hw : 2 ≤ W) :
    intTimeLeLang (encodeRowsThreshold
      (⟨SLC.Tiling.dim b, SLC.Tiling.rowCount b, tilingRows T W⟩, SLC.Tiling.threshold W)) ↔
      ¬ SLC.Tiling.Tiled T W := by
  constructor
  · rintro ⟨n, r, P, k, hdec, hall⟩
    rw [decodeRowsThreshold_encodeRowsThreshold] at hdec
    cases Option.some.inj hdec
    rw [tilingRows_step_eq, all_paths_le_iff_not_path_succ] at hall
    exact (SLC.Tiling.theorem48 T hw).2.2.2.2.2.2.mp hall
  · intro hnot
    refine ⟨SLC.Tiling.dim b, SLC.Tiling.rowCount b, tilingRows T W, SLC.Tiling.threshold W,
      decodeRowsThreshold_encodeRowsThreshold _, ?_⟩
    rw [tilingRows_step_eq, all_paths_le_iff_not_path_succ]
    exact (SLC.Tiling.theorem48 T hw).2.2.2.2.2.2.mpr hnot

/-- **Theorem 48 (`coNEXPTIME`-hardness)** for `intTimeLeLang` from `NEXPTIME`-hardness
of binary square tiling (`tiledLang b`). -/
theorem theorem48_coNEXPTIMEHard (M : CostModel) (b : ℕ)
    (hTilingHard : NEXPTIMEHard M (tiledLang b))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ (W : ℕ) (T : SLC.Tiling.Table b), 2 ≤ W →
      g (encodeTilingInstance (W, T)) =
        encodeRowsThreshold (⟨SLC.Tiling.dim b, SLC.Tiling.rowCount b, tilingRows T W⟩,
          SLC.Tiling.threshold W))
    (hg_bad : ∀ x : Word,
      (¬ ∃ (W : ℕ) (T : SLC.Tiling.Table b), x = encodeTilingInstance (W, T) ∧ 2 ≤ W) →
      g x = encodeRowsThreshold (⟨0, 1, trivialC1Rows⟩, 0)) :
    CoNEXPTIMEHard M intTimeLeLang := by
  have hcoHard : CoNEXPTIMEHard M (co (tiledLang b)) :=
    (coNEXPTIMEHard_co_iff_nexptimeHard M).mpr hTilingHard
  have htriv_time : intTimeLeLang (encodeRowsThreshold (⟨0, 1, trivialC1Rows⟩, 0)) := by
    refine ⟨0, 1, trivialC1Rows, 0, decodeRowsThreshold_encodeRowsThreshold _, fun x l hl => ?_⟩
    cases l with
    | zero => exact le_rfl
    | succ l' =>
      obtain ⟨u, _, hu⟩ := hl
      exact False.elim (trivialC1_no_step (u 0) (u 1) (hu 0 (Nat.zero_lt_succ l')))
  refine CoNEXPTIMEHard.of_reducible M hcoHard ⟨g, p, t, ht, hcomp, fun x => ?_⟩
  by_cases hx : ∃ (W : ℕ) (T : SLC.Tiling.Table b), x = encodeTilingInstance (W, T) ∧ 2 ≤ W
  · obtain ⟨W, T, rfl, hw⟩ := hx
    rw [hg_valid W T hw, intTimeLeLang_tilingRows_iff T hw, mem_co]
    constructor
    · intro hnot htiled
      exact hnot ⟨W, T, decodeTilingInstance_encodeTilingInstance W T, hw, htiled⟩
    · intro hnot ⟨W', T', hdec, _, htiled⟩
      rw [decodeTilingInstance_encodeTilingInstance] at hdec
      cases Option.some.inj hdec
      exact hnot htiled
  · rw [hg_bad x hx, mem_co]
    constructor
    · intro _
      exact htriv_time
    · intro _ ⟨W, T, hdec, hw, _⟩
      exact hx ⟨W, T, (decodeTilingInstance_eq_some_iff x (W, T)).mp hdec, hw⟩

/-! ## 4. Theorem 17 Complete 12-Cell Table & Exponential Bounds -/

/-- Complete 6×2 classification table of Theorem 17 (`classification.tex`, `thm:results`)
in a `CostModel` `M`. -/
structure Theorem17Classification (M : CostModel) : Prop where
  /-- Row 1, Integer: termination is `Π⁰₂`-complete (and restricted to Theorem 9). -/
  row1_integer :
    SLC.Family.PiComplete (fun z => ¬ SLC.Coding.NT z) ∧
    ∃ (n m : ℕ) (A : ℕ → Rows (n + 1) (m + 1)), SLC.Family.Specification A
  /-- Row 1, Fields (`ℚ` & `ℝ`): termination is `coNP`-complete. -/
  row1_fields :
    CoNPComplete M ratTermLang ∧ CoNPComplete M realTermLang
  /-- Row 2, Integer: termination with `D_ℤ = ∞` is `Π⁰₂`-complete (including Theorem 9 family). -/
  row2_integer :
    SLC.Family.PiComplete SLC.Consequences.InputGap ∧
    ∃ (n m : ℕ) (A : ℕ → Rows (n + 1) (m + 1)),
      SLC.Family.Specification A ∧
      SLC.Family.PiComplete (fun p => SLC.Consequences.Gap (A p))
  /-- Row 2, Fields (`ℚ` & `ℝ`): termination with `D = ∞` is `DP`-complete. -/
  row2_fields :
    DPComplete M ratTermInfDepthLang ∧ DPComplete M realTermInfDepthLang
  /-- Row 3, Integer: `D_ℤ < ∞` is `coNP`-complete (Theorem 31). -/
  row3_integer :
    CoNPComplete M integerFiniteDepthLang
  /-- Row 3, Fields (`ℚ` & `ℝ`): `D < ∞` is `coNP`-complete (Theorem 27). -/
  row3_fields :
    CoNPComplete M fieldFiniteDepthRatLang ∧ CoNPComplete M fieldFiniteDepthRealLang
  /-- Row 4, Integer: `T_ℤ < ∞` is `PSPACE`-complete, and `PSPACE`-hard in fixed dimension
  for bounded deterministic polyhedra (Theorem 32). -/
  row4_integer :
    PSPACEComplete M integerFiniteRuntimeLang ∧
    ∃ d r : ℕ, PSPACEHard M (boundedDetFiniteRuntimeLang d r)
  /-- Row 4, Fields (`ℚ` & `ℝ`): `T < ∞` is `coNP`-complete (Theorem 27). -/
  row4_fields :
    CoNPComplete M fieldFiniteTimeRatLang ∧ CoNPComplete M fieldFiniteTimeRealLang
  /-- Row 5, Integer: `D_ℤ ≤ k` (binary `k`) is `EXPTIME`-complete (Theorem 45). -/
  row5_integer :
    EXPTIMEComplete M intDepthLeLang
  /-- Row 5, Fields (`ℚ` & `ℝ`): `D ≤ k` (binary `k`) is `EXPTIME`-complete (Theorem 45). -/
  row5_fields :
    EXPTIMEComplete M ratDepthLeLang ∧ EXPTIMEComplete M realDepthLeLang
  /-- Row 6, Integer: `T_ℤ ≤ k` (binary `k`) is `coNEXPTIME`-complete (Theorem 48). -/
  row6_integer :
    CoNEXPTIMEComplete M intTimeLeLang
  /-- Row 6, Fields (`ℚ` & `ℝ`): `T ≤ k` (binary `k`) is `EXPTIME`-complete (Theorem 45). -/
  row6_fields :
    EXPTIMEComplete M ratTimeLeLang ∧ EXPTIMEComplete M realTimeLeLang

/-- **Theorem 17 Complete Assembly**: assembles all 12 cells of `Theorem17Classification M`
from the repository's unconditional arithmetical/polynomial reductions and explicit
hardness/membership bridges in `M`. -/
theorem theorem17_complete (M : CostModel)
    -- Subset Sum hardness & co-hardness
    (hNP_SS : NPHard M (SubsetSumLang encodeSSInstance))
    (hCoNP_SS : CoNPHard M (SubsetSumNoLang encodeSSInstance))
    -- Row 1 / 3 / 4 Subset-Sum compilers
    (g_time : Word → Word) (p_time : M.Program) (t_time : ℕ → ℕ)
    (ht_time : PolyTime t_time) (hcomp_time : Computes M p_time g_time t_time)
    (hg_time_valid : ∀ I : SSInstance, g_time (encodeSSInstance I) = encLoopPacked I.toLoop)
    (hg_time_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encodeSSInstance I) →
      g_time x = encLoopPacked trivialC1Loop)
    (g_depth : Word → Word) (p_depth : M.Program) (t_depth : ℕ → ℕ)
    (ht_depth : PolyTime t_depth) (hcomp_depth : Computes M p_depth g_depth t_depth)
    (hg_depth_valid : ∀ I : SSInstance, g_depth (encodeSSInstance I) = encLoopPacked (depthLoop I))
    (hg_depth_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encodeSSInstance I) →
      g_depth x = encLoopPacked trivialC1Loop)
    -- Row 2 pair compiler
    (g_pair : Word → Word) (p_pair : M.Program) (t_pair : ℕ → ℕ)
    (ht_pair : PolyTime t_pair) (hcomp_pair : Computes M p_pair g_pair t_pair)
    (hg_pair_valid : ∀ I J : SSInstance,
      g_pair (pair (encodeSSInstance I) (encodeSSInstance J)) =
        encLoopPacked (SLC.SubsetRows.pairLoop I J 1))
    (hg_pair_bad : ∀ z : Word,
      (¬ ∃ I J : SSInstance, z = pair (encodeSSInstance I) (encodeSSInstance J)) →
      g_pair z = encLoopPacked trivialC1Loop)
    -- Row 3 integer promise compiler (`Corollary 41` / `Theorem 31`)
    (g_31 : Word → Word) (p_31 : M.Program) (t_31 : ℕ → ℕ)
    (ht_31 : PolyTime t_31) (hcomp_31 : Computes M p_31 g_31 t_31)
    (hg_31_valid : ∀ I : SSInstance,
      g_31 (encodeSSInstance I) = encLoopPacked (SLC.Separations.Promise.out I.toLoop))
    (hg_31_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encodeSSInstance I) →
      g_31 x = encLoopPacked trivialC1Loop)
    -- Row 4 PSPACE bridge (`BoundedGraph.Tape`, Theorem 32)
    (Q_tm b_tm : ℕ)
    (hTapeHard : PSPACEHard M (boundedTapeRejectsLang Q_tm b_tm))
    (g_32 : Word → Word) (p_32 : M.Program) (t_32 : ℕ → ℕ)
    (ht_32 : PolyTime t_32) (hcomp_32 : Computes M p_32 g_32 t_32)
    (hg_32_valid : ∀ (s : ℕ) (TM : SLC.BoundedGraph.Tape.Machine Q_tm b_tm)
      (init : SLC.BoundedGraph.Tape.Config Q_tm b_tm s),
      g_32 (encodeTapeInstance ⟨s, TM, init⟩) =
        encodePackedRows ⟨Fintype.card (SLC.BoundedGraph.Tape.Col Q_tm b_tm),
          Fintype.card (SLC.BoundedGraph.Tape.Row Q_tm b_tm),
          tapeCompiledLoop TM init⟩)
    (hg_32_bad : ∀ x : Word, decodeTapeInstance Q_tm b_tm x = none → g_32 x = [])
    -- Row 5 & Row 6 Fields EXPTIME bridge (Theorem 45)
    {α σ : Type} [Fintype α] [Fintype σ] [Nonempty σ]
    (blank : α) (pm : SLC.StackCode.Program α σ) (out : σ → Prop)
    (encTape : SLC.StackCode.Tape α σ → Word) (hinjTape : Function.Injective encTape)
    (hExpHard : EXPTIMEHard M (emittedThresholdLang blank pm out encTape))
    (r_time r_depth : ℕ)
    (compile45 : SLC.StackCode.Tape α σ → ℕ → Rows 9 r_time × Rows 10 r_depth)
    (h45 : ∀ (t : SLC.StackCode.Tape α σ) (k : ℕ), 1 ≤ k →
      let P_time := (compile45 t k).1
      let P_depth := (compile45 t k).2
      (SLC.Theorem45.maxRuntime_ℚ P_time = k ∨ SLC.Theorem45.maxRuntime_ℚ P_time = k + 1) ∧
      (SLC.Theorem45.maxRuntime_ℝ P_time = k ∨ SLC.Theorem45.maxRuntime_ℝ P_time = k + 1) ∧
      (SLC.Iteration.emitted blank pm out t (k + 1) ↔ SLC.Theorem45.maxRuntime_ℚ P_time ≤ k) ∧
      (SLC.Iteration.emitted blank pm out t (k + 1) ↔ SLC.Theorem45.maxRuntime_ℝ P_time ≤ k) ∧
      (SLC.Iteration.emitted blank pm out t (k + 1) ↔
        SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) k) ∧
      (SLC.Iteration.emitted blank pm out t (k + 1) ↔
        SLC.IntegerHull.RealDepth P_depth k) ∧
      (SLC.Iteration.emitted blank pm out t (k + 1) ↔
        SLC.IntegerHull.IntegerRank P_depth.Step (k - 1)))
    (g_45d : Word → Word) (p_45d : M.Program) (t_45d : ℕ → ℕ)
    (ht_45d : PolyTime t_45d) (hcomp_45d : Computes M p_45d g_45d t_45d)
    (hg_45d_valid : ∀ (t : SLC.StackCode.Tape α σ) (k : ℕ), 1 ≤ k →
      g_45d (pair (encTape t) (encodeNat k)) =
        encodeRowsThreshold (⟨10, r_depth, (compile45 t k).2⟩, k))
    (hg_45d_bad : ∀ x : Word,
      (¬ ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ),
        x = pair (encTape t) (encodeNat k) ∧ 1 ≤ k) →
      g_45d x = [])
    (g_45t : Word → Word) (p_45t : M.Program) (t_45t : ℕ → ℕ)
    (ht_45t : PolyTime t_45t) (hcomp_45t : Computes M p_45t g_45t t_45t)
    (hg_45t_valid : ∀ (t : SLC.StackCode.Tape α σ) (k : ℕ), 1 ≤ k →
      g_45t (pair (encTape t) (encodeNat k)) =
        encodeRowsThreshold (⟨9, r_time, (compile45 t k).1⟩, k))
    (hg_45t_bad : ∀ x : Word,
      (¬ ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ),
        x = pair (encTape t) (encodeNat k) ∧ 1 ≤ k) →
      g_45t x = [])
    -- Row 6 Integer coNEXPTIME bridge (Theorem 48)
    (b_tile : ℕ)
    (hTilingHard : NEXPTIMEHard M (tiledLang b_tile))
    (g_48 : Word → Word) (p_48 : M.Program) (t_48 : ℕ → ℕ)
    (ht_48 : PolyTime t_48) (hcomp_48 : Computes M p_48 g_48 t_48)
    (hg_48_valid : ∀ (W : ℕ) (T : SLC.Tiling.Table b_tile), 2 ≤ W →
      g_48 (encodeTilingInstance (W, T)) =
        encodeRowsThreshold (⟨SLC.Tiling.dim b_tile, SLC.Tiling.rowCount b_tile, tilingRows T W⟩,
          SLC.Tiling.threshold W))
    (hg_48_bad : ∀ x : Word,
      (¬ ∃ (W : ℕ) (T : SLC.Tiling.Table b_tile), x = encodeTilingInstance (W, T) ∧ 2 ≤ W) →
      g_48 x = encodeRowsThreshold (⟨0, 1, trivialC1Rows⟩, 0))
    -- Membership upper bounds in `M`
    (hNP_rat : InNP M ratNontermLang)
    (hNP_real : InNP M realNontermLang)
    (hMem_depth : InCoNP M fieldFiniteDepthRatLang)
    (hMem_time : InCoNP M fieldFiniteTimeRatLang)
    (V_field : Lang) (q_field : Polynomial ℕ)
    (hField_spec : ∀ y : Word, co fieldFiniteDepthRatLang y ↔
      ∃ c : Word, c.length ≤ q_field.eval y.length ∧ V_field (pair y c))
    (v31 : M.Program) (t31 : ℕ → ℕ) (ht31 : PolyTime t31)
    (hV31_dec : Decides M v31 (fun z => match unpair z with
      | some (x, w) => Theorem31Verifier V_field q_field x w
      | none => False) t31)
    (p_space : M.Program) (s_space : ℕ → ℕ) (hs_space : PolyTime s_space)
    (hSpaceDec : DecidesSpace M p_space integerFiniteRuntimeLang s_space)
    (hExp_intD : InEXPTIME M intDepthLeLang)
    (hExp_ratD : InEXPTIME M ratDepthLeLang)
    (hExp_ratT : InEXPTIME M ratTimeLeLang)
    (hCoNExp_intT : InCoNEXPTIME M intTimeLeLang) :
    Theorem17Classification M := by
  have h1 := theorem1_part_ii M hNP_SS g_time p_time t_time ht_time hcomp_time
    hg_time_valid hg_time_bad hNP_rat hNP_real
  have h29 := theorem29_complete M hNP_SS g_time p_time t_time ht_time hcomp_time
    hg_time_valid hg_time_bad g_depth p_depth t_depth ht_depth hcomp_depth
    hg_depth_valid hg_depth_bad hMem_time hMem_depth
  have hdp := theorem17_row2_fields_dpHard M hNP_SS hCoNP_SS
    g_pair p_pair t_pair ht_pair hcomp_pair hg_pair_valid hg_pair_bad
  have h31_hard : CoNPHard M integerFiniteDepthLang :=
    theorem31_coNPHard M encodeSSInstance encodeSSInstance_injective
      hNP_SS g_31 p_31 t_31 ht_31 hcomp_31 hg_31_valid hg_31_bad
  have h31 := theorem31_coNPComplete M V_field q_field hField_spec v31 t31 ht31 hV31_dec h31_hard
  have h32_hard := theorem32_pspaceHard M Q_tm b_tm hTapeHard
    g_32 p_32 t_32 ht_32 hcomp_32 hg_32_valid hg_32_bad
  have h32 := theorem32_pspaceComplete M Q_tm b_tm hTapeHard
    g_32 p_32 t_32 ht_32 hcomp_32 hg_32_valid hg_32_bad p_space s_space hs_space hSpaceDec
  have h45_hard := theorem45_exptimeHard M blank pm out encTape hinjTape hExpHard
    r_time r_depth compile45 h45 g_45d p_45d t_45d ht_45d hcomp_45d hg_45d_valid hg_45d_bad
    g_45t p_45t t_45t ht_45t hcomp_45t hg_45t_valid hg_45t_bad
  have h48_hard := theorem48_coNEXPTIMEHard M b_tile hTilingHard
    g_48 p_48 t_48 ht_48 hcomp_48 hg_48_valid hg_48_bad
  have hMem_depth_real : InCoNP M fieldFiniteDepthRealLang := by
    simpa only [fieldFiniteDepthRatLang_eq_real] using hMem_depth
  have hExp_realD : InEXPTIME M realDepthLeLang := by
    simpa only [ratDepthLeLang_eq_real] using hExp_ratD
  have hExp_realT : InEXPTIME M realTimeLeLang := by
    simpa only [ratTimeLeLang_eq_real] using hExp_ratT
  exact
    { row1_integer := ⟨SLC.theorem1_integer.2, SLC.theorem9⟩
      row1_fields := ⟨h1.2.2.1, h1.2.2.2⟩
      row2_integer := SLC.corollary16
      row2_fields := ⟨⟨ratTermInfDepthLang_inDP M hNP_rat hMem_depth, hdp.1⟩,
        ⟨realTermInfDepthLang_inDP M hNP_real hMem_depth_real, hdp.2⟩⟩
      row3_integer := h31
      row3_fields := ⟨h29.2.2.2.1, h29.2.2.2.2.1⟩
      row4_integer := ⟨h32, _, _, h32_hard.1⟩
      row4_fields := ⟨h29.2.1, h29.2.2.1⟩
      row5_integer := ⟨hExp_intD, h45_hard.1⟩
      row5_fields := ⟨⟨hExp_ratD, h45_hard.2.1⟩, ⟨hExp_realD, h45_hard.2.2.1⟩⟩
      row6_integer := ⟨hCoNExp_intT, h48_hard⟩
      row6_fields := ⟨⟨hExp_ratT, h45_hard.2.2.2.1⟩, ⟨hExp_realT, h45_hard.2.2.2.2⟩⟩ }

/-! ## 5. Unconditional Exponential Upper and Lower Bounds (`2^{Θ_n(L)}` and `2^{poly(L)}`) -/

/-- Embedded `Sharp` worst-case `Rows n 7` family for every fixed dimension `n ≥ 2`
and parameter `b = 2 ^ k`. -/
def sharpRows {n : ℕ} (hn : 2 ≤ n) (k : ℕ) : Rows n 7 :=
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  let A : Fin 7 → Vec n := fun i j => match i with
    | ⟨0, _⟩ => if j = j0 then 1 else 0
    | ⟨1, _⟩ => if j = j0 then -1 else if j = j1 then (2 ^ k : ℤ) else 0
    | ⟨2, _⟩ => if j = j1 then 1 else 0
    | ⟨3, _⟩ => if j = j0 then 2 else if j = j1 then -1 else 0
    | ⟨4, _⟩ => if j = j0 then -2 else if j = j1 then 1 else 0
    | ⟨5, _⟩ => if j = j1 then 2 else 0
    | ⟨6, _⟩ => if j = j1 then -2 else 0
  let B : Fin 7 → Vec n := fun i j => match i with
    | ⟨3, _⟩ => if j = j0 then -1 else 0
    | ⟨4, _⟩ => if j = j0 then 1 else 0
    | ⟨5, _⟩ => if j = j1 then -1 else 0
    | ⟨6, _⟩ => if j = j1 then 1 else 0
    | _ => 0
  let rhs : Vec 7 := fun i => match i with
    | ⟨2, _⟩ => 1
    | _ => 0
  SLC.Separations.Sync.rows A B rhs

private theorem sum_ite_one {K : Type} [CommRing K]
    {n : ℕ} (idx : Fin n) (c : K) (v : Fin n → K) :
    (∑ j : Fin n, (if j = idx then c else 0) * v j) = c * v idx := by
  simp [ite_mul]

private theorem sum_ite_two {K : Type} [CommRing K]
    {n : ℕ} {j0 j1 : Fin n} (hne : j0 ≠ j1) (c0 c1 : K) (v : Fin n → K) :
    (∑ j : Fin n, (if j = j0 then c0 else if j = j1 then c1 else 0) * v j) =
      c0 * v j0 + c1 * v j1 := by
  have hsplit : ∀ j : Fin n,
      (if j = j0 then c0 else if j = j1 then c1 else 0) * v j =
        (if j = j0 then c0 * v j0 else 0) + (if j = j1 then c1 * v j1 else 0) := by
    intro j
    by_cases h0 : j = j0
    · subst h0; simp [hne]
    · by_cases h1 : j = j1
      · subst h1; simp [h0]
      · simp [h0, h1]
  rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib]
  simp

private theorem sharpRows_over_iff {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (x y : Fin n → K) :
    SLC.Separations.Over K (sharpRows hn k) x y ↔
      SLC.Sharp.Step (2 : K) ((2 ^ k : ℕ) : K)
        (x ⟨0, by omega⟩, x ⟨1, by omega⟩) (y ⟨0, by omega⟩, y ⟨1, by omega⟩) := by
  let j0 : Fin n := ⟨0, by omega⟩
  let j1 : Fin n := ⟨1, by omega⟩
  have hne : j0 ≠ j1 := by intro h; have := congrArg Fin.val h; simp [j0, j1] at this
  have hA0 : ∀ v : Fin n → K, (∑ j, ((sharpRows hn k).A ⟨0, by decide⟩ j : K) * v j) = v j0 := by
    intro v
    have h := sum_ite_one j0 (1 : K) v
    simp only [sharpRows, SLC.Separations.Sync.rows_A, Int.cast_ite, Int.cast_one, Int.cast_zero]
    rw [h, one_mul]
  have hA1 : ∀ v : Fin n → K, (∑ j, ((sharpRows hn k).A ⟨1, by decide⟩ j : K) * v j) =
      -v j0 + ((2 ^ k : ℕ) : K) * v j1 := by
    intro v
    have h := sum_ite_two hne (-1 : K) ((2 : K) ^ k) v
    simp only [sharpRows, SLC.Separations.Sync.rows_A, Int.cast_ite, Int.cast_neg,
      Int.cast_one, Int.cast_pow, Int.cast_ofNat, Int.cast_zero]
    rw [h]
    push_cast
    ring
  have hA2 : ∀ v : Fin n → K, (∑ j, ((sharpRows hn k).A ⟨2, by decide⟩ j : K) * v j) = v j1 := by
    intro v
    have h := sum_ite_one j1 (1 : K) v
    simp only [sharpRows, SLC.Separations.Sync.rows_A, Int.cast_ite, Int.cast_one, Int.cast_zero]
    rw [h, one_mul]
  have hA3 : ∀ v : Fin n → K, (∑ j, ((sharpRows hn k).A ⟨3, by decide⟩ j : K) * v j) =
      2 * v j0 - v j1 := by
    intro v
    have h := sum_ite_two hne (2 : K) (-1 : K) v
    simp only [sharpRows, SLC.Separations.Sync.rows_A, Int.cast_ite, Int.cast_ofNat,
      Int.cast_neg, Int.cast_one, Int.cast_zero]
    rw [h]; ring
  have hA4 : ∀ v : Fin n → K, (∑ j, ((sharpRows hn k).A ⟨4, by decide⟩ j : K) * v j) =
      -2 * v j0 + v j1 := by
    intro v
    have h := sum_ite_two hne (-2 : K) (1 : K) v
    simp only [sharpRows, SLC.Separations.Sync.rows_A, Int.cast_ite, Int.cast_neg,
      Int.cast_ofNat, Int.cast_one, Int.cast_zero]
    rw [h]; ring
  have hA5 : ∀ v : Fin n → K, (∑ j, ((sharpRows hn k).A ⟨5, by decide⟩ j : K) * v j) = 2 * v j1 := by
    intro v
    have h := sum_ite_one j1 (2 : K) v
    simp only [sharpRows, SLC.Separations.Sync.rows_A, Int.cast_ite, Int.cast_ofNat, Int.cast_zero]
    exact h
  have hA6 : ∀ v : Fin n → K, (∑ j, ((sharpRows hn k).A ⟨6, by decide⟩ j : K) * v j) = -2 * v j1 := by
    intro v
    have h := sum_ite_one j1 (-2 : K) v
    simp only [sharpRows, SLC.Separations.Sync.rows_A, Int.cast_ite, Int.cast_neg,
      Int.cast_ofNat, Int.cast_zero]
    exact h
  have hB0 : ∀ v : Fin n → K, (∑ j, ((sharpRows hn k).B ⟨0, by decide⟩ j : K) * v j) = 0 := by
    intro v; simp [sharpRows, SLC.Separations.Sync.rows_B]
  have hB1 : ∀ v : Fin n → K, (∑ j, ((sharpRows hn k).B ⟨1, by decide⟩ j : K) * v j) = 0 := by
    intro v; simp [sharpRows, SLC.Separations.Sync.rows_B]
  have hB2 : ∀ v : Fin n → K, (∑ j, ((sharpRows hn k).B ⟨2, by decide⟩ j : K) * v j) = 0 := by
    intro v; simp [sharpRows, SLC.Separations.Sync.rows_B]
  have hB3 : ∀ v : Fin n → K, (∑ j, ((sharpRows hn k).B ⟨3, by decide⟩ j : K) * v j) = -v j0 := by
    intro v
    have h := sum_ite_one j0 (-1 : K) v
    simp only [sharpRows, SLC.Separations.Sync.rows_B, Int.cast_ite, Int.cast_neg,
      Int.cast_one, Int.cast_zero]
    rw [h]; ring
  have hB4 : ∀ v : Fin n → K, (∑ j, ((sharpRows hn k).B ⟨4, by decide⟩ j : K) * v j) = v j0 := by
    intro v
    have h := sum_ite_one j0 (1 : K) v
    simp only [sharpRows, SLC.Separations.Sync.rows_B, Int.cast_ite, Int.cast_one, Int.cast_zero]
    rw [h, one_mul]
  have hB5 : ∀ v : Fin n → K, (∑ j, ((sharpRows hn k).B ⟨5, by decide⟩ j : K) * v j) = -v j1 := by
    intro v
    have h := sum_ite_one j1 (-1 : K) v
    simp only [sharpRows, SLC.Separations.Sync.rows_B, Int.cast_ite, Int.cast_neg,
      Int.cast_one, Int.cast_zero]
    rw [h]; ring
  have hB6 : ∀ v : Fin n → K, (∑ j, ((sharpRows hn k).B ⟨6, by decide⟩ j : K) * v j) = v j1 := by
    intro v
    have h := sum_ite_one j1 (1 : K) v
    simp only [sharpRows, SLC.Separations.Sync.rows_B, Int.cast_ite, Int.cast_one, Int.cast_zero]
    rw [h, one_mul]
  have hrhs2 : ((sharpRows hn k).rhs ⟨2, by decide⟩ : K) = 1 := by
    dsimp [sharpRows, SLC.Separations.Sync.rows_rhs]
    exact Int.cast_one
  have hrhs0 : ∀ i : Fin 7, i ≠ ⟨2, by decide⟩ → ((sharpRows hn k).rhs i : K) = 0 := by
    intro i hi
    fin_cases i
    · simp [sharpRows, SLC.Separations.Sync.rows_rhs]
    · simp [sharpRows, SLC.Separations.Sync.rows_rhs]
    · exact absurd rfl hi
    · simp [sharpRows, SLC.Separations.Sync.rows_rhs]
    · simp [sharpRows, SLC.Separations.Sync.rows_rhs]
    · simp [sharpRows, SLC.Separations.Sync.rows_rhs]
    · simp [sharpRows, SLC.Separations.Sync.rows_rhs]
  constructor
  · intro h
    have e0 := h ⟨0, by decide⟩; rw [hA0, hB0, hrhs0 _ (by decide)] at e0
    have e1 := h ⟨1, by decide⟩; rw [hA1, hB1, hrhs0 _ (by decide)] at e1
    have e2 := h ⟨2, by decide⟩; rw [hA2, hB2, hrhs2] at e2
    have e3 := h ⟨3, by decide⟩; rw [hA3, hB3, hrhs0 _ (by decide)] at e3
    have e4 := h ⟨4, by decide⟩; rw [hA4, hB4, hrhs0 _ (by decide)] at e4
    have e5 := h ⟨5, by decide⟩; rw [hA5, hB5, hrhs0 _ (by decide)] at e5
    have e6 := h ⟨6, by decide⟩; rw [hA6, hB6, hrhs0 _ (by decide)] at e6
    refine ⟨⟨by simpa using e2, by simpa using e0, by linarith⟩, Prod.ext ?_ ?_⟩
    · simp only [SLC.Sharp.advance]; linarith
    · simp only [SLC.Sharp.advance]; linarith
  · rintro ⟨⟨hy, hx, hcap⟩, hxy⟩
    have hxy0 : y j0 = 2 * x j0 - x j1 := congrArg Prod.fst hxy
    have hxy1 : y j1 = 2 * x j1 := congrArg Prod.snd hxy
    intro i
    fin_cases i
    · rw [hA0, hB0, hrhs0 _ (by decide)]; linarith
    · rw [hA1, hB1, hrhs0 _ (by decide)]; linarith
    · rw [hA2, hB2, hrhs2]; linarith
    · rw [hA3, hB3, hrhs0 _ (by decide)]; linarith
    · rw [hA4, hB4, hrhs0 _ (by decide)]; linarith
    · rw [hA5, hB5, hrhs0 _ (by decide)]; linarith
    · rw [hA6, hB6, hrhs0 _ (by decide)]; linarith

private theorem sharpRows_step_iff {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (x y : Vec n) :
    (sharpRows hn k).Step x y ↔
      SLC.Sharp.ZStep (2 ^ k) (fun i => if i = 0 then x ⟨0, by omega⟩ else x ⟨1, by omega⟩)
        (fun i => if i = 0 then y ⟨0, by omega⟩ else y ⟨1, by omega⟩) := by
  have hQ := sharpRows_over_iff (K := ℚ) hn k (SLC.IntegerHull.castVec x) (SLC.IntegerHull.castVec y)
  have hstep : (sharpRows hn k).Step x y ↔
      SLC.Separations.Over ℚ (sharpRows hn k)
        (SLC.IntegerHull.castVec x) (SLC.IntegerHull.castVec y) :=
    SLC.Theorem45.rows_step_iff_over_rat (sharpRows hn k) x y
  rw [hstep, hQ]
  change SLC.Sharp.Step (2 : ℚ) ((2 ^ k : ℕ) : ℚ)
      ((x ⟨0, by omega⟩ : ℚ), (x ⟨1, by omega⟩ : ℚ))
      ((y ⟨0, by omega⟩ : ℚ), (y ⟨1, by omega⟩ : ℚ)) ↔
    SLC.Sharp.Step (2 : ℤ) (2 ^ k : ℤ) (x ⟨0, by omega⟩, x ⟨1, by omega⟩)
      (y ⟨0, by omega⟩, y ⟨1, by omega⟩)
  simp only [SLC.Sharp.Step, SLC.Sharp.guard, SLC.Sharp.advance, Prod.mk.injEq]
  exact_mod_cast Iff.rfl

theorem sharpRows_bits_linear {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    let L := (encodePackedRows ⟨n, 7, sharpRows hn k⟩).length
    k ≤ L ∧ L ≤ (84 * n + 28) * k + (422 * n + 200) := by
  intro L
  have hconv := encodePackedRows_converse_bounds (sharpRows hn k)
  have hentry : (2 ^ k : ℕ) ≤ 2 ^ L := by
    have hA1 := (hconv.2.2.2.1 ⟨1, by decide⟩).2.1 ⟨1, by omega⟩
    have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    have heq : (sharpRows hn k).A ⟨1, by decide⟩ ⟨1, by omega⟩ = (2 ^ k : ℤ) := by
      simp [sharpRows, SLC.Separations.Sync.rows_A, hne]
    rw [heq] at hA1
    simpa using hA1
  have hk_le : k ≤ L := Nat.pow_le_pow_iff_right (by decide : 1 < 2) |>.mp hentry
  have hA_lt : ∀ i j, ((sharpRows hn k).A i j).natAbs < 2 ^ (k + 2) := by
    intro i j
    have h0 : (0 : ℕ) < 2 ^ (k + 2) := Nat.pow_pos (by decide)
    have h1 : (1 : ℕ) < 2 ^ (k + 2) := Nat.one_lt_two_pow (by omega)
    have h2 : (2 : ℕ) < 2 ^ (k + 2) := by
      calc (2 : ℕ) = 2 ^ 1 := by decide
        _ < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hpow : 2 ^ k < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
    fin_cases i <;> simp only [sharpRows, SLC.Separations.Sync.rows_A] <;>
      split_ifs <;> simp [h0, h1, h2, hpow]
  have hB_lt : ∀ i j, ((sharpRows hn k).B i j).natAbs < 2 ^ (k + 2) := by
    intro i j
    have h0 : (0 : ℕ) < 2 ^ (k + 2) := Nat.pow_pos (by decide)
    have h1 : (1 : ℕ) < 2 ^ (k + 2) := Nat.one_lt_two_pow (by omega)
    fin_cases i <;> simp only [sharpRows, SLC.Separations.Sync.rows_B] <;>
      first | (split_ifs <;> simp [h0, h1]) | simp [h0]
  have hc_lt : ∀ i, ((sharpRows hn k).rhs i).natAbs < 2 ^ (k + 2) := by
    intro i
    have h0 : (0 : ℕ) < 2 ^ (k + 2) := Nat.pow_pos (by decide)
    have h1 : (1 : ℕ) < 2 ^ (k + 2) := Nat.one_lt_two_pow (by omega)
    fin_cases i <;> simp only [sharpRows, SLC.Separations.Sync.rows_rhs] <;>
      first | exact h0 | exact h1
  have hrows : ∀ t ∈ List.ofFn (fun i : Fin 7 =>
      ((sharpRows hn k).A i, (sharpRows hn k).B i, (sharpRows hn k).rhs i)),
      (encodeRow n t.1 t.2.1 t.2.2).length ≤ 3 * n * (2 * (k + 2) + 6) + 2 * (k + 2) + 8 := by
    intro t ht
    rw [List.mem_ofFn] at ht
    obtain ⟨i, rfl⟩ := ht
    exact length_encodeRow_le (hA_lt i) (hB_lt i) (hc_lt i)
  have hlist := length_encodeList_le hrows
  rw [List.length_ofFn] at hlist
  have hlen : L ≤ 2 * n + 2 + (2 * 7 + 2 + 7 * (2 * (3 * n * (2 * (k + 2) + 6) + 2 * (k + 2) + 8) + 2)) := by
    simp only [L, encodePackedRows, length_pair, length_unary]
    omega
  have hlin : 2 * n + 2 + (2 * 7 + 2 + 7 * (2 * (3 * n * (2 * (k + 2) + 6) + 2 * (k + 2) + 8) + 2)) =
      (84 * n + 28) * k + (422 * n + 200) := by ring
  exact ⟨hk_le, hlen.trans_eq hlin⟩

private theorem sharpRows_fields_exact {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) (hEx : SLC.Sharp.Exact (2 : K) ((2 ^ k : ℕ) : K) (2 ^ k + 1) (2 * 2 ^ k + 1)) :
    (∀ d, (∃ a b, SLC.Chain.Rank (K := K) (SLC.Separations.Over K (sharpRows hn k)) d a b) ↔
      2 ^ k + 1 ≤ d) ∧
    (∀ t, (∃ x, PathFrom (SLC.Separations.Over K (sharpRows hn k)) x t) ↔
      t ≤ 2 * 2 ^ k + 1) := by
  let proj : (Fin n → K) →ₗ[K] (K × K) :=
    { toFun := fun x => (x ⟨0, by omega⟩, x ⟨1, by omega⟩)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let liftFn : (K × K) → (Fin n → K) := fun u j =>
    if j = ⟨0, by omega⟩ then u.1 else if j = ⟨1, by omega⟩ then u.2 else 0
  let lift : (K × K) →ₗ[K] (Fin n → K) :=
    { toFun := liftFn
      map_add' := fun u v => by funext j; dsimp [liftFn]; split_ifs <;> simp
      map_smul' := fun c u => by funext j; dsimp [liftFn]; split_ifs <;> simp }
  have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hproj_lift : ∀ u, proj (lift u) = u := by
    intro u
    ext <;> simp [proj, lift, liftFn, hne]
  constructor
  · intro d
    rw [← hEx.1 d]
    constructor
    · rintro ⟨a, b, rk⟩
      refine ⟨fun i => (a i).comp lift, b, fun u v huv => ?_⟩
      apply rk (lift u) (lift v)
      rw [sharpRows_over_iff]
      change SLC.Sharp.Step (2 : K) ((2 ^ k : ℕ) : K) (proj (lift u)) (proj (lift v))
      rw [hproj_lift, hproj_lift]
      exact huv
    · rintro ⟨a, b, rk⟩
      refine ⟨fun i => (a i).comp proj, b, fun x y hxy => ?_⟩
      rw [sharpRows_over_iff] at hxy
      exact rk (proj x) (proj y) hxy
  · intro t
    rw [← hEx.2 t]
    constructor
    · rintro ⟨_, x, _, hx⟩
      exact ⟨proj (x 0), fun s => proj (x s), rfl, fun s hs => (sharpRows_over_iff hn k _ _).mp (hx s hs)⟩
    · rintro ⟨_, u, _, hu⟩
      refine ⟨lift (u 0), fun s => lift (u s), rfl, fun s hs => (sharpRows_over_iff hn k _ _).mpr ?_⟩
      change SLC.Sharp.Step (2 : K) ((2 ^ k : ℕ) : K) (proj (lift (u s))) (proj (lift (u (s + 1))))
      rw [hproj_lift, hproj_lift]
      exact hu s hs

private def projVec {n : ℕ} (hn : 2 ≤ n) (x : Vec n) : Vec 2 :=
  fun i => if i = 0 then x ⟨0, by omega⟩ else x ⟨1, by omega⟩

private def liftVec {n : ℕ} (hn : 2 ≤ n) (u : Vec 2) : Vec n :=
  fun j => if j = ⟨0, by omega⟩ then u 0 else if j = ⟨1, by omega⟩ then u 1 else 0

private def projAffine {n : ℕ} (hn : 2 ≤ n) (a : SLC.Ranking.Affine n) : SLC.Ranking.Affine 2 where
  coeff j := if j = 0 then a.coeff ⟨0, by omega⟩ else a.coeff ⟨1, by omega⟩
  constant := a.constant

private def liftAffine {n : ℕ} (hn : 2 ≤ n) (a : SLC.Ranking.Affine 2) : SLC.Ranking.Affine n where
  coeff j := if j = ⟨0, by omega⟩ then a.coeff 0 else if j = ⟨1, by omega⟩ then a.coeff 1 else 0
  constant := a.constant

private theorem sharpRows_int_exact {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (∀ m, SLC.IntegerHull.IntegerRank (sharpRows hn k).Step m ↔ 2 ^ k + 1 ≤ m + 1) ∧
    (∀ t, (∃ x, PathFrom (sharpRows hn k).Step x t) ↔ t ≤ 2 * 2 ^ k + 1) := by
  have h36 := SLC.Sharp.theorem36_integer (2 ^ k)
  have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hproj_lift : ∀ u, projVec hn (liftVec hn u) = u := by
    intro u
    funext i
    fin_cases i <;> simp [projVec, liftVec, hne]
  have hproj_eval : ∀ (a : SLC.Ranking.Affine n) (w : Vec 2),
      (projAffine hn a).eval w = a.eval (liftVec hn w) := by
    intro a w
    unfold SLC.Ranking.Affine.eval projAffine
    rw [Fin.sum_univ_two]
    have h1 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h1, ↓reduceIte]
    have hsum : (∑ j : Fin n, a.coeff j * (liftVec hn w j : ℚ)) =
        a.coeff ⟨0, by omega⟩ * (w 0 : ℚ) + a.coeff ⟨1, by omega⟩ * (w 1 : ℚ) := by
      have hterm : ∀ j : Fin n, a.coeff j * (liftVec hn w j : ℚ) =
          (if j = ⟨0, by omega⟩ then a.coeff ⟨0, by omega⟩ * (w 0 : ℚ) else 0) +
          (if j = ⟨1, by omega⟩ then a.coeff ⟨1, by omega⟩ * (w 1 : ℚ) else 0) := by
        intro j
        dsimp [liftVec]
        by_cases hj0 : j = ⟨0, by omega⟩
        · subst hj0; simp
        · by_cases hj1 : j = ⟨1, by omega⟩
          · subst hj1; simp [hj0]
          · simp [hj0, hj1]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib]
      simp
    rw [hsum]
  have hlift_eval : ∀ (a : SLC.Ranking.Affine 2) (z : Vec n),
      (liftAffine hn a).eval z = a.eval (projVec hn z) := by
    intro a z
    unfold SLC.Ranking.Affine.eval liftAffine projVec
    rw [Fin.sum_univ_two]
    have h1 : (1 : Fin 2) ≠ 0 := by decide
    simp only [h1, ↓reduceIte]
    have hsum : (∑ j : Fin n,
        (if j = ⟨0, by omega⟩ then a.coeff 0 else
          if j = ⟨1, by omega⟩ then a.coeff 1 else 0) * (z j : ℚ)) =
        a.coeff 0 * (z ⟨0, by omega⟩ : ℚ) + a.coeff 1 * (z ⟨1, by omega⟩ : ℚ) := by
      have hterm : ∀ j : Fin n,
          (if j = ⟨0, by omega⟩ then a.coeff 0 else
            if j = ⟨1, by omega⟩ then a.coeff 1 else 0) * (z j : ℚ) =
          (if j = ⟨0, by omega⟩ then a.coeff 0 * (z ⟨0, by omega⟩ : ℚ) else 0) +
          (if j = ⟨1, by omega⟩ then a.coeff 1 * (z ⟨1, by omega⟩ : ℚ) else 0) := by
        intro j
        by_cases hj0 : j = ⟨0, by omega⟩
        · subst hj0; simp
        · by_cases hj1 : j = ⟨1, by omega⟩
          · subst hj1; simp [hj0]
          · simp [hj0, hj1]
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_add_distrib]
      simp
    rw [hsum]
  constructor
  · intro m
    rw [← h36.2.2.1 m]
    constructor
    · rintro ⟨f, rk⟩
      refine ⟨fun i => projAffine hn (f i), fun u v huv => ?_⟩
      have hstep : (sharpRows hn k).Step (liftVec hn u) (liftVec hn v) := by
        rw [sharpRows_step_iff]
        change SLC.Sharp.ZStep (2 ^ k) (projVec hn (liftVec hn u)) (projVec hn (liftVec hn v))
        rw [hproj_lift, hproj_lift]
        exact huv
      obtain ⟨idx, hon, hoff, hdrop⟩ := rk (liftVec hn u) (liftVec hn v) hstep
      refine ⟨idx, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · dsimp only; rw [hproj_eval]; exact hon
      · dsimp only; rw [hproj_eval]; exact hoff j hj
      · dsimp only; rw [hproj_eval, hproj_eval]; exact hdrop j hj
    · rintro ⟨f, rk⟩
      refine ⟨fun i => liftAffine hn (f i), fun x y hxy => ?_⟩
      rw [sharpRows_step_iff] at hxy
      obtain ⟨idx, hon, hoff, hdrop⟩ := rk (projVec hn x) (projVec hn y) hxy
      refine ⟨idx, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · dsimp only; rw [hlift_eval]; exact hon
      · dsimp only; rw [hlift_eval]; exact hoff j hj
      · dsimp only; rw [hlift_eval, hlift_eval]; exact hdrop j hj
  · intro t
    rw [← h36.2.2.2 t]
    constructor
    · rintro ⟨_, x, _, hx⟩
      exact ⟨projVec hn (x 0), fun s => projVec hn (x s), rfl,
        fun s hs => (sharpRows_step_iff hn k _ _).mp (hx s hs)⟩
    · rintro ⟨_, u, _, hu⟩
      refine ⟨liftVec hn (u 0), fun s => liftVec hn (u s), rfl,
        fun s hs => (sharpRows_step_iff hn k _ _).mpr ?_⟩
      change SLC.Sharp.ZStep (2 ^ k) (projVec hn (liftVec hn (u s))) (projVec hn (liftVec hn (u (s + 1))))
      rw [hproj_lift, hproj_lift]
      exact hu s hs

/-- **Theorem 17 Quantitative Exponential Bounds**:
1. **Worst-case exponential lower bound `2^{Θ_n(L)}`** in all three domains (`ℤ`, `ℚ`, `ℝ`)
   for every fixed dimension `n ≥ 2` (from `SLC.Sharp.theorem36` and `theorem36_integer`).
2. **Exponential upper bounds `2^{poly(L)}`**:
   - For integer uniform runtime (`T_ℤ < ∞`), `IntegerLift.bound` is bounded by
     `2 ^ theorem32ExponentPoly.eval (L + K)` (`Decision.theorem32_spaceCutoff_polyBounded`).
   - For Pólya degree cutoffs, `IntegerLift.paperPolyaCutoff` is bounded by
     `2 ^ p.eval (n + L + H_bits)` (`Lemma33Complete.paperPolyaCutoff_polyExp_bound`). -/
theorem theorem17_exponential_bounds :
    (∀ (n : ℕ) (hn : 2 ≤ n) (k : ℕ),
      let P := sharpRows hn k
      let L := (encodePackedRows ⟨n, 7, P⟩).length
      (k ≤ L ∧ L ≤ (84 * n + 28) * k + (422 * n + 200)) ∧
      ((∀ d, (∃ a b, SLC.Chain.Rank (K := ℚ) (SLC.Separations.Over ℚ P) d a b) ↔
        2 ^ k + 1 ≤ d) ∧
       (∀ t, (∃ x, PathFrom (SLC.Separations.Over ℚ P) x t) ↔ t ≤ 2 * 2 ^ k + 1)) ∧
      ((∀ d, (∃ a b, SLC.Chain.Rank (K := ℝ) (SLC.Separations.Over ℝ P) d a b) ↔
        2 ^ k + 1 ≤ d) ∧
       (∀ t, (∃ x, PathFrom (SLC.Separations.Over ℝ P) x t) ↔ t ≤ 2 * 2 ^ k + 1)) ∧
      ((∀ m, SLC.IntegerHull.IntegerRank P.Step m ↔ 2 ^ k + 1 ≤ m + 1) ∧
       (∀ t, (∃ x, PathFrom P.Step x t) ↔ t ≤ 2 * 2 ^ k + 1))) ∧
    (∀ {n r D U K : ℕ} (P : Rows n r), D ≤ 2 ^ K → U + 1 ≤ 2 ^ K →
      SLC.IntegerLift.bound n (SLC.IntegerLift.inputWidth P) D U ≤
        2 ^ theorem32ExponentPoly.eval ((encodePackedRows ⟨n, r, P⟩).length + K)) ∧
    (∃ p : Polynomial ℕ, ∀ n L H_bits : ℕ,
      SLC.IntegerLift.paperPolyaCutoff n L H_bits ≤ 2 ^ (p.eval (n + L + H_bits))) := by
  refine ⟨fun n hn k => ?_, fun P hD hU => (theorem32_spaceCutoff_polyBounded P hD hU).1,
    SLC.IntegerLift.paperPolyaCutoff_polyExp_bound⟩
  have h36 := SLC.Sharp.theorem36 (a := 2) (b := (2 ^ k : ℕ)) (by norm_num) (Nat.cast_nonneg _)
  have hfl1 : ⌊((2 : ℚ) - 1) * (2 ^ k : ℕ)⌋₊ = 2 ^ k := by
    have : ((2 : ℚ) - 1) * (2 ^ k : ℕ) = ((2 ^ k : ℕ) : ℚ) := by ring
    rw [this, Nat.floor_natCast]
  have hfl2 : ⌊(2 : ℚ) * (2 ^ k : ℕ)⌋₊ = 2 * 2 ^ k := by
    have : (2 : ℚ) * (2 ^ k : ℕ) = ((2 * 2 ^ k : ℕ) : ℚ) := by push_cast; ring
    rw [this, Nat.floor_natCast]
  have h36Q : SLC.Sharp.Exact (2 : ℚ) ((2 ^ k : ℕ) : ℚ) (2 ^ k + 1) (2 * 2 ^ k + 1) := by
    rw [hfl1, hfl2] at h36
    exact h36.1
  have h36R : SLC.Sharp.Exact (2 : ℝ) ((2 ^ k : ℕ) : ℝ) (2 ^ k + 1) (2 * 2 ^ k + 1) := by
    rw [hfl1, hfl2] at h36
    exact h36.2.1
  exact ⟨sharpRows_bits_linear hn k,
    sharpRows_fields_exact hn k h36Q,
    sharpRows_fields_exact hn k h36R,
    sharpRows_int_exact hn k⟩

/-! ## 6. Concrete `wordCostModel` Instantiation & Non-Degeneracy -/

/-- The concrete Turing-complete `wordCostModel` witnesses `Nonempty CostModel`,
admits nontrivial `P` languages (`allTrueProg`), and separates every bounded class
from arbitrary languages via `Concrete.diagLang`. -/
theorem theorem17_concrete_nondegenerate :
    Nonempty CostModel ∧
    InP Concrete.wordCostModel (fun x => ∀ b ∈ x, b = true) ∧
    (∃ L : Lang,
      ¬ InEXPTIME Concrete.wordCostModel L ∧
      ¬ InPSPACE Concrete.wordCostModel L ∧
      ¬ InNP Concrete.wordCostModel L ∧
      ¬ InCoNP Concrete.wordCostModel L ∧
      ¬ InDP Concrete.wordCostModel L ∧
      ¬ InNEXPTIME Concrete.wordCostModel L ∧
      ¬ InCoNEXPTIME Concrete.wordCostModel L ∧
      ¬ InP Concrete.wordCostModel L) :=
  ⟨Concrete.nonempty_costModel, Concrete.allTrueProg_inP, Concrete.exists_lang_not_decidable⟩

/-- Instantiation of `Theorem17Classification` on the concrete `Concrete.wordCostModel`
together with unconditional non-degeneracy of all complexity classes in `wordCostModel`. -/
theorem theorem17_concrete_classification
    (h17 : Theorem17Classification Concrete.wordCostModel) :
    Theorem17Classification Concrete.wordCostModel ∧
    (¬ InEXPTIME Concrete.wordCostModel Concrete.diagLang ∧
     ¬ InPSPACE Concrete.wordCostModel Concrete.diagLang ∧
     ¬ InNP Concrete.wordCostModel Concrete.diagLang ∧
     ¬ InCoNP Concrete.wordCostModel Concrete.diagLang ∧
     ¬ InDP Concrete.wordCostModel Concrete.diagLang ∧
     ¬ InNEXPTIME Concrete.wordCostModel Concrete.diagLang ∧
     ¬ InCoNEXPTIME Concrete.wordCostModel Concrete.diagLang ∧
     ¬ InP Concrete.wordCostModel Concrete.diagLang) :=
  ⟨h17,
   Concrete.diagLang_not_inEXPTIME,
   Concrete.diagLang_not_inPSPACE,
   Concrete.diagLang_not_inNP,
   Concrete.diagLang_not_inCoNP,
   Concrete.diagLang_not_inDP,
   Concrete.diagLang_not_inNEXPTIME,
   Concrete.diagLang_not_inCoNEXPTIME,
   Concrete.diagLang_not_inP⟩

end SLC.Master
