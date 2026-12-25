import SLC.Paper.DecisionComplexity
import SLC.Paper.SeparationChain
import SLC.Paper.SubsetLevels
import SLC.Paper.SubsetPairs
import SLC.Paper.SeparationPromise
import SLC.Paper.Isolation
import SLC.Paper.BoundedGraphIsolation
import SLC.Paper.BoundedGraphWidth
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bit-Level Serialization and Complexity Classifications for Separation Results

This module closes the bit-level serialization, `PolyBounded` output size bounds,
and parametric `CostModel` complexity classifications for **Theorem 39**,
**Corollary 41**, **Proposition 43**, and **Corollary 44**:

1. **Theorem 39 (`C_j \ C_i` for `i < j : Fin 5`)**:
   - Canonical packed-word languages `levelLang k` (`k : Fin 5`) and difference
     languages `diffLang i j`, together with exact identifications with
     `fieldFiniteTimeRatLang`, `fieldFiniteDepthRatLang`, and the real/rational/grid
     termination languages.
   - Explicit polynomial bit-size bound `pairLoopSizePoly` for `pairLoop I J i`.
   - `diffLang_inDP`, `theorem39_dpHard_packed` (for all 10 strict pairs `i < j`),
     and `theorem39_dpComplete`.
2. **Corollary 41 (Promise Reduction `Separations.Promise.out`)**:
   - Explicit polynomial bit-size bound `promise41SizePoly` for `Promise.out L`.
   - Promise set `promise41Set` (`C3` and unbounded integer paths) and
     `corollary41_coNPHard_and_complete`.
3. **Proposition 43 (`Isolation.transform` Bit-Size Bounds)**:
   - Explicit polynomial bit-size bound `prop43SizePoly` uniformly covering both
     `Isolation.transform P bounded` and the empty-input branch
     `Isolation.transform Isolation.emptyRows true`.
4. **Corollary 44 (`PSPACE`-Hardness & `PSPACE`-Completeness)**:
   - Languages `boundedTermNoDepthLang` and `boundedDetTermNoDepthLang n m`.
   - Fixed-dimension bounded deterministic isolated tape simulation
     `tapeIsolatedLoop` with linear bit-length bound and `corollary44_pspaceHard` /
     `corollary44_pspaceComplete`.
-/

namespace SLC.Complexity.Separations

open SLC.Complexity SLC.Complexity.Decision

/-! ## 1. Theorem 39: Packed `C_k` Levels, Differences, and `DP`-Completeness -/

/-- Canonical packed-word language for level `k : Fin 5` (`C₁` through `C₅`). -/
def levelLang (k : Fin 5) : Lang :=
  fun w => ∃ L : SLC.Separations.Loop, w = encLoopPacked L ∧ L ∈ SLC.SubsetRows.level k

theorem levelLang_iff_decode (k : Fin 5) (w : Word) :
    levelLang k w ↔ ∃ (n r : ℕ) (P : Rows n r),
      decodePackedRows w = some ⟨n, r, P⟩ ∧
      (⟨n, r, P⟩ : SLC.Separations.Loop) ∈ SLC.SubsetRows.level k := by
  constructor
  · rintro ⟨L, rfl, hL⟩
    exact ⟨L.dim, L.rows, L.data, decodePackedRows_encodePackedRows L.dim L.rows L.data, hL⟩
  · rintro ⟨n, r, P, hw, hL⟩
    exact ⟨⟨n, r, P⟩, (decodePackedRows_eq_some_iff w ⟨n, r, P⟩).mp hw, hL⟩

theorem levelLang_mono {i j : Fin 5} (hij : i ≤ j) {w : Word} (hw : levelLang i w) :
    levelLang j w := by
  obtain ⟨L, rfl, hL⟩ := hw
  exact ⟨L, rfl, SLC.SubsetRows.level_strict.monotone hij hL⟩

private theorem finiteTime_iff_c1 {n r : ℕ} (P : Rows n r) :
    SLC.Saturated.FiniteTime (ratA P) (ratB P) (ratC P) ↔
      (⟨n, r, P⟩ : SLC.Separations.Loop) ∈ SLC.Separations.C1 := by
  dsimp only [SLC.Saturated.FiniteTime, SLC.Separations.C1]
  rw [SLC.IntegerHull.relation_eq_over P]
  constructor
  · rintro ⟨d, hd⟩
    refine ⟨d, fun z hpath => ?_⟩
    exact Nat.not_succ_le_self d (hd z (d + 1) hpath)
  · rintro ⟨m, hm⟩
    refine ⟨m, fun z t hpath => ?_⟩
    by_contra hlt
    have hm1 : m + 1 ≤ t := Nat.lt_of_not_ge hlt
    rcases hpath with ⟨u, hu0, hstep⟩
    exact hm z ⟨u, hu0, fun i hi => hstep i (lt_of_lt_of_le hi hm1)⟩

/-- `levelLang 0` (`C₁`) coincides with `fieldFiniteTimeRatLang`. -/
theorem levelLang_zero_eq : levelLang 0 = fieldFiniteTimeRatLang := by
  funext w
  apply propext
  rw [levelLang_iff_decode]
  constructor <;> rintro ⟨n, r, P, hw, h⟩
  · exact ⟨n, r, P, hw, (finiteTime_iff_c1 P).mpr h⟩
  · exact ⟨n, r, P, hw, (finiteTime_iff_c1 P).mp h⟩

/-- `levelLang 0` (`C₁`) also coincides with `fieldFiniteTimeRealLang`. -/
theorem levelLang_zero_eq_real : levelLang 0 = fieldFiniteTimeRealLang :=
  levelLang_zero_eq.trans fieldFiniteTimeRatLang_eq_real

/-- `levelLang 1` (`C₂`) coincides with `fieldFiniteDepthRatLang`. -/
theorem levelLang_one_eq : levelLang 1 = fieldFiniteDepthRatLang := by
  rw [fieldFiniteDepthRatLang_eq_loop]
  rfl

/-- `levelLang 1` (`C₂`) also coincides with `fieldFiniteDepthRealLang`, `ratCoverLang`,
`realCoverLang`, `ratDTILang`, and `realDTILang`. -/
theorem levelLang_one_equivs :
    levelLang 1 = fieldFiniteDepthRealLang ∧
    levelLang 1 = ratCoverLang ∧
    levelLang 1 = realCoverLang ∧
    levelLang 1 = ratDTILang ∧
    levelLang 1 = realDTILang := by
  have h1 := levelLang_one_eq
  refine ⟨h1.trans fieldFiniteDepthRatLang_eq_real, ?_, ?_, ?_, ?_⟩
  · exact h1.trans prop21_domain_equiv.2.2.1.symm
  · exact h1.trans (prop21_domain_equiv.2.2.1.symm.trans prop21_domain_equiv.1)
  · exact h1.trans prop21_domain_equiv.2.2.2.symm
  · exact h1.trans (prop21_domain_equiv.2.2.2.symm.trans prop21_domain_equiv.2.1)

/-- Packed-word language for real termination (`C₃`). -/
def realTerminationLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧ ¬ Nontermination (SLC.Separations.Over ℝ P)

/-- Packed-word language for rational termination (`C₄`). -/
def ratTerminationLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧ ¬ Nontermination (SLC.Separations.Over ℚ P)

/-- Packed-word language for common-grid termination (`C₅`). -/
def gridTerminationLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧
    ∀ q : ℕ, 0 < q → ¬ Nontermination (SLC.Grid.OnGrid P q)

theorem levelLang_two_eq : levelLang 2 = realTerminationLang := by
  funext w
  exact propext (levelLang_iff_decode 2 w)

theorem levelLang_three_eq : levelLang 3 = ratTerminationLang := by
  funext w
  exact propext (levelLang_iff_decode 3 w)

theorem levelLang_four_eq : levelLang 4 = gridTerminationLang := by
  funext w
  exact propext (levelLang_iff_decode 4 w)

theorem levelLang_two_iff_loopTerm_real (w : Word) :
    levelLang 2 w ↔ (∃ L : SLC.Separations.Loop, w = encLoopPacked L) ∧
      LoopTerm_Real encLoopPacked w := by
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨⟨L, rfl⟩, ?_⟩
    rintro ⟨L', heq, hnt⟩
    obtain rfl := encLoopPacked_injective heq
    exact hL hnt
  · rintro ⟨⟨L, rfl⟩, hterm⟩
    refine ⟨L, rfl, fun hnt => hterm ⟨L, rfl, hnt⟩⟩

theorem levelLang_three_iff_loopTerm_rat (w : Word) :
    levelLang 3 w ↔ (∃ L : SLC.Separations.Loop, w = encLoopPacked L) ∧
      LoopTerm_Rat encLoopPacked w := by
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨⟨L, rfl⟩, ?_⟩
    rintro ⟨L', heq, hnt⟩
    obtain rfl := encLoopPacked_injective heq
    exact hL hnt
  · rintro ⟨⟨L, rfl⟩, hterm⟩
    refine ⟨L, rfl, fun hnt => hterm ⟨L, rfl, hnt⟩⟩

theorem levelLang_four_iff_loopTerm_grid (w : Word) :
    levelLang 4 w ↔ (∃ L : SLC.Separations.Loop, w = encLoopPacked L) ∧
      ¬ LoopNT_Grid encLoopPacked w := by
  constructor
  · rintro ⟨L, rfl, hL⟩
    refine ⟨⟨L, rfl⟩, ?_⟩
    rintro ⟨L', heq, q, hq, hnt⟩
    obtain rfl := encLoopPacked_injective heq
    exact hL q hq hnt
  · rintro ⟨⟨L, rfl⟩, hterm⟩
    refine ⟨L, rfl, fun q hq hnt => hterm ⟨L, rfl, q, hq, hnt⟩⟩

/-- Difference language `levelLang j \ levelLang i` for Theorem 39. -/
def diffLang (i j : Fin 5) : Lang :=
  fun w => levelLang j w ∧ ¬ levelLang i w

theorem diffLang_eq_co_and (i j : Fin 5) :
    diffLang i j = fun w => co (levelLang i) w ∧ levelLang j w := by
  funext w
  exact propext and_comm

theorem diffLang_eq_loopDiff (i j : Fin 5) :
    diffLang i j = LoopDiff encLoopPacked i j := by
  funext w
  apply propext
  constructor
  · rintro ⟨⟨L, rfl, hj⟩, hi⟩
    refine ⟨L, rfl, hj, fun hLi => hi ⟨L, rfl, hLi⟩⟩
  · rintro ⟨L, rfl, hj, hi⟩
    refine ⟨⟨L, rfl, hj⟩, ?_⟩
    rintro ⟨L', heq, hLi⟩
    obtain rfl := encLoopPacked_injective heq
    exact hi hLi

/-- Explicit `Polynomial ℕ` upper bound on the packed bit-length of `pairLoop I J i`
in `(I.n + J.n + b)` under `I.Fits b` and `J.Fits b`. -/
noncomputable def pairLoopSizePoly : Polynomial ℕ :=
  packedRowsSizePoly.comp
    (Polynomial.C 4 * Polynomial.X * Polynomial.X + Polynomial.C 7 * Polynomial.X + Polynomial.C 43)

theorem length_encLoopPacked_pairLoop_le (I J : SLC.SubsetRows.FiniteInstance)
    (i : Fin 5) (b : ℕ) (hi : I.Fits b) (hj : J.Fits b) :
    (encLoopPacked (SLC.SubsetRows.pairLoop I J i)).length ≤
      pairLoopSizePoly.eval (I.n + J.n + b) := by
  set S := I.n + J.n + b
  obtain ⟨hdim_raw, hrows_raw⟩ := SLC.SubsetRows.pair_size I J i
  have hent := SLC.SubsetRows.pair_entries I J i b hi hj
  have hIn : I.n ≤ S := by omega
  have hJn : J.n ≤ S := by omega
  have hbS : b ≤ S := by omega
  have hI2 : I.n * I.n ≤ S * S := Nat.mul_le_mul hIn hIn
  have hJ2 : J.n * J.n ≤ S * S := Nat.mul_le_mul hJn hJn
  have hdim : (SLC.SubsetRows.pairLoop I J i).dim ≤ 4 * S * S + S + 40 := by
    have h2 : 2 * (SLC.SubsetRows.pairLoop I J i).dim ≤ 2 * (S * S + S + 7) := by nlinarith
    have h1 : (SLC.SubsetRows.pairLoop I J i).dim ≤ S * S + S + 7 := by omega
    nlinarith
  have hrows : (SLC.SubsetRows.pairLoop I J i).rows ≤ 4 * S * S + S + 40 := by
    have hIJ : I.n + J.n ≤ S := by omega
    have hsum_sq : I.n * I.n + J.n * J.n ≤ S * S := by nlinarith
    calc (SLC.SubsetRows.pairLoop I J i).rows
        ≤ 4 * (I.n * I.n + J.n * J.n) + 40 := hrows_raw
      _ ≤ 4 * (S * S) + 40 := by omega
      _ ≤ 4 * S * S + S + 40 := by rw [mul_assoc]; omega
  have hpow : 2 ^ (6 * (I.n + J.n) + b + 3) ≤ 2 ^ (6 * S + 3) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hpos : 0 < 2 ^ (6 * (I.n + J.n) + b + 3) := Nat.pow_pos (by decide)
  have hA : ∀ r' c', ((SLC.SubsetRows.pairLoop I J i).data.A r' c').natAbs < 2 ^ (6 * S + 3) := by
    intro r' c'
    have h1 := (hent r').2.1 c'
    omega
  have hB : ∀ r' c', ((SLC.SubsetRows.pairLoop I J i).data.B r' c').natAbs < 2 ^ (6 * S + 3) := by
    intro r' c'
    have h1 := (hent r').2.2 c'
    omega
  have hc : ∀ r', ((SLC.SubsetRows.pairLoop I J i).data.rhs r').natAbs < 2 ^ (6 * S + 3) := by
    intro r'
    have h1 := (hent r').1
    omega
  have hpoly := length_encodePackedRows_le_poly (SLC.SubsetRows.pairLoop I J i).data
    hdim hrows hA hB hc
  rw [pairLoopSizePoly, Polynomial.eval_comp]
  refine hpoly.trans (monotone_eval_nat packedRowsSizePoly ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  nlinarith

/-- If both `levelLang i` and `levelLang j` lie in `coNP`, then `diffLang i j ∈ DP`. -/
theorem diffLang_inDP (M : CostModel) {i j : Fin 5}
    (hi : InCoNP M (levelLang i)) (hj : InCoNP M (levelLang j)) :
    InDP M (diffLang i j) :=
  ⟨co (levelLang i), levelLang j, hi, hj, fun _ => and_comm⟩

/-- **Theorem 39 (`DP`-hardness)** on packed binary `Word`s for every strict inclusion
`i < j : Fin 5`. -/
theorem theorem39_dpHard_packed (M : CostModel)
    (encSS : SSInstance → Word) (hinjSS : Function.Injective encSS)
    (hNP : NPHard M (SubsetSumLang encSS))
    (hCoNP : CoNPHard M (SubsetSumNoLang encSS))
    (i j : Fin 5) (hij : i < j)
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I J : SSInstance,
      g (pair (encSS I) (encSS J)) = encLoopPacked (SLC.SubsetRows.pairLoop I J i))
    (hg_bad : ∀ z : Word, (¬ ∃ I J : SSInstance, z = pair (encSS I) (encSS J)) →
      g z = encLoopPacked trivialC1Loop) :
    DPHard M (diffLang i j) := by
  rw [diffLang_eq_loopDiff]
  exact SLC.Complexity.theorem39_dpHard M encSS encLoopPacked hinjSS encLoopPacked_injective
    hNP hCoNP i j hij g p t ht hcomp hg_valid hg_bad

/-- **Theorem 39 (`DP`-hardness for all 10 pairs `i < j : Fin 5`)** given a polytime
pair compiler for each lower index `i : Fin 5`. -/
theorem theorem39_all_pairs_dpHard (M : CostModel)
    (encSS : SSInstance → Word) (hinjSS : Function.Injective encSS)
    (hNP : NPHard M (SubsetSumLang encSS))
    (hCoNP : CoNPHard M (SubsetSumNoLang encSS))
    (hcomp_pair : ∀ i : Fin 5, ∃ (g : Word → Word) (p : M.Program) (t : ℕ → ℕ),
      PolyTime t ∧ Computes M p g t ∧
      (∀ I J : SSInstance,
        g (pair (encSS I) (encSS J)) = encLoopPacked (SLC.SubsetRows.pairLoop I J i)) ∧
      (∀ z : Word, (¬ ∃ I J : SSInstance, z = pair (encSS I) (encSS J)) →
        g z = encLoopPacked trivialC1Loop)) :
    ∀ i j : Fin 5, i < j → DPHard M (diffLang i j) := by
  intro i j hij
  obtain ⟨g, p, t, ht, hcomp, hval, hbad⟩ := hcomp_pair i
  exact theorem39_dpHard_packed M encSS hinjSS hNP hCoNP i j hij g p t ht hcomp hval hbad

/-- **Theorem 39 (`DP`-completeness)** for any pair `i < j : Fin 5` whose endpoints
`levelLang i` and `levelLang j` lie in `coNP` (in particular all pairs from `{0, 1, 2, 4}`,
corresponding to `{C₁, C₂, C₃, C₅}`). -/
theorem theorem39_dpComplete (M : CostModel)
    (encSS : SSInstance → Word) (hinjSS : Function.Injective encSS)
    (hNP : NPHard M (SubsetSumLang encSS))
    (hCoNP : CoNPHard M (SubsetSumNoLang encSS))
    (i j : Fin 5) (hij : i < j)
    (hi : InCoNP M (levelLang i)) (hj : InCoNP M (levelLang j))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I J : SSInstance,
      g (pair (encSS I) (encSS J)) = encLoopPacked (SLC.SubsetRows.pairLoop I J i))
    (hg_bad : ∀ z : Word, (¬ ∃ I J : SSInstance, z = pair (encSS I) (encSS J)) →
      g z = encLoopPacked trivialC1Loop) :
    DPComplete M (diffLang i j) :=
  ⟨diffLang_inDP M hi hj,
    theorem39_dpHard_packed M encSS hinjSS hNP hCoNP i j hij g p t ht hcomp hg_valid hg_bad⟩

/-! ## 2. Corollary 41: Promise Reduction `Separations.Promise.out` & `coNP`-Completeness -/

/-- Explicit `Polynomial ℕ` bit-length bound for `SLC.Separations.Promise.out L`
in `(encLoopPacked L).length`. -/
noncomputable def promise41SizePoly : Polynomial ℕ :=
  packedRowsSizePoly.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 16)

theorem length_encLoopPacked_promise_out_le (L : SLC.Separations.Loop) :
    (encLoopPacked (SLC.Separations.Promise.out L)).length ≤
      promise41SizePoly.eval (encLoopPacked L).length := by
  set w := encLoopPacked L
  have hconv := encodePackedRows_converse_bounds L.data
  have hdim_le : (SLC.Separations.Promise.out L).dim ≤ w.length + 13 := by
    rw [(SLC.Separations.Promise.size L).1]
    have h1 : L.dim ≤ w.length := hconv.1
    omega
  have hrows_le : (SLC.Separations.Promise.out L).rows ≤ w.length + 13 := by
    rw [(SLC.Separations.Promise.size L).2]
    have h2 : L.rows ≤ w.length := hconv.2.1
    omega
  have hpow_le : 2 ^ w.length ≤ 2 ^ (w.length + 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hL_bd : SLC.Separations.BoundedEntries L (2 ^ (w.length + 2)) := by
    intro i
    have hi := hconv.2.2.2.1 i
    exact ⟨hi.1.trans hpow_le, fun j => (hi.2.1 j).trans hpow_le,
      fun j => (hi.2.2 j).trans hpow_le⟩
  have h3_le : 3 ≤ 2 ^ (w.length + 2) := by
    have h4 : 2 ^ 2 ≤ 2 ^ (w.length + 2) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hout_bd := SLC.Separations.Promise.bounded_entries hL_bd h3_le
  have hpow_succ : 2 ^ (w.length + 2) < 2 ^ (w.length + 3) :=
    Nat.pow_lt_pow_right (by decide) (by omega)
  have hA : ∀ i j, ((SLC.Separations.Promise.out L).data.A i j).natAbs < 2 ^ (w.length + 3) :=
    fun i j => lt_of_le_of_lt ((hout_bd i).2.1 j) hpow_succ
  have hB : ∀ i j, ((SLC.Separations.Promise.out L).data.B i j).natAbs < 2 ^ (w.length + 3) :=
    fun i j => lt_of_le_of_lt ((hout_bd i).2.2 j) hpow_succ
  have hc : ∀ i, ((SLC.Separations.Promise.out L).data.rhs i).natAbs < 2 ^ (w.length + 3) :=
    fun i => lt_of_le_of_lt (hout_bd i).1 hpow_succ
  have hpoly := length_encodePackedRows_le_poly (SLC.Separations.Promise.out L).data
    hdim_le hrows_le hA hB hc
  rw [promise41SizePoly, Polynomial.eval_comp]
  refine hpoly.trans (monotone_eval_nat packedRowsSizePoly ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Set of packed loops satisfying the Corollary 41 promise:
real-terminating (`C₃`) with arbitrarily long finite integer paths. -/
def promise41Set : Set Word :=
  {w | ∃ R : SLC.Separations.Loop, w = encLoopPacked R ∧
    R ∈ SLC.Separations.C3 ∧ ∀ m : ℕ, ∃ z, PathFrom R.data.Step z m}

theorem encLoopPacked_promise_out_mem (L : SLC.Separations.Loop) :
    encLoopPacked (SLC.Separations.Promise.out L) ∈ promise41Set :=
  ⟨SLC.Separations.Promise.out L, rfl,
    SLC.Separations.Promise.real_terminating L,
    SLC.Separations.Promise.integer_unbounded L⟩

/-- **Corollary 41 (`coNP`-hardness and `coNP`-completeness with promise)**:
transfers `corollary41_promise_coNPHard` to `fieldFiniteDepthRatLang`,
`fieldFiniteDepthRealLang`, and `integerFiniteDepthLang` with reduction image
inside `promise41Set ∪ {encLoopPacked trivialC1Loop}`, and assembles
`CoNPComplete M` for all three languages. -/
theorem corollary41_coNPHard_and_complete (M : CostModel)
    (encSS : SSInstance → Word) (hinjSS : Function.Injective encSS)
    (hNP : NPHard M (SubsetSumLang encSS))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance,
      g (encSS I) = encLoopPacked (SLC.Separations.Promise.out I.toLoop))
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encSS I) →
      g x = encLoopPacked trivialC1Loop)
    (hMem_field : InCoNP M fieldFiniteDepthRatLang)
    (hMem_int : InCoNP M integerFiniteDepthLang) :
    (∀ x : Word, g x ∈ promise41Set ∪ {encLoopPacked trivialC1Loop}) ∧
    (∀ I : SSInstance, g (encSS I) ∈ promise41Set) ∧
    CoNPHard M fieldFiniteDepthRatLang ∧
    CoNPHard M fieldFiniteDepthRealLang ∧
    CoNPHard M integerFiniteDepthLang ∧
    CoNPComplete M fieldFiniteDepthRatLang ∧
    CoNPComplete M fieldFiniteDepthRealLang ∧
    CoNPComplete M integerFiniteDepthLang := by
  have himg : ∀ x : Word, g x ∈ promise41Set ∪ {encLoopPacked trivialC1Loop} := by
    intro x
    by_cases hx : ∃ I : SSInstance, x = encSS I
    · obtain ⟨I, rfl⟩ := hx
      left
      rw [hg_valid I]
      exact encLoopPacked_promise_out_mem I.toLoop
    · right
      rw [hg_bad x hx]
      rfl
  have hval : ∀ I : SSInstance, g (encSS I) ∈ promise41Set := by
    intro I
    rw [hg_valid I]
    exact encLoopPacked_promise_out_mem I.toLoop
  have h41 := SLC.Complexity.corollary41_promise_coNPHard M encSS encLoopPacked
    hinjSS encLoopPacked_injective hNP g p t ht hcomp hg_valid hg_bad
  have hhard_rat : CoNPHard M fieldFiniteDepthRatLang := by
    rw [fieldFiniteDepthRatLang_eq_loop]
    exact h41.2.1
  have hhard_real : CoNPHard M fieldFiniteDepthRealLang := by
    rw [fieldFiniteDepthRealLang_eq_loop]
    exact h41.2.2.1
  have hhard_int : CoNPHard M integerFiniteDepthLang := by
    rw [integerFiniteDepthLang_eq_loop]
    exact h41.2.2.2
  have hmem_real : InCoNP M fieldFiniteDepthRealLang := by
    simpa only [fieldFiniteDepthRatLang_eq_real] using hMem_field
  exact ⟨himg, hval, hhard_rat, hhard_real, hhard_int,
    ⟨hMem_field, hhard_rat⟩, ⟨hmem_real, hhard_real⟩, ⟨hMem_int, hhard_int⟩⟩

/-! ## 3. Proposition 43: Serialized Bit-Size Bounds for `Isolation.transform` -/

/-- Explicit `Polynomial ℕ` bit-length bound for `SLC.Isolation.transform` on both
normal inputs and the empty-input fallback `emptyRows`. -/
noncomputable def prop43SizePoly : Polynomial ℕ :=
  packedRowsSizePoly.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 20)

private theorem height_cast_of_boxHeight {d r : ℕ} {P : Rows d r} {H : ℕ}
    (h : SLC.IntegerHull.Box.Height P H) : SLC.Isolation.Height P (H : ℤ) := by
  intro i
  have hi := h i
  refine ⟨abs_le.mpr ?_, fun j => ⟨abs_le.mpr ?_, abs_le.mpr ?_⟩⟩
  · have := hi.1; omega
  · have := hi.2.1 j; omega
  · have := hi.2.2 j; omega

private theorem length_encodePackedRows_of_isolation_height {n m b : ℕ} (Q : Rows n m)
    {N : ℕ} (hn : n ≤ N) (hm : m ≤ N)
    (hH : SLC.Isolation.Height Q (2 ^ b : ℤ)) :
    (encodePackedRows ⟨n, m, Q⟩).length ≤ packedRowsSizePoly.eval (N + (b + 1)) := by
  have hpow : (2 ^ b : ℤ) < 2 ^ (b + 1) := by
    have hnat : (2 ^ b : ℕ) < 2 ^ (b + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b)
    exact_mod_cast hnat
  have hA : ∀ i j, (Q.A i j).natAbs < 2 ^ (b + 1) := by
    intro i j
    have h1 : |Q.A i j| ≤ (2 ^ b : ℤ) := ((hH i).2 j).1
    have h2 : (Q.A i j).natAbs ≤ 2 ^ b := by
      have : ((Q.A i j).natAbs : ℤ) ≤ (2 ^ b : ℤ) := by simpa [Int.natCast_natAbs] using h1
      exact_mod_cast this
    exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b))
  have hB : ∀ i j, (Q.B i j).natAbs < 2 ^ (b + 1) := by
    intro i j
    have h1 : |Q.B i j| ≤ (2 ^ b : ℤ) := ((hH i).2 j).2
    have h2 : (Q.B i j).natAbs ≤ 2 ^ b := by
      have : ((Q.B i j).natAbs : ℤ) ≤ (2 ^ b : ℤ) := by simpa [Int.natCast_natAbs] using h1
      exact_mod_cast this
    exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b))
  have hc : ∀ i, (Q.rhs i).natAbs < 2 ^ (b + 1) := by
    intro i
    have h1 : |Q.rhs i| ≤ (2 ^ b : ℤ) := (hH i).1
    have h2 : (Q.rhs i).natAbs ≤ 2 ^ b := by
      have : ((Q.rhs i).natAbs : ℤ) ≤ (2 ^ b : ℤ) := by simpa [Int.natCast_natAbs] using h1
      exact_mod_cast this
    exact lt_of_le_of_lt h2 (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self b))
  exact length_encodePackedRows_le_poly Q hn hm hA hB hc

theorem length_encodePackedRows_transform_le {d r : ℕ} (P : Rows d r) (bounded : Bool) :
    (encodePackedRows ⟨d + 4, r + 14, SLC.Isolation.transform P bounded⟩).length ≤
      prop43SizePoly.eval (encodePackedRows ⟨d, r, P⟩).length := by
  set w := encodePackedRows ⟨d, r, P⟩
  have hconv := encodePackedRows_converse_bounds P
  have hP_ht : SLC.Isolation.Height P (2 ^ (w.length + 4) : ℤ) := by
    have h1 := height_cast_of_boxHeight hconv.2.2.2.1
    have hpow : (2 ^ w.length : ℤ) ≤ (2 ^ (w.length + 4) : ℤ) := by
      have hnat : 2 ^ w.length ≤ 2 ^ (w.length + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast hnat
    intro i
    exact ⟨(h1 i).1.trans hpow, fun j => ⟨((h1 i).2 j).1.trans hpow, ((h1 i).2 j).2.trans hpow⟩⟩
  have h16 : (16 : ℤ) ≤ (2 : ℤ) ^ (w.length + 4) := by
    exact_mod_cast (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ w.length + 4 by omega))
  have h12 : (12 : ℤ) ≤ (2 : ℤ) ^ (w.length + 4) := by linarith
  have hQ_ht := SLC.Isolation.height P bounded h12 hP_ht
  have hd_le : d ≤ w.length := hconv.1
  have hr_le : r ≤ w.length := hconv.2.1
  have hpoly := length_encodePackedRows_of_isolation_height (SLC.Isolation.transform P bounded)
    (N := w.length + 15) (b := w.length + 4) (by omega) (by omega) (by simpa using hQ_ht)
  rw [prop43SizePoly, Polynomial.eval_comp]
  refine hpoly.trans (monotone_eval_nat packedRowsSizePoly ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

theorem length_encodePackedRows_emptyTransform_le {d r : ℕ} (P : Rows d r) :
    (encodePackedRows ⟨4, 15, SLC.Isolation.transform SLC.Isolation.emptyRows true⟩).length ≤
      prop43SizePoly.eval (encodePackedRows ⟨d, r, P⟩).length := by
  set w := encodePackedRows ⟨d, r, P⟩
  have h16 : (16 : ℤ) ≤ (2 : ℤ) ^ (w.length + 4) := by
    exact_mod_cast (by simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 4 ≤ w.length + 4 by omega))
  have hE_ht0 : SLC.Isolation.Height SLC.Isolation.emptyRows (2 ^ (w.length + 4) : ℤ) := by
    intro i
    refine ⟨?_, fun j => Fin.elim0 j⟩
    change |(1 : ℤ)| ≤ _
    norm_num
    linarith
  have h12 : (12 : ℤ) ≤ (2 : ℤ) ^ (w.length + 4) := by linarith
  have hQ_ht := SLC.Isolation.height SLC.Isolation.emptyRows true h12 hE_ht0
  have hpoly := length_encodePackedRows_of_isolation_height
    (SLC.Isolation.transform SLC.Isolation.emptyRows true)
    (N := w.length + 15) (b := w.length + 4) (by omega) (by omega) (by simpa using hQ_ht)
  rw [prop43SizePoly, Polynomial.eval_comp]
  refine hpoly.trans (monotone_eval_nat packedRowsSizePoly ?_)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

private theorem empty_bounded_field (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    SLC.Isolation.Bounded K (SLC.Isolation.transform SLC.Isolation.emptyRows true) := by
  refine ⟨2, by norm_num, fun x y h => ?_⟩
  obtain ⟨ht, hv, hw, hs, ft, fv, fw, hu, hu', _⟩ :=
    (SLC.Isolation.bounded_iff SLC.Isolation.emptyRows x y).mp h
  have h0 : |x 0| ≤ 2 ∧ |y 0| ≤ 2 := by
    rw [← ft, abs_of_nonneg ht]; constructor <;> linarith
  have h1 : |SLC.Isolation.ν x| ≤ 2 ∧ |SLC.Isolation.ν y| ≤ 2 := by
    rw [← fv, abs_of_nonneg hv]; constructor <;> linarith
  have h2 : |SLC.Isolation.ω x| ≤ 2 ∧ |SLC.Isolation.ω y| ≤ 2 := by
    rw [← fw, abs_of_nonneg hw]; constructor <;> linarith
  have h3 : |SLC.Isolation.υ x| ≤ 2 ∧ |SLC.Isolation.υ y| ≤ 2 := by
    rw [hu', abs_zero, abs_le]
    constructor
    · linarith
    · constructor <;> linarith
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ]
  exact ⟨h0, h1, h2, h3, fun i => Fin.elim0 i⟩

private theorem empty_rows_terminates : ¬ Nontermination SLC.Isolation.emptyRows.Step := by
  rintro ⟨_, x, _, h⟩
  have e : (1 : ℤ) ≤ 0 := h 0 0
  omega

private theorem empty_transform_deterministic :
    SLC.Isolation.Deterministic (SLC.Isolation.transform SLC.Isolation.emptyRows true) := by
  apply SLC.Isolation.deterministic_of_recession
  · exact fun x y _ => ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  · exact fun x y z _ _ => Subsingleton.elim _ _

/-- **Proposition 43 (`PolyBounded` Serialized Output Size)**:
both the unbounded transform `Isolation.transform P false` and the bounded-branch
construction of `Isolation.bounded_version` have serialized bit-length bounded by
`prop43SizePoly.eval (encodePackedRows ⟨d, r, P⟩).length`. -/
theorem proposition43_polyBounded {d r : ℕ} (P : Rows d r)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (SLC.Isolation.Isolates P (SLC.Isolation.transform P false) ∧
      (∀ n, ∃ x, PathFrom (SLC.Isolation.transform P false).Step x n) ∧
      (encodePackedRows ⟨d + 4, r + 14, SLC.Isolation.transform P false⟩).length ≤
        prop43SizePoly.eval (encodePackedRows ⟨d, r, P⟩).length) ∧
    (∃ (n m : ℕ) (Q : Rows n m), n ≤ d + 4 ∧ m ≤ r + 14 ∧ SLC.Isolation.Isolates P Q ∧
      (SLC.Isolation.Bounded K P → SLC.Isolation.Bounded K Q ∧
        (SLC.Isolation.Deterministic P → SLC.Isolation.Deterministic Q)) ∧
      (encodePackedRows ⟨n, m, Q⟩).length ≤
        prop43SizePoly.eval (encodePackedRows ⟨d, r, P⟩).length) := by
  refine ⟨⟨SLC.Isolation.isolates P false, SLC.Isolation.lengths P,
    length_encodePackedRows_transform_le P false⟩, ?_⟩
  by_cases h : ∃ a b : SLC.Isolation.Point K d, SLC.Isolation.FE P a b
  · obtain ⟨a, b, ok⟩ := h
    refine ⟨d + 4, r + 14, SLC.Isolation.transform P true, le_rfl, le_rfl,
      SLC.Isolation.isolates P true, fun fin =>
        ⟨SLC.Isolation.preserves_bounded P ok fin,
         SLC.Isolation.preserves_deterministic P true ok fin⟩,
      length_encodePackedRows_transform_le P true⟩
  · have hrows : 1 ≤ r := by
      by_contra e
      exact h ⟨0, 0, fun i => absurd i.isLt (by omega)⟩
    have hno : ¬ Nontermination P.Step := by
      rintro ⟨_, x, _, hx⟩
      refine h ⟨fun i => (x 0 i : K), fun i => (x 1 i : K), ?_⟩
      rw [SLC.Isolation.matrix_iff]
      intro i
      have hi := hx 0 i
      rw [P.lhs_eq] at hi
      exact_mod_cast hi
    have hiso : SLC.Isolation.Isolates P (SLC.Isolation.transform SLC.Isolation.emptyRows true) :=
      ⟨(SLC.Isolation.nontermination_iff SLC.Isolation.emptyRows true).trans
        (iff_of_false empty_rows_terminates hno),
       SLC.Isolation.no_depth SLC.Isolation.emptyRows true,
       SLC.Isolation.fixed_grid SLC.Isolation.emptyRows true,
       fun H hH _ => SLC.Isolation.height SLC.Isolation.emptyRows true hH (fun i => by
         refine ⟨?_, fun j => Fin.elim0 j⟩
         change |(1 : ℤ)| ≤ H
         norm_num
         omega)⟩
    exact ⟨4, 15, SLC.Isolation.transform SLC.Isolation.emptyRows true, by omega, by omega,
      hiso, fun _ => ⟨empty_bounded_field K, fun _ => empty_transform_deterministic⟩,
      length_encodePackedRows_emptyTransform_le P⟩

/-! ## 4. Corollary 44: Bounded Termination Without Finite Depth (`PSPACE`-Complete) -/

/-- Packed language for **Corollary 44**: bounded rational polyhedra that terminate
over `ℤ` without admitting any finite-depth multiphase affine ranking function. -/
def boundedTermNoDepthLang : Lang :=
  fun w => ∃ (d r : ℕ) (Q : Rows d r),
    decodePackedRows w = some ⟨d, r, Q⟩ ∧
    SLC.Isolation.Bounded ℚ Q ∧
    ¬ Nontermination Q.Step ∧
    ¬ SLC.Ranking.HasDepth Q.Step

/-- Fixed-dimension, fixed-row-count, deterministic variant of `boundedTermNoDepthLang`. -/
def boundedDetTermNoDepthLang (n m : ℕ) : Lang :=
  fun w => ∃ Q : Rows n m,
    w = encodePackedRows ⟨n, m, Q⟩ ∧
    SLC.Isolation.Bounded ℚ Q ∧
    SLC.Isolation.Deterministic Q ∧
    ¬ Nontermination Q.Step ∧
    ¬ SLC.Ranking.HasDepth Q.Step

private def projTail4 (d : ℕ) : Vec (d + 4) →+ Vec 4 where
  toFun x j := x (Fin.natAdd d j)
  map_zero' := rfl
  map_add' _ _ := rfl

private def projPair4 (d : ℕ) : Vec (d + 4) × Vec (d + 4) →+ Vec 4 × Vec 4 where
  toFun p := (projTail4 d p.1, projTail4 d p.2)
  map_zero' := rfl
  map_add' _ _ := rfl

private def coordForm (d : ℕ) (isRhs : Bool) (sgn : ℤ) (j : Fin d) :
    Vec (d + 4) × Vec (d + 4) →+ ℤ where
  toFun p := sgn * (if isRhs then p.2 else p.1) (Fin.castAdd 4 j)
  map_zero' := by cases isRhs <;> simp
  map_add' x y := by cases isRhs <;> simp [mul_add]

@[simp] private def coordFormOfOff (d : ℕ) (j : Fin d) : ℕ → (Vec (d + 4) × Vec (d + 4) →+ ℤ)
  | 0 => coordForm d false 1 j
  | 1 => coordForm d false (-1) j
  | 2 => coordForm d true 1 j
  | _ => coordForm d true (-1) j

private def paddedEmptyRowLhs (d r : ℕ) (i : Fin (r + 14)) : Vec (d + 4) × Vec (d + 4) →+ ℤ :=
  if h0 : i.val < 15 then
    ((SLC.Isolation.transform SLC.Isolation.emptyRows true).lhs ⟨i.val, h0⟩).comp (projPair4 d)
  else if h1 : i.val < 15 + 4 * d then
    let k := i.val - 15
    let j : Fin d := ⟨k / 4, by omega⟩
    coordFormOfOff d j (k % 4)
  else 0

private def paddedEmptyRowRhs (r : ℕ) (i : Fin (r + 14)) : ℤ :=
  if h0 : i.val < 15 then
    (SLC.Isolation.transform SLC.Isolation.emptyRows true).rhs ⟨i.val, h0⟩
  else 0

/-- Pad `Isolation.transform emptyRows true : Rows 4 15` to `Rows (d + 4) (r + 14)`
by placing the 4 control coordinates at `Fin.natAdd d` and enforcing
`x_j = y_j = 0` on the `d` prefix coordinates `Fin.castAdd 4 j` whenever `15 + 4 * d ≤ r + 14`. -/
def paddedEmpty (d r : ℕ) : Rows (d + 4) (r + 14) where
  lhs := paddedEmptyRowLhs d r
  rhs := paddedEmptyRowRhs r

private lemma projTail4_unitVec_castAdd (d : ℕ) (j : Fin d) :
    projTail4 d (Rows.unitVec (Fin.castAdd 4 j)) = 0 := by
  funext b
  have hne : Fin.castAdd 4 j ≠ Fin.natAdd d b := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
    omega
  simp [projTail4, Rows.unitVec, hne]

private lemma projTail4_unitVec_natAdd (d : ℕ) (j : Fin 4) :
    projTail4 d (Rows.unitVec (Fin.natAdd d j)) = Rows.unitVec j := by
  funext b
  simp [projTail4, Rows.unitVec, Fin.ext_iff]

private lemma paddedEmpty_coord_row {d r : ℕ} (hdim : 15 + 4 * d ≤ r + 14)
    (j : Fin d) (off : ℕ) (hoff : off < 4) :
    paddedEmptyRowRhs r ⟨15 + 4 * j.val + off, by omega⟩ = 0 ∧
    paddedEmptyRowLhs d r ⟨15 + 4 * j.val + off, by omega⟩ = coordFormOfOff d j off := by
  have hnot : ¬ (15 + 4 * j.val + off < 15) := by omega
  have hlt : 15 + 4 * j.val + off < 15 + 4 * d := by omega
  have hdiv : (15 + 4 * j.val + off - 15) / 4 = j.val := by omega
  have hmod : (15 + 4 * j.val + off - 15) % 4 = off := by omega
  refine ⟨by simp [paddedEmptyRowRhs, hnot], ?_⟩
  simp only [paddedEmptyRowLhs, dif_neg hnot, dif_pos hlt, hmod]
  have hj : (⟨(15 + 4 * j.val + off - 15) / 4, by omega⟩ : Fin d) = j := Fin.ext hdiv
  rw [hj]

private theorem paddedEmpty_step_iff {d r : ℕ} (hdim : 15 + 4 * d ≤ r + 14)
    (x y : Vec (d + 4)) :
    (paddedEmpty d r).Step x y ↔
      (SLC.Isolation.transform SLC.Isolation.emptyRows true).Step (projTail4 d x) (projTail4 d y) ∧
      (∀ j : Fin d, x (Fin.castAdd 4 j) = 0 ∧ y (Fin.castAdd 4 j) = 0) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hi := h ⟨i.val, by omega⟩
      simpa [paddedEmpty, paddedEmptyRowLhs, paddedEmptyRowRhs, i.isLt, projPair4] using hi
    · have h0 := h ⟨15 + 4 * j.val + 0, by omega⟩
      have h1 := h ⟨15 + 4 * j.val + 1, by omega⟩
      have h2 := h ⟨15 + 4 * j.val + 2, by omega⟩
      have h3 := h ⟨15 + 4 * j.val + 3, by omega⟩
      rcases paddedEmpty_coord_row hdim j 0 (by omega) with ⟨r0, l0⟩
      rcases paddedEmpty_coord_row hdim j 1 (by omega) with ⟨r1, l1⟩
      rcases paddedEmpty_coord_row hdim j 2 (by omega) with ⟨r2, l2⟩
      rcases paddedEmpty_coord_row hdim j 3 (by omega) with ⟨r3, l3⟩
      change paddedEmptyRowRhs r ⟨15 + 4 * j.val + 0, by omega⟩ ≤
        paddedEmptyRowLhs d r ⟨15 + 4 * j.val + 0, by omega⟩ (x, y) at h0
      change paddedEmptyRowRhs r ⟨15 + 4 * j.val + 1, by omega⟩ ≤
        paddedEmptyRowLhs d r ⟨15 + 4 * j.val + 1, by omega⟩ (x, y) at h1
      change paddedEmptyRowRhs r ⟨15 + 4 * j.val + 2, by omega⟩ ≤
        paddedEmptyRowLhs d r ⟨15 + 4 * j.val + 2, by omega⟩ (x, y) at h2
      change paddedEmptyRowRhs r ⟨15 + 4 * j.val + 3, by omega⟩ ≤
        paddedEmptyRowLhs d r ⟨15 + 4 * j.val + 3, by omega⟩ (x, y) at h3
      rw [r0, l0] at h0; rw [r1, l1] at h1; rw [r2, l2] at h2; rw [r3, l3] at h3
      simp only [coordFormOfOff, coordForm, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Bool.false_eq_true,
        if_false, if_true, one_mul, neg_mul] at h0 h1 h2 h3
      exact ⟨by omega, by omega⟩
  · rintro ⟨hE, hz⟩ i
    by_cases h0 : i.val < 15
    · have hi := hE ⟨i.val, h0⟩
      simpa [paddedEmpty, paddedEmptyRowLhs, paddedEmptyRowRhs, h0, projPair4] using hi
    · by_cases h1 : i.val < 15 + 4 * d
      · set k := i.val - 15
        have hk : k / 4 < d := by omega
        have hj := hz ⟨k / 4, hk⟩
        change paddedEmptyRowRhs r i ≤ paddedEmptyRowLhs d r i (x, y)
        rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with
          hm | hm | hm | hm
        · have hidx : (⟨15 + 4 * (k / 4) + 0, by omega⟩ : Fin (r + 14)) = i := by
            apply Fin.ext; dsimp only; omega
          have hrow := paddedEmpty_coord_row hdim ⟨k / 4, hk⟩ 0 (by omega)
          rw [hidx] at hrow
          rw [hrow.1, hrow.2]
          change (0 : ℤ) ≤ 1 * x (Fin.castAdd 4 ⟨k / 4, hk⟩)
          rw [hj.1]; norm_num
        · have hidx : (⟨15 + 4 * (k / 4) + 1, by omega⟩ : Fin (r + 14)) = i := by
            apply Fin.ext; dsimp only; omega
          have hrow := paddedEmpty_coord_row hdim ⟨k / 4, hk⟩ 1 (by omega)
          rw [hidx] at hrow
          rw [hrow.1, hrow.2]
          change (0 : ℤ) ≤ (-1) * x (Fin.castAdd 4 ⟨k / 4, hk⟩)
          rw [hj.1]; norm_num
        · have hidx : (⟨15 + 4 * (k / 4) + 2, by omega⟩ : Fin (r + 14)) = i := by
            apply Fin.ext; dsimp only; omega
          have hrow := paddedEmpty_coord_row hdim ⟨k / 4, hk⟩ 2 (by omega)
          rw [hidx] at hrow
          rw [hrow.1, hrow.2]
          change (0 : ℤ) ≤ 1 * y (Fin.castAdd 4 ⟨k / 4, hk⟩)
          rw [hj.2]; norm_num
        · have hidx : (⟨15 + 4 * (k / 4) + 3, by omega⟩ : Fin (r + 14)) = i := by
            apply Fin.ext; dsimp only; omega
          have hrow := paddedEmpty_coord_row hdim ⟨k / 4, hk⟩ 3 (by omega)
          rw [hidx] at hrow
          rw [hrow.1, hrow.2]
          change (0 : ℤ) ≤ (-1) * y (Fin.castAdd 4 ⟨k / 4, hk⟩)
          rw [hj.2]; norm_num
      · simp [paddedEmpty, paddedEmptyRowLhs, paddedEmptyRowRhs, dif_neg h0, dif_neg h1]

private theorem paddedEmpty_fe_head {d r : ℕ} (hdim : 15 + 4 * d ≤ r + 14)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : SLC.Isolation.Point K (d + 4))
    (h : SLC.Isolation.FE (paddedEmpty d r) x y) :
    SLC.Isolation.FE (SLC.Isolation.transform SLC.Isolation.emptyRows true)
      (fun j => x (Fin.natAdd d j)) (fun j => y (Fin.natAdd d j)) := by
  intro i
  have hi := h ⟨i.val, by omega⟩
  let E := SLC.Isolation.transform SLC.Isolation.emptyRows true
  change (paddedEmptyRowRhs r ⟨i.val, by omega⟩ : K) ≤
    SLC.Isolation.evaluate x y (paddedEmptyRowLhs d r ⟨i.val, by omega⟩) at hi
  have hrhs : paddedEmptyRowRhs r ⟨i.val, by omega⟩ = E.rhs i := by
    simp [paddedEmptyRowRhs, i.isLt, E]
  have hlhs : paddedEmptyRowLhs d r ⟨i.val, by omega⟩ = (E.lhs i).comp (projPair4 d) := by
    simp [paddedEmptyRowLhs, i.isLt, E]
  rw [hrhs, hlhs] at hi
  change (E.rhs i : K) ≤
    (∑ j : Fin (d + 4), ((E.lhs i) (projTail4 d (Rows.unitVec j), 0) : K) * x j) +
    ∑ j : Fin (d + 4), ((E.lhs i) (0, projTail4 d (Rows.unitVec j)) : K) * y j at hi
  have hsum_x : (∑ j : Fin (d + 4), ((E.lhs i) (projTail4 d (Rows.unitVec j), 0) : K) * x j) =
      ∑ j : Fin 4, ((E.lhs i) (Rows.unitVec j, 0) : K) * x (Fin.natAdd d j) := by
    rw [Fin.sum_univ_add]
    have hzero : (∑ j : Fin d, ((E.lhs i) (projTail4 d (Rows.unitVec (Fin.castAdd 4 j)), 0) : K) *
        x (Fin.castAdd 4 j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [projTail4_unitVec_castAdd, show ((0 : Vec 4), (0 : Vec 4)) = 0 from rfl,
        map_zero, Int.cast_zero, zero_mul]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [projTail4_unitVec_natAdd]
  have hsum_y : (∑ j : Fin (d + 4), ((E.lhs i) (0, projTail4 d (Rows.unitVec j)) : K) * y j) =
      ∑ j : Fin 4, ((E.lhs i) (0, Rows.unitVec j) : K) * y (Fin.natAdd d j) := by
    rw [Fin.sum_univ_add]
    have hzero : (∑ j : Fin d, ((E.lhs i) (0, projTail4 d (Rows.unitVec (Fin.castAdd 4 j))) : K) *
        y (Fin.castAdd 4 j)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [projTail4_unitVec_castAdd, show ((0 : Vec 4), (0 : Vec 4)) = 0 from rfl,
        map_zero, Int.cast_zero, zero_mul]
    rw [hzero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [projTail4_unitVec_natAdd]
  rw [hsum_x, hsum_y] at hi
  exact hi

private theorem paddedEmpty_fe_tail {d r : ℕ} (hdim : 15 + 4 * d ≤ r + 14)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : SLC.Isolation.Point K (d + 4))
    (h : SLC.Isolation.FE (paddedEmpty d r) x y) (j : Fin d) :
    x (Fin.castAdd 4 j) = 0 ∧ y (Fin.castAdd 4 j) = 0 := by
  have eval_coord (isRhs : Bool) (sgn : ℤ) (j : Fin d) :
      SLC.Isolation.evaluate x y (coordForm d isRhs sgn j) =
        (sgn : K) * (if isRhs then y (Fin.castAdd 4 j) else x (Fin.castAdd 4 j)) := by
    unfold SLC.Isolation.evaluate
    simp only [AddMonoidHom.mk'_apply]
    cases isRhs
    · have hy : (∑ a : Fin (d + 4), ((coordForm d false sgn j) (0, Rows.unitVec a) : K) * y a) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [coordForm]
      have hx : (∑ a : Fin (d + 4), ((coordForm d false sgn j) (Rows.unitVec a, 0) : K) * x a) =
          (sgn : K) * x (Fin.castAdd 4 j) := by
        rw [Finset.sum_eq_single (Fin.castAdd 4 j)]
        · simp [coordForm, Rows.unitVec]
        · intro a _ ha
          have h0 : Rows.unitVec a (Fin.castAdd 4 j) = 0 := by
            unfold Rows.unitVec
            exact if_neg ha
          simp [coordForm, h0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hx, hy, add_zero]
      simp
    · have hx : (∑ a : Fin (d + 4), ((coordForm d true sgn j) (Rows.unitVec a, 0) : K) * x a) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [coordForm]
      have hy : (∑ a : Fin (d + 4), ((coordForm d true sgn j) (0, Rows.unitVec a) : K) * y a) =
          (sgn : K) * y (Fin.castAdd 4 j) := by
        rw [Finset.sum_eq_single (Fin.castAdd 4 j)]
        · simp [coordForm, Rows.unitVec]
        · intro a _ ha
          have h0 : Rows.unitVec a (Fin.castAdd 4 j) = 0 := by
            unfold Rows.unitVec
            exact if_neg ha
          simp [coordForm, h0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [hx, hy, zero_add]
      simp
  have h0 := h ⟨15 + 4 * j.val + 0, by omega⟩
  have h1 := h ⟨15 + 4 * j.val + 1, by omega⟩
  have h2 := h ⟨15 + 4 * j.val + 2, by omega⟩
  have h3 := h ⟨15 + 4 * j.val + 3, by omega⟩
  rcases paddedEmpty_coord_row hdim j 0 (by omega) with ⟨r0, l0⟩
  rcases paddedEmpty_coord_row hdim j 1 (by omega) with ⟨r1, l1⟩
  rcases paddedEmpty_coord_row hdim j 2 (by omega) with ⟨r2, l2⟩
  rcases paddedEmpty_coord_row hdim j 3 (by omega) with ⟨r3, l3⟩
  change (paddedEmptyRowRhs r ⟨15 + 4 * j.val + 0, by omega⟩ : K) ≤
    SLC.Isolation.evaluate x y (paddedEmptyRowLhs d r ⟨15 + 4 * j.val + 0, by omega⟩) at h0
  change (paddedEmptyRowRhs r ⟨15 + 4 * j.val + 1, by omega⟩ : K) ≤
    SLC.Isolation.evaluate x y (paddedEmptyRowLhs d r ⟨15 + 4 * j.val + 1, by omega⟩) at h1
  change (paddedEmptyRowRhs r ⟨15 + 4 * j.val + 2, by omega⟩ : K) ≤
    SLC.Isolation.evaluate x y (paddedEmptyRowLhs d r ⟨15 + 4 * j.val + 2, by omega⟩) at h2
  change (paddedEmptyRowRhs r ⟨15 + 4 * j.val + 3, by omega⟩ : K) ≤
    SLC.Isolation.evaluate x y (paddedEmptyRowLhs d r ⟨15 + 4 * j.val + 3, by omega⟩) at h3
  rw [r0, l0] at h0; simp only [coordFormOfOff] at h0; rw [eval_coord] at h0
  rw [r1, l1] at h1; simp only [coordFormOfOff] at h1; rw [eval_coord] at h1
  rw [r2, l2] at h2; simp only [coordFormOfOff] at h2; rw [eval_coord] at h2
  rw [r3, l3] at h3; simp only [coordFormOfOff] at h3; rw [eval_coord] at h3
  simp only [Int.cast_zero, Int.cast_one, Int.cast_neg, Bool.false_eq_true, if_false, if_true,
    one_mul, neg_mul, neg_nonneg] at h0 h1 h2 h3
  exact ⟨le_antisymm h1 h0, le_antisymm h3 h2⟩

theorem paddedEmpty_bounded {d r : ℕ} (hdim : 15 + 4 * d ≤ r + 14)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    SLC.Isolation.Bounded K (paddedEmpty d r) := by
  obtain ⟨M, hM, hbd⟩ := empty_bounded_field K
  refine ⟨M, hM, fun x y h i => ?_⟩
  have hhead := hbd _ _ (paddedEmpty_fe_head hdim K x y h)
  induction i using Fin.addCases with
  | left j =>
    obtain ⟨hx, hy⟩ := paddedEmpty_fe_tail hdim K x y h j
    rw [hx, hy, abs_zero]
    exact ⟨hM, hM⟩
  | right j => exact hhead j

theorem paddedEmpty_deterministic {d r : ℕ} (hdim : 15 + 4 * d ≤ r + 14) :
    SLC.Isolation.Deterministic (paddedEmpty d r) := by
  intro x y z hxy hxz
  rw [paddedEmpty_step_iff hdim] at hxy hxz
  have hyz4 : projTail4 d y = projTail4 d z :=
    empty_transform_deterministic _ _ _ hxy.1 hxz.1
  funext i
  induction i using Fin.addCases with
  | left j => exact (hxy.2 j).2.trans (hxz.2 j).2.symm
  | right j => exact congrFun hyz4 j

theorem paddedEmpty_not_nt {d r : ℕ} (hdim : 15 + 4 * d ≤ r + 14) :
    ¬ Nontermination (paddedEmpty d r).Step := by
  rintro ⟨_, x, _, hx⟩
  apply empty_rows_terminates
  refine (SLC.Isolation.nontermination_iff SLC.Isolation.emptyRows true).mp ?_
  exact ⟨_, fun t => projTail4 d (x t), rfl, fun t => ((paddedEmpty_step_iff hdim _ _).mp (hx t)).1⟩

theorem paddedEmpty_no_depth {d r : ℕ} (hdim : 15 + 4 * d ≤ r + 14) :
    ¬ SLC.Ranking.HasDepth (paddedEmpty d r).Step := by
  obtain ⟨x, y, z, w, hxy, hzw, hopp, _⟩ := SLC.Isolation.opposite SLC.Isolation.emptyRows true
  let ext : Vec 4 → Vec (d + 4) := fun v => Fin.append (0 : Vec d) v
  have hext_head (v : Vec 4) : projTail4 d (ext v) = v := by
    funext j; simp [projTail4, ext]
  have hext_tail (v : Vec 4) (j : Fin d) : ext v (Fin.castAdd 4 j) = 0 := by
    simp [ext]
  have hxy' : (paddedEmpty d r).Step (ext x) (ext y) := by
    rw [paddedEmpty_step_iff hdim, hext_head, hext_head]
    exact ⟨hxy, fun j => ⟨hext_tail x j, hext_tail y j⟩⟩
  have hzw' : (paddedEmpty d r).Step (ext z) (ext w) := by
    rw [paddedEmpty_step_iff hdim, hext_head, hext_head]
    exact ⟨hzw, fun j => ⟨hext_tail z j, hext_tail w j⟩⟩
  have hopp' : ext y - ext x = -(ext w - ext z) := by
    funext i
    induction i using Fin.addCases with
    | left j =>
      simp [ext]
    | right j =>
      have hj := congrFun hopp j
      simpa [ext] using hj
  exact SLC.Ranking.opposite hxy' hzw' hopp'

theorem paddedEmpty_height {d r : ℕ} :
    SLC.Isolation.Height (paddedEmpty d r) 12 := by
  have hE : SLC.Isolation.Height (SLC.Isolation.transform SLC.Isolation.emptyRows true) 12 :=
    SLC.Isolation.height SLC.Isolation.emptyRows true le_rfl (fun i => by
      refine ⟨?_, fun j => Fin.elim0 j⟩
      change |(1 : ℤ)| ≤ 12
      norm_num)
  intro i
  by_cases h0 : i.val < 15
  · have hi := hE ⟨i.val, h0⟩
    have hrhs : (paddedEmpty d r).rhs i =
        (SLC.Isolation.transform SLC.Isolation.emptyRows true).rhs ⟨i.val, h0⟩ := by
      simp [paddedEmpty, paddedEmptyRowRhs, h0]
    refine ⟨by rw [hrhs]; exact hi.1, fun j => ?_⟩
    induction j using Fin.addCases with
    | left a =>
      have ha : (paddedEmpty d r).A i (Fin.castAdd 4 a) = 0 := by
        dsimp only [Rows.A, paddedEmpty, paddedEmptyRowLhs]
        rw [dif_pos h0, AddMonoidHom.comp_apply]
        change ((SLC.Isolation.transform SLC.Isolation.emptyRows true).lhs ⟨i.val, h0⟩)
          (projTail4 d (Rows.unitVec (Fin.castAdd 4 a)), projTail4 d 0) = 0
        rw [projTail4_unitVec_castAdd, map_zero]
        exact map_zero _
      have hb : (paddedEmpty d r).B i (Fin.castAdd 4 a) = 0 := by
        dsimp only [Rows.B, paddedEmpty, paddedEmptyRowLhs]
        rw [dif_pos h0, AddMonoidHom.comp_apply]
        change ((SLC.Isolation.transform SLC.Isolation.emptyRows true).lhs ⟨i.val, h0⟩)
          (projTail4 d 0, projTail4 d (Rows.unitVec (Fin.castAdd 4 a))) = 0
        rw [projTail4_unitVec_castAdd, map_zero]
        exact map_zero _
      rw [ha, hb, abs_zero]
      exact ⟨by norm_num, by norm_num⟩
    | right a =>
      have ha : (paddedEmpty d r).A i (Fin.natAdd d a) =
          (SLC.Isolation.transform SLC.Isolation.emptyRows true).A ⟨i.val, h0⟩ a := by
        dsimp only [Rows.A, paddedEmpty, paddedEmptyRowLhs]
        rw [dif_pos h0, AddMonoidHom.comp_apply]
        change ((SLC.Isolation.transform SLC.Isolation.emptyRows true).lhs ⟨i.val, h0⟩)
          (projTail4 d (Rows.unitVec (Fin.natAdd d a)), projTail4 d 0) = _
        rw [projTail4_unitVec_natAdd, map_zero]
      have hb : (paddedEmpty d r).B i (Fin.natAdd d a) =
          (SLC.Isolation.transform SLC.Isolation.emptyRows true).B ⟨i.val, h0⟩ a := by
        dsimp only [Rows.B, paddedEmpty, paddedEmptyRowLhs]
        rw [dif_pos h0, AddMonoidHom.comp_apply]
        change ((SLC.Isolation.transform SLC.Isolation.emptyRows true).lhs ⟨i.val, h0⟩)
          (projTail4 d 0, projTail4 d (Rows.unitVec (Fin.natAdd d a))) = _
        rw [projTail4_unitVec_natAdd, map_zero]
      rw [ha, hb]
      exact hi.2 a
  · by_cases h1 : i.val < 15 + 4 * d
    · have hrhs : (paddedEmpty d r).rhs i = 0 := by simp [paddedEmpty, paddedEmptyRowRhs, h0]
      refine ⟨by rw [hrhs, abs_zero]; norm_num, fun j => ?_⟩
      set k := i.val - 15
      have hA_le : |(paddedEmpty d r).A i j| ≤ 1 := by
        have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hmod with hm | hm | hm | hm <;>
          simp [Rows.A, paddedEmpty, paddedEmptyRowLhs, dif_neg h0, dif_pos h1,
            k, hm, coordForm, Rows.unitVec] <;> split <;> norm_num
      have hB_le : |(paddedEmpty d r).B i j| ≤ 1 := by
        have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
        rcases hmod with hm | hm | hm | hm <;>
          simp [Rows.B, paddedEmpty, paddedEmptyRowLhs, dif_neg h0, dif_pos h1,
            k, hm, coordForm, Rows.unitVec] <;> split <;> norm_num
      exact ⟨hA_le.trans (by norm_num), hB_le.trans (by norm_num)⟩
    · simp [paddedEmpty, paddedEmptyRowRhs, paddedEmptyRowLhs, Rows.A, Rows.B,
        dif_neg h0, dif_neg h1]

theorem tape_row_ge_col (Q b : ℕ) :
    15 + 4 * Fintype.card (SLC.BoundedGraph.Tape.Col Q b) ≤
      Fintype.card (SLC.BoundedGraph.Tape.Row Q b) + 14 := by
  let f : (Bool × Bool × SLC.BoundedGraph.Tape.Col Q b) ⊕ (Bool × Bool) →
      SLC.BoundedGraph.Tape.Row Q b
    | .inl (e, u, c) => .box e u c
    | .inr (e, n) => .count e n
  have hf : Function.Injective f := by
    intro a b hab
    cases a with
    | inl a =>
      cases b with
      | inl b =>
        rcases a with ⟨e, u, c⟩
        rcases b with ⟨e', u', c'⟩
        simp only [f, SLC.BoundedGraph.Tape.Row.box.injEq] at hab
        obtain ⟨rfl, rfl, rfl⟩ := hab
        rfl
      | inr b => simp [f] at hab
    | inr a =>
      cases b with
      | inl b => simp [f] at hab
      | inr b =>
        rcases a with ⟨e, n⟩
        rcases b with ⟨e', n'⟩
        simp only [f, SLC.BoundedGraph.Tape.Row.count.injEq] at hab
        obtain ⟨rfl, rfl⟩ := hab
        rfl
  have hcard := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool] at hcard
  omega

/-- Fixed-dimension, fixed-row-count isolated loop for `tapeCompiledLoop M init`.
Uses `Isolation.transform P true` when `P` is feasible over `ℚ`, and `paddedEmpty`
otherwise, guaranteeing uniform dimensions `(d + 4, r + 14)` for all `(Q, b)`. -/
noncomputable def tapeIsolatedLoop {Q b s : ℕ}
    (M : SLC.BoundedGraph.Tape.Machine Q b)
    (init : SLC.BoundedGraph.Tape.Config Q b s) :
    Rows (Fintype.card (SLC.BoundedGraph.Tape.Col Q b) + 4)
      (Fintype.card (SLC.BoundedGraph.Tape.Row Q b) + 14) :=
  letI := Classical.propDecidable
  if _ : ∃ a b : SLC.Isolation.Point ℚ (Fintype.card (SLC.BoundedGraph.Tape.Col Q b)),
      SLC.Isolation.FE (tapeCompiledLoop M init) a b then
    SLC.Isolation.transform (tapeCompiledLoop M init) true
  else
    paddedEmpty (Fintype.card (SLC.BoundedGraph.Tape.Col Q b))
      (Fintype.card (SLC.BoundedGraph.Tape.Row Q b))

private theorem fe_rat_to_real {d r : ℕ} {P : Rows d r}
    {a b : SLC.Isolation.Point ℚ d} (h : SLC.Isolation.FE P a b) :
    SLC.Isolation.FE P (fun j => (a j : ℝ)) (fun j => (b j : ℝ)) := by
  rw [SLC.Isolation.matrix_iff] at h ⊢
  intro i
  have hi := (Rat.cast_le (K := ℝ)).mpr (h i)
  simpa only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] using hi

/-- Properties of `tapeIsolatedLoop M init`, including boundedness over `ℚ` and `ℝ`,
determinism, absence of finite-depth affine ranking, equivalence with `¬ Accepts`,
polynomial coordinate/cutoff bounds (`corollary44_bits`), and **linear bit-length bound**
in `(encodeTapeInstance ⟨s, M, init⟩).length` for fixed `(Q, b)`. -/
theorem tapeIsolatedLoop_spec {Q b s : ℕ}
    (M : SLC.BoundedGraph.Tape.Machine Q b)
    (init : SLC.BoundedGraph.Tape.Config Q b s) :
    let d := Fintype.card (SLC.BoundedGraph.Tape.Col Q b)
    let r := Fintype.card (SLC.BoundedGraph.Tape.Row Q b)
    let T := tapeIsolatedLoop M init
    SLC.Isolation.Bounded ℚ T ∧
    SLC.Isolation.Bounded ℝ T ∧
    SLC.Isolation.Deterministic T ∧
    ¬ SLC.Ranking.HasDepth T.Step ∧
    (¬ SLC.BoundedGraph.Reset.Accepts (SLC.BoundedGraph.Tape.Next M)
        (SLC.BoundedGraph.Tape.End M) init ↔
      ¬ Nontermination T.Step ∧ ¬ SLC.Ranking.HasDepth T.Step) ∧
    (¬ Nontermination T.Step ↔ SLC.IntegerLift.FiniteRuntime T) ∧
    SLC.IntegerHull.Box.Height T (2 ^ (SLC.BoundedGraph.Tape.coeffBits Q b s + 4)) ∧
    SLC.BoundedGraph.Boxed T
      (SLC.BoundedGraph.inputRadius (d + 4) (SLC.BoundedGraph.Tape.coeffBits Q b s + 4)) ∧
    SLC.BoundedGraph.inputRadius (d + 4) (SLC.BoundedGraph.Tape.coeffBits Q b s + 4) <
      2 ^ SLC.BoundedGraph.coordinateBits (d + 4) (SLC.BoundedGraph.Tape.coeffBits Q b s + 4) ∧
    SLC.BoundedGraph.S (d + 4)
        (SLC.BoundedGraph.inputRadius (d + 4) (SLC.BoundedGraph.Tape.coeffBits Q b s + 4)) <
      2 ^ SLC.BoundedGraph.cutoffBits (d + 4) (SLC.BoundedGraph.Tape.coeffBits Q b s + 4) ∧
    (encodePackedRows ⟨d + 4, r + 14, T⟩).length ≤
      ((r + 14) * (12 * (d + 4) + 4) * (2 * Q + b + 4) * 2 + 4) *
        (encodeTapeInstance ⟨s, M, init⟩).length +
      packedRowsSizePoly.eval
        (max (d + 4) (r + 14) + (8 * (b + 1) ^ 2 + (2 * Q + b + 4) * 4 + 6)) := by
  classical
  set d := Fintype.card (SLC.BoundedGraph.Tape.Col Q b)
  set r := Fintype.card (SLC.BoundedGraph.Tape.Row Q b)
  set P := tapeCompiledLoop M init
  set T := tapeIsolatedLoop M init
  have hb : 0 < b := Nat.zero_lt_of_lt init.1.2.1.isLt
  have hspec := tapeCompiledLoop_spec M init
  have hB_q : SLC.Isolation.Bounded ℚ P := hspec.1
  have hB_r : SLC.Isolation.Bounded ℝ P := hspec.2.1
  have hdetP : SLC.Isolation.Deterministic P := hspec.2.2.1
  have hreject : ¬ SLC.BoundedGraph.Reset.Accepts (SLC.BoundedGraph.Tape.Next M)
      (SLC.BoundedGraph.Tape.End M) init ↔ ¬ Nontermination P.Step := by
    refine hspec.2.2.2.1.trans ?_
    rw [finiteRuntime_iff_finiteTime]
    exact (SLC.BoundedGraph.bounded_time hB_q).symm
  have hcb : 4 * SLC.BoundedGraph.Tape.relax Q b s <
      (2 : ℤ) ^ SLC.BoundedGraph.Tape.coeffBits Q b s :=
    SLC.BoundedGraph.Tape.coefficient_bits Q s hb
  have hP_ht : SLC.Isolation.Height P (4 * SLC.BoundedGraph.Tape.relax Q b s) :=
    SLC.BoundedGraph.Tape.height M init _ _
  have hmin : (12 : ℤ) ≤ 4 * SLC.BoundedGraph.Tape.relax Q b s := by
    have hbig := SLC.BoundedGraph.Tape.big_enough Q b s
    have hq := init.1.1.isLt
    unfold SLC.BoundedGraph.Tape.radius SLC.BoundedGraph.Tape.H at *
    omega
  have hpow4 : (4 * SLC.BoundedGraph.Tape.relax Q b s) ≤
      (2 ^ (SLC.BoundedGraph.Tape.coeffBits Q b s + 4) : ℤ) := by
    have hlt : (2 : ℤ) ^ SLC.BoundedGraph.Tape.coeffBits Q b s ≤
        (2 ^ (SLC.BoundedGraph.Tape.coeffBits Q b s + 4) : ℤ) := by
      have hnat : 2 ^ SLC.BoundedGraph.Tape.coeffBits Q b s ≤
          2 ^ (SLC.BoundedGraph.Tape.coeffBits Q b s + 4) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast hnat
    exact hcb.le.trans hlt
  have h12_pow : (12 : ℤ) ≤ (2 ^ (SLC.BoundedGraph.Tape.coeffBits Q b s + 4) : ℤ) :=
    hmin.trans hpow4
  have hdim : 15 + 4 * d ≤ r + 14 := tape_row_ge_col Q b
  have hcore : SLC.Isolation.Bounded ℚ T ∧
      SLC.Isolation.Bounded ℝ T ∧
      SLC.Isolation.Deterministic T ∧
      ¬ SLC.Ranking.HasDepth T.Step ∧
      (¬ Nontermination T.Step ↔ ¬ Nontermination P.Step) ∧
      SLC.Isolation.Height T (2 ^ (SLC.BoundedGraph.Tape.coeffBits Q b s + 4) : ℤ) := by
    by_cases hfe : ∃ a b : SLC.Isolation.Point ℚ d, SLC.Isolation.FE P a b
    · obtain ⟨a, b', ok⟩ := hfe
      have hT_eq : T = SLC.Isolation.transform P true := by
        dsimp only [T, tapeIsolatedLoop]
        exact dif_pos ⟨a, b', ok⟩
      rw [hT_eq]
      have hP_ht' : SLC.Isolation.Height P (2 ^ (SLC.BoundedGraph.Tape.coeffBits Q b s + 4) : ℤ) := by
        intro i
        exact ⟨(hP_ht i).1.trans hpow4, fun j => ⟨((hP_ht i).2 j).1.trans hpow4,
          ((hP_ht i).2 j).2.trans hpow4⟩⟩
      exact ⟨SLC.Isolation.preserves_bounded P ok hB_q,
        SLC.Isolation.preserves_bounded P (fe_rat_to_real ok) hB_r,
        SLC.Isolation.preserves_deterministic P true ok hB_q hdetP,
        SLC.Isolation.no_depth P true,
        not_congr (SLC.Isolation.nontermination_iff P true),
        SLC.Isolation.height P true h12_pow hP_ht'⟩
    · have hT_eq : T = paddedEmpty d r := by
        dsimp only [T, tapeIsolatedLoop]
        exact dif_neg hfe
      rw [hT_eq]
      have hno_P : ¬ Nontermination P.Step := by
        rintro ⟨_, x, _, hx⟩
        refine hfe ⟨fun i => (x 0 i : ℚ), fun i => (x 1 i : ℚ), ?_⟩
        rw [SLC.Isolation.matrix_iff]
        intro i
        have hi := hx 0 i
        rw [P.lhs_eq] at hi
        exact_mod_cast hi
      have hE_ht : SLC.Isolation.Height (paddedEmpty d r) 12 := paddedEmpty_height
      have hE_ht' : SLC.Isolation.Height (paddedEmpty d r)
          (2 ^ (SLC.BoundedGraph.Tape.coeffBits Q b s + 4) : ℤ) := by
        intro i
        exact ⟨(hE_ht i).1.trans h12_pow, fun j => ⟨((hE_ht i).2 j).1.trans h12_pow,
          ((hE_ht i).2 j).2.trans h12_pow⟩⟩
      exact ⟨paddedEmpty_bounded hdim ℚ,
        paddedEmpty_bounded hdim ℝ,
        paddedEmpty_deterministic hdim,
        paddedEmpty_no_depth hdim,
        not_congr (iff_of_false (paddedEmpty_not_nt hdim) hno_P),
        hE_ht'⟩
  rcases hcore with ⟨hT_q, hT_r, hT_det, hT_nodep, hT_nt, hT_ht⟩
  have hT_boxht : SLC.IntegerHull.Box.Height T (2 ^ (SLC.BoundedGraph.Tape.coeffBits Q b s + 4)) :=
    SLC.BoundedGraph.height_iff.mp hT_ht
  have hT_boxed : SLC.BoundedGraph.Boxed T
      (SLC.BoundedGraph.inputRadius (d + 4) (SLC.BoundedGraph.Tape.coeffBits Q b s + 4)) :=
    (SLC.BoundedGraph.coordinates hT_q hT_boxht).1
  have hT_rad := SLC.BoundedGraph.radius_bits (d + 4) (SLC.BoundedGraph.Tape.coeffBits Q b s + 4)
  have hT_cut := SLC.BoundedGraph.cutoff_bits (d + 4) (SLC.BoundedGraph.Tape.coeffBits Q b s + 4)
  have hT_fin : ¬ Nontermination T.Step ↔ SLC.IntegerLift.FiniteRuntime T := by
    rw [finiteRuntime_iff_finiteTime]
    exact SLC.BoundedGraph.bounded_time hT_q
  have hT_accept : (¬ SLC.BoundedGraph.Reset.Accepts (SLC.BoundedGraph.Tape.Next M)
        (SLC.BoundedGraph.Tape.End M) init ↔
      ¬ Nontermination T.Step ∧ ¬ SLC.Ranking.HasDepth T.Step) :=
    (hreject.trans hT_nt.symm).trans (and_iff_left hT_nodep).symm
  let cbits4 := SLC.BoundedGraph.Tape.coeffBits Q b s + 4
  have hentry_lt : ∀ (z : ℤ), |z| ≤ (2 ^ cbits4 : ℤ) → z.natAbs < 2 ^ (cbits4 + 1) := by
    intro z hz
    have hnat : z.natAbs ≤ 2 ^ cbits4 := by
      have : (z.natAbs : ℤ) ≤ (2 ^ cbits4 : ℤ) := by simpa [Int.natCast_natAbs] using hz
      exact_mod_cast this
    exact lt_of_le_of_lt hnat (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self cbits4))
  have hA : ∀ i j, (T.A i j).natAbs < 2 ^ (cbits4 + 1) :=
    fun i j => hentry_lt _ ((hT_ht i).2 j).1
  have hB : ∀ i j, (T.B i j).natAbs < 2 ^ (cbits4 + 1) :=
    fun i j => hentry_lt _ ((hT_ht i).2 j).2
  have hc : ∀ i, (T.rhs i).natAbs < 2 ^ (cbits4 + 1) :=
    fun i => hentry_lt _ (hT_ht i).1
  have hrowCap : ∀ t ∈ List.ofFn (fun i : Fin (r + 14) => (T.A i, T.B i, T.rhs i)),
      (encodeRow (d + 4) t.1 t.2.1 t.2.2).length ≤
        3 * (d + 4) * (2 * (cbits4 + 1) + 6) + 2 * (cbits4 + 1) + 8 := by
    intro t ht
    rw [List.mem_ofFn] at ht
    obtain ⟨i, rfl⟩ := ht
    exact length_encodeRow_le (hA i) (hB i) (hc i)
  have hlist_len := length_encodeList_le hrowCap
  rw [List.length_ofFn] at hlist_len
  have hlen_raw : (encodePackedRows ⟨d + 4, r + 14, T⟩).length ≤
      2 * (d + 4) + 2 + (2 * (r + 14) + 2 +
        (r + 14) * (2 * (3 * (d + 4) * (2 * (cbits4 + 1) + 6) + 2 * (cbits4 + 1) + 8) + 2)) := by
    have h_enc : (encodePackedRows ⟨d + 4, r + 14, T⟩).length =
        2 * (d + 4) + 2 + (2 * (r + 14) + 2 +
          (encodeList (fun t : (Fin (d + 4) → ℤ) × (Fin (d + 4) → ℤ) × ℤ =>
            encodeRow (d + 4) t.1 t.2.1 t.2.2)
            (List.ofFn fun i : Fin (r + 14) => (T.A i, T.B i, T.rhs i))).length) := by
      unfold encodePackedRows
      simp only [length_pair, length_unary]
    rw [h_enc]
    exact Nat.add_le_add_left (Nat.add_le_add_left hlist_len _) _
  let cbits0 := 8 * (b + 1) ^ 2 + (2 * Q + b + 4) * 4 + 6
  have hcb_split : cbits4 + 1 = cbits0 + (2 * Q + b + 4) * 2 * s := by
    dsimp only [cbits4, cbits0, SLC.BoundedGraph.Tape.coeffBits, SLC.BoundedGraph.Tape.bits]
    ring
  have hs_le : s ≤ (encodeTapeInstance ⟨s, M, init⟩).length := le_length_encodeTapeInstance M init
  have hpoly0 : 2 * (d + 4) + 2 + (2 * (r + 14) + 2 +
      (r + 14) * (2 * (3 * (d + 4) * (2 * cbits0 + 6) + 2 * cbits0 + 8) + 2)) ≤
      packedRowsSizePoly.eval (max (d + 4) (r + 14) + cbits0) := by
    have hX_def : d + 4 ≤ max (d + 4) (r + 14) + cbits0 ∧
        r + 14 ≤ max (d + 4) (r + 14) + cbits0 ∧
        cbits0 ≤ max (d + 4) (r + 14) + cbits0 :=
      ⟨(le_max_left _ _).trans (Nat.le_add_right _ _),
       (le_max_right _ _).trans (Nat.le_add_right _ _),
       Nat.le_add_left _ _⟩
    generalize max (d + 4) (r + 14) + cbits0 = X at hX_def ⊢
    generalize d + 4 = D4 at hX_def ⊢
    generalize r + 14 = R14 at hX_def ⊢
    generalize cbits0 = C0 at hX_def ⊢
    rcases hX_def with ⟨hd_le, hr_le, hc_le⟩
    have h2C : 2 * C0 + 6 ≤ 2 * X + 6 := Nat.add_le_add_right (Nat.mul_le_mul_left 2 hc_le) 6
    have h1 : 3 * D4 * (2 * C0 + 6) ≤ 3 * X * (2 * X + 6) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 hd_le) h2C
    have hinner : 2 * (3 * D4 * (2 * C0 + 6) + 2 * C0 + 8) + 2 ≤
        2 * (3 * X * (2 * X + 6) + 2 * X + 8) + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.add_le_add_right (Nat.add_le_add h1 (Nat.mul_le_mul_left 2 hc_le)) 8)) 2
    have h2 : R14 * (2 * (3 * D4 * (2 * C0 + 6) + 2 * C0 + 8) + 2) ≤
        X * (2 * (3 * X * (2 * X + 6) + 2 * X + 8) + 2) :=
      Nat.mul_le_mul hr_le hinner
    have heval : packedRowsSizePoly.eval X =
        2 * X + 2 + (2 * X + 2 + X * (2 * (3 * X * (2 * X + 6) + 2 * X + 8) + 2)) := by
      simp only [packedRowsSizePoly, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      ring
    rw [heval]
    exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hd_le) 2)
      (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hr_le) 2) h2)
  have hlen_bound : (encodePackedRows ⟨d + 4, r + 14, T⟩).length ≤
      ((r + 14) * (12 * (d + 4) + 4) * (2 * Q + b + 4) * 2 + 4) *
        (encodeTapeInstance ⟨s, M, init⟩).length +
      packedRowsSizePoly.eval (max (d + 4) (r + 14) + cbits0) := by
    rw [hcb_split] at hlen_raw
    have hdiff : ∀ (D4 R14 C0 K : ℕ),
        2 * D4 + 2 + (2 * R14 + 2 +
          R14 * (2 * (3 * D4 * (2 * (C0 + K * 2 * s) + 6) +
            2 * (C0 + K * 2 * s) + 8) + 2)) =
        (2 * D4 + 2 + (2 * R14 + 2 +
          R14 * (2 * (3 * D4 * (2 * C0 + 6) + 2 * C0 + 8) + 2))) +
        R14 * (12 * D4 + 4) * K * 2 * s := fun _ _ _ _ => by ring
    rw [hdiff (d + 4) (r + 14) cbits0 (2 * Q + b + 4)] at hlen_raw
    have hmul : (r + 14) * (12 * (d + 4) + 4) * (2 * Q + b + 4) * 2 * s ≤
        ((r + 14) * (12 * (d + 4) + 4) * (2 * Q + b + 4) * 2 + 4) *
          (encodeTapeInstance ⟨s, M, init⟩).length :=
      Nat.mul_le_mul (Nat.le_add_right _ 4) hs_le
    exact (hlen_raw.trans (Nat.add_le_add hpoly0 hmul)).trans_eq (Nat.add_comm _ _)
  exact ⟨hT_q, hT_r, hT_det, hT_nodep, hT_accept, hT_fin, hT_boxht, hT_boxed, hT_rad, hT_cut,
    hlen_bound⟩

/-- **Corollary 44 (`PSPACE`-hardness)** for both the fixed-dimension deterministic
language `boundedDetTermNoDepthLang (d + 4) (r + 14)` and the general language
`boundedTermNoDepthLang`. -/
theorem corollary44_pspaceHard (M : CostModel) (Q b : ℕ)
    (hTapeHard : PSPACEHard M (boundedTapeRejectsLang Q b))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ (s : ℕ) (TM : SLC.BoundedGraph.Tape.Machine Q b)
      (init : SLC.BoundedGraph.Tape.Config Q b s),
      g (encodeTapeInstance ⟨s, TM, init⟩) =
        encodePackedRows ⟨Fintype.card (SLC.BoundedGraph.Tape.Col Q b) + 4,
          Fintype.card (SLC.BoundedGraph.Tape.Row Q b) + 14,
          tapeIsolatedLoop TM init⟩)
    (hg_bad : ∀ x : Word, decodeTapeInstance Q b x = none → g x = []) :
    PSPACEHard M (boundedDetTermNoDepthLang
      (Fintype.card (SLC.BoundedGraph.Tape.Col Q b) + 4)
      (Fintype.card (SLC.BoundedGraph.Tape.Row Q b) + 14)) ∧
    PSPACEHard M boundedTermNoDepthLang := by
  set d := Fintype.card (SLC.BoundedGraph.Tape.Col Q b) + 4
  set r := Fintype.card (SLC.BoundedGraph.Tape.Row Q b) + 14
  have hnil_enc : ∀ X, encodePackedRows X ≠ [] := fun X => pair_ne_nil _ _
  have hnil_dec : decodePackedRows [] = none := by simp [decodePackedRows, unpair]
  have hred_det : PolyReducible M (boundedTapeRejectsLang Q b)
      (boundedDetTermNoDepthLang d r) := by
    refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
    cases hx : decodeTapeInstance Q b x with
    | none =>
      rw [hg_bad x hx]
      constructor
      · rintro ⟨s, TM, init, hbad, _⟩
        rw [hx] at hbad
        simp at hbad
      · rintro ⟨P, heq, _⟩
        exact absurd heq.symm (hnil_enc _)
    | some X =>
      rcases X with ⟨s, TM, init⟩
      have hx_eq : x = encodeTapeInstance ⟨s, TM, init⟩ :=
        (decodeTapeInstance_eq_some_iff x ⟨s, TM, init⟩).mp hx
      have hspec := tapeIsolatedLoop_spec TM init
      rw [hx_eq, hg_valid s TM init]
      constructor
      · rintro ⟨s', TM', init', hdec', hrej⟩
        rw [decodeTapeInstance_encodeTapeInstance] at hdec'
        cases Option.some.inj hdec'
        obtain ⟨hnt, hnodep⟩ := hspec.2.2.2.2.1.mp hrej
        exact ⟨tapeIsolatedLoop TM init, rfl, hspec.1, hspec.2.2.1, hnt, hnodep⟩
      · rintro ⟨P', heq, _, _, hnt, _⟩
        have hs := encodePackedRows_injective heq
        simp only [Sigma.mk.inj_iff] at hs
        obtain ⟨_, hs2⟩ := hs
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
        obtain ⟨_, hs3⟩ := hs2
        have hP' : tapeIsolatedLoop TM init = P' := hs3
        subst hP'
        exact ⟨s, TM, init, decodeTapeInstance_encodeTapeInstance TM init,
          hspec.2.2.2.2.1.mpr ⟨hnt, hspec.2.2.2.1⟩⟩
  have hred_gen : PolyReducible M (boundedTapeRejectsLang Q b) boundedTermNoDepthLang := by
    refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
    cases hx : decodeTapeInstance Q b x with
    | none =>
      rw [hg_bad x hx]
      constructor
      · rintro ⟨s, TM, init, hbad, _⟩
        rw [hx] at hbad
        simp at hbad
      · rintro ⟨n, r', P, hbad, _⟩
        rw [hnil_dec] at hbad
        simp at hbad
    | some X =>
      rcases X with ⟨s, TM, init⟩
      have hx_eq : x = encodeTapeInstance ⟨s, TM, init⟩ :=
        (decodeTapeInstance_eq_some_iff x ⟨s, TM, init⟩).mp hx
      have hspec := tapeIsolatedLoop_spec TM init
      rw [hx_eq, hg_valid s TM init]
      constructor
      · rintro ⟨s', TM', init', hdec', hrej⟩
        rw [decodeTapeInstance_encodeTapeInstance] at hdec'
        cases Option.some.inj hdec'
        obtain ⟨hnt, hnodep⟩ := hspec.2.2.2.2.1.mp hrej
        exact ⟨d, r, tapeIsolatedLoop TM init,
          decodePackedRows_encodePackedRows d r _, hspec.1, hnt, hnodep⟩
      · rintro ⟨n, r', P', hdec', _, hnt, hnodep⟩
        rw [decodePackedRows_encodePackedRows] at hdec'
        cases Option.some.inj hdec'
        exact ⟨s, TM, init, decodeTapeInstance_encodeTapeInstance TM init,
          hspec.2.2.2.2.1.mpr ⟨hnt, hnodep⟩⟩
  exact ⟨PSPACEHard.of_reducible M hTapeHard hred_det,
    PSPACEHard.of_reducible M hTapeHard hred_gen⟩

/-- Alternative reduction from `boundedDetFiniteRuntimeLang d r` to `boundedTermNoDepthLang`
via `BoundedGraph.corollary44`, using `prop43SizePoly` for polynomial output size. -/
theorem polyReducible_boundedDet_to_boundedTermNoDepth (M : CostModel) (d r : ℕ)
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ P : Rows d r, SLC.Isolation.Bounded ℚ P →
      ∃ (n m : ℕ) (Q : Rows n m), n ≤ d + 4 ∧ m ≤ r + 14 ∧
        SLC.Isolation.Bounded ℚ Q ∧ SLC.Isolation.Isolates P Q ∧
        g (encodePackedRows ⟨d, r, P⟩) = encodePackedRows ⟨n, m, Q⟩)
    (hg_bad : ∀ w : Word,
      (¬ ∃ P : Rows d r, w = encodePackedRows ⟨d, r, P⟩ ∧
        SLC.Isolation.Bounded ℚ P ∧ SLC.Isolation.Deterministic P) →
      g w = []) :
    PolyReducible M (boundedDetFiniteRuntimeLang d r) boundedTermNoDepthLang := by
  have hnil_dec : decodePackedRows [] = none := by simp [decodePackedRows, unpair]
  refine ⟨g, p, t, ht, hcomp, fun w => ?_⟩
  by_cases hw : ∃ P : Rows d r, w = encodePackedRows ⟨d, r, P⟩ ∧
      SLC.Isolation.Bounded ℚ P ∧ SLC.Isolation.Deterministic P
  · obtain ⟨P, rfl, hbd, hdet⟩ := hw
    obtain ⟨n, m, Q, _, _, hQbd, hiso, hgeq⟩ := hg_valid P hbd
    rw [hgeq]
    have htime : SLC.IntegerLift.FiniteRuntime P ↔ ¬ Nontermination Q.Step := by
      rw [finiteRuntime_iff_finiteTime]
      exact (SLC.BoundedGraph.bounded_time hbd).symm.trans (not_congr hiso.same.symm)
    constructor
    · rintro ⟨P', heq, _, _, hfin⟩
      have hs := encodePackedRows_injective heq
      simp only [Sigma.mk.inj_iff] at hs
      obtain ⟨_, hs2⟩ := hs
      simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
      obtain ⟨_, hs3⟩ := hs2
      have hP' : P = P' := hs3
      subst hP'
      exact ⟨n, m, Q, decodePackedRows_encodePackedRows n m Q, hQbd,
        htime.mp hfin, hiso.unrankable⟩
    · rintro ⟨n', m', Q', hdec', _, hnt, _⟩
      rw [decodePackedRows_encodePackedRows] at hdec'
      cases Option.some.inj hdec'
      exact ⟨P, rfl, hbd, hdet, htime.mpr hnt⟩
  · rw [hg_bad w hw]
    constructor
    · rintro ⟨P, rfl, hbd, hdet, _⟩
      exact absurd ⟨P, rfl, hbd, hdet⟩ hw
    · rintro ⟨n, m, Q, hbad, _⟩
      rw [hnil_dec] at hbad
      simp at hbad

/-- **Corollary 44 (`PSPACE`-completeness)** for both `boundedDetTermNoDepthLang (d + 4) (r + 14)`
and `boundedTermNoDepthLang`, combining `corollary44_pspaceHard` with polynomial-space
deciders in `M`. -/
theorem corollary44_pspaceComplete (M : CostModel) (Q b : ℕ)
    (hTapeHard : PSPACEHard M (boundedTapeRejectsLang Q b))
    (g : Word → Word) (p_comp : M.Program) (t_comp : ℕ → ℕ)
    (ht_comp : PolyTime t_comp) (hcomp : Computes M p_comp g t_comp)
    (hg_valid : ∀ (s : ℕ) (TM : SLC.BoundedGraph.Tape.Machine Q b)
      (init : SLC.BoundedGraph.Tape.Config Q b s),
      g (encodeTapeInstance ⟨s, TM, init⟩) =
        encodePackedRows ⟨Fintype.card (SLC.BoundedGraph.Tape.Col Q b) + 4,
          Fintype.card (SLC.BoundedGraph.Tape.Row Q b) + 14,
          tapeIsolatedLoop TM init⟩)
    (hg_bad : ∀ x : Word, decodeTapeInstance Q b x = none → g x = [])
    (p_det : M.Program) (s_det : ℕ → ℕ) (hs_det : PolyTime s_det)
    (hDetDec : DecidesSpace M p_det
      (boundedDetTermNoDepthLang
        (Fintype.card (SLC.BoundedGraph.Tape.Col Q b) + 4)
        (Fintype.card (SLC.BoundedGraph.Tape.Row Q b) + 14)) s_det)
    (p_gen : M.Program) (s_gen : ℕ → ℕ) (hs_gen : PolyTime s_gen)
    (hGenDec : DecidesSpace M p_gen boundedTermNoDepthLang s_gen) :
    PSPACEComplete M (boundedDetTermNoDepthLang
      (Fintype.card (SLC.BoundedGraph.Tape.Col Q b) + 4)
      (Fintype.card (SLC.BoundedGraph.Tape.Row Q b) + 14)) ∧
    PSPACEComplete M boundedTermNoDepthLang :=
  let hHard := corollary44_pspaceHard M Q b hTapeHard g p_comp t_comp ht_comp hcomp hg_valid hg_bad
  ⟨⟨⟨p_det, s_det, hs_det, hDetDec⟩, hHard.1⟩,
   ⟨⟨p_gen, s_gen, hs_gen, hGenDec⟩, hHard.2⟩⟩

end SLC.Complexity.Separations
