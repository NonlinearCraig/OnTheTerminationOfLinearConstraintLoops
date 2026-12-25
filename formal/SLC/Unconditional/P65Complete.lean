import SLC.Unconditional.P65CertAlgTight
import SLC.Unconditional.P65OrbitLoopFinal

/-! # Unconditional `PSPACE` Completeness Assembly (`P65Complete`)

Instantiates `P65CertAlgTight.oneSuccessorTermLang_inPSPACE_of_orbitLoop` with
`P65OrbitLoop.orbitValidExecWordPred` to prove
`SLC.Unconditional.VerifiersB.oneSuccessorTermLang_inPSPACE`, and also derives
`fixedMatrixOneSuccessorTermLang_inPSPACE`.
-/

noncomputable section

namespace SLC.Unconditional.VerifiersB

open Matrix Polynomial Finset
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Unconditional Arith

/-- **Unconditional `InPSPACE` for `oneSuccessorTermLang`**. -/
theorem oneSuccessorTermLang_inPSPACE :
    SLC.Complexity.InPSPACE Turing.turingCostModel
      SLC.Concise.BranchingComplete.oneSuccessorTermLang :=
  SLC.Unconditional.P65CertAlgTight.oneSuccessorTermLang_inPSPACE_of_orbitLoop
    SLC.Unconditional.P65OrbitLoop.orbitValidExecWordPred
    SLC.Unconditional.P65OrbitLoop.orbitValidExecWordPred_hasBinaryLoop
    (fun P C hPhiF hVAF => by
      change SLC.Unconditional.P65OrbitLoop.orbitValidExecWordPred
          (SLC.Unconditional.P65OrbitLoop.encodeOrbitValidCtx P C) ↔
        SLC.Unconditional.P65OrbitMath.OrbitValidExec P C
      exact SLC.Unconditional.P65OrbitLoop.orbitValidExecWordPred_iff P C hPhiF hVAF)

private def isValidFixedDimsWord (n t : ℕ) (w : Word) : Word :=
  if !(isValidPackedRowsWord w).isEmpty && (fst3 w == unary n) && (snd3 w == unary t)
  then [true] else []

private lemma polyTime_isValidFixedDims (kit : PolyTimeKit) (n t : ℕ) :
    TMPolyTime (isValidFixedDimsWord n t) := by
  have hcond := polyTime_and kit
    (polyTime_and kit (polyTime_isValidPackedRows kit kit.id)
      (kit.wordEq (polyTime_fst3 kit kit.id) (kit.const (unary n))))
    (kit.wordEq (polyTime_snd3 kit kit.id) (kit.const (unary t)))
  refine tmpoly_congr (fun w => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidFixedDimsWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private lemma isValidFixedDimsWord_iff (n t : ℕ) (w : Word) :
    (!(isValidFixedDimsWord n t w).isEmpty) = true ↔
      ∃ R : Rows n t, w = Decision.encodePackedRows ⟨n, t, R⟩ := by
  unfold isValidFixedDimsWord
  rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq,
    isValidPackedRowsWord_iff_exists]
  constructor
  · rintro ⟨⟨⟨n', r', R, rfl⟩, hn⟩, ht⟩
    have hn' : n' = n := unary_injective (by simpa [Decision.encodePackedRows] using hn)
    have ht' : r' = t := unary_injective (by simpa [Decision.encodePackedRows] using ht)
    subst hn'; subst ht'
    exact ⟨R, rfl⟩
  · rintro ⟨R, rfl⟩
    refine ⟨⟨⟨n, t, R, rfl⟩, ?_⟩, ?_⟩ <;> simp [Decision.encodePackedRows]

private def fixedRowsHomoWord (n t : ℕ) (w wz1 wz2 : Word) : Word :=
  allTrueUnaryWord (fun s =>
    let wj := sndWord s
    let wrows := fst (fst s)
    let wz1' := fst (sndWord (fst s))
    let wz2' := sndWord (sndWord (fst s))
    let row := listGetWord wj wrows
    intLeWord (encodeInt 0)
      (intAddWord (intDotWord (unary n) (snd3 row) wz1')
        (intDotWord (unary n) (thd3 row) wz2')))
    (unary t) (pair (thd3 w) (pair wz1 wz2))

private lemma polyTime_fixedRowsHomo (kit : PolyTimeKit) (n t : ℕ)
    {fw fz1 fz2 : Word → Word} (hw : TMPolyTime fw) (hz1 : TMPolyTime fz1) (hz2 : TMPolyTime fz2) :
    TMPolyTime (fun x => fixedRowsHomoWord n t (fw x) (fz1 x) (fz2 x)) := by
  have hElem : TMPolyTime (fun s =>
      let wj := sndWord s
      let wrows := fst (fst s)
      let wz1' := fst (sndWord (fst s))
      let wz2' := sndWord (sndWord (fst s))
      let row := listGetWord wj wrows
      intLeWord (encodeInt 0)
        (intAddWord (intDotWord (unary n) (snd3 row) wz1')
          (intDotWord (unary n) (thd3 row) wz2'))) := by
    have hwj := kit.snd
    have hwrows := kit.comp kit.fst kit.fst
    have hwz1' := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have hwz2' := kit.comp kit.snd (kit.comp kit.snd kit.fst)
    have hrow := polyTime_listGet kit hwj hwrows
    exact polyTime_intLe kit (kit.const (encodeInt 0))
      (polyTime_intAdd kit
        (polyTime_intDot kit (kit.const (unary n)) (polyTime_snd3 kit hrow) hwz1')
        (polyTime_intDot kit (kit.const (unary n)) (polyTime_thd3 kit hrow) hwz2'))
  exact polyTime_allTrueUnary kit hElem (kit.const (unary t))
    (kit.pair_fun (polyTime_thd3 kit hw) (kit.pair_fun hz1 hz2))

private lemma fixedRowsHomoWord_encode {n t : ℕ} (R : Rows n t) (z1 z2 : Vec n) :
    (!(fixedRowsHomoWord n t (Decision.encodePackedRows ⟨n, t, R⟩)
        (encodeFinVec encodeInt z1) (encodeFinVec encodeInt z2)).isEmpty) = true ↔
      ∀ i : Fin t, 0 ≤ R.lhs i (z1, z2) := by
  have hrows : thd3 (Decision.encodePackedRows ⟨n, t, R⟩) =
      encodeList id (List.ofFn fun i : Fin t => Decision.encodeRow n (R.A i) (R.B i) (R.rhs i)) := by
    simp [Decision.encodePackedRows, encodeList_eq_encodeList_id, List.map_ofFn]; rfl
  unfold fixedRowsHomoWord
  rw [hrows, allTrueUnaryWord_spec]
  refine forall_congr' fun i => ?_
  simp only [fst_pair, sndWord_pair]
  have hget : listGetWord (unary i.val)
      (encodeList id (List.ofFn fun k : Fin t => Decision.encodeRow n (R.A k) (R.B k) (R.rhs k))) =
      Decision.encodeRow n (R.A i) (R.B i) (R.rhs i) := by
    rw [listGetWord_encodeList i.val _ (by simp [i.isLt]), List.getElem_ofFn]
  have hA : snd3 (Decision.encodeRow n (R.A i) (R.B i) (R.rhs i)) = encodeFinVec encodeInt (R.A i) := by
    simp [Decision.encodeRow, encodeFinVec]
  have hB : thd3 (Decision.encodeRow n (R.A i) (R.B i) (R.rhs i)) = encodeFinVec encodeInt (R.B i) := by
    simp [Decision.encodeRow, encodeFinVec]
  rw [hget, hA, hB, intDotWord_encodeFinVec, intDotWord_encodeFinVec, intAddWord_encodeInt,
    intLeWord_encodeInt, not_isEmpty_boolWord, decide_eq_true_eq, R.lhs_eq]

private def notFixedTestedCheckWord (n t : ℕ) (M : Fin n → Vec n) (q : Word) : Word :=
  if isPair2 q then
    let w := fst q
    let wxs := sndWord q
    if !(isValidFixedDimsWord n t w).isEmpty &&
       !(isValidListWord isValidNatWord wxs).isEmpty &&
       (listLengthUnaryWord wxs == unary (2 * n)) then
      let wB := intOfNatWord (twoPowNatWord (unary (rayExpBoundPoly.eval w.length)))
      let wz1 := sliceIntVecWord wxs (encodeNat 0) (unary n) wB
      let wz2 := sliceIntVecWord wxs (encodeNat n) (unary n) wB
      if !(fixedRowsHomoWord n t w wz1 wz2).isEmpty &&
         (matVecEqWord (unary n) (encodeFinMatrix encodeInt (Matrix.of M)) wz1 wz2).isEmpty
      then [true] else []
    else []
  else []

private lemma polyTime_notFixedTestedCheck (kit : PolyTimeKit) (n t : ℕ) (M : Fin n → Vec n) :
    TMPolyTime (notFixedTestedCheckWord n t M) := by
  have hp := kit.comp kit.isPair kit.id
  have hw := kit.fst
  have hwxs := kit.snd
  have hv := polyTime_and kit
    (polyTime_and kit (kit.comp (polyTime_isValidFixedDims kit n t) hw)
      (polyTime_isValidList kit (polyTime_isValidNat kit kit.id) hwxs))
    (kit.wordEq (polyTime_listLengthUnary kit hwxs) (kit.const (unary (2 * n))))
  have hwB := polyTime_intOfNat kit (polyTime_twoPowNat kit (polyTime_unaryPolyEval_comp kit rayExpBoundPoly hw))
  have hwz1 := polyTime_sliceIntVec kit hwxs (kit.const (encodeNat 0)) (kit.const (unary n)) hwB
  have hwz2 := polyTime_sliceIntVec kit hwxs (kit.const (encodeNat n)) (kit.const (unary n)) hwB
  have hchk := polyTime_and kit (polyTime_fixedRowsHomo kit n t hw hwz1 hwz2)
    (kit.comp kit.isEmpty (polyTime_matVecEq kit (kit.const (unary n))
      (kit.const (encodeFinMatrix encodeInt (Matrix.of M))) hwz1 hwz2))
  refine tmpoly_congr (fun q => ?_)
    (kit.ite hp (kit.ite hv (kit.ite hchk (kit.const [true]) (kit.const [])) (kit.const [])) (kit.const []))
  unfold notFixedTestedCheckWord isPair2
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private def notFixedTestedPred (n t : ℕ) (M : Fin n → Vec n) (w : Word) (xs : List ℕ) : Prop :=
  ∃ R : Rows n t,
    w = Decision.encodePackedRows ⟨n, t, R⟩ ∧
    xs.length = 2 * n ∧
    let B : ℤ := ((2 ^ rayExpBoundPoly.eval w.length : ℕ) : ℤ)
    let z1 := sliceIntVec xs 0 n B
    let z2 := sliceIntVec xs n n B
    (∀ i : Fin t, 0 ≤ R.lhs i (z1, z2)) ∧
    z2 ≠ matHom M z1

private lemma notFixedTestedCheckWord_iff (n t : ℕ) (M : Fin n → Vec n) (q : Word) :
    (!(notFixedTestedCheckWord n t M q).isEmpty) = true ↔
      ∃ w xs, q = pair w (encodeList encodeNat xs) ∧ notFixedTestedPred n t M w xs := by
  constructor
  · intro h
    unfold notFixedTestedCheckWord at h
    by_cases hp : isPair2 q = true
    · rw [if_pos hp] at h
      obtain ⟨⟨w, wxs⟩, hup⟩ := Option.isSome_iff_exists.mp (by simpa [isPair2] using hp)
      have hq : q = pair w wxs := pair_of_unpair hup
      subst hq
      simp only [fst_pair, sndWord_pair] at h
      by_cases hv : ((!(isValidFixedDimsWord n t w).isEmpty &&
          !(isValidListWord isValidNatWord wxs).isEmpty) &&
          (listLengthUnaryWord wxs == unary (2 * n))) = true
      · rw [if_pos hv] at h
        simp only [Bool.and_eq_true, beq_iff_eq] at hv
        obtain ⟨⟨hfd, hvl⟩, hlen⟩ := hv
        obtain ⟨R, rfl⟩ := (isValidFixedDimsWord_iff n t w).mp hfd
        obtain ⟨xs, hxs_dec⟩ := Option.isSome_iff_exists.mp
          ((isValidListWord_iff_decodeList_isSome decodeNat_eq_some_iff
            isValidNatWord isValidNatWord_eq_true_iff wxs).mp hvl)
        have hwxs : wxs = encodeList encodeNat xs :=
          (decodeList_eq_some_iff decodeNat_eq_some_iff wxs xs).mp hxs_dec
        subst hwxs
        have hlen' : xs.length = 2 * n := unary_injective (by
          simpa [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList] using hlen)
        set B : ℤ := ((2 ^ rayExpBoundPoly.eval (Decision.encodePackedRows ⟨n, t, R⟩).length : ℕ) : ℤ)
        have hwB : intOfNatWord (twoPowNatWord (unary (rayExpBoundPoly.eval (Decision.encodePackedRows ⟨n, t, R⟩).length))) =
            encodeInt B := by
          rw [twoPowNatWord_unary, intOfNatWord_encodeNat]
        rw [hwB, sliceIntVecWord_spec xs 0 n (by omega) B,
          sliceIntVecWord_spec xs n n (by omega) B,
          not_isEmpty_ite_bool, Bool.and_eq_true, fixedRowsHomoWord_encode] at h
        have hne : sliceIntVec xs n n B ≠ matHom M (sliceIntVec xs 0 n B) := by
          intro heq
          have hm := (matVecEqWord_spec (Matrix.of M) (sliceIntVec xs 0 n B) (sliceIntVec xs n n B)).mpr heq
          rw [h.2] at hm
          simp at hm
        exact ⟨_, xs, rfl, R, rfl, hlen', h.1, hne⟩
      · rw [if_neg hv] at h; simp at h
    · rw [if_neg hp] at h; simp at h
  · rintro ⟨w, xs, rfl, R, rfl, hlen, hhom, hne⟩
    unfold notFixedTestedCheckWord
    have hp : isPair2 (pair (Decision.encodePackedRows ⟨n, t, R⟩) (encodeList encodeNat xs)) = true := by
      simp [isPair2]
    have hfd : (!(isValidFixedDimsWord n t (Decision.encodePackedRows ⟨n, t, R⟩)).isEmpty) = true :=
      (isValidFixedDimsWord_iff n t _).mpr ⟨R, rfl⟩
    have hvl : (!(isValidListWord isValidNatWord (encodeList encodeNat xs)).isEmpty) = true :=
      (isValidListWord_iff_decodeList_isSome decodeNat_eq_some_iff isValidNatWord
        isValidNatWord_eq_true_iff _).mpr (by rw [decodeList_encodeList decodeNat_encodeNat]; rfl)
    have hlen_w : listLengthUnaryWord (encodeList encodeNat xs) = unary (2 * n) := by
      rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, hlen]
    set B : ℤ := ((2 ^ rayExpBoundPoly.eval (Decision.encodePackedRows ⟨n, t, R⟩).length : ℕ) : ℤ)
    have hwB : intOfNatWord (twoPowNatWord (unary (rayExpBoundPoly.eval (Decision.encodePackedRows ⟨n, t, R⟩).length))) =
        encodeInt B := by
      rw [twoPowNatWord_unary, intOfNatWord_encodeNat]
    have hmv : (matVecEqWord (unary n) (encodeFinMatrix encodeInt (Matrix.of M))
        (encodeFinVec encodeInt (sliceIntVec xs 0 n B))
        (encodeFinVec encodeInt (sliceIntVec xs n n B))).isEmpty = true := by
      by_contra hnot
      have hne_false : (!(matVecEqWord (unary n) (encodeFinMatrix encodeInt (Matrix.of M))
          (encodeFinVec encodeInt (sliceIntVec xs 0 n B))
          (encodeFinVec encodeInt (sliceIntVec xs n n B))).isEmpty) = true := by
        cases h0 : (matVecEqWord _ _ _ _).isEmpty <;> simp_all
      exact hne ((matVecEqWord_spec (Matrix.of M) _ _).mp hne_false)
    rw [if_pos hp]
    dsimp only
    rw [fst_pair, sndWord_pair]
    have hcond : (!(isValidFixedDimsWord n t (Decision.encodePackedRows ⟨n, t, R⟩)).isEmpty &&
        !(isValidListWord isValidNatWord (encodeList encodeNat xs)).isEmpty &&
        (listLengthUnaryWord (encodeList encodeNat xs) == unary (2 * n))) = true := by
      simp [hfd, hvl, hlen_w]
    rw [if_pos hcond]
    rw [hwB, sliceIntVecWord_spec xs 0 n (by omega) B, sliceIntVecWord_spec xs n n (by omega) B,
      not_isEmpty_ite_bool, Bool.and_eq_true, fixedRowsHomoWord_encode]
    exact ⟨hhom, hmv⟩

/-- **Unconditional `InPSPACE` for `fixedMatrixOneSuccessorTermLang`**. -/
theorem fixedMatrixOneSuccessorTermLang_inPSPACE {n t : ℕ} (M : Fin n → Vec n) :
    SLC.Complexity.InPSPACE Turing.turingCostModel
      (SLC.Concise.BranchingComplete.fixedMatrixOneSuccessorTermLang (t := t) M) := by
  let kit := RegDSL.regDSL_kit
  have hfixed_bl : HasBinaryLoop (fun w => ∃ R : Rows n t, w = Decision.encodePackedRows ⟨n, t, R⟩) :=
    HasBinaryLoop.ofPolyTimeBool (polyTime_isValidFixedDims kit n t)
      (fun w => (isValidFixedDimsWord_iff n t w).symm)
  have hnot_bl : HasBinaryLoop (fun q => ∃ w xs, q = pair w (encodeList encodeNat xs) ∧
      notFixedTestedPred n t M w xs) :=
    HasBinaryLoop.ofPolyTimeBool (polyTime_notFixedTestedCheck kit n t M)
      (fun q => (notFixedTestedCheckWord_iff n t M q).symm)
  let dimFn : Word → ℕ := fun _ => 2 * n
  let boundFn : Word → ℕ := fun w => 2 * (2 ^ rayExpBoundPoly.eval w.length) + 1
  have hdim_pt : TMPolyTime (fun w => unary (dimFn w)) := kit.const (unary (2 * n))
  have hbound_pt : TMPolyTime (fun w => encodeNat (boundFn w)) := by
    have hwB := polyTime_twoPowNat kit (polyTime_unaryPolyEval kit rayExpBoundPoly)
    refine tmpoly_congr (fun w => ?_) (polyTime_natAdd kit (polyTime_natAdd kit hwB hwB) (kit.const (encodeNat 1)))
    dsimp only [boundFn]
    rw [twoPowNatWord_unary, natAddWord_encodeNat, natAddWord_encodeNat]
    congr 1; omega
  have hex := HasBinaryLoop.existsBoundedTuple (notFixedTestedPred n t M) hnot_bl
    dimFn boundFn hdim_pt hbound_pt (fun _ => by dsimp only [boundFn]; omega)
  have htested_ps : InPSPACE Turing.turingCostModel
      (fun w => (∃ R : Rows n t, w = Decision.encodePackedRows ⟨n, t, R⟩) ∧
        ¬ (∃ xs : List ℕ, xs.length = dimFn w ∧ (∀ c ∈ xs, c < boundFn w) ∧
          notFixedTestedPred n t M w xs)) :=
    (HasBinaryLoop.inter hfixed_bl (HasBinaryLoop.co hex)).toInPSPACE
  have hnotFeas_ps : InPSPACE Turing.turingCostModel
      (fun w => (∃ R : Rows n t, w = Decision.encodePackedRows ⟨n, t, R⟩) ∧ ¬ feasiblePackedLang w) :=
    inPSPACE_inter hfixed_bl.toInPSPACE (inPSPACE_co feasiblePackedLang_inPSPACE)
  have hclose_ps : InPSPACE Turing.turingCostModel
      (fun w => (feasiblePackedLang w ∧
          (∃ R : Rows n t, w = Decision.encodePackedRows ⟨n, t, R⟩) ∧
          ¬ (∃ xs : List ℕ, xs.length = dimFn w ∧ (∀ c ∈ xs, c < boundFn w) ∧
            notFixedTestedPred n t M w xs)) ∨
        ((∃ R : Rows n t, w = Decision.encodePackedRows ⟨n, t, R⟩) ∧ ¬ feasiblePackedLang w)) :=
    inPSPACE_union (inPSPACE_inter feasiblePackedLang_inPSPACE htested_ps) hnotFeas_ps
  have hclose_eq : (fun w => (feasiblePackedLang w ∧
        (∃ R : Rows n t, w = Decision.encodePackedRows ⟨n, t, R⟩) ∧
        ¬ (∃ xs : List ℕ, xs.length = dimFn w ∧ (∀ c ∈ xs, c < boundFn w) ∧
          notFixedTestedPred n t M w xs)) ∨
      ((∃ R : Rows n t, w = Decision.encodePackedRows ⟨n, t, R⟩) ∧ ¬ feasiblePackedLang w)) =
      (fun w => ∃ R : Rows n t, w = Decision.encodePackedRows ⟨n, t, R⟩ ∧
        ∃ C : ℝ, 0 ≤ C ∧ SLC.Bit.CloseTo M C (SLC.Isolation.FE R)) := by
    funext w; apply propext
    let m_M : ℕ := Finset.univ.sup (fun p : Fin n × Fin n => (M p.1 p.2).natAbs)
    have hM_sz : Labels.MatrixSize (matHom M) m_M := fun i j => by
      rw [matHom_unitVec, Labels.small_iff]
      have hle : (M i j).natAbs ≤ m_M :=
        Finset.le_sup (f := fun p : Fin n × Fin n => (M p.1 p.2).natAbs) (Finset.mem_univ (i, j))
      exact hle.trans (Nat.lt_two_pow_self.le)
    constructor
    · rintro (⟨⟨n', r', P', heq, hfeas⟩, ⟨R, rfl⟩, hno⟩ | ⟨⟨R, rfl⟩, hnf⟩)
      · have hcongr := Decision.encodePackedRows_injective heq
        simp only [Sigma.mk.inj_iff] at hcongr
        obtain ⟨rfl, hs2⟩ := hcongr
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
        obtain ⟨rfl, hs3⟩ := hs2
        cases hs3
        let L := (Decision.encodePackedRows ⟨n, t, R⟩).length
        let B : ℤ := ((2 ^ rayExpBoundPoly.eval L : ℕ) : ℤ)
        have htested : Labels.Tested R (matHom M) (Labels.inputBits R) := by
          intro z hz
          obtain ⟨hb, hpos⟩ := (Labels.rays_iff R z).mp hz
          have hray_le : IntegerHull.Box.rayExponent n (Labels.inputBits R) ≤ rayExpBoundPoly.eval L :=
            le_rayExpBoundPoly R
          have hz1_bd : ∀ j, (z.1 j).natAbs ≤ 2 ^ rayExpBoundPoly.eval L := fun j =>
            (hb.1 j).trans (Nat.pow_le_pow_right (by decide) hray_le)
          have hz2_bd : ∀ j, (z.2 j).natAbs ≤ 2 ^ rayExpBoundPoly.eval L := fun j =>
            (hb.2 j).trans (Nat.pow_le_pow_right (by decide) hray_le)
          let xs : List ℕ := List.ofFn (fun j : Fin n => (z.1 j + B).toNat) ++
            List.ofFn (fun j : Fin n => (z.2 j + B).toNat)
          have hz1_eq : sliceIntVec xs 0 n B = z.1 := by
            ext j
            have hlt : j.val < xs.length := by simp [xs]; omega
            rw [sliceIntVec, zero_add, List.getD_eq_getElem _ _ hlt]
            simp only [xs]
            rw [List.getElem_append_left (by simp [j.isLt])]
            simp only [List.getElem_ofFn, Fin.eta]
            have hlo : -B ≤ z.1 j := by
              have h1 := (Int.ofNat_le.mpr (hz1_bd j))
              rw [← Int.abs_eq_natAbs] at h1
              exact (abs_le.mp h1).1
            dsimp only [B]; omega
          have hz2_eq : sliceIntVec xs n n B = z.2 := by
            ext j
            have hlt : n + j.val < xs.length := by simp [xs]
            rw [sliceIntVec, List.getD_eq_getElem _ _ hlt]
            simp only [xs]
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_ofFn, Nat.add_sub_cancel_left, List.getElem_ofFn, Fin.eta]
            have hlo : -B ≤ z.2 j := by
              have h1 := (Int.ofNat_le.mpr (hz2_bd j))
              rw [← Int.abs_eq_natAbs] at h1
              exact (abs_le.mp h1).1
            dsimp only [B]; omega
          by_contra hne
          apply hno
          refine ⟨xs, by simp only [dimFn, xs, List.length_append, List.length_ofFn]; omega, ?_,
            R, rfl, by simp only [xs, List.length_append, List.length_ofFn]; omega, ?_⟩
          · intro c hc
            simp only [xs, List.mem_append, List.mem_ofFn] at hc
            rcases hc with ⟨j, rfl⟩ | ⟨j, rfl⟩
            · have h1 := Int.ofNat_le.mpr (hz1_bd j); rw [← Int.abs_eq_natAbs] at h1
              have hab := abs_le.mp h1; dsimp only [boundFn, B, L] at hab ⊢; omega
            · have h1 := Int.ofNat_le.mpr (hz2_bd j); rw [← Int.abs_eq_natAbs] at h1
              have hab := abs_le.mp h1; dsimp only [boundFn, B, L] at hab ⊢; omega
          · dsimp only [L, B] at hz1_eq hz2_eq ⊢
            change (∀ i : Fin t, 0 ≤ R.lhs i (sliceIntVec xs 0 n _, sliceIntVec xs n n _)) ∧
              sliceIntVec xs n n _ ≠ matHom M (sliceIntVec xs 0 n _)
            rw [hz1_eq, hz2_eq]
            exact ⟨hpos, fun hEq => hne hEq⟩
        obtain ⟨C, hC⟩ := Labels.real_of_tested R (matHom M) (Labels.input_height R) hM_sz htested
        refine ⟨R, rfl, max C 0, le_max_right C 0, fun x y hxy i => ?_⟩
        simpa only [SLC.Bit.action, matHom_unitVec] using (hC x y hxy i).trans (le_max_left C 0)
      · refine ⟨R, rfl, 0, le_rfl, fun x y hxy => ?_⟩
        exfalso; apply hnf
        exact ⟨n, t, R, rfl, (feasibleQ_iff_overReal R).mpr ⟨x, y, hxy⟩⟩
    · rintro ⟨R, rfl, C, _, hclose⟩
      by_cases hfeas : Feasibleℚ R
      · left
        refine ⟨⟨n, t, R, rfl, hfeas⟩, ⟨R, rfl⟩, ?_⟩
        rintro ⟨xs, _, _, R', heq, _, hhom, hne⟩
        have hR' : R = R' :=
          eq_of_heq (Sigma.mk.inj (eq_of_heq (Sigma.mk.inj (Decision.encodePackedRows_injective heq)).2)).2
        subst hR'
        have hdev : Labels.RealDeviation R (matHom M) := by
          refine ⟨C, fun x y hxy i => ?_⟩
          simpa [SLC.Bit.action, matHom_unitVec] using hclose x y hxy i
        exact hne (eq_of_realDeviation_nonneg R (matHom M) hdev hfeas _ hhom)
      · right
        refine ⟨⟨R, rfl⟩, fun ⟨n', r', P', heq, hf⟩ => hfeas ?_⟩
        have hcongr := Decision.encodePackedRows_injective heq
        simp only [Sigma.mk.inj_iff] at hcongr
        obtain ⟨rfl, hs2⟩ := hcongr
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
        obtain ⟨rfl, hs3⟩ := hs2
        cases hs3; exact hf
  have hclose_ps' : InPSPACE Turing.turingCostModel
      (fun w => ∃ R : Rows n t, w = Decision.encodePackedRows ⟨n, t, R⟩ ∧
        ∃ C : ℝ, 0 ≤ C ∧ SLC.Bit.CloseTo M C (SLC.Isolation.FE R)) :=
    hclose_eq ▸ hclose_ps
  have hfinal_ps := inPSPACE_inter hclose_ps' oneSuccessorTermLang_inPSPACE
  have hfinal_eq : (fun w =>
        (∃ R : Rows n t, w = Decision.encodePackedRows ⟨n, t, R⟩ ∧
          ∃ C : ℝ, 0 ≤ C ∧ SLC.Bit.CloseTo M C (SLC.Isolation.FE R)) ∧
        SLC.Concise.BranchingComplete.oneSuccessorTermLang w) =
      SLC.Concise.BranchingComplete.fixedMatrixOneSuccessorTermLang (t := t) M := by
    funext w; apply propext
    constructor
    · rintro ⟨⟨R, rfl, hclose⟩, ⟨n', r', P', hdec', hfunc', _, hterm'⟩⟩
      rw [Decision.decodePackedRows_encodePackedRows] at hdec'
      have hcongr := Option.some.inj hdec'
      simp only [Sigma.mk.inj_iff] at hcongr
      obtain ⟨rfl, hs2⟩ := hcongr
      simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
      obtain ⟨rfl, hs3⟩ := hs2
      cases hs3
      exact ⟨R, rfl, (SLC.Branching.Successors.functional R).mpr hfunc', hclose, hterm'⟩
    · rintro ⟨R, rfl, hchk, hclose, hterm⟩
      exact ⟨⟨R, rfl, hclose⟩,
        SLC.Concise.BranchingComplete.fixedMatrix_subset_oneSuccessorTermLang M _
          ⟨R, rfl, hchk, hclose, hterm⟩⟩
  exact hfinal_eq ▸ hfinal_ps

end SLC.Unconditional.VerifiersB
end
