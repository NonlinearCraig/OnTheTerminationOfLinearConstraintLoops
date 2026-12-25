import SLC.Unconditional.VerifiersPSPACEFinal5b

/-! # Unconditional `PSPACE` Verifiers: Matrix, Poly, and Label Word Ops (`VerifiersPSPACEFinal5c`) -/

noncomputable section

namespace SLC.Unconditional.VerifiersB

open Matrix Polynomial Finset
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open Arith

/-! ## Section 1: Kronecker Companion Bridge & `n = 0` Termination -/

section KroneckerAndZeroDim

/-- `localKronMat` is definitionally equal to `monicKronMat`. -/
theorem localKronMat_eq_monicKronMat (f : ℤ[X]) : localKronMat f = monicKronMat f := rfl

/-- When `n = 0`, `Nontermination P.Step` reduces to `∀ i : Fin r, P.rhs i ≤ 0`. -/
theorem nontermination_zero_iff {r : ℕ} (P : Rows 0 r) :
    Nontermination P.Step ↔ ∀ i : Fin r, P.rhs i ≤ 0 := by
  constructor
  · rintro ⟨z, x, _, hstep⟩ i
    have h0 := hstep 0 i
    rw [Rows.lhs_eq] at h0
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h0
    exact h0
  · intro hrhs
    refine ⟨fun _ => 0, fun _ => 0, rfl, fun _ i => ?_⟩
    rw [Rows.lhs_eq]
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
    exact hrhs i

/-- Word checker for `n = 0 ∧ ¬ Nontermination P.Step` on valid `encodePackedRows ⟨n, r, P⟩`. -/
def nZeroNontermWord (wp : Word) : Word :=
  let wn := fst3 wp
  let wr := snd3 wp
  let wrows := thd3 wp
  if wn.isEmpty &&
     !(allTrueUnaryWord (fun s =>
       if !(intLtWord (encodeInt 0) (fst3 (listGetWord (sndWord s) (fst s)))).isEmpty
       then [] else [true]) wr wrows).isEmpty
  then [] else if wn.isEmpty then [true] else []

theorem nZeroNontermWord_spec {n r : ℕ} (P : Rows n r) :
    (!(nZeroNontermWord (Decision.encodePackedRows ⟨n, r, P⟩)).isEmpty) = true ↔
      n = 0 ∧ ¬ Nontermination P.Step := by
  have hn_eq : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by
    simp [Decision.encodePackedRows]
  have hr_eq : snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r := by
    simp [Decision.encodePackedRows]
  have hrows_eq : thd3 (Decision.encodePackedRows ⟨n, r, P⟩) =
      encodeList id (List.ofFn fun i : Fin r => Decision.encodeRow n (P.A i) (P.B i) (P.rhs i)) := by
    simp [Decision.encodePackedRows, encodeList_eq_encodeList_id, List.map_ofFn]
    rfl
  unfold nZeroNontermWord
  rw [hn_eq, hr_eq, hrows_eq]
  cases n with
  | zero =>
    have hget : ∀ i : Fin r,
        fst3 (listGetWord (unary i.val) (encodeList id
          (List.ofFn fun j : Fin r => Decision.encodeRow 0 (P.A j) (P.B j) (P.rhs j)))) =
          encodeInt (P.rhs i) := fun i => by
      rw [listGetWord_encodeList i.val _ (by simp [i.isLt]), List.getElem_ofFn]
      simp [Decision.encodeRow]
    have hall : (!(allTrueUnaryWord (fun s =>
        if !(intLtWord (encodeInt 0) (fst3 (listGetWord (sndWord s) (fst s)))).isEmpty
        then [] else [true]) (unary r)
        (encodeList id (List.ofFn fun j : Fin r => Decision.encodeRow 0 (P.A j) (P.B j) (P.rhs j)))).isEmpty) = true ↔
        ∀ i : Fin r, P.rhs i ≤ 0 := by
      rw [allTrueUnaryWord_spec]
      refine forall_congr' fun i => ?_
      simp only [fst_pair, sndWord_pair]
      rw [hget i, intLtWord_encodeInt, not_isEmpty_boolWord]
      by_cases hi : 0 < P.rhs i
      · simp [hi, Int.not_le.mpr hi]
      · simp [hi, Int.le_of_not_gt hi]
    have hle_iff := nontermination_zero_iff P
    by_cases hnt : ∀ i : Fin r, P.rhs i ≤ 0
    · have ht : (!(allTrueUnaryWord (fun s =>
          if !(intLtWord (encodeInt 0) (fst3 (listGetWord (sndWord s) (fst s)))).isEmpty
          then [] else [true]) (unary r)
          (encodeList id (List.ofFn fun j : Fin r => Decision.encodeRow 0 (P.A j) (P.B j) (P.rhs j)))).isEmpty) = true := hall.mpr hnt
      have hcond : ((unary 0).isEmpty && !(allTrueUnaryWord (fun s =>
          if !(intLtWord (encodeInt 0) (fst3 (listGetWord (sndWord s) (fst s)))).isEmpty
          then [] else [true]) (unary r)
          (encodeList id (List.ofFn fun j : Fin r => Decision.encodeRow 0 (P.A j) (P.B j) (P.rhs j)))).isEmpty) = true := by
        rw [show (unary 0).isEmpty = true from rfl, Bool.true_and]; exact ht
      rw [if_pos hcond]
      simp [hle_iff.mpr hnt]
    · have hf : (!(allTrueUnaryWord (fun s =>
          if !(intLtWord (encodeInt 0) (fst3 (listGetWord (sndWord s) (fst s)))).isEmpty
          then [] else [true]) (unary r)
          (encodeList id (List.ofFn fun j : Fin r => Decision.encodeRow 0 (P.A j) (P.B j) (P.rhs j)))).isEmpty) = false :=
        Bool.eq_false_iff.mpr (mt hall.mp hnt)
      have hcond : ((unary 0).isEmpty && !(allTrueUnaryWord (fun s =>
          if !(intLtWord (encodeInt 0) (fst3 (listGetWord (sndWord s) (fst s)))).isEmpty
          then [] else [true]) (unary r)
          (encodeList id (List.ofFn fun j : Fin r => Decision.encodeRow 0 (P.A j) (P.B j) (P.rhs j)))).isEmpty) = false := by
        rw [show (unary 0).isEmpty = true from rfl, Bool.true_and]; exact hf
      rw [if_neg (by rw [hcond]; exact Bool.false_ne_true)]
      simp [unary, hle_iff, hnt]
  | succ m =>
    have hne : (unary (m + 1)).isEmpty = false := rfl
    simp [hne]

theorem polyTime_nZeroNonterm (kit : PolyTimeKit) {fp : Word → Word} (hp : TMPolyTime fp) :
    TMPolyTime (fun x => nZeroNontermWord (fp x)) := by
  have hElem : TMPolyTime (fun s =>
      if !(intLtWord (encodeInt 0) (fst3 (listGetWord (sndWord s) (fst s)))).isEmpty
      then [] else [true]) :=
    kit.ite (polyTime_intLt kit (kit.const (encodeInt 0))
        (polyTime_fst3 kit (polyTime_listGet kit kit.snd kit.fst)))
      (kit.const []) (kit.const [true])
  have hwn := polyTime_fst3 kit hp
  have hwr := polyTime_snd3 kit hp
  have hwrows := polyTime_thd3 kit hp
  have hall := polyTime_allTrueUnary kit hElem hwr hwrows
  have hwn0 := kit.comp kit.isEmpty hwn
  have hboth := polyTime_and kit hwn0 hall
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hboth (kit.const []) (kit.ite hwn0 (kit.const [true]) (kit.const [])))
  unfold nZeroNontermWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

end KroneckerAndZeroDim

/-! ## Section 2: Integer Dot Product, Matrix Ops, and Matrix Power -/

section IntMatrixWordOps

/-- Integer dot product `∑ i, x i * y i` on `wn = unary n`, `wx = encodeFinVec encodeInt x`,
`wy = encodeFinVec encodeInt y`. -/
def intDotWord (wn wx wy : Word) : Word :=
  intListSumWord (ofFnUnaryWithWord (fun s =>
    intMulWord (listGetWord (sndWord s) (fst (fst s)))
      (listGetWord (sndWord s) (sndWord (fst s)))) wn (pair wx wy))

theorem intDotWord_encodeFinVec {n : ℕ} (x y : Fin n → ℤ) :
    intDotWord (unary n) (encodeFinVec encodeInt x) (encodeFinVec encodeInt y) =
      encodeInt (∑ i : Fin n, x i * y i) := by
  unfold intDotWord
  rw [ofFnUnaryWithWord_eq]
  have hlist : encodeList id ((List.finRange n).map (fun i : Fin n =>
      intMulWord (listGetWord (sndWord (pair (pair (encodeFinVec encodeInt x) (encodeFinVec encodeInt y)) (unary i.val)))
        (fst (fst (pair (pair (encodeFinVec encodeInt x) (encodeFinVec encodeInt y)) (unary i.val)))))
        (listGetWord (sndWord (pair (pair (encodeFinVec encodeInt x) (encodeFinVec encodeInt y)) (unary i.val)))
          (sndWord (fst (pair (pair (encodeFinVec encodeInt x) (encodeFinVec encodeInt y)) (unary i.val))))))) =
      encodeList encodeInt (List.ofFn fun i : Fin n => x i * y i) := by
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro i _
    simp only [fst_pair, sndWord_pair, Function.comp_apply]
    have hx_eq : encodeFinVec encodeInt x = encodeList id (List.map encodeInt (List.ofFn x)) := by
      unfold encodeFinVec; exact encodeList_eq_encodeList_id _ _
    have hy_eq : encodeFinVec encodeInt y = encodeList id (List.map encodeInt (List.ofFn y)) := by
      unfold encodeFinVec; exact encodeList_eq_encodeList_id _ _
    rw [hx_eq, hy_eq,
      listGetWord_encodeList i.val _ (by simp [i.isLt]),
      listGetWord_encodeList i.val _ (by simp [i.isLt]),
      List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn,
      intMulWord_encodeInt]
  rw [hlist, intListSumWord_encodeList, List.sum_ofFn]

theorem polyTime_intDot (kit : PolyTimeKit) {fn fx fy : Word → Word}
    (hn : TMPolyTime fn) (hx : TMPolyTime fx) (hy : TMPolyTime fy) :
    TMPolyTime (fun w => intDotWord (fn w) (fx w) (fy w)) := by
  have hElem := polyTime_intMul kit
    (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst))
    (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
  exact polyTime_intListSum kit (polyTime_ofFnUnaryWith2 kit hElem hn (kit.pair_fun hx hy))

/-- Integer matrix-vector product `M *ᵥ x` (`wm = unary m`). -/
def intMatMulVecWord (wm wM wx : Word) : Word :=
  ofFnUnaryWithWord (fun s =>
    intDotWord (fst (fst s)) (listGetWord (sndWord s) (fst (sndWord (fst s)))) (sndWord (sndWord (fst s))))
    wm (pair wm (pair wM wx))

theorem intMatMulVecWord_encodeFin {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (x : Fin m → ℤ) :
    intMatMulVecWord (unary m) (encodeFinMatrix encodeInt M) (encodeFinVec encodeInt x) =
      encodeFinVec encodeInt (M *ᵥ x) := by
  unfold intMatMulVecWord
  rw [ofFnUnaryWithWord_eq]
  conv_rhs => unfold encodeFinVec; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id); apply List.map_congr_left; intro i _
  simp only [fst_pair, sndWord_pair, Function.comp_apply]
  have hrow : listGetWord (unary i.val) (encodeFinMatrix encodeInt M) =
      encodeFinVec encodeInt (M i) := by
    unfold encodeFinMatrix
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [i.isLt]),
      List.getElem_map, List.getElem_ofFn]
    rfl
  rw [hrow, intDotWord_encodeFinVec]
  rfl

theorem polyTime_intMatMulVec (kit : PolyTimeKit) {fm fM fx : Word → Word}
    (hm : TMPolyTime fm) (hM : TMPolyTime fM) (hx : TMPolyTime fx) :
    TMPolyTime (fun w => intMatMulVecWord (fm w) (fM w) (fx w)) := by
  have hElem := polyTime_intDot kit (kit.comp kit.fst kit.fst)
    (polyTime_listGet kit kit.snd (kit.comp kit.fst (kit.comp kit.snd kit.fst)))
    (kit.comp kit.snd (kit.comp kit.snd kit.fst))
  exact polyTime_ofFnUnaryWith2 kit hElem hm (kit.pair_fun hm (kit.pair_fun hM hx))

/-- Integer matrix product `A * B` (`wm = unary m`). -/
def intMatMulWord (wm wA wB : Word) : Word :=
  ofFnUnaryWithWord (fun si =>
    let wi := sndWord si
    let wm' := fst (fst si)
    let wA' := fst (sndWord (fst si))
    let wB' := sndWord (sndWord (fst si))
    let rowA := listGetWord wi wA'
    ofFnUnaryWithWord (fun sj =>
      let wj := sndWord sj
      let wm'' := fst (fst sj)
      let rA := fst (sndWord (fst sj))
      let wB'' := sndWord (sndWord (fst sj))
      intDotWord wm'' rA (ofFnUnaryWithWord (fun sk =>
        listGetWord (fst (fst sk)) (listGetWord (sndWord sk) (sndWord (fst sk)))) wm'' (pair wj wB'')))
      wm' (pair wm' (pair rowA wB')))
    wm (pair wm (pair wA wB))

theorem intMatMulWord_encodeFinMatrix {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ) :
    intMatMulWord (unary m) (encodeFinMatrix encodeInt A) (encodeFinMatrix encodeInt B) =
      encodeFinMatrix encodeInt (A * B) := by
  unfold intMatMulWord
  rw [ofFnUnaryWithWord_eq]
  conv_rhs => unfold encodeFinMatrix; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro i _
  simp only [fst_pair, sndWord_pair, Function.comp_apply]
  have hrowA : listGetWord (unary i.val) (encodeFinMatrix encodeInt A) =
      encodeFinVec encodeInt (A i) := by
    unfold encodeFinMatrix
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [i.isLt]),
      List.getElem_map, List.getElem_ofFn]
    rfl
  rw [hrowA, ofFnUnaryWithWord_eq]
  change encodeList id _ = encodeList encodeInt (List.ofFn ((A * B) i))
  conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro j _
  simp only [fst_pair, sndWord_pair, Function.comp_apply]
  have hcolB : ofFnUnaryWithWord (fun sk =>
      listGetWord (fst (fst sk)) (listGetWord (sndWord sk) (sndWord (fst sk)))) (unary m)
      (pair (unary j.val) (encodeFinMatrix encodeInt B)) =
      encodeFinVec encodeInt (fun k => B k j) := by
    rw [ofFnUnaryWithWord_eq]
    conv_rhs => unfold encodeFinVec; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro k _
    simp only [fst_pair, sndWord_pair, Function.comp_apply]
    unfold encodeFinMatrix
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList k.val _ (by simp [k.isLt]),
      List.getElem_map, List.getElem_ofFn,
      encodeList_eq_encodeList_id, listGetWord_encodeList j.val _ (by simp [j.isLt]),
      List.getElem_map, List.getElem_ofFn]
  rw [hcolB, intDotWord_encodeFinVec, Matrix.mul_apply]

theorem polyTime_intMatMul (kit : PolyTimeKit) {fm fA fB : Word → Word}
    (hm : TMPolyTime fm) (hA : TMPolyTime fA) (hB : TMPolyTime fB) :
    TMPolyTime (fun w => intMatMulWord (fm w) (fA w) (fB w)) := by
  have hColSk := polyTime_listGet kit (kit.comp kit.fst kit.fst)
    (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
  have hColB := polyTime_ofFnUnaryWith2 kit hColSk (kit.comp kit.fst kit.fst)
    (kit.pair_fun kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst)))
  have hEntry := polyTime_intDot kit (kit.comp kit.fst kit.fst)
    (kit.comp kit.fst (kit.comp kit.snd kit.fst)) hColB
  have hRow := polyTime_ofFnUnaryWith2 kit hEntry (kit.comp kit.fst kit.fst)
    (kit.pair_fun (kit.comp kit.fst kit.fst)
      (kit.pair_fun (polyTime_listGet kit kit.snd (kit.comp kit.fst (kit.comp kit.snd kit.fst)))
        (kit.comp kit.snd (kit.comp kit.snd kit.fst))))
  exact polyTime_ofFnUnaryWith2 kit hRow hm (kit.pair_fun hm (kit.pair_fun hA hB))

/-- Diagonal scalar matrix `c • 1` (`wm = unary m`, `wc = encodeInt c`). -/
def intMatScaleOneWord (wm wc : Word) : Word :=
  ofFnUnaryWithWord (fun si =>
    ofFnUnaryWithWord (fun sj =>
      if fst (fst sj) == sndWord sj then sndWord (fst sj) else encodeInt 0)
      (fst (fst si)) (pair (sndWord si) (sndWord (fst si))))
    wm (pair wm wc)

theorem intMatScaleOneWord_encodeInt (m : ℕ) (c : ℤ) :
    intMatScaleOneWord (unary m) (encodeInt c) =
      encodeFinMatrix encodeInt (c • (1 : Matrix (Fin m) (Fin m) ℤ)) := by
  unfold intMatScaleOneWord
  rw [ofFnUnaryWithWord_eq]
  conv_rhs => unfold encodeFinMatrix; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro i _
  simp only [fst_pair, sndWord_pair, Function.comp_apply]
  rw [ofFnUnaryWithWord_eq]
  change encodeList id _ = encodeList encodeInt (List.ofFn ((c • (1 : Matrix (Fin m) (Fin m) ℤ)) i))
  conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro j _
  simp only [fst_pair, sndWord_pair, Function.comp_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : (unary i.val == unary j.val) = false :=
      beq_eq_false_iff_ne.mpr fun h => hij (Fin.ext (unary_injective h))
    simp [hne, hij]

theorem polyTime_intMatScaleOne (kit : PolyTimeKit) {fm fc : Word → Word}
    (hm : TMPolyTime fm) (hc : TMPolyTime fc) :
    TMPolyTime (fun w => intMatScaleOneWord (fm w) (fc w)) := by
  have hCol : TMPolyTime (fun sj =>
      if fst (fst sj) == sndWord sj then sndWord (fst sj) else encodeInt 0) := by
    refine tmpoly_congr (fun sj => ?_) (kit.ite (kit.wordEq (kit.comp kit.fst kit.fst) kit.snd)
      (kit.comp kit.snd kit.fst) (kit.const (encodeInt 0)))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have hRow := polyTime_ofFnUnaryWith2 kit hCol (kit.comp kit.fst kit.fst)
    (kit.pair_fun kit.snd (kit.comp kit.snd kit.fst))
  exact polyTime_ofFnUnaryWith2 kit hRow hm (kit.pair_fun hm hc)

private def isValidIntMatWord (wm wM : Word) : Word :=
  if !(isValidUnaryWord wm).isEmpty &&
     !(isValidListWord (fun _ => [true]) wM).isEmpty &&
     (listLengthUnaryWord wM == wm) &&
     !(allTrueUnaryWord (fun s =>
       let row := listGetWord (sndWord s) (fst (fst s))
       if !(isValidListWord isValidIntWord row).isEmpty &&
          (listLengthUnaryWord row == sndWord (fst s))
       then [true] else []) wm (pair wM wm)).isEmpty
  then [true] else []

private theorem polyTime_isValidIntMat (kit : PolyTimeKit) {fm fM : Word → Word}
    (hm : TMPolyTime fm) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => isValidIntMatWord (fm x) (fM x)) := by
  have hRow : TMPolyTime (fun s =>
      let row := listGetWord (sndWord s) (fst (fst s))
      if !(isValidListWord isValidIntWord row).isEmpty &&
         (listLengthUnaryWord row == sndWord (fst s))
      then [true] else []) := by
    have wrow := polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst)
    have hcond := polyTime_and kit (polyTime_isValidList kit (polyTime_isValidInt kit kit.id) wrow)
      (kit.wordEq (polyTime_listLengthUnary kit wrow) (kit.comp kit.snd kit.fst))
    refine tmpoly_congr (fun s => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have hall := polyTime_allTrueUnary kit hRow hm (kit.pair_fun hM hm)
  have hcond := polyTime_and kit (polyTime_isValidUnary kit hm)
    (polyTime_and kit (polyTime_isValidList kit (kit.const [true]) hM)
      (polyTime_and kit (kit.wordEq (polyTime_listLengthUnary kit hM) hm) hall))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidIntMatWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private lemma isValidUnaryWord_iff_exists (w : Word) :
    (!(isValidUnaryWord w).isEmpty) = true ↔ ∃ n : ℕ, w = unary n := by
  rw [isValidUnaryWord_eq_true_iff, Option.isSome_iff_exists]
  exact exists_congr fun n => decodeUnary_eq_some_iff w n

private lemma isValidIntMatWord_iff_exists (wm wM : Word) :
    (!(isValidIntMatWord wm wM).isEmpty) = true ↔
      ∃ (m : ℕ) (M : Matrix (Fin m) (Fin m) ℤ),
        wm = unary m ∧ wM = encodeFinMatrix encodeInt M := by
  unfold isValidIntMatWord
  rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    isValidUnaryWord_iff_exists, isValidListWord_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨m, rfl⟩, ⟨ws, hw, _⟩⟩, hlen⟩, hall⟩
    rw [hw, listLengthUnaryWord_encodeList] at hlen
    have hm_len : ws.length = m := unary_injective hlen
    rw [allTrueUnaryWord_spec] at hall
    have hrow : ∀ i : Fin m, ∃ row : Fin m → ℤ, ws[i.val]'(by omega) = encodeFinVec encodeInt row := by
      intro i
      have hi := hall i
      simp only [fst_pair, sndWord_pair] at hi
      rw [hw, listGetWord_encodeList i.val _ (by simp [hm_len, i.isLt])] at hi
      rw [not_isEmpty_ite_bool, Bool.and_eq_true, isValidListWord_eq_true_iff, beq_iff_eq] at hi
      obtain ⟨⟨wrow, hwrow, hwrow_mem⟩, hrl⟩ := hi
      rw [hwrow, listLengthUnaryWord_encodeList] at hrl
      have hlen_r := unary_injective hrl
      have hdec : ∀ u ∈ wrow, ∃ z : ℤ, u = encodeInt z := fun u hu => by
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((isValidIntWord_eq_true_iff u).mp (hwrow_mem u hu))
        exact ⟨z, (decodeInt_eq_some_iff u z).mp hz⟩
      choose fn hfn using fun j : Fin m => hdec wrow[j.val] (List.getElem_mem (by omega))
      refine ⟨fn, ?_⟩
      rw [hwrow]
      unfold encodeFinVec
      conv_rhs => rw [encodeList_eq_encodeList_id]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp [hlen_r]
      · intro j hj _
        simp only [List.getElem_map, List.getElem_ofFn]
        exact hfn ⟨j, by omega⟩
    choose M hM using hrow
    refine ⟨m, M, rfl, ?_⟩
    rw [hw]
    unfold encodeFinMatrix
    conv_rhs => rw [encodeList_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp [hm_len]
    · intro i hi _
      simp only [List.getElem_map, List.getElem_ofFn]
      exact hM ⟨i, by omega⟩
  · rintro ⟨m, M, rfl, rfl⟩
    refine ⟨⟨⟨⟨m, rfl⟩, ⟨List.map (encodeList encodeInt) (List.ofFn fun i => List.ofFn (M i)),
      by unfold encodeFinMatrix; rw [encodeList_eq_encodeList_id],
      fun _ _ => rfl⟩⟩,
      by unfold encodeFinMatrix; rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, List.length_ofFn]⟩, ?_⟩
    rw [allTrueUnaryWord_spec]
    intro i
    simp only [fst_pair, sndWord_pair]
    have hget_row : listGetWord (unary i.val) (encodeFinMatrix encodeInt M) =
        encodeFinVec encodeInt (M i) := by
      unfold encodeFinMatrix encodeFinVec
      rw [encodeList_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [i.isLt]),
        List.getElem_map, List.getElem_ofFn]
    rw [hget_row]
    change (!(if !(isValidListWord isValidIntWord (encodeFinVec encodeInt (M i))).isEmpty &&
        (listLengthUnaryWord (encodeFinVec encodeInt (M i)) == unary m) then [true] else []).isEmpty) = true
    rw [not_isEmpty_ite_bool, Bool.and_eq_true]
    refine ⟨?_, ?_⟩
    · rw [isValidListWord_eq_true_iff]
      refine ⟨List.map encodeInt (List.ofFn (M i)), ?_, ?_⟩
      · unfold encodeFinVec; rw [encodeList_eq_encodeList_id]
      · intro u hu; simp only [List.mem_map, List.mem_ofFn] at hu
        rcases hu with ⟨z, ⟨j, rfl⟩, rfl⟩
        exact (isValidIntWord_eq_true_iff _).mpr (by simp)
    · unfold encodeFinVec
      rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, List.length_ofFn,
        beq_self_eq_true]

/-- Integer matrix power `M ^ k` for `wk = unary k`, `wm = unary m`, `wM = encodeFinMatrix encodeInt M`. -/
def intMatPowUnaryWord (wm wk wM : Word) : Word :=
  if !(isValidIntMatWord wm wM).isEmpty then
    let init := pair (pair wm wM) (intMatScaleOneWord wm (encodeInt 1))
    let step := fun st : Word =>
      if st.isEmpty then []
      else
        let wm' := fst (fst st)
        let wM' := sndWord (fst st)
        pair (fst st) (intMatMulWord wm' (sndWord st) wM')
    sndWord ((step^[wk.length]) init)
  else []

theorem intMatPowUnaryWord_encodeFinMatrix {m : ℕ} (k : ℕ) (M : Matrix (Fin m) (Fin m) ℤ) :
    intMatPowUnaryWord (unary m) (unary k) (encodeFinMatrix encodeInt M) =
      encodeFinMatrix encodeInt (M ^ k) := by
  unfold intMatPowUnaryWord
  have hv : (!(isValidIntMatWord (unary m) (encodeFinMatrix encodeInt M)).isEmpty) = true :=
    (isValidIntMatWord_iff_exists _ _).mpr ⟨m, M, rfl, rfl⟩
  rw [if_pos hv, length_unary]
  dsimp only
  let step : Word → Word := fun st =>
    if st.isEmpty then []
    else pair (fst st) (intMatMulWord (fst (fst st)) (sndWord st) (sndWord (fst st)))
  have hiter : ∀ t : ℕ,
      (step^[t]) (pair (pair (unary m) (encodeFinMatrix encodeInt M))
        (intMatScaleOneWord (unary m) (encodeInt 1))) =
      pair (pair (unary m) (encodeFinMatrix encodeInt M)) (encodeFinMatrix encodeInt (M ^ t)) := by
    intro t
    induction t with
    | zero => simp [intMatScaleOneWord_encodeInt]
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih]
      dsimp only [step]
      have hne : (pair (pair (unary m) (encodeFinMatrix encodeInt M))
          (encodeFinMatrix encodeInt (M ^ t))).isEmpty = false := by
        cases h : pair (pair (unary m) (encodeFinMatrix encodeInt M))
            (encodeFinMatrix encodeInt (M ^ t)) with
        | nil => exact absurd h (pair_ne_nil _ _)
        | cons _ _ => rfl
      rw [if_neg (by simp [hne]), fst_pair, sndWord_pair, fst_pair, sndWord_pair,
        intMatMulWord_encodeFinMatrix, pow_succ]
  rw [hiter k, sndWord_pair]

theorem polyTime_intMatPowUnary (kit : PolyTimeKit) {fm fk fM : Word → Word}
    (hm : TMPolyTime fm) (hk : TMPolyTime fk) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => intMatPowUnaryWord (fm x) (fk x) (fM x)) := by
  let init : Word → Word := fun x =>
    if !(isValidIntMatWord (fm x) (fM x)).isEmpty then
      pair (pair (fm x) (fM x)) (intMatScaleOneWord (fm x) (encodeInt 1))
    else []
  let step : Word → Word := fun st =>
    if st.isEmpty then []
    else pair (fst st) (intMatMulWord (fst (fst st)) (sndWord st) (sndWord (fst st)))
  have hinit : TMPolyTime init :=
    kit.ite (polyTime_isValidIntMat kit hm hM)
      (kit.pair_fun (kit.pair_fun hm hM) (polyTime_intMatScaleOne kit hm (kit.const (encodeInt 1))))
      (kit.const [])
  have hstep : TMPolyTime step := by
    refine tmpoly_congr (fun st => ?_)
      (kit.ite (kit.comp kit.isEmpty kit.id) (kit.const [])
        (kit.pair_fun kit.fst (polyTime_intMatMul kit (kit.comp kit.fst kit.fst) kit.snd (kit.comp kit.snd kit.fst))))
    simp only [step, not_isEmpty_ite_bool, not_isEmpty_boolWord]
  obtain ⟨cm, km, hbm⟩ := tmpoly_length_bound hm
  obtain ⟨ck, kk, hbk⟩ := tmpoly_length_bound hk
  obtain ⟨cM, kM, hbM⟩ := tmpoly_length_bound hM
  let Bm := fun n => _root_.Complexity.powerBound cm km n
  let Bk := fun n => _root_.Complexity.powerBound ck kk n
  let BM := fun n => _root_.Complexity.powerBound cM kM n
  let Bentry : ℕ → ℕ := fun n => Bk n * (Bm n + BM n) + 2
  let Bmat : ℕ → ℕ := fun n => Bm n * (2 * (Bm n * (2 * Bentry n + 2)) + 2)
  let Btot : ℕ → ℕ := fun n => 2 * (2 * Bm n + 2 * BM n + 4) + 2 * Bmat n + 4
  have hBm : TMPolyBound Bm := polyBound_power cm km
  have hBk : TMPolyBound Bk := polyBound_power ck kk
  have hBM : TMPolyBound BM := polyBound_power cM kM
  have hBentry : TMPolyBound Bentry :=
    polyBound_addConst (polyBound_mul hBk (polyBound_add hBm hBM)) 2
  have hBmat : TMPolyBound Bmat :=
    polyBound_mul hBm (polyBound_addConst (polyBound_constMul 2
      (polyBound_mul hBm (polyBound_addConst (polyBound_constMul 2 hBentry) 2))) 2)
  have hBtot : TMPolyBound Btot :=
    polyBound_addConst (polyBound_add
      (polyBound_constMul 2 (polyBound_addConst (polyBound_add (polyBound_constMul 2 hBm) (polyBound_constMul 2 hBM)) 4))
      (polyBound_constMul 2 hBmat)) 4
  have hloop := kit.boundedLoop hinit hstep (kit.comp kit.unaryLen hk) hBtot (fun x i hi => by
    by_cases hv : (!(isValidIntMatWord (fm x) (fM x)).isEmpty) = true
    · obtain ⟨m, M, hfm, hfM⟩ := (isValidIntMatWord_iff_exists _ _).mp hv
      have hiter : ∀ k : ℕ, (step^[k]) (init x) =
          pair (pair (unary m) (encodeFinMatrix encodeInt M)) (encodeFinMatrix encodeInt (M ^ k)) := by
        intro k
        dsimp only [init]
        rw [if_pos hv, hfm, hfM]
        induction k with
        | zero => simp [intMatScaleOneWord_encodeInt]
        | succ t ih =>
          rw [Function.iterate_succ_apply', ih]
          dsimp only [step]
          have hne : (pair (pair (unary m) (encodeFinMatrix encodeInt M))
              (encodeFinMatrix encodeInt (M ^ t))).isEmpty = false := by
            cases h : pair (pair (unary m) (encodeFinMatrix encodeInt M))
                (encodeFinMatrix encodeInt (M ^ t)) with
            | nil => exact absurd h (pair_ne_nil _ _)
            | cons _ _ => rfl
          rw [if_neg (by simp [hne]), fst_pair, sndWord_pair, fst_pair, sndWord_pair,
            intMatMulWord_encodeFinMatrix, pow_succ]
      rw [hiter i]
      have hm_le : m ≤ Bm x.length := by simpa [Bm, hfm, length_unary] using hbm x
      have hM_len : (encodeFinMatrix encodeInt M).length ≤ BM x.length := by
        simpa [BM, hfM] using hbM x
      have hi_le : i ≤ Bk x.length := hi.trans (hbk x)
      have hM_entry : ∀ a b, (M a b).natAbs ≤ 2 ^ BM x.length := fun a b =>
        (natAbs_le_two_pow_length_encodeInt (M a b)).trans
          (Nat.pow_le_pow_right (by decide) ((AlgebraicOrbits.mem_length_le_encodeFinMatrix M a b).trans hM_len))
      have hpow_bd : ∀ t a b, ((M ^ t) a b).natAbs ≤ 2 ^ (t * (Bm x.length + BM x.length)) := by
        intro t
        induction t with
        | zero =>
          intro a b
          simp only [pow_zero, Matrix.one_apply, zero_mul, pow_zero]
          split_ifs <;> simp
        | succ t iht =>
          intro a b
          rw [pow_succ, Matrix.mul_apply]
          refine (Int.natAbs_sum_le _ _).trans ?_
          have hsum : ∑ c : Fin m, ((M ^ t) a c * M c b).natAbs ≤
              m * (2 ^ (t * (Bm x.length + BM x.length)) * 2 ^ BM x.length) := by
            calc ∑ c : Fin m, ((M ^ t) a c * M c b).natAbs
                ≤ ∑ _c : Fin m, 2 ^ (t * (Bm x.length + BM x.length)) * 2 ^ BM x.length := by
                  refine Finset.sum_le_sum fun c _ => ?_
                  rw [Int.natAbs_mul]; exact Nat.mul_le_mul (iht a c) (hM_entry c b)
              _ = m * (2 ^ (t * (Bm x.length + BM x.length)) * 2 ^ BM x.length) := by simp
          refine hsum.trans ?_
          have hm2 : m ≤ 2 ^ Bm x.length := hm_le.trans Nat.lt_two_pow_self.le
          calc m * (2 ^ (t * (Bm x.length + BM x.length)) * 2 ^ BM x.length)
              ≤ 2 ^ Bm x.length * (2 ^ (t * (Bm x.length + BM x.length)) * 2 ^ BM x.length) :=
                Nat.mul_le_mul_right _ hm2
            _ = 2 ^ ((t + 1) * (Bm x.length + BM x.length)) := by
                rw [← pow_add, ← pow_add]; congr 1; ring
      have hlen_Mi : ∀ a b, (encodeInt ((M ^ i) a b)).length ≤ Bentry x.length := fun a b =>
        Decision.length_encodeInt_le_of_le ((hpow_bd i a b).trans
          (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hi_le)))
      have hmat_len : (encodeFinMatrix encodeInt (M ^ i)).length ≤ Bmat x.length := by
        refine (AlgebraicOrbits.length_encodeFinMatrix_le hlen_Mi).trans ?_
        dsimp only [Bmat]
        exact Nat.mul_le_mul hm_le (Nat.add_le_add_right
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hm_le)) 2)
      simp only [length_pair, length_unary]
      dsimp only [Btot]
      omega
    · have h0 : init x = [] := by dsimp only [init]; rw [if_neg hv]
      have hiter0 : ∀ t, (step^[t]) ([] : Word) = [] := fun t => by
        induction t with
        | zero => rfl
        | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [h0, hiter0]; simp)
  refine tmpoly_congr (fun x => ?_) (kit.comp kit.snd hloop)
  dsimp only [intMatPowUnaryWord]
  by_cases hv : (!(isValidIntMatWord (fm x) (fM x)).isEmpty) = true
  · dsimp only [init, step]
    rw [if_pos hv, if_pos hv]
  · have h0 : init x = [] := by dsimp only [init]; rw [if_neg hv]
    have hiter0 : ∀ t, (step^[t]) ([] : Word) = [] := fun t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl
    rw [if_neg hv, h0, hiter0]; rfl

end IntMatrixWordOps

/-! ## Section 3: Integer Polynomial Additions, Powers, Products & `evalMatVec` -/

section IntPolyExtraWordOps

/-- Polynomial addition `wp + wq` on `encodeIntPoly D_p`. -/
def intPolyAddWord (wDp wp wq : Word) : Word :=
  ofFnUnaryWithWord (fun s =>
    intAddWord (listGetWord (sndWord s) (fst (fst s))) (listGetWord (sndWord s) (sndWord (fst s))))
    (true :: wDp) (pair wp wq)

theorem intPolyAddWord_encodeIntPoly (D_p : ℕ) (p q : ℤ[X]) :
    intPolyAddWord (unary D_p) (Decision.encodeIntPoly D_p p) (Decision.encodeIntPoly D_p q) =
      Decision.encodeIntPoly D_p (p + q) := by
  unfold intPolyAddWord
  rw [show true :: unary D_p = unary (D_p + 1) from rfl, ofFnUnaryWithWord_eq]
  have hp_eq : Decision.encodeIntPoly D_p p =
      encodeList id (List.map (fun k : Fin (D_p + 1) => encodeInt (p.coeff k.val)) (List.finRange (D_p + 1))) := by
    unfold Decision.encodeIntPoly; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]; rfl
  have hq_eq : Decision.encodeIntPoly D_p q =
      encodeList id (List.map (fun k : Fin (D_p + 1) => encodeInt (q.coeff k.val)) (List.finRange (D_p + 1))) := by
    unfold Decision.encodeIntPoly; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]; rfl
  conv_rhs => unfold Decision.encodeIntPoly; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro k _
  simp only [fst_pair, sndWord_pair, Function.comp_apply]
  rw [hp_eq, hq_eq,
    listGetWord_encodeList k.val _ (by simp [k.isLt]),
    listGetWord_encodeList k.val _ (by simp [k.isLt]),
    List.getElem_map, List.getElem_map, List.getElem_finRange, Fin.val_mk,
    intAddWord_encodeInt, Polynomial.coeff_add]
  simp

theorem polyTime_intPolyAdd (kit : PolyTimeKit) {fDp fp fq : Word → Word}
    (hDp : TMPolyTime fDp) (hp : TMPolyTime fp) (hq : TMPolyTime fq) :
    TMPolyTime (fun x => intPolyAddWord (fDp x) (fp x) (fq x)) :=
  polyTime_ofFnUnaryWith2 kit
    (polyTime_intAdd kit (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst))
      (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
    (kit.comp (kit.cons true) hDp) (kit.pair_fun hp hq)

/-- Check `p.Monic` on `wp = encodeIntPoly D_p p` (`p.natDegree ≤ D_p`). -/
def intPolyMonicWord (wp : Word) : Word :=
  if listGetWord (intPolyDegUnaryWord wp) wp == encodeInt 1 then [true] else []

theorem intPolyMonicWord_encodeIntPoly {D_p : ℕ} (p : ℤ[X]) (hp : p.natDegree ≤ D_p) :
    (!(intPolyMonicWord (Decision.encodeIntPoly D_p p)).isEmpty) = true ↔ p.Monic := by
  unfold intPolyMonicWord
  rw [intPolyDegUnaryWord_encodeIntPoly p hp]
  unfold Decision.encodeIntPoly
  rw [encodeList_eq_encodeList_id, listGetWord_encodeList p.natDegree _ (by simp; omega),
    List.getElem_map, List.getElem_ofFn, not_isEmpty_ite_bool, beq_iff_eq]
  change encodeInt p.leadingCoeff = encodeInt 1 ↔ p.Monic
  exact ⟨fun h => encodeInt_injective h, fun h => by rw [h.leadingCoeff]⟩

theorem polyTime_intPolyMonic (kit : PolyTimeKit) {fp : Word → Word} (hp : TMPolyTime fp) :
    TMPolyTime (fun x => intPolyMonicWord (fp x)) := by
  have hcond := kit.wordEq (polyTime_listGet kit (polyTime_intPolyDegUnary kit hp) hp)
    (kit.const (encodeInt 1))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold intPolyMonicWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

/-- Build `X ^ d - 1` as `encodeIntPoly D_p` for `wd = unary d` (`1 ≤ d ≤ D_p`). -/
def intPolyPowXSubOneWord (wDp wd : Word) : Word :=
  ofFnUnaryWithWord (fun s =>
    let wk := sndWord s
    let wd' := fst s
    if wk.isEmpty && wd'.isEmpty then encodeInt 0
    else if wk.isEmpty then encodeInt (-1)
    else if wk == wd' then encodeInt 1
    else encodeInt 0)
    (true :: wDp) wd

theorem intPolyPowXSubOneWord_unary {D_p d : ℕ} (hd1 : 1 ≤ d) (hd : d ≤ D_p) :
    intPolyPowXSubOneWord (unary D_p) (unary d) =
      Decision.encodeIntPoly D_p (Polynomial.X ^ d - 1) := by
  unfold intPolyPowXSubOneWord Decision.encodeIntPoly
  rw [show true :: unary D_p = unary (D_p + 1) from rfl, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id); apply List.map_congr_left; intro k _
  simp only [fst_pair, sndWord_pair, Function.comp_apply, Polynomial.coeff_sub,
    Polynomial.coeff_X_pow, Polynomial.coeff_one]
  have hd_ne : (unary d).isEmpty = false := by
    cases d with
    | zero => omega
    | succ _ => rfl
  cases hk : k.val with
  | zero =>
    cases d with
    | zero => omega
    | succ d' => simp [unary]
  | succ m =>
    have hkne : (unary (m + 1)).isEmpty = false := rfl
    rw [if_neg (by simp [hkne]), if_neg (by simp [hkne])]
    by_cases hmd : m + 1 = d
    · subst hmd; simp
    · have hbeq : (unary (m + 1) == unary d) = false :=
        beq_eq_false_iff_ne.mpr fun h => hmd (unary_injective h)
      simp [hbeq, hmd]

theorem polyTime_intPolyPowXSubOne (kit : PolyTimeKit) {fDp fd : Word → Word}
    (hDp : TMPolyTime fDp) (hd : TMPolyTime fd) :
    TMPolyTime (fun x => intPolyPowXSubOneWord (fDp x) (fd x)) := by
  have hElem : TMPolyTime (fun s =>
      let wk := sndWord s
      let wd' := fst s
      if wk.isEmpty && wd'.isEmpty then encodeInt 0
      else if wk.isEmpty then encodeInt (-1)
      else if wk == wd' then encodeInt 1
      else encodeInt 0) := by
    refine tmpoly_congr (fun s => ?_)
      (kit.ite (polyTime_and kit (kit.comp kit.isEmpty kit.snd) (kit.comp kit.isEmpty kit.fst))
        (kit.const (encodeInt 0))
        (kit.ite (kit.comp kit.isEmpty kit.snd) (kit.const (encodeInt (-1)))
          (kit.ite (kit.wordEq kit.snd kit.fst) (kit.const (encodeInt 1)) (kit.const (encodeInt 0)))))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  exact polyTime_ofFnUnaryWith2 kit hElem (kit.comp (kit.cons true) hDp) hd

private def isValidIntPolyWord (wDp wp : Word) : Word :=
  if !(isValidUnaryWord wDp).isEmpty &&
     !(isValidListWord isValidIntWord wp).isEmpty &&
     (listLengthUnaryWord wp == true :: wDp)
  then [true] else []

private lemma polyTime_isValidIntPoly (kit : PolyTimeKit) {fDp fp : Word → Word}
    (hDp : TMPolyTime fDp) (hp : TMPolyTime fp) :
    TMPolyTime (fun x => isValidIntPolyWord (fDp x) (fp x)) := by
  have hcond := polyTime_and kit (polyTime_isValidUnary kit hDp)
    (polyTime_and kit (polyTime_isValidList kit (polyTime_isValidInt kit kit.id) hp)
      (kit.wordEq (polyTime_listLengthUnary kit hp) (kit.comp (kit.cons true) hDp)))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidIntPolyWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private lemma isValidIntPolyWord_iff (wDp wp : Word) :
    (!(isValidIntPolyWord wDp wp).isEmpty) = true ↔
      ∃ (D_p : ℕ) (p : ℤ[X]), p.natDegree ≤ D_p ∧ wDp = unary D_p ∧ wp = Decision.encodeIntPoly D_p p := by
  unfold isValidIntPolyWord
  rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true,
    isValidUnaryWord_iff_exists, isValidListWord_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨D_p, rfl⟩, ⟨ws, hw, hws⟩⟩, hlen⟩
    rw [hw, listLengthUnaryWord_encodeList] at hlen
    have hws_len : ws.length = D_p + 1 := unary_injective hlen
    have hdec : ∀ u ∈ ws, ∃ z : ℤ, u = encodeInt z := fun u hu => by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((isValidIntWord_eq_true_iff u).mp (hws u hu))
      exact ⟨z, (decodeInt_eq_some_iff u z).mp hz⟩
    choose fn hfn using fun k : Fin (D_p + 1) => hdec ws[k.val] (List.getElem_mem (by omega))
    let p : ℤ[X] := ∑ k : Fin (D_p + 1), Polynomial.C (fn k) * Polynomial.X ^ k.val
    have hp_deg : p.natDegree ≤ D_p := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ => ?_
      exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.isLt)
    have hcoeff : ∀ k : Fin (D_p + 1), p.coeff k.val = fn k := fun k => by
      simp only [p, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; rw [Polynomial.coeff_C_mul_X_pow, if_neg]; exact fun h => hb (Fin.ext h.symm)
      · simp
    refine ⟨D_p, p, hp_deg, rfl, ?_⟩
    rw [hw]
    unfold Decision.encodeIntPoly
    conv_rhs => rw [encodeList_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp [hws_len]
    · intro i hi _
      simp only [List.getElem_map, List.getElem_ofFn]
      rw [hcoeff ⟨i, by omega⟩]
      exact hfn ⟨i, by omega⟩
  · rintro ⟨D_p, p, _, rfl, rfl⟩
    unfold Decision.encodeIntPoly
    refine ⟨⟨⟨D_p, rfl⟩, ⟨List.map encodeInt (List.ofFn fun k : Fin (D_p + 1) => p.coeff k.val),
      by rw [encodeList_eq_encodeList_id], fun u hu => by
        simp only [List.mem_map, List.mem_ofFn] at hu
        rcases hu with ⟨z, ⟨k, rfl⟩, rfl⟩
        exact (isValidIntWord_eq_true_iff _).mpr (by simp)⟩⟩,
      by rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, List.length_ofFn]; rfl⟩

private lemma length_encodeIntPoly_le {D_p B : ℕ} (p : ℤ[X])
    (hp : ∀ k ≤ D_p, (encodeInt (p.coeff k)).length ≤ B) :
    (Decision.encodeIntPoly D_p p).length ≤ (D_p + 1) * (2 * B + 2) := by
  unfold Decision.encodeIntPoly
  have h1 := Decision.length_encodeList_le (enc := encodeInt)
    (xs := List.ofFn fun k : Fin (D_p + 1) => p.coeff k.val) (B := B)
    (fun z hz => by rw [List.mem_ofFn] at hz; rcases hz with ⟨k, rfl⟩; exact hp k.val (Nat.lt_succ_iff.mp k.isLt))
  simpa [List.length_ofFn] using h1

private lemma encodeInt_length_of_mem_encodeIntPoly {D_p : ℕ} (p : ℤ[X]) (k : Fin (D_p + 1)) :
    (encodeInt (p.coeff k.val)).length ≤ (Decision.encodeIntPoly D_p p).length := by
  unfold Decision.encodeIntPoly
  have h1 : ∀ {α : Type} (enc : α → Word) (a : α) (xs : List α), a ∈ xs →
      (enc a).length ≤ (encodeList enc xs).length := by
    intro α enc a xs ha
    induction xs with
    | nil => cases ha
    | cons x xs ih =>
      simp only [List.mem_cons] at ha
      simp only [encodeList_cons, length_pair]
      rcases ha with rfl | hm
      · omega
      · have := ih hm; omega
  exact h1 encodeInt (p.coeff k.val) _ (List.mem_ofFn.mpr ⟨k, rfl⟩)

private lemma unary_add_unary (a b : ℕ) : unary a ++ unary b = unary (a + b) := by
  simp [unary, ← List.replicate_add]

/-- Bounded product of a list of degree-`≤ D_p` polynomials (`intPolyProdListWord wDp wL`).
Exact when all prefix product steps satisfy `deg(acc) + deg(cur) ≤ D_p`. -/
def intPolyProdListWord (wDp wL : Word) : Word :=
  if !(isValidUnaryWord wDp).isEmpty &&
     !(isValidListWord (fun _ => [true]) wL).isEmpty &&
     !(allTrueUnaryWord (fun s =>
       isValidIntPolyWord (fst (fst s)) (listGetWord (sndWord s) (sndWord (fst s))))
       (listLengthUnaryWord wL) (pair wDp wL)).isEmpty then
    let init := pair (pair wDp wL) (pair [] (intPolyConstWord wDp (encodeInt 1)))
    let step := fun st : Word =>
      if st.isEmpty then []
      else
        let wDp' := fst (fst st)
        let wL' := sndWord (fst st)
        let wk := fst (sndWord st)
        let acc := sndWord (sndWord st)
        let cur := listGetWord wk wL'
        if !(unaryLeWord (intPolyDegUnaryWord acc ++ intPolyDegUnaryWord cur) wDp').isEmpty
        then pair (fst st) (pair (true :: wk) (intPolyMulWord wDp' acc cur))
        else []
    let cnt := if !(isValidListWord (fun _ => [true]) wL).isEmpty then listLengthUnaryWord wL else []
    sndWord (sndWord ((step^[cnt.length]) init))
  else []

private lemma isValidIntPolyList_iff_exists (wDp wL : Word) :
    (!(isValidUnaryWord wDp).isEmpty &&
     !(isValidListWord (fun _ => [true]) wL).isEmpty &&
     !(allTrueUnaryWord (fun s =>
       isValidIntPolyWord (fst (fst s)) (listGetWord (sndWord s) (sndWord (fst s))))
       (listLengthUnaryWord wL) (pair wDp wL)).isEmpty) = true ↔
      ∃ (D_p : ℕ) (ps : List ℤ[X]),
        (∀ p ∈ ps, p.natDegree ≤ D_p) ∧ wDp = unary D_p ∧
        wL = encodeList (Decision.encodeIntPoly D_p) ps := by
  rw [Bool.and_eq_true, Bool.and_eq_true, isValidUnaryWord_iff_exists, isValidListWord_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨D_p, rfl⟩, ⟨ws, hw, _⟩⟩, hall⟩
    rw [hw, listLengthUnaryWord_encodeList] at hall
    rw [allTrueUnaryWord_spec] at hall
    have hdec : ∀ k : Fin ws.length, ∃ p : ℤ[X], p.natDegree ≤ D_p ∧
        ws[k.val] = Decision.encodeIntPoly D_p p := fun k => by
      have hk := hall k
      simp only [fst_pair, sndWord_pair] at hk
      rw [listGetWord_encodeList k.val _ (by simp [k.isLt])] at hk
      obtain ⟨D', p, hp, hD, he⟩ := (isValidIntPolyWord_iff _ _).mp hk
      obtain rfl := unary_injective hD
      exact ⟨p, hp, he⟩
    choose fn hfn using hdec
    refine ⟨D_p, List.ofFn fn, fun p hp => ?_, rfl, ?_⟩
    · rw [List.mem_ofFn] at hp; rcases hp with ⟨k, rfl⟩; exact (hfn k).1
    · rw [hw]
      conv_rhs => rw [encodeList_eq_encodeList_id]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro i hi _
        simp only [List.getElem_map, List.getElem_ofFn]
        exact (hfn ⟨i, hi⟩).2
  · rintro ⟨D_p, ps, hdeg, rfl, rfl⟩
    refine ⟨⟨⟨D_p, rfl⟩, ⟨ps.map (Decision.encodeIntPoly D_p),
      by rw [encodeList_eq_encodeList_id], fun _ _ => rfl⟩⟩, ?_⟩
    rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map,
      allTrueUnaryWord_spec]
    intro k
    simp only [fst_pair, sndWord_pair]
    rw [listGetWord_encodeList k.val _ (by simp [k.isLt]), List.getElem_map]
    exact (isValidIntPolyWord_iff _ _).mpr ⟨D_p, ps[k.val], hdeg _ (List.getElem_mem k.isLt), rfl, rfl⟩

theorem intPolyProdListWord_encodeList {D_p : ℕ} (ps : List ℤ[X])
    (hdeg_all : ∀ p ∈ ps, p.natDegree ≤ D_p)
    (hdeg_pfx : ∀ (k : ℕ) (hk : k < ps.length), (ps.take k).prod.natDegree + ps[k].natDegree ≤ D_p) :
    intPolyProdListWord (unary D_p) (encodeList (Decision.encodeIntPoly D_p) ps) =
      Decision.encodeIntPoly D_p ps.prod := by
  unfold intPolyProdListWord
  have hv := (isValidIntPolyList_iff_exists (unary D_p) (encodeList (Decision.encodeIntPoly D_p) ps)).mpr
    ⟨D_p, ps, hdeg_all, rfl, rfl⟩
  rw [if_pos hv]
  dsimp only
  have hvalidL : (!(isValidListWord (fun _ => [true]) (encodeList (Decision.encodeIntPoly D_p) ps)).isEmpty) = true := by
    rw [isValidListWord_eq_true_iff]
    exact ⟨ps.map (Decision.encodeIntPoly D_p), encodeList_eq_encodeList_id _ _, fun _ _ => rfl⟩
  have hlen : (if !(isValidListWord (fun _ => [true]) (encodeList (Decision.encodeIntPoly D_p) ps)).isEmpty then
      listLengthUnaryWord (encodeList (Decision.encodeIntPoly D_p) ps) else []).length = ps.length := by
    rw [if_pos hvalidL, encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, length_unary]
  rw [hlen]
  let step : Word → Word := fun st =>
    if st.isEmpty then []
    else
      let wDp' := fst (fst st)
      let wL' := sndWord (fst st)
      let wk := fst (sndWord st)
      let acc := sndWord (sndWord st)
      let cur := listGetWord wk wL'
      if !(unaryLeWord (intPolyDegUnaryWord acc ++ intPolyDegUnaryWord cur) wDp').isEmpty
      then pair (fst st) (pair (true :: wk) (intPolyMulWord wDp' acc cur))
      else []
  have hiter : ∀ k ≤ ps.length,
      (step^[k]) (pair (pair (unary D_p) (encodeList (Decision.encodeIntPoly D_p) ps))
        (pair [] (intPolyConstWord (unary D_p) (encodeInt 1)))) =
      pair (pair (unary D_p) (encodeList (Decision.encodeIntPoly D_p) ps))
        (pair (unary k) (Decision.encodeIntPoly D_p (ps.take k).prod)) ∧
      (ps.take k).prod.natDegree ≤ D_p := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨?_, by simp⟩
      rw [Function.iterate_zero, id_eq, intPolyConstWord_encodeInt]
      simp [unary]
    | succ k ih =>
      obtain ⟨ih_eq, ih_deg⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', ih_eq]
      dsimp only [step]
      have hne : (pair (pair (unary D_p) (encodeList (Decision.encodeIntPoly D_p) ps))
          (pair (unary k) (Decision.encodeIntPoly D_p (ps.take k).prod))).isEmpty = false := by
        cases h : pair (pair (unary D_p) (encodeList (Decision.encodeIntPoly D_p) ps))
            (pair (unary k) (Decision.encodeIntPoly D_p (ps.take k).prod)) with
        | nil => exact absurd h (pair_ne_nil _ _)
        | cons _ _ => rfl
      rw [if_neg (by simp [hne]), fst_pair, sndWord_pair, fst_pair, sndWord_pair, fst_pair, sndWord_pair]
      have hlt : k < ps.length := by omega
      have hget : listGetWord (unary k) (encodeList (Decision.encodeIntPoly D_p) ps) =
          Decision.encodeIntPoly D_p ps[k] := by
        rw [encodeList_eq_encodeList_id, listGetWord_encodeList k _ (by simp [hlt]), List.getElem_map]
      rw [hget]
      have hpk_deg : ps[k].natDegree ≤ D_p := hdeg_all _ (List.getElem_mem hlt)
      have hsum_deg := hdeg_pfx k hlt
      have hguard : (!(unaryLeWord (intPolyDegUnaryWord (Decision.encodeIntPoly D_p (ps.take k).prod) ++
          intPolyDegUnaryWord (Decision.encodeIntPoly D_p ps[k])) (unary D_p)).isEmpty) = true := by
        rw [intPolyDegUnaryWord_encodeIntPoly _ ih_deg, intPolyDegUnaryWord_encodeIntPoly _ hpk_deg,
          unary_add_unary, unaryLeWord_eq, length_unary, length_unary, not_isEmpty_boolWord, decide_eq_true_eq]
        exact hsum_deg
      have hmul_deg : ((ps.take k).prod * ps[k]).natDegree ≤ D_p :=
        (Polynomial.natDegree_mul_le).trans hsum_deg
      rw [if_pos hguard, intPolyMulWord_encodeIntPoly hmul_deg ih_deg hpk_deg,
        List.take_succ_eq_append_getElem hlt, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
      exact ⟨rfl, hmul_deg⟩
  rw [(hiter ps.length le_rfl).1, sndWord_pair, sndWord_pair, List.take_length]

theorem polyTime_intPolyProdList (kit : PolyTimeKit) {fDp fL : Word → Word}
    (hDp : TMPolyTime fDp) (hL : TMPolyTime fL) :
    TMPolyTime (fun x => intPolyProdListWord (fDp x) (fL x)) := by
  let hcond : Word → Word := fun x =>
    if !(isValidUnaryWord (fDp x)).isEmpty &&
       !(isValidListWord (fun _ => [true]) (fL x)).isEmpty &&
       !(allTrueUnaryWord (fun s =>
         isValidIntPolyWord (fst (fst s)) (listGetWord (sndWord s) (sndWord (fst s))))
         (listLengthUnaryWord (fL x)) (pair (fDp x) (fL x))).isEmpty
    then [true] else []
  have hcond_pt : TMPolyTime hcond := by
    have hall := polyTime_allTrueUnary kit
      (polyTime_isValidIntPoly kit (kit.comp kit.fst kit.fst)
        (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
      (polyTime_listLengthUnary kit hL) (kit.pair_fun hDp hL)
    have hb := polyTime_and kit
      (polyTime_and kit (polyTime_isValidUnary kit hDp) (polyTime_isValidList kit (kit.const [true]) hL))
      hall
    refine tmpoly_congr (fun x => ?_) (kit.ite hb (kit.const [true]) (kit.const []))
    simp only [hcond, not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]
  let init : Word → Word := fun x =>
    if !(hcond x).isEmpty then
      pair (pair (fDp x) (fL x)) (pair [] (intPolyConstWord (fDp x) (encodeInt 1)))
    else []
  let step : Word → Word := fun st =>
    if st.isEmpty then []
    else
      let wDp' := fst (fst st)
      let wL' := sndWord (fst st)
      let wk := fst (sndWord st)
      let acc := sndWord (sndWord st)
      let cur := listGetWord wk wL'
      if !(unaryLeWord (intPolyDegUnaryWord acc ++ intPolyDegUnaryWord cur) wDp').isEmpty
      then pair (fst st) (pair (true :: wk) (intPolyMulWord wDp' acc cur))
      else []
  have hinit : TMPolyTime init :=
    kit.ite hcond_pt
      (kit.pair_fun (kit.pair_fun hDp hL)
        (kit.pair_fun (kit.const []) (polyTime_intPolyConst kit hDp (kit.const (encodeInt 1)))))
      (kit.const [])
  have hstep : TMPolyTime step := by
    have hwDp' := kit.comp kit.fst kit.fst
    have hwL' := kit.comp kit.snd kit.fst
    have hwk := kit.comp kit.fst kit.snd
    have hacc := kit.comp kit.snd kit.snd
    have hcur := polyTime_listGet kit hwk hwL'
    have hguard := polyTime_unaryLe kit
      (kit.append (polyTime_intPolyDegUnary kit hacc) (polyTime_intPolyDegUnary kit hcur))
      hwDp'
    have hbody := kit.ite hguard
      (kit.pair_fun kit.fst
        (kit.pair_fun (kit.comp (kit.cons true) hwk) (polyTime_intPolyMul kit hwDp' hacc hcur)))
      (kit.const [])
    refine tmpoly_congr (fun st => ?_) (kit.ite (kit.comp kit.isEmpty kit.id) (kit.const []) hbody)
    simp only [step, not_isEmpty_ite_bool, not_isEmpty_boolWord]
  let cntWord : Word → Word := fun x =>
    if !(isValidListWord (fun _ => [true]) (fL x)).isEmpty then listLengthUnaryWord (fL x) else []
  let count : Word → ℕ := fun x => (cntWord x).length
  have hcnt : TMPolyTime (fun x => unary (count x)) := by
    have hcw : TMPolyTime cntWord :=
      kit.ite (polyTime_isValidList kit (kit.const [true]) hL) (polyTime_listLengthUnary kit hL) (kit.const [])
    refine tmpoly_congr (fun x => ?_) hcw
    dsimp only [count, cntWord]
    by_cases hv : (!(isValidListWord (fun _ => [true]) (fL x)).isEmpty) = true
    · obtain ⟨ws, hws, _⟩ := (isValidListWord_eq_true_iff _ _).mp hv
      rw [if_pos hv, hws, listLengthUnaryWord_encodeList, length_unary]
    · rw [if_neg hv]; rfl
  obtain ⟨cD, kD, hbD⟩ := tmpoly_length_bound hDp
  obtain ⟨cL, kL, hbL⟩ := tmpoly_length_bound hL
  let BD := fun n => _root_.Complexity.powerBound cD kD n
  let BL := fun n => _root_.Complexity.powerBound cL kL n
  let Bc : ℕ → ℕ := fun n => BL n * (BD n + 1 + BL n) + 2
  let Bpoly : ℕ → ℕ := fun n => (BD n + 1) * (2 * Bc n + 2)
  let Btot : ℕ → ℕ := fun n => 2 * (2 * BD n + 2 * BL n + 4) + 2 * (2 * BL n + 2 * Bpoly n + 4) + 4
  have hBD : TMPolyBound BD := polyBound_power cD kD
  have hBL : TMPolyBound BL := polyBound_power cL kL
  have hBc : TMPolyBound Bc :=
    polyBound_addConst (polyBound_mul hBL (polyBound_add (polyBound_addConst hBD 1) hBL)) 2
  have hBpoly : TMPolyBound Bpoly :=
    polyBound_mul (polyBound_addConst hBD 1) (polyBound_addConst (polyBound_constMul 2 hBc) 2)
  have hBtot : TMPolyBound Btot :=
    polyBound_addConst (polyBound_add
      (polyBound_constMul 2 (polyBound_addConst (polyBound_add (polyBound_constMul 2 hBD) (polyBound_constMul 2 hBL)) 4))
      (polyBound_constMul 2 (polyBound_addConst (polyBound_add (polyBound_constMul 2 hBL) (polyBound_constMul 2 hBpoly)) 4))) 4
  have hloop := kit.boundedLoop hinit hstep hcnt hBtot (fun x i hi => by
    by_cases hv : (!(hcond x).isEmpty) = true
    · have hv' : (!(isValidUnaryWord (fDp x)).isEmpty &&
          !(isValidListWord (fun _ => [true]) (fL x)).isEmpty &&
          !(allTrueUnaryWord (fun s =>
            isValidIntPolyWord (fst (fst s)) (listGetWord (sndWord s) (sndWord (fst s))))
            (listLengthUnaryWord (fL x)) (pair (fDp x) (fL x))).isEmpty) = true := by
        simpa [hcond, not_isEmpty_ite_bool, Bool.and_assoc] using hv
      obtain ⟨D_p, ps, hdeg_all, hfDp, hfL⟩ := (isValidIntPolyList_iff_exists _ _).mp hv'
      have hvalidL : (!(isValidListWord (fun _ => [true]) (fL x)).isEmpty) = true := by
        rw [isValidListWord_eq_true_iff, hfL]
        exact ⟨ps.map (Decision.encodeIntPoly D_p), encodeList_eq_encodeList_id _ _, fun _ _ => rfl⟩
      have hlen_L : count x = ps.length := by
        dsimp only [count, cntWord]
        rw [if_pos hvalidL, hfL, encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList,
          List.length_map, length_unary]
      have hi_ps : i ≤ ps.length := hlen_L ▸ hi
      have hDp_le : D_p ≤ BD x.length := by simpa [BD, hfDp, length_unary] using hbD x
      have hL_len : (encodeList (Decision.encodeIntPoly D_p) ps).length ≤ BL x.length := by
        simpa [BL, hfL] using hbL x
      have hps_le : ps.length ≤ BL x.length := by
        have h1 : ps.length ≤ (encodeList (Decision.encodeIntPoly D_p) ps).length := by
          clear * -
          induction ps with
          | nil => simp
          | cons a ps ih => simp only [encodeList_cons, length_pair, List.length_cons]; omega
        exact h1.trans hL_len
      have hp_coeff : ∀ q ∈ ps, ∀ j : Fin (D_p + 1), (q.coeff j.val).natAbs ≤ 2 ^ BL x.length := by
        intro q hq j
        have hq_len : (Decision.encodeIntPoly D_p q).length ≤ (encodeList (Decision.encodeIntPoly D_p) ps).length := by
          clear * - hq
          induction ps with
          | nil => cases hq
          | cons a ps ih =>
            simp only [List.mem_cons] at hq
            simp only [encodeList_cons, length_pair]
            rcases hq with rfl | hm
            · omega
            · exact (ih hm).trans (Nat.le_add_left _ _)
        exact (natAbs_le_two_pow_length_encodeInt _).trans
          (Nat.pow_le_pow_right (by decide)
            ((encodeInt_length_of_mem_encodeIntPoly q j).trans (hq_len.trans hL_len)))
      have hiter : ∀ t, t ≤ ps.length →
          (step^[t]) (init x) = [] ∨
          ((step^[t]) (init x) =
              pair (pair (unary D_p) (encodeList (Decision.encodeIntPoly D_p) ps))
                (pair (unary t) (Decision.encodeIntPoly D_p (ps.take t).prod)) ∧
            (ps.take t).prod.natDegree ≤ D_p ∧
            ∀ j ≤ D_p, ((ps.take t).prod.coeff j).natAbs ≤ 2 ^ (t * (BD x.length + 1 + BL x.length))) := by
        intro t ht
        induction t with
        | zero =>
          right
          refine ⟨?_, by simp, fun j hj => ?_⟩
          · dsimp only [init]
            rw [if_pos hv, hfDp, hfL, intPolyConstWord_encodeInt]
            simp [unary]
          · simp only [List.take_zero, List.prod_nil, zero_mul, pow_zero, Polynomial.coeff_one]
            split_ifs <;> simp
        | succ t iht =>
          rw [Function.iterate_succ_apply']
          rcases iht (by omega) with hnil | ⟨heq, hdeg_t, hcoeff_t⟩
          · left; rw [hnil]; rfl
          · rw [heq]
            dsimp only [step]
            have hne : (pair (pair (unary D_p) (encodeList (Decision.encodeIntPoly D_p) ps))
                (pair (unary t) (Decision.encodeIntPoly D_p (ps.take t).prod))).isEmpty = false := by
              cases h : pair (pair (unary D_p) (encodeList (Decision.encodeIntPoly D_p) ps))
                  (pair (unary t) (Decision.encodeIntPoly D_p (ps.take t).prod)) with
              | nil => exact absurd h (pair_ne_nil _ _)
              | cons _ _ => rfl
            rw [if_neg (by simp [hne]), fst_pair, sndWord_pair, fst_pair, sndWord_pair, fst_pair, sndWord_pair]
            have hlt : t < ps.length := by omega
            have hget : listGetWord (unary t) (encodeList (Decision.encodeIntPoly D_p) ps) =
                Decision.encodeIntPoly D_p ps[t] := by
              rw [encodeList_eq_encodeList_id, listGetWord_encodeList t _ (by simp [hlt]), List.getElem_map]
            rw [hget]
            by_cases hguard : (!(unaryLeWord (intPolyDegUnaryWord (Decision.encodeIntPoly D_p (ps.take t).prod) ++
                intPolyDegUnaryWord (Decision.encodeIntPoly D_p ps[t])) (unary D_p)).isEmpty) = true
            · right
              have hpt_deg : ps[t].natDegree ≤ D_p := hdeg_all _ (List.getElem_mem hlt)
              have hsum_deg : (ps.take t).prod.natDegree + ps[t].natDegree ≤ D_p := by
                rwa [intPolyDegUnaryWord_encodeIntPoly _ hdeg_t,
                  intPolyDegUnaryWord_encodeIntPoly _ hpt_deg, unary_add_unary,
                  unaryLeWord_eq, length_unary, length_unary, not_isEmpty_boolWord, decide_eq_true_eq] at hguard
              have hmul_deg : ((ps.take t).prod * ps[t]).natDegree ≤ D_p :=
                (Polynomial.natDegree_mul_le).trans hsum_deg
              refine ⟨?_, ?_, ?_⟩
              · rw [if_pos hguard, intPolyMulWord_encodeIntPoly hmul_deg hdeg_t hpt_deg,
                  List.take_succ_eq_append_getElem hlt, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
                rfl
              · rw [List.take_succ_eq_append_getElem hlt, List.prod_append, List.prod_cons, List.prod_nil, mul_one]
                exact hmul_deg
              · intro j hj
                rw [List.take_succ_eq_append_getElem hlt, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
                  Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                    (fun a b => (ps.take t).prod.coeff a * ps[t].coeff b)]
                refine (Int.natAbs_sum_le _ _).trans ?_
                have hsum : ∑ a ∈ Finset.range (j + 1),
                    ((ps.take t).prod.coeff a * ps[t].coeff (j - a)).natAbs ≤
                    (j + 1) * (2 ^ (t * (BD x.length + 1 + BL x.length)) * 2 ^ BL x.length) := by
                  calc ∑ a ∈ Finset.range (j + 1),
                          ((ps.take t).prod.coeff a * ps[t].coeff (j - a)).natAbs
                      ≤ ∑ _a ∈ Finset.range (j + 1),
                          2 ^ (t * (BD x.length + 1 + BL x.length)) * 2 ^ BL x.length := by
                        refine Finset.sum_le_sum fun a ha => ?_
                        have ha_le : a ≤ D_p := (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)).trans hj
                        rw [Int.natAbs_mul]
                        exact Nat.mul_le_mul (hcoeff_t a ha_le)
                          (hp_coeff _ (List.getElem_mem hlt) ⟨j - a, by omega⟩)
                    _ = (j + 1) * (2 ^ (t * (BD x.length + 1 + BL x.length)) * 2 ^ BL x.length) := by simp
                refine hsum.trans ?_
                have hj1 : j + 1 ≤ 2 ^ (BD x.length + 1) :=
                  (Nat.add_le_add_right (hj.trans hDp_le) 1).trans Nat.lt_two_pow_self.le
                calc (j + 1) * (2 ^ (t * (BD x.length + 1 + BL x.length)) * 2 ^ BL x.length)
                    ≤ 2 ^ (BD x.length + 1) * (2 ^ (t * (BD x.length + 1 + BL x.length)) * 2 ^ BL x.length) :=
                      Nat.mul_le_mul_right _ hj1
                  _ = 2 ^ ((t + 1) * (BD x.length + 1 + BL x.length)) := by
                      rw [← pow_add, ← pow_add]; congr 1; ring
            · left; rw [if_neg hguard]
      rcases hiter i hi_ps with hnil | ⟨heq, _, hcoeff_i⟩
      · rw [hnil]; simp
      · rw [heq]
        have hlen_acc : (Decision.encodeIntPoly D_p (ps.take i).prod).length ≤ Bpoly x.length := by
          refine (length_encodeIntPoly_le _ (fun j hj =>
            Decision.length_encodeInt_le_of_le ((hcoeff_i j hj).trans
              (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (hi_ps.trans hps_le)))))).trans ?_
          dsimp only [Bpoly]
          exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hDp_le 1)
        have hi_B : i ≤ BL x.length := hi_ps.trans hps_le
        simp only [length_pair, length_unary]
        dsimp only [Btot]
        omega
    · have h0 : init x = [] := by dsimp only [init]; rw [if_neg hv]
      have hiter0 : ∀ t, (step^[t]) ([] : Word) = [] := fun t => by
        induction t with
        | zero => rfl
        | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl
      rw [h0, hiter0]; simp)
  refine tmpoly_congr (fun x => ?_) (kit.comp kit.snd (kit.comp kit.snd hloop))
  dsimp only [intPolyProdListWord]
  by_cases hv : (!(hcond x).isEmpty) = true
  · have hv' : (!(isValidUnaryWord (fDp x)).isEmpty &&
        !(isValidListWord (fun _ => [true]) (fL x)).isEmpty &&
        !(allTrueUnaryWord (fun s =>
          isValidIntPolyWord (fst (fst s)) (listGetWord (sndWord s) (sndWord (fst s))))
          (listLengthUnaryWord (fL x)) (pair (fDp x) (fL x))).isEmpty) = true := by
      simpa [hcond, not_isEmpty_ite_bool, Bool.and_assoc] using hv
    dsimp only [init, step, count, cntWord]
    rw [if_pos hv', if_pos hv]
  · have hv' : (!(isValidUnaryWord (fDp x)).isEmpty &&
        !(isValidListWord (fun _ => [true]) (fL x)).isEmpty &&
        !(allTrueUnaryWord (fun s =>
          isValidIntPolyWord (fst (fst s)) (listGetWord (sndWord s) (sndWord (fst s))))
          (listLengthUnaryWord (fL x)) (pair (fDp x) (fL x))).isEmpty) = false := by
      by_contra hne
      have ht : (!(hcond x).isEmpty) = true := by
        simpa [hcond, not_isEmpty_ite_bool, Bool.and_assoc] using Bool.eq_true_of_not_eq_false hne
      exact hv ht
    have h0 : init x = [] := by dsimp only [init]; rw [if_neg hv]
    have hiter0 : ∀ t, (step^[t]) ([] : Word) = [] := fun t => by
      induction t with
      | zero => rfl
      | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl
    rw [if_neg (by simp [hv']), h0, hiter0]; rfl

/-- Polynomial power `wp ^ wk` (`wk = unary k`) via `intPolyProdListWord`. -/
def intPolyPowUnaryWord (wDp wk wp : Word) : Word :=
  intPolyProdListWord wDp (ofFnUnaryWithWord fst wk wp)

theorem intPolyPowUnaryWord_encodeIntPoly {D_p : ℕ} (k : ℕ) (p : ℤ[X])
    (hp : p.natDegree ≤ D_p) (hk_deg : k * p.natDegree ≤ D_p) :
    intPolyPowUnaryWord (unary D_p) (unary k) (Decision.encodeIntPoly D_p p) =
      Decision.encodeIntPoly D_p (p ^ k) := by
  unfold intPolyPowUnaryWord
  rw [ofFnUnaryWithWord_eq]
  have hrep : encodeList id ((List.finRange k).map fun s : Fin k =>
        fst (pair (Decision.encodeIntPoly D_p p) (unary s.val))) =
      encodeList (Decision.encodeIntPoly D_p) (List.replicate k p) := by
    conv_rhs => rw [encodeList_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem <;> simp
  rw [hrep, intPolyProdListWord_encodeList (List.replicate k p)
    (fun q hq => by rw [(List.mem_replicate.mp hq).2]; exact hp)
    (fun m hm => by
      simp only [List.length_replicate] at hm
      simp only [List.getElem_replicate, List.take_replicate, List.prod_replicate, min_eq_left hm.le]
      refine (Nat.add_le_add_right Polynomial.natDegree_pow_le _).trans ?_
      nlinarith),
    List.prod_replicate]

theorem polyTime_intPolyPowUnary (kit : PolyTimeKit) {fDp fk fp : Word → Word}
    (hDp : TMPolyTime fDp) (hk : TMPolyTime fk) (hp : TMPolyTime fp) :
    TMPolyTime (fun x => intPolyPowUnaryWord (fDp x) (fk x) (fp x)) :=
  polyTime_intPolyProdList kit hDp (polyTime_ofFnUnaryWith2 kit kit.fst hk hp)

end IntPolyExtraWordOps
