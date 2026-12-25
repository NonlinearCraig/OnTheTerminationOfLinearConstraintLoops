import SLC.Unconditional.P65OrbitMath
import SLC.Unconditional.P65TightOrbitWord

/-! # Unconditional `PSPACE` Verifiers: Orbit Context Codec & Helpers (`P65OrbitLoopA`)

Part A of `P65OrbitLoop`:
1. `isValidIntPolyWord`, `intLastNonnegWord`, `savitchExistsWordPath_binaryLoop`.
2. Canonical 15-field `encodeOrbitValidCtx` validator, derived context operators,
   `ctxHeaderCheckWord`, and `ctxVertLen`.
-/

noncomputable section

namespace SLC.Unconditional.P65OrbitLoop

open Matrix Polynomial Finset
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Labels SLC.Concise.GuardOrbit SLC.Concise.Differences SLC.Concise.PeriodicComplete
open SLC.Concise.BranchingComplete (matrixWidthPoly boxWidthPoly)
open SLC.Unconditional SLC.Unconditional.Arith SLC.Unconditional.VerifiersB
open SLC.Unconditional.P65OrbitMath SLC.Unconditional.P65TightOrbitWord

/-! ## Section 1: Small Helpers (`isValidIntPolyWord`, `intLastNonnegWord`, `savitchExistsWordPath_binaryLoop`) -/

section SmallHelpers

lemma polyTime_or (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => boolWord (!(fa x).isEmpty || !(fb x).isEmpty)) := by
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (polyTime_not kit (kit.comp kit.isEmpty ha)) (kit.const [true])
      (kit.ite (polyTime_not kit (kit.comp kit.isEmpty hb)) (kit.const [true]) (kit.const [])))
  cases (fa x).isEmpty <;> cases (fb x).isEmpty <;> rfl

/-- Validate `wp = Decision.encodeIntPoly D_p p` relative to `wDp = unary D_p`. -/
def isValidIntPolyWord (wDp wp : Word) : Word :=
  if !(isValidUnaryWord wDp).isEmpty &&
     !(isValidListWord isValidIntWord wp).isEmpty &&
     (listLengthUnaryWord wp == true :: wDp)
  then [true] else []

theorem polyTime_isValidIntPoly (kit : PolyTimeKit) {fDp fp : Word → Word}
    (hDp : TMPolyTime fDp) (hp : TMPolyTime fp) :
    TMPolyTime (fun x => isValidIntPolyWord (fDp x) (fp x)) := by
  have hcond := polyTime_and kit (polyTime_isValidUnary kit hDp)
    (polyTime_and kit (polyTime_isValidList kit (polyTime_isValidInt kit kit.id) hp)
      (kit.wordEq (polyTime_listLengthUnary kit hp) (kit.comp (kit.cons true) hDp)))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidIntPolyWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

lemma isValidIntPolyWord_encode (D_p : ℕ) (p : ℤ[X]) :
    (!(isValidIntPolyWord (unary D_p) (Decision.encodeIntPoly D_p p)).isEmpty) = true := by
  unfold isValidIntPolyWord Decision.encodeIntPoly
  rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true,
    isValidUnaryWord_iff_ex, isValidListWord_eq_true_iff, beq_iff_eq]
  refine ⟨⟨⟨D_p, rfl⟩, ⟨List.map encodeInt (List.ofFn fun k : Fin (D_p + 1) => p.coeff k.val),
    by rw [encodeList_eq_encodeList_id], fun u hu => by
      simp only [List.mem_map, List.mem_ofFn] at hu
      rcases hu with ⟨z, ⟨k, rfl⟩, rfl⟩
      exact (isValidIntWord_eq_true_iff _).mpr (by simp)⟩⟩,
    by rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, List.length_ofFn]; rfl⟩

theorem isValidIntPolyWord_iff (wDp wp : Word) :
    (!(isValidIntPolyWord wDp wp).isEmpty) = true ↔
      ∃ (D_p : ℕ) (p : ℤ[X]), p.natDegree ≤ D_p ∧ wDp = unary D_p ∧ wp = Decision.encodeIntPoly D_p p := by
  unfold isValidIntPolyWord
  rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true,
    isValidUnaryWord_iff_ex, isValidListWord_eq_true_iff, beq_iff_eq]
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
    have h := isValidIntPolyWord_encode D_p p
    unfold isValidIntPolyWord Decision.encodeIntPoly at h
    rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true,
      isValidUnaryWord_iff_ex, isValidListWord_eq_true_iff, beq_iff_eq] at h
    exact h

lemma binomAltSumWord_encodeList_le {k : ℕ} (rs : List ℤ) (hk : k + 1 ≤ rs.length) :
    binomAltSumWord (unary k) (encodeList encodeInt rs) =
      encodeInt (∑ m ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - m) * (k.choose m : ℤ) * rs.getD m 0) := by
  unfold binomAltSumWord
  dsimp only
  rw [pascalRowWord_unary, show true :: unary k = unary (k + 1) from rfl, ofFnUnaryWithWord_eq]
  have hlist : encodeList id ((List.finRange (k + 1)).map fun s : Fin (k + 1) =>
      (fun p =>
        let wm := sndWord p
        let wn' := fst (fst p)
        let wPas' := fst (sndWord (fst p))
        let wrs' := sndWord (sndWord (fst p))
        let wdiff := unarySubWord wn' wm
        let wsign := intPowWord wdiff (encodeInt (-1))
        let wbin := intOfNatWord (listGetWord wm wPas')
        let wrm := listGetWord wm wrs'
        intMulWord (intMulWord wsign wbin) wrm)
      (pair (pair (unary k) (pair (encodeList encodeNat (List.ofFn fun j : Fin (k + 1) => k.choose j.val))
        (encodeList encodeInt rs))) (unary s.val))) =
      encodeList encodeInt (List.ofFn fun m : Fin (k + 1) =>
        (-1 : ℤ) ^ (k - m.val) * (k.choose m.val : ℤ) * rs.getD m.val 0) := by
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro m _
    simp only [fst_pair, sndWord_pair, Function.comp_apply, unarySubWord_unary, intPowWord_encodeInt]
    have hbin : listGetWord (unary m.val)
        (encodeList encodeNat (List.ofFn fun j : Fin (k + 1) => k.choose j.val)) =
        encodeNat (k.choose m.val) := by
      rw [encodeList_eq_encodeList_id, listGetWord_encodeList m.val _ (by simp [m.isLt]),
        List.getElem_map, List.getElem_ofFn]
    have hrm : listGetWord (unary m.val) (encodeList encodeInt rs) = encodeInt (rs.getD m.val 0) := by
      rw [encodeList_eq_encodeList_id, listGetWord_encodeList m.val _ (by simp; omega),
        List.getElem_map, List.getD_eq_getElem _ _ (by omega)]
    rw [hbin, intOfNatWord_encodeNat, hrm, intMulWord_encodeInt, intMulWord_encodeInt]
  rw [hlist, intListSumWord_encodeList, List.sum_ofFn]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun m => (-1 : ℤ) ^ (k - m) * (k.choose m : ℤ) * rs.getD m 0) (k + 1)

/-- Check `intLastNonneg n f` on `wn = unary n`, `wrs = encodeList encodeInt rs` (`rs.length = n + 1`). -/
def intLastNonnegWord (wn wrs : Word) : Word :=
  let wdiffs := ofFnUnaryWithWord (fun s => binomAltSumWord (sndWord s) (fst s)) (true :: wn) wrs
  let allZero := allTrueUnaryWord (fun s =>
    intEqWord (listGetWord (sndWord s) (fst s)) (encodeInt 0)) (true :: wn) wdiffs
  let notHasPosLead := allTrueUnaryWord (fun s =>
    let wk := sndWord s
    let wn' := fst (fst s)
    let wd' := sndWord (fst s)
    let dk := listGetWord wk wd'
    let restZero := allTrueUnaryWord (fun sm =>
      let wm := sndWord sm
      let wk' := fst (fst sm)
      let wd'' := sndWord (fst sm)
      if !(unaryLtWord wk' wm).isEmpty then intEqWord (listGetWord wm wd'') (encodeInt 0) else [true])
      (true :: wn') (pair wk wd')
    if !(intLtWord (encodeInt 0) dk).isEmpty && !(restZero).isEmpty then [] else [true])
    (true :: wn) (pair wn wdiffs)
  if !(allZero).isEmpty || (notHasPosLead).isEmpty then [true] else []

theorem intLastNonnegWord_spec {n : ℕ} (rs : List ℤ) (hlen : rs.length = n + 1) :
    (!(intLastNonnegWord (unary n) (encodeList encodeInt rs)).isEmpty) = true ↔
      intLastNonneg n (fun m => rs.getD m 0) := by
  let f : ℕ → ℤ := fun m => rs.getD m 0
  let diffs : List ℤ := List.ofFn fun k : Fin (n + 1) => intForwardDiff f k.val
  have hdiffs : ofFnUnaryWithWord (fun s => binomAltSumWord (sndWord s) (fst s))
      (true :: unary n) (encodeList encodeInt rs) = encodeList encodeInt diffs := by
    rw [show true :: unary n = unary (n + 1) from rfl, ofFnUnaryWithWord_eq]
    dsimp only [diffs]
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro k _
    simp only [fst_pair, sndWord_pair, Function.comp_apply]
    rw [binomAltSumWord_encodeList_le rs (by omega)]
    rfl
  have hgetD : ∀ k : Fin (n + 1),
      listGetWord (unary k.val) (encodeList encodeInt diffs) = encodeInt (intForwardDiff f k.val) := fun k => by
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList k.val _ (by simp [diffs, k.isLt]),
      List.getElem_map, List.getElem_ofFn]
  have hallZero : (!(allTrueUnaryWord (fun s =>
      intEqWord (listGetWord (sndWord s) (fst s)) (encodeInt 0))
      (true :: unary n) (encodeList encodeInt diffs)).isEmpty) = true ↔
      ∀ k ≤ n, intForwardDiff f k = 0 := by
    rw [show true :: unary n = unary (n + 1) from rfl, allTrueUnaryWord_spec]
    constructor
    · intro h k hk
      have hk' := h ⟨k, Nat.lt_succ_of_le hk⟩
      simp only [fst_pair, sndWord_pair] at hk'
      rw [hgetD ⟨k, Nat.lt_succ_of_le hk⟩, intEqWord_encodeInt, not_isEmpty_boolWord,
        decide_eq_true_eq] at hk'
      exact hk'
    · intro h k
      simp only [fst_pair, sndWord_pair]
      rw [hgetD k, intEqWord_encodeInt, not_isEmpty_boolWord, decide_eq_true_eq]
      exact h k.val (Nat.lt_succ_iff.mp k.isLt)
  have hnotPos : (allTrueUnaryWord (fun s =>
      let wk := sndWord s
      let wn' := fst (fst s)
      let wd' := sndWord (fst s)
      let dk := listGetWord wk wd'
      let restZero := allTrueUnaryWord (fun sm =>
        let wm := sndWord sm
        let wk' := fst (fst sm)
        let wd'' := sndWord (fst sm)
        if !(unaryLtWord wk' wm).isEmpty then intEqWord (listGetWord wm wd'') (encodeInt 0) else [true])
        (true :: wn') (pair wk wd')
      if !(intLtWord (encodeInt 0) dk).isEmpty && !(restZero).isEmpty then [] else [true])
      (true :: unary n) (pair (unary n) (encodeList encodeInt diffs))).isEmpty = true ↔
      ∃ k ≤ n, 0 < intForwardDiff f k ∧ ∀ m, k < m → m ≤ n → intForwardDiff f m = 0 := by
    have hall : (!(allTrueUnaryWord (fun s =>
        let wk := sndWord s; let wn' := fst (fst s); let wd' := sndWord (fst s)
        let dk := listGetWord wk wd'
        let restZero := allTrueUnaryWord (fun sm =>
          let wm := sndWord sm; let wk' := fst (fst sm); let wd'' := sndWord (fst sm)
          if !(unaryLtWord wk' wm).isEmpty then intEqWord (listGetWord wm wd'') (encodeInt 0) else [true])
          (true :: wn') (pair wk wd')
        if !(intLtWord (encodeInt 0) dk).isEmpty && !(restZero).isEmpty then [] else [true])
        (true :: unary n) (pair (unary n) (encodeList encodeInt diffs))).isEmpty) = true ↔
        ∀ k : Fin (n + 1), ¬ (0 < intForwardDiff f k.val ∧
          ∀ m : Fin (n + 1), k.val < m.val → intForwardDiff f m.val = 0) := by
      rw [show true :: unary n = unary (n + 1) from rfl, allTrueUnaryWord_spec]
      refine forall_congr' fun k => ?_
      simp only [fst_pair, sndWord_pair]
      have hrest : (!(allTrueUnaryWord (fun sm =>
          if !(unaryLtWord (fst (fst sm)) (sndWord sm)).isEmpty then
            intEqWord (listGetWord (sndWord sm) (sndWord (fst sm))) (encodeInt 0)
          else [true]) (true :: unary n) (pair (unary k.val) (encodeList encodeInt diffs))).isEmpty) = true ↔
          ∀ m : Fin (n + 1), k.val < m.val → intForwardDiff f m.val = 0 := by
        rw [show true :: unary n = unary (n + 1) from rfl, allTrueUnaryWord_spec]
        refine forall_congr' fun m => ?_
        simp only [fst_pair, sndWord_pair, unaryLtWord_eq, length_unary, not_isEmpty_boolWord]
        by_cases hm : k.val < m.val
        · simp [hm, hgetD m, intEqWord_encodeInt]
        · simp [hm]
      rw [hgetD k, intLtWord_encodeInt, not_isEmpty_boolWord]
      have hnot_ite : ∀ b : Bool, (!(if b = true then ([] : Word) else [true]).isEmpty) = true ↔ b ≠ true := by
        intro b; cases b <;> simp
      rw [hnot_ite, ne_eq, Bool.and_eq_true, decide_eq_true_eq, hrest]
    have hnot_empty : ∀ w : Word, w.isEmpty = true ↔ ¬ ((!w.isEmpty) = true) := fun w => by
      cases w.isEmpty <;> simp
    rw [hnot_empty, not_congr hall]
    push Not
    constructor
    · rintro ⟨k, hpos, hrest⟩
      exact ⟨k.val, Nat.lt_succ_iff.mp k.isLt, hpos, fun m hm1 hm2 =>
        hrest ⟨m, Nat.lt_succ_of_le hm2⟩ hm1⟩
    · rintro ⟨k, hk, hpos, hrest⟩
      exact ⟨⟨k, Nat.lt_succ_of_le hk⟩, hpos, fun m hm =>
        hrest m.val hm (Nat.lt_succ_iff.mp m.isLt)⟩
  unfold intLastNonnegWord
  dsimp only
  rw [hdiffs, not_isEmpty_ite_bool, Bool.or_eq_true, hallZero, hnotPos]
  rfl

theorem polyTime_intLastNonneg (kit : PolyTimeKit) {fn frs : Word → Word}
    (hn : TMPolyTime fn) (hrs : TMPolyTime frs) :
    TMPolyTime (fun x => intLastNonnegWord (fn x) (frs x)) := by
  have hwdiffs := polyTime_ofFnUnaryWith2 kit
    (polyTime_binomAltSum kit kit.snd kit.fst) (kit.comp (kit.cons true) hn) hrs
  have hallZero := polyTime_allTrueUnary kit
    (polyTime_intEq kit (polyTime_listGet kit kit.snd kit.fst) (kit.const (encodeInt 0)))
    (kit.comp (kit.cons true) hn) hwdiffs
  have hRestElem : TMPolyTime (fun sm =>
      let wm := sndWord sm
      let wk' := fst (fst sm)
      let wd'' := sndWord (fst sm)
      if !(unaryLtWord wk' wm).isEmpty then intEqWord (listGetWord wm wd'') (encodeInt 0) else [true]) :=
    kit.ite (polyTime_unaryLt kit (kit.comp kit.fst kit.fst) kit.snd)
      (polyTime_intEq kit (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)) (kit.const (encodeInt 0)))
      (kit.const [true])
  have hPosElem : TMPolyTime (fun s =>
      let wk := sndWord s
      let wn' := fst (fst s)
      let wd' := sndWord (fst s)
      let dk := listGetWord wk wd'
      let restZero := allTrueUnaryWord (fun sm =>
        let wm := sndWord sm; let wk' := fst (fst sm); let wd'' := sndWord (fst sm)
        if !(unaryLtWord wk' wm).isEmpty then intEqWord (listGetWord wm wd'') (encodeInt 0) else [true])
        (true :: wn') (pair wk wd')
      if !(intLtWord (encodeInt 0) dk).isEmpty && !(restZero).isEmpty then [] else [true]) := by
    have hwk := kit.snd
    have hwn' := kit.comp kit.fst kit.fst
    have hwd' := kit.comp kit.snd kit.fst
    have hdk := polyTime_listGet kit hwk hwd'
    have hrest := polyTime_allTrueUnary kit hRestElem (kit.comp (kit.cons true) hwn') (kit.pair_fun hwk hwd')
    refine tmpoly_congr (fun s => ?_)
      (kit.ite (polyTime_and kit (polyTime_intLt kit (kit.const (encodeInt 0)) hdk) hrest)
        (kit.const []) (kit.const [true]))
    dsimp only
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have hnotPos := polyTime_allTrueUnary kit hPosElem (kit.comp (kit.cons true) hn)
    (kit.pair_fun hn hwdiffs)
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (polyTime_or kit hallZero (kit.comp kit.isEmpty hnotPos)) (kit.const [true]) (kit.const []))
  unfold intLastNonnegWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.not_not]

/-- Encode a word `w` as a positive natural number `bitsToNat (w ++ [true])`. -/
def wordToPosNat (w : Word) : ℕ :=
  bitsToNat (w ++ [true])

/-- Decode a positive natural number's `encodeNat` back to `Word`. -/
def posNatToWord (u : ℕ) : Word :=
  (encodeNat u).reverse.tail.reverse

lemma one_le_wordToPosNat (w : Word) : 1 ≤ wordToPosNat w := by
  unfold wordToPosNat
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [List.cons_append, bitsToNat]
    cases b <;> (simp; try omega)

lemma wordToPosNat_lt_two_pow (w : Word) : wordToPosNat w < 2 ^ (w.length + 1) := by
  unfold wordToPosNat
  simpa [List.length_append] using bitsToNat_lt_two_pow (w ++ [true])

lemma encodeNat_wordToPosNat (w : Word) : encodeNat (wordToPosNat w) = w ++ [true] :=
  encodeNat_of_snoc_true w

lemma posNatToWord_wordToPosNat (w : Word) : posNatToWord (wordToPosNat w) = w := by
  unfold posNatToWord
  rw [encodeNat_wordToPosNat]
  simp

private lemma encodeNat_eq_snoc_true_of_pos {u : ℕ} (hu : 0 < u) :
    ∃ w : Word, w.length = u.log2 ∧ encodeNat u = w ++ [true] := by
  have hge : 2 ^ u.log2 ≤ u := (Nat.le_log2 hu.ne').mp le_rfl
  have hlt : u < 2 ^ (u.log2 + 1) := lt_two_pow_log2_succ u
  suffices h : ∀ k m : ℕ, 2 ^ k ≤ m → m < 2 ^ (k + 1) →
      ∃ w : Word, w.length = k ∧ natToBits (k + 1) m = w ++ [true] from
    h u.log2 u hge hlt
  intro k
  induction k with
  | zero =>
    intro m hm1 hm2
    have hm : m = 1 := by simp at hm1 hm2; omega
    subst hm
    exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    intro m hm1 hm2
    rw [pow_succ'] at hm1 hm2
    obtain ⟨w, hwlen, hweq⟩ := ih (m / 2) (by omega) (by omega)
    refine ⟨decide (m % 2 = 1) :: w, by simp [hwlen], ?_⟩
    rw [natToBits, hweq]
    rfl

lemma wordToPosNat_posNatToWord {u : ℕ} (hu : 0 < u) :
    wordToPosNat (posNatToWord u) = u := by
  obtain ⟨w, _, hw⟩ := encodeNat_eq_snoc_true_of_pos hu
  have hpos : posNatToWord u = w := by
    unfold posNatToWord
    rw [hw]
    simp
  rw [hpos]
  apply encodeNat_injective
  rw [encodeNat_wordToPosNat, ← hw]

lemma length_posNatToWord_le {u B : ℕ} (hu : 0 < u) (hlt : u < 2 ^ (B + 1)) :
    (posNatToWord u).length ≤ B := by
  obtain ⟨w, hwlen, hw⟩ := encodeNat_eq_snoc_true_of_pos hu
  have hpos : posNatToWord u = w := by
    unfold posNatToWord
    rw [hw]
    simp
  rw [hpos, hwlen]
  exact Nat.lt_succ_iff.mp (log2_lt_of_lt_two_pow hu hlt)

/-- Word-vertex Savitch reachability wrapper around `VerifiersB.savitchExistsPath_binaryLoop`. -/
theorem savitchExistsWordPath_binaryLoop
    (vertLen targetLen : Word → ℕ)
    (startW goalW : Word → Word → Prop)
    (edgeW : Word → Word → Word → Prop)
    (isStartW isGoalW isEdgeW : Word → Word)
    (hvl_pt : TMPolyTime (fun x => unary (vertLen x)))
    (htl_pt : TMPolyTime (fun x => Decision.encodeNat (targetLen x)))
    (hstart_pt : TMPolyTime isStartW)
    (hgoal_pt : TMPolyTime isGoalW)
    (hedge_pt : TMPolyTime isEdgeW)
    (htl_pos : ∀ x, 1 ≤ targetLen x)
    (hstart_spec : ∀ x w, w.length ≤ vertLen x →
      (!(isStartW (pair x w)).isEmpty = true ↔ startW x w))
    (hgoal_spec : ∀ x w, w.length ≤ vertLen x →
      (!(isGoalW (pair x w)).isEmpty = true ↔ goalW x w))
    (hedge_spec : ∀ x u v, u.length ≤ vertLen x → v.length ≤ vertLen x →
      (!(isEdgeW (pair x (pair u v))).isEmpty = true ↔ edgeW x u v)) :
    VerifiersB.HasBinaryLoop
      (fun x => ∃ z : ℕ → Word,
        (∀ t ≤ targetLen x, (z t).length ≤ vertLen x) ∧
        startW x (z 0) ∧ goalW x (z (targetLen x)) ∧
        ∀ t < targetLen x, edgeW x (z t) (z (t + 1))) := by
  let kit := RegDSL.regDSL_kit
  let vertBits : Word → ℕ := fun x => vertLen x + 1
  let startP : Word → ℕ → Prop := fun x u => 0 < u ∧ startW x (posNatToWord u)
  let goalP : Word → ℕ → Prop := fun x u => 0 < u ∧ goalW x (posNatToWord u)
  let edgeP : Word → ℕ → ℕ → Prop := fun x u v =>
    0 < u ∧ 0 < v ∧ edgeW x (posNatToWord u) (posNatToWord v)
  let decWordFn : Word → Word := fun wu => wu.reverse.tail.reverse
  have hdec_pt : TMPolyTime decWordFn :=
    kit.comp kit.reverse (kit.comp kit.tail kit.reverse)
  let isStartWord : Word → Word := fun p =>
    if !(sndWord p == [false]) then isStartW (pair (fst p) (decWordFn (sndWord p))) else []
  let isGoalWord : Word → Word := fun p =>
    if !(sndWord p == [false]) then isGoalW (pair (fst p) (decWordFn (sndWord p))) else []
  let isEdgeWord : Word → Word := fun p =>
    let x := fst p; let uv := sndWord p; let u := fst uv; let v := sndWord uv
    if !(u == [false]) && !(v == [false]) then
      isEdgeW (pair x (pair (decWordFn u) (decWordFn v)))
    else []
  have hvb_pt : TMPolyTime (fun x => unary (vertBits x)) :=
    kit.comp (kit.cons true) hvl_pt
  have hstart_pt' : TMPolyTime isStartWord := by
    refine tmpoly_congr (fun p => ?_)
      (kit.ite (polyTime_not kit (kit.wordEq kit.snd (kit.const [false])))
        (kit.comp hstart_pt (kit.pair_fun kit.fst (kit.comp hdec_pt kit.snd)))
        (kit.const []))
    unfold isStartWord; cases sndWord p == [false] <;> rfl
  have hgoal_pt' : TMPolyTime isGoalWord := by
    refine tmpoly_congr (fun p => ?_)
      (kit.ite (polyTime_not kit (kit.wordEq kit.snd (kit.const [false])))
        (kit.comp hgoal_pt (kit.pair_fun kit.fst (kit.comp hdec_pt kit.snd)))
        (kit.const []))
    unfold isGoalWord; cases sndWord p == [false] <;> rfl
  have hedge_pt' : TMPolyTime isEdgeWord := by
    have hx := kit.fst
    have hu := kit.comp kit.fst kit.snd
    have hv := kit.comp kit.snd kit.snd
    have hcond := polyTime_and kit (polyTime_not kit (kit.wordEq hu (kit.const [false])))
      (polyTime_not kit (kit.wordEq hv (kit.const [false])))
    have hcall := kit.comp hedge_pt
      (kit.pair_fun hx (kit.pair_fun (kit.comp hdec_pt hu) (kit.comp hdec_pt hv)))
    refine tmpoly_congr (fun p => ?_) (kit.ite hcond hcall (kit.const []))
    unfold isEdgeWord; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
    cases fst (sndWord p) == [false] <;> cases sndWord (sndWord p) == [false] <;> rfl
  have hstart_spec' : ∀ x u, u < 2 ^ vertBits x →
      (!(isStartWord (pair x (encodeNat u))).isEmpty = true ↔ startP x u) := by
    intro x u hu
    dsimp only [isStartWord, startP]; simp only [fst_pair, sndWord_pair]
    by_cases hu0 : u = 0
    · subst hu0; have heq : (encodeNat 0 == [false]) = true := rfl; simp [heq]
    · have hupos : 0 < u := Nat.pos_of_ne_zero hu0
      have hbeq : (encodeNat u == [false]) = false := beq_false_of_ne (mt (fun h => encodeNat_injective h) hu0)
      rw [if_pos (by simp [hbeq])]
      have hlen : (posNatToWord u).length ≤ vertLen x := length_posNatToWord_le hupos hu
      change !(isStartW (pair x (posNatToWord u))).isEmpty = true ↔ _
      rw [hstart_spec x (posNatToWord u) hlen]; simp [hupos]
  have hgoal_spec' : ∀ x u, u < 2 ^ vertBits x →
      (!(isGoalWord (pair x (encodeNat u))).isEmpty = true ↔ goalP x u) := by
    intro x u hu
    dsimp only [isGoalWord, goalP]; simp only [fst_pair, sndWord_pair]
    by_cases hu0 : u = 0
    · subst hu0; have heq : (encodeNat 0 == [false]) = true := rfl; simp [heq]
    · have hupos : 0 < u := Nat.pos_of_ne_zero hu0
      have hbeq : (encodeNat u == [false]) = false := beq_false_of_ne (mt (fun h => encodeNat_injective h) hu0)
      rw [if_pos (by simp [hbeq])]
      have hlen : (posNatToWord u).length ≤ vertLen x := length_posNatToWord_le hupos hu
      change !(isGoalW (pair x (posNatToWord u))).isEmpty = true ↔ _
      rw [hgoal_spec x (posNatToWord u) hlen]; simp [hupos]
  have hedge_spec' : ∀ x u v, u < 2 ^ vertBits x → v < 2 ^ vertBits x →
      (!(isEdgeWord (pair x (pair (encodeNat u) (encodeNat v)))).isEmpty = true ↔ edgeP x u v) := by
    intro x u v hu hv
    dsimp only [isEdgeWord, edgeP]; simp only [fst_pair, sndWord_pair]
    by_cases hu0 : u = 0
    · subst hu0; have heq : (encodeNat 0 == [false]) = true := rfl; simp [heq]
    · by_cases hv0 : v = 0
      · subst hv0; have heq : (encodeNat 0 == [false]) = true := rfl; simp [heq]
      · have hupos : 0 < u := Nat.pos_of_ne_zero hu0
        have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
        have hne_u : (encodeNat u == [false]) = false :=
          beq_false_of_ne (mt (fun h => encodeNat_injective h) hu0)
        have hne_v : (encodeNat v == [false]) = false :=
          beq_false_of_ne (mt (fun h => encodeNat_injective h) hv0)
        rw [if_pos (by simp [hne_u, hne_v])]
        have hlen_u : (posNatToWord u).length ≤ vertLen x := length_posNatToWord_le hupos hu
        have hlen_v : (posNatToWord v).length ≤ vertLen x := length_posNatToWord_le hvpos hv
        change !(isEdgeW (pair x (pair (posNatToWord u) (posNatToWord v)))).isEmpty = true ↔ _
        rw [hedge_spec x (posNatToWord u) (posNatToWord v) hlen_u hlen_v]; simp [hupos, hvpos]
  have hsav := VerifiersB.savitchExistsPath_binaryLoop vertBits targetLen startP goalP edgeP
    isStartWord isGoalWord isEdgeWord hvb_pt htl_pt hstart_pt' hgoal_pt' hedge_pt' htl_pos
    hstart_spec' hgoal_spec' hedge_spec'
  refine VerifiersB.HasBinaryLoop.congr (fun x => ?_) hsav
  constructor
  · rintro ⟨z, hz_bd, hz0, hzt, hze⟩
    refine ⟨fun t => posNatToWord (z t), fun t ht => ?_, hz0.2, hzt.2, fun t ht => (hze t ht).2.2⟩
    have hpos : 0 < z t := by
      cases t with
      | zero => exact hz0.1
      | succ t' => exact (hze t' (by omega)).2.1
    exact length_posNatToWord_le hpos (hz_bd t ht)
  · rintro ⟨z, hz_bd, hz0, hzt, hze⟩
    refine ⟨fun t => wordToPosNat (z t), fun t ht => ?_,
      ⟨one_le_wordToPosNat _, by rwa [posNatToWord_wordToPosNat]⟩,
      ⟨one_le_wordToPosNat _, by rwa [posNatToWord_wordToPosNat]⟩,
      fun t ht => ⟨one_le_wordToPosNat _, one_le_wordToPosNat _,
        by simpa [posNatToWord_wordToPosNat] using hze t ht⟩⟩
    exact (wordToPosNat_lt_two_pow (z t)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (hz_bd t ht) 1))

end SmallHelpers

/-! ## Section 2: `encodeOrbitValidCtx`, Validator & Derived Context Operators -/

section OrbitValidContext

/-- Raw 15-field context encoding for `OrbitValidExec`. -/
def encodeOrbitValidCtxRaw {n r : ℕ} (P : Rows n r)
    (M_mat : Matrix (Fin n) (Fin n) ℤ) (tightMask : Fin r → Bool)
    (Φ_F V_AF : ℤ[X]) (c_AF d_A d_V : ℕ)
    (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ)
    (σ_isE : Fin r → Bool) (a_lbl : Labels.Label n r) (s_per : ℕ)
    (x_init : Fin n → ℤ) : Word :=
  pair (Decision.encodePackedRows ⟨n, r, P⟩)
    (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt M_mat)
      (pair (AlgebraicOrbits.encodeFinVec Arith.boolWord tightMask)
        (pair (Decision.encodeIntPoly n Φ_F)
          (pair (Decision.encodeIntPoly n V_AF)
            (pair (Decision.encodeNat c_AF)
              (pair (unary d_A)
                (pair (unary d_V)
                  (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C_bas)
                    (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C_inv)
                      (pair (Decision.encodeNat c_C)
                        (pair (AlgebraicOrbits.encodeFinVec Arith.boolWord σ_isE)
                          (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt a_lbl)
                            (pair (Decision.encodeNat s_per)
                              (AlgebraicOrbits.encodeFinVec Decision.encodeInt x_init))))))))))))))

/-- Canonical 15-field context word for `OrbitValidExec P C`. -/
def encodeOrbitValidCtx {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r) : Word :=
  encodeOrbitValidCtxRaw P C.M_mat C.tightMask C.Φ_F C.V_AF C.c_AF C.d_A C.d_V
    C.C_bas C.C_inv C.c_C C.σ_isE C.a_lbl C.s_per C.x_init

/-- Iterate `sndWord` `k` times. -/
def dropSnd : ℕ → Word → Word
  | 0, w => w
  | k + 1, w => sndWord (dropSnd k w)

theorem polyTime_dropSnd (kit : PolyTimeKit) (k : ℕ) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => dropSnd k (f x)) := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    exact tmpoly_congr (f := fun x => sndWord (dropSnd k (f x))) (fun _ => rfl) (kit.comp kit.snd ih)

def ctxWp (ctx : Word) : Word := fst ctx
def ctxM (ctx : Word) : Word := fst (dropSnd 1 ctx)
def ctxMask (ctx : Word) : Word := fst (dropSnd 2 ctx)
def ctxPhiF (ctx : Word) : Word := fst (dropSnd 3 ctx)
def ctxVAF (ctx : Word) : Word := fst (dropSnd 4 ctx)
def ctxcAF (ctx : Word) : Word := fst (dropSnd 5 ctx)
def ctxdA (ctx : Word) : Word := fst (dropSnd 6 ctx)
def ctxdV (ctx : Word) : Word := fst (dropSnd 7 ctx)
def ctxCbas (ctx : Word) : Word := fst (dropSnd 8 ctx)
def ctxCinv (ctx : Word) : Word := fst (dropSnd 9 ctx)
def ctxcC (ctx : Word) : Word := fst (dropSnd 10 ctx)
def ctxSigmaIsE (ctx : Word) : Word := fst (dropSnd 11 ctx)
def ctxaLbl (ctx : Word) : Word := fst (dropSnd 12 ctx)
def ctxsPer (ctx : Word) : Word := fst (dropSnd 13 ctx)
def ctxxInit (ctx : Word) : Word := dropSnd 14 ctx

theorem polyTime_ctxWp (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => ctxWp (f x)) :=
  tmpoly_congr (f := fun x => fst (f x)) (fun _ => rfl) (kit.comp kit.fst hf)
theorem polyTime_ctxM (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => ctxM (f x)) :=
  tmpoly_congr (f := fun x => fst (dropSnd 1 (f x))) (fun _ => rfl) (kit.comp kit.fst (polyTime_dropSnd kit 1 hf))
theorem polyTime_ctxMask (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => ctxMask (f x)) :=
  tmpoly_congr (f := fun x => fst (dropSnd 2 (f x))) (fun _ => rfl) (kit.comp kit.fst (polyTime_dropSnd kit 2 hf))
theorem polyTime_ctxPhiF (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => ctxPhiF (f x)) :=
  tmpoly_congr (f := fun x => fst (dropSnd 3 (f x))) (fun _ => rfl) (kit.comp kit.fst (polyTime_dropSnd kit 3 hf))
theorem polyTime_ctxVAF (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => ctxVAF (f x)) :=
  tmpoly_congr (f := fun x => fst (dropSnd 4 (f x))) (fun _ => rfl) (kit.comp kit.fst (polyTime_dropSnd kit 4 hf))
theorem polyTime_ctxcAF (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => ctxcAF (f x)) :=
  tmpoly_congr (f := fun x => fst (dropSnd 5 (f x))) (fun _ => rfl) (kit.comp kit.fst (polyTime_dropSnd kit 5 hf))
theorem polyTime_ctxdA (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => ctxdA (f x)) :=
  tmpoly_congr (f := fun x => fst (dropSnd 6 (f x))) (fun _ => rfl) (kit.comp kit.fst (polyTime_dropSnd kit 6 hf))
theorem polyTime_ctxdV (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => ctxdV (f x)) :=
  tmpoly_congr (f := fun x => fst (dropSnd 7 (f x))) (fun _ => rfl) (kit.comp kit.fst (polyTime_dropSnd kit 7 hf))
theorem polyTime_ctxCbas (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => ctxCbas (f x)) :=
  tmpoly_congr (f := fun x => fst (dropSnd 8 (f x))) (fun _ => rfl) (kit.comp kit.fst (polyTime_dropSnd kit 8 hf))
theorem polyTime_ctxCinv (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => ctxCinv (f x)) :=
  tmpoly_congr (f := fun x => fst (dropSnd 9 (f x))) (fun _ => rfl) (kit.comp kit.fst (polyTime_dropSnd kit 9 hf))
theorem polyTime_ctxcC (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => ctxcC (f x)) :=
  tmpoly_congr (f := fun x => fst (dropSnd 10 (f x))) (fun _ => rfl) (kit.comp kit.fst (polyTime_dropSnd kit 10 hf))
theorem polyTime_ctxSigmaIsE (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => ctxSigmaIsE (f x)) :=
  tmpoly_congr (f := fun x => fst (dropSnd 11 (f x))) (fun _ => rfl) (kit.comp kit.fst (polyTime_dropSnd kit 11 hf))
theorem polyTime_ctxaLbl (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => ctxaLbl (f x)) :=
  tmpoly_congr (f := fun x => fst (dropSnd 12 (f x))) (fun _ => rfl) (kit.comp kit.fst (polyTime_dropSnd kit 12 hf))
theorem polyTime_ctxsPer (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => ctxsPer (f x)) :=
  tmpoly_congr (f := fun x => fst (dropSnd 13 (f x))) (fun _ => rfl) (kit.comp kit.fst (polyTime_dropSnd kit 13 hf))
theorem polyTime_ctxxInit (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => ctxxInit (f x)) :=
  tmpoly_congr (f := fun x => dropSnd 14 (f x)) (fun _ => rfl) (polyTime_dropSnd kit 14 hf)

private def isPairChain14 (ctx : Word) : Bool :=
  isPair2 (dropSnd 0 ctx) && isPair2 (dropSnd 1 ctx) && isPair2 (dropSnd 2 ctx) &&
  isPair2 (dropSnd 3 ctx) && isPair2 (dropSnd 4 ctx) && isPair2 (dropSnd 5 ctx) &&
  isPair2 (dropSnd 6 ctx) && isPair2 (dropSnd 7 ctx) && isPair2 (dropSnd 8 ctx) &&
  isPair2 (dropSnd 9 ctx) && isPair2 (dropSnd 10 ctx) && isPair2 (dropSnd 11 ctx) &&
  isPair2 (dropSnd 12 ctx) && isPair2 (dropSnd 13 ctx)

/-- Validate `ctx` has the exact 15-field `encodeOrbitValidCtx` format. -/
def isValidOrbitValidCtxWord (ctx : Word) : Word :=
  if isPairChain14 ctx then
    let wp := ctxWp ctx
    if !(isValidPackedRowsWord wp).isEmpty then
      let wn := fst3 wp
      let wr := snd3 wp
      if !(isValidIntMatrixWord wn wn (ctxM ctx)).isEmpty &&
         !(isValidBoolVecWord wr (ctxMask ctx)).isEmpty &&
         !(isValidIntPolyWord wn (ctxPhiF ctx)).isEmpty &&
         !(isValidIntPolyWord wn (ctxVAF ctx)).isEmpty &&
         !(isValidNatWord (ctxcAF ctx)).isEmpty &&
         !(isValidUnaryWord (ctxdA ctx)).isEmpty &&
         !(isValidUnaryWord (ctxdV ctx)).isEmpty &&
         !(isValidIntMatrixWord wn wn (ctxCbas ctx)).isEmpty &&
         !(isValidIntMatrixWord wn wn (ctxCinv ctx)).isEmpty &&
         !(isValidNatWord (ctxcC ctx)).isEmpty &&
         !(isValidBoolVecWord wr (ctxSigmaIsE ctx)).isEmpty &&
         !(isValidIntMatrixWord wn wr (ctxaLbl ctx)).isEmpty &&
         !(isValidNatWord (ctxsPer ctx)).isEmpty &&
         !(isValidIntVecWord wn (ctxxInit ctx)).isEmpty
      then [true] else []
    else []
  else []

theorem polyTime_isValidOrbitValidCtx (kit : PolyTimeKit) {fctx : Word → Word}
    (hctx : TMPolyTime fctx) :
    TMPolyTime (fun x => isValidOrbitValidCtxWord (fctx x)) := by
  have hp0 : TMPolyTime (fun x => boolWord (isPairChain14 (fctx x))) := by
    have p (k : ℕ) := kit.comp kit.isPair (polyTime_dropSnd kit k hctx)
    exact tmpoly_congr (fun x => by
        simp only [isPairChain14, isPair2, boolWord, not_isEmpty_ite_bool, Bool.and_assoc])
      (polyTime_and kit (polyTime_and kit (polyTime_and kit (polyTime_and kit (p 0) (p 1))
        (polyTime_and kit (p 2) (p 3))) (polyTime_and kit (polyTime_and kit (p 4) (p 5))
        (polyTime_and kit (p 6) (p 7))))
        (polyTime_and kit (polyTime_and kit (polyTime_and kit (p 8) (p 9))
          (polyTime_and kit (p 10) (p 11))) (polyTime_and kit (p 12) (p 13))))
  have hwp := polyTime_ctxWp kit hctx
  have hwn := polyTime_fst3 kit hwp
  have hwr := polyTime_snd3 kit hwp
  have hpr := polyTime_isValidPackedRows kit hwp
  have h1 := polyTime_and kit (polyTime_isValidIntMatrix kit hwn hwn (polyTime_ctxM kit hctx))
    (polyTime_isValidBoolVec kit hwr (polyTime_ctxMask kit hctx))
  have h2 := polyTime_and kit (polyTime_isValidIntPoly kit hwn (polyTime_ctxPhiF kit hctx))
    (polyTime_isValidIntPoly kit hwn (polyTime_ctxVAF kit hctx))
  have h3 := polyTime_and kit (polyTime_isValidNat kit (polyTime_ctxcAF kit hctx))
    (polyTime_and kit (polyTime_isValidUnary kit (polyTime_ctxdA kit hctx))
      (polyTime_isValidUnary kit (polyTime_ctxdV kit hctx)))
  have h4 := polyTime_and kit (polyTime_isValidIntMatrix kit hwn hwn (polyTime_ctxCbas kit hctx))
    (polyTime_isValidIntMatrix kit hwn hwn (polyTime_ctxCinv kit hctx))
  have h5 := polyTime_and kit (polyTime_isValidNat kit (polyTime_ctxcC kit hctx))
    (polyTime_isValidBoolVec kit hwr (polyTime_ctxSigmaIsE kit hctx))
  have h6 := polyTime_and kit (polyTime_isValidIntMatrix kit hwn hwr (polyTime_ctxaLbl kit hctx))
    (polyTime_and kit (polyTime_isValidNat kit (polyTime_ctxsPer kit hctx))
      (polyTime_isValidIntVec kit hwn (polyTime_ctxxInit kit hctx)))
  have hrest := polyTime_and kit (polyTime_and kit (polyTime_and kit h1 h2) (polyTime_and kit h3 h4))
    (polyTime_and kit h5 h6)
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hp0 (kit.ite hpr (kit.ite hrest (kit.const [true]) (kit.const [])) (kit.const [])) (kit.const []))
  unfold isValidOrbitValidCtxWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

theorem isValidOrbitValidCtxWord_iff (ctx : Word) :
    (!(isValidOrbitValidCtxWord ctx).isEmpty) = true ↔
      ∃ (n r : ℕ) (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
        (tightMask : Fin r → Bool) (Φ_F V_AF : ℤ[X]) (c_AF d_A d_V : ℕ)
        (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ) (σ_isE : Fin r → Bool)
        (a_lbl : Labels.Label n r) (s_per : ℕ) (x_init : Fin n → ℤ),
        Φ_F.natDegree ≤ n ∧ V_AF.natDegree ≤ n ∧
        ctx = encodeOrbitValidCtxRaw P M_mat tightMask Φ_F V_AF c_AF d_A d_V
          C_bas C_inv c_C σ_isE a_lbl s_per x_init := by
  unfold isValidOrbitValidCtxWord
  constructor
  · intro h
    by_cases hp : isPairChain14 ctx = true
    · rw [if_pos hp] at h
      simp only [isPairChain14, dropSnd, Bool.and_eq_true] at hp
      obtain ⟨wp, r1, rfl⟩ := (isPair2_iff_ex _).mp hp.1.1.1.1.1.1.1.1.1.1.1.1.1
      simp only [dropSnd, sndWord_pair] at hp h
      obtain ⟨wM, r2, rfl⟩ := (isPair2_iff_ex r1).mp hp.1.1.1.1.1.1.1.1.1.1.1.1.2
      simp only [sndWord_pair] at hp h
      obtain ⟨wMask, r3, rfl⟩ := (isPair2_iff_ex r2).mp hp.1.1.1.1.1.1.1.1.1.1.1.2
      simp only [sndWord_pair] at hp h
      obtain ⟨wPhiF, r4, rfl⟩ := (isPair2_iff_ex r3).mp hp.1.1.1.1.1.1.1.1.1.1.2
      simp only [sndWord_pair] at hp h
      obtain ⟨wVAF, r5, rfl⟩ := (isPair2_iff_ex r4).mp hp.1.1.1.1.1.1.1.1.1.2
      simp only [sndWord_pair] at hp h
      obtain ⟨wcAF, r6, rfl⟩ := (isPair2_iff_ex r5).mp hp.1.1.1.1.1.1.1.1.2
      simp only [sndWord_pair] at hp h
      obtain ⟨wdA, r7, rfl⟩ := (isPair2_iff_ex r6).mp hp.1.1.1.1.1.1.1.2
      simp only [sndWord_pair] at hp h
      obtain ⟨wdV, r8, rfl⟩ := (isPair2_iff_ex r7).mp hp.1.1.1.1.1.1.2
      simp only [sndWord_pair] at hp h
      obtain ⟨wCbas, r9, rfl⟩ := (isPair2_iff_ex r8).mp hp.1.1.1.1.1.2
      simp only [sndWord_pair] at hp h
      obtain ⟨wCinv, r10, rfl⟩ := (isPair2_iff_ex r9).mp hp.1.1.1.1.2
      simp only [sndWord_pair] at hp h
      obtain ⟨wcC, r11, rfl⟩ := (isPair2_iff_ex r10).mp hp.1.1.1.2
      simp only [sndWord_pair] at hp h
      obtain ⟨wSig, r12, rfl⟩ := (isPair2_iff_ex r11).mp hp.1.1.2
      simp only [sndWord_pair] at hp h
      obtain ⟨waLbl, r13, rfl⟩ := (isPair2_iff_ex r12).mp hp.1.2
      simp only [sndWord_pair] at hp h
      obtain ⟨wsPer, wxInit, rfl⟩ := (isPair2_iff_ex r13).mp hp.2
      simp only [ctxWp, ctxM, ctxMask, ctxPhiF, ctxVAF, ctxcAF, ctxdA, ctxdV,
        ctxCbas, ctxCinv, ctxcC, ctxSigmaIsE, ctxaLbl, ctxsPer, ctxxInit,
        dropSnd, fst_pair, sndWord_pair] at h
      by_cases hpr : (!(isValidPackedRowsWord wp).isEmpty) = true
      · rw [if_pos hpr] at h
        obtain ⟨n, r, P, rfl⟩ := (isValidPackedRowsWord_iff_exists wp).mp hpr
        have hwn : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by
          simp [Decision.encodePackedRows]
        have hwr : snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r := by
          simp [Decision.encodePackedRows]
        rw [hwn, hwr, not_isEmpty_ite_bool] at h
        simp only [Bool.and_eq_true] at h
        rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩
        obtain ⟨M_mat, rfl⟩ := (isValidIntMatrixWord_iff n n wM).mp h1
        obtain ⟨tightMask, rfl⟩ := (isValidBoolVecWord_iff r wMask).mp h2
        obtain ⟨d1, Φ_F, hΦF_deg, h1eq, rfl⟩ := (isValidIntPolyWord_iff (unary n) wPhiF).mp h3
        obtain rfl := unary_injective h1eq
        obtain ⟨d2, V_AF, hVAF_deg, h2eq, rfl⟩ := (isValidIntPolyWord_iff (unary n) wVAF).mp h4
        obtain rfl := unary_injective h2eq
        obtain ⟨c_AF, hcAF⟩ := Option.isSome_iff_exists.mp ((isValidNatWord_eq_true_iff wcAF).mp h5)
        have hwcAF : wcAF = encodeNat c_AF := (decodeNat_eq_some_iff wcAF c_AF).mp hcAF
        subst hwcAF
        obtain ⟨d_A, rfl⟩ := (isValidUnaryWord_iff_ex wdA).mp h6
        obtain ⟨d_V, rfl⟩ := (isValidUnaryWord_iff_ex wdV).mp h7
        obtain ⟨C_bas, rfl⟩ := (isValidIntMatrixWord_iff n n wCbas).mp h8
        obtain ⟨C_inv, rfl⟩ := (isValidIntMatrixWord_iff n n wCinv).mp h9
        obtain ⟨c_C, hcC⟩ := Option.isSome_iff_exists.mp ((isValidNatWord_eq_true_iff wcC).mp h10)
        have hwcC : wcC = encodeNat c_C := (decodeNat_eq_some_iff wcC c_C).mp hcC
        subst hwcC
        obtain ⟨σ_isE, rfl⟩ := (isValidBoolVecWord_iff r wSig).mp h11
        obtain ⟨a_lbl, rfl⟩ := (isValidIntMatrixWord_iff n r waLbl).mp h12
        obtain ⟨s_per, hsPer⟩ := Option.isSome_iff_exists.mp ((isValidNatWord_eq_true_iff wsPer).mp h13)
        have hwsPer : wsPer = encodeNat s_per := (decodeNat_eq_some_iff wsPer s_per).mp hsPer
        subst hwsPer
        obtain ⟨x_init, rfl⟩ := (isValidIntVecWord_iff n wxInit).mp h14
        exact ⟨n, r, P, M_mat, tightMask, Φ_F, V_AF, c_AF, d_A, d_V,
          C_bas, C_inv, c_C, σ_isE, a_lbl, s_per, x_init, hΦF_deg, hVAF_deg, rfl⟩
      · have hpr' : (isValidPackedRowsWord wp).isEmpty = true := by
          cases h0 : (isValidPackedRowsWord wp).isEmpty <;> simp_all
        rw [if_neg (by simp [hpr'])] at h; simp at h
    · rw [if_neg hp] at h; simp at h
  · rintro ⟨n, r, P, M_mat, tightMask, Φ_F, V_AF, c_AF, d_A, d_V,
      C_bas, C_inv, c_C, σ_isE, a_lbl, s_per, x_init, _, _, rfl⟩
    unfold encodeOrbitValidCtxRaw
    have hwn : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by
      simp [Decision.encodePackedRows]
    have hwr : snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r := by
      simp [Decision.encodePackedRows]
    have hpr : (!(isValidPackedRowsWord (Decision.encodePackedRows ⟨n, r, P⟩)).isEmpty) = true :=
      (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
    have hm1 : (!(isValidIntMatrixWord (unary n) (unary n) (encodeFinMatrix encodeInt M_mat)).isEmpty) = true :=
      (isValidIntMatrixWord_iff n n _).mpr ⟨M_mat, rfl⟩
    have hk1 : (!(isValidBoolVecWord (unary r) (encodeFinVec boolWord tightMask)).isEmpty) = true :=
      (isValidBoolVecWord_iff r _).mpr ⟨tightMask, rfl⟩
    have hp1 : (!(isValidIntPolyWord (unary n) (Decision.encodeIntPoly n Φ_F)).isEmpty) = true :=
      isValidIntPolyWord_encode n Φ_F
    have hp2 : (!(isValidIntPolyWord (unary n) (Decision.encodeIntPoly n V_AF)).isEmpty) = true :=
      isValidIntPolyWord_encode n V_AF
    have hn1 : (!(isValidNatWord (encodeNat c_AF)).isEmpty) = true :=
      (isValidNatWord_eq_true_iff _).mpr (by simp)
    have hu1 : (!(isValidUnaryWord (unary d_A)).isEmpty) = true :=
      (isValidUnaryWord_iff_ex _).mpr ⟨d_A, rfl⟩
    have hu2 : (!(isValidUnaryWord (unary d_V)).isEmpty) = true :=
      (isValidUnaryWord_iff_ex _).mpr ⟨d_V, rfl⟩
    have hm2 : (!(isValidIntMatrixWord (unary n) (unary n) (encodeFinMatrix encodeInt C_bas)).isEmpty) = true :=
      (isValidIntMatrixWord_iff n n _).mpr ⟨C_bas, rfl⟩
    have hm3 : (!(isValidIntMatrixWord (unary n) (unary n) (encodeFinMatrix encodeInt C_inv)).isEmpty) = true :=
      (isValidIntMatrixWord_iff n n _).mpr ⟨C_inv, rfl⟩
    have hn2 : (!(isValidNatWord (encodeNat c_C)).isEmpty) = true :=
      (isValidNatWord_eq_true_iff _).mpr (by simp)
    have hk2 : (!(isValidBoolVecWord (unary r) (encodeFinVec boolWord σ_isE)).isEmpty) = true :=
      (isValidBoolVecWord_iff r _).mpr ⟨σ_isE, rfl⟩
    have hm4 : (!(isValidIntMatrixWord (unary n) (unary r) (encodeFinMatrix encodeInt a_lbl)).isEmpty) = true :=
      (isValidIntMatrixWord_iff n r _).mpr ⟨Matrix.of a_lbl, rfl⟩
    have hn3 : (!(isValidNatWord (encodeNat s_per)).isEmpty) = true :=
      (isValidNatWord_eq_true_iff _).mpr (by simp)
    have hv1 : (!(isValidIntVecWord (unary n) (encodeFinVec encodeInt x_init)).isEmpty) = true :=
      (isValidIntVecWord_iff n _).mpr ⟨x_init, rfl⟩
    simp [isPairChain14, ctxWp, ctxM, ctxMask, ctxPhiF, ctxVAF, ctxcAF, ctxdA, ctxdV,
      ctxCbas, ctxCinv, ctxcC, ctxSigmaIsE, ctxaLbl, ctxsPer, ctxxInit, dropSnd, isPair2,
      hpr, hwn, hwr, hm1, hk1, hp1, hp2, hn1, hu1, hu2, hm2, hm3, hn2, hk2, hm4, hn3, hv1]

lemma isValidOrbitValidCtxWord_encode {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r) :
    (!(isValidOrbitValidCtxWord (encodeOrbitValidCtx P C)).isEmpty) = true := by
  unfold isValidOrbitValidCtxWord encodeOrbitValidCtx encodeOrbitValidCtxRaw
  have hwn : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by simp [Decision.encodePackedRows]
  have hwr : snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r := by simp [Decision.encodePackedRows]
  have hpr := (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
  have hm1 := (isValidIntMatrixWord_iff n n _).mpr ⟨C.M_mat, rfl⟩
  have hk1 := (isValidBoolVecWord_iff r _).mpr ⟨C.tightMask, rfl⟩
  have hp1 := isValidIntPolyWord_encode n C.Φ_F
  have hp2 := isValidIntPolyWord_encode n C.V_AF
  have hn1 := (isValidNatWord_eq_true_iff (encodeNat C.c_AF)).mpr (by simp)
  have hu1 := (isValidUnaryWord_iff_ex _).mpr ⟨C.d_A, rfl⟩
  have hu2 := (isValidUnaryWord_iff_ex _).mpr ⟨C.d_V, rfl⟩
  have hm2 := (isValidIntMatrixWord_iff n n _).mpr ⟨C.C_bas, rfl⟩
  have hm3 := (isValidIntMatrixWord_iff n n _).mpr ⟨C.C_inv, rfl⟩
  have hn2 := (isValidNatWord_eq_true_iff (encodeNat C.c_C)).mpr (by simp)
  have hk2 := (isValidBoolVecWord_iff r _).mpr ⟨C.σ_isE, rfl⟩
  have hm4 : (!(isValidIntMatrixWord (unary n) (unary r) (encodeFinMatrix encodeInt C.a_lbl)).isEmpty) = true :=
    (isValidIntMatrixWord_iff n r _).mpr ⟨Matrix.of C.a_lbl, rfl⟩
  have hn3 := (isValidNatWord_eq_true_iff (encodeNat C.s_per)).mpr (by simp)
  have hv1 := (isValidIntVecWord_iff n _).mpr ⟨C.x_init, rfl⟩
  simp [isPairChain14, ctxWp, ctxM, ctxMask, ctxPhiF, ctxVAF, ctxcAF, ctxdA, ctxdV,
    ctxCbas, ctxCinv, ctxcC, ctxSigmaIsE, ctxaLbl, ctxsPer, ctxxInit, dropSnd, isPair2,
    hpr, hwn, hwr, hm1, hk1, hp1, hp2, hn1, hu1, hu2, hm2, hm3, hn2, hk2, hm4, hn3, hv1]

/-- Compute `encodeFinMatrix encodeInt (matPA M_mat Φ_F V_AF)` from `ctx`. -/
def ctxPAWord (ctx : Word) : Word :=
  let wn := fst3 (ctxWp ctx)
  let wMpows := intMatPowsListWord wn wn (ctxM ctx)
  intMatMulWord wn
    (intPolyEvalMatWord wn wn wMpows (ctxPhiF ctx))
    (intPolyEvalMatWord wn wn wMpows (ctxVAF ctx))

theorem polyTime_ctxPA (kit : PolyTimeKit) {fctx : Word → Word} (hctx : TMPolyTime fctx) :
    TMPolyTime (fun x => ctxPAWord (fctx x)) := by
  have hwn := polyTime_fst3 kit (polyTime_ctxWp kit hctx)
  have hwMpows := polyTime_intMatPowsList kit hwn hwn (polyTime_ctxM kit hctx)
  exact polyTime_intMatMul kit hwn
    (polyTime_intPolyEvalMat kit hwn hwn hwMpows (polyTime_ctxPhiF kit hctx))
    (polyTime_intPolyEvalMat kit hwn hwn hwMpows (polyTime_ctxVAF kit hctx))

theorem ctxPAWord_spec {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (tightMask : Fin r → Bool) (Φ_F V_AF : ℤ[X]) (c_AF d_A d_V : ℕ)
    (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ) (σ_isE : Fin r → Bool)
    (a_lbl : Labels.Label n r) (s_per : ℕ) (x_init : Fin n → ℤ)
    (hΦF : Φ_F.natDegree ≤ n) (hVAF : V_AF.natDegree ≤ n) :
    ctxPAWord (encodeOrbitValidCtxRaw P M_mat tightMask Φ_F V_AF c_AF d_A d_V
        C_bas C_inv c_C σ_isE a_lbl s_per x_init) =
      encodeFinMatrix encodeInt (matPA M_mat Φ_F V_AF) := by
  unfold ctxPAWord encodeOrbitValidCtxRaw
  simp only [ctxWp, ctxM, ctxPhiF, ctxVAF, dropSnd, fst_pair, sndWord_pair,
    show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows]]
  rw [intPolyEvalMatWord_spec_le M_mat Φ_F hΦF, intPolyEvalMatWord_spec_le M_mat V_AF hVAF,
    intMatMulWord_encodeFinMatrix]
  rfl

/-- Compute `encodeFinMatrix encodeInt (quotStepMat M_mat C_bas C_inv d_A d_V)` from `ctx`. -/
def ctxQuotMatWord (ctx : Word) : Word :=
  let wn := fst3 (ctxWp ctx)
  quotStepMatWord wn (ctxdA ctx) (ctxdV ctx) (ctxM ctx) (ctxCbas ctx) (ctxCinv ctx)

theorem polyTime_ctxQuotMat (kit : PolyTimeKit) {fctx : Word → Word} (hctx : TMPolyTime fctx) :
    TMPolyTime (fun x => ctxQuotMatWord (fctx x)) :=
  polyTime_quotStepMat kit (polyTime_fst3 kit (polyTime_ctxWp kit hctx))
    (polyTime_ctxdA kit hctx) (polyTime_ctxdV kit hctx)
    (polyTime_ctxM kit hctx) (polyTime_ctxCbas kit hctx) (polyTime_ctxCinv kit hctx)

theorem ctxQuotMatWord_spec {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (tightMask : Fin r → Bool) (Φ_F V_AF : ℤ[X]) (c_AF d_A d_V : ℕ)
    (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ) (σ_isE : Fin r → Bool)
    (a_lbl : Labels.Label n r) (s_per : ℕ) (x_init : Fin n → ℤ) :
    ctxQuotMatWord (encodeOrbitValidCtxRaw P M_mat tightMask Φ_F V_AF c_AF d_A d_V
        C_bas C_inv c_C σ_isE a_lbl s_per x_init) =
      encodeFinMatrix encodeInt (quotStepMat M_mat C_bas C_inv d_A d_V) := by
  unfold ctxQuotMatWord encodeOrbitValidCtxRaw
  simp only [ctxWp, ctxM, ctxdA, ctxdV, ctxCbas, ctxCinv, dropSnd, fst_pair, sndWord_pair,
    show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows]]
  exact quotStepMatWord_spec d_A d_V M_mat C_bas C_inv

/-- Build `encodeOrbitStepCtx` from `ctx`. -/
def ctxStepCtxWord (ctx : Word) : Word :=
  pair (ctxWp ctx)
    (pair (ctxM ctx)
      (pair (ctxMask ctx)
        (pair (ctxPAWord ctx)
          (pair (ctxQuotMatWord ctx)
            (pair (ctxCinv ctx)
              (pair (ctxcC ctx) (pair (ctxdA ctx) (ctxdV ctx))))))))

theorem polyTime_ctxStepCtx (kit : PolyTimeKit) {fctx : Word → Word} (hctx : TMPolyTime fctx) :
    TMPolyTime (fun x => ctxStepCtxWord (fctx x)) :=
  kit.pair_fun (polyTime_ctxWp kit hctx)
    (kit.pair_fun (polyTime_ctxM kit hctx)
      (kit.pair_fun (polyTime_ctxMask kit hctx)
        (kit.pair_fun (polyTime_ctxPA kit hctx)
          (kit.pair_fun (polyTime_ctxQuotMat kit hctx)
            (kit.pair_fun (polyTime_ctxCinv kit hctx)
              (kit.pair_fun (polyTime_ctxcC kit hctx)
                (kit.pair_fun (polyTime_ctxdA kit hctx) (polyTime_ctxdV kit hctx))))))))

theorem ctxStepCtxWord_spec {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (tightMask : Fin r → Bool) (Φ_F V_AF : ℤ[X]) (c_AF d_A d_V : ℕ)
    (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ) (σ_isE : Fin r → Bool)
    (a_lbl : Labels.Label n r) (s_per : ℕ) (x_init : Fin n → ℤ)
    (hΦF : Φ_F.natDegree ≤ n) (hVAF : V_AF.natDegree ≤ n) :
    ctxStepCtxWord (encodeOrbitValidCtxRaw P M_mat tightMask Φ_F V_AF c_AF d_A d_V
        C_bas C_inv c_C σ_isE a_lbl s_per x_init) =
      encodeOrbitStepCtx P M_mat tightMask (matPA M_mat Φ_F V_AF)
        (quotStepMat M_mat C_bas C_inv d_A d_V) C_inv c_C d_A d_V := by
  unfold ctxStepCtxWord
  rw [ctxPAWord_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hΦF hVAF, ctxQuotMatWord_spec]
  simp only [encodeOrbitValidCtxRaw, encodeOrbitStepCtx, ctxWp, ctxM, ctxMask, ctxCinv,
    ctxcC, ctxdA, ctxdV, dropSnd, fst_pair, sndWord_pair]

/-- Initial quotient coordinates `quotCoord C_inv d_A d_V x_init`. -/
def ctxInitZWord (ctx : Word) : Word :=
  quotCoordWord (fst3 (ctxWp ctx)) (ctxdA ctx) (ctxdV ctx) (ctxCinv ctx) (ctxxInit ctx)

theorem polyTime_ctxInitZ (kit : PolyTimeKit) {fctx : Word → Word} (hctx : TMPolyTime fctx) :
    TMPolyTime (fun x => ctxInitZWord (fctx x)) :=
  polyTime_quotCoord kit (polyTime_fst3 kit (polyTime_ctxWp kit hctx))
    (polyTime_ctxdA kit hctx) (polyTime_ctxdV kit hctx)
    (polyTime_ctxCinv kit hctx) (polyTime_ctxxInit kit hctx)

theorem ctxInitZWord_spec {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (tightMask : Fin r → Bool) (Φ_F V_AF : ℤ[X]) (c_AF d_A d_V : ℕ)
    (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ) (σ_isE : Fin r → Bool)
    (a_lbl : Labels.Label n r) (s_per : ℕ) (x_init : Fin n → ℤ) :
    ctxInitZWord (encodeOrbitValidCtxRaw P M_mat tightMask Φ_F V_AF c_AF d_A d_V
        C_bas C_inv c_C σ_isE a_lbl s_per x_init) =
      encodeFinVec encodeInt (quotCoord C_inv d_A d_V x_init) := by
  unfold ctxInitZWord encodeOrbitValidCtxRaw
  simp only [ctxWp, ctxdA, ctxdV, ctxCinv, ctxxInit, dropSnd, fst_pair, sndWord_pair,
    show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows]]
  exact quotCoordWord_spec d_A d_V C_inv x_init

/-- Initial `subspaceA` vector `matPA M_mat Φ_F V_AF *ᵥ x_init`. -/
def ctxInitWAWord (ctx : Word) : Word :=
  intMatMulVecWord (fst3 (ctxWp ctx)) (ctxPAWord ctx) (ctxxInit ctx)

theorem polyTime_ctxInitWA (kit : PolyTimeKit) {fctx : Word → Word} (hctx : TMPolyTime fctx) :
    TMPolyTime (fun x => ctxInitWAWord (fctx x)) :=
  polyTime_intMatMulVec kit (polyTime_fst3 kit (polyTime_ctxWp kit hctx))
    (polyTime_ctxPA kit hctx) (polyTime_ctxxInit kit hctx)

theorem ctxInitWAWord_spec {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (tightMask : Fin r → Bool) (Φ_F V_AF : ℤ[X]) (c_AF d_A d_V : ℕ)
    (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ) (σ_isE : Fin r → Bool)
    (a_lbl : Labels.Label n r) (s_per : ℕ) (x_init : Fin n → ℤ)
    (hΦF : Φ_F.natDegree ≤ n) (hVAF : V_AF.natDegree ≤ n) :
    ctxInitWAWord (encodeOrbitValidCtxRaw P M_mat tightMask Φ_F V_AF c_AF d_A d_V
        C_bas C_inv c_C σ_isE a_lbl s_per x_init) =
      encodeFinVec encodeInt (matPA M_mat Φ_F V_AF *ᵥ x_init) := by
  unfold ctxInitWAWord
  rw [ctxPAWord_spec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hΦF hVAF]
  simp only [encodeOrbitValidCtxRaw, ctxWp, ctxxInit, dropSnd, fst_pair, sndWord_pair,
    show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows]]
  exact intMatMulVecWord_encodeFin _ _

/-- Compute `encodeNat (s_per * universalPeriod n)` from `ctx`. -/
def ctxQWord (ctx : Word) : Word :=
  natMulWord (ctxsPer ctx) (universalPeriodWord (fst3 (ctxWp ctx)))

theorem polyTime_ctxQ (kit : PolyTimeKit) {fctx : Word → Word} (hctx : TMPolyTime fctx) :
    TMPolyTime (fun x => ctxQWord (fctx x)) :=
  polyTime_natMul kit (polyTime_ctxsPer kit hctx)
    (polyTime_universalPeriod kit (polyTime_fst3 kit (polyTime_ctxWp kit hctx)))

theorem ctxQWord_spec {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (tightMask : Fin r → Bool) (Φ_F V_AF : ℤ[X]) (c_AF d_A d_V : ℕ)
    (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ) (σ_isE : Fin r → Bool)
    (a_lbl : Labels.Label n r) (s_per : ℕ) (x_init : Fin n → ℤ) :
    ctxQWord (encodeOrbitValidCtxRaw P M_mat tightMask Φ_F V_AF c_AF d_A d_V
        C_bas C_inv c_C σ_isE a_lbl s_per x_init) =
      encodeNat (s_per * universalPeriod n) := by
  unfold ctxQWord encodeOrbitValidCtxRaw
  simp only [ctxWp, ctxsPer, dropSnd, fst_pair, sndWord_pair,
    show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows]]
  rw [universalPeriodWord_spec n, natMulWord_encodeNat]

/-- Header check: valid context, `Inside (2 ^ boxWidth P) a_lbl`, `0 < s_per`, `s_per ≤ volume n r (2 ^ boxWidth P)`. -/
def ctxHeaderCheckWord (ctx : Word) : Word :=
  if !(isValidOrbitValidCtxWord ctx).isEmpty then
    let wp := ctxWp ctx
    let wn := fst3 wp
    let wr := snd3 wp
    let wR := twoPowNatWord (boxWidthWord wp)
    let w2R1 := natAddWord (natAddWord wR wR) (encodeNat 1)
    let wVol := natPowUnaryWord wn (natPowUnaryWord wr w2R1)
    if !(labelsInsideWord wn wr (intOfNatWord wR) (ctxaLbl ctx)).isEmpty &&
       !(natLtWord (encodeNat 0) (ctxsPer ctx)).isEmpty &&
       !(natLeWord (ctxsPer ctx) wVol).isEmpty
    then [true] else []
  else []

theorem polyTime_ctxHeaderCheck (kit : PolyTimeKit) {fctx : Word → Word} (hctx : TMPolyTime fctx) :
    TMPolyTime (fun x => ctxHeaderCheckWord (fctx x)) := by
  have hval := polyTime_isValidOrbitValidCtx kit hctx
  have hwp := polyTime_ctxWp kit hctx
  have hwn := polyTime_fst3 kit hwp
  have hwr := polyTime_snd3 kit hwp
  have hwR := polyTime_twoPowNat kit (polyTime_boxWidth kit hwp)
  have hw2R1 := polyTime_natAdd kit (polyTime_natAdd kit hwR hwR) (kit.const (encodeNat 1))
  have hwVol := polyTime_natPowUnary kit hwn (polyTime_natPowUnary kit hwr hw2R1)
  have hc1 := polyTime_labelsInside kit hwn hwr (polyTime_intOfNat kit hwR) (polyTime_ctxaLbl kit hctx)
  have hc2 := polyTime_natLt kit (kit.const (encodeNat 0)) (polyTime_ctxsPer kit hctx)
  have hc3 := polyTime_natLe kit (polyTime_ctxsPer kit hctx) hwVol
  have hcond := polyTime_and kit (polyTime_and kit hc1 hc2) hc3
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hval (kit.ite hcond (kit.const [true]) (kit.const [])) (kit.const []))
  unfold ctxHeaderCheckWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

theorem ctxHeaderCheckWord_iff (ctx : Word) :
    (!(ctxHeaderCheckWord ctx).isEmpty) = true ↔
      ∃ (n r : ℕ) (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
        (tightMask : Fin r → Bool) (Φ_F V_AF : ℤ[X]) (c_AF d_A d_V : ℕ)
        (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ) (σ_isE : Fin r → Bool)
        (a_lbl : Labels.Label n r) (s_per : ℕ) (x_init : Fin n → ℤ),
        Φ_F.natDegree ≤ n ∧ V_AF.natDegree ≤ n ∧
        ctx = encodeOrbitValidCtxRaw P M_mat tightMask Φ_F V_AF c_AF d_A d_V
          C_bas C_inv c_C σ_isE a_lbl s_per x_init ∧
        Labels.Inside (2 ^ Labels.boxWidth P) a_lbl ∧
        0 < s_per ∧
        s_per ≤ Labels.volume n r (2 ^ Labels.boxWidth P) := by
  constructor
  · intro h
    have hval : (!(isValidOrbitValidCtxWord ctx).isEmpty) = true := by
      by_contra hnv
      have hne : (isValidOrbitValidCtxWord ctx).isEmpty = true := by
        cases h0 : (isValidOrbitValidCtxWord ctx).isEmpty <;> simp_all
      unfold ctxHeaderCheckWord at h
      rw [if_neg (by simp [hne])] at h; simp at h
    obtain ⟨n, r, P, M_mat, tightMask, Φ_F, V_AF, c_AF, d_A, d_V,
      C_bas, C_inv, c_C, σ_isE, a_lbl, s_per, x_init, hΦF, hVAF, rfl⟩ :=
      (isValidOrbitValidCtxWord_iff ctx).mp hval
    unfold ctxHeaderCheckWord at h
    rw [if_pos hval] at h
    simp only [encodeOrbitValidCtxRaw, ctxWp, ctxaLbl, ctxsPer, dropSnd, fst_pair, sndWord_pair,
      show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows],
      show snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r by simp [Decision.encodePackedRows],
      boxWidthWord_encodePackedRows, twoPowNatWord_unary, intOfNatWord_encodeNat,
      natAddWord_encodeNat, natPowUnaryWord_spec, natLtWord_encodeNat, natLeWord_encodeNat] at h
    rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true,
      not_isEmpty_boolWord, decide_eq_true_eq, not_isEmpty_boolWord, decide_eq_true_eq] at h
    rcases h with ⟨⟨hin, hpos⟩, hvol⟩
    rw [show encodeFinMatrix encodeInt a_lbl = encodeFinMatrix encodeInt (Matrix.of a_lbl) from rfl,
      labelsInsideWord_spec] at hin
    have hvol' : s_per ≤ Labels.volume n r (2 ^ Labels.boxWidth P) := by
      simpa [Labels.volume, two_mul] using hvol
    exact ⟨n, r, P, M_mat, tightMask, Φ_F, V_AF, c_AF, d_A, d_V,
      C_bas, C_inv, c_C, σ_isE, a_lbl, s_per, x_init, hΦF, hVAF, rfl, hin, hpos, hvol'⟩
  · rintro ⟨n, r, P, M_mat, tightMask, Φ_F, V_AF, c_AF, d_A, d_V,
      C_bas, C_inv, c_C, σ_isE, a_lbl, s_per, x_init, _, _, rfl, hin, hpos, hvol⟩
    have hval : (!(isValidOrbitValidCtxWord (encodeOrbitValidCtxRaw P M_mat tightMask Φ_F V_AF c_AF d_A d_V
        C_bas C_inv c_C σ_isE a_lbl s_per x_init)).isEmpty) = true := by
      unfold isValidOrbitValidCtxWord encodeOrbitValidCtxRaw
      have hwn : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by simp [Decision.encodePackedRows]
      have hwr : snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r := by simp [Decision.encodePackedRows]
      have hpr := (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
      have hm1 := (isValidIntMatrixWord_iff n n _).mpr ⟨M_mat, rfl⟩
      have hk1 := (isValidBoolVecWord_iff r _).mpr ⟨tightMask, rfl⟩
      have hp1 := isValidIntPolyWord_encode n Φ_F
      have hp2 := isValidIntPolyWord_encode n V_AF
      have hn1 := (isValidNatWord_eq_true_iff (encodeNat c_AF)).mpr (by simp)
      have hu1 := (isValidUnaryWord_iff_ex _).mpr ⟨d_A, rfl⟩
      have hu2 := (isValidUnaryWord_iff_ex _).mpr ⟨d_V, rfl⟩
      have hm2 := (isValidIntMatrixWord_iff n n _).mpr ⟨C_bas, rfl⟩
      have hm3 := (isValidIntMatrixWord_iff n n _).mpr ⟨C_inv, rfl⟩
      have hn2 := (isValidNatWord_eq_true_iff (encodeNat c_C)).mpr (by simp)
      have hk2 := (isValidBoolVecWord_iff r _).mpr ⟨σ_isE, rfl⟩
      have hm4 : (!(isValidIntMatrixWord (unary n) (unary r) (encodeFinMatrix encodeInt a_lbl)).isEmpty) = true :=
        (isValidIntMatrixWord_iff n r _).mpr ⟨Matrix.of a_lbl, rfl⟩
      have hn3 := (isValidNatWord_eq_true_iff (encodeNat s_per)).mpr (by simp)
      have hv1 := (isValidIntVecWord_iff n _).mpr ⟨x_init, rfl⟩
      simp [isPairChain14, ctxWp, ctxM, ctxMask, ctxPhiF, ctxVAF, ctxcAF, ctxdA, ctxdV,
        ctxCbas, ctxCinv, ctxcC, ctxSigmaIsE, ctxaLbl, ctxsPer, ctxxInit, dropSnd, isPair2,
        hpr, hwn, hwr, hm1, hk1, hp1, hp2, hn1, hu1, hu2, hm2, hm3, hn2, hk2, hm4, hn3, hv1]
    unfold ctxHeaderCheckWord
    rw [if_pos hval]
    simp only [encodeOrbitValidCtxRaw, ctxWp, ctxaLbl, ctxsPer, dropSnd, fst_pair, sndWord_pair,
      show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows],
      show snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r by simp [Decision.encodePackedRows],
      boxWidthWord_encodePackedRows, twoPowNatWord_unary, intOfNatWord_encodeNat,
      natAddWord_encodeNat, natPowUnaryWord_spec, natLtWord_encodeNat, natLeWord_encodeNat]
    rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true,
      not_isEmpty_boolWord, decide_eq_true_eq, not_isEmpty_boolWord, decide_eq_true_eq]
    rw [show encodeFinMatrix encodeInt a_lbl = encodeFinMatrix encodeInt (Matrix.of a_lbl) from rfl,
      labelsInsideWord_spec]
    refine ⟨⟨hin, hpos⟩, ?_⟩
    simpa [Labels.volume, two_mul] using hvol

/-- Explicit polynomial vertex bit-length bound for Savitch orbit vertices. -/
def vertLenRaw (n r B_max : ℕ) : ℕ :=
  let lenVec := n * (2 * B_max + 2)
  let lenMat := n * (2 * (r * (2 * B_max + 2)) + 2)
  let lenState := 2 * lenMat + 2 + 2 * lenVec + 2 + lenVec
  4 + 2 * lenState + 2 + 2 * lenVec + 2 + lenVec

/-- Unary computation of `vertLenRaw` from `ctx`. -/
def ctxVertLenWord (ctx : Word) : Word :=
  let wp := ctxWp ctx
  let wn := fst3 wp
  let wr := snd3 wp
  let wBmax := boxWidthWord wp ++
    unary (edgeWitnessWidthPoly.eval wp.length) ++
    unary (quotStateWidthPoly.eval wp.length) ++
    unary (aStateWidthPoly.eval wp.length) ++ [true, true]
  let w2B2 := wBmax ++ wBmax ++ [true, true]
  let wlenVec := unaryMulWord wn w2B2
  let wlenMat := unaryMulWord wn (unaryMulWord wr w2B2 ++ unaryMulWord wr w2B2 ++ [true, true])
  let wState := wlenMat ++ wlenMat ++ [true, true] ++ wlenVec ++ wlenVec ++ [true, true] ++ wlenVec
  [true, true, true, true] ++ wState ++ wState ++ [true, true] ++ wlenVec ++ wlenVec ++ [true, true] ++ wlenVec

theorem polyTime_ctxVertLenWord (kit : PolyTimeKit) {fctx : Word → Word} (hctx : TMPolyTime fctx) :
    TMPolyTime (fun x => ctxVertLenWord (fctx x)) := by
  have hwp := polyTime_ctxWp kit hctx
  have hwn := polyTime_fst3 kit hwp
  have hwr := polyTime_snd3 kit hwp
  have hwBmax := kit.append (kit.append (kit.append (kit.append (polyTime_boxWidth kit hwp)
    (polyTime_unaryPolyEval_comp kit edgeWitnessWidthPoly hwp))
    (polyTime_unaryPolyEval_comp kit quotStateWidthPoly hwp))
    (polyTime_unaryPolyEval_comp kit aStateWidthPoly hwp)) (kit.const [true, true])
  have hw2B2 := kit.append (kit.append hwBmax hwBmax) (kit.const [true, true])
  have hwlenVec := polyTime_unaryMul kit hwn hw2B2
  have hwR := polyTime_unaryMul kit hwr hw2B2
  have hwlenMat := polyTime_unaryMul kit hwn (kit.append (kit.append hwR hwR) (kit.const [true, true]))
  have hwState := kit.append (kit.append (kit.append (kit.append (kit.append (kit.append
    hwlenMat hwlenMat) (kit.const [true, true])) hwlenVec) hwlenVec) (kit.const [true, true])) hwlenVec
  exact kit.append (kit.append (kit.append (kit.append (kit.append (kit.append (kit.append
    (kit.const [true, true, true, true]) hwState) hwState) (kit.const [true, true]))
    hwlenVec) hwlenVec) (kit.const [true, true])) hwlenVec

def ctxVertLen (ctx : Word) : ℕ :=
  (ctxVertLenWord ctx).length

theorem ctxVertLen_encode {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (tightMask : Fin r → Bool) (Φ_F V_AF : ℤ[X]) (c_AF d_A d_V : ℕ)
    (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ) (σ_isE : Fin r → Bool)
    (a_lbl : Labels.Label n r) (s_per : ℕ) (x_init : Fin n → ℤ) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    ctxVertLen (encodeOrbitValidCtxRaw P M_mat tightMask Φ_F V_AF c_AF d_A d_V
        C_bas C_inv c_C σ_isE a_lbl s_per x_init) =
      vertLenRaw n r (Labels.boxWidth P + edgeWitnessWidthPoly.eval L +
        quotStateWidthPoly.eval L + aStateWidthPoly.eval L + 2) := by
  unfold ctxVertLen ctxVertLenWord encodeOrbitValidCtxRaw vertLenRaw
  simp only [ctxWp, fst_pair,
    show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows],
    show snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r by simp [Decision.encodePackedRows],
    boxWidthWord_encodePackedRows]
  rw [show ([true, true, true, true] : Word) = unary 4 from rfl,
    show ([true, true] : Word) = unary 2 from rfl]
  simp only [unary_add_u, unaryMulWord_unary, List.length_append, length_unary]
  ring

end OrbitValidContext

end SLC.Unconditional.P65OrbitLoop
end