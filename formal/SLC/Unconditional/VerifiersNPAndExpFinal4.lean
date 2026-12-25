import SLC.Unconditional.VerifiersNPAndExpFinal3

/-!
# Complexity Membership Verifiers A (Final Module 4: Integer Depth `EXPTIME` Loop & Exports)

Proves `InEXPTIME Turing.turingCostModel` for:
- `SLC.Master.intDepthLeLang`,
- `SLC.Complexity.Thresholds.integerDepthThresholdLang`.
-/

namespace SLC.Unconditional.VerifiersA

open Matrix Finset
open SLC.Complexity
open SLC.Complexity.Decision
open SLC.Complexity.AlgebraicOrbits
open SLC.Unconditional
open SLC.Unconditional.Arith

section IntEdgeCheckAndLengths

private def intEdgeValidRowCand (p : Word) : Word :=
  let wPair := fst p
  let wEdge := fst wPair
  let wRows := sndWord wPair
  let ui := sndWord p
  let wRow := listGetWord ui wRows
  let wc := fst3 wRow
  let wa := snd3 wRow
  let wb := thd3 wRow
  let wa_e := fst wEdge
  let wb_e := sndWord wEdge
  intLeWord wc (intAddWord (intDotWord wa wa_e) (intDotWord wb wb_e))

private theorem polyTime_intEdgeValidRowCand (kit : PolyTimeKit) :
    TMPolyTime intEdgeValidRowCand := by
  have hwPair := kit.fst
  have wEdge := kit.comp kit.fst hwPair
  have wRows := kit.comp kit.snd hwPair
  have ui := kit.snd
  have wRow := polyTime_listGet kit ui wRows
  have wc := polyTime_fst3 kit wRow
  have wa := polyTime_snd3 kit wRow
  have wb := polyTime_thd3 kit wRow
  have wa_e := kit.comp kit.fst wEdge
  have wb_e := kit.comp kit.snd wEdge
  exact polyTime_intLe kit wc
    (polyTime_intAdd kit (polyTime_intDot kit wa wa_e) (polyTime_intDot kit wb wb_e))

private def intEdgeValidWord (uR wRows wEdge : Word) : Word :=
  boolWord (ofFnUnaryWithWord intEdgeValidRowCand uR (pair wEdge wRows) ==
    ofFnUnaryWord (fun _ => [true]) uR)

private theorem polyTime_intEdgeValid (kit : PolyTimeKit) {fR fRows fEdge : Word → Word}
    (hR : TMPolyTime fR) (hRows : TMPolyTime fRows) (hEdge : TMPolyTime fEdge) :
    TMPolyTime (fun x => intEdgeValidWord (fR x) (fRows x) (fEdge x)) := by
  refine tmpoly_congr (fun x => ?_) (kit.ite (kit.wordEq
    (polyTime_ofFnUnaryWith2 kit (polyTime_intEdgeValidRowCand kit) hR (kit.pair_fun hEdge hRows))
    (polyTime_ofFnUnary kit (kit.const [true]) hR)) (kit.const [true]) (kit.const []))
  unfold intEdgeValidWord boolWord
  cases (ofFnUnaryWithWord intEdgeValidRowCand (fR x) (pair (fEdge x) (fRows x)) ==
    ofFnUnaryWord (fun _ => [true]) (fR x)) <;> rfl

open Classical in
private theorem intEdgeValidWord_eq {n r : ℕ} (P : Rows n r)
    (z : SLC.IntegerHull.ZEdge n) :
    intEdgeValidWord (unary r) (thd3 (encodePackedRows ⟨n, r, P⟩)) (encodeZEdge z) =
      boolWord (decide (SLC.IntegerHull.valid P z)) := by
  have hwRows : thd3 (encodePackedRows ⟨n, r, P⟩) =
      encodeList (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)
        (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i)) := by
    simp [encodePackedRows, thd3, fst_pair, sndWord_pair]
  have hrow_eval : ofFnUnaryWithWord intEdgeValidRowCand (unary r)
      (pair (encodeZEdge z) (thd3 (encodePackedRows ⟨n, r, P⟩))) =
      encodeList id (List.ofFn fun i : Fin r => boolWord (decide (P.rhs i ≤ P.lhs i z))) := by
    rw [ofFnUnaryWithWord_eq]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi_lt : i < r := by simpa using hi
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_ofFn, Fin.coe_cast]
      let pi : Fin r := ⟨i, hi_lt⟩
      change intEdgeValidRowCand _ = boolWord (decide (P.rhs pi ≤ P.lhs pi z))
      unfold intEdgeValidRowCand
      dsimp only
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair, hwRows,
        encodeList_eq_encodeList_id (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2),
        listGetWord_encodeList i _ (by simp; exact hi_lt), List.getElem_map, List.getElem_ofFn]
      unfold encodeRow encodeZEdge
      rw [fst3_pair3, snd3_pair3, thd3_pair3, fst_pair, sndWord_pair,
        intDotWord_encodeFinVec, intDotWord_encodeFinVec, intAddWord_encodeInt, intLeWord_encodeInt]
      congr 2
      rw [Rows.lhs_eq]
  unfold intEdgeValidWord
  rw [hrow_eval, ofFnUnaryWord_eq]
  by_cases hv : SLC.IntegerHull.valid P z
  · have hok : ∀ i : Fin r, P.rhs i ≤ P.lhs i z := fun i => hv i
    have heq : (List.ofFn fun i : Fin r => boolWord (decide (P.rhs i ≤ P.lhs i z))) =
        (List.finRange r).map (fun _ : Fin r => ([true] : Word)) := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hi_lt : i < r := by simpa using hi
        simp [hok ⟨i, hi_lt⟩]
    rw [heq, beq_self_eq_true, decide_eq_true hv]
  · have hne_list : (List.ofFn fun i : Fin r => boolWord (decide (P.rhs i ≤ P.lhs i z))) ≠
        (List.finRange r).map (fun _ : Fin r => ([true] : Word)) := by
      intro heq
      apply hv
      intro i
      have hget := congrArg (fun l : List Word => l[i.val]?) heq
      rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp)] at hget
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_finRange, Fin.eta,
        Option.some.injEq] at hget
      by_contra hnot
      simp [hnot, boolWord] at hget
    have hne : encodeList id (List.ofFn fun i : Fin r => boolWord (decide (P.rhs i ≤ P.lhs i z))) ≠
        encodeList id ((List.finRange r).map (fun _ : Fin r => ([true] : Word))) := by
      intro h
      have hd := congrArg (decodeList (some : Word → Option Word)) h
      rw [decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl),
        decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)] at hd
      injection hd with hd
      exact hne_list hd
    have hbeq : (encodeList id (List.ofFn fun i : Fin r => boolWord (decide (P.rhs i ≤ P.lhs i z))) ==
        encodeList id ((List.finRange r).map (fun _ : Fin r => ([true] : Word)))) = false :=
      beq_false_of_ne hne
    rw [hbeq, decide_eq_false hv]

private lemma length_encodeNat_le_of_lt {m E : ℕ} (hm : m < 2 ^ E) :
    (encodeNat m).length ≤ E + 1 := by
  rw [length_encodeNat]
  by_cases hm0 : m = 0
  · subst hm0; simp
  · have hlog : m.log2 < E := (Nat.log2_lt hm0).mpr hm
    omega

private lemma length_encodeInt_le {E : ℕ} {v : ℤ} (hv : v.natAbs < 2 ^ E) :
    (encodeInt v).length ≤ E + 2 := by
  have hlen := length_encodeNat v.natAbs
  have hnat := length_encodeNat_le_of_lt hv
  unfold encodeInt
  simp only [List.length_cons, length_natToBits]
  rw [length_encodeNat] at hnat
  omega

private lemma length_encodeList_le {α : Type} (enc : α → Word) (M : ℕ) :
    ∀ l : List α, (∀ a ∈ l, (enc a).length ≤ M) →
      (encodeList enc l).length ≤ l.length * (2 * M + 2) := by
  intro l h
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [encodeList, length_pair, List.length_cons]
    have ha : (enc a).length ≤ M := h a (by simp)
    have has := ih (fun b hb => h b (by simp [hb]))
    have hmul : (as.length + 1) * (2 * M + 2) = as.length * (2 * M + 2) + (2 * M + 2) := by ring
    omega

private lemma length_encodeZEdge_le {n E : ℕ} {z : SLC.IntegerHull.ZEdge n}
    (hz : SLC.IntegerHull.Box.Fits E z) :
    (encodeZEdge z).length ≤ 6 * n * (E + 3) + 2 := by
  unfold encodeZEdge
  rw [length_pair]
  have h1 : (encodeList encodeInt (List.ofFn z.1)).length ≤ n * (2 * (E + 2) + 2) := by
    have := length_encodeList_le encodeInt (E + 2) (List.ofFn z.1) (fun v hv => by
      rw [List.mem_ofFn] at hv
      obtain ⟨j, rfl⟩ := hv
      exact length_encodeInt_le (hz.1 j))
    simpa using this
  have h2 : (encodeList encodeInt (List.ofFn z.2)).length ≤ n * (2 * (E + 2) + 2) := by
    have := length_encodeList_le encodeInt (E + 2) (List.ofFn z.2) (fun v hv => by
      rw [List.mem_ofFn] at hv
      obtain ⟨j, rfl⟩ := hv
      exact length_encodeInt_le (hz.2 j))
    simpa using this
  have hmul : 2 * (n * (2 * (E + 2) + 2)) + n * (2 * (E + 2) + 2) + 2 = 6 * n * (E + 3) + 2 := by ring
  omega

private lemma encodeZEdge_injective {n : ℕ} : Function.Injective (@encodeZEdge n) := by
  intro a b h
  have hd := congrArg (decodeZEdge n) h
  rw [decodeZEdge_encodeZEdge, decodeZEdge_encodeZEdge] at hd
  exact Option.some.inj hd

end IntEdgeCheckAndLengths

section IntThreshEXPTIME

def intThreshStep (s : Word) : Word :=
  let x := fst s
  let st := sndWord s
  let uK := fst3 st
  let idx_bin := snd3 st
  let wv := thd3 st
  if !(isValidThresholdInputWord x).isEmpty then
    let px := fst x
    let uN := fst3 px
    let uR := snd3 px
    let wRows := thd3 px
    let wk := sndWord x
    let uK' := if !(natLtWord (unaryToEncodeNatWord uK) wk).isEmpty then true :: uK else uK
    let uE := edgeBitsUnaryWord uN (unary x.length)
    let wBound := pow2Word (lpUnaryMulWord (uN ++ uN) (true :: uE))
    if !(natLtWord idx_bin wBound).isEmpty then
      let wEdge := decodeZEdgeWord uN uE idx_bin
      let wv' := if !(intEdgeValidWord uR wRows wEdge).isEmpty then pair wEdge wv else wv
      pair x (pair3 uK' (natAddWord idx_bin [true]) wv')
    else pair x (pair3 uK' idx_bin wv)
  else s

private theorem polyTime_intThreshStep (kit : PolyTimeKit) : TMPolyTime intThreshStep := by
  have hx := kit.fst
  have st := kit.snd
  have uK := polyTime_fst3 kit st
  have idx_bin := polyTime_snd3 kit st
  have wv := polyTime_thd3 kit st
  have hval := polyTime_isValidThresholdInput kit hx
  have px := kit.comp kit.fst hx
  have uN := polyTime_fst3 kit px
  have uR := polyTime_snd3 kit px
  have wRows := polyTime_thd3 kit px
  have wk := kit.comp kit.snd hx
  have uK' := kit.ite (polyTime_natLt kit (polyTime_unaryToEncodeNat kit uK) wk)
    (kit.comp (kit.cons true) uK) uK
  have uE := polyTime_edgeBitsUnary kit uN (kit.comp kit.unaryLen hx)
  have wBound := polyTime_pow2Word kit
    (polyTime_lpUnaryMul kit (kit.append uN uN) (kit.comp (kit.cons true) uE))
  have wEdge := polyTime_decodeZEdge kit uN uE idx_bin
  have wv' := kit.ite (polyTime_intEdgeValid kit uR wRows wEdge)
    (kit.pair_fun wEdge wv) wv
  have b1 := kit.pair_fun hx (polyTime_pair3 kit uK' (polyTime_natAdd kit idx_bin (kit.const [true])) wv')
  have b0 := kit.pair_fun hx (polyTime_pair3 kit uK' idx_bin wv)
  have body := kit.ite (polyTime_natLt kit idx_bin wBound) b1 b0
  refine tmpoly_congr (fun s => ?_) (kit.ite hval body kit.id)
  unfold intThreshStep
  simp only [not_isEmpty_ite_bool]

def intThreshFinalWord (isMaster : Bool) (s : Word) : Word :=
  let x := fst s
  let st := sndWord s
  let uK := fst3 st
  let wv := thd3 st
  if !(isValidThresholdInputWord x).isEmpty then
    if uK.isEmpty then
      if isMaster then []
      else if wv.isEmpty then [true] else []
    else
      let px := fst x
      let uN := fst3 px
      let uR := snd3 px
      let wRows := thd3 px
      let uS := listLengthUnaryWord wv
      let wQ := intBuildQWord uN uR wRows uS wv
      boolWord (ratLPFeasibleWord (buildChainLPWord true wQ uK)).isEmpty
  else []

private theorem polyTime_intThreshFinal (kit : PolyTimeKit) (isMaster : Bool) :
    TMPolyTime (intThreshFinalWord isMaster) := by
  have hx := kit.fst
  have st := kit.snd
  have uK := polyTime_fst3 kit st
  have wv := polyTime_thd3 kit st
  have hval := polyTime_isValidThresholdInput kit hx
  have px := kit.comp kit.fst hx
  have uN := polyTime_fst3 kit px
  have uR := polyTime_snd3 kit px
  have wRows := polyTime_thd3 kit px
  have uS := polyTime_listLengthUnary kit wv
  have wQ := polyTime_intBuildQ kit uN uR wRows uS wv
  have hLP := kit.comp (polyTime_ratLPFeasibleWord kit) (polyTime_buildChainLP kit true wQ uK)
  have hPos := kit.ite (kit.comp kit.isEmpty hLP) (kit.const [true]) (kit.const [])
  have hZero : TMPolyTime (fun s => if isMaster then ([] : Word) else if (thd3 (sndWord s)).isEmpty then [true] else []) :=
    if hm : isMaster then
      tmpoly_congr (fun _ => by simp [hm]) (kit.const [])
    else
      tmpoly_congr (fun s => by simp [hm])
        (kit.ite (kit.comp kit.isEmpty wv) (kit.const [true]) (kit.const []))
  refine tmpoly_congr (fun s => ?_) (kit.ite hval (kit.ite (kit.comp kit.isEmpty uK) hZero hPos) (kit.const []))
  unfold intThreshFinalWord
  simp only [not_isEmpty_ite_bool, boolWord]

private lemma intThreshStep_iter_invalid (x : Word)
    (hx : (isValidThresholdInputWord x).isEmpty = true) :
    ∀ t, (intThreshStep^[t]) (pair x (pair3 [] [false] [])) = pair x (pair3 [] [false] []) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold intThreshStep
    dsimp only
    rw [fst_pair, hx, Bool.not_true, if_neg (by simp)]

private lemma intThreshStep_iter_valid {n r : ℕ} (P : Rows n r) (k : ℕ) (t : ℕ) :
    let x := Thresholds.encodeThresholdInput (⟨n, r, P⟩, k)
    let E := SLC.IntegerHull.Box.edgeBits n x.length x.length
    let B := 2 ^ (2 * n * (E + 1))
    ∃ edges : List (SLC.IntegerHull.ZEdge n),
      edges.length ≤ min t B ∧
      (∀ z ∈ edges, SLC.IntegerHull.valid P z ∧ SLC.IntegerHull.Box.Fits E z) ∧
      (∀ j < min t B,
        ∀ z : SLC.IntegerHull.ZEdge n,
          decodeZEdgeWord (unary n) (unary E) (encodeNat j) = encodeZEdge z →
          SLC.IntegerHull.valid P z → z ∈ edges) ∧
      (intThreshStep^[t]) (pair x (pair3 [] [false] [])) =
        pair x (pair3 (unary (min t k)) (encodeNat (min t B)) (encodeList encodeZEdge edges)) := by
  intro x E B
  have hval : (!(isValidThresholdInputWord x).isEmpty) = true :=
    (isValidThresholdInputWord_iff x).mpr ⟨n, r, P, k, rfl⟩
  have hfst : fst x = encodePackedRows ⟨n, r, P⟩ := fst_pair _ _
  have hsnd : sndWord x = encodeNat k := sndWord_pair _ _
  have huN : fst3 (fst x) = unary n := by rw [hfst]; simp [encodePackedRows, fst3, fst_pair]
  have huR : snd3 (fst x) = unary r := by rw [hfst]; simp [encodePackedRows, snd3, fst_pair, sndWord_pair]
  have hwRows : thd3 (fst x) = thd3 (encodePackedRows ⟨n, r, P⟩) := by rw [hfst]
  have huE : edgeBitsUnaryWord (unary n) (unary x.length) = unary E :=
    edgeBitsUnaryWord_unary n x.length
  have hwBound : pow2Word (lpUnaryMulWord (unary n ++ unary n) (true :: unary E)) = encodeNat B := by
    rw [unary_add, show n + n = 2 * n by omega,
      show true :: unary E = unary (E + 1) from List.replicate_succ.symm,
      lpUnaryMulWord_unary, pow2Word_unary]
  induction t with
  | zero =>
    refine ⟨[], by simp, fun _ hz => by simp at hz, fun j hj => by simp at hj, ?_⟩
    simp [unary, show encodeNat 0 = [false] from rfl]
  | succ t ih =>
    obtain ⟨edges, hlen, hok, hcov, hst⟩ := ih
    rw [Function.iterate_succ_apply', hst]
    unfold intThreshStep
    dsimp only
    rw [fst_pair, sndWord_pair, fst3_pair3, snd3_pair3, thd3_pair3, hval, if_pos rfl,
      huN, huR, hwRows, hsnd, huE, hwBound, unaryToEncodeNatWord_unary]
    simp only [natLtWord_encodeNat]
    have hK_eq : (if !(boolWord (decide (min t k < k))).isEmpty then true :: unary (min t k) else unary (min t k)) =
        unary (min (t + 1) k) := by
      rw [not_isEmpty_boolWord]
      by_cases htk : t < k
      · have hmin : min t k < k := by omega
        rw [if_pos (by simp [hmin]), show min (t + 1) k = min t k + 1 by omega]
        rfl
      · have hmin : ¬ min t k < k := by omega
        rw [if_neg (by simp [hmin]), show min (t + 1) k = min t k by omega]
    rw [hK_eq, not_isEmpty_boolWord]
    by_cases htB : t < B
    · have hminB : min t B < B := by omega
      have hminB_succ : min (t + 1) B = min t B + 1 := by omega
      have hmin_eq : min t B = t := Nat.min_eq_left htB.le
      rw [if_pos (by simp [hminB]), hmin_eq]
      obtain ⟨z0, hz0_fit, hz0_dec⟩ := decodeZEdgeWord_unary n E (encodeNat t)
      rw [hz0_dec, intEdgeValidWord_eq, not_isEmpty_boolWord]
      have hadd1 : natAddWord (encodeNat t) [true] = encodeNat (t + 1) := by
        simpa [show encodeNat 1 = [true] from rfl] using natAddWord_encodeNat t 1
      rw [hadd1, ← hmin_eq, ← hminB_succ]
      by_cases hv0 : SLC.IntegerHull.valid P z0
      · refine ⟨z0 :: edges, ?_, ?_, ?_, ?_⟩
        · simp only [List.length_cons, hminB_succ]; omega
        · intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact ⟨hv0, hz0_fit⟩
          · exact hok z hz
        · intro j hj z hdec hzv
          rw [hminB_succ, hmin_eq] at hj
          by_cases hjt : j < t
          · exact List.mem_cons_of_mem _ (hcov j (by omega) z hdec hzv)
          · have hj_eq : j = t := by omega
            subst hj_eq
            rw [hz0_dec] at hdec
            have hzeq := encodeZEdge_injective hdec
            subst hzeq
            exact List.mem_cons_self
        · simp [hv0, encodeList]
      · refine ⟨edges, ?_, hok, ?_, ?_⟩
        · omega
        · intro j hj z hdec hzv
          rw [hminB_succ, hmin_eq] at hj
          by_cases hjt : j < t
          · exact hcov j (by omega) z hdec hzv
          · have hj_eq : j = t := by omega
            subst hj_eq
            rw [hz0_dec] at hdec
            have hzeq := encodeZEdge_injective hdec
            subst hzeq
            exact absurd hzv hv0
        · simp [hv0]
    · have hminB : ¬ min t B < B := by omega
      have hminB_succ : min (t + 1) B = min t B := by omega
      rw [if_neg (by simp [hminB]), hminB_succ]
      refine ⟨edges, by omega, hok, fun j hj => hcov j (by omega), rfl⟩

private noncomputable def intThreshSpacePoly : Polynomial ℕ :=
  Polynomial.C 400 * Polynomial.X ^ 3 + Polynomial.C 400 * Polynomial.X ^ 2 +
    Polynomial.C 400 * Polynomial.X + Polynomial.C 400

private lemma intThreshSpacePoly_eval (L : ℕ) :
    intThreshSpacePoly.eval L = 400 * L ^ 3 + 400 * L ^ 2 + 400 * L + 400 := by
  simp [intThreshSpacePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]

private lemma edgeBits_self_eq (L : ℕ) :
    SLC.IntegerHull.Box.edgeBits L L L = 20 * L ^ 2 + 18 * L + 3 := by
  unfold SLC.IntegerHull.Box.edgeBits SLC.IntegerHull.Box.rayExponent
  ring

private lemma intThreshStep_len_le :
    ∀ x i, i ≤ 2 ^ intExpBits x →
      ((intThreshStep^[i]) (pair x (pair3 [] [false] []))).length ≤
        2 ^ intThreshSpacePoly.eval x.length := by
  intro x i _
  set L := x.length
  rw [intThreshSpacePoly_eval L]
  by_cases hv : (!(isValidThresholdInputWord x).isEmpty) = true
  · obtain ⟨n, r, P, k, rfl⟩ := (isValidThresholdInputWord_iff x).mp hv
    have hcb := Thresholds.encodeThresholdInput_converse_bounds P k
    have hnL : n ≤ L := hcb.2.2.2.1
    have hkL : k < 2 ^ L := hcb.1
    set E := SLC.IntegerHull.Box.edgeBits n L L
    set B := 2 ^ (2 * n * (E + 1))
    obtain ⟨edges, hlen, hok, _, hst⟩ := intThreshStep_iter_valid P k i
    rw [hst]
    change (pair _ (pair (unary (min i k)) (pair (encodeNat (min i B)) (encodeList encodeZEdge edges)))).length ≤ _
    rw [length_pair, length_pair, length_pair, length_unary]
    have hE_le : E ≤ SLC.IntegerHull.Box.edgeBits L L L := edgeBits_mono_n hnL
    have hE_val : E ≤ 20 * L ^ 2 + 18 * L + 3 := by rw [← edgeBits_self_eq L]; exact hE_le
    have hmin_k : min i k ≤ 2 ^ L := (Nat.min_le_right i k).trans hkL.le
    have hB_exp : 2 * n * (E + 1) ≤ 40 * L ^ 3 + 36 * L ^ 2 + 8 * L := by
      have h1 : 2 * n ≤ 2 * L := by omega
      have h2 : E + 1 ≤ 20 * L ^ 2 + 18 * L + 4 := by omega
      calc 2 * n * (E + 1) ≤ (2 * L) * (20 * L ^ 2 + 18 * L + 4) := Nat.mul_le_mul h1 h2
        _ = 40 * L ^ 3 + 36 * L ^ 2 + 8 * L := by ring
    have hB_le : B ≤ 2 ^ (40 * L ^ 3 + 36 * L ^ 2 + 8 * L) :=
      Nat.pow_le_pow_right (by decide) hB_exp
    have hmin_B_lt : min i B < 2 ^ (40 * L ^ 3 + 36 * L ^ 2 + 8 * L + 1) := by
      have hpow : 2 ^ (40 * L ^ 3 + 36 * L ^ 2 + 8 * L) < 2 ^ (40 * L ^ 3 + 36 * L ^ 2 + 8 * L + 1) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      exact (Nat.min_le_right i B).trans_lt (hB_le.trans_lt hpow)
    have hlogB : (encodeNat (min i B)).length ≤ 40 * L ^ 3 + 36 * L ^ 2 + 8 * L + 2 :=
      length_encodeNat_le_of_lt hmin_B_lt
    have hedge_m : ∀ z ∈ edges, (encodeZEdge z).length ≤ 120 * L ^ 3 + 108 * L ^ 2 + 36 * L + 2 := by
      intro z hz
      have hfit : SLC.IntegerHull.Box.Fits E z := (hok z hz).2
      have h1 : (encodeZEdge z).length ≤ 6 * n * (E + 3) + 2 := length_encodeZEdge_le hfit
      have h2 : 6 * n * (E + 3) ≤ 6 * L * (20 * L ^ 2 + 18 * L + 6) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 6 hnL) (by omega)
      have h3 : 6 * L * (20 * L ^ 2 + 18 * L + 6) = 120 * L ^ 3 + 108 * L ^ 2 + 36 * L := by ring
      omega
    have hwv_len : (encodeList encodeZEdge edges).length ≤
        edges.length * (240 * L ^ 3 + 216 * L ^ 2 + 72 * L + 6) := by
      have := length_encodeList_le encodeZEdge (120 * L ^ 3 + 108 * L ^ 2 + 36 * L + 2) edges hedge_m
      have hmul : 2 * (120 * L ^ 3 + 108 * L ^ 2 + 36 * L + 2) + 2 =
          240 * L ^ 3 + 216 * L ^ 2 + 72 * L + 6 := by ring
      rwa [hmul] at this
    have hed_le : edges.length ≤ 2 ^ (40 * L ^ 3 + 36 * L ^ 2 + 8 * L) :=
      hlen.trans ((Nat.min_le_right i B).trans hB_le)
    have hwv_le : (encodeList encodeZEdge edges).length ≤
        2 ^ (40 * L ^ 3 + 36 * L ^ 2 + 8 * L) * (240 * L ^ 3 + 216 * L ^ 2 + 72 * L + 6) :=
      hwv_len.trans (Nat.mul_le_mul_right _ hed_le)
    have h2L_le : 2 ^ L ≤ 2 ^ (40 * L ^ 3 + 36 * L ^ 2 + 8 * L) := by
      refine Nat.pow_le_pow_right (by decide) ?_
      have : L ≤ 8 * L := by omega
      omega
    have hL_le_pow : L ≤ 2 ^ (40 * L ^ 3 + 36 * L ^ 2 + 8 * L) :=
      (Nat.lt_two_pow_self).le.trans h2L_le
    have h1_le_pow : 1 ≤ 2 ^ (40 * L ^ 3 + 36 * L ^ 2 + 8 * L) := Nat.one_le_two_pow
    have hpoly_le : (L ^ 3 : ℕ) ≤ 2 ^ (40 * L ^ 3 + 36 * L ^ 2 + 8 * L) := by
      have : L ^ 3 ≤ 40 * L ^ 3 := by omega
      exact this.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    have hpoly2_le : (L ^ 2 : ℕ) ≤ 2 ^ (40 * L ^ 3 + 36 * L ^ 2 + 8 * L) := by
      have : L ^ 2 ≤ 36 * L ^ 2 := by omega
      exact this.trans ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by decide) (by omega)))
    set P0 := 2 ^ (40 * L ^ 3 + 36 * L ^ 2 + 8 * L)
    set Q0 := 240 * L ^ 3 + 216 * L ^ 2 + 72 * L + 200
    have hconst1 : 2 * L + 2 + (2 * (encodeNat (min i B)).length + 2 + 2) ≤ P0 * 190 := by
      have h1 : 2 * L + 2 + (2 * (encodeNat (min i B)).length + 2 + 2) ≤
          80 * L ^ 3 + 72 * L ^ 2 + 18 * L + 10 := by omega
      have hp1 : 80 * L ^ 3 ≤ 80 * P0 := Nat.mul_le_mul_left 80 hpoly_le
      have hp2 : 72 * L ^ 2 ≤ 72 * P0 := Nat.mul_le_mul_left 72 hpoly2_le
      have hp3 : 18 * L ≤ 18 * P0 := Nat.mul_le_mul_left 18 hL_le_pow
      have hp4 : 10 ≤ 10 * P0 := by omega
      calc 2 * L + 2 + (2 * (encodeNat (min i B)).length + 2 + 2)
          ≤ 80 * L ^ 3 + 72 * L ^ 2 + 18 * L + 10 := h1
        _ ≤ 80 * P0 + 72 * P0 + 18 * P0 + 10 * P0 := by omega
        _ ≤ P0 * 190 := by ring_nf; omega
    have h2k : 2 * min i k ≤ P0 * 2 := by
      have := hmin_k.trans h2L_le
      dsimp only [P0] at *; omega
    have hsum_le : 2 * L + 2 + (2 * min i k + 2 + (2 * (encodeNat (min i B)).length + 2 +
        (encodeList encodeZEdge edges).length)) ≤ P0 * Q0 := by
      have hw : (encodeList encodeZEdge edges).length ≤ P0 * (240 * L ^ 3 + 216 * L ^ 2 + 72 * L + 6) :=
        hwv_le
      have hmul : P0 * Q0 = P0 * (240 * L ^ 3 + 216 * L ^ 2 + 72 * L + 6) + P0 * 190 + P0 * 2 + P0 * 2 := by
        dsimp only [Q0]; ring
      omega
    have hQ0_le : Q0 ≤ 2 ^ Q0 := (Nat.lt_two_pow_self).le
    have hprod : P0 * Q0 ≤ 2 ^ (280 * L ^ 3 + 252 * L ^ 2 + 80 * L + 200) := by
      calc P0 * Q0 ≤ P0 * 2 ^ Q0 := Nat.mul_le_mul_left P0 hQ0_le
        _ = 2 ^ ((40 * L ^ 3 + 36 * L ^ 2 + 8 * L) + Q0) :=
            (pow_add 2 (40 * L ^ 3 + 36 * L ^ 2 + 8 * L) Q0).symm
        _ = 2 ^ (280 * L ^ 3 + 252 * L ^ 2 + 80 * L + 200) :=
            congrArg (fun e => (2 : ℕ) ^ e) (by dsimp only [Q0]; ring)
    have hexp1 : 280 * L ^ 3 + 252 * L ^ 2 + 80 * L + 200 ≤ 400 * L ^ 3 + 400 * L ^ 2 + 400 * L + 400 := by
      have h3 : 280 * L ^ 3 ≤ 400 * L ^ 3 := Nat.mul_le_mul_right _ (by decide)
      have h2 : 252 * L ^ 2 ≤ 400 * L ^ 2 := Nat.mul_le_mul_right _ (by decide)
      omega
    exact hsum_le.trans (hprod.trans (Nat.pow_le_pow_right (by decide) hexp1))
  · have hve : (isValidThresholdInputWord x).isEmpty = true := by
      cases h0 : (isValidThresholdInputWord x).isEmpty <;> simp_all
    rw [intThreshStep_iter_invalid x hve i]
    change (pair x (pair [] (pair [false] []))).length ≤ _
    rw [length_pair, length_pair, length_pair]
    simp only [List.length_nil, List.length_singleton]
    have hL : L < 2 ^ L := Nat.lt_two_pow_self
    have h1 : 2 * L + 2 + (2 * 0 + 2 + (2 * 1 + 2 + 0)) ≤ 2 ^ (L + 4) := by
      have hpow : 2 ^ (L + 4) = 16 * 2 ^ L := by rw [pow_add, mul_comm]; norm_num
      omega
    have hexp2 : L + 4 ≤ 400 * L ^ 3 + 400 * L ^ 2 + 400 * L + 400 := by omega
    exact h1.trans (Nat.pow_le_pow_right (by decide) hexp2)

private lemma intThresh_loop_eq (isMaster : Bool) (x : Word) :
    (!(intThreshFinalWord isMaster ((intThreshStep^[2 ^ intExpBits x]) (pair x (pair3 [] [false] [])))).isEmpty) = true ↔
      ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
        x = Thresholds.encodeThresholdInput (⟨n, r, P⟩, k) ∧
        (if isMaster then 1 ≤ k ∧ SLC.IntegerHull.IntegerRank P.Step (k - 1)
         else SLC.IntegerHull.IntegerDepth P.Step k) := by
  by_cases hv : (!(isValidThresholdInputWord x).isEmpty) = true
  · obtain ⟨n, r, P, k, rfl⟩ := (isValidThresholdInputWord_iff x).mp hv
    set w := Thresholds.encodeThresholdInput (⟨n, r, P⟩, k)
    have hcb := Thresholds.encodeThresholdInput_converse_bounds P k
    have hk_lt : k < 2 ^ w.length := hcb.1
    have hnL : n ≤ w.length := hcb.2.2.2.1
    have hr_lt : r < 2 ^ w.length := hcb.2.2.2.2.2.1
    have hht : SLC.IntegerHull.Box.Height P (2 ^ w.length) := hcb.2.2.2.2.2.2.1
    set E := SLC.IntegerHull.Box.edgeBits n w.length w.length
    set B := 2 ^ (2 * n * (E + 1))
    have hk_exp : k ≤ 2 ^ intExpBits w := by
      refine hk_lt.le.trans (Nat.pow_le_pow_right (by decide) ?_)
      unfold intExpBits; omega
    have hB_exp : B ≤ 2 ^ intExpBits w := by
      refine Nat.pow_le_pow_right (by decide) ?_
      have hE_le : E ≤ SLC.IntegerHull.Box.edgeBits w.length w.length w.length := edgeBits_mono_n hnL
      have h1 : 2 * n * (E + 1) ≤ 2 * w.length * (SLC.IntegerHull.Box.edgeBits w.length w.length w.length + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnL) (by omega)
      unfold intExpBits; omega
    obtain ⟨edges, _, hok, hcov, hst⟩ := intThreshStep_iter_valid P k (2 ^ intExpBits w)
    rw [hst, Nat.min_eq_right hk_exp, Nat.min_eq_right hB_exp]
    let v : Fin edges.length → SLC.IntegerHull.ZEdge n := fun i => edges[i.val]
    have hv_ok : ∀ i : Fin edges.length, SLC.IntegerHull.valid P (v i) := fun i =>
      (hok (v i) (List.getElem_mem _)).1
    have hv_cov : ∀ z : SLC.IntegerHull.ZEdge n,
        SLC.IntegerHull.valid P z → SLC.IntegerHull.Box.Fits E z →
        ∃ i : Fin edges.length, v i = z := by
      intro z hzv hzf
      obtain ⟨idx, hidx_lt, hdec⟩ := decodeZEdgeWord_surj z hzf
      have hmem := hcov idx (by rw [Nat.min_eq_right hB_exp]; exact hidx_lt) z hdec hzv
      obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hmem
      exact ⟨⟨i, hi_lt⟩, rfl⟩
    have hequiv := intDepth_allEdges_equiv P hht hr_lt v hv_ok hv_cov
    have hlist_eq : encodeList encodeZEdge edges = encodeList encodeZEdge (List.ofFn v) := by
      congr 1
      apply List.ext_getElem <;> simp [v]
    have hfst : fst w = encodePackedRows ⟨n, r, P⟩ := fst_pair _ _
    have huN : fst3 (fst w) = unary n := by rw [hfst]; simp [encodePackedRows, fst3, fst_pair]
    have huR : snd3 (fst w) = unary r := by rw [hfst]; simp [encodePackedRows, snd3, fst_pair, sndWord_pair]
    have hwRows : thd3 (fst w) = thd3 (encodePackedRows ⟨n, r, P⟩) := by rw [hfst]
    have hval' : (!(isValidThresholdInputWord (Thresholds.encodeThresholdInput (⟨n, r, P⟩, k))).isEmpty) = true := hv
    unfold intThreshFinalWord
    dsimp only
    rw [fst_pair, sndWord_pair, fst3_pair3, thd3_pair3, if_pos hval']
    by_cases hk0 : k = 0
    · subst hk0
      have hem : (unary 0).isEmpty = true := rfl
      rw [if_pos hem]
      cases isMaster
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have heq_emp : (encodeList encodeZEdge edges).isEmpty = decide (edges.length = 0) := by
          cases edges with
          | nil => rfl
          | cons a as =>
            simp only [List.length_cons, Nat.add_one_ne_zero, decide_false, Bool.eq_false_iff]
            intro h
            rw [List.isEmpty_iff] at h
            have hlen := congrArg List.length h
            change (pair (encodeZEdge a) (encodeList encodeZEdge as)).length = 0 at hlen
            rw [length_pair] at hlen
            omega
        rw [heq_emp]
        have hbool : (!(if decide (edges.length = 0) = true then ([true] : Word) else []).isEmpty) = true ↔
            edges.length = 0 := by
          cases he : decide (edges.length = 0)
          · simp [decide_eq_false_iff_not.mp he]
          · simp [decide_eq_true_iff.mp he]
        rw [hbool, ← hequiv.1]
        constructor
        · intro hd; exact ⟨n, r, P, 0, rfl, hd⟩
        · rintro ⟨n', r', P', k', heq, hd⟩
          have hidx := Thresholds.encodeThresholdInput_injective heq
          obtain ⟨h1, h2⟩ := Prod.mk.inj hidx
          cases h1; cases h2
          exact hd
      · simp only [↓reduceIte, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, false_iff]
        rintro ⟨n', r', P', k', heq, hk1, _⟩
        have hidx := Thresholds.encodeThresholdInput_injective heq
        obtain ⟨_, h2⟩ := Prod.mk.inj hidx
        omega
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have hne : (unary k).isEmpty = false := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0; rfl
      rw [if_neg (by simp [hne]), huN, huR, hwRows, hlist_eq,
        encodeList_eq_encodeList_id encodeZEdge, listLengthUnaryWord_encodeList,
        List.length_map, List.length_ofFn, ← encodeList_eq_encodeList_id encodeZEdge,
        intBuildQWord_encode P v, buildChainLPWord_encode true (intQRows P v) k,
        not_isEmpty_boolWord]
      have hdepth_equiv :
          (if isMaster then 1 ≤ k ∧ SLC.IntegerHull.IntegerRank P.Step (k - 1)
           else SLC.IntegerHull.IntegerDepth P.Step k) ↔
          SLC.IntegerHull.Depth (SLC.Separations.Over ℚ (intQRows P v)) k := by
        obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        have hrk : SLC.IntegerHull.IntegerRank P.Step (k - 1) ↔
            SLC.IntegerHull.Depth (SLC.Separations.Over ℚ (intQRows P v)) k := by
          rw [hk', Nat.succ_sub_one]
          exact hequiv.2 k'
        cases isMaster
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hk', SLC.IntegerHull.integerDepth_succ]
          exact hequiv.2 k'
        · simp only [↓reduceIte, hk1, true_and]
          exact hrk
      constructor
      · intro hem
        refine ⟨n, r, P, k, rfl, ?_⟩
        rw [hdepth_equiv, ← chainLP_depth_iff (intQRows P v) hk1]
        intro hsat
        have h1 := (ratLPFeasibleWord_iff (chainLPA true (intQRows P v) k)
          (chainLPc true (intQRows P v) k)).mpr hsat
        rw [hem] at h1
        exact Bool.false_ne_true h1
      · rintro ⟨n', r', P', k', heq, hprop⟩
        have hidx := Thresholds.encodeThresholdInput_injective heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj hidx
        cases h1; cases h2
        rw [hdepth_equiv, ← chainLP_depth_iff (intQRows P v) hk1] at hprop
        cases h0 : (ratLPFeasibleWord (encodeLP (chainLPA true (intQRows P v) k)
            (chainLPc true (intQRows P v) k))).isEmpty
        · have h1 : (!(ratLPFeasibleWord (encodeLP (chainLPA true (intQRows P v) k)
              (chainLPc true (intQRows P v) k))).isEmpty) = true := by simp [h0]
          exact absurd ((ratLPFeasibleWord_iff _ _).mp h1) hprop
        · rfl
  · have hve : (isValidThresholdInputWord x).isEmpty = true := by
      cases h0 : (isValidThresholdInputWord x).isEmpty <;> simp_all
    rw [intThreshStep_iter_invalid x hve _]
    unfold intThreshFinalWord
    simp only [fst_pair, hve, Bool.not_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true,
      Bool.false_eq_true, false_iff]
    rintro ⟨n, r, P, k, rfl, _⟩
    exact hv ((isValidThresholdInputWord_iff _).mpr ⟨n, r, P, k, rfl⟩)

private lemma intThresh_inEXPTIME (isMaster : Bool) :
    InEXPTIME Turing.turingCostModel fun x =>
      ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
        x = Thresholds.encodeThresholdInput (⟨n, r, P⟩, k) ∧
        (if isMaster then 1 ≤ k ∧ SLC.IntegerHull.IntegerRank P.Step (k - 1)
         else SLC.IntegerHull.IntegerDepth P.Step k) := by
  have heq : (fun x => (!(intThreshFinalWord isMaster ((intThreshStep^[2 ^ intExpBits x])
      (pair x (pair3 [] [false] [])))).isEmpty) = true) =
      fun x => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
        x = Thresholds.encodeThresholdInput (⟨n, r, P⟩, k) ∧
        (if isMaster then 1 ≤ k ∧ SLC.IntegerHull.IntegerRank P.Step (k - 1)
         else SLC.IntegerHull.IntegerDepth P.Step k) :=
    funext fun x => propext (intThresh_loop_eq isMaster x)
  rw [← heq]
  convert inEXPTIME_of_expBinaryLoop_then
    (init := fun x => pair x (pair3 [] [false] []))
    (step := intThreshStep)
    (finalEval := intThreshFinalWord isMaster)
    (expBits := intExpBits)
    (q_space := intThreshSpacePoly)
    (RegDSL.regDSL_kit.pair_fun RegDSL.regDSL_kit.id
      (RegDSL.regDSL_kit.const (pair3 [] [false] [])))
    (polyTime_intThreshStep RegDSL.regDSL_kit)
    (polyTime_intExpBits RegDSL.regDSL_kit)
    (polyTime_intThreshFinal RegDSL.regDSL_kit isMaster)
    intThreshStep_len_le
  cases intThreshFinalWord isMaster ((intThreshStep^[2 ^ intExpBits _]) (pair _ (pair3 [] [false] []))) <;> rfl

theorem intDepthLeLang_inEXPTIME :
    InEXPTIME Turing.turingCostModel SLC.Master.intDepthLeLang := by
  have heq : SLC.Master.intDepthLeLang = fun x =>
      ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
        x = Thresholds.encodeThresholdInput (⟨n, r, P⟩, k) ∧
        1 ≤ k ∧ SLC.IntegerHull.IntegerRank P.Step (k - 1) := by
    funext x; apply propext
    constructor
    · rintro ⟨n, r, P, k, hdec, hk1, hdep⟩
      have heq0 := (Thresholds.decodeThresholdInput_eq_some_iff x (⟨n, r, P⟩, k)).mp hdec
      exact ⟨n, r, P, k, heq0, hk1, hdep⟩
    · rintro ⟨n, r, P, k, rfl, hk1, hdep⟩
      exact ⟨n, r, P, k, Thresholds.decodeThresholdInput_encodeThresholdInput _, hk1, hdep⟩
  rw [heq]
  simpa using intThresh_inEXPTIME true

theorem integerDepthThresholdLang_inEXPTIME :
    InEXPTIME Turing.turingCostModel Thresholds.integerDepthThresholdLang := by
  have heq : Thresholds.integerDepthThresholdLang = fun x =>
      ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
        x = Thresholds.encodeThresholdInput (⟨n, r, P⟩, k) ∧
        SLC.IntegerHull.IntegerDepth P.Step k := by
    funext x; apply propext
    constructor
    · rintro ⟨n, r, P, k, hdec, hdep⟩
      exact ⟨n, r, P, k, (Thresholds.decodeThresholdInput_eq_some_iff x (⟨n, r, P⟩, k)).mp hdec, hdep⟩
    · rintro ⟨n, r, P, k, rfl, hdep⟩
      exact ⟨n, r, P, k, Thresholds.decodeThresholdInput_encodeThresholdInput _, hdep⟩
  rw [heq]
  simpa using intThresh_inEXPTIME false

end IntThreshEXPTIME

end SLC.Unconditional.VerifiersA
