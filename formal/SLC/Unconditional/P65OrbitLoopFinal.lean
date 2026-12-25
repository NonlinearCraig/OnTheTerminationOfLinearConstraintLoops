import SLC.Unconditional.P65OrbitLoop

/-! # Unconditional `PSPACE` Verifiers: Cycle, Milestone-Stitched Z-Rows & Full `OrbitValidExec` (`P65OrbitLoopFinal`)

Part C of `P65OrbitLoop`:
1. Periodic cycle reachability (`orbitCyclePred`) via `orbitPathPred`.
2. Milestone-stitched Z-row verification (`orbitZRowsPred`) via `HasBinaryLoop.existsBoundedTuple`
   and `HasBinaryLoop.allLt`.
3. Main `HasBinaryLoop` language `orbitValidExecWordPred` with
   `orbitValidExecWordPred_hasBinaryLoop` and `orbitValidExecWordPred_iff`.
-/

noncomputable section

namespace SLC.Unconditional.P65OrbitLoop

open Matrix Polynomial Finset
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Labels SLC.Concise.GuardOrbit SLC.Concise.Differences SLC.Concise.PeriodicComplete
open SLC.Concise.BranchingComplete (matrixWidthPoly boxWidthPoly)
open SLC.Unconditional SLC.Unconditional.Arith SLC.Unconditional.VerifiersB
open SLC.Unconditional.P65OrbitMath SLC.Unconditional.P65TightOrbitWord

/-! ## Section 4: Cycle Reachability, Milestone-Stitched Z-Rows & Main `OrbitValidExec` Verifier -/

section OrbitCycleAndZRows

private lemma intLastNonneg_congr {d : ℕ} {f g : ℕ → ℤ} (hfg : ∀ m ≤ d, f m = g m) :
    intLastNonneg d f ↔ intLastNonneg d g := by
  have hdiff : ∀ k ≤ d, intForwardDiff f k = intForwardDiff g k := fun k hk => by
    unfold intForwardDiff
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [hfg m (by omega)]
  unfold intLastNonneg
  constructor
  · rintro (h0 | ⟨k, hk, hpos, hrest⟩)
    · left; intro k hk; rw [← hdiff k hk]; exact h0 k hk
    · right; exact ⟨k, hk, by rw [← hdiff k hk]; exact hpos,
        fun m hm1 hm2 => by rw [← hdiff m hm2]; exact hrest m hm1 hm2⟩
  · rintro (h0 | ⟨k, hk, hpos, hrest⟩)
    · left; intro k hk; rw [hdiff k hk]; exact h0 k hk
    · right; exact ⟨k, hk, by rw [hdiff k hk]; exact hpos,
        fun m hm1 hm2 => by rw [hdiff m hm2]; exact hrest m hm1 hm2⟩

private lemma listGetWord_encodeNatList {xs : List ℕ} {k : ℕ} (hk : k < xs.length) :
    listGetWord (unary k) (encodeList encodeNat xs) = encodeNat (xs.getD k 0) := by
  rw [encodeList_eq_encodeList_id, listGetWord_encodeList k _ (by simp [hk]),
    List.getElem_map, List.getD_eq_getElem _ _ hk]

private lemma hasBinaryLoop_allLt_word (L : Word → Prop) (hL : VerifiersB.HasBinaryLoop L)
    (bound : Word → ℕ) (hbound : TMPolyTime (fun x => encodeNat (bound x))) :
    VerifiersB.HasBinaryLoop (fun x => ∀ k < bound x, L (pair x (encodeNat k))) := by
  let kit := RegDSL.regDSL_kit
  let hdrWord : Word → Word := fun p =>
    if isPair2 p && !(isValidNatWord (sndWord p)).isEmpty then [true] else []
  have hhdr_pt : TMPolyTime hdrWord := by
    refine tmpoly_congr (fun p => ?_)
      (kit.ite (polyTime_and kit (kit.comp kit.isPair kit.id) (polyTime_isValidNat kit kit.snd))
        (kit.const [true]) (kit.const []))
    dsimp only [hdrWord, isPair2]; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have hinner : VerifiersB.HasBinaryLoop (fun p => ∃ x k, p = pair x (encodeNat k) ∧ L (pair x (encodeNat k))) := by
    refine VerifiersB.HasBinaryLoop.congr (fun p => ?_)
      (VerifiersB.HasBinaryLoop.inter (VerifiersB.HasBinaryLoop.ofPolyTimeBool hhdr_pt (fun _ => Iff.rfl)) hL)
    constructor
    · rintro ⟨hh, hg⟩
      by_cases hp : isPair2 p = true
      · obtain ⟨x, wk, rfl⟩ := (isPair2_iff_ex p).mp hp
        have hvn : (!(isValidNatWord wk).isEmpty) = true := by
          simpa [hdrWord, isPair2] using hh
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ((isValidNatWord_eq_true_iff wk).mp hvn)
        have hwk := (decodeNat_eq_some_iff wk k).mp hk
        rw [hwk] at hg ⊢
        exact ⟨x, k, rfl, hg⟩
      · have hne : hdrWord p = [] := by unfold hdrWord; rw [if_neg (by simp [hp])]
        rw [hne] at hh; simp at hh
    · rintro ⟨x, k, rfl, hg⟩
      refine ⟨?_, hg⟩
      have hvk : (!(isValidNatWord (encodeNat k)).isEmpty) = true := (isValidNatWord_eq_true_iff _).mpr (by simp)
      unfold hdrWord
      rw [if_pos (by simp only [isPair2, unpair_pair, Option.isSome_some, sndWord_pair, hvk, Bool.and_self])]
      decide
  exact VerifiersB.HasBinaryLoop.allLt (fun x k => L (pair x (encodeNat k))) hinner bound hbound

/-- Query word for `orbitCyclePred` checking an `s_per`-step cycle returning to `(a_lbl, initZ)`. -/
def cycleQueryWord (ctx : Word) : Word :=
  let wInitZ := ctxInitZWord ctx
  let wInitWA := ctxInitWAWord ctx
  let wStart := pair (ctxaLbl ctx) (pair wInitZ wInitWA)
  let wGoal := pair (ctxaLbl ctx) wInitZ
  pair ctx (pair (ctxsPer ctx) (pair wStart (pair [] wGoal)))

theorem polyTime_cycleQuery (kit : PolyTimeKit) : TMPolyTime cycleQueryWord := by
  have hInitZ := polyTime_ctxInitZ kit kit.id; have hInitWA := polyTime_ctxInitWA kit kit.id
  have ha := polyTime_ctxaLbl kit kit.id
  exact kit.pair_fun kit.id (kit.pair_fun (polyTime_ctxsPer kit kit.id)
    (kit.pair_fun (kit.pair_fun ha (kit.pair_fun hInitZ hInitWA)) (kit.pair_fun (kit.const []) (kit.pair_fun ha hInitZ))))

def orbitCyclePred (ctx : Word) : Prop := orbitPathPred (cycleQueryWord ctx)

theorem orbitCyclePred_hasBinaryLoop : VerifiersB.HasBinaryLoop orbitCyclePred := by
  unfold orbitCyclePred
  exact VerifiersB.HasBinaryLoop.preimage orbitPathPred_hasBinaryLoop (polyTime_cycleQuery RegDSL.regDSL_kit)

theorem orbitCyclePred_iff {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (hΦF : C.Φ_F.natDegree ≤ n) (hVAF : C.V_AF.natDegree ≤ n) (hs_pos : 0 < C.s_per) :
    orbitCyclePred (encodeOrbitValidCtx P C) ↔
      ∃ (a_seq : ℕ → Labels.Label n r) (z_Q_seq w_A_seq x_seq y_seq : ℕ → Fin n → ℤ),
        a_seq 0 = C.a_lbl ∧ z_Q_seq 0 = quotCoord C.C_inv C.d_A C.d_V C.x_init ∧
        w_A_seq 0 = matPA C.M_mat C.Φ_F C.V_AF *ᵥ C.x_init ∧
        (∀ t < C.s_per, OrbitStepExec P C (a_seq t) (z_Q_seq t) (w_A_seq t)
          (x_seq t) (y_seq t) (a_seq (t + 1)) (z_Q_seq (t + 1)) (w_A_seq (t + 1))) ∧
        a_seq C.s_per = C.a_lbl ∧ z_Q_seq C.s_per = quotCoord C.C_inv C.d_A C.d_V C.x_init := by
  have h := orbitPathPred_iff P C hΦF hVAF hs_pos C.a_lbl
    (quotCoord C.C_inv C.d_A C.d_V C.x_init) (matPA C.M_mat C.Φ_F C.V_AF *ᵥ C.x_init)
    false C.a_lbl (quotCoord C.C_inv C.d_A C.d_V C.x_init) 0
  have hq : cycleQueryWord (encodeOrbitValidCtx P C) =
      pair (encodeOrbitValidCtx P C) (pair (encodeNat C.s_per)
        (pair (encodeEvenState C.a_lbl (quotCoord C.C_inv C.d_A C.d_V C.x_init)
            (matPA C.M_mat C.Φ_F C.V_AF *ᵥ C.x_init))
          (pair (boolWord false)
            (if false = true then encodeEvenState C.a_lbl (quotCoord C.C_inv C.d_A C.d_V C.x_init) 0
            else pair (encodeFinMatrix encodeInt (Matrix.of C.a_lbl))
              (encodeFinVec encodeInt (quotCoord C.C_inv C.d_A C.d_V C.x_init)))))) := by
    unfold cycleQueryWord
    have hZ := ctxInitZWord_spec P C.M_mat C.tightMask C.Φ_F C.V_AF C.c_AF C.d_A C.d_V
      C.C_bas C.C_inv C.c_C C.σ_isE C.a_lbl C.s_per C.x_init
    have hWA := ctxInitWAWord_spec P C.M_mat C.tightMask C.Φ_F C.V_AF C.c_AF C.d_A C.d_V
      C.C_bas C.C_inv C.c_C C.σ_isE C.a_lbl C.s_per C.x_init hΦF hVAF
    change ctxInitZWord (encodeOrbitValidCtx P C) = _ at hZ
    change ctxInitWAWord (encodeOrbitValidCtx P C) = _ at hWA
    rw [hZ, hWA]
    simp only [encodeOrbitValidCtx, encodeOrbitValidCtxRaw, ctxaLbl, ctxsPer, dropSnd,
      fst_pair, sndWord_pair, encodeEvenState, boolWord, Bool.false_eq_true, ↓reduceIte]
    rfl
  unfold orbitCyclePred; dsimp only at h; rw [hq]; exact h.trans (by simp)

private def posNatWordFn (w : Word) : Word := w.reverse.tail.reverse

private lemma polyTime_posNatWordFn (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => posNatWordFn (f x)) := by
  unfold posNatWordFn
  exact kit.comp kit.reverse (kit.comp kit.tail (kit.comp kit.reverse hf))

private lemma posNatWordFn_encodeNat (u : ℕ) : posNatWordFn (encodeNat u) = posNatToWord u := rfl

private def ctxQNat (ctx : Word) : ℕ :=
  if !(isValidOrbitValidCtxWord ctx).isEmpty then
    match decodeNat (ctxQWord ctx) with | some q => q | none => 0
  else 0

private lemma polyTime_ctxQNat (kit : PolyTimeKit) {fctx : Word → Word} (hctx : TMPolyTime fctx) :
    TMPolyTime (fun x => encodeNat (ctxQNat (fctx x))) := by
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (polyTime_isValidOrbitValidCtx kit hctx) (polyTime_ctxQ kit hctx) (kit.const (encodeNat 0)))
  unfold ctxQNat
  by_cases hv : (!(isValidOrbitValidCtxWord (fctx x)).isEmpty) = true
  · rw [if_pos hv, if_pos hv]
    obtain ⟨n, r, P, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩ :=
      (isValidOrbitValidCtxWord_iff (fctx x)).mp hv
    rw [heq, ctxQWord_spec, decodeNat_encodeNat]
  · rw [if_neg hv, if_neg hv]

private lemma ctxQNat_encode {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r) :
    ctxQNat (encodeOrbitValidCtx P C) = C.s_per * universalPeriod n := by
  unfold ctxQNat
  rw [if_pos (isValidOrbitValidCtxWord_encode P C)]
  change (match decodeNat (ctxQWord (encodeOrbitValidCtx P C)) with | some q => q | none => 0) = _
  rw [show encodeOrbitValidCtx P C = encodeOrbitValidCtxRaw P C.M_mat C.tightMask C.Φ_F C.V_AF
      C.c_AF C.d_A C.d_V C.C_bas C.C_inv C.c_C C.σ_isE C.a_lbl C.s_per C.x_init from rfl,
    ctxQWord_spec, decodeNat_encodeNat]

/-- Validate `p = pair (pair (pair ctx wj) wb) wxs` and all `n + 1` milestone steps + `intLastNonneg`. -/
def zMilestoneCheckWord (p : Word) : Word :=
  if isPair2 p && isPair2 (fst p) && isPair2 (fst (fst p)) then
    let jbCtx := fst p
    let wxs := sndWord p
    let ctx := fst (fst jbCtx)
    let wj := sndWord (fst jbCtx)
    let wb := sndWord jbCtx
    if !(isValidOrbitValidCtxWord ctx).isEmpty then
      let wp := ctxWp ctx
      let wn := fst3 wp
      let wr := snd3 wp
      let wdim := true :: true :: (wn ++ wn)
      if !(isValidNatWord wj).isEmpty &&
         !(natLtWord wj (unaryToEncodeNatWord wr)).isEmpty &&
         !(isValidNatWord wb).isEmpty &&
         !(natLtWord wb (ctxQWord ctx)).isEmpty &&
         !(isValidListWord isValidNatWord wxs).isEmpty &&
         (listLengthUnaryWord wxs == wdim) then
        let allPos := allTrueUnaryWord (fun s =>
          if !(listGetWord (sndWord s) (fst s) == [false]) then [true] else []) wdim wxs
        let wStepCtx := ctxStepCtxWord ctx
        let wG := certGuardMatWord wp (ctxM ctx)
        let allSteps := allTrueUnaryWord (fun s =>
          let wm := sndWord s
          let inv := fst s
          let wn' := fst inv
          let wr' := fst (sndWord inv)
          let wSC := fst (sndWord (sndWord inv))
          let wxs' := sndWord (sndWord (sndWord inv))
          let wm2 := wm ++ wm
          let wu := posNatWordFn (listGetWord wm2 wxs')
          let wv := posNatWordFn (listGetWord (true :: wm2) wxs')
          if !(isOddVertWord wn' wr' wu).isEmpty &&
             !(isEvenVertWord wn' wr' wv).isEmpty &&
             !(orbitStepCheckWord edgeWitnessWidthPoly quotStateWidthPoly aStateWidthPoly
                 wSC (stepDataFromOddEven wu wv)).isEmpty
          then [true] else []) (true :: wn) (pair wn (pair wr (pair wStepCtx wxs)))
        let wju := natToUnaryBounded wr wj
        let wrs := ofFnUnaryWithWord (fun s =>
          let wm := sndWord s
          let inv := fst s
          let ctx' := fst inv
          let wG' := fst (sndWord inv)
          let wju' := fst (sndWord (sndWord inv))
          let wxs' := sndWord (sndWord (sndWord inv))
          let wu := posNatWordFn (listGetWord (wm ++ wm) wxs')
          let uS := fst (sndWord wu)
          let uxy := sndWord (sndWord wu)
          let wzQ := fst (sndWord uS)
          let wwA := sndWord (sndWord uS)
          let wd := intVecSubWord (fst3 (ctxWp ctx')) (sndWord uxy)
            (intMatMulVecWord (fst3 (ctxWp ctx')) (ctxM ctx') (fst uxy))
          intScaledResidualWord (ctxWp ctx') wG' (ctxCbas ctx') (ctxdA ctx') (ctxdV ctx')
            (ctxcC ctx') (ctxcAF ctx') wju' wwA wzQ wd)
          (true :: wn) (pair ctx (pair wG (pair wju wxs)))
        if !(allPos).isEmpty && !(allSteps).isEmpty && !(intLastNonnegWord wn wrs).isEmpty
        then [true] else []
      else []
    else []
  else []

theorem polyTime_zMilestoneCheck (kit : PolyTimeKit) : TMPolyTime zMilestoneCheckWord := by
  have hp := polyTime_and kit (polyTime_and kit (kit.comp kit.isPair kit.id)
    (kit.comp kit.isPair kit.fst)) (kit.comp kit.isPair (kit.comp kit.fst kit.fst))
  have hjb := kit.fst
  have hwxs := kit.snd
  have hctx := kit.comp kit.fst (kit.comp kit.fst hjb)
  have hwj := kit.comp kit.snd (kit.comp kit.fst hjb)
  have hwb := kit.comp kit.snd hjb
  have hwp := polyTime_ctxWp kit hctx
  have hwn := polyTime_fst3 kit hwp
  have hwr := polyTime_snd3 kit hwp
  have hwdim := kit.comp (kit.cons true) (kit.comp (kit.cons true) (kit.append hwn hwn))
  have hcHdr := polyTime_and kit (polyTime_and kit (polyTime_and kit (polyTime_and kit (polyTime_and kit
    (polyTime_isValidNat kit hwj)
    (polyTime_natLt kit hwj (polyTime_unaryToEncodeNat kit hwr)))
    (polyTime_isValidNat kit hwb))
    (polyTime_natLt kit hwb (polyTime_ctxQ kit hctx)))
    (polyTime_isValidList kit (polyTime_isValidNat kit kit.id) hwxs))
    (kit.wordEq (polyTime_listLengthUnary kit hwxs) hwdim)
  have hPosElem : TMPolyTime (fun s =>
      if !(listGetWord (sndWord s) (fst s) == [false]) then [true] else []) := by
    refine tmpoly_congr (fun s => ?_)
      (kit.ite (polyTime_not kit (kit.wordEq (polyTime_listGet kit kit.snd kit.fst) (kit.const [false])))
        (kit.const [true]) (kit.const []))
    cases (listGetWord (sndWord s) (fst s) == [false]) <;> rfl
  have hallPos := polyTime_allTrueUnary kit hPosElem hwdim hwxs
  have hStepElem : TMPolyTime (fun s =>
      let wm := sndWord s; let inv := fst s
      let wn' := fst inv; let wr' := fst (sndWord inv)
      let wSC := fst (sndWord (sndWord inv)); let wxs' := sndWord (sndWord (sndWord inv))
      let wm2 := wm ++ wm
      let wu := posNatWordFn (listGetWord wm2 wxs')
      let wv := posNatWordFn (listGetWord (true :: wm2) wxs')
      if !(isOddVertWord wn' wr' wu).isEmpty &&
         !(isEvenVertWord wn' wr' wv).isEmpty &&
         !(orbitStepCheckWord edgeWitnessWidthPoly quotStateWidthPoly aStateWidthPoly
             wSC (stepDataFromOddEven wu wv)).isEmpty
      then [true] else []) := by
    have hwm := kit.snd; have hinv := kit.fst
    have hwn' := kit.comp kit.fst hinv
    have hwr' := kit.comp kit.fst (kit.comp kit.snd hinv)
    have hwSC := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd hinv))
    have hwxs' := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd hinv))
    have hwm2 := kit.append hwm hwm
    have hwu := polyTime_posNatWordFn kit (polyTime_listGet kit hwm2 hwxs')
    have hwv := polyTime_posNatWordFn kit (polyTime_listGet kit (kit.comp (kit.cons true) hwm2) hwxs')
    have hcond := polyTime_and kit (polyTime_and kit (polyTime_isOddVert kit hwn' hwr' hwu)
      (polyTime_isEvenVert kit hwn' hwr' hwv))
      (polyTime_orbitStepCheck kit edgeWitnessWidthPoly quotStateWidthPoly aStateWidthPoly
        hwSC (polyTime_stepDataFromOddEven kit hwu hwv))
    refine tmpoly_congr (fun s => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
    dsimp only; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]
  have hallSteps := polyTime_allTrueUnary kit hStepElem (kit.comp (kit.cons true) hwn)
    (kit.pair_fun hwn (kit.pair_fun hwr (kit.pair_fun (polyTime_ctxStepCtx kit hctx) hwxs)))
  have hResElem : TMPolyTime (fun s =>
      let wm := sndWord s; let inv := fst s
      let ctx' := fst inv; let wG' := fst (sndWord inv)
      let wju' := fst (sndWord (sndWord inv)); let wxs' := sndWord (sndWord (sndWord inv))
      let wu := posNatWordFn (listGetWord (wm ++ wm) wxs')
      let uS := fst (sndWord wu); let uxy := sndWord (sndWord wu)
      let wzQ := fst (sndWord uS); let wwA := sndWord (sndWord uS)
      let wd := intVecSubWord (fst3 (ctxWp ctx')) (sndWord uxy)
        (intMatMulVecWord (fst3 (ctxWp ctx')) (ctxM ctx') (fst uxy))
      intScaledResidualWord (ctxWp ctx') wG' (ctxCbas ctx') (ctxdA ctx') (ctxdV ctx')
        (ctxcC ctx') (ctxcAF ctx') wju' wwA wzQ wd) := by
    have hwm := kit.snd; have hinv := kit.fst
    have hctx' := kit.comp kit.fst hinv
    have hwG' := kit.comp kit.fst (kit.comp kit.snd hinv)
    have hwju' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd hinv))
    have hwxs' := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd hinv))
    have hwu := polyTime_posNatWordFn kit (polyTime_listGet kit (kit.append hwm hwm) hwxs')
    have huS := kit.comp kit.fst (kit.comp kit.snd hwu)
    have huxy := kit.comp kit.snd (kit.comp kit.snd hwu)
    have hwzQ := kit.comp kit.fst (kit.comp kit.snd huS)
    have hwwA := kit.comp kit.snd (kit.comp kit.snd huS)
    have hwp' := polyTime_ctxWp kit hctx'
    have hwn' := polyTime_fst3 kit hwp'
    have hwd := polyTime_intVecSub kit hwn' (kit.comp kit.snd huxy)
      (polyTime_intMatMulVec kit hwn' (polyTime_ctxM kit hctx') (kit.comp kit.fst huxy))
    exact polyTime_intScaledResidual kit hwp' hwG' (polyTime_ctxCbas kit hctx')
      (polyTime_ctxdA kit hctx') (polyTime_ctxdV kit hctx')
      (polyTime_ctxcC kit hctx') (polyTime_ctxcAF kit hctx') hwju' hwwA hwzQ hwd
  have hwG := polyTime_certGuardMat kit hwp (polyTime_ctxM kit hctx)
  have hwju := VerifiersB.polyTime_natToUnaryBounded kit hwr hwj
  have hwrs := polyTime_ofFnUnaryWith2 kit hResElem (kit.comp (kit.cons true) hwn)
    (kit.pair_fun hctx (kit.pair_fun hwG (kit.pair_fun hwju hwxs)))
  have hbody := polyTime_and kit (polyTime_and kit hallPos hallSteps)
    (polyTime_intLastNonneg kit hwn hwrs)
  refine tmpoly_congr (fun p => ?_)
    (kit.ite hp (kit.ite (polyTime_isValidOrbitValidCtx kit hctx)
      (kit.ite hcHdr (kit.ite hbody (kit.const [true]) (kit.const [])) (kit.const []))
      (kit.const [])) (kit.const []))
  unfold zMilestoneCheckWord isPair2
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private lemma zMC_dim_eq (n : ℕ) : true :: true :: (unary n ++ unary n) = unary (2 * (n + 1)) := by
  rw [unary_add_u, show true :: true :: unary (n + n) = unary (n + n + 2) from rfl]
  exact congrArg unary (by ring)

private lemma zMC_pos_iff {n : ℕ} {xs : List ℕ} (hxs_len : xs.length = 2 * (n + 1)) :
    (!(allTrueUnaryWord (fun s =>
        if !(listGetWord (sndWord s) (fst s) == [false]) then [true] else [])
        (unary (2 * (n + 1))) (encodeList encodeNat xs)).isEmpty) = true ↔ ∀ c ∈ xs, 0 < c := by
  rw [allTrueUnaryWord_spec]
  constructor
  · intro h c hc
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc
    have hk' := h ⟨k, by omega⟩
    simp only [fst_pair, sndWord_pair] at hk'
    rw [listGetWord_encodeNatList hk, List.getD_eq_getElem _ _ hk,
      not_isEmpty_ite_bool, Bool.not_eq_true'] at hk'
    have hne : xs[k] ≠ 0 := fun h0 => by
      rw [h0] at hk'; exact absurd (by decide : (encodeNat 0 == [false]) = true) (by rw [hk']; decide)
    omega
  · intro h k
    simp only [fst_pair, sndWord_pair]
    rw [listGetWord_encodeNatList (by omega), List.getD_eq_getElem _ _ (by omega),
      not_isEmpty_ite_bool, Bool.not_eq_true']
    have hc := h xs[k.val] (List.getElem_mem _)
    cases hEq : (encodeNat xs[k.val] == [false])
    · rfl
    · exfalso; rw [beq_iff_eq] at hEq
      have : xs[k.val] = 0 := encodeNat_injective hEq
      omega

private lemma orbitStepCheck_encode_iff {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (a : Labels.Label n r) (z_Q w_A x y : Fin n → ℤ)
    (a' : Labels.Label n r) (z_Q' w_A' : Fin n → ℤ) :
    (!(orbitStepCheckWord edgeWitnessWidthPoly quotStateWidthPoly aStateWidthPoly
        (encodeOrbitStepCtx P C.M_mat C.tightMask (matPA C.M_mat C.Φ_F C.V_AF)
          (quotStepMat C.M_mat C.C_bas C.C_inv C.d_A C.d_V) C.C_inv C.c_C C.d_A C.d_V)
        (encodeOrbitStepData a z_Q w_A x y a' z_Q' w_A')).isEmpty) = true ↔
      OrbitStepExec P C a z_Q w_A x y a' z_Q' w_A' := by
  have hsp := orbitStepCheckWord_spec edgeWitnessWidthPoly quotStateWidthPoly aStateWidthPoly
    P C.M_mat C.tightMask (matPA C.M_mat C.Φ_F C.V_AF)
    (quotStepMat C.M_mat C.C_bas C.C_inv C.d_A C.d_V) C.C_inv C.c_C C.d_A C.d_V
    a z_Q w_A x y a' z_Q' w_A'
  dsimp only at hsp
  rw [hsp]
  constructor
  · rintro ⟨hx, hy, hz, hz', hw, hw', hzd, hzd', hs, hla, hla', hin, hin', hqz, hwa⟩
    exact ⟨hx, hy, hs, hla, hla', hin, hin', hz, hz', hzd, hzd', hqz, hw, hw', hwa⟩
  · rintro ⟨hx, hy, hs, hla, hla', hin, hin', hz, hz', hzd, hzd', hqz, hw, hw', hwa⟩
    exact ⟨hx, hy, hz, hz', hw, hw', hzd, hzd', hs, hla, hla', hin, hin', hqz, hwa⟩

set_option maxHeartbeats 800000 in
theorem zMilestoneCheckWord_encode_iff {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (hΦF : C.Φ_F.natDegree ≤ n) (hVAF : C.V_AF.natDegree ≤ n)
    (j b_phase : ℕ) (xs : List ℕ) :
    let ctx := encodeOrbitValidCtx P C
    let p := pair (pair (pair ctx (encodeNat j)) (encodeNat b_phase)) (encodeList encodeNat xs)
    (!(zMilestoneCheckWord p).isEmpty) = true ↔
      ∃ (hj : j < r),
        b_phase < C.s_per * universalPeriod n ∧
        xs.length = 2 * (n + 1) ∧
        (∀ c ∈ xs, 0 < c) ∧
        ∃ (a_m a'_m : Fin (n + 1) → Labels.Label n r)
          (z_m w_m x_m y_m z'_m w'_m : Fin (n + 1) → Fin n → ℤ),
          (∀ m : Fin (n + 1),
            posNatToWord (xs.getD (2 * m.val) 0) =
              encodeOddVert (a_m m) (z_m m) (w_m m) (x_m m) (y_m m) ∧
            posNatToWord (xs.getD (2 * m.val + 1) 0) =
              encodeEvenVert (a'_m m) (z'_m m) (w'_m m) ∧
            OrbitStepExec P C (a_m m) (z_m m) (w_m m) (x_m m) (y_m m)
              (a'_m m) (z'_m m) (w'_m m)) ∧
          intLastNonneg n (fun m =>
            if hm : m < n + 1 then
              let i : Fin (n + 1) := ⟨m, hm⟩
              intScaledResidual P C ⟨j, hj⟩ (y_m i - C.M_mat *ᵥ x_m i) (z_m i) (w_m i)
            else 0) := by
  intro ctx p
  have hctx_v := isValidOrbitValidCtxWord_encode P C
  have hwn : fst3 (ctxWp ctx) = unary n := by
    simp [ctx, encodeOrbitValidCtx, encodeOrbitValidCtxRaw, ctxWp, Decision.encodePackedRows]
  have hwr : snd3 (ctxWp ctx) = unary r := by
    simp [ctx, encodeOrbitValidCtx, encodeOrbitValidCtxRaw, ctxWp, Decision.encodePackedRows]
  have hQ : ctxQWord ctx = encodeNat (C.s_per * universalPeriod n) :=
    ctxQWord_spec P C.M_mat C.tightMask C.Φ_F C.V_AF C.c_AF C.d_A C.d_V
      C.C_bas C.C_inv C.c_C C.σ_isE C.a_lbl C.s_per C.x_init
  have hStepCtx : ctxStepCtxWord ctx = encodeOrbitStepCtx P C.M_mat C.tightMask
      (matPA C.M_mat C.Φ_F C.V_AF) (quotStepMat C.M_mat C.C_bas C.C_inv C.d_A C.d_V)
      C.C_inv C.c_C C.d_A C.d_V :=
    ctxStepCtxWord_spec P C.M_mat C.tightMask C.Φ_F C.V_AF C.c_AF C.d_A C.d_V
      C.C_bas C.C_inv C.c_C C.σ_isE C.a_lbl C.s_per C.x_init hΦF hVAF
  have hG : certGuardMatWord (ctxWp ctx) (ctxM ctx) =
      encodeFinMatrix encodeInt (certGuardRow P C.M_mat) := by
    have h1 : ctxWp ctx = Decision.encodePackedRows ⟨n, r, P⟩ := by
      simp only [ctx, encodeOrbitValidCtx, encodeOrbitValidCtxRaw, ctxWp, fst_pair]
    have h2 : ctxM ctx = encodeFinMatrix encodeInt C.M_mat := by
      simp only [ctx, encodeOrbitValidCtx, encodeOrbitValidCtxRaw, ctxM, dropSnd, fst_pair, sndWord_pair]
    rw [h1, h2, certGuardMatWord_encode]; rfl
  have hdim_eq : true :: true :: (unary n ++ unary n) = unary (2 * (n + 1)) := zMC_dim_eq n
  have hwxs_v : (!(isValidListWord isValidNatWord (encodeList encodeNat xs)).isEmpty) = true :=
    (isValidListWord_eq_true_iff isValidNatWord (encodeList encodeNat xs)).mpr ⟨List.map encodeNat xs,
      encodeList_eq_encodeList_id _ _, fun w hw => by
        simp only [List.mem_map] at hw; rcases hw with ⟨c, _, rfl⟩
        exact (isValidNatWord_eq_true_iff _).mpr (by simp)⟩
  have hlen_wxs : listLengthUnaryWord (encodeList encodeNat xs) = unary xs.length := by
    rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
  have hnj : (!(isValidNatWord (encodeNat j)).isEmpty) = true := (isValidNatWord_eq_true_iff _).mpr (by simp)
  have hnb : (!(isValidNatWord (encodeNat b_phase)).isEmpty) = true := (isValidNatWord_eq_true_iff _).mpr (by simp)
  have hlt_r : (!(natLtWord (encodeNat j) (unaryToEncodeNatWord (unary r))).isEmpty) = true ↔ j < r := by
    rw [unaryToEncodeNatWord_unary, natLtWord_encodeNat, not_isEmpty_boolWord, decide_eq_true_eq]
  have hlt_q : (!(natLtWord (encodeNat b_phase) (encodeNat (C.s_per * universalPeriod n))).isEmpty) = true ↔
      b_phase < C.s_per * universalPeriod n := by
    rw [natLtWord_encodeNat, not_isEmpty_boolWord, decide_eq_true_eq]
  have hlen_eq : (unary xs.length == unary (2 * (n + 1))) = true ↔ xs.length = 2 * (n + 1) := by
    rw [beq_iff_eq]; exact ⟨fun h => unary_injective h, congrArg unary⟩
  have step_iff : ∀ (a : Labels.Label n r) (z_Q w_A x y : Fin n → ℤ)
      (a' : Labels.Label n r) (z_Q' w_A' : Fin n → ℤ),
      (!(orbitStepCheckWord edgeWitnessWidthPoly quotStateWidthPoly aStateWidthPoly
          (ctxStepCtxWord ctx) (encodeOrbitStepData a z_Q w_A x y a' z_Q' w_A')).isEmpty) = true ↔
        OrbitStepExec P C a z_Q w_A x y a' z_Q' w_A' := fun a z_Q w_A x y a' z_Q' w_A' => by
    rw [hStepCtx]; exact orbitStepCheck_encode_iff P C a z_Q w_A x y a' z_Q' w_A'
  have hpos_iff : xs.length = 2 * (n + 1) →
      ((!(allTrueUnaryWord (fun s =>
          if !(listGetWord (sndWord s) (fst s) == [false]) then [true] else [])
          (unary (2 * (n + 1))) (encodeList encodeNat xs)).isEmpty) = true ↔ ∀ c ∈ xs, 0 < c) :=
    zMC_pos_iff
  have hsteps_iff : xs.length = 2 * (n + 1) →
      ((!(allTrueUnaryWord (fun s =>
          let wm := sndWord s; let inv := fst s
          let wn' := fst inv; let wr' := fst (sndWord inv)
          let wSC := fst (sndWord (sndWord inv)); let wxs' := sndWord (sndWord (sndWord inv))
          let wm2 := wm ++ wm
          let wu := posNatWordFn (listGetWord wm2 wxs')
          let wv := posNatWordFn (listGetWord (true :: wm2) wxs')
          if !(isOddVertWord wn' wr' wu).isEmpty &&
             !(isEvenVertWord wn' wr' wv).isEmpty &&
             !(orbitStepCheckWord edgeWitnessWidthPoly quotStateWidthPoly aStateWidthPoly
                 wSC (stepDataFromOddEven wu wv)).isEmpty
          then [true] else [])
          (unary (n + 1)) (pair (unary n) (pair (unary r) (pair (ctxStepCtxWord ctx) (encodeList encodeNat xs))))).isEmpty) = true ↔
        ∀ m : Fin (n + 1), ∃ (a : Labels.Label n r) (z_Q w_A x y : Fin n → ℤ)
            (a' : Labels.Label n r) (z_Q' w_A' : Fin n → ℤ),
          posNatToWord (xs.getD (2 * m.val) 0) = encodeOddVert a z_Q w_A x y ∧
          posNatToWord (xs.getD (2 * m.val + 1) 0) = encodeEvenVert a' z_Q' w_A' ∧
          OrbitStepExec P C a z_Q w_A x y a' z_Q' w_A') := fun hxs_len => by
    rw [allTrueUnaryWord_spec]
    refine forall_congr' fun m => ?_
    simp only [fst_pair, sndWord_pair]
    have h2m : unary m.val ++ unary m.val = unary (2 * m.val) := by rw [unary_add_u, two_mul]
    have h2m1 : true :: (unary m.val ++ unary m.val) = unary (2 * m.val + 1) := by rw [h2m]; rfl
    rw [h2m1, h2m, listGetWord_encodeNatList (by omega), listGetWord_encodeNatList (by omega),
      posNatWordFn_encodeNat, posNatWordFn_encodeNat, not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨hod, hev⟩, hst⟩
      obtain ⟨a, z_Q, w_A, x, y, hu⟩ := (isOddVertWord_iff n r _).mp hod
      obtain ⟨a', z_Q', w_A', hv⟩ := (isEvenVertWord_iff n r _).mp hev
      rw [hu, hv, stepDataFromOddEven_encode] at hst
      exact ⟨a, z_Q, w_A, x, y, a', z_Q', w_A', hu, hv, (step_iff _ _ _ _ _ _ _ _).mp hst⟩
    · rintro ⟨a, z_Q, w_A, x, y, a', z_Q', w_A', hu, hv, hst⟩
      rw [hu, hv, stepDataFromOddEven_encode]
      exact ⟨⟨(isOddVertWord_iff n r _).mpr ⟨a, z_Q, w_A, x, y, rfl⟩,
        (isEvenVertWord_iff n r _).mpr ⟨a', z_Q', w_A', rfl⟩⟩,
        (step_iff _ _ _ _ _ _ _ _).mpr hst⟩
  have hres_iff : ∀ (hj : j < r) (a_m : Fin (n + 1) → Labels.Label n r)
      (z_m w_m x_m y_m : Fin (n + 1) → Fin n → ℤ),
      xs.length = 2 * (n + 1) →
      (∀ m : Fin (n + 1), posNatToWord (xs.getD (2 * m.val) 0) =
        encodeOddVert (a_m m) (z_m m) (w_m m) (x_m m) (y_m m)) →
      ((!(intLastNonnegWord (unary n) (ofFnUnaryWithWord (fun s =>
          let wm := sndWord s; let inv := fst s
          let ctx' := fst inv; let wG' := fst (sndWord inv)
          let wju' := fst (sndWord (sndWord inv)); let wxs' := sndWord (sndWord (sndWord inv))
          let wu := posNatWordFn (listGetWord (wm ++ wm) wxs')
          let uS := fst (sndWord wu); let uxy := sndWord (sndWord wu)
          let wzQ := fst (sndWord uS); let wwA := sndWord (sndWord uS)
          let wd := intVecSubWord (fst3 (ctxWp ctx')) (sndWord uxy)
            (intMatMulVecWord (fst3 (ctxWp ctx')) (ctxM ctx') (fst uxy))
          intScaledResidualWord (ctxWp ctx') wG' (ctxCbas ctx') (ctxdA ctx') (ctxdV ctx')
            (ctxcC ctx') (ctxcAF ctx') wju' wwA wzQ wd)
          (unary (n + 1)) (pair ctx (pair (certGuardMatWord (ctxWp ctx) (ctxM ctx))
            (pair (natToUnaryBounded (unary r) (encodeNat j)) (encodeList encodeNat xs)))))).isEmpty) = true ↔
        intLastNonneg n (fun m =>
          if hm : m < n + 1 then
            let i : Fin (n + 1) := ⟨m, hm⟩
            intScaledResidual P C ⟨j, hj⟩ (y_m i - C.M_mat *ᵥ x_m i) (z_m i) (w_m i)
          else 0)) := by
    intro hj a_m z_m w_m x_m y_m hxs_len hxs_u
    rw [ofFnUnaryWithWord_eq]
    let rs : List ℤ := List.ofFn fun i : Fin (n + 1) =>
      intScaledResidual P C ⟨j, hj⟩ (y_m i - C.M_mat *ᵥ x_m i) (z_m i) (w_m i)
    have hlist : encodeList id ((List.finRange (n + 1)).map fun i : Fin (n + 1) =>
        (fun s =>
          let wm := sndWord s; let inv := fst s
          let ctx' := fst inv; let wG' := fst (sndWord inv)
          let wju' := fst (sndWord (sndWord inv)); let wxs' := sndWord (sndWord (sndWord inv))
          let wu := posNatWordFn (listGetWord (wm ++ wm) wxs')
          let uS := fst (sndWord wu); let uxy := sndWord (sndWord wu)
          let wzQ := fst (sndWord uS); let wwA := sndWord (sndWord uS)
          let wd := intVecSubWord (fst3 (ctxWp ctx')) (sndWord uxy)
            (intMatMulVecWord (fst3 (ctxWp ctx')) (ctxM ctx') (fst uxy))
          intScaledResidualWord (ctxWp ctx') wG' (ctxCbas ctx') (ctxdA ctx') (ctxdV ctx')
            (ctxcC ctx') (ctxcAF ctx') wju' wwA wzQ wd)
        (pair (pair ctx (pair (certGuardMatWord (ctxWp ctx) (ctxM ctx))
          (pair (natToUnaryBounded (unary r) (encodeNat j)) (encodeList encodeNat xs)))) (unary i.val))) =
        encodeList encodeInt rs := by
      dsimp only [rs]
      conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro i _
      simp only [fst_pair, sndWord_pair, Function.comp_apply]
      have h2m : unary i.val ++ unary i.val = unary (2 * i.val) := by rw [unary_add_u, two_mul]
      rw [h2m, listGetWord_encodeNatList (by omega), posNatWordFn_encodeNat, hxs_u i]
      simp only [encodeOddVert, encodeEvenState, fst_pair, sndWord_pair, hG,
        natToUnaryBounded_encodeNat (Nat.le_of_lt hj)]
      simp only [ctx, encodeOrbitValidCtx, encodeOrbitValidCtxRaw, ctxWp, ctxM, ctxCbas, ctxdA, ctxdV,
        ctxcC, ctxcAF, dropSnd, fst_pair, sndWord_pair,
        show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows],
        intMatMulVecWord_encodeFin, intVecSubWord_encodeFinVec,
        intScaledResidualWord_spec P (certGuardRow P C.M_mat) C.C_bas C.d_A C.d_V C.c_C C.c_AF
          ⟨j, hj⟩ (w_m i) (z_m i) (y_m i - C.M_mat *ᵥ x_m i)]
      rfl
    rw [hlist, intLastNonnegWord_spec rs (by simp [rs])]
    refine intLastNonneg_congr fun m hm => ?_
    dsimp only [rs]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn, dif_pos (by omega)]
  unfold zMilestoneCheckWord
  dsimp only [p]
  rw [if_pos (by simp only [isPair2, unpair_pair, Option.isSome_some, fst_pair, Bool.and_self]),
    fst_pair, sndWord_pair, fst_pair, sndWord_pair, fst_pair, sndWord_pair,
    if_pos hctx_v, hwn, hwr, hQ, hlen_wxs, hdim_eq,
    show true :: unary n = unary (n + 1) from rfl]
  constructor
  · intro h
    split_ifs at h with hc1 hc2
    · simp only [Bool.and_eq_true] at hc1
      rw [Bool.and_eq_true, Bool.and_eq_true] at hc2
      rcases hc1 with ⟨⟨⟨⟨⟨_, hj'⟩, _⟩, hb'⟩, _⟩, hlen'⟩
      have hj := hlt_r.mp hj'
      have hb := hlt_q.mp hb'
      have hxs_len := hlen_eq.mp hlen'
      have hpos := (hpos_iff hxs_len).mp hc2.1.1
      have hsteps := (hsteps_iff hxs_len).mp hc2.1.2
      have hsteps' : ∀ m : Fin (n + 1), ∃ t : Labels.Label n r × (Fin n → ℤ) × (Fin n → ℤ) ×
          (Fin n → ℤ) × (Fin n → ℤ) × Labels.Label n r × (Fin n → ℤ) × (Fin n → ℤ),
          posNatToWord (xs.getD (2 * m.val) 0) = encodeOddVert t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 ∧
          posNatToWord (xs.getD (2 * m.val + 1) 0) = encodeEvenVert t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2 ∧
          OrbitStepExec P C t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1
            t.2.2.2.2.2.1 t.2.2.2.2.2.2.1 t.2.2.2.2.2.2.2 := fun m => by
        obtain ⟨a, z, w, x, y, a', z', w', h⟩ := hsteps m
        exact ⟨(a, z, w, x, y, a', z', w'), h⟩
      choose t ht using hsteps'
      let a_m m := (t m).1; let a'_m m := (t m).2.2.2.2.2.1
      let z_m m := (t m).2.1; let w_m m := (t m).2.2.1
      let x_m m := (t m).2.2.2.1; let y_m m := (t m).2.2.2.2.1
      let z'_m m := (t m).2.2.2.2.2.2.1; let w'_m m := (t m).2.2.2.2.2.2.2
      have hln := (hres_iff hj a_m z_m w_m x_m y_m hxs_len fun m => (ht m).1).mp hc2.2
      exact ⟨hj, hb, hxs_len, hpos, a_m, a'_m, z_m, w_m, x_m, y_m, z'_m, w'_m, ht, hln⟩
    · exact absurd h (by decide)
    · exact absurd h (by decide)
  · rintro ⟨hj, hb, hxs_len, hpos, a_m, a'_m, z_m, w_m, x_m, y_m, z'_m, w'_m, hst_all, hln⟩
    have hc1 : (!(isValidNatWord (encodeNat j)).isEmpty &&
        !(natLtWord (encodeNat j) (unaryToEncodeNatWord (unary r))).isEmpty &&
        !(isValidNatWord (encodeNat b_phase)).isEmpty &&
        !(natLtWord (encodeNat b_phase) (encodeNat (C.s_per * universalPeriod n))).isEmpty &&
        !(isValidListWord isValidNatWord (encodeList encodeNat xs)).isEmpty &&
        (unary xs.length == unary (2 * (n + 1)))) = true := by
      simp only [hnj, hnb, hwxs_v, hlt_r.mpr hj, hlt_q.mpr hb, hlen_eq.mpr hxs_len, Bool.and_self]
    rw [if_pos hc1]
    have hp1 := (hpos_iff hxs_len).mpr hpos
    have hs1 := (hsteps_iff hxs_len).mpr fun m =>
      ⟨a_m m, z_m m, w_m m, x_m m, y_m m, a'_m m, z'_m m, w'_m m, hst_all m⟩
    have hl1 := (hres_iff hj a_m z_m w_m x_m y_m hxs_len fun m => (hst_all m).1).mpr hln
    rw [if_pos (by simp only [hp1, hs1, hl1, Bool.and_self])]
    decide

def zSeg0QueryWord (p : Word) : Word :=
  let jbCtx := fst p
  let wxs := sndWord p
  let ctx := fst (fst jbCtx)
  let wb := sndWord jbCtx
  let wn := fst3 (ctxWp ctx)
  let wq := ctxQWord ctx
  let wt0 := natAddWord wb (natMulWord (unaryToEncodeNatWord (true :: wn)) wq)
  let wStart := pair (ctxaLbl ctx) (pair (ctxInitZWord ctx) (ctxInitWAWord ctx))
  let wu0 := posNatWordFn (listGetWord [] wxs)
  let wGoal := fst (sndWord wu0)
  pair ctx (pair wt0 (pair wStart (pair [true] wGoal)))

theorem polyTime_zSeg0Query (kit : PolyTimeKit) : TMPolyTime zSeg0QueryWord := by
  have hjb := kit.fst; have hwxs := kit.snd
  have hctx := kit.comp kit.fst (kit.comp kit.fst hjb)
  have hwb := kit.comp kit.snd hjb
  have hwn := polyTime_fst3 kit (polyTime_ctxWp kit hctx)
  have hwt0 := polyTime_natAdd kit hwb
    (polyTime_natMul kit (polyTime_unaryToEncodeNat kit (kit.comp (kit.cons true) hwn)) (polyTime_ctxQ kit hctx))
  have hwStart := kit.pair_fun (polyTime_ctxaLbl kit hctx)
    (kit.pair_fun (polyTime_ctxInitZ kit hctx) (polyTime_ctxInitWA kit hctx))
  have hwu0 := polyTime_posNatWordFn kit (polyTime_listGet kit (kit.const []) hwxs)
  have hwGoal := kit.comp kit.fst (kit.comp kit.snd hwu0)
  exact kit.pair_fun hctx (kit.pair_fun hwt0 (kit.pair_fun hwStart (kit.pair_fun (kit.const [true]) hwGoal)))

def zSeg0Pred (p : Word) : Prop := orbitPathPred (zSeg0QueryWord p)

theorem zSeg0Pred_hasBinaryLoop : VerifiersB.HasBinaryLoop zSeg0Pred := by
  unfold zSeg0Pred
  exact VerifiersB.HasBinaryLoop.preimage orbitPathPred_hasBinaryLoop (polyTime_zSeg0Query RegDSL.regDSL_kit)

def zGapBound (p : Word) : ℕ :=
  if isPair2 p && isPair2 (fst p) && isPair2 (fst (fst p)) &&
     !(isValidOrbitValidCtxWord (fst (fst (fst p)))).isEmpty then
    (fst3 (ctxWp (fst (fst (fst p))))).length
  else 0

theorem polyTime_zGapBound (kit : PolyTimeKit) : TMPolyTime (fun p => encodeNat (zGapBound p)) := by
  have hp := polyTime_and kit (polyTime_and kit (polyTime_and kit (kit.comp kit.isPair kit.id)
    (kit.comp kit.isPair kit.fst)) (kit.comp kit.isPair (kit.comp kit.fst kit.fst)))
    (polyTime_isValidOrbitValidCtx kit (kit.comp kit.fst (kit.comp kit.fst kit.fst)))
  have hwn := polyTime_fst3 kit (polyTime_ctxWp kit (kit.comp kit.fst (kit.comp kit.fst kit.fst)))
  refine tmpoly_congr (fun p => ?_)
    (kit.ite hp (polyTime_unaryToEncodeNat kit hwn) (kit.const (encodeNat 0)))
  unfold zGapBound isPair2
  simp only [not_isEmpty_ite_bool, Bool.and_assoc]
  by_cases hc : ((unpair p).isSome && ((unpair (fst p)).isSome && ((unpair (fst (fst p))).isSome &&
      !(isValidOrbitValidCtxWord (fst (fst (fst p)))).isEmpty))) = true
  · rw [if_pos hc, if_pos hc]
    obtain ⟨n, r, P, M_mat, tightMask, Φ_F, V_AF, c_AF, d_A, d_V,
      C_bas, C_inv, c_C, σ_isE, a_lbl, s_per, x_init, _, _, heq⟩ :=
      (isValidOrbitValidCtxWord_iff _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp
        ((Bool.and_eq_true _ _).mp hc).2).2).2
    rw [heq]
    simp [encodeOrbitValidCtxRaw, ctxWp, Decision.encodePackedRows, unaryToEncodeNatWord_unary]
  · rw [if_neg hc, if_neg hc]

def zGapEqCheckWord (pm : Word) : Word :=
  let p := fst pm; let wm := sndWord pm
  let ctx := fst (fst (fst p)); let wxs := sndWord p
  let wmu := natToUnaryBounded (fst3 (ctxWp ctx)) wm
  let w2m1 := true :: (wmu ++ wmu); let w2m2 := true :: w2m1
  let wv := posNatWordFn (listGetWord w2m1 wxs)
  let wuNext := posNatWordFn (listGetWord w2m2 wxs)
  if (ctxQWord ctx == encodeNat 1) && (sndWord wv == fst (sndWord wuNext)) then [true] else []

def zGapPathPreWord (pm : Word) : Word :=
  if !(natLtWord (encodeNat 1) (ctxQWord (fst (fst (fst (fst pm)))))).isEmpty then [true] else []

def zGapQueryWord (pm : Word) : Word :=
  let p := fst pm; let wm := sndWord pm
  let ctx := fst (fst (fst p)); let wxs := sndWord p
  let wmu := natToUnaryBounded (fst3 (ctxWp ctx)) wm
  let w2m1 := true :: (wmu ++ wmu); let w2m2 := true :: w2m1
  let wv := posNatWordFn (listGetWord w2m1 wxs)
  let wuNext := posNatWordFn (listGetWord w2m2 wxs)
  let wLen := natSubWord (ctxQWord ctx) (encodeNat 1)
  pair ctx (pair wLen (pair (sndWord wv) (pair [true] (fst (sndWord wuNext)))))

theorem polyTime_zGapEqCheck (kit : PolyTimeKit) : TMPolyTime zGapEqCheckWord := by
  have hp := kit.fst; have hwm := kit.snd
  have hctx := kit.comp kit.fst (kit.comp kit.fst (kit.comp kit.fst hp))
  have hwxs := kit.comp kit.snd hp
  have hwmu := VerifiersB.polyTime_natToUnaryBounded kit
    (polyTime_fst3 kit (polyTime_ctxWp kit hctx)) hwm
  have hw2m1 := kit.comp (kit.cons true) (kit.append hwmu hwmu)
  have hw2m2 := kit.comp (kit.cons true) hw2m1
  have hwv := polyTime_posNatWordFn kit (polyTime_listGet kit hw2m1 hwxs)
  have hwu := polyTime_posNatWordFn kit (polyTime_listGet kit hw2m2 hwxs)
  have hcond := polyTime_and kit (kit.wordEq (polyTime_ctxQ kit hctx) (kit.const (encodeNat 1)))
    (kit.wordEq (kit.comp kit.snd hwv) (kit.comp kit.fst (kit.comp kit.snd hwu)))
  refine tmpoly_congr (fun pm => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold zGapEqCheckWord; dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

theorem polyTime_zGapPathPre (kit : PolyTimeKit) : TMPolyTime zGapPathPreWord := by
  have hctx := kit.comp kit.fst (kit.comp kit.fst (kit.comp kit.fst kit.fst))
  refine tmpoly_congr (fun pm => ?_)
    (kit.ite (polyTime_natLt kit (kit.const (encodeNat 1)) (polyTime_ctxQ kit hctx))
      (kit.const [true]) (kit.const []))
  unfold zGapPathPreWord; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

theorem polyTime_zGapQuery (kit : PolyTimeKit) : TMPolyTime zGapQueryWord := by
  have hp := kit.fst; have hwm := kit.snd
  have hctx := kit.comp kit.fst (kit.comp kit.fst (kit.comp kit.fst hp))
  have hwxs := kit.comp kit.snd hp
  have hwmu := VerifiersB.polyTime_natToUnaryBounded kit
    (polyTime_fst3 kit (polyTime_ctxWp kit hctx)) hwm
  have hw2m1 := kit.comp (kit.cons true) (kit.append hwmu hwmu)
  have hw2m2 := kit.comp (kit.cons true) hw2m1
  have hwv := polyTime_posNatWordFn kit (polyTime_listGet kit hw2m1 hwxs)
  have hwu := polyTime_posNatWordFn kit (polyTime_listGet kit hw2m2 hwxs)
  have hwLen := polyTime_natSub kit (polyTime_ctxQ kit hctx) (kit.const (encodeNat 1))
  exact kit.pair_fun hctx (kit.pair_fun hwLen
    (kit.pair_fun (kit.comp kit.snd hwv)
      (kit.pair_fun (kit.const [true]) (kit.comp kit.fst (kit.comp kit.snd hwu)))))

def zGapPred (pm : Word) : Prop :=
  (!(zGapEqCheckWord pm).isEmpty) = true ∨
    ((!(zGapPathPreWord pm).isEmpty) = true ∧ orbitPathPred (zGapQueryWord pm))

theorem zGapPred_hasBinaryLoop : VerifiersB.HasBinaryLoop zGapPred := by
  have h1 : VerifiersB.HasBinaryLoop (fun pm => (!(zGapEqCheckWord pm).isEmpty) = true) :=
    VerifiersB.HasBinaryLoop.ofPolyTimeBool (polyTime_zGapEqCheck RegDSL.regDSL_kit)
      (fun x => by cases (zGapEqCheckWord x).isEmpty <;> simp)
  have h2 : VerifiersB.HasBinaryLoop (fun pm => (!(zGapPathPreWord pm).isEmpty) = true) :=
    VerifiersB.HasBinaryLoop.ofPolyTimeBool (polyTime_zGapPathPre RegDSL.regDSL_kit)
      (fun x => by cases (zGapPathPreWord x).isEmpty <;> simp)
  have h3 : VerifiersB.HasBinaryLoop (fun pm => orbitPathPred (zGapQueryWord pm)) :=
    VerifiersB.HasBinaryLoop.preimage orbitPathPred_hasBinaryLoop (polyTime_zGapQuery RegDSL.regDSL_kit)
  unfold zGapPred
  exact VerifiersB.HasBinaryLoop.union h1 (VerifiersB.HasBinaryLoop.inter h2 h3)

def zGapsPred (p : Word) : Prop :=
  ∀ m < zGapBound p, zGapPred (pair p (encodeNat m))

theorem zGapsPred_hasBinaryLoop : VerifiersB.HasBinaryLoop zGapsPred :=
  hasBinaryLoop_allLt_word zGapPred zGapPred_hasBinaryLoop zGapBound
    (polyTime_zGapBound RegDSL.regDSL_kit)

def zRowTupleLang (p : Word) : Prop :=
  (!(zMilestoneCheckWord p).isEmpty) = true ∧ zSeg0Pred p ∧ zGapsPred p

theorem zRowTupleLang_hasBinaryLoop : VerifiersB.HasBinaryLoop zRowTupleLang :=
  VerifiersB.HasBinaryLoop.inter
    (VerifiersB.HasBinaryLoop.ofPolyTimeBool (polyTime_zMilestoneCheck RegDSL.regDSL_kit)
      (fun x => by cases (zMilestoneCheckWord x).isEmpty <;> simp))
    (VerifiersB.HasBinaryLoop.inter zSeg0Pred_hasBinaryLoop zGapsPred_hasBinaryLoop)

def zMilestonesDim (jbCtx : Word) : ℕ :=
  if isPair2 jbCtx && isPair2 (fst jbCtx) && !(isValidOrbitValidCtxWord (fst (fst jbCtx))).isEmpty then
    2 * ((fst3 (ctxWp (fst (fst jbCtx)))).length + 1)
  else 0

def zMilestoneBound (jbCtx : Word) : ℕ :=
  if isPair2 jbCtx && isPair2 (fst jbCtx) && !(isValidOrbitValidCtxWord (fst (fst jbCtx))).isEmpty then
    2 ^ (ctxVertLen (fst (fst jbCtx)) + 1)
  else 1

def zRowInnerPred (jbCtx : Word) : Prop :=
  ∃ xs : List ℕ, xs.length = zMilestonesDim jbCtx ∧
    (∀ c ∈ xs, c < zMilestoneBound jbCtx) ∧
    zRowTupleLang (pair jbCtx (encodeList encodeNat xs))

theorem zRowInnerPred_hasBinaryLoop : VerifiersB.HasBinaryLoop zRowInnerPred := by
  let kit := RegDSL.regDSL_kit
  have hcond := polyTime_and kit (polyTime_and kit (kit.comp kit.isPair kit.id)
    (kit.comp kit.isPair kit.fst))
    (polyTime_isValidOrbitValidCtx kit (kit.comp kit.fst kit.fst))
  have hctx := kit.comp kit.fst kit.fst
  have hwn := polyTime_fst3 kit (polyTime_ctxWp kit hctx)
  have hdim_pt : TMPolyTime (fun jb => unary (zMilestonesDim jb)) := by
    refine tmpoly_congr (fun jb => ?_)
      (kit.ite hcond (kit.comp (kit.cons true) (kit.comp (kit.cons true) (kit.append hwn hwn))) (kit.const []))
    unfold zMilestonesDim isPair2
    simp only [not_isEmpty_ite_bool, Bool.and_assoc]
    by_cases hc : ((unpair jb).isSome && ((unpair (fst jb)).isSome &&
        !(isValidOrbitValidCtxWord (fst (fst jb))).isEmpty)) = true
    · rw [if_pos hc, if_pos hc]
      obtain ⟨n, r, P, M_mat, tightMask, Φ_F, V_AF, c_AF, d_A, d_V,
        C_bas, C_inv, c_C, σ_isE, a_lbl, s_per, x_init, _, _, heq⟩ :=
        (isValidOrbitValidCtxWord_iff _).mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).2).2
      rw [heq]
      simp only [encodeOrbitValidCtxRaw, ctxWp, fst_pair, Decision.encodePackedRows, length_unary, unary_add_u]
      rw [show true :: true :: unary (n + n) = unary (n + n + 2) from rfl]
      congr 1; omega
    · rw [if_neg hc, if_neg hc]; rfl
  have hbound_pt : TMPolyTime (fun jb => encodeNat (zMilestoneBound jb)) := by
    refine tmpoly_congr (fun jb => ?_)
      (kit.ite hcond (polyTime_twoPowNat kit (kit.comp (kit.cons true) (polyTime_ctxVertLenWord kit hctx)))
        (kit.const (encodeNat 1)))
    unfold zMilestoneBound isPair2
    simp only [not_isEmpty_ite_bool, Bool.and_assoc]
    by_cases hc : ((unpair jb).isSome && ((unpair (fst jb)).isSome &&
        !(isValidOrbitValidCtxWord (fst (fst jb))).isEmpty)) = true
    · rw [if_pos hc, if_pos hc]
      have hv := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hc).2).2
      rw [ctxVertLenWord_eq_unary_of_valid hv, show true :: unary (ctxVertLen (fst (fst jb))) =
        unary (ctxVertLen (fst (fst jb)) + 1) from rfl, twoPowNatWord_unary]
    · rw [if_neg hc, if_neg hc]
  have hbound_pos : ∀ jb, 0 < zMilestoneBound jb := fun jb => by
    unfold zMilestoneBound; split_ifs <;> positivity
  have htuple : VerifiersB.HasBinaryLoop
      (fun p => ∃ jb xs, p = pair jb (encodeList encodeNat xs) ∧ zRowTupleLang (pair jb (encodeList encodeNat xs))) := by
    refine VerifiersB.HasBinaryLoop.congr (fun p => ?_) zRowTupleLang_hasBinaryLoop
    constructor
    · intro hp
      have hm := hp.1
      by_cases hpair : isPair2 p = true
      · obtain ⟨jb, wxs, rfl⟩ := (isPair2_iff_ex p).mp hpair
        have hwv : (!(isValidListWord isValidNatWord wxs).isEmpty) = true := by
          by_contra hnv
          have hne : (isValidListWord isValidNatWord wxs).isEmpty = true := by
            cases h0 : (isValidListWord isValidNatWord wxs).isEmpty <;> simp_all
          unfold zMilestoneCheckWord at hm
          simp only [fst_pair, sndWord_pair] at hm
          split_ifs at hm <;> simp_all
        obtain ⟨xs, hdec⟩ := Option.isSome_iff_exists.mp
          ((isValidListWord_iff_decodeList_isSome decodeNat_eq_some_iff
            isValidNatWord isValidNatWord_eq_true_iff wxs).mp hwv)
        have hwxs : wxs = encodeList encodeNat xs :=
          (decodeList_eq_some_iff decodeNat_eq_some_iff wxs xs).mp hdec
        rw [hwxs] at hp ⊢
        exact ⟨jb, xs, rfl, hp⟩
      · unfold zMilestoneCheckWord at hm
        rw [if_neg (by simp [hpair])] at hm; simp at hm
    · rintro ⟨jb, xs, rfl, hp⟩; exact hp
  exact VerifiersB.HasBinaryLoop.existsBoundedTuple
    (fun jb xs => zRowTupleLang (pair jb (encodeList encodeNat xs)))
    htuple zMilestonesDim zMilestoneBound hdim_pt hbound_pt hbound_pos

set_option maxHeartbeats 800000 in
theorem zRowInnerPred_encode_iff {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (hΦF : C.Φ_F.natDegree ≤ n) (hVAF : C.V_AF.natDegree ≤ n)
    (j : Fin r) (b_phase : ℕ) (hb : b_phase < C.s_per * universalPeriod n) :
    zRowInnerPred (pair (pair (encodeOrbitValidCtx P C) (encodeNat j.val)) (encodeNat b_phase)) ↔
      let T_len := b_phase + (2 * n + 1) * (C.s_per * universalPeriod n) + 1
      ∃ (a_seq : ℕ → Labels.Label n r) (z_Q_seq w_A_seq x_seq y_seq : ℕ → Fin n → ℤ),
        a_seq 0 = C.a_lbl ∧
        z_Q_seq 0 = quotCoord C.C_inv C.d_A C.d_V C.x_init ∧
        w_A_seq 0 = matPA C.M_mat C.Φ_F C.V_AF *ᵥ C.x_init ∧
        (∀ t < T_len, OrbitStepExec P C (a_seq t) (z_Q_seq t) (w_A_seq t)
          (x_seq t) (y_seq t) (a_seq (t + 1)) (z_Q_seq (t + 1)) (w_A_seq (t + 1))) ∧
        intLastNonneg n (fun m =>
          let tm := b_phase + (n + 1 + m) * (C.s_per * universalPeriod n)
          intScaledResidual P C j (y_seq tm - C.M_mat *ᵥ x_seq tm) (z_Q_seq tm) (w_A_seq tm)) := by
  let ctx := encodeOrbitValidCtx P C
  let jbCtx := pair (pair ctx (encodeNat j.val)) (encodeNat b_phase)
  let q := C.s_per * universalPeriod n
  let T_len := b_phase + (2 * n + 1) * q + 1
  have hq_pos : 1 ≤ q := Nat.lt_of_le_of_lt (Nat.zero_le b_phase) hb
  have hctx_v := isValidOrbitValidCtxWord_encode P C
  have hwn : fst3 (ctxWp ctx) = unary n := by
    simp [ctx, encodeOrbitValidCtx, encodeOrbitValidCtxRaw, ctxWp, Decision.encodePackedRows]
  have hQ : ctxQWord ctx = encodeNat q :=
    ctxQWord_spec P C.M_mat C.tightMask C.Φ_F C.V_AF C.c_AF C.d_A C.d_V
      C.C_bas C.C_inv C.c_C C.σ_isE C.a_lbl C.s_per C.x_init
  have hwn' : fst3 (ctxWp (encodeOrbitValidCtx P C)) = unary n := hwn
  have hQ' : ctxQWord (encodeOrbitValidCtx P C) = encodeNat q := hQ
  have hInitZ := ctxInitZWord_spec P C.M_mat C.tightMask C.Φ_F C.V_AF C.c_AF C.d_A C.d_V C.C_bas C.C_inv C.c_C C.σ_isE C.a_lbl C.s_per C.x_init
  have hInitWA := ctxInitWAWord_spec P C.M_mat C.tightMask C.Φ_F C.V_AF C.c_AF C.d_A C.d_V C.C_bas C.C_inv C.c_C C.σ_isE C.a_lbl C.s_per C.x_init hΦF hVAF
  change ctxInitZWord ctx = _ at hInitZ; change ctxInitWAWord ctx = _ at hInitWA
  have haLbl : ctxaLbl ctx = encodeFinMatrix encodeInt (Matrix.of C.a_lbl) := by simp [ctx, encodeOrbitValidCtx, encodeOrbitValidCtxRaw, ctxaLbl, dropSnd]; rfl
  have hdim_eq : zMilestonesDim jbCtx = 2 * (n + 1) := by
    unfold zMilestonesDim; dsimp only [jbCtx]
    rw [fst_pair, fst_pair, if_pos (by simp only [isPair2, unpair_pair, Option.isSome_some, Bool.and_true]; exact hctx_v), hwn, length_unary]
  have hbd_eq : zMilestoneBound jbCtx = 2 ^ (ctxVertLen ctx + 1) := by
    unfold zMilestoneBound; dsimp only [jbCtx]
    rw [fst_pair, fst_pair, if_pos (by simp only [isPair2, unpair_pair, Option.isSome_some, Bool.and_true]; exact hctx_v)]
  have hgb_eq : ∀ xs, zGapBound (pair jbCtx (encodeList encodeNat xs)) = n := fun xs => by
    unfold zGapBound; dsimp only [jbCtx]; rw [fst_pair, fst_pair, fst_pair,
      if_pos (by simp only [isPair2, unpair_pair, Option.isSome_some, Bool.and_true]; exact hctx_v), hwn, length_unary]
  have htm_lt : ∀ m ≤ n, b_phase + (n + 1 + m) * q < T_len := fun m hm => by
    have hmul := Nat.mul_le_mul_right q (show n + 1 + m ≤ 2 * n + 1 by omega); dsimp [T_len]; omega
  constructor
  · rintro ⟨xs, hxs_len, _, hm, hseg0, hgaps⟩
    obtain ⟨_, _, _, _, a_m, a'_m, z_m, w_m, x_m, y_m, z'_m, w'_m, hst_all, hln⟩ :=
      (zMilestoneCheckWord_encode_iff P C hΦF hVAF j.val b_phase xs).mp hm
    have hxs_len' : xs.length = 2 * (n + 1) := hxs_len.trans hdim_eq
    let t0 := b_phase + (n + 1) * q
    have ht0_pos : 1 ≤ t0 := by
      have : q ≤ (n + 1) * q := Nat.le_mul_of_pos_left q (Nat.succ_pos n); dsimp [t0]; omega
    have hseg0_q : zSeg0QueryWord (pair jbCtx (encodeList encodeNat xs)) =
        pair ctx (pair (encodeNat t0) (pair (encodeEvenState C.a_lbl (quotCoord C.C_inv C.d_A C.d_V C.x_init)
            (matPA C.M_mat C.Φ_F C.V_AF *ᵥ C.x_init)) (pair (boolWord true) (encodeEvenState (a_m 0) (z_m 0) (w_m 0))))) := by
      unfold zSeg0QueryWord; dsimp only [jbCtx]
      simp only [fst_pair, sndWord_pair, hwn, hQ, haLbl, hInitZ, hInitWA]
      rw [show true :: unary n = unary (n + 1) from rfl, unaryToEncodeNatWord_unary,
        natMulWord_encodeNat, natAddWord_encodeNat]
      have hg0 : listGetWord [] (encodeList encodeNat xs) = encodeNat (xs.getD 0 0) := by
        change listGetWord (unary 0) _ = _; exact listGetWord_encodeNatList (by omega)
      rw [hg0, posNatWordFn_encodeNat, show (xs.getD 0 0) = xs.getD (2 * (0 : Fin (n + 1)).val) 0 from rfl, (hst_all 0).1]
      dsimp only [encodeOddVert, encodeEvenState]; simp only [fst_pair, sndWord_pair]
      rw [show ([true] : Word) = boolWord true from rfl]
    unfold zSeg0Pred at hseg0
    have hsp0 := orbitPathPred_iff P C hΦF hVAF ht0_pos C.a_lbl (quotCoord C.C_inv C.d_A C.d_V C.x_init)
      (matPA C.M_mat C.Φ_F C.V_AF *ᵥ C.x_init) true (a_m 0) (z_m 0) (w_m 0)
    dsimp only at hsp0; rw [if_pos rfl] at hsp0; rw [hseg0_q, hsp0] at hseg0
    obtain ⟨a0s, z0s, w0s, x0s, y0s, ha0s, hz0s, hw0s, hst0, ha0e, hz0e, hw0e⟩ := hseg0
    have hw0e' : w0s t0 = w_m 0 := hw0e rfl
    have hgap_step : ∀ m (hm_n : m < n),
        ∃ gt : ℕ → Labels.Label n r × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ),
          (gt 0).1 = a'_m ⟨m, by omega⟩ ∧ (gt 0).2.1 = z'_m ⟨m, by omega⟩ ∧ (gt 0).2.2.1 = w'_m ⟨m, by omega⟩ ∧
          (∀ t < q - 1, OrbitStepExec P C (gt t).1 (gt t).2.1 (gt t).2.2.1 (gt t).2.2.2.1 (gt t).2.2.2.2
            (gt (t + 1)).1 (gt (t + 1)).2.1 (gt (t + 1)).2.2.1) ∧
          (gt (q - 1)).1 = a_m ⟨m + 1, by omega⟩ ∧ (gt (q - 1)).2.1 = z_m ⟨m + 1, by omega⟩ ∧
          (gt (q - 1)).2.2.1 = w_m ⟨m + 1, by omega⟩ := by
      intro m hm_n
      have hg := hgaps m (by rw [hgb_eq]; exact hm_n)
      have hm_lt1 : m < n + 1 := by omega
      have h2m1 : listGetWord (unary (2 * m + 1)) (encodeList encodeNat xs) =
          encodeNat (xs.getD (2 * (⟨m, hm_lt1⟩ : Fin (n + 1)).val + 1) 0) :=
        listGetWord_encodeNatList (by rw [hxs_len']; omega)
      have h2m2 : listGetWord (unary (2 * m + 2)) (encodeList encodeNat xs) =
          encodeNat (xs.getD (2 * (⟨m + 1, by omega⟩ : Fin (n + 1)).val) 0) :=
        listGetWord_encodeNatList (by rw [hxs_len']; omega)
      by_cases hq1 : q = 1
      · rcases hg with heq | ⟨hpre, _⟩
        · unfold zGapEqCheckWord at heq
          simp only [fst_pair, sndWord_pair, hwn', natToUnaryBounded_encodeNat (Nat.le_of_lt hm_n), hQ'] at heq
          rw [show true :: (unary m ++ unary m) = unary (2 * m + 1) from by rw [unary_add_u, two_mul]; rfl,
            show true :: unary (2 * m + 1) = unary (2 * m + 2) from rfl, h2m1, h2m2, posNatWordFn_encodeNat,
            posNatWordFn_encodeNat, (hst_all ⟨m, hm_lt1⟩).2.1, (hst_all ⟨m + 1, by omega⟩).1] at heq
          rw [not_isEmpty_ite_bool, Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at heq
          have heq2 := heq.2
          dsimp only [encodeEvenVert, encodeOddVert] at heq2
          rw [sndWord_pair, sndWord_pair, fst_pair] at heq2
          obtain ⟨ha', hz', hw'⟩ := encodeEvenState_inj heq2
          refine ⟨fun _ => (a'_m ⟨m, hm_lt1⟩, z'_m ⟨m, hm_lt1⟩, w'_m ⟨m, hm_lt1⟩, 0, 0),
            rfl, rfl, rfl, fun t ht => by omega, ?_, ?_, ?_⟩ <;> simp [hq1, ha', hz', hw']
        · unfold zGapPathPreWord at hpre
          simp only [fst_pair, hQ', hq1, natLtWord_encodeNat] at hpre
          exact absurd hpre (by decide)
      · have hq2 : 2 ≤ q := by omega
        rcases hg with heq | ⟨_, hpath⟩
        · unfold zGapEqCheckWord at heq
          simp only [fst_pair, sndWord_pair, hQ'] at heq
          rw [not_isEmpty_ite_bool, Bool.and_eq_true, beq_iff_eq] at heq
          exact absurd (encodeNat_injective heq.1) (by omega)
        · have hgq : zGapQueryWord (pair (pair jbCtx (encodeList encodeNat xs)) (encodeNat m)) =
              pair ctx (pair (encodeNat (q - 1)) (pair (encodeEvenState (a'_m ⟨m, hm_lt1⟩) (z'_m ⟨m, hm_lt1⟩) (w'_m ⟨m, hm_lt1⟩))
                (pair (boolWord true) (encodeEvenState (a_m ⟨m + 1, by omega⟩) (z_m ⟨m + 1, by omega⟩) (w_m ⟨m + 1, by omega⟩))))) := by
            unfold zGapQueryWord; dsimp only [jbCtx]
            simp only [fst_pair, sndWord_pair, hwn, natToUnaryBounded_encodeNat (Nat.le_of_lt hm_n), hQ, natSubWord_encodeNat]
            rw [show true :: (unary m ++ unary m) = unary (2 * m + 1) from by rw [unary_add_u, two_mul]; rfl,
              show true :: unary (2 * m + 1) = unary (2 * m + 2) from rfl, h2m1, h2m2, posNatWordFn_encodeNat,
              posNatWordFn_encodeNat, (hst_all ⟨m, hm_lt1⟩).2.1, (hst_all ⟨m + 1, by omega⟩).1]
            dsimp only [encodeEvenVert, encodeOddVert]; simp only [fst_pair, sndWord_pair]
            rw [show ([true] : Word) = boolWord true from rfl]
          have hspg := orbitPathPred_iff P C hΦF hVAF (by omega : 1 ≤ q - 1) (a'_m ⟨m, hm_lt1⟩) (z'_m ⟨m, hm_lt1⟩)
            (w'_m ⟨m, hm_lt1⟩) true (a_m ⟨m + 1, by omega⟩) (z_m ⟨m + 1, by omega⟩) (w_m ⟨m + 1, by omega⟩)
          dsimp only at hspg; rw [if_pos rfl] at hspg
          rw [show pair (pair (encodeOrbitValidCtx P C) (encodeNat j.val)) (encodeNat b_phase) = jbCtx from rfl] at hpath
          rw [hgq, hspg] at hpath
          obtain ⟨ga, gz, gw, gx, gy, ga0, gz0, gw0, hgst, gae, gze, gwe⟩ := hpath
          exact ⟨fun t => (ga t, gz t, gw t, gx t, gy t), ga0, gz0, gw0, hgst, gae, gze, gwe rfl⟩
    choose gt hgt using hgap_step
    let ga m (hm : m < n) t := (gt m hm t).1; let gz m (hm : m < n) t := (gt m hm t).2.1
    let gw m (hm : m < n) t := (gt m hm t).2.2.1; let gx m (hm : m < n) t := (gt m hm t).2.2.2.1
    let gy m (hm : m < n) t := (gt m hm t).2.2.2.2
    have hga0 : ∀ m hm, ga m hm 0 = a'_m ⟨m, by omega⟩ := fun m hm => (hgt m hm).1
    have hgz0 : ∀ m hm, gz m hm 0 = z'_m ⟨m, by omega⟩ := fun m hm => (hgt m hm).2.1
    have hgw0 : ∀ m hm, gw m hm 0 = w'_m ⟨m, by omega⟩ := fun m hm => (hgt m hm).2.2.1
    have hgst : ∀ m hm t, t < q - 1 → OrbitStepExec P C (ga m hm t) (gz m hm t) (gw m hm t)
      (gx m hm t) (gy m hm t) (ga m hm (t + 1)) (gz m hm (t + 1)) (gw m hm (t + 1)) := fun m hm => (hgt m hm).2.2.2.1
    have hgae : ∀ m hm, ga m hm (q - 1) = a_m ⟨m + 1, by omega⟩ := fun m hm => (hgt m hm).2.2.2.2.1
    have hgze : ∀ m hm, gz m hm (q - 1) = z_m ⟨m + 1, by omega⟩ := fun m hm => (hgt m hm).2.2.2.2.2.1
    have hgwe : ∀ m hm, gw m hm (q - 1) = w_m ⟨m + 1, by omega⟩ := fun m hm => (hgt m hm).2.2.2.2.2.2
    let st : ℕ → Labels.Label n r × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) × (Fin n → ℤ) := fun t =>
      if t < t0 then (a0s t, z0s t, w0s t, x0s t, y0s t)
      else
        let m := (t - t0) / q
        let off := (t - t0) % q
        if hm : m ≤ n then
          if off = 0 then (a_m ⟨m, by omega⟩, z_m ⟨m, by omega⟩, w_m ⟨m, by omega⟩, x_m ⟨m, by omega⟩, y_m ⟨m, by omega⟩)
          else if hm' : m < n then (ga m hm' (off - 1), gz m hm' (off - 1), gw m hm' (off - 1), gx m hm' (off - 1), gy m hm' (off - 1))
          else (a'_m ⟨m, by omega⟩, z'_m ⟨m, by omega⟩, w'_m ⟨m, by omega⟩, 0, 0)
        else (a'_m ⟨n, Nat.lt_succ_self n⟩, z'_m ⟨n, Nat.lt_succ_self n⟩, w'_m ⟨n, Nat.lt_succ_self n⟩, 0, 0)
    let A : ℕ → Labels.Label n r := fun t => (st t).1; let Z : ℕ → Fin n → ℤ := fun t => (st t).2.1
    let W : ℕ → Fin n → ℤ := fun t => (st t).2.2.1; let X : ℕ → Fin n → ℤ := fun t => (st t).2.2.2.1
    let Y : ℕ → Fin n → ℤ := fun t => (st t).2.2.2.2
    have hst_tm : ∀ m (hm : m ≤ n), st (t0 + m * q) =
        (a_m ⟨m, by omega⟩, z_m ⟨m, by omega⟩, w_m ⟨m, by omega⟩, x_m ⟨m, by omega⟩, y_m ⟨m, by omega⟩) := by
      intro m hm; dsimp only [st]
      simp only [if_neg (by omega : ¬ t0 + m * q < t0), Nat.add_sub_cancel_left,
        Nat.mul_div_left m hq_pos, Nat.mul_mod_left m q, hm, ↓reduceDIte, ↓reduceIte]
    have hga_eq : ∀ {m₁ m₂} (h1 : m₁ < n) (h2 : m₂ < n), m₁ = m₂ → ∀ {k₁ k₂}, k₁ = k₂ →
        (ga m₁ h1 k₁, gz m₁ h1 k₁, gw m₁ h1 k₁, gx m₁ h1 k₁, gy m₁ h1 k₁) =
        (ga m₂ h2 k₂, gz m₂ h2 k₂, gw m₂ h2 k₂, gx m₂ h2 k₂, gy m₂ h2 k₂) := by
      rintro m₁ _ h1 h2 rfl k₁ _ rfl; rfl
    have h0_lt : 0 < t0 := ht0_pos
    refine ⟨A, Z, W, X, Y, by dsimp [A, st]; rw [if_pos h0_lt]; exact ha0s,
      by dsimp [Z, st]; rw [if_pos h0_lt]; exact hz0s,
      by dsimp [W, st]; rw [if_pos h0_lt]; exact hw0s, fun t ht => ?_, ?_⟩
    · by_cases ht_0 : t < t0
      · have hst := hst0 t ht_0
        have hlt : A t = a0s t ∧ Z t = z0s t ∧ W t = w0s t ∧ X t = x0s t ∧ Y t = y0s t := by
          simp [A, Z, W, X, Y, st, ht_0]
        rw [hlt.1, hlt.2.1, hlt.2.2.1, hlt.2.2.2.1, hlt.2.2.2.2]
        by_cases ht1 : t + 1 < t0
        · simpa [A, Z, W, st, ht1] using hst
        · have heq_t1 : t + 1 = t0 := by omega
          rw [heq_t1] at hst
          have hst0' := hst_tm 0 (Nat.zero_le n); rw [Nat.zero_mul, Nat.add_zero] at hst0'
          have ha1 : A t0 = a_m 0 := congrArg Prod.fst hst0'
          have hz1 : Z t0 = z_m 0 := congrArg (fun p => p.2.1) hst0'
          have hw1 : W t0 = w_m 0 := congrArg (fun p => p.2.2.1) hst0'
          rw [heq_t1, ha1, hz1, hw1, ← ha0e, ← hz0e, ← hw0e']; exact hst
      · set d := t - t0
        have hT_eq : b_phase + (2 * n + 1) * (C.s_per * universalPeriod n) + 1 = t0 + n * q + 1 := by
          dsimp [t0, q]; ring
        have hge_t0 : t0 ≤ t := Nat.le_of_not_lt ht_0
        have hd_le : d ≤ n * q := by dsimp [d]; rw [hT_eq] at ht; omega
        have hm_le : d / q ≤ n := Nat.div_le_of_le_mul (by rwa [mul_comm])
        have hoff_lt : d % q < q := Nat.mod_lt d hq_pos
        have hdm_full : d = (d / q) * q + d % q := by
          have := Nat.div_add_mod d q; rw [mul_comm] at this; exact this.symm
        by_cases hoff0 : d % q = 0
        · have hdv : t = t0 + (d / q) * q := by dsimp [d] at *; omega
          have hst_m := (hst_all ⟨d / q, by omega⟩).2.2
          have hstL : st t = (a_m ⟨d / q, by omega⟩, z_m ⟨d / q, by omega⟩,
              w_m ⟨d / q, by omega⟩, x_m ⟨d / q, by omega⟩, y_m ⟨d / q, by omega⟩) := by
            have htm := hst_tm (d / q) hm_le; rwa [← hdv] at htm
          simp only [A, Z, W, X, Y, hstL]
          by_cases hqn : d / q = n
          · have ht1_ge : ¬ (t + 1 < t0) := by omega
            have hd1 : t + 1 - t0 = n * q + 1 := by rw [hdv, hqn]; omega
            have hidx : (⟨d / q, by omega⟩ : Fin (n + 1)) = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hqn
            by_cases hq1 : q = 1
            · have hm1 : ¬ ((t + 1 - t0) / q ≤ n) := by rw [hd1, hq1]; omega
              have hstR : st (t + 1) = (a'_m ⟨n, Nat.lt_succ_self n⟩, z'_m ⟨n, Nat.lt_succ_self n⟩,
                  w'_m ⟨n, Nat.lt_succ_self n⟩, 0, 0) := by dsimp only [st]; rw [if_neg ht1_ge, dif_neg hm1]
              rw [hstR]; simpa only [hidx] using hst_m
            · have hdiv1 : (t + 1 - t0) / q = n := by
                rw [hd1, add_comm, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt (by omega)]; omega
              have hmod1 : (t + 1 - t0) % q = 1 := by
                rw [hd1, mul_comm n q, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
              have hstR : st (t + 1) = (a'_m ⟨n, Nat.lt_succ_self n⟩, z'_m ⟨n, Nat.lt_succ_self n⟩,
                  w'_m ⟨n, Nat.lt_succ_self n⟩, 0, 0) := by
                dsimp only [st]
                simp only [ht1_ge, ↓reduceIte, hdiv1, hmod1, le_refl n, ↓reduceDIte,
                  show ¬ ((1 : ℕ) = 0) by decide, lt_irrefl n]
              rw [hstR]; simpa only [hidx] using hst_m
          · have hm_lt : d / q < n := by omega
            by_cases hq1 : q = 1
            · have ht1_eq : t + 1 = t0 + (d / q + 1) * q := by rw [hdv, hq1]; omega
              have hstR := hst_tm (d / q + 1) (by omega)
              have hstR' : st (t + 1) = (a_m ⟨d / q + 1, by omega⟩, z_m ⟨d / q + 1, by omega⟩,
                  w_m ⟨d / q + 1, by omega⟩, x_m ⟨d / q + 1, by omega⟩, y_m ⟨d / q + 1, by omega⟩) := by
                rwa [← ht1_eq] at hstR
              rw [hstR']
              have hag_eq : a'_m ⟨d / q, by omega⟩ = a_m ⟨d / q + 1, by omega⟩ := by
                rw [← hga0 (d / q) hm_lt, show 0 = q - 1 by omega, hgae (d / q) hm_lt]
              have hzg_eq : z'_m ⟨d / q, by omega⟩ = z_m ⟨d / q + 1, by omega⟩ := by
                rw [← hgz0 (d / q) hm_lt, show 0 = q - 1 by omega, hgze (d / q) hm_lt]
              have hwg_eq : w'_m ⟨d / q, by omega⟩ = w_m ⟨d / q + 1, by omega⟩ := by
                rw [← hgw0 (d / q) hm_lt, show 0 = q - 1 by omega, hgwe (d / q) hm_lt]
              dsimp only; rw [← hag_eq, ← hzg_eq, ← hwg_eq]; exact hst_m
            · have ht1_ge : ¬ (t + 1 < t0) := by omega
              have hd1 : t + 1 - t0 = (d / q) * q + 1 := by rw [hdv]; omega
              have hdiv1 : (t + 1 - t0) / q = d / q := by
                rw [hd1, add_comm, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt (by omega)]; omega
              have hmod1 : (t + 1 - t0) % q = 1 := by
                rw [hd1, mul_comm (d / q) q, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
              have hstR : st (t + 1) = (ga (d / q) hm_lt 0, gz (d / q) hm_lt 0, gw (d / q) hm_lt 0,
                  gx (d / q) hm_lt 0, gy (d / q) hm_lt 0) := by
                dsimp only [st]
                simp only [ht1_ge, ↓reduceIte, hdiv1, hmod1, hm_le, ↓reduceDIte,
                  show ¬ ((1 : ℕ) = 0) by decide, hm_lt]
                exact hga_eq _ _ hdiv1 rfl
              rw [hstR]; dsimp only; rw [hga0 (d / q) hm_lt, hgz0 (d / q) hm_lt, hgw0 (d / q) hm_lt]; exact hst_m
        · have hm_lt : d / q < n := by
            by_contra hge_n
            have heqn : d / q = n := by omega
            rw [heqn] at hdm_full; omega
          have hst_g := hgst (d / q) hm_lt (d % q - 1) (by omega)
          have hstL : st t = (ga (d / q) hm_lt (d % q - 1), gz (d / q) hm_lt (d % q - 1),
              gw (d / q) hm_lt (d % q - 1), gx (d / q) hm_lt (d % q - 1), gy (d / q) hm_lt (d % q - 1)) := by
            dsimp only [st]; rw [if_neg ht_0, dif_pos hm_le, if_neg hoff0, dif_pos hm_lt]
          simp only [A, Z, W, X, Y, hstL]
          by_cases hoff_end : d % q + 1 = q
          · have ht1_eq : t + 1 = t0 + (d / q + 1) * q := by
              dsimp [d] at *; rw [Nat.add_mul, Nat.one_mul]; omega
            have hstR := hst_tm (d / q + 1) (by omega)
            have hstR' : st (t + 1) = (a_m ⟨d / q + 1, by omega⟩, z_m ⟨d / q + 1, by omega⟩,
                w_m ⟨d / q + 1, by omega⟩, x_m ⟨d / q + 1, by omega⟩, y_m ⟨d / q + 1, by omega⟩) := by
              rwa [← ht1_eq] at hstR
            rw [hstR']; dsimp only; rw [← hgae (d / q) hm_lt, ← hgze (d / q) hm_lt, ← hgwe (d / q) hm_lt]
            rwa [show d % q - 1 + 1 = q - 1 by omega] at hst_g
          · have ht1_ge : ¬ (t + 1 < t0) := by omega
            have hd1 : t + 1 - t0 = (d / q) * q + (d % q + 1) := by dsimp [d] at *; omega
            have hdiv1 : (t + 1 - t0) / q = d / q := by
              rw [hd1, add_comm, Nat.add_mul_div_right _ _ hq_pos, Nat.div_eq_of_lt (by omega)]; omega
            have hmod1 : (t + 1 - t0) % q = d % q + 1 := by
              rw [hd1, mul_comm (d / q) q, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)
            have hstR : st (t + 1) = (ga (d / q) hm_lt (d % q), gz (d / q) hm_lt (d % q),
                gw (d / q) hm_lt (d % q), gx (d / q) hm_lt (d % q), gy (d / q) hm_lt (d % q)) := by
              dsimp only [st]
              simp only [ht1_ge, ↓reduceIte, hdiv1, hmod1, hm_le, ↓reduceDIte,
                show ¬ (d % q + 1 = 0) by omega, hm_lt, Nat.add_sub_cancel]
              exact hga_eq _ _ hdiv1 rfl
            rw [hstR]
            rwa [show d % q - 1 + 1 = d % q by omega] at hst_g
    · refine (intLastNonneg_congr fun m hm => ?_).mp hln
      rw [dif_pos (Nat.lt_succ_of_le hm)]
      have htm : b_phase + (n + 1 + m) * q = t0 + m * q := by dsimp [t0]; ring
      have hm_eq := hst_tm m hm
      rw [htm]
      simp only [Z, W, X, Y, hm_eq]
  · rintro ⟨a_seq, z_Q_seq, w_A_seq, x_seq, y_seq, ha0, hz0, hw0, hsteps, hln⟩
    let tm : Fin (n + 1) → ℕ := fun m => b_phase + (n + 1 + m.val) * q
    let uWord : Fin (n + 1) → Word := fun m =>
      encodeOddVert (a_seq (tm m)) (z_Q_seq (tm m)) (w_A_seq (tm m)) (x_seq (tm m)) (y_seq (tm m))
    let vWord : Fin (n + 1) → Word := fun m =>
      encodeEvenVert (a_seq (tm m + 1)) (z_Q_seq (tm m + 1)) (w_A_seq (tm m + 1))
    let xs : List ℕ := List.ofFn fun i : Fin (2 * (n + 1)) =>
      if hpar : i.val % 2 = 0 then wordToPosNat (uWord ⟨i.val / 2, by omega⟩)
      else wordToPosNat (vWord ⟨i.val / 2, by omega⟩)
    have hxs_len : xs.length = 2 * (n + 1) := by simp [xs]; omega
    have hxs_u : ∀ m : Fin (n + 1), xs.getD (2 * m.val) 0 = wordToPosNat (uWord m) := fun m => by
      rw [List.getD_eq_getElem _ _ (by simp [hxs_len]; omega)]
      simp only [xs, List.getElem_ofFn, Fin.val_mk]
      rw [dif_pos (by omega)]
      exact congrArg (fun k => wordToPosNat (uWord k)) (Fin.ext (by simp))
    have hxs_v : ∀ m : Fin (n + 1), xs.getD (2 * m.val + 1) 0 = wordToPosNat (vWord m) := fun m => by
      rw [List.getD_eq_getElem _ _ (by simp [hxs_len]; omega)]
      simp only [xs, List.getElem_ofFn, Fin.val_mk]
      rw [dif_neg (by omega)]
      exact congrArg (fun k => wordToPosNat (vWord k)) (Fin.ext (by dsimp; omega))
    have hxs_pos : ∀ c ∈ xs, 0 < c := fun c hc => by
      simp only [xs, List.mem_ofFn] at hc; rcases hc with ⟨i, rfl⟩
      split_ifs <;> exact Nat.succ_le_iff.mp (one_le_wordToPosNat _)
    have hxs_bd : ∀ c ∈ xs, c < zMilestoneBound jbCtx := fun c hc => by
      have hvl_eq : ctxVertLen ctx = vertLenRaw n r (Labels.boxWidth P +
          edgeWitnessWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length +
          quotStateWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length +
          aStateWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length + 2) :=
        ctxVertLen_encode P C.M_mat C.tightMask C.Φ_F C.V_AF C.c_AF C.d_A C.d_V
          C.C_bas C.C_inv C.c_C C.σ_isE C.a_lbl C.s_per C.x_init
      rw [hbd_eq, hvl_eq]
      let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
      let B_max := Labels.boxWidth P + edgeWitnessWidthPoly.eval L +
        quotStateWidthPoly.eval L + aStateWidthPoly.eval L + 2
      have hBl : Labels.boxWidth P + 2 ≤ B_max := by dsimp [B_max]; omega
      have hBq : quotStateWidthPoly.eval L + 2 ≤ B_max := by dsimp [B_max]; omega
      have hBa : aStateWidthPoly.eval L + 2 ≤ B_max := by dsimp [B_max]; omega
      have hBe : edgeWitnessWidthPoly.eval L + 2 ≤ B_max := by dsimp [B_max]; omega
      simp only [xs, List.mem_ofFn] at hc; rcases hc with ⟨i, rfl⟩
      have hlt : tm ⟨i.val / 2, by omega⟩ < T_len := htm_lt (i.val / 2) (by omega)
      by_cases hpar : i.val % 2 = 0
      · simp only [dif_pos hpar]
        obtain ⟨hx_bd, hy_bd, _, _, _, ha_in, _, hzQ_bd, _, _, _, _, hwA_bd, _⟩ :=
          hsteps (tm ⟨i.val / 2, by omega⟩) hlt
        have hlen := length_encodeOddVert_le ha_in hzQ_bd hwA_bd hx_bd hy_bd hBl hBq hBa hBe
        dsimp only [B_max, L] at hlen
        exact (wordToPosNat_lt_two_pow _).trans_le (Nat.pow_le_pow_right (by norm_num) (by
          change (uWord _).length + 1 ≤ _; dsimp only [uWord]; omega))
      · simp only [dif_neg hpar]
        obtain ⟨_, _, _, _, _, _, ha_in', _, hzQ_bd', _, _, _, _, hwA_bd', _⟩ :=
          hsteps (tm ⟨i.val / 2, by omega⟩) hlt
        have hlen := length_encodeEvenVert_le ha_in' hzQ_bd' hwA_bd' hBl hBq hBa
        dsimp only [B_max, L] at hlen
        exact (wordToPosNat_lt_two_pow _).trans_le (Nat.pow_le_pow_right (by norm_num) (by
          change (vWord _).length + 1 ≤ _; dsimp only [vWord]; omega))
    refine ⟨xs, by rw [hdim_eq]; exact hxs_len, hxs_bd, ?_, ?_, ?_⟩
    · refine (zMilestoneCheckWord_encode_iff P C hΦF hVAF j.val b_phase xs).mpr ?_
      refine ⟨j.isLt, hb, hxs_len, hxs_pos,
        fun m => a_seq (tm m), fun m => a_seq (tm m + 1),
        fun m => z_Q_seq (tm m), fun m => w_A_seq (tm m),
        fun m => x_seq (tm m), fun m => y_seq (tm m),
        fun m => z_Q_seq (tm m + 1), fun m => w_A_seq (tm m + 1),
        fun m => ?_, (intLastNonneg_congr fun m hm => ?_).mp hln⟩
      · rw [hxs_u m, hxs_v m, posNatToWord_wordToPosNat, posNatToWord_wordToPosNat]
        exact ⟨rfl, rfl, hsteps (tm m) (htm_lt m.val (Nat.lt_succ_iff.mp m.isLt))⟩
      · rw [dif_pos (Nat.lt_succ_of_le hm)]
    · let t0 := b_phase + (n + 1) * q
      have ht0_pos : 1 ≤ t0 := by
        have : q ≤ (n + 1) * q := Nat.le_mul_of_pos_left q (Nat.succ_pos n); dsimp [t0]; omega
      have hseg0_q : zSeg0QueryWord (pair jbCtx (encodeList encodeNat xs)) =
          pair ctx (pair (encodeNat t0) (pair (encodeEvenState C.a_lbl (quotCoord C.C_inv C.d_A C.d_V C.x_init)
              (matPA C.M_mat C.Φ_F C.V_AF *ᵥ C.x_init)) (pair (boolWord true) (encodeEvenState (a_seq t0) (z_Q_seq t0) (w_A_seq t0))))) := by
        unfold zSeg0QueryWord; dsimp only [jbCtx]
        simp only [fst_pair, sndWord_pair, hwn, hQ, haLbl, hInitZ, hInitWA]
        rw [show true :: unary n = unary (n + 1) from rfl, unaryToEncodeNatWord_unary, natMulWord_encodeNat, natAddWord_encodeNat]
        have hg0 : listGetWord [] (encodeList encodeNat xs) = encodeNat (xs.getD 0 0) := by
          change listGetWord (unary 0) _ = _; exact listGetWord_encodeNatList (by simp [hxs_len])
        rw [hg0, posNatWordFn_encodeNat, show (xs.getD 0 0) = xs.getD (2 * (0 : Fin (n + 1)).val) 0 from rfl,
          hxs_u 0, posNatToWord_wordToPosNat]
        dsimp only [uWord, tm, encodeOddVert, encodeEvenState]; simp only [fst_pair, sndWord_pair]
        rw [show b_phase + (n + 1 + (0 : Fin (n + 1)).val) * q = t0 from rfl]; rfl
      unfold zSeg0Pred
      have hsp0 := orbitPathPred_iff P C hΦF hVAF ht0_pos C.a_lbl (quotCoord C.C_inv C.d_A C.d_V C.x_init)
        (matPA C.M_mat C.Φ_F C.V_AF *ᵥ C.x_init) true (a_seq t0) (z_Q_seq t0) (w_A_seq t0)
      dsimp only at hsp0; rw [if_pos rfl] at hsp0; rw [hseg0_q, hsp0]
      have ht0_le : t0 ≤ T_len := (htm_lt 0 (Nat.zero_le n)).le
      exact ⟨a_seq, z_Q_seq, w_A_seq, x_seq, y_seq, ha0, hz0, hw0,
        fun t ht => hsteps t (lt_of_lt_of_le ht ht0_le), rfl, rfl, fun _ => rfl⟩
    · intro m hm
      rw [hgb_eq] at hm
      have hm_lt1 : m < n + 1 := by omega
      have h2m1 : listGetWord (unary (2 * m + 1)) (encodeList encodeNat xs) =
          encodeNat (xs.getD (2 * (⟨m, hm_lt1⟩ : Fin (n + 1)).val + 1) 0) := listGetWord_encodeNatList (by simp [hxs_len]; omega)
      have h2m2 : listGetWord (unary (2 * m + 2)) (encodeList encodeNat xs) =
          encodeNat (xs.getD (2 * (⟨m + 1, by omega⟩ : Fin (n + 1)).val) 0) := listGetWord_encodeNatList (by simp [hxs_len]; omega)
      by_cases hq1 : q = 1
      · left; unfold zGapEqCheckWord
        simp only [fst_pair, sndWord_pair, hwn', natToUnaryBounded_encodeNat (Nat.le_of_lt hm), hQ']
        rw [show true :: (unary m ++ unary m) = unary (2 * m + 1) from by rw [unary_add_u, two_mul]; rfl,
          show true :: unary (2 * m + 1) = unary (2 * m + 2) from rfl, h2m1, h2m2, posNatWordFn_encodeNat,
          posNatWordFn_encodeNat, hxs_v ⟨m, hm_lt1⟩, hxs_u ⟨m + 1, by omega⟩, posNatToWord_wordToPosNat, posNatToWord_wordToPosNat]
        have htm_eq : tm ⟨m, hm_lt1⟩ + 1 = tm ⟨m + 1, by omega⟩ := by dsimp [tm]; rw [hq1]; omega
        simp only [vWord, uWord, encodeEvenVert, encodeOddVert, sndWord_pair, fst_pair, htm_eq, hq1,
          beq_self_eq_true, Bool.and_self, ↓reduceIte]; decide
      · right; have hq2 : 2 ≤ q := by omega
        refine ⟨?_, ?_⟩
        · unfold zGapPathPreWord
          simp only [fst_pair, hQ', natLtWord_encodeNat, not_isEmpty_ite_bool, not_isEmpty_boolWord]
          rw [decide_eq_true_eq]; omega
        · have hgq : zGapQueryWord (pair (pair jbCtx (encodeList encodeNat xs)) (encodeNat m)) =
              pair ctx (pair (encodeNat (q - 1)) (pair (encodeEvenState (a_seq (tm ⟨m, hm_lt1⟩ + 1)) (z_Q_seq (tm ⟨m, hm_lt1⟩ + 1))
                (w_A_seq (tm ⟨m, hm_lt1⟩ + 1))) (pair (boolWord true) (encodeEvenState (a_seq (tm ⟨m + 1, by omega⟩))
                (z_Q_seq (tm ⟨m + 1, by omega⟩)) (w_A_seq (tm ⟨m + 1, by omega⟩)))))) := by
            unfold zGapQueryWord; dsimp only [jbCtx]
            simp only [fst_pair, sndWord_pair, hwn, natToUnaryBounded_encodeNat (Nat.le_of_lt hm), hQ, natSubWord_encodeNat]
            rw [show true :: (unary m ++ unary m) = unary (2 * m + 1) from by rw [unary_add_u, two_mul]; rfl,
              show true :: unary (2 * m + 1) = unary (2 * m + 2) from rfl, h2m1, h2m2, posNatWordFn_encodeNat,
              posNatWordFn_encodeNat, hxs_v ⟨m, hm_lt1⟩, hxs_u ⟨m + 1, by omega⟩, posNatToWord_wordToPosNat, posNatToWord_wordToPosNat]
            dsimp only [vWord, uWord, encodeEvenVert, encodeOddVert]; simp only [fst_pair, sndWord_pair]
            rw [show ([true] : Word) = boolWord true from rfl]
          let off := tm ⟨m, hm_lt1⟩ + 1
          have hoff_end : off + (q - 1) = tm ⟨m + 1, by omega⟩ := by
            dsimp [off, tm]
            rw [Nat.add_assoc, show 1 + (q - 1) = q by omega, Nat.add_assoc, ← Nat.succ_mul]; rfl
          have htm_succ : tm ⟨m + 1, by omega⟩ < T_len := htm_lt (m + 1) hm
          have hspg := orbitPathPred_iff P C hΦF hVAF (by omega : 1 ≤ q - 1)
            (a_seq (tm ⟨m, hm_lt1⟩ + 1)) (z_Q_seq (tm ⟨m, hm_lt1⟩ + 1)) (w_A_seq (tm ⟨m, hm_lt1⟩ + 1))
            true (a_seq (tm ⟨m + 1, by omega⟩)) (z_Q_seq (tm ⟨m + 1, by omega⟩)) (w_A_seq (tm ⟨m + 1, by omega⟩))
          dsimp only at hspg; rw [if_pos rfl] at hspg
          rw [show pair (pair (encodeOrbitValidCtx P C) (encodeNat j.val)) (encodeNat b_phase) = jbCtx from rfl, hgq, hspg]
          exact ⟨fun t => a_seq (off + t), fun t => z_Q_seq (off + t), fun t => w_A_seq (off + t),
            fun t => x_seq (off + t), fun t => y_seq (off + t), rfl, rfl, rfl,
            fun t ht => hsteps (off + t) (lt_trans (by dsimp [off]; rw [← hoff_end]; omega) htm_succ),
            by dsimp only; rw [hoff_end], by dsimp only; rw [hoff_end], fun _ => by dsimp only; rw [hoff_end]⟩

def zIsEWord (p : Word) : Word :=
  if isPair2 p && !(isValidOrbitValidCtxWord (fst p)).isEmpty &&
     !(isValidNatWord (sndWord p)).isEmpty &&
     !(natLtWord (sndWord p) (unaryToEncodeNatWord (snd3 (ctxWp (fst p))))).isEmpty then
    let ctx := fst p
    let wju := natToUnaryBounded (snd3 (ctxWp ctx)) (sndWord p)
    if listGetWord wju (ctxSigmaIsE ctx) == [true] then [true] else []
  else []

theorem polyTime_zIsE (kit : PolyTimeKit) : TMPolyTime zIsEWord := by
  have hctx := kit.fst; have hwj := kit.snd
  have hwr := polyTime_snd3 kit (polyTime_ctxWp kit hctx)
  have hc := polyTime_and kit (polyTime_and kit (polyTime_and kit (kit.comp kit.isPair kit.id)
    (polyTime_isValidOrbitValidCtx kit hctx)) (polyTime_isValidNat kit hwj))
    (polyTime_natLt kit hwj (polyTime_unaryToEncodeNat kit hwr))
  have hwju := VerifiersB.polyTime_natToUnaryBounded kit hwr hwj
  have hsig := kit.wordEq (polyTime_listGet kit hwju (polyTime_ctxSigmaIsE kit hctx)) (kit.const [true])
  refine tmpoly_congr (fun p => ?_) (kit.ite hc (kit.ite hsig (kit.const [true]) (kit.const [])) (kit.const []))
  unfold zIsEWord isPair2; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

def zRowJPred (p : Word) : Prop :=
  (!(zIsEWord p).isEmpty) = true ∨
    ∀ b_phase < ctxQNat (fst p), zRowInnerPred (pair p (encodeNat b_phase))

theorem zRowJPred_hasBinaryLoop : VerifiersB.HasBinaryLoop zRowJPred :=
  VerifiersB.HasBinaryLoop.union
    (VerifiersB.HasBinaryLoop.ofPolyTimeBool (polyTime_zIsE RegDSL.regDSL_kit)
      (fun x => by cases (zIsEWord x).isEmpty <;> simp))
    (hasBinaryLoop_allLt_word zRowInnerPred zRowInnerPred_hasBinaryLoop
      (fun p => ctxQNat (fst p)) (polyTime_ctxQNat RegDSL.regDSL_kit RegDSL.regDSL_kit.fst))

def ctxRNat (ctx : Word) : ℕ :=
  if !(isValidOrbitValidCtxWord ctx).isEmpty then (snd3 (ctxWp ctx)).length else 0

theorem polyTime_ctxRNat (kit : PolyTimeKit) : TMPolyTime (fun ctx => encodeNat (ctxRNat ctx)) := by
  refine tmpoly_congr (fun ctx => ?_)
    (kit.ite (polyTime_isValidOrbitValidCtx kit kit.id)
      (polyTime_unaryToEncodeNat kit (polyTime_snd3 kit (polyTime_ctxWp kit kit.id)))
      (kit.const (encodeNat 0)))
  unfold ctxRNat
  by_cases hv : (!(isValidOrbitValidCtxWord ctx).isEmpty) = true
  · rw [if_pos hv, if_pos hv]
    obtain ⟨n, r, P, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, heq⟩ :=
      (isValidOrbitValidCtxWord_iff ctx).mp hv
    rw [heq]; simp only [encodeOrbitValidCtxRaw, ctxWp, fst_pair, sndWord_pair,
      show snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r by simp [Decision.encodePackedRows],
      unaryToEncodeNatWord_unary, length_unary]
  · rw [if_neg hv, if_neg hv]

def orbitZRowsPred (ctx : Word) : Prop :=
  ∀ j < ctxRNat ctx, zRowJPred (pair ctx (encodeNat j))

theorem orbitZRowsPred_hasBinaryLoop : VerifiersB.HasBinaryLoop orbitZRowsPred :=
  hasBinaryLoop_allLt_word zRowJPred zRowJPred_hasBinaryLoop ctxRNat (polyTime_ctxRNat RegDSL.regDSL_kit)

/-- Main `HasBinaryLoop` language verifying `P65OrbitMath.OrbitValidExec P C` on `encodeOrbitValidCtx P C`. -/
def orbitValidExecWordPred (ctx : Word) : Prop :=
  (!(ctxHeaderCheckWord ctx).isEmpty) = true ∧ orbitCyclePred ctx ∧ orbitZRowsPred ctx

theorem orbitValidExecWordPred_hasBinaryLoop : VerifiersB.HasBinaryLoop orbitValidExecWordPred :=
  VerifiersB.HasBinaryLoop.inter
    (VerifiersB.HasBinaryLoop.ofPolyTimeBool (polyTime_ctxHeaderCheck RegDSL.regDSL_kit RegDSL.regDSL_kit.id)
      (fun x => by cases (ctxHeaderCheckWord x).isEmpty <;> simp))
    (VerifiersB.HasBinaryLoop.inter orbitCyclePred_hasBinaryLoop orbitZRowsPred_hasBinaryLoop)

theorem orbitValidExecWordPred_iff {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (hΦF : C.Φ_F.natDegree ≤ n) (hVAF : C.V_AF.natDegree ≤ n) :
    orbitValidExecWordPred (encodeOrbitValidCtx P C) ↔ P65OrbitMath.OrbitValidExec P C := by
  let ctx := encodeOrbitValidCtx P C
  have hhdr_iff : (!(ctxHeaderCheckWord ctx).isEmpty) = true ↔
      Labels.Inside (2 ^ Labels.boxWidth P) C.a_lbl ∧ 0 < C.s_per ∧
        C.s_per ≤ Labels.volume n r (2 ^ Labels.boxWidth P) := by
    have hval := isValidOrbitValidCtxWord_encode P C
    unfold ctxHeaderCheckWord; rw [if_pos hval]
    simp only [ctx, encodeOrbitValidCtx, encodeOrbitValidCtxRaw, ctxWp, ctxaLbl, ctxsPer, dropSnd,
      fst_pair, sndWord_pair,
      show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows],
      show snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r by simp [Decision.encodePackedRows],
      boxWidthWord_encodePackedRows, twoPowNatWord_unary, intOfNatWord_encodeNat,
      natAddWord_encodeNat, natPowUnaryWord_spec, natLtWord_encodeNat, natLeWord_encodeNat]
    rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true,
      not_isEmpty_boolWord, decide_eq_true_eq, not_isEmpty_boolWord, decide_eq_true_eq,
      show encodeFinMatrix encodeInt C.a_lbl = encodeFinMatrix encodeInt (Matrix.of C.a_lbl) from rfl,
      labelsInsideWord_spec]
    simp only [Labels.volume, two_mul]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩
  have hzIsE_iff : ∀ j : Fin r,
      (!(zIsEWord (pair ctx (encodeNat j.val))).isEmpty) = true ↔ C.σ_isE j = true := fun j => by
    have hval : (!(isValidOrbitValidCtxWord ctx).isEmpty) = true := isValidOrbitValidCtxWord_encode P C
    have hwr : snd3 (ctxWp ctx) = unary r := by
      simp [ctx, encodeOrbitValidCtx, encodeOrbitValidCtxRaw, ctxWp, Decision.encodePackedRows]
    have hsig : ctxSigmaIsE ctx = encodeList id (List.ofFn fun i : Fin r => boolWord (C.σ_isE i)) := by
      simp only [ctx, encodeOrbitValidCtx, encodeOrbitValidCtxRaw, ctxSigmaIsE, dropSnd, fst_pair, sndWord_pair]
      unfold encodeFinVec; rw [encodeList_eq_encodeList_id, List.map_ofFn]; rfl
    have hvk : (!(isValidNatWord (encodeNat j.val)).isEmpty) = true := (isValidNatWord_eq_true_iff _).mpr (by simp)
    unfold zIsEWord; dsimp only
    rw [if_pos (by
      simp only [isPair2, unpair_pair, Option.isSome_some, fst_pair, sndWord_pair, hval, hwr, hvk,
        unaryToEncodeNatWord_unary, natLtWord_encodeNat, not_isEmpty_boolWord, decide_eq_true_eq,
        j.isLt, Bool.and_self]; decide)]
    simp only [fst_pair, sndWord_pair, hwr, natToUnaryBounded_encodeNat (Nat.le_of_lt j.isLt), hsig]
    rw [listGetWord_encodeList j.val _ (by simp [j.isLt]), List.getElem_ofFn]
    cases C.σ_isE j <;> simp [boolWord]
  have hR_eq : ctxRNat ctx = r := by
    unfold ctxRNat; rw [if_pos (isValidOrbitValidCtxWord_encode P C)]
    simp [ctx, encodeOrbitValidCtx, encodeOrbitValidCtxRaw, ctxWp, Decision.encodePackedRows]
  have hQ_eq : ctxQNat ctx = C.s_per * universalPeriod n := ctxQNat_encode P C
  have hzrows_iff : orbitZRowsPred ctx ↔
      ∀ j : Fin r, C.σ_isE j = false →
        ∀ b_phase : ℕ, b_phase < C.s_per * universalPeriod n →
          let T_len := b_phase + (2 * n + 1) * (C.s_per * universalPeriod n) + 1
          ∃ (a_seq : ℕ → Labels.Label n r) (z_Q_seq w_A_seq x_seq y_seq : ℕ → Fin n → ℤ),
            a_seq 0 = C.a_lbl ∧
            z_Q_seq 0 = quotCoord C.C_inv C.d_A C.d_V C.x_init ∧
            w_A_seq 0 = matPA C.M_mat C.Φ_F C.V_AF *ᵥ C.x_init ∧
            (∀ t < T_len, OrbitStepExec P C (a_seq t) (z_Q_seq t) (w_A_seq t)
              (x_seq t) (y_seq t) (a_seq (t + 1)) (z_Q_seq (t + 1)) (w_A_seq (t + 1))) ∧
            intLastNonneg n (fun m =>
              let tm := b_phase + (n + 1 + m) * (C.s_per * universalPeriod n)
              intScaledResidual P C j (y_seq tm - C.M_mat *ᵥ x_seq tm) (z_Q_seq tm) (w_A_seq tm)) := by
    unfold orbitZRowsPred zRowJPred; rw [hR_eq]
    constructor
    · intro h j hsig b_phase hb
      rcases h j.val j.isLt with he | hbp
      · rw [hzIsE_iff j] at he; simp [he] at hsig
      · rw [fst_pair, hQ_eq] at hbp
        exact (zRowInnerPred_encode_iff P C hΦF hVAF j b_phase hb).mp (hbp b_phase hb)
    · intro h j hj
      by_cases hsig : C.σ_isE ⟨j, hj⟩ = true
      · left; exact (hzIsE_iff ⟨j, hj⟩).mpr hsig
      · right; rw [fst_pair, hQ_eq]; intro b_phase hb
        exact (zRowInnerPred_encode_iff P C hΦF hVAF ⟨j, hj⟩ b_phase hb).mpr
          (h ⟨j, hj⟩ (Bool.eq_false_iff.mpr hsig) b_phase hb)
  unfold orbitValidExecWordPred P65OrbitMath.OrbitValidExec
  constructor
  · rintro ⟨hh, hcyc, hzr⟩; obtain ⟨ha_in, hs_pos, hs_vol⟩ := hhdr_iff.mp hh
    exact ⟨ha_in, hs_pos, hs_vol, (orbitCyclePred_iff P C hΦF hVAF hs_pos).mp hcyc, hzrows_iff.mp hzr⟩
  · rintro ⟨ha_in, hs_pos, hs_vol, hcyc, hzr⟩
    exact ⟨hhdr_iff.mpr ⟨ha_in, hs_pos, hs_vol⟩,
      (orbitCyclePred_iff P C hΦF hVAF hs_pos).mpr hcyc, hzrows_iff.mpr hzr⟩

end OrbitCycleAndZRows

end SLC.Unconditional.P65OrbitLoop
end
