import SLC.Unconditional.P65TightOrbitWordA

/-! # Unconditional `PSPACE` Verifiers: Orbit Step & Residual Word Checkers (`P65TightOrbitWord`) -/

noncomputable section

namespace SLC.Unconditional.P65TightOrbitWord

open Matrix Polynomial Finset
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Labels SLC.Concise.GuardOrbit SLC.Concise.Differences SLC.Concise.PeriodicComplete
open SLC.Unconditional SLC.Unconditional.Arith SLC.Unconditional.VerifiersB

/-! ## Section 4: `orbitStepCheckWord` -/

section OrbitStepChecker

/-- Context encoding for `orbitStepCheckWord`:
`(wp, wM, wTightMask, wPA, wQuotMat, wCinv, wcC, wdA, wdV)`. -/
def encodeOrbitStepCtx {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (tightMask : Fin r → Bool) (P_A quotMat C_inv : Matrix (Fin n) (Fin n) ℤ)
    (c_C d_A d_V : ℕ) : Word :=
  pair (Decision.encodePackedRows ⟨n, r, P⟩)
    (pair (encodeFinMatrix encodeInt M_mat)
      (pair (encodeFinVec boolWord tightMask)
        (pair (encodeFinMatrix encodeInt P_A)
          (pair (encodeFinMatrix encodeInt quotMat)
            (pair (encodeFinMatrix encodeInt C_inv)
              (pair (encodeNat c_C) (pair (unary d_A) (unary d_V))))))))

/-- Step data encoding for `orbitStepCheckWord`:
`(wa, wzQ, wwA, wx, wy, wa', wzQ', wwA')`. -/
def encodeOrbitStepData {n r : ℕ} (a : Label n r) (z_Q w_A x y : Fin n → ℤ)
    (a' : Label n r) (z_Q' w_A' : Fin n → ℤ) : Word :=
  pair (encodeFinMatrix encodeInt (Matrix.of a))
    (pair (encodeFinVec encodeInt z_Q)
      (pair (encodeFinVec encodeInt w_A)
        (pair (encodeFinVec encodeInt x)
          (pair (encodeFinVec encodeInt y)
            (pair (encodeFinMatrix encodeInt (Matrix.of a'))
              (pair (encodeFinVec encodeInt z_Q') (encodeFinVec encodeInt w_A')))))))

/-- Validate `wCtx = encodeOrbitStepCtx ...`. -/
def isValidOrbitStepCtxWord (wCtx : Word) : Word :=
  if isPair2 wCtx && isPair2 (sndWord wCtx) && isPair2 (sndWord (sndWord wCtx)) &&
     isPair2 (sndWord (sndWord (sndWord wCtx))) &&
     isPair2 (sndWord (sndWord (sndWord (sndWord wCtx)))) &&
     isPair2 (sndWord (sndWord (sndWord (sndWord (sndWord wCtx))))) &&
     isPair2 (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord wCtx)))))) &&
     isPair2 (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord wCtx))))))) then
    let wp := fst wCtx
    let r1 := sndWord wCtx
    let wM := fst r1
    let r2 := sndWord r1
    let wMask := fst r2
    let r3 := sndWord r2
    let wPA := fst r3
    let r4 := sndWord r3
    let wQuot := fst r4
    let r5 := sndWord r4
    let wCinv := fst r5
    let r6 := sndWord r5
    let wcC := fst r6
    let r7 := sndWord r6
    let wdA := fst r7
    let wdV := sndWord r7
    if !(isValidPackedRowsWord wp).isEmpty then
      let wn := fst3 wp
      let wr := snd3 wp
      if !(isValidIntMatrixWord wn wn wM).isEmpty &&
         !(isValidBoolVecWord wr wMask).isEmpty &&
         !(isValidIntMatrixWord wn wn wPA).isEmpty &&
         !(isValidIntMatrixWord wn wn wQuot).isEmpty &&
         !(isValidIntMatrixWord wn wn wCinv).isEmpty &&
         !(isValidNatWord wcC).isEmpty &&
         !(isValidUnaryWord wdA).isEmpty &&
         !(isValidUnaryWord wdV).isEmpty
      then [true] else []
    else []
  else []

theorem isValidOrbitStepCtxWord_iff (wCtx : Word) :
    (!(isValidOrbitStepCtxWord wCtx).isEmpty) = true ↔
      ∃ (n r : ℕ) (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ) (tightMask : Fin r → Bool)
        (P_A quotMat C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C d_A d_V : ℕ),
        wCtx = encodeOrbitStepCtx P M_mat tightMask P_A quotMat C_inv c_C d_A d_V := by
  unfold isValidOrbitStepCtxWord
  constructor
  · intro h
    by_cases hp : (isPair2 wCtx && isPair2 (sndWord wCtx) && isPair2 (sndWord (sndWord wCtx)) &&
        isPair2 (sndWord (sndWord (sndWord wCtx))) &&
        isPair2 (sndWord (sndWord (sndWord (sndWord wCtx)))) &&
        isPair2 (sndWord (sndWord (sndWord (sndWord (sndWord wCtx))))) &&
        isPair2 (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord wCtx)))))) &&
        isPair2 (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord wCtx)))))))) = true
    · rw [if_pos hp] at h
      simp only [Bool.and_eq_true] at hp
      obtain ⟨wp, r1, rfl⟩ := (isPair2_iff_ex _).mp hp.1.1.1.1.1.1.1
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨wM, r2, rfl⟩ := (isPair2_iff_ex r1).mp hp.1.1.1.1.1.1.2
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨wMask, r3, rfl⟩ := (isPair2_iff_ex r2).mp hp.1.1.1.1.1.2
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨wPA, r4, rfl⟩ := (isPair2_iff_ex r3).mp hp.1.1.1.1.2
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨wQuot, r5, rfl⟩ := (isPair2_iff_ex r4).mp hp.1.1.1.2
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨wCinv, r6, rfl⟩ := (isPair2_iff_ex r5).mp hp.1.1.2
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨wcC, r7, rfl⟩ := (isPair2_iff_ex r6).mp hp.1.2
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨wdA, wdV, rfl⟩ := (isPair2_iff_ex r7).mp hp.2
      simp only [fst_pair, sndWord_pair] at h
      by_cases hpr : (!(isValidPackedRowsWord wp).isEmpty) = true
      · rw [if_pos hpr] at h
        obtain ⟨n, r, P, rfl⟩ := (isValidPackedRowsWord_iff_exists wp).mp hpr
        have hwn : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by
          simp [Decision.encodePackedRows]
        have hwr : snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r := by
          simp [Decision.encodePackedRows]
        rw [hwn, hwr, not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
          Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
        obtain ⟨M_mat, rfl⟩ := (isValidIntMatrixWord_iff n n wM).mp h.1.1.1.1.1.1.1
        obtain ⟨tightMask, rfl⟩ := (isValidBoolVecWord_iff r wMask).mp h.1.1.1.1.1.1.2
        obtain ⟨P_A, rfl⟩ := (isValidIntMatrixWord_iff n n wPA).mp h.1.1.1.1.1.2
        obtain ⟨quotMat, rfl⟩ := (isValidIntMatrixWord_iff n n wQuot).mp h.1.1.1.1.2
        obtain ⟨C_inv, rfl⟩ := (isValidIntMatrixWord_iff n n wCinv).mp h.1.1.1.2
        obtain ⟨c_C, hcC⟩ := Option.isSome_iff_exists.mp ((isValidNatWord_eq_true_iff wcC).mp h.1.1.2)
        have hwcC : wcC = encodeNat c_C := (decodeNat_eq_some_iff wcC c_C).mp hcC
        subst hwcC
        obtain ⟨d_A, rfl⟩ := (isValidUnaryWord_iff_ex wdA).mp h.1.2
        obtain ⟨d_V, rfl⟩ := (isValidUnaryWord_iff_ex wdV).mp h.2
        exact ⟨n, r, P, M_mat, tightMask, P_A, quotMat, C_inv, c_C, d_A, d_V, rfl⟩
      · have hpr' : (isValidPackedRowsWord wp).isEmpty = true := by
          cases h0 : (isValidPackedRowsWord wp).isEmpty <;> simp_all
        rw [if_neg (by simp [hpr'])] at h
        simp at h
    · rw [if_neg hp] at h; simp at h
  · rintro ⟨n, r, P, M_mat, tightMask, P_A, quotMat, C_inv, c_C, d_A, d_V, rfl⟩
    unfold encodeOrbitStepCtx
    have hwn : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by
      simp [Decision.encodePackedRows]
    have hwr : snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r := by
      simp [Decision.encodePackedRows]
    have hpr : (!(isValidPackedRowsWord (Decision.encodePackedRows ⟨n, r, P⟩)).isEmpty) = true :=
      (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
    have hm1 : (!(isValidIntMatrixWord (unary n) (unary n) (encodeFinMatrix encodeInt M_mat)).isEmpty) = true :=
      (isValidIntMatrixWord_iff n n _).mpr ⟨M_mat, rfl⟩
    have hmk : (!(isValidBoolVecWord (unary r) (encodeFinVec boolWord tightMask)).isEmpty) = true :=
      (isValidBoolVecWord_iff r _).mpr ⟨tightMask, rfl⟩
    have hm2 : (!(isValidIntMatrixWord (unary n) (unary n) (encodeFinMatrix encodeInt P_A)).isEmpty) = true :=
      (isValidIntMatrixWord_iff n n _).mpr ⟨P_A, rfl⟩
    have hm3 : (!(isValidIntMatrixWord (unary n) (unary n) (encodeFinMatrix encodeInt quotMat)).isEmpty) = true :=
      (isValidIntMatrixWord_iff n n _).mpr ⟨quotMat, rfl⟩
    have hm4 : (!(isValidIntMatrixWord (unary n) (unary n) (encodeFinMatrix encodeInt C_inv)).isEmpty) = true :=
      (isValidIntMatrixWord_iff n n _).mpr ⟨C_inv, rfl⟩
    have hnat : (!(isValidNatWord (encodeNat c_C)).isEmpty) = true :=
      (isValidNatWord_eq_true_iff _).mpr (by simp)
    have hu1 : (!(isValidUnaryWord (unary d_A)).isEmpty) = true :=
      (isValidUnaryWord_iff_ex _).mpr ⟨d_A, rfl⟩
    have hu2 : (!(isValidUnaryWord (unary d_V)).isEmpty) = true :=
      (isValidUnaryWord_iff_ex _).mpr ⟨d_V, rfl⟩
    simp [isPair2, hpr, hwn, hwr, hm1, hmk, hm2, hm3, hm4, hnat, hu1, hu2]

theorem polyTime_isValidOrbitStepCtx (kit : PolyTimeKit) {fCtx : Word → Word}
    (hCtx : TMPolyTime fCtx) :
    TMPolyTime (fun x => isValidOrbitStepCtxWord (fCtx x)) := by
  have r0 := hCtx
  have r1 := kit.comp kit.snd r0
  have r2 := kit.comp kit.snd r1
  have r3 := kit.comp kit.snd r2
  have r4 := kit.comp kit.snd r3
  have r5 := kit.comp kit.snd r4
  have r6 := kit.comp kit.snd r5
  have r7 := kit.comp kit.snd r6
  have hp := polyTime_and kit (polyTime_and kit (polyTime_and kit (polyTime_and kit
    (polyTime_and kit (polyTime_and kit (polyTime_and kit (kit.comp kit.isPair r0) (kit.comp kit.isPair r1))
      (kit.comp kit.isPair r2)) (kit.comp kit.isPair r3)) (kit.comp kit.isPair r4))
    (kit.comp kit.isPair r5)) (kit.comp kit.isPair r6)) (kit.comp kit.isPair r7)
  have hwp := kit.comp kit.fst r0
  have hwM := kit.comp kit.fst r1
  have hwMask := kit.comp kit.fst r2
  have hwPA := kit.comp kit.fst r3
  have hwQuot := kit.comp kit.fst r4
  have hwCinv := kit.comp kit.fst r5
  have hwcC := kit.comp kit.fst r6
  have hwdA := kit.comp kit.fst r7
  have hwdV := kit.comp kit.snd r7
  have hwn := polyTime_fst3 kit hwp
  have hwr := polyTime_snd3 kit hwp
  have hpr := polyTime_isValidPackedRows kit hwp
  have hrest := polyTime_and kit (polyTime_isValidIntMatrix kit hwn hwn hwM)
    (polyTime_and kit (polyTime_isValidBoolVec kit hwr hwMask)
      (polyTime_and kit (polyTime_isValidIntMatrix kit hwn hwn hwPA)
        (polyTime_and kit (polyTime_isValidIntMatrix kit hwn hwn hwQuot)
          (polyTime_and kit (polyTime_isValidIntMatrix kit hwn hwn hwCinv)
            (polyTime_and kit (polyTime_isValidNat kit hwcC)
              (polyTime_and kit (polyTime_isValidUnary kit hwdA)
                (polyTime_isValidUnary kit hwdV)))))))
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hp (kit.ite hpr (kit.ite hrest (kit.const [true]) (kit.const [])) (kit.const [])) (kit.const []))
  unfold isValidOrbitStepCtxWord isPair2
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-- Validate `wStep = encodeOrbitStepData a z_Q w_A x y a' z_Q' w_A'` relative to `wn = unary n`, `wr = unary r`. -/
def isValidOrbitStepDataWord (wn wr wStep : Word) : Word :=
  if isPair2 wStep && isPair2 (sndWord wStep) && isPair2 (sndWord (sndWord wStep)) &&
     isPair2 (sndWord (sndWord (sndWord wStep))) &&
     isPair2 (sndWord (sndWord (sndWord (sndWord wStep)))) &&
     isPair2 (sndWord (sndWord (sndWord (sndWord (sndWord wStep))))) &&
     isPair2 (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord wStep)))))) then
    let wa := fst wStep
    let s1 := sndWord wStep
    let wzQ := fst s1
    let s2 := sndWord s1
    let wwA := fst s2
    let s3 := sndWord s2
    let wx := fst s3
    let s4 := sndWord s3
    let wy := fst s4
    let s5 := sndWord s4
    let wa' := fst s5
    let s6 := sndWord s5
    let wzQ' := fst s6
    let wwA' := sndWord s6
    if !(isValidIntMatrixWord wn wr wa).isEmpty &&
       !(isValidIntVecWord wn wzQ).isEmpty &&
       !(isValidIntVecWord wn wwA).isEmpty &&
       !(isValidIntVecWord wn wx).isEmpty &&
       !(isValidIntVecWord wn wy).isEmpty &&
       !(isValidIntMatrixWord wn wr wa').isEmpty &&
       !(isValidIntVecWord wn wzQ').isEmpty &&
       !(isValidIntVecWord wn wwA').isEmpty
    then [true] else []
  else []

theorem isValidOrbitStepDataWord_iff (n r : ℕ) (wStep : Word) :
    (!(isValidOrbitStepDataWord (unary n) (unary r) wStep).isEmpty) = true ↔
      ∃ (a : Label n r) (z_Q w_A x y : Fin n → ℤ) (a' : Label n r) (z_Q' w_A' : Fin n → ℤ),
        wStep = encodeOrbitStepData a z_Q w_A x y a' z_Q' w_A' := by
  unfold isValidOrbitStepDataWord
  constructor
  · intro h
    by_cases hp : (isPair2 wStep && isPair2 (sndWord wStep) && isPair2 (sndWord (sndWord wStep)) &&
        isPair2 (sndWord (sndWord (sndWord wStep))) &&
        isPair2 (sndWord (sndWord (sndWord (sndWord wStep)))) &&
        isPair2 (sndWord (sndWord (sndWord (sndWord (sndWord wStep))))) &&
        isPair2 (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord wStep))))))) = true
    · rw [if_pos hp] at h
      simp only [Bool.and_eq_true] at hp
      obtain ⟨wa, s1, rfl⟩ := (isPair2_iff_ex _).mp hp.1.1.1.1.1.1
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨wzQ, s2, rfl⟩ := (isPair2_iff_ex s1).mp hp.1.1.1.1.1.2
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨wwA, s3, rfl⟩ := (isPair2_iff_ex s2).mp hp.1.1.1.1.2
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨wx, s4, rfl⟩ := (isPair2_iff_ex s3).mp hp.1.1.1.2
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨wy, s5, rfl⟩ := (isPair2_iff_ex s4).mp hp.1.1.2
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨wa', s6, rfl⟩ := (isPair2_iff_ex s5).mp hp.1.2
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨wzQ', wwA', rfl⟩ := (isPair2_iff_ex s6).mp hp.2
      simp only [fst_pair, sndWord_pair] at h
      rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨a, rfl⟩ := (isValidIntMatrixWord_iff n r wa).mp h.1.1.1.1.1.1.1
      obtain ⟨z_Q, rfl⟩ := (isValidIntVecWord_iff n wzQ).mp h.1.1.1.1.1.1.2
      obtain ⟨w_A, rfl⟩ := (isValidIntVecWord_iff n wwA).mp h.1.1.1.1.1.2
      obtain ⟨x, rfl⟩ := (isValidIntVecWord_iff n wx).mp h.1.1.1.1.2
      obtain ⟨y, rfl⟩ := (isValidIntVecWord_iff n wy).mp h.1.1.1.2
      obtain ⟨a', rfl⟩ := (isValidIntMatrixWord_iff n r wa').mp h.1.1.2
      obtain ⟨z_Q', rfl⟩ := (isValidIntVecWord_iff n wzQ').mp h.1.2
      obtain ⟨w_A', rfl⟩ := (isValidIntVecWord_iff n wwA').mp h.2
      exact ⟨a, z_Q, w_A, x, y, a', z_Q', w_A', rfl⟩
    · rw [if_neg hp] at h; simp at h
  · rintro ⟨a, z_Q, w_A, x, y, a', z_Q', w_A', rfl⟩
    unfold encodeOrbitStepData
    have ha : (!(isValidIntMatrixWord (unary n) (unary r) (encodeFinMatrix encodeInt (Matrix.of a))).isEmpty) = true :=
      (isValidIntMatrixWord_iff n r _).mpr ⟨Matrix.of a, rfl⟩
    have hzQ : (!(isValidIntVecWord (unary n) (encodeFinVec encodeInt z_Q)).isEmpty) = true :=
      (isValidIntVecWord_iff n _).mpr ⟨z_Q, rfl⟩
    have hwA : (!(isValidIntVecWord (unary n) (encodeFinVec encodeInt w_A)).isEmpty) = true :=
      (isValidIntVecWord_iff n _).mpr ⟨w_A, rfl⟩
    have hx : (!(isValidIntVecWord (unary n) (encodeFinVec encodeInt x)).isEmpty) = true :=
      (isValidIntVecWord_iff n _).mpr ⟨x, rfl⟩
    have hy : (!(isValidIntVecWord (unary n) (encodeFinVec encodeInt y)).isEmpty) = true :=
      (isValidIntVecWord_iff n _).mpr ⟨y, rfl⟩
    have ha' : (!(isValidIntMatrixWord (unary n) (unary r) (encodeFinMatrix encodeInt (Matrix.of a'))).isEmpty) = true :=
      (isValidIntMatrixWord_iff n r _).mpr ⟨Matrix.of a', rfl⟩
    have hzQ' : (!(isValidIntVecWord (unary n) (encodeFinVec encodeInt z_Q')).isEmpty) = true :=
      (isValidIntVecWord_iff n _).mpr ⟨z_Q', rfl⟩
    have hwA' : (!(isValidIntVecWord (unary n) (encodeFinVec encodeInt w_A')).isEmpty) = true :=
      (isValidIntVecWord_iff n _).mpr ⟨w_A', rfl⟩
    simp [isPair2, ha, hzQ, hwA, hx, hy, ha', hzQ', hwA']

theorem polyTime_isValidOrbitStepData (kit : PolyTimeKit) {fn fr fStep : Word → Word}
    (hn : TMPolyTime fn) (hr : TMPolyTime fr) (hStep : TMPolyTime fStep) :
    TMPolyTime (fun x => isValidOrbitStepDataWord (fn x) (fr x) (fStep x)) := by
  have s0 := hStep
  have s1 := kit.comp kit.snd s0
  have s2 := kit.comp kit.snd s1
  have s3 := kit.comp kit.snd s2
  have s4 := kit.comp kit.snd s3
  have s5 := kit.comp kit.snd s4
  have s6 := kit.comp kit.snd s5
  have hp := polyTime_and kit (polyTime_and kit (polyTime_and kit (polyTime_and kit
    (polyTime_and kit (polyTime_and kit (kit.comp kit.isPair s0) (kit.comp kit.isPair s1))
      (kit.comp kit.isPair s2)) (kit.comp kit.isPair s3)) (kit.comp kit.isPair s4))
    (kit.comp kit.isPair s5)) (kit.comp kit.isPair s6)
  have hwa := kit.comp kit.fst s0
  have hwzQ := kit.comp kit.fst s1
  have hwwA := kit.comp kit.fst s2
  have hwx := kit.comp kit.fst s3
  have hwy := kit.comp kit.fst s4
  have hwa' := kit.comp kit.fst s5
  have hwzQ' := kit.comp kit.fst s6
  have hwwA' := kit.comp kit.snd s6
  have hrest := polyTime_and kit (polyTime_isValidIntMatrix kit hn hr hwa)
    (polyTime_and kit (polyTime_isValidIntVec kit hn hwzQ)
      (polyTime_and kit (polyTime_isValidIntVec kit hn hwwA)
        (polyTime_and kit (polyTime_isValidIntVec kit hn hwx)
          (polyTime_and kit (polyTime_isValidIntVec kit hn hwy)
            (polyTime_and kit (polyTime_isValidIntMatrix kit hn hr hwa')
              (polyTime_and kit (polyTime_isValidIntVec kit hn hwzQ')
                (polyTime_isValidIntVec kit hn hwwA')))))))
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hp (kit.ite hrest (kit.const [true]) (kit.const [])) (kit.const []))
  unfold isValidOrbitStepDataWord isPair2
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-- Single-step orbit transition verifier for `wCtx = encodeOrbitStepCtx ...` and
`wStep = encodeOrbitStepData ...`, parameterized by `(edgePoly quotPoly aPoly : Polynomial ℕ)`. -/
def orbitStepCheckWord (edgePoly quotPoly aPoly : Polynomial ℕ) (wCtx wStep : Word) : Word :=
  if !(isValidOrbitStepCtxWord wCtx).isEmpty then
    let wp := fst wCtx
    let r1 := sndWord wCtx
    let wM := fst r1
    let r2 := sndWord r1
    let wMask := fst r2
    let r3 := sndWord r2
    let wPA := fst r3
    let r4 := sndWord r3
    let wQuot := fst r4
    let r5 := sndWord r4
    let wCinv := fst r5
    let r6 := sndWord r5
    let wcC := fst r6
    let r7 := sndWord r6
    let wdA := fst r7
    let wdV := sndWord r7
    let wn := fst3 wp
    let wr := snd3 wp
    if !(isValidOrbitStepDataWord wn wr wStep).isEmpty then
      let wa := fst wStep
      let s1 := sndWord wStep
      let wzQ := fst s1
      let s2 := sndWord s1
      let wwA := fst s2
      let s3 := sndWord s2
      let wx := fst s3
      let s4 := sndWord s3
      let wy := fst s4
      let s5 := sndWord s4
      let wa' := fst s5
      let s6 := sndWord s5
      let wzQ' := fst s6
      let wwA' := sndWord s6
      let wEdgePow := intOfNatWord (twoPowNatWord (unary (edgePoly.eval wp.length)))
      let wQuotPow := intOfNatWord (twoPowNatWord (unary (quotPoly.eval wp.length)))
      let wAPow := intOfNatWord (twoPowNatWord (unary (aPoly.eval wp.length)))
      let wBoxPow := intOfNatWord (twoPowNatWord (boxWidthWord wp))
      let wdAV := wdA ++ wdV
      let wG := certGuardMatWord wp wM
      let wMpows := intMatPowsListWord wn wn wM
      let wC_z := intOfNatWord wcC
      let wd := intVecSubWord wn wy (intMatMulVecWord wn wM wx)
      let wq := quotCoordWord wn wdA wdV wCinv wd
      let wQzQ := intMatMulVecWord wn wQuot wzQ
      let wZeroLowQ := allTrueUnaryWord (fun t =>
        let wi := sndWord t
        let wdAV' := fst (fst t)
        let wz' := sndWord (fst t)
        if !(unaryLtWord wi wdAV').isEmpty then intEqWord (listGetWord wi wz') (encodeInt 0) else [true])
        wn (pair wdAV wzQ)
      let wZeroLowQ' := allTrueUnaryWord (fun t =>
        let wi := sndWord t
        let wdAV' := fst (fst t)
        let wz' := sndWord (fst t)
        if !(unaryLtWord wi wdAV').isEmpty then intEqWord (listGetWord wi wz') (encodeInt 0) else [true])
        wn (pair wdAV wzQ')
      let wQuotStepEq := allTrueUnaryWord (fun t =>
        let wi := sndWord t
        let wC' := fst (fst t)
        let wzQ'_v := fst (sndWord (fst t))
        let wQzQ' := fst (sndWord (sndWord (fst t)))
        let wq' := sndWord (sndWord (sndWord (fst t)))
        intEqWord (intMulWord wC' (listGetWord wi wzQ'_v))
          (intAddWord (listGetWord wi wQzQ') (intMulWord wC' (listGetWord wi wq'))))
        wn (pair wC_z (pair wzQ' (pair wQzQ wq)))
      let wwANext := intVecAddWord wn (intMatMulVecWord wn wM wwA) (intMatMulVecWord wn wPA wd)
      if !(labelsFitsVecWord2 wn wEdgePow wx).isEmpty &&
         !(labelsFitsVecWord2 wn wEdgePow wy).isEmpty &&
         !(labelsFitsVecWord2 wn wQuotPow wzQ).isEmpty &&
         !(labelsFitsVecWord2 wn wQuotPow wzQ').isEmpty &&
         !(labelsFitsVecWord2 wn wAPow wwA).isEmpty &&
         !(labelsFitsVecWord2 wn wAPow wwA').isEmpty &&
         !(wZeroLowQ).isEmpty &&
         !(wZeroLowQ').isEmpty &&
         !(rowsStepWord wp wx wy).isEmpty &&
         (labelWithMaskWord wn wr wG wMpows wMask wx == wa) &&
         (labelWithMaskWord wn wr wG wMpows wMask wy == wa') &&
         !(labelsInsideWord wn wr wBoxPow wa).isEmpty &&
         !(labelsInsideWord wn wr wBoxPow wa').isEmpty &&
         !(wQuotStepEq).isEmpty &&
         (wwA' == wwANext)
      then [true] else []
    else []
  else []

theorem polyTime_orbitStepCheck (kit : PolyTimeKit) (edgePoly quotPoly aPoly : Polynomial ℕ)
    {fCtx fStep : Word → Word} (hCtx : TMPolyTime fCtx) (hStep : TMPolyTime fStep) :
    TMPolyTime (fun x => orbitStepCheckWord edgePoly quotPoly aPoly (fCtx x) (fStep x)) := by
  have r0 := hCtx
  have r1 := kit.comp kit.snd r0
  have r2 := kit.comp kit.snd r1
  have r3 := kit.comp kit.snd r2
  have r4 := kit.comp kit.snd r3
  have r5 := kit.comp kit.snd r4
  have r6 := kit.comp kit.snd r5
  have r7 := kit.comp kit.snd r6
  have hwp := kit.comp kit.fst r0
  have hwM := kit.comp kit.fst r1
  have hwMask := kit.comp kit.fst r2
  have hwPA := kit.comp kit.fst r3
  have hwQuot := kit.comp kit.fst r4
  have hwCinv := kit.comp kit.fst r5
  have hwcC := kit.comp kit.fst r6
  have hwdA := kit.comp kit.fst r7
  have hwdV := kit.comp kit.snd r7
  have hwn := polyTime_fst3 kit hwp
  have hwr := polyTime_snd3 kit hwp
  have s0 := hStep
  have s1 := kit.comp kit.snd s0
  have s2 := kit.comp kit.snd s1
  have s3 := kit.comp kit.snd s2
  have s4 := kit.comp kit.snd s3
  have s5 := kit.comp kit.snd s4
  have s6 := kit.comp kit.snd s5
  have hwa := kit.comp kit.fst s0
  have hwzQ := kit.comp kit.fst s1
  have hwwA := kit.comp kit.fst s2
  have hwx := kit.comp kit.fst s3
  have hwy := kit.comp kit.fst s4
  have hwa' := kit.comp kit.fst s5
  have hwzQ' := kit.comp kit.fst s6
  have hwwA' := kit.comp kit.snd s6
  have hwEdgePow := polyTime_intOfNat kit (polyTime_twoPowNat kit (polyTime_unaryPolyEval_comp kit edgePoly hwp))
  have hwQuotPow := polyTime_intOfNat kit (polyTime_twoPowNat kit (polyTime_unaryPolyEval_comp kit quotPoly hwp))
  have hwAPow := polyTime_intOfNat kit (polyTime_twoPowNat kit (polyTime_unaryPolyEval_comp kit aPoly hwp))
  have hwBoxPow := polyTime_intOfNat kit (polyTime_twoPowNat kit (polyTime_boxWidth kit hwp))
  have hwdAV := kit.append hwdA hwdV
  have hwG := polyTime_certGuardMat kit hwp hwM
  have hwMpows := polyTime_intMatPowsList kit hwn hwn hwM
  have hwC_z := polyTime_intOfNat kit hwcC
  have hwd := polyTime_intVecSub kit hwn hwy (polyTime_intMatMulVec kit hwn hwM hwx)
  have hwq := polyTime_quotCoord kit hwn hwdA hwdV hwCinv hwd
  have hwQzQ := polyTime_intMatMulVec kit hwn hwQuot hwzQ
  have hZeroElem : TMPolyTime (fun t =>
      let wi := sndWord t
      let wdAV' := fst (fst t)
      let wz' := sndWord (fst t)
      if !(unaryLtWord wi wdAV').isEmpty then intEqWord (listGetWord wi wz') (encodeInt 0) else [true]) :=
    kit.ite (polyTime_unaryLt kit kit.snd (kit.comp kit.fst kit.fst))
      (polyTime_intEq kit (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)) (kit.const (encodeInt 0)))
      (kit.const [true])
  have hwZeroLowQ := polyTime_allTrueUnary kit hZeroElem hwn (kit.pair_fun hwdAV hwzQ)
  have hwZeroLowQ' := polyTime_allTrueUnary kit hZeroElem hwn (kit.pair_fun hwdAV hwzQ')
  have hQStepElem : TMPolyTime (fun t =>
      let wi := sndWord t
      let wC' := fst (fst t)
      let wzQ'_v := fst (sndWord (fst t))
      let wQzQ' := fst (sndWord (sndWord (fst t)))
      let wq' := sndWord (sndWord (sndWord (fst t)))
      intEqWord (intMulWord wC' (listGetWord wi wzQ'_v))
        (intAddWord (listGetWord wi wQzQ') (intMulWord wC' (listGetWord wi wq')))) := by
    have hwi := kit.snd
    have hwC' := kit.comp kit.fst kit.fst
    have hwzQ'_v := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have hwQzQ' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd kit.fst))
    have hwq' := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))
    exact polyTime_intEq kit
      (polyTime_intMul kit hwC' (polyTime_listGet kit hwi hwzQ'_v))
      (polyTime_intAdd kit (polyTime_listGet kit hwi hwQzQ')
        (polyTime_intMul kit hwC' (polyTime_listGet kit hwi hwq')))
  have hwQuotStepEq := polyTime_allTrueUnary kit hQStepElem hwn
    (kit.pair_fun hwC_z (kit.pair_fun hwzQ' (kit.pair_fun hwQzQ hwq)))
  have hwwANext := polyTime_intVecAdd kit hwn
    (polyTime_intMatMulVec kit hwn hwM hwwA)
    (polyTime_intMatMulVec kit hwn hwPA hwd)
  have hlbl1 := kit.wordEq (polyTime_labelWithMask kit hwn hwr hwG hwMpows hwMask hwx) hwa
  have hlbl2 := kit.wordEq (polyTime_labelWithMask kit hwn hwr hwG hwMpows hwMask hwy) hwa'
  have hcond := polyTime_and kit
    (polyTime_and kit
      (polyTime_and kit
        (polyTime_and kit (polyTime_labelsFitsVec2 kit hwn hwEdgePow hwx)
          (polyTime_labelsFitsVec2 kit hwn hwEdgePow hwy))
        (polyTime_and kit (polyTime_labelsFitsVec2 kit hwn hwQuotPow hwzQ)
          (polyTime_labelsFitsVec2 kit hwn hwQuotPow hwzQ')))
      (polyTime_and kit
        (polyTime_and kit (polyTime_labelsFitsVec2 kit hwn hwAPow hwwA)
          (polyTime_labelsFitsVec2 kit hwn hwAPow hwwA'))
        (polyTime_and kit hwZeroLowQ hwZeroLowQ')))
    (polyTime_and kit
      (polyTime_and kit
        (polyTime_and kit (polyTime_rowsStep kit hwp hwx hwy) hlbl1)
        (polyTime_and kit hlbl2 (polyTime_labelsInside kit hwn hwr hwBoxPow hwa)))
      (polyTime_and kit (polyTime_labelsInside kit hwn hwr hwBoxPow hwa')
        (polyTime_and kit hwQuotStepEq (kit.wordEq hwwA' hwwANext))))
  have hbody := kit.ite (polyTime_isValidOrbitStepData kit hwn hwr s0)
    (kit.ite hcond (kit.const [true]) (kit.const [])) (kit.const [])
  refine tmpoly_congr (fun x => ?_) (kit.ite (polyTime_isValidOrbitStepCtx kit r0) hbody (kit.const []))
  unfold orbitStepCheckWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

theorem orbitStepCheckWord_spec (edgePoly quotPoly aPoly : Polynomial ℕ)
    {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ) (tightMask : Fin r → Bool)
    (P_A quotMat C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C d_A d_V : ℕ)
    (a : Label n r) (z_Q w_A x y : Fin n → ℤ) (a' : Label n r) (z_Q' w_A' : Fin n → ℤ) :
    let wCtx := encodeOrbitStepCtx P M_mat tightMask P_A quotMat C_inv c_C d_A d_V
    let wStep := encodeOrbitStepData a z_Q w_A x y a' z_Q' w_A'
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    let d : Fin n → ℤ := y - M_mat *ᵥ x
    (!(orbitStepCheckWord edgePoly quotPoly aPoly wCtx wStep).isEmpty) = true ↔
      (∀ i : Fin n, (x i).natAbs ≤ 2 ^ edgePoly.eval L) ∧
      (∀ i : Fin n, (y i).natAbs ≤ 2 ^ edgePoly.eval L) ∧
      (∀ i : Fin n, (z_Q i).natAbs ≤ 2 ^ quotPoly.eval L) ∧
      (∀ i : Fin n, (z_Q' i).natAbs ≤ 2 ^ quotPoly.eval L) ∧
      (∀ i : Fin n, (w_A i).natAbs ≤ 2 ^ aPoly.eval L) ∧
      (∀ i : Fin n, (w_A' i).natAbs ≤ 2 ^ aPoly.eval L) ∧
      (∀ i : Fin n, i.val < d_A + d_V → z_Q i = 0) ∧
      (∀ i : Fin n, i.val < d_A + d_V → z_Q' i = 0) ∧
      P.Step x y ∧
      labelWithMask P M_mat tightMask x = a ∧
      labelWithMask P M_mat tightMask y = a' ∧
      Labels.Inside (2 ^ Labels.boxWidth P) a ∧
      Labels.Inside (2 ^ Labels.boxWidth P) a' ∧
      (∀ i : Fin n, (c_C : ℤ) * z_Q' i = (quotMat *ᵥ z_Q) i +
        (c_C : ℤ) * (if d_A + d_V ≤ i.val then (C_inv *ᵥ d) i else 0)) ∧
      w_A' = M_mat *ᵥ w_A + P_A *ᵥ d := by
  intro wCtx wStep L d
  have hctxV : (!(isValidOrbitStepCtxWord wCtx).isEmpty) = true :=
    (isValidOrbitStepCtxWord_iff wCtx).mpr ⟨n, r, P, M_mat, tightMask, P_A, quotMat, C_inv, c_C, d_A, d_V, rfl⟩
  have hstepV : (!(isValidOrbitStepDataWord (unary n) (unary r) wStep).isEmpty) = true :=
    (isValidOrbitStepDataWord_iff n r wStep).mpr ⟨a, z_Q, w_A, x, y, a', z_Q', w_A', rfl⟩
  have hwn : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by simp [Decision.encodePackedRows]
  have hwr : snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r := by simp [Decision.encodePackedRows]
  have hd_eq : intVecSubWord (unary n) (encodeFinVec encodeInt y)
      (intMatMulVecWord (unary n) (encodeFinMatrix encodeInt M_mat) (encodeFinVec encodeInt x)) =
      encodeFinVec encodeInt d := by
    rw [intMatMulVecWord_encodeFin, intVecSubWord_encodeFinVec]
  have hq_eq : quotCoordWord (unary n) (unary d_A) (unary d_V) (encodeFinMatrix encodeInt C_inv)
      (encodeFinVec encodeInt d) =
      encodeFinVec encodeInt (fun i : Fin n => if d_A + d_V ≤ i.val then (C_inv *ᵥ d) i else 0) :=
    quotCoordWord_spec d_A d_V C_inv d
  have hQzQ_eq : intMatMulVecWord (unary n) (encodeFinMatrix encodeInt quotMat) (encodeFinVec encodeInt z_Q) =
      encodeFinVec encodeInt (quotMat *ᵥ z_Q) :=
    intMatMulVecWord_encodeFin quotMat z_Q
  have hwANext_eq : intVecAddWord (unary n)
      (intMatMulVecWord (unary n) (encodeFinMatrix encodeInt M_mat) (encodeFinVec encodeInt w_A))
      (intMatMulVecWord (unary n) (encodeFinMatrix encodeInt P_A) (encodeFinVec encodeInt d)) =
      encodeFinVec encodeInt (M_mat *ᵥ w_A + P_A *ᵥ d) := by
    rw [intMatMulVecWord_encodeFin, intMatMulVecWord_encodeFin, intVecAddWord_encodeFinVec]
  have hzeroQ : ∀ (z : Fin n → ℤ),
      (!(allTrueUnaryWord (fun t =>
        if !(unaryLtWord (sndWord t) (fst (fst t))).isEmpty then
          intEqWord (listGetWord (sndWord t) (sndWord (fst t))) (encodeInt 0)
        else [true]) (unary n) (pair (unary d_A ++ unary d_V) (encodeFinVec encodeInt z))).isEmpty) = true ↔
      ∀ i : Fin n, i.val < d_A + d_V → z i = 0 := fun z => by
    rw [allTrueUnaryWord_spec]
    refine forall_congr' fun i => ?_
    simp only [fst_pair, sndWord_pair, unary_add_u, unaryLtWord_eq, length_unary,
      not_isEmpty_boolWord, listGetWord_encodeFinVec]
    by_cases hi : i.val < d_A + d_V
    · simp [hi, intEqWord_encodeInt]
    · simp [hi]
  have hQStep_iff : (!(allTrueUnaryWord (fun t =>
      let wi := sndWord t
      let wC' := fst (fst t)
      let wzQ'_v := fst (sndWord (fst t))
      let wQzQ' := fst (sndWord (sndWord (fst t)))
      let wq' := sndWord (sndWord (sndWord (fst t)))
      intEqWord (intMulWord wC' (listGetWord wi wzQ'_v))
        (intAddWord (listGetWord wi wQzQ') (intMulWord wC' (listGetWord wi wq'))))
      (unary n) (pair (encodeInt (c_C : ℤ))
        (pair (encodeFinVec encodeInt z_Q')
          (pair (encodeFinVec encodeInt (quotMat *ᵥ z_Q))
            (encodeFinVec encodeInt (fun i : Fin n => if d_A + d_V ≤ i.val then (C_inv *ᵥ d) i else 0)))))).isEmpty) = true ↔
      ∀ i : Fin n, (c_C : ℤ) * z_Q' i = (quotMat *ᵥ z_Q) i +
        (c_C : ℤ) * (if d_A + d_V ≤ i.val then (C_inv *ᵥ d) i else 0) := by
    rw [allTrueUnaryWord_spec]
    refine forall_congr' fun i => ?_
    simp only [fst_pair, sndWord_pair, listGetWord_encodeFinVec,
      intMulWord_encodeInt, intAddWord_encodeInt, intEqWord_encodeInt, not_isEmpty_boolWord,
      decide_eq_true_eq]
  have hfits_iff : ∀ (B : ℕ) (v : Fin n → ℤ),
      (!(labelsFitsVecWord2 (unary n) (encodeInt ((2 ^ B : ℕ) : ℤ)) (encodeFinVec encodeInt v)).isEmpty) = true ↔
      ∀ i : Fin n, (v i).natAbs ≤ 2 ^ B := fun B v => by
    rw [labelsFitsVecWord2_spec]
    refine forall_congr' fun i => ?_
    rw [← Int.natCast_natAbs, Int.ofNat_le]
  have hlbl_iff : ∀ (u : Fin n → ℤ) (b : Label n r),
      (labelWithMaskWord (unary n) (unary r)
          (certGuardMatWord (Decision.encodePackedRows ⟨n, r, P⟩) (encodeFinMatrix encodeInt M_mat))
          (intMatPowsListWord (unary n) (unary n) (encodeFinMatrix encodeInt M_mat))
          (encodeFinVec boolWord tightMask) (encodeFinVec encodeInt u) ==
        encodeFinMatrix encodeInt (Matrix.of b)) = true ↔
      labelWithMask P M_mat tightMask u = b := fun u b => by
    rw [certGuardMatWord_encode,
      show Matrix.of (certGuardRow P M_mat) = certGuardRow P M_mat from rfl,
      show encodeFinVec boolWord tightMask = encodeList id (List.ofFn fun i : Fin r => boolWord (tightMask i)) from by
        unfold encodeFinVec; rw [encodeList_eq_encodeList_id, List.map_ofFn]; rfl,
      labelWithMaskWord_spec P M_mat tightMask u, beq_iff_eq]
    exact ⟨fun h => encodeFinMatrix_inj encodeInt_injective h, congrArg _⟩
  have hvec_iff : ∀ (u v : Fin n → ℤ),
      (encodeFinVec encodeInt u == encodeFinVec encodeInt v) = true ↔ u = v := fun u v => by
    rw [beq_iff_eq]
    exact ⟨fun h => encodeFinVec_inj encodeInt_injective h, congrArg _⟩
  have hite_iff : ∀ (b : Bool), (!(if b = true then [true] else ([] : Word)).isEmpty) = true ↔ b = true :=
    fun b => by cases b <;> simp
  unfold orbitStepCheckWord
  dsimp only [wCtx, wStep, encodeOrbitStepCtx, encodeOrbitStepData] at hctxV hstepV ⊢
  rw [if_pos hctxV, fst_pair, sndWord_pair, hwn, hwr, if_pos hstepV]
  simp only [fst_pair, sndWord_pair, twoPowNatWord_unary, intOfNatWord_encodeNat,
    boxWidthWord_encodePackedRows]
  rw [hd_eq, hq_eq, hQzQ_eq, hwANext_eq, hite_iff]
  simp only [Bool.and_eq_true]
  rw [hfits_iff (edgePoly.eval L) x, hfits_iff (edgePoly.eval L) y,
    hfits_iff (quotPoly.eval L) z_Q, hfits_iff (quotPoly.eval L) z_Q',
    hfits_iff (aPoly.eval L) w_A, hfits_iff (aPoly.eval L) w_A',
    hzeroQ z_Q, hzeroQ z_Q', rowsStepWord_spec P x y,
    hlbl_iff x a, hlbl_iff y a',
    show (Matrix.of a : Matrix (Fin n) (Fin r) ℤ) = a from rfl,
    show (Matrix.of a' : Matrix (Fin n) (Fin r) ℤ) = a' from rfl,
    labelsInsideWord_spec (2 ^ Labels.boxWidth P) a,
    labelsInsideWord_spec (2 ^ Labels.boxWidth P) a',
    hQStep_iff, hvec_iff w_A' (M_mat *ᵥ w_A + P_A *ᵥ d)]
  tauto

theorem orbitStepCheckWord_iff (edgePoly quotPoly aPoly : Polynomial ℕ) (wCtx wStep : Word) :
    (!(orbitStepCheckWord edgePoly quotPoly aPoly wCtx wStep).isEmpty) = true ↔
      ∃ (n r : ℕ) (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ) (tightMask : Fin r → Bool)
        (P_A quotMat C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C d_A d_V : ℕ)
        (a : Label n r) (z_Q w_A x y : Fin n → ℤ) (a' : Label n r) (z_Q' w_A' : Fin n → ℤ),
        wCtx = encodeOrbitStepCtx P M_mat tightMask P_A quotMat C_inv c_C d_A d_V ∧
        wStep = encodeOrbitStepData a z_Q w_A x y a' z_Q' w_A' ∧
        let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
        let d : Fin n → ℤ := y - M_mat *ᵥ x
        (∀ i : Fin n, (x i).natAbs ≤ 2 ^ edgePoly.eval L) ∧
        (∀ i : Fin n, (y i).natAbs ≤ 2 ^ edgePoly.eval L) ∧
        (∀ i : Fin n, (z_Q i).natAbs ≤ 2 ^ quotPoly.eval L) ∧
        (∀ i : Fin n, (z_Q' i).natAbs ≤ 2 ^ quotPoly.eval L) ∧
        (∀ i : Fin n, (w_A i).natAbs ≤ 2 ^ aPoly.eval L) ∧
        (∀ i : Fin n, (w_A' i).natAbs ≤ 2 ^ aPoly.eval L) ∧
        (∀ i : Fin n, i.val < d_A + d_V → z_Q i = 0) ∧
        (∀ i : Fin n, i.val < d_A + d_V → z_Q' i = 0) ∧
        P.Step x y ∧
        labelWithMask P M_mat tightMask x = a ∧
        labelWithMask P M_mat tightMask y = a' ∧
        Labels.Inside (2 ^ Labels.boxWidth P) a ∧
        Labels.Inside (2 ^ Labels.boxWidth P) a' ∧
        (∀ i : Fin n, (c_C : ℤ) * z_Q' i = (quotMat *ᵥ z_Q) i +
          (c_C : ℤ) * (if d_A + d_V ≤ i.val then (C_inv *ᵥ d) i else 0)) ∧
        w_A' = M_mat *ᵥ w_A + P_A *ᵥ d := by
  constructor
  · intro h
    have hctxV : (!(isValidOrbitStepCtxWord wCtx).isEmpty) = true := by
      by_contra hn
      have hne : (isValidOrbitStepCtxWord wCtx).isEmpty = true := by
        cases h0 : (isValidOrbitStepCtxWord wCtx).isEmpty <;> simp_all
      unfold orbitStepCheckWord at h
      rw [if_neg (by simp [hne])] at h
      simp at h
    obtain ⟨n, r, P, M_mat, tightMask, P_A, quotMat, C_inv, c_C, d_A, d_V, rfl⟩ :=
      (isValidOrbitStepCtxWord_iff wCtx).mp hctxV
    have hstepV : (!(isValidOrbitStepDataWord (unary n) (unary r) wStep).isEmpty) = true := by
      by_contra hn
      have hne : (isValidOrbitStepDataWord (unary n) (unary r) wStep).isEmpty = true := by
        cases h0 : (isValidOrbitStepDataWord (unary n) (unary r) wStep).isEmpty <;> simp_all
      unfold orbitStepCheckWord at h
      dsimp only at h
      rw [if_pos hctxV] at h
      simp only [encodeOrbitStepCtx, fst_pair, sndWord_pair,
        show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows],
        show snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r by simp [Decision.encodePackedRows],
        hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil] at h
    obtain ⟨a, z_Q, w_A, x, y, a', z_Q', w_A', rfl⟩ :=
      (isValidOrbitStepDataWord_iff n r wStep).mp hstepV
    exact ⟨n, r, P, M_mat, tightMask, P_A, quotMat, C_inv, c_C, d_A, d_V,
      a, z_Q, w_A, x, y, a', z_Q', w_A', rfl, rfl,
      (orbitStepCheckWord_spec edgePoly quotPoly aPoly P M_mat tightMask P_A quotMat C_inv
        c_C d_A d_V a z_Q w_A x y a' z_Q' w_A').mp h⟩
  · rintro ⟨n, r, P, M_mat, tightMask, P_A, quotMat, C_inv, c_C, d_A, d_V,
      a, z_Q, w_A, x, y, a', z_Q', w_A', rfl, rfl, h⟩
    exact (orbitStepCheckWord_spec edgePoly quotPoly aPoly P M_mat tightMask P_A quotMat C_inv
      c_C d_A d_V a z_Q w_A x y a' z_Q' w_A').mpr h

end OrbitStepChecker

/-! ## Section 5: Z-Row Scaled Residual & Binomial Alternating Difference -/

section ResidualAndBinomial

/-- Compute `(c_C : ℤ) * (G j ⬝ᵥ w_A) + (c_AF : ℤ) * (∑_{l ≥ d_A + d_V} (G j ⬝ᵥ C_bas_col l) * z_Q l) - (c_AF : ℤ) * (c_C : ℤ) * (P.rhs j - P.B j ⬝ᵥ d)`. -/
def intScaledResidualWord (wp wG wCbas wdA wdV wcC wcAF wj wwA wzQ wd : Word) : Word :=
  let wn := fst3 wp
  let row := listGetWord wj (thd3 wp)
  let wGj := listGetWord wj wG
  let wDotGwA := intDotWord wn wGj wwA
  let wdAV := wdA ++ wdV
  let wQuotTerms := ofFnUnaryWithWord (fun sl =>
    let wl := sndWord sl
    let wn' := fst (fst sl)
    let wdAV' := fst (sndWord (fst sl))
    let wGj' := fst (sndWord (sndWord (fst sl)))
    let wCbas' := fst (sndWord (sndWord (sndWord (fst sl))))
    let wzQ' := sndWord (sndWord (sndWord (sndWord (fst sl))))
    if !(unaryLeWord wdAV' wl).isEmpty then
      let wCcol := ofFnUnaryWithWord (fun sr =>
        listGetWord (fst (fst sr)) (listGetWord (sndWord sr) (sndWord (fst sr))))
        wn' (pair wl wCbas')
      intMulWord (intDotWord wn' wGj' wCcol) (listGetWord wl wzQ')
    else encodeInt 0)
    wn (pair wn (pair wdAV (pair wGj (pair wCbas wzQ))))
  let wQuotSum := intListSumWord wQuotTerms
  let wC_z := intOfNatWord wcC
  let wAF_z := intOfNatWord wcAF
  let wTerm1 := intMulWord wC_z wDotGwA
  let wTerm2 := intMulWord wAF_z wQuotSum
  let wBd := intDotWord wn (thd3 row) wd
  let wrhsSub := intSubWord (fst3 row) wBd
  let wTerm3 := intMulWord (intMulWord wAF_z wC_z) wrhsSub
  intSubWord (intAddWord wTerm1 wTerm2) wTerm3

theorem intScaledResidualWord_spec {n r : ℕ} (P : Rows n r) (G : Matrix (Fin r) (Fin n) ℤ)
    (C_bas : Matrix (Fin n) (Fin n) ℤ) (d_A d_V c_C c_AF : ℕ) (j : Fin r)
    (w_A z_Q d : Fin n → ℤ) :
    intScaledResidualWord (Decision.encodePackedRows ⟨n, r, P⟩) (encodeFinMatrix encodeInt G)
        (encodeFinMatrix encodeInt C_bas) (unary d_A) (unary d_V) (encodeNat c_C) (encodeNat c_AF)
        (unary j.val) (encodeFinVec encodeInt w_A) (encodeFinVec encodeInt z_Q)
        (encodeFinVec encodeInt d) =
      encodeInt ((c_C : ℤ) * (G j ⬝ᵥ w_A) +
        (c_AF : ℤ) * (∑ l : Fin n, if d_A + d_V ≤ l.val then
          (G j ⬝ᵥ (fun i => C_bas i l)) * z_Q l else 0) -
        (c_AF : ℤ) * (c_C : ℤ) * (P.rhs j - P.B j ⬝ᵥ d)) := by
  have hwn : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by simp [Decision.encodePackedRows]
  have hrow : listGetWord (unary j.val) (thd3 (Decision.encodePackedRows ⟨n, r, P⟩)) =
      Decision.encodeRow n (P.A j) (P.B j) (P.rhs j) := by
    have hrows : thd3 (Decision.encodePackedRows ⟨n, r, P⟩) =
        encodeList id (List.ofFn fun i : Fin r => Decision.encodeRow n (P.A i) (P.B i) (P.rhs i)) := by
      simp [Decision.encodePackedRows, encodeList_eq_encodeList_id, List.map_ofFn]; rfl
    rw [hrows, listGetWord_encodeList j.val _ (by simp [j.isLt]), List.getElem_ofFn]
  have hrowC : fst3 (Decision.encodeRow n (P.A j) (P.B j) (P.rhs j)) = encodeInt (P.rhs j) := by
    simp [Decision.encodeRow]
  have hrowB : thd3 (Decision.encodeRow n (P.A j) (P.B j) (P.rhs j)) = encodeFinVec encodeInt (P.B j) := by
    simp [Decision.encodeRow, encodeFinVec]
  unfold intScaledResidualWord
  dsimp only
  rw [hwn, hrow, hrowC, hrowB, listGetWord_encodeFinMatrix, intDotWord_encodeFinVec,
    intDotWord_encodeFinVec, intSubWord_encodeInt, unary_add_u, ofFnUnaryWithWord_eq]
  have hTerms : encodeList id ((List.finRange n).map fun sl : Fin n =>
      (fun p =>
        let wl := sndWord p
        let wn' := fst (fst p)
        let wdAV' := fst (sndWord (fst p))
        let wGj' := fst (sndWord (sndWord (fst p)))
        let wCbas' := fst (sndWord (sndWord (sndWord (fst p))))
        let wzQ' := sndWord (sndWord (sndWord (sndWord (fst p))))
        if !(unaryLeWord wdAV' wl).isEmpty then
          let wCcol := ofFnUnaryWithWord (fun sr =>
            listGetWord (fst (fst sr)) (listGetWord (sndWord sr) (sndWord (fst sr))))
            wn' (pair wl wCbas')
          intMulWord (intDotWord wn' wGj' wCcol) (listGetWord wl wzQ')
        else encodeInt 0)
      (pair (pair (unary n) (pair (unary (d_A + d_V)) (pair (encodeFinVec encodeInt (G j))
        (pair (encodeFinMatrix encodeInt C_bas) (encodeFinVec encodeInt z_Q))))) (unary sl.val))) =
      encodeList encodeInt (List.ofFn fun l : Fin n =>
        if d_A + d_V ≤ l.val then (G j ⬝ᵥ (fun i => C_bas i l)) * z_Q l else 0) := by
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro l _
    simp only [fst_pair, sndWord_pair, unaryLeWord_eq, length_unary, not_isEmpty_boolWord,
      Function.comp_apply]
    by_cases hl : d_A + d_V ≤ l.val
    · rw [if_pos (decide_eq_true hl), if_pos hl]
      have hCcol : ofFnUnaryWithWord (fun sr =>
          listGetWord (fst (fst sr)) (listGetWord (sndWord sr) (sndWord (fst sr))))
          (unary n) (pair (unary l.val) (encodeFinMatrix encodeInt C_bas)) =
          encodeFinVec encodeInt (fun i => C_bas i l) := by
        rw [ofFnUnaryWithWord_eq]
        conv_rhs => unfold encodeFinVec; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
        apply congrArg (encodeList id)
        apply List.map_congr_left
        intro i _
        simp only [fst_pair, sndWord_pair, Function.comp_apply, listGetWord_encodeFinMatrix_entry]
      rw [hCcol, intDotWord_encodeFinVec, listGetWord_encodeFinVec, intMulWord_encodeInt]
      rfl
    · rw [if_neg (by simp [hl]), if_neg hl]
  rw [hTerms, intListSumWord_encodeList, List.sum_ofFn, intOfNatWord_encodeNat, intOfNatWord_encodeNat,
    intMulWord_encodeInt, intMulWord_encodeInt, intMulWord_encodeInt, intMulWord_encodeInt,
    intAddWord_encodeInt, intSubWord_encodeInt]
  rfl

theorem polyTime_intScaledResidual (kit : PolyTimeKit)
    {fwp fwG fwCbas fwdA fwdV fwcC fwcAF fwj fwwA fwzQ fwd : Word → Word}
    (hwp : TMPolyTime fwp) (hwG : TMPolyTime fwG) (hwCbas : TMPolyTime fwCbas)
    (hwdA : TMPolyTime fwdA) (hwdV : TMPolyTime fwdV) (hwcC : TMPolyTime fwcC)
    (hwcAF : TMPolyTime fwcAF) (hwj : TMPolyTime fwj) (hwwA : TMPolyTime fwwA)
    (hwzQ : TMPolyTime fwzQ) (hwd : TMPolyTime fwd) :
    TMPolyTime (fun x => intScaledResidualWord (fwp x) (fwG x) (fwCbas x) (fwdA x) (fwdV x)
      (fwcC x) (fwcAF x) (fwj x) (fwwA x) (fwzQ x) (fwd x)) := by
  let hwn := polyTime_fst3 kit hwp
  let hrow := polyTime_listGet kit hwj (polyTime_thd3 kit hwp)
  let hwGj := polyTime_listGet kit hwj hwG
  let hwDotGwA := polyTime_intDot kit hwn hwGj hwwA
  let hwdAV := kit.append hwdA hwdV
  have hColElem := polyTime_listGet kit (kit.comp kit.fst kit.fst)
    (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
  have hQuotElem : TMPolyTime (fun sl =>
      let wl := sndWord sl
      let wn' := fst (fst sl)
      let wdAV' := fst (sndWord (fst sl))
      let wGj' := fst (sndWord (sndWord (fst sl)))
      let wCbas' := fst (sndWord (sndWord (sndWord (fst sl))))
      let wzQ' := sndWord (sndWord (sndWord (sndWord (fst sl))))
      if !(unaryLeWord wdAV' wl).isEmpty then
        let wCcol := ofFnUnaryWithWord (fun sr =>
          listGetWord (fst (fst sr)) (listGetWord (sndWord sr) (sndWord (fst sr))))
          wn' (pair wl wCbas')
        intMulWord (intDotWord wn' wGj' wCcol) (listGetWord wl wzQ')
      else encodeInt 0) := by
    have hwl := kit.snd
    have hwn' := kit.comp kit.fst kit.fst
    have hwdAV' := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have hwGj' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd kit.fst))
    have hwCbas' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst)))
    have hwzQ' := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst)))
    have hwCcol := polyTime_ofFnUnaryWith2 kit hColElem hwn' (kit.pair_fun hwl hwCbas')
    exact kit.ite (VerifiersB.polyTime_unaryLe kit hwdAV' hwl)
      (polyTime_intMul kit (polyTime_intDot kit hwn' hwGj' hwCcol) (polyTime_listGet kit hwl hwzQ'))
      (kit.const (encodeInt 0))
  have hwQuotSum := polyTime_intListSum kit (polyTime_ofFnUnaryWith2 kit hQuotElem hwn
    (kit.pair_fun hwn (kit.pair_fun hwdAV (kit.pair_fun hwGj (kit.pair_fun hwCbas hwzQ)))))
  have hwC_z := polyTime_intOfNat kit hwcC
  have hwAF_z := polyTime_intOfNat kit hwcAF
  have hwTerm1 := polyTime_intMul kit hwC_z hwDotGwA
  have hwTerm2 := polyTime_intMul kit hwAF_z hwQuotSum
  have hwBd := polyTime_intDot kit hwn (polyTime_thd3 kit hrow) hwd
  have hwrhsSub := polyTime_intSub kit (polyTime_fst3 kit hrow) hwBd
  have hwTerm3 := polyTime_intMul kit (polyTime_intMul kit hwAF_z hwC_z) hwrhsSub
  exact polyTime_intSub kit (polyTime_intAdd kit hwTerm1 hwTerm2) hwTerm3

/-- Compute `∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) * rs[m]`
on `wn = unary n`, `wrs = encodeList encodeInt rs` (`rs.length = n + 1`). -/
def binomAltSumWord (wn wrs : Word) : Word :=
  let wPas := pascalRowWord wn
  intListSumWord (ofFnUnaryWithWord (fun s =>
    let wm := sndWord s
    let wn' := fst (fst s)
    let wPas' := fst (sndWord (fst s))
    let wrs' := sndWord (sndWord (fst s))
    let wdiff := unarySubWord wn' wm
    let wsign := intPowWord wdiff (encodeInt (-1))
    let wbin := intOfNatWord (listGetWord wm wPas')
    let wrm := listGetWord wm wrs'
    intMulWord (intMulWord wsign wbin) wrm)
    (true :: wn) (pair wn (pair wPas wrs)))

theorem binomAltSumWord_encodeList {n : ℕ} (rs : List ℤ) (hlen : rs.length = n + 1) :
    binomAltSumWord (unary n) (encodeList encodeInt rs) =
      encodeInt (∑ m ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) * rs.getD m 0) := by
  unfold binomAltSumWord
  dsimp only
  rw [pascalRowWord_unary, show true :: unary n = unary (n + 1) from rfl, ofFnUnaryWithWord_eq]
  have hlist : encodeList id ((List.finRange (n + 1)).map fun s : Fin (n + 1) =>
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
      (pair (pair (unary n) (pair (encodeList encodeNat (List.ofFn fun j : Fin (n + 1) => n.choose j.val))
        (encodeList encodeInt rs))) (unary s.val))) =
      encodeList encodeInt (List.ofFn fun m : Fin (n + 1) =>
        (-1 : ℤ) ^ (n - m.val) * (n.choose m.val : ℤ) * rs.getD m.val 0) := by
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro m _
    simp only [fst_pair, sndWord_pair, Function.comp_apply, unarySubWord_unary, intPowWord_encodeInt]
    have hbin : listGetWord (unary m.val)
        (encodeList encodeNat (List.ofFn fun j : Fin (n + 1) => n.choose j.val)) =
        encodeNat (n.choose m.val) := by
      rw [encodeList_eq_encodeList_id, listGetWord_encodeList m.val _ (by simp [m.isLt]),
        List.getElem_map, List.getElem_ofFn]
    have hrm : listGetWord (unary m.val) (encodeList encodeInt rs) = encodeInt (rs.getD m.val 0) := by
      rw [encodeList_eq_encodeList_id, listGetWord_encodeList m.val _ (by simp [hlen, m.isLt]),
        List.getElem_map, List.getD_eq_getElem _ _ (by omega)]
    rw [hbin, intOfNatWord_encodeNat, hrm, intMulWord_encodeInt, intMulWord_encodeInt]
  rw [hlist, intListSumWord_encodeList, List.sum_ofFn]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun m => (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) * rs.getD m 0) (n + 1)

theorem binomAltSumWord_encodeFinVec {n : ℕ} (rs : Fin (n + 1) → ℤ) :
    binomAltSumWord (unary n) (encodeFinVec encodeInt rs) =
      encodeInt (∑ m ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) *
          (if h : m < n + 1 then rs ⟨m, h⟩ else 0)) := by
  have hlen : (List.ofFn rs).length = n + 1 := by simp
  have h := binomAltSumWord_encodeList (List.ofFn rs) hlen
  change binomAltSumWord (unary n) (encodeList encodeInt (List.ofFn rs)) = _
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_lt : m < n + 1 := Finset.mem_range.mp hm
  rw [dif_pos hm_lt, List.getD_eq_getElem _ _ (by simp [hm_lt]), List.getElem_ofFn]

theorem polyTime_binomAltSum (kit : PolyTimeKit) {fn frs : Word → Word}
    (hn : TMPolyTime fn) (hrs : TMPolyTime frs) :
    TMPolyTime (fun x => binomAltSumWord (fn x) (frs x)) := by
  have hElem : TMPolyTime (fun s =>
      let wm := sndWord s
      let wn' := fst (fst s)
      let wPas' := fst (sndWord (fst s))
      let wrs' := sndWord (sndWord (fst s))
      let wdiff := unarySubWord wn' wm
      let wsign := intPowWord wdiff (encodeInt (-1))
      let wbin := intOfNatWord (listGetWord wm wPas')
      let wrm := listGetWord wm wrs'
      intMulWord (intMulWord wsign wbin) wrm) := by
    have hwm := kit.snd
    have hwn' := kit.comp kit.fst kit.fst
    have hwPas' := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have hwrs' := kit.comp kit.snd (kit.comp kit.snd kit.fst)
    have hwdiff := polyTime_unarySub kit hwn' hwm
    have hwsign := polyTime_intPow kit hwdiff (kit.const (encodeInt (-1)))
    have hwbin := polyTime_intOfNat kit (polyTime_listGet kit hwm hwPas')
    have hwrm := polyTime_listGet kit hwm hwrs'
    exact polyTime_intMul kit (polyTime_intMul kit hwsign hwbin) hwrm
  exact polyTime_intListSum kit (polyTime_ofFnUnaryWith2 kit hElem (kit.comp (kit.cons true) hn)
    (kit.pair_fun hn (kit.pair_fun (polyTime_pascalRow kit hn) hrs)))

/-- Validate `wn = unary n`, `wrs = encodeList encodeInt rs` (`rs.length = n + 1`), and
check `0 ≤ ∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) * rs[m]`. -/
def binomAltNonnegWord (wn wrs : Word) : Word :=
  if !(isValidUnaryWord wn).isEmpty &&
     !(isValidListWord isValidIntWord wrs).isEmpty &&
     (listLengthUnaryWord wrs == true :: wn) &&
     (intLtWord (binomAltSumWord wn wrs) (encodeInt 0)).isEmpty
  then [true] else []

theorem binomAltNonnegWord_spec {n : ℕ} (rs : List ℤ) (hlen : rs.length = n + 1) :
    (!(binomAltNonnegWord (unary n) (encodeList encodeInt rs)).isEmpty) = true ↔
      0 ≤ ∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) * rs.getD m 0 := by
  unfold binomAltNonnegWord
  have hu : (!(isValidUnaryWord (unary n)).isEmpty) = true :=
    (isValidUnaryWord_iff_ex _).mpr ⟨n, rfl⟩
  have hl : (!(isValidListWord isValidIntWord (encodeList encodeInt rs)).isEmpty) = true := by
    rw [encodeList_eq_encodeList_id, isValidListWord_eq_true_iff]
    refine ⟨List.map encodeInt rs, rfl, ?_⟩
    intro u hu'
    simp only [List.mem_map] at hu'
    rcases hu' with ⟨z, _, rfl⟩
    exact (isValidIntWord_eq_true_iff _).mpr (by simp)
  have hlen_eq : (listLengthUnaryWord (encodeList encodeInt rs) == true :: unary n) = true := by
    rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, hlen,
      show true :: unary n = unary (n + 1) from rfl, beq_self_eq_true]
  rw [hu, hl, hlen_eq, binomAltSumWord_encodeList rs hlen, intLtWord_encodeInt]
  simp only [Bool.true_and, not_isEmpty_ite_bool]
  cases h : decide ((∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) * rs.getD m 0) < 0)
  · simp only [boolWord_false, List.isEmpty_nil]
    have hnlt : ¬ (∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) * rs.getD m 0) < 0 :=
      decide_eq_false_iff_not.mp h
    have hge : 0 ≤ ∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) * rs.getD m 0 :=
      Int.le_of_not_gt hnlt
    simp only [List.getD_eq_getElem?_getD] at hge ⊢
    simp [hge]
  · simp only [boolWord_true, List.isEmpty_cons]
    have hlt : (∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) * rs.getD m 0) < 0 :=
      decide_eq_true_eq.mp h
    simp only [List.getD_eq_getElem?_getD] at hlt ⊢
    simp [Int.not_le.mpr hlt]

theorem binomAltNonnegWord_iff (wn wrs : Word) :
    (!(binomAltNonnegWord wn wrs).isEmpty) = true ↔
      ∃ (n : ℕ) (rs : List ℤ), wn = unary n ∧ wrs = encodeList encodeInt rs ∧ rs.length = n + 1 ∧
        0 ≤ ∑ m ∈ Finset.range (n + 1), (-1 : ℤ) ^ (n - m) * (n.choose m : ℤ) * rs.getD m 0 := by
  constructor
  · intro h
    have h_orig := h
    unfold binomAltNonnegWord at h
    rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
      isValidUnaryWord_iff_ex, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨n, rfl⟩, hvl⟩, hlen⟩, _⟩
    obtain ⟨rs, hrs⟩ := Option.isSome_iff_exists.mp
      ((isValidListWord_iff_decodeList_isSome decodeInt_eq_some_iff isValidIntWord
        isValidIntWord_eq_true_iff wrs).mp hvl)
    have hwrs : wrs = encodeList encodeInt rs :=
      (decodeList_eq_some_iff decodeInt_eq_some_iff wrs rs).mp hrs
    subst hwrs
    rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map] at hlen
    have hlen' : rs.length = n + 1 :=
      unary_injective (by simpa [show true :: unary n = unary (n + 1) from rfl] using hlen)
    exact ⟨n, rs, rfl, rfl, hlen', (binomAltNonnegWord_spec rs hlen').mp h_orig⟩
  · rintro ⟨n, rs, rfl, rfl, hlen, hsum⟩
    exact (binomAltNonnegWord_spec rs hlen).mpr hsum

theorem polyTime_binomAltNonneg (kit : PolyTimeKit) {fn frs : Word → Word}
    (hn : TMPolyTime fn) (hrs : TMPolyTime frs) :
    TMPolyTime (fun x => binomAltNonnegWord (fn x) (frs x)) := by
  have hcond := polyTime_and kit (polyTime_isValidUnary kit hn)
    (polyTime_and kit (polyTime_isValidList kit (polyTime_isValidInt kit kit.id) hrs)
      (polyTime_and kit (kit.wordEq (polyTime_listLengthUnary kit hrs) (kit.comp (kit.cons true) hn))
        (kit.comp kit.isEmpty (polyTime_intLt kit (polyTime_binomAltSum kit hn hrs) (kit.const (encodeInt 0))))))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold binomAltNonnegWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

end ResidualAndBinomial

end SLC.Unconditional.P65TightOrbitWord
end
