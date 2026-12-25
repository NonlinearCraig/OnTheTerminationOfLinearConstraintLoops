import SLC.Unconditional.P65PolyWord
import SLC.Unconditional.P65Alg123
import SLC.Unconditional.P65Alg4
import SLC.Unconditional.P65Alg5
import SLC.Unconditional.P65OrbitMath
import SLC.Unconditional.P65TightOrbitWord

/-! # Unconditional `PSPACE` Theorem 65: Combined Cert/Alg/Tight/Orbit Reduction (`P65CertAlgTight`)

Combines `P65.isValidProp68CertWord`, `P65Alg123.checkAlg123Word`, `P65Alg4.checkAlg4Word`,
`P65Alg5.checkAlg5Word`, `P65TightOrbitWord.tightBoxWordPred`, `VerifiersB.nZeroNontermWord`,
and an abstract `HasBinaryLoop orbitPred` realizing `P65OrbitMath.OrbitValidExec` on the
canonical 15-field context `encodeOrbitValidCtx` to establish
`oneSuccessorTermLang_inPSPACE_of_orbitLoop`.
-/

noncomputable section

namespace SLC.Unconditional.P65CertAlgTight

open Matrix Polynomial Finset
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Unconditional VerifiersB Arith
open SLC.Concise.BranchingComplete (matrixWidthPoly)

/-! ## Section 1: Canonical 15-Field `OrbitValid` Context & Polynomial-Time Extractors -/

section OrbitValidContext

/-- Canonical 15-field context word for `OrbitValidExec P C`. -/
def encodeOrbitValidCtx {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r) : Word :=
  pair (Decision.encodePackedRows ⟨n, r, P⟩)
    (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat)
      (pair (AlgebraicOrbits.encodeFinVec Arith.boolWord C.tightMask)
        (pair (Decision.encodeIntPoly n C.Φ_F)
          (pair (Decision.encodeIntPoly n C.V_AF)
            (pair (Decision.encodeNat C.c_AF)
              (pair (unary C.d_A)
                (pair (unary C.d_V)
                  (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_bas)
                    (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_inv)
                      (pair (Decision.encodeNat C.c_C)
                        (pair (AlgebraicOrbits.encodeFinVec Arith.boolWord C.σ_isE)
                          (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.a_lbl)
                            (pair (Decision.encodeNat C.s_per)
                              (AlgebraicOrbits.encodeFinVec Decision.encodeInt C.x_init))))))))))))))

private def tailN : ℕ → Word → Word
  | 0, w => w
  | k + 1, w => tailN k (sndWord w)

@[simp] private lemma tailN_zero (w : Word) : tailN 0 w = w := rfl
@[simp] private lemma tailN_succ (k : ℕ) (w : Word) : tailN (k + 1) w = tailN k (sndWord w) := rfl

private lemma polyTime_tailN (kit : PolyTimeKit) (k : ℕ) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => tailN k (f x)) := by
  induction k generalizing f with
  | zero => exact hf
  | succ k ih => exact ih (kit.comp kit.snd hf)

/-- Extract `encodeFinVec Arith.boolWord C.σ_isE` from `P65.encodeSub4 n r D_max C`. -/
def extractSigmaIsEVecWord (wSub4 : Word) : Word :=
  listMapWord fst wSub4

theorem polyTime_extractSigmaIsEVec (kit : PolyTimeKit) {fw4 : Word → Word} (hw4 : TMPolyTime fw4) :
    TMPolyTime (fun x => extractSigmaIsEVecWord (fw4 x)) :=
  polyTime_listMap kit kit.fst hw4

theorem extractSigmaIsEVecWord_encodeSub4 {n r D_max : ℕ} (C : VerifiersB.Prop68Cert n r) :
    extractSigmaIsEVecWord (P65.encodeSub4 n r D_max C) =
      AlgebraicOrbits.encodeFinVec Arith.boolWord C.σ_isE := by
  unfold extractSigmaIsEVecWord P65.encodeSub4 AlgebraicOrbits.encodeFinVec
  rw [encodeList_eq_encodeList_id, listMapWord_encodeList]
  conv_rhs => rw [encodeList_eq_encodeList_id]
  simp [List.map_map, Function.comp_def]

/-- Extract `encodeOrbitValidCtx P C` from `pair (encodePackedRows ⟨n, r, P⟩) (encodeProp68CertWord n r D_max C)`. -/
def extractOrbitValidCtxWord (q : Word) : Word :=
  let wp := fst q
  let wCert := sndWord q
  let w1 := fst wCert
  let w2 := fst (tailN 1 wCert)
  let w4 := fst (tailN 3 wCert)
  let w5 := tailN 4 wCert
  let wM := fst w1
  let wMask := fst (tailN 1 w1)
  let wPhiF := fst (tailN 4 w1)
  let wAF := fst (tailN 8 w1)
  let wVAF := fst (sndWord wAF)
  let wcAF := sndWord (sndWord wAF)
  let wdA := fst w2
  let wdV := fst (tailN 1 w2)
  let wCbas := fst (tailN 3 w2)
  let wCinv := fst (tailN 4 w2)
  let wcC := tailN 5 w2
  let wSigmaIsE := extractSigmaIsEVecWord w4
  pair wp
    (pair wM
      (pair wMask
        (pair wPhiF
          (pair wVAF
            (pair wcAF
              (pair wdA
                (pair wdV
                  (pair wCbas
                    (pair wCinv
                      (pair wcC
                        (pair wSigmaIsE w5)))))))))))

theorem polyTime_extractOrbitValidCtx (kit : PolyTimeKit) :
    TMPolyTime extractOrbitValidCtxWord := by
  have hwp := kit.fst
  have hwCert := kit.snd
  have hw1 := kit.comp kit.fst hwCert
  have hw2 := kit.comp kit.fst (polyTime_tailN kit 1 hwCert)
  have hw4 := kit.comp kit.fst (polyTime_tailN kit 3 hwCert)
  have hw5 := polyTime_tailN kit 4 hwCert
  have hwM := kit.comp kit.fst hw1
  have hwMask := kit.comp kit.fst (polyTime_tailN kit 1 hw1)
  have hwPhiF := kit.comp kit.fst (polyTime_tailN kit 4 hw1)
  have hwAF := kit.comp kit.fst (polyTime_tailN kit 8 hw1)
  have hwVAF := kit.comp kit.fst (kit.comp kit.snd hwAF)
  have hwcAF := kit.comp kit.snd (kit.comp kit.snd hwAF)
  have hwdA := kit.comp kit.fst hw2
  have hwdV := kit.comp kit.fst (polyTime_tailN kit 1 hw2)
  have hwCbas := kit.comp kit.fst (polyTime_tailN kit 3 hw2)
  have hwCinv := kit.comp kit.fst (polyTime_tailN kit 4 hw2)
  have hwcC := polyTime_tailN kit 5 hw2
  have hwSigmaIsE := polyTime_extractSigmaIsEVec kit hw4
  exact kit.pair_fun hwp
    (kit.pair_fun hwM
      (kit.pair_fun hwMask
        (kit.pair_fun hwPhiF
          (kit.pair_fun hwVAF
            (kit.pair_fun hwcAF
              (kit.pair_fun hwdA
                (kit.pair_fun hwdV
                  (kit.pair_fun hwCbas
                    (kit.pair_fun hwCinv
                      (kit.pair_fun hwcC
                        (kit.pair_fun hwSigmaIsE hw5)))))))))))

theorem extractOrbitValidCtxWord_encode {n r D_max : ℕ} (P : Rows n r)
    (C : VerifiersB.Prop68Cert n r) :
    extractOrbitValidCtxWord
        (pair (Decision.encodePackedRows ⟨n, r, P⟩) (P65.encodeProp68CertWord n r D_max C)) =
      encodeOrbitValidCtx P C := by
  unfold extractOrbitValidCtxWord P65.encodeProp68CertWord
  simp only [fst_pair, sndWord_pair, tailN_succ, tailN_zero]
  unfold P65.encodeSub1 P65.encodeSub2
  simp only [fst_pair, sndWord_pair]
  rw [extractSigmaIsEVecWord_encodeSub4]
  rfl

/-- Extract `P65TightOrbitWord.encodeTightBoxCtx P C.M_mat C.tightMask` from `pair wp wCert`. -/
def extractTightBoxCtxWord (q : Word) : Word :=
  let wp := fst q
  let wCert := sndWord q
  let w1 := fst wCert
  let wM := fst w1
  let wMask := fst (tailN 1 w1)
  pair wp (pair wM wMask)

theorem polyTime_extractTightBoxCtx (kit : PolyTimeKit) :
    TMPolyTime extractTightBoxCtxWord :=
  kit.pair_fun kit.fst
    (kit.pair_fun (kit.comp kit.fst (kit.comp kit.fst kit.snd))
      (kit.comp kit.fst (polyTime_tailN kit 1 (kit.comp kit.fst kit.snd))))

theorem extractTightBoxCtxWord_encode {n r D_max : ℕ} (P : Rows n r)
    (C : VerifiersB.Prop68Cert n r) :
    extractTightBoxCtxWord
        (pair (Decision.encodePackedRows ⟨n, r, P⟩) (P65.encodeProp68CertWord n r D_max C)) =
      P65TightOrbitWord.encodeTightBoxCtx P C.M_mat C.tightMask := by
  unfold extractTightBoxCtxWord P65.encodeProp68CertWord P65.encodeSub1
    P65TightOrbitWord.encodeTightBoxCtx
  simp only [fst_pair, sndWord_pair, tailN_succ, tailN_zero]

end OrbitValidContext

/-! ## Section 2: Combined Syntactic + Algebraic Word Checker & Bridges -/

section CombinedCertChecker

private lemma isPair2_iff_ex (w : Word) : isPair2 w = true ↔ ∃ a b, w = pair a b := by
  unfold isPair2
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp h
    exact ⟨a, b, pair_of_unpair hab⟩
  · rintro ⟨a, b, rfl⟩
    simp

private lemma sturmDegBounded_of_shape {D_st : ℕ} {st : VerifiersB.SturmData}
    (h : P65.SturmDegShape D_st st) : P65Alg4.SturmDegBounded D_st st :=
  ⟨fun i => P65.sturmDegShape_S_getD h i.val,
   fun k => P65.sturmDegShape_Q_getD h k.val,
   h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

private lemma alg5SturmDegOk_of_shape {D_st : ℕ} {st : VerifiersB.SturmData}
    (h : P65.SturmDegShape D_st st) : P65Alg5.Alg5SturmDegOk D_st st :=
  ⟨fun i => P65.sturmDegShape_S_getD h i.val,
   fun k => P65.sturmDegShape_Q_getD h k.val,
   h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

private lemma algValid_iff_conj {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r) :
    C.AlgValid P ↔
      P65Alg123.AlgValid123 P C ∧ P65Alg4.AlgValid4 C ∧ P65Alg5.AlgValid5 P C := by
  rw [P65Alg5.algValid_iff_parts]
  unfold P65Alg123.AlgValid123 P65Alg4.AlgValid4
  tauto

/-- Combined `TMPolyTime` validator for `wp = encodePackedRows ⟨n, r, P⟩`, `0 < n`,
`isValidProp68CertWord`, `checkAlg123Word`, `checkAlg4Word`, and `checkAlg5Word`. -/
def checkCertAlgWord (q : Word) : Word :=
  if isPair2 q then
    let wp := fst q
    let wCert := sndWord q
    if !(isValidPackedRowsWord wp).isEmpty &&
       !(fst3 wp).isEmpty &&
       !(P65.isValidProp68CertWord wp wCert).isEmpty then
      let wn := fst3 wp
      let wDmax := unary (VerifiersB.certDegMaxPoly.eval wp.length)
      let w1 := fst wCert
      let w2 := fst (tailN 1 wCert)
      let w3 := fst (tailN 2 wCert)
      let w4 := fst (tailN 3 wCert)
      let wM := fst w1
      let wPhiF := fst (tailN 4 w1)
      if !(P65Alg123.checkAlg123Word wp w1 w2).isEmpty &&
         !(P65Alg4.checkAlg4Word wn wDmax wM wPhiF w2 w3).isEmpty &&
         !(P65Alg5.checkAlg5Word wp wDmax wM w2 w3 w4).isEmpty
      then [true] else []
    else []
  else []

theorem polyTime_checkCertAlg (kit : PolyTimeKit) : TMPolyTime checkCertAlgWord := by
  have hp := kit.comp kit.isPair kit.id
  have hwp := kit.fst
  have hwCert := kit.snd
  have hwn := polyTime_fst3 kit hwp
  have hval := polyTime_and kit (polyTime_isValidPackedRows kit hwp)
    (polyTime_and kit hwn (P65.polyTime_isValidProp68Cert kit hwp hwCert))
  have hwDmax := VerifiersB.polyTime_unaryPolyEval_comp kit VerifiersB.certDegMaxPoly hwp
  have hw1 := kit.comp kit.fst hwCert
  have hw2 := kit.comp kit.fst (polyTime_tailN kit 1 hwCert)
  have hw3 := kit.comp kit.fst (polyTime_tailN kit 2 hwCert)
  have hw4 := kit.comp kit.fst (polyTime_tailN kit 3 hwCert)
  have hwM := kit.comp kit.fst hw1
  have hwPhiF := kit.comp kit.fst (polyTime_tailN kit 4 hw1)
  have hchk := polyTime_and kit (P65Alg123.polyTime_checkAlg123 kit hwp hw1 hw2)
    (polyTime_and kit (P65Alg4.polyTime_checkAlg4 kit hwn hwDmax hwM hwPhiF hw2 hw3)
      (P65Alg5.polyTime_checkAlg5 kit hwp hwDmax hwM hw2 hw3 hw4))
  refine tmpoly_congr (fun q => ?_)
    (kit.ite hp (kit.ite hval (kit.ite hchk (kit.const [true]) (kit.const [])) (kit.const [])) (kit.const []))
  unfold checkCertAlgWord isPair2
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

theorem checkCertAlgWord_iff (q : Word) :
    (!(checkCertAlgWord q).isEmpty) = true ↔
      ∃ (n r : ℕ) (P : Rows n r) (C : VerifiersB.Prop68Cert n r),
        0 < n ∧
        let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
        q = pair (Decision.encodePackedRows ⟨n, r, P⟩)
          (P65.encodeProp68CertWord n r (VerifiersB.certDegMaxPoly.eval L) C) ∧
        P65.CertDegShape n r (VerifiersB.certDegMaxPoly.eval L) C ∧
        (∀ i j, (C.M_mat i j).natAbs ≤ 2 ^ matrixWidthPoly.eval L) ∧
        C.AlgValid P := by
  constructor
  · intro h
    unfold checkCertAlgWord at h
    by_cases hp : isPair2 q = true
    · rw [if_pos hp] at h
      obtain ⟨wp, wCert, rfl⟩ := (isPair2_iff_ex q).mp hp
      simp only [fst_pair, sndWord_pair] at h
      by_cases hv : ((!(isValidPackedRowsWord wp).isEmpty) &&
          !(fst3 wp).isEmpty &&
          !(P65.isValidProp68CertWord wp wCert).isEmpty) = true
      · rw [if_pos hv] at h
        simp only [Bool.and_eq_true] at hv
        rcases hv with ⟨⟨hpr, hwn_pos⟩, hvc⟩
        obtain ⟨n, r, P, rfl⟩ := (isValidPackedRowsWord_iff_exists wp).mp hpr
        have hn_pos : 0 < n := by
          have hfst : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by
            simp [Decision.encodePackedRows]
          rw [hfst] at hwn_pos
          cases n with
          | zero => simp [unary] at hwn_pos
          | succ m => exact Nat.succ_pos m
        obtain ⟨C, hDeg, hM, rfl⟩ := (P65.isValidProp68CertWord_spec hn_pos P wCert).mp hvc
        let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
        let D_max := VerifiersB.certDegMaxPoly.eval L
        have hfst : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by
          simp [Decision.encodePackedRows]
        have hw1 : fst (P65.encodeProp68CertWord n r D_max C) = P65Alg123.alg123EncodeSub1 n r C := by
          unfold P65.encodeProp68CertWord; rw [fst_pair]; rfl
        have hw2 : fst (tailN 1 (P65.encodeProp68CertWord n r D_max C)) = P65Alg123.alg123EncodeSub2 n r C := by
          unfold P65.encodeProp68CertWord; simp only [tailN_succ, tailN_zero, sndWord_pair, fst_pair]; rfl
        have hw3 : fst (tailN 2 (P65.encodeProp68CertWord n r D_max C)) = P65Alg4.alg4EncodeSub3 n r D_max C := by
          unfold P65.encodeProp68CertWord; simp only [tailN_succ, tailN_zero, sndWord_pair, fst_pair]; rfl
        have hw4 : fst (tailN 3 (P65.encodeProp68CertWord n r D_max C)) = P65Alg5.alg5EncodeSub4 n r D_max C := by
          unfold P65.encodeProp68CertWord; simp only [tailN_succ, tailN_zero, sndWord_pair, fst_pair]; rfl
        have hwM : fst (P65Alg123.alg123EncodeSub1 n r C) = AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat := by
          unfold P65Alg123.alg123EncodeSub1; rw [fst_pair]
        have hwPhiF : fst (tailN 4 (P65Alg123.alg123EncodeSub1 n r C)) = Decision.encodeIntPoly n C.Φ_F := by
          unfold P65Alg123.alg123EncodeSub1; simp only [tailN_succ, tailN_zero, sndWord_pair, fst_pair]
        rw [hfst, hw1, hw2, hw3, hw4, hwM, hwPhiF,
          show P65Alg123.alg123EncodeSub2 n r C = P65Alg4.alg4EncodeSub2 n C from rfl,
          show P65Alg4.alg4EncodeSub2 n C = P65Alg5.alg5EncodeSub2 n C from rfl,
          show P65Alg4.alg4EncodeSub3 n r D_max C = P65Alg5.alg5EncodeSub3 n r D_max C from rfl] at h
        rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true] at h
        rcases h with ⟨⟨hc123, hc4⟩, hc5⟩
        rcases hDeg with ⟨hΦA, hΦF, hcD, hcF, hcQ, hUAF, hVAF, hUCyc, hVCyc,
          _, _, _, _, hrp, hrq, hrW, hrwp, hrdp, hrdW, hreq,
          hψ, hψr, hψe, hψq, hUsq, hVsq, hKr, hKe, hW1, hW2, hW3, hW4, hW5⟩
        have hAlg123 : P65Alg123.AlgValid123 P C :=
          (P65Alg123.checkAlg123Word_spec P C hΦA hΦF hcD hcF hcQ hUAF hVAF hUCyc hVCyc).mp hc123
        have hAlg4 : P65Alg4.AlgValid4 C :=
          (P65Alg4.checkAlg4Word_spec C hΦF (fun idx _ => hrp idx) (fun idx _ => hrq idx)
            (fun idx _ => hrdp idx) (fun idx _ l => hrwp idx l) (fun idx _ i => hreq idx i)
            (fun idx _ => sturmDegBounded_of_shape (hrW idx))
            (fun idx _ => sturmDegBounded_of_shape (hrdW idx))).mp hc4
        have hAlg5 : P65Alg5.AlgValid5 P C :=
          (P65Alg5.checkAlg5Word_spec P C (fun idx _ => hrp idx) (fun idx _ l => hrwp idx l)
            (fun idx _ => hrdp idx) (fun j _ => hψ j) (fun j _ => hψr j)
            (fun j _ => hψe j) (fun j _ => hψq j) (fun j _ => hUsq j) (fun j _ => hVsq j)
            (fun j _ => hKr j) (fun j _ => hKe j)
            (fun j _ => alg5SturmDegOk_of_shape (hW1 j))
            (fun j _ => alg5SturmDegOk_of_shape (hW2 j))
            (fun j _ => alg5SturmDegOk_of_shape (hW3 j))
            (fun j _ => alg5SturmDegOk_of_shape (hW4 j))
            (fun j _ => alg5SturmDegOk_of_shape (hW5 j))).mp hc5
        refine ⟨n, r, P, C, hn_pos, rfl,
          ⟨hΦA, hΦF, hcD, hcF, hcQ, hUAF, hVAF, hUCyc, hVCyc,
            ‹_›, ‹_›, ‹_›, ‹_›, hrp, hrq, hrW, hrwp, hrdp, hrdW, hreq,
            hψ, hψr, hψe, hψq, hUsq, hVsq, hKr, hKe, hW1, hW2, hW3, hW4, hW5⟩,
          hM, (algValid_iff_conj P C).mpr ⟨hAlg123, hAlg4, hAlg5⟩⟩
      · rw [if_neg hv] at h; simp at h
    · rw [if_neg hp] at h; simp at h
  · rintro ⟨n, r, P, C, hn_pos, rfl, hDeg, hM, hAlg⟩
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    let D_max := VerifiersB.certDegMaxPoly.eval L
    have hp : isPair2 (pair (Decision.encodePackedRows ⟨n, r, P⟩)
        (P65.encodeProp68CertWord n r D_max C)) = true := by simp [isPair2]
    have hpr : (!(isValidPackedRowsWord (Decision.encodePackedRows ⟨n, r, P⟩)).isEmpty) = true :=
      (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
    have hwn_pos : (!(fst3 (Decision.encodePackedRows ⟨n, r, P⟩)).isEmpty) = true := by
      have hfst : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by
        simp [Decision.encodePackedRows]
      rw [hfst]
      cases n with
      | zero => omega
      | succ m => simp [unary]
    have hvc : (!(P65.isValidProp68CertWord (Decision.encodePackedRows ⟨n, r, P⟩)
        (P65.encodeProp68CertWord n r D_max C)).isEmpty) = true :=
      (P65.isValidProp68CertWord_spec hn_pos P _).mpr ⟨C, hDeg, hM, rfl⟩
    obtain ⟨hAlg123, hAlg4, hAlg5⟩ := (algValid_iff_conj P C).mp hAlg
    have hDeg' := hDeg
    rcases hDeg' with ⟨hΦA, hΦF, hcD, hcF, hcQ, hUAF, hVAF, hUCyc, hVCyc,
      _, _, _, _, hrp, hrq, hrW, hrwp, hrdp, hrdW, hreq,
      hψ, hψr, hψe, hψq, hUsq, hVsq, hKr, hKe, hW1, hW2, hW3, hW4, hW5⟩
    have hc123 : (!(P65Alg123.checkAlg123Word (Decision.encodePackedRows ⟨n, r, P⟩)
        (P65Alg123.alg123EncodeSub1 n r C) (P65Alg123.alg123EncodeSub2 n r C)).isEmpty) = true :=
      (P65Alg123.checkAlg123Word_spec P C hΦA hΦF hcD hcF hcQ hUAF hVAF hUCyc hVCyc).mpr hAlg123
    have hc4 : (!(P65Alg4.checkAlg4Word (unary n) (unary D_max)
        (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat)
        (Decision.encodeIntPoly n C.Φ_F) (P65Alg4.alg4EncodeSub2 n C)
        (P65Alg4.alg4EncodeSub3 n r D_max C)).isEmpty) = true :=
      (P65Alg4.checkAlg4Word_spec C hΦF (fun idx _ => hrp idx) (fun idx _ => hrq idx)
        (fun idx _ => hrdp idx) (fun idx _ l => hrwp idx l) (fun idx _ i => hreq idx i)
        (fun idx _ => sturmDegBounded_of_shape (hrW idx))
        (fun idx _ => sturmDegBounded_of_shape (hrdW idx))).mpr hAlg4
    have hc5 : (!(P65Alg5.checkAlg5Word (Decision.encodePackedRows ⟨n, r, P⟩) (unary D_max)
        (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat)
        (P65Alg5.alg5EncodeSub2 n C) (P65Alg5.alg5EncodeSub3 n r D_max C)
        (P65Alg5.alg5EncodeSub4 n r D_max C)).isEmpty) = true :=
      (P65Alg5.checkAlg5Word_spec P C (fun idx _ => hrp idx) (fun idx _ l => hrwp idx l)
        (fun idx _ => hrdp idx) (fun j _ => hψ j) (fun j _ => hψr j)
        (fun j _ => hψe j) (fun j _ => hψq j) (fun j _ => hUsq j) (fun j _ => hVsq j)
        (fun j _ => hKr j) (fun j _ => hKe j)
        (fun j _ => alg5SturmDegOk_of_shape (hW1 j))
        (fun j _ => alg5SturmDegOk_of_shape (hW2 j))
        (fun j _ => alg5SturmDegOk_of_shape (hW3 j))
        (fun j _ => alg5SturmDegOk_of_shape (hW4 j))
        (fun j _ => alg5SturmDegOk_of_shape (hW5 j))).mpr hAlg5
    unfold checkCertAlgWord
    rw [if_pos hp, fst_pair, sndWord_pair]
    have hv : ((!(isValidPackedRowsWord (Decision.encodePackedRows ⟨n, r, P⟩)).isEmpty) &&
        !(fst3 (Decision.encodePackedRows ⟨n, r, P⟩)).isEmpty &&
        !(P65.isValidProp68CertWord (Decision.encodePackedRows ⟨n, r, P⟩)
          (P65.encodeProp68CertWord n r D_max C)).isEmpty) = true := by
      rw [Bool.and_eq_true, Bool.and_eq_true]; exact ⟨⟨hpr, hwn_pos⟩, hvc⟩
    rw [if_pos hv]
    dsimp only
    have hfst : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by
      simp [Decision.encodePackedRows]
    have hw1 : fst (P65.encodeProp68CertWord n r D_max C) = P65Alg123.alg123EncodeSub1 n r C := by
      unfold P65.encodeProp68CertWord; rw [fst_pair]; rfl
    have hw2 : fst (tailN 1 (P65.encodeProp68CertWord n r D_max C)) = P65Alg123.alg123EncodeSub2 n r C := by
      unfold P65.encodeProp68CertWord; simp only [tailN_succ, tailN_zero, sndWord_pair, fst_pair]; rfl
    have hw3 : fst (tailN 2 (P65.encodeProp68CertWord n r D_max C)) = P65Alg4.alg4EncodeSub3 n r D_max C := by
      unfold P65.encodeProp68CertWord; simp only [tailN_succ, tailN_zero, sndWord_pair, fst_pair]; rfl
    have hw4 : fst (tailN 3 (P65.encodeProp68CertWord n r D_max C)) = P65Alg5.alg5EncodeSub4 n r D_max C := by
      unfold P65.encodeProp68CertWord; simp only [tailN_succ, tailN_zero, sndWord_pair, fst_pair]; rfl
    have hwM : fst (P65Alg123.alg123EncodeSub1 n r C) = AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat := by
      unfold P65Alg123.alg123EncodeSub1; rw [fst_pair]
    have hwPhiF : fst (tailN 4 (P65Alg123.alg123EncodeSub1 n r C)) = Decision.encodeIntPoly n C.Φ_F := by
      unfold P65Alg123.alg123EncodeSub1; simp only [tailN_succ, tailN_zero, sndWord_pair, fst_pair]
    rw [hfst, hw1, hw2, hw3, hw4, hwM, hwPhiF,
      show P65Alg123.alg123EncodeSub2 n r C = P65Alg4.alg4EncodeSub2 n C from rfl,
      show P65Alg4.alg4EncodeSub2 n C = P65Alg5.alg5EncodeSub2 n C from rfl,
      show P65Alg4.alg4EncodeSub3 n r D_max C = P65Alg5.alg5EncodeSub3 n r D_max C from rfl]
    rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true]
    exact ⟨⟨hc123, hc4⟩, hc5⟩

/-- Polynomial-time check for `wp = encodePackedRows ⟨n, r, P⟩ ∧ n = 0 ∧ Nontermination P.Step`. -/
def nZeroPosNontermWord (wp : Word) : Word :=
  if !(isValidPackedRowsWord wp).isEmpty &&
     (fst3 wp).isEmpty &&
     (VerifiersB.nZeroNontermWord wp).isEmpty
  then [true] else []

theorem polyTime_nZeroPosNonterm (kit : PolyTimeKit) :
    TMPolyTime nZeroPosNontermWord := by
  have hcond := polyTime_and kit (polyTime_isValidPackedRows kit kit.id)
    (polyTime_and kit (kit.comp kit.isEmpty (polyTime_fst3 kit kit.id))
      (kit.comp kit.isEmpty (VerifiersB.polyTime_nZeroNonterm kit kit.id)))
  refine tmpoly_congr (fun wp => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold nZeroPosNontermWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

theorem nZeroPosNontermWord_iff (wp : Word) :
    (!(nZeroPosNontermWord wp).isEmpty) = true ↔
      ∃ (n r : ℕ) (P : Rows n r),
        wp = Decision.encodePackedRows ⟨n, r, P⟩ ∧ n = 0 ∧ Nontermination P.Step := by
  unfold nZeroPosNontermWord
  rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨hpr, hn0⟩, hnt⟩
    obtain ⟨n, r, P, rfl⟩ := (isValidPackedRowsWord_iff_exists wp).mp hpr
    have hn_zero : n = 0 := by
      have hfst : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by
        simp [Decision.encodePackedRows]
      rw [hfst] at hn0
      cases n with
      | zero => rfl
      | succ m => simp [unary] at hn0
    have hspec := (VerifiersB.nZeroNontermWord_spec P).not
    have hnot : ¬ ((!(VerifiersB.nZeroNontermWord (Decision.encodePackedRows ⟨n, r, P⟩)).isEmpty) = true) := by
      simp [hnt]
    rw [hspec] at hnot
    exact ⟨n, r, P, rfl, hn_zero, by tauto⟩
  · rintro ⟨n, r, P, rfl, rfl, hnt⟩
    have hpr : (!(isValidPackedRowsWord (Decision.encodePackedRows ⟨0, r, P⟩)).isEmpty) = true :=
      (isValidPackedRowsWord_iff_exists _).mpr ⟨0, r, P, rfl⟩
    have hn0 : (fst3 (Decision.encodePackedRows ⟨0, r, P⟩)).isEmpty = true := by
      rw [show fst3 (Decision.encodePackedRows ⟨0, r, P⟩) = unary 0 from by
        simp [Decision.encodePackedRows]]
      rfl
    have hspec := (VerifiersB.nZeroNontermWord_spec P).not
    have hnot : ¬ ((!(VerifiersB.nZeroNontermWord (Decision.encodePackedRows ⟨0, r, P⟩)).isEmpty) = true) := by
      rw [hspec]; tauto
    have hnt_empty : (VerifiersB.nZeroNontermWord (Decision.encodePackedRows ⟨0, r, P⟩)).isEmpty = true := by
      cases h : (VerifiersB.nZeroNontermWord (Decision.encodePackedRows ⟨0, r, P⟩)).isEmpty <;> simp_all
    exact ⟨⟨hpr, hn0⟩, hnt_empty⟩

end CombinedCertChecker

/-! ## Section 3: Master `PSPACE` Reduction Theorem -/

section MasterReduction

/-- Master reduction of `oneSuccessorTermLang ∈ PSPACE` to a `HasBinaryLoop` verifier for `OrbitValidExec`. -/
theorem oneSuccessorTermLang_inPSPACE_of_orbitLoop
    (orbitPred : SLC.Complexity.Lang)
    (horb_loop : VerifiersB.HasBinaryLoop orbitPred)
    (horb_iff : ∀ {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r),
      C.Φ_F.natDegree ≤ n → C.V_AF.natDegree ≤ n →
        (orbitPred (encodeOrbitValidCtx P C) ↔ P65OrbitMath.OrbitValidExec P C)) :
    SLC.Complexity.InPSPACE Turing.turingCostModel
      SLC.Concise.BranchingComplete.oneSuccessorTermLang := by
  let kit := RegDSL.regDSL_kit
  have hAlgLoop : VerifiersB.HasBinaryLoop (fun q => (!(checkCertAlgWord q).isEmpty) = true) :=
    VerifiersB.HasBinaryLoop.ofPolyTimeBool (polyTime_checkCertAlg kit) (fun _ => Iff.rfl)
  have hTightLoop : VerifiersB.HasBinaryLoop
      (fun q => P65TightOrbitWord.tightBoxWordPred P65OrbitMath.tightBoxWidthPoly
        (extractTightBoxCtxWord q)) :=
    VerifiersB.HasBinaryLoop.preimage
      (P65TightOrbitWord.tightBoxPred_hasBinaryLoop P65OrbitMath.tightBoxWidthPoly)
      (polyTime_extractTightBoxCtx kit)
  have hOrbLoop : VerifiersB.HasBinaryLoop (fun q => orbitPred (extractOrbitValidCtxWord q)) :=
    VerifiersB.HasBinaryLoop.preimage horb_loop (polyTime_extractOrbitValidCtx kit)
  have hCombLoop : VerifiersB.HasBinaryLoop
      (fun q => (!(checkCertAlgWord q).isEmpty) = true ∧
        P65TightOrbitWord.tightBoxWordPred P65OrbitMath.tightBoxWidthPoly
          (extractTightBoxCtxWord q) ∧
        orbitPred (extractOrbitValidCtxWord q)) :=
    VerifiersB.HasBinaryLoop.inter hAlgLoop (VerifiersB.HasBinaryLoop.inter hTightLoop hOrbLoop)
  have hPosLoop : VerifiersB.HasBinaryLoop
      (fun wp => ∃ u : Word, u.length ≤ P65.certWordBitsPoly.eval wp.length ∧
        (!(checkCertAlgWord (pair wp u)).isEmpty) = true ∧
        P65TightOrbitWord.tightBoxWordPred P65OrbitMath.tightBoxWidthPoly
          (extractTightBoxCtxWord (pair wp u)) ∧
        orbitPred (extractOrbitValidCtxWord (pair wp u))) :=
    P65.HasBinaryLoop.existsPolyWord P65.certWordBitsPoly hCombLoop
  have hZeroLoop : VerifiersB.HasBinaryLoop
      (fun wp => (!(nZeroPosNontermWord wp).isEmpty) = true) :=
    VerifiersB.HasBinaryLoop.ofPolyTimeBool (polyTime_nZeroPosNonterm kit) (fun _ => Iff.rfl)
  let nontermLang : SLC.Complexity.Lang := fun wp =>
    (!(nZeroPosNontermWord wp).isEmpty) = true ∨
    (∃ u : Word, u.length ≤ P65.certWordBitsPoly.eval wp.length ∧
      (!(checkCertAlgWord (pair wp u)).isEmpty) = true ∧
      P65TightOrbitWord.tightBoxWordPred P65OrbitMath.tightBoxWidthPoly
        (extractTightBoxCtxWord (pair wp u)) ∧
      orbitPred (extractOrbitValidCtxWord (pair wp u)))
  have hNontermPS : SLC.Complexity.InPSPACE Turing.turingCostModel nontermLang :=
    (VerifiersB.HasBinaryLoop.union hZeroLoop hPosLoop).toInPSPACE
  have hTermPS : SLC.Complexity.InPSPACE Turing.turingCostModel (SLC.Complexity.co nontermLang) :=
    VerifiersB.inPSPACE_co hNontermPS
  have hAllPS : SLC.Complexity.InPSPACE Turing.turingCostModel
      (fun w => VerifiersB.functionalPackedLang w ∧
        VerifiersB.realDeviationPackedLang w ∧
        SLC.Complexity.co nontermLang w) :=
    VerifiersB.inPSPACE_inter VerifiersB.functionalPackedLang_inPSPACE
      (VerifiersB.inPSPACE_inter VerifiersB.realDeviationPackedLang_inPSPACE hTermPS)
  have hEq : (fun w => VerifiersB.functionalPackedLang w ∧
        VerifiersB.realDeviationPackedLang w ∧
        SLC.Complexity.co nontermLang w) =
      SLC.Concise.BranchingComplete.oneSuccessorTermLang := by
    funext w
    apply propext
    constructor
    · rintro ⟨⟨n, r, P, rfl, hfunc⟩, ⟨n', r', P', heq, hdev⟩, hnot⟩
      have hcongr := Decision.encodePackedRows_injective heq
      simp only [Sigma.mk.inj_iff] at hcongr
      obtain ⟨rfl, hs2⟩ := hcongr
      simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
      obtain ⟨rfl, hs3⟩ := hs2
      cases hs3
      refine ⟨n, r, P, Decision.decodePackedRows_encodePackedRows n r P, hfunc, hdev, ?_⟩
      intro hnt
      apply hnot
      cases Nat.eq_zero_or_pos n with
      | inl hn0 =>
        subst hn0
        left
        exact (nZeroPosNontermWord_iff _).mpr ⟨0, r, P, rfl, rfl, hnt⟩
      | inr hn_pos =>
        right
        obtain ⟨C, hBnd, hAlg, hTight, hOrb⟩ :=
          (VerifiersB.nontermination_iff_exists_prop68Cert hn_pos P hfunc hdev).mp hnt
        let C' := P65.normalizeCertRoots C
        have hBnd' : C'.Bounded P := P65.normalizeCertRoots_bounded hBnd
        have hAlg' : C'.AlgValid P := P65.normalizeCertRoots_algValid hAlg
        have hTight' : C'.TightValid P := P65.normalizeCertRoots_tightValid hTight
        have hOrb' : C'.OrbitValid P := P65.normalizeCertRoots_orbitValid hOrb
        have hDeg' := P65.certDegShape_normalize_of_bounded hBnd
        have hM' : ∀ i j, (C'.M_mat i j).natAbs ≤
            2 ^ matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length := hBnd'.1
        let D_max := VerifiersB.certDegMaxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
        let u := P65.encodeProp68CertWord n r D_max C'
        refine ⟨u, P65.length_encodeProp68CertWord_normalize_le hBnd, ?_, ?_, ?_⟩
        · exact (checkCertAlgWord_iff (pair _ u)).mpr ⟨n, r, P, C', hn_pos, rfl, hDeg', hM', hAlg'⟩
        · rw [extractTightBoxCtxWord_encode]
          exact (P65TightOrbitWord.tightBoxPred_iff P65OrbitMath.tightBoxWidthPoly P C'.M_mat C'.tightMask).mpr
            ((P65OrbitMath.tightValid_iff_tightValidBox P C' hM').mp hTight')
        · rw [extractOrbitValidCtxWord_encode]
          exact (horb_iff P C' hDeg'.2.1 hDeg'.2.2.2.2.2.2.1).mpr
            (P65OrbitMath.orbitValid_implies_orbitValidExec P hfunc C' hBnd' hAlg' hTight' hOrb')
    · rintro ⟨n, r, P, hdec, hfunc, hdev, hterm⟩
      have hw : w = Decision.encodePackedRows ⟨n, r, P⟩ :=
        (Decision.decodePackedRows_eq_some_iff w ⟨n, r, P⟩).mp hdec
      subst hw
      refine ⟨⟨n, r, P, rfl, hfunc⟩, ⟨n, r, P, rfl, hdev⟩, ?_⟩
      rintro (hzero | ⟨u, _, halg, htight, horb⟩)
      · obtain ⟨n', r', P', heq, hn0, hnt⟩ := (nZeroPosNontermWord_iff _).mp hzero
        have hcongr := Decision.encodePackedRows_injective heq
        simp only [Sigma.mk.inj_iff] at hcongr
        obtain ⟨rfl, hs2⟩ := hcongr
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
        obtain ⟨rfl, hs3⟩ := hs2
        cases hs3
        exact hterm hnt
      · obtain ⟨n', r', P', C, hn_pos, hpair, hDeg, hM, hAlg⟩ := (checkCertAlgWord_iff _).mp halg
        have hpeq := congrArg fst hpair
        have hueq := congrArg sndWord hpair
        simp only [fst_pair, sndWord_pair] at hpeq hueq
        have hcongr := Decision.encodePackedRows_injective hpeq
        simp only [Sigma.mk.inj_iff] at hcongr
        obtain ⟨rfl, hs2⟩ := hcongr
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
        obtain ⟨rfl, hs3⟩ := hs2
        cases hs3
        subst hueq
        rw [extractTightBoxCtxWord_encode] at htight
        rw [extractOrbitValidCtxWord_encode] at horb
        have hTightBox : P65OrbitMath.TightValidBox P C :=
          (P65TightOrbitWord.tightBoxPred_iff P65OrbitMath.tightBoxWidthPoly P C.M_mat C.tightMask).mp htight
        have hTight : C.TightValid P :=
          (P65OrbitMath.tightValid_iff_tightValidBox P C hM).mpr hTightBox
        have hOrbExec : P65OrbitMath.OrbitValidExec P C :=
          (horb_iff P C hDeg.2.1 hDeg.2.2.2.2.2.2.1).mp horb
        exact hterm (P65OrbitMath.prop68CertExec_sound P hfunc C hAlg hTight hOrbExec)
  exact hEq ▸ hAllPS

end MasterReduction

end SLC.Unconditional.P65CertAlgTight
end
