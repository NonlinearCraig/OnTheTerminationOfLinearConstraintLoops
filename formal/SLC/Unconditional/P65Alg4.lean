import SLC.Unconditional.VerifiersPSPACEFinal5d

/-! # Unconditional `PSPACE` Verifiers: Part (4) of `Prop68Cert.AlgValid` (`P65Alg4`) -/

noncomputable section

namespace SLC.Unconditional.P65Alg4

open Matrix Polynomial Finset
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open Arith hiding polyTime_unaryLe

/-- Exact Part (4) of `VerifiersB.Prop68Cert.AlgValid`: root isolation and `System` witnesses
on `roots_p idx` for `idx < m_roots`. -/
def AlgValid4 {n r : ℕ} (C : VerifiersB.Prop68Cert n r) : Prop :=
  C.m_roots ≤ n ∧
  (∀ idx : Fin n, idx.val < C.m_roots →
    (∀ hnxt : idx.val + 1 < n, idx.val + 1 < C.m_roots →
      C.roots_b idx < C.roots_a ⟨idx.val + 1, hnxt⟩) ∧
    1 ≤ C.roots_a idx ∧ C.roots_a idx < C.roots_b idx ∧
    (C.roots_p idx).Monic ∧
    0 < (C.roots_p idx).natDegree ∧
    C.roots_p idx * C.roots_q idx = C.Φ_F ∧
    VerifiersB.IntervalUniqueRoot (C.roots_p idx) (C.roots_a idx) (C.roots_b idx) (C.roots_W idx) ∧
    VerifiersB.IntervalPosOn (C.roots_d_poly idx) (C.roots_a idx) (C.roots_b idx) (C.roots_d_W idx) ∧
    (∀ i : Fin n,
      (C.roots_p idx) * (C.roots_eq_quots idx i) =
        ∑ l : Fin n, if l.val < C.d_V then
          VerifiersB.certChainMat C.M_mat C.C_bas C.d_A n i l * C.roots_w_poly idx l
        else 0))

/-- Degree bound for `SturmData` polynomials in Part (4). -/
def alg4SturmDeg (n D_max : ℕ) : ℕ := 2 * D_max + n * n + n + 2

/-- Degree bounds on a `SturmData` witness at polynomial degree `D + 1`. -/
def SturmDegBounded (D : ℕ) (st : VerifiersB.SturmData) : Prop :=
  (∀ i : Fin (st.m + 2), (st.S.getD i.val 0).natDegree ≤ D + 1) ∧
  (∀ k : Fin st.m, (st.Q.getD k.val 0).natDegree ≤ D + 1) ∧
  st.U.natDegree ≤ D + 1 ∧
  st.V.natDegree ≤ D + 1 ∧
  st.P_cof0.natDegree ≤ D + 1 ∧
  st.P_cof1.natDegree ≤ D + 1

/-- Canonical sub-word encoding for basis data of `Prop68Cert`. -/
def alg4EncodeSub2 {r : ℕ} (n : ℕ) (C : VerifiersB.Prop68Cert n r) : Word :=
  pair (unary C.d_A)
    (pair (unary C.d_V)
      (pair (unary C.k_F)
        (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_bas)
          (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_inv)
            (Decision.encodeNat C.c_C)))))

/-- Canonical sub-word encoding for root isolation & chain witnesses of `Prop68Cert`. -/
def alg4EncodeSub3 (n r D_max : ℕ) (C : VerifiersB.Prop68Cert n r) : Word :=
  let D_st := alg4SturmDeg n D_max
  pair (unary C.m_roots)
    (AlgebraicOrbits.encodeFinVec (fun idx : Fin n =>
      pair (Decision.encodeIntPoly n (C.roots_p idx))
        (pair (Decision.encodeIntPoly n (C.roots_q idx))
          (pair (Decision.encodeRat (C.roots_a idx))
            (pair (Decision.encodeRat (C.roots_b idx))
              (pair (VerifiersB.encodeSturmData D_st (C.roots_W idx))
                (pair (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) (C.roots_w_poly idx))
                  (pair (Decision.encodeIntPoly D_max (C.roots_d_poly idx))
                    (pair (VerifiersB.encodeSturmData D_st (C.roots_d_W idx))
                      (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) (C.roots_eq_quots idx))))))))))
      (fun idx => idx))

/-! ### Word-level checker for Part (4) -/

private def alg4ChainTermWord (s : Word) : Word :=
  let wl := sndWord s
  let arg := fst s
  let wDp := fst arg
  let r1 := sndWord arg
  let wn := fst r1
  let r2 := sndWord r1
  let wMpows := fst r2
  let r3 := sndWord r2
  let wCbas := fst r3
  let r4 := sndWord r3
  let wdA := fst r4
  let r5 := sndWord r4
  let wdV := fst r5
  let r6 := sndWord r5
  let wPascal := fst r6
  let r7 := sndWord r6
  let wi := fst r7
  let wwPolyVec := sndWord r7
  if !(unaryLtWord wl wdV).isEmpty then
    let wc := VerifiersB.certChainEntryWord wDp wn wMpows wCbas wdA wn wPascal wi wl
    let ww := VerifiersB.intPolyLiftWord wDp (listGetWord wl wwPolyVec)
    VerifiersB.intPolyMulWord wDp wc ww
  else
    VerifiersB.intPolyConstWord wDp (Decision.encodeInt 0)

private def alg4ChainRowCheckWord (s : Word) : Word :=
  let wi := sndWord s
  let param := fst s
  let wDp := fst param
  let r1 := sndWord param
  let wn := fst r1
  let r2 := sndWord r1
  let wMpows := fst r2
  let r3 := sndWord r2
  let wCbas := fst r3
  let r4 := sndWord r3
  let wdA := fst r4
  let r5 := sndWord r4
  let wdV := fst r5
  let r6 := sndWord r5
  let wPascal := fst r6
  let r7 := sndWord r6
  let wpLift := fst r7
  let r8 := sndWord r7
  let wwPolyVec := fst r8
  let weqQuotsVec := sndWord r8
  let wqLift := VerifiersB.intPolyLiftWord wDp (listGetWord wi weqQuotsVec)
  let lhs := VerifiersB.intPolyMulWord wDp wpLift wqLift
  let termArg := pair wDp (pair wn (pair wMpows (pair wCbas (pair wdA (pair wdV (pair wPascal (pair wi wwPolyVec)))))))
  let rhs := VerifiersB.intPolySumListWord wDp (ofFnUnaryWithWord alg4ChainTermWord wn termArg)
  if lhs == rhs then [true] else []

private def alg4RootCheckWord (s : Word) : Word :=
  let wIdx := sndWord s
  let param := fst s
  let wn := fst param
  let p1 := sndWord param
  let wDst := fst p1
  let p2 := sndWord p1
  let w2n := fst p2
  let p3 := sndWord p2
  let wDp := fst p3
  let p4 := sndWord p3
  let wPhiF2n := fst p4
  let p5 := sndWord p4
  let wMpows := fst p5
  let p6 := sndWord p5
  let wPascal := fst p6
  let p7 := sndWord p6
  let wdA := fst p7
  let p8 := sndWord p7
  let wdV := fst p8
  let p9 := sndWord p8
  let wCbas := fst p9
  let p10 := sndWord p9
  let wmRoots := fst p10
  let wRootsVec := sndWord p10
  if !(unaryLtWord wIdx wmRoots).isEmpty then
    let ent := listGetWord wIdx wRootsVec
    let wp := fst ent
    let e1 := sndWord ent
    let wq := fst e1
    let e2 := sndWord e1
    let wa := fst e2
    let e3 := sndWord e2
    let wb := fst e3
    let e4 := sndWord e3
    let wW := fst e4
    let e5 := sndWord e4
    let wwPolyVec := fst e5
    let e6 := sndWord e5
    let wdPoly := fst e6
    let e7 := sndWord e6
    let wdW := fst e7
    let weqQuotsVec := sndWord e7
    let wIdx1 := true :: wIdx
    let cNext :=
      if !(unaryLtWord wIdx1 wn).isEmpty && !(unaryLtWord wIdx1 wmRoots).isEmpty then
        let entNext := listGetWord wIdx1 wRootsVec
        let waNext := fst (sndWord (sndWord entNext))
        ratLtWord wb waNext
      else [true]
    let cGe1 := ratLeWord (Decision.encodeRat 1) wa
    let cLt := ratLtWord wa wb
    let cMonic := VerifiersB.intPolyMonicWord wp
    let cDegPos := VerifiersB.intPolyDegUnaryWord wp
    let cFactor :=
      if VerifiersB.intPolyMulWord w2n (VerifiersB.intPolyLiftWord w2n wp) (VerifiersB.intPolyLiftWord w2n wq) == wPhiF2n
      then [true] else []
    let wDst1 := true :: wDst
    let cUniq := VerifiersB.intervalUniqueRootWord wDst (VerifiersB.intPolyLiftWord wDst1 wp) wa wb wW
    let cPos := VerifiersB.intervalPosOnWord wDst (VerifiersB.intPolyLiftWord wDst1 wdPoly) wa wb wdW
    let wpLift := VerifiersB.intPolyLiftWord wDp wp
    let chainParam := pair wDp (pair wn (pair wMpows (pair wCbas (pair wdA (pair wdV (pair wPascal (pair wpLift (pair wwPolyVec weqQuotsVec))))))))
    let cChain := VerifiersB.allTrueUnaryWord alg4ChainRowCheckWord wn chainParam
    if !(cNext.isEmpty) && !(cGe1.isEmpty) && !(cLt.isEmpty) && !(cMonic.isEmpty) &&
       !(cDegPos.isEmpty) && !(cFactor.isEmpty) && !(cUniq.isEmpty) && !(cPos.isEmpty) &&
       !(cChain.isEmpty)
    then [true] else []
  else [true]

/-- Word checker for Part (4) of `Prop68Cert.AlgValid`. -/
def checkAlg4Word (wn wDmax wM wPhiF w2 w3 : Word) : Word :=
  let wdA := fst w2
  let wdV := fst (sndWord w2)
  let wCbas := fst (sndWord (sndWord (sndWord w2)))
  let wmRoots := fst w3
  let wRootsVec := sndWord w3
  let wDst := wDmax ++ wDmax ++ VerifiersB.unaryMulWord wn wn ++ wn ++ [true, true]
  let w2n := wn ++ wn
  let wDp := wn ++ wDmax
  let wPhiF2n := VerifiersB.intPolyLiftWord w2n wPhiF
  let wMpows := VerifiersB.intMatPowsListWord wn wn wM
  let wPascal := VerifiersB.pascalRowWord wn
  let param := pair wn (pair wDst (pair w2n (pair wDp (pair wPhiF2n (pair wMpows (pair wPascal (pair wdA (pair wdV (pair wCbas (pair wmRoots wRootsVec))))))))))
  if !(VerifiersB.unaryLeWord wmRoots wn).isEmpty &&
     !(VerifiersB.allTrueUnaryWord alg4RootCheckWord wn param).isEmpty
  then [true] else []

/-! ### `TMPolyTime` proofs -/

private theorem polyTime_alg4ChainTerm (kit : PolyTimeKit) : TMPolyTime alg4ChainTermWord := by
  have hwl := kit.snd
  have harg := kit.fst
  have hwDp := kit.comp kit.fst harg
  have hr1 := kit.comp kit.snd harg
  have hwn := kit.comp kit.fst hr1
  have hr2 := kit.comp kit.snd hr1
  have hwMpows := kit.comp kit.fst hr2
  have hr3 := kit.comp kit.snd hr2
  have hwCbas := kit.comp kit.fst hr3
  have hr4 := kit.comp kit.snd hr3
  have hwdA := kit.comp kit.fst hr4
  have hr5 := kit.comp kit.snd hr4
  have hwdV := kit.comp kit.fst hr5
  have hr6 := kit.comp kit.snd hr5
  have hwPascal := kit.comp kit.fst hr6
  have hr7 := kit.comp kit.snd hr6
  have hwi := kit.comp kit.fst hr7
  have hwwPolyVec := kit.comp kit.snd hr7
  have hwc := VerifiersB.polyTime_certChainEntry kit hwDp hwn hwMpows hwCbas hwdA hwn hwPascal hwi hwl
  have hww := VerifiersB.polyTime_intPolyLift kit hwDp (polyTime_listGet kit hwl hwwPolyVec)
  have hthen := VerifiersB.polyTime_intPolyMul kit hwDp hwc hww
  have helse := VerifiersB.polyTime_intPolyConst kit hwDp (kit.const (Decision.encodeInt 0))
  exact kit.ite (polyTime_unaryLt kit hwl hwdV) hthen helse

private theorem polyTime_alg4ChainRowCheck (kit : PolyTimeKit) : TMPolyTime alg4ChainRowCheckWord := by
  have hwi := kit.snd
  have hparam := kit.fst
  have hwDp := kit.comp kit.fst hparam
  have hr1 := kit.comp kit.snd hparam
  have hwn := kit.comp kit.fst hr1
  have hr2 := kit.comp kit.snd hr1
  have hwMpows := kit.comp kit.fst hr2
  have hr3 := kit.comp kit.snd hr2
  have hwCbas := kit.comp kit.fst hr3
  have hr4 := kit.comp kit.snd hr3
  have hwdA := kit.comp kit.fst hr4
  have hr5 := kit.comp kit.snd hr4
  have hwdV := kit.comp kit.fst hr5
  have hr6 := kit.comp kit.snd hr5
  have hwPascal := kit.comp kit.fst hr6
  have hr7 := kit.comp kit.snd hr6
  have hwpLift := kit.comp kit.fst hr7
  have hr8 := kit.comp kit.snd hr7
  have hwwPolyVec := kit.comp kit.fst hr8
  have heqQuotsVec := kit.comp kit.snd hr8
  have hwqLift := VerifiersB.polyTime_intPolyLift kit hwDp (polyTime_listGet kit hwi heqQuotsVec)
  have hlhs := VerifiersB.polyTime_intPolyMul kit hwDp hwpLift hwqLift
  have htermArg := kit.pair_fun hwDp (kit.pair_fun hwn (kit.pair_fun hwMpows (kit.pair_fun hwCbas
    (kit.pair_fun hwdA (kit.pair_fun hwdV (kit.pair_fun hwPascal (kit.pair_fun hwi hwwPolyVec)))))))
  have hrhs := VerifiersB.polyTime_intPolySumList kit hwDp
    (polyTime_ofFnUnaryWith2 kit (polyTime_alg4ChainTerm kit) hwn htermArg)
  exact kit.wordEq hlhs hrhs

private theorem polyTime_alg4RootCheck (kit : PolyTimeKit) : TMPolyTime alg4RootCheckWord := by
  have hwIdx := kit.snd
  have hparam := kit.fst
  have hwn := kit.comp kit.fst hparam
  have hp1 := kit.comp kit.snd hparam
  have hwDst := kit.comp kit.fst hp1
  have hp2 := kit.comp kit.snd hp1
  have hw2n := kit.comp kit.fst hp2
  have hp3 := kit.comp kit.snd hp2
  have hwDp := kit.comp kit.fst hp3
  have hp4 := kit.comp kit.snd hp3
  have hwPhiF2n := kit.comp kit.fst hp4
  have hp5 := kit.comp kit.snd hp4
  have hwMpows := kit.comp kit.fst hp5
  have hp6 := kit.comp kit.snd hp5
  have hwPascal := kit.comp kit.fst hp6
  have hp7 := kit.comp kit.snd hp6
  have hwdA := kit.comp kit.fst hp7
  have hp8 := kit.comp kit.snd hp7
  have hwdV := kit.comp kit.fst hp8
  have hp9 := kit.comp kit.snd hp8
  have hwCbas := kit.comp kit.fst hp9
  have hp10 := kit.comp kit.snd hp9
  have hwmRoots := kit.comp kit.fst hp10
  have hwRootsVec := kit.comp kit.snd hp10
  have hent := polyTime_listGet kit hwIdx hwRootsVec
  have hwp := kit.comp kit.fst hent
  have he1 := kit.comp kit.snd hent
  have hwq := kit.comp kit.fst he1
  have he2 := kit.comp kit.snd he1
  have hwa := kit.comp kit.fst he2
  have he3 := kit.comp kit.snd he2
  have hwb := kit.comp kit.fst he3
  have he4 := kit.comp kit.snd he3
  have hwW := kit.comp kit.fst he4
  have he5 := kit.comp kit.snd he4
  have hwwPolyVec := kit.comp kit.fst he5
  have he6 := kit.comp kit.snd he5
  have hwdPoly := kit.comp kit.fst he6
  have he7 := kit.comp kit.snd he6
  have hwdW := kit.comp kit.fst he7
  have heqQuotsVec := kit.comp kit.snd he7
  have hwIdx1 := kit.comp (kit.cons true) hwIdx
  have hentNext := polyTime_listGet kit hwIdx1 hwRootsVec
  have hwaNext := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd hentNext))
  have hcNext := kit.ite
    (polyTime_and kit (polyTime_unaryLt kit hwIdx1 hwn) (polyTime_unaryLt kit hwIdx1 hwmRoots))
    (polyTime_ratLt kit hwb hwaNext) (kit.const [true])
  have hcGe1 := polyTime_ratLe kit (kit.const (Decision.encodeRat 1)) hwa
  have hcLt := polyTime_ratLt kit hwa hwb
  have hcMonic := VerifiersB.polyTime_intPolyMonic kit hwp
  have hcDegPos := VerifiersB.polyTime_intPolyDegUnary kit hwp
  have hcFactor := kit.wordEq
    (VerifiersB.polyTime_intPolyMul kit hw2n
      (VerifiersB.polyTime_intPolyLift kit hw2n hwp)
      (VerifiersB.polyTime_intPolyLift kit hw2n hwq))
    hwPhiF2n
  have hwDst1 := kit.comp (kit.cons true) hwDst
  have hcUniq := VerifiersB.polyTime_intervalUniqueRoot kit hwDst
    (VerifiersB.polyTime_intPolyLift kit hwDst1 hwp) hwa hwb hwW
  have hcPos := VerifiersB.polyTime_intervalPosOn kit hwDst
    (VerifiersB.polyTime_intPolyLift kit hwDst1 hwdPoly) hwa hwb hwdW
  have hwpLift := VerifiersB.polyTime_intPolyLift kit hwDp hwp
  have hchainParam := kit.pair_fun hwDp (kit.pair_fun hwn (kit.pair_fun hwMpows
    (kit.pair_fun hwCbas (kit.pair_fun hwdA (kit.pair_fun hwdV (kit.pair_fun hwPascal
      (kit.pair_fun hwpLift (kit.pair_fun hwwPolyVec heqQuotsVec))))))))
  have hcChain := VerifiersB.polyTime_allTrueUnary kit (polyTime_alg4ChainRowCheck kit) hwn hchainParam
  have hbody :=
    polyTime_and kit hcNext
      (polyTime_and kit hcGe1
        (polyTime_and kit hcLt
          (polyTime_and kit hcMonic
            (polyTime_and kit hcDegPos
              (polyTime_and kit hcFactor
                (polyTime_and kit hcUniq
                  (polyTime_and kit hcPos hcChain)))))))
  have hmain := kit.ite (polyTime_unaryLt kit hwIdx hwmRoots) hbody (kit.const [true])
  refine tmpoly_congr (fun s => ?_) hmain
  unfold alg4RootCheckWord
  dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

theorem polyTime_checkAlg4 (kit : PolyTimeKit)
    {fn fDmax fM fPhiF f2 f3 : Word → Word}
    (hn : TMPolyTime fn) (hDmax : TMPolyTime fDmax) (hM : TMPolyTime fM)
    (hPhiF : TMPolyTime fPhiF) (h2 : TMPolyTime f2) (h3 : TMPolyTime f3) :
    TMPolyTime (fun x => checkAlg4Word (fn x) (fDmax x) (fM x) (fPhiF x) (f2 x) (f3 x)) := by
  have hwdA := kit.comp kit.fst h2
  have hwdV := kit.comp kit.fst (kit.comp kit.snd h2)
  have hwCbas := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd h2)))
  have hwmRoots := kit.comp kit.fst h3
  have hwRootsVec := kit.comp kit.snd h3
  have hwDst := kit.append (kit.append (kit.append (kit.append hDmax hDmax)
    (VerifiersB.polyTime_unaryMul kit hn hn)) hn) (kit.const [true, true])
  have hw2n := kit.append hn hn
  have hwDp := kit.append hn hDmax
  have hwPhiF2n := VerifiersB.polyTime_intPolyLift kit hw2n hPhiF
  have hwMpows := VerifiersB.polyTime_intMatPowsList kit hn hn hM
  have hwPascal := VerifiersB.polyTime_pascalRow kit hn
  have hparam := kit.pair_fun hn (kit.pair_fun hwDst (kit.pair_fun hw2n (kit.pair_fun hwDp
    (kit.pair_fun hwPhiF2n (kit.pair_fun hwMpows (kit.pair_fun hwPascal
      (kit.pair_fun hwdA (kit.pair_fun hwdV (kit.pair_fun hwCbas (kit.pair_fun hwmRoots hwRootsVec))))))))))
  have hcond := polyTime_and kit (VerifiersB.polyTime_unaryLe kit hwmRoots hn)
    (VerifiersB.polyTime_allTrueUnary kit (polyTime_alg4RootCheck kit) hn hparam)
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold checkAlg4Word
  dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-! ### Correctness specification `checkAlg4Word_spec` -/

private lemma unary_add_unary (a b : ℕ) : unary a ++ unary b = unary (a + b) := by
  simp [unary, ← List.replicate_add]

private lemma natDegree_certChainMat_le {n : ℕ} (M_mat C_bas : Matrix (Fin n) (Fin n) ℤ)
    (d_A k : ℕ) (i l : Fin n) :
    (VerifiersB.certChainMat M_mat C_bas d_A k i l).natDegree ≤ k := by
  unfold VerifiersB.certChainMat
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun s hs => ?_
  have hs_le : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private lemma natDegree_sum_fin_le {n D : ℕ} (f : Fin n → ℤ[X])
    (hf : ∀ l : Fin n, (f l).natDegree ≤ D) :
    (∑ l : Fin n, f l).natDegree ≤ D := by
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  exact Finset.sup_le fun l _ => hf l

private lemma listGetWord_alg4Sub3 {n r D_max : ℕ} (C : VerifiersB.Prop68Cert n r) (idx : Fin n) :
    listGetWord (unary idx.val) (sndWord (alg4EncodeSub3 n r D_max C)) =
      pair (Decision.encodeIntPoly n (C.roots_p idx))
        (pair (Decision.encodeIntPoly n (C.roots_q idx))
          (pair (Decision.encodeRat (C.roots_a idx))
            (pair (Decision.encodeRat (C.roots_b idx))
              (pair (VerifiersB.encodeSturmData (alg4SturmDeg n D_max) (C.roots_W idx))
                (pair (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) (C.roots_w_poly idx))
                  (pair (Decision.encodeIntPoly D_max (C.roots_d_poly idx))
                    (pair (VerifiersB.encodeSturmData (alg4SturmDeg n D_max) (C.roots_d_W idx))
                      (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) (C.roots_eq_quots idx))))))))) := by
  unfold alg4EncodeSub3
  dsimp only
  rw [sndWord_pair]
  unfold AlgebraicOrbits.encodeFinVec
  rw [encodeList_eq_encodeList_id, listGetWord_encodeList idx.val _ (by simp [idx.isLt]),
    List.getElem_map, List.getElem_ofFn]

private lemma listGetWord_encodeFinVec {α : Type} (enc : α → Word) {n : ℕ}
    (v : Fin n → α) (i : Fin n) :
    listGetWord (unary i.val) (AlgebraicOrbits.encodeFinVec enc v) = enc (v i) := by
  unfold AlgebraicOrbits.encodeFinVec
  rw [encodeList_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [i.isLt]),
    List.getElem_map, List.getElem_ofFn]

theorem checkAlg4Word_spec {n r D_max : ℕ} (C : VerifiersB.Prop68Cert n r)
    (hPhiF : C.Φ_F.natDegree ≤ n)
    (hp_deg : ∀ idx : Fin n, idx.val < C.m_roots → (C.roots_p idx).natDegree ≤ n)
    (hq_deg : ∀ idx : Fin n, idx.val < C.m_roots → (C.roots_q idx).natDegree ≤ n)
    (hd_deg : ∀ idx : Fin n, idx.val < C.m_roots → (C.roots_d_poly idx).natDegree ≤ D_max)
    (hw_deg : ∀ idx : Fin n, idx.val < C.m_roots → ∀ l : Fin n, (C.roots_w_poly idx l).natDegree ≤ D_max)
    (heq_deg : ∀ idx : Fin n, idx.val < C.m_roots → ∀ i : Fin n, (C.roots_eq_quots idx i).natDegree ≤ D_max)
    (hW_deg : ∀ idx : Fin n, idx.val < C.m_roots → SturmDegBounded (alg4SturmDeg n D_max) (C.roots_W idx))
    (hdW_deg : ∀ idx : Fin n, idx.val < C.m_roots → SturmDegBounded (alg4SturmDeg n D_max) (C.roots_d_W idx)) :
    (!(checkAlg4Word (unary n) (unary D_max)
        (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat)
        (Decision.encodeIntPoly n C.Φ_F)
        (alg4EncodeSub2 n C)
        (alg4EncodeSub3 n r D_max C)).isEmpty) = true ↔
      AlgValid4 C := by
  classical
  let D_st := alg4SturmDeg n D_max
  unfold checkAlg4Word
  dsimp only
  have hwdA : fst (alg4EncodeSub2 n C) = unary C.d_A := by simp [alg4EncodeSub2]
  have hwdV : fst (sndWord (alg4EncodeSub2 n C)) = unary C.d_V := by simp [alg4EncodeSub2]
  have hwCbas : fst (sndWord (sndWord (sndWord (alg4EncodeSub2 n C)))) =
      AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_bas := by simp [alg4EncodeSub2]
  have hwmRoots : fst (alg4EncodeSub3 n r D_max C) = unary C.m_roots := by simp [alg4EncodeSub3]
  have hwDst : unary D_max ++ unary D_max ++ VerifiersB.unaryMulWord (unary n) (unary n) ++ unary n ++ [true, true] =
      unary D_st := by
    rw [VerifiersB.unaryMulWord_unary, unary_add_unary, unary_add_unary, unary_add_unary,
      show ([true, true] : Word) = unary 2 from rfl, unary_add_unary]
    congr 1
    unfold D_st alg4SturmDeg
    omega
  have hw2n : unary n ++ unary n = unary (2 * n) := by
    rw [unary_add_unary, show n + n = 2 * n by omega]
  have hwDp : unary n ++ unary D_max = unary (n + D_max) := unary_add_unary _ _
  rw [hwdA, hwdV, hwCbas, hwmRoots, hwDst, hw2n, hwDp,
    VerifiersB.intPolyLiftWord_encodeIntPoly C.Φ_F hPhiF,
    not_isEmpty_ite_bool, Bool.and_eq_true, VerifiersB.unaryLeWord_eq,
    length_unary, length_unary, not_isEmpty_boolWord, decide_eq_true_eq,
    VerifiersB.allTrueUnaryWord_spec]
  refine and_congr_right fun _ => forall_congr' fun idx => ?_
  unfold alg4RootCheckWord
  dsimp only
  simp only [fst_pair, sndWord_pair]
  rw [unaryLtWord_eq, length_unary, length_unary, not_isEmpty_boolWord]
  by_cases hidx : idx.val < C.m_roots
  · rw [if_pos (decide_eq_true hidx)]
    simp only [hidx, true_implies, listGetWord_alg4Sub3, fst_pair, sndWord_pair]
    have hp_idx := hp_deg idx hidx
    have hq_idx := hq_deg idx hidx
    have hd_idx := hd_deg idx hidx
    have hw_idx := hw_deg idx hidx
    have heq_idx := heq_deg idx hidx
    have hW_idx := hW_deg idx hidx
    have hdW_idx := hdW_deg idx hidx
    have hDst_n : n ≤ D_st + 1 := by unfold D_st alg4SturmDeg; nlinarith
    have hDst_D : D_max ≤ D_st + 1 := by unfold D_st alg4SturmDeg; omega
    have h2n_n : n ≤ 2 * n := by omega
    have hcNext :
        (!(if (!(unaryLtWord (true :: unary idx.val) (unary n)).isEmpty) = true ∧
              (!(unaryLtWord (true :: unary idx.val) (unary C.m_roots)).isEmpty) = true then
            ratLtWord (Decision.encodeRat (C.roots_b idx))
              (fst (sndWord (sndWord (listGetWord (true :: unary idx.val) (sndWord (alg4EncodeSub3 n r D_max C))))))
          else [true]).isEmpty) = true ↔
          (∀ hnxt : idx.val + 1 < n, idx.val + 1 < C.m_roots →
            C.roots_b idx < C.roots_a ⟨idx.val + 1, hnxt⟩) := by
      have hu1 : (true :: unary idx.val) = unary (idx.val + 1) := rfl
      rw [hu1, unaryLtWord_eq, unaryLtWord_eq, length_unary, length_unary, length_unary,
        not_isEmpty_boolWord, not_isEmpty_boolWord]
      by_cases hn1 : idx.val + 1 < n
      · by_cases hm1 : idx.val + 1 < C.m_roots
        · rw [decide_eq_true hn1, decide_eq_true hm1, if_pos ⟨rfl, rfl⟩]
          let idxNext : Fin n := ⟨idx.val + 1, hn1⟩
          rw [show (unary (idx.val + 1)) = unary idxNext.val from rfl, listGetWord_alg4Sub3,
            sndWord_pair, sndWord_pair, fst_pair, ratLtWord_encodeRat, not_isEmpty_boolWord,
            decide_eq_true_eq]
          constructor
          · intro h _ _; exact h
          · intro h; exact h hn1 hm1
        · simp [hn1, hm1]
      · simp [hn1]
    have hcGe1 : (!(ratLeWord (Decision.encodeRat 1) (Decision.encodeRat (C.roots_a idx))).isEmpty) = true ↔
        1 ≤ C.roots_a idx := by
      rw [ratLeWord_encodeRat, not_isEmpty_boolWord, decide_eq_true_eq]
    have hcLt : (!(ratLtWord (Decision.encodeRat (C.roots_a idx)) (Decision.encodeRat (C.roots_b idx))).isEmpty) = true ↔
        C.roots_a idx < C.roots_b idx := by
      rw [ratLtWord_encodeRat, not_isEmpty_boolWord, decide_eq_true_eq]
    have hcMonic : (!(VerifiersB.intPolyMonicWord (Decision.encodeIntPoly n (C.roots_p idx))).isEmpty) = true ↔
        (C.roots_p idx).Monic :=
      VerifiersB.intPolyMonicWord_encodeIntPoly (C.roots_p idx) hp_idx
    have hcDegPos : (!(VerifiersB.intPolyDegUnaryWord (Decision.encodeIntPoly n (C.roots_p idx))).isEmpty) = true ↔
        0 < (C.roots_p idx).natDegree := by
      rw [VerifiersB.intPolyDegUnaryWord_encodeIntPoly (C.roots_p idx) hp_idx]
      cases (C.roots_p idx).natDegree <;> simp [unary]
    have hcFactor :
        (!(if VerifiersB.intPolyMulWord (unary (2 * n))
              (VerifiersB.intPolyLiftWord (unary (2 * n)) (Decision.encodeIntPoly n (C.roots_p idx)))
              (VerifiersB.intPolyLiftWord (unary (2 * n)) (Decision.encodeIntPoly n (C.roots_q idx))) ==
            Decision.encodeIntPoly (2 * n) C.Φ_F then [true] else []).isEmpty) = true ↔
          C.roots_p idx * C.roots_q idx = C.Φ_F := by
      have hmul_deg : (C.roots_p idx * C.roots_q idx).natDegree ≤ 2 * n :=
        (Polynomial.natDegree_mul_le).trans (by omega)
      rw [VerifiersB.intPolyLiftWord_encodeIntPoly (C.roots_p idx) hp_idx,
        VerifiersB.intPolyLiftWord_encodeIntPoly (C.roots_q idx) hq_idx,
        VerifiersB.intPolyMulWord_encodeIntPoly hmul_deg (hp_idx.trans h2n_n) (hq_idx.trans h2n_n),
        not_isEmpty_ite_bool, beq_iff_eq]
      exact ⟨fun h => VerifiersB.encodeIntPoly_injective_le hmul_deg (hPhiF.trans h2n_n) h,
        fun h => by rw [h]⟩
    have hcUniq :
        (!(VerifiersB.intervalUniqueRootWord (unary D_st)
            (VerifiersB.intPolyLiftWord (true :: unary D_st) (Decision.encodeIntPoly n (C.roots_p idx)))
            (Decision.encodeRat (C.roots_a idx)) (Decision.encodeRat (C.roots_b idx))
            (VerifiersB.encodeSturmData D_st (C.roots_W idx))).isEmpty) = true ↔
          VerifiersB.IntervalUniqueRoot (C.roots_p idx) (C.roots_a idx) (C.roots_b idx) (C.roots_W idx) := by
      rw [show (true :: unary D_st) = unary (D_st + 1) from rfl,
        VerifiersB.intPolyLiftWord_encodeIntPoly (C.roots_p idx) hp_idx]
      exact VerifiersB.intervalUniqueRootWord_spec (C.roots_p idx) (C.roots_a idx) (C.roots_b idx)
        (C.roots_W idx) (hp_idx.trans hDst_n) hW_idx.1 hW_idx.2.1 hW_idx.2.2.1 hW_idx.2.2.2.1
        hW_idx.2.2.2.2.1 hW_idx.2.2.2.2.2
    have hcPos :
        (!(VerifiersB.intervalPosOnWord (unary D_st)
            (VerifiersB.intPolyLiftWord (true :: unary D_st) (Decision.encodeIntPoly D_max (C.roots_d_poly idx)))
            (Decision.encodeRat (C.roots_a idx)) (Decision.encodeRat (C.roots_b idx))
            (VerifiersB.encodeSturmData D_st (C.roots_d_W idx))).isEmpty) = true ↔
          VerifiersB.IntervalPosOn (C.roots_d_poly idx) (C.roots_a idx) (C.roots_b idx) (C.roots_d_W idx) := by
      rw [show (true :: unary D_st) = unary (D_st + 1) from rfl,
        VerifiersB.intPolyLiftWord_encodeIntPoly (C.roots_d_poly idx) hd_idx]
      exact VerifiersB.intervalPosOnWord_spec (C.roots_d_poly idx) (C.roots_a idx) (C.roots_b idx)
        (C.roots_d_W idx) (hd_idx.trans hDst_D) hdW_idx.1 hdW_idx.2.1 hdW_idx.2.2.1 hdW_idx.2.2.2.1
        hdW_idx.2.2.2.2.1 hdW_idx.2.2.2.2.2
    have hcChain :
        (!(VerifiersB.allTrueUnaryWord alg4ChainRowCheckWord (unary n)
            (pair (unary (n + D_max))
              (pair (unary n)
                (pair (VerifiersB.intMatPowsListWord (unary n) (unary n) (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat))
                  (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_bas)
                    (pair (unary C.d_A)
                      (pair (unary C.d_V)
                        (pair (VerifiersB.pascalRowWord (unary n))
                          (pair (VerifiersB.intPolyLiftWord (unary (n + D_max)) (Decision.encodeIntPoly n (C.roots_p idx)))
                            (pair (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) (C.roots_w_poly idx))
                              (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) (C.roots_eq_quots idx)))))))))))).isEmpty) = true ↔
          (∀ i : Fin n,
            (C.roots_p idx) * (C.roots_eq_quots idx i) =
              ∑ l : Fin n, if l.val < C.d_V then
                VerifiersB.certChainMat C.M_mat C.C_bas C.d_A n i l * C.roots_w_poly idx l
              else 0) := by
      rw [VerifiersB.intPolyLiftWord_encodeIntPoly (C.roots_p idx) hp_idx,
        VerifiersB.allTrueUnaryWord_spec]
      refine forall_congr' fun i => ?_
      unfold alg4ChainRowCheckWord
      dsimp only
      simp only [fst_pair, sndWord_pair]
      rw [listGetWord_encodeFinVec,
        VerifiersB.intPolyLiftWord_encodeIntPoly (C.roots_eq_quots idx i) (heq_idx i)]
      have hlhs_deg : (C.roots_p idx * C.roots_eq_quots idx i).natDegree ≤ n + D_max :=
        (Polynomial.natDegree_mul_le).trans (add_le_add hp_idx (heq_idx i))
      rw [VerifiersB.intPolyMulWord_encodeIntPoly hlhs_deg (hp_idx.trans (by omega))
        ((heq_idx i).trans (by omega))]
      have hrhs_terms :
          ofFnUnaryWithWord alg4ChainTermWord (unary n)
            (pair (unary (n + D_max))
              (pair (unary n)
                (pair (VerifiersB.intMatPowsListWord (unary n) (unary n) (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat))
                  (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_bas)
                    (pair (unary C.d_A)
                      (pair (unary C.d_V)
                        (pair (VerifiersB.pascalRowWord (unary n))
                          (pair (unary i.val)
                            (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) (C.roots_w_poly idx)))))))))) =
            encodeList (Decision.encodeIntPoly (n + D_max))
              (List.ofFn fun l : Fin n =>
                if l.val < C.d_V then
                  VerifiersB.certChainMat C.M_mat C.C_bas C.d_A n i l * C.roots_w_poly idx l
                else 0) := by
        rw [ofFnUnaryWithWord_eq]
        conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
        apply congrArg (encodeList id)
        apply List.map_congr_left
        intro l _
        unfold alg4ChainTermWord
        dsimp only
        simp only [fst_pair, sndWord_pair, Function.comp_apply, unaryLtWord_eq, length_unary,
          not_isEmpty_boolWord, decide_eq_true_eq]
        by_cases hl : l.val < C.d_V
        · rw [if_pos hl, if_pos hl, listGetWord_encodeFinVec,
            VerifiersB.certChainEntryWord_spec C.M_mat C.C_bas C.d_A n (by omega) i l,
            VerifiersB.intPolyLiftWord_encodeIntPoly (C.roots_w_poly idx l) (hw_idx l)]
          have hc_deg : (VerifiersB.certChainMat C.M_mat C.C_bas C.d_A n i l).natDegree ≤ n + D_max :=
            (natDegree_certChainMat_le C.M_mat C.C_bas C.d_A n i l).trans (by omega)
          have hprod_deg : (VerifiersB.certChainMat C.M_mat C.C_bas C.d_A n i l * C.roots_w_poly idx l).natDegree ≤
              n + D_max :=
            (Polynomial.natDegree_mul_le).trans
              (add_le_add (natDegree_certChainMat_le C.M_mat C.C_bas C.d_A n i l) (hw_idx l))
          exact VerifiersB.intPolyMulWord_encodeIntPoly hprod_deg hc_deg ((hw_idx l).trans (by omega))
        · rw [if_neg hl, if_neg hl, VerifiersB.intPolyConstWord_encodeInt]
          simp
      rw [hrhs_terms, VerifiersB.intPolySumListWord_encodeList, List.sum_ofFn,
        not_isEmpty_ite_bool, beq_iff_eq]
      have hrhs_deg :
          (∑ l : Fin n, if l.val < C.d_V then
            VerifiersB.certChainMat C.M_mat C.C_bas C.d_A n i l * C.roots_w_poly idx l
          else 0).natDegree ≤ n + D_max := by
        refine natDegree_sum_fin_le _ fun l => ?_
        split_ifs
        · exact (Polynomial.natDegree_mul_le).trans
            (add_le_add (natDegree_certChainMat_le C.M_mat C.C_bas C.d_A n i l) (hw_idx l))
        · simp
      exact ⟨fun h => VerifiersB.encodeIntPoly_injective_le hlhs_deg hrhs_deg h,
        fun h => by rw [h]⟩
    rw [not_isEmpty_ite_bool]
    simp only [Bool.and_eq_true]
    rw [hcNext, hcGe1, hcLt, hcMonic, hcDegPos, hcFactor, hcUniq, hcPos, hcChain]
    exact ⟨fun ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ =>
        ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩,
      fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ =>
        ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩⟩
  · rw [if_neg (by simp [hidx])]
    simp [hidx]

end SLC.Unconditional.P65Alg4
end
