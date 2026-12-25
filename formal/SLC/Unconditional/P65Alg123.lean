import SLC.Unconditional.VerifiersPSPACEFinal5d

/-! # Unconditional `PSPACE` Verifiers: Algebraic Parts (1), (2), and (3) (`P65Alg123`)

Polynomial-time word verifier `checkAlg123Word` for Parts (1), (2), and (3) of
`VerifiersB.Prop68Cert.AlgValid`, together with `TMPolyTime` and exact correctness specs.
-/

noncomputable section

namespace SLC.Unconditional.P65Alg123

open Matrix Polynomial Finset Arith
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Unconditional.VerifiersB

/-! ## Section 1: `AlgValid123` and Canonical Sub-Encodings -/

/-- Exact conjunction of Parts (1), (2), and (3) of `VerifiersB.Prop68Cert.AlgValid`. -/
def AlgValid123 {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r) : Prop :=
  let M_hom := matHom C.M_mat
  -- (1) Loose row witnesses
  (∀ j : Fin r, C.tightMask j = false →
    Labels.FitsVec (Labels.tightWidth n (Labels.inputBits P) (Labels.matrixWidth P)) (C.v_loose j) ∧
    Labels.Cone P M_hom (C.v_loose j) ∧
    Labels.J P M_hom j (C.v_loose j) ≠ 0) ∧
  -- (2) Cyclotomic/non-cyclotomic factorization of `charpoly C.M_mat`
  C.Φ_A.Monic ∧ C.Φ_F.Monic ∧
  C.Φ_A.natDegree + C.Φ_F.natDegree = n ∧
  C.Φ_A * C.Φ_F = C.M_mat.charpoly ∧
  C.Φ_F.coeff 0 ≠ 0 ∧
  ∏ i : Fin n, C.cycFacs i = C.Φ_A ∧
  (∀ i : Fin n, (C.cycFacs i).Monic ∧
    (if C.cycDegs i = 0 then C.cycFacs i * C.cycQuots i = Polynomial.X
     else 1 ≤ C.cycDegs i ∧ C.cycDegs i ≤ max 1 (2 * n ^ 2) ∧
       C.cycFacs i * C.cycQuots i = Polynomial.X ^ (C.cycDegs i) - 1)) ∧
  0 < C.c_AF ∧ C.Φ_A * C.U_AF + C.Φ_F * C.V_AF = Polynomial.C (C.c_AF : ℤ) ∧
  (∀ m_i : Fin (max 1 (2 * n ^ 2)), 0 < C.c_cyc m_i ∧
    C.U_cyc m_i * C.Φ_F + C.V_cyc m_i * (Polynomial.X ^ (m_i.val + 1) - 1) =
      Polynomial.C (C.c_cyc m_i : ℤ)) ∧
  -- (3) Adapted basis `C_bas * C_inv = c_C • 1` for `subspaceA ⊕ V ⊕ Q_mod`
  C.d_A + C.d_V + C.k_F = n ∧
  0 < C.c_C ∧
  C.C_bas * C.C_inv = (C.c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
  (∀ k : Fin n, k.val < C.d_A →
    intPolyEvalMatVec C.M_mat C.Φ_A (fun i => C.C_bas i k) = 0) ∧
  (∀ k : Fin n, C.d_A ≤ k.val →
    intPolyEvalMatVec C.M_mat C.Φ_F (fun i => C.C_bas i k) = 0) ∧
  (∀ i j : Fin n, C.d_A ≤ j.val → j.val < C.d_A + C.d_V →
    (i.val < C.d_A ∨ C.d_A + C.d_V ≤ i.val) →
    (C.C_inv * C.M_mat * C.C_bas) i j = 0)

/-- Canonical sub-word encoding for Parts (1) and (2) of `Prop68Cert`. -/
def alg123EncodeSub1 (n r : ℕ) (C : VerifiersB.Prop68Cert n r) : Word :=
  pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat)
    (pair (AlgebraicOrbits.encodeFinVec Arith.boolWord C.tightMask)
      (pair (AlgebraicOrbits.encodeFinVec (AlgebraicOrbits.encodeFinVec Decision.encodeInt) C.v_loose)
        (pair (Decision.encodeIntPoly n C.Φ_A)
          (pair (Decision.encodeIntPoly n C.Φ_F)
            (pair (AlgebraicOrbits.encodeFinVec unary C.cycDegs)
              (pair (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly n) C.cycFacs)
                (pair (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly (max 1 (2 * n ^ 2))) C.cycQuots)
                  (pair (pair (Decision.encodeIntPoly n C.U_AF) (pair (Decision.encodeIntPoly n C.V_AF) (Decision.encodeNat C.c_AF)))
                    (AlgebraicOrbits.encodeFinVec (fun m_i : Fin (max 1 (2 * n ^ 2)) =>
                      pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (C.U_cyc m_i))
                        (pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (C.V_cyc m_i))
                          (Decision.encodeNat (C.c_cyc m_i)))) (fun m_i => m_i))))))))))

/-- Canonical sub-word encoding for Part (3) of `Prop68Cert`. -/
def alg123EncodeSub2 (n r : ℕ) (C : VerifiersB.Prop68Cert n r) : Word :=
  pair (unary C.d_A)
    (pair (unary C.d_V)
      (pair (unary C.k_F)
        (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_bas)
          (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_inv)
            (Decision.encodeNat C.c_C)))))

/-! ## Section 2: Small Word Helpers & Injectivity Lemmas -/

private lemma unary_add_unary (a b : ℕ) : unary a ++ unary b = unary (a + b) := by
  simp [unary, ← List.replicate_add]

private lemma encodeFinMatrix_int_injective {a b : ℕ} {A B : Matrix (Fin a) (Fin b) ℤ}
    (h : AlgebraicOrbits.encodeFinMatrix Decision.encodeInt A =
      AlgebraicOrbits.encodeFinMatrix Decision.encodeInt B) : A = B := by
  have h1 := congrArg (AlgebraicOrbits.decodeFinMatrix Decision.decodeInt a b) h
  rw [AlgebraicOrbits.decodeFinMatrix_encodeFinMatrix Decision.decodeInt_encodeInt,
    AlgebraicOrbits.decodeFinMatrix_encodeFinMatrix Decision.decodeInt_encodeInt] at h1
  exact Option.some.inj h1

private lemma encodeFinVec_int_injective {a : ℕ} {u v : Fin a → ℤ}
    (h : AlgebraicOrbits.encodeFinVec Decision.encodeInt u =
      AlgebraicOrbits.encodeFinVec Decision.encodeInt v) : u = v := by
  have h1 := congrArg (AlgebraicOrbits.decodeFinVec Decision.decodeInt a) h
  rw [AlgebraicOrbits.decodeFinVec_encodeFinVec Decision.decodeInt_encodeInt,
    AlgebraicOrbits.decodeFinVec_encodeFinVec Decision.decodeInt_encodeInt] at h1
  exact Option.some.inj h1

private lemma list_prod_ofFn {α : Type*} [CommMonoid α] :
    ∀ (m : ℕ) (f : Fin m → α), (List.ofFn f).prod = ∏ i : Fin m, f i
  | 0, _ => by simp
  | m + 1, f => by
    rw [List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, list_prod_ofFn m]

private lemma natDegree_prod_take_le {n : ℕ} (f : Fin n → ℤ[X])
    (hf : ∀ i, (f i).natDegree ≤ n) (k : ℕ) :
    ((List.ofFn f).take k).prod.natDegree ≤ k * n := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < n
    · rw [List.take_succ_eq_append_getElem (by simp [hk]), List.prod_append, List.prod_cons,
        List.prod_nil, mul_one, List.getElem_ofFn]
      refine (Polynomial.natDegree_mul_le).trans ?_
      have h2 := hf ⟨k, hk⟩
      nlinarith
    · have hge : (List.ofFn f).length ≤ k := by simp; omega
      rw [List.take_of_length_le (hge.trans (Nat.le_succ k))]
      rw [List.take_of_length_le hge] at ih
      exact ih.trans (Nat.mul_le_mul_right n (Nat.le_succ k))

private lemma listGet_encodeFinVec {α : Type} (enc : α → Word) {a : ℕ}
    (v : Fin a → α) (i : Fin a) :
    listGetWord (unary i.val) (AlgebraicOrbits.encodeFinVec enc v) = enc (v i) := by
  unfold AlgebraicOrbits.encodeFinVec
  rw [encodeList_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [i.isLt]),
    List.getElem_map, List.getElem_ofFn]

private lemma listGet_encodeFinMatrix {α : Type} (enc : α → Word) {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) α) (i : Fin a) (j : Fin b) :
    listGetWord (unary j.val) (listGetWord (unary i.val) (AlgebraicOrbits.encodeFinMatrix enc M)) =
      enc (M i j) := by
  unfold AlgebraicOrbits.encodeFinMatrix
  rw [encodeList_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [i.isLt]),
    List.getElem_map, List.getElem_ofFn,
    encodeList_eq_encodeList_id, listGetWord_encodeList j.val _ (by simp [j.isLt]),
    List.getElem_map, List.getElem_ofFn]

/-- Unary `max 1 (2 * n ^ 2)` from `wn = unary n`. -/
def unaryMax1TwoSqWord (wn : Word) : Word :=
  let wn2 := unaryMulWord wn wn
  let w2n2 := wn2 ++ wn2
  if w2n2.isEmpty then [true] else w2n2

theorem unaryMax1TwoSqWord_unary (n : ℕ) :
    unaryMax1TwoSqWord (unary n) = unary (max 1 (2 * n ^ 2)) := by
  unfold unaryMax1TwoSqWord
  dsimp only
  rw [unaryMulWord_unary, unary_add_unary]
  have hsq : n * n + n * n = 2 * n ^ 2 := by ring
  rw [hsq]
  cases hn : 2 * n ^ 2 with
  | zero =>
    have h0 : n = 0 := by nlinarith
    subst h0
    simp [unary]
  | succ m =>
    have hne : (unary (m + 1)).isEmpty = false := rfl
    rw [if_neg (by simp [hne])]
    simp [Nat.max_eq_right (Nat.succ_pos m)]

theorem polyTime_unaryMax1TwoSq (kit : PolyTimeKit) {fn : Word → Word} (hn : TMPolyTime fn) :
    TMPolyTime (fun x => unaryMax1TwoSqWord (fn x)) := by
  have wn2 := polyTime_unaryMul kit hn hn
  have w2n2 := kit.append wn2 wn2
  refine tmpoly_congr (fun x => ?_) (kit.ite (kit.comp kit.isEmpty w2n2) (kit.const [true]) w2n2)
  unfold unaryMax1TwoSqWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

/-- Encode `Polynomial.X` as `Decision.encodeIntPoly D_p Polynomial.X` (`1 ≤ D_p`). -/
def intPolyXWord (wDp : Word) : Word :=
  ofFnUnaryWord (fun wk => if wk == [true] then encodeInt 1 else encodeInt 0) (true :: wDp)

theorem intPolyXWord_unary {D_p : ℕ} (_hD : 1 ≤ D_p) :
    intPolyXWord (unary D_p) = Decision.encodeIntPoly D_p Polynomial.X := by
  unfold intPolyXWord ofFnUnaryWord Decision.encodeIntPoly
  rw [show true :: unary D_p = unary (D_p + 1) from rfl, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro k _
  simp only [sndWord_pair, Function.comp_apply, Polynomial.coeff_X]
  by_cases hk : k.val = 1
  · rw [if_pos (by simp [hk, unary]), if_pos hk]
  · have hbeq : (unary k.val == [true]) = false :=
      beq_eq_false_iff_ne.mpr fun h => hk (unary_injective (show unary k.val = unary 1 from h))
    simp [hbeq, hk]

theorem polyTime_intPolyX (kit : PolyTimeKit) {fDp : Word → Word} (hDp : TMPolyTime fDp) :
    TMPolyTime (fun x => intPolyXWord (fDp x)) := by
  have hElem : TMPolyTime (fun wk => if wk == [true] then encodeInt 1 else encodeInt 0) := by
    refine tmpoly_congr (fun wk => ?_) (kit.ite (kit.wordEq kit.id (kit.const [true]))
      (kit.const (encodeInt 1)) (kit.const (encodeInt 0)))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  exact polyTime_ofFnUnary kit hElem (kit.comp (kit.cons true) hDp)

/-- Extract column `k` of an `n × n` integer matrix as `encodeFinVec encodeInt`. -/
def intMatColWord (wn wk wM : Word) : Word :=
  ofFnUnaryWithWord
    (fun s => listGetWord (fst (fst s)) (listGetWord (sndWord s) (sndWord (fst s))))
    wn (pair wk wM)

theorem intMatColWord_encodeFinMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) :
    intMatColWord (unary n) (unary k.val) (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt M) =
      AlgebraicOrbits.encodeFinVec Decision.encodeInt (fun i => M i k) := by
  unfold intMatColWord
  rw [ofFnUnaryWithWord_eq]
  conv_rhs =>
    unfold AlgebraicOrbits.encodeFinVec
    rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro i _
  simp only [fst_pair, sndWord_pair, Function.comp_apply]
  exact listGet_encodeFinMatrix Decision.encodeInt M i k

theorem polyTime_intMatCol (kit : PolyTimeKit) {fn fk fM : Word → Word}
    (hn : TMPolyTime fn) (hk : TMPolyTime fk) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => intMatColWord (fn x) (fk x) (fM x)) :=
  polyTime_ofFnUnaryWith2 kit
    (polyTime_listGet kit (kit.comp kit.fst kit.fst)
      (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
    hn (kit.pair_fun hk hM)

/-! ## Section 3: Part (1) — Loose Row Witnesses -/

private def checkAlg1StepWord (s : Word) : Word :=
  let wj := sndWord s
  let ps := fst s
  let wn := fst ps
  let wr := fst (sndWord ps)
  let wG := fst (sndWord (sndWord ps))
  let w2Pow := fst (sndWord (sndWord (sndWord ps)))
  let wMask := fst (sndWord (sndWord (sndWord (sndWord ps))))
  let wVLoose := sndWord (sndWord (sndWord (sndWord (sndWord ps))))
  if !(listGetWord wj wMask).isEmpty then [true]
  else
    let wvj := listGetWord wj wVLoose
    if !(labelsFitsVecWord2 wn w2Pow wvj).isEmpty &&
       !(labelsConeWord wn wr wG wvj).isEmpty &&
       (intEqWord (labelsJWord wn wG wj wvj) (encodeInt 0)).isEmpty
    then [true] else []

/-- Word checker for Part (1) of `AlgValid123`. -/
def checkAlg1Word (wp wM wMask wVLoose : Word) : Word :=
  let wn := fst3 wp
  let wr := snd3 wp
  let wG := certGuardMatWord wp wM
  let w2Pow := intOfNatWord (twoPowNatWord (tightWidthWord wp))
  allTrueUnaryWord checkAlg1StepWord wr
    (pair wn (pair wr (pair wG (pair w2Pow (pair wMask wVLoose)))))

private theorem polyTime_checkAlg1Step (kit : PolyTimeKit) : TMPolyTime checkAlg1StepWord := by
  have wj := kit.snd
  have ps := kit.fst
  have wn := kit.comp kit.fst ps
  have wr := kit.comp kit.fst (kit.comp kit.snd ps)
  have wG := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd ps))
  have w2Pow := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd ps)))
  have wMask := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd ps))))
  have wVLoose := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd ps))))
  have hmask := polyTime_listGet kit wj wMask
  have hwvj := polyTime_listGet kit wj wVLoose
  have hfits := polyTime_labelsFitsVec2 kit wn w2Pow hwvj
  have hcone := polyTime_labelsCone kit wn wr wG hwvj
  have hjne := kit.comp kit.isEmpty (polyTime_intEq kit (polyTime_labelsJ kit wn wG wj hwvj) (kit.const (encodeInt 0)))
  have hbody := polyTime_and kit (polyTime_and kit hfits hcone) hjne
  refine tmpoly_congr (fun s => ?_) (kit.ite hmask (kit.const [true]) hbody)
  unfold checkAlg1StepWord
  dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

theorem polyTime_checkAlg1 (kit : PolyTimeKit) {fp fM fMask fVLoose : Word → Word}
    (hp : TMPolyTime fp) (hM : TMPolyTime fM) (hMask : TMPolyTime fMask) (hVL : TMPolyTime fVLoose) :
    TMPolyTime (fun x => checkAlg1Word (fp x) (fM x) (fMask x) (fVLoose x)) := by
  have wn := polyTime_fst3 kit hp
  have wr := polyTime_snd3 kit hp
  have wG := polyTime_certGuardMat kit hp hM
  have w2Pow := polyTime_intOfNat kit (polyTime_twoPowNat kit (polyTime_tightWidth kit hp))
  exact polyTime_allTrueUnary kit (polyTime_checkAlg1Step kit) wr
    (kit.pair_fun wn (kit.pair_fun wr (kit.pair_fun wG (kit.pair_fun w2Pow (kit.pair_fun hMask hVL)))))

theorem checkAlg1Word_spec {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r) :
    (!(checkAlg1Word (Decision.encodePackedRows ⟨n, r, P⟩)
      (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat)
      (AlgebraicOrbits.encodeFinVec Arith.boolWord C.tightMask)
      (AlgebraicOrbits.encodeFinVec (AlgebraicOrbits.encodeFinVec Decision.encodeInt) C.v_loose)).isEmpty) = true ↔
      (∀ j : Fin r, C.tightMask j = false →
        Labels.FitsVec (Labels.tightWidth n (Labels.inputBits P) (Labels.matrixWidth P)) (C.v_loose j) ∧
        Labels.Cone P (matHom C.M_mat) (C.v_loose j) ∧
        Labels.J P (matHom C.M_mat) j (C.v_loose j) ≠ 0) := by
  unfold checkAlg1Word
  dsimp only
  have hn : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by simp [Decision.encodePackedRows]
  have hr : snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r := by simp [Decision.encodePackedRows]
  rw [hn, hr, certGuardMatWord_encode, tightWidthWord_encodePackedRows,
    twoPowNatWord_unary, intOfNatWord_encodeNat, allTrueUnaryWord_spec]
  refine forall_congr' fun j => ?_
  unfold checkAlg1StepWord
  simp only [fst_pair, sndWord_pair]
  have hmask : listGetWord (unary j.val) (AlgebraicOrbits.encodeFinVec Arith.boolWord C.tightMask) =
      Arith.boolWord (C.tightMask j) := listGet_encodeFinVec Arith.boolWord C.tightMask j
  have hv : listGetWord (unary j.val)
      (AlgebraicOrbits.encodeFinVec (AlgebraicOrbits.encodeFinVec Decision.encodeInt) C.v_loose) =
      AlgebraicOrbits.encodeFinVec Decision.encodeInt (C.v_loose j) :=
    listGet_encodeFinVec (AlgebraicOrbits.encodeFinVec Decision.encodeInt) C.v_loose j
  rw [hmask, Arith.not_isEmpty_boolWord]
  cases hmj : C.tightMask j
  · simp only [Bool.false_eq_true, ↓reduceIte, hv]
    have hG_eq : AlgebraicOrbits.encodeFinMatrix Decision.encodeInt (Matrix.of (certGuardRow P C.M_mat)) =
        AlgebraicOrbits.encodeFinMatrix Decision.encodeInt (certGuardRow P C.M_mat) := rfl
    rw [hG_eq, not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true]
    have hfits : (!(labelsFitsVecWord2 (unary n)
        (encodeInt ((2 ^ Labels.tightWidth n (Labels.inputBits P) (Labels.matrixWidth P) : ℕ) : ℤ))
        (AlgebraicOrbits.encodeFinVec Decision.encodeInt (C.v_loose j))).isEmpty) = true ↔
        Labels.FitsVec (Labels.tightWidth n (Labels.inputBits P) (Labels.matrixWidth P)) (C.v_loose j) := by
      rw [labelsFitsVecWord2_spec]
      refine forall_congr' fun i => ?_
      simp [Labels.Small]
    have hcone : (!(labelsConeWord (unary n) (unary r)
        (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt (certGuardRow P C.M_mat))
        (AlgebraicOrbits.encodeFinVec Decision.encodeInt (C.v_loose j))).isEmpty) = true ↔
        Labels.Cone P (matHom C.M_mat) (C.v_loose j) :=
      labelsConeWord_spec P C.M_mat (C.v_loose j)
    have hjne : (intEqWord (labelsJWord (unary n)
        (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt (certGuardRow P C.M_mat)) (unary j.val)
        (AlgebraicOrbits.encodeFinVec Decision.encodeInt (C.v_loose j))) (encodeInt 0)).isEmpty = true ↔
        Labels.J P (matHom C.M_mat) j (C.v_loose j) ≠ 0 := by
      rw [labelsJWord_spec, intEqWord_encodeInt]
      by_cases hj : Labels.J P (matHom C.M_mat) j (C.v_loose j) = 0 <;> simp [hj]
    exact ⟨fun h _ => ⟨hfits.mp h.1.1, hcone.mp h.1.2, hjne.mp h.2⟩,
      fun h => ⟨⟨hfits.mpr (h trivial).1, hcone.mpr (h trivial).2.1⟩, hjne.mpr (h trivial).2.2⟩⟩
  · simp

/-! ## Section 4: Part (2) — Cyclotomic & Non-Cyclotomic Factorization -/

private def checkAlg2CycFacStepWord (s : Word) : Word :=
  let wi := sndWord s
  let ps := fst s
  let wn := fst ps
  let wDcyc := fst (sndWord ps)
  let wDegs := fst (sndWord (sndWord ps))
  let wFacs := fst (sndWord (sndWord (sndWord ps)))
  let wQuots := sndWord (sndWord (sndWord (sndWord ps)))
  let wfi := listGetWord wi wFacs
  let wqi := listGetWord wi wQuots
  let wdi := listGetWord wi wDegs
  let wDprod := wn ++ wDcyc
  let wProd := intPolyMulWord wDprod (intPolyLiftWord wDprod wfi) (intPolyLiftWord wDprod wqi)
  let cMon := intPolyMonicWord wfi
  let cEq :=
    if wdi.isEmpty then
      if wProd == intPolyXWord wDprod then [true] else []
    else
      if !(unaryLeWord wdi wDcyc).isEmpty && (wProd == intPolyPowXSubOneWord wDprod wdi)
      then [true] else []
  if !(cMon).isEmpty && !(cEq).isEmpty then [true] else []

private def checkAlg2CycBezStepWord (s : Word) : Word :=
  let wmi := sndWord s
  let ps := fst s
  let wDcyc := fst ps
  let wPhiFL := fst (sndWord ps)
  let wCycBez := sndWord (sndWord ps)
  let entry := listGetWord wmi wCycBez
  let wUm := fst entry
  let wVm := fst (sndWord entry)
  let wcm := sndWord (sndWord entry)
  let wXpow := intPolyPowXSubOneWord wDcyc (true :: wmi)
  let cPos := natLtWord (encodeNat 0) wcm
  let cBez := intPolyId2ProdEqWord wDcyc wUm wPhiFL wVm wXpow
    (intPolyConstWord wDcyc (encodeInt 1)) (intPolyConstWord wDcyc (intOfNatWord wcm))
  if !(cPos).isEmpty && !(cBez).isEmpty then [true] else []

/-- Word checker for Part (2) of `AlgValid123`. -/
def checkAlg2Word (wn wM wPhiA wPhiF wCycDegs wCycFacs wCycQuots wAF wCycBez : Word) : Word :=
  let wUAF := fst wAF
  let wVAF := fst (sndWord wAF)
  let wcAF := sndWord (sndWord wAF)
  let wDcyc := unaryMax1TwoSqWord wn
  let w2n := wn ++ wn
  let wn2 := unaryMulWord wn wn
  let cMonA := intPolyMonicWord wPhiA
  let cMonF := intPolyMonicWord wPhiF
  let cDegSum := if intPolyDegUnaryWord wPhiA ++ intPolyDegUnaryWord wPhiF == wn then [true] else []
  let wProdAF := intPolyMulWord w2n (intPolyLiftWord w2n wPhiA) (intPolyLiftWord w2n wPhiF)
  let cChar := intMatCharpolyEqWord wn wProdAF wM
  let cConstF := if (intEqWord (listGetWord [] wPhiF) (encodeInt 0)).isEmpty then [true] else []
  let wCycFacsL := ofFnUnaryWithWord
    (fun s => intPolyLiftWord (fst (fst s)) (listGetWord (sndWord s) (sndWord (fst s))))
    wn (pair wn2 wCycFacs)
  let cProdCyc := if intPolyProdListWord wn2 wCycFacsL == intPolyLiftWord wn2 wPhiA then [true] else []
  let cCycFacs := allTrueUnaryWord checkAlg2CycFacStepWord wn
    (pair wn (pair wDcyc (pair wCycDegs (pair wCycFacs wCycQuots))))
  let cPosAF := natLtWord (encodeNat 0) wcAF
  let cBezAF := intPolyId2ProdEqWord wn wPhiA wUAF wPhiF wVAF
    (intPolyConstWord wn (encodeInt 1)) (intPolyConstWord wn (intOfNatWord wcAF))
  let cCycBez := allTrueUnaryWord checkAlg2CycBezStepWord wDcyc
    (pair wDcyc (pair (intPolyLiftWord wDcyc wPhiF) wCycBez))
  if !(cMonA).isEmpty && !(cMonF).isEmpty && !(cDegSum).isEmpty && !(cChar).isEmpty &&
     !(cConstF).isEmpty && !(cProdCyc).isEmpty && !(cCycFacs).isEmpty &&
     !(cPosAF).isEmpty && !(cBezAF).isEmpty && !(cCycBez).isEmpty
  then [true] else []

private theorem polyTime_checkAlg2CycFacStep (kit : PolyTimeKit) :
    TMPolyTime checkAlg2CycFacStepWord := by
  have wi := kit.snd
  have ps := kit.fst
  have wn := kit.comp kit.fst ps
  have wDcyc := kit.comp kit.fst (kit.comp kit.snd ps)
  have wDegs := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd ps))
  have wFacs := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd ps)))
  have wQuots := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd ps)))
  have wfi := polyTime_listGet kit wi wFacs
  have wqi := polyTime_listGet kit wi wQuots
  have wdi := polyTime_listGet kit wi wDegs
  have wDprod := kit.append wn wDcyc
  have wProd := polyTime_intPolyMul kit wDprod
    (polyTime_intPolyLift kit wDprod wfi) (polyTime_intPolyLift kit wDprod wqi)
  have cMon := polyTime_intPolyMonic kit wfi
  have cEq0 := kit.wordEq wProd (polyTime_intPolyX kit wDprod)
  have cEq1 := polyTime_and kit (VerifiersB.polyTime_unaryLe kit wdi wDcyc)
    (kit.wordEq wProd (polyTime_intPolyPowXSubOne kit wDprod wdi))
  have cEq := kit.ite (kit.comp kit.isEmpty wdi) cEq0 cEq1
  have hcond := polyTime_and kit cMon cEq
  refine tmpoly_congr (fun s => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold checkAlg2CycFacStepWord
  dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private theorem polyTime_checkAlg2CycBezStep (kit : PolyTimeKit) :
    TMPolyTime checkAlg2CycBezStepWord := by
  have wmi := kit.snd
  have ps := kit.fst
  have wDcyc := kit.comp kit.fst ps
  have wPhiFL := kit.comp kit.fst (kit.comp kit.snd ps)
  have wCycBez := kit.comp kit.snd (kit.comp kit.snd ps)
  have entry := polyTime_listGet kit wmi wCycBez
  have wUm := kit.comp kit.fst entry
  have wVm := kit.comp kit.fst (kit.comp kit.snd entry)
  have wcm := kit.comp kit.snd (kit.comp kit.snd entry)
  have wXpow := polyTime_intPolyPowXSubOne kit wDcyc (kit.comp (kit.cons true) wmi)
  have cPos := polyTime_natLt kit (kit.const (encodeNat 0)) wcm
  have cBez := polyTime_intPolyId2ProdEq kit wDcyc wUm wPhiFL wVm wXpow
    (polyTime_intPolyConst kit wDcyc (kit.const (encodeInt 1)))
    (polyTime_intPolyConst kit wDcyc (polyTime_intOfNat kit wcm))
  have hcond := polyTime_and kit cPos cBez
  refine tmpoly_congr (fun s => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold checkAlg2CycBezStepWord
  dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

theorem polyTime_checkAlg2 (kit : PolyTimeKit)
    {fn fM fPhiA fPhiF fDegs fFacs fQuots fAF fCycBez : Word → Word}
    (hn : TMPolyTime fn) (hM : TMPolyTime fM) (hPA : TMPolyTime fPhiA) (hPF : TMPolyTime fPhiF)
    (hDegs : TMPolyTime fDegs) (hFacs : TMPolyTime fFacs) (hQuots : TMPolyTime fQuots)
    (hAF : TMPolyTime fAF) (hCB : TMPolyTime fCycBez) :
    TMPolyTime (fun x => checkAlg2Word (fn x) (fM x) (fPhiA x) (fPhiF x) (fDegs x)
      (fFacs x) (fQuots x) (fAF x) (fCycBez x)) := by
  have wUAF := kit.comp kit.fst hAF
  have wVAF := kit.comp kit.fst (kit.comp kit.snd hAF)
  have wcAF := kit.comp kit.snd (kit.comp kit.snd hAF)
  have wDcyc := polyTime_unaryMax1TwoSq kit hn
  have w2n := kit.append hn hn
  have wn2 := polyTime_unaryMul kit hn hn
  have cMonA := polyTime_intPolyMonic kit hPA
  have cMonF := polyTime_intPolyMonic kit hPF
  have cDegSum := kit.wordEq (kit.append (polyTime_intPolyDegUnary kit hPA) (polyTime_intPolyDegUnary kit hPF)) hn
  have wProdAF := polyTime_intPolyMul kit w2n
    (polyTime_intPolyLift kit w2n hPA) (polyTime_intPolyLift kit w2n hPF)
  have cChar := polyTime_intMatCharpolyEq kit hn wProdAF hM
  have cConstF := kit.comp kit.isEmpty (polyTime_intEq kit (polyTime_listGet kit (kit.const []) hPF) (kit.const (encodeInt 0)))
  have wCycFacsL := polyTime_ofFnUnaryWith2 kit
    (polyTime_intPolyLift kit (kit.comp kit.fst kit.fst)
      (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
    hn (kit.pair_fun wn2 hFacs)
  have cProdCyc := kit.wordEq (polyTime_intPolyProdList kit wn2 wCycFacsL) (polyTime_intPolyLift kit wn2 hPA)
  have cCycFacs := polyTime_allTrueUnary kit (polyTime_checkAlg2CycFacStep kit) hn
    (kit.pair_fun hn (kit.pair_fun wDcyc (kit.pair_fun hDegs (kit.pair_fun hFacs hQuots))))
  have cPosAF := polyTime_natLt kit (kit.const (encodeNat 0)) wcAF
  have cBezAF := polyTime_intPolyId2ProdEq kit hn hPA wUAF hPF wVAF
    (polyTime_intPolyConst kit hn (kit.const (encodeInt 1)))
    (polyTime_intPolyConst kit hn (polyTime_intOfNat kit wcAF))
  have cCycBez := polyTime_allTrueUnary kit (polyTime_checkAlg2CycBezStep kit) wDcyc
    (kit.pair_fun wDcyc (kit.pair_fun (polyTime_intPolyLift kit wDcyc hPF) hCB))
  have g1 := polyTime_and kit cMonA (polyTime_and kit cMonF (polyTime_and kit cDegSum cChar))
  have g2 := polyTime_and kit cConstF (polyTime_and kit cProdCyc cCycFacs)
  have g3 := polyTime_and kit cPosAF (polyTime_and kit cBezAF cCycBez)
  have hcond := polyTime_and kit g1 (polyTime_and kit g2 g3)
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold checkAlg2Word
  dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

theorem checkAlg2Word_spec {n r : ℕ} (C : VerifiersB.Prop68Cert n r)
    (hPhiA : C.Φ_A.natDegree ≤ n) (hPhiF : C.Φ_F.natDegree ≤ n)
    (hCycFacs : ∀ i, (C.cycFacs i).natDegree ≤ n)
    (hCycQuots : ∀ i, (C.cycQuots i).natDegree ≤ max 1 (2 * n ^ 2))
    (hUAF : C.U_AF.natDegree ≤ n) (hVAF : C.V_AF.natDegree ≤ n)
    (hUCyc : ∀ m_i, (C.U_cyc m_i).natDegree ≤ max 1 (2 * n ^ 2))
    (hVCyc : ∀ m_i, (C.V_cyc m_i).natDegree ≤ max 1 (2 * n ^ 2)) :
    (!(checkAlg2Word (unary n)
      (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat)
      (Decision.encodeIntPoly n C.Φ_A)
      (Decision.encodeIntPoly n C.Φ_F)
      (AlgebraicOrbits.encodeFinVec unary C.cycDegs)
      (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly n) C.cycFacs)
      (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly (max 1 (2 * n ^ 2))) C.cycQuots)
      (pair (Decision.encodeIntPoly n C.U_AF) (pair (Decision.encodeIntPoly n C.V_AF) (Decision.encodeNat C.c_AF)))
      (AlgebraicOrbits.encodeFinVec (fun m_i : Fin (max 1 (2 * n ^ 2)) =>
        pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (C.U_cyc m_i))
          (pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (C.V_cyc m_i))
            (Decision.encodeNat (C.c_cyc m_i)))) (fun m_i => m_i))).isEmpty) = true ↔
      C.Φ_A.Monic ∧ C.Φ_F.Monic ∧
      C.Φ_A.natDegree + C.Φ_F.natDegree = n ∧
      C.Φ_A * C.Φ_F = C.M_mat.charpoly ∧
      C.Φ_F.coeff 0 ≠ 0 ∧
      ∏ i : Fin n, C.cycFacs i = C.Φ_A ∧
      (∀ i : Fin n, (C.cycFacs i).Monic ∧
        (if C.cycDegs i = 0 then C.cycFacs i * C.cycQuots i = Polynomial.X
         else 1 ≤ C.cycDegs i ∧ C.cycDegs i ≤ max 1 (2 * n ^ 2) ∧
           C.cycFacs i * C.cycQuots i = Polynomial.X ^ (C.cycDegs i) - 1)) ∧
      0 < C.c_AF ∧ C.Φ_A * C.U_AF + C.Φ_F * C.V_AF = Polynomial.C (C.c_AF : ℤ) ∧
      (∀ m_i : Fin (max 1 (2 * n ^ 2)), 0 < C.c_cyc m_i ∧
        C.U_cyc m_i * C.Φ_F + C.V_cyc m_i * (Polynomial.X ^ (m_i.val + 1) - 1) =
          Polynomial.C (C.c_cyc m_i : ℤ)) := by
  unfold checkAlg2Word
  dsimp only
  simp only [fst_pair, sndWord_pair, unaryMax1TwoSqWord_unary, unary_add_unary, unaryMulWord_unary]
  rw [not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, Bool.and_assoc]
  have h2n_eq : n + n = 2 * n := by omega
  have hn_le_sq : n ≤ n * n := by
    cases n with
    | zero => simp
    | succ m => exact Nat.le_mul_self (m + 1)
  have hn_le_cyc : n ≤ max 1 (2 * n ^ 2) := by
    rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
    · have : n = 0 := by omega
      subst this; decide
    · decide
    · exact le_trans (by nlinarith) (le_max_right 1 (2 * n ^ 2))
  -- Simplify each conjunct
  have hcMonA : (!(intPolyMonicWord (Decision.encodeIntPoly n C.Φ_A)).isEmpty) = true ↔ C.Φ_A.Monic :=
    intPolyMonicWord_encodeIntPoly C.Φ_A hPhiA
  have hcMonF : (!(intPolyMonicWord (Decision.encodeIntPoly n C.Φ_F)).isEmpty) = true ↔ C.Φ_F.Monic :=
    intPolyMonicWord_encodeIntPoly C.Φ_F hPhiF
  have hcDegSum : (!(if (intPolyDegUnaryWord (Decision.encodeIntPoly n C.Φ_A) ++
      intPolyDegUnaryWord (Decision.encodeIntPoly n C.Φ_F) == unary n) then [true] else []).isEmpty) = true ↔
      C.Φ_A.natDegree + C.Φ_F.natDegree = n := by
    rw [intPolyDegUnaryWord_encodeIntPoly C.Φ_A hPhiA,
      intPolyDegUnaryWord_encodeIntPoly C.Φ_F hPhiF,
      unary_add_unary, not_isEmpty_ite_bool, beq_iff_eq]
    exact ⟨fun h => unary_injective h, fun h => by rw [h]⟩
  have hcChar : (!(intMatCharpolyEqWord (unary n)
      (intPolyMulWord (unary (n + n))
        (intPolyLiftWord (unary (n + n)) (Decision.encodeIntPoly n C.Φ_A))
        (intPolyLiftWord (unary (n + n)) (Decision.encodeIntPoly n C.Φ_F)))
      (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat)).isEmpty) = true ↔
      C.Φ_A * C.Φ_F = C.M_mat.charpoly := by
    rw [intPolyLiftWord_encodeIntPoly C.Φ_A hPhiA,
      intPolyLiftWord_encodeIntPoly C.Φ_F hPhiF,
      intPolyMulWord_encodeIntPoly ((Polynomial.natDegree_mul_le).trans (by omega))
        (hPhiA.trans (by omega)) (hPhiF.trans (by omega))]
    exact intMatCharpolyEqWord_spec (C.Φ_A * C.Φ_F) ((Polynomial.natDegree_mul_le).trans (by omega)) C.M_mat
  have hcConstF : (!(if (intEqWord (listGetWord [] (Decision.encodeIntPoly n C.Φ_F)) (encodeInt 0)).isEmpty
      then [true] else []).isEmpty) = true ↔ C.Φ_F.coeff 0 ≠ 0 := by
    have h0 : listGetWord [] (Decision.encodeIntPoly n C.Φ_F) = Decision.encodeInt (C.Φ_F.coeff 0) := by
      unfold Decision.encodeIntPoly
      change listGetWord (unary 0) _ = _
      rw [encodeList_eq_encodeList_id, listGetWord_encodeList 0 _ (by simp),
        List.getElem_map, List.getElem_ofFn]
    rw [not_isEmpty_ite_bool, h0, intEqWord_encodeInt]
    by_cases h : C.Φ_F.coeff 0 = 0 <;> simp [h]
  have hcProdCyc : (!(if (intPolyProdListWord (unary (n * n))
      (ofFnUnaryWithWord (fun s => intPolyLiftWord (fst (fst s)) (listGetWord (sndWord s) (sndWord (fst s))))
        (unary n) (pair (unary (n * n)) (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly n) C.cycFacs))) ==
      intPolyLiftWord (unary (n * n)) (Decision.encodeIntPoly n C.Φ_A)) then [true] else []).isEmpty) = true ↔
      ∏ i : Fin n, C.cycFacs i = C.Φ_A := by
    have hlist : ofFnUnaryWithWord
        (fun s => intPolyLiftWord (fst (fst s)) (listGetWord (sndWord s) (sndWord (fst s))))
        (unary n) (pair (unary (n * n)) (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly n) C.cycFacs)) =
        encodeList (Decision.encodeIntPoly (n * n)) (List.ofFn C.cycFacs) := by
      rw [ofFnUnaryWithWord_eq]
      conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro i _
      simp only [fst_pair, sndWord_pair, Function.comp_apply,
        listGet_encodeFinVec (Decision.encodeIntPoly n) C.cycFacs i,
        intPolyLiftWord_encodeIntPoly (C.cycFacs i) (hCycFacs i)]
    have hdeg_all : ∀ p ∈ List.ofFn C.cycFacs, p.natDegree ≤ n * n := by
      intro p hp
      rw [List.mem_ofFn] at hp
      rcases hp with ⟨i, rfl⟩
      exact (hCycFacs i).trans hn_le_sq
    have hdeg_pfx : ∀ (k : ℕ) (hk : k < (List.ofFn C.cycFacs).length),
        ((List.ofFn C.cycFacs).take k).prod.natDegree + (List.ofFn C.cycFacs)[k].natDegree ≤ n * n := by
      intro k hk
      simp only [List.length_ofFn] at hk
      rw [List.getElem_ofFn]
      have h1 := natDegree_prod_take_le C.cycFacs hCycFacs k
      have h2 := hCycFacs ⟨k, hk⟩
      calc ((List.ofFn C.cycFacs).take k).prod.natDegree + (C.cycFacs ⟨k, hk⟩).natDegree
          ≤ k * n + n := add_le_add h1 h2
        _ = (k + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n hk
    have hprod_deg : (∏ i : Fin n, C.cycFacs i).natDegree ≤ n * n := by
      rw [← list_prod_ofFn n C.cycFacs, ← List.take_length (l := List.ofFn C.cycFacs)]
      simpa using natDegree_prod_take_le C.cycFacs hCycFacs n
    rw [hlist, intPolyProdListWord_encodeList (List.ofFn C.cycFacs) hdeg_all hdeg_pfx,
      list_prod_ofFn n C.cycFacs, intPolyLiftWord_encodeIntPoly C.Φ_A hPhiA,
      not_isEmpty_ite_bool, beq_iff_eq]
    exact ⟨fun h => encodeIntPoly_injective_le hprod_deg (hPhiA.trans hn_le_sq) h, fun h => by rw [h]⟩
  have hcCycFacs : (!(allTrueUnaryWord checkAlg2CycFacStepWord (unary n)
      (pair (unary n) (pair (unary (max 1 (2 * n ^ 2)))
        (pair (AlgebraicOrbits.encodeFinVec unary C.cycDegs)
          (pair (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly n) C.cycFacs)
            (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly (max 1 (2 * n ^ 2))) C.cycQuots)))))).isEmpty) = true ↔
      (∀ i : Fin n, (C.cycFacs i).Monic ∧
        (if C.cycDegs i = 0 then C.cycFacs i * C.cycQuots i = Polynomial.X
         else 1 ≤ C.cycDegs i ∧ C.cycDegs i ≤ max 1 (2 * n ^ 2) ∧
           C.cycFacs i * C.cycQuots i = Polynomial.X ^ (C.cycDegs i) - 1)) := by
    rw [allTrueUnaryWord_spec]
    refine forall_congr' fun i => ?_
    unfold checkAlg2CycFacStepWord
    simp only [fst_pair, sndWord_pair]
    rw [listGet_encodeFinVec (Decision.encodeIntPoly n) C.cycFacs i,
      listGet_encodeFinVec (Decision.encodeIntPoly (max 1 (2 * n ^ 2))) C.cycQuots i,
      listGet_encodeFinVec unary C.cycDegs i,
      unary_add_unary]
    let D_prod := n + max 1 (2 * n ^ 2)
    have hD1 : 1 ≤ D_prod := le_trans (le_max_left 1 (2 * n ^ 2)) (Nat.le_add_left _ _)
    have hfi_deg : (C.cycFacs i).natDegree ≤ D_prod := (hCycFacs i).trans (Nat.le_add_right _ _)
    have hqi_deg : (C.cycQuots i).natDegree ≤ D_prod := (hCycQuots i).trans (Nat.le_add_left _ _)
    have hprod_deg : (C.cycFacs i * C.cycQuots i).natDegree ≤ D_prod :=
      (Polynomial.natDegree_mul_le).trans (add_le_add (hCycFacs i) (hCycQuots i))
    rw [intPolyLiftWord_encodeIntPoly (C.cycFacs i) (hCycFacs i),
      intPolyLiftWord_encodeIntPoly (C.cycQuots i) (hCycQuots i),
      intPolyMulWord_encodeIntPoly hprod_deg hfi_deg hqi_deg,
      not_isEmpty_ite_bool, Bool.and_eq_true, intPolyMonicWord_encodeIntPoly (C.cycFacs i) (hCycFacs i)]
    refine and_congr Iff.rfl ?_
    by_cases hdi0 : C.cycDegs i = 0
    · rw [if_pos hdi0]
      have hemp : (unary (C.cycDegs i)).isEmpty = true := by simp [hdi0, unary]
      rw [if_pos hemp, not_isEmpty_ite_bool, beq_iff_eq, intPolyXWord_unary hD1]
      exact ⟨fun h => encodeIntPoly_injective_le hprod_deg (by simpa using hD1) h, fun h => by rw [h]⟩
    · rw [if_neg hdi0]
      have hne : (unary (C.cycDegs i)).isEmpty = false := by
        cases h : C.cycDegs i with
        | zero => exact absurd h hdi0
        | succ m => rfl
      rw [if_neg (by simp [hne]), not_isEmpty_ite_bool, Bool.and_eq_true,
        unaryLeWord_eq, length_unary, length_unary, Arith.not_isEmpty_boolWord,
        decide_eq_true_eq, beq_iff_eq]
      have h1 : 1 ≤ C.cycDegs i := Nat.pos_of_ne_zero hdi0
      constructor
      · rintro ⟨hle, heq⟩
        have hd_prod : C.cycDegs i ≤ D_prod := hle.trans (Nat.le_add_left _ _)
        rw [intPolyPowXSubOneWord_unary h1 hd_prod] at heq
        have hx_deg : (Polynomial.X ^ C.cycDegs i - 1 : ℤ[X]).natDegree ≤ D_prod :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_X_pow_le (C.cycDegs i)).trans hd_prod) (by simp))
        exact ⟨h1, hle, encodeIntPoly_injective_le hprod_deg hx_deg heq⟩
      · rintro ⟨_, hle, heq⟩
        have hd_prod : C.cycDegs i ≤ D_prod := hle.trans (Nat.le_add_left _ _)
        rw [intPolyPowXSubOneWord_unary h1 hd_prod, heq]
        exact ⟨hle, rfl⟩
  have hcPosAF : (!(natLtWord (encodeNat 0) (Decision.encodeNat C.c_AF)).isEmpty) = true ↔ 0 < C.c_AF := by
    rw [natLtWord_encodeNat, Arith.not_isEmpty_boolWord, decide_eq_true_eq]
  have hcBezAF : (!(intPolyId2ProdEqWord (unary n) (Decision.encodeIntPoly n C.Φ_A)
      (Decision.encodeIntPoly n C.U_AF) (Decision.encodeIntPoly n C.Φ_F)
      (Decision.encodeIntPoly n C.V_AF) (intPolyConstWord (unary n) (encodeInt 1))
      (intPolyConstWord (unary n) (intOfNatWord (Decision.encodeNat C.c_AF)))).isEmpty) = true ↔
      C.Φ_A * C.U_AF + C.Φ_F * C.V_AF = Polynomial.C (C.c_AF : ℤ) := by
    rw [intOfNatWord_encodeNat, intPolyConstWord_encodeInt, intPolyConstWord_encodeInt,
      intPolyId2ProdEqWord_encodeIntPoly hPhiA hUAF hPhiF hVAF (by simp) (by simp)]
    simp [map_one, one_mul]
  have hcCycBez : (!(allTrueUnaryWord checkAlg2CycBezStepWord (unary (max 1 (2 * n ^ 2)))
      (pair (unary (max 1 (2 * n ^ 2)))
        (pair (intPolyLiftWord (unary (max 1 (2 * n ^ 2))) (Decision.encodeIntPoly n C.Φ_F))
          (AlgebraicOrbits.encodeFinVec (fun m_i : Fin (max 1 (2 * n ^ 2)) =>
            pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (C.U_cyc m_i))
              (pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (C.V_cyc m_i))
                (Decision.encodeNat (C.c_cyc m_i)))) (fun m_i => m_i))))).isEmpty) = true ↔
      (∀ m_i : Fin (max 1 (2 * n ^ 2)), 0 < C.c_cyc m_i ∧
        C.U_cyc m_i * C.Φ_F + C.V_cyc m_i * (Polynomial.X ^ (m_i.val + 1) - 1) =
          Polynomial.C (C.c_cyc m_i : ℤ)) := by
    rw [intPolyLiftWord_encodeIntPoly C.Φ_F hPhiF, allTrueUnaryWord_spec]
    refine forall_congr' fun m_i => ?_
    unfold checkAlg2CycBezStepWord
    simp only [fst_pair, sndWord_pair]
    have hentry : listGetWord (unary m_i.val)
        (AlgebraicOrbits.encodeFinVec (fun m_j : Fin (max 1 (2 * n ^ 2)) =>
          pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (C.U_cyc m_j))
            (pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (C.V_cyc m_j))
              (Decision.encodeNat (C.c_cyc m_j)))) (fun m_j => m_j)) =
        pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (C.U_cyc m_i))
          (pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (C.V_cyc m_i))
            (Decision.encodeNat (C.c_cyc m_i))) :=
      listGet_encodeFinVec _ (fun m_j => m_j) m_i
    rw [hentry, fst_pair, sndWord_pair, fst_pair, sndWord_pair,
      show true :: unary m_i.val = unary (m_i.val + 1) from rfl,
      intPolyPowXSubOneWord_unary (by omega) m_i.isLt,
      intOfNatWord_encodeNat, intPolyConstWord_encodeInt, intPolyConstWord_encodeInt,
      not_isEmpty_ite_bool, Bool.and_eq_true,
      natLtWord_encodeNat, Arith.not_isEmpty_boolWord, decide_eq_true_eq,
      intPolyId2ProdEqWord_encodeIntPoly (hUCyc m_i) (hPhiF.trans hn_le_cyc) (hVCyc m_i)
        ((Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_X_pow_le (m_i.val + 1)).trans m_i.isLt) (by simp)))
        (by simp) (by simp)]
    simp [map_one, one_mul]
  rw [hcMonA, hcMonF, hcDegSum, hcChar, hcConstF, hcProdCyc, hcCycFacs, hcPosAF, hcBezAF, hcCycBez]

/-! ## Section 5: Part (3) — Adapted Basis and Block Structure -/

private def checkAlg3ColAStepWord (s : Word) : Word :=
  let wk := sndWord s
  let ps := fst s
  let wn := fst ps
  let wMpows := fst (sndWord ps)
  let wPhiA := fst (sndWord (sndWord ps))
  let wCbas := fst (sndWord (sndWord (sndWord ps)))
  let wdA := fst (sndWord (sndWord (sndWord (sndWord ps))))
  let wZeroVec := sndWord (sndWord (sndWord (sndWord (sndWord ps))))
  if !(unaryLtWord wk wdA).isEmpty then
    if intPolyEvalMatVecWord wn wn wMpows wPhiA (intMatColWord wn wk wCbas) == wZeroVec
    then [true] else []
  else [true]

private def checkAlg3ColFStepWord (s : Word) : Word :=
  let wk := sndWord s
  let ps := fst s
  let wn := fst ps
  let wMpows := fst (sndWord ps)
  let wPhiF := fst (sndWord (sndWord ps))
  let wCbas := fst (sndWord (sndWord (sndWord ps)))
  let wdA := fst (sndWord (sndWord (sndWord (sndWord ps))))
  let wZeroVec := sndWord (sndWord (sndWord (sndWord (sndWord ps))))
  if !(unaryLeWord wdA wk).isEmpty then
    if intPolyEvalMatVecWord wn wn wMpows wPhiF (intMatColWord wn wk wCbas) == wZeroVec
    then [true] else []
  else [true]

private def checkAlg3BlockEntryWord (s : Word) : Word :=
  let wj := sndWord s
  let ps := fst s
  let wi := fst ps
  let wdA := fst (sndWord ps)
  let wdAV := fst (sndWord (sndWord ps))
  let wRow := sndWord (sndWord (sndWord ps))
  if !(unaryLeWord wdA wj).isEmpty && !(unaryLtWord wj wdAV).isEmpty &&
     (!(unaryLtWord wi wdA).isEmpty || !(unaryLeWord wdAV wi).isEmpty) then
    intEqWord (listGetWord wj wRow) (encodeInt 0)
  else [true]

private def checkAlg3BlockRowWord (s : Word) : Word :=
  let wi := sndWord s
  let ps := fst s
  let wn := fst ps
  let wdA := fst (sndWord ps)
  let wdAV := fst (sndWord (sndWord ps))
  let wConj := sndWord (sndWord (sndWord ps))
  allTrueUnaryWord checkAlg3BlockEntryWord wn (pair wi (pair wdA (pair wdAV (listGetWord wi wConj))))

/-- Word checker for Part (3) of `AlgValid123`. -/
def checkAlg3Word (wn wM wMpows wPhiA wPhiF w2 : Word) : Word :=
  let wdA := fst w2
  let wdV := fst (sndWord w2)
  let wkF := fst (sndWord (sndWord w2))
  let wCbas := fst (sndWord (sndWord (sndWord w2)))
  let wCinv := fst (sndWord (sndWord (sndWord (sndWord w2))))
  let wcC := sndWord (sndWord (sndWord (sndWord (sndWord w2))))
  let cDimSum := if wdA ++ wdV ++ wkF == wn then [true] else []
  let cPosC := natLtWord (encodeNat 0) wcC
  let cBasInv := if intMatMulWord wn wCbas wCinv == intMatScaleOneWord wn (intOfNatWord wcC) then [true] else []
  let wZeroVec := ofFnUnaryWord (fun _ => encodeInt 0) wn
  let cColA := allTrueUnaryWord checkAlg3ColAStepWord wn
    (pair wn (pair wMpows (pair wPhiA (pair wCbas (pair wdA wZeroVec)))))
  let cColF := allTrueUnaryWord checkAlg3ColFStepWord wn
    (pair wn (pair wMpows (pair wPhiF (pair wCbas (pair wdA wZeroVec)))))
  let wConj := intMatMulWord wn (intMatMulWord wn wCinv wM) wCbas
  let wdAV := wdA ++ wdV
  let cBlock := allTrueUnaryWord checkAlg3BlockRowWord wn (pair wn (pair wdA (pair wdAV wConj)))
  if !(cDimSum).isEmpty && !(cPosC).isEmpty && !(cBasInv).isEmpty &&
     !(cColA).isEmpty && !(cColF).isEmpty && !(cBlock).isEmpty
  then [true] else []

private theorem polyTime_checkAlg3ColAStep (kit : PolyTimeKit) : TMPolyTime checkAlg3ColAStepWord := by
  have wk := kit.snd
  have ps := kit.fst
  have wn := kit.comp kit.fst ps
  have wMpows := kit.comp kit.fst (kit.comp kit.snd ps)
  have wPhiA := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd ps))
  have wCbas := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd ps)))
  have wdA := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd ps))))
  have wZero := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd ps))))
  have hev := polyTime_intPolyEvalMatVec kit wn wn wMpows wPhiA (polyTime_intMatCol kit wn wk wCbas)
  refine tmpoly_congr (fun s => ?_)
    (kit.ite (polyTime_unaryLt kit wk wdA) (kit.wordEq hev wZero) (kit.const [true]))
  unfold checkAlg3ColAStepWord
  dsimp only

private theorem polyTime_checkAlg3ColFStep (kit : PolyTimeKit) : TMPolyTime checkAlg3ColFStepWord := by
  have wk := kit.snd
  have ps := kit.fst
  have wn := kit.comp kit.fst ps
  have wMpows := kit.comp kit.fst (kit.comp kit.snd ps)
  have wPhiF := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd ps))
  have wCbas := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd ps)))
  have wdA := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd ps))))
  have wZero := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd ps))))
  have hev := polyTime_intPolyEvalMatVec kit wn wn wMpows wPhiF (polyTime_intMatCol kit wn wk wCbas)
  refine tmpoly_congr (fun s => ?_)
    (kit.ite (VerifiersB.polyTime_unaryLe kit wdA wk) (kit.wordEq hev wZero) (kit.const [true]))
  unfold checkAlg3ColFStepWord
  dsimp only

private theorem polyTime_checkAlg3BlockEntry (kit : PolyTimeKit) :
    TMPolyTime checkAlg3BlockEntryWord := by
  have wj := kit.snd
  have ps := kit.fst
  have wi := kit.comp kit.fst ps
  have wdA := kit.comp kit.fst (kit.comp kit.snd ps)
  have wdAV := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd ps))
  have wRow := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd ps))
  have hc1 := polyTime_and kit (VerifiersB.polyTime_unaryLe kit wdA wj) (polyTime_unaryLt kit wj wdAV)
  have hc2 := polyTime_or kit (polyTime_unaryLt kit wi wdA) (VerifiersB.polyTime_unaryLe kit wdAV wi)
  have hcond := polyTime_and kit hc1 hc2
  have heq := polyTime_intEq kit (polyTime_listGet kit wj wRow) (kit.const (encodeInt 0))
  refine tmpoly_congr (fun s => ?_) (kit.ite hcond heq (kit.const [true]))
  unfold checkAlg3BlockEntryWord
  dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private theorem polyTime_checkAlg3BlockRow (kit : PolyTimeKit) :
    TMPolyTime checkAlg3BlockRowWord := by
  have wi := kit.snd
  have ps := kit.fst
  have wn := kit.comp kit.fst ps
  have wdA := kit.comp kit.fst (kit.comp kit.snd ps)
  have wdAV := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd ps))
  have wConj := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd ps))
  exact polyTime_allTrueUnary kit (polyTime_checkAlg3BlockEntry kit) wn
    (kit.pair_fun wi (kit.pair_fun wdA (kit.pair_fun wdAV (polyTime_listGet kit wi wConj))))

theorem polyTime_checkAlg3 (kit : PolyTimeKit) {fn fM fMpows fPhiA fPhiF f2 : Word → Word}
    (hn : TMPolyTime fn) (hM : TMPolyTime fM) (hMpows : TMPolyTime fMpows)
    (hPA : TMPolyTime fPhiA) (hPF : TMPolyTime fPhiF) (h2 : TMPolyTime f2) :
    TMPolyTime (fun x => checkAlg3Word (fn x) (fM x) (fMpows x) (fPhiA x) (fPhiF x) (f2 x)) := by
  have wdA := kit.comp kit.fst h2
  have wdV := kit.comp kit.fst (kit.comp kit.snd h2)
  have wkF := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd h2))
  have wCbas := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd h2)))
  have wCinv := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd h2))))
  have wcC := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd h2))))
  have cDimSum := kit.wordEq (kit.append (kit.append wdA wdV) wkF) hn
  have cPosC := polyTime_natLt kit (kit.const (encodeNat 0)) wcC
  have cBasInv := kit.wordEq (polyTime_intMatMul kit hn wCbas wCinv)
    (polyTime_intMatScaleOne kit hn (polyTime_intOfNat kit wcC))
  have wZeroVec := polyTime_ofFnUnary kit (kit.const (encodeInt 0)) hn
  have cColA := polyTime_allTrueUnary kit (polyTime_checkAlg3ColAStep kit) hn
    (kit.pair_fun hn (kit.pair_fun hMpows (kit.pair_fun hPA (kit.pair_fun wCbas (kit.pair_fun wdA wZeroVec)))))
  have cColF := polyTime_allTrueUnary kit (polyTime_checkAlg3ColFStep kit) hn
    (kit.pair_fun hn (kit.pair_fun hMpows (kit.pair_fun hPF (kit.pair_fun wCbas (kit.pair_fun wdA wZeroVec)))))
  have wConj := polyTime_intMatMul kit hn (polyTime_intMatMul kit hn wCinv hM) wCbas
  have wdAV := kit.append wdA wdV
  have cBlock := polyTime_allTrueUnary kit (polyTime_checkAlg3BlockRow kit) hn
    (kit.pair_fun hn (kit.pair_fun wdA (kit.pair_fun wdAV wConj)))
  have g1 := polyTime_and kit cDimSum (polyTime_and kit cPosC cBasInv)
  have g2 := polyTime_and kit cColA (polyTime_and kit cColF cBlock)
  have hcond := polyTime_and kit g1 g2
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold checkAlg3Word
  dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

theorem checkAlg3Word_spec {n r : ℕ} (C : VerifiersB.Prop68Cert n r)
    (hPhiA : C.Φ_A.natDegree ≤ n) (hPhiF : C.Φ_F.natDegree ≤ n) :
    (!(checkAlg3Word (unary n)
      (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat)
      (intMatPowsListWord (unary n) (unary n) (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat))
      (Decision.encodeIntPoly n C.Φ_A)
      (Decision.encodeIntPoly n C.Φ_F)
      (alg123EncodeSub2 n r C)).isEmpty) = true ↔
      C.d_A + C.d_V + C.k_F = n ∧
      0 < C.c_C ∧
      C.C_bas * C.C_inv = (C.c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
      (∀ k : Fin n, k.val < C.d_A →
        intPolyEvalMatVec C.M_mat C.Φ_A (fun i => C.C_bas i k) = 0) ∧
      (∀ k : Fin n, C.d_A ≤ k.val →
        intPolyEvalMatVec C.M_mat C.Φ_F (fun i => C.C_bas i k) = 0) ∧
      (∀ i j : Fin n, C.d_A ≤ j.val → j.val < C.d_A + C.d_V →
        (i.val < C.d_A ∨ C.d_A + C.d_V ≤ i.val) →
        (C.C_inv * C.M_mat * C.C_bas) i j = 0) := by
  unfold checkAlg3Word alg123EncodeSub2
  dsimp only
  simp only [fst_pair, sndWord_pair, unary_add_unary]
  rw [not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, Bool.and_assoc]
  have hZeroVec : ofFnUnaryWord (fun _ => encodeInt 0) (unary n) =
      AlgebraicOrbits.encodeFinVec Decision.encodeInt (0 : Fin n → ℤ) := by
    unfold ofFnUnaryWord AlgebraicOrbits.encodeFinVec
    rw [ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    rfl
  have hcDimSum : (!(if unary (C.d_A + C.d_V + C.k_F) == unary n then [true] else []).isEmpty) = true ↔
      C.d_A + C.d_V + C.k_F = n := by
    rw [not_isEmpty_ite_bool, beq_iff_eq]
    exact ⟨fun h => unary_injective h, fun h => by rw [h]⟩
  have hcPosC : (!(natLtWord (encodeNat 0) (Decision.encodeNat C.c_C)).isEmpty) = true ↔ 0 < C.c_C := by
    rw [natLtWord_encodeNat, Arith.not_isEmpty_boolWord, decide_eq_true_eq]
  have hcBasInv : (!(if intMatMulWord (unary n)
        (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_bas)
        (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_inv) ==
        intMatScaleOneWord (unary n) (intOfNatWord (Decision.encodeNat C.c_C)) then [true] else []).isEmpty) = true ↔
      C.C_bas * C.C_inv = (C.c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
    rw [intMatMulWord_encodeFinMatrix, intOfNatWord_encodeNat, intMatScaleOneWord_encodeInt,
      not_isEmpty_ite_bool, beq_iff_eq]
    exact ⟨fun h => encodeFinMatrix_int_injective h, fun h => by rw [h]⟩
  have hcColA : (!(allTrueUnaryWord checkAlg3ColAStepWord (unary n)
      (pair (unary n) (pair (intMatPowsListWord (unary n) (unary n)
        (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat))
        (pair (Decision.encodeIntPoly n C.Φ_A)
          (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_bas)
            (pair (unary C.d_A) (ofFnUnaryWord (fun _ => encodeInt 0) (unary n)))))))).isEmpty) = true ↔
      (∀ k : Fin n, k.val < C.d_A →
        intPolyEvalMatVec C.M_mat C.Φ_A (fun i => C.C_bas i k) = 0) := by
    rw [allTrueUnaryWord_spec]
    refine forall_congr' fun k => ?_
    unfold checkAlg3ColAStepWord
    simp only [fst_pair, sndWord_pair, unaryLtWord_eq, length_unary, Arith.not_isEmpty_boolWord,
      decide_eq_true_eq]
    by_cases hk : k.val < C.d_A
    · rw [if_pos hk, intMatColWord_encodeFinMatrix,
        intPolyEvalMatVecWord_spec C.M_mat C.Φ_A hPhiA (fun i => C.C_bas i k),
        hZeroVec, not_isEmpty_ite_bool, beq_iff_eq]
      exact ⟨fun h _ => by simpa using encodeFinVec_int_injective h, fun h => by simp [h hk]⟩
    · simp [hk]
  have hcColF : (!(allTrueUnaryWord checkAlg3ColFStepWord (unary n)
      (pair (unary n) (pair (intMatPowsListWord (unary n) (unary n)
        (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat))
        (pair (Decision.encodeIntPoly n C.Φ_F)
          (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_bas)
            (pair (unary C.d_A) (ofFnUnaryWord (fun _ => encodeInt 0) (unary n)))))))).isEmpty) = true ↔
      (∀ k : Fin n, C.d_A ≤ k.val →
        intPolyEvalMatVec C.M_mat C.Φ_F (fun i => C.C_bas i k) = 0) := by
    rw [allTrueUnaryWord_spec]
    refine forall_congr' fun k => ?_
    unfold checkAlg3ColFStepWord
    simp only [fst_pair, sndWord_pair, unaryLeWord_eq, length_unary, Arith.not_isEmpty_boolWord,
      decide_eq_true_eq]
    by_cases hk : C.d_A ≤ k.val
    · rw [if_pos hk, intMatColWord_encodeFinMatrix,
        intPolyEvalMatVecWord_spec C.M_mat C.Φ_F hPhiF (fun i => C.C_bas i k),
        hZeroVec, not_isEmpty_ite_bool, beq_iff_eq]
      exact ⟨fun h _ => by simpa using encodeFinVec_int_injective h, fun h => by simp [h hk]⟩
    · simp [hk]
  have hcBlock : (!(allTrueUnaryWord checkAlg3BlockRowWord (unary n)
      (pair (unary n) (pair (unary C.d_A) (pair (unary (C.d_A + C.d_V))
        (intMatMulWord (unary n)
          (intMatMulWord (unary n) (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_inv)
            (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat))
          (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_bas)))))).isEmpty) = true ↔
      (∀ i j : Fin n, C.d_A ≤ j.val → j.val < C.d_A + C.d_V →
        (i.val < C.d_A ∨ C.d_A + C.d_V ≤ i.val) →
        (C.C_inv * C.M_mat * C.C_bas) i j = 0) := by
    rw [intMatMulWord_encodeFinMatrix, intMatMulWord_encodeFinMatrix, allTrueUnaryWord_spec]
    refine forall_congr' fun i => ?_
    unfold checkAlg3BlockRowWord
    simp only [fst_pair, sndWord_pair]
    rw [allTrueUnaryWord_spec]
    refine forall_congr' fun j => ?_
    unfold checkAlg3BlockEntryWord
    simp only [fst_pair, sndWord_pair, unaryLeWord_eq, unaryLtWord_eq, length_unary,
      Arith.not_isEmpty_boolWord, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rw [listGet_encodeFinMatrix Decision.encodeInt (C.C_inv * C.M_mat * C.C_bas) i j,
      intEqWord_encodeInt]
    by_cases hcond : (C.d_A ≤ j.val ∧ j.val < C.d_A + C.d_V) ∧ (i.val < C.d_A ∨ C.d_A + C.d_V ≤ i.val)
    · rw [if_pos hcond, Arith.not_isEmpty_boolWord, decide_eq_true_eq]
      exact ⟨fun h _ _ _ => h, fun h => h hcond.1.1 hcond.1.2 hcond.2⟩
    · rw [if_neg hcond]
      constructor
      · intro _ h1 h2 h3; exact absurd ⟨⟨h1, h2⟩, h3⟩ hcond
      · intro _; rfl
  rw [hcDimSum, hcPosC, hcBasInv, hcColA, hcColF, hcBlock]

/-! ## Section 6: Top-Level `checkAlg123Word` -/

/-- Top-level polynomial-time word verifier for Parts (1), (2), and (3) of `Prop68Cert.AlgValid`. -/
def checkAlg123Word (wp w1 w2 : Word) : Word :=
  let wn := fst3 wp
  let wM := fst w1
  let r1 := sndWord w1
  let wMask := fst r1
  let r2 := sndWord r1
  let wVLoose := fst r2
  let r3 := sndWord r2
  let wPhiA := fst r3
  let r4 := sndWord r3
  let wPhiF := fst r4
  let r5 := sndWord r4
  let wCycDegs := fst r5
  let r6 := sndWord r5
  let wCycFacs := fst r6
  let r7 := sndWord r6
  let wCycQuots := fst r7
  let r8 := sndWord r7
  let wAF := fst r8
  let wCycBez := sndWord r8
  let wMpows := intMatPowsListWord wn wn wM
  let c1 := checkAlg1Word wp wM wMask wVLoose
  let c2 := checkAlg2Word wn wM wPhiA wPhiF wCycDegs wCycFacs wCycQuots wAF wCycBez
  let c3 := checkAlg3Word wn wM wMpows wPhiA wPhiF w2
  if !(c1).isEmpty && !(c2).isEmpty && !(c3).isEmpty then [true] else []

theorem polyTime_checkAlg123 (kit : PolyTimeKit) {fp f1 f2 : Word → Word}
    (hp : TMPolyTime fp) (h1 : TMPolyTime f1) (h2 : TMPolyTime f2) :
    TMPolyTime (fun x => checkAlg123Word (fp x) (f1 x) (f2 x)) := by
  have wn := polyTime_fst3 kit hp
  have wM := kit.comp kit.fst h1
  have r1 := kit.comp kit.snd h1
  have wMask := kit.comp kit.fst r1
  have r2 := kit.comp kit.snd r1
  have wVLoose := kit.comp kit.fst r2
  have r3 := kit.comp kit.snd r2
  have wPhiA := kit.comp kit.fst r3
  have r4 := kit.comp kit.snd r3
  have wPhiF := kit.comp kit.fst r4
  have r5 := kit.comp kit.snd r4
  have wCycDegs := kit.comp kit.fst r5
  have r6 := kit.comp kit.snd r5
  have wCycFacs := kit.comp kit.fst r6
  have r7 := kit.comp kit.snd r6
  have wCycQuots := kit.comp kit.fst r7
  have r8 := kit.comp kit.snd r7
  have wAF := kit.comp kit.fst r8
  have wCycBez := kit.comp kit.snd r8
  have wMpows := polyTime_intMatPowsList kit wn wn wM
  have c1 := polyTime_checkAlg1 kit hp wM wMask wVLoose
  have c2 := polyTime_checkAlg2 kit wn wM wPhiA wPhiF wCycDegs wCycFacs wCycQuots wAF wCycBez
  have c3 := polyTime_checkAlg3 kit wn wM wMpows wPhiA wPhiF h2
  have hcond := polyTime_and kit (polyTime_and kit c1 c2) c3
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold checkAlg123Word
  dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

theorem checkAlg123Word_spec {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (hPhiA : C.Φ_A.natDegree ≤ n) (hPhiF : C.Φ_F.natDegree ≤ n)
    (_hCycDegs : ∀ i, C.cycDegs i ≤ max 1 (2 * n ^ 2))
    (hCycFacs : ∀ i, (C.cycFacs i).natDegree ≤ n)
    (hCycQuots : ∀ i, (C.cycQuots i).natDegree ≤ max 1 (2 * n ^ 2))
    (hUAF : C.U_AF.natDegree ≤ n) (hVAF : C.V_AF.natDegree ≤ n)
    (hUCyc : ∀ m_i, (C.U_cyc m_i).natDegree ≤ max 1 (2 * n ^ 2))
    (hVCyc : ∀ m_i, (C.V_cyc m_i).natDegree ≤ max 1 (2 * n ^ 2)) :
    (!(checkAlg123Word (Decision.encodePackedRows ⟨n, r, P⟩)
      (alg123EncodeSub1 n r C) (alg123EncodeSub2 n r C)).isEmpty) = true ↔
      AlgValid123 P C := by
  unfold checkAlg123Word alg123EncodeSub1 AlgValid123
  dsimp only
  simp only [fst_pair, sndWord_pair]
  have hn : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by simp [Decision.encodePackedRows]
  rw [hn, not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true]
  have h1 := checkAlg1Word_spec P C
  have h2 := checkAlg2Word_spec C hPhiA hPhiF hCycFacs hCycQuots hUAF hVAF hUCyc hVCyc
  have h3 := checkAlg3Word_spec C hPhiA hPhiF
  constructor
  · rintro ⟨⟨ha, hb⟩, hc⟩
    obtain ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10⟩ := h2.mp hb
    obtain ⟨hB1, hB2, hB3, hB4, hB5, hB6⟩ := h3.mp hc
    exact ⟨h1.mp ha, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10,
      hB1, hB2, hB3, hB4, hB5, hB6⟩
  · rintro ⟨hL, hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10,
      hB1, hB2, hB3, hB4, hB5, hB6⟩
    exact ⟨⟨h1.mpr hL, h2.mpr ⟨hA1, hA2, hA3, hA4, hA5, hA6, hA7, hA8, hA9, hA10⟩⟩,
      h3.mpr ⟨hB1, hB2, hB3, hB4, hB5, hB6⟩⟩

end SLC.Unconditional.P65Alg123
end
