import SLC.Unconditional.VerifiersPSPACEFinal5d

/-! # Unconditional `PSPACE` Verifier for `Prop68Cert.AlgValid` Part (5) (`P65Alg5`) -/

noncomputable section

namespace SLC.Unconditional.P65Alg5

open Matrix Polynomial Finset
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open Arith VerifiersB

/-! ## Section 1: `AlgValid5`, Sturm Degree, and Canonical Sub-word Encodings -/

/-- Exact Part (5) of `VerifiersB.Prop68Cert.AlgValid P C`. -/
def AlgValid5 {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r) : Prop :=
  let G := VerifiersB.certGuardRow P C.M_mat
  ∀ j : Fin r,
    if C.σ_isE j = false then
      (∀ k : Fin n, C.d_A ≤ k.val → k.val < C.d_A + C.d_V →
        (∑ i : Fin n, G j i * C.C_bas i k) = 0)
    else
      0 < n ∧
      (C.σ_rootIdx j).val < C.m_roots ∧
      let idx := C.σ_rootIdx j
      let k_ord := C.σ_order j
      let p_r := C.roots_p idx
      let a_r := C.roots_a idx
      let b_r := C.roots_b idx
      (C.ψ j).Monic ∧ (C.ψ_rest j).Monic ∧ (C.ψ_eq j).Monic ∧
      (∀ k : Fin n, C.d_A ≤ k.val → k.val < C.d_A + C.d_V →
        ∀ t : Fin n,
          (∑ i : Fin n, G j i * ((C.M_mat ^ t.val) *ᵥ
            VerifiersB.intPolyEvalMatVec C.M_mat (C.ψ j) (fun i0 => C.C_bas i0 k)) i) = 0) ∧
      C.ψ j * C.ψ_div_quot j = C.ψ_rest j * (C.ψ_eq j) ^ (k_ord.val + 1) ∧
      0 < C.c_sq j ∧
      C.U_sq j * C.ψ_eq j + C.V_sq j * (C.ψ_eq j).derivative = Polynomial.C (C.c_sq j : ℤ) ∧
      ((C.ψ_rest j).natDegree = 0 ∨
        (0 < (C.ψ_rest j).natDegree ∧ C.K_rest j = (VerifiersB.monicKronMat (C.ψ_rest j)).charpoly ∧
         VerifiersB.IntervalNoRoots (C.K_rest j) (a_r ^ 2) (b_r ^ 2) (C.W_Krest_int j) ∧
         VerifiersB.RayNoRootsGe (C.K_rest j) (b_r ^ 2) (C.W_Krest_ray j))) ∧
      ((C.ψ_eq j).natDegree = 0 ∨
        (0 < (C.ψ_eq j).natDegree ∧ C.K_eq j = (VerifiersB.monicKronMat (C.ψ_eq j)).charpoly ∧
         VerifiersB.IntervalAtMostOneRoot (VerifiersB.evenSquarePoly p_r * C.K_eq j) (a_r ^ 2) (b_r ^ 2) (C.W_Keq_int j) ∧
         VerifiersB.RayNoRootsGe (C.K_eq j) (b_r ^ 2) (C.W_Keq_ray j))) ∧
      let inPoly : ℤ[X] := ∑ l : Fin n, if l.val < C.d_V then
        (∑ i : Fin n, Polynomial.C (G j i) * VerifiersB.certChainMat C.M_mat C.C_bas C.d_A k_ord.val i l) *
          C.roots_w_poly idx l
        else 0
      VerifiersB.IntervalPosOn (inPoly - C.roots_d_poly idx) a_r b_r (C.W_in_pos j)

theorem algValid5_of_algValid {n r : ℕ} {P : Rows n r} {C : VerifiersB.Prop68Cert n r}
    (h : C.AlgValid P) : AlgValid5 P C :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem algValid_iff_parts {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r) :
    C.AlgValid P ↔
      ((∀ j : Fin r, C.tightMask j = false →
        Labels.FitsVec (Labels.tightWidth n (Labels.inputBits P) (Labels.matrixWidth P)) (C.v_loose j) ∧
        Labels.Cone P (VerifiersB.matHom C.M_mat) (C.v_loose j) ∧
        Labels.J P (VerifiersB.matHom C.M_mat) j (C.v_loose j) ≠ 0) ∧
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
       C.d_A + C.d_V + C.k_F = n ∧
       0 < C.c_C ∧
       C.C_bas * C.C_inv = (C.c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
       (∀ k : Fin n, k.val < C.d_A →
         VerifiersB.intPolyEvalMatVec C.M_mat C.Φ_A (fun i => C.C_bas i k) = 0) ∧
       (∀ k : Fin n, C.d_A ≤ k.val →
         VerifiersB.intPolyEvalMatVec C.M_mat C.Φ_F (fun i => C.C_bas i k) = 0) ∧
       (∀ i j : Fin n, C.d_A ≤ j.val → j.val < C.d_A + C.d_V →
         (i.val < C.d_A ∨ C.d_A + C.d_V ≤ i.val) →
         (C.C_inv * C.M_mat * C.C_bas) i j = 0) ∧
       C.m_roots ≤ n ∧
       (∀ idx : Fin n, idx.val < C.m_roots →
         (∀ hnxt : idx.val + 1 < n, idx.val + 1 < C.m_roots → C.roots_b idx < C.roots_a ⟨idx.val + 1, hnxt⟩) ∧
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
             else 0)) ∧
       AlgValid5 P C) :=
  Iff.rfl

/-- Sturm degree bound used across `alg5EncodeSub3`, `alg5EncodeSub4`, and `checkAlg5Word`. -/
def alg5SturmDeg (n D_max : ℕ) : ℕ := 2 * D_max + n * n + n + 2

/-- Canonical encoding of the adapted-basis section of `Prop68Cert`. -/
def alg5EncodeSub2 (n : ℕ) {r : ℕ} (C : VerifiersB.Prop68Cert n r) : Word :=
  pair (unary C.d_A) (pair (unary C.d_V) (pair (unary C.k_F)
    (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_bas)
      (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_inv)
        (Decision.encodeNat C.c_C)))))

private abbrev alg5RootEntry (n D_max : ℕ) {r : ℕ} (C : VerifiersB.Prop68Cert n r) (idx : Fin n) : Word :=
  let D_st := alg5SturmDeg n D_max
  pair (Decision.encodeIntPoly n (C.roots_p idx))
    (pair (Decision.encodeIntPoly n (C.roots_q idx))
      (pair (Decision.encodeRat (C.roots_a idx))
        (pair (Decision.encodeRat (C.roots_b idx))
          (pair (VerifiersB.encodeSturmData D_st (C.roots_W idx))
            (pair (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) (C.roots_w_poly idx))
              (pair (Decision.encodeIntPoly D_max (C.roots_d_poly idx))
                (pair (VerifiersB.encodeSturmData D_st (C.roots_d_W idx))
                  (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) (C.roots_eq_quots idx)))))))))

/-- Canonical encoding of the root-isolation section of `Prop68Cert`. -/
def alg5EncodeSub3 (n r D_max : ℕ) (C : VerifiersB.Prop68Cert n r) : Word :=
  let D_st := alg5SturmDeg n D_max
  pair (unary C.m_roots)
    (AlgebraicOrbits.encodeFinVec
      (fun idx : Fin n =>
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

private abbrev alg5RowEntry (n r D_max : ℕ) (C : VerifiersB.Prop68Cert n r) (j : Fin r) : Word :=
  let D_st := alg5SturmDeg n D_max
  pair (Arith.boolWord (C.σ_isE j))
    (pair (unary (C.σ_rootIdx j).val)
      (pair (unary (C.σ_order j).val)
        (pair (Decision.encodeIntPoly n (C.ψ j))
          (pair (Decision.encodeIntPoly n (C.ψ_rest j))
            (pair (Decision.encodeIntPoly n (C.ψ_eq j))
              (pair (Decision.encodeIntPoly D_max (C.ψ_div_quot j))
                (pair (Decision.encodeIntPoly n (C.U_sq j))
                  (pair (Decision.encodeIntPoly n (C.V_sq j))
                    (pair (Decision.encodeNat (C.c_sq j))
                      (pair (Decision.encodeIntPoly (n * n) (C.K_rest j))
                        (pair (Decision.encodeIntPoly (n * n) (C.K_eq j))
                          (pair (VerifiersB.encodeSturmData D_st (C.W_Krest_int j))
                            (pair (VerifiersB.encodeSturmData D_st (C.W_Krest_ray j))
                              (pair (VerifiersB.encodeSturmData D_st (C.W_Keq_int j))
                                (pair (VerifiersB.encodeSturmData D_st (C.W_Keq_ray j))
                                  (VerifiersB.encodeSturmData D_st (C.W_in_pos j)))))))))))))))))

/-- Canonical encoding of the Part (5) row-witness section of `Prop68Cert`. -/
def alg5EncodeSub4 (n r D_max : ℕ) (C : VerifiersB.Prop68Cert n r) : Word :=
  let D_st := alg5SturmDeg n D_max
  AlgebraicOrbits.encodeFinVec
    (fun j : Fin r =>
      pair (Arith.boolWord (C.σ_isE j))
        (pair (unary (C.σ_rootIdx j).val)
          (pair (unary (C.σ_order j).val)
            (pair (Decision.encodeIntPoly n (C.ψ j))
              (pair (Decision.encodeIntPoly n (C.ψ_rest j))
                (pair (Decision.encodeIntPoly n (C.ψ_eq j))
                  (pair (Decision.encodeIntPoly D_max (C.ψ_div_quot j))
                    (pair (Decision.encodeIntPoly n (C.U_sq j))
                      (pair (Decision.encodeIntPoly n (C.V_sq j))
                        (pair (Decision.encodeNat (C.c_sq j))
                          (pair (Decision.encodeIntPoly (n * n) (C.K_rest j))
                            (pair (Decision.encodeIntPoly (n * n) (C.K_eq j))
                              (pair (VerifiersB.encodeSturmData D_st (C.W_Krest_int j))
                                (pair (VerifiersB.encodeSturmData D_st (C.W_Krest_ray j))
                                  (pair (VerifiersB.encodeSturmData D_st (C.W_Keq_int j))
                                    (pair (VerifiersB.encodeSturmData D_st (C.W_Keq_ray j))
                                      (VerifiersB.encodeSturmData D_st (C.W_in_pos j))))))))))))))))))
    (fun j => j)

/-- Degree-bound predicate on `SturmData` at degree `D_st`. -/
def Alg5SturmDegOk (D_st : ℕ) (st : VerifiersB.SturmData) : Prop :=
  (∀ i : Fin (st.m + 2), (st.S.getD i.val 0).natDegree ≤ D_st + 1) ∧
  (∀ k : Fin st.m, (st.Q.getD k.val 0).natDegree ≤ D_st + 1) ∧
  st.U.natDegree ≤ D_st + 1 ∧ st.V.natDegree ≤ D_st + 1 ∧
  st.P_cof0.natDegree ≤ D_st + 1 ∧ st.P_cof1.natDegree ≤ D_st + 1

theorem alg5SturmDegOk_of_boundedBy {D D_st w : ℕ} {st : VerifiersB.SturmData}
    (hB : st.BoundedBy D w) (hD : D ≤ D_st) : Alg5SturmDegOk D_st st := by
  rcases hB with ⟨_, _, _, _, _, hS, hQ, hU, _, hV, _, _, _, hP0, _, hP1, _⟩
  exact ⟨fun i => (hS i).1.trans (by omega),
         fun k => (hQ k).1.trans (by omega),
         hU.trans (by omega), hV.trans (by omega),
         hP0.trans (by omega), hP1.trans (by omega)⟩

/-! ## Section 2: Small Word Helpers (`tailN`, `matColWord`, `Z`-row & `E`-row annihilation) -/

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

private lemma unary_add_u (a b : ℕ) : unary a ++ unary b = unary (a + b) := by
  simp [unary, ← List.replicate_add]

private lemma listGetWord_encodeFinVec {n : ℕ} {α : Type} (enc : α → Word)
    (v : Fin n → α) (k : Fin n) :
    listGetWord (unary k.val) (encodeFinVec enc v) = enc (v k) := by
  unfold encodeFinVec
  rw [encodeList_eq_encodeList_id, listGetWord_encodeList k.val _ (by simp [k.isLt]),
    List.getElem_map, List.getElem_ofFn]

private lemma listGetWord_encodeFinMatrix_row {m n : ℕ} {α : Type} (enc : α → Word)
    (M : Matrix (Fin m) (Fin n) α) (i : Fin m) :
    listGetWord (unary i.val) (encodeFinMatrix enc M) = encodeFinVec enc (M i) := by
  unfold encodeFinMatrix encodeFinVec
  rw [encodeList_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [i.isLt]),
    List.getElem_map, List.getElem_ofFn]

/-- Extract column `wk = unary k` of an `n × n` integer matrix `wMat = encodeFinMatrix encodeInt M`. -/
def matColWord (wn wk wMat : Word) : Word :=
  ofFnUnaryWithWord (fun s =>
    listGetWord (fst (fst s)) (listGetWord (sndWord s) (sndWord (fst s))))
    wn (pair wk wMat)

theorem matColWord_encodeFinMatrix {n : ℕ} (k : Fin n) (M : Matrix (Fin n) (Fin n) ℤ) :
    matColWord (unary n) (unary k.val) (encodeFinMatrix encodeInt M) =
      encodeFinVec encodeInt (fun i => M i k) := by
  unfold matColWord
  rw [ofFnUnaryWithWord_eq]
  conv_rhs => unfold encodeFinVec; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro i _
  simp only [fst_pair, sndWord_pair, Function.comp_apply, listGetWord_encodeFinMatrix_row,
    listGetWord_encodeFinVec]

theorem polyTime_matCol (kit : PolyTimeKit) {fn fk fMat : Word → Word}
    (hn : TMPolyTime fn) (hk : TMPolyTime fk) (hMat : TMPolyTime fMat) :
    TMPolyTime (fun x => matColWord (fn x) (fk x) (fMat x)) :=
  polyTime_ofFnUnaryWith2 kit
    (polyTime_listGet kit (kit.comp kit.fst kit.fst) (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
    hn (kit.pair_fun hk hMat)

/-- Z-row `V`-annihilation checker for row `j`. -/
def checkAlg5ZRowWord (wn wdA wdV wCbas wGj : Word) : Word :=
  allTrueUnaryWord (fun s =>
    let wk := sndWord s
    let p := fst s
    let wn' := fst p
    let wdA' := fst (tailN 1 p)
    let wdV' := fst (tailN 2 p)
    let wC' := fst (tailN 3 p)
    let wGj' := tailN 4 p
    if !(unaryLeWord wdA' wk).isEmpty && !(unaryLtWord wk (wdA' ++ wdV')).isEmpty then
      if intDotWord wn' wGj' (matColWord wn' wk wC') == encodeInt 0 then [true] else []
    else [true])
    wn (pair wn (pair wdA (pair wdV (pair wCbas wGj))))

theorem checkAlg5ZRowWord_spec {n : ℕ} (d_A d_V : ℕ) (C_bas : Matrix (Fin n) (Fin n) ℤ)
    (Gj : Fin n → ℤ) :
    (!(checkAlg5ZRowWord (unary n) (unary d_A) (unary d_V)
        (encodeFinMatrix encodeInt C_bas) (encodeFinVec encodeInt Gj)).isEmpty) = true ↔
      (∀ k : Fin n, d_A ≤ k.val → k.val < d_A + d_V →
        (∑ i : Fin n, Gj i * C_bas i k) = 0) := by
  unfold checkAlg5ZRowWord
  rw [allTrueUnaryWord_spec]
  refine forall_congr' fun k => ?_
  simp only [fst_pair, sndWord_pair, tailN_succ, tailN_zero, unary_add_u,
    unaryLeWord_eq, unaryLtWord_eq, length_unary, not_isEmpty_boolWord]
  by_cases hcond : d_A ≤ k.val ∧ k.val < d_A + d_V
  · have h1 : (decide (d_A ≤ k.val) && decide (k.val < d_A + d_V)) = true := by
      simp [hcond.1, hcond.2]
    rw [if_pos h1, matColWord_encodeFinMatrix, intDotWord_encodeFinVec, not_isEmpty_ite_bool, beq_iff_eq]
    exact ⟨fun h _ _ => encodeInt_injective h, fun h => congrArg encodeInt (h hcond.1 hcond.2)⟩
  · have h1 : (decide (d_A ≤ k.val) && decide (k.val < d_A + d_V)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact not_and_or.mp hcond
    rw [if_neg (by rw [h1]; exact Bool.false_ne_true)]
    simp only [List.isEmpty_cons, Bool.not_false, true_iff]
    intro hA hV; exact (hcond ⟨hA, hV⟩).elim

theorem polyTime_checkAlg5ZRow (kit : PolyTimeKit) {fn fdA fdV fCbas fGj : Word → Word}
    (hn : TMPolyTime fn) (hdA : TMPolyTime fdA) (hdV : TMPolyTime fdV)
    (hCbas : TMPolyTime fCbas) (hGj : TMPolyTime fGj) :
    TMPolyTime (fun x => checkAlg5ZRowWord (fn x) (fdA x) (fdV x) (fCbas x) (fGj x)) := by
  have hElem : TMPolyTime (fun s =>
      let wk := sndWord s
      let p := fst s
      let wn' := fst p
      let wdA' := fst (tailN 1 p)
      let wdV' := fst (tailN 2 p)
      let wC' := fst (tailN 3 p)
      let wGj' := tailN 4 p
      if !(unaryLeWord wdA' wk).isEmpty && !(unaryLtWord wk (wdA' ++ wdV')).isEmpty then
        if intDotWord wn' wGj' (matColWord wn' wk wC') == encodeInt 0 then [true] else []
      else [true]) := by
    have hwk := kit.snd
    have hp := kit.fst
    have hwn' := kit.comp kit.fst hp
    have hwdA' := kit.comp kit.fst (polyTime_tailN kit 1 hp)
    have hwdV' := kit.comp kit.fst (polyTime_tailN kit 2 hp)
    have hwC' := kit.comp kit.fst (polyTime_tailN kit 3 hp)
    have hwGj' := polyTime_tailN kit 4 hp
    have hguard := polyTime_and kit (VerifiersB.polyTime_unaryLe kit hwdA' hwk)
      (polyTime_unaryLt kit hwk (kit.append hwdA' hwdV'))
    have hdot := polyTime_intDot kit hwn' hwGj' (polyTime_matCol kit hwn' hwk hwC')
    have hinner := kit.ite (kit.wordEq hdot (kit.const (encodeInt 0))) (kit.const [true]) (kit.const [])
    refine tmpoly_congr (fun s => ?_) (kit.ite hguard hinner (kit.const [true]))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]
  exact polyTime_allTrueUnary kit hElem hn
    (kit.pair_fun hn (kit.pair_fun hdA (kit.pair_fun hdV (kit.pair_fun hCbas hGj))))

/-- E-row annihilation checker for row `j`. -/
def checkAlg5ERowAnnihWord (wn wdA wdV wCbas wMpows wPsi wGj : Word) : Word :=
  allTrueUnaryWord (fun sk =>
    let wk := sndWord sk
    let p := fst sk
    let wn' := fst p
    let wdA' := fst (tailN 1 p)
    let wdV' := fst (tailN 2 p)
    let wC' := fst (tailN 3 p)
    let wMp' := fst (tailN 4 p)
    let wPsi' := fst (tailN 5 p)
    let wGj' := tailN 6 p
    if !(unaryLeWord wdA' wk).isEmpty && !(unaryLtWord wk (wdA' ++ wdV')).isEmpty then
      let wEval := intPolyEvalMatVecWord wn' wn' wMp' wPsi' (matColWord wn' wk wC')
      allTrueUnaryWord (fun st =>
        let wt := sndWord st
        let q := fst st
        let wn'' := fst q
        let wMp'' := fst (tailN 1 q)
        let wGj'' := fst (tailN 2 q)
        let wEv'' := tailN 3 q
        let wMtEv := intMatMulVecWord wn'' (listGetWord wt wMp'') wEv''
        if intDotWord wn'' wGj'' wMtEv == encodeInt 0 then [true] else [])
        wn' (pair wn' (pair wMp' (pair wGj' wEval)))
    else [true])
    wn (pair wn (pair wdA (pair wdV (pair wCbas (pair wMpows (pair wPsi wGj))))))

theorem checkAlg5ERowAnnihWord_spec {n : ℕ} (d_A d_V : ℕ) (M_mat C_bas : Matrix (Fin n) (Fin n) ℤ)
    (ψ : ℤ[X]) (hψ : ψ.natDegree ≤ n) (Gj : Fin n → ℤ) :
    (!(checkAlg5ERowAnnihWord (unary n) (unary d_A) (unary d_V)
        (encodeFinMatrix encodeInt C_bas)
        (intMatPowsListWord (unary n) (unary n) (encodeFinMatrix encodeInt M_mat))
        (Decision.encodeIntPoly n ψ) (encodeFinVec encodeInt Gj)).isEmpty) = true ↔
      (∀ k : Fin n, d_A ≤ k.val → k.val < d_A + d_V →
        ∀ t : Fin n,
          (∑ i : Fin n, Gj i * ((M_mat ^ t.val) *ᵥ
            VerifiersB.intPolyEvalMatVec M_mat ψ (fun i0 => C_bas i0 k)) i) = 0) := by
  unfold checkAlg5ERowAnnihWord
  rw [allTrueUnaryWord_spec]
  refine forall_congr' fun k => ?_
  simp only [fst_pair, sndWord_pair, tailN_succ, tailN_zero, unary_add_u,
    unaryLeWord_eq, unaryLtWord_eq, length_unary, not_isEmpty_boolWord]
  by_cases hcond : d_A ≤ k.val ∧ k.val < d_A + d_V
  · have h1 : (decide (d_A ≤ k.val) && decide (k.val < d_A + d_V)) = true := by
      simp [hcond.1, hcond.2]
    rw [if_pos h1, matColWord_encodeFinMatrix, intPolyEvalMatVecWord_spec M_mat ψ hψ,
      allTrueUnaryWord_spec]
    simp only [fst_pair, sndWord_pair, tailN_succ, tailN_zero, intMatPowsListWord_encode]
    have ht_iff : (∀ t : Fin n, (!(if intDotWord (unary n) (encodeFinVec encodeInt Gj)
        (intMatMulVecWord (unary n)
          (listGetWord (unary t.val) (encodeList (encodeFinMatrix encodeInt)
            (List.ofFn fun u : Fin (n + 1) => M_mat ^ u.val)))
          (encodeFinVec encodeInt (VerifiersB.intPolyEvalMatVec M_mat ψ (fun i0 => C_bas i0 k)))) == encodeInt 0
        then [true] else []).isEmpty) = true) ↔
        ∀ t : Fin n, (∑ i : Fin n, Gj i * ((M_mat ^ t.val) *ᵥ
          VerifiersB.intPolyEvalMatVec M_mat ψ (fun i0 => C_bas i0 k)) i) = 0 := by
      refine forall_congr' fun t => ?_
      have hMt : listGetWord (unary t.val)
          (encodeList (encodeFinMatrix encodeInt) (List.ofFn fun u : Fin (n + 1) => M_mat ^ u.val)) =
          encodeFinMatrix encodeInt (M_mat ^ t.val) := by
        rw [encodeList_eq_encodeList_id, listGetWord_encodeList t.val _ (by simp [Nat.lt_succ_of_lt t.isLt]),
          List.getElem_map, List.getElem_ofFn]
      rw [hMt, intMatMulVecWord_encodeFin, intDotWord_encodeFinVec, not_isEmpty_ite_bool, beq_iff_eq]
      exact ⟨fun h => encodeInt_injective h, fun h => congrArg encodeInt h⟩
    rw [ht_iff]
    exact ⟨fun h _ _ => h, fun h => h hcond.1 hcond.2⟩
  · have h1 : (decide (d_A ≤ k.val) && decide (k.val < d_A + d_V)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      exact not_and_or.mp hcond
    rw [if_neg (by rw [h1]; exact Bool.false_ne_true)]
    simp only [List.isEmpty_cons, Bool.not_false, true_iff]
    intro hA hV; exact (hcond ⟨hA, hV⟩).elim

theorem polyTime_checkAlg5ERowAnnih (kit : PolyTimeKit)
    {fn fdA fdV fCbas fMpows fPsi fGj : Word → Word}
    (hn : TMPolyTime fn) (hdA : TMPolyTime fdA) (hdV : TMPolyTime fdV)
    (hCbas : TMPolyTime fCbas) (hMpows : TMPolyTime fMpows) (hPsi : TMPolyTime fPsi)
    (hGj : TMPolyTime fGj) :
    TMPolyTime (fun x => checkAlg5ERowAnnihWord (fn x) (fdA x) (fdV x) (fCbas x) (fMpows x) (fPsi x) (fGj x)) := by
  have hInnerElem : TMPolyTime (fun st =>
      let wt := sndWord st
      let q := fst st
      let wn'' := fst q
      let wMp'' := fst (tailN 1 q)
      let wGj'' := fst (tailN 2 q)
      let wEv'' := tailN 3 q
      let wMtEv := intMatMulVecWord wn'' (listGetWord wt wMp'') wEv''
      if intDotWord wn'' wGj'' wMtEv == encodeInt 0 then [true] else []) := by
    have hwt := kit.snd
    have hq := kit.fst
    have hwn'' := kit.comp kit.fst hq
    have hwMp'' := kit.comp kit.fst (polyTime_tailN kit 1 hq)
    have hwGj'' := kit.comp kit.fst (polyTime_tailN kit 2 hq)
    have hwEv'' := polyTime_tailN kit 3 hq
    have hwMtEv := polyTime_intMatMulVec kit hwn'' (polyTime_listGet kit hwt hwMp'') hwEv''
    have hdot := polyTime_intDot kit hwn'' hwGj'' hwMtEv
    refine tmpoly_congr (fun st => ?_)
      (kit.ite (kit.wordEq hdot (kit.const (encodeInt 0))) (kit.const [true]) (kit.const []))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have hOuterElem : TMPolyTime (fun sk =>
      let wk := sndWord sk
      let p := fst sk
      let wn' := fst p
      let wdA' := fst (tailN 1 p)
      let wdV' := fst (tailN 2 p)
      let wC' := fst (tailN 3 p)
      let wMp' := fst (tailN 4 p)
      let wPsi' := fst (tailN 5 p)
      let wGj' := tailN 6 p
      if !(unaryLeWord wdA' wk).isEmpty && !(unaryLtWord wk (wdA' ++ wdV')).isEmpty then
        let wEval := intPolyEvalMatVecWord wn' wn' wMp' wPsi' (matColWord wn' wk wC')
        allTrueUnaryWord (fun st =>
          let wt := sndWord st
          let q := fst st
          let wn'' := fst q
          let wMp'' := fst (tailN 1 q)
          let wGj'' := fst (tailN 2 q)
          let wEv'' := tailN 3 q
          let wMtEv := intMatMulVecWord wn'' (listGetWord wt wMp'') wEv''
          if intDotWord wn'' wGj'' wMtEv == encodeInt 0 then [true] else [])
          wn' (pair wn' (pair wMp' (pair wGj' wEval)))
      else [true]) := by
    have hwk := kit.snd
    have hp := kit.fst
    have hwn' := kit.comp kit.fst hp
    have hwdA' := kit.comp kit.fst (polyTime_tailN kit 1 hp)
    have hwdV' := kit.comp kit.fst (polyTime_tailN kit 2 hp)
    have hwC' := kit.comp kit.fst (polyTime_tailN kit 3 hp)
    have hwMp' := kit.comp kit.fst (polyTime_tailN kit 4 hp)
    have hwPsi' := kit.comp kit.fst (polyTime_tailN kit 5 hp)
    have hwGj' := polyTime_tailN kit 6 hp
    have hguard := polyTime_and kit (VerifiersB.polyTime_unaryLe kit hwdA' hwk)
      (polyTime_unaryLt kit hwk (kit.append hwdA' hwdV'))
    have hwEval := polyTime_intPolyEvalMatVec kit hwn' hwn' hwMp' hwPsi'
      (polyTime_matCol kit hwn' hwk hwC')
    have hbody := polyTime_allTrueUnary kit hInnerElem hwn'
      (kit.pair_fun hwn' (kit.pair_fun hwMp' (kit.pair_fun hwGj' hwEval)))
    refine tmpoly_congr (fun sk => ?_) (kit.ite hguard hbody (kit.const [true]))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]
  exact polyTime_allTrueUnary kit hOuterElem hn
    (kit.pair_fun hn (kit.pair_fun hdA (kit.pair_fun hdV
      (kit.pair_fun hCbas (kit.pair_fun hMpows (kit.pair_fun hPsi hGj))))))

/-! ## Section 3: Degree Lemmas and `inPoly - d_poly` Word Builder -/

private lemma evenSquarePoly_natDegree_le (Q : ℤ[X]) :
    (VerifiersB.evenSquarePoly Q).natDegree ≤ Q.natDegree := by
  unfold VerifiersB.evenSquarePoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk_lt : k < Q.natDegree + 1 := Finset.mem_range.mp hk
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private lemma certChainMat_natDegree_le {n : ℕ} (M_mat C_bas : Matrix (Fin n) (Fin n) ℤ)
    (d_A k : ℕ) (i l : Fin n) :
    (VerifiersB.certChainMat M_mat C_bas d_A k i l).natDegree ≤ k := by
  unfold VerifiersB.certChainMat
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s _ => ?_
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

private lemma alg5InPoly_deg_le {n D_max : ℕ} (G : Fin n → ℤ) (M_mat C_bas : Matrix (Fin n) (Fin n) ℤ)
    (d_A d_V k_ord : ℕ) (hk : k_ord < n) (w_poly : Fin n → ℤ[X])
    (hw : ∀ l : Fin n, (w_poly l).natDegree ≤ D_max) :
    (∑ l : Fin n, if l.val < d_V then
      (∑ i : Fin n, Polynomial.C (G i) * VerifiersB.certChainMat M_mat C_bas d_A k_ord i l) * w_poly l
      else 0).natDegree ≤ n + D_max := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  split_ifs
  · have hsum_deg : (∑ i : Fin n, Polynomial.C (G i) * VerifiersB.certChainMat M_mat C_bas d_A k_ord i l).natDegree ≤ n := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      exact (Polynomial.natDegree_C_mul_le _ _).trans ((certChainMat_natDegree_le M_mat C_bas d_A k_ord i l).trans hk.le)
    exact (Polynomial.natDegree_mul_le).trans (Nat.add_le_add hsum_deg (hw l))
  · simp

private def alg5ChainSumLWord (wn wdA wCbas wMpows wPas wGj wOrd wl : Word) : Word :=
  let wChainList := ofFnUnaryWithWord (fun si =>
    let wi := sndWord si
    let q := fst si
    let wn'' := fst q
    let wdA'' := fst (tailN 1 q)
    let wC'' := fst (tailN 2 q)
    let wMp'' := fst (tailN 3 q)
    let wPas'' := fst (tailN 4 q)
    let wGj'' := fst (tailN 5 q)
    let wOrd'' := fst (tailN 6 q)
    let wl'' := tailN 7 q
    let wGji := intPolyConstWord wn'' (listGetWord wi wGj'')
    let wCh := certChainEntryWord wn'' wn'' wMp'' wC'' wdA'' wOrd'' wPas'' wi wl''
    intPolyMulWord wn'' wGji wCh)
    wn (pair wn (pair wdA (pair wCbas (pair wMpows (pair wPas (pair wGj (pair wOrd wl)))))))
  intPolySumListWord wn wChainList

private lemma alg5ChainSumLWord_spec {n : ℕ} (M_mat C_bas : Matrix (Fin n) (Fin n) ℤ)
    (d_A : ℕ) (Gj : Fin n → ℤ) (k_ord l : Fin n) :
    alg5ChainSumLWord (unary n) (unary d_A) (encodeFinMatrix encodeInt C_bas)
        (intMatPowsListWord (unary n) (unary k_ord.val) (encodeFinMatrix encodeInt M_mat))
        (pascalRowWord (unary k_ord.val)) (encodeFinVec encodeInt Gj)
        (unary k_ord.val) (unary l.val) =
      Decision.encodeIntPoly n
        (∑ i : Fin n, Polynomial.C (Gj i) * VerifiersB.certChainMat M_mat C_bas d_A k_ord.val i l) := by
  unfold alg5ChainSumLWord
  rw [ofFnUnaryWithWord_eq]
  have hChain : encodeList id ((List.finRange n).map (fun i : Fin n =>
      (fun si =>
        let wi := sndWord si
        let q := fst si
        let wn'' := fst q
        let wdA'' := fst (tailN 1 q)
        let wC'' := fst (tailN 2 q)
        let wMp'' := fst (tailN 3 q)
        let wPas'' := fst (tailN 4 q)
        let wGj'' := fst (tailN 5 q)
        let wOrd'' := fst (tailN 6 q)
        let wl'' := tailN 7 q
        let wGji := intPolyConstWord wn'' (listGetWord wi wGj'')
        let wCh := certChainEntryWord wn'' wn'' wMp'' wC'' wdA'' wOrd'' wPas'' wi wl''
        intPolyMulWord wn'' wGji wCh)
        (pair (pair (unary n) (pair (unary d_A) (pair (encodeFinMatrix encodeInt C_bas)
          (pair (intMatPowsListWord (unary n) (unary k_ord.val) (encodeFinMatrix encodeInt M_mat))
            (pair (pascalRowWord (unary k_ord.val))
              (pair (encodeFinVec encodeInt Gj) (pair (unary k_ord.val) (unary l.val))))))))
          (unary i.val)))) =
      encodeList (Decision.encodeIntPoly n) (List.ofFn fun i : Fin n =>
        Polynomial.C (Gj i) * VerifiersB.certChainMat M_mat C_bas d_A k_ord.val i l) := by
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro i _
    dsimp only
    simp only [fst_pair, sndWord_pair, tailN_succ, tailN_zero, Function.comp_apply,
      listGetWord_encodeFinVec, intPolyConstWord_encodeInt,
      certChainEntryWord_spec M_mat C_bas d_A k_ord.val k_ord.isLt.le i l]
    have hc_deg : (Polynomial.C (Gj i)).natDegree ≤ n :=
      (Polynomial.natDegree_C _).le.trans (Nat.zero_le _)
    have hch_deg : (VerifiersB.certChainMat M_mat C_bas d_A k_ord.val i l).natDegree ≤ n :=
      (certChainMat_natDegree_le M_mat C_bas d_A k_ord.val i l).trans k_ord.isLt.le
    have hprod_deg : (Polynomial.C (Gj i) * VerifiersB.certChainMat M_mat C_bas d_A k_ord.val i l).natDegree ≤ n :=
      (Polynomial.natDegree_C_mul_le _ _).trans hch_deg
    exact intPolyMulWord_encodeIntPoly hprod_deg hc_deg hch_deg
  rw [hChain, intPolySumListWord_encodeList, List.sum_ofFn]

private lemma polyTime_alg5ChainSumL (kit : PolyTimeKit)
    {fn fdA fCbas fMpows fPas fGj fOrd fl : Word → Word}
    (hn : TMPolyTime fn) (hdA : TMPolyTime fdA) (hCbas : TMPolyTime fCbas)
    (hMpows : TMPolyTime fMpows) (hPas : TMPolyTime fPas) (hGj : TMPolyTime fGj)
    (hOrd : TMPolyTime fOrd) (hl : TMPolyTime fl) :
    TMPolyTime (fun x => alg5ChainSumLWord (fn x) (fdA x) (fCbas x) (fMpows x)
      (fPas x) (fGj x) (fOrd x) (fl x)) := by
  have hElem : TMPolyTime (fun si =>
      let wi := sndWord si
      let q := fst si
      let wn'' := fst q
      let wdA'' := fst (tailN 1 q)
      let wC'' := fst (tailN 2 q)
      let wMp'' := fst (tailN 3 q)
      let wPas'' := fst (tailN 4 q)
      let wGj'' := fst (tailN 5 q)
      let wOrd'' := fst (tailN 6 q)
      let wl'' := tailN 7 q
      let wGji := intPolyConstWord wn'' (listGetWord wi wGj'')
      let wCh := certChainEntryWord wn'' wn'' wMp'' wC'' wdA'' wOrd'' wPas'' wi wl''
      intPolyMulWord wn'' wGji wCh) := by
    have hwi := kit.snd
    have hq := kit.fst
    have hwn'' := kit.comp kit.fst hq
    have hwdA'' := kit.comp kit.fst (polyTime_tailN kit 1 hq)
    have hwC'' := kit.comp kit.fst (polyTime_tailN kit 2 hq)
    have hwMp'' := kit.comp kit.fst (polyTime_tailN kit 3 hq)
    have hwPas'' := kit.comp kit.fst (polyTime_tailN kit 4 hq)
    have hwGj'' := kit.comp kit.fst (polyTime_tailN kit 5 hq)
    have hwOrd'' := kit.comp kit.fst (polyTime_tailN kit 6 hq)
    have hwl'' := polyTime_tailN kit 7 hq
    exact polyTime_intPolyMul kit hwn''
      (polyTime_intPolyConst kit hwn'' (polyTime_listGet kit hwi hwGj''))
      (polyTime_certChainEntry kit hwn'' hwn'' hwMp'' hwC'' hwdA'' hwOrd'' hwPas'' hwi hwl'')
  exact polyTime_intPolySumList kit hn (polyTime_ofFnUnaryWith2 kit hElem hn
    (kit.pair_fun hn (kit.pair_fun hdA (kit.pair_fun hCbas
      (kit.pair_fun hMpows (kit.pair_fun hPas (kit.pair_fun hGj (kit.pair_fun hOrd hl))))))))

/-- Build `encodeIntPoly (D_st + 1) (inPoly - d_poly)`. -/
def alg5InPolyDiffWord (wn wDst wdA wdV wCbas wM wGj wOrd wwVec wdPoly : Word) : Word :=
  let wDst1 := true :: wDst
  let wMpows := intMatPowsListWord wn wOrd wM
  let wPas := pascalRowWord wOrd
  let wTerms := ofFnUnaryWithWord (fun sl =>
    let wl := sndWord sl
    let p := fst sl
    let wn' := fst p
    let wDst1' := fst (tailN 1 p)
    let wdA' := fst (tailN 2 p)
    let wdV' := fst (tailN 3 p)
    let wC' := fst (tailN 4 p)
    let wMp' := fst (tailN 5 p)
    let wPas' := fst (tailN 6 p)
    let wGj' := fst (tailN 7 p)
    let wOrd' := fst (tailN 8 p)
    let wwVec' := tailN 9 p
    if !(unaryLtWord wl wdV').isEmpty then
      let wChainL := intPolyLiftWord wDst1' (alg5ChainSumLWord wn' wdA' wC' wMp' wPas' wGj' wOrd' wl)
      let wwL := intPolyLiftWord wDst1' (listGetWord wl wwVec')
      intPolyMulWord wDst1' wChainL wwL
    else intPolyConstWord wDst1' (encodeInt 0))
    wn (pair wn (pair wDst1 (pair wdA (pair wdV (pair wCbas (pair wMpows (pair wPas (pair wGj (pair wOrd wwVec)))))))))
  let wInPoly := intPolySumListWord wDst1 wTerms
  let wdL := intPolyLiftWord wDst1 wdPoly
  intPolySubWord wDst1 wInPoly wdL

theorem alg5InPolyDiffWord_spec {n D_max : ℕ} (M_mat C_bas : Matrix (Fin n) (Fin n) ℤ)
    (d_A d_V : ℕ) (Gj : Fin n → ℤ) (k_ord : Fin n)
    (w_poly : Fin n → ℤ[X]) (d_poly : ℤ[X])
    (hw : ∀ l : Fin n, (w_poly l).natDegree ≤ D_max) (hd : d_poly.natDegree ≤ D_max) :
    alg5InPolyDiffWord (unary n) (unary (alg5SturmDeg n D_max)) (unary d_A) (unary d_V)
        (encodeFinMatrix encodeInt C_bas) (encodeFinMatrix encodeInt M_mat)
        (encodeFinVec encodeInt Gj) (unary k_ord.val)
        (encodeFinVec (Decision.encodeIntPoly D_max) w_poly)
        (Decision.encodeIntPoly D_max d_poly) =
      Decision.encodeIntPoly (alg5SturmDeg n D_max + 1)
        ((∑ l : Fin n, if l.val < d_V then
          (∑ i : Fin n, Polynomial.C (Gj i) * VerifiersB.certChainMat M_mat C_bas d_A k_ord.val i l) * w_poly l
          else 0) - d_poly) := by
  let D_st := alg5SturmDeg n D_max
  have hk_le : k_ord.val ≤ n := k_ord.isLt.le
  have hDst_sum : n + D_max ≤ D_st + 1 := by simp only [D_st, alg5SturmDeg]; omega
  have hw_le_Dst : ∀ l : Fin n, (w_poly l).natDegree ≤ D_st + 1 := fun l => (hw l).trans (by omega)
  unfold alg5InPolyDiffWord
  dsimp only
  rw [show true :: unary D_st = unary (D_st + 1) from rfl, ofFnUnaryWithWord_eq]
  have hTerms : encodeList id ((List.finRange n).map (fun l : Fin n =>
      (fun sl =>
        let wl := sndWord sl
        let p := fst sl
        let wn' := fst p
        let wDst1' := fst (tailN 1 p)
        let wdA' := fst (tailN 2 p)
        let wdV' := fst (tailN 3 p)
        let wC' := fst (tailN 4 p)
        let wMp' := fst (tailN 5 p)
        let wPas' := fst (tailN 6 p)
        let wGj' := fst (tailN 7 p)
        let wOrd' := fst (tailN 8 p)
        let wwVec' := tailN 9 p
        if !(unaryLtWord wl wdV').isEmpty then
          let wChainL := intPolyLiftWord wDst1' (alg5ChainSumLWord wn' wdA' wC' wMp' wPas' wGj' wOrd' wl)
          let wwL := intPolyLiftWord wDst1' (listGetWord wl wwVec')
          intPolyMulWord wDst1' wChainL wwL
        else intPolyConstWord wDst1' (encodeInt 0))
        (pair (pair (unary n) (pair (unary (D_st + 1)) (pair (unary d_A) (pair (unary d_V)
          (pair (encodeFinMatrix encodeInt C_bas)
            (pair (intMatPowsListWord (unary n) (unary k_ord.val) (encodeFinMatrix encodeInt M_mat))
              (pair (pascalRowWord (unary k_ord.val))
                (pair (encodeFinVec encodeInt Gj)
                  (pair (unary k_ord.val) (encodeFinVec (Decision.encodeIntPoly D_max) w_poly))))))))))
          (unary l.val)))) =
      encodeList (Decision.encodeIntPoly (D_st + 1)) (List.ofFn fun l : Fin n =>
        if l.val < d_V then
          (∑ i : Fin n, Polynomial.C (Gj i) * VerifiersB.certChainMat M_mat C_bas d_A k_ord.val i l) * w_poly l
        else 0) := by
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro l _
    dsimp only
    simp only [fst_pair, sndWord_pair, tailN_succ, tailN_zero, unaryLtWord_eq, length_unary,
      not_isEmpty_boolWord, decide_eq_true_eq, Function.comp_apply]
    by_cases hlt : l.val < d_V
    · rw [if_pos hlt, if_pos hlt, alg5ChainSumLWord_spec M_mat C_bas d_A Gj k_ord l]
      have hsum_deg : (∑ i : Fin n, Polynomial.C (Gj i) * VerifiersB.certChainMat M_mat C_bas d_A k_ord.val i l).natDegree ≤ n := by
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
        exact (Polynomial.natDegree_C_mul_le _ _).trans ((certChainMat_natDegree_le M_mat C_bas d_A k_ord.val i l).trans hk_le)
      rw [intPolyLiftWord_encodeIntPoly _ hsum_deg,
        listGetWord_encodeFinVec (Decision.encodeIntPoly D_max) w_poly l,
        intPolyLiftWord_encodeIntPoly _ (hw l)]
      have hmul_deg : ((∑ i : Fin n, Polynomial.C (Gj i) * VerifiersB.certChainMat M_mat C_bas d_A k_ord.val i l) * w_poly l).natDegree ≤ D_st + 1 :=
        (Polynomial.natDegree_mul_le).trans ((Nat.add_le_add hsum_deg (hw l)).trans hDst_sum)
      exact intPolyMulWord_encodeIntPoly hmul_deg (hsum_deg.trans (by simp [D_st, alg5SturmDeg]; omega)) (hw_le_Dst l)
    · rw [if_neg hlt, if_neg hlt, intPolyConstWord_encodeInt, map_zero]
  rw [hTerms, intPolySumListWord_encodeList, List.sum_ofFn,
    intPolyLiftWord_encodeIntPoly _ hd, intPolySubWord_encodeIntPoly]

theorem polyTime_alg5InPolyDiff (kit : PolyTimeKit)
    {fn fDst fdA fdV fCbas fM fGj fOrd fwVec fdPoly : Word → Word}
    (hn : TMPolyTime fn) (hDst : TMPolyTime fDst) (hdA : TMPolyTime fdA) (hdV : TMPolyTime fdV)
    (hCbas : TMPolyTime fCbas) (hM : TMPolyTime fM) (hGj : TMPolyTime fGj)
    (hOrd : TMPolyTime fOrd) (hwVec : TMPolyTime fwVec) (hdPoly : TMPolyTime fdPoly) :
    TMPolyTime (fun x => alg5InPolyDiffWord (fn x) (fDst x) (fdA x) (fdV x) (fCbas x) (fM x)
      (fGj x) (fOrd x) (fwVec x) (fdPoly x)) := by
  have hTermElem : TMPolyTime (fun sl =>
      let wl := sndWord sl
      let p := fst sl
      let wn' := fst p
      let wDst1' := fst (tailN 1 p)
      let wdA' := fst (tailN 2 p)
      let wdV' := fst (tailN 3 p)
      let wC' := fst (tailN 4 p)
      let wMp' := fst (tailN 5 p)
      let wPas' := fst (tailN 6 p)
      let wGj' := fst (tailN 7 p)
      let wOrd' := fst (tailN 8 p)
      let wwVec' := tailN 9 p
      if !(unaryLtWord wl wdV').isEmpty then
        let wChainL := intPolyLiftWord wDst1' (alg5ChainSumLWord wn' wdA' wC' wMp' wPas' wGj' wOrd' wl)
        let wwL := intPolyLiftWord wDst1' (listGetWord wl wwVec')
        intPolyMulWord wDst1' wChainL wwL
      else intPolyConstWord wDst1' (encodeInt 0)) := by
    have hwl := kit.snd
    have hp := kit.fst
    have hwn' := kit.comp kit.fst hp
    have hwDst1' := kit.comp kit.fst (polyTime_tailN kit 1 hp)
    have hwdA' := kit.comp kit.fst (polyTime_tailN kit 2 hp)
    have hwdV' := kit.comp kit.fst (polyTime_tailN kit 3 hp)
    have hwC' := kit.comp kit.fst (polyTime_tailN kit 4 hp)
    have hwMp' := kit.comp kit.fst (polyTime_tailN kit 5 hp)
    have hwPas' := kit.comp kit.fst (polyTime_tailN kit 6 hp)
    have hwGj' := kit.comp kit.fst (polyTime_tailN kit 7 hp)
    have hwOrd' := kit.comp kit.fst (polyTime_tailN kit 8 hp)
    have hwwVec' := polyTime_tailN kit 9 hp
    have hChainL := polyTime_intPolyLift kit hwDst1'
      (polyTime_alg5ChainSumL kit hwn' hwdA' hwC' hwMp' hwPas' hwGj' hwOrd' hwl)
    have hwwL := polyTime_intPolyLift kit hwDst1' (polyTime_listGet kit hwl hwwVec')
    have hBody := polyTime_intPolyMul kit hwDst1' hChainL hwwL
    have hZero := polyTime_intPolyConst kit hwDst1' (kit.const (encodeInt 0))
    refine tmpoly_congr (fun sl => ?_) (kit.ite (polyTime_unaryLt kit hwl hwdV') hBody hZero)
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have hwDst1 := kit.comp (kit.cons true) hDst
  have hwMpows := polyTime_intMatPowsList kit hn hOrd hM
  have hwPas := polyTime_pascalRow kit hOrd
  have hwTerms := polyTime_ofFnUnaryWith2 kit hTermElem hn
    (kit.pair_fun hn (kit.pair_fun hwDst1 (kit.pair_fun hdA (kit.pair_fun hdV
      (kit.pair_fun hCbas (kit.pair_fun hwMpows (kit.pair_fun hwPas (kit.pair_fun hGj
        (kit.pair_fun hOrd hwVec)))))))))
  have hwInPoly := polyTime_intPolySumList kit hwDst1 hwTerms
  have hwdL := polyTime_intPolyLift kit hwDst1 hdPoly
  exact polyTime_intPolySub kit hwDst1 hwInPoly hwdL

/-! ## Section 4: `E`-Row Spectral / Sturm Word Checker & Top-Level `checkAlg5Word` -/

private def checkAlg5RestWord (wDst wKrest wPsiRest wa2 wb2 wWKrestInt wWKrestRay : Word) : Word :=
  let wDegRest := intPolyDegUnaryWord wPsiRest
  if wDegRest.isEmpty then [true]
  else
    let wKrestL := intPolyLiftWord (true :: wDst) wKrest
    if !(intMatCharpolyEqWord (unaryMulWord wDegRest wDegRest) wKrest (localKronMatWord wPsiRest)).isEmpty &&
       !(intervalNoRootsWord wDst wKrestL wa2 wb2 wWKrestInt).isEmpty &&
       !(rayNoRootsGeWord wDst wKrestL wb2 wWKrestRay).isEmpty
    then [true] else []

private lemma polyTime_checkAlg5Rest (kit : PolyTimeKit)
    {fDst fKrest fPsiRest fa2 fb2 fWKrestInt fWKrestRay : Word → Word}
    (hDst : TMPolyTime fDst) (hKrest : TMPolyTime fKrest) (hPsiRest : TMPolyTime fPsiRest)
    (ha2 : TMPolyTime fa2) (hb2 : TMPolyTime fb2)
    (hWKrestInt : TMPolyTime fWKrestInt) (hWKrestRay : TMPolyTime fWKrestRay) :
    TMPolyTime (fun x => checkAlg5RestWord (fDst x) (fKrest x) (fPsiRest x)
      (fa2 x) (fb2 x) (fWKrestInt x) (fWKrestRay x)) := by
  have wDegRest := polyTime_intPolyDegUnary kit hPsiRest
  have wKrestL := polyTime_intPolyLift kit (kit.comp (kit.cons true) hDst) hKrest
  have hcond := polyTime_and kit
    (polyTime_intMatCharpolyEq kit (polyTime_unaryMul kit wDegRest wDegRest) hKrest
      (polyTime_localKronMat kit hPsiRest))
    (polyTime_and kit (polyTime_intervalNoRoots kit hDst wKrestL ha2 hb2 hWKrestInt)
      (polyTime_rayNoRootsGe kit hDst wKrestL hb2 hWKrestRay))
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (kit.comp kit.isEmpty wDegRest) (kit.const [true]) (kit.ite hcond (kit.const [true]) (kit.const [])))
  unfold checkAlg5RestWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private def checkAlg5EqWord (wDst wn wp_r wKeq wPsiEq wa2 wb2 wWKeqInt wWKeqRay : Word) : Word :=
  let wDegEq := intPolyDegUnaryWord wPsiEq
  if wDegEq.isEmpty then [true]
  else
    let wDst1 := true :: wDst
    let wKeqL := intPolyLiftWord wDst1 wKeq
    let wProdKeq := intPolyMulWord wDst1 (intPolyLiftWord wDst1 (evenSquarePolyWord wn wp_r)) wKeqL
    if !(intMatCharpolyEqWord (unaryMulWord wDegEq wDegEq) wKeq (localKronMatWord wPsiEq)).isEmpty &&
       !(intervalAtMostOneRootWord wDst wProdKeq wa2 wb2 wWKeqInt).isEmpty &&
       !(rayNoRootsGeWord wDst wKeqL wb2 wWKeqRay).isEmpty
    then [true] else []

private lemma polyTime_checkAlg5Eq (kit : PolyTimeKit)
    {fDst fn fp_r fKeq fPsiEq fa2 fb2 fWKeqInt fWKeqRay : Word → Word}
    (hDst : TMPolyTime fDst) (hn : TMPolyTime fn) (hp_r : TMPolyTime fp_r)
    (hKeq : TMPolyTime fKeq) (hPsiEq : TMPolyTime fPsiEq)
    (ha2 : TMPolyTime fa2) (hb2 : TMPolyTime fb2)
    (hWKeqInt : TMPolyTime fWKeqInt) (hWKeqRay : TMPolyTime fWKeqRay) :
    TMPolyTime (fun x => checkAlg5EqWord (fDst x) (fn x) (fp_r x) (fKeq x) (fPsiEq x)
      (fa2 x) (fb2 x) (fWKeqInt x) (fWKeqRay x)) := by
  have wDegEq := polyTime_intPolyDegUnary kit hPsiEq
  have wDst1 := kit.comp (kit.cons true) hDst
  have wKeqL := polyTime_intPolyLift kit wDst1 hKeq
  have wProdKeq := polyTime_intPolyMul kit wDst1
    (polyTime_intPolyLift kit wDst1 (polyTime_evenSquarePoly kit hn hp_r)) wKeqL
  have hcond := polyTime_and kit
    (polyTime_intMatCharpolyEq kit (polyTime_unaryMul kit wDegEq wDegEq) hKeq
      (polyTime_localKronMat kit hPsiEq))
    (polyTime_and kit (polyTime_intervalAtMostOneRoot kit hDst wProdKeq ha2 hb2 hWKeqInt)
      (polyTime_rayNoRootsGe kit hDst wKeqL hb2 hWKeqRay))
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (kit.comp kit.isEmpty wDegEq) (kit.const [true]) (kit.ite hcond (kit.const [true]) (kit.const [])))
  unfold checkAlg5EqWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-- Spectral/Kronecker/Sturm check for an E-row `wjEntry` (`σ_isE j = true`). -/
def checkAlg5ERowWord (wn wDst wdA wdV wCbas wmRoots wRootsVec wGj wMpows wM wjEntry : Word) : Word :=
  let wIdx := fst (tailN 1 wjEntry)
  if wn.isEmpty || (unaryLtWord wIdx wmRoots).isEmpty then []
  else
    let wDst1 := true :: wDst
    let wOrd := fst (tailN 2 wjEntry)
    let wPsi := fst (tailN 3 wjEntry)
    let wPsiRest := fst (tailN 4 wjEntry)
    let wPsiEq := fst (tailN 5 wjEntry)
    let wPsiDiv := fst (tailN 6 wjEntry)
    let wUsq := fst (tailN 7 wjEntry)
    let wVsq := fst (tailN 8 wjEntry)
    let wCsq := fst (tailN 9 wjEntry)
    let wKrest := fst (tailN 10 wjEntry)
    let wKeq := fst (tailN 11 wjEntry)
    let wWKrestInt := fst (tailN 12 wjEntry)
    let wWKrestRay := fst (tailN 13 wjEntry)
    let wWKeqInt := fst (tailN 14 wjEntry)
    let wWKeqRay := fst (tailN 15 wjEntry)
    let wWInPos := tailN 16 wjEntry
    let wRoot := listGetWord wIdx wRootsVec
    let wp_r := fst wRoot
    let wa_r := fst (tailN 2 wRoot)
    let wb_r := fst (tailN 3 wRoot)
    let wwVec := fst (tailN 5 wRoot)
    let wdPoly := fst (tailN 6 wRoot)
    let cMonic := !(intPolyMonicWord wPsi).isEmpty &&
      !(intPolyMonicWord wPsiRest).isEmpty &&
      !(intPolyMonicWord wPsiEq).isEmpty
    let cAnnih := !(checkAlg5ERowAnnihWord wn wdA wdV wCbas wMpows wPsi wGj).isEmpty
    let wZ := intPolyConstWord wDst1 (encodeInt 0)
    let wEqPow := intPolyPowUnaryWord wDst1 (true :: wOrd) (intPolyLiftWord wDst1 wPsiEq)
    let cDiv := !(intPolyId2ProdEqWord wDst1
      (intPolyLiftWord wDst1 wPsi) (intPolyLiftWord wDst1 wPsiDiv)
      wZ wZ (intPolyLiftWord wDst1 wPsiRest) wEqPow).isEmpty
    let cSq := !(natLtWord (encodeNat 0) wCsq).isEmpty &&
      !(intPolyId2ProdEqWord wn wUsq wPsiEq wVsq (intPolyDerivWord wn wPsiEq)
        (intPolyConstWord wn (intOfNatWord wCsq)) (intPolyConstWord wn (encodeInt 1))).isEmpty
    let wa2 := ratMulWord wa_r wa_r
    let wb2 := ratMulWord wb_r wb_r
    let cRest := !(checkAlg5RestWord wDst wKrest wPsiRest wa2 wb2 wWKrestInt wWKrestRay).isEmpty
    let cEq := !(checkAlg5EqWord wDst wn wp_r wKeq wPsiEq wa2 wb2 wWKeqInt wWKeqRay).isEmpty
    let wInDiff := alg5InPolyDiffWord wn wDst wdA wdV wCbas wM wGj wOrd wwVec wdPoly
    let cIn := !(intervalPosOnWord wDst wInDiff wa_r wb_r wWInPos).isEmpty
    if cMonic && cAnnih && cDiv && cSq && cRest && cEq && cIn then [true] else []

theorem checkAlg5ERowWord_spec {n r D_max : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (j : Fin r)
    (hp_deg : ∀ idx : Fin n, idx.val < C.m_roots → (C.roots_p idx).natDegree ≤ n)
    (hw_deg : ∀ idx : Fin n, idx.val < C.m_roots → ∀ l : Fin n, (C.roots_w_poly idx l).natDegree ≤ D_max)
    (hd_deg : ∀ idx : Fin n, idx.val < C.m_roots → (C.roots_d_poly idx).natDegree ≤ D_max)
    (hψ_deg : (C.ψ j).natDegree ≤ n)
    (hψ_rest_deg : (C.ψ_rest j).natDegree ≤ n)
    (hψ_eq_deg : (C.ψ_eq j).natDegree ≤ n)
    (hψ_div_deg : (C.ψ_div_quot j).natDegree ≤ D_max)
    (hU_deg : (C.U_sq j).natDegree ≤ n)
    (hV_deg : (C.V_sq j).natDegree ≤ n)
    (hK_rest_deg : (C.K_rest j).natDegree ≤ n * n)
    (hK_eq_deg : (C.K_eq j).natDegree ≤ n * n)
    (hW_Krest_int : Alg5SturmDegOk (alg5SturmDeg n D_max) (C.W_Krest_int j))
    (hW_Krest_ray : Alg5SturmDegOk (alg5SturmDeg n D_max) (C.W_Krest_ray j))
    (hW_Keq_int : Alg5SturmDegOk (alg5SturmDeg n D_max) (C.W_Keq_int j))
    (hW_Keq_ray : Alg5SturmDegOk (alg5SturmDeg n D_max) (C.W_Keq_ray j))
    (hW_in_pos : Alg5SturmDegOk (alg5SturmDeg n D_max) (C.W_in_pos j)) :
    (!(checkAlg5ERowWord (unary n) (unary (alg5SturmDeg n D_max)) (unary C.d_A) (unary C.d_V)
        (encodeFinMatrix encodeInt C.C_bas) (unary C.m_roots)
        (sndWord (alg5EncodeSub3 n r D_max C))
        (encodeFinVec encodeInt (VerifiersB.certGuardRow P C.M_mat j))
        (intMatPowsListWord (unary n) (unary n) (encodeFinMatrix encodeInt C.M_mat))
        (encodeFinMatrix encodeInt C.M_mat)
        (listGetWord (unary j.val) (alg5EncodeSub4 n r D_max C))).isEmpty) = true ↔
      (0 < n ∧
      (C.σ_rootIdx j).val < C.m_roots ∧
      let idx := C.σ_rootIdx j
      let k_ord := C.σ_order j
      let p_r := C.roots_p idx
      let a_r := C.roots_a idx
      let b_r := C.roots_b idx
      (C.ψ j).Monic ∧ (C.ψ_rest j).Monic ∧ (C.ψ_eq j).Monic ∧
      (∀ k : Fin n, C.d_A ≤ k.val → k.val < C.d_A + C.d_V →
        ∀ t : Fin n,
          (∑ i : Fin n, VerifiersB.certGuardRow P C.M_mat j i * ((C.M_mat ^ t.val) *ᵥ
            VerifiersB.intPolyEvalMatVec C.M_mat (C.ψ j) (fun i0 => C.C_bas i0 k)) i) = 0) ∧
      C.ψ j * C.ψ_div_quot j = C.ψ_rest j * (C.ψ_eq j) ^ (k_ord.val + 1) ∧
      0 < C.c_sq j ∧
      C.U_sq j * C.ψ_eq j + C.V_sq j * (C.ψ_eq j).derivative = Polynomial.C (C.c_sq j : ℤ) ∧
      ((C.ψ_rest j).natDegree = 0 ∨
        (0 < (C.ψ_rest j).natDegree ∧ C.K_rest j = (VerifiersB.monicKronMat (C.ψ_rest j)).charpoly ∧
         VerifiersB.IntervalNoRoots (C.K_rest j) (a_r ^ 2) (b_r ^ 2) (C.W_Krest_int j) ∧
         VerifiersB.RayNoRootsGe (C.K_rest j) (b_r ^ 2) (C.W_Krest_ray j))) ∧
      ((C.ψ_eq j).natDegree = 0 ∨
        (0 < (C.ψ_eq j).natDegree ∧ C.K_eq j = (VerifiersB.monicKronMat (C.ψ_eq j)).charpoly ∧
         VerifiersB.IntervalAtMostOneRoot (VerifiersB.evenSquarePoly p_r * C.K_eq j) (a_r ^ 2) (b_r ^ 2) (C.W_Keq_int j) ∧
         VerifiersB.RayNoRootsGe (C.K_eq j) (b_r ^ 2) (C.W_Keq_ray j))) ∧
      let inPoly : ℤ[X] := ∑ l : Fin n, if l.val < C.d_V then
        (∑ i : Fin n, Polynomial.C (VerifiersB.certGuardRow P C.M_mat j i) *
          VerifiersB.certChainMat C.M_mat C.C_bas C.d_A k_ord.val i l) *
          C.roots_w_poly idx l
        else 0
      VerifiersB.IntervalPosOn (inPoly - C.roots_d_poly idx) a_r b_r (C.W_in_pos j)) := by
  let D_st := alg5SturmDeg n D_max
  have hjEntry : listGetWord (unary j.val) (alg5EncodeSub4 n r D_max C) = alg5RowEntry n r D_max C j := by
    unfold alg5EncodeSub4
    exact listGetWord_encodeFinVec (alg5RowEntry n r D_max C) (fun x => x) j
  unfold checkAlg5ERowWord
  rw [hjEntry]
  dsimp only
  simp only [tailN_succ, tailN_zero, fst_pair, sndWord_pair, unaryLtWord_eq, length_unary]
  have hn_empty : (unary n).isEmpty = true ↔ n = 0 := by cases n <;> simp [unary]
  have hlt_empty : (boolWord (decide ((C.σ_rootIdx j).val < C.m_roots))).isEmpty = true ↔
      ¬ (C.σ_rootIdx j).val < C.m_roots := by
    by_cases h : (C.σ_rootIdx j).val < C.m_roots <;> simp [h]
  by_cases hGuard : 0 < n ∧ (C.σ_rootIdx j).val < C.m_roots
  · obtain ⟨hn_pos, hidx_lt⟩ := hGuard
    have hn_ne : (unary n).isEmpty = false := by
      rw [Bool.eq_false_iff, ne_eq, hn_empty]; omega
    have hidx_ne : (boolWord (decide ((C.σ_rootIdx j).val < C.m_roots))).isEmpty = false := by
      simp [hidx_lt]
    have hif_false : ((unary n).isEmpty || (boolWord (decide ((C.σ_rootIdx j).val < C.m_roots))).isEmpty) = false := by
      rw [hn_ne, hidx_ne]; rfl
    rw [if_neg (by rw [hif_false]; exact Bool.false_ne_true)]
    let idx := C.σ_rootIdx j
    let k_ord := C.σ_order j
    have hRoot : listGetWord (unary idx.val) (sndWord (alg5EncodeSub3 n r D_max C)) =
        alg5RootEntry n D_max C idx := by
      have hvec : sndWord (alg5EncodeSub3 n r D_max C) =
          encodeFinVec (alg5RootEntry n D_max C) (fun i => i) := by
        simp [alg5EncodeSub3]
      rw [hvec]
      exact listGetWord_encodeFinVec (alg5RootEntry n D_max C) (fun i => i) idx
    rw [hRoot]
    simp only [tailN_succ, tailN_zero, fst_pair, sndWord_pair]
    rw [not_isEmpty_ite_bool]
    simp only [Bool.and_eq_true, Bool.and_assoc]
    have hp_r_deg := hp_deg idx hidx_lt
    have hw_r_deg := hw_deg idx hidx_lt
    have hd_r_deg := hd_deg idx hidx_lt
    have hD_st1 : (true :: unary D_st) = unary (D_st + 1) := rfl
    have hn_le_Dst1 : n ≤ D_st + 1 := by simp only [D_st, alg5SturmDeg]; omega
    have hDmax_le_Dst1 : D_max ≤ D_st + 1 := by simp only [D_st, alg5SturmDeg]; omega
    have hn2_le_Dst1 : n * n ≤ D_st + 1 := by simp only [D_st, alg5SturmDeg]; omega
    have hMonic1 : (!(intPolyMonicWord (Decision.encodeIntPoly n (C.ψ j))).isEmpty) = true ↔ (C.ψ j).Monic :=
      intPolyMonicWord_encodeIntPoly (C.ψ j) hψ_deg
    have hMonic2 : (!(intPolyMonicWord (Decision.encodeIntPoly n (C.ψ_rest j))).isEmpty) = true ↔ (C.ψ_rest j).Monic :=
      intPolyMonicWord_encodeIntPoly (C.ψ_rest j) hψ_rest_deg
    have hMonic3 : (!(intPolyMonicWord (Decision.encodeIntPoly n (C.ψ_eq j))).isEmpty) = true ↔ (C.ψ_eq j).Monic :=
      intPolyMonicWord_encodeIntPoly (C.ψ_eq j) hψ_eq_deg
    have hAnnih := checkAlg5ERowAnnihWord_spec C.d_A C.d_V C.M_mat C.C_bas (C.ψ j) hψ_deg
      (VerifiersB.certGuardRow P C.M_mat j)
    have hDiv : (!(intPolyId2ProdEqWord (true :: unary D_st)
        (intPolyLiftWord (true :: unary D_st) (Decision.encodeIntPoly n (C.ψ j)))
        (intPolyLiftWord (true :: unary D_st) (Decision.encodeIntPoly D_max (C.ψ_div_quot j)))
        (intPolyConstWord (true :: unary D_st) (encodeInt 0))
        (intPolyConstWord (true :: unary D_st) (encodeInt 0))
        (intPolyLiftWord (true :: unary D_st) (Decision.encodeIntPoly n (C.ψ_rest j)))
        (intPolyPowUnaryWord (true :: unary D_st) (true :: unary k_ord.val)
          (intPolyLiftWord (true :: unary D_st) (Decision.encodeIntPoly n (C.ψ_eq j))))).isEmpty) = true ↔
        C.ψ j * C.ψ_div_quot j = C.ψ_rest j * (C.ψ_eq j) ^ (k_ord.val + 1) := by
      rw [hD_st1, intPolyLiftWord_encodeIntPoly _ hψ_deg, intPolyLiftWord_encodeIntPoly _ hψ_div_deg,
        intPolyConstWord_encodeInt, intPolyLiftWord_encodeIntPoly _ hψ_rest_deg,
        intPolyLiftWord_encodeIntPoly _ hψ_eq_deg,
        show true :: unary k_ord.val = unary (k_ord.val + 1) from rfl]
      have hpow_deg : (k_ord.val + 1) * (C.ψ_eq j).natDegree ≤ D_st + 1 :=
        (Nat.mul_le_mul k_ord.isLt hψ_eq_deg).trans hn2_le_Dst1
      rw [intPolyPowUnaryWord_encodeIntPoly (k_ord.val + 1) (C.ψ_eq j) (hψ_eq_deg.trans hn_le_Dst1) hpow_deg]
      have hzero_deg : (Polynomial.C (0 : ℤ)).natDegree ≤ D_st + 1 := by simp
      have hpow_nat : ((C.ψ_eq j) ^ (k_ord.val + 1)).natDegree ≤ D_st + 1 :=
        Polynomial.natDegree_pow_le.trans hpow_deg
      rw [intPolyId2ProdEqWord_encodeIntPoly (hψ_deg.trans hn_le_Dst1) (hψ_div_deg.trans hDmax_le_Dst1)
        hzero_deg hzero_deg (hψ_rest_deg.trans hn_le_Dst1) hpow_nat]
      simp
    have hSqPos : (!(natLtWord (encodeNat 0) (encodeNat (C.c_sq j))).isEmpty) = true ↔ 0 < C.c_sq j := by
      rw [natLtWord_encodeNat, not_isEmpty_boolWord, decide_eq_true_eq]
    have hSqEq : (!(intPolyId2ProdEqWord (unary n) (Decision.encodeIntPoly n (C.U_sq j))
        (Decision.encodeIntPoly n (C.ψ_eq j)) (Decision.encodeIntPoly n (C.V_sq j))
        (intPolyDerivWord (unary n) (Decision.encodeIntPoly n (C.ψ_eq j)))
        (intPolyConstWord (unary n) (intOfNatWord (encodeNat (C.c_sq j))))
        (intPolyConstWord (unary n) (encodeInt 1))).isEmpty) = true ↔
        C.U_sq j * C.ψ_eq j + C.V_sq j * (C.ψ_eq j).derivative = Polynomial.C (C.c_sq j : ℤ) := by
      rw [intPolyDerivWord_encodeIntPoly (C.ψ_eq j) hψ_eq_deg, intOfNatWord_encodeNat,
        intPolyConstWord_encodeInt, intPolyConstWord_encodeInt]
      have hd_le : (C.ψ_eq j).derivative.natDegree ≤ n :=
        (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans hψ_eq_deg)
      have hc_le : (Polynomial.C (C.c_sq j : ℤ)).natDegree ≤ n := (Polynomial.natDegree_C _).le.trans (Nat.zero_le _)
      have h1_le : (Polynomial.C (1 : ℤ)).natDegree ≤ n := (Polynomial.natDegree_C _).le.trans (Nat.zero_le _)
      rw [intPolyId2ProdEqWord_encodeIntPoly hU_deg hψ_eq_deg hV_deg hd_le hc_le h1_le]
      simp
    have hRest : (!(checkAlg5RestWord (unary D_st) (Decision.encodeIntPoly (n * n) (C.K_rest j))
        (Decision.encodeIntPoly n (C.ψ_rest j))
        (ratMulWord (encodeRat (C.roots_a idx)) (encodeRat (C.roots_a idx)))
        (ratMulWord (encodeRat (C.roots_b idx)) (encodeRat (C.roots_b idx)))
        (VerifiersB.encodeSturmData D_st (C.W_Krest_int j))
        (VerifiersB.encodeSturmData D_st (C.W_Krest_ray j))).isEmpty) = true ↔
        ((C.ψ_rest j).natDegree = 0 ∨
          (0 < (C.ψ_rest j).natDegree ∧ C.K_rest j = (VerifiersB.monicKronMat (C.ψ_rest j)).charpoly ∧
           VerifiersB.IntervalNoRoots (C.K_rest j) (C.roots_a idx ^ 2) (C.roots_b idx ^ 2) (C.W_Krest_int j) ∧
           VerifiersB.RayNoRootsGe (C.K_rest j) (C.roots_b idx ^ 2) (C.W_Krest_ray j))) := by
      unfold checkAlg5RestWord
      rw [intPolyDegUnaryWord_encodeIntPoly (C.ψ_rest j) hψ_rest_deg]
      by_cases hdeg0 : (C.ψ_rest j).natDegree = 0
      · have hempty : (unary (C.ψ_rest j).natDegree).isEmpty = true := by simp [hdeg0, unary]
        rw [if_pos hempty]; simp [hdeg0]
      · have hpos : 0 < (C.ψ_rest j).natDegree := Nat.pos_of_ne_zero hdeg0
        have hempty : (unary (C.ψ_rest j).natDegree).isEmpty = false := by
          cases h : (C.ψ_rest j).natDegree with | zero => omega | succ _ => rfl
        rw [if_neg (by rw [hempty]; exact Bool.false_ne_true)]
        dsimp only
        rw [unaryMulWord_unary, localKronMatWord_encodeIntPoly (C.ψ_rest j) hψ_rest_deg hpos,
          hD_st1, intPolyLiftWord_encodeIntPoly (C.K_rest j) hK_rest_deg,
          ratMulWord_encodeRat, ratMulWord_encodeRat, ← sq (C.roots_a idx), ← sq (C.roots_b idx),
          not_isEmpty_ite_bool]
        simp only [Bool.and_eq_true]
        rw [intMatCharpolyEqWord_spec (C.K_rest j) hK_rest_deg (VerifiersB.localKronMat (C.ψ_rest j)),
          VerifiersB.localKronMat_eq_monicKronMat,
          intervalNoRootsWord_spec (C.K_rest j) (C.roots_a idx ^ 2) (C.roots_b idx ^ 2) (C.W_Krest_int j)
            (hK_rest_deg.trans hn2_le_Dst1) hW_Krest_int.1 hW_Krest_int.2.1 hW_Krest_int.2.2.1
            hW_Krest_int.2.2.2.1 hW_Krest_int.2.2.2.2.1 hW_Krest_int.2.2.2.2.2,
          rayNoRootsGeWord_spec (C.K_rest j) (C.roots_b idx ^ 2) (C.W_Krest_ray j)
            (hK_rest_deg.trans hn2_le_Dst1) hW_Krest_ray.1 hW_Krest_ray.2.1 hW_Krest_ray.2.2.1
            hW_Krest_ray.2.2.2.1 hW_Krest_ray.2.2.2.2.1 hW_Krest_ray.2.2.2.2.2]
        simp [hdeg0, hpos, and_assoc]
    have hEq : (!(checkAlg5EqWord (unary D_st) (unary n) (Decision.encodeIntPoly n (C.roots_p idx))
        (Decision.encodeIntPoly (n * n) (C.K_eq j)) (Decision.encodeIntPoly n (C.ψ_eq j))
        (ratMulWord (encodeRat (C.roots_a idx)) (encodeRat (C.roots_a idx)))
        (ratMulWord (encodeRat (C.roots_b idx)) (encodeRat (C.roots_b idx)))
        (VerifiersB.encodeSturmData D_st (C.W_Keq_int j))
        (VerifiersB.encodeSturmData D_st (C.W_Keq_ray j))).isEmpty) = true ↔
        ((C.ψ_eq j).natDegree = 0 ∨
          (0 < (C.ψ_eq j).natDegree ∧ C.K_eq j = (VerifiersB.monicKronMat (C.ψ_eq j)).charpoly ∧
           VerifiersB.IntervalAtMostOneRoot (VerifiersB.evenSquarePoly (C.roots_p idx) * C.K_eq j) (C.roots_a idx ^ 2) (C.roots_b idx ^ 2) (C.W_Keq_int j) ∧
           VerifiersB.RayNoRootsGe (C.K_eq j) (C.roots_b idx ^ 2) (C.W_Keq_ray j))) := by
      unfold checkAlg5EqWord
      rw [intPolyDegUnaryWord_encodeIntPoly (C.ψ_eq j) hψ_eq_deg]
      by_cases hdeg0 : (C.ψ_eq j).natDegree = 0
      · have hempty : (unary (C.ψ_eq j).natDegree).isEmpty = true := by simp [hdeg0, unary]
        rw [if_pos hempty]; simp [hdeg0]
      · have hpos : 0 < (C.ψ_eq j).natDegree := Nat.pos_of_ne_zero hdeg0
        have hempty : (unary (C.ψ_eq j).natDegree).isEmpty = false := by
          cases h : (C.ψ_eq j).natDegree with | zero => omega | succ _ => rfl
        rw [if_neg (by rw [hempty]; exact Bool.false_ne_true)]
        dsimp only
        have hev_deg : (VerifiersB.evenSquarePoly (C.roots_p idx)).natDegree ≤ n :=
          (evenSquarePoly_natDegree_le (C.roots_p idx)).trans hp_r_deg
        have hprod_deg : (VerifiersB.evenSquarePoly (C.roots_p idx) * C.K_eq j).natDegree ≤ D_st + 1 := by
          refine (Polynomial.natDegree_mul_le).trans ?_
          have hsum : n + n * n ≤ D_st + 1 := by simp only [D_st, alg5SturmDeg]; omega
          exact (Nat.add_le_add hev_deg hK_eq_deg).trans hsum
        rw [unaryMulWord_unary, localKronMatWord_encodeIntPoly (C.ψ_eq j) hψ_eq_deg hpos,
          evenSquarePolyWord_encodeIntPoly (C.roots_p idx) hp_r_deg,
          hD_st1, intPolyLiftWord_encodeIntPoly _ hev_deg,
          intPolyLiftWord_encodeIntPoly _ hK_eq_deg,
          intPolyMulWord_encodeIntPoly hprod_deg (hev_deg.trans hn_le_Dst1) (hK_eq_deg.trans hn2_le_Dst1),
          ratMulWord_encodeRat, ratMulWord_encodeRat, ← sq (C.roots_a idx), ← sq (C.roots_b idx),
          not_isEmpty_ite_bool]
        simp only [Bool.and_eq_true]
        rw [intMatCharpolyEqWord_spec (C.K_eq j) hK_eq_deg (VerifiersB.localKronMat (C.ψ_eq j)),
          VerifiersB.localKronMat_eq_monicKronMat,
          intervalAtMostOneRootWord_spec (VerifiersB.evenSquarePoly (C.roots_p idx) * C.K_eq j)
            (C.roots_a idx ^ 2) (C.roots_b idx ^ 2) (C.W_Keq_int j)
            hprod_deg hW_Keq_int.1 hW_Keq_int.2.1 hW_Keq_int.2.2.1
            hW_Keq_int.2.2.2.1 hW_Keq_int.2.2.2.2.1 hW_Keq_int.2.2.2.2.2,
          rayNoRootsGeWord_spec (C.K_eq j) (C.roots_b idx ^ 2) (C.W_Keq_ray j)
            (hK_eq_deg.trans hn2_le_Dst1) hW_Keq_ray.1 hW_Keq_ray.2.1 hW_Keq_ray.2.2.1
            hW_Keq_ray.2.2.2.1 hW_Keq_ray.2.2.2.2.1 hW_Keq_ray.2.2.2.2.2]
        simp [hdeg0, hpos, and_assoc]
    have hIn : (!(intervalPosOnWord (unary D_st)
        (alg5InPolyDiffWord (unary n) (unary D_st) (unary C.d_A) (unary C.d_V)
          (encodeFinMatrix encodeInt C.C_bas) (encodeFinMatrix encodeInt C.M_mat)
          (encodeFinVec encodeInt (VerifiersB.certGuardRow P C.M_mat j)) (unary k_ord.val)
          (encodeFinVec (Decision.encodeIntPoly D_max) (C.roots_w_poly idx))
          (Decision.encodeIntPoly D_max (C.roots_d_poly idx)))
        (encodeRat (C.roots_a idx)) (encodeRat (C.roots_b idx))
        (VerifiersB.encodeSturmData D_st (C.W_in_pos j))).isEmpty) = true ↔
        VerifiersB.IntervalPosOn
          ((∑ l : Fin n, if l.val < C.d_V then
            (∑ i : Fin n, Polynomial.C (VerifiersB.certGuardRow P C.M_mat j i) *
              VerifiersB.certChainMat C.M_mat C.C_bas C.d_A k_ord.val i l) * C.roots_w_poly idx l
            else 0) - C.roots_d_poly idx)
          (C.roots_a idx) (C.roots_b idx) (C.W_in_pos j) := by
      rw [alg5InPolyDiffWord_spec C.M_mat C.C_bas C.d_A C.d_V _ k_ord (C.roots_w_poly idx) (C.roots_d_poly idx) hw_r_deg hd_r_deg]
      have hdiff_deg : ((∑ l : Fin n, if l.val < C.d_V then
          (∑ i : Fin n, Polynomial.C (VerifiersB.certGuardRow P C.M_mat j i) *
            VerifiersB.certChainMat C.M_mat C.C_bas C.d_A k_ord.val i l) * C.roots_w_poly idx l
          else 0) - C.roots_d_poly idx).natDegree ≤ D_st + 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (hd_r_deg.trans hDmax_le_Dst1))
        refine (alg5InPoly_deg_le _ C.M_mat C.C_bas C.d_A C.d_V k_ord.val k_ord.isLt _ hw_r_deg).trans ?_
        simp only [D_st, alg5SturmDeg]; omega
      exact intervalPosOnWord_spec _ (C.roots_a idx) (C.roots_b idx) (C.W_in_pos j)
        hdiff_deg hW_in_pos.1 hW_in_pos.2.1 hW_in_pos.2.2.1
        hW_in_pos.2.2.2.1 hW_in_pos.2.2.2.2.1 hW_in_pos.2.2.2.2.2
    rw [hMonic1, hMonic2, hMonic3, hAnnih, hDiv, hSqPos, hSqEq, hRest, hEq, hIn]
    simp only [hn_pos, hidx_lt, true_and, and_assoc]
    rfl
  · have hif_true : ((unary n).isEmpty || (boolWord (decide ((C.σ_rootIdx j).val < C.m_roots))).isEmpty) = true := by
      by_cases hn0 : n = 0
      · simp [hn0, unary]
      · have hnot : ¬ (C.σ_rootIdx j).val < C.m_roots := fun hlt => hGuard ⟨Nat.pos_of_ne_zero hn0, hlt⟩
        simp [hnot]
    rw [if_pos hif_true]
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, false_iff]
    rintro ⟨hn0, hidx, _⟩
    exact hGuard ⟨hn0, hidx⟩

theorem polyTime_checkAlg5ERow (kit : PolyTimeKit)
    {fn fDst fdA fdV fCbas fmRoots fRootsVec fGj fMpows fM fjEntry : Word → Word}
    (hn : TMPolyTime fn) (hDst : TMPolyTime fDst) (hdA : TMPolyTime fdA) (hdV : TMPolyTime fdV)
    (hCbas : TMPolyTime fCbas) (hmRoots : TMPolyTime fmRoots) (hRootsVec : TMPolyTime fRootsVec)
    (hGj : TMPolyTime fGj) (hMpows : TMPolyTime fMpows) (hM : TMPolyTime fM) (hjEntry : TMPolyTime fjEntry) :
    TMPolyTime (fun x => checkAlg5ERowWord (fn x) (fDst x) (fdA x) (fdV x) (fCbas x)
      (fmRoots x) (fRootsVec x) (fGj x) (fMpows x) (fM x) (fjEntry x)) := by
  have wIdx := kit.comp kit.fst (polyTime_tailN kit 1 hjEntry)
  have wDst1 := kit.comp (kit.cons true) hDst
  have wOrd := kit.comp kit.fst (polyTime_tailN kit 2 hjEntry)
  have wPsi := kit.comp kit.fst (polyTime_tailN kit 3 hjEntry)
  have wPsiRest := kit.comp kit.fst (polyTime_tailN kit 4 hjEntry)
  have wPsiEq := kit.comp kit.fst (polyTime_tailN kit 5 hjEntry)
  have wPsiDiv := kit.comp kit.fst (polyTime_tailN kit 6 hjEntry)
  have wUsq := kit.comp kit.fst (polyTime_tailN kit 7 hjEntry)
  have wVsq := kit.comp kit.fst (polyTime_tailN kit 8 hjEntry)
  have wCsq := kit.comp kit.fst (polyTime_tailN kit 9 hjEntry)
  have wKrest := kit.comp kit.fst (polyTime_tailN kit 10 hjEntry)
  have wKeq := kit.comp kit.fst (polyTime_tailN kit 11 hjEntry)
  have wWKrestInt := kit.comp kit.fst (polyTime_tailN kit 12 hjEntry)
  have wWKrestRay := kit.comp kit.fst (polyTime_tailN kit 13 hjEntry)
  have wWKeqInt := kit.comp kit.fst (polyTime_tailN kit 14 hjEntry)
  have wWKeqRay := kit.comp kit.fst (polyTime_tailN kit 15 hjEntry)
  have wWInPos := polyTime_tailN kit 16 hjEntry
  have wRoot := polyTime_listGet kit wIdx hRootsVec
  have wp_r := kit.comp kit.fst wRoot
  have wa_r := kit.comp kit.fst (polyTime_tailN kit 2 wRoot)
  have wb_r := kit.comp kit.fst (polyTime_tailN kit 3 wRoot)
  have wwVec := kit.comp kit.fst (polyTime_tailN kit 5 wRoot)
  have wdPoly := kit.comp kit.fst (polyTime_tailN kit 6 wRoot)
  have hguard := polyTime_or kit (kit.comp kit.isEmpty hn) (kit.comp kit.isEmpty (polyTime_unaryLt kit wIdx hmRoots))
  have cMonic := polyTime_and kit (polyTime_intPolyMonic kit wPsi)
    (polyTime_and kit (polyTime_intPolyMonic kit wPsiRest) (polyTime_intPolyMonic kit wPsiEq))
  have cAnnih := polyTime_checkAlg5ERowAnnih kit hn hdA hdV hCbas hMpows wPsi hGj
  have wZ := polyTime_intPolyConst kit wDst1 (kit.const (encodeInt 0))
  have wEqPow := polyTime_intPolyPowUnary kit wDst1 (kit.comp (kit.cons true) wOrd) (polyTime_intPolyLift kit wDst1 wPsiEq)
  have cDiv := polyTime_intPolyId2ProdEq kit wDst1
    (polyTime_intPolyLift kit wDst1 wPsi) (polyTime_intPolyLift kit wDst1 wPsiDiv)
    wZ wZ (polyTime_intPolyLift kit wDst1 wPsiRest) wEqPow
  have cSq := polyTime_and kit (polyTime_natLt kit (kit.const (encodeNat 0)) wCsq)
    (polyTime_intPolyId2ProdEq kit hn wUsq wPsiEq wVsq (polyTime_intPolyDeriv kit hn wPsiEq)
      (polyTime_intPolyConst kit hn (polyTime_intOfNat kit wCsq)) (polyTime_intPolyConst kit hn (kit.const (encodeInt 1))))
  have wa2 := polyTime_ratMul kit wa_r wa_r
  have wb2 := polyTime_ratMul kit wb_r wb_r
  have cRest := polyTime_checkAlg5Rest kit hDst wKrest wPsiRest wa2 wb2 wWKrestInt wWKrestRay
  have cEq := polyTime_checkAlg5Eq kit hDst hn wp_r wKeq wPsiEq wa2 wb2 wWKeqInt wWKeqRay
  have wInDiff := polyTime_alg5InPolyDiff kit hn hDst hdA hdV hCbas hM hGj wOrd wwVec wdPoly
  have cIn := polyTime_intervalPosOn kit hDst wInDiff wa_r wb_r wWInPos
  have hAll := polyTime_and kit cMonic
    (polyTime_and kit cAnnih
      (polyTime_and kit cDiv
        (polyTime_and kit cSq
          (polyTime_and kit cRest (polyTime_and kit cEq cIn)))))
  refine tmpoly_congr (fun x => ?_) (kit.ite hguard (kit.const []) hAll)
  unfold checkAlg5ERowWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc, Bool.or_assoc]

/-- Top-level polynomial-time word checker for `AlgValid5 P C`. -/
def checkAlg5Word (wp wDmax wM w2 w3 w4 : Word) : Word :=
  let wn := fst3 wp
  let wr := snd3 wp
  let wDst := wDmax ++ wDmax ++ unaryMulWord wn wn ++ wn ++ [true, true]
  let wdA := fst w2
  let wdV := fst (tailN 1 w2)
  let wCbas := fst (tailN 3 w2)
  let wmRoots := fst w3
  let wRootsVec := sndWord w3
  let wG := certGuardMatWord wp wM
  let wMpows := intMatPowsListWord wn wn wM
  allTrueUnaryWord (fun sj =>
    let wj := sndWord sj
    let p := fst sj
    let wn' := fst p
    let wDst' := fst (tailN 1 p)
    let wdA' := fst (tailN 2 p)
    let wdV' := fst (tailN 3 p)
    let wC' := fst (tailN 4 p)
    let wmR' := fst (tailN 5 p)
    let wRVec' := fst (tailN 6 p)
    let wG' := fst (tailN 7 p)
    let wMp' := fst (tailN 8 p)
    let wM' := fst (tailN 9 p)
    let w4' := tailN 10 p
    let wGj := listGetWord wj wG'
    let wjEntry := listGetWord wj w4'
    if (fst wjEntry).isEmpty then
      checkAlg5ZRowWord wn' wdA' wdV' wC' wGj
    else
      checkAlg5ERowWord wn' wDst' wdA' wdV' wC' wmR' wRVec' wGj wMp' wM' wjEntry)
    wr (pair wn (pair wDst (pair wdA (pair wdV (pair wCbas (pair wmRoots (pair wRootsVec (pair wG (pair wMpows (pair wM w4))))))))))

theorem polyTime_checkAlg5 (kit : PolyTimeKit)
    {fp fDmax fM f2 f3 f4 : Word → Word}
    (hp : TMPolyTime fp) (hDmax : TMPolyTime fDmax) (hM : TMPolyTime fM)
    (h2 : TMPolyTime f2) (h3 : TMPolyTime f3) (h4 : TMPolyTime f4) :
    TMPolyTime (fun x => checkAlg5Word (fp x) (fDmax x) (fM x) (f2 x) (f3 x) (f4 x)) := by
  have hElem : TMPolyTime (fun sj =>
      let wj := sndWord sj
      let p := fst sj
      let wn' := fst p
      let wDst' := fst (tailN 1 p)
      let wdA' := fst (tailN 2 p)
      let wdV' := fst (tailN 3 p)
      let wC' := fst (tailN 4 p)
      let wmR' := fst (tailN 5 p)
      let wRVec' := fst (tailN 6 p)
      let wG' := fst (tailN 7 p)
      let wMp' := fst (tailN 8 p)
      let wM' := fst (tailN 9 p)
      let w4' := tailN 10 p
      let wGj := listGetWord wj wG'
      let wjEntry := listGetWord wj w4'
      if (fst wjEntry).isEmpty then
        checkAlg5ZRowWord wn' wdA' wdV' wC' wGj
      else
        checkAlg5ERowWord wn' wDst' wdA' wdV' wC' wmR' wRVec' wGj wMp' wM' wjEntry) := by
    have hwj := kit.snd
    have hp_ := kit.fst
    have hwn' := kit.comp kit.fst hp_
    have hwDst' := kit.comp kit.fst (polyTime_tailN kit 1 hp_)
    have hwdA' := kit.comp kit.fst (polyTime_tailN kit 2 hp_)
    have hwdV' := kit.comp kit.fst (polyTime_tailN kit 3 hp_)
    have hwC' := kit.comp kit.fst (polyTime_tailN kit 4 hp_)
    have hwmR' := kit.comp kit.fst (polyTime_tailN kit 5 hp_)
    have hwRVec' := kit.comp kit.fst (polyTime_tailN kit 6 hp_)
    have hwG' := kit.comp kit.fst (polyTime_tailN kit 7 hp_)
    have hwMp' := kit.comp kit.fst (polyTime_tailN kit 8 hp_)
    have hwM' := kit.comp kit.fst (polyTime_tailN kit 9 hp_)
    have hw4' := polyTime_tailN kit 10 hp_
    have hwGj := polyTime_listGet kit hwj hwG'
    have hwjEntry := polyTime_listGet kit hwj hw4'
    refine tmpoly_congr (fun sj => ?_) (kit.ite (kit.comp kit.isEmpty (kit.comp kit.fst hwjEntry))
      (polyTime_checkAlg5ZRow kit hwn' hwdA' hwdV' hwC' hwGj)
      (polyTime_checkAlg5ERow kit hwn' hwDst' hwdA' hwdV' hwC' hwmR' hwRVec' hwGj hwMp' hwM' hwjEntry))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have hwn := polyTime_fst3 kit hp
  have hwr := polyTime_snd3 kit hp
  have hwDst := kit.append (kit.append (kit.append (kit.append hDmax hDmax) (polyTime_unaryMul kit hwn hwn)) hwn)
    (kit.const [true, true])
  have hwdA := kit.comp kit.fst h2
  have hwdV := kit.comp kit.fst (polyTime_tailN kit 1 h2)
  have hwCbas := kit.comp kit.fst (polyTime_tailN kit 3 h2)
  have hwmRoots := kit.comp kit.fst h3
  have hwRootsVec := kit.comp kit.snd h3
  have hwG := polyTime_certGuardMat kit hp hM
  have hwMpows := polyTime_intMatPowsList kit hwn hwn hM
  exact polyTime_allTrueUnary kit hElem hwr
    (kit.pair_fun hwn (kit.pair_fun hwDst (kit.pair_fun hwdA (kit.pair_fun hwdV
      (kit.pair_fun hwCbas (kit.pair_fun hwmRoots (kit.pair_fun hwRootsVec
        (kit.pair_fun hwG (kit.pair_fun hwMpows (kit.pair_fun hM h4))))))))))

theorem checkAlg5Word_spec {n r D_max : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (hp_deg : ∀ idx : Fin n, idx.val < C.m_roots → (C.roots_p idx).natDegree ≤ n)
    (hw_deg : ∀ idx : Fin n, idx.val < C.m_roots → ∀ l : Fin n, (C.roots_w_poly idx l).natDegree ≤ D_max)
    (hd_deg : ∀ idx : Fin n, idx.val < C.m_roots → (C.roots_d_poly idx).natDegree ≤ D_max)
    (hψ_deg : ∀ j : Fin r, C.σ_isE j = true → (C.ψ j).natDegree ≤ n)
    (hψ_rest_deg : ∀ j : Fin r, C.σ_isE j = true → (C.ψ_rest j).natDegree ≤ n)
    (hψ_eq_deg : ∀ j : Fin r, C.σ_isE j = true → (C.ψ_eq j).natDegree ≤ n)
    (hψ_div_deg : ∀ j : Fin r, C.σ_isE j = true → (C.ψ_div_quot j).natDegree ≤ D_max)
    (hU_deg : ∀ j : Fin r, C.σ_isE j = true → (C.U_sq j).natDegree ≤ n)
    (hV_deg : ∀ j : Fin r, C.σ_isE j = true → (C.V_sq j).natDegree ≤ n)
    (hK_rest_deg : ∀ j : Fin r, C.σ_isE j = true → (C.K_rest j).natDegree ≤ n * n)
    (hK_eq_deg : ∀ j : Fin r, C.σ_isE j = true → (C.K_eq j).natDegree ≤ n * n)
    (hW_Krest_int : ∀ j : Fin r, C.σ_isE j = true → Alg5SturmDegOk (alg5SturmDeg n D_max) (C.W_Krest_int j))
    (hW_Krest_ray : ∀ j : Fin r, C.σ_isE j = true → Alg5SturmDegOk (alg5SturmDeg n D_max) (C.W_Krest_ray j))
    (hW_Keq_int : ∀ j : Fin r, C.σ_isE j = true → Alg5SturmDegOk (alg5SturmDeg n D_max) (C.W_Keq_int j))
    (hW_Keq_ray : ∀ j : Fin r, C.σ_isE j = true → Alg5SturmDegOk (alg5SturmDeg n D_max) (C.W_Keq_ray j))
    (hW_in_pos : ∀ j : Fin r, C.σ_isE j = true → Alg5SturmDegOk (alg5SturmDeg n D_max) (C.W_in_pos j)) :
    (!(checkAlg5Word (Decision.encodePackedRows ⟨n, r, P⟩) (unary D_max)
        (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat)
        (alg5EncodeSub2 n C) (alg5EncodeSub3 n r D_max C) (alg5EncodeSub4 n r D_max C)).isEmpty) = true ↔
      AlgValid5 P C := by
  have hn_eq : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by simp [Decision.encodePackedRows]
  have hr_eq : snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r := by simp [Decision.encodePackedRows]
  have hDst_eq : unary D_max ++ unary D_max ++ unaryMulWord (unary n) (unary n) ++ unary n ++ [true, true] =
      unary (alg5SturmDeg n D_max) := by
    rw [unaryMulWord_unary, unary_add_u, unary_add_u, unary_add_u,
      show ([true, true] : Word) = unary 2 from rfl, unary_add_u]
    congr 1; simp only [alg5SturmDeg]; omega
  unfold checkAlg5Word
  dsimp only
  rw [hn_eq, hr_eq, hDst_eq, certGuardMatWord_encode, allTrueUnaryWord_spec]
  unfold AlgValid5
  refine forall_congr' fun j => ?_
  simp only [fst_pair, sndWord_pair, tailN_succ, tailN_zero]
  have hG_row : listGetWord (unary j.val) (encodeFinMatrix encodeInt (Matrix.of (VerifiersB.certGuardRow P C.M_mat))) =
      encodeFinVec encodeInt (VerifiersB.certGuardRow P C.M_mat j) :=
    listGetWord_encodeFinMatrix_row encodeInt (Matrix.of (VerifiersB.certGuardRow P C.M_mat)) j
  have hSub2_dA : fst (alg5EncodeSub2 n C) = unary C.d_A := by simp [alg5EncodeSub2]
  have hSub2_dV : fst (sndWord (alg5EncodeSub2 n C)) = unary C.d_V := by simp [alg5EncodeSub2]
  have hSub2_Cbas : fst (sndWord (sndWord (sndWord (alg5EncodeSub2 n C)))) =
      encodeFinMatrix encodeInt C.C_bas := by simp [alg5EncodeSub2]
  have hSub3_m : fst (alg5EncodeSub3 n r D_max C) = unary C.m_roots := by simp [alg5EncodeSub3]
  have hjEntry_fst : fst (listGetWord (unary j.val) (alg5EncodeSub4 n r D_max C)) =
      Arith.boolWord (C.σ_isE j) := by
    have h : listGetWord (unary j.val) (alg5EncodeSub4 n r D_max C) = alg5RowEntry n r D_max C j := by
      unfold alg5EncodeSub4
      exact listGetWord_encodeFinVec (alg5RowEntry n r D_max C) (fun x => x) j
    rw [h, fst_pair]
  rw [hG_row, hSub2_dA, hSub2_dV, hSub2_Cbas, hSub3_m]
  cases hj : C.σ_isE j
  · have he : (fst (listGetWord (unary j.val) (alg5EncodeSub4 n r D_max C))).isEmpty = true := by
      rw [hjEntry_fst, hj]; rfl
    rw [if_pos he, if_pos rfl]
    exact checkAlg5ZRowWord_spec C.d_A C.d_V C.C_bas (VerifiersB.certGuardRow P C.M_mat j)
  · have he : (fst (listGetWord (unary j.val) (alg5EncodeSub4 n r D_max C))).isEmpty = false := by
      rw [hjEntry_fst, hj]; rfl
    rw [if_neg (by rw [he]; exact Bool.false_ne_true), if_neg (by decide)]
    exact checkAlg5ERowWord_spec P C j hp_deg hw_deg hd_deg
      (hψ_deg j hj) (hψ_rest_deg j hj) (hψ_eq_deg j hj) (hψ_div_deg j hj)
      (hU_deg j hj) (hV_deg j hj) (hK_rest_deg j hj) (hK_eq_deg j hj)
      (hW_Krest_int j hj) (hW_Krest_ray j hj) (hW_Keq_int j hj) (hW_Keq_ray j hj) (hW_in_pos j hj)

theorem checkAlg5Word_spec_of_bounded {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (hB : C.Bounded P) :
    let D_max := VerifiersB.certDegMaxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
    (!(checkAlg5Word (Decision.encodePackedRows ⟨n, r, P⟩) (unary D_max)
        (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat)
        (alg5EncodeSub2 n C) (alg5EncodeSub3 n r D_max C) (alg5EncodeSub4 n r D_max C)).isEmpty) = true ↔
      AlgValid5 P C := by
  dsimp only
  let D_max := VerifiersB.certDegMaxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
  have hDst_ge : D_max ≤ alg5SturmDeg n D_max := by simp only [alg5SturmDeg]; omega
  rcases hB with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hRoots, hRows, _⟩
  exact checkAlg5Word_spec P C
    (fun idx hidx => by
      rcases hRoots idx hidx with ⟨_, hp_deg, _⟩; exact hp_deg)
    (fun idx hidx l => by
      rcases hRoots idx hidx with ⟨_, _, _, _, _, _, _, _, _, _, hw_deg, _⟩; exact (hw_deg l).1)
    (fun idx hidx => by
      rcases hRoots idx hidx with ⟨_, _, _, _, _, _, _, _, _, _, _, hd_deg, _⟩; exact hd_deg)
    (fun j _ => by rcases hRows j with ⟨h, _⟩; exact h)
    (fun j _ => by rcases hRows j with ⟨_, _, h, _⟩; exact h)
    (fun j _ => by rcases hRows j with ⟨_, _, _, _, h, _⟩; exact h)
    (fun j _ => by rcases hRows j with ⟨_, _, _, _, _, _, h, _⟩; exact h)
    (fun j _ => by rcases hRows j with ⟨_, _, _, _, _, _, _, _, h, _⟩; exact h)
    (fun j _ => by rcases hRows j with ⟨_, _, _, _, _, _, _, _, _, _, h, _⟩; exact h)
    (fun j _ => by rcases hRows j with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h)
    (fun j _ => by rcases hRows j with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h)
    (fun j _ => by rcases hRows j with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact alg5SturmDegOk_of_boundedBy h hDst_ge)
    (fun j _ => by rcases hRows j with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact alg5SturmDegOk_of_boundedBy h hDst_ge)
    (fun j _ => by rcases hRows j with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact alg5SturmDegOk_of_boundedBy h hDst_ge)
    (fun j _ => by rcases hRows j with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact alg5SturmDegOk_of_boundedBy h hDst_ge)
    (fun j _ => by rcases hRows j with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩; exact alg5SturmDegOk_of_boundedBy h hDst_ge)

end SLC.Unconditional.P65Alg5
end
