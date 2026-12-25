import SLC.Unconditional.P65OrbitLoopA

/-! # Unconditional `PSPACE` Verifiers: Orbit Savitch Loop & Full `OrbitValidExec` (`P65OrbitLoop`)

Part B of `P65OrbitLoop`:
1. Even/odd orbit vertex codecs, polynomial vertex-length bounds, and bipartite
   2-step `orbitPathPred` (`HasBinaryLoop`).
2. Periodic cycle reachability (`orbitCyclePred`) and milestone-stitched Z-row
   verification (`orbitZRowsPred`).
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

/-! ## Section 3: Even/Odd Orbit Vertices & Bipartite 2-Step Savitch Reachability -/

section OrbitPathSavitch

lemma ctxVertLenWord_eq_unary_of_valid {ctx : Word}
    (h : (!(isValidOrbitValidCtxWord ctx).isEmpty) = true) :
    ctxVertLenWord ctx = unary (ctxVertLen ctx) := by
  obtain ⟨n, r, P, M_mat, tightMask, Φ_F, V_AF, c_AF, d_A, d_V,
    C_bas, C_inv, c_C, σ_isE, a_lbl, s_per, x_init, _, _, rfl⟩ :=
    (isValidOrbitValidCtxWord_iff ctx).mp h
  rw [ctxVertLen_encode]
  unfold ctxVertLenWord encodeOrbitValidCtxRaw vertLenRaw
  simp only [ctxWp, fst_pair,
    show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows],
    show snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r by simp [Decision.encodePackedRows],
    boxWidthWord_encodePackedRows]
  rw [show ([true, true, true, true] : Word) = unary 4 from rfl,
    show ([true, true] : Word) = unary 2 from rfl]
  simp only [unary_add_u, unaryMulWord_unary]
  congr 1; ring

def encodeEvenState {n r : ℕ} (a : Labels.Label n r) (z_Q w_A : Fin n → ℤ) : Word :=
  pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt (Matrix.of a))
    (pair (AlgebraicOrbits.encodeFinVec Decision.encodeInt z_Q)
      (AlgebraicOrbits.encodeFinVec Decision.encodeInt w_A))

def encodeEvenVert {n r : ℕ} (a : Labels.Label n r) (z_Q w_A : Fin n → ℤ) : Word :=
  pair [false] (encodeEvenState a z_Q w_A)

def encodeOddVert {n r : ℕ} (a : Labels.Label n r) (z_Q w_A x y : Fin n → ℤ) : Word :=
  pair [true] (pair (encodeEvenState a z_Q w_A)
    (pair (AlgebraicOrbits.encodeFinVec Decision.encodeInt x)
      (AlgebraicOrbits.encodeFinVec Decision.encodeInt y)))

lemma encodeEvenState_inj {n r : ℕ} {a1 a2 : Labels.Label n r} {z1 z2 w1 w2 : Fin n → ℤ}
    (h : encodeEvenState a1 z1 w1 = encodeEvenState a2 z2 w2) :
    a1 = a2 ∧ z1 = z2 ∧ w1 = w2 := by
  unfold encodeEvenState at h
  obtain ⟨ha, hzw⟩ := pair_inj h
  obtain ⟨hz, hw⟩ := pair_inj hzw
  exact ⟨encodeFinMatrix_inj encodeInt_injective ha,
    encodeFinVec_inj encodeInt_injective hz,
    encodeFinVec_inj encodeInt_injective hw⟩

lemma length_encodeEvenState_le {n r B_lbl B_q B_a B_max : ℕ}
    {a : Labels.Label n r} {z_Q w_A : Fin n → ℤ}
    (ha : Labels.Inside (2 ^ B_lbl) a)
    (hz : ∀ i, (z_Q i).natAbs ≤ 2 ^ B_q)
    (hw : ∀ i, (w_A i).natAbs ≤ 2 ^ B_a)
    (hBl : B_lbl + 2 ≤ B_max) (hBq : B_q + 2 ≤ B_max) (hBa : B_a + 2 ≤ B_max) :
    (encodeEvenState a z_Q w_A).length ≤
      2 * (n * (2 * (r * (2 * B_max + 2)) + 2)) + 2 +
        2 * (n * (2 * B_max + 2)) + 2 + n * (2 * B_max + 2) := by
  have ha_len : (encodeFinMatrix encodeInt (Matrix.of a)).length ≤ n * (2 * (r * (2 * B_max + 2)) + 2) :=
    AlgebraicOrbits.length_encodeFinMatrix_le fun i j =>
      (Decision.length_encodeInt_le_of_le (ha i j)).trans hBl
  have hz_len : (encodeFinVec encodeInt z_Q).length ≤ n * (2 * B_max + 2) :=
    AlgebraicOrbits.length_encodeFinVec_le fun i => (Decision.length_encodeInt_le_of_le (hz i)).trans hBq
  have hw_len : (encodeFinVec encodeInt w_A).length ≤ n * (2 * B_max + 2) :=
    AlgebraicOrbits.length_encodeFinVec_le fun i => (Decision.length_encodeInt_le_of_le (hw i)).trans hBa
  unfold encodeEvenState
  simp only [length_pair]
  omega

lemma length_encodeEvenVert_le {n r B_lbl B_q B_a B_max : ℕ}
    {a : Labels.Label n r} {z_Q w_A : Fin n → ℤ}
    (ha : Labels.Inside (2 ^ B_lbl) a)
    (hz : ∀ i, (z_Q i).natAbs ≤ 2 ^ B_q)
    (hw : ∀ i, (w_A i).natAbs ≤ 2 ^ B_a)
    (hBl : B_lbl + 2 ≤ B_max) (hBq : B_q + 2 ≤ B_max) (hBa : B_a + 2 ≤ B_max) :
    (encodeEvenVert a z_Q w_A).length ≤ vertLenRaw n r B_max := by
  have hs := length_encodeEvenState_le ha hz hw hBl hBq hBa
  unfold encodeEvenVert vertLenRaw
  rw [length_pair]
  simp only [List.length_singleton]
  omega

lemma length_encodeOddVert_le {n r B_lbl B_q B_a B_e B_max : ℕ}
    {a : Labels.Label n r} {z_Q w_A x y : Fin n → ℤ}
    (ha : Labels.Inside (2 ^ B_lbl) a)
    (hz : ∀ i, (z_Q i).natAbs ≤ 2 ^ B_q)
    (hw : ∀ i, (w_A i).natAbs ≤ 2 ^ B_a)
    (hx : ∀ i, (x i).natAbs ≤ 2 ^ B_e)
    (hy : ∀ i, (y i).natAbs ≤ 2 ^ B_e)
    (hBl : B_lbl + 2 ≤ B_max) (hBq : B_q + 2 ≤ B_max) (hBa : B_a + 2 ≤ B_max)
    (hBe : B_e + 2 ≤ B_max) :
    (encodeOddVert a z_Q w_A x y).length ≤ vertLenRaw n r B_max := by
  have hs := length_encodeEvenState_le ha hz hw hBl hBq hBa
  have hx_len : (encodeFinVec encodeInt x).length ≤ n * (2 * B_max + 2) :=
    AlgebraicOrbits.length_encodeFinVec_le fun i => (Decision.length_encodeInt_le_of_le (hx i)).trans hBe
  have hy_len : (encodeFinVec encodeInt y).length ≤ n * (2 * B_max + 2) :=
    AlgebraicOrbits.length_encodeFinVec_le fun i => (Decision.length_encodeInt_le_of_le (hy i)).trans hBe
  unfold encodeOddVert vertLenRaw
  simp only [length_pair, List.length_singleton]
  omega

def isEvenStateWord (wn wr ws : Word) : Word :=
  if isPair2 ws && isPair2 (sndWord ws) then
    if !(isValidIntMatrixWord wn wr (fst ws)).isEmpty &&
       !(isValidIntVecWord wn (fst (sndWord ws))).isEmpty &&
       !(isValidIntVecWord wn (sndWord (sndWord ws))).isEmpty
    then [true] else []
  else []

theorem polyTime_isEvenState (kit : PolyTimeKit) {fn fr fs : Word → Word}
    (hn : TMPolyTime fn) (hr : TMPolyTime fr) (hs : TMPolyTime fs) :
    TMPolyTime (fun x => isEvenStateWord (fn x) (fr x) (fs x)) := by
  have hp := polyTime_and kit (kit.comp kit.isPair hs) (kit.comp kit.isPair (kit.comp kit.snd hs))
  have hc := polyTime_and kit
    (polyTime_and kit (polyTime_isValidIntMatrix kit hn hr (kit.comp kit.fst hs))
      (polyTime_isValidIntVec kit hn (kit.comp kit.fst (kit.comp kit.snd hs))))
    (polyTime_isValidIntVec kit hn (kit.comp kit.snd (kit.comp kit.snd hs)))
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hp (kit.ite hc (kit.const [true]) (kit.const [])) (kit.const []))
  unfold isEvenStateWord isPair2
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

theorem isEvenStateWord_iff (n r : ℕ) (ws : Word) :
    (!(isEvenStateWord (unary n) (unary r) ws).isEmpty) = true ↔
      ∃ (a : Labels.Label n r) (z_Q w_A : Fin n → ℤ), ws = encodeEvenState a z_Q w_A := by
  unfold isEvenStateWord
  constructor
  · intro h
    by_cases hp : (isPair2 ws && isPair2 (sndWord ws)) = true
    · rw [if_pos hp] at h
      simp only [Bool.and_eq_true] at hp
      obtain ⟨wa, r1, rfl⟩ := (isPair2_iff_ex _).mp hp.1
      simp only [sndWord_pair] at hp h
      obtain ⟨wz, ww, rfl⟩ := (isPair2_iff_ex r1).mp hp.2
      simp only [fst_pair, sndWord_pair] at h
      rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨a, rfl⟩ := (isValidIntMatrixWord_iff n r wa).mp h.1.1
      obtain ⟨z_Q, rfl⟩ := (isValidIntVecWord_iff n wz).mp h.1.2
      obtain ⟨w_A, rfl⟩ := (isValidIntVecWord_iff n ww).mp h.2
      exact ⟨a, z_Q, w_A, rfl⟩
    · rw [if_neg hp] at h; simp at h
  · rintro ⟨a, z_Q, w_A, rfl⟩
    have ha := (isValidIntMatrixWord_iff n r _).mpr ⟨Matrix.of a, rfl⟩
    have hz := (isValidIntVecWord_iff n _).mpr ⟨z_Q, rfl⟩
    have hw := (isValidIntVecWord_iff n _).mpr ⟨w_A, rfl⟩
    dsimp only [encodeEvenState]
    simp only [isPair2, unpair_pair, Option.isSome_some, sndWord_pair, fst_pair, Bool.and_self,
      ↓reduceIte, not_isEmpty_ite_bool, Bool.and_eq_true, ha, hz, hw, and_self]
    decide

def isEvenVertWord (wn wr u : Word) : Word :=
  if isPair2 u && (fst u == [false]) then isEvenStateWord wn wr (sndWord u) else []

theorem polyTime_isEvenVert (kit : PolyTimeKit) {fn fr fu : Word → Word}
    (hn : TMPolyTime fn) (hr : TMPolyTime fr) (hu : TMPolyTime fu) :
    TMPolyTime (fun x => isEvenVertWord (fn x) (fr x) (fu x)) := by
  have hp := polyTime_and kit (kit.comp kit.isPair hu)
    (kit.wordEq (kit.comp kit.fst hu) (kit.const [false]))
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hp (polyTime_isEvenState kit hn hr (kit.comp kit.snd hu)) (kit.const []))
  unfold isEvenVertWord isPair2
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

theorem isEvenVertWord_iff (n r : ℕ) (u : Word) :
    (!(isEvenVertWord (unary n) (unary r) u).isEmpty) = true ↔
      ∃ (a : Labels.Label n r) (z_Q w_A : Fin n → ℤ), u = encodeEvenVert a z_Q w_A := by
  unfold isEvenVertWord
  constructor
  · intro h
    by_cases hp : (isPair2 u && (fst u == [false])) = true
    · rw [if_pos hp] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨tg, us, rfl⟩ := (isPair2_iff_ex u).mp hp.1
      simp only [fst_pair, sndWord_pair] at hp h
      rcases hp with ⟨_, rfl⟩
      obtain ⟨a, z_Q, w_A, rfl⟩ := (isEvenStateWord_iff n r us).mp h
      exact ⟨a, z_Q, w_A, rfl⟩
    · rw [if_neg hp] at h; simp at h
  · rintro ⟨a, z_Q, w_A, rfl⟩
    have hs := (isEvenStateWord_iff n r (encodeEvenState a z_Q w_A)).mpr ⟨a, z_Q, w_A, rfl⟩
    dsimp only [encodeEvenVert]
    simp only [isPair2, unpair_pair, Option.isSome_some, fst_pair, beq_self_eq_true,
      Bool.and_self, ↓reduceIte, sndWord_pair, hs]

def isOddVertWord (wn wr u : Word) : Word :=
  if isPair2 u && (fst u == [true]) && isPair2 (sndWord u) && isPair2 (sndWord (sndWord u)) then
    if !(isEvenStateWord wn wr (fst (sndWord u))).isEmpty &&
       !(isValidIntVecWord wn (fst (sndWord (sndWord u)))).isEmpty &&
       !(isValidIntVecWord wn (sndWord (sndWord (sndWord u)))).isEmpty
    then [true] else []
  else []

theorem polyTime_isOddVert (kit : PolyTimeKit) {fn fr fu : Word → Word}
    (hn : TMPolyTime fn) (hr : TMPolyTime fr) (hu : TMPolyTime fu) :
    TMPolyTime (fun x => isOddVertWord (fn x) (fr x) (fu x)) := by
  have hs := kit.comp kit.snd hu
  have hxy := kit.comp kit.snd hs
  have hp := polyTime_and kit (polyTime_and kit (polyTime_and kit (kit.comp kit.isPair hu)
    (kit.wordEq (kit.comp kit.fst hu) (kit.const [true]))) (kit.comp kit.isPair hs))
    (kit.comp kit.isPair hxy)
  have hc := polyTime_and kit (polyTime_and kit
    (polyTime_isEvenState kit hn hr (kit.comp kit.fst hs))
    (polyTime_isValidIntVec kit hn (kit.comp kit.fst hxy)))
    (polyTime_isValidIntVec kit hn (kit.comp kit.snd hxy))
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hp (kit.ite hc (kit.const [true]) (kit.const [])) (kit.const []))
  unfold isOddVertWord isPair2
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

theorem isOddVertWord_iff (n r : ℕ) (u : Word) :
    (!(isOddVertWord (unary n) (unary r) u).isEmpty) = true ↔
      ∃ (a : Labels.Label n r) (z_Q w_A x y : Fin n → ℤ), u = encodeOddVert a z_Q w_A x y := by
  unfold isOddVertWord
  constructor
  · intro h
    by_cases hp : (isPair2 u && (fst u == [true]) && isPair2 (sndWord u) && isPair2 (sndWord (sndWord u))) = true
    · rw [if_pos hp] at h
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      obtain ⟨tg, usxy, rfl⟩ := (isPair2_iff_ex u).mp hp.1.1.1
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨us, uxy, rfl⟩ := (isPair2_iff_ex usxy).mp hp.1.2
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨wx, wy, rfl⟩ := (isPair2_iff_ex uxy).mp hp.2
      rcases hp with ⟨⟨⟨_, rfl⟩, _⟩, _⟩
      simp only [fst_pair, sndWord_pair] at h
      rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true] at h
      obtain ⟨a, z_Q, w_A, rfl⟩ := (isEvenStateWord_iff n r us).mp h.1.1
      obtain ⟨x, rfl⟩ := (isValidIntVecWord_iff n wx).mp h.1.2
      obtain ⟨y, rfl⟩ := (isValidIntVecWord_iff n wy).mp h.2
      exact ⟨a, z_Q, w_A, x, y, rfl⟩
    · rw [if_neg hp] at h; simp at h
  · rintro ⟨a, z_Q, w_A, x, y, rfl⟩
    have hs := (isEvenStateWord_iff n r (encodeEvenState a z_Q w_A)).mpr ⟨a, z_Q, w_A, rfl⟩
    have hx := (isValidIntVecWord_iff n (encodeFinVec encodeInt x)).mpr ⟨x, rfl⟩
    have hy := (isValidIntVecWord_iff n (encodeFinVec encodeInt y)).mpr ⟨y, rfl⟩
    dsimp only [encodeOddVert]
    simp only [isPair2, unpair_pair, Option.isSome_some, fst_pair, sndWord_pair,
      beq_self_eq_true, Bool.and_self, ↓reduceIte, not_isEmpty_ite_bool, Bool.and_eq_true,
      hs, hx, hy, and_self]
    decide

def stepDataFromOddEven (u v : Word) : Word :=
  let uS := fst (sndWord u)
  let uxy := sndWord (sndWord u)
  let vS := sndWord v
  pair (fst uS) (pair (fst (sndWord uS)) (pair (sndWord (sndWord uS))
    (pair (fst uxy) (pair (sndWord uxy) vS))))

theorem polyTime_stepDataFromOddEven (kit : PolyTimeKit) {fu fv : Word → Word}
    (hu : TMPolyTime fu) (hv : TMPolyTime fv) :
    TMPolyTime (fun x => stepDataFromOddEven (fu x) (fv x)) := by
  have huS := kit.comp kit.fst (kit.comp kit.snd hu)
  have huxy := kit.comp kit.snd (kit.comp kit.snd hu)
  have hvS := kit.comp kit.snd hv
  exact kit.pair_fun (kit.comp kit.fst huS)
    (kit.pair_fun (kit.comp kit.fst (kit.comp kit.snd huS))
      (kit.pair_fun (kit.comp kit.snd (kit.comp kit.snd huS))
        (kit.pair_fun (kit.comp kit.fst huxy) (kit.pair_fun (kit.comp kit.snd huxy) hvS))))

theorem stepDataFromOddEven_encode {n r : ℕ} (a : Labels.Label n r) (z_Q w_A x y : Fin n → ℤ)
    (a' : Labels.Label n r) (z_Q' w_A' : Fin n → ℤ) :
    stepDataFromOddEven (encodeOddVert a z_Q w_A x y) (encodeEvenVert a' z_Q' w_A') =
      encodeOrbitStepData a z_Q w_A x y a' z_Q' w_A' := by
  unfold stepDataFromOddEven encodeOddVert encodeEvenVert encodeEvenState encodeOrbitStepData
  simp only [fst_pair, sndWord_pair]

def orbitPathHeaderWord (q : Word) : Word :=
  if isPair2 q && isPair2 (sndWord q) && isPair2 (sndWord (sndWord q)) &&
     isPair2 (sndWord (sndWord (sndWord q))) then
    let ctx := fst q
    let wLen := fst (sndWord q)
    let wStart := fst (sndWord (sndWord q))
    let wMode := fst (sndWord (sndWord (sndWord q)))
    let wGoal := sndWord (sndWord (sndWord (sndWord q)))
    if !(isValidOrbitValidCtxWord ctx).isEmpty then
      let wn := fst3 (ctxWp ctx)
      let wr := snd3 (ctxWp ctx)
      if !(isValidNatWord wLen).isEmpty &&
         !(natLtWord (encodeNat 0) wLen).isEmpty &&
         !(isEvenStateWord wn wr wStart).isEmpty then
        if wMode == [] then
          if isPair2 wGoal && !(isValidIntMatrixWord wn wr (fst wGoal)).isEmpty &&
             !(isValidIntVecWord wn (sndWord wGoal)).isEmpty then [true] else []
        else if wMode == [true] then
          if !(isEvenStateWord wn wr wGoal).isEmpty then [true] else []
        else []
      else []
    else []
  else []

theorem polyTime_orbitPathHeader (kit : PolyTimeKit) : TMPolyTime orbitPathHeaderWord := by
  have hp := polyTime_and kit (polyTime_and kit (polyTime_and kit (kit.comp kit.isPair kit.id)
    (kit.comp kit.isPair kit.snd)) (kit.comp kit.isPair (kit.comp kit.snd kit.snd)))
    (kit.comp kit.isPair (kit.comp kit.snd (kit.comp kit.snd kit.snd)))
  have hctx := kit.fst
  have hwLen := kit.comp kit.fst kit.snd
  have hwStart := kit.comp kit.fst (kit.comp kit.snd kit.snd)
  have hr3 := kit.comp kit.snd (kit.comp kit.snd kit.snd)
  have hwMode := kit.comp kit.fst hr3
  have hwGoal := kit.comp kit.snd hr3
  have hwn := polyTime_fst3 kit (polyTime_ctxWp kit hctx)
  have hwr := polyTime_snd3 kit (polyTime_ctxWp kit hctx)
  have hcBase := polyTime_and kit (polyTime_and kit (polyTime_isValidNat kit hwLen)
    (polyTime_natLt kit (kit.const (encodeNat 0)) hwLen))
    (polyTime_isEvenState kit hwn hwr hwStart)
  have hm0 := polyTime_and kit (polyTime_and kit (kit.comp kit.isPair hwGoal)
    (polyTime_isValidIntMatrix kit hwn hwr (kit.comp kit.fst hwGoal)))
    (polyTime_isValidIntVec kit hwn (kit.comp kit.snd hwGoal))
  have hm1 := polyTime_isEvenState kit hwn hwr hwGoal
  have hmode := kit.ite (kit.wordEq hwMode (kit.const []))
    (kit.ite hm0 (kit.const [true]) (kit.const []))
    (kit.ite (kit.wordEq hwMode (kit.const [true]))
      (kit.ite hm1 (kit.const [true]) (kit.const [])) (kit.const []))
  refine tmpoly_congr (fun q => ?_)
    (kit.ite hp (kit.ite (polyTime_isValidOrbitValidCtx kit hctx)
      (kit.ite hcBase hmode (kit.const [])) (kit.const [])) (kit.const []))
  unfold orbitPathHeaderWord isPair2
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

def orbitPathStartWord (pq : Word) : Word :=
  let q := fst pq; let w := sndWord pq
  let ctx := fst q; let wn := fst3 (ctxWp ctx); let wr := snd3 (ctxWp ctx)
  let wStart := fst (sndWord (sndWord q))
  if !(isEvenVertWord wn wr w).isEmpty && (sndWord w == wStart) then [true] else []

def orbitPathGoalWord (pq : Word) : Word :=
  let q := fst pq; let w := sndWord pq
  let ctx := fst q; let wn := fst3 (ctxWp ctx); let wr := snd3 (ctxWp ctx)
  let wMode := fst (sndWord (sndWord (sndWord q)))
  let wGoal := sndWord (sndWord (sndWord (sndWord q)))
  if !(isEvenVertWord wn wr w).isEmpty then
    if wMode == [] then
      if (fst (sndWord w) == fst wGoal) && (fst (sndWord (sndWord w)) == sndWord wGoal)
      then [true] else []
    else if sndWord w == wGoal then [true] else []
  else []

def orbitPathEdgeWord (puv : Word) : Word :=
  let q := fst puv; let u := fst (sndWord puv); let v := sndWord (sndWord puv)
  let ctx := fst q; let wn := fst3 (ctxWp ctx); let wr := snd3 (ctxWp ctx)
  if !(isEvenVertWord wn wr u).isEmpty then
    if !(isOddVertWord wn wr v).isEmpty && (sndWord u == fst (sndWord v)) then [true] else []
  else if !(isOddVertWord wn wr u).isEmpty then
    if !(isEvenVertWord wn wr v).isEmpty &&
       !(orbitStepCheckWord edgeWitnessWidthPoly quotStateWidthPoly aStateWidthPoly
           (ctxStepCtxWord ctx) (stepDataFromOddEven u v)).isEmpty
    then [true] else []
  else []

theorem polyTime_orbitPathStart (kit : PolyTimeKit) : TMPolyTime orbitPathStartWord := by
  have hctx := kit.comp kit.fst kit.fst
  have hwn := polyTime_fst3 kit (polyTime_ctxWp kit hctx)
  have hwr := polyTime_snd3 kit (polyTime_ctxWp kit hctx)
  have hw := kit.snd
  have hwStart := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd kit.fst))
  have hc := polyTime_and kit (polyTime_isEvenVert kit hwn hwr hw) (kit.wordEq (kit.comp kit.snd hw) hwStart)
  refine tmpoly_congr (fun pq => ?_) (kit.ite hc (kit.const [true]) (kit.const []))
  unfold orbitPathStartWord; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

theorem polyTime_orbitPathGoal (kit : PolyTimeKit) : TMPolyTime orbitPathGoalWord := by
  have hctx := kit.comp kit.fst kit.fst
  have hwn := polyTime_fst3 kit (polyTime_ctxWp kit hctx)
  have hwr := polyTime_snd3 kit (polyTime_ctxWp kit hctx)
  have hw := kit.snd
  have hr3 := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))
  have hwMode := kit.comp kit.fst hr3
  have hwGoal := kit.comp kit.snd hr3
  have hm0 := polyTime_and kit
    (kit.wordEq (kit.comp kit.fst (kit.comp kit.snd hw)) (kit.comp kit.fst hwGoal))
    (kit.wordEq (kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd hw))) (kit.comp kit.snd hwGoal))
  have hm1 := kit.wordEq (kit.comp kit.snd hw) hwGoal
  have hbody := kit.ite (kit.wordEq hwMode (kit.const []))
    (kit.ite hm0 (kit.const [true]) (kit.const []))
    (kit.ite hm1 (kit.const [true]) (kit.const []))
  refine tmpoly_congr (fun pq => ?_)
    (kit.ite (polyTime_isEvenVert kit hwn hwr hw) hbody (kit.const []))
  unfold orbitPathGoalWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.not_not]

theorem polyTime_orbitPathEdge (kit : PolyTimeKit) : TMPolyTime orbitPathEdgeWord := by
  have hctx := kit.comp kit.fst kit.fst
  have hwn := polyTime_fst3 kit (polyTime_ctxWp kit hctx)
  have hwr := polyTime_snd3 kit (polyTime_ctxWp kit hctx)
  have hu := kit.comp kit.fst kit.snd
  have hv := kit.comp kit.snd kit.snd
  have hev_u := polyTime_isEvenVert kit hwn hwr hu
  have hod_u := polyTime_isOddVert kit hwn hwr hu
  have hc1 := polyTime_and kit (polyTime_isOddVert kit hwn hwr hv)
    (kit.wordEq (kit.comp kit.snd hu) (kit.comp kit.fst (kit.comp kit.snd hv)))
  have hstep := polyTime_orbitStepCheck kit edgeWitnessWidthPoly quotStateWidthPoly aStateWidthPoly
    (polyTime_ctxStepCtx kit hctx) (polyTime_stepDataFromOddEven kit hu hv)
  have hc2 := polyTime_and kit (polyTime_isEvenVert kit hwn hwr hv) hstep
  refine tmpoly_congr (fun puv => ?_)
    (kit.ite hev_u (kit.ite hc1 (kit.const [true]) (kit.const []))
      (kit.ite hod_u (kit.ite hc2 (kit.const [true]) (kit.const [])) (kit.const [])))
  unfold orbitPathEdgeWord; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

private def orbitPathVertLen (q : Word) : ℕ :=
  if isPair2 q && !(isValidOrbitValidCtxWord (fst q)).isEmpty then ctxVertLen (fst q) else 0

private def orbitPathTargetLen (q : Word) : ℕ :=
  if isPair2 q && isPair2 (sndWord q) && !(isValidNatWord (fst (sndWord q))).isEmpty &&
     !(natLtWord (encodeNat 0) (fst (sndWord q))).isEmpty then
    match decodeNat (fst (sndWord q)) with
    | some k => 2 * k
    | none => 2
  else 2

/-- Bipartite 2-step Savitch reachability predicate on `q = pair ctx (pair wLen (pair wStart (pair wMode wGoal)))`. -/
def orbitPathPred (q : Word) : Prop :=
  (!(orbitPathHeaderWord q).isEmpty) = true ∧
    ∃ z : ℕ → Word,
      (∀ t ≤ orbitPathTargetLen q, (z t).length ≤ orbitPathVertLen q) ∧
      (!(orbitPathStartWord (pair q (z 0))).isEmpty) = true ∧
      (!(orbitPathGoalWord (pair q (z (orbitPathTargetLen q)))).isEmpty) = true ∧
      ∀ t < orbitPathTargetLen q, (!(orbitPathEdgeWord (pair q (pair (z t) (z (t + 1))))).isEmpty) = true

theorem orbitPathPred_hasBinaryLoop : VerifiersB.HasBinaryLoop orbitPathPred := by
  let kit := RegDSL.regDSL_kit
  have hvl_pt : TMPolyTime (fun q => unary (orbitPathVertLen q)) := by
    have hc := polyTime_and kit (kit.comp kit.isPair kit.id)
      (polyTime_isValidOrbitValidCtx kit kit.fst)
    refine tmpoly_congr (fun q => ?_) (kit.ite hc (polyTime_ctxVertLenWord kit kit.fst) (kit.const []))
    unfold orbitPathVertLen isPair2
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
    by_cases h1 : ((unpair q).isSome && !(isValidOrbitValidCtxWord (fst q)).isEmpty) = true
    · rw [if_pos h1, if_pos h1, ctxVertLenWord_eq_unary_of_valid ((Bool.and_eq_true _ _).mp h1).2]
    · rw [if_neg h1, if_neg h1]; rfl
  have htl_pt : TMPolyTime (fun q => encodeNat (orbitPathTargetLen q)) := by
    have hwLen := kit.comp kit.fst kit.snd
    have hc := polyTime_and kit (polyTime_and kit (polyTime_and kit (kit.comp kit.isPair kit.id)
      (kit.comp kit.isPair kit.snd)) (polyTime_isValidNat kit hwLen))
      (polyTime_natLt kit (kit.const (encodeNat 0)) hwLen)
    refine tmpoly_congr (fun q => ?_)
      (kit.ite hc (polyTime_natAdd kit hwLen hwLen) (kit.const (encodeNat 2)))
    unfold orbitPathTargetLen isPair2
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]
    by_cases h1 : ((unpair q).isSome && ((unpair (sndWord q)).isSome &&
        (!(isValidNatWord (fst (sndWord q))).isEmpty &&
         !(natLtWord (encodeNat 0) (fst (sndWord q))).isEmpty))) = true
    · rw [if_pos h1, if_pos h1]
      simp only [Bool.and_eq_true] at h1
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ((isValidNatWord_eq_true_iff _).mp h1.2.2.1)
      have hweq : fst (sndWord q) = encodeNat k := (decodeNat_eq_some_iff _ _).mp hk
      rw [hk, hweq, natAddWord_encodeNat, ← two_mul]
    · rw [if_neg h1, if_neg h1]
  have htl_pos : ∀ q, 1 ≤ orbitPathTargetLen q := fun q => by
    unfold orbitPathTargetLen
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp ((isValidNatWord_eq_true_iff _).mp h.1.2)
      have hweq : fst (sndWord q) = encodeNat k := (decodeNat_eq_some_iff _ _).mp hk
      have hpos := h.2
      rw [hweq, natLtWord_encodeNat, not_isEmpty_boolWord, decide_eq_true_eq] at hpos
      rw [hk]; dsimp only; omega
    · omega
  have hsav := savitchExistsWordPath_binaryLoop orbitPathVertLen orbitPathTargetLen
    (fun q w => (!(orbitPathStartWord (pair q w)).isEmpty) = true)
    (fun q w => (!(orbitPathGoalWord (pair q w)).isEmpty) = true)
    (fun q u v => (!(orbitPathEdgeWord (pair q (pair u v))).isEmpty) = true)
    orbitPathStartWord orbitPathGoalWord orbitPathEdgeWord
    hvl_pt htl_pt (polyTime_orbitPathStart kit) (polyTime_orbitPathGoal kit) (polyTime_orbitPathEdge kit)
    htl_pos (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) (fun _ _ _ _ _ => Iff.rfl)
  exact VerifiersB.HasBinaryLoop.inter
    (VerifiersB.HasBinaryLoop.ofPolyTimeBool (polyTime_orbitPathHeader kit) (fun _ => Iff.rfl)) hsav

theorem orbitPathPred_iff {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (hΦF : C.Φ_F.natDegree ≤ n) (hVAF : C.V_AF.natDegree ≤ n)
    {k : ℕ} (hk : 1 ≤ k) (a0 : Labels.Label n r) (z0 w0 : Fin n → ℤ)
    (mode : Bool) (a_g : Labels.Label n r) (z_g w_g : Fin n → ℤ) :
    let ctx := encodeOrbitValidCtx P C
    let wGoal := if mode then encodeEvenState a_g z_g w_g else
      pair (encodeFinMatrix encodeInt (Matrix.of a_g)) (encodeFinVec encodeInt z_g)
    let q := pair ctx (pair (encodeNat k) (pair (encodeEvenState a0 z0 w0) (pair (boolWord mode) wGoal)))
    orbitPathPred q ↔
      ∃ (a_seq : ℕ → Labels.Label n r) (z_Q_seq w_A_seq x_seq y_seq : ℕ → Fin n → ℤ),
        a_seq 0 = a0 ∧ z_Q_seq 0 = z0 ∧ w_A_seq 0 = w0 ∧
        (∀ t < k, OrbitStepExec P C (a_seq t) (z_Q_seq t) (w_A_seq t)
          (x_seq t) (y_seq t) (a_seq (t + 1)) (z_Q_seq (t + 1)) (w_A_seq (t + 1))) ∧
        a_seq k = a_g ∧ z_Q_seq k = z_g ∧ (mode = true → w_A_seq k = w_g) := by
  intro ctx wGoal q
  have hctx_v : (!(isValidOrbitValidCtxWord ctx).isEmpty) = true := isValidOrbitValidCtxWord_encode P C
  have hwn : fst3 (ctxWp ctx) = unary n := by
    simp [ctx, encodeOrbitValidCtx, encodeOrbitValidCtxRaw, ctxWp, Decision.encodePackedRows]
  have hwr : snd3 (ctxWp ctx) = unary r := by
    simp [ctx, encodeOrbitValidCtx, encodeOrbitValidCtxRaw, ctxWp, Decision.encodePackedRows]
  have hStepCtx : ctxStepCtxWord ctx = encodeOrbitStepCtx P C.M_mat C.tightMask
      (matPA C.M_mat C.Φ_F C.V_AF) (quotStepMat C.M_mat C.C_bas C.C_inv C.d_A C.d_V)
      C.C_inv C.c_C C.d_A C.d_V :=
    ctxStepCtxWord_spec P C.M_mat C.tightMask C.Φ_F C.V_AF C.c_AF C.d_A C.d_V
      C.C_bas C.C_inv C.c_C C.σ_isE C.a_lbl C.s_per C.x_init hΦF hVAF
  have hhdr : (!(orbitPathHeaderWord q).isEmpty) = true := by
    unfold orbitPathHeaderWord
    have hnat : (!(isValidNatWord (encodeNat k)).isEmpty) = true := (isValidNatWord_eq_true_iff _).mpr (by simp)
    have hpos : (!(natLtWord (encodeNat 0) (encodeNat k)).isEmpty) = true := by
      rw [natLtWord_encodeNat, not_isEmpty_boolWord, decide_eq_true_eq]; exact hk
    have hst : (!(isEvenStateWord (unary n) (unary r) (encodeEvenState a0 z0 w0)).isEmpty) = true :=
      (isEvenStateWord_iff n r _).mpr ⟨a0, z0, w0, rfl⟩
    simp only [q, isPair2, unpair_pair, Option.isSome_some, Bool.and_self, fst_pair, sndWord_pair]
    rw [if_pos (by decide), if_pos hctx_v, hwn, hwr, if_pos (by simp [hnat, hpos, hst])]
    cases mode
    · simp only [boolWord]
      have hm := (isValidIntMatrixWord_iff n r _).mpr ⟨Matrix.of a_g, rfl⟩
      have hv := (isValidIntVecWord_iff n _).mpr ⟨z_g, rfl⟩
      simp [wGoal, isPair2, hm, hv]
    · have hg := (isEvenStateWord_iff n r (encodeEvenState a_g z_g w_g)).mpr ⟨a_g, z_g, w_g, rfl⟩
      simp [boolWord, wGoal, hg]
  have htl : orbitPathTargetLen q = 2 * k := by
    unfold orbitPathTargetLen
    have hnat : (!(isValidNatWord (encodeNat k)).isEmpty) = true := (isValidNatWord_eq_true_iff _).mpr (by simp)
    have hpos : (!(natLtWord (encodeNat 0) (encodeNat k)).isEmpty) = true := by
      rw [natLtWord_encodeNat, not_isEmpty_boolWord, decide_eq_true_eq]; exact hk
    simp [q, isPair2, hnat, hpos, two_mul]
  have hvl : orbitPathVertLen q = ctxVertLen ctx := by
    unfold orbitPathVertLen
    rw [if_pos (by simp [q, isPair2]; simpa using hctx_v), fst_pair]
  have step_iff : ∀ (a : Labels.Label n r) (z_Q w_A x y : Fin n → ℤ)
      (a' : Labels.Label n r) (z_Q' w_A' : Fin n → ℤ),
      (!(orbitStepCheckWord edgeWitnessWidthPoly quotStateWidthPoly aStateWidthPoly
          (ctxStepCtxWord ctx) (encodeOrbitStepData a z_Q w_A x y a' z_Q' w_A')).isEmpty) = true ↔
        OrbitStepExec P C a z_Q w_A x y a' z_Q' w_A' := by
    intro a z_Q w_A x y a' z_Q' w_A'
    have hsp := orbitStepCheckWord_spec edgeWitnessWidthPoly quotStateWidthPoly aStateWidthPoly
      P C.M_mat C.tightMask (matPA C.M_mat C.Φ_F C.V_AF)
      (quotStepMat C.M_mat C.C_bas C.C_inv C.d_A C.d_V) C.C_inv C.c_C C.d_A C.d_V
      a z_Q w_A x y a' z_Q' w_A'
    dsimp only at hsp
    rw [hStepCtx, hsp]
    unfold OrbitStepExec quotCoord
    tauto
  constructor
  · rintro ⟨_, z, _, hz0, hzg, hze⟩
    rw [htl] at hzg hze
    have h0 : z 0 = encodeEvenVert a0 z0 w0 := by
      unfold orbitPathStartWord at hz0
      simp only [q, fst_pair, sndWord_pair, hwn, hwr] at hz0
      split_ifs at hz0 with hc
      · simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨a', z', w', hzeq⟩ := (isEvenVertWord_iff n r (z 0)).mp hc.1
        rw [hzeq, encodeEvenVert, sndWord_pair] at hc
        rw [hzeq, encodeEvenVert, hc.2]
        rfl
      · simp at hz0
    have heven_step : ∀ t < k,
        (∃ (a : Labels.Label n r) (z_Q w_A : Fin n → ℤ), z (2 * t) = encodeEvenVert a z_Q w_A) →
        ∃ (a : Labels.Label n r) (z_Q w_A x y : Fin n → ℤ)
          (a' : Labels.Label n r) (z_Q' w_A' : Fin n → ℤ),
          z (2 * t) = encodeEvenVert a z_Q w_A ∧
          z (2 * t + 1) = encodeOddVert a z_Q w_A x y ∧
          z (2 * (t + 1)) = encodeEvenVert a' z_Q' w_A' ∧
          OrbitStepExec P C a z_Q w_A x y a' z_Q' w_A' := by
      intro t ht ⟨a, z_Q, w_A, hzt⟩
      have he1 := hze (2 * t) (by omega)
      have he2 := hze (2 * t + 1) (by omega)
      unfold orbitPathEdgeWord at he1 he2
      simp only [q, fst_pair, sndWord_pair, hwn, hwr] at he1 he2
      have hev_t : (!(isEvenVertWord (unary n) (unary r) (z (2 * t))).isEmpty) = true := by
        rw [hzt]; exact (isEvenVertWord_iff n r _).mpr ⟨a, z_Q, w_A, rfl⟩
      rw [if_pos hev_t] at he1
      have hodd_t : ∃ x y, z (2 * t + 1) = encodeOddVert a z_Q w_A x y := by
        split_ifs at he1 with hc
        · simp only [Bool.and_eq_true, beq_iff_eq] at hc
          obtain ⟨a1, z1, w1, x, y, hzo⟩ := (isOddVertWord_iff n r _).mp hc.1
          rw [hzt, hzo] at hc
          simp only [encodeEvenVert, encodeOddVert, fst_pair, sndWord_pair] at hc
          obtain ⟨rfl, rfl, rfl⟩ := encodeEvenState_inj hc.2.symm
          exact ⟨x, y, hzo⟩
        · simp at he1
      obtain ⟨x, y, hzo⟩ := hodd_t
      have hne_ev : ¬ ((!(isEvenVertWord (unary n) (unary r) (z (2 * t + 1))).isEmpty) = true) := by
        rw [hzo, isEvenVertWord_iff]
        rintro ⟨a1, z1, w1, heq⟩
        have htg := (pair_inj heq).1
        simp [encodeOddVert] at htg
      have hod_v : (!(isOddVertWord (unary n) (unary r) (z (2 * t + 1))).isEmpty) = true :=
        (isOddVertWord_iff n r _).mpr ⟨a, z_Q, w_A, x, y, hzo⟩
      rw [if_neg hne_ev, if_pos hod_v] at he2
      split_ifs at he2 with hc2
      · simp only [Bool.and_eq_true] at hc2
        obtain ⟨a', z_Q', w_A', hz2⟩ := (isEvenVertWord_iff n r _).mp hc2.1
        rw [show 2 * t + 1 + 1 = 2 * (t + 1) by omega] at hc2 hz2
        rw [hzo, hz2, stepDataFromOddEven_encode] at hc2
        exact ⟨a, z_Q, w_A, x, y, a', z_Q', w_A', hzt, hzo, hz2, (step_iff _ _ _ _ _ _ _ _).mp hc2.2⟩
      · simp at he2
    have hall : ∀ t ≤ k, ∃ (a : Labels.Label n r) (z_Q w_A : Fin n → ℤ),
        z (2 * t) = encodeEvenVert a z_Q w_A := by
      intro t ht
      induction t with
      | zero => exact ⟨a0, z0, w0, h0⟩
      | succ t ih =>
        obtain ⟨_, _, _, _, _, a', z_Q', w_A', _, _, hz2, _⟩ := heven_step t (by omega) (ih (by omega))
        exact ⟨a', z_Q', w_A', hz2⟩
    have hseq : ∀ t : ℕ, ∃ (a : Labels.Label n r) (z_Q w_A : Fin n → ℤ),
        (t ≤ k → z (2 * t) = encodeEvenVert a z_Q w_A) := fun t =>
      if ht : t ≤ k then let ⟨a, z_Q, w_A, h⟩ := hall t ht; ⟨a, z_Q, w_A, fun _ => h⟩
      else ⟨a0, z0, w0, fun h => absurd h ht⟩
    choose a_seq z_Q_seq w_A_seq hseq_eq using hseq
    have hstep_ex : ∀ t : ℕ, ∃ x y : Fin n → ℤ,
        t < k → OrbitStepExec P C (a_seq t) (z_Q_seq t) (w_A_seq t)
          x y (a_seq (t + 1)) (z_Q_seq (t + 1)) (w_A_seq (t + 1)) := fun t => by
      by_cases ht : t < k
      · obtain ⟨a, z_Q, w_A, x, y, a', z_Q', w_A', hz1, _, hz2, hst⟩ :=
          heven_step t ht ⟨a_seq t, z_Q_seq t, w_A_seq t, hseq_eq t (by omega)⟩
        rw [hseq_eq t (by omega)] at hz1
        rw [hseq_eq (t + 1) (by omega)] at hz2
        obtain ⟨rfl, rfl, rfl⟩ := encodeEvenState_inj (pair_inj hz1).2
        obtain ⟨rfl, rfl, rfl⟩ := encodeEvenState_inj (pair_inj hz2).2
        exact ⟨x, y, fun _ => hst⟩
      · exact ⟨0, 0, fun h => absurd h ht⟩
    choose x_seq y_seq hxy using hstep_ex
    have ha0' : a_seq 0 = a0 ∧ z_Q_seq 0 = z0 ∧ w_A_seq 0 = w0 := by
      have he := hseq_eq 0 (Nat.zero_le k)
      rw [mul_zero, h0] at he
      exact encodeEvenState_inj (pair_inj he.symm).2
    have hgoal' : a_seq k = a_g ∧ z_Q_seq k = z_g ∧ (mode = true → w_A_seq k = w_g) := by
      have hek := hseq_eq k le_rfl
      unfold orbitPathGoalWord at hzg
      simp only [q, fst_pair, sndWord_pair, hwn, hwr] at hzg
      have hev_k : (!(isEvenVertWord (unary n) (unary r) (z (2 * k))).isEmpty) = true := by
        rw [hek]; exact (isEvenVertWord_iff n r _).mpr ⟨a_seq k, z_Q_seq k, w_A_seq k, rfl⟩
      rw [if_pos hev_k, hek] at hzg
      cases mode
      · rw [show boolWord false = [] from rfl] at hzg
        have hwG : wGoal = pair (encodeFinMatrix encodeInt (Matrix.of a_g)) (encodeFinVec encodeInt z_g) := rfl
        rw [if_pos (by decide), hwG] at hzg
        split_ifs at hzg with hc
        · simp only [Bool.and_eq_true, beq_iff_eq, encodeEvenVert, encodeEvenState,
            fst_pair, sndWord_pair] at hc
          have ha : a_seq k = a_g := funext fun i => funext fun j =>
            congrArg (fun M : Matrix (Fin n) (Fin r) ℤ => M i j) (encodeFinMatrix_inj encodeInt_injective hc.1)
          exact ⟨ha, encodeFinVec_inj encodeInt_injective hc.2, fun h => by cases h⟩
        · simp at hzg
      · rw [show boolWord true = [true] from rfl] at hzg
        have hwG : wGoal = encodeEvenState a_g z_g w_g := rfl
        rw [if_neg (by decide), hwG] at hzg
        split_ifs at hzg with hc
        · simp only [beq_iff_eq, encodeEvenVert, sndWord_pair] at hc
          obtain ⟨ha, hz, hw⟩ := encodeEvenState_inj hc
          exact ⟨ha, hz, fun _ => hw⟩
        · simp at hzg
    exact ⟨a_seq, z_Q_seq, w_A_seq, x_seq, y_seq, ha0'.1, ha0'.2.1, ha0'.2.2,
      fun t ht => hxy t ht, hgoal'⟩
  · rintro ⟨a_seq, z_Q_seq, w_A_seq, x_seq, y_seq, ha0, hz0, hw0, hsteps, hag, hzg, hwg⟩
    refine ⟨hhdr, ?_⟩
    let z : ℕ → Word := fun s =>
      if s % 2 = 0 then encodeEvenVert (a_seq (s / 2)) (z_Q_seq (s / 2)) (w_A_seq (s / 2))
      else encodeOddVert (a_seq (s / 2)) (z_Q_seq (s / 2)) (w_A_seq (s / 2)) (x_seq (s / 2)) (y_seq (s / 2))
    refine ⟨z, fun s hs => ?_, ?_, ?_, fun s hs => ?_⟩
    · rw [hvl]; dsimp only [ctx]; rw [encodeOrbitValidCtx, ctxVertLen_encode]
      rw [htl] at hs
      let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
      let B_max := Labels.boxWidth P + edgeWitnessWidthPoly.eval L +
        quotStateWidthPoly.eval L + aStateWidthPoly.eval L + 2
      have hBl : Labels.boxWidth P + 2 ≤ B_max := by dsimp [B_max]; omega
      have hBq : quotStateWidthPoly.eval L + 2 ≤ B_max := by dsimp [B_max]; omega
      have hBa : aStateWidthPoly.eval L + 2 ≤ B_max := by dsimp [B_max]; omega
      have hBe : edgeWitnessWidthPoly.eval L + 2 ≤ B_max := by dsimp [B_max]; omega
      by_cases hpar : s % 2 = 0
      · simp only [z, if_pos hpar]
        have hdiv : s / 2 ≤ k := by omega
        by_cases hlt : s / 2 < k
        · obtain ⟨_, _, _, _, _, ha_in, _, hzQ_bd, _, _, _, _, hwA_bd, _⟩ := hsteps (s / 2) hlt
          exact length_encodeEvenVert_le ha_in hzQ_bd hwA_bd hBl hBq hBa
        · have heq : s / 2 = k := by omega
          have hk1 : k - 1 < k := by omega
          obtain ⟨_, _, _, _, _, _, ha_in', _, hzQ_bd', _, _, _, _, hwA_bd', _⟩ := hsteps (k - 1) hk1
          rw [show k - 1 + 1 = k by omega] at ha_in' hzQ_bd' hwA_bd'
          rw [heq]
          exact length_encodeEvenVert_le ha_in' hzQ_bd' hwA_bd' hBl hBq hBa
      · simp only [z, if_neg hpar]
        have hdiv : s / 2 < k := by omega
        obtain ⟨hx_bd, hy_bd, _, _, _, ha_in, _, hzQ_bd, _, _, _, _, hwA_bd, _⟩ := hsteps (s / 2) hdiv
        exact length_encodeOddVert_le ha_in hzQ_bd hwA_bd hx_bd hy_bd hBl hBq hBa hBe
    · have hz0_eq : z 0 = encodeEvenVert a0 z0 w0 := by
        simp [z, ha0, hz0, hw0]
      unfold orbitPathStartWord
      simp only [q, fst_pair, sndWord_pair, hwn, hwr, hz0_eq]
      have hev := (isEvenVertWord_iff n r _).mpr ⟨a0, z0, w0, rfl⟩
      have heq : sndWord (encodeEvenVert a0 z0 w0) = encodeEvenState a0 z0 w0 := by
        dsimp only [encodeEvenVert]; rw [sndWord_pair]
      rw [if_pos (by simp only [Bool.and_eq_true, hev, heq, beq_self_eq_true, and_self])]
      decide
    · have hzk_eq : z (2 * k) = encodeEvenVert (a_seq k) (z_Q_seq k) (w_A_seq k) := by
        simp [z]
      rw [htl, hzk_eq]
      unfold orbitPathGoalWord
      simp only [q, fst_pair, sndWord_pair, hwn, hwr]
      have hev := (isEvenVertWord_iff n r _).mpr ⟨a_seq k, z_Q_seq k, w_A_seq k, rfl⟩
      rw [if_pos hev]
      cases mode
      · rw [show boolWord false = [] from rfl]
        have hwG : wGoal = pair (encodeFinMatrix encodeInt (Matrix.of a_g)) (encodeFinVec encodeInt z_g) := rfl
        rw [hwG, if_pos (by decide)]
        simp only [encodeEvenVert, encodeEvenState, fst_pair, sndWord_pair,
          hag, hzg, beq_self_eq_true, Bool.and_self, ↓reduceIte]
        decide
      · rw [show boolWord true = [true] from rfl]
        have hwG : wGoal = encodeEvenState a_g z_g w_g := rfl
        rw [hwG, if_neg (by decide)]
        simp only [encodeEvenVert, sndWord_pair, hag, hzg, hwg rfl, beq_self_eq_true, ↓reduceIte]
        decide
    · rw [htl] at hs
      by_cases hpar : s % 2 = 0
      · have hpar1 : (s + 1) % 2 ≠ 0 := by omega
        have hdiv1 : (s + 1) / 2 = s / 2 := by omega
        have hz_s : z s = encodeEvenVert (a_seq (s / 2)) (z_Q_seq (s / 2)) (w_A_seq (s / 2)) := by
          simp [z, hpar]
        have hz_s1 : z (s + 1) = encodeOddVert (a_seq (s / 2)) (z_Q_seq (s / 2)) (w_A_seq (s / 2))
            (x_seq (s / 2)) (y_seq (s / 2)) := by
          simp [z, hpar1, hdiv1]
        unfold orbitPathEdgeWord
        simp only [q, fst_pair, sndWord_pair, hwn, hwr, hz_s, hz_s1]
        have hev := (isEvenVertWord_iff n r _).mpr ⟨a_seq (s / 2), z_Q_seq (s / 2), w_A_seq (s / 2), rfl⟩
        have hod := (isOddVertWord_iff n r _).mpr
          ⟨a_seq (s / 2), z_Q_seq (s / 2), w_A_seq (s / 2), x_seq (s / 2), y_seq (s / 2), rfl⟩
        rw [if_pos hev]
        have heq : sndWord (encodeEvenVert (a_seq (s / 2)) (z_Q_seq (s / 2)) (w_A_seq (s / 2))) =
            fst (sndWord (encodeOddVert (a_seq (s / 2)) (z_Q_seq (s / 2)) (w_A_seq (s / 2))
              (x_seq (s / 2)) (y_seq (s / 2)))) := by
          dsimp only [encodeEvenVert, encodeOddVert]; rw [sndWord_pair, sndWord_pair, fst_pair]
        rw [if_pos (by simp only [Bool.and_eq_true, hod, heq, beq_self_eq_true, and_self])]
        decide
      · have hpar1 : (s + 1) % 2 = 0 := by omega
        have hdiv1 : (s + 1) / 2 = s / 2 + 1 := by omega
        have hdiv_lt : s / 2 < k := by omega
        have hz_s : z s = encodeOddVert (a_seq (s / 2)) (z_Q_seq (s / 2)) (w_A_seq (s / 2))
            (x_seq (s / 2)) (y_seq (s / 2)) := by
          simp [z, hpar]
        have hz_s1 : z (s + 1) = encodeEvenVert (a_seq (s / 2 + 1)) (z_Q_seq (s / 2 + 1)) (w_A_seq (s / 2 + 1)) := by
          simp [z, hpar1, hdiv1]
        unfold orbitPathEdgeWord
        simp only [q, fst_pair, sndWord_pair, hwn, hwr, hz_s, hz_s1]
        have hne_ev : ¬ ((!(isEvenVertWord (unary n) (unary r)
            (encodeOddVert (a_seq (s / 2)) (z_Q_seq (s / 2)) (w_A_seq (s / 2))
              (x_seq (s / 2)) (y_seq (s / 2)))).isEmpty) = true) := by
          rw [isEvenVertWord_iff]
          rintro ⟨a', z', w', heq⟩
          have htg := (pair_inj heq).1
          simp [encodeOddVert] at htg
        have hod := (isOddVertWord_iff n r _).mpr
          ⟨a_seq (s / 2), z_Q_seq (s / 2), w_A_seq (s / 2), x_seq (s / 2), y_seq (s / 2), rfl⟩
        have hev := (isEvenVertWord_iff n r _).mpr
          ⟨a_seq (s / 2 + 1), z_Q_seq (s / 2 + 1), w_A_seq (s / 2 + 1), rfl⟩
        rw [if_neg (by simp [hne_ev]), if_pos hod, stepDataFromOddEven_encode]
        have hst := (step_iff _ _ _ _ _ _ _ _).mpr (hsteps (s / 2) hdiv_lt)
        simp [hev, hst]

end OrbitPathSavitch

end SLC.Unconditional.P65OrbitLoop
end