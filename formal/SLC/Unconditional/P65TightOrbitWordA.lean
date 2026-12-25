import SLC.Unconditional.VerifiersPSPACEFinal5d

/-! # Unconditional `PSPACE` Verifiers: Bounded-Box Tightness & Orbit Word Ops Part A (`P65TightOrbitWordA`) -/

noncomputable section

namespace SLC.Unconditional.P65TightOrbitWord

open Matrix Polynomial Finset
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Labels SLC.Concise.GuardOrbit SLC.Concise.Differences SLC.Concise.PeriodicComplete
open SLC.Unconditional SLC.Unconditional.Arith SLC.Unconditional.VerifiersB

/-! ## Section 1: Shared Word Validators and Vector Operations -/

section SharedHelpers

lemma unary_add_u (a b : ℕ) : unary a ++ unary b = unary (a + b) := by
  simp [unary, ← List.replicate_add]

lemma isPair2_iff_ex (w : Word) : isPair2 w = true ↔ ∃ a b, w = pair a b := by
  unfold isPair2
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp h
    exact ⟨a, b, pair_of_unpair hab⟩
  · rintro ⟨a, b, rfl⟩
    simp

lemma isValidUnaryWord_iff_ex (w : Word) :
    (!(isValidUnaryWord w).isEmpty) = true ↔ ∃ n : ℕ, w = unary n := by
  rw [isValidUnaryWord_eq_true_iff, Option.isSome_iff_exists]
  exact exists_congr fun n => decodeUnary_eq_some_iff w n

lemma encodeFinVec_inj {α : Type} {enc : α → Word} (henc : Function.Injective enc)
    {m : ℕ} : Function.Injective (encodeFinVec enc : (Fin m → α) → Word) := by
  intro u v h
  have h1 : encodeList id (List.map enc (List.ofFn u)) =
      encodeList id (List.map enc (List.ofFn v)) := by
    rw [← encodeList_eq_encodeList_id, ← encodeList_eq_encodeList_id]
    exact h
  have h2 := congrArg (decodeList some) h1
  rw [decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl),
    decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)] at h2
  have h' := Option.some.inj h2
  funext i
  have hg := congrArg (fun l : List Word => l[i.val]?) h'
  simp only [List.getElem?_map, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.map_some,
    Option.some.injEq] at hg
  exact henc hg

lemma encodeFinMatrix_inj {α : Type} {enc : α → Word} (henc : Function.Injective enc)
    {m n : ℕ} : Function.Injective (encodeFinMatrix enc : Matrix (Fin m) (Fin n) α → Word) := by
  intro A B h
  have h1 : encodeList id (List.map (encodeList enc) (List.ofFn fun i : Fin m => List.ofFn (A i))) =
      encodeList id (List.map (encodeList enc) (List.ofFn fun i : Fin m => List.ofFn (B i))) := by
    rw [← encodeList_eq_encodeList_id, ← encodeList_eq_encodeList_id]
    exact h
  have h2 := congrArg (decodeList some) h1
  rw [decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl),
    decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)] at h2
  have h' := Option.some.inj h2
  ext i j
  have hrow := congrArg (fun l : List Word => l[i.val]?) h'
  simp only [List.getElem?_map, List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.map_some,
    Option.some.injEq] at hrow
  exact congrFun (encodeFinVec_inj henc hrow) j

lemma listGetWord_encodeFinVec {α : Type} (enc : α → Word) {n : ℕ}
    (v : Fin n → α) (i : Fin n) :
    listGetWord (unary i.val) (encodeFinVec enc v) = enc (v i) := by
  unfold encodeFinVec
  rw [encodeList_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [i.isLt]),
    List.getElem_map, List.getElem_ofFn]

lemma listGetWord_encodeFinMatrix {α : Type} (enc : α → Word) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) α) (i : Fin m) :
    listGetWord (unary i.val) (encodeFinMatrix enc M) = encodeFinVec enc (M i) := by
  unfold encodeFinMatrix encodeFinVec
  rw [encodeList_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [i.isLt]),
    List.getElem_map, List.getElem_ofFn]

lemma listGetWord_encodeFinMatrix_entry {α : Type} (enc : α → Word) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) α) (i : Fin m) (j : Fin n) :
    listGetWord (unary j.val) (listGetWord (unary i.val) (encodeFinMatrix enc M)) = enc (M i j) := by
  rw [listGetWord_encodeFinMatrix, listGetWord_encodeFinVec]

/-- Validate `boolWord b` (`[true]` or `[]`). -/
def isValidBoolWord (w : Word) : Word :=
  boolWord (w == [true] || w == [])

theorem isValidBoolWord_iff (w : Word) :
    (!(isValidBoolWord w).isEmpty) = true ↔ ∃ b : Bool, w = boolWord b := by
  unfold isValidBoolWord
  rw [not_isEmpty_boolWord, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  · rintro ⟨b, rfl⟩
    cases b <;> simp

theorem polyTime_isValidBool (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) :
    TMPolyTime (fun x => isValidBoolWord (fw x)) := by
  refine tmpoly_congr (fun x => ?_)
    (polyTime_or kit (kit.wordEq hw (kit.const [true])) (kit.wordEq hw (kit.const [])))
  unfold isValidBoolWord
  cases fw x == [true] <;> cases fw x == [] <;> rfl

/-- Validate an encoded `Fin n → Bool` vector matching `encodeFinVec boolWord v`. -/
def isValidBoolVecWord (wn wv : Word) : Word :=
  if !(isValidUnaryWord wn).isEmpty &&
     !(isValidListWord isValidBoolWord wv).isEmpty &&
     (listLengthUnaryWord wv == wn)
  then [true] else []

theorem isValidBoolVecWord_iff (n : ℕ) (wv : Word) :
    (!(isValidBoolVecWord (unary n) wv).isEmpty) = true ↔
      ∃ v : Fin n → Bool, wv = encodeFinVec boolWord v := by
  unfold isValidBoolVecWord
  rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true, isValidUnaryWord_iff_ex,
    isValidListWord_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨_, ⟨ws, rfl, hmem⟩⟩, hlen⟩
    rw [listLengthUnaryWord_encodeList] at hlen
    have hlen' : ws.length = n := unary_injective hlen
    have hdec : ∀ u ∈ ws, ∃ b : Bool, u = boolWord b := fun u hu =>
      (isValidBoolWord_iff u).mp (hmem u hu)
    choose fn hfn using fun i : Fin n => hdec ws[i.val] (List.getElem_mem (by omega))
    refine ⟨fn, ?_⟩
    unfold encodeFinVec
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp [hlen']
    · intro i hi _
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, Function.comp_apply]
      exact hfn ⟨i, by omega⟩
  · rintro ⟨v, rfl⟩
    refine ⟨⟨⟨n, rfl⟩, ⟨List.map boolWord (List.ofFn v), ?_, ?_⟩⟩, ?_⟩
    · unfold encodeFinVec; rw [encodeList_eq_encodeList_id]
    · intro u hu
      simp only [List.mem_map, List.mem_ofFn] at hu
      rcases hu with ⟨b, ⟨i, rfl⟩, rfl⟩
      exact (isValidBoolWord_iff _).mpr ⟨v i, rfl⟩
    · unfold encodeFinVec
      rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map,
        List.length_ofFn]

theorem polyTime_isValidBoolVec (kit : PolyTimeKit) {fn fv : Word → Word}
    (hn : TMPolyTime fn) (hv : TMPolyTime fv) :
    TMPolyTime (fun x => isValidBoolVecWord (fn x) (fv x)) := by
  have hcond := polyTime_and kit (polyTime_isValidUnary kit hn)
    (polyTime_and kit (polyTime_isValidList kit (polyTime_isValidBool kit kit.id) hv)
      (kit.wordEq (polyTime_listLengthUnary kit hv) hn))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidBoolVecWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-- Validate an encoded `Fin n → ℤ` vector matching `encodeFinVec encodeInt v`. -/
def isValidIntVecWord (wn wv : Word) : Word :=
  if !(isValidUnaryWord wn).isEmpty &&
     !(isValidListWord isValidIntWord wv).isEmpty &&
     (listLengthUnaryWord wv == wn)
  then [true] else []

theorem isValidIntVecWord_iff (n : ℕ) (wv : Word) :
    (!(isValidIntVecWord (unary n) wv).isEmpty) = true ↔
      ∃ v : Fin n → ℤ, wv = encodeFinVec encodeInt v := by
  unfold isValidIntVecWord
  rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true, isValidUnaryWord_iff_ex,
    isValidListWord_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨_, ⟨ws, rfl, hmem⟩⟩, hlen⟩
    rw [listLengthUnaryWord_encodeList] at hlen
    have hlen' : ws.length = n := unary_injective hlen
    have hdec : ∀ u ∈ ws, ∃ z : ℤ, u = encodeInt z := fun u hu => by
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((isValidIntWord_eq_true_iff u).mp (hmem u hu))
      exact ⟨z, (decodeInt_eq_some_iff u z).mp hz⟩
    choose fn hfn using fun i : Fin n => hdec ws[i.val] (List.getElem_mem (by omega))
    refine ⟨fn, ?_⟩
    unfold encodeFinVec
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp [hlen']
    · intro i hi _
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, Function.comp_apply]
      exact hfn ⟨i, by omega⟩
  · rintro ⟨v, rfl⟩
    refine ⟨⟨⟨n, rfl⟩, ⟨List.map encodeInt (List.ofFn v), ?_, ?_⟩⟩, ?_⟩
    · unfold encodeFinVec; rw [encodeList_eq_encodeList_id]
    · intro u hu
      simp only [List.mem_map, List.mem_ofFn] at hu
      rcases hu with ⟨z, ⟨i, rfl⟩, rfl⟩
      exact (isValidIntWord_eq_true_iff _).mpr (by simp)
    · unfold encodeFinVec
      rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map,
        List.length_ofFn]

theorem polyTime_isValidIntVec (kit : PolyTimeKit) {fn fv : Word → Word}
    (hn : TMPolyTime fn) (hv : TMPolyTime fv) :
    TMPolyTime (fun x => isValidIntVecWord (fn x) (fv x)) := by
  have hcond := polyTime_and kit (polyTime_isValidUnary kit hn)
    (polyTime_and kit (polyTime_isValidList kit (polyTime_isValidInt kit kit.id) hv)
      (kit.wordEq (polyTime_listLengthUnary kit hv) hn))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidIntVecWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-- Validate an encoded `m × n` integer matrix matching `encodeFinMatrix encodeInt M`. -/
def isValidIntMatrixWord (wm wn wM : Word) : Word :=
  if !(isValidUnaryWord wm).isEmpty &&
     !(isValidUnaryWord wn).isEmpty &&
     !(isValidListWord (fun _ => [true]) wM).isEmpty &&
     (listLengthUnaryWord wM == wm) &&
     !(allTrueUnaryWord (fun s =>
       isValidIntVecWord (sndWord (fst s)) (listGetWord (sndWord s) (fst (fst s))))
       wm (pair wM wn)).isEmpty
  then [true] else []

theorem isValidIntMatrixWord_iff (m n : ℕ) (wM : Word) :
    (!(isValidIntMatrixWord (unary m) (unary n) wM).isEmpty) = true ↔
      ∃ M : Matrix (Fin m) (Fin n) ℤ, wM = encodeFinMatrix encodeInt M := by
  unfold isValidIntMatrixWord
  rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    isValidUnaryWord_iff_ex, isValidUnaryWord_iff_ex, isValidListWord_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨_, _⟩, ⟨ws, rfl, _⟩⟩, hlen⟩, hall⟩
    rw [listLengthUnaryWord_encodeList] at hlen
    have hm_len : ws.length = m := unary_injective hlen
    rw [allTrueUnaryWord_spec] at hall
    have hrow : ∀ i : Fin m, ∃ row : Fin n → ℤ, ws[i.val]'(by omega) = encodeFinVec encodeInt row := by
      intro i
      have hi := hall i
      simp only [fst_pair, sndWord_pair] at hi
      rw [listGetWord_encodeList i.val _ (by simp [hm_len, i.isLt])] at hi
      exact (isValidIntVecWord_iff n (ws[i.val]'(by omega))).mp hi
    choose M hM using hrow
    refine ⟨M, ?_⟩
    unfold encodeFinMatrix
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp [hm_len]
    · intro i hi _
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, Function.comp_apply]
      exact hM ⟨i, by omega⟩
  · rintro ⟨M, rfl⟩
    refine ⟨⟨⟨⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩, ⟨List.map (encodeList encodeInt) (List.ofFn fun i => List.ofFn (M i)),
      by unfold encodeFinMatrix; rw [encodeList_eq_encodeList_id], fun _ _ => rfl⟩⟩,
      by unfold encodeFinMatrix; rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList,
        List.length_map, List.length_ofFn]⟩, ?_⟩
    rw [allTrueUnaryWord_spec]
    intro i
    simp only [fst_pair, sndWord_pair, listGetWord_encodeFinMatrix]
    exact (isValidIntVecWord_iff n (encodeFinVec encodeInt (M i))).mpr ⟨M i, rfl⟩

theorem polyTime_isValidIntMatrix (kit : PolyTimeKit) {fm fn fM : Word → Word}
    (hm : TMPolyTime fm) (hn : TMPolyTime fn) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => isValidIntMatrixWord (fm x) (fn x) (fM x)) := by
  have hRow := polyTime_isValidIntVec kit (kit.comp kit.snd kit.fst)
    (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst))
  have hall := polyTime_allTrueUnary kit hRow hm (kit.pair_fun hM hn)
  have hcond := polyTime_and kit (polyTime_isValidUnary kit hm)
    (polyTime_and kit (polyTime_isValidUnary kit hn)
      (polyTime_and kit (polyTime_isValidList kit (kit.const [true]) hM)
        (polyTime_and kit (kit.wordEq (polyTime_listLengthUnary kit hM) hm) hall)))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidIntMatrixWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-- Componentwise integer vector addition `x + y` (`wn = unary n`). -/
def intVecAddWord (wn wx wy : Word) : Word :=
  ofFnUnaryWithWord (fun s =>
    intAddWord (listGetWord (sndWord s) (fst (fst s)))
      (listGetWord (sndWord s) (sndWord (fst s))))
    wn (pair wx wy)

theorem intVecAddWord_encodeFinVec {n : ℕ} (x y : Fin n → ℤ) :
    intVecAddWord (unary n) (encodeFinVec encodeInt x) (encodeFinVec encodeInt y) =
      encodeFinVec encodeInt (x + y) := by
  unfold intVecAddWord
  rw [ofFnUnaryWithWord_eq]
  conv_rhs => unfold encodeFinVec; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro i _
  simp only [fst_pair, sndWord_pair, Function.comp_apply,
    listGetWord_encodeFinVec, intAddWord_encodeInt, Pi.add_apply]

theorem polyTime_intVecAdd (kit : PolyTimeKit) {fn fx fy : Word → Word}
    (hn : TMPolyTime fn) (hx : TMPolyTime fx) (hy : TMPolyTime fy) :
    TMPolyTime (fun w => intVecAddWord (fn w) (fx w) (fy w)) :=
  polyTime_ofFnUnaryWith2 kit
    (polyTime_intAdd kit (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst))
      (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
    hn (kit.pair_fun hx hy)

/-- Componentwise integer vector subtraction `x - y` (`wn = unary n`). -/
def intVecSubWord (wn wx wy : Word) : Word :=
  ofFnUnaryWithWord (fun s =>
    intSubWord (listGetWord (sndWord s) (fst (fst s)))
      (listGetWord (sndWord s) (sndWord (fst s))))
    wn (pair wx wy)

theorem intVecSubWord_encodeFinVec {n : ℕ} (x y : Fin n → ℤ) :
    intVecSubWord (unary n) (encodeFinVec encodeInt x) (encodeFinVec encodeInt y) =
      encodeFinVec encodeInt (x - y) := by
  unfold intVecSubWord
  rw [ofFnUnaryWithWord_eq]
  conv_rhs => unfold encodeFinVec; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro i _
  simp only [fst_pair, sndWord_pair, Function.comp_apply,
    listGetWord_encodeFinVec, intSubWord_encodeInt, Pi.sub_apply]

theorem polyTime_intVecSub (kit : PolyTimeKit) {fn fx fy : Word → Word}
    (hn : TMPolyTime fn) (hx : TMPolyTime fx) (hy : TMPolyTime fy) :
    TMPolyTime (fun w => intVecSubWord (fn w) (fx w) (fy w)) :=
  polyTime_ofFnUnaryWith2 kit
    (polyTime_intSub kit (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst))
      (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
    hn (kit.pair_fun hx hy)

end SharedHelpers

/-! ## Section 2: `HasBinaryLoop` Checker for Bounded-Box `TightValid` -/

section TightBoxChecker

/-- Canonical context encoding for bounded-box `TightValid`. -/
def encodeTightBoxCtx {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (tightMask : Fin r → Bool) : Word :=
  pair (Decision.encodePackedRows ⟨n, r, P⟩)
    (pair (encodeFinMatrix encodeInt M_mat) (encodeFinVec boolWord tightMask))

/-- Validate `ctx = encodeTightBoxCtx P M_mat tightMask`. -/
def isValidTightBoxCtxWord (ctx : Word) : Word :=
  if isPair2 ctx && isPair2 (sndWord ctx) then
    let wp := fst ctx
    let wM := fst (sndWord ctx)
    let wMask := sndWord (sndWord ctx)
    if !(isValidPackedRowsWord wp).isEmpty then
      let wn := fst3 wp
      let wr := snd3 wp
      if !(isValidIntMatrixWord wn wn wM).isEmpty &&
         !(isValidBoolVecWord wr wMask).isEmpty
      then [true] else []
    else []
  else []

theorem isValidTightBoxCtxWord_iff (ctx : Word) :
    (!(isValidTightBoxCtxWord ctx).isEmpty) = true ↔
      ∃ (n r : ℕ) (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ) (tightMask : Fin r → Bool),
        ctx = encodeTightBoxCtx P M_mat tightMask := by
  unfold isValidTightBoxCtxWord
  constructor
  · intro h
    by_cases hp : (isPair2 ctx && isPair2 (sndWord ctx)) = true
    · rw [if_pos hp] at h
      simp only [Bool.and_eq_true] at hp
      obtain ⟨wp, wRest, rfl⟩ := (isPair2_iff_ex ctx).mp hp.1
      simp only [fst_pair, sndWord_pair] at hp h
      obtain ⟨wM, wMask, rfl⟩ := (isPair2_iff_ex wRest).mp hp.2
      simp only [fst_pair, sndWord_pair] at h
      by_cases hpr : (!(isValidPackedRowsWord wp).isEmpty) = true
      · rw [if_pos hpr] at h
        obtain ⟨n, r, P, rfl⟩ := (isValidPackedRowsWord_iff_exists wp).mp hpr
        have hwn : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by
          simp [Decision.encodePackedRows]
        have hwr : snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r := by
          simp [Decision.encodePackedRows]
        rw [hwn, hwr, not_isEmpty_ite_bool, Bool.and_eq_true] at h
        obtain ⟨M_mat, rfl⟩ := (isValidIntMatrixWord_iff n n wM).mp h.1
        obtain ⟨tightMask, rfl⟩ := (isValidBoolVecWord_iff r wMask).mp h.2
        exact ⟨n, r, P, M_mat, tightMask, rfl⟩
      · have hpr' : (isValidPackedRowsWord wp).isEmpty = true := by
          cases h0 : (isValidPackedRowsWord wp).isEmpty <;> simp_all
        rw [if_neg (by simp [hpr'])] at h
        simp at h
    · rw [if_neg hp] at h; simp at h
  · rintro ⟨n, r, P, M_mat, tightMask, rfl⟩
    unfold encodeTightBoxCtx
    have hp1 : isPair2 (pair (Decision.encodePackedRows ⟨n, r, P⟩)
        (pair (encodeFinMatrix encodeInt M_mat) (encodeFinVec boolWord tightMask))) = true := by
      simp [isPair2]
    have hp2 : isPair2 (pair (encodeFinMatrix encodeInt M_mat) (encodeFinVec boolWord tightMask)) = true := by
      simp [isPair2]
    have hpr : (!(isValidPackedRowsWord (Decision.encodePackedRows ⟨n, r, P⟩)).isEmpty) = true :=
      (isValidPackedRowsWord_iff_exists _).mpr ⟨n, r, P, rfl⟩
    have hm : (!(isValidIntMatrixWord (unary n) (unary n) (encodeFinMatrix encodeInt M_mat)).isEmpty) = true :=
      (isValidIntMatrixWord_iff n n _).mpr ⟨M_mat, rfl⟩
    have hmk : (!(isValidBoolVecWord (unary r) (encodeFinVec boolWord tightMask)).isEmpty) = true :=
      (isValidBoolVecWord_iff r _).mpr ⟨tightMask, rfl⟩
    have hwn : fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n := by
      simp [Decision.encodePackedRows]
    have hwr : snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r := by
      simp [Decision.encodePackedRows]
    simp [hp1, hp2, hpr, hwn, hwr, hm, hmk]

theorem polyTime_isValidTightBoxCtx (kit : PolyTimeKit) {fctx : Word → Word}
    (hctx : TMPolyTime fctx) :
    TMPolyTime (fun x => isValidTightBoxCtxWord (fctx x)) := by
  have hp := polyTime_and kit (kit.comp kit.isPair hctx) (kit.comp kit.isPair (kit.comp kit.snd hctx))
  have hwp := kit.comp kit.fst hctx
  have hwM := kit.comp kit.fst (kit.comp kit.snd hctx)
  have hwMask := kit.comp kit.snd (kit.comp kit.snd hctx)
  have hwn := polyTime_fst3 kit hwp
  have hwr := polyTime_snd3 kit hwp
  have hpr := polyTime_isValidPackedRows kit hwp
  have hinner := polyTime_and kit (polyTime_isValidIntMatrix kit hwn hwn hwM)
    (polyTime_isValidBoolVec kit hwr hwMask)
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hp (kit.ite hpr (kit.ite hinner (kit.const [true]) (kit.const [])) (kit.const [])) (kit.const []))
  unfold isValidTightBoxCtxWord isPair2
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

/-- Polynomial-time counterexample check for `existsLooseInBox` on `p = pair ctx (encodeList encodeNat xs)`. -/
def tightBoxCounterexWord (boxPoly : Polynomial ℕ) (p : Word) : Word :=
  if isPair2 p then
    let ctx := fst p
    let wxs := sndWord p
    if !(isValidTightBoxCtxWord ctx).isEmpty &&
       !(isValidListWord isValidNatWord wxs).isEmpty then
      let wp := fst ctx
      let wM := fst (sndWord ctx)
      let wMask := sndWord (sndWord ctx)
      let wn := fst3 wp
      let wr := snd3 wp
      if listLengthUnaryWord wxs == wn then
        let wB := unary (boxPoly.eval wp.length)
        let w2B := intOfNatWord (twoPowNatWord wB)
        let wv := ofFnUnaryWithWord (fun s =>
          intSubWord (intOfNatWord (listGetWord (sndWord s) (fst (fst s)))) (sndWord (fst s)))
          wn (pair wxs w2B)
        let wG := certGuardMatWord wp wM
        let hAllZero := allTrueUnaryWord (fun s =>
          let wj := sndWord s
          let wn' := fst (fst s)
          let wG' := fst (sndWord (fst s))
          let wMask' := fst (sndWord (sndWord (fst s)))
          let wv' := sndWord (sndWord (sndWord (fst s)))
          if !(listGetWord wj wMask').isEmpty then
            intEqWord (labelsJWord wn' wG' wj wv') (encodeInt 0)
          else [true]) wr (pair wn (pair wG (pair wMask wv)))
        if !(labelsFitsVecWord2 wn w2B wv).isEmpty &&
           !(labelsConeWord wn wr wG wv).isEmpty &&
           hAllZero.isEmpty
        then [true] else []
      else []
    else []
  else []

private theorem polyTime_tightBoxCounterex (boxPoly : Polynomial ℕ) :
    TMPolyTime (tightBoxCounterexWord boxPoly) := by
  let kit := RegDSL.regDSL_kit
  have hp := kit.comp kit.isPair kit.id
  have hctx := kit.fst
  have hwxs := kit.snd
  have hval := polyTime_and kit (polyTime_isValidTightBoxCtx kit hctx)
    (polyTime_isValidList kit (polyTime_isValidNat kit kit.id) hwxs)
  have hwp := kit.comp kit.fst hctx
  have hwM := kit.comp kit.fst (kit.comp kit.snd hctx)
  have hwMask := kit.comp kit.snd (kit.comp kit.snd hctx)
  have hwn := polyTime_fst3 kit hwp
  have hwr := polyTime_snd3 kit hwp
  have hlen := kit.wordEq (polyTime_listLengthUnary kit hwxs) hwn
  have hwB := polyTime_unaryPolyEval_comp kit boxPoly hwp
  have hw2B := polyTime_intOfNat kit (polyTime_twoPowNat kit hwB)
  have hvElem := polyTime_intSub kit
    (polyTime_intOfNat kit (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst)))
    (kit.comp kit.snd kit.fst)
  have hwv := polyTime_ofFnUnaryWith2 kit hvElem hwn (kit.pair_fun hwxs hw2B)
  have hwG := polyTime_certGuardMat kit hwp hwM
  have hAllZeroElem : TMPolyTime (fun s =>
      let wj := sndWord s
      let wn' := fst (fst s)
      let wG' := fst (sndWord (fst s))
      let wMask' := fst (sndWord (sndWord (fst s)))
      let wv' := sndWord (sndWord (sndWord (fst s)))
      if !(listGetWord wj wMask').isEmpty then
        intEqWord (labelsJWord wn' wG' wj wv') (encodeInt 0)
      else [true]) := by
    have hwj := kit.snd
    have hwn' := kit.comp kit.fst kit.fst
    have hwG' := kit.comp kit.fst (kit.comp kit.snd kit.fst)
    have hwMask' := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd kit.fst))
    have hwv' := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))
    exact kit.ite (polyTime_listGet kit hwj hwMask')
      (polyTime_intEq kit (polyTime_labelsJ kit hwn' hwG' hwj hwv') (kit.const (encodeInt 0)))
      (kit.const [true])
  have hallZero := polyTime_allTrueUnary kit hAllZeroElem hwr
    (kit.pair_fun hwn (kit.pair_fun hwG (kit.pair_fun hwMask hwv)))
  have hbodyCond := polyTime_and kit
    (polyTime_and kit (polyTime_labelsFitsVec2 kit hwn hw2B hwv)
      (polyTime_labelsCone kit hwn hwr hwG hwv))
    (kit.comp kit.isEmpty hallZero)
  have hbody := kit.ite hlen (kit.ite hbodyCond (kit.const [true]) (kit.const [])) (kit.const [])
  refine tmpoly_congr (fun p => ?_)
    (kit.ite hp (kit.ite hval hbody (kit.const [])) (kit.const []))
  unfold tightBoxCounterexWord isPair2
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private def tightBoxTuplePred (boxPoly : Polynomial ℕ) (ctx : Word) (xs : List ℕ) : Prop :=
  (!(tightBoxCounterexWord boxPoly (pair ctx (encodeList encodeNat xs))).isEmpty) = true

private def tightBoxDim (ctx : Word) : ℕ :=
  (fst3 (fst ctx)).length

private def tightBoxBound (boxPoly : Polynomial ℕ) (ctx : Word) : ℕ :=
  2 * 2 ^ (boxPoly.eval (fst ctx).length) + 1

private def tightBoxExistsPred (boxPoly : Polynomial ℕ) : SLC.Complexity.Lang :=
  fun ctx => ∃ xs : List ℕ, xs.length = tightBoxDim ctx ∧
    (∀ c ∈ xs, c < tightBoxBound boxPoly ctx) ∧ tightBoxTuplePred boxPoly ctx xs

private theorem tightBoxExistsPred_hasBinaryLoop (boxPoly : Polynomial ℕ) :
    HasBinaryLoop (tightBoxExistsPred boxPoly) := by
  let kit := RegDSL.regDSL_kit
  have hpred : HasBinaryLoop (fun p => ∃ ctx xs, p = pair ctx (encodeList encodeNat xs) ∧
      tightBoxTuplePred boxPoly ctx xs) := by
    refine HasBinaryLoop.ofPolyTimeBool (polyTime_tightBoxCounterex boxPoly) (fun p => ?_)
    constructor
    · rintro ⟨ctx, xs, rfl, h⟩
      exact h
    · intro h
      have hp : isPair2 p = true := by
        by_contra hnp
        have hnp' : isPair2 p = false := Bool.eq_false_iff.mpr hnp
        unfold tightBoxCounterexWord at h
        rw [if_neg (by simp [hnp'])] at h
        simp at h
      obtain ⟨ctx, wxs, rfl⟩ := (isPair2_iff_ex p).mp hp
      have hval : (!(isValidListWord isValidNatWord wxs).isEmpty) = true := by
        unfold tightBoxCounterexWord at h
        have hp' : isPair2 (pair ctx wxs) = true := by simp [isPair2]
        rw [if_pos hp', fst_pair, sndWord_pair] at h
        by_cases h1 : (!(isValidTightBoxCtxWord ctx).isEmpty &&
            !(isValidListWord isValidNatWord wxs).isEmpty) = true
        · exact ((Bool.and_eq_true _ _).mp h1).2
        · rw [if_neg h1] at h; simp at h
      obtain ⟨xs, hdec⟩ := Option.isSome_iff_exists.mp
        ((isValidListWord_iff_decodeList_isSome decodeNat_eq_some_iff isValidNatWord
          isValidNatWord_eq_true_iff wxs).mp hval)
      have hwxs : wxs = encodeList encodeNat xs :=
        (decodeList_eq_some_iff decodeNat_eq_some_iff wxs xs).mp hdec
      subst hwxs
      exact ⟨ctx, xs, rfl, h⟩
  have hdim_pt : TMPolyTime (fun ctx => unary (tightBoxDim ctx)) := by
    refine tmpoly_congr (fun ctx => rfl) (kit.comp kit.unaryLen (polyTime_fst3 kit kit.fst))
  have hbound_pt : TMPolyTime (fun ctx => encodeNat (tightBoxBound boxPoly ctx)) := by
    have hwB := polyTime_unaryPolyEval_comp kit boxPoly kit.fst
    have h2pow := polyTime_twoPowNat kit (kit.comp (kit.cons true) hwB)
    refine tmpoly_congr (fun ctx => ?_) (polyTime_natAdd kit h2pow (kit.const (encodeNat 1)))
    rw [show true :: unary (boxPoly.eval (fst ctx).length) = unary (boxPoly.eval (fst ctx).length + 1) from rfl,
      twoPowNatWord_unary, natAddWord_encodeNat]
    congr 1
    simp only [tightBoxBound, pow_succ']
  exact HasBinaryLoop.existsBoundedTuple (tightBoxTuplePred boxPoly) hpred
    tightBoxDim (tightBoxBound boxPoly) hdim_pt hbound_pt (fun _ => by unfold tightBoxBound; omega)

/-- Bounded-box `TightValid` language on `ctx = encodeTightBoxCtx P M_mat tightMask`. -/
def tightBoxWordPred (boxPoly : Polynomial ℕ) : SLC.Complexity.Lang :=
  fun ctx => (!(isValidTightBoxCtxWord ctx).isEmpty) = true ∧
    SLC.Complexity.co (tightBoxExistsPred boxPoly) ctx

theorem tightBoxPred_hasBinaryLoop (boxPoly : Polynomial ℕ) :
    HasBinaryLoop (tightBoxWordPred boxPoly) :=
  HasBinaryLoop.inter
    (HasBinaryLoop.ofPolyTimeBool (polyTime_isValidTightBoxCtx RegDSL.regDSL_kit RegDSL.regDSL_kit.id)
      (fun _ => Iff.rfl))
    (HasBinaryLoop.co (tightBoxExistsPred_hasBinaryLoop boxPoly))

theorem tightBoxPred_iff (boxPoly : Polynomial ℕ) {n r : ℕ} (P : Rows n r)
    (M_mat : Matrix (Fin n) (Fin n) ℤ) (tightMask : Fin r → Bool) :
    let ctx := encodeTightBoxCtx P M_mat tightMask
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    tightBoxWordPred boxPoly ctx ↔
      ∀ j : Fin r, tightMask j = true →
        ¬ ∃ v : Vec n, (∀ i : Fin n, (v i).natAbs ≤ 2 ^ boxPoly.eval L) ∧
          Labels.Cone P (VerifiersB.matHom M_mat) v ∧
          Labels.J P (VerifiersB.matHom M_mat) j v ≠ 0 := by
  intro ctx L
  have hval : (!(isValidTightBoxCtxWord ctx).isEmpty) = true :=
    (isValidTightBoxCtxWord_iff ctx).mpr ⟨n, r, P, M_mat, tightMask, rfl⟩
  have hdim : tightBoxDim ctx = n := by
    simp [tightBoxDim, ctx, encodeTightBoxCtx, Decision.encodePackedRows]
  have hbound : tightBoxBound boxPoly ctx = 2 * 2 ^ boxPoly.eval L + 1 := by
    simp [tightBoxBound, ctx, encodeTightBoxCtx, L]
  let B := boxPoly.eval L
  have hTuple_iff : ∀ xs : List ℕ, xs.length = n → (∀ c ∈ xs, c < 2 * 2 ^ B + 1) →
      (tightBoxTuplePred boxPoly ctx xs ↔
        let v : Vec n := fun i => (xs.getD i.val 0 : ℤ) - (2 ^ B : ℤ)
        (∀ i : Fin n, (v i).natAbs ≤ 2 ^ B) ∧
        Labels.Cone P (VerifiersB.matHom M_mat) v ∧
        ∃ j : Fin r, tightMask j = true ∧ Labels.J P (VerifiersB.matHom M_mat) j v ≠ 0) := by
    intro xs hlen hlt
    let v : Vec n := fun i => (xs.getD i.val 0 : ℤ) - (2 ^ B : ℤ)
    have hwp : fst ctx = Decision.encodePackedRows ⟨n, r, P⟩ := by
      dsimp only [ctx, encodeTightBoxCtx]; rw [fst_pair]
    have hwM : fst (sndWord ctx) = encodeFinMatrix encodeInt M_mat := by
      dsimp only [ctx, encodeTightBoxCtx]; rw [sndWord_pair, fst_pair]
    have hwMask : sndWord (sndWord ctx) = encodeFinVec boolWord tightMask := by
      dsimp only [ctx, encodeTightBoxCtx]; rw [sndWord_pair, sndWord_pair]
    have hwv : ofFnUnaryWithWord (fun s =>
        intSubWord (intOfNatWord (listGetWord (sndWord s) (fst (fst s)))) (sndWord (fst s)))
        (unary n) (pair (encodeList encodeNat xs) (encodeInt ((2 ^ B : ℕ) : ℤ))) =
        encodeFinVec encodeInt v := by
      rw [ofFnUnaryWithWord_eq]
      conv_rhs => unfold encodeFinVec; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro i _
      simp only [fst_pair, sndWord_pair, Function.comp_apply]
      rw [encodeList_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [hlen, i.isLt]),
        List.getElem_map, intOfNatWord_encodeNat, intSubWord_encodeInt]
      have hget : xs[i.val]'(by omega) = xs.getD i.val 0 :=
        (List.getD_eq_getElem xs 0 (by omega)).symm
      rw [hget]
      rfl
    have hvl : (!(isValidListWord isValidNatWord (encodeList encodeNat xs)).isEmpty) = true := by
      rw [encodeList_eq_encodeList_id, isValidListWord_eq_true_iff]
      refine ⟨List.map encodeNat xs, rfl, ?_⟩
      intro u hu
      simp only [List.mem_map] at hu
      rcases hu with ⟨c, _, rfl⟩
      exact (isValidNatWord_eq_true_iff _).mpr (by simp)
    have hlen_eq : listLengthUnaryWord (encodeList encodeNat xs) = unary n := by
      rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, hlen]
    have hAllZero : (!(allTrueUnaryWord (fun s =>
        let wj := sndWord s
        let wn' := fst (fst s)
        let wG' := fst (sndWord (fst s))
        let wMask' := fst (sndWord (sndWord (fst s)))
        let wv' := sndWord (sndWord (sndWord (fst s)))
        if !(listGetWord wj wMask').isEmpty then
          intEqWord (labelsJWord wn' wG' wj wv') (encodeInt 0)
        else [true]) (unary r)
        (pair (unary n) (pair (encodeFinMatrix encodeInt (certGuardRow P M_mat))
          (pair (encodeFinVec boolWord tightMask) (encodeFinVec encodeInt v))))).isEmpty) = true ↔
        ∀ j : Fin r, tightMask j = true → Labels.J P (VerifiersB.matHom M_mat) j v = 0 := by
      rw [allTrueUnaryWord_spec]
      refine forall_congr' fun j => ?_
      simp only [fst_pair, sndWord_pair, listGetWord_encodeFinVec, not_isEmpty_boolWord]
      by_cases hj : tightMask j = true
      · simp [hj, labelsJWord_spec, intEqWord_encodeInt]
      · have hjf : tightMask j = false := Bool.eq_false_iff.mpr hj
        simp [hjf, hj]
    unfold tightBoxTuplePred tightBoxCounterexWord
    have hp_ctx : isPair2 (pair ctx (encodeList encodeNat xs)) = true := by simp [isPair2]
    rw [if_pos hp_ctx, fst_pair, sndWord_pair]
    have hval2 : (!(isValidTightBoxCtxWord ctx).isEmpty &&
        !(isValidListWord isValidNatWord (encodeList encodeNat xs)).isEmpty) = true := by
      rw [Bool.and_eq_true]; exact ⟨hval, hvl⟩
    rw [if_pos hval2]
    dsimp only
    rw [hwp, hwM, hwMask,
      show fst3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary n by simp [Decision.encodePackedRows],
      show snd3 (Decision.encodePackedRows ⟨n, r, P⟩) = unary r by simp [Decision.encodePackedRows],
      if_pos (beq_iff_eq.mpr hlen_eq),
      show boxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length = B from rfl,
      twoPowNatWord_unary, intOfNatWord_encodeNat, hwv, certGuardMatWord_encode,
      show Matrix.of (certGuardRow P M_mat) = certGuardRow P M_mat from rfl]
    change (!(if !(labelsFitsVecWord2 (unary n) (encodeInt ((2 ^ B : ℕ) : ℤ)) (encodeFinVec encodeInt v)).isEmpty &&
          !(labelsConeWord (unary n) (unary r) (encodeFinMatrix encodeInt (certGuardRow P M_mat))
            (encodeFinVec encodeInt v)).isEmpty &&
          (allTrueUnaryWord _ (unary r) _).isEmpty
        then [true] else ([] : Word)).isEmpty) = true ↔ _
    rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true,
      labelsFitsVecWord2_spec, labelsConeWord_spec]
    have hfits : (∀ i : Fin n, |v i| ≤ ((2 ^ B : ℕ) : ℤ)) ↔ ∀ i : Fin n, (v i).natAbs ≤ 2 ^ B := by
      refine forall_congr' fun i => ?_
      rw [← Int.natCast_natAbs, Int.ofNat_le]
    have heq_neg : (allTrueUnaryWord (fun s =>
        if !(listGetWord (sndWord s) (fst (sndWord (sndWord (fst s))))).isEmpty then
          intEqWord (labelsJWord (fst (fst s)) (fst (sndWord (fst s))) (sndWord s)
            (sndWord (sndWord (sndWord (fst s))))) (encodeInt 0)
        else [true]) (unary r)
        (pair (unary n) (pair (encodeFinMatrix encodeInt (certGuardRow P M_mat))
          (pair (encodeFinVec boolWord tightMask) (encodeFinVec encodeInt v))))).isEmpty = true ↔
        ∃ j : Fin r, tightMask j = true ∧ Labels.J P (VerifiersB.matHom M_mat) j v ≠ 0 := by
      have hnot := not_congr hAllZero
      push Not at hnot
      cases hE : (allTrueUnaryWord _ (unary r) _).isEmpty <;> simp_all
    rw [hfits, heq_neg, and_assoc]
  have hEx_iff : tightBoxExistsPred boxPoly ctx ↔
      ∃ v : Vec n, (∀ i : Fin n, (v i).natAbs ≤ 2 ^ B) ∧
        Labels.Cone P (VerifiersB.matHom M_mat) v ∧
        ∃ j : Fin r, tightMask j = true ∧ Labels.J P (VerifiersB.matHom M_mat) j v ≠ 0 := by
    unfold tightBoxExistsPred
    rw [hdim, hbound]
    constructor
    · rintro ⟨xs, hlen, hlt, htp⟩
      obtain ⟨hbd, hcone, hJ⟩ := (hTuple_iff xs hlen hlt).mp htp
      exact ⟨_, hbd, hcone, hJ⟩
    · rintro ⟨v, hbd, hcone, hJ⟩
      let xs : List ℕ := List.ofFn fun i : Fin n => (v i + (2 ^ B : ℤ)).toNat
      have hlen : xs.length = n := by simp [xs]
      have hbd_int : ∀ i : Fin n, -(2 ^ B : ℤ) ≤ v i ∧ v i ≤ (2 ^ B : ℤ) := fun i => by
        have h1 : (v i).natAbs ≤ 2 ^ B := hbd i
        have h2 : ((v i).natAbs : ℤ) ≤ (2 ^ B : ℤ) := Int.ofNat_le.mpr h1
        rw [← Int.abs_eq_natAbs] at h2
        exact abs_le.mp h2
      have hto : ∀ i : Fin n, ((v i + (2 ^ B : ℤ)).toNat : ℤ) = v i + (2 ^ B : ℤ) := fun i =>
        Int.toNat_of_nonneg (by linarith [(hbd_int i).1])
      have hlt : ∀ c ∈ xs, c < 2 * 2 ^ B + 1 := by
        intro c hc
        simp only [xs, List.mem_ofFn] at hc
        rcases hc with ⟨i, rfl⟩
        rw [← Int.ofNat_lt, hto i]
        push_cast
        linarith [(hbd_int i).2]
      have hv_eq : (fun i : Fin n => (xs.getD i.val 0 : ℤ) - (2 ^ B : ℤ)) = v := by
        funext i
        rw [List.getD_eq_getElem _ _ (by simp [xs])]
        simp only [xs, List.getElem_ofFn]
        rw [hto i]
        ring
      refine ⟨xs, hlen, hlt, (hTuple_iff xs hlen hlt).mpr ?_⟩
      dsimp only
      have hv_pt : ∀ i : Fin n, (xs.getD i.val 0 : ℤ) - (2 ^ B : ℤ) = v i := fun i => congrFun hv_eq i
      exact ⟨fun i => by rw [hv_pt i]; exact hbd i,
        by rw [hv_eq]; exact hcone,
        by rw [hv_eq]; exact hJ⟩
  unfold tightBoxWordPred SLC.Complexity.co
  rw [hEx_iff]
  simp only [hval, true_and]
  constructor
  · intro h j hj ⟨v, hbd, hcone, hJ⟩
    exact h ⟨v, hbd, hcone, j, hj, hJ⟩
  · rintro h ⟨v, hbd, hcone, j, hj, hJ⟩
    exact h j hj ⟨v, hbd, hcone, hJ⟩

theorem tightBoxPred_iff_full (boxPoly : Polynomial ℕ) (ctx : Word) :
    tightBoxWordPred boxPoly ctx ↔
      ∃ (n r : ℕ) (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ) (tightMask : Fin r → Bool),
        ctx = encodeTightBoxCtx P M_mat tightMask ∧
        ∀ j : Fin r, tightMask j = true →
          ¬ ∃ v : Vec n, (∀ i : Fin n, (v i).natAbs ≤ 2 ^ boxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
            Labels.Cone P (VerifiersB.matHom M_mat) v ∧
            Labels.J P (VerifiersB.matHom M_mat) j v ≠ 0 := by
  constructor
  · intro h
    obtain ⟨n, r, P, M_mat, tightMask, rfl⟩ := (isValidTightBoxCtxWord_iff ctx).mp h.1
    exact ⟨n, r, P, M_mat, tightMask, rfl, (tightBoxPred_iff boxPoly P M_mat tightMask).mp h⟩
  · rintro ⟨n, r, P, M_mat, tightMask, rfl, h⟩
    exact (tightBoxPred_iff boxPoly P M_mat tightMask).mpr h

end TightBoxChecker

/-! ## Section 3: `Rows.Step`, Matrix Poly Eval, Quotient Operators & `universalPeriodWord` -/

section OrbitWordOperators

/-- Check `P.Step x y` on `wp = encodePackedRows ⟨n, r, P⟩`, `wx = encodeFinVec encodeInt x`,
`wy = encodeFinVec encodeInt y`. -/
def rowsStepWord (wp wx wy : Word) : Word :=
  VerifiersB.rowsStepWord wp wx wy

theorem polyTime_rowsStep (kit : PolyTimeKit) {fwp fwx fwy : Word → Word}
    (hwp : TMPolyTime fwp) (hwx : TMPolyTime fwx) (hwy : TMPolyTime fwy) :
    TMPolyTime (fun x => rowsStepWord (fwp x) (fwx x) (fwy x)) :=
  VerifiersB.polyTime_rowsStep kit hwp hwx hwy

open Classical in
theorem rowsStepWord_spec {n r : ℕ} (P : Rows n r) (x y : Vec n) :
    (!(rowsStepWord (Decision.encodePackedRows ⟨n, r, P⟩)
      (encodeFinVec encodeInt x) (encodeFinVec encodeInt y)).isEmpty) = true ↔ P.Step x y := by
  unfold rowsStepWord
  rw [VerifiersB.rowsStepWord_encode]
  by_cases h : P.Step x y <;> simp [h]

/-- Evaluate `∑ k ∈ Finset.range (D_p + 1), f.coeff k • (M_mat ^ k)` on
`wDp = unary D_p`, `wn = unary n`, `wMpows = intMatPowsListWord (unary n) (unary D_p) (encodeFinMatrix encodeInt M_mat)`,
`wf = Decision.encodeIntPoly D_p f`. -/
def intPolyEvalMatWord (wDp wn wMpows wf : Word) : Word :=
  let wD1 := true :: wDp
  ofFnUnaryWithWord (fun si =>
    let wi := sndWord si
    let wn' := fst (fst si)
    let wD1' := fst (sndWord (fst si))
    let wMpows' := fst (sndWord (sndWord (fst si)))
    let wf' := sndWord (sndWord (sndWord (fst si)))
    ofFnUnaryWithWord (fun sj =>
      let wj := sndWord sj
      let wD1'' := fst (fst sj)
      let wMpows'' := fst (sndWord (fst sj))
      let wf'' := fst (sndWord (sndWord (fst sj)))
      let wi'' := sndWord (sndWord (sndWord (fst sj)))
      let wEntries := ofFnUnaryWithWord (fun sk =>
        let wk := sndWord sk
        let wMp := fst (fst sk)
        let wi''' := fst (sndWord (fst sk))
        let wj''' := sndWord (sndWord (fst sk))
        listGetWord wj''' (listGetWord wi''' (listGetWord wk wMp)))
        wD1'' (pair wMpows'' (pair wi'' wj))
      intDotWord wD1'' wf'' wEntries)
      wn' (pair wD1' (pair wMpows' (pair wf' wi))))
    wn (pair wn (pair wD1 (pair wMpows wf)))

theorem intPolyEvalMatWord_spec {D_p n : ℕ} (M_mat : Matrix (Fin n) (Fin n) ℤ) (f : ℤ[X]) :
    intPolyEvalMatWord (unary D_p) (unary n)
        (intMatPowsListWord (unary n) (unary D_p) (encodeFinMatrix encodeInt M_mat))
        (Decision.encodeIntPoly D_p f) =
      encodeFinMatrix encodeInt (∑ k ∈ Finset.range (D_p + 1), f.coeff k • (M_mat ^ k)) := by
  unfold intPolyEvalMatWord
  dsimp only
  rw [intMatPowsListWord_encode, ofFnUnaryWithWord_eq]
  conv_rhs => unfold encodeFinMatrix; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro i _
  simp only [fst_pair, sndWord_pair, ofFnUnaryWithWord_eq]
  change encodeList id _ = encodeList encodeInt
    (List.ofFn ((∑ k ∈ Finset.range (D_p + 1), f.coeff k • (M_mat ^ k)) i))
  conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro j _
  simp only [fst_pair, sndWord_pair, Function.comp_apply]
  have hEntries : ofFnUnaryWithWord (fun sk =>
      listGetWord (sndWord (sndWord (fst sk)))
        (listGetWord (fst (sndWord (fst sk))) (listGetWord (sndWord sk) (fst (fst sk)))))
      (true :: unary D_p)
      (pair (encodeList (encodeFinMatrix encodeInt) (List.ofFn fun t : Fin (D_p + 1) => M_mat ^ t.val))
        (pair (unary i.val) (unary j.val))) =
      encodeFinVec encodeInt (fun k : Fin (D_p + 1) => (M_mat ^ k.val) i j) := by
    rw [show true :: unary D_p = unary (D_p + 1) from rfl, ofFnUnaryWithWord_eq]
    conv_rhs => unfold encodeFinVec; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro k _
    simp only [fst_pair, sndWord_pair, Function.comp_apply]
    have hMk : listGetWord (unary k.val)
        (encodeList (encodeFinMatrix encodeInt) (List.ofFn fun t : Fin (D_p + 1) => M_mat ^ t.val)) =
        encodeFinMatrix encodeInt (M_mat ^ k.val) := by
      rw [encodeList_eq_encodeList_id, listGetWord_encodeList k.val _ (by simp [k.isLt]),
        List.getElem_map, List.getElem_ofFn]
    rw [hMk, listGetWord_encodeFinMatrix_entry]
  have hf_eq : Decision.encodeIntPoly D_p f =
      encodeFinVec encodeInt (fun k : Fin (D_p + 1) => f.coeff k.val) := rfl
  rw [hEntries, show true :: unary D_p = unary (D_p + 1) from rfl, hf_eq, intDotWord_encodeFinVec]
  congr 1
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Fin.sum_univ_eq_sum_range (fun k => f.coeff k * (M_mat ^ k) i j) (D_p + 1)

theorem intPolyEvalMatWord_spec_le {D_p n : ℕ} (M_mat : Matrix (Fin n) (Fin n) ℤ) (f : ℤ[X])
    (hf : f.natDegree ≤ D_p) :
    intPolyEvalMatWord (unary D_p) (unary n)
        (intMatPowsListWord (unary n) (unary D_p) (encodeFinMatrix encodeInt M_mat))
        (Decision.encodeIntPoly D_p f) =
      encodeFinMatrix encodeInt (∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k • (M_mat ^ k)) := by
  rw [intPolyEvalMatWord_spec]
  congr 1
  rw [← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hf 1)]
  have hzero : ∑ k ∈ Finset.Ico (f.natDegree + 1) (D_p + 1), f.coeff k • (M_mat ^ k) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_succ_le (Finset.mem_Ico.mp hk).1),
      zero_smul]
  rw [hzero, add_zero]

theorem polyTime_intPolyEvalMat (kit : PolyTimeKit) {fDp fn fMpows ff : Word → Word}
    (hDp : TMPolyTime fDp) (hn : TMPolyTime fn) (hMpows : TMPolyTime fMpows) (hf : TMPolyTime ff) :
    TMPolyTime (fun x => intPolyEvalMatWord (fDp x) (fn x) (fMpows x) (ff x)) := by
  have hD1 := kit.comp (kit.cons true) hDp
  have hEntElem := polyTime_listGet kit (kit.comp kit.snd (kit.comp kit.snd kit.fst))
    (polyTime_listGet kit (kit.comp kit.fst (kit.comp kit.snd kit.fst))
      (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst)))
  have hEnt := polyTime_ofFnUnaryWith2 kit hEntElem (kit.comp kit.fst kit.fst)
    (kit.pair_fun (kit.comp kit.fst (kit.comp kit.snd kit.fst))
      (kit.pair_fun (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))) kit.snd))
  have hCol := polyTime_intDot kit (kit.comp kit.fst kit.fst)
    (kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd kit.fst))) hEnt
  have hRow := polyTime_ofFnUnaryWith2 kit hCol (kit.comp kit.fst kit.fst)
    (kit.pair_fun (kit.comp kit.fst (kit.comp kit.snd kit.fst))
      (kit.pair_fun (kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd kit.fst)))
        (kit.pair_fun (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst))) kit.snd)))
  exact polyTime_ofFnUnaryWith2 kit hRow hn
    (kit.pair_fun hn (kit.pair_fun hD1 (kit.pair_fun hMpows hf)))

/-- Quotient-projected coordinates `fun i : Fin n => if d_A + d_V ≤ i.val then (C_inv *ᵥ v) i else 0`. -/
def quotCoordWord (wn wdA wdV wCinv wv : Word) : Word :=
  let wdAV := wdA ++ wdV
  let wProd := intMatMulVecWord wn wCinv wv
  ofFnUnaryWithWord (fun s =>
    let wi := sndWord s
    let wdAV' := fst (fst s)
    let wProd' := sndWord (fst s)
    if !(unaryLeWord wdAV' wi).isEmpty then listGetWord wi wProd' else encodeInt 0)
    wn (pair wdAV wProd)

theorem quotCoordWord_spec {n : ℕ} (d_A d_V : ℕ) (C_inv : Matrix (Fin n) (Fin n) ℤ) (v : Fin n → ℤ) :
    quotCoordWord (unary n) (unary d_A) (unary d_V) (encodeFinMatrix encodeInt C_inv)
        (encodeFinVec encodeInt v) =
      encodeFinVec encodeInt (fun i : Fin n => if d_A + d_V ≤ i.val then (C_inv *ᵥ v) i else 0) := by
  unfold quotCoordWord
  dsimp only
  rw [unary_add_u, intMatMulVecWord_encodeFin, ofFnUnaryWithWord_eq]
  conv_rhs => unfold encodeFinVec; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro i _
  simp only [fst_pair, sndWord_pair, unaryLeWord_eq, length_unary, not_isEmpty_boolWord,
    Function.comp_apply, listGetWord_encodeFinVec]
  by_cases hi : d_A + d_V ≤ i.val
  · simp [hi]
  · simp [hi]

theorem polyTime_quotCoord (kit : PolyTimeKit) {fn fdA fdV fCinv fv : Word → Word}
    (hn : TMPolyTime fn) (hdA : TMPolyTime fdA) (hdV : TMPolyTime fdV)
    (hCinv : TMPolyTime fCinv) (hv : TMPolyTime fv) :
    TMPolyTime (fun x => quotCoordWord (fn x) (fdA x) (fdV x) (fCinv x) (fv x)) := by
  have hElem : TMPolyTime (fun s =>
      let wi := sndWord s
      let wdAV' := fst (fst s)
      let wProd' := sndWord (fst s)
      if !(unaryLeWord wdAV' wi).isEmpty then listGetWord wi wProd' else encodeInt 0) := by
    refine tmpoly_congr (fun s => ?_)
      (kit.ite (VerifiersB.polyTime_unaryLe kit (kit.comp kit.fst kit.fst) kit.snd)
        (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
        (kit.const (encodeInt 0)))
    simp only [not_isEmpty_ite_bool]
  exact polyTime_ofFnUnaryWith2 kit hElem hn
    (kit.pair_fun (kit.append hdA hdV) (polyTime_intMatMulVec kit hn hCinv hv))

private def quotStepRowWord (wn wdAV wi row : Word) : Word :=
  ofFnUnaryWithWord (fun sj =>
    let wj := sndWord sj
    let wdAV'' := fst (fst sj)
    let wi'' := fst (sndWord (fst sj))
    let row' := sndWord (sndWord (fst sj))
    if !(unaryLeWord wdAV'' wi'').isEmpty && !(unaryLeWord wdAV'' wj).isEmpty then
      listGetWord wj row'
    else encodeInt 0)
    wn (pair wdAV (pair wi row))

private theorem polyTime_quotStepRow (kit : PolyTimeKit) {fn fdAV fi frow : Word → Word}
    (hn : TMPolyTime fn) (hdAV : TMPolyTime fdAV) (hi : TMPolyTime fi) (hrow : TMPolyTime frow) :
    TMPolyTime (fun x => quotStepRowWord (fn x) (fdAV x) (fi x) (frow x)) := by
  have hCol : TMPolyTime (fun sj =>
      let wj := sndWord sj
      let wdAV'' := fst (fst sj)
      let wi'' := fst (sndWord (fst sj))
      let row' := sndWord (sndWord (fst sj))
      if !(unaryLeWord wdAV'' wi'').isEmpty && !(unaryLeWord wdAV'' wj).isEmpty then
        listGetWord wj row'
      else encodeInt 0) := by
    have hcond := polyTime_and kit
      (VerifiersB.polyTime_unaryLe kit (kit.comp kit.fst kit.fst) (kit.comp kit.fst (kit.comp kit.snd kit.fst)))
      (VerifiersB.polyTime_unaryLe kit (kit.comp kit.fst kit.fst) kit.snd)
    refine tmpoly_congr (fun sj => ?_)
      (kit.ite hcond (polyTime_listGet kit kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst)))
        (kit.const (encodeInt 0)))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  exact polyTime_ofFnUnaryWith2 kit hCol hn (kit.pair_fun hdAV (kit.pair_fun hi hrow))

/-- Quotient step matrix `fun i j : Fin n => if d_A + d_V ≤ i.val ∧ d_A + d_V ≤ j.val then (C_inv * M_mat * C_bas) i j else 0`. -/
def quotStepMatWord (wn wdA wdV wM wCbas wCinv : Word) : Word :=
  let wdAV := wdA ++ wdV
  let wCMC := intMatMulWord wn (intMatMulWord wn wCinv wM) wCbas
  ofFnUnaryWithWord (fun si =>
    let wi := sndWord si
    let wn' := fst (fst si)
    let wdAV' := fst (sndWord (fst si))
    let wCMC' := sndWord (sndWord (fst si))
    quotStepRowWord wn' wdAV' wi (listGetWord wi wCMC'))
    wn (pair wn (pair wdAV wCMC))

theorem quotStepMatWord_spec {n : ℕ} (d_A d_V : ℕ) (M_mat C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) :
    quotStepMatWord (unary n) (unary d_A) (unary d_V) (encodeFinMatrix encodeInt M_mat)
        (encodeFinMatrix encodeInt C_bas) (encodeFinMatrix encodeInt C_inv) =
      encodeFinMatrix encodeInt (fun i j : Fin n =>
        if d_A + d_V ≤ i.val ∧ d_A + d_V ≤ j.val then (C_inv * M_mat * C_bas) i j else 0) := by
  unfold quotStepMatWord quotStepRowWord
  dsimp only
  rw [unary_add_u, intMatMulWord_encodeFinMatrix, intMatMulWord_encodeFinMatrix,
    ofFnUnaryWithWord_eq]
  conv_rhs => unfold encodeFinMatrix; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro i _
  simp only [fst_pair, sndWord_pair, listGetWord_encodeFinMatrix, ofFnUnaryWithWord_eq]
  change encodeList id _ = encodeList encodeInt (List.ofFn (fun j : Fin n =>
    if d_A + d_V ≤ i.val ∧ d_A + d_V ≤ j.val then (C_inv * M_mat * C_bas) i j else 0))
  conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro j _
  simp only [fst_pair, sndWord_pair, unaryLeWord_eq, length_unary, not_isEmpty_boolWord,
    Function.comp_apply, listGetWord_encodeFinVec]
  by_cases hi : d_A + d_V ≤ i.val <;> by_cases hj : d_A + d_V ≤ j.val <;> simp [hi, hj]

theorem polyTime_quotStepMat (kit : PolyTimeKit) {fn fdA fdV fM fCbas fCinv : Word → Word}
    (hn : TMPolyTime fn) (hdA : TMPolyTime fdA) (hdV : TMPolyTime fdV)
    (hM : TMPolyTime fM) (hCbas : TMPolyTime fCbas) (hCinv : TMPolyTime fCinv) :
    TMPolyTime (fun x => quotStepMatWord (fn x) (fdA x) (fdV x) (fM x) (fCbas x) (fCinv x)) := by
  have hRow := polyTime_quotStepRow kit (kit.comp kit.fst kit.fst)
    (kit.comp kit.fst (kit.comp kit.snd kit.fst)) kit.snd
    (polyTime_listGet kit kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst)))
  have hCMC := polyTime_intMatMul kit hn (polyTime_intMatMul kit hn hCinv hM) hCbas
  exact polyTime_ofFnUnaryWith2 kit hRow hn (kit.pair_fun hn (kit.pair_fun (kit.append hdA hdV) hCMC))

private def lcmStepWord (st : Word) : Word :=
  let k1 := natAddWord (fst st) (encodeNat 1)
  let acc := sndWord st
  let g := natGcdWord acc k1
  let q := fst (natDivModWord acc g)
  pair k1 (natMulWord q k1)

private lemma lcmStepWord_encode (k acc : ℕ) :
    lcmStepWord (pair (encodeNat k) (encodeNat acc)) =
      pair (encodeNat (k + 1)) (encodeNat (Nat.lcm acc (k + 1))) := by
  unfold lcmStepWord
  dsimp only
  rw [fst_pair, sndWord_pair, natAddWord_encodeNat, natGcdWord_encodeNat,
    natDivModWord_encodeNat, fst_pair, natMulWord_encodeNat]
  congr 2
  have hg_pos : 0 < Nat.gcd acc (k + 1) := Nat.gcd_pos_of_pos_right acc (Nat.succ_pos k)
  have hdvd : Nat.gcd acc (k + 1) ∣ acc := Nat.gcd_dvd_left acc (k + 1)
  have hmul : Nat.gcd acc (k + 1) * Nat.lcm acc (k + 1) = acc * (k + 1) := Nat.gcd_mul_lcm acc (k + 1)
  have hdiv : acc / Nat.gcd acc (k + 1) * (k + 1) =
      (acc * (k + 1)) / Nat.gcd acc (k + 1) := Nat.div_mul_right_comm hdvd (k + 1)
  rw [hdiv, ← hmul, Nat.mul_div_cancel_left _ hg_pos]

private lemma lcm_Icc_succ (k : ℕ) :
    (Finset.Icc 1 (k + 1)).lcm id = Nat.lcm ((Finset.Icc 1 k).lcm id) (k + 1) := by
  have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.lcm_insert, id_eq, Nat.lcm_comm]
  rfl

private lemma lcmStepWord_iter (t : ℕ) :
    (lcmStepWord^[t]) (pair (encodeNat 0) (encodeNat 1)) =
      pair (encodeNat t) (encodeNat ((Finset.Icc 1 t).lcm id)) := by
  induction t with
  | zero =>
    have h0 : (Finset.Icc 1 0).lcm id = 1 := by simp
    simp [h0]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, lcmStepWord_encode, lcm_Icc_succ]

/-- Compute `encodeNat (SLC.Concise.GuardOrbit.universalPeriod n)` from `wn = unary n`. -/
def universalPeriodWord (wn : Word) : Word :=
  let wlen := unary wn.length
  let wsq := unaryMulWord wlen (wlen ++ wlen)
  let wM := if wsq.isEmpty then [true] else wsq
  sndWord ((lcmStepWord^[wM.length]) (pair (encodeNat 0) (encodeNat 1)))

theorem universalPeriodWord_spec (n : ℕ) :
    universalPeriodWord (unary n) = Decision.encodeNat (universalPeriod n) := by
  unfold universalPeriodWord universalPeriod
  dsimp only
  rw [length_unary, unary_add_u, show n + n = 2 * n by omega, unaryMulWord_unary,
    show n * (2 * n) = 2 * n ^ 2 by ring]
  have hM : (if (unary (2 * n ^ 2)).isEmpty then ([true] : Word) else unary (2 * n ^ 2)).length =
      max 1 (2 * n ^ 2) := by
    by_cases h0 : 2 * n ^ 2 = 0
    · simp [h0, unary]
    · have hpos : 1 ≤ 2 * n ^ 2 := Nat.one_le_iff_ne_zero.mpr h0
      have hne : (unary (2 * n ^ 2)).isEmpty = false := by
        cases h : 2 * n ^ 2 with
        | zero => exact absurd h h0
        | succ m => rfl
      rw [if_neg (by simp [hne]), length_unary, max_eq_right hpos]
  rw [hM, lcmStepWord_iter, sndWord_pair]

theorem polyTime_universalPeriod (kit : PolyTimeKit) {fn : Word → Word} (hn : TMPolyTime fn) :
    TMPolyTime (fun x => universalPeriodWord (fn x)) := by
  have hstep : TMPolyTime lcmStepWord := by
    have hk1 := polyTime_natAdd kit kit.fst (kit.const (encodeNat 1))
    have hacc := kit.snd
    have hg := polyTime_natGcd kit hacc hk1
    have hq := kit.comp kit.fst (polyTime_natDivMod kit hacc hg)
    exact kit.pair_fun hk1 (polyTime_natMul kit hq hk1)
  have hwlen : TMPolyTime (fun x => unary (fn x).length) := kit.comp kit.unaryLen hn
  have hwsq : TMPolyTime (fun x => unaryMulWord (unary (fn x).length) (unary (fn x).length ++ unary (fn x).length)) :=
    polyTime_unaryMul kit hwlen (kit.append hwlen hwlen)
  have hwM : TMPolyTime (fun x =>
      let wlen := unary (fn x).length
      let wsq := unaryMulWord wlen (wlen ++ wlen)
      if wsq.isEmpty then [true] else wsq) := by
    refine tmpoly_congr (fun x => ?_) (kit.ite (kit.comp kit.isEmpty hwsq) (kit.const [true]) hwsq)
    simp only [not_isEmpty_ite_bool]
  have hcnt : TMPolyTime (fun x => unary (max 1 (2 * (fn x).length ^ 2))) := by
    refine tmpoly_congr (fun x => ?_) hwM
    dsimp only
    rw [unary_add_u, show (fn x).length + (fn x).length = 2 * (fn x).length by omega,
      unaryMulWord_unary, show (fn x).length * (2 * (fn x).length) = 2 * (fn x).length ^ 2 by ring]
    by_cases h0 : 2 * (fn x).length ^ 2 = 0
    · simp [h0, unary]
    · have hpos : 1 ≤ 2 * (fn x).length ^ 2 := Nat.one_le_iff_ne_zero.mpr h0
      have hne : (unary (2 * (fn x).length ^ 2)).isEmpty = false := by
        cases h : 2 * (fn x).length ^ 2 with
        | zero => exact absurd h h0
        | succ m => rfl
      rw [if_neg (by simp [hne]), max_eq_right hpos]
  obtain ⟨cF, kF, hbF⟩ := tmpoly_length_bound hn
  let BF := fun m => _root_.Complexity.powerBound cF kF m
  let BM : ℕ → ℕ := fun m => 2 * (BF m * BF m) + 1
  let Btot : ℕ → ℕ := fun m => 2 * (BM m + 2) + 2 * (BM m * BM m + 2) + 2
  have hBF : TMPolyBound BF := polyBound_power cF kF
  have hBM : TMPolyBound BM := polyBound_addConst (polyBound_constMul 2 (polyBound_mul hBF hBF)) 1
  have hBtot : TMPolyBound Btot :=
    polyBound_addConst (polyBound_add (polyBound_constMul 2 (polyBound_addConst hBM 2))
      (polyBound_constMul 2 (polyBound_addConst (polyBound_mul hBM hBM) 2))) 2
  have hloop := kit.boundedLoop (kit.const (pair (encodeNat 0) (encodeNat 1))) hstep hcnt hBtot
    (fun x i hi => by
      rw [lcmStepWord_iter, length_pair]
      have hM_le : max 1 (2 * (fn x).length ^ 2) ≤ BM x.length := by
        have hfn_le : (fn x).length ≤ BF x.length := hbF x
        have hsq_le : (fn x).length ^ 2 ≤ BF x.length * BF x.length := by
          rw [← sq]
          exact Nat.pow_le_pow_left hfn_le 2
        dsimp only [BM]
        omega
      have hi_le : i ≤ BM x.length := hi.trans hM_le
      have hi_pow : i ≤ 2 ^ (BM x.length + 1) :=
        (hi_le.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      have hlen_i : (encodeNat i).length ≤ BM x.length + 2 :=
        Decision.length_encodeNat_le_of_le hi_pow
      have hacc_le : (Finset.Icc 1 i).lcm id ≤ 2 ^ (BM x.length * BM x.length + 1) := by
        have hprod_pos : 0 < ∏ k ∈ Finset.Icc 1 i, k :=
          Finset.prod_pos fun k hk => (Finset.mem_Icc.mp hk).1
        have hdvd : (Finset.Icc 1 i).lcm id ∣ ∏ k ∈ Finset.Icc 1 i, k :=
          Finset.lcm_dvd fun k hk => Finset.dvd_prod_of_mem id hk
        calc (Finset.Icc 1 i).lcm id
            ≤ ∏ k ∈ Finset.Icc 1 i, k := Nat.le_of_dvd hprod_pos hdvd
          _ ≤ ∏ _k ∈ Finset.Icc 1 i, BM x.length :=
              Finset.prod_le_prod' fun k hk => ((Finset.mem_Icc.mp hk).2).trans hi_le
          _ = (BM x.length) ^ (Finset.Icc 1 i).card := by simp
          _ ≤ (BM x.length) ^ BM x.length := by
              have hcard : (Finset.Icc 1 i).card ≤ BM x.length := by rw [Nat.card_Icc]; omega
              have hbm1 : 1 ≤ BM x.length := by dsimp only [BM]; omega
              exact Nat.pow_le_pow_right hbm1 hcard
          _ ≤ (2 ^ BM x.length) ^ BM x.length :=
              Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
          _ = 2 ^ (BM x.length * BM x.length) := by rw [← pow_mul]
          _ ≤ 2 ^ (BM x.length * BM x.length + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      have hlen_acc : (encodeNat ((Finset.Icc 1 i).lcm id)).length ≤ BM x.length * BM x.length + 2 :=
        Decision.length_encodeNat_le_of_le hacc_le
      dsimp only [Btot]
      omega)
  refine tmpoly_congr (fun x => ?_) (kit.comp kit.snd hloop)
  unfold universalPeriodWord
  dsimp only
  rw [unary_add_u, show (fn x).length + (fn x).length = 2 * (fn x).length by omega,
    unaryMulWord_unary, show (fn x).length * (2 * (fn x).length) = 2 * (fn x).length ^ 2 by ring]
  have hlenM : (if (unary (2 * (fn x).length ^ 2)).isEmpty then ([true] : Word)
      else unary (2 * (fn x).length ^ 2)).length = max 1 (2 * (fn x).length ^ 2) := by
    by_cases h0 : 2 * (fn x).length ^ 2 = 0
    · simp [h0, unary]
    · have hpos : 1 ≤ 2 * (fn x).length ^ 2 := Nat.one_le_iff_ne_zero.mpr h0
      have hne : (unary (2 * (fn x).length ^ 2)).isEmpty = false := by
        cases h : 2 * (fn x).length ^ 2 with
        | zero => exact absurd h h0
        | succ m => rfl
      rw [if_neg (by simp [hne]), length_unary, max_eq_right hpos]
  rw [hlenM]

end OrbitWordOperators

end SLC.Unconditional.P65TightOrbitWord
end
