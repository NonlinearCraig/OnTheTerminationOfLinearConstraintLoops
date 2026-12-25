import SLC.Unconditional.P65PolyWordA

/-! # Unconditional `PSPACE` Theorem 65: `Prop68Cert` Word Validator (`P65PolyWord`) -/

noncomputable section

namespace SLC.Unconditional.P65

open Matrix Polynomial Finset
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Unconditional VerifiersB Arith
open SLC.Concise.BranchingComplete (matrixWidthPoly)

/-! ## Section 4: Generic Structural & Parameterized List/Matrix Combinators -/

section GenericCombinators

private def sndChain : ℕ → Word → Word
  | 0, w => w
  | k + 1, w => sndChain k (sndWord w)

private lemma polyTime_sndChain (kit : PolyTimeKit) (k : ℕ) {fw : Word → Word} (hw : TMPolyTime fw) :
    TMPolyTime (fun x => sndChain k (fw x)) := by
  induction k generalizing fw with
  | zero => exact hw
  | succ k ih => exact ih (kit.comp kit.snd hw)

private lemma sndChain_zero (w : Word) : sndChain 0 w = w := rfl

private lemma sndChain_succ_def (k : ℕ) (w : Word) :
    sndChain (k + 1) w = sndChain k (sndWord w) := rfl

private lemma sndChain_pair (k : ℕ) (a b : Word) :
    sndChain (k + 1) (pair a b) = sndChain k b := by
  simp [sndChain_succ_def]

private def isPairChain : ℕ → Word → Bool
  | 0, _ => true
  | k + 1, w => isPair2 w && isPairChain k (sndWord w)

private lemma isPairChain_zero (w : Word) : isPairChain 0 w = true := rfl

private lemma isPairChain_succ_def (k : ℕ) (w : Word) :
    isPairChain (k + 1) w = (isPair2 w && isPairChain k (sndWord w)) := rfl

private lemma polyTime_isPairChain (kit : PolyTimeKit) (k : ℕ) {fw : Word → Word}
    (hw : TMPolyTime fw) :
    TMPolyTime (fun x => boolWord (isPairChain k (fw x))) := by
  induction k generalizing fw with
  | zero => refine tmpoly_congr (fun _ => rfl) (kit.const [true])
  | succ k ih =>
    have h1 := polyTime_isPair kit hw
    have h2 := ih (kit.comp kit.snd hw)
    refine tmpoly_congr (fun x => ?_) (polyTime_and kit h1 h2)
    rw [isPairChain_succ_def]
    simp only [not_isEmpty_boolWord]
    cases isPair2 (fw x) <;> cases isPairChain k (sndWord (fw x)) <;> rfl

private lemma isPairChain_succ (k : ℕ) (w : Word) :
    isPairChain (k + 1) w = true ↔ ∃ a b, w = pair a b ∧ isPairChain k b = true := by
  rw [isPairChain_succ_def, Bool.and_eq_true]
  constructor
  · rintro ⟨hp, hk⟩
    unfold isPair2 at hp
    obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp hp
    have hw : w = pair a b := pair_of_unpair hab
    subst hw
    simp only [sndWord_pair] at hk
    exact ⟨a, b, rfl, hk⟩
  · rintro ⟨a, b, rfl, hk⟩
    simp [isPair2, hk]

private lemma isPairChain_pair (k : ℕ) (a b : Word) :
    isPairChain (k + 1) (pair a b) = isPairChain k b := by
  rw [isPairChain_succ_def]
  unfold isPair2
  simp

private lemma encodeList_ofFn_ext {α : Type} {a : ℕ} {f : Fin a → Word} {g : Fin a → α}
    {enc : α → Word} (h : ∀ i : Fin a, f i = enc (g i)) :
    encodeList id (List.ofFn f) = encodeList enc (List.ofFn g) := by
  conv_rhs => rw [encodeList_eq_encodeList_id]
  congr 1
  apply List.ext_getElem <;> simp [h]

private lemma encodeFinVec_comp_eq {α β : Type} {a : ℕ} (f : α → Word) (g : Fin a → α)
    (h : β → Word) (k : Fin a → β) (heq : ∀ i, f (g i) = h (k i)) :
    AlgebraicOrbits.encodeFinVec f g = AlgebraicOrbits.encodeFinVec h k := by
  unfold AlgebraicOrbits.encodeFinVec
  rw [encodeList_eq_encodeList_id]
  conv_rhs => rw [encodeList_eq_encodeList_id]
  congr 1
  apply List.ext_getElem <;> simp [heq]

private lemma encodeFinVec_encodeFinVec_eq_encodeFinMatrix {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) ℤ) :
    AlgebraicOrbits.encodeFinVec (AlgebraicOrbits.encodeFinVec Decision.encodeInt) M =
      AlgebraicOrbits.encodeFinMatrix Decision.encodeInt M := by
  unfold AlgebraicOrbits.encodeFinVec AlgebraicOrbits.encodeFinMatrix
  rw [encodeList_eq_encodeList_id]
  conv_rhs => rw [encodeList_eq_encodeList_id]
  congr 1
  apply List.ext_getElem <;> simp

/-- Validate `w = encodeList id ws` of length `wn = unary n` where every element passes
`validElem (pair param elem)`. -/
def isValidFinVecParamWord (validElem : Word → Word) (param wn w : Word) : Word :=
  if !(isValidListWord (fun _ => [true]) w).isEmpty &&
     (listLengthUnaryWord w == wn) &&
     !(allTrueUnaryWord (fun s =>
       validElem (pair (fst (fst s)) (listGetWord (sndWord s) (sndWord (fst s)))))
       wn (pair param w)).isEmpty
  then [true] else []

theorem polyTime_isValidFinVecParam (kit : PolyTimeKit) {validElem : Word → Word}
    (hElem : TMPolyTime validElem) {fp fn fw : Word → Word}
    (hp : TMPolyTime fp) (hn : TMPolyTime fn) (hw : TMPolyTime fw) :
    TMPolyTime (fun x => isValidFinVecParamWord validElem (fp x) (fn x) (fw x)) := by
  have hCheck : TMPolyTime (fun s =>
      validElem (pair (fst (fst s)) (listGetWord (sndWord s) (sndWord (fst s))))) :=
    kit.comp hElem (kit.pair_fun (kit.comp kit.fst kit.fst)
      (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
  have h1 := polyTime_isValidList kit (kit.const [true]) hw
  have h2 := kit.wordEq (polyTime_listLengthUnary kit hw) hn
  have h3 := polyTime_allTrueUnary kit hCheck hn (kit.pair_fun hp hw)
  have hcond := polyTime_and kit (polyTime_and kit h1 h2) h3
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidFinVecParamWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

theorem isValidFinVecParamWord_iff {validElem : Word → Word} (param : Word) (n : ℕ) (w : Word) :
    (!(isValidFinVecParamWord validElem param (unary n) w).isEmpty) = true ↔
      ∃ ws : Fin n → Word, w = encodeList id (List.ofFn ws) ∧
        ∀ i : Fin n, (!(validElem (pair param (ws i))).isEmpty) = true := by
  unfold isValidFinVecParamWord
  rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true,
    isValidListWord_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨ws, rfl, _⟩, hlen⟩, hall⟩
    rw [listLengthUnaryWord_encodeList] at hlen
    have hws_len : ws.length = n := unary_injective hlen
    rw [allTrueUnaryWord_spec] at hall
    refine ⟨fun i : Fin n => ws[i.val]'(by omega), ?_, fun i => ?_⟩
    · apply congrArg (encodeList id)
      apply List.ext_getElem <;> simp [hws_len]
    · have hi := hall i
      simp only [fst_pair, sndWord_pair] at hi
      rw [listGetWord_encodeList i.val _ (by omega)] at hi
      exact hi
  · rintro ⟨ws, rfl, hws⟩
    refine ⟨⟨⟨List.ofFn ws, rfl, fun _ _ => rfl⟩, ?_⟩, ?_⟩
    · rw [listLengthUnaryWord_encodeList, List.length_ofFn]
    · rw [allTrueUnaryWord_spec]
      intro i
      simp only [fst_pair, sndWord_pair]
      rw [listGetWord_encodeList i.val _ (by simp [i.isLt]), List.getElem_ofFn]
      exact hws i

private lemma isValidFinVecParamWord_decode {α : Type} {validElem : Word → Word}
    {enc : α → Word} {P : α → Prop} (param : Word) (a : ℕ) (wv : Word)
    (hdec : ∀ u : Word, (!(validElem (pair param u)).isEmpty) = true ↔ ∃ x : α, P x ∧ u = enc x) :
    (!(isValidFinVecParamWord validElem param (unary a) wv).isEmpty) = true ↔
      ∃ v : Fin a → α, (∀ i, P (v i)) ∧ wv = AlgebraicOrbits.encodeFinVec enc v := by
  rw [isValidFinVecParamWord_iff]
  constructor
  · rintro ⟨ws, hwv, hws⟩
    choose v hv using fun i : Fin a => (hdec (ws i)).mp (hws i)
    refine ⟨v, fun i => (hv i).1, ?_⟩
    rw [hwv]
    exact encodeList_ofFn_ext (fun i => (hv i).2)
  · rintro ⟨v, hP, rfl⟩
    refine ⟨fun i => enc (v i), (encodeList_ofFn_ext (enc := enc) (g := v) (fun _ => rfl)).symm, fun i => ?_⟩
    exact (hdec (enc (v i))).mpr ⟨v i, hP i, rfl⟩

/-- Validate an arbitrary-length encoded list where every element passes `validElem (pair param elem)`. -/
def isValidListParamWord (validElem : Word → Word) (param w : Word) : Word :=
  isValidFinVecParamWord validElem param (listLengthUnaryWord w) w

theorem polyTime_isValidListParam (kit : PolyTimeKit) {validElem : Word → Word}
    (hElem : TMPolyTime validElem) {fp fw : Word → Word}
    (hp : TMPolyTime fp) (hw : TMPolyTime fw) :
    TMPolyTime (fun x => isValidListParamWord validElem (fp x) (fw x)) :=
  polyTime_isValidFinVecParam kit hElem hp (polyTime_listLengthUnary kit hw) hw

theorem isValidListParamWord_iff {validElem : Word → Word} (param w : Word) :
    (!(isValidListParamWord validElem param w).isEmpty) = true ↔
      ∃ ws : List Word, w = encodeList id ws ∧
        ∀ u ∈ ws, (!(validElem (pair param u)).isEmpty) = true := by
  unfold isValidListParamWord
  constructor
  · intro h
    by_cases hw : ∃ ws : List Word, w = encodeList id ws
    · obtain ⟨ws, rfl⟩ := hw
      rw [listLengthUnaryWord_encodeList] at h
      obtain ⟨f, hf, hf_mem⟩ := (isValidFinVecParamWord_iff param ws.length (encodeList id ws)).mp h
      refine ⟨List.ofFn f, hf, fun u hu => ?_⟩
      rw [List.mem_ofFn] at hu
      obtain ⟨i, rfl⟩ := hu
      exact hf_mem i
    · exfalso
      unfold isValidFinVecParamWord at h
      rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true,
        isValidListWord_eq_true_iff] at h
      exact hw ⟨h.1.1.choose, h.1.1.choose_spec.1⟩
  · rintro ⟨ws, rfl, hws⟩
    rw [listLengthUnaryWord_encodeList]
    refine (isValidFinVecParamWord_iff param ws.length (encodeList id ws)).mpr ?_
    refine ⟨fun i => ws[i.val], ?_, fun i => hws _ (List.getElem_mem i.isLt)⟩
    apply congrArg (encodeList id)
    apply List.ext_getElem <;> simp

/-- Validate `wM = encodeFinMatrix id M` where every entry passes `validElem (pair param (M i j))`. -/
def isValidFinMatParamWord (validElem : Word → Word) (param wa wb wM : Word) : Word :=
  isValidFinVecParamWord
    (fun q => isValidFinVecParamWord validElem (fst (fst q)) (sndWord (fst q)) (sndWord q))
    (pair param wb) wa wM

theorem polyTime_isValidFinMatParam (kit : PolyTimeKit) {validElem : Word → Word}
    (hElem : TMPolyTime validElem) {fp fa fb fM : Word → Word}
    (hp : TMPolyTime fp) (ha : TMPolyTime fa) (hb : TMPolyTime fb) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => isValidFinMatParamWord validElem (fp x) (fa x) (fb x) (fM x)) := by
  have hRow := polyTime_isValidFinVecParam kit hElem
    (kit.comp kit.fst kit.fst) (kit.comp kit.snd kit.fst) kit.snd
  exact polyTime_isValidFinVecParam kit hRow (kit.pair_fun hp hb) ha hM

private lemma isValidFinMatParamWord_decode {α : Type} {validElem : Word → Word}
    {enc : α → Word} {P : α → Prop} (param : Word) (a b : ℕ) (wM : Word)
    (hdec : ∀ u : Word, (!(validElem (pair param u)).isEmpty) = true ↔ ∃ x : α, P x ∧ u = enc x) :
    (!(isValidFinMatParamWord validElem param (unary a) (unary b) wM).isEmpty) = true ↔
      ∃ M : Matrix (Fin a) (Fin b) α, (∀ i j, P (M i j)) ∧
        wM = AlgebraicOrbits.encodeFinMatrix enc M := by
  unfold isValidFinMatParamWord
  rw [isValidFinVecParamWord_iff]
  constructor
  · rintro ⟨rows, hwM, hrows⟩
    have hrow : ∀ i : Fin a, ∃ r_i : Fin b → α, (∀ j, P (r_i j)) ∧
        rows i = AlgebraicOrbits.encodeFinVec enc r_i := fun i => by
      have hi := hrows i
      simp only [fst_pair, sndWord_pair] at hi
      exact (isValidFinVecParamWord_decode param b (rows i) hdec).mp hi
    choose M hM using hrow
    refine ⟨M, fun i j => (hM i).1 j, ?_⟩
    rw [hwM]
    unfold AlgebraicOrbits.encodeFinMatrix
    exact encodeList_ofFn_ext (fun i => (hM i).2)
  · rintro ⟨M, hP, rfl⟩
    refine ⟨fun i => AlgebraicOrbits.encodeFinVec enc (M i), ?_, fun i => ?_⟩
    · unfold AlgebraicOrbits.encodeFinMatrix
      exact (encodeList_ofFn_ext (enc := encodeList enc)
        (g := fun i => List.ofFn (M i)) (fun _ => rfl)).symm
    · simp only [fst_pair, sndWord_pair]
      exact (isValidFinVecParamWord_decode param b _ hdec).mpr ⟨M i, fun j => hP i j, rfl⟩

end GenericCombinators

/-! ## Section 5: Atomic & Composite `Prop68Cert` Field Validators -/

section FieldValidators

private def isValidBoolWord (w : Word) : Word :=
  boolWord (w == [true] || w == [])

private lemma polyTime_isValidBool (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) :
    TMPolyTime (fun x => isValidBoolWord (fw x)) := by
  refine tmpoly_congr (fun x => ?_)
    (polyTime_or kit (kit.wordEq hw (kit.const [true])) (kit.wordEq hw (kit.const [])))
  unfold isValidBoolWord
  cases fw x == [true] <;> cases fw x == [] <;> rfl

private lemma isValidBoolWord_iff (w : Word) :
    (!(isValidBoolWord w).isEmpty) = true ↔ ∃ b : Bool, w = Arith.boolWord b := by
  unfold isValidBoolWord
  rw [not_isEmpty_boolWord, Bool.or_eq_true, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  · rintro ⟨b, rfl⟩
    cases b <;> simp

private lemma isValidUnaryWord_iff_exists (w : Word) :
    (!(isValidUnaryWord w).isEmpty) = true ↔ ∃ n : ℕ, w = unary n := by
  rw [isValidUnaryWord_eq_true_iff, Option.isSome_iff_exists]
  exact exists_congr fun n => decodeUnary_eq_some_iff w n

private lemma isValidNatWord_iff_exists (w : Word) :
    (!(isValidNatWord w).isEmpty) = true ↔ ∃ n : ℕ, w = Decision.encodeNat n := by
  rw [isValidNatWord_eq_true_iff, Option.isSome_iff_exists]
  exact exists_congr fun n => decodeNat_eq_some_iff w n

private lemma isValidIntWord_iff_exists (w : Word) :
    (!(isValidIntWord w).isEmpty) = true ↔ ∃ z : ℤ, w = Decision.encodeInt z := by
  rw [isValidIntWord_eq_true_iff, Option.isSome_iff_exists]
  exact exists_congr fun z => decodeInt_eq_some_iff w z

private lemma isValidRatWord_iff_exists (w : Word) :
    (!(isValidRatWord w).isEmpty) = true ↔ ∃ q : ℚ, w = Decision.encodeRat q := by
  rw [isValidRatWord_eq_true_iff]
  constructor
  · intro hs
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
    refine ⟨q, ?_⟩
    unfold decodeRat at hq
    cases hu : unpair w with
    | none => simp [hu] at hq
    | some p =>
      rcases p with ⟨wn, wd⟩
      simp only [hu] at hq
      cases hdn : decodeInt wn with
      | none => simp [hdn] at hq
      | some n =>
        cases hdd : decodeNat wd with
        | none => simp [hdn, hdd] at hq
        | some d =>
          simp only [hdn, hdd] at hq
          split_ifs at hq with hcond
          · have hq_eq : Rat.mk' n d (Nat.ne_of_gt hcond.1) hcond.2 = q := Option.some.inj hq
            subst hq_eq
            have hnum : (Rat.mk' n d (Nat.ne_of_gt hcond.1) hcond.2).num = n := rfl
            have hden : (Rat.mk' n d (Nat.ne_of_gt hcond.1) hcond.2).den = d := rfl
            rw [pair_of_unpair hu, (decodeInt_eq_some_iff wn n).mp hdn,
              (decodeNat_eq_some_iff wd d).mp hdd]
            unfold Decision.encodeRat
            rw [hnum, hden]
  · rintro ⟨q, rfl⟩
    simp

private def isValidUnaryLeWord (wB w : Word) : Word :=
  if !(isValidUnaryWord w).isEmpty && !(unaryLeWord w wB).isEmpty then [true] else []

private lemma polyTime_isValidUnaryLe (kit : PolyTimeKit) {fB fw : Word → Word}
    (hB : TMPolyTime fB) (hw : TMPolyTime fw) :
    TMPolyTime (fun x => isValidUnaryLeWord (fB x) (fw x)) := by
  have hcond := polyTime_and kit (polyTime_isValidUnary kit hw) (VerifiersB.polyTime_unaryLe kit hw hB)
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidUnaryLeWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

private lemma isValidUnaryLeWord_iff (B : ℕ) (w : Word) :
    (!(isValidUnaryLeWord (unary B) w).isEmpty) = true ↔ ∃ k : ℕ, k ≤ B ∧ w = unary k := by
  unfold isValidUnaryLeWord
  rw [not_isEmpty_ite_bool, Bool.and_eq_true, isValidUnaryWord_iff_exists]
  constructor
  · rintro ⟨⟨k, rfl⟩, hle⟩
    rw [unaryLeWord_eq, length_unary, length_unary, not_isEmpty_boolWord, decide_eq_true_eq] at hle
    exact ⟨k, hle, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨k, rfl⟩, ?_⟩
    rw [unaryLeWord_eq, length_unary, length_unary, not_isEmpty_boolWord, decide_eq_true_eq]
    exact hk

private def isValidUnaryLtWord (wB w : Word) : Word :=
  if !(isValidUnaryWord w).isEmpty && !(unaryLtWord w wB).isEmpty then [true] else []

private lemma polyTime_isValidUnaryLt (kit : PolyTimeKit) {fB fw : Word → Word}
    (hB : TMPolyTime fB) (hw : TMPolyTime fw) :
    TMPolyTime (fun x => isValidUnaryLtWord (fB x) (fw x)) := by
  have hcond := polyTime_and kit (polyTime_isValidUnary kit hw) (polyTime_unaryLt kit hw hB)
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidUnaryLtWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

private lemma isValidUnaryLtWord_iff (B : ℕ) (w : Word) :
    (!(isValidUnaryLtWord (unary B) w).isEmpty) = true ↔ ∃ k : ℕ, k < B ∧ w = unary k := by
  unfold isValidUnaryLtWord
  rw [not_isEmpty_ite_bool, Bool.and_eq_true, isValidUnaryWord_iff_exists]
  constructor
  · rintro ⟨⟨k, rfl⟩, hlt⟩
    rw [unaryLtWord_eq, length_unary, length_unary, not_isEmpty_boolWord, decide_eq_true_eq] at hlt
    exact ⟨k, hlt, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨⟨k, rfl⟩, ?_⟩
    rw [unaryLtWord_eq, length_unary, length_unary, not_isEmpty_boolWord, decide_eq_true_eq]
    exact hk

private def isValidBoundedIntWord (wB w : Word) : Word :=
  if !(isValidIntWord w).isEmpty && !(natLeWord (intAbsNatWord w) wB).isEmpty then [true] else []

private lemma polyTime_isValidBoundedInt (kit : PolyTimeKit) {fB fw : Word → Word}
    (hB : TMPolyTime fB) (hw : TMPolyTime fw) :
    TMPolyTime (fun x => isValidBoundedIntWord (fB x) (fw x)) := by
  have hcond := polyTime_and kit (polyTime_isValidInt kit hw)
    (polyTime_natLe kit (polyTime_intAbsNat kit hw) hB)
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidBoundedIntWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

private lemma isValidBoundedIntWord_iff (B : ℕ) (w : Word) :
    (!(isValidBoundedIntWord (encodeNat B) w).isEmpty) = true ↔
      ∃ z : ℤ, z.natAbs ≤ B ∧ w = Decision.encodeInt z := by
  unfold isValidBoundedIntWord
  rw [not_isEmpty_ite_bool, Bool.and_eq_true, isValidIntWord_iff_exists]
  constructor
  · rintro ⟨⟨z, rfl⟩, hle⟩
    rw [intAbsNatWord_encodeInt, natLeWord_encodeNat, not_isEmpty_boolWord, decide_eq_true_eq] at hle
    exact ⟨z, hle, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, rfl⟩, ?_⟩
    rw [intAbsNatWord_encodeInt, natLeWord_encodeNat, not_isEmpty_boolWord, decide_eq_true_eq]
    exact hz

/-- Validate `wp = Decision.encodeIntPoly d p` with `p.natDegree ≤ d` for `wd = unary d`. -/
def isValidIntPolyDegLeWord (wd wp : Word) : Word :=
  if !(isValidListWord isValidIntWord wp).isEmpty && (listLengthUnaryWord wp == true :: wd)
  then [true] else []

private lemma polyTime_isValidIntPolyDegLe (kit : PolyTimeKit) {fd fp : Word → Word}
    (hd : TMPolyTime fd) (hp : TMPolyTime fp) :
    TMPolyTime (fun x => isValidIntPolyDegLeWord (fd x) (fp x)) := by
  have hcond := polyTime_and kit (polyTime_isValidList kit (polyTime_isValidInt kit kit.id) hp)
    (kit.wordEq (polyTime_listLengthUnary kit hp) (kit.comp (kit.cons true) hd))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidIntPolyDegLeWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

private lemma isValidIntPolyDegLeWord_iff (d : ℕ) (wp : Word) :
    (!(isValidIntPolyDegLeWord (unary d) wp).isEmpty) = true ↔
      ∃ p : ℤ[X], p.natDegree ≤ d ∧ wp = Decision.encodeIntPoly d p := by
  unfold isValidIntPolyDegLeWord
  rw [not_isEmpty_ite_bool, Bool.and_eq_true, isValidListWord_eq_true_iff, beq_iff_eq]
  constructor
  · rintro ⟨⟨ws, hw, hws⟩, hlen⟩
    rw [hw, listLengthUnaryWord_encodeList] at hlen
    have hws_len : ws.length = d + 1 := unary_injective hlen
    have hdec : ∀ u ∈ ws, ∃ z : ℤ, u = Decision.encodeInt z := fun u hu =>
      (isValidIntWord_iff_exists u).mp (hws u hu)
    choose fn hfn using fun k : Fin (d + 1) => hdec ws[k.val] (List.getElem_mem (by omega))
    let p : ℤ[X] := ∑ k : Fin (d + 1), Polynomial.C (fn k) * Polynomial.X ^ k.val
    have hp_deg : p.natDegree ≤ d :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
        (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp k.isLt)
    have hcoeff : ∀ k : Fin (d + 1), p.coeff k.val = fn k := fun k => by
      simp only [p, Polynomial.finsetSum_coeff]
      rw [Finset.sum_eq_single k]
      · simp
      · intro b _ hb; rw [Polynomial.coeff_C_mul_X_pow, if_neg]; exact fun h => hb (Fin.ext h.symm)
      · simp
    refine ⟨p, hp_deg, ?_⟩
    rw [hw]
    unfold Decision.encodeIntPoly
    conv_rhs => rw [encodeList_eq_encodeList_id]
    congr 1
    apply List.ext_getElem
    · simp [hws_len]
    · intro i hi _
      simp only [List.getElem_map, List.getElem_ofFn, hcoeff ⟨i, by omega⟩]
      exact hfn ⟨i, by omega⟩
  · rintro ⟨p, _, rfl⟩
    unfold Decision.encodeIntPoly
    refine ⟨⟨List.map Decision.encodeInt (List.ofFn fun k : Fin (d + 1) => p.coeff k.val),
      by rw [encodeList_eq_encodeList_id], fun u hu => by
        simp only [List.mem_map, List.mem_ofFn] at hu
        rcases hu with ⟨z, ⟨k, rfl⟩, rfl⟩
        exact (isValidIntWord_iff_exists _).mpr ⟨_, rfl⟩⟩, ?_⟩
    rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, List.length_ofFn]
    rfl

/-- Validate `wst = VerifiersB.encodeSturmData D_st st` with `SturmDegShape D_st st` (`wDst = unary D_st`). -/
def isValidSturmDataShapeWord (wDst wst : Word) : Word :=
  let wD1 := true :: wDst
  if isPairChain 10 wst &&
     !(isValidUnaryWord (VerifiersB.stM wst)).isEmpty &&
     !(isValidListParamWord (fun p => isValidIntPolyDegLeWord (fst p) (sndWord p)) wD1 (VerifiersB.stS wst)).isEmpty &&
     !(isValidListParamWord (fun p => isValidIntPolyDegLeWord (fst p) (sndWord p)) wD1 (VerifiersB.stQ wst)).isEmpty &&
     !(isValidListWord isValidNatWord (VerifiersB.stAlpha wst)).isEmpty &&
     !(isValidListWord isValidNatWord (VerifiersB.stBeta wst)).isEmpty &&
     !(isValidIntPolyDegLeWord wD1 (VerifiersB.stU wst)).isEmpty &&
     !(isValidIntPolyDegLeWord wD1 (VerifiersB.stV wst)).isEmpty &&
     !(isValidNatWord (VerifiersB.stC wst)).isEmpty &&
     !(isValidIntPolyDegLeWord wD1 (VerifiersB.stP0 wst)).isEmpty &&
     !(isValidIntPolyDegLeWord wD1 (VerifiersB.stP1 wst)).isEmpty &&
     !(isValidNatWord (VerifiersB.stCDiv wst)).isEmpty
  then [true] else []

theorem polyTime_isValidSturmDataShape (kit : PolyTimeKit) {fDst fst : Word → Word}
    (hDst : TMPolyTime fDst) (hst : TMPolyTime fst) :
    TMPolyTime (fun x => isValidSturmDataShapeWord (fDst x) (fst x)) := by
  have hD1 := kit.comp (kit.cons true) hDst
  have hPolyElem := polyTime_isValidIntPolyDegLe kit kit.fst kit.snd
  have c0 := polyTime_isPairChain kit 10 hst
  have c1 := polyTime_isValidUnary kit (kit.comp kit.fst hst)
  have c2 := polyTime_isValidListParam kit hPolyElem hD1 (kit.comp kit.fst (polyTime_sndChain kit 1 hst))
  have c3 := polyTime_isValidListParam kit hPolyElem hD1 (kit.comp kit.fst (polyTime_sndChain kit 2 hst))
  have c4 := polyTime_isValidList kit (polyTime_isValidNat kit kit.id) (kit.comp kit.fst (polyTime_sndChain kit 3 hst))
  have c5 := polyTime_isValidList kit (polyTime_isValidNat kit kit.id) (kit.comp kit.fst (polyTime_sndChain kit 4 hst))
  have c6 := polyTime_isValidIntPolyDegLe kit hD1 (kit.comp kit.fst (polyTime_sndChain kit 5 hst))
  have c7 := polyTime_isValidIntPolyDegLe kit hD1 (kit.comp kit.fst (polyTime_sndChain kit 6 hst))
  have c8 := polyTime_isValidNat kit (kit.comp kit.fst (polyTime_sndChain kit 7 hst))
  have c9 := polyTime_isValidIntPolyDegLe kit hD1 (kit.comp kit.fst (polyTime_sndChain kit 8 hst))
  have c10 := polyTime_isValidIntPolyDegLe kit hD1 (kit.comp kit.fst (polyTime_sndChain kit 9 hst))
  have c11 := polyTime_isValidNat kit (polyTime_sndChain kit 10 hst)
  have hcond := polyTime_and kit c0 (polyTime_and kit c1 (polyTime_and kit c2 (polyTime_and kit c3
    (polyTime_and kit c4 (polyTime_and kit c5 (polyTime_and kit c6 (polyTime_and kit c7
      (polyTime_and kit c8 (polyTime_and kit c9 (polyTime_and kit c10 c11))))))))))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidSturmDataShapeWord VerifiersB.stM VerifiersB.stS VerifiersB.stQ VerifiersB.stAlpha
    VerifiersB.stBeta VerifiersB.stU VerifiersB.stV VerifiersB.stC VerifiersB.stP0 VerifiersB.stP1
    VerifiersB.stCDiv
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc, sndChain_zero, sndChain_succ_def]

theorem isValidSturmDataShapeWord_iff (D_st : ℕ) (wst : Word) :
    (!(isValidSturmDataShapeWord (unary D_st) wst).isEmpty) = true ↔
      ∃ st : VerifiersB.SturmData, SturmDegShape D_st st ∧
        wst = VerifiersB.encodeSturmData D_st st := by
  unfold isValidSturmDataShapeWord
  rw [not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, Bool.and_assoc]
  constructor
  · rintro ⟨hp, hm, hS, hQ, hA, hB, hU, hV, hc, hP0, hP1, hcd⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wm, r1, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wS, r2, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wQ, r3, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wA, r4, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wB, r5, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wU, r6, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wV, r7, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wc, r8, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wP0, r9, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wP1, wcd, rfl, _⟩
    simp only [VerifiersB.stM, VerifiersB.stS, VerifiersB.stQ, VerifiersB.stAlpha, VerifiersB.stBeta,
      VerifiersB.stU, VerifiersB.stV, VerifiersB.stC, VerifiersB.stP0, VerifiersB.stP1,
      VerifiersB.stCDiv, fst_pair, sndWord_pair] at hm hS hQ hA hB hU hV hc hP0 hP1 hcd
    obtain ⟨m, rfl⟩ := (isValidUnaryWord_iff_exists _).mp hm
    obtain ⟨S_ws, rfl, hS_mem⟩ := (isValidListParamWord_iff (true :: unary D_st) _).mp hS
    obtain ⟨Q_ws, rfl, hQ_mem⟩ := (isValidListParamWord_iff (true :: unary D_st) _).mp hQ
    obtain ⟨A_ws, rfl, hA_mem⟩ := (isValidListWord_eq_true_iff isValidNatWord _).mp hA
    obtain ⟨B_ws, rfl, hB_mem⟩ := (isValidListWord_eq_true_iff isValidNatWord _).mp hB
    have list_choose_poly : ∀ (l : List Word)
        (hl : ∀ u ∈ l, ∃ p : ℤ[X], p.natDegree ≤ D_st + 1 ∧ u = Decision.encodeIntPoly (D_st + 1) p),
        ∃ ps : List ℤ[X], (∀ p ∈ ps, p.natDegree ≤ D_st + 1) ∧
          encodeList id l = encodeList (Decision.encodeIntPoly (D_st + 1)) ps := by
      intro l hl
      induction l with
      | nil => exact ⟨[], fun _ h => by simp at h, rfl⟩
      | cons u us ih =>
        obtain ⟨p, hp_deg, rfl⟩ := hl u (by simp)
        obtain ⟨ps, hps_deg, hps_eq⟩ := ih (fun v hv => hl v (by simp [hv]))
        exact ⟨p :: ps, fun q hq => by
          rcases List.mem_cons.mp hq with rfl | hm; exact hp_deg; exact hps_deg q hm,
          by simp [encodeList_cons, hps_eq]⟩
    have list_choose_nat : ∀ (l : List Word)
        (hl : ∀ u ∈ l, ∃ k : ℕ, u = Decision.encodeNat k),
        ∃ ks : List ℕ, encodeList id l = encodeList Decision.encodeNat ks := by
      intro l hl
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons u us ih =>
        obtain ⟨k, rfl⟩ := hl u (by simp)
        obtain ⟨ks, hks_eq⟩ := ih (fun v hv => hl v (by simp [hv]))
        exact ⟨k :: ks, by simp [encodeList_cons, hks_eq]⟩
    obtain ⟨S, hS_deg, hS_eq⟩ := list_choose_poly S_ws (fun u hu => by
      have hu' := hS_mem u hu; rw [fst_pair, sndWord_pair] at hu'
      exact (isValidIntPolyDegLeWord_iff (D_st + 1) u).mp hu')
    obtain ⟨Q, hQ_deg, hQ_eq⟩ := list_choose_poly Q_ws (fun u hu => by
      have hu' := hQ_mem u hu; rw [fst_pair, sndWord_pair] at hu'
      exact (isValidIntPolyDegLeWord_iff (D_st + 1) u).mp hu')
    obtain ⟨α, hα_eq⟩ := list_choose_nat A_ws (fun u hu => (isValidNatWord_iff_exists u).mp (hA_mem u hu))
    obtain ⟨β, hβ_eq⟩ := list_choose_nat B_ws (fun u hu => (isValidNatWord_iff_exists u).mp (hB_mem u hu))
    obtain ⟨U, hU_deg, rfl⟩ := (isValidIntPolyDegLeWord_iff (D_st + 1) _).mp hU
    obtain ⟨V, hV_deg, rfl⟩ := (isValidIntPolyDegLeWord_iff (D_st + 1) _).mp hV
    obtain ⟨c, rfl⟩ := (isValidNatWord_iff_exists _).mp hc
    obtain ⟨P0, hP0_deg, rfl⟩ := (isValidIntPolyDegLeWord_iff (D_st + 1) _).mp hP0
    obtain ⟨P1, hP1_deg, rfl⟩ := (isValidIntPolyDegLeWord_iff (D_st + 1) _).mp hP1
    obtain ⟨c_div, rfl⟩ := (isValidNatWord_iff_exists _).mp hcd
    refine ⟨⟨m, S, Q, α, β, U, V, c, P0, P1, c_div⟩,
      ⟨hS_deg, hQ_deg, hU_deg, hV_deg, hP0_deg, hP1_deg⟩, ?_⟩
    unfold VerifiersB.encodeSturmData; simp [hS_eq, hQ_eq, hα_eq, hβ_eq]
  · rintro ⟨st, ⟨hS_deg, hQ_deg, hU_deg, hV_deg, hP0_deg, hP1_deg⟩, rfl⟩
    unfold VerifiersB.encodeSturmData
    simp only [isPairChain_zero, isPairChain_pair, VerifiersB.stM, VerifiersB.stS, VerifiersB.stQ,
      VerifiersB.stAlpha, VerifiersB.stBeta, VerifiersB.stU, VerifiersB.stV, VerifiersB.stC,
      VerifiersB.stP0, VerifiersB.stP1, VerifiersB.stCDiv, fst_pair, sndWord_pair]
    refine ⟨by simp only [isPairChain_zero, isPairChain_pair],
      (isValidUnaryWord_iff_exists _).mpr ⟨st.m, rfl⟩, ?_, ?_, ?_, ?_,
      (isValidIntPolyDegLeWord_iff (D_st + 1) _).mpr ⟨st.U, hU_deg, rfl⟩,
      (isValidIntPolyDegLeWord_iff (D_st + 1) _).mpr ⟨st.V, hV_deg, rfl⟩,
      (isValidNatWord_iff_exists _).mpr ⟨st.c, rfl⟩,
      (isValidIntPolyDegLeWord_iff (D_st + 1) _).mpr ⟨st.P_cof0, hP0_deg, rfl⟩,
      (isValidIntPolyDegLeWord_iff (D_st + 1) _).mpr ⟨st.P_cof1, hP1_deg, rfl⟩,
      (isValidNatWord_iff_exists _).mpr ⟨st.c_div, rfl⟩⟩
    · refine (isValidListParamWord_iff (true :: unary D_st) _).mpr
        ⟨st.S.map (Decision.encodeIntPoly (D_st + 1)),
          encodeList_eq_encodeList_id (Decision.encodeIntPoly (D_st + 1)) st.S, fun u hu => ?_⟩
      simp only [List.mem_map] at hu; rcases hu with ⟨p, hp, rfl⟩
      rw [fst_pair, sndWord_pair]
      exact (isValidIntPolyDegLeWord_iff (D_st + 1) _).mpr ⟨p, hS_deg p hp, rfl⟩
    · refine (isValidListParamWord_iff (true :: unary D_st) _).mpr
        ⟨st.Q.map (Decision.encodeIntPoly (D_st + 1)),
          encodeList_eq_encodeList_id (Decision.encodeIntPoly (D_st + 1)) st.Q, fun u hu => ?_⟩
      simp only [List.mem_map] at hu; rcases hu with ⟨q, hq, rfl⟩
      rw [fst_pair, sndWord_pair]
      exact (isValidIntPolyDegLeWord_iff (D_st + 1) _).mpr ⟨q, hQ_deg q hq, rfl⟩
    · refine (isValidListWord_eq_true_iff isValidNatWord _).mpr
        ⟨st.α.map Decision.encodeNat, encodeList_eq_encodeList_id Decision.encodeNat st.α, fun u hu => ?_⟩
      simp only [List.mem_map] at hu; rcases hu with ⟨a, _, rfl⟩
      exact (isValidNatWord_iff_exists _).mpr ⟨a, rfl⟩
    · refine (isValidListWord_eq_true_iff isValidNatWord _).mpr
        ⟨st.β.map Decision.encodeNat, encodeList_eq_encodeList_id Decision.encodeNat st.β, fun u hu => ?_⟩
      simp only [List.mem_map] at hu; rcases hu with ⟨b, _, rfl⟩
      exact (isValidNatWord_iff_exists _).mpr ⟨b, rfl⟩

end FieldValidators

/-! ## Section 6: `Prop68Cert` Subword & Top-Level Validators (`isValidProp68CertWord`) -/

section Prop68CertValidator

private def isValidBezoutTripleWord (wD w : Word) : Word :=
  if isPairChain 2 w &&
     !(isValidIntPolyDegLeWord wD (fst w)).isEmpty &&
     !(isValidIntPolyDegLeWord wD (fst (sndWord w))).isEmpty &&
     !(isValidNatWord (sndWord (sndWord w))).isEmpty
  then [true] else []

private lemma polyTime_isValidBezoutTriple (kit : PolyTimeKit) {fD fw : Word → Word}
    (hD : TMPolyTime fD) (hw : TMPolyTime fw) :
    TMPolyTime (fun x => isValidBezoutTripleWord (fD x) (fw x)) := by
  have c0 := polyTime_isPairChain kit 2 hw
  have c1 := polyTime_isValidIntPolyDegLe kit hD (kit.comp kit.fst hw)
  have c2 := polyTime_isValidIntPolyDegLe kit hD (kit.comp kit.fst (kit.comp kit.snd hw))
  have c3 := polyTime_isValidNat kit (kit.comp kit.snd (kit.comp kit.snd hw))
  have hcond := polyTime_and kit c0 (polyTime_and kit c1 (polyTime_and kit c2 c3))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidBezoutTripleWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private lemma isValidBezoutTripleWord_iff (D : ℕ) (w : Word) :
    (!(isValidBezoutTripleWord (unary D) w).isEmpty) = true ↔
      ∃ (U V : ℤ[X]) (c : ℕ), U.natDegree ≤ D ∧ V.natDegree ≤ D ∧
        w = pair (Decision.encodeIntPoly D U) (pair (Decision.encodeIntPoly D V) (Decision.encodeNat c)) := by
  unfold isValidBezoutTripleWord
  rw [not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, Bool.and_assoc]
  constructor
  · rintro ⟨hp, hU, hV, hc⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wU, r1, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wV, wc, rfl, _⟩
    simp only [fst_pair, sndWord_pair] at hU hV hc
    obtain ⟨U, hUd, rfl⟩ := (isValidIntPolyDegLeWord_iff D _).mp hU
    obtain ⟨V, hVd, rfl⟩ := (isValidIntPolyDegLeWord_iff D _).mp hV
    obtain ⟨c, rfl⟩ := (isValidNatWord_iff_exists _).mp hc
    exact ⟨U, V, c, hUd, hVd, rfl⟩
  · rintro ⟨U, V, c, hUd, hVd, rfl⟩
    simp only [isPairChain_zero, isPairChain_pair, fst_pair, sndWord_pair]
    exact ⟨by simp only [isPairChain_zero, isPairChain_pair],
      (isValidIntPolyDegLeWord_iff D _).mpr ⟨U, hUd, rfl⟩,
      (isValidIntPolyDegLeWord_iff D _).mpr ⟨V, hVd, rfl⟩,
      (isValidNatWord_iff_exists _).mpr ⟨c, rfl⟩⟩

private def isValidSub1Word (wn wr wMax2n2 w2MW w1 : Word) : Word :=
  if isPairChain 9 w1 &&
     !(isValidFinMatParamWord (fun p => isValidBoundedIntWord (fst p) (sndWord p)) w2MW wn wn (fst w1)).isEmpty &&
     !(isValidFinVecParamWord (fun p => isValidBoolWord (sndWord p)) [] wr (fst (sndChain 1 w1))).isEmpty &&
     !(isValidFinMatParamWord (fun p => isValidIntWord (sndWord p)) [] wr wn (fst (sndChain 2 w1))).isEmpty &&
     !(isValidIntPolyDegLeWord wn (fst (sndChain 3 w1))).isEmpty &&
     !(isValidIntPolyDegLeWord wn (fst (sndChain 4 w1))).isEmpty &&
     !(isValidFinVecParamWord (fun p => isValidUnaryLeWord (fst p) (sndWord p)) wMax2n2 wn (fst (sndChain 5 w1))).isEmpty &&
     !(isValidFinVecParamWord (fun p => isValidIntPolyDegLeWord (fst p) (sndWord p)) wn wn (fst (sndChain 6 w1))).isEmpty &&
     !(isValidFinVecParamWord (fun p => isValidIntPolyDegLeWord (fst p) (sndWord p)) wMax2n2 wn (fst (sndChain 7 w1))).isEmpty &&
     !(isValidBezoutTripleWord wn (fst (sndChain 8 w1))).isEmpty &&
     !(isValidFinVecParamWord (fun q => isValidBezoutTripleWord (fst q) (sndWord q)) wMax2n2 wMax2n2 (sndChain 9 w1)).isEmpty
  then [true] else []

private lemma polyTime_isValidSub1 (kit : PolyTimeKit)
    {fn fr fMax2n2 f2MW f1 : Word → Word}
    (hn : TMPolyTime fn) (hr : TMPolyTime fr) (hMax2n2 : TMPolyTime fMax2n2)
    (h2MW : TMPolyTime f2MW) (h1 : TMPolyTime f1) :
    TMPolyTime (fun x => isValidSub1Word (fn x) (fr x) (fMax2n2 x) (f2MW x) (f1 x)) := by
  have c0 := polyTime_isPairChain kit 9 h1
  have c1 := polyTime_isValidFinMatParam kit (polyTime_isValidBoundedInt kit kit.fst kit.snd) h2MW hn hn (kit.comp kit.fst h1)
  have c2 := polyTime_isValidFinVecParam kit (polyTime_isValidBool kit kit.snd) (kit.const []) hr (kit.comp kit.fst (polyTime_sndChain kit 1 h1))
  have c3 := polyTime_isValidFinMatParam kit (polyTime_isValidInt kit kit.snd) (kit.const []) hr hn (kit.comp kit.fst (polyTime_sndChain kit 2 h1))
  have c4 := polyTime_isValidIntPolyDegLe kit hn (kit.comp kit.fst (polyTime_sndChain kit 3 h1))
  have c5 := polyTime_isValidIntPolyDegLe kit hn (kit.comp kit.fst (polyTime_sndChain kit 4 h1))
  have c6 := polyTime_isValidFinVecParam kit (polyTime_isValidUnaryLe kit kit.fst kit.snd) hMax2n2 hn (kit.comp kit.fst (polyTime_sndChain kit 5 h1))
  have c7 := polyTime_isValidFinVecParam kit (polyTime_isValidIntPolyDegLe kit kit.fst kit.snd) hn hn (kit.comp kit.fst (polyTime_sndChain kit 6 h1))
  have c8 := polyTime_isValidFinVecParam kit (polyTime_isValidIntPolyDegLe kit kit.fst kit.snd) hMax2n2 hn (kit.comp kit.fst (polyTime_sndChain kit 7 h1))
  have c9 := polyTime_isValidBezoutTriple kit hn (kit.comp kit.fst (polyTime_sndChain kit 8 h1))
  have c10 := polyTime_isValidFinVecParam kit (polyTime_isValidBezoutTriple kit kit.fst kit.snd) hMax2n2 hMax2n2 (polyTime_sndChain kit 9 h1)
  have hcond := polyTime_and kit c0 (polyTime_and kit c1 (polyTime_and kit c2 (polyTime_and kit c3
    (polyTime_and kit c4 (polyTime_and kit c5 (polyTime_and kit c6 (polyTime_and kit c7
      (polyTime_and kit c8 (polyTime_and kit c9 c10)))))))))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidSub1Word
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private def isValidSub2Word (wn w2 : Word) : Word :=
  if isPairChain 5 w2 &&
     !(isValidUnaryLeWord wn (fst w2)).isEmpty &&
     !(isValidUnaryLeWord wn (fst (sndChain 1 w2))).isEmpty &&
     !(isValidUnaryLeWord wn (fst (sndChain 2 w2))).isEmpty &&
     !(isValidFinMatParamWord (fun p => isValidIntWord (sndWord p)) [] wn wn (fst (sndChain 3 w2))).isEmpty &&
     !(isValidFinMatParamWord (fun p => isValidIntWord (sndWord p)) [] wn wn (fst (sndChain 4 w2))).isEmpty &&
     !(isValidNatWord (sndChain 5 w2)).isEmpty
  then [true] else []

private lemma polyTime_isValidSub2 (kit : PolyTimeKit) {fn f2 : Word → Word}
    (hn : TMPolyTime fn) (h2 : TMPolyTime f2) :
    TMPolyTime (fun x => isValidSub2Word (fn x) (f2 x)) := by
  have c0 := polyTime_isPairChain kit 5 h2
  have c1 := polyTime_isValidUnaryLe kit hn (kit.comp kit.fst h2)
  have c2 := polyTime_isValidUnaryLe kit hn (kit.comp kit.fst (polyTime_sndChain kit 1 h2))
  have c3 := polyTime_isValidUnaryLe kit hn (kit.comp kit.fst (polyTime_sndChain kit 2 h2))
  have c4 := polyTime_isValidFinMatParam kit (polyTime_isValidInt kit kit.snd) (kit.const []) hn hn (kit.comp kit.fst (polyTime_sndChain kit 3 h2))
  have c5 := polyTime_isValidFinMatParam kit (polyTime_isValidInt kit kit.snd) (kit.const []) hn hn (kit.comp kit.fst (polyTime_sndChain kit 4 h2))
  have c6 := polyTime_isValidNat kit (polyTime_sndChain kit 5 h2)
  have hcond := polyTime_and kit c0 (polyTime_and kit c1 (polyTime_and kit c2
    (polyTime_and kit c3 (polyTime_and kit c4 (polyTime_and kit c5 c6)))))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidSub2Word
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private def isValidSub3ElemWord (q : Word) : Word :=
  let wn := fst3 (fst q)
  let wDmax := snd3 (fst q)
  let wDst := thd3 (fst q)
  let el := sndWord q
  if isPairChain 8 el &&
     !(isValidIntPolyDegLeWord wn (fst el)).isEmpty &&
     !(isValidIntPolyDegLeWord wn (fst (sndChain 1 el))).isEmpty &&
     !(isValidRatWord (fst (sndChain 2 el))).isEmpty &&
     !(isValidRatWord (fst (sndChain 3 el))).isEmpty &&
     !(isValidSturmDataShapeWord wDst (fst (sndChain 4 el))).isEmpty &&
     !(isValidFinVecParamWord (fun p => isValidIntPolyDegLeWord (fst p) (sndWord p)) wDmax wn (fst (sndChain 5 el))).isEmpty &&
     !(isValidIntPolyDegLeWord wDmax (fst (sndChain 6 el))).isEmpty &&
     !(isValidSturmDataShapeWord wDst (fst (sndChain 7 el))).isEmpty &&
     !(isValidFinVecParamWord (fun p => isValidIntPolyDegLeWord (fst p) (sndWord p)) wDmax wn (sndChain 8 el)).isEmpty
  then [true] else []

private lemma polyTime_isValidSub3Elem (kit : PolyTimeKit) : TMPolyTime isValidSub3ElemWord := by
  have wn := polyTime_fst3 kit kit.fst
  have wDmax := polyTime_snd3 kit kit.fst
  have wDst := polyTime_thd3 kit kit.fst
  have el := kit.snd
  have c0 := polyTime_isPairChain kit 8 el
  have c1 := polyTime_isValidIntPolyDegLe kit wn (kit.comp kit.fst el)
  have c2 := polyTime_isValidIntPolyDegLe kit wn (kit.comp kit.fst (polyTime_sndChain kit 1 el))
  have c3 := polyTime_isValidRat kit (kit.comp kit.fst (polyTime_sndChain kit 2 el))
  have c4 := polyTime_isValidRat kit (kit.comp kit.fst (polyTime_sndChain kit 3 el))
  have c5 := polyTime_isValidSturmDataShape kit wDst (kit.comp kit.fst (polyTime_sndChain kit 4 el))
  have c6 := polyTime_isValidFinVecParam kit (polyTime_isValidIntPolyDegLe kit kit.fst kit.snd) wDmax wn (kit.comp kit.fst (polyTime_sndChain kit 5 el))
  have c7 := polyTime_isValidIntPolyDegLe kit wDmax (kit.comp kit.fst (polyTime_sndChain kit 6 el))
  have c8 := polyTime_isValidSturmDataShape kit wDst (kit.comp kit.fst (polyTime_sndChain kit 7 el))
  have c9 := polyTime_isValidFinVecParam kit (polyTime_isValidIntPolyDegLe kit kit.fst kit.snd) wDmax wn (polyTime_sndChain kit 8 el)
  have hcond := polyTime_and kit c0 (polyTime_and kit c1 (polyTime_and kit c2 (polyTime_and kit c3
    (polyTime_and kit c4 (polyTime_and kit c5 (polyTime_and kit c6 (polyTime_and kit c7 (polyTime_and kit c8 c9))))))))
  refine tmpoly_congr (fun q => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidSub3ElemWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private def isValidSub3Word (wn wDmax wDst w3 : Word) : Word :=
  if isPairChain 1 w3 &&
     !(isValidUnaryLeWord wn (fst w3)).isEmpty &&
     !(isValidFinVecParamWord isValidSub3ElemWord (pair3 wn wDmax wDst) wn (sndWord w3)).isEmpty
  then [true] else []

private lemma polyTime_isValidSub3 (kit : PolyTimeKit) {fn fDmax fDst f3 : Word → Word}
    (hn : TMPolyTime fn) (hDmax : TMPolyTime fDmax) (hDst : TMPolyTime fDst) (h3 : TMPolyTime f3) :
    TMPolyTime (fun x => isValidSub3Word (fn x) (fDmax x) (fDst x) (f3 x)) := by
  have c0 := polyTime_isPairChain kit 1 h3
  have c1 := polyTime_isValidUnaryLe kit hn (kit.comp kit.fst h3)
  have c2 := polyTime_isValidFinVecParam kit (polyTime_isValidSub3Elem kit)
    (polyTime_pair3 kit hn hDmax hDst) hn (kit.comp kit.snd h3)
  have hcond := polyTime_and kit c0 (polyTime_and kit c1 c2)
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidSub3Word
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private def isValidSub4ElemWord (q : Word) : Word :=
  let wn := fst4 (fst q)
  let wN2 := snd4 (fst q)
  let wDmax := thd4 (fst q)
  let wDst := fth4 (fst q)
  let el := sndWord q
  if isPairChain 16 el &&
     !(isValidBoolWord (fst el)).isEmpty &&
     !(isValidUnaryLtWord wn (fst (sndChain 1 el))).isEmpty &&
     !(isValidUnaryLtWord wn (fst (sndChain 2 el))).isEmpty &&
     !(isValidIntPolyDegLeWord wn (fst (sndChain 3 el))).isEmpty &&
     !(isValidIntPolyDegLeWord wn (fst (sndChain 4 el))).isEmpty &&
     !(isValidIntPolyDegLeWord wn (fst (sndChain 5 el))).isEmpty &&
     !(isValidIntPolyDegLeWord wDmax (fst (sndChain 6 el))).isEmpty &&
     !(isValidIntPolyDegLeWord wn (fst (sndChain 7 el))).isEmpty &&
     !(isValidIntPolyDegLeWord wn (fst (sndChain 8 el))).isEmpty &&
     !(isValidNatWord (fst (sndChain 9 el))).isEmpty &&
     !(isValidIntPolyDegLeWord wN2 (fst (sndChain 10 el))).isEmpty &&
     !(isValidIntPolyDegLeWord wN2 (fst (sndChain 11 el))).isEmpty &&
     !(isValidSturmDataShapeWord wDst (fst (sndChain 12 el))).isEmpty &&
     !(isValidSturmDataShapeWord wDst (fst (sndChain 13 el))).isEmpty &&
     !(isValidSturmDataShapeWord wDst (fst (sndChain 14 el))).isEmpty &&
     !(isValidSturmDataShapeWord wDst (fst (sndChain 15 el))).isEmpty &&
     !(isValidSturmDataShapeWord wDst (sndChain 16 el)).isEmpty
  then [true] else []

private lemma polyTime_isValidSub4Elem (kit : PolyTimeKit) : TMPolyTime isValidSub4ElemWord := by
  have wn := polyTime_fst4 kit kit.fst
  have wN2 := polyTime_snd4 kit kit.fst
  have wDmax := polyTime_thd4 kit kit.fst
  have wDst := polyTime_fth4 kit kit.fst
  have el := kit.snd
  have c0 := polyTime_isPairChain kit 16 el
  have c1 := polyTime_isValidBool kit (kit.comp kit.fst el)
  have c2 := polyTime_isValidUnaryLt kit wn (kit.comp kit.fst (polyTime_sndChain kit 1 el))
  have c3 := polyTime_isValidUnaryLt kit wn (kit.comp kit.fst (polyTime_sndChain kit 2 el))
  have c4 := polyTime_isValidIntPolyDegLe kit wn (kit.comp kit.fst (polyTime_sndChain kit 3 el))
  have c5 := polyTime_isValidIntPolyDegLe kit wn (kit.comp kit.fst (polyTime_sndChain kit 4 el))
  have c6 := polyTime_isValidIntPolyDegLe kit wn (kit.comp kit.fst (polyTime_sndChain kit 5 el))
  have c7 := polyTime_isValidIntPolyDegLe kit wDmax (kit.comp kit.fst (polyTime_sndChain kit 6 el))
  have c8 := polyTime_isValidIntPolyDegLe kit wn (kit.comp kit.fst (polyTime_sndChain kit 7 el))
  have c9 := polyTime_isValidIntPolyDegLe kit wn (kit.comp kit.fst (polyTime_sndChain kit 8 el))
  have c10 := polyTime_isValidNat kit (kit.comp kit.fst (polyTime_sndChain kit 9 el))
  have c11 := polyTime_isValidIntPolyDegLe kit wN2 (kit.comp kit.fst (polyTime_sndChain kit 10 el))
  have c12 := polyTime_isValidIntPolyDegLe kit wN2 (kit.comp kit.fst (polyTime_sndChain kit 11 el))
  have c13 := polyTime_isValidSturmDataShape kit wDst (kit.comp kit.fst (polyTime_sndChain kit 12 el))
  have c14 := polyTime_isValidSturmDataShape kit wDst (kit.comp kit.fst (polyTime_sndChain kit 13 el))
  have c15 := polyTime_isValidSturmDataShape kit wDst (kit.comp kit.fst (polyTime_sndChain kit 14 el))
  have c16 := polyTime_isValidSturmDataShape kit wDst (kit.comp kit.fst (polyTime_sndChain kit 15 el))
  have c17 := polyTime_isValidSturmDataShape kit wDst (polyTime_sndChain kit 16 el)
  have g1 := polyTime_and kit c0 (polyTime_and kit c1 (polyTime_and kit c2 (polyTime_and kit c3 (polyTime_and kit c4 c5))))
  have g2 := polyTime_and kit c6 (polyTime_and kit c7 (polyTime_and kit c8 (polyTime_and kit c9 (polyTime_and kit c10 c11))))
  have g3 := polyTime_and kit c12 (polyTime_and kit c13 (polyTime_and kit c14 (polyTime_and kit c15 (polyTime_and kit c16 c17))))
  have hcond := polyTime_and kit g1 (polyTime_and kit g2 g3)
  refine tmpoly_congr (fun q => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidSub4ElemWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private def isValidSub4Word (wn wr wN2 wDmax wDst w4 : Word) : Word :=
  isValidFinVecParamWord isValidSub4ElemWord (pair4 wn wN2 wDmax wDst) wr w4

private def isValidSub5Word (wn wr w5 : Word) : Word :=
  if isPairChain 2 w5 &&
     !(isValidFinMatParamWord (fun p => isValidIntWord (sndWord p)) [] wn wr (fst w5)).isEmpty &&
     !(isValidNatWord (fst (sndChain 1 w5))).isEmpty &&
     !(isValidFinVecParamWord (fun p => isValidIntWord (sndWord p)) [] wn (sndChain 2 w5)).isEmpty
  then [true] else []

private lemma polyTime_isValidSub5 (kit : PolyTimeKit) {fn fr f5 : Word → Word}
    (hn : TMPolyTime fn) (hr : TMPolyTime fr) (h5 : TMPolyTime f5) :
    TMPolyTime (fun x => isValidSub5Word (fn x) (fr x) (f5 x)) := by
  have c0 := polyTime_isPairChain kit 2 h5
  have c1 := polyTime_isValidFinMatParam kit (polyTime_isValidInt kit kit.snd) (kit.const []) hn hr (kit.comp kit.fst h5)
  have c2 := polyTime_isValidNat kit (kit.comp kit.fst (polyTime_sndChain kit 1 h5))
  have c3 := polyTime_isValidFinVecParam kit (polyTime_isValidInt kit kit.snd) (kit.const []) hn (polyTime_sndChain kit 2 h5)
  have hcond := polyTime_and kit c0 (polyTime_and kit c1 (polyTime_and kit c2 c3))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidSub5Word
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-- Polynomial-time syntactic + degree-shape + `M_mat` width validator for `encodeProp68CertWord`. -/
def isValidProp68CertWord (wp wCert : Word) : Word :=
  let wn := fst3 wp
  let wr := snd3 wp
  let wN2 := unaryMulWord wn wn
  let w2N2 := wN2 ++ wN2
  let wMax2n2 := if w2N2.isEmpty then [true] else w2N2
  let wDmax := unary (VerifiersB.certDegMaxPoly.eval wp.length)
  let wDst := p65SturmDegWord wn wDmax
  let w2MW := twoPowNatWord (unary (matrixWidthPoly.eval wp.length))
  if isPairChain 4 wCert &&
     !(isValidSub1Word wn wr wMax2n2 w2MW (fst wCert)).isEmpty &&
     !(isValidSub2Word wn (fst (sndChain 1 wCert))).isEmpty &&
     !(isValidSub3Word wn wDmax wDst (fst (sndChain 2 wCert))).isEmpty &&
     !(isValidSub4Word wn wr wN2 wDmax wDst (fst (sndChain 3 wCert))).isEmpty &&
     !(isValidSub5Word wn wr (sndChain 4 wCert)).isEmpty
  then [true] else []

theorem polyTime_isValidProp68Cert (kit : PolyTimeKit) {fp fCert : Word → Word}
    (hp : TMPolyTime fp) (hCert : TMPolyTime fCert) :
    TMPolyTime (fun x => isValidProp68CertWord (fp x) (fCert x)) := by
  have hwn := polyTime_fst3 kit hp
  have hwr := polyTime_snd3 kit hp
  have hwN2 := polyTime_unaryMul kit hwn hwn
  have hw2N2 := kit.append hwN2 hwN2
  have hwMax2n2 : TMPolyTime (fun x => if (unaryMulWord (fst3 (fp x)) (fst3 (fp x)) ++
      unaryMulWord (fst3 (fp x)) (fst3 (fp x))).isEmpty then [true] else
      unaryMulWord (fst3 (fp x)) (fst3 (fp x)) ++ unaryMulWord (fst3 (fp x)) (fst3 (fp x))) := by
    refine tmpoly_congr (fun x => ?_) (kit.ite (kit.comp kit.isEmpty hw2N2) (kit.const [true]) hw2N2)
    simp only [not_isEmpty_ite_bool]
  have hwDmax := polyTime_unaryPolyEval_comp kit VerifiersB.certDegMaxPoly hp
  have hwDst := polyTime_p65SturmDeg kit hwn hwDmax
  have hw2MW := polyTime_twoPowNat kit (polyTime_unaryPolyEval_comp kit matrixWidthPoly hp)
  have c0 := polyTime_isPairChain kit 4 hCert
  have c1 := polyTime_isValidSub1 kit hwn hwr hwMax2n2 hw2MW (kit.comp kit.fst hCert)
  have c2 := polyTime_isValidSub2 kit hwn (kit.comp kit.fst (polyTime_sndChain kit 1 hCert))
  have c3 := polyTime_isValidSub3 kit hwn hwDmax hwDst (kit.comp kit.fst (polyTime_sndChain kit 2 hCert))
  have c4 := polyTime_isValidFinVecParam kit (polyTime_isValidSub4Elem kit)
    (polyTime_pair4 kit hwn hwN2 hwDmax hwDst) hwr (kit.comp kit.fst (polyTime_sndChain kit 3 hCert))
  have c5 := polyTime_isValidSub5 kit hwn hwr (polyTime_sndChain kit 4 hCert)
  have hcond := polyTime_and kit c0 (polyTime_and kit c1 (polyTime_and kit c2
    (polyTime_and kit c3 (polyTime_and kit c4 c5))))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold isValidProp68CertWord isValidSub4Word
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-! ### Exact Equivalence Proofs for `isValidSub1Word .. isValidSub5Word` & `isValidProp68CertWord` -/

private lemma unary_params_eq {n r : ℕ} (P : Rows n r) :
    let wp := Decision.encodePackedRows ⟨n, r, P⟩
    fst3 wp = unary n ∧ snd3 wp = unary r ∧
    unaryMulWord (unary n) (unary n) = unary (n * n) ∧
    (if (unary (n * n) ++ unary (n * n)).isEmpty then [true] else unary (n * n) ++ unary (n * n)) =
      unary (max 1 (2 * n ^ 2)) := by
  refine ⟨by simp [Decision.encodePackedRows], by simp [Decision.encodePackedRows],
    unaryMulWord_unary n n, ?_⟩
  have h2n2 : unary (n * n) ++ unary (n * n) = unary (2 * n ^ 2) := by
    simp only [unary, ← List.replicate_add]
    congr 1; ring
  rw [h2n2]
  rcases Nat.eq_zero_or_pos (2 * n ^ 2) with hz | hpos
  · rw [hz]; simp [unary]
  · have hne : (unary (2 * n ^ 2)).isEmpty = false := by
      cases h : 2 * n ^ 2 with
      | zero => omega
      | succ k => simp [unary]
    rw [hne, if_neg Bool.false_ne_true, max_eq_right (by omega)]

private lemma isValidSub1Word_iff (n r MW : ℕ) (w1 : Word) :
    (!(isValidSub1Word (unary n) (unary r) (unary (max 1 (2 * n ^ 2))) (encodeNat (2 ^ MW)) w1).isEmpty) = true ↔
      ∃ (M_mat : Matrix (Fin n) (Fin n) ℤ) (tightMask : Fin r → Bool) (v_loose : Fin r → Fin n → ℤ)
        (Φ_A Φ_F : ℤ[X]) (cycDegs : Fin n → ℕ) (cycFacs cycQuots : Fin n → ℤ[X])
        (U_AF V_AF : ℤ[X]) (c_AF : ℕ)
        (U_cyc V_cyc : Fin (max 1 (2 * n ^ 2)) → ℤ[X]) (c_cyc : Fin (max 1 (2 * n ^ 2)) → ℕ),
        (∀ i j, (M_mat i j).natAbs ≤ 2 ^ MW) ∧
        Φ_A.natDegree ≤ n ∧ Φ_F.natDegree ≤ n ∧
        (∀ i, cycDegs i ≤ max 1 (2 * n ^ 2)) ∧
        (∀ i, (cycFacs i).natDegree ≤ n) ∧
        (∀ i, (cycQuots i).natDegree ≤ max 1 (2 * n ^ 2)) ∧
        U_AF.natDegree ≤ n ∧ V_AF.natDegree ≤ n ∧
        (∀ m_i, (U_cyc m_i).natDegree ≤ max 1 (2 * n ^ 2)) ∧
        (∀ m_i, (V_cyc m_i).natDegree ≤ max 1 (2 * n ^ 2)) ∧
        w1 = pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt M_mat)
          (pair (AlgebraicOrbits.encodeFinVec Arith.boolWord tightMask)
            (pair (AlgebraicOrbits.encodeFinVec (AlgebraicOrbits.encodeFinVec Decision.encodeInt) v_loose)
              (pair (Decision.encodeIntPoly n Φ_A)
                (pair (Decision.encodeIntPoly n Φ_F)
                  (pair (AlgebraicOrbits.encodeFinVec unary cycDegs)
                    (pair (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly n) cycFacs)
                      (pair (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly (max 1 (2 * n ^ 2))) cycQuots)
                        (pair (pair (Decision.encodeIntPoly n U_AF) (pair (Decision.encodeIntPoly n V_AF) (Decision.encodeNat c_AF)))
                          (AlgebraicOrbits.encodeFinVec (fun m_i : Fin (max 1 (2 * n ^ 2)) =>
                            pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (U_cyc m_i))
                              (pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (V_cyc m_i)) (Decision.encodeNat (c_cyc m_i))))
                            (fun m_i => m_i)))))))))) := by
  have hBInt := isValidFinMatParamWord_decode (P := fun z : ℤ => z.natAbs ≤ 2 ^ MW)
    (encodeNat (2 ^ MW)) n n (enc := Decision.encodeInt)
    (validElem := fun p => isValidBoundedIntWord (fst p) (sndWord p))
  have hBool := isValidFinVecParamWord_decode (P := fun _ : Bool => True) [] r (enc := Arith.boolWord)
    (validElem := fun p => isValidBoolWord (sndWord p))
  have hIntM := isValidFinMatParamWord_decode (P := fun _ : ℤ => True) [] r n (enc := Decision.encodeInt)
    (validElem := fun p => isValidIntWord (sndWord p))
  have hULe := isValidFinVecParamWord_decode (P := fun k : ℕ => k ≤ max 1 (2 * n ^ 2))
    (unary (max 1 (2 * n ^ 2))) n (enc := unary)
    (validElem := fun p => isValidUnaryLeWord (fst p) (sndWord p))
  have hPolN := isValidFinVecParamWord_decode (P := fun p : ℤ[X] => p.natDegree ≤ n) (unary n) n
    (enc := Decision.encodeIntPoly n) (validElem := fun p => isValidIntPolyDegLeWord (fst p) (sndWord p))
  have hPolM := isValidFinVecParamWord_decode (P := fun p : ℤ[X] => p.natDegree ≤ max 1 (2 * n ^ 2))
    (unary (max 1 (2 * n ^ 2))) n (enc := Decision.encodeIntPoly (max 1 (2 * n ^ 2)))
    (validElem := fun p => isValidIntPolyDegLeWord (fst p) (sndWord p))
  have hBezV := isValidFinVecParamWord_decode
    (P := fun t : ℤ[X] × ℤ[X] × ℕ => t.1.natDegree ≤ max 1 (2 * n ^ 2) ∧ t.2.1.natDegree ≤ max 1 (2 * n ^ 2))
    (unary (max 1 (2 * n ^ 2))) (max 1 (2 * n ^ 2))
    (enc := fun t => pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) t.1)
      (pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) t.2.1) (Decision.encodeNat t.2.2)))
    (validElem := fun q => isValidBezoutTripleWord (fst q) (sndWord q))
  unfold isValidSub1Word
  rw [not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, Bool.and_assoc]
  constructor
  · rintro ⟨hp, hM, hMask, hv, hΦA, hΦF, hcD, hcF, hcQ, hAF, hCyc⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wM, r1, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wMask, r2, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wv, r3, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wΦA, r4, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wΦF, r5, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wcD, r6, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wcF, r7, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wcQ, r8, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wAF, wCyc, rfl, _⟩
    simp only [sndChain, fst_pair, sndWord_pair] at hM hMask hv hΦA hΦF hcD hcF hcQ hAF hCyc
    obtain ⟨M_mat, hM_bd, hwM⟩ := (hBInt _ (fun u => by simp only [fst_pair, sndWord_pair]; exact isValidBoundedIntWord_iff _ u)).mp hM
    obtain ⟨tightMask, _, hwMask⟩ := (hBool _ (fun u => by simp only [sndWord_pair, exists_and_left, true_and]; exact isValidBoolWord_iff u)).mp hMask
    obtain ⟨v_loose, _, hwv⟩ := (hIntM _ (fun u => by simp only [sndWord_pair, exists_and_left, true_and]; exact isValidIntWord_iff_exists u)).mp hv
    obtain ⟨Φ_A, hΦA_d, hwΦA⟩ := (isValidIntPolyDegLeWord_iff n _).mp hΦA
    obtain ⟨Φ_F, hΦF_d, hwΦF⟩ := (isValidIntPolyDegLeWord_iff n _).mp hΦF
    obtain ⟨cycDegs, hcycDegs_d, hwcD⟩ := (hULe _ (fun u => by simp only [fst_pair, sndWord_pair]; exact isValidUnaryLeWord_iff _ u)).mp hcD
    obtain ⟨cycFacs, hcycFacs_d, hwcF⟩ := (hPolN _ (fun u => by simp only [fst_pair, sndWord_pair]; exact isValidIntPolyDegLeWord_iff _ u)).mp hcF
    obtain ⟨cycQuots, hcycQuots_d, hwcQ⟩ := (hPolM _ (fun u => by simp only [fst_pair, sndWord_pair]; exact isValidIntPolyDegLeWord_iff _ u)).mp hcQ
    obtain ⟨U_AF, V_AF, c_AF, hUAF_d, hVAF_d, hwAF⟩ := (isValidBezoutTripleWord_iff n _).mp hAF
    obtain ⟨cycT, hcycT_d, hwCyc⟩ := (hBezV _ (fun u => by
      simp only [fst_pair, sndWord_pair]; rw [isValidBezoutTripleWord_iff]
      exact ⟨fun ⟨U, V, c, h1, h2, h3⟩ => ⟨(U, V, c), ⟨h1, h2⟩, h3⟩,
        fun ⟨⟨U, V, c⟩, ⟨h1, h2⟩, h3⟩ => ⟨U, V, c, h1, h2, h3⟩⟩)).mp hCyc
    refine ⟨M_mat, tightMask, v_loose, Φ_A, Φ_F, cycDegs, cycFacs, cycQuots,
      U_AF, V_AF, c_AF, fun m_i => (cycT m_i).1, fun m_i => (cycT m_i).2.1, fun m_i => (cycT m_i).2.2,
      hM_bd, hΦA_d, hΦF_d, hcycDegs_d, hcycFacs_d, hcycQuots_d, hUAF_d, hVAF_d,
      fun m_i => (hcycT_d m_i).1, fun m_i => (hcycT_d m_i).2, ?_⟩
    rw [hwM, hwMask, hwv, encodeFinVec_encodeFinVec_eq_encodeFinMatrix, hwΦA, hwΦF, hwcD, hwcF, hwcQ, hwAF, hwCyc]
    simp only [encodeFinVec_comp_eq _ _ _ (fun m_i : Fin (max 1 (2 * n ^ 2)) => m_i) (fun _ => rfl)]
  · rintro ⟨M_mat, tightMask, v_loose, Φ_A, Φ_F, cycDegs, cycFacs, cycQuots,
      U_AF, V_AF, c_AF, U_cyc, V_cyc, c_cyc, hM_bd, hΦA_d, hΦF_d, hcycDegs_d, hcycFacs_d, hcycQuots_d,
      hUAF_d, hVAF_d, hUcyc_d, hVcyc_d, rfl⟩
    simp only [isPairChain_zero, isPairChain_pair, sndChain, fst_pair, sndWord_pair]
    refine ⟨by simp only [isPairChain_zero, isPairChain_pair], ?_, ?_, ?_,
      (isValidIntPolyDegLeWord_iff n _).mpr ⟨Φ_A, hΦA_d, rfl⟩,
      (isValidIntPolyDegLeWord_iff n _).mpr ⟨Φ_F, hΦF_d, rfl⟩, ?_, ?_, ?_,
      (isValidBezoutTripleWord_iff n _).mpr ⟨U_AF, V_AF, c_AF, hUAF_d, hVAF_d, rfl⟩, ?_⟩
    · exact (hBInt _ (fun u => by simp only [fst_pair, sndWord_pair]; exact isValidBoundedIntWord_iff _ u)).mpr ⟨M_mat, hM_bd, rfl⟩
    · exact (hBool _ (fun u => by simp only [sndWord_pair, exists_and_left, true_and]; exact isValidBoolWord_iff u)).mpr ⟨tightMask, fun _ => trivial, rfl⟩
    · rw [encodeFinVec_encodeFinVec_eq_encodeFinMatrix]
      exact (hIntM _ (fun u => by simp only [sndWord_pair, exists_and_left, true_and]; exact isValidIntWord_iff_exists u)).mpr ⟨v_loose, fun _ _ => trivial, rfl⟩
    · exact (hULe _ (fun u => by simp only [fst_pair, sndWord_pair]; exact isValidUnaryLeWord_iff _ u)).mpr ⟨cycDegs, hcycDegs_d, rfl⟩
    · exact (hPolN _ (fun u => by simp only [fst_pair, sndWord_pair]; exact isValidIntPolyDegLeWord_iff _ u)).mpr ⟨cycFacs, hcycFacs_d, rfl⟩
    · exact (hPolM _ (fun u => by simp only [fst_pair, sndWord_pair]; exact isValidIntPolyDegLeWord_iff _ u)).mpr ⟨cycQuots, hcycQuots_d, rfl⟩
    · exact (hBezV _ (fun u => by
        simp only [fst_pair, sndWord_pair]; rw [isValidBezoutTripleWord_iff]
        exact ⟨fun ⟨U, V, c, h1, h2, h3⟩ => ⟨(U, V, c), ⟨h1, h2⟩, h3⟩,
          fun ⟨⟨U, V, c⟩, ⟨h1, h2⟩, h3⟩ => ⟨U, V, c, h1, h2, h3⟩⟩)).mpr
        ⟨fun m_i => (U_cyc m_i, V_cyc m_i, c_cyc m_i), fun m_i => ⟨hUcyc_d m_i, hVcyc_d m_i⟩,
          encodeFinVec_comp_eq _ _ _ _ (fun _ => rfl)⟩

private lemma isValidSub2Word_iff (n : ℕ) (w2 : Word) :
    (!(isValidSub2Word (unary n) w2).isEmpty) = true ↔
      ∃ (d_A d_V k_F : ℕ) (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ),
        d_A ≤ n ∧ d_V ≤ n ∧ k_F ≤ n ∧
        w2 = pair (unary d_A) (pair (unary d_V) (pair (unary k_F)
          (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C_bas)
            (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C_inv) (Decision.encodeNat c_C))))) := by
  have hIntM := isValidFinMatParamWord_decode (P := fun _ : ℤ => True) [] n n (enc := Decision.encodeInt)
    (validElem := fun p => isValidIntWord (sndWord p))
  unfold isValidSub2Word
  rw [not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, Bool.and_assoc]
  constructor
  · rintro ⟨hp, hdA, hdV, hkF, hCbas, hCinv, hcC⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wdA, r1, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wdV, r2, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wkF, r3, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wBas, r4, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wInv, wcC, rfl, _⟩
    simp only [sndChain, fst_pair, sndWord_pair] at hdA hdV hkF hCbas hCinv hcC
    obtain ⟨d_A, hdA_le, rfl⟩ := (isValidUnaryLeWord_iff n _).mp hdA
    obtain ⟨d_V, hdV_le, rfl⟩ := (isValidUnaryLeWord_iff n _).mp hdV
    obtain ⟨k_F, hkF_le, rfl⟩ := (isValidUnaryLeWord_iff n _).mp hkF
    obtain ⟨C_bas, _, rfl⟩ := (hIntM _ (fun u => by simp only [sndWord_pair, exists_and_left, true_and]; exact isValidIntWord_iff_exists u)).mp hCbas
    obtain ⟨C_inv, _, rfl⟩ := (hIntM _ (fun u => by simp only [sndWord_pair, exists_and_left, true_and]; exact isValidIntWord_iff_exists u)).mp hCinv
    obtain ⟨c_C, rfl⟩ := (isValidNatWord_iff_exists _).mp hcC
    exact ⟨d_A, d_V, k_F, C_bas, C_inv, c_C, hdA_le, hdV_le, hkF_le, rfl⟩
  · rintro ⟨d_A, d_V, k_F, C_bas, C_inv, c_C, hdA_le, hdV_le, hkF_le, rfl⟩
    simp only [isPairChain_zero, isPairChain_pair, sndChain, fst_pair, sndWord_pair]
    exact ⟨by simp only [isPairChain_zero, isPairChain_pair],
      (isValidUnaryLeWord_iff n _).mpr ⟨d_A, hdA_le, rfl⟩,
      (isValidUnaryLeWord_iff n _).mpr ⟨d_V, hdV_le, rfl⟩,
      (isValidUnaryLeWord_iff n _).mpr ⟨k_F, hkF_le, rfl⟩,
      (hIntM _ (fun u => by simp only [sndWord_pair, exists_and_left, true_and]; exact isValidIntWord_iff_exists u)).mpr ⟨C_bas, fun _ _ => trivial, rfl⟩,
      (hIntM _ (fun u => by simp only [sndWord_pair, exists_and_left, true_and]; exact isValidIntWord_iff_exists u)).mpr ⟨C_inv, fun _ _ => trivial, rfl⟩,
      (isValidNatWord_iff_exists _).mpr ⟨c_C, rfl⟩⟩

private lemma isValidSub3ElemWord_iff (n D_max D_st : ℕ) (el : Word) :
    (!(isValidSub3ElemWord (pair (pair3 (unary n) (unary D_max) (unary D_st)) el)).isEmpty) = true ↔
      ∃ (rp rq : ℤ[X]) (ra rb : ℚ) (rW : VerifiersB.SturmData)
        (rw_poly : Fin n → ℤ[X]) (rd_poly : ℤ[X]) (rd_W : VerifiersB.SturmData)
        (req_quots : Fin n → ℤ[X]),
        rp.natDegree ≤ n ∧ rq.natDegree ≤ n ∧ SturmDegShape D_st rW ∧
        (∀ l, (rw_poly l).natDegree ≤ D_max) ∧ rd_poly.natDegree ≤ D_max ∧
        SturmDegShape D_st rd_W ∧ (∀ i, (req_quots i).natDegree ≤ D_max) ∧
        el = pair (Decision.encodeIntPoly n rp) (pair (Decision.encodeIntPoly n rq)
          (pair (Decision.encodeRat ra) (pair (Decision.encodeRat rb)
            (pair (VerifiersB.encodeSturmData D_st rW)
              (pair (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) rw_poly)
                (pair (Decision.encodeIntPoly D_max rd_poly)
                  (pair (VerifiersB.encodeSturmData D_st rd_W)
                    (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) req_quots)))))))) := by
  have hPolV := isValidFinVecParamWord_decode (P := fun p : ℤ[X] => p.natDegree ≤ D_max)
    (unary D_max) n (enc := Decision.encodeIntPoly D_max)
    (validElem := fun p => isValidIntPolyDegLeWord (fst p) (sndWord p))
  unfold isValidSub3ElemWord
  dsimp only
  simp only [fst_pair, sndWord_pair, fst3_pair3, snd3_pair3, thd3_pair3]
  rw [not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, Bool.and_assoc]
  constructor
  · rintro ⟨hp, hp0, hq0, ha0, hb0, hW0, hw0, hd0, hdW0, heq0⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wp0, r1, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wq0, r2, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wa0, r3, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wb0, r4, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wW0, r5, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨ww0, r6, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wd0, r7, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wdW0, weq0, rfl, _⟩
    simp only [sndChain, fst_pair, sndWord_pair] at hp0 hq0 ha0 hb0 hW0 hw0 hd0 hdW0 heq0
    obtain ⟨rp, hrp, rfl⟩ := (isValidIntPolyDegLeWord_iff n _).mp hp0; obtain ⟨rq, hrq, rfl⟩ := (isValidIntPolyDegLeWord_iff n _).mp hq0
    obtain ⟨ra, rfl⟩ := (isValidRatWord_iff_exists _).mp ha0; obtain ⟨rb, rfl⟩ := (isValidRatWord_iff_exists _).mp hb0
    obtain ⟨rW, hrW, rfl⟩ := (isValidSturmDataShapeWord_iff D_st _).mp hW0
    obtain ⟨rw_poly, hrw_deg, rfl⟩ := (hPolV _ (fun u => by simp only [fst_pair, sndWord_pair]; exact isValidIntPolyDegLeWord_iff _ u)).mp hw0
    obtain ⟨rd_poly, hrd, rfl⟩ := (isValidIntPolyDegLeWord_iff D_max _).mp hd0
    obtain ⟨rd_W, hrdW, rfl⟩ := (isValidSturmDataShapeWord_iff D_st _).mp hdW0
    obtain ⟨req_quots, hreq_deg, rfl⟩ := (hPolV _ (fun u => by simp only [fst_pair, sndWord_pair]; exact isValidIntPolyDegLeWord_iff _ u)).mp heq0
    exact ⟨rp, rq, ra, rb, rW, rw_poly, rd_poly, rd_W, req_quots, hrp, hrq, hrW, hrw_deg, hrd, hrdW, hreq_deg, rfl⟩
  · rintro ⟨rp, rq, ra, rb, rW, rw_poly, rd_poly, rd_W, req_quots,
      hrp, hrq, hrW, hrw_deg, hrd, hrdW, hreq_deg, rfl⟩
    simp only [isPairChain_zero, isPairChain_pair, sndChain, fst_pair, sndWord_pair]
    exact ⟨by simp only [isPairChain_zero, isPairChain_pair],
      (isValidIntPolyDegLeWord_iff n _).mpr ⟨rp, hrp, rfl⟩, (isValidIntPolyDegLeWord_iff n _).mpr ⟨rq, hrq, rfl⟩,
      (isValidRatWord_iff_exists _).mpr ⟨ra, rfl⟩, (isValidRatWord_iff_exists _).mpr ⟨rb, rfl⟩,
      (isValidSturmDataShapeWord_iff D_st _).mpr ⟨rW, hrW, rfl⟩,
      (hPolV _ (fun u => by simp only [fst_pair, sndWord_pair]; exact isValidIntPolyDegLeWord_iff _ u)).mpr ⟨rw_poly, hrw_deg, rfl⟩,
      (isValidIntPolyDegLeWord_iff D_max _).mpr ⟨rd_poly, hrd, rfl⟩,
      (isValidSturmDataShapeWord_iff D_st _).mpr ⟨rd_W, hrdW, rfl⟩,
      (hPolV _ (fun u => by simp only [fst_pair, sndWord_pair]; exact isValidIntPolyDegLeWord_iff _ u)).mpr ⟨req_quots, hreq_deg, rfl⟩⟩

private lemma isValidSub3Word_iff (n D_max : ℕ) (w3 : Word) :
    let D_st := p65SturmDeg n D_max
    (!(isValidSub3Word (unary n) (unary D_max) (unary D_st) w3).isEmpty) = true ↔
      ∃ (m_roots : ℕ) (roots_p roots_q : Fin n → ℤ[X]) (roots_a roots_b : Fin n → ℚ)
        (roots_W : Fin n → VerifiersB.SturmData) (roots_w_poly : Fin n → Fin n → ℤ[X])
        (roots_d_poly : Fin n → ℤ[X]) (roots_d_W : Fin n → VerifiersB.SturmData)
        (roots_eq_quots : Fin n → Fin n → ℤ[X]),
        m_roots ≤ n ∧
        (∀ idx, (roots_p idx).natDegree ≤ n) ∧ (∀ idx, (roots_q idx).natDegree ≤ n) ∧
        (∀ idx, SturmDegShape D_st (roots_W idx)) ∧
        (∀ idx l, (roots_w_poly idx l).natDegree ≤ D_max) ∧
        (∀ idx, (roots_d_poly idx).natDegree ≤ D_max) ∧
        (∀ idx, SturmDegShape D_st (roots_d_W idx)) ∧
        (∀ idx i, (roots_eq_quots idx i).natDegree ≤ D_max) ∧
        w3 = pair (unary m_roots) (AlgebraicOrbits.encodeFinVec (fun idx : Fin n =>
          pair (Decision.encodeIntPoly n (roots_p idx)) (pair (Decision.encodeIntPoly n (roots_q idx))
            (pair (Decision.encodeRat (roots_a idx)) (pair (Decision.encodeRat (roots_b idx))
              (pair (VerifiersB.encodeSturmData D_st (roots_W idx))
                (pair (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) (roots_w_poly idx))
                  (pair (Decision.encodeIntPoly D_max (roots_d_poly idx))
                    (pair (VerifiersB.encodeSturmData D_st (roots_d_W idx))
                      (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) (roots_eq_quots idx))))))))))
          (fun idx => idx)) := by
  intro D_st
  unfold isValidSub3Word
  rw [not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, Bool.and_assoc]
  constructor
  · rintro ⟨hp, hm, hvec⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wm, wvec, rfl, _⟩
    simp only [fst_pair, sndWord_pair] at hm hvec
    obtain ⟨m_roots, hm_le, rfl⟩ := (isValidUnaryLeWord_iff n _).mp hm
    obtain ⟨ws, hwvec, hws⟩ := (isValidFinVecParamWord_iff (pair3 (unary n) (unary D_max) (unary D_st)) n _).mp hvec
    choose rp rq ra rb rW rwp rdp rdW req helem using fun idx : Fin n =>
      (isValidSub3ElemWord_iff n D_max D_st _).mp (hws idx)
    refine ⟨m_roots, rp, rq, ra, rb, rW, rwp, rdp, rdW, req,
      hm_le, fun idx => (helem idx).1, fun idx => (helem idx).2.1, fun idx => (helem idx).2.2.1,
      fun idx => (helem idx).2.2.2.1, fun idx => (helem idx).2.2.2.2.1,
      fun idx => (helem idx).2.2.2.2.2.1, fun idx => (helem idx).2.2.2.2.2.2.1, ?_⟩
    rw [hwvec]
    congr 1
    exact encodeList_ofFn_ext (fun idx => (helem idx).2.2.2.2.2.2.2)
  · rintro ⟨m_roots, rp, rq, ra, rb, rW, rwp, rdp, rdW, req,
      hm_le, h1, h2, h3, h4, h5, h6, h7, rfl⟩
    simp only [isPairChain_zero, isPairChain_pair, fst_pair, sndWord_pair]
    refine ⟨by simp only [isPairChain_zero, isPairChain_pair], (isValidUnaryLeWord_iff n _).mpr ⟨m_roots, hm_le, rfl⟩, ?_⟩
    refine (isValidFinVecParamWord_iff (pair3 (unary n) (unary D_max) (unary D_st)) n _).mpr
      ⟨fun idx => pair (Decision.encodeIntPoly n (rp idx)) (pair (Decision.encodeIntPoly n (rq idx))
        (pair (Decision.encodeRat (ra idx)) (pair (Decision.encodeRat (rb idx))
          (pair (VerifiersB.encodeSturmData D_st (rW idx))
            (pair (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) (rwp idx))
              (pair (Decision.encodeIntPoly D_max (rdp idx))
                (pair (VerifiersB.encodeSturmData D_st (rdW idx))
                  (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) (req idx))))))))),
        ?_, fun idx => ?_⟩
    · exact (encodeList_ofFn_ext (enc := fun idx : Fin n => _) (g := fun idx => idx) (fun _ => rfl)).symm
    · exact (isValidSub3ElemWord_iff n D_max D_st _).mpr
        ⟨rp idx, rq idx, ra idx, rb idx, rW idx, rwp idx, rdp idx, rdW idx, req idx,
          h1 idx, h2 idx, h3 idx, h4 idx, h5 idx, h6 idx, h7 idx, rfl⟩

private lemma isValidSub4ElemWord_iff (n D_max D_st : ℕ) (el : Word) :
    (!(isValidSub4ElemWord (pair (pair4 (unary n) (unary (n * n)) (unary D_max) (unary D_st)) el)).isEmpty) = true ↔
      ∃ (b : Bool) (ri ord : ℕ) (p1 p2 p3 q u v : ℤ[X]) (c : ℕ) (k1 k2 : ℤ[X])
        (w1 w2 w3 w4 w5 : VerifiersB.SturmData),
        ri < n ∧ ord < n ∧
        p1.natDegree ≤ n ∧ p2.natDegree ≤ n ∧ p3.natDegree ≤ n ∧ q.natDegree ≤ D_max ∧
        u.natDegree ≤ n ∧ v.natDegree ≤ n ∧ k1.natDegree ≤ n * n ∧ k2.natDegree ≤ n * n ∧
        SturmDegShape D_st w1 ∧ SturmDegShape D_st w2 ∧ SturmDegShape D_st w3 ∧
        SturmDegShape D_st w4 ∧ SturmDegShape D_st w5 ∧
        el = pair (Arith.boolWord b) (pair (unary ri) (pair (unary ord)
          (pair (Decision.encodeIntPoly n p1) (pair (Decision.encodeIntPoly n p2)
            (pair (Decision.encodeIntPoly n p3) (pair (Decision.encodeIntPoly D_max q)
              (pair (Decision.encodeIntPoly n u) (pair (Decision.encodeIntPoly n v)
                (pair (Decision.encodeNat c) (pair (Decision.encodeIntPoly (n * n) k1)
                  (pair (Decision.encodeIntPoly (n * n) k2)
                    (pair (VerifiersB.encodeSturmData D_st w1)
                      (pair (VerifiersB.encodeSturmData D_st w2)
                        (pair (VerifiersB.encodeSturmData D_st w3)
                          (pair (VerifiersB.encodeSturmData D_st w4)
                            (VerifiersB.encodeSturmData D_st w5)))))))))))))))) := by
  unfold isValidSub4ElemWord
  dsimp only
  simp only [fst_pair, sndWord_pair, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4]
  rw [not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, Bool.and_assoc]
  constructor
  · rintro ⟨hp, hb, hri, hord, hp1, hp2, hp3, hq, hu, hv, hc, hk1, hk2, hw1, hw2, hw3, hw4, hw5⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wb, r1, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wri, r2, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨word, r3, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wp1, r4, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wp2, r5, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wp3, r6, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wq, r7, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wu, r8, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wv, r9, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wc, r10, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wk1, r11, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨wk2, r12, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨ww1, r13, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨ww2, r14, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨ww3, r15, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨ww4, ww5, rfl, _⟩
    simp only [sndChain, fst_pair, sndWord_pair] at hb hri hord hp1 hp2 hp3 hq hu hv hc hk1 hk2 hw1 hw2 hw3 hw4 hw5
    obtain ⟨b, rfl⟩ := (isValidBoolWord_iff _).mp hb; obtain ⟨ri, hri_lt, rfl⟩ := (isValidUnaryLtWord_iff n _).mp hri
    obtain ⟨ord, hord_lt, rfl⟩ := (isValidUnaryLtWord_iff n _).mp hord; obtain ⟨p1, hp1d, rfl⟩ := (isValidIntPolyDegLeWord_iff n _).mp hp1
    obtain ⟨p2, hp2d, rfl⟩ := (isValidIntPolyDegLeWord_iff n _).mp hp2; obtain ⟨p3, hp3d, rfl⟩ := (isValidIntPolyDegLeWord_iff n _).mp hp3
    obtain ⟨q, hqd, rfl⟩ := (isValidIntPolyDegLeWord_iff D_max _).mp hq; obtain ⟨u, hud, rfl⟩ := (isValidIntPolyDegLeWord_iff n _).mp hu
    obtain ⟨v, hvd, rfl⟩ := (isValidIntPolyDegLeWord_iff n _).mp hv; obtain ⟨c, rfl⟩ := (isValidNatWord_iff_exists _).mp hc
    obtain ⟨k1, hk1d, rfl⟩ := (isValidIntPolyDegLeWord_iff (n * n) _).mp hk1; obtain ⟨k2, hk2d, rfl⟩ := (isValidIntPolyDegLeWord_iff (n * n) _).mp hk2
    obtain ⟨w1, hw1s, rfl⟩ := (isValidSturmDataShapeWord_iff D_st _).mp hw1; obtain ⟨w2, hw2s, rfl⟩ := (isValidSturmDataShapeWord_iff D_st _).mp hw2
    obtain ⟨w3, hw3s, rfl⟩ := (isValidSturmDataShapeWord_iff D_st _).mp hw3; obtain ⟨w4, hw4s, rfl⟩ := (isValidSturmDataShapeWord_iff D_st _).mp hw4
    obtain ⟨w5, hw5s, rfl⟩ := (isValidSturmDataShapeWord_iff D_st _).mp hw5
    exact ⟨b, ri, ord, p1, p2, p3, q, u, v, c, k1, k2, w1, w2, w3, w4, w5,
      hri_lt, hord_lt, hp1d, hp2d, hp3d, hqd, hud, hvd, hk1d, hk2d, hw1s, hw2s, hw3s, hw4s, hw5s, rfl⟩
  · rintro ⟨b, ri, ord, p1, p2, p3, q, u, v, c, k1, k2, w1, w2, w3, w4, w5,
      hri_lt, hord_lt, hp1d, hp2d, hp3d, hqd, hud, hvd, hk1d, hk2d, hw1s, hw2s, hw3s, hw4s, hw5s, rfl⟩
    simp only [isPairChain_zero, isPairChain_pair, sndChain, fst_pair, sndWord_pair]
    exact ⟨by simp only [isPairChain_zero, isPairChain_pair],
      (isValidBoolWord_iff _).mpr ⟨b, rfl⟩, (isValidUnaryLtWord_iff n _).mpr ⟨ri, hri_lt, rfl⟩,
      (isValidUnaryLtWord_iff n _).mpr ⟨ord, hord_lt, rfl⟩, (isValidIntPolyDegLeWord_iff n _).mpr ⟨p1, hp1d, rfl⟩,
      (isValidIntPolyDegLeWord_iff n _).mpr ⟨p2, hp2d, rfl⟩, (isValidIntPolyDegLeWord_iff n _).mpr ⟨p3, hp3d, rfl⟩,
      (isValidIntPolyDegLeWord_iff D_max _).mpr ⟨q, hqd, rfl⟩, (isValidIntPolyDegLeWord_iff n _).mpr ⟨u, hud, rfl⟩,
      (isValidIntPolyDegLeWord_iff n _).mpr ⟨v, hvd, rfl⟩, (isValidNatWord_iff_exists _).mpr ⟨c, rfl⟩,
      (isValidIntPolyDegLeWord_iff (n * n) _).mpr ⟨k1, hk1d, rfl⟩, (isValidIntPolyDegLeWord_iff (n * n) _).mpr ⟨k2, hk2d, rfl⟩,
      (isValidSturmDataShapeWord_iff D_st _).mpr ⟨w1, hw1s, rfl⟩, (isValidSturmDataShapeWord_iff D_st _).mpr ⟨w2, hw2s, rfl⟩,
      (isValidSturmDataShapeWord_iff D_st _).mpr ⟨w3, hw3s, rfl⟩, (isValidSturmDataShapeWord_iff D_st _).mpr ⟨w4, hw4s, rfl⟩,
      (isValidSturmDataShapeWord_iff D_st _).mpr ⟨w5, hw5s, rfl⟩⟩

private lemma isValidSub4Word_iff (n r D_max : ℕ) (w4 : Word) :
    let D_st := p65SturmDeg n D_max
    (!(isValidSub4Word (unary n) (unary r) (unary (n * n)) (unary D_max) (unary D_st) w4).isEmpty) = true ↔
      ∃ (σ_isE : Fin r → Bool) (σ_rootIdx σ_order : Fin r → Fin n)
        (ψ ψ_rest ψ_eq ψ_div_quot U_sq V_sq : Fin r → ℤ[X]) (c_sq : Fin r → ℕ)
        (K_rest K_eq : Fin r → ℤ[X])
        (W_Krest_int W_Krest_ray W_Keq_int W_Keq_ray W_in_pos : Fin r → VerifiersB.SturmData),
        (∀ j, (ψ j).natDegree ≤ n) ∧ (∀ j, (ψ_rest j).natDegree ≤ n) ∧
        (∀ j, (ψ_eq j).natDegree ≤ n) ∧ (∀ j, (ψ_div_quot j).natDegree ≤ D_max) ∧
        (∀ j, (U_sq j).natDegree ≤ n) ∧ (∀ j, (V_sq j).natDegree ≤ n) ∧
        (∀ j, (K_rest j).natDegree ≤ n * n) ∧ (∀ j, (K_eq j).natDegree ≤ n * n) ∧
        (∀ j, SturmDegShape D_st (W_Krest_int j)) ∧ (∀ j, SturmDegShape D_st (W_Krest_ray j)) ∧
        (∀ j, SturmDegShape D_st (W_Keq_int j)) ∧ (∀ j, SturmDegShape D_st (W_Keq_ray j)) ∧
        (∀ j, SturmDegShape D_st (W_in_pos j)) ∧
        w4 = AlgebraicOrbits.encodeFinVec (fun j : Fin r =>
          pair (Arith.boolWord (σ_isE j)) (pair (unary (σ_rootIdx j).val)
            (pair (unary (σ_order j).val) (pair (Decision.encodeIntPoly n (ψ j))
              (pair (Decision.encodeIntPoly n (ψ_rest j)) (pair (Decision.encodeIntPoly n (ψ_eq j))
                (pair (Decision.encodeIntPoly D_max (ψ_div_quot j)) (pair (Decision.encodeIntPoly n (U_sq j))
                  (pair (Decision.encodeIntPoly n (V_sq j)) (pair (Decision.encodeNat (c_sq j))
                    (pair (Decision.encodeIntPoly (n * n) (K_rest j))
                      (pair (Decision.encodeIntPoly (n * n) (K_eq j))
                        (pair (VerifiersB.encodeSturmData D_st (W_Krest_int j))
                          (pair (VerifiersB.encodeSturmData D_st (W_Krest_ray j))
                            (pair (VerifiersB.encodeSturmData D_st (W_Keq_int j))
                              (pair (VerifiersB.encodeSturmData D_st (W_Keq_ray j))
                                (VerifiersB.encodeSturmData D_st (W_in_pos j)))))))))))))))))) (fun j => j) := by
  intro D_st
  unfold isValidSub4Word
  rw [isValidFinVecParamWord_iff]
  constructor
  · rintro ⟨ws, hw4, hws⟩
    choose b ri ord p1 p2 p3 q u v c k1 k2 w1 w2 w3 w4s w5 helem using fun j : Fin r =>
      (isValidSub4ElemWord_iff n D_max D_st _).mp (hws j)
    refine ⟨b, fun j => ⟨ri j, (helem j).1⟩, fun j => ⟨ord j, (helem j).2.1⟩,
      p1, p2, p3, q, u, v, c, k1, k2, w1, w2, w3, w4s, w5,
      fun j => (helem j).2.2.1, fun j => (helem j).2.2.2.1, fun j => (helem j).2.2.2.2.1,
      fun j => (helem j).2.2.2.2.2.1, fun j => (helem j).2.2.2.2.2.2.1,
      fun j => (helem j).2.2.2.2.2.2.2.1, fun j => (helem j).2.2.2.2.2.2.2.2.1,
      fun j => (helem j).2.2.2.2.2.2.2.2.2.1, fun j => (helem j).2.2.2.2.2.2.2.2.2.2.1,
      fun j => (helem j).2.2.2.2.2.2.2.2.2.2.2.1, fun j => (helem j).2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun j => (helem j).2.2.2.2.2.2.2.2.2.2.2.2.2.1, fun j => (helem j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
    rw [hw4]
    exact encodeList_ofFn_ext (fun j => (helem j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  · rintro ⟨σ_isE, σ_rootIdx, σ_order, ψ, ψ_rest, ψ_eq, ψ_div_quot, U_sq, V_sq, c_sq,
      K_rest, K_eq, W1, W2, W3, W4, W5, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, rfl⟩
    refine ⟨fun j => pair (Arith.boolWord (σ_isE j)) (pair (unary (σ_rootIdx j).val)
      (pair (unary (σ_order j).val) (pair (Decision.encodeIntPoly n (ψ j))
        (pair (Decision.encodeIntPoly n (ψ_rest j)) (pair (Decision.encodeIntPoly n (ψ_eq j))
          (pair (Decision.encodeIntPoly D_max (ψ_div_quot j)) (pair (Decision.encodeIntPoly n (U_sq j))
            (pair (Decision.encodeIntPoly n (V_sq j)) (pair (Decision.encodeNat (c_sq j))
              (pair (Decision.encodeIntPoly (n * n) (K_rest j))
                (pair (Decision.encodeIntPoly (n * n) (K_eq j))
                  (pair (VerifiersB.encodeSturmData D_st (W1 j))
                    (pair (VerifiersB.encodeSturmData D_st (W2 j))
                      (pair (VerifiersB.encodeSturmData D_st (W3 j))
                        (pair (VerifiersB.encodeSturmData D_st (W4 j))
                          (VerifiersB.encodeSturmData D_st (W5 j))))))))))))))))), ?_, fun j => ?_⟩
    · exact (encodeList_ofFn_ext (enc := fun j : Fin r => _) (g := fun j => j) (fun _ => rfl)).symm
    · exact (isValidSub4ElemWord_iff n D_max D_st _).mpr
        ⟨σ_isE j, (σ_rootIdx j).val, (σ_order j).val, ψ j, ψ_rest j, ψ_eq j, ψ_div_quot j,
          U_sq j, V_sq j, c_sq j, K_rest j, K_eq j, W1 j, W2 j, W3 j, W4 j, W5 j,
          (σ_rootIdx j).isLt, (σ_order j).isLt,
          h1 j, h2 j, h3 j, h4 j, h5 j, h6 j, h7 j, h8 j, h9 j, h10 j, h11 j, h12 j, h13 j, rfl⟩

private lemma isValidSub5Word_iff (n r : ℕ) (w5 : Word) :
    (!(isValidSub5Word (unary n) (unary r) w5).isEmpty) = true ↔
      ∃ (a_lbl : Matrix (Fin n) (Fin r) ℤ) (s_per : ℕ) (x_init : Fin n → ℤ),
        w5 = pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt a_lbl)
          (pair (Decision.encodeNat s_per) (AlgebraicOrbits.encodeFinVec Decision.encodeInt x_init)) := by
  have hIntM := isValidFinMatParamWord_decode (P := fun _ : ℤ => True) [] n r (enc := Decision.encodeInt)
    (validElem := fun p => isValidIntWord (sndWord p))
  have hIntV := isValidFinVecParamWord_decode (P := fun _ : ℤ => True) [] n (enc := Decision.encodeInt)
    (validElem := fun p => isValidIntWord (sndWord p))
  unfold isValidSub5Word
  rw [not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, Bool.and_assoc]
  constructor
  · rintro ⟨hp, ha, hs, hx⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨wa, r1, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨ws, wx, rfl, _⟩
    simp only [sndChain, fst_pair, sndWord_pair] at ha hs hx
    obtain ⟨a_lbl, _, rfl⟩ := (hIntM _ (fun u => by simp only [sndWord_pair, exists_and_left, true_and]; exact isValidIntWord_iff_exists u)).mp ha
    obtain ⟨s_per, rfl⟩ := (isValidNatWord_iff_exists _).mp hs
    obtain ⟨x_init, _, rfl⟩ := (hIntV _ (fun u => by simp only [sndWord_pair, exists_and_left, true_and]; exact isValidIntWord_iff_exists u)).mp hx
    exact ⟨a_lbl, s_per, x_init, rfl⟩
  · rintro ⟨a_lbl, s_per, x_init, rfl⟩
    simp only [isPairChain_zero, isPairChain_pair, sndChain, fst_pair, sndWord_pair]
    exact ⟨by simp only [isPairChain_zero, isPairChain_pair],
      (hIntM _ (fun u => by simp only [sndWord_pair, exists_and_left, true_and]; exact isValidIntWord_iff_exists u)).mpr ⟨a_lbl, fun _ _ => trivial, rfl⟩,
      (isValidNatWord_iff_exists _).mpr ⟨s_per, rfl⟩,
      (hIntV _ (fun u => by simp only [sndWord_pair, exists_and_left, true_and]; exact isValidIntWord_iff_exists u)).mpr ⟨x_init, fun _ => trivial, rfl⟩⟩

/-- Exact characterization of `isValidProp68CertWord` on `wp = encodePackedRows ⟨n, r, P⟩` (`0 < n`). -/
theorem isValidProp68CertWord_spec {n r : ℕ} (_hn : 0 < n) (P : Rows n r) (wCert : Word) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    (!(isValidProp68CertWord (Decision.encodePackedRows ⟨n, r, P⟩) wCert).isEmpty) = true ↔
      ∃ C : VerifiersB.Prop68Cert n r,
        CertDegShape n r (VerifiersB.certDegMaxPoly.eval L) C ∧
        (∀ i j, (C.M_mat i j).natAbs ≤ 2 ^ matrixWidthPoly.eval L) ∧
        wCert = encodeProp68CertWord n r (VerifiersB.certDegMaxPoly.eval L) C := by
  intro L
  let D_max := VerifiersB.certDegMaxPoly.eval L
  let MW := matrixWidthPoly.eval L
  obtain ⟨hwn, hwr, hN2, hMax⟩ := unary_params_eq P
  have hDst : p65SturmDegWord (unary n) (unary D_max) = unary (p65SturmDeg n D_max) := p65SturmDegWord_unary n D_max
  have h2MW : twoPowNatWord (unary MW) = Decision.encodeNat (2 ^ MW) := twoPowNatWord_unary MW
  unfold isValidProp68CertWord; dsimp only
  rw [hwn, hwr, hN2, hMax, hDst, h2MW, not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, Bool.and_assoc]
  constructor
  · rintro ⟨hp, h1, h2, h3, h4, h5⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨w1, r1, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨w2, r2, rfl, hp⟩
    rw [isPairChain_succ] at hp; rcases hp with ⟨w3, r3, rfl, hp⟩; rw [isPairChain_succ] at hp; rcases hp with ⟨w4, w5, rfl, _⟩
    simp only [sndChain, fst_pair, sndWord_pair] at h1 h2 h3 h4 h5
    obtain ⟨M_mat, tightMask, v_loose, Φ_A, Φ_F, cycDegs, cycFacs, cycQuots,
      U_AF, V_AF, c_AF, U_cyc, V_cyc, c_cyc, hM_bd, hΦA_d, hΦF_d, hcD, hcF, hcQ,
      hUAF_d, hVAF_d, hUcyc_d, hVcyc_d, hw1⟩ := (isValidSub1Word_iff n r MW w1).mp h1
    obtain ⟨d_A, d_V, k_F, C_bas, C_inv, c_C, hdA, hdV, hkF, hw2⟩ := (isValidSub2Word_iff n w2).mp h2
    obtain ⟨m_roots, rp, rq, ra, rb, rW, rwp, rdp, rdW, req,
      hm_le, hrp, hrq, hrW, hrwp, hrdp, hrdW, hreq, hw3⟩ := (isValidSub3Word_iff n D_max w3).mp h3
    obtain ⟨σ_isE, σ_rootIdx, σ_order, ψ, ψ_rest, ψ_eq, ψ_div_quot, U_sq, V_sq, c_sq,
      K_rest, K_eq, W1, W2, W3, W4, W5,
      hψ, hψr, hψe, hψq, hUsq, hVsq, hKr, hKe, hW1, hW2, hW3, hW4, hW5, hw4⟩ := (isValidSub4Word_iff n r D_max w4).mp h4
    obtain ⟨a_lbl, s_per, x_init, hw5⟩ := (isValidSub5Word_iff n r w5).mp h5
    let C : VerifiersB.Prop68Cert n r :=
      { M_mat := M_mat, tightMask := tightMask, v_loose := v_loose, a_lbl := a_lbl, s_per := s_per,
        Φ_A := Φ_A, Φ_F := Φ_F, cycDegs := cycDegs, cycFacs := cycFacs, cycQuots := cycQuots,
        U_AF := U_AF, V_AF := V_AF, c_AF := c_AF, U_cyc := U_cyc, V_cyc := V_cyc, c_cyc := c_cyc,
        d_A := d_A, d_V := d_V, k_F := k_F, C_bas := C_bas, C_inv := C_inv, c_C := c_C,
        m_roots := m_roots, roots_p := rp, roots_q := rq, roots_a := ra, roots_b := rb,
        roots_W := rW, roots_w_poly := rwp, roots_d_poly := rdp, roots_d_W := rdW, roots_eq_quots := req,
        σ_isE := σ_isE, σ_rootIdx := σ_rootIdx, σ_order := σ_order, ψ := ψ, ψ_rest := ψ_rest,
        ψ_eq := ψ_eq, ψ_div_quot := ψ_div_quot, U_sq := U_sq, V_sq := V_sq, c_sq := c_sq,
        K_rest := K_rest, K_eq := K_eq, W_Krest_int := W1, W_Krest_ray := W2,
        W_Keq_int := W3, W_Keq_ray := W4, W_in_pos := W5, x_init := x_init }
    refine ⟨C, ⟨hΦA_d, hΦF_d, hcD, hcF, hcQ, hUAF_d, hVAF_d, hUcyc_d, hVcyc_d,
      hdA, hdV, hkF, hm_le, hrp, hrq, hrW, hrwp, hrdp, hrdW, hreq,
      hψ, hψr, hψe, hψq, hUsq, hVsq, hKr, hKe, hW1, hW2, hW3, hW4, hW5⟩, hM_bd, ?_⟩
    rw [hw1, hw2, hw3, hw4, hw5]; rfl
  · rintro ⟨C, hDeg, hM_bd, rfl⟩
    rcases hDeg with ⟨hΦA_d, hΦF_d, hcD, hcF, hcQ, hUAF_d, hVAF_d, hUcyc_d, hVcyc_d,
      hdA, hdV, hkF, hm_le, hrp, hrq, hrW, hrwp, hrdp, hrdW, hreq,
      hψ, hψr, hψe, hψq, hUsq, hVsq, hKr, hKe, hW1, hW2, hW3, hW4, hW5⟩
    unfold encodeProp68CertWord
    simp only [isPairChain_zero, isPairChain_pair, sndChain, fst_pair, sndWord_pair]
    refine ⟨by simp only [isPairChain_zero, isPairChain_pair],
      (isValidSub1Word_iff n r MW _).mpr ⟨C.M_mat, C.tightMask, C.v_loose, C.Φ_A, C.Φ_F,
        C.cycDegs, C.cycFacs, C.cycQuots, C.U_AF, C.V_AF, C.c_AF, C.U_cyc, C.V_cyc, C.c_cyc,
        hM_bd, hΦA_d, hΦF_d, hcD, hcF, hcQ, hUAF_d, hVAF_d, hUcyc_d, hVcyc_d, rfl⟩,
      (isValidSub2Word_iff n _).mpr ⟨C.d_A, C.d_V, C.k_F, C.C_bas, C.C_inv, C.c_C, hdA, hdV, hkF, rfl⟩,
      (isValidSub3Word_iff n D_max _).mpr ⟨C.m_roots, C.roots_p, C.roots_q, C.roots_a, C.roots_b,
        C.roots_W, C.roots_w_poly, C.roots_d_poly, C.roots_d_W, C.roots_eq_quots,
        hm_le, hrp, hrq, hrW, hrwp, hrdp, hrdW, hreq, rfl⟩,
      (isValidSub4Word_iff n r D_max _).mpr ⟨C.σ_isE, C.σ_rootIdx, C.σ_order, C.ψ, C.ψ_rest,
        C.ψ_eq, C.ψ_div_quot, C.U_sq, C.V_sq, C.c_sq, C.K_rest, C.K_eq,
        C.W_Krest_int, C.W_Krest_ray, C.W_Keq_int, C.W_Keq_ray, C.W_in_pos,
        hψ, hψr, hψe, hψq, hUsq, hVsq, hKr, hKe, hW1, hW2, hW3, hW4, hW5, rfl⟩,
      (isValidSub5Word_iff n r _).mpr ⟨C.a_lbl, C.s_per, C.x_init, rfl⟩⟩

/-- Every `C.Bounded P` certificate (after `normalizeCertRoots`) passes `isValidProp68CertWord`. -/
theorem isValidProp68CertWord_of_bounded {n r : ℕ} (hn : 0 < n) {P : Rows n r}
    {C : VerifiersB.Prop68Cert n r} (h : C.Bounded P) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    (!(isValidProp68CertWord (Decision.encodePackedRows ⟨n, r, P⟩)
      (encodeProp68CertWord n r (VerifiersB.certDegMaxPoly.eval L) (normalizeCertRoots C))).isEmpty) = true := by
  intro L
  refine (isValidProp68CertWord_spec hn P _).mpr
    ⟨normalizeCertRoots C, certDegShape_normalize_of_bounded h, ?_, rfl⟩
  exact h.1

end Prop68CertValidator

end SLC.Unconditional.P65
end
