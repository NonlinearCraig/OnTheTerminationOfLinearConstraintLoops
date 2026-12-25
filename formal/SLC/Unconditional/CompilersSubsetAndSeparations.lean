import SLC.Unconditional.PolyTimeKit
import SLC.Unconditional.RegDSL
import SLC.Unconditional.TuringCostModel
import SLC.Unconditional.ArithAndCodecs
import SLC.Paper.MasterClassification
import SLC.Paper.DecisionComplexity
import SLC.Paper.SeparationsComplexity
import SLC.Routes.ConjugateCertificate
import SLC.Paper.Isolation
import SLC.Paper.SeparationPromise
import SLC.Paper.SubsetCodes
import SLC.Paper.SubsetPairs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Polynomial.BigOperators

/-!
# Polynomial-Time Compilers A: Subset-Sum Loops, Separations, Prop 43, Lemma 34, Lemma 70

This module constructs polynomial-time transducers purely from `RegDSL.regDSL_kit : PolyTimeKit`
and `SLC.Unconditional.Arith` combinators, and lifts them via `Turing.computes_of_polyTime`
to `SLC.Complexity.Computes Turing.turingCostModel`:

1. **Section 1**: `PolyTimeKit` builders and validators for `encodeRow`, `encodePackedRows` /
   `decodePackedRows`, and `Master.encodeSSInstance` / `Master.decodeSSInstance`, plus unary
   arithmetic, `natToUnaryBoundedWord`, and insertion sort on `encodeList`.
2. **Section 2**: Subset-Sum loop compilers (`compileSSToLoop`, `compileSSPairLoop`,
   `compileSSPromiseOut`, and computable `compileSSDepthLoopComputable`).
3. **Section 3**: Polynomial-time algorithms for Proposition 43 (`isolationTransformWord`),
   Lemma 34 (`pencilFactorWord`), and Lemma 70 (`recurrenceProjectionWord`).
-/

namespace SLC.Unconditional.CompilersA

open SLC.Complexity
open SLC.Complexity.Decision
open SLC.Complexity.AlgebraicOrbits
open SLC.Unconditional
open SLC.Unconditional.Arith

/-! ## 1. `encodePackedRows` / `decodePackedRows` & `decodeSSInstance` `PolyTimeKit` Builders -/

/-! ### Row, Packed-Rows, and `SSInstance` Constructors and Validators -/

/-- Construct an encoded row from `(wa, wb, wc)` matching `Decision.encodeRow`. -/
def encodeRowWord (wa wb wc : Word) : Word :=
  pair wc (pair wa wb)

theorem encodeRowWord_eq (n : ℕ) (a b : Fin n → ℤ) (c : ℤ) :
    encodeRowWord (encodeList encodeInt (List.ofFn a))
      (encodeList encodeInt (List.ofFn b)) (encodeInt c) =
      encodeRow n a b c := rfl

theorem polyTime_encodeRowWord (kit : PolyTimeKit) {fa fb fc : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) (hc : TMPolyTime fc) :
    TMPolyTime (fun x => encodeRowWord (fa x) (fb x) (fc x)) :=
  kit.pair_fun hc (kit.pair_fun ha hb)

/-- Construct packed rows from `(wn, wr, wrows)` matching `Decision.encodePackedRows`. -/
def encodePackedRowsWord (wn wr wrows : Word) : Word :=
  pair wn (pair wr wrows)

theorem encodePackedRowsWord_eq {n r : ℕ} (P : Rows n r) :
    encodePackedRowsWord (unary n) (unary r)
      (encodeList (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)
        (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i))) =
      encodePackedRows ⟨n, r, P⟩ := rfl

theorem polyTime_encodePackedRowsWord (kit : PolyTimeKit) {fn fr frows : Word → Word}
    (hn : TMPolyTime fn) (hr : TMPolyTime fr) (hrows : TMPolyTime frows) :
    TMPolyTime (fun x => encodePackedRowsWord (fn x) (fr x) (frows x)) :=
  polyTime_pair3 kit hn hr hrows

/-- Construct an encoded `FiniteInstance` from `(wn, wtarget, was)` matching `Master.encodeSSInstance`. -/
def encodeSSInstanceWord (wn wtarget was : Word) : Word :=
  pair wn (pair wtarget was)

theorem encodeSSInstanceWord_eq (I : SLC.SubsetRows.FiniteInstance) :
    encodeSSInstanceWord (unary I.n) (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a)) =
      SLC.Master.encodeSSInstance I := rfl

theorem polyTime_encodeSSInstanceWord (kit : PolyTimeKit) {fn ft fas : Word → Word}
    (hn : TMPolyTime fn) (ht : TMPolyTime ft) (has : TMPolyTime fas) :
    TMPolyTime (fun x => encodeSSInstanceWord (fn x) (ft x) (fas x)) :=
  polyTime_pair3 kit hn ht has

/-- Validate a single encoded row of dimension `n` (given `wn = unary n`). -/
def isValidRowWord (wn w : Word) : Word :=
  if !(isValidUnaryWord wn).isEmpty && isPair3 w then
    let wc := fst3 w
    let wa := snd3 w
    let wb := thd3 w
    if !(isValidIntWord wc).isEmpty &&
       !(isValidListWord isValidIntWord wa).isEmpty &&
       !(isValidListWord isValidIntWord wb).isEmpty &&
       (listLengthUnaryWord wa == wn) &&
       (listLengthUnaryWord wb == wn) then
      [true]
    else []
  else []

theorem isValidRowWord_eq_true_iff (n : ℕ) (w : Word) :
    (!(isValidRowWord (unary n) w).isEmpty) = true ↔ (decodeRow n w).isSome := by
  unfold isValidRowWord
  have hu : (!(isValidUnaryWord (unary n)).isEmpty) = true :=
    (isValidUnaryWord_eq_true_iff (unary n)).mpr (by simp)
  rw [hu, Bool.true_and]
  constructor
  · intro h
    by_cases hp : isPair3 w = true
    · rw [if_pos hp] at h
      obtain ⟨wc, wa, wb, rfl⟩ := (isPair3_iff w).mp hp
      simp only [fst3_pair3, snd3_pair3, thd3_pair3] at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨hc, ha⟩, hb⟩, hlena⟩, hlenb⟩
        obtain ⟨c, hwc⟩ := Option.isSome_iff_exists.mp ((isValidIntWord_eq_true_iff wc).mp hc)
        obtain ⟨la, hwa⟩ := Option.isSome_iff_exists.mp
          ((isValidListWord_iff_decodeList_isSome decodeInt_eq_some_iff isValidIntWord
            isValidIntWord_eq_true_iff wa).mp ha)
        obtain ⟨lb, hwb⟩ := Option.isSome_iff_exists.mp
          ((isValidListWord_iff_decodeList_isSome decodeInt_eq_some_iff isValidIntWord
            isValidIntWord_eq_true_iff wb).mp hb)
        have hwa_eq := (decodeList_eq_some_iff decodeInt_eq_some_iff wa la).mp hwa
        have hwb_eq := (decodeList_eq_some_iff decodeInt_eq_some_iff wb lb).mp hwb
        have hla_len : la.length = n := by
          rw [hwa_eq, encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map] at hlena
          exact unary_injective hlena
        have hlb_len : lb.length = n := by
          rw [hwb_eq, encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map] at hlenb
          exact unary_injective hlenb
        unfold decodeRow
        simp only [unpair_pair, hwc, hwa, hwb, dif_pos hla_len, dif_pos hlb_len, Option.isSome_some]
      · simp at h
    · simp [hp] at h
  · intro hs
    obtain ⟨⟨a, b, c⟩, hdec⟩ := Option.isSome_iff_exists.mp hs
    have hweq := (decodeRow_eq_some_iff n w (a, b, c)).mp hdec
    subst hweq
    unfold encodeRow
    have hp : isPair3 (pair (encodeInt c)
        (pair (encodeList encodeInt (List.ofFn a)) (encodeList encodeInt (List.ofFn b)))) = true :=
      (isPair3_iff _).mpr ⟨_, _, _, rfl⟩
    rw [if_pos hp, fst3_pair3, snd3_pair3, thd3_pair3]
    have hc : (!(isValidIntWord (encodeInt c)).isEmpty) = true :=
      (isValidIntWord_eq_true_iff _).mpr (by simp)
    have ha : (!(isValidListWord isValidIntWord (encodeList encodeInt (List.ofFn a))).isEmpty) = true :=
      (isValidListWord_iff_decodeList_isSome decodeInt_eq_some_iff isValidIntWord
        isValidIntWord_eq_true_iff _).mpr (by rw [decodeList_encodeList decodeInt_encodeInt]; rfl)
    have hb : (!(isValidListWord isValidIntWord (encodeList encodeInt (List.ofFn b))).isEmpty) = true :=
      (isValidListWord_iff_decodeList_isSome decodeInt_eq_some_iff isValidIntWord
        isValidIntWord_eq_true_iff _).mpr (by rw [decodeList_encodeList decodeInt_encodeInt]; rfl)
    have hlena : listLengthUnaryWord (encodeList encodeInt (List.ofFn a)) = unary n := by
      rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, List.length_ofFn]
    have hlenb : listLengthUnaryWord (encodeList encodeInt (List.ofFn b)) = unary n := by
      rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, List.length_ofFn]
    simp [hc, ha, hb, hlena, hlenb]

theorem polyTime_isValidRow (kit : PolyTimeKit) {fn fw : Word → Word}
    (hn : TMPolyTime fn) (hw : TMPolyTime fw) :
    TMPolyTime (fun x => isValidRowWord (fn x) (fw x)) := by
  have h1 := polyTime_and kit (polyTime_isValidUnary kit hn) (polyTime_isPair3 kit hw)
  have hwc := polyTime_fst3 kit hw
  have hwa := polyTime_snd3 kit hw
  have hwb := polyTime_thd3 kit hw
  have hinner_cond := polyTime_and kit
    (polyTime_and kit
      (polyTime_and kit
        (polyTime_and kit (polyTime_isValidInt kit hwc)
          (polyTime_isValidList kit (polyTime_isValidInt kit kit.id) hwa))
        (polyTime_isValidList kit (polyTime_isValidInt kit kit.id) hwb))
      (kit.wordEq (polyTime_listLengthUnary kit hwa) hn))
    (kit.wordEq (polyTime_listLengthUnary kit hwb) hn)
  have hinner := kit.ite hinner_cond (kit.const [true]) (kit.const [])
  refine tmpoly_congr (fun x => ?_) (kit.ite h1 hinner (kit.const []))
  unfold isValidRowWord
  dsimp only [fst3, snd3, thd3]
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-- Validate an encoded `encodePackedRows` word, matching `(decodePackedRows w).isSome`. -/
def isValidPackedRowsWord (w : Word) : Word :=
  if isPair3 w then
    let wn := fst3 w
    let wr := snd3 w
    let wrows := thd3 w
    let okU := !(isValidUnaryWord wn).isEmpty && !(isValidUnaryWord wr).isEmpty
    let okList := !(isValidListWord (fun _ => [true]) wrows).isEmpty
    let okLen := listLengthUnaryWord wrows == wr
    let rowChecks := ofFnUnaryWithWord
      (fun p => isValidRowWord (fst (fst p)) (listGetWord (sndWord p) (sndWord (fst p))))
      wr (pair wn wrows)
    let allTrue := ofFnUnaryWord (fun _ => [true]) wr
    if okU && okList && okLen && (rowChecks == allTrue) then [true] else []
  else []

theorem isValidPackedRowsWord_eq_true_iff (w : Word) :
    (!(isValidPackedRowsWord w).isEmpty) = true ↔ (decodePackedRows w).isSome := by
  unfold isValidPackedRowsWord
  constructor
  · intro h
    by_cases hp : isPair3 w = true
    · rw [if_pos hp] at h
      obtain ⟨wn, wr, wrows, rfl⟩ := (isPair3_iff w).mp hp
      simp only [fst3_pair3, snd3_pair3, thd3_pair3] at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨⟨hun, hur⟩, hlist⟩, hlenr⟩, hchk⟩
        obtain ⟨n, hwn⟩ := Option.isSome_iff_exists.mp ((isValidUnaryWord_eq_true_iff wn).mp hun)
        obtain ⟨r, hwr⟩ := Option.isSome_iff_exists.mp ((isValidUnaryWord_eq_true_iff wr).mp hur)
        have hwn_eq := (decodeUnary_eq_some_iff wn n).mp hwn
        have hwr_eq := (decodeUnary_eq_some_iff wr r).mp hwr
        subst hwn_eq hwr_eq
        obtain ⟨ys, hys, _⟩ := (isValidListWord_eq_true_iff (fun _ => [true]) wrows).mp hlist
        subst hys
        rw [listLengthUnaryWord_encodeList] at hlenr
        have hys_len : ys.length = r := unary_injective hlenr
        rw [ofFnUnaryWithWord_eq, ofFnUnaryWord_eq] at hchk
        have hdec_chk := congrArg (decodeList (some : Word → Option Word)) hchk
        have hid1 := decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)
        rw [hid1, hid1] at hdec_chk
        injection hdec_chk with hdec_chk
        have hval_elem : ∀ u, (!(isValidRowWord (unary n) u).isEmpty) = true ↔ (decodeRow n u).isSome :=
          isValidRowWord_eq_true_iff n
        have hrows_valid : (!(isValidListWord (isValidRowWord (unary n)) (encodeList id ys)).isEmpty) = true := by
          rw [isValidListWord_eq_true_iff]
          refine ⟨ys, rfl, fun y hy => ?_⟩
          obtain ⟨i, hi_lt, rfl⟩ := List.mem_iff_getElem.mp hy
          have hi_chk := congrArg (fun l : List Word => l[i]?) hdec_chk
          rw [List.getElem?_map, List.getElem?_map,
            List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange] at hi_chk
          simp only [Option.map_some, Option.some.injEq, Fin.coe_cast, fst_pair, sndWord_pair] at hi_chk
          rw [listGetWord_encodeList i ys hi_lt] at hi_chk
          rw [hi_chk]
          rfl
        have hdec_some : (decodeList (decodeRow n) (encodeList id ys)).isSome = true :=
          (isValidListWord_iff_decodeList_isSome (decodeRow_eq_some_iff n)
            (isValidRowWord (unary n)) hval_elem (encodeList id ys)).mp hrows_valid
        obtain ⟨rows, hrows_dec⟩ := Option.isSome_iff_exists.mp hdec_some
        have hys_eq := (decodeList_eq_some_iff (decodeRow_eq_some_iff n) (encodeList id ys) rows).mp hrows_dec
        have hlen_rows : rows.length = r := by
          have hys_eq' : encodeList id ys = encodeList id (rows.map fun x => encodeRow n x.1 x.2.1 x.2.2) := by
            simpa [encodeList_eq_encodeList_id] using hys_eq
          have := congrArg (decodeList (some : Word → Option Word)) hys_eq'
          rw [decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl),
            decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)] at this
          have hm := Option.some.inj this
          have hlen_m := congrArg List.length hm
          simp only [List.length_map] at hlen_m
          omega
        unfold decodePackedRows
        simp only [unpair_pair, hwn, hwr, hrows_dec, dif_pos hlen_rows, Option.isSome_some]
      · simp at h
    · simp [hp] at h
  · intro hs
    obtain ⟨⟨n, r, P⟩, hdec⟩ := Option.isSome_iff_exists.mp hs
    have hweq := (decodePackedRows_eq_some_iff w ⟨n, r, P⟩).mp hdec
    subst hweq
    unfold encodePackedRows
    have hp : isPair3 (pair (unary n) (pair (unary r)
        (encodeList (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)
          (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i))))) = true := by
      simp only [isPair3, unpair_pair, Option.isSome_some, sndWord_pair, Bool.and_self]
    rw [if_pos hp, fst3_pair3, snd3_pair3, thd3_pair3]
    have hun : (!(isValidUnaryWord (unary n)).isEmpty) = true :=
      (isValidUnaryWord_eq_true_iff _).mpr (by simp)
    have hur : (!(isValidUnaryWord (unary r)).isEmpty) = true :=
      (isValidUnaryWord_eq_true_iff _).mpr (by simp)
    rw [encodeList_eq_encodeList_id]
    have hlist : (!(isValidListWord (fun _ => [true])
        (encodeList id ((List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i)).map
          (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)))).isEmpty) = true :=
      (isValidListWord_eq_true_iff _ _).mpr ⟨_, rfl, fun _ _ => rfl⟩
    have hlen : listLengthUnaryWord
        (encodeList id ((List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i)).map
          (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2))) = unary r := by
      rw [listLengthUnaryWord_encodeList, List.length_map, List.length_ofFn]
    have hchk : ofFnUnaryWithWord
        (fun p => isValidRowWord (fst (fst p)) (listGetWord (sndWord p) (sndWord (fst p))))
        (unary r) (pair (unary n) (encodeList id ((List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i)).map
          (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)))) =
        ofFnUnaryWord (fun _ => [true]) (unary r) := by
      rw [ofFnUnaryWithWord_eq, ofFnUnaryWord_eq]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        have hi_r : i < r := by simpa [List.length_map, List.length_finRange] using hi1
        simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, fst_pair, sndWord_pair]
        rw [listGetWord_encodeList i _ (by simp; exact hi_r)]
        simp only [List.getElem_map, List.getElem_ofFn]
        have hval := (isValidRowWord_eq_true_iff n
          (encodeRow n (P.A ⟨i, hi_r⟩) (P.B ⟨i, hi_r⟩) (P.rhs ⟨i, hi_r⟩))).mpr
          (by rw [decodeRow_encodeRow]; rfl)
        have hsub : isValidRowWord (unary n) (encodeRow n (P.A ⟨i, hi_r⟩) (P.B ⟨i, hi_r⟩) (P.rhs ⟨i, hi_r⟩)) =
            [true] := by
          unfold isValidRowWord at hval ⊢
          dsimp only at hval ⊢
          split at hval
          · split at hval
            · split
              · rfl
              · simp_all
            · simp at hval
          · simp at hval
        exact hsub
    simp only [hun, hur, hlist, hlen, hchk, Bool.and_true, beq_self_eq_true, ↓reduceIte,
      List.isEmpty_cons, Bool.not_false]

theorem isValidPackedRowsWord_iff_exists (w : Word) :
    (!(isValidPackedRowsWord w).isEmpty) = true ↔
      ∃ (n r : ℕ) (P : Rows n r), w = encodePackedRows ⟨n, r, P⟩ := by
  rw [isValidPackedRowsWord_eq_true_iff, Option.isSome_iff_exists]
  constructor
  · rintro ⟨⟨n, r, P⟩, h⟩
    exact ⟨n, r, P, (decodePackedRows_eq_some_iff w ⟨n, r, P⟩).mp h⟩
  · rintro ⟨n, r, P, rfl⟩
    exact ⟨⟨n, r, P⟩, decodePackedRows_encodePackedRows n r P⟩

theorem polyTime_isValidPackedRows (kit : PolyTimeKit) {fw : Word → Word}
    (hw : TMPolyTime fw) : TMPolyTime (fun x => isValidPackedRowsWord (fw x)) := by
  have hpair := polyTime_isPair3 kit hw
  have hwn := polyTime_fst3 kit hw
  have hwr := polyTime_snd3 kit hw
  have hwrows := polyTime_thd3 kit hw
  have hcell : TMPolyTime (fun p =>
      isValidRowWord (fst (fst p)) (listGetWord (sndWord p) (sndWord (fst p)))) :=
    polyTime_isValidRow kit (kit.comp kit.fst kit.fst)
      (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
  have hchk := polyTime_ofFnUnaryWith2 kit hcell hwr (kit.pair_fun hwn hwrows)
  have hall := polyTime_ofFnUnary kit (kit.const [true]) hwr
  have hcond := polyTime_and kit
    (polyTime_and kit
      (polyTime_and kit
        (polyTime_and kit (polyTime_isValidUnary kit hwn) (polyTime_isValidUnary kit hwr))
        (polyTime_isValidList kit (kit.const [true]) hwrows))
      (kit.wordEq (polyTime_listLengthUnary kit hwrows) hwr))
    (kit.wordEq hchk hall)
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hpair (kit.ite hcond (kit.const [true]) (kit.const [])) (kit.const []))
  unfold isValidPackedRowsWord
  dsimp only [fst3, snd3, thd3]
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-- Validate an encoded `Master.encodeSSInstance` word, matching `(Master.decodeSSInstance w).isSome`. -/
def isValidSSInstanceWord (w : Word) : Word :=
  if isPair3 w then
    let wn := fst3 w
    let wt := snd3 w
    let was := thd3 w
    if !(isValidUnaryWord wn).isEmpty &&
       !(isValidNatWord wt).isEmpty &&
       !(isValidListWord isValidNatWord was).isEmpty &&
       (listLengthUnaryWord was == wn) then
      [true]
    else []
  else []

theorem isValidSSInstanceWord_eq_true_iff (w : Word) :
    (!(isValidSSInstanceWord w).isEmpty) = true ↔ (SLC.Master.decodeSSInstance w).isSome := by
  unfold isValidSSInstanceWord
  constructor
  · intro h
    by_cases hp : isPair3 w = true
    · rw [if_pos hp] at h
      obtain ⟨wn, wt, was, rfl⟩ := (isPair3_iff w).mp hp
      simp only [fst3_pair3, snd3_pair3, thd3_pair3] at h
      split at h
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        rcases hcond with ⟨⟨⟨hun, hnt⟩, hnas⟩, hlen⟩
        obtain ⟨n, hwn⟩ := Option.isSome_iff_exists.mp ((isValidUnaryWord_eq_true_iff wn).mp hun)
        obtain ⟨target, hwt⟩ := Option.isSome_iff_exists.mp ((isValidNatWord_eq_true_iff wt).mp hnt)
        obtain ⟨as, hwas⟩ := Option.isSome_iff_exists.mp
          ((isValidListWord_iff_decodeList_isSome decodeNat_eq_some_iff isValidNatWord
            isValidNatWord_eq_true_iff was).mp hnas)
        have hwas_eq := (decodeList_eq_some_iff decodeNat_eq_some_iff was as).mp hwas
        have hlen_as : as.length = n := by
          rw [hwas_eq, encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map] at hlen
          have hwn_eq := (decodeUnary_eq_some_iff wn n).mp hwn
          rw [hwn_eq] at hlen
          exact unary_injective hlen
        unfold SLC.Master.decodeSSInstance
        simp only [unpair_pair, hwn, hwt, hwas, dif_pos hlen_as, Option.isSome_some]
      · simp at h
    · simp [hp] at h
  · intro hs
    obtain ⟨I, hdec⟩ := Option.isSome_iff_exists.mp hs
    have hweq := (SLC.Master.decodeSSInstance_eq_some_iff w I).mp hdec
    subst hweq
    unfold SLC.Master.encodeSSInstance
    have hp : isPair3 (pair (unary I.n)
        (pair (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a)))) = true :=
      (isPair3_iff _).mpr ⟨_, _, _, rfl⟩
    rw [if_pos hp, fst3_pair3, snd3_pair3, thd3_pair3]
    have hun : (!(isValidUnaryWord (unary I.n)).isEmpty) = true :=
      (isValidUnaryWord_eq_true_iff _).mpr (by simp)
    have hnt : (!(isValidNatWord (encodeNat I.target)).isEmpty) = true :=
      (isValidNatWord_eq_true_iff _).mpr (by simp)
    have hnas : (!(isValidListWord isValidNatWord (encodeList encodeNat (List.ofFn I.a))).isEmpty) = true :=
      (isValidListWord_iff_decodeList_isSome decodeNat_eq_some_iff isValidNatWord
        isValidNatWord_eq_true_iff _).mpr (by rw [decodeList_encodeList decodeNat_encodeNat]; rfl)
    have hlen : listLengthUnaryWord (encodeList encodeNat (List.ofFn I.a)) = unary I.n := by
      rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, List.length_ofFn]
    simp [hun, hnt, hnas, hlen]

theorem isValidSSInstanceWord_iff_exists (w : Word) :
    (!(isValidSSInstanceWord w).isEmpty) = true ↔
      ∃ I : SLC.SubsetRows.FiniteInstance, w = SLC.Master.encodeSSInstance I := by
  rw [isValidSSInstanceWord_eq_true_iff, Option.isSome_iff_exists]
  constructor
  · rintro ⟨I, h⟩
    exact ⟨I, (SLC.Master.decodeSSInstance_eq_some_iff w I).mp h⟩
  · rintro ⟨I, rfl⟩
    exact ⟨I, SLC.Master.decodeSSInstance_encodeSSInstance I⟩

theorem polyTime_isValidSSInstance (kit : PolyTimeKit) {fw : Word → Word}
    (hw : TMPolyTime fw) : TMPolyTime (fun x => isValidSSInstanceWord (fw x)) := by
  have hp := polyTime_isPair3 kit hw
  have hwn := polyTime_fst3 kit hw
  have hwt := polyTime_snd3 kit hw
  have hwas := polyTime_thd3 kit hw
  have hcond := polyTime_and kit
    (polyTime_and kit
      (polyTime_and kit (polyTime_isValidUnary kit hwn) (polyTime_isValidNat kit hwt))
      (polyTime_isValidList kit (polyTime_isValidNat kit kit.id) hwas))
    (kit.wordEq (polyTime_listLengthUnary kit hwas) hwn)
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hp (kit.ite hcond (kit.const [true]) (kit.const [])) (kit.const []))
  unfold isValidSSInstanceWord
  dsimp only [fst3, snd3, thd3]
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-! ### Unary Arithmetic and Bounded Binary-to-Unary Helpers -/

def unaryMulStep (wb s : Word) : Word :=
  let acc := fst s
  let rem := sndWord s
  if rem.isEmpty then s else pair (wb ++ acc) rem.tail

def unaryMulWord (wa wb : Word) : Word :=
  fst (((unaryMulStep wb)^[wa.length]) (pair [] wa))

private theorem unaryMulStep_iter (wb acc : Word) (k t : ℕ) (ht : t ≤ k) :
    ((unaryMulStep wb)^[t]) (pair acc (unary k)) =
      pair ((List.replicate t wb).flatten ++ acc) (unary (k - t)) := by
  induction t generalizing acc with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih acc (by omega)]
    unfold unaryMulStep
    dsimp only
    rw [fst_pair, sndWord_pair]
    have hsub : k - t = (k - (t + 1)) + 1 := by omega
    have hne : (unary (k - t)).isEmpty = false := by
      rw [hsub, unary, List.replicate_succ']; simp
    rw [if_neg (by simp [hne])]
    have htail : (unary (k - t)).tail = unary (k - (t + 1)) := by
      rw [hsub, unary, List.replicate_succ]; simp [unary]
    rw [htail, List.replicate_succ, List.flatten_cons, List.append_assoc]

theorem unaryMulWord_unary (a b : ℕ) :
    unaryMulWord (unary a) (unary b) = unary (a * b) := by
  unfold unaryMulWord
  rw [length_unary, unaryMulStep_iter (unary b) [] a a le_rfl, fst_pair, List.append_nil]
  induction a with
  | zero => simp [unary]
  | succ a ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.succ_mul, Nat.add_comm]
    simp only [unary, ← List.replicate_add]

theorem polyTime_unaryMul (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => unaryMulWord (fa x) (fb x)) := by
  let step3 : Word → Word := fun s =>
    let wb := fst3 s
    let acc := snd3 s
    let rem := thd3 s
    if rem.isEmpty then s else pair3 wb (wb ++ acc) rem.tail
  have hstep3 : TMPolyTime step3 := by
    have hwb := polyTime_fst3 kit kit.id
    have hacc := polyTime_snd3 kit kit.id
    have hrem := polyTime_thd3 kit kit.id
    have hnext := polyTime_pair3 kit hwb (kit.append hwb hacc) (kit.comp kit.tail hrem)
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty hrem) kit.id hnext)
    dsimp only [step3]
    simp only [not_isEmpty_ite_bool]
  have hrel : ∀ x t acc rem,
      (step3^[t]) (pair3 (fb x) acc rem) =
        pair3 (fb x) (fst (((unaryMulStep (fb x))^[t]) (pair acc rem)))
          (sndWord (((unaryMulStep (fb x))^[t]) (pair acc rem))) := by
    intro x t
    induction t with
    | zero => intro acc rem; simp [fst_pair, sndWord_pair]
    | succ t ih =>
      intro acc rem
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      dsimp only [step3]
      unfold unaryMulStep
      dsimp only
      rw [fst3_pair3, snd3_pair3, thd3_pair3]
      split
      · rfl
      · simp only [fst_pair, sndWord_pair]
  obtain ⟨ca, ka, hba⟩ := tmpoly_length_bound ha
  obtain ⟨cb, kb, hbb⟩ := tmpoly_length_bound hb
  have hbound : TMPolyBound (fun m =>
      2 * _root_.Complexity.powerBound cb kb m +
      2 * (_root_.Complexity.powerBound ca ka m * _root_.Complexity.powerBound cb kb m) +
      _root_.Complexity.powerBound ca ka m + 4) :=
    polyBound_addConst
      (polyBound_add
        (polyBound_add (polyBound_constMul 2 (polyBound_power cb kb))
          (polyBound_constMul 2 (polyBound_mul (polyBound_power ca ka) (polyBound_power cb kb))))
        (polyBound_power ca ka))
      4
  have hloop : TMPolyTime (fun x => (step3^[(fa x).length]) (pair3 (fb x) [] (fa x))) := by
    refine kit.boundedLoop (polyTime_pair3 kit hb (kit.const []) ha) hstep3
      (kit.comp kit.unaryLen ha) hbound ?_
    intro x i hi
    have hlen_inv : ∀ t ≤ (fa x).length,
        (fst3 ((step3^[t]) (pair3 (fb x) [] (fa x)))).length ≤ (fb x).length ∧
        (snd3 ((step3^[t]) (pair3 (fb x) [] (fa x)))).length ≤ t * (fb x).length ∧
        (thd3 ((step3^[t]) (pair3 (fb x) [] (fa x)))).length ≤ (fa x).length ∧
        ∃ a b c, (step3^[t]) (pair3 (fb x) [] (fa x)) = pair3 a b c := by
      intro t ht
      induction t with
      | zero =>
        exact ⟨by simp [fst3_pair3], by simp [snd3_pair3], by simp [thd3_pair3],
          fb x, [], fa x, rfl⟩
      | succ t ih =>
        obtain ⟨h1, h2, h3, a, b, c, habc⟩ := ih (by omega)
        rw [habc] at h1 h2 h3
        simp only [fst3_pair3, snd3_pair3, thd3_pair3] at h1 h2 h3
        rw [Function.iterate_succ_apply', habc]
        dsimp only [step3]
        rw [fst3_pair3, snd3_pair3, thd3_pair3]
        split
        · exact ⟨by rw [fst3_pair3]; exact h1,
            by rw [snd3_pair3]; exact h2.trans (Nat.mul_le_mul_right _ (Nat.le_succ t)),
            by rw [thd3_pair3]; exact h3, a, b, c, rfl⟩
        · rw [fst3_pair3, snd3_pair3, thd3_pair3, List.length_append, List.length_tail]
          refine ⟨h1, ?_, by omega, a, a ++ b, c.tail, rfl⟩
          calc a.length + b.length ≤ (fb x).length + t * (fb x).length := by omega
            _ = (t + 1) * (fb x).length := by ring
    obtain ⟨h1, h2, h3, a, b, c, habc⟩ := hlen_inv i hi
    rw [habc] at h1 h2 h3 ⊢
    simp only [fst3_pair3, snd3_pair3, thd3_pair3] at h1 h2 h3
    rw [length_pair3]
    have hax := hba x
    have hbx := hbb x
    have hmul : b.length ≤ _root_.Complexity.powerBound ca ka x.length *
        _root_.Complexity.powerBound cb kb x.length := by
      calc b.length ≤ i * (fb x).length := h2
        _ ≤ (fa x).length * (fb x).length := Nat.mul_le_mul_right _ hi
        _ ≤ _root_.Complexity.powerBound ca ka x.length *
            _root_.Complexity.powerBound cb kb x.length := Nat.mul_le_mul hax hbx
    omega
  refine tmpoly_congr (fun x => ?_) (polyTime_snd3 kit hloop)
  rw [hrel, snd3_pair3]
  rfl

def unaryHalfStep (s : Word) : Word :=
  let acc := fst s
  let rem := sndWord s
  if rem.isEmpty || rem.tail.isEmpty then s
  else pair (true :: acc) rem.tail.tail

def unaryHalfWord (w : Word) : Word :=
  fst ((unaryHalfStep^[w.length]) (pair [] w))

private theorem unaryHalfStep_iter (acc : Word) (k : ℕ) :
    ∀ t, k / 2 ≤ t →
      (unaryHalfStep^[t]) (pair acc (unary k)) =
        pair (List.replicate (k / 2) true ++ acc) (unary (k % 2)) := by
  suffices h : ∀ m (acc : Word) (k t : ℕ), k ≤ m → k / 2 ≤ t →
      (unaryHalfStep^[t]) (pair acc (unary k)) =
        pair (List.replicate (k / 2) true ++ acc) (unary (k % 2)) from
    fun t ht => h k acc k t le_rfl ht
  intro m
  induction m with
  | zero =>
    intro acc k t hk _
    have hk0 : k = 0 := by omega
    subst hk0
    induction t with
    | zero => simp [unary]
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih (by simp)]
      unfold unaryHalfStep; dsimp only; rw [fst_pair, sndWord_pair]; rfl
  | succ m ih =>
    intro acc k t hk ht
    rcases Nat.lt_or_ge k 2 with hlt | hge
    · have hk0 : k / 2 = 0 := Nat.div_eq_of_lt hlt
      have hkmod : k % 2 = k := Nat.mod_eq_of_lt hlt
      rw [hk0, hkmod]
      induction t with
      | zero => simp
      | succ t ih' =>
        rw [Function.iterate_succ_apply', ih' (by rw [hk0]; exact Nat.zero_le _)]
        unfold unaryHalfStep; dsimp only; rw [fst_pair, sndWord_pair]
        have htail : (unary k).tail.isEmpty = true := by
          rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> rfl
        simp [htail]
    · have hk2 : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
      obtain ⟨k', rfl⟩ := hk2
      have ht_pos : ∃ t', t = t' + 1 := by
        cases t with
        | zero => omega
        | succ t' => exact ⟨t', rfl⟩
      obtain ⟨t', rfl⟩ := ht_pos
      rw [Function.iterate_succ_apply]
      have hstep : unaryHalfStep (pair acc (unary (k' + 2))) = pair (true :: acc) (unary k') := by
        unfold unaryHalfStep; dsimp only; rw [fst_pair, sndWord_pair]
        have hrep : unary (k' + 2) = true :: true :: unary k' := by
          simp [unary, List.replicate_succ]
        rw [hrep]
        rfl
      rw [hstep, ih (true :: acc) k' t' (by omega) (by omega)]
      have hdiv : (k' + 2) / 2 = k' / 2 + 1 := by omega
      have hmod : (k' + 2) % 2 = k' % 2 := by omega
      rw [hdiv, hmod, List.replicate_succ', List.append_assoc]
      rfl

theorem unaryHalfWord_unary (k : ℕ) : unaryHalfWord (unary k) = unary (k / 2) := by
  unfold unaryHalfWord
  rw [length_unary, unaryHalfStep_iter [] k k (Nat.div_le_self k 2), fst_pair, List.append_nil]
  rfl

theorem polyTime_unaryHalf (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => unaryHalfWord (f x)) := by
  have hstep : TMPolyTime unaryHalfStep := by
    have hstop := polyTime_or kit (kit.comp kit.isEmpty kit.snd)
      (kit.comp kit.isEmpty (kit.comp kit.tail kit.snd))
    have hnext := kit.pair_fun (kit.comp (kit.cons true) kit.fst)
      (kit.comp kit.tail (kit.comp kit.tail kit.snd))
    refine tmpoly_congr (fun s => ?_) (kit.ite hstop kit.id hnext)
    unfold unaryHalfStep; dsimp only; simp only [not_isEmpty_ite_bool]
  obtain ⟨c, k, hb⟩ := tmpoly_length_bound hf
  have hloop : TMPolyTime (fun x => (unaryHalfStep^[(f x).length]) (pair [] (f x))) := by
    refine kit.boundedLoop (kit.pair_fun (kit.const []) hf) hstep (kit.comp kit.unaryLen hf)
      (polyBound_addConst (polyBound_constMul 3 (polyBound_power c k)) 2) ?_
    intro x i hi
    have hinv : ∀ t, (fst ((unaryHalfStep^[t]) (pair [] (f x)))).length ≤ t ∧
        (sndWord ((unaryHalfStep^[t]) (pair [] (f x)))).length ≤ (f x).length ∧
        ∃ a b, (unaryHalfStep^[t]) (pair [] (f x)) = pair a b := by
      intro t
      induction t with
      | zero => exact ⟨by rw [Function.iterate_zero_apply, fst_pair]; simp,
          by rw [Function.iterate_zero_apply, sndWord_pair], [], f x, rfl⟩
      | succ t ih =>
        obtain ⟨h1, h2, a, b, hab⟩ := ih
        rw [hab] at h1 h2
        simp only [fst_pair, sndWord_pair] at h1 h2
        rw [Function.iterate_succ_apply', hab]
        unfold unaryHalfStep; dsimp only; rw [fst_pair, sndWord_pair]
        split
        · exact ⟨by rw [fst_pair]; omega, by rw [sndWord_pair]; exact h2, a, b, rfl⟩
        · rw [fst_pair, sndWord_pair, List.length_cons, List.length_tail, List.length_tail]
          exact ⟨by omega, by omega, true :: a, b.tail.tail, rfl⟩
    obtain ⟨h1, h2, a, b, hab⟩ := hinv i
    rw [hab] at h1 h2 ⊢
    simp only [fst_pair, sndWord_pair] at h1 h2
    rw [length_pair]
    have hx := hb x
    omega
  exact kit.comp (g := fst) (f := fun x => (unaryHalfStep^[(f x).length]) (pair [] (f x)))
    kit.fst hloop

/-- Bounded binary-to-unary conversion: given unary bound `boundU` and `wn = encodeNat k` with
`k ≤ boundU.length`, outputs `unary k`. -/
def natToUnaryStep (s : Word) : Word :=
  let wn := fst s
  let acc := sndWord s
  if natEqWord (unaryToEncodeNatWord acc) wn == [true] then s
  else pair wn (true :: acc)

def natToUnaryBoundedWord (boundU wn : Word) : Word :=
  sndWord ((natToUnaryStep^[boundU.length]) (pair wn []))

private theorem natToUnaryStep_iter (k : ℕ) (t : ℕ) :
    (natToUnaryStep^[t]) (pair (encodeNat k) []) = pair (encodeNat k) (unary (min t k)) := by
  induction t with
  | zero => simp [unary]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold natToUnaryStep; dsimp only; rw [fst_pair, sndWord_pair, unaryToEncodeNatWord_unary,
      natEqWord_encodeNat]
    by_cases ht : min t k = k
    · have hmin : min (t + 1) k = k := by omega
      simp [ht, hmin]
    · have hlt : min t k < k := by omega
      have hmin : min (t + 1) k = min t k + 1 := by omega
      have hne : decide (min t k = k) = false := decide_eq_false (by omega)
      simp only [hne, boolWord_false, beq_self_eq_true]
      have hcond : (([] : Word) == [true]) = false := rfl
      rw [if_neg (by simp [hcond]), hmin]
      simp [unary, List.replicate_succ]

theorem natToUnaryBoundedWord_eq (B k : ℕ) (hk : k ≤ B) :
    natToUnaryBoundedWord (unary B) (encodeNat k) = unary k := by
  unfold natToUnaryBoundedWord
  rw [length_unary, natToUnaryStep_iter, sndWord_pair, Nat.min_eq_right hk]

theorem polyTime_natToUnaryBounded (kit : PolyTimeKit) {fB fn : Word → Word}
    (hB : TMPolyTime fB) (hn : TMPolyTime fn) :
    TMPolyTime (fun x => natToUnaryBoundedWord (fB x) (fn x)) := by
  have hstep : TMPolyTime natToUnaryStep := by
    have hcond := kit.wordEq
      (polyTime_natEq kit (polyTime_unaryToEncodeNat kit kit.snd) kit.fst)
      (kit.const [true])
    have hnext := kit.pair_fun kit.fst (kit.comp (kit.cons true) kit.snd)
    refine tmpoly_congr (fun s => ?_) (kit.ite hcond kit.id hnext)
    unfold natToUnaryStep; dsimp only; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  obtain ⟨cB, kB, hbB⟩ := tmpoly_length_bound hB
  obtain ⟨cn, kn, hbn⟩ := tmpoly_length_bound hn
  have hloop : TMPolyTime (fun x => (natToUnaryStep^[(fB x).length]) (pair (fn x) [])) := by
    refine kit.boundedLoop (kit.pair_fun hn (kit.const [])) hstep (kit.comp kit.unaryLen hB)
      (polyBound_addConst
        (polyBound_add (polyBound_constMul 2 (polyBound_power cn kn)) (polyBound_power cB kB)) 2) ?_
    intro x i hi
    have hinv : ∀ t, (fst ((natToUnaryStep^[t]) (pair (fn x) []))) = fn x ∧
        (sndWord ((natToUnaryStep^[t]) (pair (fn x) []))).length ≤ t ∧
        ∃ b, (natToUnaryStep^[t]) (pair (fn x) []) = pair (fn x) b := by
      intro t
      induction t with
      | zero => exact ⟨by simp [fst_pair], by simp [sndWord_pair], [], rfl⟩
      | succ t ih =>
        obtain ⟨h1, h2, b, hab⟩ := ih
        rw [hab] at h1 h2
        simp only [fst_pair, sndWord_pair] at h1 h2
        rw [Function.iterate_succ_apply', hab]
        unfold natToUnaryStep; dsimp only; rw [fst_pair, sndWord_pair]
        split
        · exact ⟨by rw [fst_pair], by rw [sndWord_pair]; omega, b, rfl⟩
        · exact ⟨by rw [fst_pair], by rw [sndWord_pair, List.length_cons]; omega, true :: b, rfl⟩
    obtain ⟨h1, h2, b, hab⟩ := hinv i
    rw [hab] at h1 h2 ⊢
    simp only [sndWord_pair] at h2
    rw [length_pair]
    have hnx := hbn x
    have hBx := hbB x
    omega
  exact kit.comp (g := sndWord) (f := fun x => (natToUnaryStep^[(fB x).length]) (pair (fn x) []))
    kit.snd hloop

/-! ### Insertion Sort on `encodeList` of `(key, value)` Pairs -/

def insertByKey (elem : Word) : List Word → List Word
  | [] => [elem]
  | h :: t =>
    if !(natLtWord (fst elem) (fst h)).isEmpty then elem :: h :: t
    else h :: insertByKey elem t

def insertPass1Step (s : Word) : Word :=
  let elem := fst4 s
  let pref := snd4 s
  let rem := thd4 s
  let ins := fth4 s
  if !ins.isEmpty || rem.isEmpty then s
  else if (unpair rem).isSome then
    let h := fst rem
    if !(natLtWord (fst elem) (fst h)).isEmpty then
      pair4 elem pref (pair elem rem) [true]
    else
      pair4 elem (pair h pref) (sndWord rem) []
  else pair4 [] [] [] [true]

def insertSortedWord (elem list : Word) : Word :=
  let s1 := (insertPass1Step^[list.length]) (pair4 elem [] list [])
  let pref := snd4 s1
  let rem := thd4 s1
  let ins := fth4 s1
  let rem' := if ins.isEmpty then pair elem [] else rem
  sndWord ((listRevAppendStep^[list.length]) (pair pref rem'))

private theorem insertPass1Step_stop (elem pref rem ins : Word)
    (h : (!ins.isEmpty || rem.isEmpty) = true) (t : ℕ) :
    (insertPass1Step^[t]) (pair4 elem pref rem ins) = pair4 elem pref rem ins := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold insertPass1Step; dsimp only
    rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4, if_pos h]

private theorem insertPass1Step_encodeList (elem : Word) (k : ℕ) (pref rem : List Word)
    (hk : rem.length ≤ k) :
    ∃ (p' r' : List Word) (ins : Word),
      (insertPass1Step^[k]) (pair4 elem (encodeList id pref) (encodeList id rem) []) =
        pair4 elem (encodeList id p') (encodeList id r') ins ∧
      (ins = [] ∨ ∃ r0, ins = [true] ∧ r' = elem :: r0) ∧
      (p'.reverse ++ (if ins.isEmpty then [elem] else r')) = pref.reverse ++ insertByKey elem rem ∧
      (encodeList id p').length + (encodeList id r').length ≤
        (encodeList id pref).length + (encodeList id rem).length +
          (if ins.isEmpty then 0 else 2 * elem.length + 2) := by
  induction k generalizing pref rem with
  | zero =>
    have hrem0 : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hrem0
    refine ⟨pref, [], [], rfl, Or.inl rfl, by simp [insertByKey], by simp⟩
  | succ k ih =>
    cases rem with
    | nil =>
      rw [encodeList_nil, insertPass1Step_stop elem (encodeList id pref) [] [] (by simp)]
      refine ⟨pref, [], [], rfl, Or.inl rfl, by simp [insertByKey], by simp⟩
    | cons h t =>
      rw [Function.iterate_succ_apply]
      simp only [encodeList_cons, id_eq]
      have hne : (pair h (encodeList id t)).isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
      have hstep_base : insertPass1Step (pair4 elem (encodeList id pref) (pair h (encodeList id t)) []) =
          if !(natLtWord (fst elem) (fst h)).isEmpty then
            pair4 elem (encodeList id pref) (pair elem (pair h (encodeList id t))) [true]
          else
            pair4 elem (pair h (encodeList id pref)) (encodeList id t) [] := by
        unfold insertPass1Step; dsimp only
        rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4, List.isEmpty_nil, Bool.not_true,
          hne, Bool.false_or, if_neg Bool.false_ne_true, unpair_pair, Option.isSome_some,
          if_pos rfl, fst_pair, sndWord_pair]
      rw [hstep_base]
      by_cases hlt : (!(natLtWord (fst elem) (fst h)).isEmpty) = true
      · rw [if_pos hlt, insertPass1Step_stop _ _ _ _ (by simp)]
        refine ⟨pref, elem :: h :: t, [true], rfl, Or.inr ⟨h :: t, rfl, rfl⟩, ?_, ?_⟩
        · simp [insertByKey, hlt]
        · simp only [encodeList_cons, id_eq, length_pair, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte]
          omega
      · have hltf : (!(natLtWord (fst elem) (fst h)).isEmpty) = false := Bool.eq_false_iff.mpr hlt
        rw [if_neg (by simp [hltf])]
        have ht_len : t.length ≤ k := by simp at hk; omega
        have hcons : pair h (encodeList id pref) = encodeList id (h :: pref) := rfl
        rw [hcons]
        obtain ⟨p', r', ins, heq, hins, hres, hlen⟩ := ih (h :: pref) t ht_len
        refine ⟨p', r', ins, heq, hins, ?_, ?_⟩
        · rw [hres]
          simp [insertByKey, hltf]
        · refine hlen.trans ?_
          simp only [encodeList_cons, id_eq, length_pair]
          omega

theorem length_insertPass1Step_iter_le (elem0 list0 : Word) (i : ℕ) :
    (fst4 ((insertPass1Step^[i]) (pair4 elem0 [] list0 []))).length ≤ elem0.length ∧
    (snd4 ((insertPass1Step^[i]) (pair4 elem0 [] list0 []))).length +
      (thd4 ((insertPass1Step^[i]) (pair4 elem0 [] list0 []))).length ≤
        list0.length +
          (if (fth4 ((insertPass1Step^[i]) (pair4 elem0 [] list0 []))).isEmpty then 0
           else 2 * elem0.length + 2) ∧
    (fth4 ((insertPass1Step^[i]) (pair4 elem0 [] list0 []))).length ≤ 1 ∧
    ∃ a b c d, (insertPass1Step^[i]) (pair4 elem0 [] list0 []) = pair4 a b c d := by
  induction i with
  | zero =>
    exact ⟨by simp [fst4_pair4], by simp [snd4_pair4, thd4_pair4, fth4_pair4], by simp [fth4_pair4],
      elem0, [], list0, [], rfl⟩
  | succ i ih =>
    rcases ih with ⟨h1, h2, h3, a, b, c, d, habcd⟩
    rw [habcd] at h1 h2 h3
    simp only [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4] at h1 h2 h3
    rw [Function.iterate_succ_apply', habcd]
    unfold insertPass1Step; dsimp only; rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4]
    split
    · exact ⟨by rw [fst4_pair4]; exact h1, by rw [snd4_pair4, thd4_pair4, fth4_pair4]; exact h2,
        by rw [fth4_pair4]; exact h3, a, b, c, d, rfl⟩
    · rename_i hnot
      have hd0 : d = [] := by
        have h1' : (!d.isEmpty || c.isEmpty) = false := Bool.eq_false_iff.mpr hnot
        simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h1'
        exact List.isEmpty_iff.mp h1'.1
      subst hd0
      simp only [List.isEmpty_nil, ↓reduceIte, Nat.add_zero] at h2
      cases hu : unpair c with
      | none =>
        simp only [hu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4]
        exact ⟨by simp, by simp, by simp, [], [], [], [true], rfl⟩
      | some p =>
        have hp := pair_of_unpair hu
        have hc_len : c.length = 2 * p.1.length + 2 + p.2.length := by rw [hp, length_pair]
        have hfc : fst c = p.1 := by rw [hp, fst_pair]
        have hsc : sndWord c = p.2 := by rw [hp, sndWord_pair]
        simp only [hu, Option.isSome_some, ↓reduceIte, hfc, hsc]
        split
        · rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4, length_pair]
          exact ⟨h1, by simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]; omega,
            by simp, a, b, pair a c, [true], rfl⟩
        · rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4, length_pair]
          exact ⟨h1, by simp only [List.isEmpty_nil, ↓reduceIte, Nat.add_zero]; omega,
            by simp, a, pair p.1 b, p.2, [], rfl⟩

private theorem isEmpty_ite_bool (b : Bool) :
    (if b then ([true] : Word) else []).isEmpty = !b := by
  cases b <;> rfl

theorem length_insertSortedWord_le (elem list : Word) :
    (insertSortedWord elem list).length ≤ list.length + 2 * elem.length + 2 := by
  unfold insertSortedWord
  obtain ⟨_, hlen, _, a, b, c, d, habcd⟩ :=
    length_insertPass1Step_iter_le elem list list.length
  rw [habcd] at hlen ⊢
  simp only [snd4_pair4, thd4_pair4, fth4_pair4] at hlen ⊢
  have hrev := (length_listRevAppendStep_iter_le b
    (if d.isEmpty then pair elem [] else c) list.length).1
  by_cases hd : d.isEmpty = true
  · rw [if_pos hd] at hlen hrev ⊢
    rw [length_pair] at hrev
    simp only [List.length_nil] at hrev
    omega
  · have hdf : d.isEmpty = false := Bool.eq_false_iff.mpr hd
    rw [if_neg (by simp [hdf])] at hlen hrev ⊢
    omega

theorem insertSortedWord_encodeList (elem : Word) (xs : List Word) :
    insertSortedWord elem (encodeList id xs) = encodeList id (insertByKey elem xs) := by
  unfold insertSortedWord
  dsimp only
  have hlen : xs.length ≤ (encodeList id xs).length := length_encodeList_id_le_count
  obtain ⟨p', r', ins, heq, hins, hres, hlen_pr⟩ :=
    insertPass1Step_encodeList elem (encodeList id xs).length [] xs hlen
  have heq' : (insertPass1Step^[(encodeList id xs).length]) (pair4 elem [] (encodeList id xs) []) =
      pair4 elem (encodeList id p') (encodeList id r') ins := heq
  rw [heq', snd4_pair4, thd4_pair4, fth4_pair4]
  have hp_len : (encodeList id p').length ≤ (encodeList id xs).length := by
    rcases hins with rfl | ⟨r0, rfl, rfl⟩
    · simp at hlen_pr; omega
    · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, encodeList_cons, id_eq,
        length_pair, encodeList_nil, List.length_nil] at hlen_pr
      omega
  rcases hins with rfl | ⟨r0, rfl, rfl⟩
  · simp only [List.isEmpty_nil, ↓reduceIte]
    have hrem_eq : pair elem [] = encodeList id [elem] := rfl
    rw [hrem_eq, listRevAppendStep_encodeList _ p' [elem] hp_len, sndWord_pair]
    simp at hres
    rw [hres]
  · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [listRevAppendStep_encodeList _ p' (elem :: r0) hp_len, sndWord_pair]
    simp at hres
    rw [hres]

theorem polyTime_insertSorted (kit : PolyTimeKit) {fe fl : Word → Word}
    (he : TMPolyTime fe) (hl : TMPolyTime fl) :
    TMPolyTime (fun x => insertSortedWord (fe x) (fl x)) := by
  have hstep1 : TMPolyTime insertPass1Step := by
    have helem := polyTime_fst4 kit kit.id
    have hpref := polyTime_snd4 kit kit.id
    have hrem := polyTime_thd4 kit kit.id
    have hins := polyTime_fth4 kit kit.id
    have hstop := polyTime_or kit (polyTime_not kit (kit.comp kit.isEmpty hins))
      (kit.comp kit.isEmpty hrem)
    have hunpair := kit.comp kit.isPair hrem
    have hh := kit.comp kit.fst hrem
    have hlt := polyTime_natLt kit (kit.comp kit.fst helem) (kit.comp kit.fst hh)
    have hb1 := polyTime_pair4 kit helem hpref (kit.pair_fun helem hrem) (kit.const [true])
    have hb2 := polyTime_pair4 kit helem (kit.pair_fun hh hpref) (kit.comp kit.snd hrem) (kit.const [])
    have hbad := polyTime_pair4 kit (kit.const []) (kit.const []) (kit.const []) (kit.const [true])
    have hbranch := kit.ite hlt hb1 hb2
    refine tmpoly_congr (fun s => ?_) (kit.ite hstop kit.id (kit.ite hunpair hbranch hbad))
    unfold insertPass1Step
    dsimp only [fst4, snd4, thd4, fth4]
    simp only [not_isEmpty_ite_bool, isEmpty_ite_bool, not_isEmpty_boolWord, Bool.not_not]
  obtain ⟨ce, ke, hbe⟩ := tmpoly_length_bound he
  obtain ⟨cl, kl, hbl⟩ := tmpoly_length_bound hl
  have hbound1 : TMPolyBound (fun m =>
      2 * _root_.Complexity.powerBound ce ke m +
      2 * (_root_.Complexity.powerBound cl kl m + 2 * _root_.Complexity.powerBound ce ke m + 2) + 7) :=
    polyBound_addConst
      (polyBound_add (polyBound_constMul 2 (polyBound_power ce ke))
        (polyBound_constMul 2
          (polyBound_addConst
            (polyBound_add (polyBound_power cl kl) (polyBound_constMul 2 (polyBound_power ce ke))) 2)))
      7
  have hloop1 : TMPolyTime (fun x =>
      (insertPass1Step^[(fl x).length]) (pair4 (fe x) [] (fl x) [])) := by
    refine kit.boundedLoop (polyTime_pair4 kit he (kit.const []) hl (kit.const [])) hstep1
      (kit.comp kit.unaryLen hl) hbound1 ?_
    intro x i hi
    obtain ⟨h1, h2, h3, a, b, c, d, habcd⟩ := length_insertPass1Step_iter_le (fe x) (fl x) i
    rw [habcd] at h1 h2 h3 ⊢
    simp only [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4] at h1 h2 h3
    rw [length_pair4]
    have h2' : b.length + c.length ≤ (fl x).length + 2 * (fe x).length + 2 := by
      refine h2.trans ?_; split <;> omega
    have hex := hbe x
    have hlx := hbl x
    omega
  have hrem' : TMPolyTime (fun x =>
      if (fth4 ((insertPass1Step^[(fl x).length]) (pair4 (fe x) [] (fl x) []))).isEmpty then pair (fe x) []
      else thd4 ((insertPass1Step^[(fl x).length]) (pair4 (fe x) [] (fl x) []))) := by
    refine tmpoly_congr (fun x => ?_)
      (kit.ite (kit.comp kit.isEmpty (polyTime_fth4 kit hloop1))
        (kit.pair_fun he (kit.const [])) (polyTime_thd4 kit hloop1))
    simp only [not_isEmpty_ite_bool]
  have hrevStep : TMPolyTime listRevAppendStep := by
    have ha := kit.fst
    have hb := kit.snd
    have hnext := kit.pair_fun (kit.comp kit.snd ha) (kit.pair_fun (kit.comp kit.fst ha) hb)
    have hbad := kit.const (pair [] [])
    refine tmpoly_congr (fun s => ?_)
      (kit.ite (kit.comp kit.isEmpty ha) kit.id (kit.ite (kit.comp kit.isPair ha) hnext hbad))
    unfold listRevAppendStep
    dsimp only
    simp only [not_isEmpty_ite_bool]
  have hbound2 : TMPolyBound (fun m =>
      2 * (_root_.Complexity.powerBound cl kl m + 2 * _root_.Complexity.powerBound ce ke m + 2) + 2) :=
    polyBound_addConst
      (polyBound_constMul 2
        (polyBound_addConst
          (polyBound_add (polyBound_power cl kl) (polyBound_constMul 2 (polyBound_power ce ke))) 2))
      2
  have hloop2 : TMPolyTime (fun x =>
      (listRevAppendStep^[(fl x).length]) (pair (snd4 ((insertPass1Step^[(fl x).length]) (pair4 (fe x) [] (fl x) [])))
        (if (fth4 ((insertPass1Step^[(fl x).length]) (pair4 (fe x) [] (fl x) []))).isEmpty then pair (fe x) []
         else thd4 ((insertPass1Step^[(fl x).length]) (pair4 (fe x) [] (fl x) []))))) := by
    refine kit.boundedLoop (kit.pair_fun (polyTime_snd4 kit hloop1) hrem') hrevStep
      (kit.comp kit.unaryLen hl) hbound2 ?_
    intro x i hi
    obtain ⟨_, h2, _, a, b, c, d, habcd⟩ := length_insertPass1Step_iter_le (fe x) (fl x) (fl x).length
    rw [habcd] at h2 ⊢
    simp only [snd4_pair4, thd4_pair4, fth4_pair4] at h2 ⊢
    have hrev := (length_listRevAppendStep_iter_le b (if d.isEmpty then pair (fe x) [] else c) i)
    obtain ⟨hlen_rev, u, v, huv⟩ := hrev
    rw [huv] at hlen_rev ⊢
    simp only [fst_pair, sndWord_pair] at hlen_rev
    rw [length_pair]
    have hsum : b.length + (if d.isEmpty then pair (fe x) [] else c).length ≤
        (fl x).length + 2 * (fe x).length + 2 := by
      by_cases hd : d.isEmpty = true
      · rw [if_pos hd] at h2 ⊢
        rw [length_pair]
        simp only [List.length_nil] at *
        omega
      · have hdf : d.isEmpty = false := Bool.eq_false_iff.mpr hd
        rw [if_neg (by simp [hdf])] at h2 ⊢; omega
    have hex := hbe x
    have hlx := hbl x
    omega
  refine tmpoly_congr (fun x => ?_) (kit.comp kit.snd hloop2)
  unfold insertSortedWord
  rfl

def sortPairsStep (s : Word) : Word :=
  let rem := fst s
  let acc := sndWord s
  if rem.isEmpty then s
  else if (unpair rem).isSome then
    pair (sndWord rem) (insertSortedWord (fst rem) acc)
  else pair [] acc

def sortPairsWord (w : Word) : Word :=
  sndWord ((sortPairsStep^[w.length]) (pair w []))

private theorem sortPairsStep_encodeList (k : ℕ) (xs acc : List Word) (hk : xs.length ≤ k) :
    (sortPairsStep^[k]) (pair (encodeList id xs) (encodeList id acc)) =
      pair [] (encodeList id (xs.foldl (fun a elem => insertByKey elem a) acc)) := by
  induction k generalizing xs acc with
  | zero =>
    have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hxs; rfl
  | succ k ih =>
    cases xs with
    | nil =>
      rw [Function.iterate_succ_apply, encodeList_nil]
      have hstep : sortPairsStep (pair [] (encodeList id acc)) = pair [] (encodeList id acc) := by
        unfold sortPairsStep; dsimp only; rw [fst_pair, sndWord_pair]; rfl
      rw [hstep]
      exact ih [] acc (by simp)
    | cons h t =>
      rw [Function.iterate_succ_apply]
      simp only [encodeList_cons, id_eq, List.foldl_cons]
      have hne : (pair h (encodeList id t)).isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
      have hstep : sortPairsStep (pair (pair h (encodeList id t)) (encodeList id acc)) =
          pair (encodeList id t) (encodeList id (insertByKey h acc)) := by
        unfold sortPairsStep; dsimp only
        rw [fst_pair, sndWord_pair, hne, if_neg Bool.false_ne_true, unpair_pair, Option.isSome_some,
          if_pos rfl, fst_pair, sndWord_pair, insertSortedWord_encodeList]
      rw [hstep]
      exact ih t (insertByKey h acc) (by simp at hk; omega)

theorem sortPairsWord_encodeList (xs : List Word) :
    sortPairsWord (encodeList id xs) =
      encodeList id (xs.foldl (fun a elem => insertByKey elem a) []) := by
  unfold sortPairsWord
  have hnil : (encodeList id [] : Word) = [] := rfl
  rw [← hnil, sortPairsStep_encodeList (encodeList id xs).length xs [] length_encodeList_id_le_count,
    sndWord_pair]

theorem polyTime_sortPairs (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) :
    TMPolyTime (fun x => sortPairsWord (fw x)) := by
  have hstep : TMPolyTime sortPairsStep := by
    have hrem := kit.fst
    have hacc := kit.snd
    have hnext := kit.pair_fun (kit.comp kit.snd hrem)
      (polyTime_insertSorted kit (kit.comp kit.fst hrem) hacc)
    have hbad := kit.pair_fun (kit.const []) hacc
    refine tmpoly_congr (fun s => ?_)
      (kit.ite (kit.comp kit.isEmpty hrem) kit.id (kit.ite (kit.comp kit.isPair hrem) hnext hbad))
    unfold sortPairsStep
    dsimp only
    simp only [not_isEmpty_ite_bool]
  obtain ⟨c, k, hb⟩ := tmpoly_length_bound hw
  have hbound : TMPolyBound (fun m => 2 * _root_.Complexity.powerBound c k m + 2) :=
    polyBound_addConst (polyBound_constMul 2 (polyBound_power c k)) 2
  have hloop : TMPolyTime (fun x => (sortPairsStep^[(fw x).length]) (pair (fw x) [])) := by
    refine kit.boundedLoop (kit.pair_fun hw (kit.const [])) hstep (kit.comp kit.unaryLen hw) hbound ?_
    intro x i hi
    have hinv : ∀ t, (fst ((sortPairsStep^[t]) (pair (fw x) []))).length +
        (sndWord ((sortPairsStep^[t]) (pair (fw x) []))).length ≤ (fw x).length ∧
        ∃ a b, (sortPairsStep^[t]) (pair (fw x) []) = pair a b := by
      intro t
      induction t with
      | zero => exact ⟨by rw [Function.iterate_zero_apply, fst_pair, sndWord_pair]; simp, fw x, [], rfl⟩
      | succ t ih =>
        obtain ⟨hlen, a, b, hab⟩ := ih
        rw [hab] at hlen
        simp only [fst_pair, sndWord_pair] at hlen
        rw [Function.iterate_succ_apply', hab]
        unfold sortPairsStep; dsimp only; rw [fst_pair, sndWord_pair]
        split
        · exact ⟨by rw [fst_pair, sndWord_pair]; exact hlen, a, b, rfl⟩
        · cases hu : unpair a with
          | none =>
            simp only [hu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, fst_pair, sndWord_pair]
            exact ⟨by simp only [List.length_nil]; omega, [], b, rfl⟩
          | some p =>
            have hp := pair_of_unpair hu
            have ha_len : a.length = 2 * p.1.length + 2 + p.2.length := by rw [hp, length_pair]
            simp only [hu, Option.isSome_some, ↓reduceIte, fst_pair, sndWord_pair]
            rw [hp, fst_pair, sndWord_pair]
            have hins := length_insertSortedWord_le p.1 b
            exact ⟨by omega, p.2, insertSortedWord p.1 b, rfl⟩
    obtain ⟨hlen, a, b, hab⟩ := hinv i
    rw [hab] at hlen ⊢
    simp only [fst_pair, sndWord_pair] at hlen
    rw [length_pair]
    have hwx := hb x
    omega
  exact kit.comp (g := sndWord) kit.snd hloop

/-- Insertion by key on a typed list `(α)` tagged by `Encodable.encode`. -/
def insertByEncode {α : Type} [Encodable α] (a : α) : List α → List α
  | [] => [a]
  | h :: t => if Encodable.encode a < Encodable.encode h then a :: h :: t else h :: insertByEncode a t

theorem insertByEncode_perm {α : Type} [Encodable α] (a : α) (xs : List α) :
    List.Perm (insertByEncode a xs) (a :: xs) := by
  induction xs with
  | nil => simp [insertByEncode]
  | cons h t ih =>
    unfold insertByEncode
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons h ih).trans (List.Perm.swap a h t)

theorem pairwise_insertByEncode {α : Type} [Encodable α] (a : α) (xs : List α)
    (hs : xs.Pairwise (fun x y : α => Encodable.encode x ≤ Encodable.encode y)) :
    (insertByEncode a xs).Pairwise (fun x y : α => Encodable.encode x ≤ Encodable.encode y) := by
  induction xs with
  | nil => simp [insertByEncode]
  | cons h t ih =>
    unfold insertByEncode
    split
    · rename_i hlt
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hs⟩
      cases hy with
      | head => omega
      | tail _ hyt =>
        have hle := (List.pairwise_cons.mp hs).1 y hyt
        omega
    · rename_i hnot
      refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih (List.pairwise_cons.mp hs).2⟩
      have hmem := (insertByEncode_perm a t).mem_iff.mp hy
      cases hmem with
      | head => omega
      | tail _ hyt => exact (List.pairwise_cons.mp hs).1 y hyt

theorem foldl_insertByEncode_perm {α : Type} [Encodable α] (xs acc : List α) :
    List.Perm (xs.foldl (fun a x => insertByEncode x a) acc) (xs.reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => simp
  | cons h t ih =>
    rw [List.foldl_cons, List.reverse_cons, List.append_assoc]
    exact (ih (insertByEncode h acc)).trans (List.Perm.append_left _ (insertByEncode_perm h acc))

theorem foldl_insertByEncode_pairwise {α : Type} [Encodable α] (xs acc : List α)
    (hacc : acc.Pairwise (fun x y : α => Encodable.encode x ≤ Encodable.encode y)) :
    (xs.foldl (fun a x => insertByEncode x a) acc).Pairwise
      (fun x y : α => Encodable.encode x ≤ Encodable.encode y) := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons h t ih =>
    rw [List.foldl_cons]
    exact ih (insertByEncode h acc) (pairwise_insertByEncode h acc hacc)

theorem insertByKey_map {α : Type} [Encodable α] (f : α → Word)
    (hf : ∀ a, fst (f a) = encodeNat (Encodable.encode a)) (a : α) (xs : List α) :
    insertByKey (f a) (xs.map f) = (insertByEncode a xs).map f := by
  induction xs with
  | nil => simp [insertByKey, insertByEncode]
  | cons h t ih =>
    rw [List.map_cons]
    dsimp only [insertByKey, insertByEncode]
    rw [hf a, hf h, natLtWord_encodeNat]
    by_cases hlt : Encodable.encode a < Encodable.encode h
    · have ht1 : (!(boolWord (Encodable.encode a < Encodable.encode h)).isEmpty) = true := by
        simp [hlt, boolWord_true]
      simp [ht1, hlt]
    · have hf1 : (!(boolWord (Encodable.encode a < Encodable.encode h)).isEmpty) = false := by
        simp [hlt, boolWord_false]
      simp [hf1, hlt, ih]

private theorem perm_eq_of_encode_pairwise {α : Type} [Encodable α] :
    ∀ l₁ l₂ : List α,
      l₁.Pairwise (fun x y : α => Encodable.encode x ≤ Encodable.encode y) →
      l₂.Pairwise (fun x y : α => Encodable.encode x ≤ Encodable.encode y) →
      List.Perm l₁ l₂ → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, hp => False.elim (by simpa using hp.length_eq)
  | _ :: _, [], _, _, hp => False.elim (by simpa using hp.length_eq)
  | a :: t₁, b :: t₂, hp₁, hp₂, hp => by
    have ha_mem : a ∈ b :: t₂ := hp.subset (by simp)
    have hb_mem : b ∈ a :: t₁ := hp.symm.subset (by simp)
    have ha_le : Encodable.encode a ≤ Encodable.encode b := by
      cases hb_mem with
      | head => exact le_rfl
      | tail _ h => exact (List.pairwise_cons.mp hp₁).1 b h
    have hb_le : Encodable.encode b ≤ Encodable.encode a := by
      cases ha_mem with
      | head => exact le_rfl
      | tail _ h => exact (List.pairwise_cons.mp hp₂).1 a h
    have hab : a = b := Encodable.encode_injective (Nat.le_antisymm ha_le hb_le)
    subst hab
    congr 1
    exact perm_eq_of_encode_pairwise t₁ t₂ (List.pairwise_cons.mp hp₁).2
      (List.pairwise_cons.mp hp₂).2 (List.perm_cons _ |>.mp hp)

theorem sortPairsWord_map_eq_sortedUniv {α : Type} [Encodable α] [Fintype α]
    (f : α → Word) (hf : ∀ a, fst (f a) = encodeNat (Encodable.encode a))
    (xs : List α) (hnodup : xs.Nodup) (huniv : ∀ a : α, a ∈ xs) :
    sortPairsWord (encodeList f xs) = encodeList f (Encodable.sortedUniv α) := by
  rw [encodeList_eq_encodeList_id, sortPairsWord_encodeList]
  have hfold : ∀ (ys acc : List α),
      ((ys.map f).foldl (fun a elem => insertByKey elem a) (acc.map f)) =
        (ys.foldl (fun a x => insertByEncode x a) acc).map f := by
    intro ys
    induction ys with
    | nil => intro acc; rfl
    | cons h t ih =>
      intro acc
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, insertByKey_map f hf, ih]
  have hnil : ([] : List Word) = ([] : List α).map f := rfl
  rw [hnil, hfold xs [], ← encodeList_eq_encodeList_id]
  apply congrArg (encodeList f)
  set sortedXs := xs.foldl (fun a x => insertByEncode x a) []
  have hperm1 : List.Perm sortedXs xs := by
    have hp := foldl_insertByEncode_perm xs []
    rw [List.append_nil] at hp
    exact hp.trans (List.reverse_perm xs)
  have hnodup_s : sortedXs.Nodup := hperm1.nodup_iff.mpr hnodup
  have hperm_univ : List.Perm sortedXs (Encodable.sortedUniv α) := by
    refine (List.perm_ext_iff_of_nodup hnodup_s (Encodable.sortedUniv_nodup α)).mpr ?_
    intro a
    rw [hperm1.mem_iff]
    simp [huniv a, Encodable.mem_sortedUniv]
  have hp_s : sortedXs.Pairwise (fun x y : α => Encodable.encode x ≤ Encodable.encode y) :=
    foldl_insertByEncode_pairwise xs [] List.Pairwise.nil
  have hp_u : (Encodable.sortedUniv α).Pairwise
      (fun x y : α => Encodable.encode x ≤ Encodable.encode y) :=
    Finset.pairwise_sort (Finset.univ : Finset α) (Encodable.encode' α ⁻¹'o (· ≤ ·))
  exact perm_eq_of_encode_pairwise sortedXs (Encodable.sortedUniv α) hp_s hp_u hperm_univ

/-! ## 2. Subset-Sum Loop Compilers (`toLoop`, `depthLoop`, `pairLoop`, `Promise.out`) -/

/-! ### List Append / Flatten, `Nat.pair`, and Powers of `8` -/

def listAppendWord (wa wb : Word) : Word :=
  sndWord ((listRevAppendStep^[wa.length]) (pair (listRevWord wa) wb))

private theorem listRevWord_length_le (w : Word) : (listRevWord w).length ≤ w.length := by
  unfold listRevWord
  have h := (length_listRevStep_iter_le [] w w.length).1
  simp only [List.length_nil, Nat.zero_add] at h
  omega

theorem length_listAppendWord_le (wa wb : Word) :
    (listAppendWord wa wb).length ≤ wa.length + wb.length := by
  unfold listAppendWord
  have h1 := (length_listRevAppendStep_iter_le (listRevWord wa) wb wa.length).1
  have h2 := listRevWord_length_le wa
  omega

theorem listAppendWord_encodeList (xs ys : List Word) :
    listAppendWord (encodeList id xs) (encodeList id ys) = encodeList id (xs ++ ys) := by
  unfold listAppendWord
  rw [listRevWord_encodeList]
  have hlen : (encodeList id xs.reverse).length ≤ (encodeList id xs).length := by
    have h := listRevWord_length_le (encodeList id xs)
    rwa [listRevWord_encodeList] at h
  rw [listRevAppendStep_encodeList _ xs.reverse ys hlen, sndWord_pair, List.reverse_reverse]

theorem polyTime_listAppend (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => listAppendWord (fa x) (fb x)) := by
  have hrevStep : TMPolyTime listRevAppendStep := by
    have ha' := kit.fst
    have hb' := kit.snd
    have hnext := kit.pair_fun (kit.comp kit.snd ha') (kit.pair_fun (kit.comp kit.fst ha') hb')
    have hbad := kit.const (pair [] [])
    refine tmpoly_congr (fun s => ?_)
      (kit.ite (kit.comp kit.isEmpty ha') kit.id (kit.ite (kit.comp kit.isPair ha') hnext hbad))
    unfold listRevAppendStep; dsimp only; simp only [not_isEmpty_ite_bool]
  obtain ⟨ca, ka, hba⟩ := tmpoly_length_bound ha
  obtain ⟨cb, kb, hbb⟩ := tmpoly_length_bound hb
  have hbound : TMPolyBound (fun m =>
      2 * (_root_.Complexity.powerBound ca ka m + _root_.Complexity.powerBound cb kb m) + 2) :=
    polyBound_addConst
      (polyBound_constMul 2 (polyBound_add (polyBound_power ca ka) (polyBound_power cb kb))) 2
  have hloop : TMPolyTime (fun x => (listRevAppendStep^[(fa x).length]) (pair (listRevWord (fa x)) (fb x))) := by
    refine kit.boundedLoop (kit.pair_fun (polyTime_listRev kit ha) hb) hrevStep
      (kit.comp kit.unaryLen ha) hbound ?_
    intro x i hi
    obtain ⟨hlen, u, v, huv⟩ := length_listRevAppendStep_iter_le (listRevWord (fa x)) (fb x) i
    rw [huv] at hlen ⊢
    simp only [fst_pair, sndWord_pair] at hlen
    rw [length_pair]
    have hrl := listRevWord_length_le (fa x)
    have hax := hba x
    have hbx := hbb x
    omega
  exact kit.comp (g := sndWord) kit.snd hloop

def listFlattenStep (s : Word) : Word :=
  let rem := fst s
  let acc := sndWord s
  if rem.isEmpty then s
  else if (unpair rem).isSome then
    pair (sndWord rem) (listAppendWord acc (fst rem))
  else pair [] acc

def listFlattenWord (w : Word) : Word :=
  sndWord ((listFlattenStep^[w.length]) (pair w []))

private theorem listFlattenStep_encodeList (k : ℕ) (xss : List (List Word)) (acc : List Word)
    (hk : xss.length ≤ k) :
    (listFlattenStep^[k]) (pair (encodeList (encodeList id) xss) (encodeList id acc)) =
      pair [] (encodeList id (acc ++ xss.flatten)) := by
  induction k generalizing xss acc with
  | zero =>
    have h0 : xss = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst h0; simp
  | succ k ih =>
    cases xss with
    | nil =>
      rw [Function.iterate_succ_apply, encodeList_nil]
      have hstep : listFlattenStep (pair [] (encodeList id acc)) = pair [] (encodeList id acc) := by
        unfold listFlattenStep; dsimp only; rw [fst_pair, sndWord_pair]; rfl
      rw [hstep]
      exact ih [] acc (by simp)
    | cons h t =>
      rw [Function.iterate_succ_apply]
      simp only [encodeList_cons, List.flatten_cons]
      have hne : (pair (encodeList id h) (encodeList (encodeList id) t)).isEmpty = false :=
        List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
      have hstep : listFlattenStep (pair (pair (encodeList id h) (encodeList (encodeList id) t))
          (encodeList id acc)) =
          pair (encodeList (encodeList id) t) (encodeList id (acc ++ h)) := by
        unfold listFlattenStep; dsimp only
        rw [fst_pair, sndWord_pair, hne, if_neg Bool.false_ne_true, unpair_pair, Option.isSome_some,
          if_pos rfl, fst_pair, sndWord_pair, listAppendWord_encodeList]
      rw [hstep, ih t (acc ++ h) (by simp at hk; omega), List.append_assoc]

theorem listFlattenWord_encodeList (xss : List (List Word)) :
    listFlattenWord (encodeList (encodeList id) xss) = encodeList id xss.flatten := by
  unfold listFlattenWord
  have hlen : xss.length ≤ (encodeList (encodeList id) xss).length := by
    rw [encodeList_eq_encodeList_id]
    have h := length_encodeList_id_le_count (xs := xss.map (encodeList id))
    simpa using h
  have hnil : (encodeList id [] : Word) = [] := rfl
  rw [← hnil, listFlattenStep_encodeList _ xss [] hlen, sndWord_pair, List.nil_append]

private theorem length_listFlattenStep_iter_le (w0 : Word) (i : ℕ) :
    (fst ((listFlattenStep^[i]) (pair w0 []))).length +
      (sndWord ((listFlattenStep^[i]) (pair w0 []))).length ≤ w0.length ∧
    ∃ a b, (listFlattenStep^[i]) (pair w0 []) = pair a b := by
  induction i with
  | zero => exact ⟨by rw [Function.iterate_zero_apply, fst_pair, sndWord_pair]; simp, w0, [], rfl⟩
  | succ i ih =>
    obtain ⟨hlen, a, b, hab⟩ := ih
    rw [hab] at hlen
    simp only [fst_pair, sndWord_pair] at hlen
    rw [Function.iterate_succ_apply', hab]
    unfold listFlattenStep; dsimp only; rw [fst_pair, sndWord_pair]
    split
    · exact ⟨by rw [fst_pair, sndWord_pair]; exact hlen, a, b, rfl⟩
    · cases hu : unpair a with
      | none =>
        simp only [hu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, fst_pair, sndWord_pair]
        exact ⟨by simp only [List.length_nil]; omega, [], b, rfl⟩
      | some p =>
        have hp := pair_of_unpair hu
        have ha_len : a.length = 2 * p.1.length + 2 + p.2.length := by rw [hp, length_pair]
        simp only [hu, Option.isSome_some, ↓reduceIte, fst_pair, sndWord_pair]
        rw [hp, fst_pair, sndWord_pair]
        have happ := length_listAppendWord_le b p.1
        exact ⟨by omega, p.2, listAppendWord b p.1, rfl⟩

theorem length_listFlattenWord_le (w : Word) : (listFlattenWord w).length ≤ w.length := by
  unfold listFlattenWord
  have h := (length_listFlattenStep_iter_le w w.length).1
  omega

theorem polyTime_listFlatten (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) :
    TMPolyTime (fun x => listFlattenWord (fw x)) := by
  have hstep : TMPolyTime listFlattenStep := by
    have hrem := kit.fst
    have hacc := kit.snd
    have hnext := kit.pair_fun (kit.comp kit.snd hrem)
      (polyTime_listAppend kit hacc (kit.comp kit.fst hrem))
    have hbad := kit.pair_fun (kit.const []) hacc
    refine tmpoly_congr (fun s => ?_)
      (kit.ite (kit.comp kit.isEmpty hrem) kit.id (kit.ite (kit.comp kit.isPair hrem) hnext hbad))
    unfold listFlattenStep; dsimp only; simp only [not_isEmpty_ite_bool]
  obtain ⟨c, k, hb⟩ := tmpoly_length_bound hw
  have hbound : TMPolyBound (fun m => 2 * _root_.Complexity.powerBound c k m + 2) :=
    polyBound_addConst (polyBound_constMul 2 (polyBound_power c k)) 2
  have hloop : TMPolyTime (fun x => (listFlattenStep^[(fw x).length]) (pair (fw x) [])) := by
    refine kit.boundedLoop (kit.pair_fun hw (kit.const [])) hstep (kit.comp kit.unaryLen hw) hbound ?_
    intro x i hi
    obtain ⟨hlen, a, b, hab⟩ := length_listFlattenStep_iter_le (fw x) i
    rw [hab] at hlen ⊢
    simp only [fst_pair, sndWord_pair] at hlen
    rw [length_pair]
    have hwx := hb x
    omega
  exact kit.comp (g := sndWord) kit.snd hloop

/-- Binary natural-number pairing `Nat.pair`. -/
def natPairWord (wa wb : Word) : Word :=
  if !(natLtWord wa wb).isEmpty then
    natAddWord (natMulWord wb wb) wa
  else
    natAddWord (natAddWord (natMulWord wa wa) wa) wb

theorem natPairWord_encodeNat (a b : ℕ) :
    natPairWord (encodeNat a) (encodeNat b) = encodeNat (Nat.pair a b) := by
  unfold natPairWord Nat.pair
  rw [natLtWord_encodeNat]
  by_cases hlt : a < b
  · have ht : (!(boolWord (a < b)).isEmpty) = true := by simp [hlt, boolWord_true]
    rw [if_pos ht, if_pos hlt, natMulWord_encodeNat, natAddWord_encodeNat]
  · have hf : (!(boolWord (a < b)).isEmpty) = false := by simp [hlt, boolWord_false]
    rw [if_neg (by simp [hf]), if_neg hlt, natMulWord_encodeNat, natAddWord_encodeNat,
      natAddWord_encodeNat]

theorem polyTime_natPair (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => natPairWord (fa x) (fb x)) := by
  have hlt := polyTime_natLt kit ha hb
  have hb1 := polyTime_natAdd kit (polyTime_natMul kit hb hb) ha
  have hb2 := polyTime_natAdd kit (polyTime_natAdd kit (polyTime_natMul kit ha ha) ha) hb
  refine tmpoly_congr (fun x => ?_) (kit.ite hlt hb1 hb2)
  unfold natPairWord
  rfl

/-- Compute `encodeNat (8 ^ k)` from `unary k`. -/
def natPow8Step (s : Word) : Word :=
  let rem := fst s
  let acc := sndWord s
  if rem.isEmpty then s
  else pair rem.tail (natMulWord (encodeNat 8) acc)

def natPow8Word (wk : Word) : Word :=
  sndWord ((natPow8Step^[wk.length]) (pair wk (encodeNat 1)))

private theorem natPow8Step_unary (t a k : ℕ) (ht : t ≤ k) :
    (natPow8Step^[t]) (pair (unary k) (encodeNat (8 ^ a))) =
      pair (unary (k - t)) (encodeNat (8 ^ (a + t))) := by
  induction t generalizing a with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih a (by omega)]
    unfold natPow8Step; dsimp only; rw [fst_pair, sndWord_pair]
    have hsub : k - t = (k - (t + 1)) + 1 := by omega
    have hne : (unary (k - t)).isEmpty = false := by rw [hsub, unary, List.replicate_succ']; simp
    rw [if_neg (by simp [hne])]
    have htail : (unary (k - t)).tail = unary (k - (t + 1)) := by
      rw [hsub, unary, List.replicate_succ]; simp [unary]
    rw [htail, natMulWord_encodeNat]
    have hp : 8 * 8 ^ (a + t) = 8 ^ (a + (t + 1)) := by ring
    rw [hp]

theorem natPow8Word_unary (k : ℕ) : natPow8Word (unary k) = encodeNat (8 ^ k) := by
  unfold natPow8Word
  have h1 : encodeNat 1 = encodeNat (8 ^ 0) := rfl
  rw [h1, length_unary, natPow8Step_unary k 0 k le_rfl, sndWord_pair, Nat.zero_add]

theorem polyTime_natPow8 (kit : PolyTimeKit) {fk : Word → Word} (hk : TMPolyTime fk) :
    TMPolyTime (fun x => natPow8Word (fk x)) := by
  have hstep : TMPolyTime natPow8Step := by
    have hnext := kit.pair_fun (kit.comp kit.tail kit.fst)
      (polyTime_natMul kit (kit.const (encodeNat 8)) kit.snd)
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty kit.fst) kit.id hnext)
    unfold natPow8Step; dsimp only; simp only [not_isEmpty_ite_bool]
  obtain ⟨c, k, hbk⟩ := tmpoly_length_bound hk
  have hbound : TMPolyBound (fun m =>
      2 * _root_.Complexity.powerBound c k m + 4 * _root_.Complexity.powerBound c k m + 6) :=
    polyBound_addConst
      (polyBound_add (polyBound_constMul 2 (polyBound_power c k))
        (polyBound_constMul 4 (polyBound_power c k))) 6
  have hloop : TMPolyTime (fun x => (natPow8Step^[(fk x).length]) (pair (fk x) (encodeNat 1))) := by
    refine kit.boundedLoop (kit.pair_fun hk (kit.const (encodeNat 1))) hstep
      (kit.comp kit.unaryLen hk) hbound ?_
    intro x i hi
    have hinv : ∀ t, (fst ((natPow8Step^[t]) (pair (fk x) (encodeNat 1)))).length ≤ (fk x).length ∧
        (∃ a, sndWord ((natPow8Step^[t]) (pair (fk x) (encodeNat 1))) = encodeNat a ∧
          a ≤ 8 ^ t) ∧
        ∃ u v, (natPow8Step^[t]) (pair (fk x) (encodeNat 1)) = pair u v := by
      intro t
      induction t with
      | zero =>
        exact ⟨by rw [Function.iterate_zero_apply, fst_pair],
          ⟨1, by rw [Function.iterate_zero_apply, sndWord_pair], by decide⟩,
          fk x, encodeNat 1, rfl⟩
      | succ t ih =>
        obtain ⟨h1, ⟨a, ha, ha_le⟩, u, v, huv⟩ := ih
        rw [huv] at h1 ha
        simp only [fst_pair, sndWord_pair] at h1 ha
        subst ha
        rw [Function.iterate_succ_apply', huv]
        unfold natPow8Step; dsimp only; rw [fst_pair, sndWord_pair]
        split
        · exact ⟨by rw [fst_pair]; exact h1, ⟨a, by rw [sndWord_pair], ha_le.trans (by
            exact Nat.pow_le_pow_right (by decide) (Nat.le_succ t))⟩, u, encodeNat a, rfl⟩
        · rw [fst_pair, sndWord_pair, natMulWord_encodeNat, List.length_tail]
          exact ⟨by omega, ⟨8 * a, rfl, by
            calc 8 * a ≤ 8 * 8 ^ t := Nat.mul_le_mul_left 8 ha_le
              _ = 8 ^ (t + 1) := by ring⟩, u.tail, encodeNat (8 * a), rfl⟩
    obtain ⟨h1, ⟨a, ha, ha_le⟩, u, v, huv⟩ := hinv i
    rw [huv] at h1 ha ⊢
    simp only [fst_pair, sndWord_pair] at h1 ha
    subst ha
    have hpow_le : a ≤ 8 ^ (fk x).length :=
      ha_le.trans (Nat.pow_le_pow_right (by decide) hi)
    have hlt_pow : a < 2 ^ (3 * (fk x).length + 1) := by
      have h8 : 8 ^ (fk x).length = 2 ^ (3 * (fk x).length) := by
        rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]
      have h2 : 2 ^ (3 * (fk x).length) < 2 ^ (3 * (fk x).length + 1) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    have hlen_a : (encodeNat a).length ≤ 3 * (fk x).length + 2 := by
      have := length_encodeNat_le_of_lt hlt_pow
      exact this
    rw [length_pair]
    have hkx := hbk x
    omega
  exact kit.comp (g := sndWord) kit.snd hloop

/-! ### Enumerating and Sorting `Col n`, `Side n`, and `Row n` -/

def colDesc {n : ℕ} (c : SLC.SubsetRows.Col n) : Word :=
  match c with
  | .inl false => pair (encodeNat (Encodable.encode c)) (pair4 [] [] [] [])
  | .inl true => pair (encodeNat (Encodable.encode c)) (pair4 [true] [] [] [])
  | .inr (.inl i) => pair (encodeNat (Encodable.encode c)) (pair4 [true, true] (unary i.val) [] [])
  | .inr (.inr ⟨i, j⟩) =>
      pair (encodeNat (Encodable.encode c)) (pair4 [true, true, true] (unary i.val) (unary j.val) [])

private theorem colDesc_fst {n : ℕ} (c : SLC.SubsetRows.Col n) :
    fst (colDesc c) = encodeNat (Encodable.encode c) := by
  rcases c with ⟨b⟩ | i | ⟨i, j⟩ <;> [cases b; skip; skip] <;> simp [colDesc, fst_pair]

def colListWord (wn : Word) : Word :=
  let hqList := encodeList id
    [ pair (encodeNat 0) (pair4 [] [] [] []),
      pair (encodeNat 2) (pair4 [true] [] [] []) ]
  let uList := ofFnUnaryWord (fun wu =>
    let code := natAddWord (natMulWord (encodeNat 4) (unaryToEncodeNatWord wu)) (encodeNat 1)
    pair code (pair4 [true, true] wu [] [])) wn
  let vList := listFlattenWord (ofFnUnaryWord (fun wi =>
    ofFnUnaryWithWord (fun p =>
      let wi' := fst p
      let wj := sndWord p
      let code := natAddWord
        (natMulWord (encodeNat 4) (natPairWord (unaryToEncodeNatWord wi') (unaryToEncodeNatWord wj)))
        (encodeNat 3)
      pair code (pair4 [true, true, true] wi' wj [])) wi wi) wn)
  sortPairsWord (listAppendWord (listAppendWord hqList uList) vList)

private theorem enc_col_inl_false {n : ℕ} :
    Encodable.encode (Sum.inl false : SLC.SubsetRows.Col n) = 0 := rfl
private theorem enc_col_inl_true {n : ℕ} :
    Encodable.encode (Sum.inl true : SLC.SubsetRows.Col n) = 2 := rfl
private theorem enc_col_inr_inl {n : ℕ} (i : Fin n) :
    Encodable.encode (Sum.inr (.inl i) : SLC.SubsetRows.Col n) = 4 * i.val + 1 :=
  (by rfl : Encodable.encode (Sum.inr (.inl i) : SLC.SubsetRows.Col n) = 2 * (2 * i.val) + 1).trans
    (by ring)
private theorem enc_col_inr_inr {n : ℕ} (i : Fin n) (j : Fin i.val) :
    Encodable.encode (Sum.inr (.inr ⟨i, j⟩) : SLC.SubsetRows.Col n) =
      4 * Nat.pair i.val j.val + 3 :=
  (by rfl : Encodable.encode (Sum.inr (.inr ⟨i, j⟩) : SLC.SubsetRows.Col n) =
    2 * (2 * Nat.pair i.val j.val + 1) + 1).trans (by ring)

private theorem map_flatten_eq {α β : Type} (f : α → β) (xss : List (List α)) :
    (xss.map (List.map f)).flatten = xss.flatten.map f := by
  induction xss with
  | nil => rfl
  | cons x xs ih => rw [List.map_cons, List.flatten_cons, List.flatten_cons, List.map_append, ih]

private theorem colDesc_inl_false {n : ℕ} :
    colDesc (Sum.inl false : SLC.SubsetRows.Col n) = pair (encodeNat 0) (pair4 [] [] [] []) := by
  dsimp only [colDesc]; rw [enc_col_inl_false]

private theorem colDesc_inl_true {n : ℕ} :
    colDesc (Sum.inl true : SLC.SubsetRows.Col n) = pair (encodeNat 2) (pair4 [true] [] [] []) := by
  dsimp only [colDesc]; rw [enc_col_inl_true]

private theorem colDesc_inr_inl {n : ℕ} (i : Fin n) :
    colDesc (Sum.inr (.inl i) : SLC.SubsetRows.Col n) =
      pair (encodeNat (4 * i.val + 1)) (pair4 [true, true] (unary i.val) [] []) := by
  dsimp only [colDesc]; rw [enc_col_inr_inl]

private theorem colDesc_inr_inr {n : ℕ} (i : Fin n) (j : Fin i.val) :
    colDesc (Sum.inr (.inr ⟨i, j⟩) : SLC.SubsetRows.Col n) =
      pair (encodeNat (4 * Nat.pair i.val j.val + 3))
        (pair4 [true, true, true] (unary i.val) (unary j.val) []) := by
  dsimp only [colDesc]; rw [enc_col_inr_inr]

theorem colListWord_eq (n : ℕ) :
    colListWord (unary n) = encodeList colDesc (Encodable.sortedUniv (SLC.SubsetRows.Col n)) := by
  unfold colListWord
  dsimp only
  set xs0 : List (SLC.SubsetRows.Col n) := [.inl false, .inl true]
  set xsU : List (SLC.SubsetRows.Col n) := (List.finRange n).map (fun i => .inr (.inl i))
  set xsV : List (SLC.SubsetRows.Col n) :=
    ((List.finRange n).map (fun i => (List.finRange i.val).map (fun j => .inr (.inr ⟨i, j⟩)))).flatten
  have h0 : encodeList id
      [pair (encodeNat 0) (pair4 [] [] [] []), pair (encodeNat 2) (pair4 [true] [] [] [])] =
      encodeList id (xs0.map colDesc) := by
    dsimp only [xs0]; rw [List.map_cons, List.map_cons, List.map_nil, colDesc_inl_false, colDesc_inl_true]
  have hU : ofFnUnaryWord (fun wu =>
      pair (natAddWord (natMulWord (encodeNat 4) (unaryToEncodeNatWord wu)) (encodeNat 1))
        (pair4 [true, true] wu [] [])) (unary n) = encodeList id (xsU.map colDesc) := by
    rw [ofFnUnaryWord_eq]
    dsimp only [xsU]
    rw [List.map_map]
    apply congrArg (encodeList id)
    refine List.map_congr_left fun i _ => ?_
    dsimp only [Function.comp_def]
    rw [unaryToEncodeNatWord_unary, natMulWord_encodeNat, natAddWord_encodeNat, colDesc_inr_inl]
  have hV : listFlattenWord (ofFnUnaryWord (fun wi =>
      ofFnUnaryWithWord (fun p =>
        pair (natAddWord (natMulWord (encodeNat 4)
          (natPairWord (unaryToEncodeNatWord (fst p)) (unaryToEncodeNatWord (sndWord p))))
          (encodeNat 3))
          (pair4 [true, true, true] (fst p) (sndWord p) [])) wi wi) (unary n)) =
      encodeList id (xsV.map colDesc) := by
    rw [ofFnUnaryWord_eq]
    have hinner : List.map (fun i : Fin n =>
        ofFnUnaryWithWord (fun p =>
          pair (natAddWord (natMulWord (encodeNat 4)
            (natPairWord (unaryToEncodeNatWord (fst p)) (unaryToEncodeNatWord (sndWord p))))
            (encodeNat 3))
            (pair4 [true, true, true] (fst p) (sndWord p) [])) (unary i.val) (unary i.val))
          (List.finRange n) =
        List.map (fun i : Fin n => encodeList id
          (((List.finRange i.val).map (fun j : Fin i.val =>
            (Sum.inr (.inr ⟨i, j⟩) : SLC.SubsetRows.Col n))).map colDesc))
          (List.finRange n) := by
      refine List.map_congr_left fun i _ => ?_
      rw [ofFnUnaryWithWord_eq, List.map_map]
      apply congrArg (encodeList id)
      refine List.map_congr_left fun j _ => ?_
      dsimp only [Function.comp_def]
      rw [fst_pair, sndWord_pair, unaryToEncodeNatWord_unary, unaryToEncodeNatWord_unary,
        natPairWord_encodeNat, natMulWord_encodeNat, natAddWord_encodeNat, colDesc_inr_inr]
    have hcomp : List.map (fun i : Fin n => encodeList id
          (((List.finRange i.val).map (fun j : Fin i.val =>
            (Sum.inr (.inr ⟨i, j⟩) : SLC.SubsetRows.Col n))).map colDesc))
          (List.finRange n) =
        List.map (encodeList id) (List.map (fun l => l.map colDesc)
          ((List.finRange n).map (fun i : Fin n =>
            (List.finRange i.val).map (fun j : Fin i.val =>
              (Sum.inr (.inr ⟨i, j⟩) : SLC.SubsetRows.Col n))))) := by
      rw [List.map_map, List.map_map]; rfl
    rw [hinner, hcomp, ← encodeList_eq_encodeList_id (enc := encodeList id),
      listFlattenWord_encodeList, map_flatten_eq]
  rw [h0, hU, hV, listAppendWord_encodeList, listAppendWord_encodeList,
    ← List.map_append, ← List.map_append, ← encodeList_eq_encodeList_id]
  refine sortPairsWord_map_eq_sortedUniv colDesc colDesc_fst (xs0 ++ xsU ++ xsV) ?_ ?_
  · have hn0 : xs0.Nodup := by simp [xs0]
    have hnU : xsU.Nodup := (List.nodup_finRange n).map (fun a b h => by cases h; rfl)
    have hnV : xsV.Nodup := by
      dsimp only [xsV]
      rw [List.nodup_flatten]
      refine ⟨?_, ?_⟩
      · intro l hl
        rw [List.mem_map] at hl
        obtain ⟨i, _, rfl⟩ := hl
        exact (List.nodup_finRange i.val).map (fun j₁ j₂ h => by cases h; rfl)
      · rw [List.pairwise_map]
        refine (List.nodup_finRange n).imp ?_
        intro i₁ i₂ hne x hx₁ hx₂
        rw [List.mem_map] at hx₁ hx₂
        obtain ⟨j₁, _, rfl⟩ := hx₁
        obtain ⟨j₂, _, h⟩ := hx₂
        cases h
        exact hne rfl
    have h0U : List.Disjoint xs0 xsU := by
      intro x hx0 hxU
      simp only [xs0, List.mem_cons, List.not_mem_nil, or_false] at hx0
      simp only [xsU, List.mem_map] at hxU
      rcases hxU with ⟨i, _, rfl⟩
      rcases hx0 with h | h <;> cases h
    have h0UV : List.Disjoint (xs0 ++ xsU) xsV := by
      intro x hx0U hxV
      dsimp only [xsV] at hxV
      rw [List.mem_flatten] at hxV
      rcases hxV with ⟨l, hl, hxl⟩
      rw [List.mem_map] at hl
      rcases hl with ⟨i, _, rfl⟩
      rw [List.mem_map] at hxl
      rcases hxl with ⟨j, _, rfl⟩
      simp only [List.mem_append, xs0, xsU, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map] at hx0U
      rcases hx0U with (h | h) | ⟨i', _, h⟩ <;> cases h
    exact (hn0.append hnU h0U).append hnV h0UV
  · intro c
    rcases c with b | i | ⟨i, j⟩
    · cases b <;> simp [xs0]
    · simp only [List.mem_append, xsU, List.mem_map, List.mem_finRange, true_and]
      left; right; exact ⟨i, rfl⟩
    · simp only [List.mem_append]
      right
      exact List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩,
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩

theorem polyTime_colList (kit : PolyTimeKit) {fn : Word → Word} (hn : TMPolyTime fn) :
    TMPolyTime (fun x => colListWord (fn x)) := by
  have hhq : TMPolyTime (fun _ : Word => encodeList id
      [pair (encodeNat 0) (pair4 [] [] [] []), pair (encodeNat 2) (pair4 [true] [] [] [])]) :=
    kit.const _
  have huBody : TMPolyTime (fun wu =>
      pair (natAddWord (natMulWord (encodeNat 4) (unaryToEncodeNatWord wu)) (encodeNat 1))
        (pair4 [true, true] wu [] [])) :=
    kit.pair_fun
      (polyTime_natAdd kit (polyTime_natMul kit (kit.const (encodeNat 4))
        (polyTime_unaryToEncodeNat kit kit.id)) (kit.const (encodeNat 1)))
      (polyTime_pair4 kit (kit.const [true, true]) kit.id (kit.const []) (kit.const []))
  have hu := polyTime_ofFnUnary kit huBody hn
  have hvInnerBody : TMPolyTime (fun p =>
      pair (natAddWord (natMulWord (encodeNat 4)
        (natPairWord (unaryToEncodeNatWord (fst p)) (unaryToEncodeNatWord (sndWord p))))
        (encodeNat 3))
        (pair4 [true, true, true] (fst p) (sndWord p) [])) :=
    kit.pair_fun
      (polyTime_natAdd kit (polyTime_natMul kit (kit.const (encodeNat 4))
        (polyTime_natPair kit (polyTime_unaryToEncodeNat kit kit.fst)
          (polyTime_unaryToEncodeNat kit kit.snd)))
        (kit.const (encodeNat 3)))
      (polyTime_pair4 kit (kit.const [true, true, true]) kit.fst kit.snd (kit.const []))
  have hvRow := polyTime_ofFnUnaryWith2 kit hvInnerBody kit.id kit.id
  have hv := polyTime_listFlatten kit (polyTime_ofFnUnary kit hvRow hn)
  exact polyTime_sortPairs kit (polyTime_listAppend kit (polyTime_listAppend kit hhq hu) hv)

def sideDesc {n : ℕ} (s : SLC.SubsetRows.Side n) : Word :=
  match s with
  | .inl () => pair (encodeNat (Encodable.encode s)) (pair4 [] (pair [] []) (pair [] []) [])
  | .inr (.inl (i, b)) =>
      pair (encodeNat (Encodable.encode s))
        (pair4 [true] (pair (if b then [true] else []) []) (pair (unary i.val) []) [])
  | .inr (.inr (.inl (⟨i, j⟩, b1, b2))) =>
      pair (encodeNat (Encodable.encode s))
        (pair4 [true, true] (pair (if b1 then [true] else []) (if b2 then [true] else []))
          (pair (unary i.val) (unary j.val)) [])
  | .inr (.inr (.inr (b1, b2))) =>
      pair (encodeNat (Encodable.encode s))
        (pair4 [true, true, true] (pair (if b1 then [true] else []) (if b2 then [true] else []))
          (pair [] []) [])

private theorem sideDesc_fst {n : ℕ} (s : SLC.SubsetRows.Side n) :
    fst (sideDesc s) = encodeNat (Encodable.encode s) := by
  rcases s with ⟨⟩ | ⟨i, b⟩ | ⟨⟨i, j⟩, b1, b2⟩ | ⟨b1, b2⟩ <;>
    [rfl; cases b; cases b1 <;> cases b2; cases b1 <;> cases b2] <;> simp [sideDesc, fst_pair]

def sideCode1Word (wi b1U : Word) : Word :=
  let b1N := unaryToEncodeNatWord b1U
  let iN := unaryToEncodeNatWord wi
  let c := natAddWord (natMulWord (encodeNat 4) (natPairWord iN b1N)) (encodeNat 1)
  pair c (pair4 [true] (pair b1U []) (pair wi []) [])

def sideCode2Word (wi wj b1U b2U : Word) : Word :=
  let pairIJ := natPairWord (unaryToEncodeNatWord wi) (unaryToEncodeNatWord wj)
  let pairB := natPairWord (unaryToEncodeNatWord b1U) (unaryToEncodeNatWord b2U)
  let c := natAddWord (natMulWord (encodeNat 8) (natPairWord pairIJ pairB)) (encodeNat 3)
  pair c (pair4 [true, true] (pair b1U b2U) (pair wi wj) [])

def sideCode3Word (b1 b2 : Bool) : Word :=
  let b1N : ℕ := if b1 then 1 else 0
  let b2N : ℕ := if b2 then 1 else 0
  let c := 2 * (2 * (2 * Nat.pair b1N b2N + 1) + 1) + 1
  pair (encodeNat c)
    (pair4 [true, true, true]
      (pair (if b1 then [true] else []) (if b2 then [true] else [])) (pair [] []) [])

def sideListWord (wn : Word) : Word :=
  let s0 := encodeList id [pair (encodeNat 0) (pair4 [] (pair [] []) (pair [] []) [])]
  let s1 := listFlattenWord (ofFnUnaryWord (fun wi =>
    encodeList id [sideCode1Word wi [], sideCode1Word wi [true]]) wn)
  let s2 := listFlattenWord (ofFnUnaryWord (fun wi =>
    listFlattenWord (ofFnUnaryWithWord (fun p =>
      let wi' := fst p
      let wj := sndWord p
      encodeList id
        [ sideCode2Word wi' wj [] [],
          sideCode2Word wi' wj [] [true],
          sideCode2Word wi' wj [true] [],
          sideCode2Word wi' wj [true] [true] ]) wi wi)) wn)
  let s3 := encodeList id
    [ sideCode3Word false false,
      sideCode3Word false true,
      sideCode3Word true false,
      sideCode3Word true true ]
  listAppendWord (listAppendWord s0 s1) (listAppendWord s2 s3)

private theorem enc_side_inl {n : ℕ} :
    Encodable.encode (Sum.inl () : SLC.SubsetRows.Side n) = 0 := rfl
private theorem enc_side_inr_inl {n : ℕ} (i : Fin n) (b : Bool) :
    Encodable.encode (Sum.inr (.inl (i, b)) : SLC.SubsetRows.Side n) =
      4 * Nat.pair i.val (if b then 1 else 0) + 1 := by
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact (by rfl : Encodable.encode (Sum.inr (.inl (i, false)) : SLC.SubsetRows.Side n) =
      2 * (2 * Nat.pair i.val 0) + 1).trans (by ring)
  · exact (by rfl : Encodable.encode (Sum.inr (.inl (i, true)) : SLC.SubsetRows.Side n) =
      2 * (2 * Nat.pair i.val 1) + 1).trans (by ring)
private theorem enc_side_inr_inr_inl {n : ℕ} (i : Fin n) (j : Fin i.val) (b1 b2 : Bool) :
    Encodable.encode (Sum.inr (.inr (.inl (⟨i, j⟩, b1, b2))) : SLC.SubsetRows.Side n) =
      8 * Nat.pair (Nat.pair i.val j.val) (Nat.pair (if b1 then 1 else 0) (if b2 then 1 else 0)) + 3 := by
  cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact (by rfl : Encodable.encode (Sum.inr (.inr (.inl (⟨i, j⟩, false, false))) : SLC.SubsetRows.Side n) =
      2 * (2 * (2 * Nat.pair (Nat.pair i.val j.val) (Nat.pair 0 0)) + 1) + 1).trans (by ring)
  · exact (by rfl : Encodable.encode (Sum.inr (.inr (.inl (⟨i, j⟩, false, true))) : SLC.SubsetRows.Side n) =
      2 * (2 * (2 * Nat.pair (Nat.pair i.val j.val) (Nat.pair 0 1)) + 1) + 1).trans (by ring)
  · exact (by rfl : Encodable.encode (Sum.inr (.inr (.inl (⟨i, j⟩, true, false))) : SLC.SubsetRows.Side n) =
      2 * (2 * (2 * Nat.pair (Nat.pair i.val j.val) (Nat.pair 1 0)) + 1) + 1).trans (by ring)
  · exact (by rfl : Encodable.encode (Sum.inr (.inr (.inl (⟨i, j⟩, true, true))) : SLC.SubsetRows.Side n) =
      2 * (2 * (2 * Nat.pair (Nat.pair i.val j.val) (Nat.pair 1 1)) + 1) + 1).trans (by ring)
private theorem enc_side_inr_inr_inr {n : ℕ} (b1 b2 : Bool) :
    Encodable.encode (Sum.inr (.inr (.inr (b1, b2))) : SLC.SubsetRows.Side n) =
      2 * (2 * (2 * Nat.pair (if b1 then 1 else 0) (if b2 then 1 else 0) + 1) + 1) + 1 := by
  cases b1 <;> cases b2 <;> rfl

private theorem sideCode1Word_eq {n : ℕ} (i : Fin n) (b : Bool) :
    sideCode1Word (unary i.val) (if b then [true] else []) = sideDesc (.inr (.inl (i, b))) := by
  have hb : (if b then ([true] : Word) else []) = unary (if b then 1 else 0) := by
    cases b <;> rfl
  unfold sideCode1Word sideDesc
  dsimp only
  rw [hb, unaryToEncodeNatWord_unary, unaryToEncodeNatWord_unary, natPairWord_encodeNat,
    natMulWord_encodeNat, natAddWord_encodeNat, enc_side_inr_inl, ← hb]

private theorem sideCode2Word_eq {n : ℕ} (i : Fin n) (j : Fin i.val) (b1 b2 : Bool) :
    sideCode2Word (unary i.val) (unary j.val) (if b1 then [true] else []) (if b2 then [true] else []) =
      sideDesc (.inr (.inr (.inl (⟨i, j⟩, b1, b2)))) := by
  have hb1 : (if b1 then ([true] : Word) else []) = unary (if b1 then 1 else 0) := by
    cases b1 <;> rfl
  have hb2 : (if b2 then ([true] : Word) else []) = unary (if b2 then 1 else 0) := by
    cases b2 <;> rfl
  unfold sideCode2Word sideDesc
  dsimp only
  rw [hb1, hb2, unaryToEncodeNatWord_unary, unaryToEncodeNatWord_unary,
    unaryToEncodeNatWord_unary, unaryToEncodeNatWord_unary,
    natPairWord_encodeNat, natPairWord_encodeNat, natPairWord_encodeNat,
    natMulWord_encodeNat, natAddWord_encodeNat, enc_side_inr_inr_inl, ← hb1, ← hb2]

private theorem sideCode3Word_eq {n : ℕ} (b1 b2 : Bool) :
    sideCode3Word b1 b2 = sideDesc (.inr (.inr (.inr (b1, b2))) : SLC.SubsetRows.Side n) := by
  unfold sideCode3Word sideDesc
  dsimp only
  rw [enc_side_inr_inr_inr]

def xsSide (n : ℕ) : List (SLC.SubsetRows.Side n) :=
  let s0 : List (SLC.SubsetRows.Side n) := [.inl ()]
  let s1 := ((List.finRange n).map (fun i =>
    [Sum.inr (.inl (i, false)), Sum.inr (.inl (i, true))])).flatten
  let s2 := ((List.finRange n).map (fun i =>
    ((List.finRange i.val).map (fun j =>
      [ Sum.inr (.inr (.inl (⟨i, j⟩, false, false))),
        Sum.inr (.inr (.inl (⟨i, j⟩, false, true))),
        Sum.inr (.inr (.inl (⟨i, j⟩, true, false))),
        Sum.inr (.inr (.inl (⟨i, j⟩, true, true))) ])).flatten)).flatten
  let s3 : List (SLC.SubsetRows.Side n) :=
    [ .inr (.inr (.inr (false, false))),
      .inr (.inr (.inr (false, true))),
      .inr (.inr (.inr (true, false))),
      .inr (.inr (.inr (true, true))) ]
  s0 ++ s1 ++ (s2 ++ s3)

theorem xsSide_nodup (n : ℕ) : (xsSide n).Nodup := by
  unfold xsSide
  have h0 : ([.inl ()] : List (SLC.SubsetRows.Side n)).Nodup := by simp
  have h1 : (((List.finRange n).map (fun i : Fin n =>
      ([Sum.inr (.inl (i, false)), Sum.inr (.inl (i, true))] :
        List (SLC.SubsetRows.Side n)))).flatten).Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · rw [List.mem_map] at hl; obtain ⟨i, _, rfl⟩ := hl; simp
    · rw [List.pairwise_map]
      refine (List.nodup_finRange n).imp ?_
      intro i₁ i₂ hne x hx₁ hx₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
      rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> cases h <;> exact hne rfl
  have h2 : (((List.finRange n).map (fun i : Fin n =>
      ((List.finRange i.val).map (fun j : Fin i.val =>
        ([ Sum.inr (.inr (.inl (⟨i, j⟩, false, false))),
           Sum.inr (.inr (.inl (⟨i, j⟩, false, true))),
           Sum.inr (.inr (.inl (⟨i, j⟩, true, false))),
           Sum.inr (.inr (.inl (⟨i, j⟩, true, true))) ] :
          List (SLC.SubsetRows.Side n)))).flatten)).flatten).Nodup := by
    rw [List.nodup_flatten]
    refine ⟨fun l hl => ?_, ?_⟩
    · rw [List.mem_map] at hl; obtain ⟨i, _, rfl⟩ := hl
      rw [List.nodup_flatten]
      refine ⟨fun m hm => ?_, ?_⟩
      · rw [List.mem_map] at hm; obtain ⟨j, _, rfl⟩ := hm; simp
      · rw [List.pairwise_map]
        refine (List.nodup_finRange i.val).imp ?_
        intro j₁ j₂ hne x hx₁ hx₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
        rcases hx₁ with rfl | rfl | rfl | rfl <;>
          rcases hx₂ with h | h | h | h <;> cases h <;> exact hne rfl
    · rw [List.pairwise_map]
      refine (List.nodup_finRange n).imp ?_
      intro i₁ i₂ hne x hx₁ hx₂
      simp only [List.mem_flatten, List.mem_map] at hx₁ hx₂
      rcases hx₁ with ⟨m₁, ⟨j₁, _, rfl⟩, hm₁⟩
      rcases hx₂ with ⟨m₂, ⟨j₂, _, rfl⟩, hm₂⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
      rcases hm₁ with rfl | rfl | rfl | rfl <;>
        rcases hm₂ with h | h | h | h <;> cases h <;> exact hne rfl
  have h3 : ([ .inr (.inr (.inr (false, false))),
      .inr (.inr (.inr (false, true))),
      .inr (.inr (.inr (true, false))),
      .inr (.inr (.inr (true, true))) ] : List (SLC.SubsetRows.Side n)).Nodup := by simp
  have hd01 : List.Disjoint [.inl ()]
      (((List.finRange n).map (fun i : Fin n =>
        ([Sum.inr (.inl (i, false)), Sum.inr (.inl (i, true))] :
          List (SLC.SubsetRows.Side n)))).flatten) := by
    intro x hx0 hx1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx0; subst hx0
    simp only [List.mem_flatten, List.mem_map] at hx1
    rcases hx1 with ⟨_, ⟨i, _, rfl⟩, h⟩; simp at h
  have hd23 : List.Disjoint
      (((List.finRange n).map (fun i : Fin n =>
        ((List.finRange i.val).map (fun j : Fin i.val =>
          ([ Sum.inr (.inr (.inl (⟨i, j⟩, false, false))),
             Sum.inr (.inr (.inl (⟨i, j⟩, false, true))),
             Sum.inr (.inr (.inl (⟨i, j⟩, true, false))),
             Sum.inr (.inr (.inl (⟨i, j⟩, true, true))) ] :
            List (SLC.SubsetRows.Side n)))).flatten)).flatten)
      [ .inr (.inr (.inr (false, false))),
        .inr (.inr (.inr (false, true))),
        .inr (.inr (.inr (true, false))),
        .inr (.inr (.inr (true, true))) ] := by
    intro x hx2 hx3
    rw [List.mem_flatten] at hx2
    rcases hx2 with ⟨l, hl, hxl⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨i, _, rfl⟩
    rw [List.mem_flatten] at hxl
    rcases hxl with ⟨m, hm, hxm⟩
    rw [List.mem_map] at hm
    rcases hm with ⟨j, _, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm hx3
    rcases hxm with rfl | rfl | rfl | rfl <;> rcases hx3 with h | h | h | h <;> cases h
  have hd0123 : List.Disjoint
      ([.inl ()] ++ ((List.finRange n).map (fun i : Fin n =>
        ([Sum.inr (.inl (i, false)), Sum.inr (.inl (i, true))] :
          List (SLC.SubsetRows.Side n)))).flatten)
      ((((List.finRange n).map (fun i : Fin n =>
        ((List.finRange i.val).map (fun j : Fin i.val =>
          ([ Sum.inr (.inr (.inl (⟨i, j⟩, false, false))),
             Sum.inr (.inr (.inl (⟨i, j⟩, false, true))),
             Sum.inr (.inr (.inl (⟨i, j⟩, true, false))),
             Sum.inr (.inr (.inl (⟨i, j⟩, true, true))) ] :
            List (SLC.SubsetRows.Side n)))).flatten)).flatten) ++
      [ .inr (.inr (.inr (false, false))),
        .inr (.inr (.inr (false, true))),
        .inr (.inr (.inr (true, false))),
        .inr (.inr (.inr (true, true))) ]) := by
    intro x hxL hxR
    simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_cons,
      List.not_mem_nil, or_false] at hxL hxR
    rcases hxL with rfl | ⟨lL, ⟨i, _, rfl⟩, hL⟩
    · rcases hxR with ⟨lR, ⟨i, _, rfl⟩, hR⟩ | (h | h | h | h)
      · rw [List.mem_flatten] at hR
        rcases hR with ⟨mR, hmR, hxR⟩
        rw [List.mem_map] at hmR
        rcases hmR with ⟨j, _, rfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hxR
        rcases hxR with h | h | h | h <;> cases h
      all_goals cases h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl <;>
        (rcases hxR with ⟨lR, ⟨i', _, rfl⟩, hR⟩ | (h | h | h | h)
         · rw [List.mem_flatten] at hR
           rcases hR with ⟨mR, hmR, hxR⟩
           rw [List.mem_map] at hmR
           rcases hmR with ⟨j', _, rfl⟩
           simp only [List.mem_cons, List.not_mem_nil, or_false] at hxR
           rcases hxR with h | h | h | h <;> cases h
         all_goals cases h)
  exact (h0.append h1 hd01).append (h2.append h3 hd23) hd0123

theorem mem_xsSide (n : ℕ) (s : SLC.SubsetRows.Side n) : s ∈ xsSide n := by
  unfold xsSide
  rcases s with ⟨⟩ | ⟨i, b⟩ | ⟨⟨i, j⟩, b1, b2⟩ | ⟨b1, b2⟩
  · simp
  · simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
    left; right; exact ⟨_, ⟨i, rfl⟩, by cases b <;> simp⟩
  · simp only [List.mem_append, List.mem_flatten, List.mem_map, List.mem_finRange, true_and]
    right; left
    exact ⟨_, ⟨i, rfl⟩, List.mem_flatten.mpr ⟨_, List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩,
      by cases b1 <;> cases b2 <;> simp⟩⟩
  · cases b1 <;> cases b2 <;> simp

theorem sideListWord_eq (n : ℕ) :
    sideListWord (unary n) = encodeList sideDesc (xsSide n) := by
  unfold sideListWord xsSide
  dsimp only
  have hs0 : encodeList id [pair (encodeNat 0) (pair4 [] (pair [] []) (pair [] []) [])] =
      encodeList id ([(.inl () : SLC.SubsetRows.Side n)].map sideDesc) := by
    simp [sideDesc, enc_side_inl]
  have hs1 : listFlattenWord (ofFnUnaryWord (fun wi =>
      encodeList id [sideCode1Word wi [], sideCode1Word wi [true]]) (unary n)) =
      encodeList id (((List.finRange n).map (fun i : Fin n =>
        [Sum.inr (.inl (i, false)), Sum.inr (.inl (i, true))])).flatten.map sideDesc) := by
    rw [ofFnUnaryWord_eq]
    have hm : List.map (fun i : Fin n =>
          encodeList id [sideCode1Word (unary i.val) [], sideCode1Word (unary i.val) [true]])
          (List.finRange n) =
        List.map (fun i : Fin n => encodeList id
          (([Sum.inr (.inl (i, false)), Sum.inr (.inl (i, true))] :
            List (SLC.SubsetRows.Side n)).map sideDesc)) (List.finRange n) := by
      refine List.map_congr_left fun i _ => ?_
      have hF : sideCode1Word (unary i.val) [] = sideDesc (.inr (.inl (i, false))) := by
        simpa using sideCode1Word_eq i false
      have hT : sideCode1Word (unary i.val) [true] = sideDesc (.inr (.inl (i, true))) := by
        simpa using sideCode1Word_eq i true
      simp [hF, hT]
    have hcomp : List.map (fun i : Fin n => encodeList id
          (([Sum.inr (.inl (i, false)), Sum.inr (.inl (i, true))] :
            List (SLC.SubsetRows.Side n)).map sideDesc)) (List.finRange n) =
        List.map (encodeList id) (List.map (fun l => l.map sideDesc)
          ((List.finRange n).map (fun i : Fin n =>
            [Sum.inr (.inl (i, false)), Sum.inr (.inl (i, true))]))) := by
      rw [List.map_map, List.map_map]; rfl
    rw [hm, hcomp, ← encodeList_eq_encodeList_id (enc := encodeList id),
      listFlattenWord_encodeList, map_flatten_eq]
  have hs2 : listFlattenWord (ofFnUnaryWord (fun wi =>
      listFlattenWord (ofFnUnaryWithWord (fun p =>
        encodeList id
          [ sideCode2Word (fst p) (sndWord p) [] [],
            sideCode2Word (fst p) (sndWord p) [] [true],
            sideCode2Word (fst p) (sndWord p) [true] [],
            sideCode2Word (fst p) (sndWord p) [true] [true] ]) wi wi)) (unary n)) =
      encodeList id (((List.finRange n).map (fun i : Fin n =>
        ((List.finRange i.val).map (fun j : Fin i.val =>
          [ Sum.inr (.inr (.inl (⟨i, j⟩, false, false))),
            Sum.inr (.inr (.inl (⟨i, j⟩, false, true))),
            Sum.inr (.inr (.inl (⟨i, j⟩, true, false))),
            Sum.inr (.inr (.inl (⟨i, j⟩, true, true))) ])).flatten)).flatten.map sideDesc) := by
    rw [ofFnUnaryWord_eq]
    have hm : List.map (fun i : Fin n =>
        listFlattenWord (ofFnUnaryWithWord (fun p =>
          encodeList id
            [ sideCode2Word (fst p) (sndWord p) [] [],
              sideCode2Word (fst p) (sndWord p) [] [true],
              sideCode2Word (fst p) (sndWord p) [true] [],
              sideCode2Word (fst p) (sndWord p) [true] [true] ]) (unary i.val) (unary i.val)))
          (List.finRange n) =
        List.map (fun i : Fin n => encodeList id
          (((List.finRange i.val).map (fun j : Fin i.val =>
            [ Sum.inr (.inr (.inl (⟨i, j⟩, false, false))),
              Sum.inr (.inr (.inl (⟨i, j⟩, false, true))),
              Sum.inr (.inr (.inl (⟨i, j⟩, true, false))),
              Sum.inr (.inr (.inl (⟨i, j⟩, true, true))) ])).flatten.map sideDesc))
          (List.finRange n) := by
      refine List.map_congr_left fun i _ => ?_
      rw [ofFnUnaryWithWord_eq]
      have hm2 : List.map (fun j : Fin i.val =>
          encodeList id
            [ sideCode2Word (fst (pair (unary i.val) (unary j.val)))
                (sndWord (pair (unary i.val) (unary j.val))) [] [],
              sideCode2Word (fst (pair (unary i.val) (unary j.val)))
                (sndWord (pair (unary i.val) (unary j.val))) [] [true],
              sideCode2Word (fst (pair (unary i.val) (unary j.val)))
                (sndWord (pair (unary i.val) (unary j.val))) [true] [],
              sideCode2Word (fst (pair (unary i.val) (unary j.val)))
                (sndWord (pair (unary i.val) (unary j.val))) [true] [true] ])
            (List.finRange i.val) =
          List.map (fun j : Fin i.val => encodeList id
            (([ Sum.inr (.inr (.inl (⟨i, j⟩, false, false))),
                Sum.inr (.inr (.inl (⟨i, j⟩, false, true))),
                Sum.inr (.inr (.inl (⟨i, j⟩, true, false))),
                Sum.inr (.inr (.inl (⟨i, j⟩, true, true))) ] :
              List (SLC.SubsetRows.Side n)).map sideDesc)) (List.finRange i.val) := by
        refine List.map_congr_left fun j _ => ?_
        simp only [fst_pair, sndWord_pair]
        have hff : sideCode2Word (unary i.val) (unary j.val) [] [] =
            sideDesc (.inr (.inr (.inl (⟨i, j⟩, false, false)))) := by
          simpa using sideCode2Word_eq i j false false
        have hft : sideCode2Word (unary i.val) (unary j.val) [] [true] =
            sideDesc (.inr (.inr (.inl (⟨i, j⟩, false, true)))) := by
          simpa using sideCode2Word_eq i j false true
        have htf : sideCode2Word (unary i.val) (unary j.val) [true] [] =
            sideDesc (.inr (.inr (.inl (⟨i, j⟩, true, false)))) := by
          simpa using sideCode2Word_eq i j true false
        have htt : sideCode2Word (unary i.val) (unary j.val) [true] [true] =
            sideDesc (.inr (.inr (.inl (⟨i, j⟩, true, true)))) := by
          simpa using sideCode2Word_eq i j true true
        simp [hff, hft, htf, htt]
      have hcomp2 : List.map (fun j : Fin i.val => encodeList id
            (([ Sum.inr (.inr (.inl (⟨i, j⟩, false, false))),
                Sum.inr (.inr (.inl (⟨i, j⟩, false, true))),
                Sum.inr (.inr (.inl (⟨i, j⟩, true, false))),
                Sum.inr (.inr (.inl (⟨i, j⟩, true, true))) ] :
              List (SLC.SubsetRows.Side n)).map sideDesc)) (List.finRange i.val) =
          List.map (encodeList id) (List.map (fun l => l.map sideDesc)
            ((List.finRange i.val).map (fun j : Fin i.val =>
              [ Sum.inr (.inr (.inl (⟨i, j⟩, false, false))),
                Sum.inr (.inr (.inl (⟨i, j⟩, false, true))),
                Sum.inr (.inr (.inl (⟨i, j⟩, true, false))),
                Sum.inr (.inr (.inl (⟨i, j⟩, true, true))) ]))) := by
        rw [List.map_map, List.map_map]; rfl
      rw [hm2, hcomp2, ← encodeList_eq_encodeList_id (enc := encodeList id),
        listFlattenWord_encodeList, map_flatten_eq]
    have hcomp1 : List.map (fun i : Fin n => encodeList id
          (((List.finRange i.val).map (fun j : Fin i.val =>
            [ Sum.inr (.inr (.inl (⟨i, j⟩, false, false))),
              Sum.inr (.inr (.inl (⟨i, j⟩, false, true))),
              Sum.inr (.inr (.inl (⟨i, j⟩, true, false))),
              Sum.inr (.inr (.inl (⟨i, j⟩, true, true))) ])).flatten.map sideDesc))
          (List.finRange n) =
        List.map (encodeList id) (List.map (fun l => l.map sideDesc)
          ((List.finRange n).map (fun i : Fin n =>
            ((List.finRange i.val).map (fun j : Fin i.val =>
              [ Sum.inr (.inr (.inl (⟨i, j⟩, false, false))),
                Sum.inr (.inr (.inl (⟨i, j⟩, false, true))),
                Sum.inr (.inr (.inl (⟨i, j⟩, true, false))),
                Sum.inr (.inr (.inl (⟨i, j⟩, true, true))) ])).flatten))) := by
      rw [List.map_map, List.map_map]; rfl
    rw [hm, hcomp1, ← encodeList_eq_encodeList_id (enc := encodeList id),
      listFlattenWord_encodeList, map_flatten_eq]
  have hs3 : encodeList id
      [ sideCode3Word false false, sideCode3Word false true,
        sideCode3Word true false, sideCode3Word true true ] =
      encodeList id (List.map sideDesc ([ Sum.inr (.inr (.inr (false, false))),
        Sum.inr (.inr (.inr (false, true))),
        Sum.inr (.inr (.inr (true, false))),
        Sum.inr (.inr (.inr (true, true))) ] : List (SLC.SubsetRows.Side n))) := by
    simp only [List.map_cons, List.map_nil]
    rw [sideCode3Word_eq, sideCode3Word_eq, sideCode3Word_eq, sideCode3Word_eq]
  rw [hs0, hs1, hs2, hs3, listAppendWord_encodeList, listAppendWord_encodeList,
    listAppendWord_encodeList, ← List.map_append, ← List.map_append, ← List.map_append,
    ← encodeList_eq_encodeList_id]

theorem polyTime_sideCode1 (kit : PolyTimeKit) {fi fb : Word → Word}
    (hi : TMPolyTime fi) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => sideCode1Word (fi x) (fb x)) :=
  kit.pair_fun
    (polyTime_natAdd kit (polyTime_natMul kit (kit.const (encodeNat 4))
      (polyTime_natPair kit (polyTime_unaryToEncodeNat kit hi) (polyTime_unaryToEncodeNat kit hb)))
      (kit.const (encodeNat 1)))
    (polyTime_pair4 kit (kit.const [true]) (kit.pair_fun hb (kit.const []))
      (kit.pair_fun hi (kit.const [])) (kit.const []))

theorem polyTime_sideCode2 (kit : PolyTimeKit) {fi fj fb1 fb2 : Word → Word}
    (hi : TMPolyTime fi) (hj : TMPolyTime fj) (hb1 : TMPolyTime fb1) (hb2 : TMPolyTime fb2) :
    TMPolyTime (fun x => sideCode2Word (fi x) (fj x) (fb1 x) (fb2 x)) :=
  kit.pair_fun
    (polyTime_natAdd kit (polyTime_natMul kit (kit.const (encodeNat 8))
      (polyTime_natPair kit
        (polyTime_natPair kit (polyTime_unaryToEncodeNat kit hi) (polyTime_unaryToEncodeNat kit hj))
        (polyTime_natPair kit (polyTime_unaryToEncodeNat kit hb1) (polyTime_unaryToEncodeNat kit hb2))))
      (kit.const (encodeNat 3)))
    (polyTime_pair4 kit (kit.const [true, true]) (kit.pair_fun hb1 hb2) (kit.pair_fun hi hj)
      (kit.const []))

theorem polyTime_sideList (kit : PolyTimeKit) {fn : Word → Word} (hn : TMPolyTime fn) :
    TMPolyTime (fun x => sideListWord (fn x)) := by
  have hs0 : TMPolyTime (fun _ : Word =>
      encodeList id [pair (encodeNat 0) (pair4 [] (pair [] []) (pair [] []) [])]) := kit.const _
  have hs1Body : TMPolyTime (fun wi =>
      encodeList id [sideCode1Word wi [], sideCode1Word wi [true]]) :=
    kit.pair_fun (polyTime_sideCode1 kit kit.id (kit.const []))
      (kit.pair_fun (polyTime_sideCode1 kit kit.id (kit.const [true])) (kit.const []))
  have hs1 := polyTime_listFlatten kit (polyTime_ofFnUnary kit hs1Body hn)
  have hs2Inner : TMPolyTime (fun p =>
      encodeList id
        [ sideCode2Word (fst p) (sndWord p) [] [],
          sideCode2Word (fst p) (sndWord p) [] [true],
          sideCode2Word (fst p) (sndWord p) [true] [],
          sideCode2Word (fst p) (sndWord p) [true] [true] ]) :=
    kit.pair_fun (polyTime_sideCode2 kit kit.fst kit.snd (kit.const []) (kit.const []))
      (kit.pair_fun (polyTime_sideCode2 kit kit.fst kit.snd (kit.const []) (kit.const [true]))
        (kit.pair_fun (polyTime_sideCode2 kit kit.fst kit.snd (kit.const [true]) (kit.const []))
          (kit.pair_fun (polyTime_sideCode2 kit kit.fst kit.snd (kit.const [true]) (kit.const [true]))
            (kit.const []))))
  have hs2 := polyTime_listFlatten kit (polyTime_ofFnUnary kit
    (polyTime_listFlatten kit (polyTime_ofFnUnaryWith2 kit hs2Inner kit.id kit.id)) hn)
  have hs3 : TMPolyTime (fun _ : Word =>
      encodeList id [ sideCode3Word false false, sideCode3Word false true,
        sideCode3Word true false, sideCode3Word true true ]) := kit.const _
  exact polyTime_listAppend kit (polyTime_listAppend kit hs0 hs1)
    (polyTime_listAppend kit hs2 hs3)

def rowDesc {n : ℕ} (r : SLC.SubsetRows.Row n) : Word :=
  match r with
  | .inl () => pair (encodeNat (Encodable.encode r)) (pair3 [] [] [])
  | .inr (.inl (k, s)) =>
      pair (encodeNat (Encodable.encode r))
        (pair3 [true] (if k then [true] else []) (sndWord (sideDesc s)))
  | .inr (.inr (k, b)) =>
      pair (encodeNat (Encodable.encode r))
        (pair3 [true, true] (if k then [true] else []) (if b then [true] else []))

private theorem rowDesc_fst {n : ℕ} (r : SLC.SubsetRows.Row n) :
    fst (rowDesc r) = encodeNat (Encodable.encode r) := by
  rcases r with ⟨⟩ | ⟨k, s⟩ | ⟨k, b⟩
  · simp [rowDesc, fst_pair]
  · cases k <;> simp [rowDesc, fst_pair]
  · cases k <;> cases b <;> simp [rowDesc, fst_pair]

def rowSideLiftOneWord (bkU sideItem : Word) : Word :=
  let sc := fst sideItem
  let sp := sndWord sideItem
  let code := natAddWord (natMulWord (encodeNat 4)
    (natPairWord (unaryToEncodeNatWord bkU) sc)) (encodeNat 1)
  pair code (pair3 [true] bkU sp)

def rowDynWord (k b : Bool) : Word :=
  let kN : ℕ := if k then 1 else 0
  let bN : ℕ := if b then 1 else 0
  let c := 2 * (2 * Nat.pair kN bN + 1) + 1
  pair (encodeNat c)
    (pair3 [true, true] (if k then [true] else []) (if b then [true] else []))

def rowListWord (wn : Word) : Word :=
  let r0 := encodeList id [pair (encodeNat 0) (pair3 [] [] [])]
  let r1 := listFlattenWord (listMapWord (fun sideItem =>
    encodeList id [rowSideLiftOneWord [] sideItem, rowSideLiftOneWord [true] sideItem])
      (sideListWord wn))
  let r2 := encodeList id
    [ rowDynWord false false, rowDynWord false true,
      rowDynWord true false, rowDynWord true true ]
  sortPairsWord (listAppendWord (listAppendWord r0 r1) r2)

private theorem enc_row_inl {n : ℕ} :
    Encodable.encode (Sum.inl () : SLC.SubsetRows.Row n) = 0 := rfl
private theorem enc_row_inr_inl {n : ℕ} (k : Bool) (s : SLC.SubsetRows.Side n) :
    Encodable.encode (Sum.inr (.inl (k, s)) : SLC.SubsetRows.Row n) =
      4 * Nat.pair (if k then 1 else 0) (Encodable.encode s) + 1 := by
  have h01 : (2 * (2 * Nat.pair (if k then 1 else 0) (Encodable.encode s)) + 1) =
      4 * Nat.pair (if k then 1 else 0) (Encodable.encode s) + 1 := by ring
  rw [← h01]
  cases k <;> rcases s with ⟨⟩ | ⟨i, b⟩ | ⟨⟨i, j⟩, b1, b2⟩ | ⟨b1, b2⟩ <;> rfl
private theorem enc_row_inr_inr {n : ℕ} (k b : Bool) :
    Encodable.encode (Sum.inr (.inr (k, b)) : SLC.SubsetRows.Row n) =
      2 * (2 * Nat.pair (if k then 1 else 0) (if b then 1 else 0) + 1) + 1 := by
  cases k <;> cases b <;> rfl

private theorem rowSideLiftOneWord_eq {n : ℕ} (k : Bool) (s : SLC.SubsetRows.Side n) :
    rowSideLiftOneWord (if k then [true] else []) (sideDesc s) = rowDesc (.inr (.inl (k, s))) := by
  have hk : (if k then ([true] : Word) else []) = unary (if k then 1 else 0) := by
    cases k <;> rfl
  unfold rowSideLiftOneWord
  dsimp only
  rw [sideDesc_fst, hk, unaryToEncodeNatWord_unary, natPairWord_encodeNat, natMulWord_encodeNat,
    natAddWord_encodeNat, ← enc_row_inr_inl, ← hk]
  rfl

private theorem rowDynWord_eq {n : ℕ} (k b : Bool) :
    rowDynWord k b = rowDesc (.inr (.inr (k, b)) : SLC.SubsetRows.Row n) := by
  unfold rowDynWord rowDesc
  dsimp only
  rw [enc_row_inr_inr]

theorem rowListWord_eq (n : ℕ) :
    rowListWord (unary n) = encodeList rowDesc (Encodable.sortedUniv (SLC.SubsetRows.Row n)) := by
  unfold rowListWord
  dsimp only
  set xr0 : List (SLC.SubsetRows.Row n) := [.inl ()]
  set xr1 : List (SLC.SubsetRows.Row n) :=
    ((xsSide n).map (fun s => [Sum.inr (.inl (false, s)), Sum.inr (.inl (true, s))])).flatten
  set xr2 : List (SLC.SubsetRows.Row n) :=
    [.inr (.inr (false, false)), .inr (.inr (false, true)),
     .inr (.inr (true, false)), .inr (.inr (true, true))]
  have h0 : encodeList id [pair (encodeNat 0) (pair3 [] [] [])] =
      encodeList id (xr0.map rowDesc) := by
    simp [xr0, rowDesc, enc_row_inl]
  have h1 : listFlattenWord (listMapWord (fun sideItem =>
      encodeList id [rowSideLiftOneWord [] sideItem, rowSideLiftOneWord [true] sideItem])
        (sideListWord (unary n))) =
      encodeList id (xr1.map rowDesc) := by
    rw [sideListWord_eq, encodeList_eq_encodeList_id, listMapWord_encodeList]
    have hm : List.map (fun sideItem =>
          encodeList id [rowSideLiftOneWord [] sideItem, rowSideLiftOneWord [true] sideItem])
          ((xsSide n).map sideDesc) =
        List.map (fun s => encodeList id
          (([Sum.inr (.inl (false, s)), Sum.inr (.inl (true, s))] :
            List (SLC.SubsetRows.Row n)).map rowDesc)) (xsSide n) := by
      rw [List.map_map]
      refine List.map_congr_left fun s _ => ?_
      have hF : rowSideLiftOneWord [] (sideDesc s) = rowDesc (.inr (.inl (false, s))) := by
        simpa using rowSideLiftOneWord_eq false s
      have hT : rowSideLiftOneWord [true] (sideDesc s) = rowDesc (.inr (.inl (true, s))) := by
        simpa using rowSideLiftOneWord_eq true s
      simp [hF, hT]
    have hcomp : List.map (fun s => encodeList id
          (([Sum.inr (.inl (false, s)), Sum.inr (.inl (true, s))] :
            List (SLC.SubsetRows.Row n)).map rowDesc)) (xsSide n) =
        List.map (encodeList id) (List.map (fun l => l.map rowDesc)
          ((xsSide n).map (fun s => [Sum.inr (.inl (false, s)), Sum.inr (.inl (true, s))]))) := by
      rw [List.map_map, List.map_map]; rfl
    rw [hm, hcomp, ← encodeList_eq_encodeList_id (enc := encodeList id),
      listFlattenWord_encodeList, map_flatten_eq]
  have h2 : encodeList id [rowDynWord false false, rowDynWord false true,
      rowDynWord true false, rowDynWord true true] = encodeList id (xr2.map rowDesc) := by
    dsimp only [xr2]
    simp only [List.map_cons, List.map_nil]
    rw [rowDynWord_eq, rowDynWord_eq, rowDynWord_eq, rowDynWord_eq]
  rw [h0, h1, h2, listAppendWord_encodeList, listAppendWord_encodeList,
    ← List.map_append, ← List.map_append, ← encodeList_eq_encodeList_id]
  refine sortPairsWord_map_eq_sortedUniv rowDesc rowDesc_fst (xr0 ++ xr1 ++ xr2) ?_ ?_
  · have hr0 : xr0.Nodup := by simp [xr0]
    have hr1 : xr1.Nodup := by
      dsimp only [xr1]
      rw [List.nodup_flatten]
      refine ⟨fun l hl => ?_, ?_⟩
      · rw [List.mem_map] at hl; obtain ⟨s, _, rfl⟩ := hl; simp
      · rw [List.pairwise_map]
        refine (xsSide_nodup n).imp ?_
        intro s₁ s₂ hne x hx₁ hx₂
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx₁ hx₂
        rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;> cases h <;> exact hne rfl
    have hr2 : xr2.Nodup := by simp [xr2]
    have hd01 : List.Disjoint xr0 xr1 := by
      intro x hx0 hx1
      simp only [xr0, List.mem_cons, List.not_mem_nil, or_false] at hx0; subst hx0
      simp only [xr1, List.mem_flatten, List.mem_map] at hx1
      rcases hx1 with ⟨_, ⟨s, _, rfl⟩, h⟩; simp at h
    have hd012 : List.Disjoint (xr0 ++ xr1) xr2 := by
      intro x hx01 hx2
      simp only [xr2, List.mem_cons, List.not_mem_nil, or_false] at hx2
      simp only [List.mem_append, xr0, xr1, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatten, List.mem_map] at hx01
      rcases hx01 with rfl | ⟨_, ⟨s, _, rfl⟩, h1⟩
      · rcases hx2 with h | h | h | h <;> cases h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        rcases h1 with rfl | rfl <;> rcases hx2 with h | h | h | h <;> cases h
    exact (hr0.append hr1 hd01).append hr2 hd012
  · intro r
    rcases r with ⟨⟩ | ⟨k, s⟩ | ⟨k, b⟩
    · simp [xr0]
    · simp only [List.mem_append, xr1, List.mem_flatten, List.mem_map]
      left; right; refine ⟨_, ⟨s, mem_xsSide n s, rfl⟩, ?_⟩
      cases k <;> simp
    · cases k <;> cases b <;> simp [xr2]

theorem polyTime_rowList (kit : PolyTimeKit) {fn : Word → Word} (hn : TMPolyTime fn) :
    TMPolyTime (fun x => rowListWord (fn x)) := by
  have hlift : TMPolyTime (fun sideItem =>
      encodeList id [rowSideLiftOneWord [] sideItem, rowSideLiftOneWord [true] sideItem]) := by
    have hone : ∀ bk : Word, TMPolyTime (fun sideItem => rowSideLiftOneWord bk sideItem) := fun bk =>
      kit.pair_fun
        (polyTime_natAdd kit (polyTime_natMul kit (kit.const (encodeNat 4))
          (polyTime_natPair kit (kit.const (unaryToEncodeNatWord bk)) kit.fst))
          (kit.const (encodeNat 1)))
        (polyTime_pair3 kit (kit.const [true]) (kit.const bk) kit.snd)
    exact kit.pair_fun (hone []) (kit.pair_fun (hone [true]) (kit.const []))
  have hr0 : TMPolyTime (fun _ : Word => encodeList id [pair (encodeNat 0) (pair3 [] [] [])]) :=
    kit.const _
  have hr1 := polyTime_listFlatten kit (polyTime_listMap kit hlift (polyTime_sideList kit hn))
  have hr2 : TMPolyTime (fun _ : Word => encodeList id
      [rowDynWord false false, rowDynWord false true, rowDynWord true false, rowDynWord true true]) :=
    kit.const _
  exact polyTime_sortPairs kit (polyTime_listAppend kit (polyTime_listAppend kit hr0 hr1) hr2)

/-! ### Row/Column Entry Evaluators & `compileSSToLoop` / `compileSSDepthLoopComputable` -/

private theorem colDesc_snd_inl_false {n : ℕ} :
    sndWord (colDesc (.inl false : SLC.SubsetRows.Col n)) = pair4 [] [] [] [] :=
  sndWord_pair _ _

private theorem colDesc_snd_inl_true {n : ℕ} :
    sndWord (colDesc (.inl true : SLC.SubsetRows.Col n)) = pair4 [true] [] [] [] :=
  sndWord_pair _ _

private theorem colDesc_snd_inr_inl {n : ℕ} (i : Fin n) :
    sndWord (colDesc (.inr (.inl i) : SLC.SubsetRows.Col n)) =
      pair4 [true, true] (unary i.val) [] [] :=
  sndWord_pair _ _

private theorem colDesc_snd_inr_inr {n : ℕ} (i : Fin n) (j : Fin i.val) :
    sndWord (colDesc (.inr (.inr ⟨i, j⟩) : SLC.SubsetRows.Col n)) =
      pair4 [true, true, true] (unary i.val) (unary j.val) [] :=
  sndWord_pair _ _

def evalUnitHWord (cp : Word) : Word :=
  if fst4 cp == [] then encodeInt 1 else encodeInt 0

def evalUnitQWord (cp : Word) : Word :=
  if fst4 cp == [true] then encodeInt 1 else encodeInt 0

def evalUnitUWord (wu cp : Word) : Word :=
  if (fst4 cp == [true, true]) && (snd4 cp == wu) then encodeInt 1 else encodeInt 0

def evalUnitVWord (wi wj cp : Word) : Word :=
  if (fst4 cp == [true, true, true]) && (snd4 cp == wi) && (thd4 cp == wj) then
    encodeInt 1
  else encodeInt 0

def orientIntWord (wb wz : Word) : Word :=
  if wb.isEmpty then wz else intNegWord wz

theorem evalUnitHWord_eq {n : ℕ} (c : SLC.SubsetRows.Col n) :
    evalUnitHWord (sndWord (colDesc c)) = encodeInt (SLC.SubsetRows.h c) := by
  unfold evalUnitHWord
  rcases c with ⟨b⟩ | i | ⟨i, j⟩
  · cases b
    · rw [colDesc_snd_inl_false, fst4_pair4]; rfl
    · rw [colDesc_snd_inl_true, fst4_pair4]; simp [SLC.SubsetRows.h, SLC.SubsetRows.unit]
  · rw [colDesc_snd_inr_inl, fst4_pair4]; simp [SLC.SubsetRows.h, SLC.SubsetRows.unit]
  · rw [colDesc_snd_inr_inr, fst4_pair4]; simp [SLC.SubsetRows.h, SLC.SubsetRows.unit]

theorem evalUnitQWord_eq {n : ℕ} (c : SLC.SubsetRows.Col n) :
    evalUnitQWord (sndWord (colDesc c)) = encodeInt (SLC.SubsetRows.q c) := by
  unfold evalUnitQWord
  rcases c with ⟨b⟩ | i | ⟨i, j⟩
  · cases b
    · rw [colDesc_snd_inl_false, fst4_pair4]; simp [SLC.SubsetRows.q, SLC.SubsetRows.unit]
    · rw [colDesc_snd_inl_true, fst4_pair4]; rfl
  · rw [colDesc_snd_inr_inl, fst4_pair4]; simp [SLC.SubsetRows.q, SLC.SubsetRows.unit]
  · rw [colDesc_snd_inr_inr, fst4_pair4]; simp [SLC.SubsetRows.q, SLC.SubsetRows.unit]

theorem evalUnitUWord_eq {n : ℕ} (i : Fin n) (c : SLC.SubsetRows.Col n) :
    evalUnitUWord (unary i.val) (sndWord (colDesc c)) = encodeInt (SLC.SubsetRows.u i c) := by
  unfold evalUnitUWord
  rcases c with ⟨b⟩ | i' | ⟨i', j'⟩
  · cases b
    · rw [colDesc_snd_inl_false, fst4_pair4]; simp [SLC.SubsetRows.u, SLC.SubsetRows.unit]
    · rw [colDesc_snd_inl_true, fst4_pair4]; simp [SLC.SubsetRows.u, SLC.SubsetRows.unit]
  · rw [colDesc_snd_inr_inl, fst4_pair4, snd4_pair4]
    have htag : ([true, true] == ([true, true] : Word)) = true := rfl
    rw [htag, Bool.true_and]
    by_cases heq : i = i'
    · subst heq; simp [SLC.SubsetRows.u, SLC.SubsetRows.unit]
    · have hne : (unary i'.val == unary i.val) = false := by
        rw [beq_eq_false_iff_ne]; intro h; apply heq; exact Fin.ext (unary_injective h.symm)
      rw [hne]
      have hneq : (Sum.inr (.inl i) : SLC.SubsetRows.Col n) ≠ Sum.inr (.inl i') := by
        intro h; cases h; exact heq rfl
      simp [SLC.SubsetRows.u, SLC.SubsetRows.unit, hneq]
  · rw [colDesc_snd_inr_inr, fst4_pair4]; simp [SLC.SubsetRows.u, SLC.SubsetRows.unit]

theorem evalUnitVWord_eq {n : ℕ} (ij : SLC.SubsetRows.Pair n) (c : SLC.SubsetRows.Col n) :
    evalUnitVWord (unary ij.1.val) (unary ij.2.val) (sndWord (colDesc c)) =
      encodeInt (SLC.SubsetRows.v ij c) := by
  rcases ij with ⟨i, j⟩
  unfold evalUnitVWord
  rcases c with ⟨b⟩ | i' | ⟨i', j'⟩
  · cases b
    · rw [colDesc_snd_inl_false, fst4_pair4]; simp [SLC.SubsetRows.v, SLC.SubsetRows.unit]
    · rw [colDesc_snd_inl_true, fst4_pair4]; simp [SLC.SubsetRows.v, SLC.SubsetRows.unit]
  · rw [colDesc_snd_inr_inl, fst4_pair4]; simp [SLC.SubsetRows.v, SLC.SubsetRows.unit]
  · rw [colDesc_snd_inr_inr, fst4_pair4, snd4_pair4, thd4_pair4]
    have htag : ([true, true, true] == ([true, true, true] : Word)) = true := rfl
    rw [htag, Bool.true_and]
    by_cases heq : (⟨i, j⟩ : SLC.SubsetRows.Pair n) = ⟨i', j'⟩
    · cases heq; simp [SLC.SubsetRows.v, SLC.SubsetRows.unit]
    · have hne : ((unary i'.val == unary i.val) && (unary j'.val == unary j.val)) = false := by
        rw [Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
        by_contra h
        push Not at h
        apply heq
        have hi : i = i' := Fin.ext (unary_injective h.1.symm)
        subst hi
        have hj : j = j' := Fin.ext (unary_injective h.2.symm)
        subst hj
        rfl
      rw [hne]
      have hneq : (Sum.inr (.inr ⟨i, j⟩) : SLC.SubsetRows.Col n) ≠ Sum.inr (.inr ⟨i', j'⟩) := by
        intro h; cases h; exact heq rfl
      simp [SLC.SubsetRows.v, SLC.SubsetRows.unit, hneq]

theorem orientIntWord_eq (b : Bool) (z : ℤ) :
    orientIntWord (if b then [true] else []) (encodeInt z) = encodeInt (if b then -z else z) := by
  cases b <;> simp [orientIntWord, intNegWord_encodeInt]

theorem polyTime_evalUnitH (kit : PolyTimeKit) {fcp : Word → Word} (hcp : TMPolyTime fcp) :
    TMPolyTime (fun x => evalUnitHWord (fcp x)) := by
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (kit.wordEq (polyTime_fst4 kit hcp) (kit.const []))
      (kit.const (encodeInt 1)) (kit.const (encodeInt 0)))
  unfold evalUnitHWord; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

theorem polyTime_evalUnitQ (kit : PolyTimeKit) {fcp : Word → Word} (hcp : TMPolyTime fcp) :
    TMPolyTime (fun x => evalUnitQWord (fcp x)) := by
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (kit.wordEq (polyTime_fst4 kit hcp) (kit.const [true]))
      (kit.const (encodeInt 1)) (kit.const (encodeInt 0)))
  unfold evalUnitQWord; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

theorem polyTime_evalUnitU (kit : PolyTimeKit) {fwu fcp : Word → Word}
    (hwu : TMPolyTime fwu) (hcp : TMPolyTime fcp) :
    TMPolyTime (fun x => evalUnitUWord (fwu x) (fcp x)) := by
  have hcond := polyTime_and kit
    (kit.wordEq (polyTime_fst4 kit hcp) (kit.const [true, true]))
    (kit.wordEq (polyTime_snd4 kit hcp) hwu)
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const (encodeInt 1)) (kit.const (encodeInt 0)))
  unfold evalUnitUWord; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

theorem polyTime_evalUnitV (kit : PolyTimeKit) {fwi fwj fcp : Word → Word}
    (hwi : TMPolyTime fwi) (hwj : TMPolyTime fwj) (hcp : TMPolyTime fcp) :
    TMPolyTime (fun x => evalUnitVWord (fwi x) (fwj x) (fcp x)) := by
  have hcond := polyTime_and kit
    (polyTime_and kit
      (kit.wordEq (polyTime_fst4 kit hcp) (kit.const [true, true, true]))
      (kit.wordEq (polyTime_snd4 kit hcp) hwi))
    (kit.wordEq (polyTime_thd4 kit hcp) hwj)
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const (encodeInt 1)) (kit.const (encodeInt 0)))
  unfold evalUnitVWord; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

theorem polyTime_orientInt (kit : PolyTimeKit) {fwb fwz : Word → Word}
    (hwb : TMPolyTime fwb) (hwz : TMPolyTime fwz) :
    TMPolyTime (fun x => orientIntWord (fwb x) (fwz x)) := by
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (kit.comp kit.isEmpty hwb) hwz (polyTime_intNeg kit hwz))
  unfold orientIntWord; simp only [not_isEmpty_ite_bool, isEmpty_ite_bool, Bool.not_not]

def evalSideWord (sidePay cp wtarget was : Word) : Word :=
  let skind := fst4 sidePay
  let b1 := fst (snd4 sidePay)
  let b2 := sndWord (snd4 sidePay)
  let iU := fst (thd4 sidePay)
  let jU := sndWord (thd4 sidePay)
  if skind == [] then evalUnitHWord cp
  else if skind == [true] then
    if b1.isEmpty then evalUnitUWord iU cp
    else intSubWord (evalUnitHWord cp) (evalUnitUWord iU cp)
  else if skind == [true, true] then
    if b1.isEmpty then
      if b2.isEmpty then evalUnitVWord iU jU cp
      else intSubWord (evalUnitUWord iU cp) (evalUnitVWord iU jU cp)
    else
      if b2.isEmpty then intSubWord (evalUnitUWord jU cp) (evalUnitVWord iU jU cp)
      else intSubWord (evalUnitVWord iU jU cp)
        (intSubWord (intAddWord (evalUnitUWord iU cp) (evalUnitUWord jU cp)) (evalUnitHWord cp))
  else
    if b1.isEmpty then
      let linW := if fst4 cp == [true, true] then intOfNatWord (natPow8Word (true :: snd4 cp))
        else encodeInt 0
      orientIntWord b2 (intSubWord (evalUnitQWord cp) linW)
    else
      let linA := if fst4 cp == [true, true] then intOfNatWord (listGetWord (snd4 cp) was)
        else encodeInt 0
      let th := if fst4 cp == [] then intOfNatWord wtarget else encodeInt 0
      orientIntWord b2 (intSubWord linA th)

theorem evalSideWord_eq (I : SLC.SubsetRows.FiniteInstance) (s : SLC.SubsetRows.Side I.n)
    (c : SLC.SubsetRows.Col I.n) :
    evalSideWord (sndWord (sideDesc s)) (sndWord (colDesc c)) (encodeNat I.target)
      (encodeList encodeNat (List.ofFn I.a)) =
      encodeInt (SLC.SubsetRows.side I.data s c) := by
  have hget : ∀ i : Fin I.n,
      listGetWord (unary i.val) (encodeList encodeNat (List.ofFn I.a)) = encodeNat (I.a i) := by
    intro i
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList i.val (List.map encodeNat (List.ofFn I.a))
      (by simp), List.getElem_map, List.getElem_ofFn]
  rcases s with ⟨⟩ | ⟨i, b⟩ | ⟨⟨i, j⟩, b1, b2⟩ | ⟨b1, b2⟩
  · unfold evalSideWord sideDesc; dsimp only
    simp only [sndWord_pair, fst4_pair4, beq_iff_eq, ↓reduceIte, evalUnitHWord_eq]; rfl
  · unfold evalSideWord sideDesc; dsimp only
    simp only [sndWord_pair, fst4_pair4, snd4_pair4, thd4_pair4, fst_pair, sndWord_pair, beq_iff_eq]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil,
        show ([true] : Word) ≠ [] by decide, evalUnitUWord_eq]; rfl
    · simp only [↓reduceIte, List.isEmpty_cons, Bool.false_eq_true,
        show ([true] : Word) ≠ [] by decide, evalUnitHWord_eq, evalUnitUWord_eq,
        intSubWord_encodeInt]; rfl
  · unfold evalSideWord sideDesc; dsimp only
    simp only [sndWord_pair, fst4_pair4, snd4_pair4, thd4_pair4, fst_pair, sndWord_pair, beq_iff_eq,
      show ([true, true] : Word) ≠ [] by decide,
      show ([true, true] : Word) ≠ [true] by decide, ↓reduceIte]
    cases b1 <;> cases b2
    · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
      rw [evalUnitVWord_eq ⟨i, j⟩ c]; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, List.isEmpty_cons]
      rw [evalUnitUWord_eq i c, evalUnitVWord_eq ⟨i, j⟩ c, intSubWord_encodeInt]; rfl
    · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_cons, List.isEmpty_nil]
      rw [evalUnitUWord_eq ⟨j.val, lt_trans j.isLt i.isLt⟩ c, evalUnitVWord_eq ⟨i, j⟩ c,
        intSubWord_encodeInt]; rfl
    · simp only [↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
      rw [evalUnitUWord_eq i c, evalUnitUWord_eq ⟨j.val, lt_trans j.isLt i.isLt⟩ c,
        evalUnitVWord_eq ⟨i, j⟩ c, evalUnitHWord_eq c, intAddWord_encodeInt,
        intSubWord_encodeInt, intSubWord_encodeInt]; rfl
  · unfold evalSideWord sideDesc; dsimp only
    simp only [sndWord_pair, fst4_pair4, snd4_pair4, fst_pair, sndWord_pair, beq_iff_eq,
      show ([true, true, true] : Word) ≠ [] by decide,
      show ([true, true, true] : Word) ≠ [true] by decide,
      show ([true, true, true] : Word) ≠ [true, true] by decide, ↓reduceIte]
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
      have hlinW : (if fst4 (sndWord (colDesc c)) = [true, true] then
          intOfNatWord (natPow8Word (true :: snd4 (sndWord (colDesc c)))) else encodeInt 0) =
          encodeInt (SLC.SubsetRows.lin SLC.Fields.weight c) := by
        rcases c with ⟨b⟩ | ci | ⟨ci, cj⟩
        · cases b
          · rw [colDesc_snd_inl_false, fst4_pair4]; simp [SLC.SubsetRows.lin]
          · rw [colDesc_snd_inl_true, fst4_pair4]; simp [SLC.SubsetRows.lin]
        · rw [colDesc_snd_inr_inl, fst4_pair4, snd4_pair4, if_pos rfl]
          have hsucc : true :: unary ci.val = unary (ci.val + 1) := by
            simp [unary, List.replicate_succ]
          rw [hsucc, natPow8Word_unary, intOfNatWord_encodeNat]; rfl
        · rw [colDesc_snd_inr_inr, fst4_pair4]; simp [SLC.SubsetRows.lin]
      rw [hlinW, evalUnitQWord_eq, intSubWord_encodeInt, orientIntWord_eq]
      cases b2 <;> rfl
    · simp only [↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
      have hlinA : (if fst4 (sndWord (colDesc c)) = [true, true] then
          intOfNatWord (listGetWord (snd4 (sndWord (colDesc c))) (encodeList encodeNat (List.ofFn I.a)))
          else encodeInt 0) = encodeInt (SLC.SubsetRows.lin I.data.a c) := by
        rcases c with ⟨b⟩ | ci | ⟨ci, cj⟩
        · cases b
          · rw [colDesc_snd_inl_false, fst4_pair4]; simp [SLC.SubsetRows.lin]
          · rw [colDesc_snd_inl_true, fst4_pair4]; simp [SLC.SubsetRows.lin]
        · rw [colDesc_snd_inr_inl, fst4_pair4, snd4_pair4, if_pos rfl, hget ci,
            intOfNatWord_encodeNat]
          simp [SLC.SubsetRows.lin, SLC.SubsetRows.FiniteInstance.data, SLC.SubsetRows.finite]
        · rw [colDesc_snd_inr_inr, fst4_pair4]; simp [SLC.SubsetRows.lin]
      have hth : (if fst4 (sndWord (colDesc c)) = [] then intOfNatWord (encodeNat I.target)
          else encodeInt 0) = encodeInt ((I.data.target : ℤ) • SLC.SubsetRows.h c) := by
        rcases c with ⟨b⟩ | ci | ⟨ci, cj⟩
        · cases b
          · rw [colDesc_snd_inl_false, fst4_pair4, if_pos rfl, intOfNatWord_encodeNat]
            simp [SLC.SubsetRows.h, SLC.SubsetRows.unit,
              SLC.SubsetRows.FiniteInstance.data, SLC.SubsetRows.finite]
          · rw [colDesc_snd_inl_true, fst4_pair4]; simp [SLC.SubsetRows.h, SLC.SubsetRows.unit]
        · rw [colDesc_snd_inr_inl, fst4_pair4]; simp [SLC.SubsetRows.h, SLC.SubsetRows.unit]
        · rw [colDesc_snd_inr_inr, fst4_pair4]; simp [SLC.SubsetRows.h, SLC.SubsetRows.unit]
      rw [hlinA, hth, intSubWord_encodeInt, orientIntWord_eq]
      cases b2 <;> rfl

theorem polyTime_evalSide (kit : PolyTimeKit) {fside fcp fwt fwas : Word → Word}
    (hs : TMPolyTime fside) (hcp : TMPolyTime fcp) (hwt : TMPolyTime fwt) (hwas : TMPolyTime fwas) :
    TMPolyTime (fun x => evalSideWord (fside x) (fcp x) (fwt x) (fwas x)) := by
  have hsk := polyTime_fst4 kit hs
  have hb1 := kit.comp kit.fst (polyTime_snd4 kit hs)
  have hb2 := kit.comp kit.snd (polyTime_snd4 kit hs)
  have hiU := kit.comp kit.fst (polyTime_thd4 kit hs)
  have hjU := kit.comp kit.snd (polyTime_thd4 kit hs)
  have huH := polyTime_evalUnitH kit hcp
  have huQ := polyTime_evalUnitQ kit hcp
  have huUi := polyTime_evalUnitU kit hiU hcp
  have huUj := polyTime_evalUnitU kit hjU hcp
  have huV := polyTime_evalUnitV kit hiU hjU hcp
  have hbr0 := huH
  have hbr1 := kit.ite (kit.comp kit.isEmpty hb1) huUi (polyTime_intSub kit huH huUi)
  have hbr2_f := kit.ite (kit.comp kit.isEmpty hb2) huV (polyTime_intSub kit huUi huV)
  have hbr2_t := kit.ite (kit.comp kit.isEmpty hb2) (polyTime_intSub kit huUj huV)
    (polyTime_intSub kit huV (polyTime_intSub kit (polyTime_intAdd kit huUi huUj) huH))
  have hbr2 := kit.ite (kit.comp kit.isEmpty hb1) hbr2_f hbr2_t
  have hlinW := kit.ite (kit.wordEq (polyTime_fst4 kit hcp) (kit.const [true, true]))
    (polyTime_intOfNat kit (polyTime_natPow8 kit (kit.comp (kit.cons true) (polyTime_snd4 kit hcp))))
    (kit.const (encodeInt 0))
  have hlinA := kit.ite (kit.wordEq (polyTime_fst4 kit hcp) (kit.const [true, true]))
    (polyTime_intOfNat kit (polyTime_listGet kit (polyTime_snd4 kit hcp) hwas))
    (kit.const (encodeInt 0))
  have hth := kit.ite (kit.wordEq (polyTime_fst4 kit hcp) (kit.const []))
    (polyTime_intOfNat kit hwt) (kit.const (encodeInt 0))
  have hbr3 := kit.ite (kit.comp kit.isEmpty hb1)
    (polyTime_orientInt kit hb2 (polyTime_intSub kit huQ hlinW))
    (polyTime_orientInt kit hb2 (polyTime_intSub kit hlinA hth))
  have hall := kit.ite (kit.wordEq hsk (kit.const [])) hbr0
    (kit.ite (kit.wordEq hsk (kit.const [true])) hbr1
      (kit.ite (kit.wordEq hsk (kit.const [true, true])) hbr2 hbr3))
  refine tmpoly_congr (fun x => ?_) hall
  unfold evalSideWord; dsimp only
  simp only [not_isEmpty_ite_bool, isEmpty_ite_bool, not_isEmpty_boolWord, Bool.not_not]

def evalDynWord (b0 cp : Word) : Word :=
  if b0.isEmpty then intAddWord (evalUnitHWord cp) (evalUnitQWord cp)
  else
    let tag := fst4 cp
    if tag == [true] then encodeInt 1
    else if tag == [true, true] then
      let w := natPow8Word (true :: snd4 cp)
      intOfNatWord (natMulWord w w)
    else if tag == [true, true, true] then
      let wi := natPow8Word (true :: snd4 cp)
      let wj := natPow8Word (true :: thd4 cp)
      intOfNatWord (natMulWord (encodeNat 2) (natMulWord wi wj))
    else encodeInt 0

theorem evalDynWord_eq {n : ℕ} (k : Bool) (c : SLC.SubsetRows.Col n) :
    evalDynWord (if k then [true] else []) (sndWord (colDesc c)) =
      encodeInt (SLC.SubsetRows.dynamics n k c) := by
  cases k
  · unfold evalDynWord; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil,
      evalUnitHWord_eq, evalUnitQWord_eq, intAddWord_encodeInt]; rfl
  · unfold evalDynWord; dsimp only
    rw [if_neg (by decide)]
    rcases c with ⟨b⟩ | ci | ⟨ci, cj⟩
    · cases b
      · rw [colDesc_snd_inl_false, fst4_pair4]
        simp [SLC.SubsetRows.dynamics, SLC.SubsetRows.q,
          SLC.SubsetRows.unit, SLC.SubsetRows.lin, SLC.SubsetRows.cross]
      · rw [colDesc_snd_inl_true, fst4_pair4]
        simp [SLC.SubsetRows.dynamics, SLC.SubsetRows.q,
          SLC.SubsetRows.unit, SLC.SubsetRows.lin, SLC.SubsetRows.cross]
    · rw [colDesc_snd_inr_inl]
      simp only [fst4_pair4, snd4_pair4, beq_iff_eq, ↓reduceIte,
        show ([true, true] : Word) ≠ [true] by decide]
      have hsucc : true :: unary ci.val = unary (ci.val + 1) := by
        simp [unary, List.replicate_succ]
      rw [hsucc, natPow8Word_unary, natMulWord_encodeNat, intOfNatWord_encodeNat]
      simp [SLC.SubsetRows.dynamics, SLC.SubsetRows.q, SLC.SubsetRows.unit,
        SLC.SubsetRows.lin, SLC.SubsetRows.cross, SLC.Fields.weight, sq]
    · rw [colDesc_snd_inr_inr]
      simp only [fst4_pair4, snd4_pair4, thd4_pair4, beq_iff_eq, ↓reduceIte,
        show ([true, true, true] : Word) ≠ [true] by decide,
        show ([true, true, true] : Word) ≠ [true, true] by decide]
      have hs1 : true :: unary ci.val = unary (ci.val + 1) := by simp [unary, List.replicate_succ]
      have hs2 : true :: unary cj.val = unary (cj.val + 1) := by simp [unary, List.replicate_succ]
      rw [hs1, hs2, natPow8Word_unary, natPow8Word_unary, natMulWord_encodeNat,
        natMulWord_encodeNat, intOfNatWord_encodeNat]
      simp [SLC.SubsetRows.dynamics, SLC.SubsetRows.q, SLC.SubsetRows.unit,
        SLC.SubsetRows.lin, SLC.SubsetRows.cross, SLC.Fields.weight]

theorem polyTime_evalDyn (kit : PolyTimeKit) {fb0 fcp : Word → Word}
    (hb0 : TMPolyTime fb0) (hcp : TMPolyTime fcp) :
    TMPolyTime (fun x => evalDynWord (fb0 x) (fcp x)) := by
  have htag := polyTime_fst4 kit hcp
  have hwi := polyTime_natPow8 kit (kit.comp (kit.cons true) (polyTime_snd4 kit hcp))
  have hwj := polyTime_natPow8 kit (kit.comp (kit.cons true) (polyTime_thd4 kit hcp))
  have hb_u := polyTime_intOfNat kit (polyTime_natMul kit hwi hwi)
  have hb_v := polyTime_intOfNat kit (polyTime_natMul kit (kit.const (encodeNat 2))
    (polyTime_natMul kit hwi hwj))
  have htrue := kit.ite (kit.wordEq htag (kit.const [true])) (kit.const (encodeInt 1))
    (kit.ite (kit.wordEq htag (kit.const [true, true])) hb_u
      (kit.ite (kit.wordEq htag (kit.const [true, true, true])) hb_v (kit.const (encodeInt 0))))
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (kit.comp kit.isEmpty hb0) (polyTime_intAdd kit (polyTime_evalUnitH kit hcp)
      (polyTime_evalUnitQ kit hcp)) htrue)
  unfold evalDynWord; dsimp only; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

private theorem rowDesc_snd_inl {n : ℕ} :
    sndWord (rowDesc (.inl () : SLC.SubsetRows.Row n)) = pair3 [] [] [] :=
  sndWord_pair _ _

private theorem rowDesc_snd_inr_inl {n : ℕ} (k : Bool) (s : SLC.SubsetRows.Side n) :
    sndWord (rowDesc (.inr (.inl (k, s)) : SLC.SubsetRows.Row n)) =
      pair3 [true] (if k then [true] else []) (sndWord (sideDesc s)) :=
  sndWord_pair _ _

private theorem rowDesc_snd_inr_inr {n : ℕ} (k b : Bool) :
    sndWord (rowDesc (.inr (.inr (k, b)) : SLC.SubsetRows.Row n)) =
      pair3 [true, true] (if k then [true] else []) (if b then [true] else []) :=
  sndWord_pair _ _

def evalRowColAWord (rp cp wtarget was : Word) : Word :=
  let kind := fst3 rp
  let b0 := snd3 rp
  let sp := thd3 rp
  if kind == [] then evalUnitHWord cp
  else if kind == [true] then
    if b0.isEmpty then evalSideWord sp cp wtarget was else encodeInt 0
  else
    orientIntWord sp (evalDynWord b0 cp)

def evalRowColBWord (rp cp wtarget was : Word) : Word :=
  let kind := fst3 rp
  let b0 := snd3 rp
  let sp := thd3 rp
  if kind == [] then encodeInt 0
  else if kind == [true] then
    if !b0.isEmpty then evalSideWord sp cp wtarget was else encodeInt 0
  else
    let u := if b0.isEmpty then evalUnitHWord cp else evalUnitQWord cp
    intNegWord (orientIntWord sp u)

def evalRowRhsWord (rp : Word) : Word :=
  if fst3 rp == [] then encodeInt 1 else encodeInt 0

theorem evalRowColAWord_eq (I : SLC.SubsetRows.FiniteInstance)
    (r : SLC.SubsetRows.Row I.n) (c : SLC.SubsetRows.Col I.n) :
    evalRowColAWord (sndWord (rowDesc r)) (sndWord (colDesc c)) (encodeNat I.target)
      (encodeList encodeNat (List.ofFn I.a)) = encodeInt (SLC.SubsetRows.A I.data r c) := by
  rcases r with ⟨⟩ | ⟨k, s⟩ | ⟨k, b⟩
  · unfold evalRowColAWord
    rw [rowDesc_snd_inl]
    simp only [fst3_pair3, beq_iff_eq, ↓reduceIte, evalUnitHWord_eq]; rfl
  · unfold evalRowColAWord
    rw [rowDesc_snd_inr_inl]
    simp only [fst3_pair3, snd3_pair3, thd3_pair3, beq_iff_eq]
    cases k
    · simp [evalSideWord_eq]; rfl
    · simp; rfl
  · unfold evalRowColAWord
    rw [rowDesc_snd_inr_inr]
    simp only [fst3_pair3, snd3_pair3, thd3_pair3, beq_iff_eq,
      show ([true, true] : Word) ≠ [] by decide,
      show ([true, true] : Word) ≠ [true] by decide, ↓reduceIte, evalDynWord_eq, orientIntWord_eq]
    cases b <;> rfl

theorem evalRowColBWord_eq (I : SLC.SubsetRows.FiniteInstance)
    (r : SLC.SubsetRows.Row I.n) (c : SLC.SubsetRows.Col I.n) :
    evalRowColBWord (sndWord (rowDesc r)) (sndWord (colDesc c)) (encodeNat I.target)
      (encodeList encodeNat (List.ofFn I.a)) = encodeInt (SLC.SubsetRows.B I.data r c) := by
  rcases r with ⟨⟩ | ⟨k, s⟩ | ⟨k, b⟩
  · unfold evalRowColBWord
    rw [rowDesc_snd_inl]
    simp only [fst3_pair3, beq_iff_eq, ↓reduceIte]; rfl
  · unfold evalRowColBWord
    rw [rowDesc_snd_inr_inl]
    simp only [fst3_pair3, snd3_pair3, thd3_pair3, beq_iff_eq]
    cases k
    · simp; rfl
    · simp [evalSideWord_eq]; rfl
  · unfold evalRowColBWord
    rw [rowDesc_snd_inr_inr]
    simp only [fst3_pair3, snd3_pair3, thd3_pair3, beq_iff_eq,
      show ([true, true] : Word) ≠ [] by decide,
      show ([true, true] : Word) ≠ [true] by decide, ↓reduceIte]
    have hu : (if (if k = true then ([true] : Word) else []).isEmpty then
        evalUnitHWord (sndWord (colDesc c)) else evalUnitQWord (sndWord (colDesc c))) =
        encodeInt (SLC.SubsetRows.unit (.inl k) c) := by
      cases k
      · simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, evalUnitHWord_eq]; rfl
      · simp only [↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, evalUnitQWord_eq]; rfl
    rw [hu, orientIntWord_eq, intNegWord_encodeInt]
    cases b <;> rfl

theorem evalRowRhsWord_eq {n : ℕ} (r : SLC.SubsetRows.Row n) :
    evalRowRhsWord (sndWord (rowDesc r)) = encodeInt (SLC.SubsetRows.rhs r) := by
  rcases r with ⟨⟩ | ⟨k, s⟩ | ⟨k, b⟩
  · unfold evalRowRhsWord; rw [rowDesc_snd_inl, fst3_pair3]; rfl
  · cases k <;> (unfold evalRowRhsWord; rw [rowDesc_snd_inr_inl, fst3_pair3]; rfl)
  · cases k <;> cases b <;> (unfold evalRowRhsWord; rw [rowDesc_snd_inr_inr, fst3_pair3]; rfl)

theorem polyTime_evalRowColA (kit : PolyTimeKit) {frp fcp fwt fwas : Word → Word}
    (hr : TMPolyTime frp) (hcp : TMPolyTime fcp) (hwt : TMPolyTime fwt) (hwas : TMPolyTime fwas) :
    TMPolyTime (fun x => evalRowColAWord (frp x) (fcp x) (fwt x) (fwas x)) := by
  have hk := polyTime_fst3 kit hr
  have hb0 := polyTime_snd3 kit hr
  have hsp := polyTime_thd3 kit hr
  have h1 := kit.ite (kit.comp kit.isEmpty hb0) (polyTime_evalSide kit hsp hcp hwt hwas)
    (kit.const (encodeInt 0))
  have h2 := polyTime_orientInt kit hsp (polyTime_evalDyn kit hb0 hcp)
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (kit.wordEq hk (kit.const [])) (polyTime_evalUnitH kit hcp)
      (kit.ite (kit.wordEq hk (kit.const [true])) h1 h2))
  unfold evalRowColAWord; dsimp only; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

theorem polyTime_evalRowColB (kit : PolyTimeKit) {frp fcp fwt fwas : Word → Word}
    (hr : TMPolyTime frp) (hcp : TMPolyTime fcp) (hwt : TMPolyTime fwt) (hwas : TMPolyTime fwas) :
    TMPolyTime (fun x => evalRowColBWord (frp x) (fcp x) (fwt x) (fwas x)) := by
  have hk := polyTime_fst3 kit hr
  have hb0 := polyTime_snd3 kit hr
  have hsp := polyTime_thd3 kit hr
  have h1 := kit.ite (polyTime_not kit (kit.comp kit.isEmpty hb0))
    (polyTime_evalSide kit hsp hcp hwt hwas) (kit.const (encodeInt 0))
  have hu := kit.ite (kit.comp kit.isEmpty hb0) (polyTime_evalUnitH kit hcp)
    (polyTime_evalUnitQ kit hcp)
  have h2 := polyTime_intNeg kit (polyTime_orientInt kit hsp hu)
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (kit.wordEq hk (kit.const [])) (kit.const (encodeInt 0))
      (kit.ite (kit.wordEq hk (kit.const [true])) h1 h2))
  unfold evalRowColBWord; dsimp only; simp only [not_isEmpty_ite_bool, isEmpty_ite_bool,
    not_isEmpty_boolWord, Bool.not_not]

theorem polyTime_evalRowRhs (kit : PolyTimeKit) {frp : Word → Word} (hr : TMPolyTime frp) :
    TMPolyTime (fun x => evalRowRhsWord (frp x)) := by
  refine tmpoly_congr (fun x => ?_) (kit.ite (kit.wordEq (polyTime_fst3 kit hr) (kit.const []))
    (kit.const (encodeInt 1)) (kit.const (encodeInt 0)))
  unfold evalRowRhsWord; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

/-! ### `compileSSToLoop` (`#1(ii)`, `#13`, `#29`) -/

private theorem sortedUniv_getElem_eq_fintypeEquivFin_symm {α : Type} [Fintype α] [Encodable α]
    (i : ℕ) (hi : i < Fintype.card α) :
    (Encodable.sortedUniv α)[i]'(by rw [Encodable.length_sortedUniv]; exact hi) =
      (@Encodable.fintypeEquivFin α _ _).symm ⟨i, hi⟩ := by
  have hcast : ∀ {m k : ℕ} (hm : m = k) (hi : i < k),
      ((Equiv.cast (congrArg Fin hm)).symm ⟨i, hi⟩).val = i := fun hm hi => by
    cases hm; rfl
  unfold Encodable.fintypeEquivFin
  simp only [Equiv.symm_trans_apply, Equiv.symm_symm,
    List.Nodup.getEquivOfForallMemList_apply, List.get_eq_getElem,
    hcast (Encodable.length_sortedUniv α) hi]

def evalToLoopRowWord (envRow : Word) : Word :=
  let cols := fst3 (fst envRow)
  let wtarget := snd3 (fst envRow)
  let was := thd3 (fst envRow)
  let rp := sndWord envRow
  let dimU := listLengthUnaryWord cols
  let wa := ofFnUnaryWithWord (fun q =>
    let qenv := fst (fst q)
    let qcols := sndWord (fst q)
    let jU := sndWord q
    let c := sndWord (listGetWord jU qcols)
    evalRowColAWord (fst3 qenv) c (snd3 qenv) (thd3 qenv)) dimU (pair (pair3 rp wtarget was) cols)
  let wb := ofFnUnaryWithWord (fun q =>
    let qenv := fst (fst q)
    let qcols := sndWord (fst q)
    let jU := sndWord q
    let c := sndWord (listGetWord jU qcols)
    evalRowColBWord (fst3 qenv) c (snd3 qenv) (thd3 qenv)) dimU (pair (pair3 rp wtarget was) cols)
  encodeRowWord wa wb (evalRowRhsWord rp)

def compileSSToLoopWord (w : Word) : Word :=
  if !(isValidSSInstanceWord w).isEmpty then
    let wn := fst3 w
    let wtarget := snd3 w
    let was := thd3 w
    let cols := colListWord wn
    let rows := rowListWord wn
    let dimU := listLengthUnaryWord cols
    let cntU := listLengthUnaryWord rows
    let wrows := ofFnUnaryWithWord (fun p =>
      let env := fst (fst p)
      let prows := sndWord (fst p)
      let iU := sndWord p
      let rp := sndWord (listGetWord iU prows)
      evalToLoopRowWord (pair env rp)) cntU (pair (pair3 cols wtarget was) rows)
    encodePackedRowsWord dimU cntU wrows
  else encLoopPacked trivialC1Loop

theorem compileSSToLoopWord_valid (I : SLC.SubsetRows.FiniteInstance) :
    compileSSToLoopWord (SLC.Master.encodeSSInstance I) = encLoopPacked I.toLoop := by
  unfold compileSSToLoopWord
  have hval : (!(isValidSSInstanceWord (SLC.Master.encodeSSInstance I)).isEmpty) = true :=
    (isValidSSInstanceWord_iff_exists _).mpr ⟨I, rfl⟩
  rw [if_pos hval, SLC.Master.encodeSSInstance]
  dsimp only
  rw [fst3_pair3, snd3_pair3, thd3_pair3]
  have hcols : colListWord (unary I.n) = encodeList colDesc (Encodable.sortedUniv (SLC.SubsetRows.Col I.n)) :=
    colListWord_eq I.n
  have hrows : rowListWord (unary I.n) = encodeList rowDesc (Encodable.sortedUniv (SLC.SubsetRows.Row I.n)) :=
    rowListWord_eq I.n
  have hdim : listLengthUnaryWord (colListWord (unary I.n)) = unary (SLC.SubsetRows.dimension I.n) := by
    rw [hcols, encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map,
      Encodable.length_sortedUniv]
  have hcnt : listLengthUnaryWord (rowListWord (unary I.n)) = unary (SLC.SubsetRows.count I.n) := by
    rw [hrows, encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map,
      Encodable.length_sortedUniv]
  rw [hdim, hcnt, ofFnUnaryWithWord_eq]
  have hrowMap : List.map (fun i : Fin (SLC.SubsetRows.count I.n) =>
      evalToLoopRowWord (pair (fst (fst (pair (pair (pair3 (colListWord (unary I.n)) (encodeNat I.target)
        (encodeList encodeNat (List.ofFn I.a))) (rowListWord (unary I.n))) (unary i.val))))
        (sndWord (listGetWord (sndWord (pair (pair (pair3 (colListWord (unary I.n)) (encodeNat I.target)
          (encodeList encodeNat (List.ofFn I.a))) (rowListWord (unary I.n))) (unary i.val)))
          (sndWord (fst (pair (pair (pair3 (colListWord (unary I.n)) (encodeNat I.target)
            (encodeList encodeNat (List.ofFn I.a))) (rowListWord (unary I.n))) (unary i.val))))))))
        (List.finRange (SLC.SubsetRows.count I.n)) =
      List.ofFn (fun i : Fin (SLC.SubsetRows.count I.n) =>
        encodeRow (SLC.SubsetRows.dimension I.n)
          (fun j : Fin (SLC.SubsetRows.dimension I.n) =>
            SLC.SubsetRows.A I.data ((SLC.SubsetRows.rowIndex I.n).symm i) ((SLC.SubsetRows.colIndex I.n).symm j))
          (fun j : Fin (SLC.SubsetRows.dimension I.n) =>
            SLC.SubsetRows.B I.data ((SLC.SubsetRows.rowIndex I.n).symm i) ((SLC.SubsetRows.colIndex I.n).symm j))
          (SLC.SubsetRows.rhs ((SLC.SubsetRows.rowIndex I.n).symm i))) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_finRange, List.length_ofFn]
    · intro i hi1 hi2
      have hi_c : i < SLC.SubsetRows.count I.n := by simpa using hi1
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn,
        fst_pair, sndWord_pair]
      set fi : Fin (SLC.SubsetRows.count I.n) := ⟨i, hi_c⟩
      have hrget : listGetWord (unary i) (rowListWord (unary I.n)) =
          rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi) := by
        rw [hrows, encodeList_eq_encodeList_id, listGetWord_encodeList i _ (by
          rw [List.length_map, Encodable.length_sortedUniv]; exact hi_c), List.getElem_map,
          sortedUniv_getElem_eq_fintypeEquivFin_symm i hi_c]
        rfl
      rw [hrget]
      unfold evalToLoopRowWord
      dsimp only
      rw [fst_pair, sndWord_pair, fst3_pair3, snd3_pair3, thd3_pair3, hdim,
        ofFnUnaryWithWord_eq, ofFnUnaryWithWord_eq]
      have hwa : encodeList id (List.map (fun j : Fin (SLC.SubsetRows.dimension I.n) =>
          evalRowColAWord (fst3 (fst (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
            (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))))
            (sndWord (listGetWord (sndWord (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
              (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))
              (sndWord (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
                (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val))))))
            (snd3 (fst (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
              (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))))
            (thd3 (fst (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
              (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val))))))
          (List.finRange (SLC.SubsetRows.dimension I.n))) =
          encodeList encodeInt (List.ofFn fun j : Fin (SLC.SubsetRows.dimension I.n) =>
            SLC.SubsetRows.A I.data ((SLC.SubsetRows.rowIndex I.n).symm fi) ((SLC.SubsetRows.colIndex I.n).symm j)) := by
        rw [encodeList_eq_encodeList_id (enc := encodeInt)]
        apply congrArg (encodeList id)
        apply List.ext_getElem
        · rw [List.length_map, List.length_finRange, List.length_map, List.length_ofFn]
        · intro j hj1 hj2
          have hj_d : j < SLC.SubsetRows.dimension I.n := by simpa using hj1
          simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn,
            fst_pair, sndWord_pair, fst3_pair3, snd3_pair3, thd3_pair3]
          set fj : Fin (SLC.SubsetRows.dimension I.n) := ⟨j, hj_d⟩
          have hcget : listGetWord (unary j) (colListWord (unary I.n)) =
              colDesc ((SLC.SubsetRows.colIndex I.n).symm fj) := by
            rw [hcols, encodeList_eq_encodeList_id, listGetWord_encodeList j _ (by
              rw [List.length_map, Encodable.length_sortedUniv]; exact hj_d), List.getElem_map,
              sortedUniv_getElem_eq_fintypeEquivFin_symm j hj_d]
            rfl
          rw [hcget, evalRowColAWord_eq]
      have hwb : encodeList id (List.map (fun j : Fin (SLC.SubsetRows.dimension I.n) =>
          evalRowColBWord (fst3 (fst (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
            (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))))
            (sndWord (listGetWord (sndWord (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
              (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))
              (sndWord (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
                (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val))))))
            (snd3 (fst (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
              (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))))
            (thd3 (fst (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
              (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val))))))
          (List.finRange (SLC.SubsetRows.dimension I.n))) =
          encodeList encodeInt (List.ofFn fun j : Fin (SLC.SubsetRows.dimension I.n) =>
            SLC.SubsetRows.B I.data ((SLC.SubsetRows.rowIndex I.n).symm fi) ((SLC.SubsetRows.colIndex I.n).symm j)) := by
        rw [encodeList_eq_encodeList_id (enc := encodeInt)]
        apply congrArg (encodeList id)
        apply List.ext_getElem
        · rw [List.length_map, List.length_finRange, List.length_map, List.length_ofFn]
        · intro j hj1 hj2
          have hj_d : j < SLC.SubsetRows.dimension I.n := by simpa using hj1
          simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn,
            fst_pair, sndWord_pair, fst3_pair3, snd3_pair3, thd3_pair3]
          set fj : Fin (SLC.SubsetRows.dimension I.n) := ⟨j, hj_d⟩
          have hcget : listGetWord (unary j) (colListWord (unary I.n)) =
              colDesc ((SLC.SubsetRows.colIndex I.n).symm fj) := by
            rw [hcols, encodeList_eq_encodeList_id, listGetWord_encodeList j _ (by
              rw [List.length_map, Encodable.length_sortedUniv]; exact hj_d), List.getElem_map,
              sortedUniv_getElem_eq_fintypeEquivFin_symm j hj_d]
            rfl
          rw [hcget, evalRowColBWord_eq]
      rw [hwa, hwb, evalRowRhsWord_eq]
      rfl
  change encodePackedRowsWord (unary (SLC.SubsetRows.dimension I.n)) (unary (SLC.SubsetRows.count I.n))
      (encodeList id _) = encLoopPacked I.toLoop
  rw [hrowMap]
  unfold encLoopPacked encodePackedRows encodePackedRowsWord SLC.SubsetRows.FiniteInstance.toLoop
    SLC.SubsetRows.loop
  dsimp only
  have heq_list : encodeList id
      (List.ofFn fun i : Fin (SLC.SubsetRows.count I.n) =>
        encodeRow (SLC.SubsetRows.dimension I.n)
          (fun j : Fin (SLC.SubsetRows.dimension I.n) =>
            SLC.SubsetRows.A I.data ((SLC.SubsetRows.rowIndex I.n).symm i) ((SLC.SubsetRows.colIndex I.n).symm j))
          (fun j : Fin (SLC.SubsetRows.dimension I.n) =>
            SLC.SubsetRows.B I.data ((SLC.SubsetRows.rowIndex I.n).symm i) ((SLC.SubsetRows.colIndex I.n).symm j))
          (SLC.SubsetRows.rhs ((SLC.SubsetRows.rowIndex I.n).symm i))) =
      encodeList (fun t => encodeRow (SLC.SubsetRows.dimension I.data.n) t.1 t.2.1 t.2.2)
        (List.ofFn fun i =>
          ((SLC.SubsetRows.asRows I.data).A i, (SLC.SubsetRows.asRows I.data).B i,
            (SLC.SubsetRows.asRows I.data).rhs i)) := by
    rw [encodeList_eq_encodeList_id (enc := fun t : (Fin (SLC.SubsetRows.dimension I.data.n) → ℤ) ×
      (Fin (SLC.SubsetRows.dimension I.data.n) → ℤ) × ℤ =>
      encodeRow (SLC.SubsetRows.dimension I.data.n) t.1 t.2.1 t.2.2)]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · rw [List.length_ofFn, List.length_map, List.length_ofFn]; rfl
    · intro i hi1 hi2
      have hi_c : i < SLC.SubsetRows.count I.n := by simpa only [List.length_ofFn] using hi1
      simp only [List.getElem_ofFn, List.getElem_map]
      have hA : (fun j : Fin (SLC.SubsetRows.dimension I.n) =>
          SLC.SubsetRows.A I.data ((SLC.SubsetRows.rowIndex I.n).symm ⟨i, hi_c⟩)
            ((SLC.SubsetRows.colIndex I.n).symm j)) =
          (SLC.SubsetRows.asRows I.data).A ⟨i, hi_c⟩ := by
        funext j
        exact (SLC.SubsetRows.asRows_A I.data ⟨i, hi_c⟩ j).symm
      have hB : (fun j : Fin (SLC.SubsetRows.dimension I.n) =>
          SLC.SubsetRows.B I.data ((SLC.SubsetRows.rowIndex I.n).symm ⟨i, hi_c⟩)
            ((SLC.SubsetRows.colIndex I.n).symm j)) =
          (SLC.SubsetRows.asRows I.data).B ⟨i, hi_c⟩ := by
        funext j
        exact (SLC.SubsetRows.asRows_B I.data ⟨i, hi_c⟩ j).symm
      change encodeRow (SLC.SubsetRows.dimension I.n) _ _ _ =
        encodeRow (SLC.SubsetRows.dimension I.n) ((SLC.SubsetRows.asRows I.data).A ⟨i, hi_c⟩)
          ((SLC.SubsetRows.asRows I.data).B ⟨i, hi_c⟩) ((SLC.SubsetRows.asRows I.data).rhs ⟨i, hi_c⟩)
      rw [hA, hB]
      rfl
  rw [heq_list]
  rfl

theorem compileSSToLoopWord_bad (w : Word)
    (hbad : ¬ ∃ I : SLC.SubsetRows.FiniteInstance, w = SLC.Master.encodeSSInstance I) :
    compileSSToLoopWord w = encLoopPacked trivialC1Loop := by
  unfold compileSSToLoopWord
  have hf : (!(isValidSSInstanceWord w).isEmpty) = false :=
    Bool.eq_false_iff.mpr fun h => hbad ((isValidSSInstanceWord_iff_exists w).mp h)
  rw [if_neg (by simp [hf])]

theorem polyTime_evalToLoopRow (kit : PolyTimeKit) {fenv : Word → Word} (henv : TMPolyTime fenv) :
    TMPolyTime (fun x => evalToLoopRowWord (fenv x)) := by
  have hcols := polyTime_fst3 kit (kit.comp kit.fst henv)
  have hwt := polyTime_snd3 kit (kit.comp kit.fst henv)
  have hwas := polyTime_thd3 kit (kit.comp kit.fst henv)
  have hrp := kit.comp kit.snd henv
  have hdim := polyTime_listLengthUnary kit hcols
  have hcellA : TMPolyTime (fun q =>
      evalRowColAWord (fst3 (fst (fst q))) (sndWord (listGetWord (sndWord q) (sndWord (fst q))))
        (snd3 (fst (fst q))) (thd3 (fst (fst q)))) :=
    polyTime_evalRowColA kit (polyTime_fst3 kit (kit.comp kit.fst kit.fst))
      (kit.comp kit.snd (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
      (polyTime_snd3 kit (kit.comp kit.fst kit.fst))
      (polyTime_thd3 kit (kit.comp kit.fst kit.fst))
  have hcellB : TMPolyTime (fun q =>
      evalRowColBWord (fst3 (fst (fst q))) (sndWord (listGetWord (sndWord q) (sndWord (fst q))))
        (snd3 (fst (fst q))) (thd3 (fst (fst q)))) :=
    polyTime_evalRowColB kit (polyTime_fst3 kit (kit.comp kit.fst kit.fst))
      (kit.comp kit.snd (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
      (polyTime_snd3 kit (kit.comp kit.fst kit.fst))
      (polyTime_thd3 kit (kit.comp kit.fst kit.fst))
  have hwa := polyTime_ofFnUnaryWith2 kit hcellA hdim (kit.pair_fun (polyTime_pair3 kit hrp hwt hwas) hcols)
  have hwb := polyTime_ofFnUnaryWith2 kit hcellB hdim (kit.pair_fun (polyTime_pair3 kit hrp hwt hwas) hcols)
  exact polyTime_encodeRowWord kit hwa hwb (polyTime_evalRowRhs kit hrp)

theorem polyTime_compileSSToLoop : _root_.Complexity.PolyTime compileSSToLoopWord := by
  let kit := RegDSL.regDSL_kit
  have hwn := polyTime_fst3 kit kit.id
  have hwt := polyTime_snd3 kit kit.id
  have hwas := polyTime_thd3 kit kit.id
  have hcols := polyTime_colList kit hwn
  have hrows := polyTime_rowList kit hwn
  have hdim := polyTime_listLengthUnary kit hcols
  have hcnt := polyTime_listLengthUnary kit hrows
  have hcell : TMPolyTime (fun p =>
      evalToLoopRowWord (pair (fst (fst p)) (sndWord (listGetWord (sndWord p) (sndWord (fst p)))))) :=
    polyTime_evalToLoopRow kit (kit.pair_fun (kit.comp kit.fst kit.fst)
      (kit.comp kit.snd (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))))
  have hwrows := polyTime_ofFnUnaryWith2 kit hcell hcnt
    (kit.pair_fun (polyTime_pair3 kit hcols hwt hwas) hrows)
  have hgood := polyTime_encodePackedRowsWord kit hdim hcnt hwrows
  exact tmpoly_congr (fun _ => rfl)
    (kit.ite (polyTime_isValidSSInstance kit kit.id) hgood (kit.const (encLoopPacked trivialC1Loop)))

/-- Exact `Computes Turing.turingCostModel` compiler for `compileSSToLoopWord`
matching `Master.theorem1_complete`, `Master.theorem29_complete`, and
`ConjugateCertificate.theorem1_13_npComplete`. -/
theorem computes_compileSSToLoop :
    ∃ (p : Turing.turingCostModel.Program) (t : ℕ → ℕ),
      PolyTime t ∧
      Computes Turing.turingCostModel p compileSSToLoopWord t ∧
      (∀ I : SLC.SubsetRows.FiniteInstance,
        compileSSToLoopWord (SLC.Master.encodeSSInstance I) = encLoopPacked I.toLoop) ∧
      (∀ x : Word, (¬ ∃ I : SLC.SubsetRows.FiniteInstance, x = SLC.Master.encodeSSInstance I) →
        compileSSToLoopWord x = encLoopPacked trivialC1Loop) := by
  obtain ⟨p, t, ht, hcomp⟩ := Turing.computes_of_polyTime polyTime_compileSSToLoop
  exact ⟨p, t, ht, hcomp, compileSSToLoopWord_valid, compileSSToLoopWord_bad⟩

/-- Unconditional `Turing.turingCostModel` instantiation of `Master.theorem1_part_ii`
and `Master.theorem1_complete` given `NPHard Turing.turingCostModel (SubsetSumLang encodeSSInstance)`. -/
theorem theorem1_complete_turing
    (hNP_SS : NPHard Turing.turingCostModel (SubsetSumLang SLC.Master.encodeSSInstance))
    (hNP_rat : InNP Turing.turingCostModel SLC.Master.ratNontermLang)
    (hNP_real : InNP Turing.turingCostModel SLC.Master.realNontermLang) :
    (SLC.Family.SigmaComplete SLC.Coding.NT ∧
     SLC.Family.PiComplete (fun z => ¬ SLC.Coding.NT z) ∧
     (¬ SLC.Consequences.Certifiable SLC.Coding.NT) ∧
     (¬ SLC.Consequences.Certifiable fun z => ¬ SLC.Coding.NT z) ∧
     ∃ (n m : ℕ) (A : ℕ → Rows (n + 1) (m + 1)),
       SLC.Family.Specification A ∧
       (¬ SLC.Consequences.Certifiable fun p => Nontermination (A p).Step) ∧
       (¬ SLC.Consequences.Certifiable fun p => ¬ Nontermination (A p).Step)) ∧
    (NPComplete Turing.turingCostModel SLC.Master.ratNontermLang ∧
     NPComplete Turing.turingCostModel SLC.Master.realNontermLang ∧
     CoNPComplete Turing.turingCostModel SLC.Master.ratTermLang ∧
     CoNPComplete Turing.turingCostModel SLC.Master.realTermLang) := by
  obtain ⟨p, t, ht, hcomp, hval, hbad⟩ := computes_compileSSToLoop
  exact SLC.Master.theorem1_complete Turing.turingCostModel hNP_SS compileSSToLoopWord p t ht hcomp
    hval hbad hNP_rat hNP_real

/-- Unconditional `Turing.turingCostModel` instantiation of `Decision.theorem27_time_coNPHard`. -/
theorem theorem27_time_coNPHard_turing
    (hNP_SS : NPHard Turing.turingCostModel (SubsetSumLang SLC.Master.encodeSSInstance)) :
    CoNPHard Turing.turingCostModel fieldFiniteTimeRatLang ∧
    CoNPHard Turing.turingCostModel fieldFiniteTimeRealLang := by
  obtain ⟨p, t, ht, hcomp, hval, hbad⟩ := computes_compileSSToLoop
  exact Decision.theorem27_time_coNPHard Turing.turingCostModel SLC.Master.encodeSSInstance
    SLC.Master.encodeSSInstance_injective hNP_SS compileSSToLoopWord p t ht hcomp hval hbad

/-- Unconditional `Turing.turingCostModel` instantiation of `ConjugateCertificate.theorem1_13_npHard_packed`
and `theorem1_13_coNPHard_packed`. -/
theorem theorem1_13_hard_turing
    (hNP_SS : NPHard Turing.turingCostModel (SubsetSumLang SLC.Master.encodeSSInstance)) :
    NPHard Turing.turingCostModel SLC.Routes.ConjugateCertificate.fieldNontermRatLang ∧
    NPHard Turing.turingCostModel SLC.Routes.ConjugateCertificate.fieldNontermRealLang ∧
    NPHard Turing.turingCostModel SLC.Routes.ConjugateCertificate.fieldNontermGridLang ∧
    CoNPHard Turing.turingCostModel SLC.Routes.ConjugateCertificate.fieldTermRatLang ∧
    CoNPHard Turing.turingCostModel SLC.Routes.ConjugateCertificate.fieldTermRealLang := by
  obtain ⟨p, t, ht, hcomp, hval, hbad⟩ := computes_compileSSToLoop
  have hnp := SLC.Routes.ConjugateCertificate.theorem1_13_npHard_packed Turing.turingCostModel
    SLC.Master.encodeSSInstance SLC.Master.encodeSSInstance_injective hNP_SS
    compileSSToLoopWord p t ht hcomp hval hbad
  have hco := SLC.Routes.ConjugateCertificate.theorem1_13_coNPHard_packed Turing.turingCostModel
    SLC.Master.encodeSSInstance SLC.Master.encodeSSInstance_injective hNP_SS
    compileSSToLoopWord p t ht hcomp hval hbad
  exact ⟨hnp.1, hnp.2.1, hnp.2.2, hco.1, hco.2⟩

/-! ### Computable `depthLoopComputable` & `compileSSDepthLoopComputable` (`#21`, `#27`, `#29`) -/

/-- Canonical computable variant of `SLC.Complexity.depthLoop` using `@Encodable.fintypeEquivFin`
instead of `Classical.choice`-backed `Fintype.equivFin`. -/
def depthLoopComputable (I : SLC.SubsetRows.FiniteInstance) : SLC.Separations.Loop :=
  let e := @Encodable.fintypeEquivFin (Option (SLC.SubsetRows.Row I.n)) _ _
  let A' : Fin (Fintype.card (Option (SLC.SubsetRows.Row I.n))) →
      Vec (SLC.SubsetRows.dimension I.n) := fun i => SLC.SubsetRows.Depth.outputA I.data (e.symm i)
  let B' : Fin (Fintype.card (Option (SLC.SubsetRows.Row I.n))) →
      Vec (SLC.SubsetRows.dimension I.n) := fun i => SLC.SubsetRows.Depth.outputB I.data (e.symm i)
  let c' : Vec (Fintype.card (Option (SLC.SubsetRows.Row I.n))) :=
    fun i => SLC.SubsetRows.Depth.outputC (e.symm i)
  ⟨SLC.SubsetRows.dimension I.n, Fintype.card (Option (SLC.SubsetRows.Row I.n)),
    SLC.Separations.Sync.rows A' B' c'⟩

theorem depthLoopComputable_over_rat (I : SLC.SubsetRows.FiniteInstance) :
    SLC.Separations.Over ℚ (depthLoopComputable I).data =
      SLC.Chain.Edge
        (SLC.Transfer.ratRows (SLC.Chain.Cone.left (SLC.SubsetRows.Depth.U I.data)
          (SLC.SubsetRows.Depth.V I.data) (SLC.SubsetRows.Depth.H I.data)))
        (SLC.Transfer.ratRows (SLC.Chain.Cone.right (SLC.SubsetRows.Depth.V I.data)))
        SLC.Chain.Cone.rhs := by
  funext x y
  apply propext
  unfold SLC.Separations.Over depthLoopComputable
  simp only [SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B,
    SLC.Separations.Sync.rows_rhs]
  let e := @Encodable.fintypeEquivFin (Option (SLC.SubsetRows.Row I.n)) _ _
  constructor
  · intro h i
    have hi := h (e i)
    simp only [e, Equiv.symm_apply_apply] at hi
    obtain ⟨hc, hAB⟩ := SLC.SubsetRows.Depth.coefficients I.data i
    change SLC.Chain.Cone.rhs i ≤
      SLC.Transfer.ratRows (SLC.Chain.Cone.left (SLC.SubsetRows.Depth.U I.data)
        (SLC.SubsetRows.Depth.V I.data) (SLC.SubsetRows.Depth.H I.data)) i x +
      SLC.Transfer.ratRows (SLC.Chain.Cone.right (SLC.SubsetRows.Depth.V I.data)) i y
    simp only [SLC.Transfer.ratRows, SLC.Chain.row_apply]
    rw [← hc]
    refine hi.trans_eq (congrArg₂ (· + ·) ?_ ?_)
    · exact Finset.sum_congr rfl fun j _ => by rw [(hAB j).1]
    · exact Finset.sum_congr rfl fun j _ => by rw [(hAB j).2]
  · intro h i
    have hi := h (e.symm i)
    obtain ⟨hc, hAB⟩ := SLC.SubsetRows.Depth.coefficients I.data (e.symm i)
    change SLC.Chain.Cone.rhs (e.symm i) ≤
      SLC.Transfer.ratRows (SLC.Chain.Cone.left (SLC.SubsetRows.Depth.U I.data)
        (SLC.SubsetRows.Depth.V I.data) (SLC.SubsetRows.Depth.H I.data)) (e.symm i) x +
      SLC.Transfer.ratRows (SLC.Chain.Cone.right (SLC.SubsetRows.Depth.V I.data)) (e.symm i) y at hi
    simp only [SLC.Transfer.ratRows, SLC.Chain.row_apply] at hi
    rw [← hc] at hi
    refine hi.trans_eq (congrArg₂ (· + ·) ?_ ?_)
    · exact Finset.sum_congr rfl fun j _ => by rw [(hAB j).1]
    · exact Finset.sum_congr rfl fun j _ => by rw [(hAB j).2]

theorem depthLoopComputable_in_C2 (I : SLC.SubsetRows.FiniteInstance) :
    depthLoopComputable I ∈ SLC.Separations.C2 ↔ ¬ I.Yes := by
  have h1 := ((SLC.CoverDecision.reduction I.data).1.1)
  rw [← depthLoopComputable_over_rat I] at h1
  have h19 := SLC.Chain.theorem19
    (fun i => SLC.Chain.row (fun j => ((depthLoopComputable I).data.A i j : ℚ)))
    (fun i => SLC.Chain.row (fun j => ((depthLoopComputable I).data.B i j : ℚ)))
    (fun i => ((depthLoopComputable I).data.rhs i : ℚ))
  have hEdge : SLC.Chain.Edge
      (fun i => SLC.Chain.row (fun j => ((depthLoopComputable I).data.A i j : ℚ)))
      (fun i => SLC.Chain.row (fun j => ((depthLoopComputable I).data.B i j : ℚ)))
      (fun i => ((depthLoopComputable I).data.rhs i : ℚ)) =
      SLC.Separations.Over ℚ (depthLoopComputable I).data := by
    funext x y
    simp [SLC.Chain.Edge, SLC.Chain.row_apply, SLC.Separations.Over]
  rw [hEdge] at h19
  exact h19.1.symm.trans (h1.trans (not_congr I.yes_iff))

private theorem sortedUniv_option {α : Type} [Fintype α] [Encodable α] :
    Encodable.sortedUniv (Option α) = none :: (Encodable.sortedUniv α).map some := by
  refine perm_eq_of_encode_pairwise (Encodable.sortedUniv (Option α))
      (none :: (Encodable.sortedUniv α).map some) ?_ ?_ ?_
  · exact Finset.pairwise_sort (Finset.univ : Finset (Option α))
      (Encodable.encode' (Option α) ⁻¹'o (· ≤ ·))
  · refine List.Pairwise.cons ?_ ?_
    · intro x hx
      rw [List.mem_map] at hx
      obtain ⟨a, _, rfl⟩ := hx
      change (0 : ℕ) ≤ Encodable.encode a + 1
      omega
    · rw [List.pairwise_map]
      refine (Finset.pairwise_sort (Finset.univ : Finset α)
        (Encodable.encode' α ⁻¹'o (· ≤ ·))).imp ?_
      intro a b hab
      exact Nat.add_le_add_right hab 1
  · have hnd : (none :: (Encodable.sortedUniv α).map some).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, (Encodable.sortedUniv_nodup α).map (Option.some_injective α)⟩
      simp
    refine (List.perm_ext_iff_of_nodup (Encodable.sortedUniv_nodup _) hnd).mpr ?_
    intro x
    cases x with
    | none => simp [Encodable.mem_sortedUniv]
    | some a => simp [Encodable.mem_sortedUniv]

def evalDepthNoneRowWord (cols : Word) : Word :=
  let dimU := listLengthUnaryWord cols
  let wa := ofFnUnaryWithWord (fun q =>
    let qcols := fst q
    let jU := sndWord q
    evalUnitHWord (sndWord (listGetWord jU qcols))) dimU cols
  let wb := ofFnUnaryWord (fun _ => encodeInt 0) dimU
  encodeRowWord wa wb (encodeInt 1)

def evalDepthSomeRowWord (envRow : Word) : Word :=
  let cols := fst3 (fst envRow)
  let wtarget := snd3 (fst envRow)
  let was := thd3 (fst envRow)
  let rp := sndWord envRow
  let dimU := listLengthUnaryWord cols
  let wa := ofFnUnaryWithWord (fun q =>
    let qenv := fst (fst q)
    let qcols := sndWord (fst q)
    let jU := sndWord q
    let c := sndWord (listGetWord jU qcols)
    intSubWord (evalRowColAWord (fst3 qenv) c (snd3 qenv) (thd3 qenv))
      (evalRowColBWord (fst3 qenv) c (snd3 qenv) (thd3 qenv))) dimU (pair (pair3 rp wtarget was) cols)
  let wb := ofFnUnaryWithWord (fun q =>
    let qenv := fst (fst q)
    let qcols := sndWord (fst q)
    let jU := sndWord q
    let c := sndWord (listGetWord jU qcols)
    evalRowColBWord (fst3 qenv) c (snd3 qenv) (thd3 qenv)) dimU (pair (pair3 rp wtarget was) cols)
  encodeRowWord wa wb (encodeInt 0)

def compileSSDepthLoopComputableWord (w : Word) : Word :=
  if !(isValidSSInstanceWord w).isEmpty then
    let wn := fst3 w
    let wtarget := snd3 w
    let was := thd3 w
    let cols := colListWord wn
    let rows := rowListWord wn
    let dimU := listLengthUnaryWord cols
    let cntU := listLengthUnaryWord rows
    let rNone := evalDepthNoneRowWord cols
    let rSome := ofFnUnaryWithWord (fun p =>
      let env := fst (fst p)
      let prows := sndWord (fst p)
      let iU := sndWord p
      let rp := sndWord (listGetWord iU prows)
      evalDepthSomeRowWord (pair env rp)) cntU (pair (pair3 cols wtarget was) rows)
    encodePackedRowsWord dimU (true :: cntU) (pair rNone rSome)
  else encLoopPacked trivialC1Loop

theorem compileSSDepthLoopComputableWord_valid (I : SLC.SubsetRows.FiniteInstance) :
    compileSSDepthLoopComputableWord (SLC.Master.encodeSSInstance I) =
      encLoopPacked (depthLoopComputable I) := by
  unfold compileSSDepthLoopComputableWord
  have hval : (!(isValidSSInstanceWord (SLC.Master.encodeSSInstance I)).isEmpty) = true :=
    (isValidSSInstanceWord_iff_exists _).mpr ⟨I, rfl⟩
  rw [if_pos hval, SLC.Master.encodeSSInstance]
  dsimp only
  rw [fst3_pair3, snd3_pair3, thd3_pair3]
  have hcols : colListWord (unary I.n) = encodeList colDesc (Encodable.sortedUniv (SLC.SubsetRows.Col I.n)) :=
    colListWord_eq I.n
  have hrows : rowListWord (unary I.n) = encodeList rowDesc (Encodable.sortedUniv (SLC.SubsetRows.Row I.n)) :=
    rowListWord_eq I.n
  have hdim : listLengthUnaryWord (colListWord (unary I.n)) = unary (SLC.SubsetRows.dimension I.data.n) := by
    rw [hcols, encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map,
      Encodable.length_sortedUniv]
    rfl
  have hcnt : listLengthUnaryWord (rowListWord (unary I.n)) = unary (SLC.SubsetRows.count I.n) := by
    rw [hrows, encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map,
      Encodable.length_sortedUniv]
  rw [hcnt, ofFnUnaryWithWord_eq]
  have hc0 : evalDepthNoneRowWord (colListWord (unary I.n)) =
      encodeRow (SLC.SubsetRows.dimension I.data.n)
        (SLC.SubsetRows.Depth.outputA I.data none)
        (SLC.SubsetRows.Depth.outputB I.data none)
        (SLC.SubsetRows.Depth.outputC (n := I.n) none) := by
    unfold evalDepthNoneRowWord
    dsimp only
    rw [hdim, ofFnUnaryWithWord_eq, ofFnUnaryWord_eq]
    have hwa : encodeList id (List.map (fun j : Fin (SLC.SubsetRows.dimension I.data.n) =>
        evalUnitHWord (sndWord (listGetWord (sndWord (pair (colListWord (unary I.n)) (unary j.val)))
          (fst (pair (colListWord (unary I.n)) (unary j.val))))))
        (List.finRange (SLC.SubsetRows.dimension I.data.n))) =
        encodeList encodeInt (List.ofFn (SLC.SubsetRows.Depth.outputA I.data none)) := by
      rw [encodeList_eq_encodeList_id (enc := encodeInt)]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · rw [List.length_map, List.length_finRange, List.length_map, List.length_ofFn]
      · intro j hj1 hj2
        have hj_d : j < SLC.SubsetRows.dimension I.n := by
          rw [List.length_map, List.length_finRange] at hj1; exact hj1
        simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn,
          fst_pair, sndWord_pair]
        set fj : Fin (SLC.SubsetRows.dimension I.n) := ⟨j, hj_d⟩
        have hcget : listGetWord (unary j) (colListWord (unary I.n)) =
            colDesc ((SLC.SubsetRows.colIndex I.n).symm fj) := by
          rw [hcols, encodeList_eq_encodeList_id, listGetWord_encodeList j _ (by
            rw [List.length_map, Encodable.length_sortedUniv]; exact hj_d), List.getElem_map,
            sortedUniv_getElem_eq_fintypeEquivFin_symm j hj_d]
          rfl
        rw [hcget, evalUnitHWord_eq]
        rfl
    have hwb : encodeList id (List.map (fun _ : Fin (SLC.SubsetRows.dimension I.data.n) => encodeInt 0)
        (List.finRange (SLC.SubsetRows.dimension I.data.n))) =
        encodeList encodeInt (List.ofFn (SLC.SubsetRows.Depth.outputB I.data none)) := by
      rw [encodeList_eq_encodeList_id (enc := encodeInt)]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · rw [List.length_map, List.length_finRange, List.length_map, List.length_ofFn]
      · intro j hj1 hj2
        simp [SLC.SubsetRows.Depth.outputB]
    rw [hwa, hwb]
    rfl
  have hsomeMap : List.map (fun i : Fin (SLC.SubsetRows.count I.n) =>
      evalDepthSomeRowWord (pair (fst (fst (pair (pair (pair3 (colListWord (unary I.n)) (encodeNat I.target)
        (encodeList encodeNat (List.ofFn I.a))) (rowListWord (unary I.n))) (unary i.val))))
        (sndWord (listGetWord (sndWord (pair (pair (pair3 (colListWord (unary I.n)) (encodeNat I.target)
          (encodeList encodeNat (List.ofFn I.a))) (rowListWord (unary I.n))) (unary i.val)))
          (sndWord (fst (pair (pair (pair3 (colListWord (unary I.n)) (encodeNat I.target)
            (encodeList encodeNat (List.ofFn I.a))) (rowListWord (unary I.n))) (unary i.val))))))))
        (List.finRange (SLC.SubsetRows.count I.n)) =
      List.ofFn (fun i : Fin (SLC.SubsetRows.count I.n) =>
        let r := (SLC.SubsetRows.rowIndex I.n).symm i
        encodeRow (SLC.SubsetRows.dimension I.data.n)
          (SLC.SubsetRows.Depth.outputA I.data (some r))
          (SLC.SubsetRows.Depth.outputB I.data (some r))
          (SLC.SubsetRows.Depth.outputC (some r))) := by
    apply List.ext_getElem
    · rw [List.length_map, List.length_finRange, List.length_ofFn]
    · intro i hi1 hi2
      have hi_c : i < SLC.SubsetRows.count I.n := by simpa using hi1
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn,
        fst_pair, sndWord_pair]
      set fi : Fin (SLC.SubsetRows.count I.n) := ⟨i, hi_c⟩
      have hrget : listGetWord (unary i) (rowListWord (unary I.n)) =
          rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi) := by
        rw [hrows, encodeList_eq_encodeList_id, listGetWord_encodeList i _ (by
          rw [List.length_map, Encodable.length_sortedUniv]; exact hi_c), List.getElem_map,
          sortedUniv_getElem_eq_fintypeEquivFin_symm i hi_c]
        rfl
      rw [hrget]
      unfold evalDepthSomeRowWord
      dsimp only
      rw [fst_pair, sndWord_pair, fst3_pair3, snd3_pair3, thd3_pair3, hdim,
        ofFnUnaryWithWord_eq, ofFnUnaryWithWord_eq]
      have hwa : encodeList id (List.map (fun j : Fin (SLC.SubsetRows.dimension I.data.n) =>
          intSubWord
            (evalRowColAWord (fst3 (fst (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
              (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))))
              (sndWord (listGetWord (sndWord (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
                (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))
                (sndWord (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
                  (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val))))))
              (snd3 (fst (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
                (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))))
              (thd3 (fst (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
                (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val))))))
            (evalRowColBWord (fst3 (fst (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
              (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))))
              (sndWord (listGetWord (sndWord (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
                (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))
                (sndWord (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
                  (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val))))))
              (snd3 (fst (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
                (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))))
              (thd3 (fst (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
                (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))))))
          (List.finRange (SLC.SubsetRows.dimension I.data.n))) =
          encodeList encodeInt (List.ofFn (SLC.SubsetRows.Depth.outputA I.data
            (some ((SLC.SubsetRows.rowIndex I.n).symm fi)))) := by
        rw [encodeList_eq_encodeList_id (enc := encodeInt)]
        apply congrArg (encodeList id)
        apply List.ext_getElem
        · rw [List.length_map, List.length_finRange, List.length_map, List.length_ofFn]
        · intro j hj1 hj2
          have hj_d : j < SLC.SubsetRows.dimension I.n := by
            rw [List.length_map, List.length_finRange] at hj1; exact hj1
          simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn,
            fst_pair, sndWord_pair, fst3_pair3, snd3_pair3, thd3_pair3]
          set fj : Fin (SLC.SubsetRows.dimension I.n) := ⟨j, hj_d⟩
          have hcget : listGetWord (unary j) (colListWord (unary I.n)) =
              colDesc ((SLC.SubsetRows.colIndex I.n).symm fj) := by
            rw [hcols, encodeList_eq_encodeList_id, listGetWord_encodeList j _ (by
              rw [List.length_map, Encodable.length_sortedUniv]; exact hj_d), List.getElem_map,
              sortedUniv_getElem_eq_fintypeEquivFin_symm j hj_d]
            rfl
          rw [hcget, evalRowColAWord_eq, evalRowColBWord_eq, intSubWord_encodeInt]
          rfl
      have hwb : encodeList id (List.map (fun j : Fin (SLC.SubsetRows.dimension I.data.n) =>
          evalRowColBWord (fst3 (fst (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
            (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))))
            (sndWord (listGetWord (sndWord (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
              (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))
              (sndWord (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
                (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val))))))
            (snd3 (fst (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
              (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val)))))
            (thd3 (fst (fst (pair (pair (pair3 (sndWord (rowDesc ((SLC.SubsetRows.rowIndex I.n).symm fi)))
              (encodeNat I.target) (encodeList encodeNat (List.ofFn I.a))) (colListWord (unary I.n))) (unary j.val))))))
          (List.finRange (SLC.SubsetRows.dimension I.data.n))) =
          encodeList encodeInt (List.ofFn (SLC.SubsetRows.Depth.outputB I.data
            (some ((SLC.SubsetRows.rowIndex I.n).symm fi)))) := by
        rw [encodeList_eq_encodeList_id (enc := encodeInt)]
        apply congrArg (encodeList id)
        apply List.ext_getElem
        · rw [List.length_map, List.length_finRange, List.length_map, List.length_ofFn]
        · intro j hj1 hj2
          have hj_d : j < SLC.SubsetRows.dimension I.n := by
            rw [List.length_map, List.length_finRange] at hj1; exact hj1
          simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn,
            fst_pair, sndWord_pair, fst3_pair3, snd3_pair3, thd3_pair3]
          set fj : Fin (SLC.SubsetRows.dimension I.n) := ⟨j, hj_d⟩
          have hcget : listGetWord (unary j) (colListWord (unary I.n)) =
              colDesc ((SLC.SubsetRows.colIndex I.n).symm fj) := by
            rw [hcols, encodeList_eq_encodeList_id, listGetWord_encodeList j _ (by
              rw [List.length_map, Encodable.length_sortedUniv]; exact hj_d), List.getElem_map,
              sortedUniv_getElem_eq_fintypeEquivFin_symm j hj_d]
            rfl
          rw [hcget, evalRowColBWord_eq]
          rfl
      rw [hwa, hwb]
      rfl
  have hcntU : true :: unary (SLC.SubsetRows.count I.n) =
      unary (Fintype.card (Option (SLC.SubsetRows.Row I.n))) := by
    rw [Fintype.card_option]
    rfl
  have hdim_n : listLengthUnaryWord (colListWord (unary I.n)) = unary (SLC.SubsetRows.dimension I.n) :=
    hdim
  rw [hdim_n, hcntU, hc0, hsomeMap]
  unfold encLoopPacked encodePackedRows encodePackedRowsWord depthLoopComputable
  simp only [SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B, SLC.Separations.Sync.rows_rhs]
  apply congrArg (pair (unary (SLC.SubsetRows.dimension I.n)))
  apply congrArg (pair (unary (Fintype.card (Option (SLC.SubsetRows.Row I.n)))))
  have hpair_cons : ∀ a b, pair a (encodeList id b) = encodeList id (a :: b) := fun _ _ => rfl
  rw [hpair_cons, encodeList_eq_encodeList_id (enc := fun t : (Fin (SLC.SubsetRows.dimension I.n) → ℤ) ×
    (Fin (SLC.SubsetRows.dimension I.n) → ℤ) × ℤ =>
    encodeRow (SLC.SubsetRows.dimension I.n) t.1 t.2.1 t.2.2)]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp [Fintype.card_option]
  · intro i hi1 hi2
    have hi_o : i < Fintype.card (Option (SLC.SubsetRows.Row I.n)) := by
      rw [List.length_cons, List.length_ofFn] at hi1
      rw [Fintype.card_option]
      exact hi1
    have he_symm : (@Encodable.fintypeEquivFin (Option (SLC.SubsetRows.Row I.n)) _ _).symm ⟨i, hi_o⟩ =
        (none :: (Encodable.sortedUniv (SLC.SubsetRows.Row I.n)).map some)[i]'(by
          rw [← sortedUniv_option, Encodable.length_sortedUniv]; exact hi_o) := by
      rw [← sortedUniv_getElem_eq_fintypeEquivFin_symm i hi_o]
      simp only [sortedUniv_option]
    rw [List.getElem_map, List.getElem_ofFn]
    dsimp only
    rw [he_symm]
    cases i with
    | zero => rfl
    | succ k =>
      have hk : k < SLC.SubsetRows.count I.n := by
        rw [Fintype.card_option] at hi_o
        exact Nat.lt_of_succ_lt_succ hi_o
      simp only [List.getElem_cons_succ, List.getElem_ofFn, List.getElem_map,
        sortedUniv_getElem_eq_fintypeEquivFin_symm k hk]
      rfl

theorem compileSSDepthLoopComputableWord_bad (w : Word)
    (hbad : ¬ ∃ I : SLC.SubsetRows.FiniteInstance, w = SLC.Master.encodeSSInstance I) :
    compileSSDepthLoopComputableWord w = encLoopPacked trivialC1Loop := by
  unfold compileSSDepthLoopComputableWord
  have hf : (!(isValidSSInstanceWord w).isEmpty) = false :=
    Bool.eq_false_iff.mpr fun h => hbad ((isValidSSInstanceWord_iff_exists w).mp h)
  rw [if_neg (by simp [hf])]

theorem polyTime_evalDepthNoneRow (kit : PolyTimeKit) {fcols : Word → Word} (hcols : TMPolyTime fcols) :
    TMPolyTime (fun x => evalDepthNoneRowWord (fcols x)) := by
  have hdim := polyTime_listLengthUnary kit hcols
  have hcellA : TMPolyTime (fun q => evalUnitHWord (sndWord (listGetWord (sndWord q) (fst q)))) :=
    polyTime_evalUnitH kit (kit.comp kit.snd (polyTime_listGet kit kit.snd kit.fst))
  have hwa := polyTime_ofFnUnaryWith2 kit hcellA hdim hcols
  have hwb := polyTime_ofFnUnary kit (kit.const (encodeInt 0)) hdim
  exact polyTime_encodeRowWord kit hwa hwb (kit.const (encodeInt 1))

theorem polyTime_evalDepthSomeRow (kit : PolyTimeKit) {fenv : Word → Word} (henv : TMPolyTime fenv) :
    TMPolyTime (fun x => evalDepthSomeRowWord (fenv x)) := by
  have hcols := polyTime_fst3 kit (kit.comp kit.fst henv)
  have hwt := polyTime_snd3 kit (kit.comp kit.fst henv)
  have hwas := polyTime_thd3 kit (kit.comp kit.fst henv)
  have hrp := kit.comp kit.snd henv
  have hdim := polyTime_listLengthUnary kit hcols
  have hcellA : TMPolyTime (fun q =>
      intSubWord
        (evalRowColAWord (fst3 (fst (fst q))) (sndWord (listGetWord (sndWord q) (sndWord (fst q))))
          (snd3 (fst (fst q))) (thd3 (fst (fst q))))
        (evalRowColBWord (fst3 (fst (fst q))) (sndWord (listGetWord (sndWord q) (sndWord (fst q))))
          (snd3 (fst (fst q))) (thd3 (fst (fst q))))) :=
    polyTime_intSub kit
      (polyTime_evalRowColA kit (polyTime_fst3 kit (kit.comp kit.fst kit.fst))
        (kit.comp kit.snd (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
        (polyTime_snd3 kit (kit.comp kit.fst kit.fst))
        (polyTime_thd3 kit (kit.comp kit.fst kit.fst)))
      (polyTime_evalRowColB kit (polyTime_fst3 kit (kit.comp kit.fst kit.fst))
        (kit.comp kit.snd (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
        (polyTime_snd3 kit (kit.comp kit.fst kit.fst))
        (polyTime_thd3 kit (kit.comp kit.fst kit.fst)))
  have hcellB : TMPolyTime (fun q =>
      evalRowColBWord (fst3 (fst (fst q))) (sndWord (listGetWord (sndWord q) (sndWord (fst q))))
        (snd3 (fst (fst q))) (thd3 (fst (fst q)))) :=
    polyTime_evalRowColB kit (polyTime_fst3 kit (kit.comp kit.fst kit.fst))
      (kit.comp kit.snd (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
      (polyTime_snd3 kit (kit.comp kit.fst kit.fst))
      (polyTime_thd3 kit (kit.comp kit.fst kit.fst))
  have hwa := polyTime_ofFnUnaryWith2 kit hcellA hdim (kit.pair_fun (polyTime_pair3 kit hrp hwt hwas) hcols)
  have hwb := polyTime_ofFnUnaryWith2 kit hcellB hdim (kit.pair_fun (polyTime_pair3 kit hrp hwt hwas) hcols)
  exact polyTime_encodeRowWord kit hwa hwb (kit.const (encodeInt 0))

theorem polyTime_compileSSDepthLoopComputable :
    _root_.Complexity.PolyTime compileSSDepthLoopComputableWord := by
  let kit := RegDSL.regDSL_kit
  have hwn := polyTime_fst3 kit kit.id
  have hwt := polyTime_snd3 kit kit.id
  have hwas := polyTime_thd3 kit kit.id
  have hcols := polyTime_colList kit hwn
  have hrows := polyTime_rowList kit hwn
  have hdim := polyTime_listLengthUnary kit hcols
  have hcnt := polyTime_listLengthUnary kit hrows
  have hcell : TMPolyTime (fun p =>
      evalDepthSomeRowWord (pair (fst (fst p)) (sndWord (listGetWord (sndWord p) (sndWord (fst p)))))) :=
    polyTime_evalDepthSomeRow kit (kit.pair_fun (kit.comp kit.fst kit.fst)
      (kit.comp kit.snd (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))))
  have hrNone := polyTime_evalDepthNoneRow kit hcols
  have hrSome := polyTime_ofFnUnaryWith2 kit hcell hcnt
    (kit.pair_fun (polyTime_pair3 kit hcols hwt hwas) hrows)
  have hgood := polyTime_encodePackedRowsWord kit hdim (kit.comp (kit.cons true) hcnt)
    (kit.pair_fun hrNone hrSome)
  exact tmpoly_congr (fun _ => rfl)
    (kit.ite (polyTime_isValidSSInstance kit kit.id) hgood (kit.const (encLoopPacked trivialC1Loop)))

/-- `Computes Turing.turingCostModel` theorem for `compileSSDepthLoopComputableWord`.
Note: exact `SLC.Complexity.depthLoop` uses `Classical.choice` (`Fintype.equivFin`),
so `compileSSDepthLoopComputableWord` compiles the permutation-equivalent `depthLoopComputable`. -/
theorem computes_compileSSDepthLoopComputable :
    ∃ (p : Turing.turingCostModel.Program) (t : ℕ → ℕ),
      PolyTime t ∧
      Computes Turing.turingCostModel p compileSSDepthLoopComputableWord t ∧
      (∀ I : SLC.SubsetRows.FiniteInstance,
        compileSSDepthLoopComputableWord (SLC.Master.encodeSSInstance I) =
          encLoopPacked (depthLoopComputable I)) ∧
      (∀ x : Word, (¬ ∃ I : SLC.SubsetRows.FiniteInstance, x = SLC.Master.encodeSSInstance I) →
        compileSSDepthLoopComputableWord x = encLoopPacked trivialC1Loop) := by
  obtain ⟨p, t, ht, hcomp⟩ := Turing.computes_of_polyTime polyTime_compileSSDepthLoopComputable
  exact ⟨p, t, ht, hcomp, compileSSDepthLoopComputableWord_valid, compileSSDepthLoopComputableWord_bad⟩

/-- Unconditional `Turing.turingCostModel` `coNP`-hardness for all 6 field depth / cover / DTI
languages (`fieldFiniteDepthRatLang`, `fieldFiniteDepthRealLang`, `ratCoverLang`, `realCoverLang`,
`ratDTILang`, `realDTILang`) via `compileSSDepthLoopComputableWord`. -/
theorem depth_cover_dti_coNPHard_turing
    (hNP_SS : NPHard Turing.turingCostModel (SubsetSumLang SLC.Master.encodeSSInstance)) :
    CoNPHard Turing.turingCostModel fieldFiniteDepthRatLang ∧
    CoNPHard Turing.turingCostModel fieldFiniteDepthRealLang ∧
    CoNPHard Turing.turingCostModel ratCoverLang ∧
    CoNPHard Turing.turingCostModel realCoverLang ∧
    CoNPHard Turing.turingCostModel ratDTILang ∧
    CoNPHard Turing.turingCostModel realDTILang := by
  obtain ⟨p, t, ht, hcomp, hval, hbad⟩ := computes_compileSSDepthLoopComputable
  have hcoSS : CoNPHard Turing.turingCostModel (co (SubsetSumLang SLC.Master.encodeSSInstance)) :=
    (coNPHard_co_iff_npHard Turing.turingCostModel).mpr hNP_SS
  have hrat_eq : fieldFiniteDepthRatLang =
      fun w => ∃ L : SLC.Separations.Loop, w = encLoopPacked L ∧ L ∈ SLC.Separations.C2 :=
    fieldFiniteDepthRatLang_eq_loop
  have hrat_hard : CoNPHard Turing.turingCostModel fieldFiniteDepthRatLang := by
    rw [hrat_eq]
    exact CoNPHard.of_reducible Turing.turingCostModel hcoSS
      (polyReducible_co_of_loopCompiler Turing.turingCostModel SLC.Master.encodeSSInstance
        encLoopPacked SLC.Master.encodeSSInstance_injective encLoopPacked_injective
        depthLoopComputable depthLoopComputable_in_C2 (trivialC1_in_level 1)
        compileSSDepthLoopComputableWord p t ht hcomp hval hbad)
  have heq_real : fieldFiniteDepthRatLang = fieldFiniteDepthRealLang := fieldFiniteDepthRatLang_eq_real
  have heq_rc := prop21_domain_equiv.2.2.1
  have heq_cc := prop21_domain_equiv.1
  have heq_rd := prop21_domain_equiv.2.2.2
  have heq_cd := prop21_domain_equiv.2.1
  refine ⟨hrat_hard, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [← heq_real]
  · rwa [heq_rc]
  · rw [← heq_cc, heq_rc]; exact hrat_hard
  · rwa [heq_rd]
  · rw [← heq_cd, heq_rd]; exact hrat_hard

/-! ### Packed `product` and `frozen` Loop Combinators, `compileSSPairLoop` (`#17`, `#39`), and `compileSSPromiseOut` (`#31`, `#41`) -/

private theorem list_ofFn_finAppend {m n : ℕ} {α : Type} (f : Fin m → α) (g : Fin n → α) :
    List.ofFn (Fin.append f g) = List.ofFn f ++ List.ofFn g := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi_mn : i < m + n := by simpa using hi1
    rw [List.getElem_ofFn]
    by_cases him : i < m
    · rw [List.getElem_append_left (by simp [him]), List.getElem_ofFn]
      have hfin : (⟨i, hi_mn⟩ : Fin (m + n)) = Fin.castAdd n ⟨i, him⟩ := rfl
      rw [hfin, Fin.append_left]
    · have hge : m ≤ i := Nat.le_of_not_lt him
      have him_n : i - m < n := by omega
      rw [List.getElem_append_right (by simp [hge]), List.getElem_ofFn]
      have hfin : (⟨i, hi_mn⟩ : Fin (m + n)) = Fin.natAdd m ⟨i - m, him_n⟩ := by
        ext; dsimp; omega
      rw [hfin, Fin.append_right]
      congr 1
      ext
      simp

private theorem list_ofFn_finCons {n : ℕ} {α : Type} (a : α) (f : Fin n → α) :
    List.ofFn (Fin.cons a f) = a :: List.ofFn f := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    have hi_s : i < n + 1 := by simpa using hi1
    rw [List.getElem_ofFn]
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.getElem_cons_succ, List.getElem_ofFn]
      rfl

private theorem unary_add (a b : ℕ) : unary a ++ unary b = unary (a + b) := by
  dsimp only [unary]
  rw [← List.replicate_add]

private theorem encodeList_append_id (xs ys : List Word) :
    listAppendWord (encodeList id xs) (encodeList id ys) = encodeList id (xs ++ ys) :=
  listAppendWord_encodeList xs ys

def prodLeftRowWord (q : Word) : Word :=
  let rowsP := fst (fst q)
  let zQ := sndWord (fst q)
  let iU := sndWord q
  let row := listGetWord iU rowsP
  encodeRowWord (listAppendWord (fst (sndWord row)) zQ)
    (listAppendWord (sndWord (sndWord row)) zQ) (fst row)

def prodRightRowWord (q : Word) : Word :=
  let rowsQ := fst (fst q)
  let zP := sndWord (fst q)
  let iU := sndWord q
  let row := listGetWord iU rowsQ
  encodeRowWord (listAppendWord zP (fst (sndWord row)))
    (listAppendWord zP (sndWord (sndWord row))) (fst row)

def productPackedWord (wP wQ : Word) : Word :=
  let dimP := fst3 wP
  let cntP := snd3 wP
  let rowsP := thd3 wP
  let dimQ := fst3 wQ
  let cntQ := snd3 wQ
  let rowsQ := thd3 wQ
  let zerosP := ofFnUnaryWord (fun _ => encodeInt 0) dimP
  let zerosQ := ofFnUnaryWord (fun _ => encodeInt 0) dimQ
  let leftRows := ofFnUnaryWithWord prodLeftRowWord cntP (pair rowsP zerosQ)
  let rightRows := ofFnUnaryWithWord prodRightRowWord cntQ (pair rowsQ zerosP)
  encodePackedRowsWord (dimP ++ dimQ) (cntP ++ cntQ) (listAppendWord leftRows rightRows)

theorem polyTime_prodLeftRow (kit : PolyTimeKit) {fq : Word → Word} (hq : TMPolyTime fq) :
    TMPolyTime (fun x => prodLeftRowWord (fq x)) := by
  have hrows := kit.comp kit.fst (kit.comp kit.fst hq)
  have hz := kit.comp kit.snd (kit.comp kit.fst hq)
  have hi := kit.comp kit.snd hq
  have hrow := polyTime_listGet kit hi hrows
  have hwc := kit.comp kit.fst hrow
  have hwa := kit.comp kit.fst (kit.comp kit.snd hrow)
  have hwb := kit.comp kit.snd (kit.comp kit.snd hrow)
  exact polyTime_encodeRowWord kit (polyTime_listAppend kit hwa hz)
    (polyTime_listAppend kit hwb hz) hwc

theorem polyTime_prodRightRow (kit : PolyTimeKit) {fq : Word → Word} (hq : TMPolyTime fq) :
    TMPolyTime (fun x => prodRightRowWord (fq x)) := by
  have hrows := kit.comp kit.fst (kit.comp kit.fst hq)
  have hz := kit.comp kit.snd (kit.comp kit.fst hq)
  have hi := kit.comp kit.snd hq
  have hrow := polyTime_listGet kit hi hrows
  have hwc := kit.comp kit.fst hrow
  have hwa := kit.comp kit.fst (kit.comp kit.snd hrow)
  have hwb := kit.comp kit.snd (kit.comp kit.snd hrow)
  exact polyTime_encodeRowWord kit (polyTime_listAppend kit hz hwa)
    (polyTime_listAppend kit hz hwb) hwc

theorem polyTime_productPacked (kit : PolyTimeKit) {fP fQ : Word → Word}
    (hP : TMPolyTime fP) (hQ : TMPolyTime fQ) :
    TMPolyTime (fun x => productPackedWord (fP x) (fQ x)) := by
  have hdimP := polyTime_fst3 kit hP
  have hcntP := polyTime_snd3 kit hP
  have hrowsP := polyTime_thd3 kit hP
  have hdimQ := polyTime_fst3 kit hQ
  have hcntQ := polyTime_snd3 kit hQ
  have hrowsQ := polyTime_thd3 kit hQ
  have hzP := polyTime_ofFnUnary kit (kit.const (encodeInt 0)) hdimP
  have hzQ := polyTime_ofFnUnary kit (kit.const (encodeInt 0)) hdimQ
  have hL := polyTime_ofFnUnaryWith2 kit (polyTime_prodLeftRow kit kit.id) hcntP (kit.pair_fun hrowsP hzQ)
  have hR := polyTime_ofFnUnaryWith2 kit (polyTime_prodRightRow kit kit.id) hcntQ (kit.pair_fun hrowsQ hzP)
  exact polyTime_encodePackedRowsWord kit (kit.append hdimP hdimQ) (kit.append hcntP hcntQ)
    (polyTime_listAppend kit hL hR)

theorem productPackedWord_eq (P Q : SLC.Separations.Loop) :
    productPackedWord (encLoopPacked P) (encLoopPacked Q) =
      encLoopPacked (SLC.Separations.product P Q) := by
  unfold productPackedWord encLoopPacked encodePackedRows
  dsimp only
  rw [fst3_pair3, snd3_pair3, thd3_pair3, fst3_pair3, snd3_pair3, thd3_pair3,
    ofFnUnaryWord_eq, ofFnUnaryWord_eq, ofFnUnaryWithWord_eq, ofFnUnaryWithWord_eq]
  have hzP : encodeList id (List.map (fun _ : Fin P.dim => encodeInt 0) (List.finRange P.dim)) =
      encodeList encodeInt (List.ofFn (0 : Vec P.dim)) := by
    rw [encodeList_eq_encodeList_id (enc := encodeInt)]
    apply congrArg (encodeList id)
    apply List.ext_getElem <;> simp
  have hzQ : encodeList id (List.map (fun _ : Fin Q.dim => encodeInt 0) (List.finRange Q.dim)) =
      encodeList encodeInt (List.ofFn (0 : Vec Q.dim)) := by
    rw [encodeList_eq_encodeList_id (enc := encodeInt)]
    apply congrArg (encodeList id)
    apply List.ext_getElem <;> simp
  rw [hzP, hzQ]
  have hL : encodeList id (List.map (fun i : Fin P.rows =>
      prodLeftRowWord (pair (pair (encodeList (fun t => encodeRow P.dim t.1 t.2.1 t.2.2)
        (List.ofFn fun r => (P.data.A r, P.data.B r, P.data.rhs r)))
        (encodeList encodeInt (List.ofFn (0 : Vec Q.dim)))) (unary i.val))) (List.finRange P.rows)) =
      encodeList id (List.ofFn fun i : Fin P.rows =>
        encodeRow (P.dim + Q.dim) (Fin.append (P.data.A i) (0 : Vec Q.dim))
          (Fin.append (P.data.B i) (0 : Vec Q.dim)) (P.data.rhs i)) := by
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      have hi_r : i < P.rows := by simpa using hi1
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn]
      unfold prodLeftRowWord
      dsimp only
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair]
      rw [encodeList_eq_encodeList_id (enc := fun t : (Fin P.dim → ℤ) × (Fin P.dim → ℤ) × ℤ =>
        encodeRow P.dim t.1 t.2.1 t.2.2),
        listGetWord_encodeList i _ (by simp [hi_r]), List.getElem_map, List.getElem_ofFn]
      dsimp only [encodeRow]
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair,
        encodeList_eq_encodeList_id (enc := encodeInt), encodeList_eq_encodeList_id (enc := encodeInt),
        encodeList_eq_encodeList_id (enc := encodeInt),
        listAppendWord_encodeList, listAppendWord_encodeList,
        ← List.map_append, ← List.map_append, ← list_ofFn_finAppend, ← list_ofFn_finAppend,
        ← encodeList_eq_encodeList_id (enc := encodeInt),
        ← encodeList_eq_encodeList_id (enc := encodeInt)]
      rfl
  have hR : encodeList id (List.map (fun i : Fin Q.rows =>
      prodRightRowWord (pair (pair (encodeList (fun t => encodeRow Q.dim t.1 t.2.1 t.2.2)
        (List.ofFn fun r => (Q.data.A r, Q.data.B r, Q.data.rhs r)))
        (encodeList encodeInt (List.ofFn (0 : Vec P.dim)))) (unary i.val))) (List.finRange Q.rows)) =
      encodeList id (List.ofFn fun i : Fin Q.rows =>
        encodeRow (P.dim + Q.dim) (Fin.append (0 : Vec P.dim) (Q.data.A i))
          (Fin.append (0 : Vec P.dim) (Q.data.B i)) (Q.data.rhs i)) := by
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      have hi_r : i < Q.rows := by simpa using hi1
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn]
      unfold prodRightRowWord
      dsimp only
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair]
      rw [encodeList_eq_encodeList_id (enc := fun t : (Fin Q.dim → ℤ) × (Fin Q.dim → ℤ) × ℤ =>
        encodeRow Q.dim t.1 t.2.1 t.2.2),
        listGetWord_encodeList i _ (by simp [hi_r]), List.getElem_map, List.getElem_ofFn]
      dsimp only [encodeRow]
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair,
        encodeList_eq_encodeList_id (enc := encodeInt), encodeList_eq_encodeList_id (enc := encodeInt),
        encodeList_eq_encodeList_id (enc := encodeInt),
        listAppendWord_encodeList, listAppendWord_encodeList,
        ← List.map_append, ← List.map_append, ← list_ofFn_finAppend, ← list_ofFn_finAppend,
        ← encodeList_eq_encodeList_id (enc := encodeInt),
        ← encodeList_eq_encodeList_id (enc := encodeInt)]
      rfl
  rw [hL, hR, listAppendWord_encodeList]
  unfold encodePackedRowsWord SLC.Separations.product
  simp only [SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B, SLC.Separations.Sync.rows_rhs,
    SLC.Separations.Sync.diag]
  rw [unary_add, unary_add]
  apply congrArg (pair (unary (P.dim + Q.dim)))
  apply congrArg (pair (unary (P.rows + Q.rows)))
  rw [← list_ofFn_finAppend, encodeList_eq_encodeList_id (enc := fun t :
    (Fin (P.dim + Q.dim) → ℤ) × (Fin (P.dim + Q.dim) → ℤ) × ℤ =>
    encodeRow (P.dim + Q.dim) t.1 t.2.1 t.2.2)]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    have hi_pq : i < P.rows + Q.rows := by simpa using hi1
    simp only [List.getElem_ofFn, List.getElem_map]
    by_cases hip : i < P.rows
    · have hfin : (⟨i, hi_pq⟩ : Fin (P.rows + Q.rows)) = Fin.castAdd Q.rows ⟨i, hip⟩ := rfl
      rw [hfin, Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left]
    · have hge : P.rows ≤ i := Nat.le_of_not_lt hip
      have hiq : i - P.rows < Q.rows := by omega
      have hfin : (⟨i, hi_pq⟩ : Fin (P.rows + Q.rows)) = Fin.natAdd P.rows ⟨i - P.rows, hiq⟩ := by
        ext; dsimp; omega
      rw [hfin, Fin.append_right, Fin.append_right, Fin.append_right, Fin.append_right]

def frozenLeftRowWord (q : Word) : Word :=
  let rowsP := fst (fst q)
  let zQ := sndWord (fst q)
  let iU := sndWord q
  let row := listGetWord iU rowsP
  let wc := fst row
  let wa := fst (sndWord row)
  let wb := sndWord (sndWord row)
  encodeRowWord (pair (intNegWord wc) (listAppendWord wa zQ))
    (pair (encodeInt 0) (listAppendWord wb zQ)) (encodeInt 0)

def frozenRightRowWord (q : Word) : Word :=
  let rowsQ := fst (fst q)
  let zP := sndWord (fst q)
  let iU := sndWord q
  let row := listGetWord iU rowsQ
  let wc := fst row
  let wa := fst (sndWord row)
  let wb := sndWord (sndWord row)
  encodeRowWord (pair wc (listAppendWord zP wa))
    (pair (encodeInt 0) (listAppendWord zP wb)) wc

def frozenPackedWord (wP wQ : Word) : Word :=
  let dimP := fst3 wP
  let cntP := snd3 wP
  let rowsP := thd3 wP
  let dimQ := fst3 wQ
  let cntQ := snd3 wQ
  let rowsQ := thd3 wQ
  let zerosP := ofFnUnaryWord (fun _ => encodeInt 0) dimP
  let zerosQ := ofFnUnaryWord (fun _ => encodeInt 0) dimQ
  let zerosPQ := listAppendWord zerosP zerosQ
  let e0 := pair (encodeInt 0) zerosPQ
  let e1 := pair (encodeInt 1) zerosPQ
  let em1 := pair (encodeInt (-1)) zerosPQ
  let h0 := encodeRowWord e1 e0 (encodeInt 0)
  let h1 := encodeRowWord em1 e0 (encodeInt (-1))
  let h2 := encodeRowWord em1 e1 (encodeInt 0)
  let h3 := encodeRowWord e1 em1 (encodeInt 0)
  let leftRows := ofFnUnaryWithWord frozenLeftRowWord cntP (pair rowsP zerosQ)
  let rightRows := ofFnUnaryWithWord frozenRightRowWord cntQ (pair rowsQ zerosP)
  encodePackedRowsWord (true :: (dimP ++ dimQ)) (true :: true :: true :: true :: (cntP ++ cntQ))
    (pair h0 (pair h1 (pair h2 (pair h3 (listAppendWord leftRows rightRows)))))

theorem polyTime_frozenLeftRow (kit : PolyTimeKit) {fq : Word → Word} (hq : TMPolyTime fq) :
    TMPolyTime (fun x => frozenLeftRowWord (fq x)) := by
  have hrows := kit.comp kit.fst (kit.comp kit.fst hq)
  have hz := kit.comp kit.snd (kit.comp kit.fst hq)
  have hi := kit.comp kit.snd hq
  have hrow := polyTime_listGet kit hi hrows
  have hwc := kit.comp kit.fst hrow
  have hwa := kit.comp kit.fst (kit.comp kit.snd hrow)
  have hwb := kit.comp kit.snd (kit.comp kit.snd hrow)
  exact polyTime_encodeRowWord kit
    (kit.pair_fun (polyTime_intNeg kit hwc) (polyTime_listAppend kit hwa hz))
    (kit.pair_fun (kit.const (encodeInt 0)) (polyTime_listAppend kit hwb hz))
    (kit.const (encodeInt 0))

theorem polyTime_frozenRightRow (kit : PolyTimeKit) {fq : Word → Word} (hq : TMPolyTime fq) :
    TMPolyTime (fun x => frozenRightRowWord (fq x)) := by
  have hrows := kit.comp kit.fst (kit.comp kit.fst hq)
  have hz := kit.comp kit.snd (kit.comp kit.fst hq)
  have hi := kit.comp kit.snd hq
  have hrow := polyTime_listGet kit hi hrows
  have hwc := kit.comp kit.fst hrow
  have hwa := kit.comp kit.fst (kit.comp kit.snd hrow)
  have hwb := kit.comp kit.snd (kit.comp kit.snd hrow)
  exact polyTime_encodeRowWord kit
    (kit.pair_fun hwc (polyTime_listAppend kit hz hwa))
    (kit.pair_fun (kit.const (encodeInt 0)) (polyTime_listAppend kit hz hwb))
    hwc

theorem polyTime_frozenPacked (kit : PolyTimeKit) {fP fQ : Word → Word}
    (hP : TMPolyTime fP) (hQ : TMPolyTime fQ) :
    TMPolyTime (fun x => frozenPackedWord (fP x) (fQ x)) := by
  have hdimP := polyTime_fst3 kit hP
  have hcntP := polyTime_snd3 kit hP
  have hrowsP := polyTime_thd3 kit hP
  have hdimQ := polyTime_fst3 kit hQ
  have hcntQ := polyTime_snd3 kit hQ
  have hrowsQ := polyTime_thd3 kit hQ
  have hzP := polyTime_ofFnUnary kit (kit.const (encodeInt 0)) hdimP
  have hzQ := polyTime_ofFnUnary kit (kit.const (encodeInt 0)) hdimQ
  have hzPQ := polyTime_listAppend kit hzP hzQ
  have he0 := kit.pair_fun (kit.const (encodeInt 0)) hzPQ
  have he1 := kit.pair_fun (kit.const (encodeInt 1)) hzPQ
  have hem1 := kit.pair_fun (kit.const (encodeInt (-1))) hzPQ
  have hh0 := polyTime_encodeRowWord kit he1 he0 (kit.const (encodeInt 0))
  have hh1 := polyTime_encodeRowWord kit hem1 he0 (kit.const (encodeInt (-1)))
  have hh2 := polyTime_encodeRowWord kit hem1 he1 (kit.const (encodeInt 0))
  have hh3 := polyTime_encodeRowWord kit he1 hem1 (kit.const (encodeInt 0))
  have hL := polyTime_ofFnUnaryWith2 kit (polyTime_frozenLeftRow kit kit.id) hcntP (kit.pair_fun hrowsP hzQ)
  have hR := polyTime_ofFnUnaryWith2 kit (polyTime_frozenRightRow kit kit.id) hcntQ (kit.pair_fun hrowsQ hzP)
  have hdimOut := kit.comp (kit.cons true) (kit.append hdimP hdimQ)
  have hcntOut := kit.comp (kit.cons true) (kit.comp (kit.cons true)
    (kit.comp (kit.cons true) (kit.comp (kit.cons true) (kit.append hcntP hcntQ))))
  have hrowsOut := kit.pair_fun hh0 (kit.pair_fun hh1 (kit.pair_fun hh2 (kit.pair_fun hh3
    (polyTime_listAppend kit hL hR))))
  exact polyTime_encodePackedRowsWord kit hdimOut hcntOut hrowsOut

private theorem freeze_rows_A {d r : ℕ} (u : Fin r → SLC.Separations.Freeze.Row d)
    (i : Fin r) : (SLC.Separations.Freeze.rows u).A i = (u i).2.1 := by
  funext j
  change (∑ k, (u i).2.1 k * Rows.unitVec j k) + (∑ k, (u i).2.2 k * 0) = (u i).2.1 j
  simp [Rows.unitVec, mul_ite]

private theorem freeze_rows_B {d r : ℕ} (u : Fin r → SLC.Separations.Freeze.Row d)
    (i : Fin r) : (SLC.Separations.Freeze.rows u).B i = (u i).2.2 := by
  funext j
  change (∑ k, (u i).2.1 k * 0) + (∑ k, (u i).2.2 k * Rows.unitVec j k) = (u i).2.2 j
  simp [Rows.unitVec, mul_ite]

theorem frozenPackedWord_eq (P Q : SLC.Separations.Loop) :
    frozenPackedWord (encLoopPacked P) (encLoopPacked Q) =
      encLoopPacked (SLC.Separations.frozen P Q) := by
  unfold frozenPackedWord encLoopPacked encodePackedRows
  dsimp only
  rw [fst3_pair3, snd3_pair3, thd3_pair3, fst3_pair3, snd3_pair3, thd3_pair3,
    ofFnUnaryWord_eq, ofFnUnaryWord_eq, ofFnUnaryWithWord_eq, ofFnUnaryWithWord_eq]
  have hzP : encodeList id (List.map (fun _ : Fin P.dim => encodeInt 0) (List.finRange P.dim)) =
      encodeList encodeInt (List.ofFn (0 : Vec P.dim)) := by
    rw [encodeList_eq_encodeList_id (enc := encodeInt)]
    apply congrArg (encodeList id)
    apply List.ext_getElem <;> simp
  have hzQ : encodeList id (List.map (fun _ : Fin Q.dim => encodeInt 0) (List.finRange Q.dim)) =
      encodeList encodeInt (List.ofFn (0 : Vec Q.dim)) := by
    rw [encodeList_eq_encodeList_id (enc := encodeInt)]
    apply congrArg (encodeList id)
    apply List.ext_getElem <;> simp
  rw [hzP, hzQ]
  have hzPQ : listAppendWord (encodeList encodeInt (List.ofFn (0 : Vec P.dim)))
      (encodeList encodeInt (List.ofFn (0 : Vec Q.dim))) =
      encodeList encodeInt (List.ofFn (Fin.append (0 : Vec P.dim) (0 : Vec Q.dim))) := by
    rw [encodeList_eq_encodeList_id (enc := encodeInt),
      encodeList_eq_encodeList_id (enc := encodeInt),
      encodeList_eq_encodeList_id (enc := encodeInt),
      listAppendWord_encodeList, ← List.map_append, ← list_ofFn_finAppend]
  have he_eq : ∀ k : ℤ, pair (encodeInt k)
      (listAppendWord (encodeList encodeInt (List.ofFn (0 : Vec P.dim)))
        (encodeList encodeInt (List.ofFn (0 : Vec Q.dim)))) =
      encodeList encodeInt (List.ofFn (SLC.Separations.Freeze.join P Q k 0 0)) := by
    intro k
    rw [hzPQ]
    unfold SLC.Separations.Freeze.join
    rw [list_ofFn_finCons, encodeList_cons]
  have hL : encodeList id (List.map (fun i : Fin P.rows =>
      frozenLeftRowWord (pair (pair (encodeList (fun t => encodeRow P.dim t.1 t.2.1 t.2.2)
        (List.ofFn fun r => (P.data.A r, P.data.B r, P.data.rhs r)))
        (encodeList encodeInt (List.ofFn (0 : Vec Q.dim)))) (unary i.val))) (List.finRange P.rows)) =
      encodeList id (List.ofFn fun i : Fin P.rows =>
        encodeRow (P.dim + Q.dim + 1)
          (SLC.Separations.Freeze.join P Q (-P.data.rhs i) (P.data.A i) 0)
          (SLC.Separations.Freeze.join P Q 0 (P.data.B i) 0) 0) := by
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      have hi_r : i < P.rows := by simpa using hi1
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn]
      unfold frozenLeftRowWord
      dsimp only
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair]
      rw [encodeList_eq_encodeList_id (enc := fun t : (Fin P.dim → ℤ) × (Fin P.dim → ℤ) × ℤ =>
        encodeRow P.dim t.1 t.2.1 t.2.2),
        listGetWord_encodeList i _ (by simp [hi_r]), List.getElem_map, List.getElem_ofFn]
      dsimp only [encodeRow]
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair, intNegWord_encodeInt,
        encodeList_eq_encodeList_id (enc := encodeInt), encodeList_eq_encodeList_id (enc := encodeInt),
        encodeList_eq_encodeList_id (enc := encodeInt),
        listAppendWord_encodeList, listAppendWord_encodeList,
        ← List.map_append, ← List.map_append, ← list_ofFn_finAppend, ← list_ofFn_finAppend]
      unfold SLC.Separations.Freeze.join encodeRowWord encodeRow
      rw [list_ofFn_finCons, list_ofFn_finCons, encodeList_cons, encodeList_cons,
        ← encodeList_eq_encodeList_id (enc := encodeInt),
        ← encodeList_eq_encodeList_id (enc := encodeInt)]
  have hR : encodeList id (List.map (fun i : Fin Q.rows =>
      frozenRightRowWord (pair (pair (encodeList (fun t => encodeRow Q.dim t.1 t.2.1 t.2.2)
        (List.ofFn fun r => (Q.data.A r, Q.data.B r, Q.data.rhs r)))
        (encodeList encodeInt (List.ofFn (0 : Vec P.dim)))) (unary i.val))) (List.finRange Q.rows)) =
      encodeList id (List.ofFn fun i : Fin Q.rows =>
        encodeRow (P.dim + Q.dim + 1)
          (SLC.Separations.Freeze.join P Q (Q.data.rhs i) 0 (Q.data.A i))
          (SLC.Separations.Freeze.join P Q 0 0 (Q.data.B i)) (Q.data.rhs i)) := by
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      have hi_r : i < Q.rows := by simpa using hi1
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn]
      unfold frozenRightRowWord
      dsimp only
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair]
      rw [encodeList_eq_encodeList_id (enc := fun t : (Fin Q.dim → ℤ) × (Fin Q.dim → ℤ) × ℤ =>
        encodeRow Q.dim t.1 t.2.1 t.2.2),
        listGetWord_encodeList i _ (by simp [hi_r]), List.getElem_map, List.getElem_ofFn]
      dsimp only [encodeRow]
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair,
        encodeList_eq_encodeList_id (enc := encodeInt), encodeList_eq_encodeList_id (enc := encodeInt),
        encodeList_eq_encodeList_id (enc := encodeInt),
        listAppendWord_encodeList, listAppendWord_encodeList,
        ← List.map_append, ← List.map_append, ← list_ofFn_finAppend, ← list_ofFn_finAppend]
      unfold SLC.Separations.Freeze.join encodeRowWord encodeRow
      rw [list_ofFn_finCons, list_ofFn_finCons, encodeList_cons, encodeList_cons,
        ← encodeList_eq_encodeList_id (enc := encodeInt),
        ← encodeList_eq_encodeList_id (enc := encodeInt)]
  rw [hL, hR, listAppendWord_encodeList]
  set zP := encodeList encodeInt (List.ofFn (0 : Vec P.dim))
  set zQ := encodeList encodeInt (List.ofFn (0 : Vec Q.dim))
  have hh0 : encodeRowWord (pair (encodeInt 1) (listAppendWord zP zQ))
      (pair (encodeInt 0) (listAppendWord zP zQ)) (encodeInt 0) =
      encodeRow (P.dim + Q.dim + 1) (SLC.Separations.Freeze.join P Q 1 0 0)
        (SLC.Separations.Freeze.join P Q 0 0 0) 0 := by
    rw [he_eq 1, he_eq 0]; rfl
  have hh1 : encodeRowWord (pair (encodeInt (-1)) (listAppendWord zP zQ))
      (pair (encodeInt 0) (listAppendWord zP zQ)) (encodeInt (-1)) =
      encodeRow (P.dim + Q.dim + 1) (SLC.Separations.Freeze.join P Q (-1) 0 0)
        (SLC.Separations.Freeze.join P Q 0 0 0) (-1) := by
    rw [he_eq (-1), he_eq 0]; rfl
  have hh2 : encodeRowWord (pair (encodeInt (-1)) (listAppendWord zP zQ))
      (pair (encodeInt 1) (listAppendWord zP zQ)) (encodeInt 0) =
      encodeRow (P.dim + Q.dim + 1) (SLC.Separations.Freeze.join P Q (-1) 0 0)
        (SLC.Separations.Freeze.join P Q 1 0 0) 0 := by
    rw [he_eq (-1), he_eq 1]; rfl
  have hh3 : encodeRowWord (pair (encodeInt 1) (listAppendWord zP zQ))
      (pair (encodeInt (-1)) (listAppendWord zP zQ)) (encodeInt 0) =
      encodeRow (P.dim + Q.dim + 1) (SLC.Separations.Freeze.join P Q 1 0 0)
        (SLC.Separations.Freeze.join P Q (-1) 0 0) 0 := by
    rw [he_eq 1, he_eq (-1)]; rfl
  rw [hh0, hh1, hh2, hh3]
  have hdimU : true :: (unary P.dim ++ unary Q.dim) = unary (P.dim + Q.dim + 1) := by
    rw [unary_add]; unfold unary; rw [List.replicate_succ]
  have hcntU : true :: true :: true :: true :: (unary P.rows ++ unary Q.rows) =
      unary (4 + (P.rows + Q.rows)) := by
    rw [unary_add]; unfold unary
    rw [show 4 + (P.rows + Q.rows) = (((P.rows + Q.rows) + 1) + 1) + 1 + 1 by omega,
      List.replicate_succ, List.replicate_succ, List.replicate_succ, List.replicate_succ]
  unfold encodePackedRowsWord SLC.Separations.frozen
  dsimp only
  rw [hdimU, hcntU]
  apply congrArg (pair (unary (P.dim + Q.dim + 1)))
  apply congrArg (pair (unary (4 + (P.rows + Q.rows))))
  have hcons4 : ∀ a b c d t, pair a (pair b (pair c (pair d (encodeList id t)))) =
      encodeList id (a :: b :: c :: d :: t) := fun _ _ _ _ _ => rfl
  rw [hcons4, encodeList_eq_encodeList_id (enc := fun t :
    (Fin (P.dim + Q.dim + 1) → ℤ) × (Fin (P.dim + Q.dim + 1) → ℤ) × ℤ =>
    encodeRow (P.dim + Q.dim + 1) t.1 t.2.1 t.2.2)]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp; omega
  · intro i hi1 _
    have hi_f : i < 4 + (P.rows + Q.rows) := by
      simp only [List.length_cons, List.length_append, List.length_ofFn] at hi1
      omega
    simp only [List.getElem_map, List.getElem_ofFn, freeze_rows_A, freeze_rows_B]
    change _ = encodeRow (P.dim + Q.dim + 1) (SLC.Separations.Freeze.specs P Q ⟨i, hi_f⟩).2.1
      (SLC.Separations.Freeze.specs P Q ⟨i, hi_f⟩).2.2
      (SLC.Separations.Freeze.specs P Q ⟨i, hi_f⟩).1
    rcases i with _ | _ | _ | _ | k
    · rfl
    · rfl
    · rfl
    · rfl
    · have hk : k < P.rows + Q.rows := by omega
      simp only [List.getElem_cons_succ, List.getElem_append]
      have hfin : (⟨k + 4, hi_f⟩ : Fin (4 + (P.rows + Q.rows))) = Fin.natAdd 4 ⟨k, hk⟩ := by
        ext; dsimp; omega
      unfold SLC.Separations.Freeze.specs
      rw [hfin, Fin.append_right]
      by_cases hkp : k < P.rows
      · simp only [List.length_ofFn, hkp, ↓reduceDIte, List.getElem_ofFn]
        have hfin2 : (⟨k, hk⟩ : Fin (P.rows + Q.rows)) = Fin.castAdd Q.rows ⟨k, hkp⟩ := rfl
        rw [hfin2, Fin.append_left]
      · have hge : P.rows ≤ k := Nat.le_of_not_lt hkp
        have hkq : k - P.rows < Q.rows := by omega
        simp only [List.length_ofFn, hkp, ↓reduceDIte, List.getElem_ofFn]
        have hfin2 : (⟨k, hk⟩ : Fin (P.rows + Q.rows)) = Fin.natAdd P.rows ⟨k - P.rows, hkq⟩ := by
          ext; dsimp; omega
        rw [hfin2, Fin.append_right]

/-! #### `compileSSPairLoop (i : Fin 5)` (`#17`, `#39`) -/

def compileSSPairLoopWord (i : Fin 5) (z : Word) : Word :=
  if isPair2 z &&
     !(isValidSSInstanceWord (fst z)).isEmpty &&
     !(isValidSSInstanceWord (sndWord z)).isEmpty then
    frozenPackedWord
      (productPackedWord (compileSSToLoopWord (fst z)) (encLoopPacked (SLC.SubsetRows.witness i)))
      (compileSSToLoopWord (sndWord z))
  else encLoopPacked trivialC1Loop

theorem compileSSPairLoopWord_valid (i : Fin 5) (I J : SLC.SubsetRows.FiniteInstance) :
    compileSSPairLoopWord i (pair (SLC.Master.encodeSSInstance I) (SLC.Master.encodeSSInstance J)) =
      encLoopPacked (SLC.SubsetRows.pairLoop I J i) := by
  unfold compileSSPairLoopWord
  have hp : isPair2 (pair (SLC.Master.encodeSSInstance I) (SLC.Master.encodeSSInstance J)) = true :=
    by simp [isPair2]
  have hI : (!(isValidSSInstanceWord (fst (pair (SLC.Master.encodeSSInstance I)
      (SLC.Master.encodeSSInstance J)))).isEmpty) = true := by
    rw [fst_pair]; exact (isValidSSInstanceWord_iff_exists _).mpr ⟨I, rfl⟩
  have hJ : (!(isValidSSInstanceWord (sndWord (pair (SLC.Master.encodeSSInstance I)
      (SLC.Master.encodeSSInstance J)))).isEmpty) = true := by
    rw [sndWord_pair]; exact (isValidSSInstanceWord_iff_exists _).mpr ⟨J, rfl⟩
  rw [if_pos (by simp only [hp, hI, hJ, Bool.and_self]), fst_pair, sndWord_pair,
    compileSSToLoopWord_valid I, compileSSToLoopWord_valid J,
    productPackedWord_eq, frozenPackedWord_eq]
  rfl

theorem compileSSPairLoopWord_bad (i : Fin 5) (z : Word)
    (hbad : ¬ ∃ I J : SLC.SubsetRows.FiniteInstance,
      z = pair (SLC.Master.encodeSSInstance I) (SLC.Master.encodeSSInstance J)) :
    compileSSPairLoopWord i z = encLoopPacked trivialC1Loop := by
  unfold compileSSPairLoopWord
  have hf : (isPair2 z && !(isValidSSInstanceWord (fst z)).isEmpty &&
      !(isValidSSInstanceWord (sndWord z)).isEmpty) = false := by
    by_contra ht
    have ht' : (isPair2 z && !(isValidSSInstanceWord (fst z)).isEmpty &&
        !(isValidSSInstanceWord (sndWord z)).isEmpty) = true := by
      cases h : isPair2 z && !(isValidSSInstanceWord (fst z)).isEmpty &&
          !(isValidSSInstanceWord (sndWord z)).isEmpty <;> simp_all
    simp only [Bool.and_eq_true] at ht'
    rcases ht' with ⟨⟨hp, h1⟩, h2⟩
    have hu : (unpair z).isSome = true := hp
    obtain ⟨p, hpu⟩ := Option.isSome_iff_exists.mp hu
    have hz : z = pair p.1 p.2 := pair_of_unpair hpu
    rw [hz, fst_pair] at h1
    rw [hz, sndWord_pair] at h2
    obtain ⟨I, hI⟩ := (isValidSSInstanceWord_iff_exists p.1).mp h1
    obtain ⟨J, hJ⟩ := (isValidSSInstanceWord_iff_exists p.2).mp h2
    exact hbad ⟨I, J, by rw [hz, hI, hJ]⟩
  rw [if_neg (by simp [hf])]

theorem polyTime_compileSSPairLoop (i : Fin 5) :
    _root_.Complexity.PolyTime (compileSSPairLoopWord i) := by
  let kit := RegDSL.regDSL_kit
  have hcond := polyTime_and kit
    (polyTime_and kit (polyTime_isPair kit kit.id)
      (polyTime_isValidSSInstance kit kit.fst))
    (polyTime_isValidSSInstance kit kit.snd)
  have hc1 := kit.comp (g := compileSSToLoopWord) polyTime_compileSSToLoop kit.fst
  have hc2 := kit.comp (g := compileSSToLoopWord) polyTime_compileSSToLoop kit.snd
  have hgood := polyTime_frozenPacked kit
    (polyTime_productPacked kit hc1 (kit.const (encLoopPacked (SLC.SubsetRows.witness i)))) hc2
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond hgood (kit.const (encLoopPacked trivialC1Loop)))
  unfold compileSSPairLoopWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

/-- Exact `Computes Turing.turingCostModel` compiler for `compileSSPairLoopWord i`
matching `Separations.theorem39_all_pairs_dpHard` and `Master.theorem17_row2_fields_dpHard`. -/
theorem computes_compileSSPairLoop (i : Fin 5) :
    ∃ (p : Turing.turingCostModel.Program) (t : ℕ → ℕ),
      PolyTime t ∧
      Computes Turing.turingCostModel p (compileSSPairLoopWord i) t ∧
      (∀ I J : SLC.SubsetRows.FiniteInstance,
        compileSSPairLoopWord i (pair (SLC.Master.encodeSSInstance I) (SLC.Master.encodeSSInstance J)) =
          encLoopPacked (SLC.SubsetRows.pairLoop I J i)) ∧
      (∀ z : Word, (¬ ∃ I J : SLC.SubsetRows.FiniteInstance,
        z = pair (SLC.Master.encodeSSInstance I) (SLC.Master.encodeSSInstance J)) →
        compileSSPairLoopWord i z = encLoopPacked trivialC1Loop) := by
  obtain ⟨p, t, ht, hcomp⟩ := Turing.computes_of_polyTime (polyTime_compileSSPairLoop i)
  exact ⟨p, t, ht, hcomp, compileSSPairLoopWord_valid i, compileSSPairLoopWord_bad i⟩

/-- Unconditional `Turing.turingCostModel` instantiation of `Separations.theorem39_all_pairs_dpHard`. -/
theorem theorem39_all_pairs_dpHard_turing
    (hNP_SS : NPHard Turing.turingCostModel (SubsetSumLang SLC.Master.encodeSSInstance))
    (hCoNP_SS : CoNPHard Turing.turingCostModel (SubsetSumNoLang SLC.Master.encodeSSInstance)) :
    ∀ i j : Fin 5, i < j → DPHard Turing.turingCostModel (Separations.diffLang i j) := by
  refine Separations.theorem39_all_pairs_dpHard Turing.turingCostModel SLC.Master.encodeSSInstance
    SLC.Master.encodeSSInstance_injective hNP_SS hCoNP_SS fun i => ?_
  obtain ⟨p, t, ht, hcomp, hval, hbad⟩ := computes_compileSSPairLoop i
  exact ⟨compileSSPairLoopWord i, p, t, ht, hcomp, hval, hbad⟩

/-- Unconditional `Turing.turingCostModel` instantiation of `Master.theorem17_row2_fields_dpHard`. -/
theorem theorem17_row2_fields_dpHard_turing
    (hNP_SS : NPHard Turing.turingCostModel (SubsetSumLang SLC.Master.encodeSSInstance))
    (hCoNP_SS : CoNPHard Turing.turingCostModel (SubsetSumNoLang SLC.Master.encodeSSInstance)) :
    DPHard Turing.turingCostModel SLC.Master.ratTermInfDepthLang ∧
    DPHard Turing.turingCostModel SLC.Master.realTermInfDepthLang := by
  obtain ⟨p, t, ht, hcomp, hval, hbad⟩ := computes_compileSSPairLoop 1
  exact SLC.Master.theorem17_row2_fields_dpHard Turing.turingCostModel hNP_SS hCoNP_SS
    (compileSSPairLoopWord 1) p t ht hcomp hval hbad

/-! #### `compileSSPromiseOut` (`#31`, `#41`) -/

def compileSSPromiseOutWord (w : Word) : Word :=
  if !(isValidSSInstanceWord w).isEmpty then
    frozenPackedWord
      (productPackedWord (compileSSToLoopWord w)
        (encLoopPacked SLC.Separations.Promise.growth))
      (encLoopPacked SLC.Separations.Promise.countdown)
  else encLoopPacked trivialC1Loop

theorem compileSSPromiseOutWord_valid (I : SLC.SubsetRows.FiniteInstance) :
    compileSSPromiseOutWord (SLC.Master.encodeSSInstance I) =
      encLoopPacked (SLC.Separations.Promise.out I.toLoop) := by
  unfold compileSSPromiseOutWord
  have hval : (!(isValidSSInstanceWord (SLC.Master.encodeSSInstance I)).isEmpty) = true :=
    (isValidSSInstanceWord_iff_exists _).mpr ⟨I, rfl⟩
  rw [if_pos hval, compileSSToLoopWord_valid I, productPackedWord_eq, frozenPackedWord_eq]
  rfl

theorem compileSSPromiseOutWord_bad (w : Word)
    (hbad : ¬ ∃ I : SLC.SubsetRows.FiniteInstance, w = SLC.Master.encodeSSInstance I) :
    compileSSPromiseOutWord w = encLoopPacked trivialC1Loop := by
  unfold compileSSPromiseOutWord
  have hf : (!(isValidSSInstanceWord w).isEmpty) = false :=
    Bool.eq_false_iff.mpr fun h => hbad ((isValidSSInstanceWord_iff_exists w).mp h)
  rw [if_neg (by simp [hf])]

theorem polyTime_compileSSPromiseOut : _root_.Complexity.PolyTime compileSSPromiseOutWord := by
  let kit := RegDSL.regDSL_kit
  have hgood := polyTime_frozenPacked kit
    (polyTime_productPacked kit polyTime_compileSSToLoop
      (kit.const (encLoopPacked SLC.Separations.Promise.growth)))
    (kit.const (encLoopPacked SLC.Separations.Promise.countdown))
  exact tmpoly_congr (fun _ => rfl)
    (kit.ite (polyTime_isValidSSInstance kit kit.id) hgood (kit.const (encLoopPacked trivialC1Loop)))

/-- Exact `Computes Turing.turingCostModel` compiler for `compileSSPromiseOutWord`
matching `Decision.theorem31_coNPHard` and `Separations.corollary41_coNPHard_and_complete`. -/
theorem computes_compileSSPromiseOut :
    ∃ (p : Turing.turingCostModel.Program) (t : ℕ → ℕ),
      PolyTime t ∧
      Computes Turing.turingCostModel p compileSSPromiseOutWord t ∧
      (∀ I : SLC.SubsetRows.FiniteInstance,
        compileSSPromiseOutWord (SLC.Master.encodeSSInstance I) =
          encLoopPacked (SLC.Separations.Promise.out I.toLoop)) ∧
      (∀ x : Word, (¬ ∃ I : SLC.SubsetRows.FiniteInstance, x = SLC.Master.encodeSSInstance I) →
        compileSSPromiseOutWord x = encLoopPacked trivialC1Loop) := by
  obtain ⟨p, t, ht, hcomp⟩ := Turing.computes_of_polyTime polyTime_compileSSPromiseOut
  exact ⟨p, t, ht, hcomp, compileSSPromiseOutWord_valid, compileSSPromiseOutWord_bad⟩

/-- Unconditional `Turing.turingCostModel` instantiation of `Decision.theorem31_coNPHard`. -/
theorem theorem31_coNPHard_turing
    (hNP_SS : NPHard Turing.turingCostModel (SubsetSumLang SLC.Master.encodeSSInstance)) :
    CoNPHard Turing.turingCostModel integerFiniteDepthLang := by
  obtain ⟨p, t, ht, hcomp, hval, hbad⟩ := computes_compileSSPromiseOut
  exact Decision.theorem31_coNPHard Turing.turingCostModel SLC.Master.encodeSSInstance
    SLC.Master.encodeSSInstance_injective hNP_SS compileSSPromiseOutWord p t ht hcomp hval hbad

/-- Unconditional `Turing.turingCostModel` instantiation of `Separations.corollary41_coNPHard_and_complete`. -/
theorem corollary41_coNPHard_and_complete_turing
    (hNP_SS : NPHard Turing.turingCostModel (SubsetSumLang SLC.Master.encodeSSInstance))
    (hMem_field : InCoNP Turing.turingCostModel fieldFiniteDepthRatLang)
    (hMem_int : InCoNP Turing.turingCostModel integerFiniteDepthLang) :
    (∀ x : Word, compileSSPromiseOutWord x ∈
      Separations.promise41Set ∪ {encLoopPacked trivialC1Loop}) ∧
    (∀ I : SLC.SubsetRows.FiniteInstance,
      compileSSPromiseOutWord (SLC.Master.encodeSSInstance I) ∈ Separations.promise41Set) ∧
    CoNPHard Turing.turingCostModel fieldFiniteDepthRatLang ∧
    CoNPHard Turing.turingCostModel fieldFiniteDepthRealLang ∧
    CoNPHard Turing.turingCostModel integerFiniteDepthLang ∧
    CoNPComplete Turing.turingCostModel fieldFiniteDepthRatLang ∧
    CoNPComplete Turing.turingCostModel fieldFiniteDepthRealLang ∧
    CoNPComplete Turing.turingCostModel integerFiniteDepthLang := by
  obtain ⟨p, t, ht, hcomp, hval, hbad⟩ := computes_compileSSPromiseOut
  exact Separations.corollary41_coNPHard_and_complete Turing.turingCostModel SLC.Master.encodeSSInstance
    SLC.Master.encodeSSInstance_injective hNP_SS compileSSPromiseOutWord p t ht hcomp hval hbad
    hMem_field hMem_int

/-! ## 3. Proposition 43 (`Isolation.transform`), Lemma 34 (`PencilBasis`), and Lemma 70 (`RecurrenceProjection`) -/

/-! ### Proposition 43: Polynomial-Time `Isolation.transform` (`#43`) -/

private def isoVec4Word (a b c d : ℤ) (zerosD : Word) : Word :=
  pair (encodeInt a) (pair (encodeInt b) (pair (encodeInt c) (pair (encodeInt d) zerosD)))

private def isoVec4 (a b c d : ℤ) {n : ℕ} : Vec (n + 4) :=
  Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d (0 : Vec n))))

private theorem isoVec4Word_eq (a b c d : ℤ) (n : ℕ) :
    isoVec4Word a b c d (encodeList encodeInt (List.ofFn (0 : Vec n))) =
      encodeList encodeInt (List.ofFn (isoVec4 a b c d (n := n))) := by
  unfold isoVec4Word isoVec4
  rw [list_ofFn_finCons, list_ofFn_finCons, list_ofFn_finCons, list_ofFn_finCons]
  rfl

private theorem polyTime_isoVec4 (kit : PolyTimeKit) (a b c d : ℤ) {fz : Word → Word}
    (hz : TMPolyTime fz) : TMPolyTime (fun x => isoVec4Word a b c d (fz x)) :=
  kit.pair_fun (kit.const (encodeInt a)) (kit.pair_fun (kit.const (encodeInt b))
    (kit.pair_fun (kit.const (encodeInt c)) (kit.pair_fun (kit.const (encodeInt d)) hz)))

def isolationHeaderRowsWord (bounded : Bool) (zerosD : Word) : Word :=
  let v0 := isoVec4Word 0 0 0 0 zerosD
  let r0 := encodeRowWord (isoVec4Word 1 0 0 0 zerosD) v0 (encodeInt 0)
  let r1 := encodeRowWord (isoVec4Word 0 1 0 0 zerosD) v0 (encodeInt 0)
  let r2 := encodeRowWord (isoVec4Word 0 0 1 0 zerosD) v0 (encodeInt 0)
  let r3 := encodeRowWord (isoVec4Word (-1) (-1) (-1) 0 zerosD) v0 (encodeInt (-1))
  let r4 := encodeRowWord (isoVec4Word 1 0 0 0 zerosD) (isoVec4Word (-1) 0 0 0 zerosD) (encodeInt 0)
  let r5 := encodeRowWord (isoVec4Word (-1) 0 0 0 zerosD) (isoVec4Word 1 0 0 0 zerosD) (encodeInt 0)
  let r6 := encodeRowWord (isoVec4Word 0 1 0 0 zerosD) (isoVec4Word 0 (-1) 0 0 zerosD) (encodeInt 0)
  let r7 := encodeRowWord (isoVec4Word 0 (-1) 0 0 zerosD) (isoVec4Word 0 1 0 0 zerosD) (encodeInt 0)
  let r8 := encodeRowWord (isoVec4Word 0 0 1 0 zerosD) (isoVec4Word 0 0 (-1) 0 zerosD) (encodeInt 0)
  let r9 := encodeRowWord (isoVec4Word 0 0 (-1) 0 zerosD) (isoVec4Word 0 0 1 0 zerosD) (encodeInt 0)
  let r10 := encodeRowWord (isoVec4Word 4 8 12 (-1) zerosD) (isoVec4Word 0 0 0 4 zerosD) (encodeInt 4)
  let r11 := encodeRowWord (isoVec4Word (-4) (-8) (-12) 1 zerosD) (isoVec4Word 0 0 0 (-4) zerosD) (encodeInt (-4))
  let r12 := if bounded then encodeRowWord (isoVec4Word 0 0 0 1 zerosD) v0 (encodeInt 0)
    else encodeRowWord v0 v0 (encodeInt 0)
  let r13 := if bounded then encodeRowWord (isoVec4Word 0 0 0 (-1) zerosD) v0 (encodeInt 0)
    else encodeRowWord v0 v0 (encodeInt 0)
  encodeList id [r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13]

theorem polyTime_isolationHeaderRows (kit : PolyTimeKit) (bounded : Bool) {fz : Word → Word}
    (hz : TMPolyTime fz) : TMPolyTime (fun x => isolationHeaderRowsWord bounded (fz x)) := by
  have hv0 := polyTime_isoVec4 kit 0 0 0 0 hz
  have hr0 := polyTime_encodeRowWord kit (polyTime_isoVec4 kit 1 0 0 0 hz) hv0 (kit.const (encodeInt 0))
  have hr1 := polyTime_encodeRowWord kit (polyTime_isoVec4 kit 0 1 0 0 hz) hv0 (kit.const (encodeInt 0))
  have hr2 := polyTime_encodeRowWord kit (polyTime_isoVec4 kit 0 0 1 0 hz) hv0 (kit.const (encodeInt 0))
  have hr3 := polyTime_encodeRowWord kit (polyTime_isoVec4 kit (-1) (-1) (-1) 0 hz) hv0 (kit.const (encodeInt (-1)))
  have hr4 := polyTime_encodeRowWord kit (polyTime_isoVec4 kit 1 0 0 0 hz)
    (polyTime_isoVec4 kit (-1) 0 0 0 hz) (kit.const (encodeInt 0))
  have hr5 := polyTime_encodeRowWord kit (polyTime_isoVec4 kit (-1) 0 0 0 hz)
    (polyTime_isoVec4 kit 1 0 0 0 hz) (kit.const (encodeInt 0))
  have hr6 := polyTime_encodeRowWord kit (polyTime_isoVec4 kit 0 1 0 0 hz)
    (polyTime_isoVec4 kit 0 (-1) 0 0 hz) (kit.const (encodeInt 0))
  have hr7 := polyTime_encodeRowWord kit (polyTime_isoVec4 kit 0 (-1) 0 0 hz)
    (polyTime_isoVec4 kit 0 1 0 0 hz) (kit.const (encodeInt 0))
  have hr8 := polyTime_encodeRowWord kit (polyTime_isoVec4 kit 0 0 1 0 hz)
    (polyTime_isoVec4 kit 0 0 (-1) 0 hz) (kit.const (encodeInt 0))
  have hr9 := polyTime_encodeRowWord kit (polyTime_isoVec4 kit 0 0 (-1) 0 hz)
    (polyTime_isoVec4 kit 0 0 1 0 hz) (kit.const (encodeInt 0))
  have hr10 := polyTime_encodeRowWord kit (polyTime_isoVec4 kit 4 8 12 (-1) hz)
    (polyTime_isoVec4 kit 0 0 0 4 hz) (kit.const (encodeInt 4))
  have hr11 := polyTime_encodeRowWord kit (polyTime_isoVec4 kit (-4) (-8) (-12) 1 hz)
    (polyTime_isoVec4 kit 0 0 0 (-4) hz) (kit.const (encodeInt (-4)))
  cases bounded
  · have hr12 := polyTime_encodeRowWord kit hv0 hv0 (kit.const (encodeInt 0))
    have hr13 := polyTime_encodeRowWord kit hv0 hv0 (kit.const (encodeInt 0))
    exact kit.pair_fun hr0 (kit.pair_fun hr1 (kit.pair_fun hr2 (kit.pair_fun hr3
      (kit.pair_fun hr4 (kit.pair_fun hr5 (kit.pair_fun hr6 (kit.pair_fun hr7
        (kit.pair_fun hr8 (kit.pair_fun hr9 (kit.pair_fun hr10 (kit.pair_fun hr11
          (kit.pair_fun hr12 (kit.pair_fun hr13 (kit.const []))))))))))))))
  · have hr12 := polyTime_encodeRowWord kit (polyTime_isoVec4 kit 0 0 0 1 hz) hv0 (kit.const (encodeInt 0))
    have hr13 := polyTime_encodeRowWord kit (polyTime_isoVec4 kit 0 0 0 (-1) hz) hv0 (kit.const (encodeInt 0))
    exact kit.pair_fun hr0 (kit.pair_fun hr1 (kit.pair_fun hr2 (kit.pair_fun hr3
      (kit.pair_fun hr4 (kit.pair_fun hr5 (kit.pair_fun hr6 (kit.pair_fun hr7
        (kit.pair_fun hr8 (kit.pair_fun hr9 (kit.pair_fun hr10 (kit.pair_fun hr11
          (kit.pair_fun hr12 (kit.pair_fun hr13 (kit.const []))))))))))))))

def isolationOrigRowWord (p : Word) : Word :=
  let wrows := fst p
  let iU := sndWord p
  let row := listGetWord iU wrows
  let wc := fst row
  let wa := fst (sndWord row)
  let wb := sndWord (sndWord row)
  let z0 := encodeInt 0
  encodeRowWord (pair (intNegWord wc) (pair z0 (pair z0 (pair z0 wa))))
    (pair z0 (pair z0 (pair z0 (pair z0 wb)))) z0

theorem polyTime_isolationOrigRow (kit : PolyTimeKit) {fp : Word → Word} (hp : TMPolyTime fp) :
    TMPolyTime (fun x => isolationOrigRowWord (fp x)) := by
  have hrow := polyTime_listGet kit (kit.comp kit.snd hp) (kit.comp kit.fst hp)
  have hwc := kit.comp kit.fst hrow
  have hwa := kit.comp kit.fst (kit.comp kit.snd hrow)
  have hwb := kit.comp kit.snd (kit.comp kit.snd hrow)
  have hz := kit.const (encodeInt 0)
  exact polyTime_encodeRowWord kit
    (kit.pair_fun (polyTime_intNeg kit hwc) (kit.pair_fun hz (kit.pair_fun hz (kit.pair_fun hz hwa))))
    (kit.pair_fun hz (kit.pair_fun hz (kit.pair_fun hz (kit.pair_fun hz hwb)))) hz

/-- Polynomial-time transducer for Proposition 43 (`SLC.Isolation.transform P bounded`).
Maps valid `encodePackedRows ⟨d, r, P⟩` to `encodePackedRows ⟨d + 4, r + 14, SLC.Isolation.transform P bounded⟩`,
and malformed inputs to `[]`. -/
def isolationTransformWord (bounded : Bool) (w : Word) : Word :=
  if !(isValidPackedRowsWord w).isEmpty then
    let wd := fst3 w
    let wr := snd3 w
    let wrows := thd3 w
    let zerosD := ofFnUnaryWord (fun _ => encodeInt 0) wd
    let hdrs := isolationHeaderRowsWord bounded zerosD
    let orig := ofFnUnaryWithWord isolationOrigRowWord wr wrows
    encodePackedRowsWord (true :: true :: true :: true :: wd) (unary 14 ++ wr)
      (listAppendWord hdrs orig)
  else []

private theorem transform_A_lt14 {d r : ℕ} (P : Rows d r) (bounded : Bool) (i : ℕ) (hi : i < 14) :
    (SLC.Isolation.transform P bounded).A ⟨i, by omega⟩ =
      match i with
      | 0 => isoVec4 1 0 0 0
      | 1 => isoVec4 0 1 0 0
      | 2 => isoVec4 0 0 1 0
      | 3 => isoVec4 (-1) (-1) (-1) 0
      | 4 => isoVec4 1 0 0 0
      | 5 => isoVec4 (-1) 0 0 0
      | 6 => isoVec4 0 1 0 0
      | 7 => isoVec4 0 (-1) 0 0
      | 8 => isoVec4 0 0 1 0
      | 9 => isoVec4 0 0 (-1) 0
      | 10 => isoVec4 4 8 12 (-1)
      | 11 => isoVec4 (-4) (-8) (-12) 1
      | 12 => if bounded then isoVec4 0 0 0 1 else isoVec4 0 0 0 0
      | _ => if bounded then isoVec4 0 0 0 (-1) else isoVec4 0 0 0 0 := by
  funext j
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals try (omega)
  all_goals
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun j2 => Fin.cases ?_ (fun j3 =>
      Fin.cases ?_ (fun k => ?_) j3) j2) j1) j <;>
    (cases bounded <;> rfl)

private theorem transform_B_lt14 {d r : ℕ} (P : Rows d r) (bounded : Bool) (i : ℕ) (hi : i < 14) :
    (SLC.Isolation.transform P bounded).B ⟨i, by omega⟩ =
      match i with
      | 4 => isoVec4 (-1) 0 0 0
      | 5 => isoVec4 1 0 0 0
      | 6 => isoVec4 0 (-1) 0 0
      | 7 => isoVec4 0 1 0 0
      | 8 => isoVec4 0 0 (-1) 0
      | 9 => isoVec4 0 0 1 0
      | 10 => isoVec4 0 0 0 4
      | 11 => isoVec4 0 0 0 (-4)
      | _ => isoVec4 0 0 0 0 := by
  funext j
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals try (omega)
  all_goals
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun j2 => Fin.cases ?_ (fun j3 =>
      Fin.cases ?_ (fun k => ?_) j3) j2) j1) j <;>
    (cases bounded <;> rfl)

private theorem transform_rhs_lt14 {d r : ℕ} (P : Rows d r) (bounded : Bool) (i : ℕ) (hi : i < 14) :
    (SLC.Isolation.transform P bounded).rhs ⟨i, by omega⟩ =
      match i with
      | 3 => -1
      | 10 => 4
      | 11 => -4
      | _ => 0 := by
  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals try (omega)
  all_goals rfl

private theorem transform_ge14 {d r : ℕ} (P : Rows d r) (bounded : Bool) (k : Fin r) :
    (SLC.Isolation.transform P bounded).A ⟨k.val + 14, by omega⟩ =
      Fin.cons (-P.rhs k) (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (P.A k)))) ∧
    (SLC.Isolation.transform P bounded).B ⟨k.val + 14, by omega⟩ =
      Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (Fin.cons 0 (P.B k)))) ∧
    (SLC.Isolation.transform P bounded).rhs ⟨k.val + 14, by omega⟩ = 0 := by
  have h00 : P.lhs k (0, 0) = 0 := (P.lhs k).map_zero
  refine ⟨?_, ?_, rfl⟩
  · funext j
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun j2 => Fin.cases ?_ (fun j3 =>
      Fin.cases ?_ (fun l => ?_) j3) j2) j1) j
    · change P.lhs k (0, 0) - P.rhs k * 1 = -P.rhs k
      rw [h00]; ring
    · change P.lhs k (0, 0) - P.rhs k * 0 = 0
      rw [h00]; ring
    · change P.lhs k (0, 0) - P.rhs k * 0 = 0
      rw [h00]; ring
    · change P.lhs k (0, 0) - P.rhs k * 0 = 0
      rw [h00]; ring
    · have hunit : Fin.tail (Fin.tail (Fin.tail (Fin.tail (Rows.unitVec l.succ.succ.succ.succ)))) =
          Rows.unitVec l := by
        funext m; simp [Rows.unitVec, Fin.tail]
      change P.lhs k (Fin.tail (Fin.tail (Fin.tail (Fin.tail (Rows.unitVec l.succ.succ.succ.succ)))), 0) -
          P.rhs k * 0 = P.A k l
      rw [hunit, mul_zero, sub_zero]; rfl
  · funext j
    refine Fin.cases ?_ (fun j1 => Fin.cases ?_ (fun j2 => Fin.cases ?_ (fun j3 =>
      Fin.cases ?_ (fun l => ?_) j3) j2) j1) j
    · change P.lhs k (0, 0) - P.rhs k * 0 = 0
      rw [h00]; ring
    · change P.lhs k (0, 0) - P.rhs k * 0 = 0
      rw [h00]; ring
    · change P.lhs k (0, 0) - P.rhs k * 0 = 0
      rw [h00]; ring
    · change P.lhs k (0, 0) - P.rhs k * 0 = 0
      rw [h00]; ring
    · have hunit : Fin.tail (Fin.tail (Fin.tail (Fin.tail (Rows.unitVec l.succ.succ.succ.succ)))) =
          Rows.unitVec l := by
        funext m; simp [Rows.unitVec, Fin.tail]
      change P.lhs k (0, Fin.tail (Fin.tail (Fin.tail (Fin.tail (Rows.unitVec l.succ.succ.succ.succ))))) -
          P.rhs k * 0 = P.B k l
      rw [hunit, mul_zero, sub_zero]; rfl

theorem isolationTransformWord_valid {d r : ℕ} (P : Rows d r) (bounded : Bool) :
    isolationTransformWord bounded (encodePackedRows ⟨d, r, P⟩) =
      encodePackedRows ⟨d + 4, r + 14, SLC.Isolation.transform P bounded⟩ := by
  unfold isolationTransformWord
  have hval : (!(isValidPackedRowsWord (encodePackedRows ⟨d, r, P⟩)).isEmpty) = true :=
    (isValidPackedRowsWord_iff_exists _).mpr ⟨d, r, P, rfl⟩
  rw [if_pos hval]
  unfold encodePackedRows
  dsimp only
  rw [fst3_pair3, snd3_pair3, thd3_pair3, ofFnUnaryWord_eq, ofFnUnaryWithWord_eq]
  have hzD : encodeList id (List.map (fun _ : Fin d => encodeInt 0) (List.finRange d)) =
      encodeList encodeInt (List.ofFn (0 : Vec d)) := by
    rw [encodeList_eq_encodeList_id (enc := encodeInt)]
    apply congrArg (encodeList id)
    apply List.ext_getElem <;> simp
  rw [hzD]
  have hhdr : isolationHeaderRowsWord bounded (encodeList encodeInt (List.ofFn (0 : Vec d))) =
      encodeList id (List.ofFn fun i : Fin 14 =>
        encodeRow (d + 4) ((SLC.Isolation.transform P bounded).A ⟨i.val, by omega⟩)
          ((SLC.Isolation.transform P bounded).B ⟨i.val, by omega⟩)
          ((SLC.Isolation.transform P bounded).rhs ⟨i.val, by omega⟩)) := by
    unfold isolationHeaderRowsWord
    dsimp only
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro i hi1 _
      have hi14 : i < 14 := by simpa using hi1
      simp only [List.getElem_ofFn, transform_A_lt14 P bounded i hi14,
        transform_B_lt14 P bounded i hi14, transform_rhs_lt14 P bounded i hi14]
      rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
      all_goals try (omega)
      · simp [encodeRowWord, encodeRow, isoVec4Word_eq]
      · simp [encodeRowWord, encodeRow, isoVec4Word_eq]
      · simp [encodeRowWord, encodeRow, isoVec4Word_eq]
      · simp [encodeRowWord, encodeRow, isoVec4Word_eq]
      · simp [encodeRowWord, encodeRow, isoVec4Word_eq]
      · simp [encodeRowWord, encodeRow, isoVec4Word_eq]
      · simp [encodeRowWord, encodeRow, isoVec4Word_eq]
      · simp [encodeRowWord, encodeRow, isoVec4Word_eq]
      · simp [encodeRowWord, encodeRow, isoVec4Word_eq]
      · simp [encodeRowWord, encodeRow, isoVec4Word_eq]
      · simp [encodeRowWord, encodeRow, isoVec4Word_eq]
      · simp [encodeRowWord, encodeRow, isoVec4Word_eq]
      · cases bounded <;> simp [encodeRowWord, encodeRow, isoVec4Word_eq]
      · cases bounded <;> simp [encodeRowWord, encodeRow, isoVec4Word_eq]
  have horig : encodeList id (List.map (fun k : Fin r =>
      isolationOrigRowWord (pair (encodeList (fun t => encodeRow d t.1 t.2.1 t.2.2)
        (List.ofFn fun i => (P.A i, P.B i, P.rhs i))) (unary k.val))) (List.finRange r)) =
      encodeList id (List.ofFn fun k : Fin r =>
        encodeRow (d + 4) ((SLC.Isolation.transform P bounded).A ⟨k.val + 14, by omega⟩)
          ((SLC.Isolation.transform P bounded).B ⟨k.val + 14, by omega⟩)
          ((SLC.Isolation.transform P bounded).rhs ⟨k.val + 14, by omega⟩)) := by
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro k hk1 _
      have hkr : k < r := by simpa using hk1
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn]
      unfold isolationOrigRowWord
      dsimp only
      rw [fst_pair, sndWord_pair,
        encodeList_eq_encodeList_id (enc := fun t : (Fin d → ℤ) × (Fin d → ℤ) × ℤ =>
          encodeRow d t.1 t.2.1 t.2.2),
        listGetWord_encodeList k _ (by simp [hkr]), List.getElem_map, List.getElem_ofFn]
      dsimp only [encodeRow]
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair, intNegWord_encodeInt]
      have hg := transform_ge14 P bounded ⟨k, hkr⟩
      rw [hg.1, hg.2.1, hg.2.2]
      unfold encodeRowWord encodeRow
      rw [list_ofFn_finCons, list_ofFn_finCons, list_ofFn_finCons, list_ofFn_finCons,
        list_ofFn_finCons, list_ofFn_finCons, list_ofFn_finCons, list_ofFn_finCons]
      rfl
  rw [hhdr, horig, listAppendWord_encodeList]
  have hdimU : true :: true :: true :: true :: unary d = unary (d + 4) := by
    unfold unary
    rw [show d + 4 = (((d + 1) + 1) + 1) + 1 by omega,
      List.replicate_succ, List.replicate_succ, List.replicate_succ, List.replicate_succ]
  have hcntU : unary 14 ++ unary r = unary (r + 14) := by
    rw [unary_add, Nat.add_comm]
  unfold encodePackedRowsWord
  rw [hdimU, hcntU]
  apply congrArg (pair (unary (d + 4)))
  apply congrArg (pair (unary (r + 14)))
  rw [encodeList_eq_encodeList_id (enc := fun t : (Fin (d + 4) → ℤ) × (Fin (d + 4) → ℤ) × ℤ =>
    encodeRow (d + 4) t.1 t.2.1 t.2.2)]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    have hir : i < r + 14 := by simp only [List.length_append, List.length_ofFn] at hi1; omega
    simp only [List.getElem_map, List.getElem_ofFn]
    by_cases hi14 : i < 14
    · rw [List.getElem_append_left (by simp [hi14]), List.getElem_ofFn]
    · have hge : 14 ≤ i := Nat.le_of_not_lt hi14
      have hk : i - 14 < r := by omega
      rw [List.getElem_append_right (by simp [hge])]
      simp only [List.length_ofFn, List.getElem_ofFn]
      have hfin : (⟨(⟨i - 14, hk⟩ : Fin r).val + 14, by omega⟩ : Fin (r + 14)) = ⟨i, hir⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin]

theorem isolationTransformWord_bad (bounded : Bool) (w : Word)
    (hbad : ¬ ∃ (d r : ℕ) (P : Rows d r), w = encodePackedRows ⟨d, r, P⟩) :
    isolationTransformWord bounded w = [] := by
  unfold isolationTransformWord
  have hf : (!(isValidPackedRowsWord w).isEmpty) = false :=
    Bool.eq_false_iff.mpr fun h => hbad ((isValidPackedRowsWord_iff_exists w).mp h)
  rw [if_neg (by simp [hf])]

theorem polyTime_isolationTransform (bounded : Bool) :
    _root_.Complexity.PolyTime (isolationTransformWord bounded) := by
  let kit := RegDSL.regDSL_kit
  have hwd := polyTime_fst3 kit kit.id
  have hwr := polyTime_snd3 kit kit.id
  have hwrows := polyTime_thd3 kit kit.id
  have hzD := polyTime_ofFnUnary kit (kit.const (encodeInt 0)) hwd
  have hhdr := polyTime_isolationHeaderRows kit bounded hzD
  have horig := polyTime_ofFnUnaryWith2 kit (polyTime_isolationOrigRow kit kit.id) hwr hwrows
  have hgood := polyTime_encodePackedRowsWord kit
    (kit.comp (kit.cons true) (kit.comp (kit.cons true)
      (kit.comp (kit.cons true) (kit.comp (kit.cons true) hwd))))
    (kit.append (kit.const (unary 14)) hwr)
    (polyTime_listAppend kit hhdr horig)
  exact tmpoly_congr (fun _ => rfl)
    (kit.ite (polyTime_isValidPackedRows kit kit.id) hgood (kit.const []))

/-- Exact `Computes Turing.turingCostModel` theorem for Proposition 43 (`isolationTransformWord`),
including the `Separations.prop43SizePoly` serialized output bit-size bound. -/
theorem computes_isolationTransform (bounded : Bool) :
    ∃ (p : Turing.turingCostModel.Program) (t : ℕ → ℕ),
      PolyTime t ∧
      Computes Turing.turingCostModel p (isolationTransformWord bounded) t ∧
      (∀ {d r : ℕ} (P : Rows d r),
        isolationTransformWord bounded (encodePackedRows ⟨d, r, P⟩) =
          encodePackedRows ⟨d + 4, r + 14, SLC.Isolation.transform P bounded⟩) ∧
      (∀ w : Word, (¬ ∃ (d r : ℕ) (P : Rows d r), w = encodePackedRows ⟨d, r, P⟩) →
        isolationTransformWord bounded w = []) ∧
      (∀ {d r : ℕ} (P : Rows d r),
        (isolationTransformWord bounded (encodePackedRows ⟨d, r, P⟩)).length ≤
          Separations.prop43SizePoly.eval (encodePackedRows ⟨d, r, P⟩).length) := by
  obtain ⟨p, t, ht, hcomp⟩ := Turing.computes_of_polyTime (polyTime_isolationTransform bounded)
  refine ⟨p, t, ht, hcomp, fun P => isolationTransformWord_valid P bounded,
    isolationTransformWord_bad bounded, fun P => ?_⟩
  rw [isolationTransformWord_valid P bounded]
  exact Separations.length_encodePackedRows_transform_le P bounded

/-! ### Building Blocks for Lemma 34 and Lemma 70 -/

/-- Validate an encoded `m × n` integer matrix matching `encodeFinMatrix encodeInt M`. -/
def isValidIntMatrixWord (wm wn wM : Word) : Word :=
  let okU := !(isValidUnaryWord wm).isEmpty && !(isValidUnaryWord wn).isEmpty
  let okList := !(isValidListWord (isValidListWord isValidIntWord) wM).isEmpty
  let okRows := listLengthUnaryWord wM == wm
  let rowChecks := ofFnUnaryWithWord
    (fun p => boolWord (listLengthUnaryWord (listGetWord (sndWord p) (fst (fst p))) == sndWord (fst p)))
    wm (pair wM wn)
  let allTrue := ofFnUnaryWord (fun _ => [true]) wm
  boolWord (okU && okList && okRows && (rowChecks == allTrue))

theorem isValidIntMatrixWord_iff (m n : ℕ) (wM : Word) :
    (!(isValidIntMatrixWord (unary m) (unary n) wM).isEmpty) = true ↔
      ∃ M : Matrix (Fin m) (Fin n) ℤ, wM = encodeFinMatrix encodeInt M := by
  unfold isValidIntMatrixWord
  rw [not_isEmpty_boolWord]
  have hu1 : (!(isValidUnaryWord (unary m)).isEmpty) = true := (isValidUnaryWord_eq_true_iff _).mpr (by simp)
  have hu2 : (!(isValidUnaryWord (unary n)).isEmpty) = true := (isValidUnaryWord_eq_true_iff _).mpr (by simp)
  constructor
  · intro h
    simp only [hu1, hu2, Bool.and_self, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨okL, okR⟩, hchk⟩
    obtain ⟨rows, hrows, hmem_rows⟩ := (isValidListWord_eq_true_iff (isValidListWord isValidIntWord) wM).mp okL
    rw [hrows, listLengthUnaryWord_encodeList] at okR
    have hrows_len : rows.length = m := by
      have := congrArg List.length okR
      simpa [length_unary] using this
    rw [hrows, ofFnUnaryWithWord_eq, ofFnUnaryWord_eq] at hchk
    have hdec_chk := congrArg (decodeList (some : Word → Option Word)) hchk
    have hid1 := decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)
    rw [hid1, hid1] at hdec_chk
    injection hdec_chk with hdec_chk
    have hall_len : ∀ i : Fin m, listLengthUnaryWord (rows[i.val]'(by omega)) = unary n := by
      intro i
      have hi_mem := congrArg (fun l : List Word => l[i.val]?) hdec_chk
      rw [List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem (by simp),
        List.getElem_finRange] at hi_mem
      simp only [Option.map_some, Option.some.injEq, Fin.coe_cast, fst_pair, sndWord_pair] at hi_mem
      rw [listGetWord_encodeList i.val rows (by omega)] at hi_mem
      by_cases heq : listLengthUnaryWord (rows[i.val]'(by omega)) = unary n
      · exact heq
      · exfalso
        have hfalse : (listLengthUnaryWord (rows[i.val]'(by omega)) == unary n) = false :=
          beq_eq_false_iff_ne.mpr heq
        rw [hfalse] at hi_mem
        cases hi_mem
    have hcell : ∀ (i : Fin m) (j : Fin n), ∃ z : ℤ,
        ∃ row_ws : List Word, ∃ hlen : row_ws.length = n,
          (rows[i.val]'(by omega)) = encodeList id row_ws ∧
          (row_ws[j.val]'(hlen ▸ j.isLt)) = encodeInt z := by
      intro i j
      have hri := hmem_rows _ (List.getElem_mem (show i.val < rows.length by omega))
      obtain ⟨rws, hrws, hrws_mem⟩ := (isValidListWord_eq_true_iff isValidIntWord _).mp hri
      have hlen_r := hall_len i
      rw [hrws, listLengthUnaryWord_encodeList] at hlen_r
      have hrws_len : rws.length = n := by
        have := congrArg List.length hlen_r
        simpa [length_unary] using this
      have hmj : (!(isValidIntWord (rws[j.val]'(by omega))).isEmpty) = true :=
        hrws_mem _ (List.getElem_mem (by omega))
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp ((isValidIntWord_eq_true_iff _).mp hmj)
      exact ⟨z, rws, hrws_len, hrws, (decodeInt_eq_some_iff _ z).mp hz⟩
    let M : Matrix (Fin m) (Fin n) ℤ := Matrix.of fun i j => Classical.choose (hcell i j)
    refine ⟨M, ?_⟩
    rw [hrows, encodeFinMatrix_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp [hrows_len]
    · intro i hi1 hi2
      have hi_m : i < m := by simpa [List.length_ofFn] using hi2
      simp only [List.getElem_ofFn]
      have hri := hmem_rows _ (List.getElem_mem (show i < rows.length by omega))
      obtain ⟨rws, hrws, _⟩ := (isValidListWord_eq_true_iff isValidIntWord _).mp hri
      have hlen_r := hall_len ⟨i, hi_m⟩
      rw [hrws, listLengthUnaryWord_encodeList] at hlen_r
      have hrws_len : rws.length = n := by
        have := congrArg List.length hlen_r
        simpa [length_unary] using this
      rw [hrws]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp [hrws_len]
      · intro j hj1 hj2
        have hj_n : j < n := by simpa [List.length_ofFn] using hj2
        simp only [List.getElem_ofFn]
        let fi : Fin m := ⟨i, hi_m⟩
        let fj : Fin n := ⟨j, hj_n⟩
        have hspec := Classical.choose_spec (hcell fi fj)
        rcases hspec with ⟨rws', _, hrws', hz'⟩
        have heq_rws : encodeList id rws' = encodeList id rws := hrws'.symm.trans hrws
        have hdec_eq := congrArg (decodeList (some : Word → Option Word)) heq_rws
        rw [hid1, hid1] at hdec_eq
        injection hdec_eq with hdec_eq
        subst hdec_eq
        exact hz'
  · rintro ⟨M, rfl⟩
    rw [encodeFinMatrix_eq_encodeList_id]
    have hmem : ∀ row ∈ List.ofFn (fun i : Fin m =>
        encodeList id (List.ofFn (fun j : Fin n => encodeInt (M i j)))),
        (!(isValidListWord isValidIntWord row).isEmpty) = true := by
      intro row hrow
      rw [List.mem_ofFn] at hrow
      obtain ⟨i, rfl⟩ := hrow
      rw [isValidListWord_eq_true_iff]
      refine ⟨_, rfl, ?_⟩
      intro e he
      rw [List.mem_ofFn] at he
      obtain ⟨j, rfl⟩ := he
      exact (isValidIntWord_eq_true_iff _).mpr (by simp)
    have okL : (!(isValidListWord (isValidListWord isValidIntWord)
        (encodeList id (List.ofFn (fun i : Fin m =>
          encodeList id (List.ofFn (fun j : Fin n => encodeInt (M i j))))))).isEmpty) = true :=
      (isValidListWord_eq_true_iff _ _).mpr ⟨_, rfl, hmem⟩
    have okR : listLengthUnaryWord (encodeList id (List.ofFn (fun i : Fin m =>
        encodeList id (List.ofFn (fun j : Fin n => encodeInt (M i j)))))) = unary m := by
      rw [listLengthUnaryWord_encodeList, List.length_ofFn]
    have hchk : ofFnUnaryWithWord
        (fun p => boolWord (listLengthUnaryWord (listGetWord (sndWord p) (fst (fst p))) == sndWord (fst p)))
        (unary m) (pair (encodeList id (List.ofFn (fun i : Fin m =>
          encodeList id (List.ofFn (fun j : Fin n => encodeInt (M i j)))))) (unary n)) =
        ofFnUnaryWord (fun _ => [true]) (unary m) := by
      rw [ofFnUnaryWithWord_eq, ofFnUnaryWord_eq]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, fst_pair, sndWord_pair]
        have hi_m : i < m := by simpa [List.length_map, List.length_finRange] using hi1
        rw [listGetWord_encodeList i (List.ofFn (fun i : Fin m =>
          encodeList id (List.ofFn (fun j : Fin n => encodeInt (M i j))))) (by simp; exact hi_m)]
        simp only [List.getElem_ofFn, listLengthUnaryWord_encodeList, List.length_ofFn, beq_self_eq_true,
          boolWord_true]
    simp [hu1, hu2, okL, okR, hchk]

theorem polyTime_isValidIntMatrix (kit : PolyTimeKit) {fm fn fM : Word → Word}
    (hm : TMPolyTime fm) (hn : TMPolyTime fn) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => isValidIntMatrixWord (fm x) (fn x) (fM x)) := by
  have hu1 := polyTime_isValidUnary kit hm
  have hu2 := polyTime_isValidUnary kit hn
  have hint := polyTime_isValidInt kit kit.id
  have hrow := polyTime_isValidList kit hint kit.id
  have hokList := polyTime_isValidList kit hrow hM
  have hokRows := kit.wordEq (polyTime_listLengthUnary kit hM) hm
  have hcell : TMPolyTime (fun p =>
      boolWord (listLengthUnaryWord (listGetWord (sndWord p) (fst (fst p))) == sndWord (fst p))) :=
    kit.wordEq
      (polyTime_listLengthUnary kit
        (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst)))
      (kit.comp kit.snd kit.fst)
  have hrowChks := polyTime_ofFnUnaryWith2 kit hcell hm (kit.pair_fun hM hn)
  have hallTrue := polyTime_ofFnUnary kit (kit.const [true]) hm
  have heqChks := kit.wordEq hrowChks hallTrue
  refine tmpoly_congr (fun x => ?_)
    (polyTime_and kit (polyTime_and kit (polyTime_and kit hu1 hu2) hokList) (polyTime_and kit hokRows heqChks))
  unfold isValidIntMatrixWord
  dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  set b1 := (isValidUnaryWord (fm x)).isEmpty
  set b2 := (isValidUnaryWord (fn x)).isEmpty
  set b3 := (isValidListWord (isValidListWord isValidIntWord) (fM x)).isEmpty
  set b4 := (listLengthUnaryWord (fM x) == fm x)
  set b5 := (ofFnUnaryWithWord
    (fun p => boolWord (listLengthUnaryWord (listGetWord (sndWord p) (fst (fst p))) == sndWord (fst p)))
    (fm x) (pair (fM x) (fn x)) == ofFnUnaryWord (fun _ => [true]) (fm x))
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

/-- Cast an encoded integer matrix `encodeFinMatrix encodeInt A` to `encodeFinMatrix encodeRat (A.map Int.cast)`. -/
def intMatToRatMatWord (wM : Word) : Word :=
  listMapWord (listMapWord (fun wz => pair wz [true])) wM

theorem intMatToRatMatWord_encode {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) :
    intMatToRatMatWord (encodeFinMatrix encodeInt A) =
      encodeFinMatrix encodeRat (A.map (Int.cast : ℤ → ℚ)) := by
  unfold intMatToRatMatWord
  rw [encodeFinMatrix_eq_encodeList_id, encodeFinMatrix_eq_encodeList_id, listMapWord_encodeList,
    List.map_ofFn]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_map, List.getElem_ofFn, List.length_map, List.length_ofFn,
      Fin.coe_cast, Function.comp_apply]
    rw [listMapWord_encodeList, List.map_ofFn]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro j hj _
      simp [encodeRat, encodeNat, natToBits]

theorem polyTime_intMatToRatMat (kit : PolyTimeKit) {fM : Word → Word} (hM : TMPolyTime fM) :
    TMPolyTime (fun x => intMatToRatMatWord (fM x)) :=
  polyTime_listMap kit (polyTime_listMap kit (kit.pair_fun kit.id (kit.const [true])) kit.id) hM

/-- Unary subtraction `unary (a - b)` via bounded binary-to-unary conversion. -/
def unarySubWord (wa wb : Word) : Word :=
  natToUnaryBoundedWord wa (natSubWord (unaryToEncodeNatWord wa) (unaryToEncodeNatWord wb))

theorem unarySubWord_unary (a b : ℕ) : unarySubWord (unary a) (unary b) = unary (a - b) := by
  unfold unarySubWord
  rw [unaryToEncodeNatWord_unary, unaryToEncodeNatWord_unary, natSubWord_encodeNat]
  exact natToUnaryBoundedWord_eq a (a - b) (Nat.sub_le a b)

theorem polyTime_unarySub (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => unarySubWord (fa x) (fb x)) :=
  polyTime_natToUnaryBounded kit ha
    (polyTime_natSub kit (polyTime_unaryToEncodeNat kit ha) (polyTime_unaryToEncodeNat kit hb))

/-- Search `encodeList id xs` for word `wu`, returning `true :: unary idx` at its first occurrence or `[]`. -/
def listFindIdxWord (wu wlist : Word) : Word :=
  listFirstNonEmptyWord (fun _ => [true])
    (fun x => ofFnUnaryWithWord
      (fun q => if listGetWord (sndWord q) (sndWord (fst q)) == fst (fst q)
                then true :: sndWord q else [])
      (listLengthUnaryWord (sndWord x)) x)
    (pair wu wlist)

theorem listFindIdxWord_encodeList (wu : Word) (xs : List Word) :
    listFindIdxWord wu (encodeList id xs) =
      match xs.findIdx? (fun e => e == wu) with
      | some idx => true :: unary idx
      | none => [] := by
  unfold listFindIdxWord
  have hlist : (fun x => ofFnUnaryWithWord
      (fun q => if listGetWord (sndWord q) (sndWord (fst q)) == fst (fst q)
                then true :: sndWord q else [])
      (listLengthUnaryWord (sndWord x)) x) (pair wu (encodeList id xs)) =
      encodeList id ((List.finRange xs.length).map (fun i : Fin xs.length =>
        if xs[i.val] == wu then true :: unary i.val else [])) := by
    dsimp only
    rw [sndWord_pair, listLengthUnaryWord_encodeList, ofFnUnaryWithWord_eq]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro i _
    rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, listGetWord_encodeList i.val xs i.isLt]
  have hfirst := listFirstNonEmptyWord_encodeList (fun _ => [true])
    (fun x => ofFnUnaryWithWord
      (fun q => if listGetWord (sndWord q) (sndWord (fst q)) == fst (fst q)
                then true :: sndWord q else [])
      (listLengthUnaryWord (sndWord x)) x)
    (pair wu (encodeList id xs)) _ hlist (fun _ _ => rfl)
  rw [hfirst, List.find?_map]
  have hcomp : ((fun e : Word => !e.isEmpty) ∘ fun i : Fin xs.length =>
      if xs[i.val] == wu then true :: unary i.val else []) =
      (fun i : Fin xs.length => xs[i.val] == wu) := by
    ext i
    cases h : (xs[i.val] == wu)
    · simp [h, ne_of_beq_false h]
    · simp [h, beq_iff_eq.mp h]
  rw [hcomp]
  have hfind_iff : ∀ ys : List Word,
      ((List.finRange ys.length).find? (fun i : Fin ys.length => ys[i.val] == wu)).map Fin.val =
        ys.findIdx? (fun e => e == wu) := by
    intro ys
    induction ys with
    | nil => simp
    | cons y ys ih =>
      simp only [List.length_cons, List.finRange_succ, List.find?_cons, List.findIdx?_cons,
        Fin.val_zero, List.getElem_cons_zero]
      cases hy : (y == wu)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.find?_map, Function.comp_def,
          Fin.val_succ, List.getElem_cons_succ, Option.map_map]
        rw [← ih]
        cases hres : (List.finRange ys.length).find? (fun i : Fin ys.length => ys[i.val] == wu) <;> rfl
      · simp
  have heq := hfind_iff xs
  cases h1 : (List.finRange xs.length).find? (fun i : Fin xs.length => xs[i.val] == wu) with
  | none =>
    rw [h1] at heq; simp at heq; rw [← heq]; rfl
  | some i =>
    rw [h1] at heq; simp only [Option.map_some] at heq; rw [← heq]
    have hi : (xs[i.val] == wu) = true :=
      List.find?_some (p := fun k : Fin xs.length => xs[k.val] == wu) h1
    simp [beq_iff_eq.mp hi]

theorem polyTime_listFindIdx (kit : PolyTimeKit) {fu fl : Word → Word}
    (hu : TMPolyTime fu) (hl : TMPolyTime fl) :
    TMPolyTime (fun x => listFindIdxWord (fu x) (fl x)) := by
  have hcell : TMPolyTime (fun q =>
      if listGetWord (sndWord q) (sndWord (fst q)) == fst (fst q) then true :: sndWord q else []) :=
    tmpoly_congr (fun q => by simp only [not_isEmpty_ite_bool])
      (kit.ite
        (kit.wordEq (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
          (kit.comp kit.fst kit.fst))
        (kit.comp (kit.cons true) kit.snd)
        (kit.const []))
  have hlist := polyTime_ofFnUnaryWith kit hcell (polyTime_listLengthUnary kit kit.snd)
  exact kit.comp (polyTime_listFirstNonEmpty kit (kit.const [true]) hlist) (kit.pair_fun hu hl)

theorem length_encodeNat_mul_le (a b : ℕ) :
    (encodeNat (a * b)).length ≤ (encodeNat a).length + (encodeNat b).length := by
  by_cases ha : a = 0
  · subst ha; simp [length_encodeNat]
  · by_cases hb : b = 0
    · subst hb; simp [length_encodeNat]
    · have hab_pos : 0 < a * b := Nat.mul_pos (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb)
      have ha_lt : a < 2 ^ (encodeNat a).length := lt_two_pow_length_encodeNat a
      have hb_lt : b < 2 ^ (encodeNat b).length := lt_two_pow_length_encodeNat b
      have hab_lt : a * b < 2 ^ ((encodeNat a).length + (encodeNat b).length) := by
        rw [Nat.pow_add]
        exact Nat.mul_lt_mul_of_lt_of_le ha_lt hb_lt.le (Nat.pow_pos (by decide))
      have hlog : (a * b).log2 < (encodeNat a).length + (encodeNat b).length :=
        log2_lt_of_lt_two_pow hab_pos hab_lt
      rw [length_encodeNat]
      omega

private theorem length_encodeList_ge_sum (xs : List Word) :
    (xs.map List.length).sum ≤ (encodeList id xs).length := by
  induction xs with
  | nil => simp [encodeList]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, encodeList_cons, id_eq, length_pair]
    omega

/-- Map a function `f (pair env elem)` across every element of an encoded list `w`. -/
def listMapWithWord (f : Word → Word) (env w : Word) : Word :=
  ofFnUnaryWithWord
    (fun q => f (pair (fst (fst q)) (listGetWord (sndWord q) (sndWord (fst q)))))
    (listLengthUnaryWord w) (pair env w)

theorem listMapWithWord_encodeList (f : Word → Word) (env : Word) (xs : List Word) :
    listMapWithWord f env (encodeList id xs) = encodeList id (xs.map (fun e => f (pair env e))) := by
  unfold listMapWithWord
  rw [listLengthUnaryWord_encodeList, ofFnUnaryWithWord_eq]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi_xs : i < xs.length := by simpa using hi
    simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, fst_pair, sndWord_pair]
    rw [listGetWord_encodeList i xs hi_xs]

theorem polyTime_listMapWith (kit : PolyTimeKit) {f fenv fw : Word → Word}
    (hf : TMPolyTime f) (henv : TMPolyTime fenv) (hw : TMPolyTime fw) :
    TMPolyTime (fun x => listMapWithWord f (fenv x) (fw x)) := by
  have hcell : TMPolyTime (fun q =>
      f (pair (fst (fst q)) (listGetWord (sndWord q) (sndWord (fst q))))) :=
    kit.comp hf (kit.pair_fun (kit.comp kit.fst kit.fst)
      (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
  exact polyTime_ofFnUnaryWith2 kit hcell (polyTime_listLengthUnary kit hw) (kit.pair_fun henv hw)

/-- Unary-exponent binary power `encodeNat (a ^ k)` from `wa = encodeNat a` and `wkU = unary k`. -/
def natPowUnaryWord (wa wkU : Word) : Word :=
  sndWord ((fun s => pair (fst s) (natMulWord (sndWord s) (fst s)))^[wkU.length] (pair wa (encodeNat 1)))

theorem natPowUnaryWord_encodeNat (a k : ℕ) :
    natPowUnaryWord (encodeNat a) (unary k) = encodeNat (a ^ k) := by
  unfold natPowUnaryWord
  rw [length_unary]
  suffices h : ∀ t,
      ((fun s => pair (fst s) (natMulWord (sndWord s) (fst s)))^[t])
        (pair (encodeNat a) (encodeNat 1)) =
        pair (encodeNat a) (encodeNat (a ^ t)) by
    rw [h k, sndWord_pair]
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih, fst_pair, sndWord_pair, natMulWord_encodeNat, pow_succ]

theorem polyTime_natPowUnary (kit : PolyTimeKit) {fa fk : Word → Word}
    (ha : TMPolyTime fa) (hk : TMPolyTime fk) :
    TMPolyTime (fun x => natPowUnaryWord (fa x) (fk x)) := by
  let step : Word → Word := fun s => pair (fst s) (natMulWord (sndWord s) (fst s))
  have hstep : TMPolyTime step :=
    kit.pair_fun kit.fst (polyTime_natMul kit kit.snd kit.fst)
  obtain ⟨ca, ka, hba⟩ := tmpoly_length_bound ha
  obtain ⟨ck, kk, hbk⟩ := tmpoly_length_bound hk
  have hpow_le : ∀ (w : Word) (t : ℕ),
      ∃ p, (step^[t]) (pair w (encodeNat 1)) = pair w p ∧
        1 ≤ p.length ∧ p.length ≤ (t + 1) * (w.length + 1) := by
    intro w t
    induction t with
    | zero =>
      refine ⟨encodeNat 1, rfl, ?_, ?_⟩ <;> simp [encodeNat, natToBits]
    | succ t ih =>
      obtain ⟨p, hp, hp1, hlen⟩ := ih
      rw [Function.iterate_succ_apply', hp]
      dsimp only [step]
      rw [fst_pair, sndWord_pair, natMulWord_eq]
      refine ⟨encodeNat (bitsToNat p * bitsToNat w), rfl, ?_, ?_⟩
      · rw [length_encodeNat]; omega
      · have hm := length_encodeNat_mul_le (bitsToNat p) (bitsToNat w)
        have hp_le : (encodeNat (bitsToNat p)).length ≤ p.length := by
          rw [← canonBitsWord_eq_encodeNat]
          exact (length_canonBitsWord_le p).trans (by omega)
        have hw_le : (encodeNat (bitsToNat w)).length ≤ w.length + 1 := by
          rw [← canonBitsWord_eq_encodeNat]
          exact (length_canonBitsWord_le w).trans (by omega)
        have hmul : (encodeNat (bitsToNat p * bitsToNat w)).length ≤ p.length + (w.length + 1) :=
          hm.trans (Nat.add_le_add hp_le hw_le)
        calc (encodeNat (bitsToNat p * bitsToNat w)).length ≤ p.length + (w.length + 1) := hmul
          _ ≤ (t + 1) * (w.length + 1) + (w.length + 1) := by omega
          _ = (t + 1 + 1) * (w.length + 1) := by ring
  have hbound : TMPolyBound (fun m =>
      2 * _root_.Complexity.powerBound ca ka m +
      2 * ((_root_.Complexity.powerBound ck kk m + 1) * (_root_.Complexity.powerBound ca ka m + 1)) + 2) :=
    polyBound_addConst
      (polyBound_add (polyBound_constMul 2 (polyBound_power ca ka))
        (polyBound_constMul 2
          (polyBound_mul (polyBound_addConst (polyBound_power ck kk) 1)
            (polyBound_addConst (polyBound_power ca ka) 1)))) 2
  have hloop : TMPolyTime (fun x => (step^[(fk x).length]) (pair (fa x) (encodeNat 1))) := by
    refine kit.boundedLoop (kit.pair_fun ha (kit.const (encodeNat 1))) hstep
      (kit.comp kit.unaryLen hk) hbound ?_
    intro x i hi
    obtain ⟨p, hp, _, hlen⟩ := hpow_le (fa x) i
    rw [hp, length_pair]
    have hax := hba x
    have hkx := hbk x
    have hprod : (i + 1) * ((fa x).length + 1) ≤
        (_root_.Complexity.powerBound ck kk x.length + 1) *
        (_root_.Complexity.powerBound ca ka x.length + 1) :=
      Nat.mul_le_mul (Nat.add_le_add_right (hi.trans hkx) 1) (Nat.add_le_add_right hax 1)
    omega
  exact kit.comp kit.snd hloop

/-- GCD of a list of natural numbers `encodeList encodeNat xs`. -/
def natListGcdWord (wlist : Word) : Word :=
  listFoldlGuarded isValidNatWord (fun _ => encodeNat 0)
    (fun p => natGcdWord (fst p) (sndWord p)) id wlist

theorem natListGcdWord_encodeList (xs : List ℕ) :
    natListGcdWord (encodeList encodeNat xs) = encodeNat (xs.foldl Nat.gcd 0) := by
  unfold natListGcdWord
  rw [encodeList_eq_encodeList_id, listFoldlGuarded_encodeList isValidNatWord _ _ id _ _ rfl]
  · simp only [fst_pair, sndWord_pair]
    suffices h : ∀ (acc : ℕ) (ys : List ℕ),
        (ys.map encodeNat).foldl (fun a e => natGcdWord a e) (encodeNat acc) =
          encodeNat (ys.foldl Nat.gcd acc) from h 0 xs
    intro acc ys
    induction ys generalizing acc with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons, List.foldl_cons, natGcdWord_encodeNat]
      exact ih (Nat.gcd acc y)
  · intro e he
    rw [List.mem_map] at he
    obtain ⟨a, _, rfl⟩ := he
    exact (isValidNatWord_eq_true_iff _).mpr (by simp)

theorem polyTime_natListGcd (kit : PolyTimeKit) {fl : Word → Word} (hl : TMPolyTime fl) :
    TMPolyTime (fun x => natListGcdWord (fl x)) := by
  obtain ⟨cl, kl, hbl⟩ := tmpoly_length_bound hl
  have hinner : TMPolyTime (fun x => natListGcdWord (id x)) := by
    refine polyTime_listFoldlGuarded kit (polyTime_isValidNat kit kit.id) (kit.const (encodeNat 0))
      (polyTime_natGcd kit kit.fst kit.snd) kit.id (polyBound_addConst polyBound_id 1) ?_
    intro x xs hxs hval k hk
    have hmem_nat : ∀ e ∈ xs.take k, ∃ a : ℕ, e = encodeNat a ∧ e.length ≤ x.length := by
      intro e he
      have he' := List.mem_of_mem_take he
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((isValidNatWord_eq_true_iff e).mp (hval e he'))
      have hea := (decodeNat_eq_some_iff e a).mp ha
      have hlen : e.length ≤ x.length := by
        change e.length ≤ (id x).length
        rw [hxs]
        exact mem_length_le_encodeList (enc := id) he'
      exact ⟨a, hea, hlen⟩
    have hgen : ∀ (acc : ℕ) (ys : List Word),
        (encodeNat acc).length ≤ x.length + 1 →
        (∀ e ∈ ys, ∃ a : ℕ, e = encodeNat a ∧ e.length ≤ x.length) →
        (ys.foldl (fun a e => natGcdWord a e) (encodeNat acc)).length ≤
          x.length + 1 := by
      intro acc ys hacc hys
      induction ys generalizing acc with
      | nil => exact hacc
      | cons y ys ih =>
        obtain ⟨a, rfl, hylen⟩ := hys y List.mem_cons_self
        simp only [List.foldl_cons, natGcdWord_encodeNat]
        refine ih (Nat.gcd acc a) ?_ (fun e he => hys e (List.mem_cons_of_mem _ he))
        by_cases ha0 : a = 0
        · subst ha0; simp only [Nat.gcd_zero_right]; exact hacc
        · have hle : Nat.gcd acc a ≤ a := Nat.gcd_le_right acc (Nat.pos_of_ne_zero ha0)
          by_cases hg0 : Nat.gcd acc a = 0
          · rw [hg0, length_encodeNat, Nat.log2_zero]; rw [length_encodeNat] at hacc; omega
          · have hlog := log2_lt_of_lt_two_pow (Nat.pos_of_ne_zero hg0)
              (hle.trans_lt (lt_two_pow_length_encodeNat a))
            rw [length_encodeNat] at hacc ⊢
            have : (Nat.gcd acc a).log2 ≤ x.length := by omega
            exact Nat.add_le_add_right this 1
    have hstep_eq : (fun a e => natGcdWord (fst (pair a e)) (sndWord (pair a e))) =
        (fun a e => natGcdWord a e) := by
      funext a e; rw [fst_pair, sndWord_pair]
    rw [hstep_eq]
    exact hgen 0 (xs.take k) (by simp [encodeNat, natToBits]) hmem_nat
  exact kit.comp hinner hl

/-- Product of all nonzero entries of `encodeList encodeNat xs` (returns `encodeNat 1` if all zero/empty). -/
def natListProdPosWord (wlist : Word) : Word :=
  listFoldlGuarded isValidNatWord (fun _ => encodeNat 1)
    (fun p => if natEqWord (sndWord p) [false] == [true] then fst p
              else natMulWord (fst p) (sndWord p))
    id wlist

theorem natListProdPosWord_encodeList (xs : List ℕ) :
    ∃ D : ℕ, 0 < D ∧ natListProdPosWord (encodeList encodeNat xs) = encodeNat D ∧
      ∀ a ∈ xs, a ≠ 0 → a ∣ D := by
  have hfold_spec : ∀ (acc : ℕ) (ys : List ℕ), 0 < acc →
      ∃ D : ℕ, 0 < D ∧
        (ys.map encodeNat).foldl (fun a e =>
          if natEqWord e [false] == [true] then a else natMulWord a e) (encodeNat acc) =
          encodeNat D ∧
        acc ∣ D ∧ ∀ a ∈ ys, a ≠ 0 → a ∣ D := by
    intro acc ys hacc
    induction ys generalizing acc with
    | nil =>
      exact ⟨acc, hacc, rfl, dvd_rfl, fun _ h => by simp at h⟩
    | cons y ys ih =>
      simp only [List.map_cons, List.foldl_cons]
      have hy0 : [false] = encodeNat 0 := rfl
      rw [hy0, natEqWord_encodeNat]
      by_cases hy : y = 0
      · subst hy
        simp only [decide_true, boolWord_true, beq_self_eq_true, ↓reduceIte]
        obtain ⟨D, hD_pos, hD_eq, hacc_dvd, hys_dvd⟩ := ih acc hacc
        refine ⟨D, hD_pos, hD_eq, hacc_dvd, fun a ha ha_nz => ?_⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact absurd rfl ha_nz
        · exact hys_dvd a ha' ha_nz
      · have hne : (boolWord (decide (y = 0)) == [true]) = false := by
          simp [boolWord, decide_eq_false hy]
        rw [if_neg (by simp [hne]), natMulWord_encodeNat]
        obtain ⟨D, hD_pos, hD_eq, hmul_dvd, hys_dvd⟩ :=
          ih (acc * y) (Nat.mul_pos hacc (Nat.pos_of_ne_zero hy))
        refine ⟨D, hD_pos, hD_eq, dvd_trans (dvd_mul_right acc y) hmul_dvd, fun a ha ha_nz => ?_⟩
        rcases List.mem_cons.mp ha with h_eq | ha'
        · subst h_eq; exact dvd_trans (dvd_mul_left a acc) hmul_dvd
        · exact hys_dvd a ha' ha_nz
  obtain ⟨D, hD_pos, hD_eq, _, hxs_dvd⟩ := hfold_spec 1 xs Nat.one_pos
  refine ⟨D, hD_pos, ?_, hxs_dvd⟩
  unfold natListProdPosWord
  rw [encodeList_eq_encodeList_id, listFoldlGuarded_encodeList isValidNatWord _ _ id _ _ rfl]
  · simpa only [fst_pair, sndWord_pair] using hD_eq
  · intro e he
    rw [List.mem_map] at he
    obtain ⟨a, _, rfl⟩ := he
    exact (isValidNatWord_eq_true_iff _).mpr (by simp)

theorem polyTime_natListProdPos (kit : PolyTimeKit) {fl : Word → Word} (hl : TMPolyTime fl) :
    TMPolyTime (fun x => natListProdPosWord (fl x)) := by
  have hstep : TMPolyTime (fun p =>
      if natEqWord (sndWord p) [false] == [true] then fst p else natMulWord (fst p) (sndWord p)) :=
    tmpoly_congr (fun p => by simp only [not_isEmpty_ite_bool])
      (kit.ite (kit.wordEq (polyTime_natEq kit kit.snd (kit.const [false])) (kit.const [true]))
        kit.fst (polyTime_natMul kit kit.fst kit.snd))
  have hinner : TMPolyTime (fun x => natListProdPosWord (id x)) := by
    refine polyTime_listFoldlGuarded kit (polyTime_isValidNat kit kit.id) (kit.const (encodeNat 1))
      hstep kit.id (polyBound_addConst polyBound_id 1) ?_
    intro x xs hxs hval k hk
    have hsum_le : ((xs.take k).map List.length).sum ≤ x.length := by
      have htake : ((xs.take k).map List.length).sum ≤ (xs.map List.length).sum := by
        have hsp := List.take_append_drop k xs
        have hm := congrArg (fun l : List Word => (l.map List.length).sum) hsp
        simp only [List.map_append, List.sum_append] at hm
        omega
      exact htake.trans (by change (xs.map List.length).sum ≤ (id x).length; rw [hxs]; exact length_encodeList_ge_sum xs)
    have hmem_nat : ∀ e ∈ xs.take k, ∃ a : ℕ, e = encodeNat a := by
      intro e he
      obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp
        ((isValidNatWord_eq_true_iff e).mp (hval e (List.mem_of_mem_take he)))
      exact ⟨a, (decodeNat_eq_some_iff e a).mp ha⟩
    have hgen : ∀ (acc : ℕ) (ys : List Word),
        (∀ e ∈ ys, ∃ a : ℕ, e = encodeNat a) →
        ∃ res : ℕ,
          ys.foldl (fun a e =>
            if natEqWord e [false] == [true] then a else natMulWord a e) (encodeNat acc) = encodeNat res ∧
          (encodeNat res).length ≤ (encodeNat acc).length + (ys.map List.length).sum := by
      intro acc ys hys
      induction ys generalizing acc with
      | nil => exact ⟨acc, rfl, by simp⟩
      | cons y ys ih =>
        obtain ⟨a, rfl⟩ := hys y List.mem_cons_self
        simp only [List.foldl_cons, List.map_cons, List.sum_cons]
        have hy0 : [false] = encodeNat 0 := rfl
        rw [hy0, natEqWord_encodeNat]
        by_cases ha : a = 0
        · subst ha
          simp only [decide_true, boolWord_true, beq_self_eq_true, ↓reduceIte]
          obtain ⟨res, hres, hlen⟩ := ih acc (fun e he => hys e (List.mem_cons_of_mem _ he))
          exact ⟨res, hres, hlen.trans (by omega)⟩
        · have hne : (boolWord (decide (a = 0)) == [true]) = false := by
            simp [boolWord, decide_eq_false ha]
          rw [if_neg (by simp [hne]), natMulWord_encodeNat]
          obtain ⟨res, hres, hlen⟩ := ih (acc * a) (fun e he => hys e (List.mem_cons_of_mem _ he))
          refine ⟨res, hres, hlen.trans ?_⟩
          have hm := length_encodeNat_mul_le acc a
          omega
    have hstep_eq : (fun a e =>
        if natEqWord (sndWord (pair a e)) [false] == [true] then fst (pair a e)
        else natMulWord (fst (pair a e)) (sndWord (pair a e))) =
        (fun a e => if natEqWord e [false] == [true] then a else natMulWord a e) := by
      funext a e; rw [fst_pair, sndWord_pair]
    rw [hstep_eq]
    obtain ⟨res, hres, hlen⟩ := hgen 1 (xs.take k) hmem_nat
    rw [hres]
    have h1 : (encodeNat 1).length = 1 := rfl
    omega
  exact kit.comp hinner hl

private theorem intOfNatWord_encodeNat (n : ℕ) :
    intOfNatWord (encodeNat n) = encodeInt (n : ℤ) := by
  have hval := (isValidNatWord_eq_true_iff (encodeNat n)).mpr (by simp)
  unfold isValidNatWord at hval
  have hcan : canonBitsWord (encodeNat n) = encodeNat n := by
    cases hb : (encodeNat n == canonBitsWord (encodeNat n))
    · simp [boolWord, hb] at hval
    · exact (beq_iff_eq.mp hb).symm
  show false :: canonBitsWord (encodeNat n) = encodeInt (n : ℤ)
  rw [hcan]
  simp only [encodeInt, Int.natAbs_natCast, show ¬((n : ℤ) < 0) by omega, ↓reduceIte, decide_false]
  rfl

/-- Evaluate `encodeRatPoly deg p` at `(k : ℚ)` given `wkU = unary k`. -/
def ratPolyEvalAtNatWord (wkU wp : Word) : Word :=
  let pows := ofFnUnaryWithWord
    (fun q => pair (intOfNatWord (natPowUnaryWord (unaryToEncodeNatWord (fst q)) (sndWord q))) [true])
    (listLengthUnaryWord wp) wkU
  ratDotWord wp pows

theorem ratPolyEvalAtNatWord_encodeRatPoly (deg : ℕ) (p : Polynomial ℚ)
    (hp : p.natDegree ≤ deg) (k : ℕ) :
    ratPolyEvalAtNatWord (unary k) (encodeRatPoly deg p) = encodeRat (p.eval (k : ℚ)) := by
  unfold ratPolyEvalAtNatWord encodeRatPoly
  rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, List.length_ofFn,
    ofFnUnaryWithWord_eq]
  have h1 : encodeList id ((List.ofFn (fun j : Fin (deg + 1) => p.coeff j.val)).map encodeRat) =
      encodeFinVec encodeRat (fun j : Fin (deg + 1) => p.coeff j.val) := by
    rw [encodeFinVec_eq_encodeList_id, List.map_ofFn]
    rfl
  have h2 : encodeList id ((List.finRange (deg + 1)).map (fun q : Fin (deg + 1) =>
      pair (intOfNatWord (natPowUnaryWord (unaryToEncodeNatWord (fst (pair (unary k) (unary q.val))))
        (sndWord (pair (unary k) (unary q.val))))) [true])) =
      encodeFinVec encodeRat (fun j : Fin (deg + 1) => (k : ℚ) ^ j.val) := by
    rw [encodeFinVec_eq_encodeList_id, List.ofFn_eq_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro j _
    rw [fst_pair, sndWord_pair, unaryToEncodeNatWord_unary, natPowUnaryWord_encodeNat,
      intOfNatWord_encodeNat]
    have hpow : encodeRat ((k : ℚ) ^ j.val) = pair (encodeInt (k ^ j.val : ℤ)) [true] := by
      have hcast : ((k : ℚ) ^ j.val) = (((k ^ j.val : ℕ) : ℤ) : ℚ) := by push_cast; rfl
      rw [hcast, encodeRat, Rat.num_intCast, Rat.den_intCast]
      rfl
    exact hpow.symm
  rw [h1, h2, ratDotWord_encodeFinVec]
  apply congrArg encodeRat
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), ← Fin.sum_univ_eq_sum_range]

theorem polyTime_ratPolyEvalAtNat (kit : PolyTimeKit) {fk fp : Word → Word}
    (hk : TMPolyTime fk) (hp : TMPolyTime fp) :
    TMPolyTime (fun x => ratPolyEvalAtNatWord (fk x) (fp x)) := by
  have hcell : TMPolyTime (fun q =>
      pair (intOfNatWord (natPowUnaryWord (unaryToEncodeNatWord (fst q)) (sndWord q))) [true]) :=
    kit.pair_fun
      (polyTime_intOfNat kit
        (polyTime_natPowUnary kit (polyTime_unaryToEncodeNat kit kit.fst) kit.snd))
      (kit.const [true])
  have hpows := polyTime_ofFnUnaryWith2 kit hcell (polyTime_listLengthUnary kit hp) hk
  exact polyTime_ratDot kit hp hpows

/-- Pointwise addition of two `encodeRatPoly deg` polynomials (of matching degree list length). -/
def ratPolyAddWord (wp wq : Word) : Word :=
  ofFnUnaryWithWord
    (fun r => ratAddWord (listGetWord (sndWord r) (fst (fst r)))
      (listGetWord (sndWord r) (sndWord (fst r))))
    (listLengthUnaryWord wp) (pair wp wq)

theorem ratPolyAddWord_encodeRatPoly (deg : ℕ) (p q : Polynomial ℚ) :
    ratPolyAddWord (encodeRatPoly deg p) (encodeRatPoly deg q) = encodeRatPoly deg (p + q) := by
  unfold ratPolyAddWord encodeRatPoly
  have hp_len : listLengthUnaryWord (encodeList encodeRat (List.ofFn fun k : Fin (deg + 1) => p.coeff k.val)) =
      unary (deg + 1) := by
    rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, List.length_ofFn]
  rw [hp_len, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeList_eq_encodeList_id]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi : i < deg + 1 := by simpa [List.length_ofFn] using hi2
    simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn,
      fst_pair, sndWord_pair]
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList i _ (by rw [List.length_map, List.length_ofFn]; exact hi),
      encodeList_eq_encodeList_id, listGetWord_encodeList i _ (by rw [List.length_map, List.length_ofFn]; exact hi)]
    simp only [List.getElem_map, List.getElem_ofFn, ratAddWord_encodeRat, Polynomial.coeff_add]

theorem polyTime_ratPolyAdd (kit : PolyTimeKit) {fp fq : Word → Word}
    (hp : TMPolyTime fp) (hq : TMPolyTime fq) :
    TMPolyTime (fun x => ratPolyAddWord (fp x) (fq x)) := by
  have hcell : TMPolyTime (fun r =>
      ratAddWord (listGetWord (sndWord r) (fst (fst r)))
        (listGetWord (sndWord r) (sndWord (fst r)))) :=
    polyTime_ratAdd kit
      (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst))
      (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
  exact polyTime_ofFnUnaryWith2 kit hcell (polyTime_listLengthUnary kit hp) (kit.pair_fun hp hq)

/-- Scale `encodeRatPoly deg p` by `encodeRat c`. -/
def ratPolyScaleWord (wc wp : Word) : Word :=
  listMapWithWord (fun t => ratMulWord (fst t) (sndWord t)) wc wp

theorem ratPolyScaleWord_encodeRatPoly (deg : ℕ) (c : ℚ) (p : Polynomial ℚ) :
    ratPolyScaleWord (encodeRat c) (encodeRatPoly deg p) = encodeRatPoly deg (Polynomial.C c * p) := by
  unfold ratPolyScaleWord encodeRatPoly
  rw [encodeList_eq_encodeList_id, listMapWithWord_encodeList]
  conv_rhs => rw [encodeList_eq_encodeList_id]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_map, List.getElem_ofFn, fst_pair, sndWord_pair,
      ratMulWord_encodeRat, Polynomial.coeff_C_mul]

theorem polyTime_ratPolyScale (kit : PolyTimeKit) {fc fp : Word → Word}
    (hc : TMPolyTime fc) (hp : TMPolyTime fp) :
    TMPolyTime (fun x => ratPolyScaleWord (fc x) (fp x)) :=
  polyTime_listMapWith kit (polyTime_ratMul kit kit.fst kit.snd) hc hp

private def ratPolyGetCoeff (wkU wp : Word) : Word :=
  if (unaryLtWord wkU (listLengthUnaryWord wp)).isEmpty then encodeRat 0
  else listGetWord wkU wp

private theorem ratPolyGetCoeff_encodeRatPoly {deg : ℕ} {p : Polynomial ℚ}
    (hp : p.natDegree ≤ deg) (k : ℕ) :
    ratPolyGetCoeff (unary k) (encodeRatPoly deg p) = encodeRat (p.coeff k) := by
  unfold ratPolyGetCoeff encodeRatPoly
  rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map,
    List.length_ofFn, unaryLtWord_eq, length_unary, length_unary]
  by_cases hk : k < deg + 1
  · have hlt_bool : boolWord (decide (k < deg + 1)) = [true] := by simp [boolWord, hk]
    rw [hlt_bool]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    rw [listGetWord_encodeList k _ (by rw [List.length_map, List.length_ofFn]; exact hk),
      List.getElem_map, List.getElem_ofFn]
  · have hlt : p.natDegree < k := lt_of_le_of_lt hp (by omega)
    simp [hk, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

private theorem polyTime_ratPolyGetCoeff (kit : PolyTimeKit) {fk fp : Word → Word}
    (hk : TMPolyTime fk) (hp : TMPolyTime fp) :
    TMPolyTime (fun x => ratPolyGetCoeff (fk x) (fp x)) :=
  tmpoly_congr (fun x => by unfold ratPolyGetCoeff; simp only [not_isEmpty_ite_bool])
    (kit.ite (kit.comp kit.isEmpty (polyTime_unaryLt kit hk (polyTime_listLengthUnary kit hp)))
      (kit.const (encodeRat 0)) (polyTime_listGet kit hk hp))

/-- Compute `encodeRat ((p * q).coeff k)` from `wkU = unary k` and `encodeRatPoly` words `wp, wq`. -/
def ratPolyMulCoeffWord (wkU wp wq : Word) : Word :=
  let u := ofFnUnaryWithWord (fun r => ratPolyGetCoeff (sndWord r) (fst r)) (true :: wkU) wp
  let v := ofFnUnaryWithWord
    (fun r => ratPolyGetCoeff (unarySubWord (fst (fst r)) (sndWord r)) (sndWord (fst r)))
    (true :: wkU) (pair wkU wq)
  ratDotWord u v

theorem ratPolyMulCoeffWord_encodeRatPoly {d1 d2 : ℕ} {p q : Polynomial ℚ}
    (hp : p.natDegree ≤ d1) (hq : q.natDegree ≤ d2) (k : ℕ) :
    ratPolyMulCoeffWord (unary k) (encodeRatPoly d1 p) (encodeRatPoly d2 q) =
      encodeRat ((p * q).coeff k) := by
  unfold ratPolyMulCoeffWord
  have hlen : (true :: unary k).length = k + 1 := by simp [length_unary]
  have htrue : true :: unary k = unary (k + 1) := (List.replicate_succ).symm
  rw [htrue, ofFnUnaryWithWord_eq, ofFnUnaryWithWord_eq]
  have hu : encodeList id ((List.finRange (k + 1)).map (fun r : Fin (k + 1) =>
      ratPolyGetCoeff (sndWord (pair (encodeRatPoly d1 p) (unary r.val)))
        (fst (pair (encodeRatPoly d1 p) (unary r.val))))) =
      encodeFinVec encodeRat (fun r : Fin (k + 1) => p.coeff r.val) := by
    rw [encodeFinVec_eq_encodeList_id, List.ofFn_eq_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro r _
    rw [sndWord_pair, fst_pair, ratPolyGetCoeff_encodeRatPoly hp r.val]
  have hv : encodeList id ((List.finRange (k + 1)).map (fun r : Fin (k + 1) =>
      ratPolyGetCoeff (unarySubWord (fst (fst (pair (pair (unary k) (encodeRatPoly d2 q)) (unary r.val))))
        (sndWord (pair (pair (unary k) (encodeRatPoly d2 q)) (unary r.val))))
        (sndWord (fst (pair (pair (unary k) (encodeRatPoly d2 q)) (unary r.val)))))) =
      encodeFinVec encodeRat (fun r : Fin (k + 1) => q.coeff (k - r.val)) := by
    rw [encodeFinVec_eq_encodeList_id, List.ofFn_eq_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro r _
    rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, unarySubWord_unary,
      ratPolyGetCoeff_encodeRatPoly hq (k - r.val)]
  rw [hu, hv, ratDotWord_encodeFinVec]
  apply congrArg encodeRat
  rw [Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b) k,
    ← Fin.sum_univ_eq_sum_range]

theorem polyTime_ratPolyMulCoeff (kit : PolyTimeKit) {fk fp fq : Word → Word}
    (hk : TMPolyTime fk) (hp : TMPolyTime fp) (hq : TMPolyTime fq) :
    TMPolyTime (fun x => ratPolyMulCoeffWord (fk x) (fp x) (fq x)) := by
  have hu := polyTime_ofFnUnaryWith2 kit
    (polyTime_ratPolyGetCoeff kit kit.snd kit.fst) (kit.comp (kit.cons true) hk) hp
  have hv := polyTime_ofFnUnaryWith2 kit
    (polyTime_ratPolyGetCoeff kit
      (polyTime_unarySub kit (kit.comp kit.fst kit.fst) kit.snd)
      (kit.comp kit.snd kit.fst))
    (kit.comp (kit.cons true) hk) (kit.pair_fun hk hq)
  exact polyTime_ratDot kit hu hv

private def ratPolyMatMulCoeffL (l : Word) : Word :=
  ratPolyMulCoeffWord (fst (fst l))
    (listGetWord (sndWord l) (fst (sndWord (fst l))))
    (listGetWord (sndWord l) (sndWord (sndWord (fst l))))

private theorem polyTime_ratPolyMatMulCoeffL (kit : PolyTimeKit) :
    TMPolyTime ratPolyMatMulCoeffL :=
  polyTime_ratPolyMulCoeff kit (kit.comp kit.fst kit.fst)
    (polyTime_listGet kit kit.snd (kit.comp kit.fst (kit.comp kit.snd kit.fst)))
    (polyTime_listGet kit kit.snd (kit.comp kit.snd (kit.comp kit.snd kit.fst)))

private def ratPolyMatMulCoeffK (t : Word) : Word :=
  let kU := sndWord t
  let wrowA'' := fst3 (fst t)
  let wcolB' := snd3 (fst t)
  let wmid''' := thd3 (fst t)
  ratDotWord
    (ofFnUnaryWithWord ratPolyMatMulCoeffL wmid''' (pair kU (pair wrowA'' wcolB')))
    (ofFnUnaryWord (fun _ => encodeRat 1) wmid''')

private theorem polyTime_ratPolyMatMulCoeffK (kit : PolyTimeKit) :
    TMPolyTime ratPolyMatMulCoeffK :=
  let hk := kit.snd
  let hrow := polyTime_fst3 kit kit.fst
  let hcol := polyTime_snd3 kit kit.fst
  let hmid := polyTime_thd3 kit kit.fst
  polyTime_ratDot kit
    (polyTime_ofFnUnaryWith2 kit (polyTime_ratPolyMatMulCoeffL kit) hmid
      (kit.pair_fun hk (kit.pair_fun hrow hcol)))
    (polyTime_ofFnUnary kit (kit.const (encodeRat 1)) hmid)

private def ratPolyMatMulEntry (s : Word) : Word :=
  let wcolB := listGetWord (sndWord s) (fst3 (fst s))
  let wrowA' := snd3 (fst s)
  let wmid'' := fst (thd3 (fst s))
  let wdeg'' := sndWord (thd3 (fst s))
  ofFnUnaryWithWord ratPolyMatMulCoeffK (true :: wdeg'') (pair3 wrowA' wcolB wmid'')

private theorem polyTime_ratPolyMatMulEntry (kit : PolyTimeKit) :
    TMPolyTime ratPolyMatMulEntry :=
  let hcolB := polyTime_listGet kit kit.snd (polyTime_fst3 kit kit.fst)
  let hrowA' := polyTime_snd3 kit kit.fst
  let hmid'' := kit.comp kit.fst (polyTime_thd3 kit kit.fst)
  let hdeg'' := kit.comp kit.snd (polyTime_thd3 kit kit.fst)
  polyTime_ofFnUnaryWith2 kit (polyTime_ratPolyMatMulCoeffK kit)
    (kit.comp (kit.cons true) hdeg'') (polyTime_pair3 kit hrowA' hcolB hmid'')

private def ratPolyMatMulRow (r : Word) : Word :=
  let wrowA := listGetWord (sndWord r) (fst4 (fst r))
  let wBT' := snd4 (fst r)
  let wmid' := thd4 (fst r)
  let wdeg' := fth4 (fst r)
  ofFnUnaryWithWord ratPolyMatMulEntry (listLengthUnaryWord wBT') (pair3 wBT' wrowA (pair wmid' wdeg'))

private theorem polyTime_ratPolyMatMulRow (kit : PolyTimeKit) :
    TMPolyTime ratPolyMatMulRow :=
  let hrowA := polyTime_listGet kit kit.snd (polyTime_fst4 kit kit.fst)
  let hBT' := polyTime_snd4 kit kit.fst
  let hmid' := polyTime_thd4 kit kit.fst
  let hdeg' := polyTime_fth4 kit kit.fst
  polyTime_ofFnUnaryWith2 kit (polyTime_ratPolyMatMulEntry kit) (polyTime_listLengthUnary kit hBT')
    (polyTime_pair3 kit hBT' hrowA (kit.pair_fun hmid' hdeg'))

/-- Multiply two encoded rational polynomial matrices `wA` (`m × mid`) and `wB` (`mid × n`),
returning `encodeRatPolyMatrix deg (A * B)`. -/
def ratPolyMatMulWord (wdeg wn wA wB : Word) : Word :=
  let wBT := matTransposeWord wn wB
  let wmid := listLengthUnaryWord wB
  ofFnUnaryWithWord ratPolyMatMulRow (listLengthUnaryWord wA) (pair4 wA wBT wmid wdeg)

private theorem encodeRatPolyMatrix_eq {a b : ℕ} (deg : ℕ)
    (M : Matrix (Fin a) (Fin b) (Polynomial ℚ)) :
    encodeRatPolyMatrix deg M =
      encodeFinMatrix (encodeRatPoly deg) M := by
  unfold encodeRatPolyMatrix encodeFinMatrix
  conv_lhs => rw [encodeList_eq_encodeList_id]
  conv_rhs => rw [encodeList_eq_encodeList_id]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.getElem_ofFn, Function.comp_apply, List.getElem_map, List.getElem_finRange,
      Fin.coe_cast]
    conv_lhs => rw [encodeList_eq_encodeList_id]
    conv_rhs => rw [encodeList_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem <;> simp

private theorem listGetWord_encodeRatPolyMatrix {a b : ℕ} (deg : ℕ)
    (M : Matrix (Fin a) (Fin b) (Polynomial ℚ)) (i : Fin a) :
    listGetWord (unary i.val) (encodeRatPolyMatrix deg M) =
      encodeList (encodeRatPoly deg) (List.ofFn (M i)) := by
  rw [encodeRatPolyMatrix_eq, encodeFinMatrix_eq_encodeList_id,
    listGetWord_encodeList i.val _ (by simp [i.isLt]), List.getElem_ofFn]
  conv_rhs => rw [encodeList_eq_encodeList_id, List.map_ofFn]
  rfl

private theorem ratPolyMatMulCoeffK_encode {mid d1 d2 : ℕ}
    (rowA colB : Fin mid → Polynomial ℚ)
    (hA : ∀ l, (rowA l).natDegree ≤ d1) (hB : ∀ l, (colB l).natDegree ≤ d2) (k : ℕ) :
    ratPolyMatMulCoeffK
      (pair (pair3 (encodeFinVec (encodeRatPoly d1) rowA) (encodeFinVec (encodeRatPoly d2) colB)
        (unary mid)) (unary k)) =
      encodeRat (∑ l : Fin mid, (rowA l * colB l).coeff k) := by
  unfold ratPolyMatMulCoeffK
  dsimp only
  rw [sndWord_pair, fst_pair, fst3_pair3, snd3_pair3, thd3_pair3, ofFnUnaryWithWord_eq,
    ofFnUnaryWord_eq]
  have hu : encodeList id ((List.finRange mid).map (fun l : Fin mid =>
      ratPolyMatMulCoeffL (pair (pair (unary k)
        (pair (encodeFinVec (encodeRatPoly d1) rowA) (encodeFinVec (encodeRatPoly d2) colB)))
        (unary l.val)))) =
      encodeFinVec encodeRat (fun l : Fin mid => (rowA l * colB l).coeff k) := by
    conv_rhs => rw [encodeFinVec_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro l hl _
      have hl_m : l < mid := by simpa using hl
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn]
      unfold ratPolyMatMulCoeffL
      rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, fst_pair, sndWord_pair,
        encodeFinVec_eq_encodeList_id, encodeFinVec_eq_encodeList_id,
        listGetWord_encodeList l _ (by rw [List.length_ofFn]; exact hl_m),
        listGetWord_encodeList l _ (by rw [List.length_ofFn]; exact hl_m)]
      simp only [List.getElem_ofFn]
      exact ratPolyMulCoeffWord_encodeRatPoly (hA ⟨l, hl_m⟩) (hB ⟨l, hl_m⟩) k
  have hv : encodeList id ((List.finRange mid).map (fun _ : Fin mid => encodeRat 1)) =
      encodeFinVec encodeRat (fun _ : Fin mid => (1 : ℚ)) := by
    rw [encodeFinVec_eq_encodeList_id, List.ofFn_eq_map]
  rw [hu, hv, ratDotWord_encodeFinVec]
  apply congrArg encodeRat
  apply Finset.sum_congr rfl
  intro l _
  rw [mul_one]

theorem ratPolyMatMulWord_encode {m mid n d1 d2 deg : ℕ}
    (A : Matrix (Fin m) (Fin mid) (Polynomial ℚ))
    (B : Matrix (Fin mid) (Fin n) (Polynomial ℚ))
    (hA : ∀ i l, (A i l).natDegree ≤ d1) (hB : ∀ l j, (B l j).natDegree ≤ d2) :
    ratPolyMatMulWord (unary deg) (unary n) (encodeRatPolyMatrix d1 A) (encodeRatPolyMatrix d2 B) =
      encodeRatPolyMatrix deg (A * B) := by
  unfold ratPolyMatMulWord
  rw [encodeRatPolyMatrix_eq d2 B, matTransposeWord_encode, encodeRatPolyMatrix_eq d1 A]
  have hlenA : listLengthUnaryWord (encodeFinMatrix (encodeRatPoly d1) A) = unary m := by
    rw [encodeFinMatrix_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_ofFn]
  have hlenB : listLengthUnaryWord (encodeFinMatrix (encodeRatPoly d2) B) = unary mid := by
    rw [encodeFinMatrix_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_ofFn]
  dsimp only
  rw [hlenA, hlenB, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeRatPolyMatrix_eq, encodeFinMatrix_eq_encodeList_id]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi_m : i < m := by simpa using hi
    simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn]
    unfold ratPolyMatMulRow
    dsimp only
    rw [sndWord_pair, fst_pair, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4]
    have hrowA : listGetWord (unary i) (encodeFinMatrix (encodeRatPoly d1) A) =
        encodeFinVec (encodeRatPoly d1) (A ⟨i, hi_m⟩) := by
      rw [encodeFinMatrix_eq_encodeList_id, listGetWord_encodeList i _ (by simp [hi_m]),
        List.getElem_ofFn, ← encodeFinVec_eq_encodeList_id]
    have hBTlen : listLengthUnaryWord (encodeFinMatrix (encodeRatPoly d2) (Matrix.transpose B)) = unary n := by
      rw [encodeFinMatrix_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_ofFn]
    rw [hrowA, hBTlen, ofFnUnaryWithWord_eq]
    conv_rhs => rw [← encodeFinVec_eq_encodeList_id, encodeFinVec_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro j hj _
      have hj_n : j < n := by simpa using hj
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn]
      unfold ratPolyMatMulEntry
      dsimp only
      rw [sndWord_pair, fst_pair, fst3_pair3, snd3_pair3, thd3_pair3, fst_pair, sndWord_pair]
      have hcolB : listGetWord (unary j) (encodeFinMatrix (encodeRatPoly d2) (Matrix.transpose B)) =
          encodeFinVec (encodeRatPoly d2) ((Matrix.transpose B) ⟨j, hj_n⟩) := by
        rw [encodeFinMatrix_eq_encodeList_id, listGetWord_encodeList j _ (by simp [hj_n]),
          List.getElem_ofFn, ← encodeFinVec_eq_encodeList_id]
      have htrue : true :: unary deg = unary (deg + 1) := (List.replicate_succ).symm
      rw [hcolB, htrue, ofFnUnaryWithWord_eq]
      conv_rhs => unfold encodeRatPoly; rw [encodeList_eq_encodeList_id]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro k hk _
        have hk_d : k < deg + 1 := by simpa using hk
        simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn]
        rw [ratPolyMatMulCoeffK_encode (A ⟨i, hi_m⟩) ((Matrix.transpose B) ⟨j, hj_n⟩)
          (hA ⟨i, hi_m⟩) (fun l => hB l ⟨j, hj_n⟩) k]
        apply congrArg encodeRat
        rw [Matrix.mul_apply, Polynomial.finsetSum_coeff]
        rfl

theorem polyTime_ratPolyMatMul (kit : PolyTimeKit) {fdeg fn fA fB : Word → Word}
    (hdeg : TMPolyTime fdeg) (hn : TMPolyTime fn) (hA : TMPolyTime fA) (hB : TMPolyTime fB) :
    TMPolyTime (fun x => ratPolyMatMulWord (fdeg x) (fn x) (fA x) (fB x)) :=
  polyTime_ofFnUnaryWith2 kit (polyTime_ratPolyMatMulRow kit) (polyTime_listLengthUnary kit hA)
    (polyTime_pair4 kit hA (polyTime_matTranspose kit hn hB) (polyTime_listLengthUnary kit hB) hdeg)

private def ratPolyMatEvalRow (r : Word) : Word :=
  listMapWithWord (fun q => ratPolyEvalAtNatWord (fst q) (sndWord q)) (fst r) (sndWord r)

private theorem polyTime_ratPolyMatEvalRow (kit : PolyTimeKit) :
    TMPolyTime ratPolyMatEvalRow :=
  polyTime_listMapWith kit (polyTime_ratPolyEvalAtNat kit kit.fst kit.snd) kit.fst kit.snd

/-- Evaluate an encoded rational polynomial matrix `encodeRatPolyMatrix deg M` at `(k : ℚ)`. -/
def ratPolyMatEvalAtNatWord (wkU wM : Word) : Word :=
  listMapWithWord ratPolyMatEvalRow wkU wM

theorem ratPolyMatEvalAtNatWord_encode {a b deg : ℕ} (M : Matrix (Fin a) (Fin b) (Polynomial ℚ))
    (hM : ∀ i j, (M i j).natDegree ≤ deg) (k : ℕ) :
    ratPolyMatEvalAtNatWord (unary k) (encodeRatPolyMatrix deg M) =
      encodeFinMatrix encodeRat (M.map (Polynomial.eval (k : ℚ))) := by
  unfold ratPolyMatEvalAtNatWord
  rw [encodeRatPolyMatrix_eq, encodeFinMatrix_eq_encodeList_id, encodeFinMatrix_eq_encodeList_id,
    listMapWithWord_encodeList]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi_a : i < a := by simpa using hi
    simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply]
    unfold ratPolyMatEvalRow
    rw [fst_pair, sndWord_pair, listMapWithWord_encodeList]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro j hj _
      have hj_b : j < b := by simpa using hj
      simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, fst_pair, sndWord_pair,
        Matrix.map_apply]
      exact ratPolyEvalAtNatWord_encodeRatPoly deg (M ⟨i, hi_a⟩ ⟨j, hj_b⟩) (hM _ _) k

theorem polyTime_ratPolyMatEvalAtNat (kit : PolyTimeKit) {fk fM : Word → Word}
    (hk : TMPolyTime fk) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => ratPolyMatEvalAtNatWord (fk x) (fM x)) :=
  polyTime_listMapWith kit (polyTime_ratPolyMatEvalRow kit) hk hM

/-- Compute a positive common denominator `D ≥ 1` for all rational coefficients in `encodeRatPolyMatrix deg M`. -/
def ratPolyMatDenomWord (wM : Word) : Word :=
  natListProdPosWord
    (listMapWord (fun wrow =>
      natListProdPosWord (listMapWord (fun wp =>
        natListProdPosWord (listMapWord sndWord wp)) wrow)) wM)

theorem ratPolyMatDenomWord_encode {a b deg : ℕ} (M : Matrix (Fin a) (Fin b) (Polynomial ℚ)) :
    ∃ D : ℕ, 0 < D ∧ ratPolyMatDenomWord (encodeRatPolyMatrix deg M) = encodeNat D ∧
      ∀ (i : Fin a) (j : Fin b) (k : Fin (deg + 1)), ((M i j).coeff k.val).den ∣ D := by
  have hpoly : ∀ (i : Fin a) (j : Fin b),
      ∃ dp : ℕ, 0 < dp ∧
        natListProdPosWord (listMapWord sndWord (encodeRatPoly deg (M i j))) = encodeNat dp ∧
        ∀ k : Fin (deg + 1), ((M i j).coeff k.val).den ∣ dp := by
    intro i j
    have hmap : listMapWord sndWord (encodeRatPoly deg (M i j)) =
        encodeList encodeNat (List.ofFn fun k : Fin (deg + 1) => ((M i j).coeff k.val).den) := by
      unfold encodeRatPoly
      rw [encodeList_eq_encodeList_id, listMapWord_encodeList]
      conv_rhs => rw [encodeList_eq_encodeList_id]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro k hk _
        simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, encodeRat, sndWord_pair]
    rw [hmap]
    obtain ⟨dp, hdp_pos, hdp_eq, hdp_dvd⟩ := natListProdPosWord_encodeList _
    refine ⟨dp, hdp_pos, hdp_eq, fun k => ?_⟩
    exact hdp_dvd _ (List.mem_ofFn.mpr ⟨k, rfl⟩) (Rat.den_nz _)
  choose dp hdp_pos hdp_eq hdp_dvd using hpoly
  have hrow : ∀ i : Fin a,
      ∃ dr : ℕ, 0 < dr ∧
        natListProdPosWord (listMapWord (fun wp =>
          natListProdPosWord (listMapWord sndWord wp)) (encodeList (encodeRatPoly deg) (List.ofFn (M i)))) =
          encodeNat dr ∧
        ∀ (j : Fin b) (k : Fin (deg + 1)), ((M i j).coeff k.val).den ∣ dr := by
    intro i
    have hmap : listMapWord (fun wp => natListProdPosWord (listMapWord sndWord wp))
          (encodeList (encodeRatPoly deg) (List.ofFn (M i))) =
        encodeList encodeNat (List.ofFn (dp i)) := by
      rw [encodeList_eq_encodeList_id, listMapWord_encodeList]
      conv_rhs => rw [encodeList_eq_encodeList_id]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro j hj _
        simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, hdp_eq]
    rw [hmap]
    obtain ⟨dr, hdr_pos, hdr_eq, hdr_dvd⟩ := natListProdPosWord_encodeList _
    refine ⟨dr, hdr_pos, hdr_eq, fun j k => ?_⟩
    exact dvd_trans (hdp_dvd i j k) (hdr_dvd _ (List.mem_ofFn.mpr ⟨j, rfl⟩) (hdp_pos i j).ne')
  choose dr hdr_pos hdr_eq hdr_dvd using hrow
  have hmat : listMapWord (fun wrow =>
      natListProdPosWord (listMapWord (fun wp =>
        natListProdPosWord (listMapWord sndWord wp)) wrow)) (encodeRatPolyMatrix deg M) =
      encodeList encodeNat (List.ofFn dr) := by
    rw [encodeRatPolyMatrix_eq, encodeFinMatrix_eq_encodeList_id, listMapWord_encodeList]
    conv_rhs => rw [encodeList_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi_a : i < a := by simpa using hi
      simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply]
      have hrow_eq : encodeList id (List.ofFn fun j => encodeRatPoly deg (M ⟨i, hi_a⟩ j)) =
          encodeList (encodeRatPoly deg) (List.ofFn (M ⟨i, hi_a⟩)) := by
        conv_rhs => rw [encodeList_eq_encodeList_id, List.map_ofFn]
        rfl
      rw [hrow_eq]
      exact hdr_eq ⟨i, hi_a⟩
  unfold ratPolyMatDenomWord
  rw [hmat]
  obtain ⟨D, hD_pos, hD_eq, hD_dvd⟩ := natListProdPosWord_encodeList (List.ofFn dr)
  refine ⟨D, hD_pos, hD_eq, fun i j k => ?_⟩
  exact dvd_trans (hdr_dvd i j k) (hD_dvd _ (List.mem_ofFn.mpr ⟨i, rfl⟩) (hdr_pos i).ne')

theorem polyTime_ratPolyMatDenom (kit : PolyTimeKit) {fM : Word → Word} (hM : TMPolyTime fM) :
    TMPolyTime (fun x => ratPolyMatDenomWord (fM x)) :=
  polyTime_natListProdPos kit
    (polyTime_listMap kit
      (polyTime_natListProdPos kit
        (polyTime_listMap kit
          (polyTime_natListProdPos kit (polyTime_listMap kit kit.snd kit.id))
          kit.id))
      hM)

private def ratPolyScaleClearPoly (q : Word) : Word :=
  listMapWithWord (fun t => fst (ratMulWord (sndWord t) (fst t))) (fst q) (sndWord q)

private def ratPolyScaleClearRow (q : Word) : Word :=
  listMapWithWord ratPolyScaleClearPoly (fst q) (sndWord q)

private theorem polyTime_ratPolyScaleClearPoly (kit : PolyTimeKit) :
    TMPolyTime ratPolyScaleClearPoly :=
  polyTime_listMapWith kit (kit.comp kit.fst (polyTime_ratMul kit kit.snd kit.fst)) kit.fst kit.snd

private theorem polyTime_ratPolyScaleClearRow (kit : PolyTimeKit) :
    TMPolyTime ratPolyScaleClearRow :=
  polyTime_listMapWith kit (polyTime_ratPolyScaleClearPoly kit) kit.fst kit.snd

/-- Scale `encodeRatPolyMatrix deg M` by `wD = encodeNat D` and drop denominators `= 1`,
producing `encodeIntPolyMatrix deg N`. -/
def ratPolyMatScaleClearWord (wD wM : Word) : Word :=
  let wDq := pair (intOfNatWord wD) [true]
  listMapWithWord ratPolyScaleClearRow wDq wM

/-- Clear denominators of `encodeRatPolyMatrix deg M` using `D := ratPolyMatDenomWord wM`,
returning `pair (intOfNatWord wD) (encodeIntPolyMatrix deg N)`. -/
def ratPolyMatClearWord (wM : Word) : Word :=
  let wD := ratPolyMatDenomWord wM
  pair (intOfNatWord wD) (ratPolyMatScaleClearWord wD wM)

theorem ratPolyMatClearWord_encode {a b deg : ℕ} (M : Matrix (Fin a) (Fin b) (Polynomial ℚ))
    (hM : ∀ i j, (M i j).natDegree ≤ deg) :
    ∃ (k : ℤ) (N : Matrix (Fin a) (Fin b) (Polynomial ℤ)),
      0 < k ∧
      ratPolyMatClearWord (encodeRatPolyMatrix deg M) =
        pair (encodeInt k) (encodeIntPolyMatrix deg N) ∧
      SLC.IntegerLift.rational N = Polynomial.C (k : ℚ) • M ∧
      (∀ i j, (N i j).natDegree ≤ deg) := by
  obtain ⟨D, hD_pos, hD_eq, hD_dvd⟩ := ratPolyMatDenomWord_encode (deg := deg) M
  have hk_eq : intOfNatWord (encodeNat D) = encodeInt (D : ℤ) :=
    intOfNatWord_encodeNat D
  have hD_rat : pair (intOfNatWord (encodeNat D)) [true] = encodeRat (D : ℚ) := by
    have henc : encodeRat (D : ℚ) = pair (encodeInt (D : ℤ)) (encodeNat 1) := by
      have hn : ((D : ℚ).num) = (D : ℤ) := Rat.num_natCast D
      have hd : ((D : ℚ).den) = 1 := Rat.den_natCast D
      simp [encodeRat, hn, hd]
    rw [henc, hk_eq]
    rfl
  let N : Matrix (Fin a) (Fin b) (Polynomial ℤ) := Matrix.of fun i j =>
    ∑ l ∈ Finset.range (deg + 1), Polynomial.C (((M i j).coeff l * (D : ℚ)).num) * Polynomial.X ^ l
  have hmul_int : ∀ (i : Fin a) (j : Fin b) (k : Fin (deg + 1)),
      ∃ z : ℤ, (M i j).coeff k.val * (D : ℚ) = (z : ℚ) := by
    intro i j k
    obtain ⟨c, hc⟩ := hD_dvd i j k
    refine ⟨((M i j).coeff k.val).num * (c : ℤ), ?_⟩
    conv_lhs => rw [← Rat.num_div_den ((M i j).coeff k.val), hc]
    have hden_ne : (((M i j).coeff k.val).den : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Rat.den_nz _)
    push_cast
    field_simp [hden_ne]
  have hdegN : ∀ i j, (N i j).natDegree ≤ deg := by
    intro i j
    dsimp only [N, Matrix.of_apply]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro l hl
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    simp only [Polynomial.natDegree_X_pow]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hN_coeff : ∀ (i : Fin a) (j : Fin b) (k : Fin (deg + 1)),
      (N i j).coeff k.val = ((M i j).coeff k.val * (D : ℚ)).num := by
    intro i j k
    dsimp only [N, Matrix.of_apply]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k.val]
    · simp
    · intro l _ hlk
      simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hlk]
    · intro hk
      exact absurd (Finset.mem_range.mpr k.isLt) hk
  have hrat : SLC.IntegerLift.rational N = Polynomial.C (D : ℚ) • M := by
    ext i j l
    have hlhs : (SLC.IntegerLift.rational N i j).coeff l = ((N i j).coeff l : ℚ) := by
      unfold SLC.IntegerLift.rational
      simp [Polynomial.coeff_map]
    have hrhs : ((Polynomial.C (D : ℚ) • M) i j).coeff l = (D : ℚ) * (M i j).coeff l := by
      simp only [Matrix.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul]
    rw [hlhs, hrhs]
    by_cases hl : l < deg + 1
    · let fl : Fin (deg + 1) := ⟨l, hl⟩
      rw [show l = fl.val from rfl, hN_coeff i j fl]
      obtain ⟨z, hz⟩ := hmul_int i j fl
      rw [hz, Rat.num_intCast, ← hz, mul_comm]
    · have hl1 : (N i j).natDegree < l := (hdegN i j).trans_lt (by omega)
      have hl2 : (M i j).natDegree < l := (hM i j).trans_lt (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hl1,
        Polynomial.coeff_eq_zero_of_natDegree_lt hl2, Int.cast_zero, mul_zero]
  refine ⟨(D : ℤ), N, Int.natCast_pos.mpr hD_pos, ?_, hrat, hdegN⟩
  unfold ratPolyMatClearWord ratPolyMatScaleClearWord
  dsimp only
  rw [hD_eq, hD_rat, hk_eq]
  apply congrArg (pair (encodeInt (D : ℤ)))
  rw [encodeRatPolyMatrix_eq, encodeFinMatrix_eq_encodeList_id, listMapWithWord_encodeList]
  unfold encodeIntPolyMatrix
  conv_rhs => rw [encodeList_eq_encodeList_id]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi_a : i < a := by simpa using hi
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_finRange, Fin.coe_cast,
      Function.comp_apply]
    unfold ratPolyScaleClearRow
    rw [fst_pair, sndWord_pair, listMapWithWord_encodeList]
    conv_rhs => rw [encodeList_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro j hj _
      have hj_b : j < b := by simpa using hj
      simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply]
      unfold ratPolyScaleClearPoly encodeRatPoly encodeIntPoly
      rw [fst_pair, sndWord_pair, encodeList_eq_encodeList_id, listMapWithWord_encodeList]
      conv_rhs => rw [encodeList_eq_encodeList_id]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro l hl _
        have hl_d : l < deg + 1 := by simpa using hl
        simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, fst_pair, sndWord_pair,
          ratMulWord_encodeRat]
        obtain ⟨z, hz⟩ := hmul_int ⟨i, hi_a⟩ ⟨j, hj_b⟩ ⟨l, hl_d⟩
        rw [hz]
        have henc : encodeRat (z : ℚ) = pair (encodeInt z) [true] := by
          simp [encodeRat, encodeNat, natToBits]
        rw [henc, fst_pair]
        change encodeInt z = encodeInt ((N ⟨i, hi_a⟩ ⟨j, hj_b⟩).coeff l)
        rw [hN_coeff ⟨i, hi_a⟩ ⟨j, hj_b⟩ ⟨l, hl_d⟩, hz, Rat.num_intCast]

theorem polyTime_ratPolyMatScaleClear (kit : PolyTimeKit) {fD fM : Word → Word}
    (hD : TMPolyTime fD) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => ratPolyMatScaleClearWord (fD x) (fM x)) := by
  have hDq := kit.pair_fun (polyTime_intOfNat kit hD) (kit.const [true])
  exact polyTime_listMapWith kit (polyTime_ratPolyScaleClearRow kit) hDq hM

theorem polyTime_ratPolyMatClear (kit : PolyTimeKit) {fM : Word → Word}
    (hM : TMPolyTime fM) : TMPolyTime (fun x => ratPolyMatClearWord (fM x)) :=
  let fD := polyTime_ratPolyMatDenom kit hM
  kit.pair_fun (polyTime_intOfNat kit fD) (polyTime_ratPolyMatScaleClear kit fD hM)

/-- Vandermonde matrix row `i` at `0, 1, ..., deg`: `[(i : ℚ)^0, ..., (i : ℚ)^deg]`. -/
def vandermondeRowWord (wdeg wiU : Word) : Word :=
  ofFnUnaryWithWord
    (fun q => pair (intOfNatWord (natPowUnaryWord (unaryToEncodeNatWord (fst q)) (sndWord q))) [true])
    (true :: wdeg) wiU

/-- `(deg + 1) × (deg + 1)` Vandermonde matrix at nodes `0, 1, ..., deg`. -/
def vandermondeMatrixWord (wdeg : Word) : Word :=
  ofFnUnaryWithWord (fun p => vandermondeRowWord (fst p) (sndWord p))
    (true :: wdeg) wdeg

/-- Interpolate a degree-`≤ deg` polynomial `p : Polynomial ℚ` from `[p.eval 0, ..., p.eval deg]`. -/
def vandermondeInterpWord (wdeg wy : Word) : Word :=
  let wn := true :: wdeg
  sndWord (ratSolveLinearWord wn wn (vandermondeMatrixWord wdeg) wy)

theorem vandermondeInterpWord_encodeFinVec (deg : ℕ) (p : Polynomial ℚ)
    (hp : p.natDegree ≤ deg) :
    vandermondeInterpWord (unary deg)
      (encodeFinVec encodeRat (fun k : Fin (deg + 1) => p.eval (k.val : ℚ))) =
      encodeRatPoly deg p := by
  let nodes : Fin (deg + 1) → ℚ := fun i => (i.val : ℚ)
  let V : Matrix (Fin (deg + 1)) (Fin (deg + 1)) ℚ := Matrix.vandermonde nodes
  have hV_enc : vandermondeMatrixWord (unary deg) = encodeFinMatrix encodeRat V := by
    unfold vandermondeMatrixWord
    have htrue : true :: unary deg = unary (deg + 1) := (List.replicate_succ).symm
    rw [htrue, ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinMatrix_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi_d : i < deg + 1 := by simpa using hi
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn,
        fst_pair, sndWord_pair]
      unfold vandermondeRowWord
      rw [htrue, ofFnUnaryWithWord_eq]
      conv_rhs => rw [← encodeFinVec_eq_encodeList_id]
      rw [encodeFinVec_eq_encodeList_id]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro j hj _
        have hj_d : j < deg + 1 := by simpa using hj
        simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn,
          fst_pair, sndWord_pair, unaryToEncodeNatWord_unary, natPowUnaryWord_encodeNat,
          intOfNatWord_encodeNat]
        have hpow : encodeRat (V ⟨i, hi_d⟩ ⟨j, hj_d⟩) = pair (encodeInt (i ^ j : ℤ)) [true] := by
          have hv : V ⟨i, hi_d⟩ ⟨j, hj_d⟩ = (((i ^ j : ℕ) : ℤ) : ℚ) := by
            simp [V, Matrix.vandermonde_apply, nodes]
          rw [hv, encodeRat, Rat.num_intCast, Rat.den_intCast]
          rfl
        exact hpow.symm
  have hV_det : V.det ≠ 0 := by
    dsimp only [V]
    rw [Matrix.det_vandermonde]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hij : i < j := Finset.mem_Ioi.mp hj
    have hlt : (i.val : ℚ) < (j.val : ℚ) := Nat.cast_lt.mpr hij
    exact sub_ne_zero.mpr hlt.ne'
  let c : Fin (deg + 1) → ℚ := fun j => p.coeff j.val
  let y : Fin (deg + 1) → ℚ := fun i => p.eval (i.val : ℚ)
  have hVc : Matrix.mulVec V c = y := by
    ext i
    simp only [Matrix.mulVec, dotProduct, V, Matrix.vandermonde_apply, nodes, c, y]
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have htrue : true :: unary deg = unary (deg + 1) := (List.replicate_succ).symm
  unfold vandermondeInterpWord
  dsimp only
  rw [htrue, hV_enc, ratSolveLinearWord_encodeFinMatrix V y]
  have hsol := rrefRunMath_solveLinear V y
  have hsome : (rrefSolveFromAug V y).isSome = true := hsol.1.mpr ⟨c, hVc⟩
  cases hres : rrefSolveFromAug V y with
  | none => simp [hres] at hsome
  | some x =>
    rw [sndWord_pair]
    have hVx : Matrix.mulVec V x = y := hsol.2 x hres
    have hx_eq : x = c := by
      haveI : Invertible V.det := invertibleOfNonzero hV_det
      haveI : Invertible V := Matrix.invertibleOfDetInvertible V
      have h1 : Matrix.mulVec (⅟V * V) x = Matrix.mulVec (⅟V * V) c := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVx, hVc]
      simpa using h1
    rw [hx_eq]
    rfl

theorem polyTime_vandermondeInterp (kit : PolyTimeKit) {fdeg fy : Word → Word}
    (hdeg : TMPolyTime fdeg) (hy : TMPolyTime fy) :
    TMPolyTime (fun x => vandermondeInterpWord (fdeg x) (fy x)) := by
  have hrowCell : TMPolyTime (fun q =>
      pair (intOfNatWord (natPowUnaryWord (unaryToEncodeNatWord (fst q)) (sndWord q))) [true]) :=
    kit.pair_fun
      (polyTime_intOfNat kit
        (polyTime_natPowUnary kit (polyTime_unaryToEncodeNat kit kit.fst) kit.snd))
      (kit.const [true])
  have hrow : TMPolyTime (fun p => vandermondeRowWord (fst p) (sndWord p)) :=
    polyTime_ofFnUnaryWith2 kit hrowCell (kit.comp (kit.cons true) kit.fst) kit.snd
  have hV := polyTime_ofFnUnaryWith2 kit hrow (kit.comp (kit.cons true) hdeg) hdeg
  have hwn := kit.comp (kit.cons true) hdeg
  exact kit.comp kit.snd (polyTime_ratSolveLinear kit hwn hwn hV hy)

/-! ### `RREFInv` Nullspace, Column Span, and Prefix-Pivot Lemmas -/

private theorem rrefRunMath_col_span_pivots {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ) :
    let st := rrefRunMath A ncols
    let piv : Fin st.curRow → Fin ncols := fun s =>
      st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)
    LinearIndependent ℚ (fun s : Fin st.curRow => fun i : Fin m => A i (piv s)) ∧
    ∀ c : Fin ncols, (fun i : Fin m => A i c) =
      ∑ s : Fin st.curRow, st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ c •
        (fun i : Fin m => A i (piv s)) := by
  set st := rrefRunMath A ncols
  let piv : Fin st.curRow → Fin ncols := fun s =>
    st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)
  have hinv := rrefRunMath_inv A ncols
  simp only [min_self] at hinv
  rcases hinv with ⟨σ, E, C, hE_nz, hEA, _, _, hJ_id, hJ_below, hcol_below, _, _, _⟩
  have hmat_col : ∀ c : Fin ncols, (fun i : Fin m => st.mat i c) =
      ∑ s : Fin st.curRow, st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ c •
        (fun i : Fin m => st.mat i (piv s)) := by
    intro c
    ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hi : i.val < st.curRow
    · let r : Fin st.curRow := ⟨i.val, hi⟩
      have hir : (⟨r.val, lt_of_lt_of_le r.isLt st.curRow_le⟩ : Fin m) = i := Fin.ext rfl
      rw [Finset.sum_eq_single r]
      · rw [← hir, hJ_id r r, if_pos rfl, mul_one]
      · intro s _ hsr
        have hs' : st.mat i (piv s) = 0 := by
          rw [← hir]; exact hJ_id r s |>.trans (if_neg hsr.symm)
        rw [hs', mul_zero]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    · have hi_ge : st.curRow ≤ i.val := Nat.le_of_not_lt hi
      rw [hcol_below i c hi_ge c.isLt]
      symm
      apply Finset.sum_eq_zero
      intro s _
      rw [hJ_below i s hi_ge, mul_zero]
  haveI : Invertible E.det := invertibleOfNonzero hE_nz
  haveI : Invertible E := Matrix.invertibleOfDetInvertible E
  have hcol_eq : ∀ c : Fin ncols,
      Matrix.mulVec (⅟E) (fun i => st.mat i c) = (fun i => A i c) := by
    intro c
    ext i
    have h1 : (⅟E * st.mat) i c = A i c := by
      have hmul : ⅟E * st.mat = A := by rw [← hEA, ← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
      rw [hmul]
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using h1
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg t
    have hmul : ∑ s : Fin st.curRow, g s • (fun i => st.mat i (piv s)) = 0 := by
      have hvec : ∀ c : Fin ncols, Matrix.mulVec E (fun k => A k c) = fun i => st.mat i c := by
        intro c; ext i
        have := congrFun (congrFun hEA i) c
        simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
      have h0 := congrArg (Matrix.mulVec E) hg
      rw [Matrix.mulVec_sum, Matrix.mulVec_zero] at h0
      simpa only [Matrix.mulVec_smul, hvec] using h0
    have ht0 := congrFun hmul ⟨t.val, lt_of_lt_of_le t.isLt st.curRow_le⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht0
    rw [Finset.sum_eq_single t] at ht0
    · rw [hJ_id t t, if_pos rfl, mul_one] at ht0
      exact ht0
    · intro s _ hst
      rw [hJ_id t s, if_neg hst.symm, mul_zero]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  · intro c
    have hc := congrArg (Matrix.mulVec (⅟E)) (hmat_col c)
    rw [hcol_eq c, Matrix.mulVec_sum] at hc
    simpa only [Matrix.mulVec_smul, hcol_eq] using hc

private noncomputable def rrefKerVec {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ) (c j : Fin ncols) : ℚ :=
  let st := rrefRunMath A ncols
  if _hc : c ∈ st.pivCols then 0
  else if j = c then 1
  else
    match (List.finRange st.curRow).find?
        (fun s => decide ((st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)) = j)) with
    | some s => -st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ c
    | none => 0

private theorem rrefKerVec_spec {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ) :
    (∀ c : Fin ncols, Matrix.mulVec A (rrefKerVec A c) = 0) ∧
    (∀ v : Fin ncols → ℚ, Matrix.mulVec A v = 0 →
      v ∈ Submodule.span ℚ (Set.range (rrefKerVec A))) := by
  set st := rrefRunMath A ncols
  let piv : Fin st.curRow → Fin ncols := fun s =>
    st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)
  have hinv := rrefRunMath_inv A ncols
  simp only [min_self] at hinv
  rcases hinv with ⟨σ, E, C, hE_nz, hEA, _, _, hJ_id, _, hcol_below, _, _, _⟩
  have hpiv_inj : Function.Injective piv := by
    intro s₁ s₂ h
    have h2 : st.mat ⟨s₁.val, lt_of_lt_of_le s₁.isLt st.curRow_le⟩ (piv s₂) = if s₁ = s₂ then 1 else 0 :=
      hJ_id s₁ s₂
    rw [← h, hJ_id s₁ s₁, if_pos rfl] at h2
    by_contra hne
    rw [if_neg hne] at h2
    exact one_ne_zero h2
  have hfind_piv : ∀ t : Fin st.curRow,
      (List.finRange st.curRow).find? (fun s => decide (piv s = piv t)) = some t := by
    intro t
    have hex : ∃ s ∈ List.finRange st.curRow, decide (piv s = piv t) = true :=
      ⟨t, List.mem_finRange t, by simp⟩
    cases hres : (List.finRange st.curRow).find? (fun s => decide (piv s = piv t)) with
    | none =>
      obtain ⟨s, hs_m, hs_eq⟩ := hex
      have := List.find?_eq_none.mp hres s hs_m
      simp [hs_eq] at this
    | some s =>
      have hp := List.find?_some hres
      have heq : piv s = piv t := by simpa only [decide_eq_true_eq] using hp
      rw [hpiv_inj heq]
  have hfind_none : ∀ j : Fin ncols, j ∉ st.pivCols →
      (List.finRange st.curRow).find? (fun s => decide (piv s = j)) = none := by
    intro j hj
    rw [List.find?_eq_none]
    intro s _
    simp only [decide_eq_true_eq]
    intro heq
    apply hj
    rw [← heq]
    exact List.getElem_mem _
  have hker_mat : ∀ c : Fin ncols, Matrix.mulVec st.mat (rrefKerVec A c) = 0 := by
    intro c
    ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    by_cases hc : c ∈ st.pivCols
    · apply Finset.sum_eq_zero
      intro j _
      have hkv : rrefKerVec A c j = 0 := by unfold rrefKerVec; rw [dif_pos hc]
      rw [hkv, mul_zero]
    · by_cases hi : i.val < st.curRow
      · let r : Fin st.curRow := ⟨i.val, hi⟩
        have hir : (⟨r.val, lt_of_lt_of_le r.isLt st.curRow_le⟩ : Fin m) = i := Fin.ext rfl
        have hsplit : ∀ j : Fin ncols,
            st.mat i j * rrefKerVec A c j =
              (if j = c then st.mat i c else 0) +
              ∑ t : Fin st.curRow, if j = piv t then st.mat i (piv t) * (-st.mat ⟨t.val, lt_of_lt_of_le t.isLt st.curRow_le⟩ c) else 0 := by
          intro j
          by_cases hjc : j = c
          · subst hjc
            have hj_not : j ∉ st.pivCols := hc
            have hsum0 : (∑ t : Fin st.curRow, if j = piv t then
                st.mat i (piv t) * (-st.mat ⟨t.val, lt_of_lt_of_le t.isLt st.curRow_le⟩ j) else 0) = 0 := by
              apply Finset.sum_eq_zero
              intro t _
              have hne : j ≠ piv t := fun h => hj_not (h ▸ List.getElem_mem _)
              simp [hne]
            have hkv : rrefKerVec A j j = 1 := by unfold rrefKerVec; rw [dif_neg hj_not, if_pos rfl]
            rw [hkv, mul_one, if_pos rfl, hsum0, add_zero]
          · by_cases hjp : j ∈ st.pivCols
            · obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hjp
              let t0 : Fin st.curRow := ⟨k, hk_lt.trans_eq st.pivLen⟩
              have ht0 : piv t0 = j := hk_eq
              have hfind : (List.finRange st.curRow).find? (fun s => decide (piv s = j)) = some t0 := by
                rw [← ht0]; exact hfind_piv t0
              have hkv : rrefKerVec A c j = -st.mat ⟨t0.val, lt_of_lt_of_le t0.isLt st.curRow_le⟩ c := by
                unfold rrefKerVec; rw [dif_neg hc, if_neg hjc, hfind]
              rw [hkv, if_neg hjc, zero_add, Finset.sum_eq_single t0]
              · rw [if_pos ht0.symm, ht0]
              · intro t _ hne
                have hne' : j ≠ piv t := fun h => hne (hpiv_inj (ht0.trans h)).symm
                simp [hne']
              · intro h; exact absurd (Finset.mem_univ t0) h
            · have hfind := hfind_none j hjp
              have hkv : rrefKerVec A c j = 0 := by unfold rrefKerVec; rw [dif_neg hc, if_neg hjc, hfind]
              have hsum0 : (∑ t : Fin st.curRow, if j = piv t then
                  st.mat i (piv t) * (-st.mat ⟨t.val, lt_of_lt_of_le t.isLt st.curRow_le⟩ c) else 0) = 0 := by
                apply Finset.sum_eq_zero
                intro t _
                have hne : j ≠ piv t := fun h => hjp (h ▸ List.getElem_mem _)
                simp [hne]
              rw [hkv, mul_zero, if_neg hjc, zero_add]
              exact hsum0.symm
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ c), Finset.sum_comm]
        have hsum_t : (∑ t : Fin st.curRow, ∑ j : Fin ncols,
            if j = piv t then st.mat i (piv t) * (-st.mat ⟨t.val, lt_of_lt_of_le t.isLt st.curRow_le⟩ c) else 0) =
            ∑ t : Fin st.curRow, st.mat i (piv t) * (-st.mat ⟨t.val, lt_of_lt_of_le t.isLt st.curRow_le⟩ c) := by
          apply Finset.sum_congr rfl
          intro t _
          simp
        rw [hsum_t, Finset.sum_eq_single r]
        · rw [← hir, hJ_id r r, if_pos rfl, one_mul, add_neg_cancel]
        · intro t _ htr
          have h0 : st.mat i (piv t) = 0 := by rw [← hir]; exact (hJ_id r t).trans (if_neg htr.symm)
          rw [h0, zero_mul]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · have hi_ge : st.curRow ≤ i.val := Nat.le_of_not_lt hi
        apply Finset.sum_eq_zero
        intro j _
        rw [hcol_below i j hi_ge j.isLt, zero_mul]
  haveI : Invertible E.det := invertibleOfNonzero hE_nz
  haveI : Invertible E := Matrix.invertibleOfDetInvertible E
  have hker : ∀ c : Fin ncols, Matrix.mulVec A (rrefKerVec A c) = 0 := by
    intro c
    have hmul : Matrix.mulVec A (rrefKerVec A c) =
        Matrix.mulVec (⅟E) (Matrix.mulVec st.mat (rrefKerVec A c)) := by
      rw [Matrix.mulVec_mulVec]
      have hEA' : ⅟E * st.mat = A := by rw [← hEA, ← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
      rw [hEA']
    rw [hmul, hker_mat c, Matrix.mulVec_zero]
  refine ⟨hker, fun v hv => ?_⟩
  let w : Fin ncols → ℚ := v - ∑ c : Fin ncols, v c • rrefKerVec A c
  have hw_mat : Matrix.mulVec st.mat w = 0 := by
    rw [← hEA, ← Matrix.mulVec_mulVec]
    have hAw : Matrix.mulVec A w = 0 := by
      dsimp only [w]
      rw [Matrix.mulVec_sub, hv, Matrix.mulVec_sum]
      simp_rw [Matrix.mulVec_smul, hker, smul_zero, Finset.sum_const_zero, sub_zero]
    rw [hAw, Matrix.mulVec_zero]
  have hw_nonpiv : ∀ j : Fin ncols, j ∉ st.pivCols → w j = 0 := by
    intro j hj
    dsimp only [w]
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · have hjj : rrefKerVec A j j = 1 := by unfold rrefKerVec; rw [dif_neg hj, if_pos rfl]
      rw [hjj, mul_one, sub_self]
    · intro c _ hcj
      by_cases hc : c ∈ st.pivCols
      · have h0 : rrefKerVec A c j = 0 := by unfold rrefKerVec; rw [dif_pos hc]
        rw [h0, mul_zero]
      · have hfind := hfind_none j hj
        have h0 : rrefKerVec A c j = 0 := by
          unfold rrefKerVec; rw [dif_neg hc, if_neg (Ne.symm hcj), hfind]
        rw [h0, mul_zero]
    · intro hj'; exact absurd (Finset.mem_univ j) hj'
  have hw_piv : ∀ s : Fin st.curRow, w (piv s) = 0 := by
    intro s
    have hrow := congrFun hw_mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hrow
    have hsplit : (∑ j : Fin ncols, st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ j * w j) =
        ∑ t : Fin st.curRow, st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ (piv t) * w (piv t) := by
      have himg : (∑ t : Fin st.curRow, st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ (piv t) * w (piv t)) =
          ∑ j ∈ Finset.univ.image piv, st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ j * w j :=
        (Finset.sum_image (f := fun j => st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ j * w j)
          (fun a _ b _ h => hpiv_inj h)).symm
      rw [himg]
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj_not
      have hj_np : j ∉ st.pivCols := by
        intro hj
        obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hj
        exact hj_not (Finset.mem_image.mpr ⟨⟨k, hk_lt.trans_eq st.pivLen⟩, Finset.mem_univ _, hk_eq⟩)
      rw [hw_nonpiv j hj_np, mul_zero]
    rw [hsplit] at hrow
    rw [Finset.sum_eq_single s] at hrow
    · rw [hJ_id s s, if_pos rfl, one_mul] at hrow
      exact hrow
    · intro t _ hts
      rw [hJ_id s t, if_neg hts.symm, zero_mul]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hw0 : w = 0 := by
    ext j
    by_cases hj : j ∈ st.pivCols
    · obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hj
      rw [← hk_eq]
      exact hw_piv ⟨k, hk_lt.trans_eq st.pivLen⟩
    · exact hw_nonpiv j hj
  have hv_eq : v = ∑ c : Fin ncols, v c • rrefKerVec A c := sub_eq_zero.mp hw0
  rw [hv_eq]
  exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

private theorem rrefRunMath_prefix_pivCols {m rW ncols : ℕ} (hrW : rW ≤ ncols)
    (M : Matrix (Fin m) (Fin ncols) ℚ)
    (hind : LinearIndependent ℚ (fun l : Fin rW => fun i : Fin m => M i ⟨l.val, lt_of_lt_of_le l.isLt hrW⟩)) :
    let st := rrefRunMath M ncols
    ∃ h_cur : rW ≤ st.curRow,
      (∀ l : Fin rW, (st.pivCols[l.val]'(Nat.lt_of_lt_of_le l.isLt (by rw [st.pivLen]; exact h_cur))).val < rW) ∧
      (∀ s : Fin st.curRow, rW ≤ s.val →
        rW ≤ (st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)).val) := by
  let st0 := rrefRunMath M rW
  have hinv0 := rrefRunMath_inv M rW
  rw [min_eq_left hrW] at hinv0
  rcases hinv0 with ⟨σ0, E0, C0, hE0_nz, hE0M, _, hJ0_lt, hJ0_id, hJ0_below, hcol0_below, _, _, _⟩
  let piv0 : Fin st0.curRow → Fin ncols := fun s =>
    st0.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st0.pivLen.symm)
  haveI : Invertible E0.det := invertibleOfNonzero hE0_nz
  haveI : Invertible E0 := Matrix.invertibleOfDetInvertible E0
  have hcol0_span : ∀ l : Fin rW, (fun i : Fin m => M i ⟨l.val, lt_of_lt_of_le l.isLt hrW⟩) =
      ∑ s : Fin st0.curRow, st0.mat ⟨s.val, lt_of_lt_of_le s.isLt st0.curRow_le⟩ ⟨l.val, lt_of_lt_of_le l.isLt hrW⟩ •
        (fun i : Fin m => M i (piv0 s)) := by
    intro l
    have hmat_l : (fun i : Fin m => st0.mat i ⟨l.val, lt_of_lt_of_le l.isLt hrW⟩) =
        ∑ s : Fin st0.curRow, st0.mat ⟨s.val, lt_of_lt_of_le s.isLt st0.curRow_le⟩ ⟨l.val, lt_of_lt_of_le l.isLt hrW⟩ •
          (fun i : Fin m => st0.mat i (piv0 s)) := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i.val < st0.curRow
      · let r : Fin st0.curRow := ⟨i.val, hi⟩
        have hir : (⟨r.val, lt_of_lt_of_le r.isLt st0.curRow_le⟩ : Fin m) = i := Fin.ext rfl
        rw [Finset.sum_eq_single r]
        · rw [← hir, hJ0_id r r, if_pos rfl, mul_one]
        · intro s _ hsr
          have hs0 : st0.mat i (piv0 s) = 0 := by rw [← hir]; exact (hJ0_id r s).trans (if_neg hsr.symm)
          rw [hs0, mul_zero]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      · have hi_ge : st0.curRow ≤ i.val := Nat.le_of_not_lt hi
        rw [hcol0_below i ⟨l.val, lt_of_lt_of_le l.isLt hrW⟩ hi_ge l.isLt]
        symm
        apply Finset.sum_eq_zero
        intro s _
        rw [hJ0_below i s hi_ge, mul_zero]
    have hcol_eq : ∀ c : Fin ncols, Matrix.mulVec (⅟E0) (fun i => st0.mat i c) = fun i => M i c := by
      intro c; ext i
      have hmul : ⅟E0 * st0.mat = M := by rw [← hE0M, ← Matrix.mul_assoc, invOf_mul_self, Matrix.one_mul]
      have := congrFun (congrFun hmul i) c
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply] using this
    have hc := congrArg (Matrix.mulVec (⅟E0)) hmat_l
    rw [hcol_eq, Matrix.mulVec_sum] at hc
    simpa only [Matrix.mulVec_smul, hcol_eq] using hc
  have hrW_le_st0 : rW ≤ st0.curRow := by
    have hsub : Submodule.span ℚ (Set.range (fun l : Fin rW => fun i : Fin m => M i ⟨l.val, lt_of_lt_of_le l.isLt hrW⟩)) ≤
        Submodule.span ℚ (Set.range (fun s : Fin st0.curRow => fun i : Fin m => M i (piv0 s))) := by
      rw [Submodule.span_le]
      rintro _ ⟨l, rfl⟩
      dsimp only
      rw [hcol0_span l]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
    have hfr := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hind, Fintype.card_fin] at hfr
    have h2 : Module.finrank ℚ (Submodule.span ℚ (Set.range (fun s : Fin st0.curRow => fun i : Fin m => M i (piv0 s)))) ≤
        st0.curRow := by
      have hcard : (Set.range (fun s : Fin st0.curRow => fun i : Fin m => M i (piv0 s))).finrank ℚ ≤
          Fintype.card (Fin st0.curRow) := finrank_range_le_card _
      simpa only [Set.finrank, Fintype.card_fin] using hcard
    omega
  have hpiv0_inj : Function.Injective piv0 := by
    intro s₁ s₂ h
    have h2 : st0.mat ⟨s₁.val, lt_of_lt_of_le s₁.isLt st0.curRow_le⟩ (piv0 s₂) = if s₁ = s₂ then 1 else 0 :=
      hJ0_id s₁ s₂
    rw [← h, hJ0_id s₁ s₁, if_pos rfl] at h2
    by_contra hne
    rw [if_neg hne] at h2
    exact one_ne_zero h2
  have hst0_le : st0.curRow ≤ rW := by
    have hinj : Function.Injective (fun s : Fin st0.curRow => (⟨(piv0 s).val, hJ0_lt s⟩ : Fin rW)) := by
      intro a b hab
      exact hpiv0_inj (Fin.ext (congrArg (fun x : Fin rW => x.val) hab))
    simpa using Fintype.card_le_of_injective _ hinj
  have hst0_eq : st0.curRow = rW := Nat.le_antisymm hst0_le hrW_le_st0
  have htake_rref : ∀ a (ha : a ≤ ncols),
      rrefRunMath M a = ((List.finRange ncols).take a).foldl rrefStepMath (rrefInitMath M) := by
    intro a ha
    unfold rrefRunMath
    have hmap : (List.finRange (min a ncols)).map
        (fun c : Fin (min a ncols) => (⟨c.val, lt_of_lt_of_le c.isLt (Nat.min_le_right _ _)⟩ : Fin ncols)) =
        (List.finRange ncols).take a := by
      apply List.ext_getElem
      · simp [min_eq_left ha]
      · intro i hi1 hi2
        simp [min_eq_left ha]
    rw [← hmap, List.foldl_map]
  have hfold_gen : ∀ k (hk : rW ≤ k) (hk_le : k ≤ ncols),
      let st := ((List.finRange ncols).take k).foldl rrefStepMath (rrefInitMath M)
      ∃ h_cur : rW ≤ st.curRow,
        (∀ l : Fin rW, (st.pivCols[l.val]'(Nat.lt_of_lt_of_le l.isLt (by rw [st.pivLen]; exact h_cur))).val < rW) ∧
        (∀ s : Fin st.curRow, rW ≤ s.val →
          rW ≤ (st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)).val) := by
    intro k hk hk_le
    induction k, hk using Nat.le_induction with
    | base =>
      rw [← htake_rref rW hrW]
      refine ⟨hrW_le_st0, ?_, fun s hs => by have hs_lt : s.val < st0.curRow := s.isLt; omega⟩
      intro l
      exact hJ0_lt ⟨l.val, lt_of_lt_of_le l.isLt hrW_le_st0⟩
    | succ k hk ih =>
      obtain ⟨ih_cur, ih_pref, ih_ge⟩ := ih (Nat.le_of_lt hk_le)
      have htake_succ : (List.finRange ncols).take (k + 1) =
          (List.finRange ncols).take k ++ [⟨k, hk_le⟩] := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left hk_le, Nat.min_eq_left (Nat.le_of_lt hk_le)]
        · intro i hi1 hi2
          rw [List.getElem_take]
          by_cases hik : i < k
          · simp [List.getElem_append_left, List.getElem_take, Nat.min_eq_left (Nat.le_of_lt hk_le), hik]
          · have hieq : i = k := by simp [Nat.min_eq_left hk_le] at hi1; omega
            subst hieq
            simp [List.getElem_append_right, Nat.min_eq_left (Nat.le_of_lt hk_le)]
      rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      set st_prev := ((List.finRange ncols).take k).foldl rrefStepMath (rrefInitMath M)
      dsimp only [rrefStepMath]
      split
      · exact ⟨ih_cur, ih_pref, ih_ge⟩
      · dsimp only
        refine ⟨Nat.le_succ_of_le ih_cur, ?_, ?_⟩
        · intro l
          have hlt_prev : l.val < st_prev.pivCols.length := by rw [st_prev.pivLen]; omega
          simp only [List.getElem_append_left hlt_prev]
          exact ih_pref l
        · intro s hs
          by_cases hs_old : s.val < st_prev.curRow
          · have hlt_prev : s.val < st_prev.pivCols.length := by rw [st_prev.pivLen]; omega
            simp only [List.getElem_append_left hlt_prev]
            exact ih_ge ⟨s.val, hs_old⟩ hs
          · have hs_eq : s.val = st_prev.curRow := by omega
            have hge_prev : st_prev.pivCols.length ≤ s.val := by rw [st_prev.pivLen]; omega
            rw [List.getElem_append_right hge_prev]
            simp [hs_eq, st_prev.pivLen, hk]
  have hres := hfold_gen ncols hrW le_rfl
  rwa [← htake_rref ncols le_rfl] at hres

/-! ### Shared Polynomial-Time Pencil Basis Engine (`ratPencilBasisWord`) -/

private def ratStageNullEntryCand (q : Word) : Word :=
  let arg := fst q
  let cidxU := sndWord q
  let ws := fst4 arg
  let wn := snd4 arg
  let wA := thd4 arg
  let ridx_wB := fth4 arg
  let ridxU := fst ridx_wB
  let wB := sndWord ridx_wB
  let q1 := natDivModWord (unaryToEncodeNatWord ridxU) (unaryToEncodeNatWord wn)
  let tNat := fst q1
  let jU := natToUnaryBoundedWord wn (sndWord q1)
  let q2 := natDivModWord (unaryToEncodeNatWord cidxU) (unaryToEncodeNatWord ws)
  let kNat := fst q2
  let iU := natToUnaryBoundedWord ws (sndWord q2)
  if natEqWord kNat tNat == [true] then
    listGetWord jU (listGetWord iU wB)
  else if natEqWord kNat (natAddWord tNat (encodeNat 1)) == [true] then
    ratNegWord (listGetWord jU (listGetWord iU wA))
  else
    encodeRat 0

private theorem polyTime_ratStageNullEntryCand (kit : PolyTimeKit) :
    TMPolyTime ratStageNullEntryCand := by
  let fws := polyTime_fst4 kit kit.fst
  let fwn := polyTime_snd4 kit kit.fst
  let fwA := polyTime_thd4 kit kit.fst
  let frB := polyTime_fth4 kit kit.fst
  let fridx := kit.comp kit.fst frB
  let fwB := kit.comp kit.snd frB
  let fq1 := polyTime_natDivMod kit (polyTime_unaryToEncodeNat kit fridx) (polyTime_unaryToEncodeNat kit fwn)
  let ftNat := kit.comp kit.fst fq1
  let fjU := polyTime_natToUnaryBounded kit fwn (kit.comp kit.snd fq1)
  let fq2 := polyTime_natDivMod kit (polyTime_unaryToEncodeNat kit kit.snd) (polyTime_unaryToEncodeNat kit fws)
  let fkNat := kit.comp kit.fst fq2
  let fiU := polyTime_natToUnaryBounded kit fws (kit.comp kit.snd fq2)
  let fb1 := kit.wordEq (polyTime_natEq kit fkNat ftNat) (kit.const [true])
  let fb2 := kit.wordEq (polyTime_natEq kit fkNat (polyTime_natAdd kit ftNat (kit.const (encodeNat 1)))) (kit.const [true])
  let fv1 := polyTime_listGet kit fjU (polyTime_listGet kit fiU fwB)
  let fv2 := polyTime_ratNeg kit (polyTime_listGet kit fjU (polyTime_listGet kit fiU fwA))
  refine tmpoly_congr (fun q => ?_) (kit.ite fb1 fv1 (kit.ite fb2 fv2 (kit.const (encodeRat 0))))
  unfold ratStageNullEntryCand
  dsimp only
  simp only [not_isEmpty_ite_bool]

private def ratStageNullRowCand (p : Word) : Word :=
  let arg := fst p
  let ridxU := sndWord p
  let ws := fst4 arg
  let wn := snd4 arg
  let wA := thd4 arg
  let wB := fth4 arg
  let wcolsK := unaryMulWord (true :: wn) ws
  ofFnUnaryWithWord ratStageNullEntryCand wcolsK (pair4 ws wn wA (pair ridxU wB))

private theorem polyTime_ratStageNullRowCand (kit : PolyTimeKit) :
    TMPolyTime ratStageNullRowCand :=
  let fws := polyTime_fst4 kit kit.fst
  let fwn := polyTime_snd4 kit kit.fst
  let fwA := polyTime_thd4 kit kit.fst
  let fwB := polyTime_fth4 kit kit.fst
  let fwcolsK := polyTime_unaryMul kit (kit.comp (kit.cons true) fwn) fws
  polyTime_ofFnUnaryWith2 kit (polyTime_ratStageNullEntryCand kit) fwcolsK
    (polyTime_pair4 kit fws fwn fwA (kit.pair_fun kit.snd fwB))

/-- Build the `((n + 1) * n) × ((n + 1) * s)` block bidiagonal matrix `K` whose kernel
projects via `Aᵀ a₀` onto `W A B n`. -/
def ratStageNullMatrixWord (ws wn wA wB : Word) : Word :=
  let wrowsK := unaryMulWord (true :: wn) wn
  ofFnUnaryWithWord ratStageNullRowCand wrowsK (pair4 ws wn wA wB)

theorem polyTime_ratStageNullMatrix (kit : PolyTimeKit) {fs fn fA fB : Word → Word}
    (hs : TMPolyTime fs) (hn : TMPolyTime fn) (hA : TMPolyTime fA) (hB : TMPolyTime fB) :
    TMPolyTime (fun x => ratStageNullMatrixWord (fs x) (fn x) (fA x) (fB x)) :=
  polyTime_ofFnUnaryWith2 kit (polyTime_ratStageNullRowCand kit)
    (polyTime_unaryMul kit (kit.comp (kit.cons true) hn) hn)
    (polyTime_pair4 kit hs hn hA hB)

private def ratKerEntryCand (q : Word) : Word :=
  let arg := fst q
  let jU := sndWord q
  let cU := fst3 arg
  let pivColsK := snd3 arg
  let matK := thd3 arg
  if jU == cU then encodeRat 1
  else
    let fj := listFindIdxWord jU pivColsK
    if fj.isEmpty then encodeRat 0
    else ratNegWord (listGetWord cU (listGetWord fj.tail matK))

private theorem polyTime_ratKerEntryCand (kit : PolyTimeKit) : TMPolyTime ratKerEntryCand :=
  let fcU := polyTime_fst3 kit kit.fst
  let fpiv := polyTime_snd3 kit kit.fst
  let fmat := polyTime_thd3 kit kit.fst
  let fjU := kit.snd
  let ffj := polyTime_listFindIdx kit fjU fpiv
  let fneg := polyTime_ratNeg kit (polyTime_listGet kit fcU (polyTime_listGet kit (kit.comp kit.tail ffj) fmat))
  tmpoly_congr (fun q => by unfold ratKerEntryCand; dsimp only; simp only [not_isEmpty_ite_bool])
    (kit.ite (kit.wordEq fjU fcU) (kit.const (encodeRat 1))
      (kit.ite (kit.comp kit.isEmpty ffj) (kit.const (encodeRat 0)) fneg))

private def ratKerRowCand (p : Word) : Word :=
  let arg := fst p
  let cU := sndWord p
  let wcolsK := fst3 arg
  let pivColsK := snd3 arg
  let matK := thd3 arg
  let fc := listFindIdxWord cU pivColsK
  if fc.isEmpty then
    ofFnUnaryWithWord ratKerEntryCand wcolsK (pair3 cU pivColsK matK)
  else
    ofFnUnaryWord (fun _ => encodeRat 0) wcolsK

private theorem polyTime_ratKerRowCand (kit : PolyTimeKit) : TMPolyTime ratKerRowCand :=
  let fwcols := polyTime_fst3 kit kit.fst
  let fpiv := polyTime_snd3 kit kit.fst
  let fmat := polyTime_thd3 kit kit.fst
  let fcU := kit.snd
  let hzeros := polyTime_ofFnUnary kit (kit.const (encodeRat 0)) fwcols
  let hvecs := polyTime_ofFnUnaryWith2 kit (polyTime_ratKerEntryCand kit) fwcols
    (polyTime_pair3 kit fcU fpiv fmat)
  tmpoly_congr (fun p => by unfold ratKerRowCand; dsimp only; simp only [not_isEmpty_ite_bool])
    (kit.ite (kit.comp kit.isEmpty (polyTime_listFindIdx kit fcU fpiv)) hvecs hzeros)

/-- Build `kerVecs` (`colsK × colsK`, where row `c` is `rrefKerVec K c`). -/
def ratKerVecsWord (wcolsK wpivK wmatK : Word) : Word :=
  ofFnUnaryWithWord ratKerRowCand wcolsK (pair3 wcolsK wpivK wmatK)

theorem polyTime_ratKerVecs (kit : PolyTimeKit) {fcols fpiv fmat : Word → Word}
    (hcols : TMPolyTime fcols) (hpiv : TMPolyTime fpiv) (hmat : TMPolyTime fmat) :
    TMPolyTime (fun x => ratKerVecsWord (fcols x) (fpiv x) (fmat x)) :=
  polyTime_ofFnUnaryWith2 kit (polyTime_ratKerRowCand kit) hcols (polyTime_pair3 kit hcols hpiv hmat)

private def ratKerTopRowCand (p : Word) : Word :=
  let wker := fst (fst p)
  let wcolsK := sndWord (fst p)
  let iU := sndWord p
  ofFnUnaryWithWord (fun q => listGetWord (fst (fst q)) (listGetWord (sndWord q) (sndWord (fst q))))
    wcolsK (pair iU wker)

private theorem polyTime_ratKerTopRowCand (kit : PolyTimeKit) : TMPolyTime ratKerTopRowCand :=
  let hcell : TMPolyTime (fun q => listGetWord (fst (fst q)) (listGetWord (sndWord q) (sndWord (fst q)))) :=
    polyTime_listGet kit (kit.comp kit.fst kit.fst)
      (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
  polyTime_ofFnUnaryWith2 kit hcell (kit.comp kit.snd kit.fst)
    (kit.pair_fun kit.snd (kit.comp kit.fst kit.fst))

private def ratFWEntryCoeffCand (r : Word) : Word :=
  let arg := fst r
  let kU := sndWord r
  let ws := fst3 arg
  let iU := snd3 arg
  let wkerRow := thd3 arg
  let widx := natToUnaryBoundedWord (listLengthUnaryWord wkerRow)
    (natAddWord (natMulWord (unaryToEncodeNatWord kU) (unaryToEncodeNatWord ws)) (unaryToEncodeNatWord iU))
  let val := listGetWord widx wkerRow
  if headBit (unaryToEncodeNatWord kU) then ratNegWord val else val

private theorem polyTime_ratFWEntryCoeffCand (kit : PolyTimeKit) :
    TMPolyTime ratFWEntryCoeffCand := by
  let fws := polyTime_fst3 kit kit.fst
  let fiU := polyTime_snd3 kit kit.fst
  let frow := polyTime_thd3 kit kit.fst
  let fkU := kit.snd
  let fkN := polyTime_unaryToEncodeNat kit fkU
  let fwidx := polyTime_natToUnaryBounded kit (polyTime_listLengthUnary kit frow)
    (polyTime_natAdd kit (polyTime_natMul kit fkN (polyTime_unaryToEncodeNat kit fws))
      (polyTime_unaryToEncodeNat kit fiU))
  let fval := polyTime_listGet kit fwidx frow
  refine tmpoly_congr (fun r => ?_)
    (kit.ite (polyTime_headBitWord kit fkN) (polyTime_ratNeg kit fval) fval)
  unfold ratFWEntryCoeffCand
  dsimp only
  cases headBit (unaryToEncodeNatWord (sndWord r)) <;> rfl

private def ratFWEntryCand (q : Word) : Word :=
  let arg := fst q
  let iU := sndWord q
  let wn := fst3 arg
  let ws := snd3 arg
  let wkerRow := thd3 arg
  ofFnUnaryWithWord ratFWEntryCoeffCand (true :: wn) (pair3 ws iU wkerRow)

private theorem polyTime_ratFWEntryCand (kit : PolyTimeKit) : TMPolyTime ratFWEntryCand :=
  let fwn := polyTime_fst3 kit kit.fst
  let fws := polyTime_snd3 kit kit.fst
  let frow := polyTime_thd3 kit kit.fst
  polyTime_ofFnUnaryWith2 kit (polyTime_ratFWEntryCoeffCand kit) (kit.comp (kit.cons true) fwn)
    (polyTime_pair3 kit fws kit.snd frow)

private def ratFWRowCand (p : Word) : Word :=
  let arg := fst p
  let lU := sndWord p
  let wn := fst4 arg
  let ws := snd4 arg
  let wpivU := thd4 arg
  let wker := fth4 arg
  let cU := listGetWord lU wpivU
  let wkerRow := listGetWord cU wker
  ofFnUnaryWithWord ratFWEntryCand ws (pair3 wn ws wkerRow)

private theorem polyTime_ratFWRowCand (kit : PolyTimeKit) : TMPolyTime ratFWRowCand :=
  let fwn := polyTime_fst4 kit kit.fst
  let fws := polyTime_snd4 kit kit.fst
  let fpivU := polyTime_thd4 kit kit.fst
  let fker := polyTime_fth4 kit kit.fst
  let fcU := polyTime_listGet kit kit.snd fpivU
  let frow := polyTime_listGet kit fcU fker
  polyTime_ofFnUnaryWith2 kit (polyTime_ratFWEntryCand kit) fws (polyTime_pair3 kit fwn fws frow)

private def ratCWRowCand (p : Word) : Word :=
  let arg := fst p
  let lU := sndWord p
  let wn := fst3 arg
  let wpivU := snd3 arg
  let wU0 := thd3 arg
  let cU := listGetWord lU wpivU
  ofFnUnaryWithWord (fun q => listGetWord (fst (fst q)) (listGetWord (sndWord q) (sndWord (fst q))))
    wn (pair cU wU0)

private theorem polyTime_ratCWRowCand (kit : PolyTimeKit) : TMPolyTime ratCWRowCand :=
  let fwn := polyTime_fst3 kit kit.fst
  let fpivU := polyTime_snd3 kit kit.fst
  let fwU0 := polyTime_thd3 kit kit.fst
  let fcU := polyTime_listGet kit kit.snd fpivU
  let hcell : TMPolyTime (fun q => listGetWord (fst (fst q)) (listGetWord (sndWord q) (sndWord (fst q)))) :=
    polyTime_listGet kit (kit.comp kit.fst kit.fst)
      (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
  polyTime_ofFnUnaryWith2 kit hcell fwn (kit.pair_fun fcU fwU0)

private def ratEQConstRowCand (p : Word) : Word :=
  let wCW := fst p
  let lU := sndWord p
  listMapWord (fun q => encodeList id [q, encodeRat 0]) (listGetWord lU wCW)

private theorem polyTime_ratEQConstRowCand (kit : PolyTimeKit) : TMPolyTime ratEQConstRowCand :=
  let hpoly : TMPolyTime (fun q => encodeList id [q, encodeRat 0]) :=
    kit.pair_fun kit.id (kit.pair_fun (kit.const (encodeRat 0)) (kit.const []))
  polyTime_listMap kit hpoly (polyTime_listGet kit kit.snd kit.fst)

private def ratEQSlopeRowCand (p : Word) : Word :=
  let wA := fst (fst p)
  let wB := sndWord (fst p)
  let pickU := sndWord p
  let rowA := listGetWord pickU wA
  let rowB := listGetWord pickU wB
  ofFnUnaryWithWord (fun q => encodeList id [listGetWord (sndWord q) (fst (fst q)), listGetWord (sndWord q) (sndWord (fst q))])
    (listLengthUnaryWord rowA) (pair rowA rowB)

private theorem polyTime_ratEQSlopeRowCand (kit : PolyTimeKit) : TMPolyTime ratEQSlopeRowCand :=
  let frowA := polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst)
  let frowB := polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)
  let hcell : TMPolyTime (fun q =>
      encodeList id [listGetWord (sndWord q) (fst (fst q)), listGetWord (sndWord q) (sndWord (fst q))]) :=
    kit.pair_fun
      (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst))
      (kit.pair_fun (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)) (kit.const []))
  polyTime_ofFnUnaryWith2 kit hcell (polyTime_listLengthUnary kit frowA) (kit.pair_fun frowA frowB)

private def ratUQSlopeEntryCand (q : Word) : Word :=
  let arg := fst q
  let iU := sndWord q
  let wn := fst arg
  let pickU := sndWord arg
  let zerosTail := ofFnUnaryWord (fun _ => encodeRat 0) wn
  if iU == pickU then pair (encodeRat 1) zerosTail else pair (encodeRat 0) zerosTail

private theorem polyTime_ratUQSlopeEntryCand (kit : PolyTimeKit) :
    TMPolyTime ratUQSlopeEntryCand :=
  let htail := polyTime_ofFnUnary kit (kit.const (encodeRat 0)) (kit.comp kit.fst kit.fst)
  tmpoly_congr (fun q => by unfold ratUQSlopeEntryCand; dsimp only; simp only [not_isEmpty_ite_bool])
    (kit.ite (kit.wordEq kit.snd (kit.comp kit.snd kit.fst))
      (kit.pair_fun (kit.const (encodeRat 1)) htail)
      (kit.pair_fun (kit.const (encodeRat 0)) htail))

private def ratUQSlopeRowCand (p : Word) : Word :=
  let arg := fst p
  let pickU := sndWord p
  let wn := fst arg
  let ws := sndWord arg
  ofFnUnaryWithWord ratUQSlopeEntryCand ws (pair wn pickU)

private theorem polyTime_ratUQSlopeRowCand (kit : PolyTimeKit) : TMPolyTime ratUQSlopeRowCand :=
  polyTime_ofFnUnaryWith2 kit (polyTime_ratUQSlopeEntryCand kit)
    (kit.comp kit.snd kit.fst) (kit.pair_fun (kit.comp kit.fst kit.fst) kit.snd)

private def ratResAJCand (q : Word) : Word :=
  let arg := fst q
  let jU := sndWord q
  let wrowAi := fst4 arg
  let wA := snd4 arg
  let wPick := thd4 arg
  let wc := fth4 arg
  let colPickJ := ofFnUnaryWithWord
    (fun r => listGetWord (fst (fst (fst r)))
      (listGetWord (listGetWord (sndWord r) (sndWord (fst r))) (sndWord (fst (fst r)))))
    (listLengthUnaryWord wPick) (pair (pair jU wA) wPick)
  ratSubWord (listGetWord jU wrowAi) (ratDotWord wc colPickJ)

private theorem polyTime_ratResAJCand (kit : PolyTimeKit) : TMPolyTime ratResAJCand :=
  let frowAi := polyTime_fst4 kit kit.fst
  let fwA := polyTime_snd4 kit kit.fst
  let fwPick := polyTime_thd4 kit kit.fst
  let fwc := polyTime_fth4 kit kit.fst
  let fjU := kit.snd
  let hcolCell : TMPolyTime (fun r =>
      listGetWord (fst (fst (fst r)))
        (listGetWord (listGetWord (sndWord r) (sndWord (fst r))) (sndWord (fst (fst r))))) :=
    polyTime_listGet kit (kit.comp kit.fst (kit.comp kit.fst kit.fst))
      (polyTime_listGet kit
        (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
        (kit.comp kit.snd (kit.comp kit.fst kit.fst)))
  let hcol := polyTime_ofFnUnaryWith2 kit hcolCell (polyTime_listLengthUnary kit fwPick)
    (kit.pair_fun (kit.pair_fun fjU fwA) fwPick)
  polyTime_ratSub kit (polyTime_listGet kit fjU frowAi) (polyTime_ratDot kit fwc hcol)

private def ratVQRowCand (p : Word) : Word :=
  let hdr := fst p
  let iU := sndWord p
  let dims := fst4 hdr
  let wn := fst3 dims
  let wrW := snd3 dims
  let wr := thd3 dims
  let mats := snd4 hdr
  let wMleadT := fst mats
  let wCWT := sndWord mats
  let ab := thd4 hdr
  let wA := fst ab
  let wB := sndWord ab
  let wPick := fth4 hdr
  let wqc := sndWord (ratSolveLinearWord wn wr wMleadT (listGetWord iU wB))
  let wc := ofFnUnaryWithWord (fun r => listGetWord (fst (fst r) ++ sndWord r) (sndWord (fst r)))
    (listLengthUnaryWord wPick) (pair wrW wqc)
  let wresA := ofFnUnaryWithWord ratResAJCand wn (pair4 (listGetWord iU wA) wA wPick wc)
  let wp := sndWord (ratSolveLinearWord wn wrW wCWT wresA)
  let wLeft := ofFnUnaryWithWord
    (fun r => encodeList id [listGetWord (sndWord r) (fst (fst r)), listGetWord (sndWord r) (sndWord (fst r))])
    wrW (pair wp wqc)
  let wRight := listMapWord (fun e => encodeList id [e, encodeRat 0]) wc
  listAppendWord wLeft wRight

private theorem polyTime_ratVQRowCand (kit : PolyTimeKit) : TMPolyTime ratVQRowCand := by
  let fhdr := kit.fst
  let fiU := kit.snd
  let fdims := polyTime_fst4 kit fhdr
  let fwn := polyTime_fst3 kit fdims
  let fwrW := polyTime_snd3 kit fdims
  let fwr := polyTime_thd3 kit fdims
  let fmats := polyTime_snd4 kit fhdr
  let fwMleadT := kit.comp kit.fst fmats
  let fwCWT := kit.comp kit.snd fmats
  let fab := polyTime_thd4 kit fhdr
  let fwA := kit.comp kit.fst fab
  let fwB := kit.comp kit.snd fab
  let fwPick := polyTime_fth4 kit fhdr
  let fwqc := kit.comp kit.snd (polyTime_ratSolveLinear kit fwn fwr fwMleadT (polyTime_listGet kit fiU fwB))
  let fwcCell : TMPolyTime (fun r => listGetWord (fst (fst r) ++ sndWord r) (sndWord (fst r))) :=
    polyTime_listGet kit (kit.append (kit.comp kit.fst kit.fst) kit.snd) (kit.comp kit.snd kit.fst)
  let fwc := polyTime_ofFnUnaryWith2 kit fwcCell (polyTime_listLengthUnary kit fwPick)
    (kit.pair_fun fwrW fwqc)
  let fwresA := polyTime_ofFnUnaryWith2 kit (polyTime_ratResAJCand kit) fwn
    (polyTime_pair4 kit (polyTime_listGet kit fiU fwA) fwA fwPick fwc)
  let fwp := kit.comp kit.snd (polyTime_ratSolveLinear kit fwn fwrW fwCWT fwresA)
  let fLeftCell : TMPolyTime (fun r =>
      encodeList id [listGetWord (sndWord r) (fst (fst r)), listGetWord (sndWord r) (sndWord (fst r))]) :=
    kit.pair_fun (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst))
      (kit.pair_fun (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)) (kit.const []))
  let fwLeft := polyTime_ofFnUnaryWith2 kit fLeftCell fwrW (kit.pair_fun fwp fwqc)
  let fwRight := polyTime_listMap kit
    (kit.pair_fun kit.id (kit.pair_fun (kit.const (encodeRat 0)) (kit.const []))) fwc
  exact polyTime_listAppend kit fwLeft fwRight

/-- Constructive polynomial-time Pencil Basis engine:
for valid `ws = unary s`, `wn = unary n`, `wA = encodeFinMatrix encodeRat A`, `wB = encodeFinMatrix encodeRat B`,
outputs `pair4 wr (pair3 wEQ wUQ wVQ) wI []` where `(r, E_Q, U_Q, V_Q, I)` is a full
rational degree-1 row basis factorization with nonzero minor `(E_Q.submatrix id I).det ≠ 0`. -/
def ratPencilBasisWord (ws wn wA wB : Word) : Word :=
  let wK := ratStageNullMatrixWord ws wn wA wB
  let wrowsK := unaryMulWord (true :: wn) wn
  let wcolsK := unaryMulWord (true :: wn) ws
  let stK := ratRREFWord wrowsK wcolsK wK
  let wpivK := snd3 stK
  let wmatK := thd3 stK
  let wKer := ratKerVecsWord wcolsK wpivK wmatK
  let wKerTop := ofFnUnaryWithWord ratKerTopRowCand ws (pair wKer wcolsK)
  let wAT := matTransposeWord wn wA
  let wU0 := ratMatMulWord wcolsK wAT wKerTop
  let stU := ratRREFWord wn wcolsK wU0
  let wrW := fst3 stU
  let wpivU := snd3 stU
  let wCW := ofFnUnaryWithWord ratCWRowCand wrW (pair3 wn wpivU wU0)
  let wFW := ofFnUnaryWithWord ratFWRowCand wrW (pair4 wn ws wpivU wKer)
  let wMcatT := listAppendWord wCW wB
  let wMcat := matTransposeWord wn wMcatT
  let stC := ratRREFWord wn (wrW ++ ws) wMcat
  let wr := fst3 stC
  let wpivC := snd3 stC
  let wkappa := unarySubWord wr wrW
  let wPick := ofFnUnaryWithWord
    (fun q => unarySubWord (listGetWord (fst (fst q) ++ sndWord q) (sndWord (fst q))) (fst (fst q)))
    wkappa (pair wrW wpivC)
  let wEQ_top := ofFnUnaryWithWord ratEQConstRowCand wrW wCW
  let wEQ_bot := ofFnUnaryWithWord
    (fun q => ratEQSlopeRowCand (pair (fst (fst q)) (listGetWord (sndWord q) (sndWord (fst q)))))
    wkappa (pair (pair wA wB) wPick)
  let wEQ := listAppendWord wEQ_top wEQ_bot
  let wUQ_bot := ofFnUnaryWithWord
    (fun q => ratUQSlopeRowCand (pair (fst (fst q)) (listGetWord (sndWord q) (sndWord (fst q)))))
    wkappa (pair (pair wn ws) wPick)
  let wUQ := listAppendWord wFW wUQ_bot
  let wMlead := listAppendWord wCW
    (ofFnUnaryWithWord (fun q => listGetWord (listGetWord (sndWord q) (sndWord (fst q))) (fst (fst q)))
      wkappa (pair wB wPick))
  let wMleadT := matTransposeWord wn wMlead
  let wCWT := matTransposeWord wn wCW
  let wVQ := ofFnUnaryWithWord ratVQRowCand ws
    (pair4 (pair3 wn wrW wr) (pair wMleadT wCWT) (pair wA wB) wPick)
  let stL := ratRREFWord wr wn wMlead
  let wI := snd3 stL
  pair4 wr (pair3 wEQ wUQ wVQ) wI []

theorem polyTime_ratPencilBasis (kit : PolyTimeKit) {fs fn fA fB : Word → Word}
    (hs : TMPolyTime fs) (hn : TMPolyTime fn) (hA : TMPolyTime fA) (hB : TMPolyTime fB) :
    TMPolyTime (fun x => ratPencilBasisWord (fs x) (fn x) (fA x) (fB x)) := by
  let fwK := polyTime_ratStageNullMatrix kit hs hn hA hB
  let fwrowsK := polyTime_unaryMul kit (kit.comp (kit.cons true) hn) hn
  let fwcolsK := polyTime_unaryMul kit (kit.comp (kit.cons true) hn) hs
  let fstK := polyTime_ratRREF kit fwrowsK fwcolsK fwK
  let fwpivK := polyTime_snd3 kit fstK
  let fwmatK := polyTime_thd3 kit fstK
  let fwKer := polyTime_ratKerVecs kit fwcolsK fwpivK fwmatK
  let fwKerTop := polyTime_ofFnUnaryWith2 kit (polyTime_ratKerTopRowCand kit) hs
    (kit.pair_fun fwKer fwcolsK)
  let fwAT := polyTime_matTranspose kit hn hA
  let fwU0 := polyTime_ratMatMul kit fwcolsK fwAT fwKerTop
  let fstU := polyTime_ratRREF kit hn fwcolsK fwU0
  let fwrW := polyTime_fst3 kit fstU
  let fwpivU := polyTime_snd3 kit fstU
  let fwCW := polyTime_ofFnUnaryWith2 kit (polyTime_ratCWRowCand kit) fwrW
    (polyTime_pair3 kit hn fwpivU fwU0)
  let fwFW := polyTime_ofFnUnaryWith2 kit (polyTime_ratFWRowCand kit) fwrW
    (polyTime_pair4 kit hn hs fwpivU fwKer)
  let fwMcatT := polyTime_listAppend kit fwCW hB
  let fwMcat := polyTime_matTranspose kit hn fwMcatT
  let fstC := polyTime_ratRREF kit hn (kit.append fwrW hs) fwMcat
  let fwr := polyTime_fst3 kit fstC
  let fwpivC := polyTime_snd3 kit fstC
  let fwkappa := polyTime_unarySub kit fwr fwrW
  let fpickCell : TMPolyTime (fun q =>
      unarySubWord (listGetWord (fst (fst q) ++ sndWord q) (sndWord (fst q))) (fst (fst q))) :=
    polyTime_unarySub kit
      (polyTime_listGet kit (kit.append (kit.comp kit.fst kit.fst) kit.snd) (kit.comp kit.snd kit.fst))
      (kit.comp kit.fst kit.fst)
  let fwPick := polyTime_ofFnUnaryWith2 kit fpickCell fwkappa (kit.pair_fun fwrW fwpivC)
  let fwEQ_top := polyTime_ofFnUnaryWith2 kit (polyTime_ratEQConstRowCand kit) fwrW fwCW
  let fwEQ_bot := polyTime_ofFnUnaryWith2 kit
    (kit.comp (polyTime_ratEQSlopeRowCand kit)
      (kit.pair_fun (kit.comp kit.fst kit.fst)
        (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))))
    fwkappa (kit.pair_fun (kit.pair_fun hA hB) fwPick)
  let fwEQ := polyTime_listAppend kit fwEQ_top fwEQ_bot
  let fwUQ_bot := polyTime_ofFnUnaryWith2 kit
    (kit.comp (polyTime_ratUQSlopeRowCand kit)
      (kit.pair_fun (kit.comp kit.fst kit.fst)
        (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))))
    fwkappa (polyTime_pair3 kit hn hs fwPick |> fun _ => kit.pair_fun (kit.pair_fun hn hs) fwPick)
  let fwUQ := polyTime_listAppend kit fwFW fwUQ_bot
  let fwMlead := polyTime_listAppend kit fwCW
    (polyTime_ofFnUnaryWith2 kit
      (polyTime_listGet kit (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
        (kit.comp kit.fst kit.fst))
      fwkappa (kit.pair_fun hB fwPick))
  let fwMleadT := polyTime_matTranspose kit hn fwMlead
  let fwCWT := polyTime_matTranspose kit hn fwCW
  let fwVQ := polyTime_ofFnUnaryWith2 kit (polyTime_ratVQRowCand kit) hs
    (polyTime_pair4 kit (polyTime_pair3 kit hn fwrW fwr) (kit.pair_fun fwMleadT fwCWT)
      (kit.pair_fun hA hB) fwPick)
  let fstL := polyTime_ratRREF kit fwr hn fwMlead
  let fwI := polyTime_snd3 kit fstL
  exact polyTime_pair4 kit fwr (polyTime_pair3 kit fwEQ fwUQ fwVQ) fwI (kit.const [])

/-! ### Correctness of `ratPencilBasisWord` -/

private theorem headBit_encodeNat (k : ℕ) :
    headBit (encodeNat k) = decide (k % 2 = 1) := by
  unfold encodeNat natToBits
  rfl

private def blkEquiv (a b : ℕ) : Fin a × Fin b ≃ Fin (a * b) where
  toFun p := ⟨p.1.val * b + p.2.val, by
    have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 p.2)
    have h1 : p.1.val + 1 ≤ a := p.1.isLt
    have h2 : (p.1.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega⟩
  invFun idx :=
    have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by subst h; simp at idx; exact Fin.elim0 idx)
    (⟨idx.val / b, Nat.div_lt_of_lt_mul (Nat.mul_comm a b ▸ idx.isLt)⟩,
     ⟨idx.val % b, Nat.mod_lt _ hb⟩)
  left_inv p := by
    ext <;> dsimp only
    · have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by subst h; exact Fin.elim0 p.2)
      rw [Nat.add_comm (p.1.val * b), Nat.add_mul_div_right _ _ hb, Nat.div_eq_of_lt p.2.isLt, Nat.zero_add]
    · rw [Nat.add_comm (p.1.val * b), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
  right_inv idx := by
    ext; dsimp only
    rw [Nat.mul_comm, Nat.div_add_mod]

private def stageNullMat {s n : ℕ} (A B : Matrix (Fin s) (Fin n) ℚ) :
    Matrix (Fin ((n + 1) * n)) (Fin ((n + 1) * s)) ℚ :=
  Matrix.of fun ridx cidx =>
    let p := (blkEquiv (n + 1) n).symm ridx
    let q := (blkEquiv (n + 1) s).symm cidx
    if q.1.val = p.1.val then B q.2 p.2
    else if q.1.val = p.1.val + 1 then -A q.2 p.2
    else 0

private theorem encodeFinVec_eq_finRange {α : Type} (enc : α → Word) {n : ℕ} (v : Fin n → α) :
    encodeFinVec enc v = encodeList id ((List.finRange n).map (fun i => enc (v i))) := by
  rw [encodeFinVec_eq_encodeList_id, List.ofFn_eq_map]

private theorem encodeFinMatrix_eq_finRange {α : Type} (enc : α → Word) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) α) :
    encodeFinMatrix enc M =
      encodeList id ((List.finRange m).map (fun i => encodeFinVec enc (M i))) := by
  rw [encodeFinMatrix_eq_encodeList_id, List.ofFn_eq_map]
  congr 1
  apply List.ext_getElem <;> simp [encodeFinVec_eq_encodeList_id, List.ofFn_eq_map]

private theorem listGetWord_encodeFinVec {α : Type} (enc : α → Word) {n : ℕ}
    (v : Fin n → α) (j : Fin n) :
    listGetWord (unary j.val) (encodeFinVec enc v) = enc (v j) := by
  rw [encodeFinVec_eq_finRange, listGetWord_encodeList j.val _ (by simp [j.isLt]),
    List.getElem_map, List.getElem_finRange]
  rfl

private theorem listGetWord_encodeFinMatrix {α : Type} (enc : α → Word) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) α) (i : Fin m) :
    listGetWord (unary i.val) (encodeFinMatrix enc M) = encodeFinVec enc (M i) := by
  rw [encodeFinMatrix_eq_finRange, listGetWord_encodeList i.val _ (by simp [i.isLt]),
    List.getElem_map, List.getElem_finRange]
  rfl

private theorem ratStageNullMatrixWord_encode {s n : ℕ} (A B : Matrix (Fin s) (Fin n) ℚ) :
    ratStageNullMatrixWord (unary s) (unary n)
      (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B) =
      encodeFinMatrix encodeRat (stageNullMat A B) := by
  unfold ratStageNullMatrixWord
  have htrue : true :: unary n = unary (n + 1) := (List.replicate_succ).symm
  rw [htrue, unaryMulWord_unary, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeFinMatrix_eq_finRange]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro ridx _
  unfold ratStageNullRowCand
  dsimp only
  rw [sndWord_pair, fst_pair, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
    htrue, unaryMulWord_unary, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeFinVec_eq_finRange]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro cidx _
  unfold ratStageNullEntryCand
  dsimp only
  rw [sndWord_pair, fst_pair, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
    fst_pair, sndWord_pair, unaryToEncodeNatWord_unary, unaryToEncodeNatWord_unary,
    unaryToEncodeNatWord_unary, unaryToEncodeNatWord_unary,
    natDivModWord_encodeNat, natDivModWord_encodeNat, fst_pair, sndWord_pair,
    fst_pair, sndWord_pair]
  have hn : 0 < n := Nat.pos_of_ne_zero (fun h => by subst h; simp at ridx; exact Fin.elim0 ridx)
  have hs : 0 < s := Nat.pos_of_ne_zero (fun h => by subst h; simp at cidx; exact Fin.elim0 cidx)
  have hr_mod : ridx.val % n ≤ n := (Nat.mod_lt _ hn).le
  have hc_mod : cidx.val % s ≤ s := (Nat.mod_lt _ hs).le
  rw [natToUnaryBoundedWord_eq n (ridx.val % n) hr_mod,
    natToUnaryBoundedWord_eq s (cidx.val % s) hc_mod]
  have hj_lt : ridx.val % n < n := Nat.mod_lt _ hn
  have hi_lt : cidx.val % s < s := Nat.mod_lt _ hs
  let j : Fin n := ⟨ridx.val % n, hj_lt⟩
  let i : Fin s := ⟨cidx.val % s, hi_lt⟩
  rw [show unary (ridx.val % n) = unary j.val from rfl,
    show unary (cidx.val % s) = unary i.val from rfl,
    listGetWord_encodeFinMatrix encodeRat, listGetWord_encodeFinMatrix encodeRat,
    listGetWord_encodeFinVec encodeRat, listGetWord_encodeFinVec encodeRat]
  rw [natEqWord_encodeNat, natAddWord_encodeNat, natEqWord_encodeNat]
  change (if boolWord (decide (cidx.val / s = ridx.val / n)) == [true] then
      encodeRat (B i j)
    else if boolWord (decide (cidx.val / s = ridx.val / n + 1)) == [true] then
      ratNegWord (encodeRat (A i j))
    else encodeRat 0) = encodeRat (stageNullMat A B ridx cidx)
  rw [ratNegWord_encodeRat]
  unfold stageNullMat blkEquiv
  dsimp only [Matrix.of_apply]
  by_cases h1 : cidx.val / s = ridx.val / n
  · simp [h1, boolWord, i, j]
  · by_cases h2 : cidx.val / s = ridx.val / n + 1
    · simp [h1, h2, boolWord, i, j]
    · simp [h1, h2, boolWord]

private def vBlk {s n : ℕ} (v : Fin ((n + 1) * s) → ℚ) (k : Fin (n + 1)) (i : Fin s) : ℚ :=
  v (blkEquiv (n + 1) s (k, i))

private theorem stageNullMat_mulVec_apply {s n : ℕ} (A B : Matrix (Fin s) (Fin n) ℚ)
    (v : Fin ((n + 1) * s) → ℚ) (t : Fin (n + 1)) (j : Fin n) :
    Matrix.mulVec (stageNullMat A B) v (blkEquiv (n + 1) n (t, j)) =
      if h : t.val < n then
        Matrix.vecMulLinear B (vBlk v t) j -
          Matrix.vecMulLinear A (vBlk v ⟨t.val + 1, by omega⟩) j
      else
        Matrix.vecMulLinear B (vBlk v (Fin.last n)) j := by
  rw [Matrix.mulVec, dotProduct, ← (blkEquiv (n + 1) s).sum_comp]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ k : Fin (n + 1), ∀ i : Fin s,
      stageNullMat A B (blkEquiv (n + 1) n (t, j)) (blkEquiv (n + 1) s (k, i)) *
        v (blkEquiv (n + 1) s (k, i)) =
      (if k = t then vBlk v t i * B i j else 0) +
      (if k.val = t.val + 1 then -(vBlk v k i * A i j) else 0) := by
    intro k i
    unfold stageNullMat
    rw [Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    dsimp only
    by_cases hkt : k = t
    · subst hkt
      have hne : k.val ≠ k.val + 1 := by omega
      simp [hne, vBlk, mul_comm]
    · have hne_val : k.val ≠ t.val := fun h => hkt (Fin.ext h)
      by_cases hkt1 : k.val = t.val + 1
      · simp [hkt, hne_val, hkt1, vBlk, mul_comm]
      · simp [hkt, hne_val, hkt1]
  simp_rw [hterm]
  rw [Finset.sum_congr rfl (fun k _ => Finset.sum_add_distrib), Finset.sum_add_distrib]
  have hfirst : (∑ k : Fin (n + 1), ∑ i : Fin s, if k = t then vBlk v t i * B i j else 0) =
      Matrix.vecMulLinear B (vBlk v t) j := by
    rw [Finset.sum_eq_single t]
    · simp [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct]
    · intro k _ hkt; simp [hkt]
    · intro ht; exact absurd (Finset.mem_univ t) ht
  rw [hfirst]
  by_cases ht : t.val < n
  · rw [dif_pos ht]
    let t1 : Fin (n + 1) := ⟨t.val + 1, by omega⟩
    have hsec : (∑ k : Fin (n + 1), ∑ i : Fin s, if k.val = t.val + 1 then -(vBlk v k i * A i j) else 0) =
        -Matrix.vecMulLinear A (vBlk v t1) j := by
      rw [Finset.sum_eq_single t1]
      · simp [t1, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Finset.sum_neg_distrib]
      · intro k _ hk
        have hne : k.val ≠ t.val + 1 := fun h => hk (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ t1) h
    rw [hsec, sub_eq_add_neg]
  · rw [dif_neg ht]
    have hteq : t.val = n := by omega
    have htlast : t = Fin.last n := Fin.ext (by simp [hteq])
    have hsec : (∑ k : Fin (n + 1), ∑ i : Fin s, if k.val = t.val + 1 then -(vBlk v k i * A i j) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      have hne : k.val ≠ t.val + 1 := by omega
      simp [hne]
    rw [hsec, add_zero, htlast]

private theorem stageNull_pencil_mul_coeff {s n : ℕ} (A B : Matrix (Fin s) (Fin n) ℚ)
    (f : Fin s → Polynomial ℚ) (j : Fin n) (d : ℕ) :
    ((∑ i, f i * SLC.PencilBasis.pencil A B i j).coeff d) =
      (∑ i : Fin s, (f i).coeff d * A i j) +
      (match d with
       | 0 => 0
       | d' + 1 => ∑ i : Fin s, (f i).coeff d' * B i j) := by
  rw [Polynomial.finsetSum_coeff]
  cases d with
  | zero =>
    simp only [SLC.PencilBasis.pencil, Matrix.of_apply, mul_add, Polynomial.coeff_add,
      Polynomial.coeff_mul_C, ← mul_assoc, Polynomial.coeff_mul_X_zero, add_zero]
  | succ d' =>
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [SLC.PencilBasis.pencil, Matrix.of_apply, mul_add, Polynomial.coeff_add,
      Polynomial.coeff_mul_C, ← mul_assoc, Polynomial.coeff_mul_X]

private theorem stageNullMat_attains {s n : ℕ} (A B : Matrix (Fin s) (Fin n) ℚ)
    {v : Fin ((n + 1) * s) → ℚ} (hv : Matrix.mulVec (stageNullMat A B) v = 0) :
    let f : Fin s → Polynomial ℚ := fun i =>
      ∑ k : Fin (n + 1), Polynomial.C ((-1 : ℚ) ^ k.val * vBlk v k i) * Polynomial.X ^ k.val
    (∀ i, (f i).natDegree ≤ n) ∧
    ∀ j, (∑ i, f i * SLC.PencilBasis.pencil A B i j) =
      Polynomial.C (Matrix.vecMulLinear A (vBlk v 0) j) := by
  intro f
  have hdeg : ∀ i, (f i).natDegree ≤ n := by
    intro i
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro k _
    exact Polynomial.natDegree_C_mul_X_pow_le _ _ |>.trans (Nat.lt_succ_iff.mp k.isLt)
  refine ⟨hdeg, fun j => ?_⟩
  have hcoeff_f : ∀ i (d : ℕ), (f i).coeff d =
      if hd : d < n + 1 then (-1 : ℚ) ^ d * vBlk v ⟨d, hd⟩ i else 0 := by
    intro i d
    dsimp only [f]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [Polynomial.coeff_C_mul_X_pow]
    by_cases hd : d < n + 1
    · rw [dif_pos hd, Finset.sum_eq_single ⟨d, hd⟩]
      · simp
      · intro k _ hk
        have hne : d ≠ k.val := fun h => hk (Fin.ext h.symm)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hd]
      apply Finset.sum_eq_zero
      intro k _
      have hne : d ≠ k.val := fun h => hd (h ▸ k.isLt)
      simp [hne]
  ext d
  rw [stageNull_pencil_mul_coeff A B f j d]
  cases d with
  | zero =>
    by_cases hn : 0 < n + 1
    · simp [hcoeff_f, hn, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, mul_comm]
    · omega
  | succ t =>
    rw [Polynomial.coeff_C, if_neg (Nat.succ_ne_zero t)]
    by_cases ht : t < n
    · have ht1 : t + 1 < n + 1 := by omega
      have htn : t < n + 1 := by omega
      have hv_row := congrFun hv (blkEquiv (n + 1) n (⟨t, htn⟩, j))
      rw [stageNullMat_mulVec_apply, dif_pos ht, Pi.zero_apply] at hv_row
      simp only [hcoeff_f _ (t + 1), dif_pos ht1, hcoeff_f _ t, dif_pos htn]
      have hrewrite : (∑ i : Fin s, (-1 : ℚ) ^ (t + 1) * vBlk v ⟨t + 1, ht1⟩ i * A i j) +
          (∑ i : Fin s, (-1 : ℚ) ^ t * vBlk v ⟨t, htn⟩ i * B i j) =
          (-1 : ℚ) ^ t * (Matrix.vecMulLinear B (vBlk v ⟨t, htn⟩) j -
            Matrix.vecMulLinear A (vBlk v ⟨t + 1, ht1⟩) j) := by
        simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Finset.mul_sum,
          pow_succ]
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [hrewrite, hv_row, mul_zero]
    · by_cases htn : t = n
      · have hteq : t = n := htn
        rw [hteq]
        have hv_row := congrFun hv (blkEquiv (n + 1) n (Fin.last n, j))
        have hnot : ¬ (Fin.last n).val < n := by simp
        rw [stageNullMat_mulVec_apply, dif_neg hnot, Pi.zero_apply] at hv_row
        have hnt : ¬ n + 1 < n + 1 := by omega
        have hn1 : n < n + 1 := Nat.lt_succ_self n
        simp only [hcoeff_f _ (n + 1), dif_neg hnt, zero_mul, Finset.sum_const_zero, zero_add,
          hcoeff_f _ n, dif_pos hn1]
        have hrewrite : (∑ i : Fin s, (-1 : ℚ) ^ n * vBlk v ⟨n, hn1⟩ i * B i j) =
            (-1 : ℚ) ^ n * Matrix.vecMulLinear B (vBlk v (Fin.last n)) j := by
          simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          have : (⟨n, hn1⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
          rw [this]; ring
        rw [hrewrite, hv_row, mul_zero]
      · have h1 : ¬ t + 1 < n + 1 := by omega
        have h2 : ¬ t < n + 1 := by omega
        simp [hcoeff_f, h1, h2]

private theorem stageNullMat_of_attains {s n : ℕ} (A B : Matrix (Fin s) (Fin n) ℚ)
    {u : Fin n → ℚ} (hu : u ∈ SLC.PencilBasis.W A B n) :
    ∃ v : Fin ((n + 1) * s) → ℚ,
      Matrix.mulVec (stageNullMat A B) v = 0 ∧
      Matrix.vecMulLinear A (fun i => v (blkEquiv (n + 1) s (0, i))) = u := by
  obtain ⟨f, hf_deg, hf_eq⟩ := SLC.PencilBasis.W_attains A B n u hu
  let v : Fin ((n + 1) * s) → ℚ := fun cidx =>
    let q := (blkEquiv (n + 1) s).symm cidx
    (-1 : ℚ) ^ q.1.val * (f q.2).coeff q.1.val
  have hvBlk : ∀ (k : Fin (n + 1)) (i : Fin s), vBlk v k i = (-1 : ℚ) ^ k.val * (f i).coeff k.val := by
    intro k i
    simp [vBlk, v, Equiv.symm_apply_apply]
  refine ⟨v, ?_, ?_⟩
  · ext ridx
    rw [Pi.zero_apply]
    conv_lhs => rw [← (blkEquiv (n + 1) n).apply_symm_apply ridx]
    rw [stageNullMat_mulVec_apply]
    set t := ((blkEquiv (n + 1) n).symm ridx).1
    set j := ((blkEquiv (n + 1) n).symm ridx).2
    by_cases ht : t.val < n
    · rw [dif_pos ht]
      have hc := congrArg (fun p : Polynomial ℚ => p.coeff (t.val + 1)) (hf_eq j)
      rw [stageNull_pencil_mul_coeff A B f j (t.val + 1), Polynomial.coeff_C,
        if_neg (Nat.succ_ne_zero t.val)] at hc
      dsimp only at hc
      have heq : Matrix.vecMulLinear B (vBlk v t) j -
          Matrix.vecMulLinear A (vBlk v ⟨t.val + 1, by omega⟩) j =
          (-1 : ℚ) ^ t.val * ((∑ i : Fin s, (f i).coeff (t.val + 1) * A i j) +
            ∑ i : Fin s, (f i).coeff t.val * B i j) := by
        simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, hvBlk, Finset.mul_sum,
          pow_succ]
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [heq, hc, mul_zero]
    · rw [dif_neg ht]
      have hc := congrArg (fun p : Polynomial ℚ => p.coeff (n + 1)) (hf_eq j)
      rw [stageNull_pencil_mul_coeff A B f j (n + 1), Polynomial.coeff_C,
        if_neg (Nat.succ_ne_zero n)] at hc
      dsimp only at hc
      have hzero : (∑ i : Fin s, (f i).coeff (n + 1) * A i j) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hf_deg i) (Nat.lt_succ_self n)),
          zero_mul]
      rw [hzero, zero_add] at hc
      have heq : Matrix.vecMulLinear B (vBlk v (Fin.last n)) j =
          (-1 : ℚ) ^ n * ∑ i : Fin s, (f i).coeff n * B i j := by
        simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, hvBlk, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Fin.val_last]
        ring
      rw [heq, hc, mul_zero]
  · ext j
    have hc := congrArg (fun p : Polynomial ℚ => p.coeff 0) (hf_eq j)
    rw [stageNull_pencil_mul_coeff A B f j 0, Polynomial.coeff_C, if_pos rfl, add_zero] at hc
    simpa only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, v, Equiv.symm_apply_apply,
      Fin.val_zero, pow_zero, one_mul] using hc

private theorem findIdx_map_unary {n : ℕ} (xs : List (Fin n)) (c : Fin n) :
    (xs.map (fun x => unary x.val)).findIdx? (fun w => w == unary c.val) =
      xs.findIdx? (fun x => x == c) := by
  rw [List.findIdx?_map]
  congr 1
  ext x
  simp only [Function.comp_apply]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, Fin.ext_iff]
  constructor
  · intro h; exact by simpa using congrArg List.length h
  · intro h; rw [h]

private theorem ratKerVecsWord_encode {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ) :
    let st := rrefRunMath A ncols
    ratKerVecsWord (unary ncols)
      (encodeList id (st.pivCols.map (fun c => unary c.val)))
      (encodeFinMatrix encodeRat st.mat) =
      encodeFinMatrix encodeRat (Matrix.of (rrefKerVec A)) := by
  dsimp only
  set st := rrefRunMath A ncols
  unfold ratKerVecsWord
  rw [ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeFinMatrix_eq_finRange]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro c _
  unfold ratKerRowCand
  dsimp only
  rw [sndWord_pair, fst_pair, fst3_pair3, snd3_pair3, thd3_pair3, listFindIdxWord_encodeList,
    findIdx_map_unary]
  by_cases hc : c ∈ st.pivCols
  · have hex : ∃ idx, st.pivCols.findIdx? (fun c' => c' == c) = some idx := by
      cases hf : st.pivCols.findIdx? (fun c' => c' == c) with
      | none =>
        exfalso
        have hnone := List.findIdx?_eq_none_iff.mp hf c hc
        simp at hnone
      | some idx => exact ⟨idx, rfl⟩
    obtain ⟨idx, hidx⟩ := hex
    rw [hidx]
    dsimp only [List.isEmpty_cons]
    rw [if_neg Bool.false_ne_true]
    unfold ofFnUnaryWord
    rw [ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro j _
    rw [Matrix.of_apply]
    unfold rrefKerVec
    rw [dif_pos hc]
  · have hnone : st.pivCols.findIdx? (fun c' => c' == c) = none := by
      rw [List.findIdx?_eq_none_iff]
      intro c' hc'
      rw [beq_eq_false_iff_ne]
      rintro rfl
      exact hc hc'
    rw [hnone]
    dsimp only [List.isEmpty_nil]
    rw [if_pos rfl, ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro j _
    unfold ratKerEntryCand
    dsimp only
    rw [sndWord_pair, fst_pair, fst3_pair3, snd3_pair3, thd3_pair3, Matrix.of_apply]
    unfold rrefKerVec
    rw [dif_neg hc]
    by_cases hjc : j = c
    · subst hjc
      rw [if_pos (beq_self_eq_true _), if_pos rfl]
    · have hne_u : unary j.val ≠ unary c.val := fun h => hjc (Fin.ext (by simpa using congrArg List.length h))
      rw [if_neg hjc, if_neg (by simp [hne_u]), listFindIdxWord_encodeList, findIdx_map_unary]
      let piv : Fin st.curRow → Fin ncols := fun s =>
        st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)
      by_cases hjp : j ∈ st.pivCols
      · have hidx_some : ∃ idx < st.pivCols.length,
            st.pivCols.findIdx? (fun c' => c' == j) = some idx ∧ st.pivCols[idx]? = some j := by
          cases hf : st.pivCols.findIdx? (fun c' => c' == j) with
          | none =>
            exfalso
            have hfalse := List.findIdx?_eq_none_iff.mp hf j hjp
            simp at hfalse
          | some idx =>
            have hlt := List.findIdx?_eq_some_iff_getElem.mp hf
            refine ⟨idx, hlt.1, rfl, ?_⟩
            simp [hlt.1, beq_iff_eq.mp hlt.2.1]
        obtain ⟨idx, hidx_lt, hidx_eq, hidx_get⟩ := hidx_some
        rw [hidx_eq]
        dsimp only [List.isEmpty_cons, List.tail_cons]
        rw [if_neg Bool.false_ne_true]
        have hidx_cur : idx < st.curRow := hidx_lt.trans_eq st.pivLen
        have hidx_m : idx < m := lt_of_lt_of_le hidx_cur st.curRow_le
        rw [show unary idx = unary (⟨idx, hidx_m⟩ : Fin m).val from rfl,
          listGetWord_encodeFinMatrix encodeRat, listGetWord_encodeFinVec encodeRat,
          ratNegWord_encodeRat]
        have hpiv_idx : piv ⟨idx, hidx_cur⟩ = j := by
          have := List.getElem?_eq_getElem hidx_lt
          rw [hidx_get] at this
          exact Option.some.inj this.symm
        have hfind_fin : (List.finRange st.curRow).find? (fun s => decide (piv s = j)) =
            some ⟨idx, hidx_cur⟩ := by
          cases hf : (List.finRange st.curRow).find? (fun s => decide (piv s = j)) with
          | none =>
            exfalso
            have hnone := List.find?_eq_none.mp hf ⟨idx, hidx_cur⟩ (List.mem_finRange _)
            simp [hpiv_idx] at hnone
          | some s =>
            have hs := List.find?_some hf
            have hs_eq : piv s = j := by simpa [decide_eq_true_eq] using hs
            have heq : piv s = piv ⟨idx, hidx_cur⟩ := hs_eq.trans hpiv_idx.symm
            have hinv := rrefRunMath_inv A ncols
            simp only [min_self] at hinv
            rcases hinv with ⟨_, _, _, _, _, _, _, hJ_id, _, _, _, _, _⟩
            have h2 := hJ_id s ⟨idx, hidx_cur⟩
            change st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ (piv ⟨idx, hidx_cur⟩) = _ at h2
            rw [← heq] at h2
            have h1 := hJ_id s s
            change st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ (piv s) = _ at h1
            rw [h1, if_pos rfl] at h2
            by_cases hse : s = ⟨idx, hidx_cur⟩
            · rw [hse]
            · rw [if_neg hse] at h2; exact absurd h2 one_ne_zero
        rw [hfind_fin]
      · have hidx_none : st.pivCols.findIdx? (fun c' => c' == j) = none := by
          rw [List.findIdx?_eq_none_iff]
          intro c' hc'
          rw [beq_eq_false_iff_ne]
          rintro rfl
          exact hjp hc'
        have hfind_none : (List.finRange st.curRow).find? (fun s => decide (piv s = j)) = none := by
          rw [List.find?_eq_none]
          intro s _
          simp only [decide_eq_true_eq]
          intro heq
          exact hjp (heq ▸ List.getElem_mem _)
        rw [hidx_none, hfind_none]
        dsimp only [List.isEmpty_nil]
        rw [if_pos rfl]

private theorem listAppendWord_finRange_split {rW r : ℕ} (hrW : rW ≤ r)
    (g₁ : Fin rW → Word) (g₂ : Fin (r - rW) → Word) :
    listAppendWord
      (encodeList id ((List.finRange rW).map g₁))
      (encodeList id ((List.finRange (r - rW)).map g₂)) =
    encodeList id ((List.finRange r).map fun i : Fin r =>
      if hi : i.val < rW then g₁ ⟨i.val, hi⟩ else g₂ ⟨i.val - rW, by omega⟩) := by
  rw [listAppendWord_encodeList]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp [hrW]
  · intro i hi1 hi2
    simp only [List.length_append, List.length_map, List.length_finRange] at hi1 hi2
    by_cases hi : i < rW
    · rw [List.getElem_append_left (by simp [hi]), List.getElem_map, List.getElem_finRange,
        List.getElem_map, List.getElem_finRange]
      simp [hi]
    · rw [List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_finRange,
        List.getElem_map, List.getElem_finRange]
      simp [hi]

private theorem pencil_CW_FW_spec {s n : ℕ} (A B : Matrix (Fin s) (Fin n) ℚ) :
    let K := stageNullMat A B
    let stK := rrefRunMath K ((n + 1) * s)
    let wKer := ratKerVecsWord (unary ((n + 1) * s))
      (encodeList id (stK.pivCols.map (fun c => unary c.val))) (encodeFinMatrix encodeRat stK.mat)
    let wKerTop := ofFnUnaryWithWord ratKerTopRowCand (unary s) (pair wKer (unary ((n + 1) * s)))
    let wAT := matTransposeWord (unary n) (encodeFinMatrix encodeRat A)
    let wU0 := ratMatMulWord (unary ((n + 1) * s)) wAT wKerTop
    let KerTop : Matrix (Fin s) (Fin ((n + 1) * s)) ℚ :=
      Matrix.of fun i c => rrefKerVec K c (blkEquiv (n + 1) s (0, i))
    let U0 : Matrix (Fin n) (Fin ((n + 1) * s)) ℚ := Matrix.transpose A * KerTop
    let stU := rrefRunMath U0 ((n + 1) * s)
    let rW := stU.curRow
    let wpivU := encodeList id (stU.pivCols.map (fun c => unary c.val))
    let wCW := ofFnUnaryWithWord ratCWRowCand (unary rW) (pair3 (unary n) wpivU wU0)
    let wFW := ofFnUnaryWithWord ratFWRowCand (unary rW) (pair4 (unary n) (unary s) wpivU wKer)
    wU0 = encodeFinMatrix encodeRat U0 ∧
    ∃ (CW : Matrix (Fin rW) (Fin n) ℚ) (FW : Matrix (Fin rW) (Fin s) (Polynomial ℚ)),
      LinearIndependent ℚ CW.row ∧
      (∀ l, CW.row l ∈ SLC.PencilBasis.W A B n) ∧
      (∀ u ∈ SLC.PencilBasis.W A B n, ∃ α : Fin rW → ℚ, ∑ l, α l • CW.row l = u) ∧
      (∀ l i, (FW l i).natDegree ≤ n) ∧
      (∀ l j, (FW * SLC.PencilBasis.pencil A B) l j = Polynomial.C (CW l j)) ∧
      wCW = encodeFinMatrix encodeRat CW ∧
      wFW = encodeFinMatrix (encodeRatPoly n) FW := by
  dsimp only
  set K := stageNullMat A B
  set stK := rrefRunMath K ((n + 1) * s)
  set KerTop : Matrix (Fin s) (Fin ((n + 1) * s)) ℚ :=
    Matrix.of fun i c => rrefKerVec K c (blkEquiv (n + 1) s (0, i))
  set U0 : Matrix (Fin n) (Fin ((n + 1) * s)) ℚ := Matrix.transpose A * KerTop
  set stU := rrefRunMath U0 ((n + 1) * s)
  have hwKer : ratKerVecsWord (unary ((n + 1) * s))
      (encodeList id (stK.pivCols.map (fun c => unary c.val)))
      (encodeFinMatrix encodeRat stK.mat) =
      encodeFinMatrix encodeRat (Matrix.of (rrefKerVec K)) :=
    ratKerVecsWord_encode K
  have hwKerTop : ofFnUnaryWithWord ratKerTopRowCand (unary s)
      (pair (ratKerVecsWord (unary ((n + 1) * s))
        (encodeList id (stK.pivCols.map (fun c => unary c.val)))
        (encodeFinMatrix encodeRat stK.mat)) (unary ((n + 1) * s))) =
      encodeFinMatrix encodeRat KerTop := by
    rw [hwKer, ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinMatrix_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro i _
    unfold ratKerTopRowCand
    dsimp only
    rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro c _
    rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair,
      listGetWord_encodeFinMatrix encodeRat]
    rw [show unary i.val = unary (blkEquiv (n + 1) s (0, i)).val from by simp [blkEquiv],
      listGetWord_encodeFinVec encodeRat]
    rfl
  have hwU0 : ratMatMulWord (unary ((n + 1) * s))
      (matTransposeWord (unary n) (encodeFinMatrix encodeRat A))
      (ofFnUnaryWithWord ratKerTopRowCand (unary s)
        (pair (ratKerVecsWord (unary ((n + 1) * s))
          (encodeList id (stK.pivCols.map (fun c => unary c.val)))
          (encodeFinMatrix encodeRat stK.mat)) (unary ((n + 1) * s)))) =
      encodeFinMatrix encodeRat U0 := by
    rw [hwKerTop, matTransposeWord_encode encodeRat A, ratMatMulWord_encode]
  refine ⟨hwU0, ?_⟩
  let pivU : Fin stU.curRow → Fin ((n + 1) * s) := fun l =>
    stU.pivCols[l.val]'(Nat.lt_of_lt_of_eq l.isLt stU.pivLen.symm)
  let CW : Matrix (Fin stU.curRow) (Fin n) ℚ := Matrix.of fun l j => U0 j (pivU l)
  let FW : Matrix (Fin stU.curRow) (Fin s) (Polynomial ℚ) := Matrix.of fun l i =>
    ∑ k : Fin (n + 1), Polynomial.C ((-1 : ℚ) ^ k.val *
      rrefKerVec K (pivU l) (blkEquiv (n + 1) s (k, i))) * Polynomial.X ^ k.val
  have hspan_U0 := rrefRunMath_col_span_pivots U0
  have hker_K := rrefKerVec_spec K
  have hU0_col : ∀ c (j : Fin n), U0 j c =
      Matrix.vecMulLinear A (fun i => rrefKerVec K c (blkEquiv (n + 1) s (0, i))) j := by
    intro c j
    simp [U0, KerTop, Matrix.mul_apply, Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, mul_comm]
  have hCW_mem : ∀ l : Fin stU.curRow, CW.row l ∈ SLC.PencilBasis.W A B n := by
    intro l
    obtain ⟨hdeg, hf⟩ := stageNullMat_attains A B (hker_K.1 (pivU l))
    apply SLC.PencilBasis.mem_W_of_attains A B n
    refine ⟨_, hdeg, fun j => ?_⟩
    rw [hf j]
    congr 1
    exact (hU0_col (pivU l) j).symm
  have hCW_span : ∀ u ∈ SLC.PencilBasis.W A B n, ∃ α : Fin stU.curRow → ℚ, ∑ l, α l • CW.row l = u := by
    intro u hu
    obtain ⟨v, hvK, hvu⟩ := stageNullMat_of_attains A B hu
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp (hker_K.2 v hvK)
    have hu_col : u = ∑ c : Fin ((n + 1) * s), β c • (fun j => U0 j c) := by
      rw [← hvu]
      ext j
      have hv_j : ∀ cidx, v cidx = ∑ c : Fin ((n + 1) * s), β c * rrefKerVec K c cidx := by
        intro cidx
        have := congrFun hβ cidx
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
      simp only [Matrix.vecMulLinear_apply, Matrix.vecMul, dotProduct, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hU0_col]
      simp_rw [hv_j, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro c _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    refine ⟨fun l => ∑ c : Fin ((n + 1) * s), β c * stU.mat ⟨l.val, lt_of_lt_of_le l.isLt stU.curRow_le⟩ c, ?_⟩
    rw [hu_col]
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro c _
    have hc := congrFun (hspan_U0.2 c) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hc
    rw [hc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    simp only [CW, Matrix.row_apply, Matrix.of_apply]
    ring
  have hFW_spec : (∀ l i, (FW l i).natDegree ≤ n) ∧
      (∀ l j, (FW * SLC.PencilBasis.pencil A B) l j = Polynomial.C (CW l j)) := by
    refine ⟨fun l i => (stageNullMat_attains A B (hker_K.1 (pivU l))).1 i, fun l j => ?_⟩
    have hf := (stageNullMat_attains A B (hker_K.1 (pivU l))).2 j
    rw [Matrix.mul_apply]
    exact hf.trans (congrArg Polynomial.C (hU0_col (pivU l) j).symm)
  have hwCW : ofFnUnaryWithWord ratCWRowCand (unary stU.curRow)
      (pair3 (unary n) (encodeList id (stU.pivCols.map (fun c => unary c.val)))
        (ratMatMulWord (unary ((n + 1) * s))
          (matTransposeWord (unary n) (encodeFinMatrix encodeRat A))
          (ofFnUnaryWithWord ratKerTopRowCand (unary s)
            (pair (ratKerVecsWord (unary ((n + 1) * s))
              (encodeList id (stK.pivCols.map (fun c => unary c.val)))
              (encodeFinMatrix encodeRat stK.mat)) (unary ((n + 1) * s)))))) =
      encodeFinMatrix encodeRat CW := by
    rw [hwU0, ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinMatrix_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro l _
    unfold ratCWRowCand
    dsimp only
    rw [sndWord_pair, fst_pair, fst3_pair3, snd3_pair3, thd3_pair3,
      listGetWord_encodeList l.val _ (by simp [stU.pivLen, l.isLt]), List.getElem_map,
      ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro j _
    rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair,
      listGetWord_encodeFinMatrix encodeRat,
      show unary (stU.pivCols[l.val]'(Nat.lt_of_lt_of_eq l.isLt stU.pivLen.symm)).val = unary (pivU l).val from rfl,
      listGetWord_encodeFinVec encodeRat]
    rfl
  have hwFW : ofFnUnaryWithWord ratFWRowCand (unary stU.curRow)
      (pair4 (unary n) (unary s) (encodeList id (stU.pivCols.map (fun c => unary c.val)))
        (ratKerVecsWord (unary ((n + 1) * s))
          (encodeList id (stK.pivCols.map (fun c => unary c.val)))
          (encodeFinMatrix encodeRat stK.mat))) =
      encodeFinMatrix (encodeRatPoly n) FW := by
    rw [hwKer, ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinMatrix_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro l _
    unfold ratFWRowCand
    dsimp only
    rw [sndWord_pair, fst_pair, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
      listGetWord_encodeList l.val _ (by simp [stU.pivLen, l.isLt]), List.getElem_map,
      show unary (stU.pivCols[l.val]'(Nat.lt_of_lt_of_eq l.isLt stU.pivLen.symm)).val = unary (pivU l).val from rfl,
      listGetWord_encodeFinMatrix encodeRat, ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro i _
    unfold ratFWEntryCand encodeRatPoly
    dsimp only
    have htrue : true :: unary n = unary (n + 1) := (List.replicate_succ).symm
    rw [sndWord_pair, fst_pair, fst3_pair3, snd3_pair3, thd3_pair3, htrue,
      ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro k _
    unfold ratFWEntryCoeffCand
    dsimp only
    rw [sndWord_pair, fst_pair, fst3_pair3, snd3_pair3, thd3_pair3,
      encodeFinVec_eq_finRange, listLengthUnaryWord_encodeList, List.length_map,
      List.length_finRange, unaryToEncodeNatWord_unary, unaryToEncodeNatWord_unary,
      unaryToEncodeNatWord_unary, natMulWord_encodeNat, natAddWord_encodeNat]
    have hidx_le : k.val * s + i.val ≤ (n + 1) * s := by
      have hk_le : k.val + 1 ≤ n + 1 := k.isLt
      have h1 : (k.val + 1) * s ≤ (n + 1) * s := Nat.mul_le_mul_right s hk_le
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    rw [natToUnaryBoundedWord_eq ((n + 1) * s) (k.val * s + i.val) hidx_le,
      ← encodeFinVec_eq_finRange,
      show unary (k.val * s + i.val) = unary (blkEquiv (n + 1) s (k, i)).val from rfl,
      listGetWord_encodeFinVec encodeRat, headBit_encodeNat]
    have hcoeff : (FW l i).coeff k.val = (-1 : ℚ) ^ k.val * rrefKerVec K (pivU l) (blkEquiv (n + 1) s (k, i)) := by
      dsimp only [FW]
      rw [Matrix.of_apply, Polynomial.finsetSum_coeff]
      simp_rw [Polynomial.coeff_C_mul_X_pow]
      rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; have : k.val ≠ k'.val := fun h => hk' (Fin.ext h.symm); simp [this]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    dsimp only [Function.comp_apply, Matrix.of_apply]
    rw [hcoeff, ratNegWord_encodeRat]
    by_cases hodd : k.val % 2 = 1
    · have hneg1 : (-1 : ℚ) ^ k.val = -1 := by
        rw [← Nat.div_add_mod k.val 2, hodd, pow_add, pow_mul]
        norm_num
      simp [hodd, hneg1]
    · have heven : k.val % 2 = 0 := by omega
      have hpos1 : (-1 : ℚ) ^ k.val = 1 := by
        rw [← Nat.div_add_mod k.val 2, heven, pow_add, pow_mul]
        norm_num
      simp [hodd, hpos1]
  exact ⟨CW, FW, hspan_U0.1, hCW_mem, hCW_span, hFW_spec.1, hFW_spec.2, hwCW, hwFW⟩

private theorem sum_fin_split {M : Type*} [AddCommMonoid M] {rW r : ℕ} (hrW : rW ≤ r)
    (f : Fin r → M) :
    (∑ t : Fin r, f t) =
      (∑ l : Fin rW, f ⟨l.val, lt_of_lt_of_le l.isLt hrW⟩) +
      (∑ k : Fin (r - rW), f ⟨rW + k.val, by omega⟩) := by
  have h : rW + (r - rW) = r := Nat.add_sub_of_le hrW
  rw [← (finCongr h).sum_comp, Fin.sum_univ_add]
  rfl

private theorem pencil_factor_algebra {s n rW r : ℕ} (hrW_le_r : rW ≤ r)
    (A B : Matrix (Fin s) (Fin n) ℚ)
    (CW : Matrix (Fin rW) (Fin n) ℚ)
    (FW : Matrix (Fin rW) (Fin s) (Polynomial ℚ))
    (hCW_mem : ∀ l : Fin rW, CW.row l ∈ SLC.PencilBasis.W A B n)
    (hCW_span : ∀ u ∈ SLC.PencilBasis.W A B n, ∃ α : Fin rW → ℚ, ∑ l, α l • CW.row l = u)
    (hFW_deg : ∀ l i, (FW l i).natDegree ≤ n)
    (hFW_eq : ∀ l j, (FW * SLC.PencilBasis.pencil A B) l j = Polynomial.C (CW l j))
    (pick : Fin (r - rW) → Fin s)
    (Mlead : Matrix (Fin r) (Fin n) ℚ)
    (hMlead_def : ∀ t j, Mlead t j = if ht : t.val < rW then CW ⟨t.val, ht⟩ j
      else B (pick ⟨t.val - rW, by omega⟩) j)
    (hMlead_ind : LinearIndependent ℚ Mlead.row)
    (hB_in_Mlead : ∀ i : Fin s, ∃ qc : Fin r → ℚ, Matrix.mulVec (Matrix.transpose Mlead) qc = B i) :
    ∃ (qcFn : Fin s → Fin r → ℚ) (pFn : Fin s → Fin rW → ℚ) (I : Fin r → Fin n)
      (E_Q : Matrix (Fin r) (Fin n) (Polynomial ℚ))
      (U_Q : Matrix (Fin r) (Fin s) (Polynomial ℚ))
      (V_Q : Matrix (Fin s) (Fin r) (Polynomial ℚ)),
      (∀ i : Fin s, rrefSolveFromAug (Matrix.transpose Mlead) (B i) = some (qcFn i)) ∧
      (∀ i : Fin s, rrefSolveFromAug (Matrix.transpose CW)
        (A.row i - ∑ k : Fin (r - rW), qcFn i ⟨rW + k.val, by omega⟩ • A.row (pick k)) = some (pFn i)) ∧
      (∀ t j, E_Q t j = if ht : t.val < rW then Polynomial.C (CW ⟨t.val, ht⟩ j)
        else SLC.PencilBasis.pencil A B (pick ⟨t.val - rW, by omega⟩) j) ∧
      (∀ t l, U_Q t l = if ht : t.val < rW then FW ⟨t.val, ht⟩ l
        else if l = pick ⟨t.val - rW, by omega⟩ then 1 else 0) ∧
      (∀ i t, V_Q i t = if ht : t.val < rW then
        Polynomial.C (pFn i ⟨t.val, ht⟩) + Polynomial.C (qcFn i ⟨t.val, lt_of_lt_of_le ht hrW_le_r⟩) * Polynomial.X
        else Polynomial.C (qcFn i ⟨rW + (t.val - rW), by omega⟩)) ∧
      encodeList id ((rrefRunMath Mlead n).pivCols.map (fun c => unary c.val)) =
        encodeFinVec (fun j : Fin n => unary j.val) I ∧
      r ≤ s ∧ r ≤ n ∧
      E_Q = U_Q * SLC.PencilBasis.pencil A B ∧
      SLC.PencilBasis.pencil A B = V_Q * E_Q ∧
      (∀ i j, (E_Q i j).natDegree ≤ 1) ∧
      (∀ i j, (U_Q i j).natDegree ≤ n) ∧
      (∀ i j, (V_Q i j).natDegree ≤ 1) ∧
      (E_Q.submatrix id I).det ≠ 0 := by
  let κ := r - rW
  have hqc_ex : ∀ i : Fin s, ∃ qc : Fin r → ℚ,
      rrefSolveFromAug (Matrix.transpose Mlead) (B i) = some qc ∧
      Matrix.mulVec (Matrix.transpose Mlead) qc = B i := by
    intro i
    have hspec := ratSolveLinearWord_spec (Matrix.transpose Mlead) (B i)
    have hne := hspec.1.mpr (hB_in_Mlead i)
    rw [ratSolveLinearWord_encodeFinMatrix] at hne
    cases hsol : rrefSolveFromAug (Matrix.transpose Mlead) (B i) with
    | none => simp [hsol] at hne
    | some qc =>
      refine ⟨qc, rfl, ?_⟩
      have hsol2 := hspec.2 (encodeFinVec encodeRat qc) (by rw [ratSolveLinearWord_encodeFinMatrix, hsol])
      obtain ⟨x, hx_enc, hx_eq⟩ := hsol2
      have hqc_x : qc = x := by
        ext t
        have h1 : encodeRat (qc t) = encodeRat (x t) := by
          have := congrArg (fun w => listGetWord (unary t.val) w) hx_enc
          simpa only [listGetWord_encodeFinVec encodeRat] using this
        have h2 := congrArg decodeRat h1
        simpa using h2
      rw [hqc_x]
      exact hx_eq
  choose qcFn hqc_aug hqc_eq using hqc_ex
  have hresA_mem : ∀ i : Fin s,
      (A.row i - ∑ k : Fin κ, qcFn i ⟨rW + k.val, by dsimp only [κ] at *; omega⟩ • A.row (pick k)) ∈
        SLC.PencilBasis.W A B n := by
    intro i
    let c := fun k : Fin κ => qcFn i ⟨rW + k.val, by dsimp only [κ] at *; omega⟩
    let q := fun l : Fin rW => qcFn i ⟨l.val, lt_of_lt_of_le l.isLt hrW_le_r⟩
    have hb_eq : B.row i - ∑ k : Fin κ, c k • B.row (pick k) = ∑ l : Fin rW, q l • CW.row l := by
      ext j
      have hj := congrFun (hqc_eq i) j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
      rw [sum_fin_split hrW_le_r] at hj
      have hleft : (∑ l : Fin rW, Mlead ⟨l.val, lt_of_lt_of_le l.isLt hrW_le_r⟩ j *
          qcFn i ⟨l.val, lt_of_lt_of_le l.isLt hrW_le_r⟩) = ∑ l : Fin rW, q l * CW l j := by
        refine Finset.sum_congr rfl fun l _ => by
          dsimp only [q]
          rw [hMlead_def, dif_pos l.isLt, mul_comm]
      have hright : (∑ k : Fin κ, Mlead ⟨rW + k.val, by dsimp only [κ] at *; omega⟩ j *
          qcFn i ⟨rW + k.val, by dsimp only [κ] at *; omega⟩) = ∑ k : Fin κ, c k * B (pick k) j := by
        refine Finset.sum_congr rfl fun k _ => by
          have hnot : ¬ rW + k.val < rW := by omega
          dsimp only [c]
          rw [hMlead_def, dif_neg hnot, mul_comm]
          simp [Nat.add_sub_cancel_left]
      rw [hleft, hright] at hj
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row_apply]
      linarith
    have hb_mem : (B.row i - ∑ k : Fin κ, c k • B.row (pick k)) ∈ SLC.PencilBasis.W A B n := by
      rw [hb_eq]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hCW_mem l)
    let a : Fin s → ℚ := Pi.single i 1 - ∑ k : Fin κ, c k • (Pi.single (pick k) 1 : Fin s → ℚ)
    have ha_eq : ∀ (D : Matrix (Fin s) (Fin n) ℚ),
        Matrix.vecMulLinear D a = D.row i - ∑ k : Fin κ, c k • D.row (pick k) := by
      intro D
      unfold a
      rw [map_sub, map_sum]
      simp only [map_smul, Matrix.vecMulLinear_apply, Matrix.single_vecMul, one_smul]
    rw [← ha_eq A]
    exact SLC.PencilBasis.closed A B a ((ha_eq B).symm ▸ hb_mem)
  have hp_ex : ∀ i : Fin s, ∃ p : Fin rW → ℚ,
      rrefSolveFromAug (Matrix.transpose CW)
        (A.row i - ∑ k : Fin κ, qcFn i ⟨rW + k.val, by dsimp only [κ] at *; omega⟩ • A.row (pick k)) = some p ∧
      Matrix.mulVec (Matrix.transpose CW) p =
        A.row i - ∑ k : Fin κ, qcFn i ⟨rW + k.val, by dsimp only [κ] at *; omega⟩ • A.row (pick k) := by
    intro i
    obtain ⟨p0, hp0⟩ := hCW_span _ (hresA_mem i)
    have hex : ∃ x, Matrix.mulVec (Matrix.transpose CW) x =
        A.row i - ∑ k : Fin κ, qcFn i ⟨rW + k.val, by dsimp only [κ] at *; omega⟩ • A.row (pick k) := by
      refine ⟨p0, ?_⟩
      ext j
      have := congrFun hp0 j
      simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using this
    have hspec := ratSolveLinearWord_spec (Matrix.transpose CW)
      (A.row i - ∑ k : Fin κ, qcFn i ⟨rW + k.val, by dsimp only [κ] at *; omega⟩ • A.row (pick k))
    have hne := hspec.1.mpr hex
    rw [ratSolveLinearWord_encodeFinMatrix] at hne
    cases hsol : rrefSolveFromAug (Matrix.transpose CW) _ with
    | none => simp [hsol] at hne
    | some p =>
      refine ⟨p, rfl, ?_⟩
      have hsol2 := hspec.2 (encodeFinVec encodeRat p) (by rw [ratSolveLinearWord_encodeFinMatrix, hsol])
      obtain ⟨x, hx_enc, hx_eq⟩ := hsol2
      have hp_x : p = x := by
        ext l
        have h1 : encodeRat (p l) = encodeRat (x l) := by
          have := congrArg (fun w => listGetWord (unary l.val) w) hx_enc
          simpa only [listGetWord_encodeFinVec encodeRat] using this
        have h2 := congrArg decodeRat h1
        simpa using h2
      rw [hp_x]
      exact hx_eq
  choose pFn hp_aug hp_eq using hp_ex
  let E_Q : Matrix (Fin r) (Fin n) (Polynomial ℚ) := Matrix.of fun t j =>
    if ht : t.val < rW then Polynomial.C (CW ⟨t.val, ht⟩ j)
    else SLC.PencilBasis.pencil A B (pick ⟨t.val - rW, by omega⟩) j
  let U_Q : Matrix (Fin r) (Fin s) (Polynomial ℚ) := Matrix.of fun t l =>
    if ht : t.val < rW then FW ⟨t.val, ht⟩ l
    else if l = pick ⟨t.val - rW, by omega⟩ then 1 else 0
  let V_Q : Matrix (Fin s) (Fin r) (Polynomial ℚ) := Matrix.of fun i t =>
    if ht : t.val < rW then
      Polynomial.C (pFn i ⟨t.val, ht⟩) + Polynomial.C (qcFn i ⟨t.val, lt_of_lt_of_le ht hrW_le_r⟩) * Polynomial.X
    else Polynomial.C (qcFn i ⟨rW + (t.val - rW), by omega⟩)
  have hEQ_eq : E_Q = U_Q * SLC.PencilBasis.pencil A B := by
    apply Matrix.ext
    intro t j
    rw [Matrix.mul_apply]
    dsimp only [E_Q, U_Q]
    by_cases ht : t.val < rW
    · simp only [Matrix.of_apply, dif_pos ht]
      have hfw := hFW_eq ⟨t.val, ht⟩ j
      rw [Matrix.mul_apply] at hfw
      exact hfw.symm
    · simp only [Matrix.of_apply, dif_neg ht, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
  have hVQ_eq : SLC.PencilBasis.pencil A B = V_Q * E_Q := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply]
    let c := fun k : Fin κ => qcFn i ⟨rW + k.val, by dsimp only [κ] at *; omega⟩
    let q := fun l : Fin rW => qcFn i ⟨l.val, lt_of_lt_of_le l.isLt hrW_le_r⟩
    have hsplit : ∑ t : Fin r, V_Q i t * E_Q t j =
        (∑ l : Fin rW, (Polynomial.C (pFn i l) + Polynomial.C (q l) * Polynomial.X) *
          Polynomial.C (CW l j)) +
        (∑ k : Fin κ, Polynomial.C (c k) * SLC.PencilBasis.pencil A B (pick k) j) := by
      rw [sum_fin_split hrW_le_r]
      congr 1
      · refine Finset.sum_congr rfl fun l _ => by
          dsimp only [V_Q, E_Q, q]
          rw [Matrix.of_apply, Matrix.of_apply, dif_pos l.isLt, dif_pos l.isLt]
      · refine Finset.sum_congr rfl fun k _ => by
          have hnot : ¬ rW + k.val < rW := by omega
          dsimp only [V_Q, E_Q, c]
          rw [Matrix.of_apply, Matrix.of_apply, dif_neg hnot, dif_neg hnot]
          simp [Nat.add_sub_cancel_left]
    have hp_j : Polynomial.C (A i j) =
        (∑ l : Fin rW, Polynomial.C (pFn i l) * Polynomial.C (CW l j)) +
        ∑ k : Fin κ, Polynomial.C (c k) * Polynomial.C (A (pick k) j) := by
      have hj := congrFun (hp_eq i) j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.row_apply] at hj
      have hj1 : (∑ x : Fin rW, CW x j * pFn i x) = ∑ l : Fin rW, pFn i l * CW l j :=
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hj2 : (∑ x : Fin κ, qcFn i ⟨rW + x.val, by dsimp only [κ] at *; omega⟩ * A (pick x) j) =
          ∑ k : Fin κ, c k * A (pick k) j := rfl
      rw [hj1, hj2] at hj
      have hA_eq : A i j = (∑ l : Fin rW, pFn i l * CW l j) + ∑ k : Fin κ, c k * A (pick k) j := by
        linarith
      rw [hA_eq, map_add, map_sum, map_sum]
      simp only [map_mul, mul_comm]
    have hq_j : Polynomial.C (B i j) =
        (∑ l : Fin rW, Polynomial.C (q l) * Polynomial.C (CW l j)) +
        ∑ k : Fin κ, Polynomial.C (c k) * Polynomial.C (B (pick k) j) := by
      have hj := congrFun (hqc_eq i) j
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply] at hj
      rw [sum_fin_split hrW_le_r] at hj
      have hleft : (∑ l : Fin rW, Mlead ⟨l.val, lt_of_lt_of_le l.isLt hrW_le_r⟩ j *
          qcFn i ⟨l.val, lt_of_lt_of_le l.isLt hrW_le_r⟩) = ∑ l : Fin rW, q l * CW l j := by
        refine Finset.sum_congr rfl fun l _ => by
          dsimp only [q]
          rw [hMlead_def, dif_pos l.isLt, mul_comm]
      have hright : (∑ k : Fin κ, Mlead ⟨rW + k.val, by dsimp only [κ] at *; omega⟩ j *
          qcFn i ⟨rW + k.val, by dsimp only [κ] at *; omega⟩) = ∑ k : Fin κ, c k * B (pick k) j := by
        refine Finset.sum_congr rfl fun k _ => by
          have hnot : ¬ rW + k.val < rW := by omega
          dsimp only [c]
          rw [hMlead_def, dif_neg hnot, mul_comm]
          simp [Nat.add_sub_cancel_left]
      rw [hleft, hright] at hj
      rw [← hj, map_add, map_sum, map_sum]
      simp only [map_mul]
    rw [hsplit]
    simp only [SLC.PencilBasis.pencil, Matrix.of_apply, hp_j, hq_j, add_mul, mul_add,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    have hcentral1 : (∑ l : Fin rW, Polynomial.C (q l) * Polynomial.X * Polynomial.C (CW l j)) =
        ∑ l : Fin rW, Polynomial.C (q l) * Polynomial.C (CW l j) * Polynomial.X :=
      Finset.sum_congr rfl fun _ _ => by ring
    have hcentral3 : (∑ x : Fin κ, Polynomial.C (c x) * (Polynomial.C (B (pick x) j) * Polynomial.X)) =
        ∑ x : Fin κ, Polynomial.C (c x) * Polynomial.C (B (pick x) j) * Polynomial.X :=
      Finset.sum_congr rfl fun _ _ => by ring
    rw [hcentral1, hcentral3]
    ring
  have hEQ_deg : ∀ i j, (E_Q i j).natDegree ≤ 1 := by
    intro i j
    dsimp only [E_Q]
    rw [Matrix.of_apply]
    by_cases hi : i.val < rW
    · rw [dif_pos hi]; simp
    · rw [dif_neg hi]; exact SLC.PencilBasis.degree_linear _ _
  have hUQ_deg : ∀ i j, (U_Q i j).natDegree ≤ n := by
    intro i j
    dsimp only [U_Q]
    rw [Matrix.of_apply]
    by_cases hi : i.val < rW
    · rw [dif_pos hi]; exact hFW_deg _ _
    · rw [dif_neg hi]; split <;> simp
  have hVQ_deg : ∀ i j, (V_Q i j).natDegree ≤ 1 := by
    intro i j
    dsimp only [V_Q]
    rw [Matrix.of_apply]
    by_cases hj : j.val < rW
    · rw [dif_pos hj]; exact SLC.PencilBasis.degree_linear _ _
    · rw [dif_neg hj]; simp
  set stL := rrefRunMath Mlead n
  have hMlead_rank : Mlead.rank = r := by
    have := hMlead_ind.rank_matrix
    simpa using this
  have hstL_cur : stL.curRow = r := by
    change (rrefRunMath Mlead n).curRow = r
    rw [← rrefRunMath_rank Mlead, hMlead_rank]
  let I : Fin r → Fin n := fun t =>
    stL.pivCols[t.val]'(by rw [stL.pivLen, hstL_cur]; exact t.isLt)
  have hI_det_Mlead : (Mlead.submatrix id I).det ≠ 0 := by
    have hcol := (rrefRunMath_col_span_pivots Mlead).1
    have hcol' : LinearIndependent ℚ (Mlead.submatrix id I).col := by
      let e_cur : Fin stL.curRow ≃ Fin r := finCongr hstL_cur
      have hcomp := hcol.comp e_cur.symm e_cur.symm.injective
      convert hcomp using 1
      ext t j
      rfl
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp hcol')).ne_zero
  have hI_det : (E_Q.submatrix id I).det ≠ 0 := by
    let cvec : Fin r → Polynomial ℚ := fun t => if t.val < rW then Polynomial.X else 1
    let L_top : Matrix (Fin r) (Fin n) (Polynomial ℚ) := Matrix.of fun t j => cvec t * E_Q t j
    have hL_deg : ∀ i j, (L_top i j).natDegree ≤ 1 := by
      intro i j
      dsimp only [L_top, cvec, E_Q]
      rw [Matrix.of_apply, Matrix.of_apply]
      by_cases hi : i.val < rW
      · rw [if_pos hi, dif_pos hi]
        exact Polynomial.natDegree_mul_le.trans (by simp)
      · rw [if_neg hi, dif_neg hi, one_mul]; exact SLC.PencilBasis.degree_linear _ _
    have hL_top : (L_top.submatrix id I).map (fun p => p.coeff 1) = Mlead.submatrix id I := by
      ext i j
      dsimp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, L_top, cvec, E_Q]
      rw [Matrix.of_apply, Matrix.of_apply, hMlead_def]
      by_cases hi : i.val < rW
      · rw [if_pos hi, dif_pos hi, dif_pos hi]
        simp [Polynomial.coeff_X_mul]
      · rw [if_neg hi, dif_neg hi, dif_neg hi, one_mul]
        simp [SLC.PencilBasis.pencil]
    have htop := SLC.PencilBasis.det_top (L_top.submatrix id I) (fun i j => hL_deg i (I j))
    rw [Fintype.card_fin] at htop
    have htop' : (L_top.submatrix id I).det.coeff r = ((L_top.submatrix id I).map (fun p => p.coeff 1)).det := htop
    rw [hL_top] at htop'
    intro hz
    have hprod : L_top.submatrix id I = Matrix.of fun i j => cvec i * (E_Q.submatrix id I) i j := by
      ext i j; simp [L_top]
    rw [hprod, Matrix.det_mul_column, hz, mul_zero, Polynomial.coeff_zero] at htop'
    exact hI_det_Mlead htop'.symm
  have hr_le_n : r ≤ n := by
    simpa using hMlead_ind.fintype_card_le_finrank
  have hr_le_s : r ≤ s := by
    have hEQ_ind := SLC.PencilBasis.independent_of_minor hI_det
    have hUV : U_Q * V_Q = 1 := by
      have h : (U_Q * V_Q) * E_Q = (1 : Matrix (Fin r) (Fin r) (Polynomial ℚ)) * E_Q := by
        rw [Matrix.mul_assoc, ← hVQ_eq, ← hEQ_eq, Matrix.one_mul]
      ext a b : 1
      have eq : Matrix.vecMul ((U_Q * V_Q).row a) E_Q =
          Matrix.vecMul ((1 : Matrix (Fin r) (Fin r) (Polynomial ℚ)).row a) E_Q :=
        congrArg (fun P => Matrix.row P a) h
      exact congrFun (Matrix.vecMul_injective_iff.mpr hEQ_ind eq) b
    have hUV0 : (U_Q.map (Polynomial.evalRingHom (0 : ℚ))) *
        (V_Q.map (Polynomial.evalRingHom (0 : ℚ))) = 1 := by
      rw [← Matrix.map_mul, hUV]
      exact Matrix.map_one _ (map_zero _) (map_one _)
    have hrank_one : (1 : Matrix (Fin r) (Fin r) ℚ).rank = r := by simp
    have hrank_le : (1 : Matrix (Fin r) (Fin r) ℚ).rank ≤
        (U_Q.map (Polynomial.evalRingHom (0 : ℚ))).rank := by
      rw [← hUV0]
      exact Matrix.rank_mul_le_left _ _
    have hrank_U : (U_Q.map (Polynomial.evalRingHom (0 : ℚ))).rank ≤ s := by
      simpa using (U_Q.map (Polynomial.evalRingHom (0 : ℚ))).rank_le_card_width
    omega
  have hwI_eq : encodeList id (stL.pivCols.map (fun c => unary c.val)) =
      encodeFinVec (fun j : Fin n => unary j.val) I := by
    rw [encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp [stL.pivLen, hstL_cur]
    · intro k hk1 hk2
      rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
      rfl
  exact ⟨qcFn, pFn, I, E_Q, U_Q, V_Q, hqc_aug, hp_aug,
    fun t j => by dsimp only [E_Q]; rw [Matrix.of_apply],
    fun t l => by dsimp only [U_Q]; rw [Matrix.of_apply],
    fun i t => by dsimp only [V_Q]; rw [Matrix.of_apply],
    hwI_eq, hr_le_s, hr_le_n, hEQ_eq, hVQ_eq, hEQ_deg, hUQ_deg, hVQ_deg, hI_det⟩

/-- Correctness of `ratPencilBasisWord`: produces a rational degree-1 row basis factorization
`(r, E_Q, U_Q, V_Q, I)` with `r ≤ s`, `r ≤ n`, `E_Q = U_Q * pencil A B`, `pencil A B = V_Q * E_Q`,
degree bounds `(1, n, 1)`, and nonzero column minor `(E_Q.submatrix id I).det ≠ 0`. -/
theorem ratPencilBasisWord_encode {s n : ℕ} (A B : Matrix (Fin s) (Fin n) ℚ) :
    ∃ (r : ℕ) (E_Q : Matrix (Fin r) (Fin n) (Polynomial ℚ))
      (U_Q : Matrix (Fin r) (Fin s) (Polynomial ℚ))
      (V_Q : Matrix (Fin s) (Fin r) (Polynomial ℚ))
      (I : Fin r → Fin n),
      r ≤ s ∧ r ≤ n ∧
      E_Q = U_Q * SLC.PencilBasis.pencil A B ∧
      SLC.PencilBasis.pencil A B = V_Q * E_Q ∧
      (∀ i j, (E_Q i j).natDegree ≤ 1) ∧
      (∀ i j, (U_Q i j).natDegree ≤ n) ∧
      (∀ i j, (V_Q i j).natDegree ≤ 1) ∧
      (E_Q.submatrix id I).det ≠ 0 ∧
      ratPencilBasisWord (unary s) (unary n)
        (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B) =
        pair4 (unary r)
          (pair3 (encodeRatPolyMatrix 1 E_Q) (encodeRatPolyMatrix n U_Q) (encodeRatPolyMatrix 1 V_Q))
          (encodeFinVec (fun j : Fin n => unary j.val) I) [] := by
  set K := stageNullMat A B
  set stK := rrefRunMath K ((n + 1) * s)
  set KerTop : Matrix (Fin s) (Fin ((n + 1) * s)) ℚ :=
    Matrix.of fun i c => rrefKerVec K c (blkEquiv (n + 1) s (0, i))
  set U0 : Matrix (Fin n) (Fin ((n + 1) * s)) ℚ := Matrix.transpose A * KerTop
  set stU := rrefRunMath U0 ((n + 1) * s)
  set rW := stU.curRow
  have hcw := pencil_CW_FW_spec A B
  dsimp only at hcw
  obtain ⟨hwU0, CW, FW, hCW_ind, hCW_mem, hCW_span, hFW_deg, hFW_eq, hwCW, hwFW⟩ := hcw
  have hwU0' : ratMatMulWord (unary ((n + 1) * s))
      (matTransposeWord (unary n) (encodeFinMatrix encodeRat A))
      (ofFnUnaryWithWord ratKerTopRowCand (unary s)
        (pair (ratKerVecsWord (unary ((n + 1) * s))
          (encodeList id (stK.pivCols.map (fun c => unary c.val)))
          (encodeFinMatrix encodeRat stK.mat)) (unary ((n + 1) * s)))) =
      encodeFinMatrix encodeRat U0 := hwU0
  let wpivU := encodeList id (stU.pivCols.map (fun c => unary c.val))
  let wCW := ofFnUnaryWithWord ratCWRowCand (unary rW)
    (pair3 (unary n) wpivU (ratMatMulWord (unary ((n + 1) * s))
      (matTransposeWord (unary n) (encodeFinMatrix encodeRat A))
      (ofFnUnaryWithWord ratKerTopRowCand (unary s)
        (pair (ratKerVecsWord (unary ((n + 1) * s))
          (encodeList id (stK.pivCols.map (fun c => unary c.val)))
          (encodeFinMatrix encodeRat stK.mat)) (unary ((n + 1) * s))))))
  let wFW := ofFnUnaryWithWord ratFWRowCand (unary rW)
    (pair4 (unary n) (unary s) wpivU
      (ratKerVecsWord (unary ((n + 1) * s))
        (encodeList id (stK.pivCols.map (fun c => unary c.val)))
        (encodeFinMatrix encodeRat stK.mat)))
  have hwCW' : wCW = encodeFinMatrix encodeRat CW := hwCW
  have hwFW' : wFW = encodeFinMatrix (encodeRatPoly n) FW := hwFW
  let McatT : Matrix (Fin (rW + s)) (Fin n) ℚ := Matrix.of fun t j =>
    if ht : t.val < rW then CW ⟨t.val, ht⟩ j else B ⟨t.val - rW, by omega⟩ j
  let Mcat : Matrix (Fin n) (Fin (rW + s)) ℚ := Matrix.transpose McatT
  have hwMcatT : listAppendWord wCW (encodeFinMatrix encodeRat B) = encodeFinMatrix encodeRat McatT := by
    rw [hwCW']
    conv_lhs => rw [encodeFinMatrix_eq_finRange, encodeFinMatrix_eq_finRange]
    conv_rhs => rw [encodeFinMatrix_eq_finRange]
    have hB_split : encodeList id ((List.finRange s).map (fun i : Fin s => encodeFinVec encodeRat (B i))) =
        encodeList id ((List.finRange (rW + s - rW)).map
          (fun i : Fin (rW + s - rW) => encodeFinVec encodeRat (B ⟨i.val, by omega⟩))) := by
      apply congrArg (encodeList id)
      apply List.ext_getElem <;> simp [Nat.add_sub_cancel_left]
    rw [hB_split, listAppendWord_finRange_split (Nat.le_add_right rW s)]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro t _
    by_cases ht : t.val < rW
    · rw [dif_pos ht]; apply congrArg (encodeFinVec encodeRat); ext j; dsimp only [McatT]; rw [Matrix.of_apply, dif_pos ht]
    · rw [dif_neg ht]; apply congrArg (encodeFinVec encodeRat); ext j; dsimp only [McatT]; rw [Matrix.of_apply, dif_neg ht]
  have hwMcat : matTransposeWord (unary n) (listAppendWord wCW (encodeFinMatrix encodeRat B)) =
      encodeFinMatrix encodeRat Mcat := by
    rw [hwMcatT, matTransposeWord_encode encodeRat McatT]
  set stC := rrefRunMath Mcat (rW + s)
  have hind_Mcat : LinearIndependent ℚ (fun l : Fin rW => fun j : Fin n =>
      Mcat j ⟨l.val, Nat.lt_of_lt_of_le l.isLt (Nat.le_add_right rW s)⟩) := by
    have hmcat : (fun l : Fin rW => fun j : Fin n =>
        Mcat j ⟨l.val, Nat.lt_of_lt_of_le l.isLt (Nat.le_add_right rW s)⟩) = CW.row := by
      ext l j; dsimp only [Mcat, McatT, Matrix.row_apply]
      rw [Matrix.transpose_apply, Matrix.of_apply, dif_pos l.isLt]
    rw [hmcat]
    exact hCW_ind
  obtain ⟨hrW_le_r, hpivC_lt, hpivC_ge⟩ :=
    rrefRunMath_prefix_pivCols (Nat.le_add_right rW s) Mcat hind_Mcat
  set r := stC.curRow
  let κ := r - rW
  let pivC : Fin r → Fin (rW + s) := fun t =>
    stC.pivCols[t.val]'(Nat.lt_of_lt_of_eq t.isLt stC.pivLen.symm)
  let pick : Fin κ → Fin s := fun k =>
    ⟨(pivC ⟨rW + k.val, by dsimp only [κ] at *; omega⟩).val - rW, by
      have hk_lt : rW + k.val < stC.curRow := by dsimp only [r, κ] at *; omega
      have hge := hpivC_ge ⟨rW + k.val, hk_lt⟩ (by simp)
      have hlt := (pivC ⟨rW + k.val, hk_lt⟩).isLt
      omega⟩
  have hunary_add : ∀ a b, unary a ++ unary b = unary (a + b) := fun a b =>
    (List.replicate_add a b true).symm
  have hwPick : ofFnUnaryWithWord
      (fun q => unarySubWord (listGetWord (fst (fst q) ++ sndWord q) (sndWord (fst q))) (fst (fst q)))
      (unarySubWord (unary r) (unary rW))
      (pair (unary rW) (encodeList id (stC.pivCols.map (fun c => unary c.val)))) =
      encodeFinVec (fun i : Fin s => unary i.val) pick := by
    rw [unarySubWord_unary, ofFnUnaryWithWord_eq, encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro k _
    rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, hunary_add,
      listGetWord_encodeList (rW + k.val) _ (by simp [stC.pivLen]; dsimp only [r, κ] at *; omega),
      List.getElem_map, unarySubWord_unary]
  have hMcat_pivs := rrefRunMath_col_span_pivots Mcat
  have hpivC_inj : Function.Injective pivC := by
    intro a b hab
    by_contra hne
    have h0 : ∑ t : Fin r, (Pi.single a 1 - Pi.single b 1 : Fin r → ℚ) t •
        (fun j => Mcat j (pivC t)) = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
        Pi.zero_apply]
      simp [sub_mul, Finset.sum_sub_distrib, hab]
    have hcoeff := Fintype.linearIndependent_iff.mp hMcat_pivs.1 _ h0 a
    simp [hne] at hcoeff
  let f_lt : Fin rW → Fin rW := fun t =>
    ⟨(pivC ⟨t.val, Nat.lt_of_lt_of_le t.isLt hrW_le_r⟩).val, hpivC_lt t⟩
  have hf_lt_inj : Function.Injective f_lt := fun a b hab => by
    have h1 : pivC ⟨a.val, Nat.lt_of_lt_of_le a.isLt hrW_le_r⟩ =
        pivC ⟨b.val, Nat.lt_of_lt_of_le b.isLt hrW_le_r⟩ :=
      Fin.ext (congrArg (fun x : Fin rW => x.val) hab)
    have h2 : (⟨a.val, Nat.lt_of_lt_of_le a.isLt hrW_le_r⟩ : Fin r) =
        ⟨b.val, Nat.lt_of_lt_of_le b.isLt hrW_le_r⟩ := hpivC_inj h1
    exact Fin.ext (congrArg (fun x : Fin r => x.val) h2)
  have hf_lt_bij : Function.Bijective f_lt :=
    (Fintype.bijective_iff_injective_and_card f_lt).mpr ⟨hf_lt_inj, rfl⟩
  let e_lt : Fin rW ≃ Fin rW := Equiv.ofBijective f_lt hf_lt_bij
  have hMcat_piv_lt : ∀ t : Fin rW,
      (fun j => Mcat j (pivC ⟨t.val, Nat.lt_of_lt_of_le t.isLt hrW_le_r⟩)) = CW.row (e_lt t) := by
    intro t; ext j
    have hlt_t : (pivC ⟨t.val, Nat.lt_of_lt_of_le t.isLt hrW_le_r⟩).val < rW := hpivC_lt t
    dsimp only [Mcat, McatT, Matrix.row_apply]
    rw [Matrix.transpose_apply, Matrix.of_apply, dif_pos hlt_t]
    rfl
  have hMcat_piv_ge : ∀ k : Fin κ,
      (fun j => Mcat j (pivC ⟨rW + k.val, by dsimp only [κ] at *; omega⟩)) = B.row (pick k) := by
    intro k; ext j
    have hk_lt : rW + k.val < stC.curRow := by dsimp only [r, κ] at *; omega
    have hge : rW ≤ (pivC ⟨rW + k.val, hk_lt⟩).val := by
      simpa [pivC, stC] using hpivC_ge ⟨rW + k.val, hk_lt⟩ (by simp)
    have hnot : ¬ (pivC ⟨rW + k.val, hk_lt⟩).val < rW := by omega
    dsimp only [Mcat, McatT, Matrix.row_apply]
    rw [Matrix.transpose_apply, Matrix.of_apply, dif_neg hnot]
  let Mlead : Matrix (Fin r) (Fin n) ℚ := Matrix.of fun t j =>
    if ht : t.val < rW then CW ⟨t.val, ht⟩ j else B (pick ⟨t.val - rW, by omega⟩) j
  have hMlead_row_lt : ∀ l : Fin rW, Mlead.row ⟨l.val, lt_of_lt_of_le l.isLt hrW_le_r⟩ = CW.row l := by
    intro l; ext j; dsimp only [Mlead, Matrix.row_apply]; rw [Matrix.of_apply, dif_pos l.isLt]
  have hMlead_row_ge : ∀ k : Fin κ, Mlead.row ⟨rW + k.val, by dsimp only [κ] at *; omega⟩ = B.row (pick k) := by
    intro k; ext j
    have hnot : ¬ rW + k.val < rW := by omega
    dsimp only [Mlead, Matrix.row_apply]
    rw [Matrix.of_apply, dif_neg hnot]
    simp [pick]
  have hMlead_ind : LinearIndependent ℚ Mlead.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsplit : ∑ t : Fin r, g t • Mlead.row t =
        (∑ l : Fin rW, g ⟨l.val, lt_of_lt_of_le l.isLt hrW_le_r⟩ • CW.row l) +
        (∑ k : Fin κ, g ⟨rW + k.val, by dsimp only [κ] at *; omega⟩ • B.row (pick k)) := by
      rw [sum_fin_split hrW_le_r]
      congr 1
      · refine Finset.sum_congr rfl fun l _ => by rw [hMlead_row_lt l]
      · refine Finset.sum_congr rfl fun k _ => by rw [hMlead_row_ge k]
    have hreidx : ∑ l : Fin rW, g ⟨l.val, lt_of_lt_of_le l.isLt hrW_le_r⟩ • CW.row l =
        ∑ t : Fin rW, g ⟨(e_lt t).val, lt_of_lt_of_le (e_lt t).isLt hrW_le_r⟩ •
          (fun j => Mcat j (pivC ⟨t.val, lt_of_lt_of_le t.isLt hrW_le_r⟩)) := by
      rw [← Equiv.sum_comp e_lt (fun l : Fin rW => g ⟨l.val, lt_of_lt_of_le l.isLt hrW_le_r⟩ • CW.row l)]
      exact Finset.sum_congr rfl fun t _ => by rw [hMcat_piv_lt t]
    rw [hsplit, hreidx] at hg
    let hvec : Fin r → ℚ := fun t =>
      if ht : t.val < rW then g ⟨(e_lt ⟨t.val, ht⟩).val, lt_of_lt_of_le (e_lt ⟨t.val, ht⟩).isLt hrW_le_r⟩
      else g t
    have hsum_piv : ∑ t : Fin r, hvec t • (fun j => Mcat j (pivC t)) = 0 := by
      rw [← hg, sum_fin_split hrW_le_r]
      congr 1
      · refine Finset.sum_congr rfl fun l _ => by dsimp only [hvec]; rw [dif_pos l.isLt]
      · refine Finset.sum_congr rfl fun k _ => by
          have hnot : ¬ rW + k.val < rW := by omega
          dsimp only [hvec]; rw [dif_neg hnot, hMcat_piv_ge k]
    have hzero := Fintype.linearIndependent_iff.mp hMcat_pivs.1 hvec hsum_piv
    intro t
    by_cases ht : t.val < rW
    · obtain ⟨l, hl⟩ := e_lt.surjective ⟨t.val, ht⟩
      have hl0 := hzero ⟨l.val, lt_of_lt_of_le l.isLt hrW_le_r⟩
      dsimp only [hvec] at hl0
      rw [dif_pos l.isLt] at hl0
      have hteq : (⟨(e_lt ⟨l.val, l.isLt⟩).val, lt_of_lt_of_le (e_lt ⟨l.val, l.isLt⟩).isLt hrW_le_r⟩ : Fin r) = t :=
        Fin.ext (congrArg (fun x : Fin rW => x.val) hl)
      rwa [hteq] at hl0
    · have ht0 := hzero t
      dsimp only [hvec] at ht0
      rwa [dif_neg ht] at ht0
  have hB_in_Mlead : ∀ i : Fin s, ∃ qc : Fin r → ℚ, Matrix.mulVec (Matrix.transpose Mlead) qc = B i := by
    intro i
    have hc := hMcat_pivs.2 ⟨rW + i.val, by omega⟩
    have hBi : (fun j : Fin n => Mcat j ⟨rW + i.val, by omega⟩) = B i := by
      ext j
      have hnot : ¬ rW + i.val < rW := by omega
      dsimp only [Mcat, McatT]
      rw [Matrix.transpose_apply, Matrix.of_apply, dif_neg hnot]
      simp [Nat.add_sub_cancel_left]
    rw [hBi] at hc
    let α : Fin r → ℚ := fun t => stC.mat ⟨t.val, lt_of_lt_of_le t.isLt stC.curRow_le⟩ ⟨rW + i.val, by omega⟩
    have hc_split : B i =
        (∑ t : Fin rW, α ⟨t.val, lt_of_lt_of_le t.isLt hrW_le_r⟩ • CW.row (e_lt t)) +
        (∑ k : Fin κ, α ⟨rW + k.val, by dsimp only [κ] at *; omega⟩ • B.row (pick k)) := by
      rw [hc, sum_fin_split hrW_le_r]
      congr 1
      · refine Finset.sum_congr rfl fun t _ => by rw [hMcat_piv_lt t]
      · refine Finset.sum_congr rfl fun k _ => by rw [hMcat_piv_ge k]
    have hc_reidx : ∑ t : Fin rW, α ⟨t.val, lt_of_lt_of_le t.isLt hrW_le_r⟩ • CW.row (e_lt t) =
        ∑ l : Fin rW, α ⟨(e_lt.symm l).val, lt_of_lt_of_le (e_lt.symm l).isLt hrW_le_r⟩ • CW.row l := by
      rw [← Equiv.sum_comp e_lt.symm (fun l => α ⟨l.val, lt_of_lt_of_le l.isLt hrW_le_r⟩ • CW.row (e_lt l))]
      exact Finset.sum_congr rfl fun l _ => by rw [Equiv.apply_symm_apply]
    rw [hc_reidx] at hc_split
    let qc : Fin r → ℚ := fun t =>
      if ht : t.val < rW then α ⟨(e_lt.symm ⟨t.val, ht⟩).val, lt_of_lt_of_le (e_lt.symm ⟨t.val, ht⟩).isLt hrW_le_r⟩
      else α t
    refine ⟨qc, ?_⟩
    ext j
    have hj := congrFun hc_split j
    rw [hj]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [sum_fin_split hrW_le_r]
    congr 1
    · refine Finset.sum_congr rfl fun l _ => by
        dsimp only [qc, Mlead]
        rw [dif_pos l.isLt, Matrix.of_apply, dif_pos l.isLt, mul_comm]
        rfl
    · refine Finset.sum_congr rfl fun k _ => by
        have hnot : ¬ rW + k.val < rW := by omega
        dsimp only [qc, Mlead]
        rw [dif_neg hnot, Matrix.of_apply, dif_neg hnot, mul_comm]
        simp [Nat.add_sub_cancel_left, Matrix.row_apply]
  obtain ⟨qcFn, pFn, I, E_Q, U_Q, V_Q, hqc_aug, hp_aug, hEQ_def, hUQ_def, hVQ_def,
      hwI_eq, hr_le_s, hr_le_n, hEQ_eq, hVQ_eq, hEQ_deg, hUQ_deg, hVQ_deg, hI_det⟩ :=
    pencil_factor_algebra hrW_le_r A B CW FW hCW_mem hCW_span hFW_deg hFW_eq pick Mlead
      (fun t j => by dsimp only [Mlead]; rw [Matrix.of_apply]) hMlead_ind hB_in_Mlead
  have hwEQ_top : ofFnUnaryWithWord ratEQConstRowCand (unary rW) wCW =
      encodeFinMatrix (encodeRatPoly 1) (Matrix.of fun l : Fin rW => fun j => Polynomial.C (CW l j)) := by
    rw [hwCW', ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinMatrix_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro l _
    unfold ratEQConstRowCand
    dsimp only
    rw [sndWord_pair, fst_pair, listGetWord_encodeFinMatrix encodeRat,
      encodeFinVec_eq_finRange, listMapWord_encodeList, List.map_map]
    conv_rhs => rw [encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro j _
    dsimp only [Function.comp_apply, Matrix.of_apply]
    unfold encodeRatPoly
    rw [encodeList_eq_encodeList_id, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp
  have hwEQ_bot : ofFnUnaryWithWord
      (fun q => ratEQSlopeRowCand (pair (fst (fst q)) (listGetWord (sndWord q) (sndWord (fst q)))))
      (unary κ) (pair (pair (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B))
        (encodeFinVec (fun i : Fin s => unary i.val) pick)) =
      encodeFinMatrix (encodeRatPoly 1) (Matrix.of fun k : Fin κ => SLC.PencilBasis.pencil A B (pick k)) := by
    rw [ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinMatrix_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro k _
    rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, listGetWord_encodeFinVec (fun i : Fin s => unary i.val)]
    unfold ratEQSlopeRowCand
    dsimp only
    rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair,
      listGetWord_encodeFinMatrix encodeRat A _, listGetWord_encodeFinMatrix encodeRat B _,
      encodeFinVec_eq_finRange, listLengthUnaryWord_encodeList, List.length_map,
      List.length_finRange, ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro j _
    dsimp only [Matrix.of_apply, SLC.PencilBasis.pencil]
    rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair,
      ← encodeFinVec_eq_finRange encodeRat (A (pick k)),
      listGetWord_encodeFinVec encodeRat (A (pick k)),
      listGetWord_encodeFinVec encodeRat (B (pick k))]
    unfold encodeRatPoly
    rw [encodeList_eq_encodeList_id, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    simp
  have hwEQ : listAppendWord (ofFnUnaryWithWord ratEQConstRowCand (unary rW) wCW)
      (ofFnUnaryWithWord
        (fun q => ratEQSlopeRowCand (pair (fst (fst q)) (listGetWord (sndWord q) (sndWord (fst q)))))
        (unary κ) (pair (pair (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B))
          (encodeFinVec (fun i : Fin s => unary i.val) pick))) =
      encodeFinMatrix (encodeRatPoly 1) E_Q := by
    rw [hwEQ_top, hwEQ_bot]
    conv_lhs => rw [encodeFinMatrix_eq_finRange, encodeFinMatrix_eq_finRange]
    conv_rhs => rw [encodeFinMatrix_eq_finRange]
    rw [listAppendWord_finRange_split hrW_le_r]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro t _
    by_cases ht : t.val < rW
    · rw [dif_pos ht]; apply congrArg (encodeFinVec (encodeRatPoly 1)); ext j
      rw [hEQ_def t j, dif_pos ht]; rfl
    · rw [dif_neg ht]; apply congrArg (encodeFinVec (encodeRatPoly 1)); ext j
      rw [hEQ_def t j, dif_neg ht]; rfl
  have hwUQ_bot : ofFnUnaryWithWord
      (fun q => ratUQSlopeRowCand (pair (fst (fst q)) (listGetWord (sndWord q) (sndWord (fst q)))))
      (unary κ) (pair (pair (unary n) (unary s))
        (encodeFinVec (fun i : Fin s => unary i.val) pick)) =
      encodeFinMatrix (encodeRatPoly n) (Matrix.of fun k : Fin κ => fun l : Fin s =>
        if l = pick k then 1 else 0) := by
    rw [ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinMatrix_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro k _
    rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, listGetWord_encodeFinVec (fun i : Fin s => unary i.val)]
    unfold ratUQSlopeRowCand
    dsimp only
    rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro l _
    unfold ratUQSlopeEntryCand
    dsimp only [Matrix.of_apply]
    rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair]
    have htail : ofFnUnaryWord (fun _ => encodeRat 0) (unary n) =
        encodeList id (List.replicate n (encodeRat 0)) := by
      unfold ofFnUnaryWord
      rw [ofFnUnaryWithWord_eq]
      apply congrArg (encodeList id)
      apply List.ext_getElem <;> simp
    rw [htail]
    have henc1 : encodeRatPoly n 1 = pair (encodeRat 1) (encodeList id (List.replicate n (encodeRat 0))) := by
      unfold encodeRatPoly
      rw [encodeList_eq_encodeList_id, List.ofFn_succ, List.map_cons, List.map_ofFn,
        encodeList_cons, id_eq, Fin.val_zero, Polynomial.coeff_one_zero]
      congr 2
      apply List.ext_getElem <;> simp [Polynomial.coeff_one]
    have henc0 : encodeRatPoly n 0 = pair (encodeRat 0) (encodeList id (List.replicate n (encodeRat 0))) := by
      unfold encodeRatPoly
      rw [encodeList_eq_encodeList_id, List.ofFn_succ, List.map_cons, List.map_ofFn,
        encodeList_cons, id_eq, Fin.val_zero, Polynomial.coeff_zero]
      congr 2
      apply List.ext_getElem <;> simp
    by_cases hlp : l = pick k
    · subst hlp; simp [henc1]
    · have hne_u : unary l.val ≠ unary (pick k).val := fun h => hlp (Fin.ext (by simpa using congrArg List.length h))
      simp [hlp, hne_u, henc0]
  have hwUQ : listAppendWord wFW
      (ofFnUnaryWithWord
        (fun q => ratUQSlopeRowCand (pair (fst (fst q)) (listGetWord (sndWord q) (sndWord (fst q)))))
        (unary κ) (pair (pair (unary n) (unary s))
          (encodeFinVec (fun i : Fin s => unary i.val) pick))) =
      encodeFinMatrix (encodeRatPoly n) U_Q := by
    rw [hwFW', hwUQ_bot]
    conv_lhs => rw [encodeFinMatrix_eq_finRange, encodeFinMatrix_eq_finRange]
    conv_rhs => rw [encodeFinMatrix_eq_finRange]
    rw [listAppendWord_finRange_split hrW_le_r]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro t _
    by_cases ht : t.val < rW
    · rw [dif_pos ht]; apply congrArg (encodeFinVec (encodeRatPoly n)); ext l
      rw [hUQ_def t l, dif_pos ht]
    · rw [dif_neg ht]; apply congrArg (encodeFinVec (encodeRatPoly n)); ext l
      rw [hUQ_def t l, dif_neg ht]; rfl
  have hwMlead : listAppendWord wCW
      (ofFnUnaryWithWord
        (fun q => listGetWord (listGetWord (sndWord q) (sndWord (fst q))) (fst (fst q)))
        (unary κ) (pair (encodeFinMatrix encodeRat B) (encodeFinVec (fun i : Fin s => unary i.val) pick))) =
      encodeFinMatrix encodeRat Mlead := by
    rw [hwCW']
    have hwBpick : ofFnUnaryWithWord
        (fun q => listGetWord (listGetWord (sndWord q) (sndWord (fst q))) (fst (fst q)))
        (unary κ) (pair (encodeFinMatrix encodeRat B) (encodeFinVec (fun i : Fin s => unary i.val) pick)) =
        encodeFinMatrix encodeRat (Matrix.of fun k : Fin κ => B (pick k)) := by
      rw [ofFnUnaryWithWord_eq]
      conv_rhs => rw [encodeFinMatrix_eq_finRange]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro k _
      rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair,
        listGetWord_encodeFinVec (fun i : Fin s => unary i.val),
        listGetWord_encodeFinMatrix encodeRat]
      rfl
    rw [hwBpick]
    conv_lhs => rw [encodeFinMatrix_eq_finRange, encodeFinMatrix_eq_finRange]
    conv_rhs => rw [encodeFinMatrix_eq_finRange]
    rw [listAppendWord_finRange_split hrW_le_r]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro t _
    by_cases ht : t.val < rW
    · rw [dif_pos ht]; apply congrArg (encodeFinVec encodeRat); ext j; dsimp only [Mlead]; rw [Matrix.of_apply, dif_pos ht]
    · rw [dif_neg ht]; apply congrArg (encodeFinVec encodeRat); ext j
      change B (pick ⟨t.val - rW, _⟩) j = (if ht : t.val < rW then CW ⟨t.val, ht⟩ j else B (pick ⟨t.val - rW, _⟩) j)
      rw [dif_neg ht]
  have hwVQ : ofFnUnaryWithWord ratVQRowCand (unary s)
      (pair4 (pair3 (unary n) (unary rW) (unary r))
        (pair (matTransposeWord (unary n) (encodeFinMatrix encodeRat Mlead))
          (matTransposeWord (unary n) wCW))
        (pair (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B))
        (encodeFinVec (fun i : Fin s => unary i.val) pick)) =
      encodeFinMatrix (encodeRatPoly 1) V_Q := by
    rw [hwCW', matTransposeWord_encode encodeRat Mlead, matTransposeWord_encode encodeRat CW,
      ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinMatrix_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro i _
    unfold ratVQRowCand
    dsimp only
    rw [sndWord_pair, fst_pair, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
      fst3_pair3, snd3_pair3, thd3_pair3, fst_pair, sndWord_pair, fst_pair, sndWord_pair,
      listGetWord_encodeFinMatrix encodeRat A i, listGetWord_encodeFinMatrix encodeRat B i,
      ratSolveLinearWord_encodeFinMatrix (Matrix.transpose Mlead) (B i), hqc_aug i, sndWord_pair]
    have hwc_eq : ofFnUnaryWithWord (fun r => listGetWord (fst (fst r) ++ sndWord r) (sndWord (fst r)))
        (listLengthUnaryWord (encodeFinVec (fun i : Fin s => unary i.val) pick))
        (pair (unary rW) (encodeFinVec encodeRat (qcFn i))) =
        encodeFinVec encodeRat (fun k : Fin κ => qcFn i ⟨rW + k.val, by omega⟩) := by
      rw [encodeFinVec_eq_finRange, listLengthUnaryWord_encodeList, List.length_map,
        List.length_finRange, ofFnUnaryWithWord_eq]
      conv_rhs => rw [encodeFinVec_eq_finRange]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro k _
      rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, hunary_add,
        show unary (rW + k.val) = unary (⟨rW + k.val, by omega⟩ : Fin r).val from rfl,
        listGetWord_encodeFinVec encodeRat]
    rw [hwc_eq]
    have hwresA_eq : ofFnUnaryWithWord ratResAJCand (unary n)
        (pair4 (encodeFinVec encodeRat (A i))
          (encodeFinMatrix encodeRat A) (encodeFinVec (fun i : Fin s => unary i.val) pick)
          (encodeFinVec encodeRat (fun k : Fin κ => qcFn i ⟨rW + k.val, by omega⟩))) =
        encodeFinVec encodeRat (A.row i - ∑ k : Fin κ, qcFn i ⟨rW + k.val, by omega⟩ • A.row (pick k)) := by
      rw [ofFnUnaryWithWord_eq]
      conv_rhs => rw [encodeFinVec_eq_finRange]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro j _
      unfold ratResAJCand
      dsimp only
      rw [sndWord_pair, fst_pair, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
        encodeFinVec_eq_finRange (fun i : Fin s => unary i.val), listLengthUnaryWord_encodeList, List.length_map,
        List.length_finRange, ofFnUnaryWithWord_eq]
      have hcolPick' : encodeList id ((List.finRange κ).map (fun r_1 =>
          listGetWord (fst (fst (fst (pair (pair (pair (unary j.val) (encodeFinMatrix encodeRat A))
            (encodeList id ((List.finRange κ).map (fun i => unary (pick i).val)))) (unary r_1.val)))))
            (listGetWord (listGetWord (sndWord (pair (pair (pair (unary j.val) (encodeFinMatrix encodeRat A))
              (encodeList id ((List.finRange κ).map (fun i => unary (pick i).val)))) (unary r_1.val)))
              (sndWord (fst (pair (pair (pair (unary j.val) (encodeFinMatrix encodeRat A))
                (encodeList id ((List.finRange κ).map (fun i => unary (pick i).val)))) (unary r_1.val)))))
              (sndWord (fst (fst (pair (pair (pair (unary j.val) (encodeFinMatrix encodeRat A))
                (encodeList id ((List.finRange κ).map (fun i => unary (pick i).val)))) (unary r_1.val)))))))) =
          encodeFinVec encodeRat (fun k : Fin κ => A (pick k) j) := by
        rw [encodeFinVec_eq_finRange]
        apply congrArg (encodeList id)
        apply List.map_congr_left
        intro k _
        rw [sndWord_pair, fst_pair, fst_pair, fst_pair, sndWord_pair, sndWord_pair,
          listGetWord_encodeList k.val _ (by simp), List.getElem_map, List.getElem_finRange,
          listGetWord_encodeFinMatrix encodeRat, listGetWord_encodeFinVec encodeRat]
        rfl
      rw [hcolPick', listGetWord_encodeFinVec encodeRat (A i) j,
        ratDotWord_encodeFinVec, ratSubWord_encodeRat]
      simp [dotProduct, Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [hwresA_eq, ratSolveLinearWord_encodeFinMatrix (Matrix.transpose CW), hp_aug i, sndWord_pair]
    have hleft_eq : ofFnUnaryWithWord
        (fun r_1 => encodeList id [listGetWord (sndWord r_1) (fst (fst r_1)),
          listGetWord (sndWord r_1) (sndWord (fst r_1))])
        (unary rW) (pair (encodeFinVec encodeRat (pFn i)) (encodeFinVec encodeRat (qcFn i))) =
        encodeFinVec (encodeRatPoly 1) (fun l : Fin rW =>
          Polynomial.C (pFn i l) + Polynomial.C (qcFn i ⟨l.val, lt_of_lt_of_le l.isLt hrW_le_r⟩) * Polynomial.X) := by
      rw [ofFnUnaryWithWord_eq]
      conv_rhs => rw [encodeFinVec_eq_finRange]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro l _
      rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, listGetWord_encodeFinVec encodeRat,
        show unary l.val = unary (⟨l.val, lt_of_lt_of_le l.isLt hrW_le_r⟩ : Fin r).val from rfl,
        listGetWord_encodeFinVec encodeRat]
      unfold encodeRatPoly
      rw [encodeList_eq_encodeList_id, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp
    have hright_eq : listMapWord (fun e => encodeList id [e, encodeRat 0])
        (encodeFinVec encodeRat (fun k : Fin κ => qcFn i ⟨rW + k.val, by omega⟩)) =
        encodeFinVec (encodeRatPoly 1) (fun k : Fin κ =>
          Polynomial.C (qcFn i ⟨rW + k.val, by omega⟩)) := by
      rw [encodeFinVec_eq_finRange, listMapWord_encodeList, List.map_map]
      conv_rhs => rw [encodeFinVec_eq_finRange]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro k _
      dsimp only [Function.comp_apply]
      unfold encodeRatPoly
      rw [encodeList_eq_encodeList_id, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
      simp
    rw [hleft_eq, hright_eq]
    conv_lhs => rw [encodeFinVec_eq_finRange, encodeFinVec_eq_finRange]
    conv_rhs => rw [encodeFinVec_eq_finRange]
    rw [listAppendWord_finRange_split hrW_le_r]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro t _
    by_cases ht : t.val < rW
    · rw [dif_pos ht, hVQ_def i t, dif_pos ht]
    · rw [dif_neg ht, hVQ_def i t, dif_neg ht]
  refine ⟨r, E_Q, U_Q, V_Q, I, hr_le_s, hr_le_n, hEQ_eq, hVQ_eq, hEQ_deg, hUQ_deg, hVQ_deg, hI_det, ?_⟩
  have hwCW_u0 : ofFnUnaryWithWord ratCWRowCand (unary rW)
      (pair3 (unary n) wpivU (encodeFinMatrix encodeRat U0)) = encodeFinMatrix encodeRat CW := by
    rw [← hwU0']
    exact hwCW'
  have hwMcat_cw : matTransposeWord (unary n) (listAppendWord (encodeFinMatrix encodeRat CW) (encodeFinMatrix encodeRat B)) =
      encodeFinMatrix encodeRat Mcat := by
    rw [← hwCW']
    exact hwMcat
  have hwEQ_cw : listAppendWord (ofFnUnaryWithWord ratEQConstRowCand (unary rW) (encodeFinMatrix encodeRat CW))
      (ofFnUnaryWithWord
        (fun q => ratEQSlopeRowCand (pair (fst (fst q)) (listGetWord (sndWord q) (sndWord (fst q)))))
        (unary κ) (pair (pair (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B))
          (encodeFinVec (fun i : Fin s => unary i.val) pick))) =
      encodeFinMatrix (encodeRatPoly 1) E_Q := by
    rw [← hwCW']
    exact hwEQ
  have hwMlead_cw : listAppendWord (encodeFinMatrix encodeRat CW)
      (ofFnUnaryWithWord
        (fun q => listGetWord (listGetWord (sndWord q) (sndWord (fst q))) (fst (fst q)))
        (unary κ) (pair (encodeFinMatrix encodeRat B) (encodeFinVec (fun i : Fin s => unary i.val) pick))) =
      encodeFinMatrix encodeRat Mlead := by
    rw [← hwCW']
    exact hwMlead
  have hwVQ_cw : ofFnUnaryWithWord ratVQRowCand (unary s)
      (pair4 (pair3 (unary n) (unary rW) (unary r))
        (pair (matTransposeWord (unary n) (encodeFinMatrix encodeRat Mlead))
          (matTransposeWord (unary n) (encodeFinMatrix encodeRat CW)))
        (pair (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B))
        (encodeFinVec (fun i : Fin s => unary i.val) pick)) =
      encodeFinMatrix (encodeRatPoly 1) V_Q := by
    rw [← hwCW']
    exact hwVQ
  have hwPick' : ofFnUnaryWithWord
      (fun q => unarySubWord (listGetWord (fst (fst q) ++ sndWord q) (sndWord (fst q))) (fst (fst q)))
      (unary ((rrefRunMath Mcat (rW + s)).curRow - (rrefRunMath U0 ((n + 1) * s)).curRow))
      (pair (unary (rrefRunMath U0 ((n + 1) * s)).curRow)
        (encodeList id ((rrefRunMath Mcat (rW + s)).pivCols.map (fun c => unary c.val)))) =
      encodeFinVec (fun i : Fin s => unary i.val) pick := by
    simpa only [unarySubWord_unary] using hwPick
  unfold ratPencilBasisWord
  dsimp only
  have htrue : true :: unary n = unary (n + 1) := (List.replicate_succ).symm
  rw [htrue, unaryMulWord_unary, unaryMulWord_unary, ratStageNullMatrixWord_encode A B,
    ratRREFWord_encodeFinMatrix K, snd3_pair3, thd3_pair3, hwU0',
    ratRREFWord_encodeFinMatrix U0, fst3_pair3, snd3_pair3, hwCW_u0, hwMcat_cw,
    hunary_add, ratRREFWord_encodeFinMatrix Mcat, fst3_pair3, snd3_pair3,
    unarySubWord_unary, hwPick', hwEQ_cw, hwUQ, hwMlead_cw,
    ratRREFWord_encodeFinMatrix Mlead, snd3_pair3, hwVQ_cw, hwI_eq,
    ← encodeRatPolyMatrix_eq 1 E_Q, ← encodeRatPolyMatrix_eq n U_Q, ← encodeRatPolyMatrix_eq 1 V_Q]

/-! ### Lemma 34: Polynomial-Time Integer Pencil Factorization and Modulus -/

private theorem ratPolyMatScaleClearWord_of_int {a b deg D : ℕ}
    (M : Matrix (Fin a) (Fin b) (Polynomial ℚ))
    (N : Matrix (Fin a) (Fin b) (Polynomial ℤ))
    (_hM : ∀ i j, (M i j).natDegree ≤ deg)
    (_hN : ∀ i j, (N i j).natDegree ≤ deg)
    (hrat : SLC.IntegerLift.rational N = Polynomial.C (D : ℚ) • M) :
    ratPolyMatScaleClearWord (encodeNat D) (encodeRatPolyMatrix deg M) =
      encodeIntPolyMatrix deg N := by
  have hk_eq : intOfNatWord (encodeNat D) = encodeInt (D : ℤ) :=
    intOfNatWord_encodeNat D
  have hD_rat : pair (intOfNatWord (encodeNat D)) [true] = encodeRat (D : ℚ) := by
    have henc : encodeRat (D : ℚ) = pair (encodeInt (D : ℤ)) (encodeNat 1) := by
      simp [encodeRat, Rat.num_natCast, Rat.den_natCast]
    rw [henc, hk_eq]
    rfl
  have hmul_int : ∀ (i : Fin a) (j : Fin b) (k : Fin (deg + 1)),
      (M i j).coeff k.val * (D : ℚ) = ((N i j).coeff k.val : ℚ) := by
    intro i j k
    have hcoeff := congrArg (fun p : Polynomial ℚ => p.coeff k.val) (congrFun (congrFun hrat i) j)
    have hlhs : (SLC.IntegerLift.rational N i j).coeff k.val = ((N i j).coeff k.val : ℚ) := by
      unfold SLC.IntegerLift.rational
      simp [Polynomial.coeff_map]
    have hrhs : ((Polynomial.C (D : ℚ) • M) i j).coeff k.val = (D : ℚ) * (M i j).coeff k.val := by
      simp only [Matrix.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul]
    rw [hlhs, hrhs, mul_comm] at hcoeff
    exact hcoeff.symm
  unfold ratPolyMatScaleClearWord
  dsimp only
  rw [hD_rat, encodeRatPolyMatrix_eq, encodeFinMatrix_eq_encodeList_id, listMapWithWord_encodeList]
  unfold encodeIntPolyMatrix
  conv_rhs => rw [encodeList_eq_encodeList_id]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi_a : i < a := by simpa using hi
    simp only [List.getElem_map, List.getElem_ofFn, List.getElem_finRange, Fin.coe_cast,
      Function.comp_apply]
    unfold ratPolyScaleClearRow
    rw [fst_pair, sndWord_pair, listMapWithWord_encodeList]
    conv_rhs => rw [encodeList_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro j hj _
      have hj_b : j < b := by simpa using hj
      simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply]
      unfold ratPolyScaleClearPoly encodeRatPoly encodeIntPoly
      rw [fst_pair, sndWord_pair, encodeList_eq_encodeList_id, listMapWithWord_encodeList]
      conv_rhs => rw [encodeList_eq_encodeList_id]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro l hl _
        have hl_d : l < deg + 1 := by simpa using hl
        simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, fst_pair, sndWord_pair,
          Fin.cast_mk, ratMulWord_encodeRat, hmul_int ⟨i, hi_a⟩ ⟨j, hj_b⟩ ⟨l, hl_d⟩]
        have henc : encodeRat (((N ⟨i, hi_a⟩ ⟨j, hj_b⟩).coeff l : ℤ) : ℚ) =
            pair (encodeInt ((N ⟨i, hi_a⟩ ⟨j, hj_b⟩).coeff l)) [true] := by
          simp [encodeRat, encodeNat, natToBits]
        rw [henc, fst_pair]

private def submatrixColsRow (q : Word) : Word :=
  let env := fst q
  let wr := fst env
  let wI := sndWord env
  let wrow := sndWord q
  ofFnUnaryWithWord (fun s => listGetWord (listGetWord (sndWord s) (sndWord (fst s))) (fst (fst s)))
    wr (pair wrow wI)

private theorem polyTime_submatrixColsRow (kit : PolyTimeKit) : TMPolyTime submatrixColsRow :=
  let fenv := kit.fst
  let fwr := kit.comp kit.fst fenv
  let fwI := kit.comp kit.snd fenv
  let fwrow := kit.snd
  let hcell : TMPolyTime (fun s =>
      listGetWord (listGetWord (sndWord s) (sndWord (fst s))) (fst (fst s))) :=
    polyTime_listGet kit
      (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
      (kit.comp kit.fst kit.fst)
  polyTime_ofFnUnaryWith2 kit hcell fwr (kit.pair_fun fwrow fwI)

private def intPolyDetAtNatCand (p : Word) : Word :=
  let arg := fst p
  let wr := fst arg
  let wI := fst (sndWord arg)
  let wErat := sndWord (sndWord arg)
  let wtU := sndWord p
  let wEval := ratPolyMatEvalAtNatWord wtU wErat
  let wSub := listMapWithWord submatrixColsRow (pair wr wI) wEval
  ratDetWord wr wSub

private theorem polyTime_intPolyDetAtNatCand (kit : PolyTimeKit) :
    TMPolyTime intPolyDetAtNatCand :=
  let farg := kit.fst
  let fwr := kit.comp kit.fst farg
  let fwI := kit.comp kit.fst (kit.comp kit.snd farg)
  let fwErat := kit.comp kit.snd (kit.comp kit.snd farg)
  let fwtU := kit.snd
  let fwEval := polyTime_ratPolyMatEvalAtNat kit fwtU fwErat
  let fwSub := polyTime_listMapWith kit (polyTime_submatrixColsRow kit) (kit.pair_fun fwr fwI) fwEval
  polyTime_ratDet kit fwr fwSub

/-- Compute `encodeNat (IntegerLift.modulus E I)` from `(wr, wI, wE)` matching
`(unary r, encodeFinVec (fun j : Fin n => unary j.val) I, encodeIntPolyMatrix 1 E)`. -/
def intPolyDetModulusWord (wr wI wE : Word) : Word :=
  let wErat := listMapWord (listMapWord (listMapWord (fun wz => pair wz [true]))) wE
  let wvals := ofFnUnaryWithWord intPolyDetAtNatCand (true :: wr) (pair wr (pair wI wErat))
  let wdetQ := vandermondeInterpWord wr wvals
  natListGcdWord (listMapWord (fun wc => intAbsNatWord (fst wc)) wdetQ)

private theorem foldl_natGcd_eq_finset_gcd (k : ℕ) (f : ℕ → ℕ) :
    ((List.ofFn fun i : Fin k => f i.val).foldl Nat.gcd 0) = (Finset.range k).gcd f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append]
    simp_rw [Fin.coe_castSucc]
    rw [ih, List.foldl_cons, List.foldl_nil, Fin.val_last, Finset.range_add_one,
      Finset.gcd_insert, Nat.gcd_comm]
    rfl

private theorem finset_range_gcd_int_eq_nat (k : ℕ) (f : ℕ → ℤ) :
    (Finset.range k).gcd f = (((Finset.range k).gcd (fun i => (f i).natAbs) : ℕ) : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.range_add_one, Finset.gcd_insert, Finset.gcd_insert, ih,
      ← Int.coe_gcd, Int.gcd_eq_natAbs, Int.natAbs_natCast]
    rfl

private theorem finset_range_gcd_poly_pad {p : Polynomial ℤ} {k : ℕ} (hk : p.natDegree ≤ k) :
    (Finset.range (k + 1)).gcd p.coeff = (Finset.range (p.natDegree + 1)).gcd p.coeff := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hk
  rw [hm]
  clear hk hm
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show p.natDegree + (m + 1) + 1 = (p.natDegree + m + 1) + 1 by omega,
      Finset.range_add_one, Finset.gcd_insert,
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), gcd_zero_left, Finset.normalize_gcd]
    exact ih

theorem intPolyDetModulusWord_encode {r n : ℕ}
    (E : Matrix (Fin r) (Fin n) (Polynomial ℤ)) (I : Fin r → Fin n)
    (hE : ∀ i j, (E i j).natDegree ≤ 1) :
    intPolyDetModulusWord (unary r)
      (encodeFinVec (fun j : Fin n => unary j.val) I)
      (encodeIntPolyMatrix 1 E) = encodeNat (SLC.IntegerLift.modulus E I) := by
  let E_Q : Matrix (Fin r) (Fin n) (Polynomial ℚ) := SLC.IntegerLift.rational E
  have hE_Q_deg : ∀ i j, (E_Q i j).natDegree ≤ 1 := fun i j =>
    (Polynomial.natDegree_map_le).trans (hE i j)
  have hwErat : listMapWord (listMapWord (listMapWord (fun wz => pair wz [true])))
      (encodeIntPolyMatrix 1 E) = encodeRatPolyMatrix 1 E_Q := by
    unfold encodeIntPolyMatrix
    rw [encodeRatPolyMatrix_eq, encodeFinMatrix_eq_encodeList_id,
      encodeList_eq_encodeList_id, listMapWord_encodeList]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi_r : i < r := by simpa using hi
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, Function.comp_apply]
      rw [encodeList_eq_encodeList_id, listMapWord_encodeList]
      conv_rhs => rw [List.getElem_ofFn, encodeList_eq_encodeList_id]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro j hj _
        have hj_n : j < n := by simpa using hj
        simp only [List.getElem_map, List.getElem_ofFn, List.getElem_finRange, Fin.coe_cast,
          Function.comp_apply]
        unfold encodeIntPoly encodeRatPoly
        rw [encodeList_eq_encodeList_id, listMapWord_encodeList]
        conv_rhs => rw [encodeList_eq_encodeList_id]
        apply congrArg (encodeList id)
        apply List.ext_getElem
        · simp
        · intro k hk _
          have hk_d : k < 2 := by simpa using hk
          simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply,
            E_Q, SLC.IntegerLift.rational, Matrix.map_apply, SLC.PencilBasis.liftQ,
            Polynomial.coe_mapRingHom, Polynomial.coeff_map, Int.coe_castRingHom]
          have henc : encodeRat (((E ⟨i, hi_r⟩ ⟨j, hj_n⟩).coeff k : ℤ) : ℚ) =
              pair (encodeInt ((E ⟨i, hi_r⟩ ⟨j, hj_n⟩).coeff k)) [true] := by
            simp [encodeRat, encodeNat, natToBits]
          exact henc.symm
  let pZ : Polynomial ℤ := (E.submatrix id I).det
  let pQ : Polynomial ℚ := (E_Q.submatrix id I).det
  have hpZ_deg : pZ.natDegree ≤ r := by
    simpa only [mul_one] using SLC.RecurrenceProjection.degree_minor hE id I
  have hpQ_eq : pQ = SLC.PencilBasis.liftQ pZ := by
    dsimp only [pQ, pZ, E_Q, SLC.IntegerLift.rational]
    rw [RingHom.map_det]
    rfl
  have hpQ_deg : pQ.natDegree ≤ r := by
    rw [hpQ_eq]
    exact Polynomial.natDegree_map_le.trans hpZ_deg
  have hwvals : ofFnUnaryWithWord intPolyDetAtNatCand (true :: unary r)
      (pair (unary r) (pair (encodeFinVec (fun j : Fin n => unary j.val) I)
        (encodeRatPolyMatrix 1 E_Q))) =
      encodeFinVec encodeRat (fun t : Fin (r + 1) => pQ.eval (t.val : ℚ)) := by
    have htrue : true :: unary r = unary (r + 1) := (List.replicate_succ).symm
    rw [htrue, ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro t _
    unfold intPolyDetAtNatCand
    dsimp only
    rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, fst_pair, sndWord_pair,
      ratPolyMatEvalAtNatWord_encode E_Q hE_Q_deg t.val]
    have hwSub : listMapWithWord submatrixColsRow
        (pair (unary r) (encodeFinVec (fun j : Fin n => unary j.val) I))
        (encodeFinMatrix encodeRat (E_Q.map (Polynomial.eval (t.val : ℚ)))) =
        encodeFinMatrix encodeRat ((E_Q.submatrix id I).map (Polynomial.eval (t.val : ℚ))) := by
      rw [encodeFinMatrix_eq_finRange, listMapWithWord_encodeList, List.map_map]
      conv_rhs => rw [encodeFinMatrix_eq_finRange]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp_apply, submatrixColsRow]
      rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, ofFnUnaryWithWord_eq]
      conv_rhs => rw [encodeFinVec_eq_finRange]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro j _
      rw [sndWord_pair, fst_pair, sndWord_pair, fst_pair,
        listGetWord_encodeFinVec (fun j : Fin n => unary j.val),
        listGetWord_encodeFinVec encodeRat]
      rfl
    rw [hwSub, ratDetWord_encodeFinMatrix]
    apply congrArg encodeRat
    dsimp only [pQ]
    have hdet := RingHom.map_det (Polynomial.evalRingHom (t.val : ℚ)) (E_Q.submatrix id I)
    exact hdet.symm
  unfold intPolyDetModulusWord
  dsimp only
  rw [hwErat, hwvals, vandermondeInterpWord_encodeFinVec r pQ hpQ_deg]
  have hgcd_list : listMapWord (fun wc => intAbsNatWord (fst wc)) (encodeRatPoly r pQ) =
      encodeList encodeNat (List.ofFn fun l : Fin (r + 1) => (pZ.coeff l.val).natAbs) := by
    unfold encodeRatPoly
    rw [encodeList_eq_encodeList_id, listMapWord_encodeList]
    conv_rhs => rw [encodeList_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro l hl _
      have hl_r : l < r + 1 := by simpa using hl
      simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply, hpQ_eq,
        SLC.PencilBasis.liftQ, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
        Int.coe_castRingHom]
      have henc : encodeRat ((pZ.coeff l : ℤ) : ℚ) = pair (encodeInt (pZ.coeff l)) [true] := by
        simp [encodeRat, encodeNat, natToBits]
      rw [henc, fst_pair, intAbsNatWord_encodeInt]
  rw [hgcd_list, natListGcdWord_encodeList, foldl_natGcd_eq_finset_gcd (r + 1) (fun l => (pZ.coeff l).natAbs)]
  apply congrArg encodeNat
  have hz_eq : (((Finset.range (r + 1)).gcd (fun l => (pZ.coeff l).natAbs) : ℕ) : ℤ) =
      (SLC.IntegerLift.modulus E I : ℤ) := by
    rw [← finset_range_gcd_int_eq_nat, finset_range_gcd_poly_pad hpZ_deg]
    change (Finset.range ((SLC.IntegerLift.determinant E I).natDegree + 1)).gcd
        (SLC.IntegerLift.determinant E I).coeff = (SLC.IntegerLift.modulus E I : ℤ)
    exact (SLC.IntegerLift.modulus_gcd E I).symm
  exact Int.ofNat.inj hz_eq

theorem polyTime_intPolyDetModulus (kit : PolyTimeKit) {fr fI fE : Word → Word}
    (hr : TMPolyTime fr) (hI : TMPolyTime fI) (hE : TMPolyTime fE) :
    TMPolyTime (fun x => intPolyDetModulusWord (fr x) (fI x) (fE x)) :=
  let hErat := polyTime_listMap kit
    (polyTime_listMap kit
      (polyTime_listMap kit (kit.pair_fun kit.id (kit.const [true])) kit.id) kit.id) hE
  let hvals := polyTime_ofFnUnaryWith2 kit (polyTime_intPolyDetAtNatCand kit)
    (kit.comp (kit.cons true) hr) (kit.pair_fun hr (kit.pair_fun hI hErat))
  let hdetQ := polyTime_vandermondeInterp kit hr hvals
  polyTime_natListGcd kit (polyTime_listMap kit (polyTime_intAbsNat kit kit.fst) hdetQ)

/-- Validator for Lemma 34 inputs `pair4 (unary s) (unary n) (encodeFinMatrix encodeInt A) (encodeFinMatrix encodeInt B)`. -/
def isValidPencilInputWord (w : Word) : Word :=
  boolWord (isPair4 w &&
    !(isValidIntMatrixWord (fst4 w) (snd4 w) (thd4 w)).isEmpty &&
    !(isValidIntMatrixWord (fst4 w) (snd4 w) (fth4 w)).isEmpty)

theorem isValidPencilInputWord_iff (w : Word) :
    (!(isValidPencilInputWord w).isEmpty) = true ↔
      ∃ (s n : ℕ) (A B : Matrix (Fin s) (Fin n) ℤ),
        w = pair4 (unary s) (unary n) (encodeFinMatrix encodeInt A) (encodeFinMatrix encodeInt B) := by
  unfold isValidPencilInputWord
  rw [not_isEmpty_boolWord]
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hp4, hA⟩, hB⟩
    obtain ⟨ws, wn, wA, wB, rfl⟩ := (isPair4_iff w).mp hp4
    simp only [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4] at hA hB
    have hu_s : (!(isValidUnaryWord ws).isEmpty) = true := by
      unfold isValidIntMatrixWord at hA
      rw [not_isEmpty_boolWord] at hA
      simp only [Bool.and_eq_true] at hA
      exact hA.1.1.1.1
    have hu_n : (!(isValidUnaryWord wn).isEmpty) = true := by
      unfold isValidIntMatrixWord at hA
      rw [not_isEmpty_boolWord] at hA
      simp only [Bool.and_eq_true] at hA
      exact hA.1.1.1.2
    obtain ⟨s, hws⟩ := Option.isSome_iff_exists.mp ((isValidUnaryWord_eq_true_iff ws).mp hu_s)
    obtain ⟨n, hwn⟩ := Option.isSome_iff_exists.mp ((isValidUnaryWord_eq_true_iff wn).mp hu_n)
    have hws' : ws = unary s := (decodeUnary_eq_some_iff ws s).mp hws
    have hwn' : wn = unary n := (decodeUnary_eq_some_iff wn n).mp hwn
    subst hws' hwn'
    obtain ⟨A, rfl⟩ := (isValidIntMatrixWord_iff s n wA).mp hA
    obtain ⟨B, rfl⟩ := (isValidIntMatrixWord_iff s n wB).mp hB
    exact ⟨s, n, A, B, rfl⟩
  · rintro ⟨s, n, A, B, rfl⟩
    have hp4 : isPair4 (pair4 (unary s) (unary n) (encodeFinMatrix encodeInt A) (encodeFinMatrix encodeInt B)) = true :=
      (isPair4_iff _).mpr ⟨_, _, _, _, rfl⟩
    have hA : (!(isValidIntMatrixWord (unary s) (unary n) (encodeFinMatrix encodeInt A)).isEmpty) = true :=
      (isValidIntMatrixWord_iff s n _).mpr ⟨A, rfl⟩
    have hB : (!(isValidIntMatrixWord (unary s) (unary n) (encodeFinMatrix encodeInt B)).isEmpty) = true :=
      (isValidIntMatrixWord_iff s n _).mpr ⟨B, rfl⟩
    simp [hp4, hA, hB]

theorem polyTime_isValidPencilInput (kit : PolyTimeKit) :
    TMPolyTime isValidPencilInputWord := by
  have hp4 := polyTime_isPair4 kit kit.id
  have hA := polyTime_isValidIntMatrix kit
    (polyTime_fst4 kit kit.id) (polyTime_snd4 kit kit.id) (polyTime_thd4 kit kit.id)
  have hB := polyTime_isValidIntMatrix kit
    (polyTime_fst4 kit kit.id) (polyTime_snd4 kit kit.id) (polyTime_fth4 kit kit.id)
  refine tmpoly_congr (fun w => ?_) (polyTime_and kit (polyTime_and kit hp4 hA) hB)
  unfold isValidPencilInputWord
  simp only [not_isEmpty_boolWord]
  cases isPair4 w <;>
    cases (isValidIntMatrixWord (fst4 w) (snd4 w) (thd4 w)).isEmpty <;>
    cases (isValidIntMatrixWord (fst4 w) (snd4 w) (fth4 w)).isEmpty <;> rfl

/-- Constructive polynomial-time Lemma 34 compiler (`PencilBasis.integral_factorization` + `IntegerLift.modulus`).
On valid input `pair4 (unary s) (unary n) (encodeFinMatrix encodeInt A) (encodeFinMatrix encodeInt B)`,
outputs `pair4 (unary r) (pair3 (encodeIntPolyMatrix 1 E) (encodeIntPolyMatrix n U) (encodeRatPolyMatrix 1 V)) (encodeFinVec (fun j : Fin n => unary j.val) I) (encodeNat m)`
with `m = IntegerLift.modulus E I` and full Lemma 34 certificates; outputs `[]` on malformed input. -/
def pencilFactorWord (w : Word) : Word :=
  if (isValidPencilInputWord w).isEmpty then []
  else
    let ws := fst4 w
    let wn := snd4 w
    let wA := thd4 w
    let wB := fth4 w
    let pb := ratPencilBasisWord ws wn (intMatToRatMatWord wA) (intMatToRatMatWord wB)
    let wr := fst4 pb
    let mats := snd4 pb
    let wEQ := fst3 mats
    let wUQ := snd3 mats
    let wVQ := thd3 mats
    let wI := thd4 pb
    let wD := ratPolyMatDenomWord wUQ
    let wU := ratPolyMatScaleClearWord wD wUQ
    let wE := ratPolyMatScaleClearWord wD wEQ
    let wDinv := ratInvWord (pair (intOfNatWord wD) [true])
    let wV := listMapWithWord
      (fun r => listMapWithWord (fun q => ratPolyScaleWord (fst q) (sndWord q)) (fst r) (sndWord r))
      wDinv wVQ
    let wm := intPolyDetModulusWord wr wI wE
    pair4 wr (pair3 wE wU wV) wI wm

theorem pencilFactorWord_valid {s n : ℕ} (A B : Matrix (Fin s) (Fin n) ℤ) :
    ∃ (r : ℕ) (E : Matrix (Fin r) (Fin n) (Polynomial ℤ))
      (U : Matrix (Fin r) (Fin s) (Polynomial ℤ))
      (V : Matrix (Fin s) (Fin r) (Polynomial ℚ))
      (I : Fin r → Fin n),
      r ≤ s ∧ r ≤ n ∧
      SLC.PencilBasis.genericRank (SLC.PencilBasis.pencil A B) = r ∧
      E = U * SLC.PencilBasis.pencil A B ∧
      SLC.IntegerLift.rational (SLC.PencilBasis.pencil A B) = V * SLC.IntegerLift.rational E ∧
      SLC.IntegerLift.rational U * V = 1 ∧
      LinearIndependent SLC.PencilBasis.Qz (SLC.PencilBasis.generic E).row ∧
      (∀ i j, (E i j).natDegree ≤ 1) ∧
      (∀ i j, (U i j).natDegree ≤ n) ∧
      (∀ i j, (V i j).natDegree ≤ 1) ∧
      (E.submatrix id I).det ≠ 0 ∧
      0 < SLC.IntegerLift.modulus E I ∧
      SLC.IntegerLift.Correct A B (SLC.IntegerLift.P₀ U V) (SLC.IntegerLift.modulus E I) ∧
      pencilFactorWord (pair4 (unary s) (unary n) (encodeFinMatrix encodeInt A) (encodeFinMatrix encodeInt B)) =
        pair4 (unary r)
          (pair3 (encodeIntPolyMatrix 1 E) (encodeIntPolyMatrix n U) (encodeRatPolyMatrix 1 V))
          (encodeFinVec (fun j : Fin n => unary j.val) I)
          (encodeNat (SLC.IntegerLift.modulus E I)) := by
  let AQ : Matrix (Fin s) (Fin n) ℚ := A.map (Int.cast : ℤ → ℚ)
  let BQ : Matrix (Fin s) (Fin n) ℚ := B.map (Int.cast : ℤ → ℚ)
  obtain ⟨r, E_Q, U_Q, V_Q, I, hrs, hrn, hEQ_eq, hVQ_eq, hEQ_deg, hUQ_deg, hVQ_deg, hI_det, hpb⟩ :=
    ratPencilBasisWord_encode AQ BQ
  obtain ⟨D, hD_pos, hD_eq, hD_dvd⟩ := ratPolyMatDenomWord_encode (deg := n) U_Q
  let U : Matrix (Fin r) (Fin s) (Polynomial ℤ) := Matrix.of fun i j =>
    ∑ l ∈ Finset.range (n + 1), Polynomial.C (((U_Q i j).coeff l * (D : ℚ)).num) * Polynomial.X ^ l
  have hmul_int : ∀ (i : Fin r) (j : Fin s) (k : Fin (n + 1)),
      ∃ z : ℤ, (U_Q i j).coeff k.val * (D : ℚ) = (z : ℚ) := by
    intro i j k
    obtain ⟨c, hc⟩ := hD_dvd i j k
    refine ⟨((U_Q i j).coeff k.val).num * (c : ℤ), ?_⟩
    conv_lhs => rw [← Rat.num_div_den ((U_Q i j).coeff k.val), hc]
    have hden_ne : (((U_Q i j).coeff k.val).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
    push_cast
    field_simp [hden_ne]
  have hU_deg : ∀ i j, (U i j).natDegree ≤ n := by
    intro i j
    dsimp only [U, Matrix.of_apply]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro l hl
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    simp only [Polynomial.natDegree_X_pow]
    exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
  have hU_coeff : ∀ (i : Fin r) (j : Fin s) (k : Fin (n + 1)),
      (U i j).coeff k.val = ((U_Q i j).coeff k.val * (D : ℚ)).num := by
    intro i j k
    dsimp only [U, Matrix.of_apply]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single k.val]
    · simp
    · intro l _ hlk
      simp [Polynomial.coeff_C_mul_X_pow, Ne.symm hlk]
    · intro hk
      exact absurd (Finset.mem_range.mpr k.isLt) hk
  have hU_rat : SLC.IntegerLift.rational U = Polynomial.C (D : ℚ) • U_Q := by
    ext i j l
    have hlhs : (SLC.IntegerLift.rational U i j).coeff l = ((U i j).coeff l : ℚ) := by
      unfold SLC.IntegerLift.rational
      simp [Polynomial.coeff_map]
    have hrhs : ((Polynomial.C (D : ℚ) • U_Q) i j).coeff l = (D : ℚ) * (U_Q i j).coeff l := by
      simp only [Matrix.smul_apply, smul_eq_mul, Polynomial.coeff_C_mul]
    rw [hlhs, hrhs]
    by_cases hl : l < n + 1
    · let fl : Fin (n + 1) := ⟨l, hl⟩
      rw [show l = fl.val from rfl, hU_coeff i j fl]
      obtain ⟨z, hz⟩ := hmul_int i j fl
      rw [hz, Rat.num_intCast, ← hz, mul_comm]
    · have hl1 : (U i j).natDegree < l := (hU_deg i j).trans_lt (by omega)
      have hl2 : (U_Q i j).natDegree < l := (hUQ_deg i j).trans_lt (by omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt hl1,
        Polynomial.coeff_eq_zero_of_natDegree_lt hl2, Int.cast_zero, mul_zero]
  let E : Matrix (Fin r) (Fin n) (Polynomial ℤ) := U * SLC.PencilBasis.pencil A B
  have hP_cast : SLC.IntegerLift.rational (SLC.PencilBasis.pencil A B) = SLC.PencilBasis.pencil AQ BQ := by
    unfold SLC.IntegerLift.rational
    exact SLC.PencilBasis.cast_pencil A B
  have hE_rat : SLC.IntegerLift.rational E = Polynomial.C (D : ℚ) • E_Q := by
    change E.map SLC.PencilBasis.liftQ = Polynomial.C (D : ℚ) • E_Q
    dsimp only [E]
    rw [Matrix.map_mul, show U.map SLC.PencilBasis.liftQ = SLC.IntegerLift.rational U from rfl,
      show (SLC.PencilBasis.pencil A B).map SLC.PencilBasis.liftQ = SLC.IntegerLift.rational (SLC.PencilBasis.pencil A B) from rfl,
      hU_rat, hP_cast, Matrix.smul_mul, ← hEQ_eq]
  have hE_deg : ∀ i j, (E i j).natDegree ≤ 1 := SLC.PencilBasis.cast_degree E fun i j => by
    have heq : E.map SLC.PencilBasis.liftQ i j = (Polynomial.C (D : ℚ) • E_Q) i j :=
      congrFun (congrFun hE_rat i) j
    rw [heq]
    exact (Polynomial.natDegree_C_mul_le (D : ℚ) (E_Q i j)).trans (hEQ_deg i j)
  have hD_nz : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let V : Matrix (Fin s) (Fin r) (Polynomial ℚ) := Polynomial.C ((D : ℚ)⁻¹) • V_Q
  have hV_deg : ∀ i j, (V i j).natDegree ≤ 1 := fun i j =>
    (Polynomial.natDegree_C_mul_le ((D : ℚ)⁻¹) (V_Q i j)).trans (hVQ_deg i j)
  have hV_eq : SLC.IntegerLift.rational (SLC.PencilBasis.pencil A B) = V * SLC.IntegerLift.rational E := by
    rw [hP_cast, hE_rat, hVQ_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul,
      inv_mul_cancel₀ hD_nz, map_one, one_smul]
  have hE_det : (E.submatrix id I).det ≠ 0 :=
    SLC.PencilBasis.cast_minor hD_nz hE_rat I hI_det
  have hEQ_det_lift : ((E.map SLC.PencilBasis.liftQ).submatrix id I).det ≠ 0 := by
    rw [show E.map SLC.PencilBasis.liftQ = SLC.IntegerLift.rational E from rfl, hE_rat]
    have hsub : ((Polynomial.C (D : ℚ) • E_Q).submatrix id I) = Polynomial.C (D : ℚ) • (E_Q.submatrix id I) := rfl
    rw [hsub, Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (Polynomial.C_ne_zero.mpr hD_nz)) hI_det
  have hE_ind : LinearIndependent SLC.PencilBasis.Qz (SLC.PencilBasis.generic E).row := by
    have h1 := SLC.PencilBasis.independent_of_minor hE_det
    have h2 : (SLC.PencilBasis.generic E).row =
        ((E.submatrix id id).map (SLC.PencilBasis.toField.comp SLC.PencilBasis.liftQ)).row := by
      ext i j; simp [SLC.PencilBasis.generic, SLC.PencilBasis.liftQ]
    have h_nz_gen : ((SLC.PencilBasis.generic E).submatrix id I).det ≠ 0 := by
      have hsub : (SLC.PencilBasis.generic E).submatrix id I =
          SLC.PencilBasis.toField.mapMatrix ((E.map SLC.PencilBasis.liftQ).submatrix id I) := by
        ext i j; simp [SLC.PencilBasis.generic, SLC.PencilBasis.liftQ]
      rw [hsub, ← RingHom.map_det]
      unfold SLC.PencilBasis.toField
      rw [← map_zero (algebraMap (Polynomial ℚ) SLC.PencilBasis.Qz)]
      exact (IsFractionRing.injective (Polynomial ℚ) SLC.PencilBasis.Qz).ne hEQ_det_lift
    exact SLC.PencilBasis.independent_of_minor h_nz_gen
  have hUV : SLC.IntegerLift.rational U * V = 1 := by
    have h1 : (SLC.IntegerLift.rational U * V) * SLC.IntegerLift.rational E =
        (1 : Matrix (Fin r) (Fin r) (Polynomial ℚ)) * SLC.IntegerLift.rational E := by
      rw [Matrix.mul_assoc, ← hV_eq, hP_cast, Matrix.one_mul, ← hP_cast]
      have hmul_lift : (U * SLC.PencilBasis.pencil A B).map SLC.PencilBasis.liftQ =
          U.map SLC.PencilBasis.liftQ * (SLC.PencilBasis.pencil A B).map SLC.PencilBasis.liftQ := Matrix.map_mul
      change (U.map SLC.PencilBasis.liftQ * (SLC.PencilBasis.pencil A B).map SLC.PencilBasis.liftQ) =
        (U * SLC.PencilBasis.pencil A B).map SLC.PencilBasis.liftQ
      exact hmul_lift.symm
    have h_ind_EQ : LinearIndependent (Polynomial ℚ) (SLC.IntegerLift.rational E).row := by
      have hdet : ((SLC.IntegerLift.rational E).submatrix id I).det ≠ 0 := by
        simpa [SLC.IntegerLift.rational, SLC.PencilBasis.liftQ] using hEQ_det_lift
      exact SLC.PencilBasis.independent_of_minor hdet
    ext a b : 1
    have eq : Matrix.vecMul ((SLC.IntegerLift.rational U * V).row a) (SLC.IntegerLift.rational E) =
        Matrix.vecMul ((1 : Matrix (Fin r) (Fin r) (Polynomial ℚ)).row a) (SLC.IntegerLift.rational E) :=
      congrArg (fun M => Matrix.row M a) h1
    exact congrFun (Matrix.vecMul_injective_iff.mpr h_ind_EQ eq) b
  have hrank : SLC.PencilBasis.genericRank (SLC.PencilBasis.pencil A B) = r := by
    unfold SLC.PencilBasis.genericRank
    have hrank_E : (SLC.PencilBasis.generic E).rank = r := by
      have h := hE_ind.rank_matrix
      simpa using h
    rw [← hrank_E]
    apply le_antisymm
    · have hgen_eq : SLC.PencilBasis.generic (SLC.PencilBasis.pencil A B) =
          (V.map SLC.PencilBasis.toField) * (SLC.PencilBasis.generic E) := by
        have hv' := congrArg (fun M => M.map SLC.PencilBasis.toField) hV_eq
        rw [Matrix.map_mul] at hv'
        convert hv' using 1 <;> ext i j <;> simp [SLC.PencilBasis.generic, SLC.IntegerLift.rational, SLC.PencilBasis.liftQ]
      rw [hgen_eq]
      exact Matrix.rank_mul_le_right _ _
    · have hgen_E : SLC.PencilBasis.generic E =
          (U.map (SLC.PencilBasis.toField.comp SLC.PencilBasis.liftQ)) *
            SLC.PencilBasis.generic (SLC.PencilBasis.pencil A B) := by
        dsimp only [E]
        ext i j
        simp [SLC.PencilBasis.generic, Matrix.mul_apply, Polynomial.map_sum, Polynomial.map_mul,
          map_sum, map_mul, SLC.PencilBasis.liftQ]
      rw [hgen_E]
      exact Matrix.rank_mul_le_right _ _
  have hmod_pos : 0 < SLC.IntegerLift.modulus E I := SLC.IntegerLift.modulus_pos E I hE_det
  have hcorr : SLC.IntegerLift.Correct A B (SLC.IntegerLift.P₀ U V) (SLC.IntegerLift.modulus E I) :=
    ⟨hmod_pos, SLC.IntegerLift.degree_projector hU_deg hV_deg,
      SLC.IntegerLift.projector (SLC.PencilBasis.pencil A B) E U V rfl hV_eq,
      fun b => (SLC.IntegerLift.finite_integer_lifting A B E U V I b rfl hV_eq hV_deg hE_det).2.1⟩
  refine ⟨r, E, U, V, I, hrs, hrn, hrank, rfl, hV_eq, hUV, hE_ind, hE_deg, hU_deg, hV_deg,
    hE_det, hmod_pos, hcorr, ?_⟩
  have hval : (!(isValidPencilInputWord (pair4 (unary s) (unary n)
      (encodeFinMatrix encodeInt A) (encodeFinMatrix encodeInt B))).isEmpty) = true :=
    (isValidPencilInputWord_iff _).mpr ⟨s, n, A, B, rfl⟩
  have hne : (isValidPencilInputWord (pair4 (unary s) (unary n)
      (encodeFinMatrix encodeInt A) (encodeFinMatrix encodeInt B))).isEmpty = false := by
    cases hb : (isValidPencilInputWord (pair4 (unary s) (unary n)
      (encodeFinMatrix encodeInt A) (encodeFinMatrix encodeInt B))).isEmpty
    · rfl
    · simp [hb] at hval
  have hwU_eq : ratPolyMatScaleClearWord (encodeNat D) (encodeRatPolyMatrix n U_Q) =
      encodeIntPolyMatrix n U :=
    ratPolyMatScaleClearWord_of_int U_Q U hUQ_deg hU_deg hU_rat
  have hwE_eq : ratPolyMatScaleClearWord (encodeNat D) (encodeRatPolyMatrix 1 E_Q) =
      encodeIntPolyMatrix 1 E :=
    ratPolyMatScaleClearWord_of_int E_Q E hEQ_deg hE_deg hE_rat
  have hwDinv : ratInvWord (pair (intOfNatWord (encodeNat D)) [true]) = encodeRat (D : ℚ)⁻¹ := by
    have henc : encodeRat (D : ℚ) = pair (intOfNatWord (encodeNat D)) [true] := by
      have h1 : encodeRat (D : ℚ) = pair (encodeInt (D : ℤ)) (encodeNat 1) := by
        simp [encodeRat, Rat.num_natCast, Rat.den_natCast]
      rw [h1, intOfNatWord_encodeNat]
      rfl
    rw [← henc, ratInvWord_encodeRat]
  have hwV_eq : listMapWithWord
      (fun r => listMapWithWord (fun q => ratPolyScaleWord (fst q) (sndWord q)) (fst r) (sndWord r))
      (encodeRat (D : ℚ)⁻¹) (encodeRatPolyMatrix 1 V_Q) = encodeRatPolyMatrix 1 V := by
    rw [encodeRatPolyMatrix_eq, encodeFinMatrix_eq_encodeList_id, listMapWithWord_encodeList]
    rw [encodeRatPolyMatrix_eq, encodeFinMatrix_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi_s : i < s := by simpa using hi
      simp only [List.getElem_map, List.getElem_ofFn, List.getElem_finRange, Fin.coe_cast,
        Function.comp_apply, fst_pair, sndWord_pair]
      rw [encodeList_eq_encodeList_id, listMapWithWord_encodeList]
      conv_rhs => rw [encodeList_eq_encodeList_id]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro j hj _
        have hj_r : j < r := by simpa using hj
        simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply,
          fst_pair, sndWord_pair, id_eq, ratPolyScaleWord_encodeRatPoly]
        rfl
  unfold pencilFactorWord
  dsimp only
  rw [if_neg (by simp [hne]), fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
    intMatToRatMatWord_encode A, intMatToRatMatWord_encode B, hpb,
    fst4_pair4, snd4_pair4, thd4_pair4, fst3_pair3, snd3_pair3, thd3_pair3,
    hD_eq, hwU_eq, hwE_eq, hwDinv, hwV_eq, intPolyDetModulusWord_encode E I hE_deg]

theorem pencilFactorWord_bad (w : Word)
    (hbad : ¬ ∃ (s n : ℕ) (A B : Matrix (Fin s) (Fin n) ℤ),
      w = pair4 (unary s) (unary n) (encodeFinMatrix encodeInt A) (encodeFinMatrix encodeInt B)) :
    pencilFactorWord w = [] := by
  have hval : (isValidPencilInputWord w).isEmpty = true := by
    by_contra hne
    have htrue : (!(isValidPencilInputWord w).isEmpty) = true := by
      cases hb : (isValidPencilInputWord w).isEmpty <;> simp_all
    exact hbad ((isValidPencilInputWord_iff w).mp htrue)
  unfold pencilFactorWord
  rw [if_pos hval]

theorem polyTime_pencilFactor (kit : PolyTimeKit) : TMPolyTime pencilFactorWord := by
  let hval := polyTime_isValidPencilInput kit
  let fws := polyTime_fst4 kit kit.id
  let fwn := polyTime_snd4 kit kit.id
  let fwA := polyTime_thd4 kit kit.id
  let fwB := polyTime_fth4 kit kit.id
  let fpb := polyTime_ratPencilBasis kit fws fwn
    (polyTime_intMatToRatMat kit fwA) (polyTime_intMatToRatMat kit fwB)
  let fwr := polyTime_fst4 kit fpb
  let fmats := polyTime_snd4 kit fpb
  let fwEQ := polyTime_fst3 kit fmats
  let fwUQ := polyTime_snd3 kit fmats
  let fwVQ := polyTime_thd3 kit fmats
  let fwI := polyTime_thd4 kit fpb
  let fwD := polyTime_ratPolyMatDenom kit fwUQ
  let fwU := polyTime_ratPolyMatScaleClear kit fwD fwUQ
  let fwE := polyTime_ratPolyMatScaleClear kit fwD fwEQ
  let fwDinv := polyTime_ratInv kit (kit.pair_fun (polyTime_intOfNat kit fwD) (kit.const [true]))
  let fwV := polyTime_listMapWith kit
    (polyTime_listMapWith kit (polyTime_ratPolyScale kit kit.fst kit.snd) kit.fst kit.snd)
    fwDinv fwVQ
  let fwm := polyTime_intPolyDetModulus kit fwr fwI fwE
  refine tmpoly_congr (fun w => ?_)
    (kit.ite (kit.comp kit.isEmpty hval) (kit.const [])
      (polyTime_pair4 kit fwr (polyTime_pair3 kit fwE fwU fwV) fwI fwm))
  unfold pencilFactorWord
  dsimp only
  simp only [not_isEmpty_ite_bool]

/-- Complete Turing-cost-model polynomial-time package for **Lemma 34** (`pencilFactorWord`). -/
theorem computes_pencilFactor :
    ∃ (p : Turing.turingCostModel.Program) (t : ℕ → ℕ),
      SLC.Complexity.PolyTime t ∧
      SLC.Complexity.Computes Turing.turingCostModel p pencilFactorWord t ∧
      (∀ {s n : ℕ} (A B : Matrix (Fin s) (Fin n) ℤ),
        ∃ (r : ℕ) (E : Matrix (Fin r) (Fin n) (Polynomial ℤ))
          (U : Matrix (Fin r) (Fin s) (Polynomial ℤ))
          (V : Matrix (Fin s) (Fin r) (Polynomial ℚ))
          (I : Fin r → Fin n),
          r ≤ s ∧ r ≤ n ∧
          SLC.PencilBasis.genericRank (SLC.PencilBasis.pencil A B) = r ∧
          E = U * SLC.PencilBasis.pencil A B ∧
          SLC.IntegerLift.rational (SLC.PencilBasis.pencil A B) = V * SLC.IntegerLift.rational E ∧
          SLC.IntegerLift.rational U * V = 1 ∧
          LinearIndependent SLC.PencilBasis.Qz (SLC.PencilBasis.generic E).row ∧
          (∀ i j, (E i j).natDegree ≤ 1) ∧
          (∀ i j, (U i j).natDegree ≤ n) ∧
          (∀ i j, (V i j).natDegree ≤ 1) ∧
          (E.submatrix id I).det ≠ 0 ∧
          0 < SLC.IntegerLift.modulus E I ∧
          SLC.IntegerLift.Correct A B (SLC.IntegerLift.P₀ U V) (SLC.IntegerLift.modulus E I) ∧
          pencilFactorWord (pair4 (unary s) (unary n) (encodeFinMatrix encodeInt A) (encodeFinMatrix encodeInt B)) =
            pair4 (unary r)
              (pair3 (encodeIntPolyMatrix 1 E) (encodeIntPolyMatrix n U) (encodeRatPolyMatrix 1 V))
              (encodeFinVec (fun j : Fin n => unary j.val) I)
              (encodeNat (SLC.IntegerLift.modulus E I))) ∧
      (∀ w, (¬ ∃ (s n : ℕ) (A B : Matrix (Fin s) (Fin n) ℤ),
          w = pair4 (unary s) (unary n) (encodeFinMatrix encodeInt A) (encodeFinMatrix encodeInt B)) →
        pencilFactorWord w = []) := by
  obtain ⟨p, t, ht, hcomp⟩ := Turing.computes_of_polyTime (polyTime_pencilFactor RegDSL.regDSL_kit)
  exact ⟨p, t, ht, hcomp, fun A B => pencilFactorWord_valid A B, pencilFactorWord_bad⟩

/-! ### Lemma 70: Polynomial-Time Recurrence Projection & Multiplier Construction -/

private def submatrixRowsWord (wJ wM : Word) : Word :=
  ofFnUnaryWithWord (fun q => listGetWord (listGetWord (sndWord q) (sndWord (fst q))) (fst (fst q)))
    (listLengthUnaryWord wJ) (pair wM wJ)

private theorem submatrixRowsWord_encodeFinMatrix {r m c : ℕ}
    (J : Fin r → Fin m) (M : Matrix (Fin m) (Fin c) ℚ) :
    submatrixRowsWord (encodeFinVec (fun i : Fin m => unary i.val) J) (encodeFinMatrix encodeRat M) =
      encodeFinMatrix encodeRat (M.submatrix J id) := by
  unfold submatrixRowsWord
  rw [encodeFinVec_eq_finRange, listLengthUnaryWord_encodeList, List.length_map, List.length_finRange,
    ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeFinMatrix_eq_finRange]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro k _
  rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair,
    listGetWord_encodeList k.val _ (by simp), List.getElem_map, List.getElem_finRange,
    listGetWord_encodeFinMatrix encodeRat]
  rfl

private theorem polyTime_submatrixRows (kit : PolyTimeKit) {fJ fM : Word → Word}
    (hJ : TMPolyTime fJ) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => submatrixRowsWord (fJ x) (fM x)) :=
  let hcell : TMPolyTime (fun q =>
      listGetWord (listGetWord (sndWord q) (sndWord (fst q))) (fst (fst q))) :=
    polyTime_listGet kit
      (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
      (kit.comp kit.fst kit.fst)
  polyTime_ofFnUnaryWith2 kit hcell (polyTime_listLengthUnary kit hJ) (kit.pair_fun hM hJ)

private def ratUpdateSingleRowWord (wjU wiU wr wM : Word) : Word :=
  let wSingle := ofFnUnaryWithWord (fun q => if sndWord q == fst q then encodeRat 1 else encodeRat 0) wr wiU
  ofFnUnaryWithWord (fun q =>
      if sndWord q == fst (fst (fst q)) then sndWord (fst (fst q)) else listGetWord (sndWord q) (sndWord (fst q)))
    wr (pair (pair wjU wSingle) wM)

private theorem ratUpdateSingleRowWord_encodeFinMatrix {r : ℕ} (i j : Fin r)
    (M : Matrix (Fin r) (Fin r) ℚ) :
    ratUpdateSingleRowWord (unary j.val) (unary i.val) (unary r) (encodeFinMatrix encodeRat M) =
      encodeFinMatrix encodeRat (M.updateRow j (Pi.single i 1)) := by
  unfold ratUpdateSingleRowWord
  have hwSingle : ofFnUnaryWithWord (fun q => if sndWord q == fst q then encodeRat 1 else encodeRat 0)
      (unary r) (unary i.val) = encodeFinVec encodeRat (Pi.single i (1 : ℚ)) := by
    rw [ofFnUnaryWithWord_eq, encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro l _
    rw [sndWord_pair, fst_pair]
    by_cases hli : l = i
    · subst hli; simp
    · have hne : (unary l.val == unary i.val) = false :=
        beq_eq_false_iff_ne.mpr (fun h => hli (Fin.ext (by simpa using congrArg List.length h)))
      simp [hne, Pi.single_apply, hli]
  rw [hwSingle, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeFinMatrix_eq_finRange]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro k _
  rw [sndWord_pair, fst_pair, fst_pair, fst_pair, sndWord_pair, sndWord_pair]
  by_cases hkj : k = j
  · subst hkj; simp [Matrix.updateRow_self]
  · have hne : (unary k.val == unary j.val) = false :=
      beq_eq_false_iff_ne.mpr (fun h => hkj (Fin.ext (by simpa using congrArg List.length h)))
    rw [if_neg (by simp [hne]), listGetWord_encodeFinMatrix encodeRat]
    simp [Matrix.updateRow_ne hkj]

private theorem polyTime_ratUpdateSingleRow (kit : PolyTimeKit) {fj fi fr fM : Word → Word}
    (hj : TMPolyTime fj) (hi : TMPolyTime fi) (hr : TMPolyTime fr) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => ratUpdateSingleRowWord (fj x) (fi x) (fr x) (fM x)) :=
  let hcellS : TMPolyTime (fun q => if sndWord q == fst q then encodeRat 1 else encodeRat 0) :=
    tmpoly_congr (fun q => by simp only [not_isEmpty_ite_bool])
      (kit.ite (kit.wordEq kit.snd kit.fst) (kit.const (encodeRat 1)) (kit.const (encodeRat 0)))
  let hwSingle := polyTime_ofFnUnaryWith2 kit hcellS hr hi
  let hcellR : TMPolyTime (fun q =>
      if sndWord q == fst (fst (fst q)) then sndWord (fst (fst q)) else listGetWord (sndWord q) (sndWord (fst q))) :=
    tmpoly_congr (fun q => by simp only [not_isEmpty_ite_bool])
      (kit.ite (kit.wordEq kit.snd (kit.comp kit.fst (kit.comp kit.fst kit.fst)))
        (kit.comp kit.snd (kit.comp kit.fst kit.fst))
        (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst)))
  polyTime_ofFnUnaryWith2 kit hcellR hr (kit.pair_fun (kit.pair_fun hj hwSingle) hM)

private def ratAdjLEntryAtT (p : Word) : Word :=
  let arg := fst p
  let wtU := sndWord p
  let wr := fst arg
  let wJ := fst (sndWord arg)
  let wL := fst (sndWord (sndWord arg))
  let wiU := fst (sndWord (sndWord (sndWord arg)))
  let wjU := sndWord (sndWord (sndWord (sndWord arg)))
  let wLsub := submatrixRowsWord wJ (ratPolyMatEvalAtNatWord wtU wL)
  ratDetWord wr (ratUpdateSingleRowWord wjU wiU wr wLsub)

private theorem polyTime_ratAdjLEntryAtT (kit : PolyTimeKit) : TMPolyTime ratAdjLEntryAtT :=
  let farg := kit.fst
  let fwtU := kit.snd
  let fwr := kit.comp kit.fst farg
  let fwJ := kit.comp kit.fst (kit.comp kit.snd farg)
  let fwL := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd farg))
  let fwiU := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd farg)))
  let fwjU := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd farg)))
  let fwLsub := polyTime_submatrixRows kit fwJ (polyTime_ratPolyMatEvalAtNat kit fwtU fwL)
  polyTime_ratDet kit fwr (polyTime_ratUpdateSingleRow kit fwjU fwiU fwr fwLsub)

private def ratAdjLEntry (p : Word) : Word :=
  let arg := fst p
  let wjU := sndWord p
  let wr := fst arg
  let wJ := fst (sndWord arg)
  let wL := fst (sndWord (sndWord arg))
  let wiU := sndWord (sndWord (sndWord arg))
  let wvals := ofFnUnaryWithWord ratAdjLEntryAtT (true :: wr) (pair wr (pair wJ (pair wL (pair wiU wjU))))
  vandermondeInterpWord wr wvals

private theorem polyTime_ratAdjLEntry (kit : PolyTimeKit) : TMPolyTime ratAdjLEntry :=
  let farg := kit.fst
  let fwjU := kit.snd
  let fwr := kit.comp kit.fst farg
  let fwJ := kit.comp kit.fst (kit.comp kit.snd farg)
  let fwL := kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd farg))
  let fwiU := kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd farg))
  let fvals := polyTime_ofFnUnaryWith2 kit (polyTime_ratAdjLEntryAtT kit)
    (kit.comp (kit.cons true) fwr)
    (kit.pair_fun fwr (kit.pair_fun fwJ (kit.pair_fun fwL (kit.pair_fun fwiU fwjU))))
  polyTime_vandermondeInterp kit fwr fvals

private def ratAdjLRow (p : Word) : Word :=
  let arg := fst p
  let wiU := sndWord p
  let wr := fst arg
  let wJ := fst (sndWord arg)
  let wL := sndWord (sndWord arg)
  ofFnUnaryWithWord ratAdjLEntry wr (pair wr (pair wJ (pair wL wiU)))

private theorem polyTime_ratAdjLRow (kit : PolyTimeKit) : TMPolyTime ratAdjLRow :=
  let farg := kit.fst
  let fwiU := kit.snd
  let fwr := kit.comp kit.fst farg
  let fwJ := kit.comp kit.fst (kit.comp kit.snd farg)
  let fwL := kit.comp kit.snd (kit.comp kit.snd farg)
  polyTime_ofFnUnaryWith2 kit (polyTime_ratAdjLEntry kit) fwr
    (kit.pair_fun fwr (kit.pair_fun fwJ (kit.pair_fun fwL fwiU)))

/-- Compute `encodeRatPolyMatrix r (L.submatrix J id).adjugate` from `wr = unary r`,
`wJ = encodeFinVec (fun i : Fin m => unary i.val) J`, and `wL = encodeRatPolyMatrix 1 L`. -/
def ratAdjLWord (wr wJ wL : Word) : Word :=
  ofFnUnaryWithWord ratAdjLRow wr (pair wr (pair wJ wL))

private theorem ratAdjLWord_encode {r m : ℕ}
    (L : Matrix (Fin m) (Fin r) (Polynomial ℚ))
    (hL : ∀ a b, (L a b).natDegree ≤ 1) (J : Fin r → Fin m) :
    ratAdjLWord (unary r) (encodeFinVec (fun i : Fin m => unary i.val) J)
      (encodeRatPolyMatrix 1 L) =
      encodeRatPolyMatrix r ((L.submatrix J id).adjugate) := by
  have hadj_deg : ∀ i j, ((L.submatrix J id).adjugate i j).natDegree ≤ r := fun i j => by
    simpa only [mul_one] using
      SLC.RecurrenceProjection.degree_adjugate (M := L.submatrix J id) (fun a b => hL (J a) b) i j
  unfold ratAdjLWord
  rw [ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeRatPolyMatrix_eq, encodeFinMatrix_eq_finRange]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro i _
  unfold ratAdjLRow
  dsimp only
  rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, fst_pair, sndWord_pair,
    ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeFinVec_eq_finRange]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro j _
  unfold ratAdjLEntry
  dsimp only
  rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, fst_pair, sndWord_pair, fst_pair, sndWord_pair]
  have hwvals : ofFnUnaryWithWord ratAdjLEntryAtT (true :: unary r)
      (pair (unary r) (pair (encodeFinVec (fun i : Fin m => unary i.val) J)
        (pair (encodeRatPolyMatrix 1 L) (pair (unary i.val) (unary j.val))))) =
      encodeFinVec encodeRat (fun t : Fin (r + 1) =>
        ((L.submatrix J id).adjugate i j).eval (t.val : ℚ)) := by
    have htrue : true :: unary r = unary (r + 1) := (List.replicate_succ).symm
    rw [htrue, ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro t _
    unfold ratAdjLEntryAtT
    dsimp only
    rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, fst_pair, sndWord_pair, fst_pair,
      sndWord_pair, fst_pair, sndWord_pair,
      ratPolyMatEvalAtNatWord_encode L hL t.val,
      submatrixRowsWord_encodeFinMatrix J (L.map (Polynomial.eval (t.val : ℚ))),
      ratUpdateSingleRowWord_encodeFinMatrix i j ((L.map (Polynomial.eval (t.val : ℚ))).submatrix J id),
      ratDetWord_encodeFinMatrix]
    apply congrArg encodeRat
    rw [Matrix.adjugate_apply]
    have hmap : ((L.map (Polynomial.eval (t.val : ℚ))).submatrix J id).updateRow j (Pi.single i 1) =
        ((L.submatrix J id).updateRow j (Pi.single i 1)).map (Polynomial.eval (t.val : ℚ)) := by
      ext a b
      simp only [Matrix.updateRow_apply, Matrix.submatrix_apply, Matrix.map_apply, id_eq]
      split_ifs with ha
      · by_cases hbi : b = i <;> simp [Pi.single_apply, hbi]
      · rfl
    rw [hmap]
    have hdet := RingHom.map_det (Polynomial.evalRingHom (t.val : ℚ))
      ((L.submatrix J id).updateRow j (Pi.single i 1))
    exact hdet.symm
  rw [hwvals, vandermondeInterpWord_encodeFinVec r _ (hadj_deg i j)]

private theorem polyTime_ratAdjL (kit : PolyTimeKit) {fr fJ fL : Word → Word}
    (hr : TMPolyTime fr) (hJ : TMPolyTime fJ) (hL : TMPolyTime fL) :
    TMPolyTime (fun x => ratAdjLWord (fr x) (fJ x) (fL x)) :=
  polyTime_ofFnUnaryWith2 kit (polyTime_ratAdjLRow kit) hr
    (kit.pair_fun hr (kit.pair_fun hJ hL))

private def selectJWord (wm wJ : Word) : Word :=
  ofFnUnaryWithWord (fun p =>
      let wJi := listGetWord (sndWord p) (fst (fst p))
      ofFnUnaryWithWord
        (fun q => if sndWord q == fst q then pair (encodeRat 1) [] else pair (encodeRat 0) [])
        (sndWord (fst p)) wJi)
    (listLengthUnaryWord wJ) (pair wJ wm)

private theorem selectJWord_encode {r m : ℕ} (J : Fin r → Fin m) :
    selectJWord (unary m) (encodeFinVec (fun i : Fin m => unary i.val) J) =
      encodeRatPolyMatrix 0 (SLC.RecurrenceProjection.select (Polynomial ℚ) J) := by
  have henc1 : encodeRatPoly 0 (1 : Polynomial ℚ) = pair (encodeRat 1) [] := by
    unfold encodeRatPoly
    rw [encodeList_eq_encodeList_id, List.ofFn_succ, List.ofFn_zero, List.map_cons,
      List.map_nil, encodeList_cons, id_eq, Fin.val_zero, Polynomial.coeff_one_zero]
    rfl
  have henc0 : encodeRatPoly 0 (0 : Polynomial ℚ) = pair (encodeRat 0) [] := by
    unfold encodeRatPoly
    rw [encodeList_eq_encodeList_id, List.ofFn_succ, List.ofFn_zero, List.map_cons,
      List.map_nil, encodeList_cons, id_eq, Fin.val_zero, Polynomial.coeff_zero]
    rfl
  unfold selectJWord
  rw [encodeFinVec_eq_finRange, listLengthUnaryWord_encodeList, List.length_map, List.length_finRange,
    ofFnUnaryWithWord_eq, encodeRatPolyMatrix_eq, encodeFinMatrix_eq_finRange]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi_r : i < r := by simpa using hi
    simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, Fin.cast_mk,
      sndWord_pair, fst_pair]
    rw [listGetWord_encodeList i _ (by simp [hi_r]), List.getElem_map, List.getElem_finRange,
      ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro j hj _
      have hj_m : j < m := by simpa using hj
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, Fin.cast_mk,
        sndWord_pair, fst_pair]
      by_cases hji : (⟨j, hj_m⟩ : Fin m) = J ⟨i, hi_r⟩
      · have hji' : j = (J ⟨i, hi_r⟩).val := congrArg Fin.val hji
        simp only [SLC.RecurrenceProjection.select, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
          ← hji', ↓reduceIte, beq_self_eq_true, Fin.eta]
        rw [if_pos hji.symm]
        exact henc1.symm
      · have hne : (unary j == unary (J ⟨i, hi_r⟩).val) = false :=
          beq_eq_false_iff_ne.mpr (fun h => hji (Fin.ext (by simpa using congrArg List.length h)))
        have hne_fin : J ⟨i, hi_r⟩ ≠ ⟨j, hj_m⟩ := fun h => hji h.symm
        simp only [SLC.RecurrenceProjection.select, Matrix.submatrix_apply, id_eq, Matrix.one_apply,
          if_neg hne_fin, hne, Bool.false_eq_true, ↓reduceIte]
        exact henc0.symm

private theorem polyTime_selectJ (kit : PolyTimeKit) {fm fJ : Word → Word}
    (hm : TMPolyTime fm) (hJ : TMPolyTime fJ) :
    TMPolyTime (fun x => selectJWord (fm x) (fJ x)) :=
  let hinnerCell : TMPolyTime (fun q =>
      if sndWord q == fst q then pair (encodeRat 1) [] else pair (encodeRat 0) []) :=
    tmpoly_congr (fun q => by simp only [not_isEmpty_ite_bool])
      (kit.ite (kit.wordEq kit.snd kit.fst)
        (kit.const (pair (encodeRat 1) []))
        (kit.const (pair (encodeRat 0) [])))
  let hrow := polyTime_ofFnUnaryWith2 kit hinnerCell (kit.comp kit.snd kit.fst)
    (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst))
  polyTime_ofFnUnaryWith2 kit hrow (polyTime_listLengthUnary kit hJ) (kit.pair_fun hJ hm)

private def ratPolyMulDegWord (wdeg wp wq : Word) : Word :=
  ofFnUnaryWithWord (fun r => ratPolyMulCoeffWord (sndWord r) (fst (fst r)) (sndWord (fst r)))
    (true :: wdeg) (pair wp wq)

private theorem ratPolyMulDegWord_encode {d1 d2 deg : ℕ} {p q : Polynomial ℚ}
    (hp : p.natDegree ≤ d1) (hq : q.natDegree ≤ d2) :
    ratPolyMulDegWord (unary deg) (encodeRatPoly d1 p) (encodeRatPoly d2 q) =
      encodeRatPoly deg (p * q) := by
  unfold ratPolyMulDegWord encodeRatPoly
  have htrue : true :: unary deg = unary (deg + 1) := (List.replicate_succ).symm
  rw [htrue, ofFnUnaryWithWord_eq]
  conv_rhs => rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro k _
  rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair]
  exact ratPolyMulCoeffWord_encodeRatPoly hp hq k.val

private theorem polyTime_ratPolyMulDeg (kit : PolyTimeKit) {fdeg fp fq : Word → Word}
    (hdeg : TMPolyTime fdeg) (hp : TMPolyTime fp) (hq : TMPolyTime fq) :
    TMPolyTime (fun x => ratPolyMulDegWord (fdeg x) (fp x) (fq x)) :=
  let hcell := polyTime_ratPolyMulCoeff kit kit.snd (kit.comp kit.fst kit.fst) (kit.comp kit.snd kit.fst)
  polyTime_ofFnUnaryWith2 kit hcell (kit.comp (kit.cons true) hdeg) (kit.pair_fun hp hq)

/-- Validator for Lemma 70 inputs `pair4 (unary m) (unary n) (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B)`. -/
def isValidRatPencilInputWord (w : Word) : Word :=
  boolWord (isPair4 w &&
    !(isValidRatMatrixWord (fst4 w) (snd4 w) (thd4 w)).isEmpty &&
    !(isValidRatMatrixWord (fst4 w) (snd4 w) (fth4 w)).isEmpty)

theorem isValidRatPencilInputWord_iff (w : Word) :
    (!(isValidRatPencilInputWord w).isEmpty) = true ↔
      ∃ (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℚ),
        w = pair4 (unary m) (unary n) (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B) := by
  unfold isValidRatPencilInputWord
  rw [not_isEmpty_boolWord]
  constructor
  · intro h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨hp4, hA⟩, hB⟩
    obtain ⟨wm, wn, wA, wB, rfl⟩ := (isPair4_iff w).mp hp4
    simp only [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4] at hA hB
    have hu_m : (!(isValidUnaryWord wm).isEmpty) = true := by
      unfold isValidRatMatrixWord at hA
      rw [not_isEmpty_boolWord] at hA
      simp only [Bool.and_eq_true] at hA
      exact hA.1.1.1.1
    have hu_n : (!(isValidUnaryWord wn).isEmpty) = true := by
      unfold isValidRatMatrixWord at hA
      rw [not_isEmpty_boolWord] at hA
      simp only [Bool.and_eq_true] at hA
      exact hA.1.1.1.2
    obtain ⟨m, hwm⟩ := Option.isSome_iff_exists.mp ((isValidUnaryWord_eq_true_iff wm).mp hu_m)
    obtain ⟨n, hwn⟩ := Option.isSome_iff_exists.mp ((isValidUnaryWord_eq_true_iff wn).mp hu_n)
    have hwm' : wm = unary m := (decodeUnary_eq_some_iff wm m).mp hwm
    have hwn' : wn = unary n := (decodeUnary_eq_some_iff wn n).mp hwn
    subst hwm' hwn'
    obtain ⟨A, rfl⟩ := (isValidRatMatrixWord_iff m n wA).mp hA
    obtain ⟨B, rfl⟩ := (isValidRatMatrixWord_iff m n wB).mp hB
    exact ⟨m, n, A, B, rfl⟩
  · rintro ⟨m, n, A, B, rfl⟩
    have hp4 : isPair4 (pair4 (unary m) (unary n) (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B)) = true :=
      (isPair4_iff _).mpr ⟨_, _, _, _, rfl⟩
    have hA : (!(isValidRatMatrixWord (unary m) (unary n) (encodeFinMatrix encodeRat A)).isEmpty) = true :=
      (isValidRatMatrixWord_iff m n _).mpr ⟨A, rfl⟩
    have hB : (!(isValidRatMatrixWord (unary m) (unary n) (encodeFinMatrix encodeRat B)).isEmpty) = true :=
      (isValidRatMatrixWord_iff m n _).mpr ⟨B, rfl⟩
    simp [hp4, hA, hB]

theorem polyTime_isValidRatPencilInput (kit : PolyTimeKit) :
    TMPolyTime isValidRatPencilInputWord := by
  have hp4 := polyTime_isPair4 kit kit.id
  have hA := polyTime_isValidRatMatrix kit
    (polyTime_fst4 kit kit.id) (polyTime_snd4 kit kit.id) (polyTime_thd4 kit kit.id)
  have hB := polyTime_isValidRatMatrix kit
    (polyTime_fst4 kit kit.id) (polyTime_snd4 kit kit.id) (polyTime_fth4 kit kit.id)
  refine tmpoly_congr (fun w => ?_) (polyTime_and kit (polyTime_and kit hp4 hA) hB)
  unfold isValidRatPencilInputWord
  simp only [not_isEmpty_boolWord]
  cases isPair4 w <;>
    cases (isValidRatMatrixWord (fst4 w) (snd4 w) (thd4 w)).isEmpty <;>
    cases (isValidRatMatrixWord (fst4 w) (snd4 w) (fth4 w)).isEmpty <;> rfl

/-- Constructive polynomial-time Lemma 70 compiler (`RecurrenceProjection.lemma66_rational_bits`).
On valid input `pair4 (unary m) (unary n) (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B)`,
outputs `pair4 (unary r) (ConjCert.encodeEncodedPolyMat (m + 1) k_R N_R) (pair wJ wI) (ConjCert.encodeEncodedPolyMat (m + 2 * r) k_Z N_Z)`
where `r = RecurrenceProjection.order (pencil A B)`, `(J, I)` is a nonzero `r × r` minor of `pencil A B`,
and `(R, k_R, N_R)`, `(Z, k_Z, N_Z)` satisfy `RecurrenceProjection.Projects` with exact degree and clearing bounds;
outputs `[]` on malformed input. -/
def recurrenceProjectionWord (w : Word) : Word :=
  if (isValidRatPencilInputWord w).isEmpty then []
  else
    let wm := fst4 w
    let wn := snd4 w
    let wA := thd4 w
    let wB := fth4 w
    let wAT := matTransposeWord wn wA
    let wBT := matTransposeWord wn wB
    let pb := ratPencilBasisWord wn wm wAT wBT
    let wr := fst4 pb
    let mats := snd4 pb
    let wEQ := fst3 mats
    let wUQ := snd3 mats
    let wVQ := thd3 mats
    let wJ := thd4 pb
    let wL := matTransposeWord wm wEQ
    let wW := matTransposeWord wr wVQ
    let wY := matTransposeWord wn wUQ
    let wW0 := ratPolyMatEvalAtNatWord [] wW
    let wI := snd3 (ratRREFWord wr wn wW0)
    let wR := ratPolyMatMulWord (true :: wm) wn wY wW
    let wEncR := ratPolyMatClearWord wR
    let wvalsW := ofFnUnaryWithWord intPolyDetAtNatCand (true :: wr) (pair wr (pair wI wW))
    let wdetW := vandermondeInterpWord wr wvalsW
    let wadjL := ratAdjLWord wr wJ wL
    let wSelJ := selectJWord wm wJ
    let wrm := wr ++ wm
    let wYadjL := ratPolyMatMulWord wrm wr wY wadjL
    let wYLS := ratPolyMatMulWord wrm wm wYadjL wSelJ
    let wdegZ := wm ++ (wr ++ wr)
    let wZ := listMapWithWord
      (fun row => listMapWithWord
        (fun cell => ratPolyMulDegWord (fst (fst cell)) (sndWord (fst cell)) (sndWord cell))
        (fst row) (sndWord row))
      (pair wdegZ wdetW) wYLS
    let wEncZ := ratPolyMatClearWord wZ
    pair4 wr wEncR (pair wJ wI) wEncZ

theorem recurrenceProjectionWord_valid {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ) :
    let P := SLC.PencilBasis.pencil A B
    let r := SLC.RecurrenceProjection.order P
    ∃ (J : Fin r → Fin m) (I : Fin r → Fin n)
      (R : Matrix (Fin n) (Fin n) (Polynomial ℚ)) (k_R : ℤ)
      (N_R : Matrix (Fin n) (Fin n) (Polynomial ℤ))
      (Z : Matrix (Fin n) (Fin m) (Polynomial ℚ)) (k_Z : ℤ)
      (N_Z : Matrix (Fin n) (Fin m) (Polynomial ℤ)),
      r ≤ m ∧ r ≤ n ∧
      SLC.RecurrenceProjection.Projects P R Z (P.submatrix J I).det ∧
      (P.submatrix J I).det ≠ 0 ∧
      0 < k_R ∧
      SLC.IntegerLift.rational N_R = Polynomial.C (k_R : ℚ) • R ∧
      (∀ i j, (R i j).natDegree ≤ m + 1) ∧
      (∀ i j, (N_R i j).natDegree ≤ m + 1) ∧
      0 < k_Z ∧
      SLC.IntegerLift.rational N_Z = Polynomial.C (k_Z : ℚ) • Z ∧
      (∀ i j, (Z i j).natDegree ≤ m + 2 * r) ∧
      (∀ i j, (N_Z i j).natDegree ≤ m + 2 * r) ∧
      recurrenceProjectionWord (pair4 (unary m) (unary n) (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B)) =
        pair4 (unary r)
          (SLC.Routes.ConjugateCertificate.encodeEncodedPolyMat (m + 1) k_R N_R)
          (pair (encodeFinVec (fun i : Fin m => unary i.val) J)
            (encodeFinVec (fun j : Fin n => unary j.val) I))
          (SLC.Routes.ConjugateCertificate.encodeEncodedPolyMat (m + 2 * r) k_Z N_Z) := by
  dsimp only
  obtain ⟨r0, E_Q, U_Q, V_Q, J, hr0_n, hr0_m, hEQ_eq, hVQ_eq, hEQ_deg, hUQ_deg, hVQ_deg, hJ_det, hpb⟩ :=
    ratPencilBasisWord_encode (Matrix.transpose A) (Matrix.transpose B)
  let P := SLC.PencilBasis.pencil A B
  have hP_T : SLC.PencilBasis.pencil (Matrix.transpose A) (Matrix.transpose B) = Matrix.transpose P := by
    ext i j; simp [P, SLC.PencilBasis.pencil]
  rw [hP_T] at hEQ_eq hVQ_eq
  have hE_ind : LinearIndependent SLC.PencilBasis.Qz (E_Q.map SLC.PencilBasis.toField).row := by
    have hdet : ((E_Q.map SLC.PencilBasis.toField).submatrix id J).det ≠ 0 := by
      have hsub : (E_Q.map SLC.PencilBasis.toField).submatrix id J =
          SLC.PencilBasis.toField.mapMatrix (E_Q.submatrix id J) := rfl
      rw [hsub, ← RingHom.map_det]
      unfold SLC.PencilBasis.toField
      rw [← map_zero (algebraMap (Polynomial ℚ) SLC.PencilBasis.Qz)]
      exact (IsFractionRing.injective (Polynomial ℚ) SLC.PencilBasis.Qz).ne hJ_det
    exact SLC.PencilBasis.independent_of_minor hdet
  have horder : SLC.RecurrenceProjection.order P = r0 := by
    unfold SLC.RecurrenceProjection.order
    have hrank_E : (E_Q.map SLC.PencilBasis.toField).rank = r0 := by
      have h := hE_ind.rank_matrix
      simpa using h
    have hPT_rank : (P.map SLC.PencilBasis.toField).rank = ((Matrix.transpose P).map SLC.PencilBasis.toField).rank := by
      rw [← Matrix.rank_transpose (P.map SLC.PencilBasis.toField)]
      rfl
    rw [hPT_rank, ← hrank_E]
    apply le_antisymm
    · rw [hVQ_eq, Matrix.map_mul]; exact Matrix.rank_mul_le_right _ _
    · rw [hEQ_eq, Matrix.map_mul]; exact Matrix.rank_mul_le_right _ _
  let L : Matrix (Fin m) (Fin r0) (Polynomial ℚ) := Matrix.transpose E_Q
  let W : Matrix (Fin r0) (Fin n) (Polynomial ℚ) := Matrix.transpose V_Q
  let Y : Matrix (Fin n) (Fin r0) (Polynomial ℚ) := Matrix.transpose U_Q
  have hL_deg : ∀ i j, (L i j).natDegree ≤ 1 := fun i j => hEQ_deg j i
  have hW_deg : ∀ i j, (W i j).natDegree ≤ 1 := fun i j => hVQ_deg j i
  have hY_deg : ∀ i j, (Y i j).natDegree ≤ m := fun i j => hUQ_deg j i
  have hP_LW : P = L * W := by
    rw [← Matrix.transpose_transpose P, hVQ_eq, Matrix.transpose_mul]
  have hUV : U_Q * V_Q = 1 := by
    have h : (U_Q * V_Q) * E_Q =
        (1 : Matrix (Fin r0) (Fin r0) (Polynomial ℚ)) * E_Q := by
      rw [Matrix.mul_assoc, ← hVQ_eq, ← hEQ_eq, Matrix.one_mul]
    have hE_ind_poly : LinearIndependent (Polynomial ℚ) E_Q.row :=
      SLC.PencilBasis.independent_of_minor hJ_det
    ext a b : 1
    have eq : Matrix.vecMul ((U_Q * V_Q).row a) E_Q =
        Matrix.vecMul ((1 : Matrix (Fin r0) (Fin r0) (Polynomial ℚ)).row a) E_Q :=
      congrArg (fun M => Matrix.row M a) h
    exact congrFun (Matrix.vecMul_injective_iff.mpr hE_ind_poly eq) b
  have hWY : W * Y = 1 := by
    dsimp only [W, Y]
    rw [← Matrix.transpose_mul, hUV, Matrix.transpose_one]
  let W0 : Matrix (Fin r0) (Fin n) ℚ := W.map (Polynomial.eval (0 : ℚ))
  let Y0 : Matrix (Fin n) (Fin r0) ℚ := Y.map (Polynomial.eval (0 : ℚ))
  have hW0Y0 : W0 * Y0 = 1 := by
    have h := congrArg (fun M => M.map (Polynomial.evalRingHom (0 : ℚ))) hWY
    rw [Matrix.map_mul] at h
    exact h.trans (Matrix.map_one _ (map_zero _) (map_one _))
  have hW0_rank : W0.rank = r0 := by
    apply le_antisymm
    · simpa using W0.rank_le_card_height
    · have h1 : (1 : Matrix (Fin r0) (Fin r0) ℚ).rank = r0 := by simp
      have hle : (1 : Matrix (Fin r0) (Fin r0) ℚ).rank ≤ W0.rank := by
        rw [← hW0Y0]
        exact Matrix.rank_mul_le_left _ _
      omega
  set stW := rrefRunMath W0 n
  have hstW_cur : stW.curRow = r0 := by
    change (rrefRunMath W0 n).curRow = _
    rw [← rrefRunMath_rank W0, hW0_rank]
  let I : Fin r0 → Fin n := fun t =>
    stW.pivCols[t.val]'(by rw [stW.pivLen, hstW_cur]; exact t.isLt)
  have hW0_det : (W0.submatrix id I).det ≠ 0 := by
    have hcol := (rrefRunMath_col_span_pivots W0).1
    have hcol' : LinearIndependent ℚ (W0.submatrix id I).col := by
      let e_cur : Fin stW.curRow ≃ Fin r0 := finCongr hstW_cur
      have hcomp := hcol.comp e_cur.symm e_cur.symm.injective
      convert hcomp using 1
      ext t j
      rfl
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp hcol')).ne_zero
  have hW_det : (W.submatrix id I).det ≠ 0 := by
    intro hz
    have hdet := RingHom.map_det (Polynomial.evalRingHom (0 : ℚ)) (W.submatrix id I)
    rw [hz, map_zero] at hdet
    exact hW0_det hdet.symm
  have hP_det : (P.submatrix J I).det ≠ 0 := by
    rw [hP_LW, SLC.RecurrenceProjection.minor_product]
    have hL_det : (L.submatrix J id).det = (E_Q.submatrix id J).det := by
      have hT : L.submatrix J id = Matrix.transpose (E_Q.submatrix id J) := rfl
      rw [hT, Matrix.det_transpose]
    rw [hL_det]
    exact mul_ne_zero hJ_det hW_det
  let R := SLC.RecurrenceProjection.projection W Y
  let Z := SLC.RecurrenceProjection.multiplier L W Y J I
  have hproj : SLC.RecurrenceProjection.Projects P R Z (P.submatrix J I).det :=
    SLC.RecurrenceProjection.projects L W Y hP_LW hWY J I
  have hR_deg : ∀ i j, (R i j).natDegree ≤ m + 1 := fun i j => by
    dsimp only [R, SLC.RecurrenceProjection.projection]
    simpa only [add_comm 1 m] using SLC.RecurrenceProjection.degree_mul hY_deg hW_deg i j
  have hZ_deg : ∀ i j, (Z i j).natDegree ≤ m + 2 * r0 := fun i j => by
    dsimp only [Z]
    have h := SLC.RecurrenceProjection.degree_multiplier L W Y hL_deg hW_deg hY_deg J I i j
    omega
  obtain ⟨k_R, N_R, hkR_pos, hwEncR, hNR_rat, hNR_deg⟩ :=
    ratPolyMatClearWord_encode (deg := m + 1) R hR_deg
  obtain ⟨k_Z, N_Z, hkZ_pos, hwEncZ, hNZ_rat, hNZ_deg⟩ :=
    ratPolyMatClearWord_encode (deg := m + 2 * r0) Z hZ_deg
  have hval : (!(isValidRatPencilInputWord (pair4 (unary m) (unary n)
      (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B))).isEmpty) = true :=
    (isValidRatPencilInputWord_iff _).mpr ⟨m, n, A, B, rfl⟩
  have hne : (isValidRatPencilInputWord (pair4 (unary m) (unary n)
      (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B))).isEmpty = false := by
    cases hb : (isValidRatPencilInputWord (pair4 (unary m) (unary n)
      (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B))).isEmpty
    · rfl
    · simp [hb] at hval
  have hwL : matTransposeWord (unary m) (encodeRatPolyMatrix 1 E_Q) = encodeRatPolyMatrix 1 L := by
    rw [encodeRatPolyMatrix_eq, matTransposeWord_encode, encodeRatPolyMatrix_eq]
  have hwW : matTransposeWord (unary r0) (encodeRatPolyMatrix 1 V_Q) =
      encodeRatPolyMatrix 1 W := by
    rw [encodeRatPolyMatrix_eq, matTransposeWord_encode, encodeRatPolyMatrix_eq]
  have hwY : matTransposeWord (unary n) (encodeRatPolyMatrix m U_Q) = encodeRatPolyMatrix m Y := by
    rw [encodeRatPolyMatrix_eq, matTransposeWord_encode, encodeRatPolyMatrix_eq]
  have hwI : encodeList id (stW.pivCols.map (fun c => unary c.val)) =
      encodeFinVec (fun j : Fin n => unary j.val) I := by
    rw [encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp [stW.pivLen, hstW_cur]
    · intro k hk1 hk2
      rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
      rfl
  have htrue_m : true :: unary m = unary (m + 1) := (List.replicate_succ).symm
  have hwR : ratPolyMatMulWord (true :: unary m) (unary n) (encodeRatPolyMatrix m Y) (encodeRatPolyMatrix 1 W) =
      encodeRatPolyMatrix (m + 1) R := by
    rw [htrue_m]
    exact ratPolyMatMulWord_encode Y W hY_deg hW_deg
  have hWsub_deg : (W.submatrix id I).det.natDegree ≤ r0 := by
    simpa only [mul_one] using SLC.RecurrenceProjection.degree_minor hW_deg id I
  have hwdetW : vandermondeInterpWord (unary r0)
      (ofFnUnaryWithWord intPolyDetAtNatCand (true :: unary r0)
        (pair (unary r0) (pair (encodeFinVec (fun j : Fin n => unary j.val) I) (encodeRatPolyMatrix 1 W)))) =
      encodeRatPoly r0 (W.submatrix id I).det := by
    have htrue_r : true :: unary r0 = unary (r0 + 1) := (List.replicate_succ).symm
    have hwvalsW : ofFnUnaryWithWord intPolyDetAtNatCand (true :: unary r0)
        (pair (unary r0) (pair (encodeFinVec (fun j : Fin n => unary j.val) I) (encodeRatPolyMatrix 1 W))) =
        encodeFinVec encodeRat (fun t : Fin (r0 + 1) =>
          (W.submatrix id I).det.eval (t.val : ℚ)) := by
      rw [htrue_r, ofFnUnaryWithWord_eq]
      conv_rhs => rw [encodeFinVec_eq_finRange]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro t _
      unfold intPolyDetAtNatCand
      dsimp only
      rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, fst_pair, sndWord_pair,
        ratPolyMatEvalAtNatWord_encode W hW_deg t.val]
      have hwSub : listMapWithWord submatrixColsRow
          (pair (unary r0) (encodeFinVec (fun j : Fin n => unary j.val) I))
          (encodeFinMatrix encodeRat (W.map (Polynomial.eval (t.val : ℚ)))) =
          encodeFinMatrix encodeRat ((W.submatrix id I).map (Polynomial.eval (t.val : ℚ))) := by
        rw [encodeFinMatrix_eq_finRange, listMapWithWord_encodeList, List.map_map]
        conv_rhs => rw [encodeFinMatrix_eq_finRange]
        apply congrArg (encodeList id)
        apply List.map_congr_left
        intro a _
        dsimp only [Function.comp_apply, submatrixColsRow]
        rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, ofFnUnaryWithWord_eq]
        conv_rhs => rw [encodeFinVec_eq_finRange]
        apply congrArg (encodeList id)
        apply List.map_congr_left
        intro b _
        rw [sndWord_pair, fst_pair, sndWord_pair, fst_pair,
          listGetWord_encodeFinVec (fun j : Fin n => unary j.val),
          listGetWord_encodeFinVec encodeRat]
        rfl
      rw [hwSub, ratDetWord_encodeFinMatrix]
      apply congrArg encodeRat
      have hdet := RingHom.map_det (Polynomial.evalRingHom (t.val : ℚ)) (W.submatrix id I)
      exact hdet.symm
    rw [hwvalsW, vandermondeInterpWord_encodeFinVec _ _ hWsub_deg]
  have hunary_add : ∀ a b : ℕ, unary a ++ unary b = unary (a + b) := fun a b =>
    (List.replicate_add a b true).symm
  have hadjL_deg : ∀ i j, ((L.submatrix J id).adjugate i j).natDegree ≤ r0 := fun i j => by
    simpa only [mul_one] using
      SLC.RecurrenceProjection.degree_adjugate (M := L.submatrix J id) (fun a b => hL_deg (J a) b) i j
  have hYadjL_deg : ∀ i j, ((Y * (L.submatrix J id).adjugate) i j).natDegree ≤ r0 + m := fun i j => by
    simpa only [Nat.add_comm m r0] using SLC.RecurrenceProjection.degree_mul hY_deg hadjL_deg i j
  have hSelJ_deg : ∀ i j, (SLC.RecurrenceProjection.select (Polynomial ℚ) J i j).natDegree ≤ 0 :=
    SLC.RecurrenceProjection.degree_select J
  have hYLS_deg : ∀ i j, ((Y * (L.submatrix J id).adjugate * SLC.RecurrenceProjection.select (Polynomial ℚ) J) i j).natDegree ≤ r0 + m :=
    fun i j => by simpa only [Nat.add_zero] using SLC.RecurrenceProjection.degree_mul hYadjL_deg hSelJ_deg i j
  have hwYadjL : ratPolyMatMulWord (unary r0 ++ unary m) (unary r0)
      (encodeRatPolyMatrix m Y) (encodeRatPolyMatrix r0 (L.submatrix J id).adjugate) =
      encodeRatPolyMatrix (r0 + m) (Y * (L.submatrix J id).adjugate) := by
    rw [hunary_add]
    exact ratPolyMatMulWord_encode Y (L.submatrix J id).adjugate hY_deg hadjL_deg
  have hwYLS : ratPolyMatMulWord (unary r0 ++ unary m) (unary m)
      (encodeRatPolyMatrix (r0 + m) (Y * (L.submatrix J id).adjugate))
      (encodeRatPolyMatrix 0 (SLC.RecurrenceProjection.select (Polynomial ℚ) J)) =
      encodeRatPolyMatrix (r0 + m)
        (Y * (L.submatrix J id).adjugate * SLC.RecurrenceProjection.select (Polynomial ℚ) J) := by
    rw [hunary_add]
    exact ratPolyMatMulWord_encode (Y * (L.submatrix J id).adjugate)
      (SLC.RecurrenceProjection.select (Polynomial ℚ) J) hYadjL_deg hSelJ_deg
  have hwZ : listMapWithWord
      (fun row => listMapWithWord
        (fun cell => ratPolyMulDegWord (fst (fst cell)) (sndWord (fst cell)) (sndWord cell))
        (fst row) (sndWord row))
      (pair (unary m ++ (unary r0 ++ unary r0)) (encodeRatPoly r0 (W.submatrix id I).det))
      (encodeRatPolyMatrix (r0 + m)
        (Y * (L.submatrix J id).adjugate * SLC.RecurrenceProjection.select (Polynomial ℚ) J)) =
      encodeRatPolyMatrix (m + 2 * r0) Z := by
    have hdegZ_u : unary m ++ (unary r0 ++ unary r0) = unary (m + 2 * r0) := by
      rw [hunary_add, hunary_add, show m + (r0 + r0) = m + 2 * r0 by omega]
    rw [hdegZ_u, encodeRatPolyMatrix_eq, encodeFinMatrix_eq_encodeList_id, listMapWithWord_encodeList,
      encodeRatPolyMatrix_eq, encodeFinMatrix_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro i hi _
      have hi_n : i < n := by simpa using hi
      simp only [List.getElem_map, List.getElem_ofFn, List.getElem_finRange, Fin.coe_cast,
        Function.comp_apply, fst_pair, sndWord_pair]
      rw [encodeList_eq_encodeList_id, listMapWithWord_encodeList]
      conv_rhs => rw [encodeList_eq_encodeList_id]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro j hj _
        have hj_m : j < m := by simpa using hj
        simp only [List.getElem_map, List.getElem_ofFn, Function.comp_apply,
          fst_pair, sndWord_pair, id_eq, ratPolyMulDegWord_encode hWsub_deg (hYLS_deg _ _)]
        rfl
  have hw_eq : recurrenceProjectionWord (pair4 (unary m) (unary n)
      (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B)) =
      pair4 (unary r0)
        (SLC.Routes.ConjugateCertificate.encodeEncodedPolyMat (m + 1) k_R N_R)
        (pair (encodeFinVec (fun i : Fin m => unary i.val) J)
          (encodeFinVec (fun j : Fin n => unary j.val) I))
        (SLC.Routes.ConjugateCertificate.encodeEncodedPolyMat (m + 2 * r0) k_Z N_Z) := by
    unfold recurrenceProjectionWord
    dsimp only
    have hW0_eq : W.map (Polynomial.eval ((0 : ℕ) : ℚ)) = W0 := by simp [W0]
    rw [if_neg (by simp [hne]), fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
      matTransposeWord_encode encodeRat A, matTransposeWord_encode encodeRat B,
      hpb, fst4_pair4, snd4_pair4, thd4_pair4, fst3_pair3, snd3_pair3, thd3_pair3,
      hwL, hwW, hwY, show ([] : Word) = unary 0 from rfl, ratPolyMatEvalAtNatWord_encode W hW_deg 0,
      hW0_eq, ratRREFWord_encodeFinMatrix W0, snd3_pair3, hwI, hwR, hwEncR, hwdetW,
      ratAdjLWord_encode L hL_deg J, selectJWord_encode J, hwYadjL, hwYLS, hwZ, hwEncZ]
    rfl
  subst horder
  exact ⟨J, I, R, k_R, N_R, Z, k_Z, N_Z, hr0_m, hr0_n, hproj, hP_det,
    hkR_pos, hNR_rat, hR_deg, hNR_deg, hkZ_pos, hNZ_rat, hZ_deg, hNZ_deg, hw_eq⟩

theorem recurrenceProjectionWord_bad (w : Word)
    (hbad : ¬ ∃ (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℚ),
      w = pair4 (unary m) (unary n) (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B)) :
    recurrenceProjectionWord w = [] := by
  have hval : (isValidRatPencilInputWord w).isEmpty = true := by
    by_contra hne
    have htrue : (!(isValidRatPencilInputWord w).isEmpty) = true := by
      cases hb : (isValidRatPencilInputWord w).isEmpty <;> simp_all
    exact hbad ((isValidRatPencilInputWord_iff w).mp htrue)
  unfold recurrenceProjectionWord
  rw [if_pos hval]

theorem polyTime_recurrenceProjection (kit : PolyTimeKit) : TMPolyTime recurrenceProjectionWord := by
  let hval := polyTime_isValidRatPencilInput kit
  let fwm := polyTime_fst4 kit kit.id
  let fwn := polyTime_snd4 kit kit.id
  let fwA := polyTime_thd4 kit kit.id
  let fwB := polyTime_fth4 kit kit.id
  let fwAT := polyTime_matTranspose kit fwn fwA
  let fwBT := polyTime_matTranspose kit fwn fwB
  let fpb := polyTime_ratPencilBasis kit fwn fwm fwAT fwBT
  let fwr := polyTime_fst4 kit fpb
  let fmats := polyTime_snd4 kit fpb
  let fwEQ := polyTime_fst3 kit fmats
  let fwUQ := polyTime_snd3 kit fmats
  let fwVQ := polyTime_thd3 kit fmats
  let fwJ := polyTime_thd4 kit fpb
  let fwL := polyTime_matTranspose kit fwm fwEQ
  let fwW := polyTime_matTranspose kit fwr fwVQ
  let fwY := polyTime_matTranspose kit fwn fwUQ
  let fwW0 := polyTime_ratPolyMatEvalAtNat kit (kit.const []) fwW
  let fwI := polyTime_snd3 kit (polyTime_ratRREF kit fwr fwn fwW0)
  let fwR := polyTime_ratPolyMatMul kit (kit.comp (kit.cons true) fwm) fwn fwY fwW
  let fwEncR := polyTime_ratPolyMatClear kit fwR
  let fwvalsW := polyTime_ofFnUnaryWith2 kit (polyTime_intPolyDetAtNatCand kit)
    (kit.comp (kit.cons true) fwr) (kit.pair_fun fwr (kit.pair_fun fwI fwW))
  let fwdetW := polyTime_vandermondeInterp kit fwr fwvalsW
  let fwadjL := polyTime_ratAdjL kit fwr fwJ fwL
  let fwSelJ := polyTime_selectJ kit fwm fwJ
  let fwrm := kit.append fwr fwm
  let fwYadjL := polyTime_ratPolyMatMul kit fwrm fwr fwY fwadjL
  let fwYLS := polyTime_ratPolyMatMul kit fwrm fwm fwYadjL fwSelJ
  let fwdegZ := kit.append fwm (kit.append fwr fwr)
  let fwZ := polyTime_listMapWith kit
    (polyTime_listMapWith kit
      (polyTime_ratPolyMulDeg kit (kit.comp kit.fst kit.fst) (kit.comp kit.snd kit.fst) kit.snd)
      kit.fst kit.snd)
    (kit.pair_fun fwdegZ fwdetW) fwYLS
  let fwEncZ := polyTime_ratPolyMatClear kit fwZ
  refine tmpoly_congr (fun w => ?_)
    (kit.ite (kit.comp kit.isEmpty hval) (kit.const [])
      (polyTime_pair4 kit fwr fwEncR (kit.pair_fun fwJ fwI) fwEncZ))
  unfold recurrenceProjectionWord
  dsimp only
  simp only [not_isEmpty_ite_bool]

/-- Complete Turing-cost-model polynomial-time package for **Lemma 70** (`recurrenceProjectionWord`). -/
theorem computes_recurrenceProjection :
    ∃ (p : Turing.turingCostModel.Program) (t : ℕ → ℕ),
      SLC.Complexity.PolyTime t ∧
      SLC.Complexity.Computes Turing.turingCostModel p recurrenceProjectionWord t ∧
      (∀ {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ),
        let P := SLC.PencilBasis.pencil A B
        let r := SLC.RecurrenceProjection.order P
        ∃ (J : Fin r → Fin m) (I : Fin r → Fin n)
          (R : Matrix (Fin n) (Fin n) (Polynomial ℚ)) (k_R : ℤ)
          (N_R : Matrix (Fin n) (Fin n) (Polynomial ℤ))
          (Z : Matrix (Fin n) (Fin m) (Polynomial ℚ)) (k_Z : ℤ)
          (N_Z : Matrix (Fin n) (Fin m) (Polynomial ℤ)),
          r ≤ m ∧ r ≤ n ∧
          SLC.RecurrenceProjection.Projects P R Z (P.submatrix J I).det ∧
          (P.submatrix J I).det ≠ 0 ∧
          0 < k_R ∧
          SLC.IntegerLift.rational N_R = Polynomial.C (k_R : ℚ) • R ∧
          (∀ i j, (R i j).natDegree ≤ m + 1) ∧
          (∀ i j, (N_R i j).natDegree ≤ m + 1) ∧
          0 < k_Z ∧
          SLC.IntegerLift.rational N_Z = Polynomial.C (k_Z : ℚ) • Z ∧
          (∀ i j, (Z i j).natDegree ≤ m + 2 * r) ∧
          (∀ i j, (N_Z i j).natDegree ≤ m + 2 * r) ∧
          recurrenceProjectionWord (pair4 (unary m) (unary n) (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B)) =
            pair4 (unary r)
              (SLC.Routes.ConjugateCertificate.encodeEncodedPolyMat (m + 1) k_R N_R)
              (pair (encodeFinVec (fun i : Fin m => unary i.val) J)
                (encodeFinVec (fun j : Fin n => unary j.val) I))
              (SLC.Routes.ConjugateCertificate.encodeEncodedPolyMat (m + 2 * r) k_Z N_Z)) ∧
      (∀ w, (¬ ∃ (m n : ℕ) (A B : Matrix (Fin m) (Fin n) ℚ),
          w = pair4 (unary m) (unary n) (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B)) →
        recurrenceProjectionWord w = []) := by
  obtain ⟨p, t, ht, hcomp⟩ := Turing.computes_of_polyTime (polyTime_recurrenceProjection RegDSL.regDSL_kit)
  exact ⟨p, t, ht, hcomp, fun A B => recurrenceProjectionWord_valid A B, recurrenceProjectionWord_bad⟩

end SLC.Unconditional.CompilersA
