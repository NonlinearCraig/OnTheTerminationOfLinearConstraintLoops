import SLC.Unconditional.VerifiersPSPACEFinal5

/-! # Unconditional `PSPACE` Verifiers: Sturm Word Checkers (`VerifiersPSPACEFinal5b`) -/

noncomputable section

namespace SLC.Unconditional.VerifiersB

open Matrix Polynomial Finset
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open Arith

/-! ## Section 3: Sturm Variation & Interval/Ray Word Checkers -/

section SturmWordCheckers

/-- Lift/re-encode `encodeIntPoly D p` to `encodeIntPoly D' p` (exact when `p.natDegree ≤ min D D'`). -/
def intPolyLiftWord (wD' wp : Word) : Word :=
  let wLen := listLengthUnaryWord wp
  ofFnUnaryWithWord (fun s =>
    let wk := sndWord s
    let wp' := fst (fst s)
    let wLen' := sndWord (fst s)
    if !(unaryLtWord wk wLen').isEmpty then listGetWord wk wp' else encodeInt 0)
    (true :: wD') (pair wp wLen)

theorem intPolyLiftWord_encodeIntPoly {D D' : ℕ} (p : ℤ[X])
    (hp : p.natDegree ≤ D) :
    intPolyLiftWord (unary D') (Decision.encodeIntPoly D p) =
      Decision.encodeIntPoly D' p := by
  unfold intPolyLiftWord
  dsimp only
  have hlen : listLengthUnaryWord (Decision.encodeIntPoly D p) = unary (D + 1) := by
    unfold Decision.encodeIntPoly
    rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map, List.length_ofFn]
  rw [hlen, show true :: unary D' = unary (D' + 1) from rfl, ofFnUnaryWithWord_eq]
  conv_rhs => unfold Decision.encodeIntPoly; rw [encodeList_eq_encodeList_id, List.ofFn_eq_map, List.map_map]
  apply congrArg (encodeList id); apply List.map_congr_left; intro k _
  simp only [fst_pair, sndWord_pair, unaryLtWord_eq, length_unary, not_isEmpty_boolWord,
    Function.comp_apply]
  by_cases hk : k.val < D + 1
  · rw [if_pos (decide_eq_true hk)]
    unfold Decision.encodeIntPoly
    rw [encodeList_eq_encodeList_id, listGetWord_encodeList k.val _ (by simp [hk]),
      List.getElem_map, List.getElem_ofFn]
  · rw [if_neg (by simp [hk])]
    have hlt : p.natDegree < k.val := lt_of_le_of_lt hp (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

theorem polyTime_intPolyLift (kit : PolyTimeKit) {fD' fp : Word → Word}
    (hD' : TMPolyTime fD') (hp : TMPolyTime fp) :
    TMPolyTime (fun x => intPolyLiftWord (fD' x) (fp x)) := by
  have hElem : TMPolyTime (fun s =>
      let wk := sndWord s
      let wp' := fst (fst s)
      let wLen' := sndWord (fst s)
      if !(unaryLtWord wk wLen').isEmpty then listGetWord wk wp' else encodeInt 0) := by
    refine tmpoly_congr (fun s => ?_) (kit.ite (polyTime_unaryLt kit kit.snd (kit.comp kit.snd kit.fst))
      (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst)) (kit.const (encodeInt 0)))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  exact polyTime_ofFnUnaryWith2 kit hElem (kit.comp (kit.cons true) hD')
    (kit.pair_fun hp (polyTime_listLengthUnary kit hp))

/-- Encode `ℤ[X]` equality modulo degree bound `D`: injectivity of `Decision.encodeIntPoly D`
on polynomials of degree `≤ D`. -/
lemma encodeIntPoly_injective_le {D : ℕ} {p q : ℤ[X]}
    (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D)
    (heq : Decision.encodeIntPoly D p = Decision.encodeIntPoly D q) : p = q := by
  unfold Decision.encodeIntPoly at heq
  have hp_enc : encodeList encodeInt (List.ofFn fun i : Fin (D + 1) => p.coeff i.val) =
      encodeList id (List.map encodeInt (List.ofFn fun i : Fin (D + 1) => p.coeff i.val)) :=
    encodeList_eq_encodeList_id _ _
  have hq_enc : encodeList encodeInt (List.ofFn fun i : Fin (D + 1) => q.coeff i.val) =
      encodeList id (List.map encodeInt (List.ofFn fun i : Fin (D + 1) => q.coeff i.val)) :=
    encodeList_eq_encodeList_id _ _
  rw [hp_enc, hq_enc] at heq
  have hinj := congrArg (decodeList some) heq
  rw [decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl),
    decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)] at hinj
  have hmap := Option.some.inj hinj
  ext k
  by_cases hk : k < D + 1
  · have h1 : k < (List.map encodeInt (List.ofFn fun i : Fin (D + 1) => p.coeff i.val)).length := by
      simp [hk]
    have h2 : k < (List.map encodeInt (List.ofFn fun i : Fin (D + 1) => q.coeff i.val)).length := by
      simp [hk]
    have hg := congrArg (fun l : List Word => l[k]?) hmap
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      List.getElem_map, List.getElem_map, List.getElem_ofFn, List.getElem_ofFn,
      Option.some.injEq] at hg
    exact encodeInt_injective hg
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

private def sturmFoldStepWord (s : Word) : Word :=
  let acc := fst s
  let v := sndWord s
  let cnt := fst acc
  let prev := sndWord acc
  if !(ratEqWord v (encodeRat 0)).isEmpty then acc
  else if prev.isEmpty then pair cnt (pair [true] v)
  else
    let prod := ratMulWord (sndWord prev) v
    let cnt' := if !(ratLtWord prod (encodeRat 0)).isEmpty then natAddWord cnt (encodeNat 1) else cnt
    pair cnt' (pair [true] v)

private def sturmEvalValsWord (wS wx : Word) : Word :=
  ofFnUnaryWithWord
    (fun s => ratPolyEvalFromIntWord (listGetWord (sndWord s) (fst (fst s))) (sndWord (fst s)))
    (listLengthUnaryWord wS) (pair wS wx)

/-- Evaluate `sturmVarQ` on `wS = encodeList (encodeIntPoly D) l` and `wx = encodeRat x`. -/
def sturmVarQWord (wS wx : Word) : Word :=
  fst (listFoldlGuarded isValidRatWord (fun _ => pair (encodeNat 0) []) sturmFoldStepWord id
    (sturmEvalValsWord wS wx))

private def sturmAccWord (cnt : ℕ) (prev : Option ℚ) : Word :=
  pair (encodeNat cnt) (match prev with | none => [] | some u => pair [true] (encodeRat u))

private def sturmStepOpt (st : ℕ × Option ℚ) (q : ℚ) : ℕ × Option ℚ :=
  if q = 0 then st
  else match st.2 with
    | none => (st.1, some q)
    | some u => (if u * q < 0 then st.1 + 1 else st.1, some q)

private lemma sturmFold_eq_stepOpt (qs : List ℚ) (cnt : ℕ) (prev : Option ℚ) :
    qs.foldl (fun acc q => sturmFoldStepWord (pair acc (encodeRat q))) (sturmAccWord cnt prev) =
      sturmAccWord (qs.foldl sturmStepOpt (cnt, prev)).1 (qs.foldl sturmStepOpt (cnt, prev)).2 := by
  induction qs generalizing cnt prev with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.foldl_cons]
    have hstep : sturmFoldStepWord (pair (sturmAccWord cnt prev) (encodeRat q)) =
        sturmAccWord (sturmStepOpt (cnt, prev) q).1 (sturmStepOpt (cnt, prev) q).2 := by
      unfold sturmFoldStepWord sturmAccWord sturmStepOpt
      simp only [fst_pair, sndWord_pair, ratEqWord_encodeRat, not_isEmpty_boolWord]
      by_cases hq : q = 0
      · rw [if_pos (decide_eq_true hq), if_pos hq]
      · rw [if_neg (by simp [hq]), if_neg hq]
        cases prev with
        | none => simp
        | some u =>
          dsimp only
          have hne : (pair [true] (encodeRat u)).isEmpty = false := rfl
          rw [if_neg (by simp [hne]), sndWord_pair, ratMulWord_encodeRat, ratLtWord_encodeRat,
            not_isEmpty_boolWord]
          by_cases huq : u * q < 0
          · rw [if_pos (decide_eq_true huq), if_pos huq, natAddWord_encodeNat]
          · rw [if_neg (by simp [huq]), if_neg huq]
    rw [hstep, ih]

private lemma sturmStepOpt_filter (qs : List ℚ) (st : ℕ × Option ℚ) :
    qs.foldl sturmStepOpt st = (qs.filter (· ≠ 0)).foldl sturmStepOpt st := by
  induction qs generalizing st with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.foldl_cons]
    by_cases hq : q = 0
    · rw [List.filter_cons_of_neg (by simp [hq])]
      have hs : sturmStepOpt st q = st := by simp [sturmStepOpt, hq]
      rw [hs, ih st]
    · rw [List.filter_cons_of_pos (by simp [hq]), List.foldl_cons, ih]

private lemma sturmStepOpt_some_count (nz : List ℚ) (hnz : ∀ q ∈ nz, q ≠ 0) (cnt : ℕ) (u : ℚ) :
    (nz.foldl sturmStepOpt (cnt, some u)).1 = cnt + countSignChangesQ (u :: nz) := by
  induction nz generalizing cnt u with
  | nil => rfl
  | cons v vs ih =>
    have hv : v ≠ 0 := hnz v (by simp)
    have hvs : ∀ q ∈ vs, q ≠ 0 := fun q hq => hnz q (by simp [hq])
    simp only [List.foldl_cons]
    have hst : sturmStepOpt (cnt, some u) v =
        (if u * v < 0 then cnt + 1 else cnt, some v) := by
      simp [sturmStepOpt, hv]
    rw [hst, ih hvs _ v, countSignChangesQ]
    split_ifs <;> omega

private lemma sturmStepOpt_none_count (nz : List ℚ) (hnz : ∀ q ∈ nz, q ≠ 0) (cnt : ℕ) :
    (nz.foldl sturmStepOpt (cnt, none)).1 = cnt + countSignChangesQ nz := by
  cases nz with
  | nil => rfl
  | cons v vs =>
    have hv : v ≠ 0 := hnz v (by simp)
    have hvs : ∀ q ∈ vs, q ≠ 0 := fun q hq => hnz q (by simp [hq])
    simp only [List.foldl_cons]
    have hst : sturmStepOpt (cnt, none) v = (cnt, some v) := by simp [sturmStepOpt, hv]
    rw [hst, sturmStepOpt_some_count vs hvs cnt v]

private lemma sturmEvalValsWord_elem {D : ℕ} (l : List ℤ[X])
    (hl : ∀ p ∈ l, p.natDegree ≤ D) (x : ℚ) (k : Fin l.length) :
    ratPolyEvalFromIntWord
        (listGetWord (unary k.val) (encodeList (Decision.encodeIntPoly D) l))
        (encodeRat x) =
      encodeRat (Polynomial.aeval x l[k.val]) := by
  rw [encodeList_eq_encodeList_id, listGetWord_encodeList k.val _ (by simp [k.isLt]),
    List.getElem_map]
  rw [ratPolyEvalFromIntWord_encodeIntPoly l[k.val] (hl l[k.val] (List.getElem_mem k.isLt)) x,
    Polynomial.aeval_def, Polynomial.eval_map]

private lemma sturmEvalValsWord_encodeList {D : ℕ} (l : List ℤ[X])
    (hl : ∀ p ∈ l, p.natDegree ≤ D) (x : ℚ) :
    sturmEvalValsWord (encodeList (Decision.encodeIntPoly D) l) (encodeRat x) =
      encodeList id ((l.map (Polynomial.aeval x : ℤ[X] → ℚ)).map encodeRat) := by
  unfold sturmEvalValsWord
  have hlen : listLengthUnaryWord (encodeList (Decision.encodeIntPoly D) l) = unary l.length := by
    rw [encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
  rw [hlen, ofFnUnaryWithWord_eq]
  have hrhs : (l.map (Polynomial.aeval x : ℤ[X] → ℚ)).map encodeRat =
      (List.finRange l.length).map (fun k : Fin l.length => encodeRat (Polynomial.aeval x l[k.val])) := by
    apply List.ext_getElem <;> simp
  rw [hrhs]
  apply congrArg (encodeList id)
  apply List.map_congr_left
  intro k _
  simp only [fst_pair, sndWord_pair]
  exact sturmEvalValsWord_elem l hl x k

theorem sturmVarQWord_encodeList {D : ℕ} (l : List ℤ[X])
    (hl : ∀ p ∈ l, p.natDegree ≤ D) (x : ℚ) :
    sturmVarQWord (encodeList (Decision.encodeIntPoly D) l) (encodeRat x) =
      encodeNat (countSignChangesQ ((l.map (Polynomial.aeval x : ℤ[X] → ℚ)).filter (· ≠ 0))) := by
  unfold sturmVarQWord
  rw [sturmEvalValsWord_encodeList l hl x]
  rw [listFoldlGuarded_encodeList _ _ _ _ _ _ rfl (fun e he => by
    simp only [List.mem_map] at he
    rcases he with ⟨_, _, rfl⟩
    exact (isValidRatWord_eq_true_iff _).mpr (by simp))]
  rw [List.foldl_map]
  have hfold := sturmFold_eq_stepOpt (l.map (Polynomial.aeval x : ℤ[X] → ℚ)) 0 none
  have hinit : sturmAccWord 0 none = pair (encodeNat 0) [] := rfl
  rw [hinit] at hfold
  rw [hfold]
  dsimp only [sturmAccWord]
  rw [fst_pair, sturmStepOpt_filter,
    sturmStepOpt_none_count _ (fun q hq => by
      simp only [List.mem_filter, decide_eq_true_eq] at hq
      exact hq.2) 0, zero_add]

theorem sturmVarQWord_eq {D : ℕ} (st : SturmData) (hS_len : st.S.length = st.m + 2)
    (hS_deg : ∀ i : Fin (st.m + 2), (st.S.getD i.val 0).natDegree ≤ D) (x : ℚ) :
    sturmVarQWord (encodeList (Decision.encodeIntPoly D) st.S) (encodeRat x) =
      encodeNat (sturmVarQ st.S_fn x) := by
  have hS_eq : st.S = List.ofFn st.S_fn := by
    apply List.ext_getElem
    · simp [hS_len]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn, SturmData.S_fn]
      rw [List.getD_eq_getElem _ _ hi1]
  have hl : ∀ p ∈ st.S, p.natDegree ≤ D := fun p hp => by
    rw [hS_eq, List.mem_ofFn] at hp
    rcases hp with ⟨i, rfl⟩
    exact hS_deg i
  rw [sturmVarQWord_encodeList st.S hl x]
  unfold sturmVarQ
  congr 2
  rw [hS_eq, List.map_ofFn]
  rfl

theorem polyTime_sturmVarQ (kit : PolyTimeKit) {fS fx : Word → Word}
    (hS : TMPolyTime fS) (hx : TMPolyTime fx) :
    TMPolyTime (fun x => sturmVarQWord (fS x) (fx x)) := by
  have hEvalElem : TMPolyTime (fun s =>
      ratPolyEvalFromIntWord (listGetWord (sndWord s) (fst (fst s))) (sndWord (fst s))) :=
    polyTime_ratPolyEvalFromInt kit
      (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst))
      (kit.comp kit.snd kit.fst)
  have fwvals : TMPolyTime (fun x => sturmEvalValsWord (fS x) (fx x)) :=
    polyTime_ofFnUnaryWith2 kit hEvalElem (polyTime_listLengthUnary kit hS) (kit.pair_fun hS hx)
  have hStep : TMPolyTime sturmFoldStepWord := by
    have hacc := kit.fst
    have hv := kit.snd
    have hcnt := kit.comp kit.fst hacc
    have hprev := kit.comp kit.snd hacc
    have hprod := polyTime_ratMul kit (kit.comp kit.snd hprev) hv
    have hcnt' := kit.ite (polyTime_ratLt kit hprod (kit.const (encodeRat 0)))
      (polyTime_natAdd kit hcnt (kit.const (encodeNat 1))) hcnt
    have hsome := kit.pair_fun hcnt' (kit.pair_fun (kit.const [true]) hv)
    have hfirst := kit.pair_fun hcnt (kit.pair_fun (kit.const [true]) hv)
    have hmid := kit.ite (kit.comp kit.isEmpty hprev) hfirst hsome
    refine tmpoly_congr (fun s => ?_) (kit.ite (polyTime_ratEq kit hv (kit.const (encodeRat 0))) hacc hmid)
    unfold sturmFoldStepWord
    simp only [not_isEmpty_ite_bool]
  obtain ⟨cW, kW, hbW⟩ := tmpoly_length_bound fwvals
  let Bacc : ℕ → ℕ := fun m => 8 * _root_.Complexity.powerBound cW kW m + 20
  have hB : TMPolyBound Bacc :=
    polyBound_addConst (polyBound_constMul 8 (polyBound_power cW kW)) 20
  have hlen : ∀ x (ws : List Word),
      sturmEvalValsWord (fS x) (fx x) = encodeList id ws →
      (∀ e ∈ ws, (!(isValidRatWord e).isEmpty) = true) →
      ∀ k ≤ ws.length,
        ((ws.take k).foldl (fun a e => sturmFoldStepWord (pair a e))
          (pair (encodeNat 0) [])).length ≤ Bacc x.length := by
    intro x ws hfw hmem k hk
    have hws_len : ws.length ≤ (encodeList id ws).length := by
      clear * -
      induction ws with
      | nil => simp
      | cons y ys ih => simp only [List.length_cons, encodeList_cons, id_eq, length_pair]; omega
    have hmem_len : ∀ e ∈ ws, e.length ≤ (encodeList id ws).length := by
      intro e he
      clear * - he
      induction ws with
      | nil => cases he
      | cons y ys ih =>
        simp only [List.mem_cons] at he
        simp only [encodeList_cons, id_eq, length_pair]
        rcases he with rfl | hmem
        · omega
        · have := ih hmem; omega
    have hfold_inv : ∀ (ts : List Word) (cnt : ℕ) (prev : Word),
        (∀ e ∈ ts, e ∈ ws) →
        (prev = [] ∨ ∃ e ∈ ws, prev = pair [true] e) →
        ∃ cnt' ≤ cnt + ts.length, ∃ prev',
          (prev' = [] ∨ ∃ e ∈ ws, prev' = pair [true] e) ∧
          ts.foldl (fun a e => sturmFoldStepWord (pair a e)) (pair (encodeNat cnt) prev) =
            pair (encodeNat cnt') prev' := by
      intro ts
      induction ts with
      | nil => intro cnt prev _ hpv; exact ⟨cnt, by simp, prev, hpv, rfl⟩
      | cons y ys ih =>
        intro cnt prev hts hpv
        have hy_ws : y ∈ ws := hts y (by simp)
        simp only [List.foldl_cons]
        have hstep : ∃ cnt1 ≤ cnt + 1, ∃ prev1,
            (prev1 = [] ∨ ∃ e ∈ ws, prev1 = pair [true] e) ∧
            sturmFoldStepWord (pair (pair (encodeNat cnt) prev) y) = pair (encodeNat cnt1) prev1 := by
          unfold sturmFoldStepWord
          simp only [fst_pair, sndWord_pair]
          by_cases h0 : (!(ratEqWord y (encodeRat 0)).isEmpty) = true
          · rw [if_pos h0]
            exact ⟨cnt, by omega, prev, hpv, rfl⟩
          · rw [if_neg h0]
            by_cases hp : prev.isEmpty = true
            · rw [if_pos hp]
              exact ⟨cnt, by omega, pair [true] y, Or.inr ⟨y, hy_ws, rfl⟩, rfl⟩
            · rw [if_neg hp]
              by_cases hlt : (!(ratLtWord (ratMulWord (sndWord prev) y) (encodeRat 0)).isEmpty) = true
              · rw [if_pos hlt, natAddWord_encodeNat]
                exact ⟨cnt + 1, le_rfl, pair [true] y, Or.inr ⟨y, hy_ws, rfl⟩, rfl⟩
              · rw [if_neg hlt]
                exact ⟨cnt, by omega, pair [true] y, Or.inr ⟨y, hy_ws, rfl⟩, rfl⟩
        obtain ⟨cnt1, hcnt1, prev1, hpv1, hst⟩ := hstep
        rw [hst]
        obtain ⟨cnt', hcnt', prev', hpv', hrest⟩ :=
          ih cnt1 prev1 (fun e he => hts e (by simp [he])) hpv1
        exact ⟨cnt', by simp only [List.length_cons]; omega, prev', hpv', hrest⟩
    obtain ⟨cnt', hcnt', prev', hpv', hres⟩ := hfold_inv (ws.take k) 0 []
      (fun e he => List.mem_of_mem_take he) (Or.inl rfl)
    rw [hres, length_pair]
    have hfx_len : (encodeList id ws).length ≤ _root_.Complexity.powerBound cW kW x.length := by
      rw [← hfw]; exact hbW x
    have htake_le : (ws.take k).length ≤ ws.length := by simp
    have hcnt_lt : cnt' < 2 ^ (encodeList id ws).length :=
      (hcnt'.trans (by simp only [zero_add]; exact htake_le.trans hws_len)).trans_lt Nat.lt_two_pow_self
    have hcnt_len : (encodeNat cnt').length ≤ (encodeList id ws).length + 1 :=
      Decision.length_encodeNat_le_of_lt hcnt_lt
    have hprev_len : prev'.length ≤ (encodeList id ws).length + 4 := by
      rcases hpv' with rfl | ⟨e, he, rfl⟩
      · simp
      · rw [length_pair]
        have he_len := hmem_len e he
        simp only [List.length_singleton]; omega
    dsimp only [Bacc]
    omega
  refine tmpoly_congr (fun x => by unfold sturmVarQWord; rfl) (kit.comp kit.fst (polyTime_listFoldlGuarded kit (polyTime_isValidRat kit kit.id)
    (kit.const (pair (encodeNat 0) [])) hStep fwvals hB hlen))

/-- Universal check `∀ k < m, !(f (pair param (unary k))).isEmpty = true` on `wm = unary m`. -/
def allTrueUnaryWord (f : Word → Word) (wm param : Word) : Word :=
  if ofFnUnaryWithWord (fun s => if !(f s).isEmpty then [] else [true]) wm param ==
      ofFnUnaryWord (fun _ => []) wm
  then [true] else []

theorem allTrueUnaryWord_spec (f : Word → Word) (m : ℕ) (param : Word) :
    (!(allTrueUnaryWord f (unary m) param).isEmpty) = true ↔
      ∀ k : Fin m, (!(f (pair param (unary k.val))).isEmpty) = true := by
  classical
  unfold allTrueUnaryWord
  rw [ofFnUnaryWithWord_eq]
  have hzeros : ofFnUnaryWord (fun _ => []) (unary m) =
      encodeList id ((List.finRange m).map fun _ : Fin m => ([] : Word)) := by
    unfold ofFnUnaryWord; rw [ofFnUnaryWithWord_eq]
  rw [hzeros, not_isEmpty_ite_bool, beq_iff_eq]
  constructor
  · intro heq k
    have hinj' := congrArg (decodeList some) heq
    rw [decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl),
      decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)] at hinj'
    have hmap := Option.some.inj hinj'
    have hg := congrArg (fun l : List Word => l[k.val]?) hmap
    rw [List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem (by simp [k.isLt]), List.getElem_finRange] at hg
    simp only [Option.map_some, Option.some.injEq, Fin.coe_cast] at hg
    by_contra hne
    rw [if_neg hne] at hg
    simp at hg
  · intro hall
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro k _
    rw [if_pos (hall k)]

theorem polyTime_allTrueUnary (kit : PolyTimeKit) {f fm fparam : Word → Word}
    (hf : TMPolyTime f) (hm : TMPolyTime fm) (hparam : TMPolyTime fparam) :
    TMPolyTime (fun x => allTrueUnaryWord f (fm x) (fparam x)) := by
  have herrs := polyTime_ofFnUnaryWith2 kit
    (kit.ite hf (kit.const []) (kit.const [true])) hm hparam
  have hzeros := polyTime_ofFnUnary kit (kit.const []) hm
  refine tmpoly_congr (fun x => ?_) (kit.ite (kit.wordEq herrs hzeros) (kit.const [true]) (kit.const []))
  unfold allTrueUnaryWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

/-- Canonical `Word` encoding of `SturmData` at polynomial degree bound `D_max + 1`. -/
def encodeSturmData (D_max : ℕ) (st : SturmData) : Word :=
  pair (unary st.m)
    (pair (encodeList (Decision.encodeIntPoly (D_max + 1)) st.S)
      (pair (encodeList (Decision.encodeIntPoly (D_max + 1)) st.Q)
        (pair (encodeList encodeNat st.α)
          (pair (encodeList encodeNat st.β)
            (pair (Decision.encodeIntPoly (D_max + 1) st.U)
              (pair (Decision.encodeIntPoly (D_max + 1) st.V)
                (pair (encodeNat st.c)
                  (pair (Decision.encodeIntPoly (D_max + 1) st.P_cof0)
                    (pair (Decision.encodeIntPoly (D_max + 1) st.P_cof1)
                      (encodeNat st.c_div))))))))))

def stM (w : Word) : Word := fst w
def stS (w : Word) : Word := fst (sndWord w)
def stQ (w : Word) : Word := fst (sndWord (sndWord w))
def stAlpha (w : Word) : Word := fst (sndWord (sndWord (sndWord w)))
def stBeta (w : Word) : Word := fst (sndWord (sndWord (sndWord (sndWord w))))
def stU (w : Word) : Word := fst (sndWord (sndWord (sndWord (sndWord (sndWord w)))))
def stV (w : Word) : Word := fst (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord w))))))
def stC (w : Word) : Word := fst (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord w)))))))
def stP0 (w : Word) : Word := fst (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord w))))))))
def stP1 (w : Word) : Word := fst (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord w)))))))))
def stCDiv (w : Word) : Word := sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord (sndWord w)))))))))

private lemma polyTime_stM (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) : TMPolyTime (fun x => stM (fw x)) := by unfold stM; exact kit.comp kit.fst hw
private lemma polyTime_stS (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) : TMPolyTime (fun x => stS (fw x)) := by unfold stS; exact kit.comp kit.fst (kit.comp kit.snd hw)
private lemma polyTime_stQ (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) : TMPolyTime (fun x => stQ (fw x)) := by unfold stQ; exact kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd hw))
private lemma polyTime_stAlpha (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) : TMPolyTime (fun x => stAlpha (fw x)) := by unfold stAlpha; exact kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd hw)))
private lemma polyTime_stBeta (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) : TMPolyTime (fun x => stBeta (fw x)) := by unfold stBeta; exact kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd hw))))
private lemma polyTime_stU (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) : TMPolyTime (fun x => stU (fw x)) := by unfold stU; exact kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd hw)))))
private lemma polyTime_stV (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) : TMPolyTime (fun x => stV (fw x)) := by unfold stV; exact kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd hw))))))
private lemma polyTime_stC (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) : TMPolyTime (fun x => stC (fw x)) := by unfold stC; exact kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd hw)))))))
private lemma polyTime_stP0 (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) : TMPolyTime (fun x => stP0 (fw x)) := by unfold stP0; exact kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd hw))))))))
private lemma polyTime_stP1 (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) : TMPolyTime (fun x => stP1 (fw x)) := by unfold stP1; exact kit.comp kit.fst (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd hw)))))))))
private lemma polyTime_stCDiv (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) : TMPolyTime (fun x => stCDiv (fw x)) := by unfold stCDiv; exact kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd (kit.comp kit.snd hw)))))))))

private def sturmRecStepWord (s : Word) : Word :=
  let wk := sndWord s
  let wD1 := fst (fst s)
  let wst := sndWord (fst s)
  let wS := stS wst
  let wQ := stQ wst
  let wA := stAlpha wst
  let wB := stBeta wst
  let wa := listGetWord wk wA
  let wb := listGetWord wk wB
  let wSk := listGetWord wk wS
  let wSk1 := listGetWord (true :: wk) wS
  let wSk2 := listGetWord (true :: true :: wk) wS
  let wQk := listGetWord wk wQ
  if !(natLtWord (encodeNat 0) wa).isEmpty &&
     !(natLtWord (encodeNat 0) wb).isEmpty &&
     !(intPolyId2ProdEqWord wD1
       (intPolyConstWord wD1 (intOfNatWord wa)) wSk
       (intPolyConstWord wD1 (intOfNatWord wb)) wSk2
       wQk wSk1).isEmpty
  then [true] else []

/-- Verify `st.ValidFor P` on `wDmax = unary D_max`, `wp = encodeIntPoly (D_max + 1) P`,
`wst = encodeSturmData D_max st`. -/
def sturmDataValidWord (wDmax wp wst : Word) : Word :=
  let wD1 := true :: wDmax
  let wm := stM wst
  let wS := stS wst
  let wQ := stQ wst
  let wA := stAlpha wst
  let wB := stBeta wst
  let wU := stU wst
  let wV := stV wst
  let wc := stC wst
  let wP0 := stP0 wst
  let wP1 := stP1 wst
  let wcDiv := stCDiv wst
  let wp' := intPolyDerivWord wD1 wp
  let wS0 := listGetWord [] wS
  let wS1 := listGetWord [true] wS
  let wSLast := listGetWord (true :: wm) wS
  let wZ := intPolyConstWord wD1 (encodeInt 0)
  let wCdivP := intPolyConstWord wD1 (intOfNatWord wcDiv)
  let wCP := intPolyConstWord wD1 (intOfNatWord wc)
  if (listLengthUnaryWord wS == true :: true :: wm) &&
     (listLengthUnaryWord wQ == wm) &&
     (listLengthUnaryWord wA == wm) &&
     (listLengthUnaryWord wB == wm) &&
     (wS0 == wp) &&
     (wS1 == wp') &&
     !(natLtWord (encodeNat 0) wc).isEmpty &&
     !(natLtWord (encodeNat 0) wcDiv).isEmpty &&
     !(allTrueUnaryWord (fun s => if (intPolyIsZeroWord (listGetWord (sndWord s) (SLC.Complexity.fst s))).isEmpty then [true] else [])
        (true :: true :: wm) wS).isEmpty &&
     !(intPolyId2ProdEqWord wD1 wCdivP wp wZ wZ wSLast wP0).isEmpty &&
     !(intPolyId2ProdEqWord wD1 wCdivP wp' wZ wZ wSLast wP1).isEmpty &&
     !(intPolyId2ProdEqWord wD1 wU wS0 wV wS1 wCP wSLast).isEmpty &&
     !(allTrueUnaryWord sturmRecStepWord wm (pair wD1 wst)).isEmpty
  then [true] else []

theorem sturmDataValidWord_spec {D_max : ℕ} (P : ℤ[X]) (st : SturmData)
    (hP : P.natDegree ≤ D_max + 1)
    (hS_deg : ∀ i : Fin (st.m + 2), (st.S.getD i.val 0).natDegree ≤ D_max + 1)
    (hQ_deg : ∀ k : Fin st.m, (st.Q.getD k.val 0).natDegree ≤ D_max + 1)
    (hU_deg : st.U.natDegree ≤ D_max + 1) (hV_deg : st.V.natDegree ≤ D_max + 1)
    (hP0_deg : st.P_cof0.natDegree ≤ D_max + 1) (hP1_deg : st.P_cof1.natDegree ≤ D_max + 1) :
    (!(sturmDataValidWord (unary D_max) (Decision.encodeIntPoly (D_max + 1) P)
      (encodeSturmData D_max st)).isEmpty) = true ↔ st.ValidFor P := by
  classical
  have hstM : stM (encodeSturmData D_max st) = unary st.m := by simp [stM, encodeSturmData]
  have hstS : stS (encodeSturmData D_max st) = encodeList (Decision.encodeIntPoly (D_max + 1)) st.S := by
    simp [stS, encodeSturmData]
  have hstQ : stQ (encodeSturmData D_max st) = encodeList (Decision.encodeIntPoly (D_max + 1)) st.Q := by
    simp [stQ, encodeSturmData]
  have hstA : stAlpha (encodeSturmData D_max st) = encodeList encodeNat st.α := by
    simp [stAlpha, encodeSturmData]
  have hstB : stBeta (encodeSturmData D_max st) = encodeList encodeNat st.β := by
    simp [stBeta, encodeSturmData]
  have hstU : stU (encodeSturmData D_max st) = Decision.encodeIntPoly (D_max + 1) st.U := by
    simp [stU, encodeSturmData]
  have hstV : stV (encodeSturmData D_max st) = Decision.encodeIntPoly (D_max + 1) st.V := by
    simp [stV, encodeSturmData]
  have hstC : stC (encodeSturmData D_max st) = encodeNat st.c := by
    simp [stC, encodeSturmData]
  have hstP0 : stP0 (encodeSturmData D_max st) = Decision.encodeIntPoly (D_max + 1) st.P_cof0 := by
    simp [stP0, encodeSturmData]
  have hstP1 : stP1 (encodeSturmData D_max st) = Decision.encodeIntPoly (D_max + 1) st.P_cof1 := by
    simp [stP1, encodeSturmData]
  have hstCDiv : stCDiv (encodeSturmData D_max st) = encodeNat st.c_div := by
    simp [stCDiv, encodeSturmData]
  have hlenS : (listLengthUnaryWord (stS (encodeSturmData D_max st)) == true :: true :: unary st.m) =
      decide (st.S.length = st.m + 2) := by
    rw [hstS, encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
    change (unary st.S.length == unary (st.m + 2)) = _
    by_cases h : st.S.length = st.m + 2
    · simp [h]
    · rw [decide_eq_false h, beq_eq_false_iff_ne]
      exact fun hu => h (unary_injective hu)
  have hlenQ : (listLengthUnaryWord (stQ (encodeSturmData D_max st)) == unary st.m) =
      decide (st.Q.length = st.m) := by
    rw [hstQ, encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
    by_cases h : st.Q.length = st.m
    · simp [h]
    · rw [decide_eq_false h, beq_eq_false_iff_ne]; exact fun hu => h (unary_injective hu)
  have hlenA : (listLengthUnaryWord (stAlpha (encodeSturmData D_max st)) == unary st.m) =
      decide (st.α.length = st.m) := by
    rw [hstA, encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
    by_cases h : st.α.length = st.m
    · simp [h]
    · rw [decide_eq_false h, beq_eq_false_iff_ne]; exact fun hu => h (unary_injective hu)
  have hlenB : (listLengthUnaryWord (stBeta (encodeSturmData D_max st)) == unary st.m) =
      decide (st.β.length = st.m) := by
    rw [hstB, encodeList_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_map]
    by_cases h : st.β.length = st.m
    · simp [h]
    · rw [decide_eq_false h, beq_eq_false_iff_ne]; exact fun hu => h (unary_injective hu)
  unfold sturmDataValidWord
  dsimp only
  rw [hstM, hlenS, hlenQ, hlenA, hlenB, not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_assoc]
  have hP'_deg : P.derivative.natDegree ≤ D_max + 1 :=
    (Polynomial.natDegree_derivative_le P).trans ((Nat.sub_le _ _).trans hP)
  have hP'_eq : intPolyDerivWord (true :: unary D_max) (Decision.encodeIntPoly (D_max + 1) P) =
      Decision.encodeIntPoly (D_max + 1) P.derivative :=
    intPolyDerivWord_encodeIntPoly P hP
  have hZero_deg : (Polynomial.C (0 : ℤ)).natDegree ≤ D_max + 1 :=
    (Polynomial.natDegree_C _).le.trans (Nat.zero_le _)
  have hCdiv_deg : (Polynomial.C (st.c_div : ℤ)).natDegree ≤ D_max + 1 :=
    (Polynomial.natDegree_C _).le.trans (Nat.zero_le _)
  have hC_deg : (Polynomial.C (st.c : ℤ)).natDegree ≤ D_max + 1 :=
    (Polynomial.natDegree_C _).le.trans (Nat.zero_le _)
  by_cases hLens : st.S.length = st.m + 2 ∧ st.Q.length = st.m ∧ st.α.length = st.m ∧ st.β.length = st.m
  · obtain ⟨hlS, hlQ, hlA, hlB⟩ := hLens
    have hSf_deg : ∀ i : Fin (st.m + 2), (st.S_fn i).natDegree ≤ D_max + 1 := hS_deg
    have hS_get : ∀ i : Fin (st.m + 2),
        listGetWord (unary i.val) (stS (encodeSturmData D_max st)) =
          Decision.encodeIntPoly (D_max + 1) (st.S_fn i) := fun i => by
      rw [hstS, encodeList_eq_encodeList_id, listGetWord_encodeList i.val _ (by simp [hlS, i.isLt]),
        List.getElem_map]
      congr 1
      change st.S[i.val] = st.S.getD i.val 0
      exact (List.getD_eq_getElem st.S 0 (by omega)).symm
    have hQ_get : ∀ k : Fin st.m,
        listGetWord (unary k.val) (stQ (encodeSturmData D_max st)) =
          Decision.encodeIntPoly (D_max + 1) (st.Q.getD k.val 0) := fun k => by
      rw [hstQ, encodeList_eq_encodeList_id, listGetWord_encodeList k.val _ (by simp [hlQ, k.isLt]),
        List.getElem_map]
      congr 1; exact (List.getD_eq_getElem st.Q 0 (by omega)).symm
    have hA_get : ∀ k : Fin st.m,
        listGetWord (unary k.val) (stAlpha (encodeSturmData D_max st)) =
          encodeNat (st.α.getD k.val 0) := fun k => by
      rw [hstA, encodeList_eq_encodeList_id, listGetWord_encodeList k.val _ (by simp [hlA, k.isLt]),
        List.getElem_map]
      congr 1; exact (List.getD_eq_getElem st.α 0 (by omega)).symm
    have hB_get : ∀ k : Fin st.m,
        listGetWord (unary k.val) (stBeta (encodeSturmData D_max st)) =
          encodeNat (st.β.getD k.val 0) := fun k => by
      rw [hstB, encodeList_eq_encodeList_id, listGetWord_encodeList k.val _ (by simp [hlB, k.isLt]),
        List.getElem_map]
      congr 1; exact (List.getD_eq_getElem st.β 0 (by omega)).symm
    have hs0 : listGetWord [] (stS (encodeSturmData D_max st)) =
        Decision.encodeIntPoly (D_max + 1) (st.S_fn 0) := hS_get 0
    have hs1_fin : (⟨1, by omega⟩ : Fin (st.m + 2)) = (1 : Fin (st.m + 2)) :=
      Fin.ext (Nat.mod_eq_of_lt (by omega)).symm
    have hs1 : listGetWord [true] (stS (encodeSturmData D_max st)) =
        Decision.encodeIntPoly (D_max + 1) (st.S_fn 1) := by
      rw [show [true] = unary 1 from rfl, ← hs1_fin]
      exact hS_get ⟨1, by omega⟩
    have hslast : listGetWord (true :: unary st.m) (stS (encodeSturmData D_max st)) =
        Decision.encodeIntPoly (D_max + 1) (st.S_fn (Fin.last (st.m + 1))) := by
      rw [show (true :: unary st.m) = unary (st.m + 1) from rfl]
      exact hS_get (Fin.last (st.m + 1))
    have hs0_eq : (listGetWord [] (stS (encodeSturmData D_max st)) == Decision.encodeIntPoly (D_max + 1) P) = true ↔
        st.S_fn 0 = P := by
      rw [hs0, beq_iff_eq]
      exact ⟨encodeIntPoly_injective_le (hSf_deg 0) hP, fun h => by rw [h]⟩
    have hs1_eq : (listGetWord [true] (stS (encodeSturmData D_max st)) ==
        intPolyDerivWord (true :: unary D_max) (Decision.encodeIntPoly (D_max + 1) P)) = true ↔
        st.S_fn 1 = P.derivative := by
      rw [hs1, hP'_eq, beq_iff_eq]
      exact ⟨encodeIntPoly_injective_le (by rw [← hs1_fin]; exact hSf_deg ⟨1, by omega⟩) hP'_deg, fun h => by rw [h]⟩
    have hc_eq : (!(natLtWord (encodeNat 0) (stC (encodeSturmData D_max st))).isEmpty) = true ↔ 0 < st.c := by
      rw [hstC, natLtWord_encodeNat, not_isEmpty_boolWord, decide_eq_true_eq]
    have hcd_eq : (!(natLtWord (encodeNat 0) (stCDiv (encodeSturmData D_max st))).isEmpty) = true ↔
        0 < st.c_div := by
      rw [hstCDiv, natLtWord_encodeNat, not_isEmpty_boolWord, decide_eq_true_eq]
    have hallS_eq : (!(allTrueUnaryWord (fun s => if (intPolyIsZeroWord (listGetWord (sndWord s) (SLC.Complexity.fst s))).isEmpty then [true] else [])
        (true :: true :: unary st.m) (stS (encodeSturmData D_max st))).isEmpty) = true ↔
        ∀ i : Fin (st.m + 2), st.S_fn i ≠ 0 := by
      change (!(allTrueUnaryWord _ (unary (st.m + 2)) _).isEmpty) = true ↔ _
      rw [allTrueUnaryWord_spec]
      refine forall_congr' fun i => ?_
      simp only [fst_pair, sndWord_pair]
      rw [hS_get i]
      have hiz := intPolyIsZeroWord_encodeIntPoly (st.S_fn i) (hSf_deg i)
      by_cases h0 : st.S_fn i = 0
      · have hne : (!(intPolyIsZeroWord (Decision.encodeIntPoly (D_max + 1) (st.S_fn i))).isEmpty) = true := hiz.mpr h0
        have he : (intPolyIsZeroWord (Decision.encodeIntPoly (D_max + 1) (st.S_fn i))).isEmpty = false := by
          simpa using hne
        rw [if_neg (by rw [he]; exact Bool.false_ne_true)]
        simp [h0]
      · have hne : (intPolyIsZeroWord (Decision.encodeIntPoly (D_max + 1) (st.S_fn i))).isEmpty = true := by
          by_contra hf
          have ht : (!(intPolyIsZeroWord (Decision.encodeIntPoly (D_max + 1) (st.S_fn i))).isEmpty) = true := by
            simpa using Bool.eq_false_of_not_eq_true hf
          exact h0 (hiz.mp ht)
        simp [hne, h0]
    have hD1_eq : (true :: unary D_max) = unary (D_max + 1) := rfl
    have heqP0 : (!(intPolyId2ProdEqWord (true :: unary D_max)
        (intPolyConstWord (true :: unary D_max) (intOfNatWord (stCDiv (encodeSturmData D_max st))))
        (Decision.encodeIntPoly (D_max + 1) P)
        (intPolyConstWord (true :: unary D_max) (encodeInt 0))
        (intPolyConstWord (true :: unary D_max) (encodeInt 0))
        (listGetWord (true :: unary st.m) (stS (encodeSturmData D_max st)))
        (stP0 (encodeSturmData D_max st))).isEmpty) = true ↔
        Polynomial.C (st.c_div : ℤ) * P = st.S_fn (Fin.last (st.m + 1)) * st.P_cof0 := by
      rw [hD1_eq, hstCDiv, intOfNatWord_encodeNat, intPolyConstWord_encodeInt,
        intPolyConstWord_encodeInt, hslast, hstP0,
        intPolyId2ProdEqWord_encodeIntPoly hCdiv_deg hP hZero_deg hZero_deg
          (hSf_deg (Fin.last (st.m + 1))) hP0_deg]
      simp
    have heqP1 : (!(intPolyId2ProdEqWord (true :: unary D_max)
        (intPolyConstWord (true :: unary D_max) (intOfNatWord (stCDiv (encodeSturmData D_max st))))
        (intPolyDerivWord (true :: unary D_max) (Decision.encodeIntPoly (D_max + 1) P))
        (intPolyConstWord (true :: unary D_max) (encodeInt 0))
        (intPolyConstWord (true :: unary D_max) (encodeInt 0))
        (listGetWord (true :: unary st.m) (stS (encodeSturmData D_max st)))
        (stP1 (encodeSturmData D_max st))).isEmpty) = true ↔
        Polynomial.C (st.c_div : ℤ) * P.derivative = st.S_fn (Fin.last (st.m + 1)) * st.P_cof1 := by
      rw [hD1_eq, hstCDiv, intOfNatWord_encodeNat, intPolyConstWord_encodeInt,
        intPolyConstWord_encodeInt, show intPolyDerivWord (unary (D_max + 1)) _ =
          Decision.encodeIntPoly (D_max + 1) P.derivative from hP'_eq,
        hslast, hstP1,
        intPolyId2ProdEqWord_encodeIntPoly hCdiv_deg hP'_deg hZero_deg hZero_deg
          (hSf_deg (Fin.last (st.m + 1))) hP1_deg]
      simp
    have heqBez : (!(intPolyId2ProdEqWord (true :: unary D_max)
        (stU (encodeSturmData D_max st))
        (listGetWord [] (stS (encodeSturmData D_max st)))
        (stV (encodeSturmData D_max st))
        (listGetWord [true] (stS (encodeSturmData D_max st)))
        (intPolyConstWord (true :: unary D_max) (intOfNatWord (stC (encodeSturmData D_max st))))
        (listGetWord (true :: unary st.m) (stS (encodeSturmData D_max st)))).isEmpty) = true ↔
        st.U * st.S_fn 0 + st.V * st.S_fn 1 =
          Polynomial.C (st.c : ℤ) * st.S_fn (Fin.last (st.m + 1)) := by
      rw [hD1_eq, hstU, hs0, hstV, hs1, hstC, intOfNatWord_encodeNat, intPolyConstWord_encodeInt,
        hslast, intPolyId2ProdEqWord_encodeIntPoly hU_deg (hSf_deg 0) hV_deg
          (by rw [← hs1_fin]; exact hSf_deg ⟨1, by omega⟩)
          hC_deg (hSf_deg (Fin.last (st.m + 1)))]
    have heqRec : (!(allTrueUnaryWord sturmRecStepWord (unary st.m)
        (pair (true :: unary D_max) (encodeSturmData D_max st))).isEmpty) = true ↔
        ∀ k : Fin st.m,
          0 < st.α.getD k.val 0 ∧ 0 < st.β.getD k.val 0 ∧
          Polynomial.C (st.α.getD k.val 0 : ℤ) * st.S_fn ⟨k.val, by omega⟩ =
            st.Q.getD k.val 0 * st.S_fn ⟨k.val + 1, by omega⟩ -
              Polynomial.C (st.β.getD k.val 0 : ℤ) * st.S_fn ⟨k.val + 2, by omega⟩ := by
      rw [allTrueUnaryWord_spec]
      refine forall_congr' fun k => ?_
      unfold sturmRecStepWord
      dsimp only
      simp only [fst_pair, sndWord_pair]
      rw [hA_get k, hB_get k,
        show (true :: true :: unary k.val) = unary (k.val + 2) from rfl,
        show (true :: unary k.val) = unary (k.val + 1) from rfl,
        hS_get ⟨k.val, by omega⟩, hS_get ⟨k.val + 1, by omega⟩,
        hS_get ⟨k.val + 2, by omega⟩, hQ_get k,
        natLtWord_encodeNat, natLtWord_encodeNat,
        intOfNatWord_encodeNat, intOfNatWord_encodeNat,
        hD1_eq, intPolyConstWord_encodeInt, intPolyConstWord_encodeInt,
        not_isEmpty_ite_bool]
      simp only [Bool.and_eq_true, not_isEmpty_boolWord, decide_eq_true_eq, and_assoc]
      have hα_deg : (Polynomial.C (st.α.getD k.val 0 : ℤ)).natDegree ≤ D_max + 1 :=
        (Polynomial.natDegree_C _).le.trans (Nat.zero_le _)
      have hβ_deg : (Polynomial.C (st.β.getD k.val 0 : ℤ)).natDegree ≤ D_max + 1 :=
        (Polynomial.natDegree_C _).le.trans (Nat.zero_le _)
      rw [intPolyId2ProdEqWord_encodeIntPoly hα_deg (hSf_deg ⟨k.val, by omega⟩)
        hβ_deg (hSf_deg ⟨k.val + 2, by omega⟩) (hQ_deg k) (hSf_deg ⟨k.val + 1, by omega⟩)]
      constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, ?_⟩
      · exact eq_sub_iff_add_eq.mpr h3
      · exact eq_sub_iff_add_eq.mp h3
    rw [hs0_eq, hs1_eq, hc_eq, hcd_eq, hallS_eq, heqP0, heqP1, heqBez, heqRec]
    constructor
    · rintro ⟨_, _, _, _, hS0, hS1, hc, hcd, hnz, hP0, hP1, hBez, hRec⟩
      exact ⟨hlS, hlQ, hlA, hlB, hS0, hS1, hc, hcd, hnz, hP0, hP1, hBez, hRec⟩
    · intro hv
      obtain ⟨_, _, _, _, hS0, hS1, hc, hcd, hnz, hP0, hP1, hBez, hRec⟩ := hv
      exact ⟨hlS, hlQ, hlA, hlB, hS0, hS1, hc, hcd, hnz, hP0, hP1, hBez, hRec⟩
  · have hfn : ¬ st.ValidFor P := fun hv => hLens ⟨hv.1, hv.2.1, hv.2.2.1, hv.2.2.2.1⟩
    simp only [hfn, iff_false]
    rintro ⟨h1, h2, h3, h4, _⟩
    exact hLens ⟨h1, h2, h3, h4⟩

theorem polyTime_sturmRecStep (kit : PolyTimeKit) : TMPolyTime sturmRecStepWord := by
  have wk := kit.snd
  have wD1 := kit.comp kit.fst kit.fst
  have wst := kit.comp kit.snd kit.fst
  have wS := polyTime_stS kit wst
  have wQ := polyTime_stQ kit wst
  have wA := polyTime_stAlpha kit wst
  have wB := polyTime_stBeta kit wst
  have wa := polyTime_listGet kit wk wA
  have wb := polyTime_listGet kit wk wB
  have wSk := polyTime_listGet kit wk wS
  have wSk1 := polyTime_listGet kit (kit.comp (kit.cons true) wk) wS
  have wSk2 := polyTime_listGet kit (kit.comp (kit.cons true) (kit.comp (kit.cons true) wk)) wS
  have wQk := polyTime_listGet kit wk wQ
  have h1 := polyTime_natLt kit (kit.const (encodeNat 0)) wa
  have h2 := polyTime_natLt kit (kit.const (encodeNat 0)) wb
  have h3 := polyTime_intPolyId2ProdEq kit wD1
    (polyTime_intPolyConst kit wD1 (polyTime_intOfNat kit wa)) wSk
    (polyTime_intPolyConst kit wD1 (polyTime_intOfNat kit wb)) wSk2 wQk wSk1
  have h12 := polyTime_and kit h1 h2
  have hcond := polyTime_and kit h12 h3
  refine tmpoly_congr (fun s => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold sturmRecStepWord
  dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

theorem polyTime_sturmDataValid (kit : PolyTimeKit) {fDmax fp fst : Word → Word}
    (hDmax : TMPolyTime fDmax) (hp : TMPolyTime fp) (hst : TMPolyTime fst) :
    TMPolyTime (fun x => sturmDataValidWord (fDmax x) (fp x) (fst x)) := by
  have wD1 := kit.comp (kit.cons true) hDmax
  have wm := polyTime_stM kit hst
  have wS := polyTime_stS kit hst
  have wQ := polyTime_stQ kit hst
  have wA := polyTime_stAlpha kit hst
  have wB := polyTime_stBeta kit hst
  have wU := polyTime_stU kit hst
  have wV := polyTime_stV kit hst
  have wc := polyTime_stC kit hst
  have wP0 := polyTime_stP0 kit hst
  have wP1 := polyTime_stP1 kit hst
  have wcDiv := polyTime_stCDiv kit hst
  have wp' := polyTime_intPolyDeriv kit wD1 hp
  have wS0 := polyTime_listGet kit (kit.const []) wS
  have wS1 := polyTime_listGet kit (kit.const [true]) wS
  have wSLast := polyTime_listGet kit (kit.comp (kit.cons true) wm) wS
  have wZ := polyTime_intPolyConst kit wD1 (kit.const (encodeInt 0))
  have wCdivP := polyTime_intPolyConst kit wD1 (polyTime_intOfNat kit wcDiv)
  have wCP := polyTime_intPolyConst kit wD1 (polyTime_intOfNat kit wc)
  have c1 := kit.wordEq (polyTime_listLengthUnary kit wS) (kit.comp (kit.cons true) (kit.comp (kit.cons true) wm))
  have c2 := kit.wordEq (polyTime_listLengthUnary kit wQ) wm
  have c3 := kit.wordEq (polyTime_listLengthUnary kit wA) wm
  have c4 := kit.wordEq (polyTime_listLengthUnary kit wB) wm
  have c5 := kit.wordEq wS0 hp
  have c6 := kit.wordEq wS1 wp'
  have c7 := polyTime_natLt kit (kit.const (encodeNat 0)) wc
  have c8 := polyTime_natLt kit (kit.const (encodeNat 0)) wcDiv
  have hIsZ : TMPolyTime (fun s => if (intPolyIsZeroWord (listGetWord (sndWord s) (SLC.Complexity.fst s))).isEmpty then [true] else []) := by
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty
      (polyTime_intPolyIsZero kit (polyTime_listGet kit kit.snd kit.fst)))
      (kit.const [true]) (kit.const []))
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have c9 := polyTime_allTrueUnary kit hIsZ (kit.comp (kit.cons true) (kit.comp (kit.cons true) wm)) wS
  have c10 := polyTime_intPolyId2ProdEq kit wD1 wCdivP hp wZ wZ wSLast wP0
  have c11 := polyTime_intPolyId2ProdEq kit wD1 wCdivP wp' wZ wZ wSLast wP1
  have c12 := polyTime_intPolyId2ProdEq kit wD1 wU wS0 wV wS1 wCP wSLast
  have c13 := polyTime_allTrueUnary kit (polyTime_sturmRecStep kit) wm (kit.pair_fun wD1 hst)
  have g1 := polyTime_and kit c1 (polyTime_and kit c2 (polyTime_and kit c3 c4))
  have g2 := polyTime_and kit c5 (polyTime_and kit c6 (polyTime_and kit c7 c8))
  have g3 := polyTime_and kit c9 (polyTime_and kit c10 (polyTime_and kit c11 (polyTime_and kit c12 c13)))
  have hcond := polyTime_and kit g1 (polyTime_and kit g2 g3)
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold sturmDataValidWord
  dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

private lemma aeval_rat_zero_iff_real (P : ℤ[X]) (x : ℚ) :
    Polynomial.aeval (x : ℝ) P = 0 ↔ Polynomial.aeval x P = 0 := by
  have h : Polynomial.aeval (x : ℝ) P = ((Polynomial.aeval x P : ℚ) : ℝ) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [eq_intCast]
  rw [h, Rat.cast_eq_zero]

private lemma aeval_rat_pos_iff_real (P : ℤ[X]) (x : ℚ) :
    0 < Polynomial.aeval (x : ℝ) P ↔ 0 < Polynomial.aeval x P := by
  have h : Polynomial.aeval (x : ℝ) P = ((Polynomial.aeval x P : ℚ) : ℝ) := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
      Polynomial.eval₂_eq_sum_range, Rat.cast_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [eq_intCast]
  rw [h]
  exact Rat.cast_pos

private lemma isEmpty_boolWord_eval_zero_iff (P : ℤ[X]) (x : ℚ) :
    (boolWord (decide ((Polynomial.map (algebraMap ℤ ℚ) P).eval x = 0))).isEmpty = true ↔
      Polynomial.aeval (x : ℝ) P ≠ 0 := by
  rw [ne_eq, aeval_rat_zero_iff_real, Polynomial.aeval_def, ← Polynomial.eval_map]
  change (boolWord (decide ((Polynomial.map (Int.castRingHom ℚ) P).eval x = 0))).isEmpty = true ↔
    ¬ (Polynomial.map (Int.castRingHom ℚ) P).eval x = 0
  by_cases h : (Polynomial.map (Int.castRingHom ℚ) P).eval x = 0 <;> simp [h]

private lemma invRayPoly_natDegree_le (f : ℤ[X]) (r : ℚ) :
    (invRayPoly f.natDegree f r).natDegree ≤ f.natDegree := by
  unfold invRayPoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk_le : k ≤ f.natDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

/-- Word checker for `IntervalNoRoots P a b st` (`wDmax = unary D_max`, `wp = encodeIntPoly (D_max + 1) P`,
`wa = encodeRat a`, `wb = encodeRat b`, `wst = encodeSturmData D_max st`). -/
def intervalNoRootsWord (wDmax wp wa wb wst : Word) : Word :=
  let eva := ratPolyEvalFromIntWord wp wa
  let evb := ratPolyEvalFromIntWord wp wb
  let deg0 := (intPolyDegUnaryWord wp).isEmpty
  let main := !(sturmDataValidWord wDmax wp wst).isEmpty &&
    (sturmVarQWord (stS wst) wa == sturmVarQWord (stS wst) wb)
  if !(ratLtWord wa wb).isEmpty &&
     (ratEqWord eva (encodeRat 0)).isEmpty &&
     (ratEqWord evb (encodeRat 0)).isEmpty &&
     (deg0 || main)
  then [true] else []

theorem intervalNoRootsWord_spec {D_max : ℕ} (P : ℤ[X]) (a b : ℚ) (st : SturmData)
    (hP : P.natDegree ≤ D_max + 1)
    (hS_deg : ∀ i : Fin (st.m + 2), (st.S.getD i.val 0).natDegree ≤ D_max + 1)
    (hQ_deg : ∀ k : Fin st.m, (st.Q.getD k.val 0).natDegree ≤ D_max + 1)
    (hU_deg : st.U.natDegree ≤ D_max + 1) (hV_deg : st.V.natDegree ≤ D_max + 1)
    (hP0_deg : st.P_cof0.natDegree ≤ D_max + 1) (hP1_deg : st.P_cof1.natDegree ≤ D_max + 1) :
    (!(intervalNoRootsWord (unary D_max) (Decision.encodeIntPoly (D_max + 1) P)
      (encodeRat a) (encodeRat b) (encodeSturmData D_max st)).isEmpty) = true ↔
      IntervalNoRoots P a b st := by
  unfold intervalNoRootsWord
  dsimp only
  rw [not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, Bool.or_eq_true, ratLtWord_encodeRat, not_isEmpty_boolWord,
    decide_eq_true_eq, ratPolyEvalFromIntWord_encodeIntPoly P hP a,
    ratPolyEvalFromIntWord_encodeIntPoly P hP b, ratEqWord_encodeRat,
    intPolyDegUnaryWord_encodeIntPoly P hP,
    sturmDataValidWord_spec P st hP hS_deg hQ_deg hU_deg hV_deg hP0_deg hP1_deg]
  have ha0 := isEmpty_boolWord_eval_zero_iff P a
  have hb0 := isEmpty_boolWord_eval_zero_iff P b
  have hdeg0 : (unary P.natDegree).isEmpty = true ↔ P.natDegree = 0 := by
    cases P.natDegree <;> simp [unary]
  rw [ha0, hb0, hdeg0]
  by_cases hP0 : P.natDegree = 0
  · simp [IntervalNoRoots, hP0, and_assoc]
  · have hpos : 0 < P.natDegree := Nat.pos_of_ne_zero hP0
    by_cases hval : st.ValidFor P
    · have hSlen : st.S.length = st.m + 2 := hval.1
      have hstS : stS (encodeSturmData D_max st) =
          encodeList (Decision.encodeIntPoly (D_max + 1)) st.S := by simp [stS, encodeSturmData]
      simp only [hP0, false_or, hval, true_and, hstS, sturmVarQWord_eq st hSlen hS_deg, beq_iff_eq]
      constructor
      · rintro ⟨⟨⟨hab, ha⟩, hb⟩, heq⟩
        exact ⟨hab, ha, hb, Or.inr ⟨hpos, hval, encodeNat_injective heq⟩⟩
      · rintro ⟨hab, ha, hb, h0 | ⟨_, _, heq⟩⟩
        · exact absurd h0 hP0
        · exact ⟨⟨⟨hab, ha⟩, hb⟩, congrArg encodeNat heq⟩
    · simp [IntervalNoRoots, hP0, hval]

theorem polyTime_intervalNoRoots (kit : PolyTimeKit) {fDmax fp fa fb fst : Word → Word}
    (hDmax : TMPolyTime fDmax) (hp : TMPolyTime fp) (ha : TMPolyTime fa)
    (hb : TMPolyTime fb) (hst : TMPolyTime fst) :
    TMPolyTime (fun x => intervalNoRootsWord (fDmax x) (fp x) (fa x) (fb x) (fst x)) := by
  have eva := polyTime_ratPolyEvalFromInt kit hp ha
  have evb := polyTime_ratPolyEvalFromInt kit hp hb
  have deg0 := kit.comp kit.isEmpty (polyTime_intPolyDegUnary kit hp)
  have main := polyTime_and kit (polyTime_sturmDataValid kit hDmax hp hst)
    (kit.wordEq (polyTime_sturmVarQ kit (polyTime_stS kit hst) ha)
      (polyTime_sturmVarQ kit (polyTime_stS kit hst) hb))
  have hcond := polyTime_and kit (polyTime_ratLt kit ha hb)
    (polyTime_and kit (kit.comp kit.isEmpty (polyTime_ratEq kit eva (kit.const (encodeRat 0))))
      (polyTime_and kit (kit.comp kit.isEmpty (polyTime_ratEq kit evb (kit.const (encodeRat 0))))
        (polyTime_or kit deg0 main)))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold intervalNoRootsWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-- Word checker for `IntervalPosOn P a b st`. -/
def intervalPosOnWord (wDmax wp wa wb wst : Word) : Word :=
  let eva := ratPolyEvalFromIntWord wp wa
  let evb := ratPolyEvalFromIntWord wp wb
  let deg0 := (intPolyDegUnaryWord wp).isEmpty
  let main := !(sturmDataValidWord wDmax wp wst).isEmpty &&
    (sturmVarQWord (stS wst) wa == sturmVarQWord (stS wst) wb)
  if !(ratLtWord wa wb).isEmpty &&
     !(ratLtWord (encodeRat 0) eva).isEmpty &&
     (ratEqWord evb (encodeRat 0)).isEmpty &&
     (deg0 || main)
  then [true] else []

theorem intervalPosOnWord_spec {D_max : ℕ} (P : ℤ[X]) (a b : ℚ) (st : SturmData)
    (hP : P.natDegree ≤ D_max + 1)
    (hS_deg : ∀ i : Fin (st.m + 2), (st.S.getD i.val 0).natDegree ≤ D_max + 1)
    (hQ_deg : ∀ k : Fin st.m, (st.Q.getD k.val 0).natDegree ≤ D_max + 1)
    (hU_deg : st.U.natDegree ≤ D_max + 1) (hV_deg : st.V.natDegree ≤ D_max + 1)
    (hP0_deg : st.P_cof0.natDegree ≤ D_max + 1) (hP1_deg : st.P_cof1.natDegree ≤ D_max + 1) :
    (!(intervalPosOnWord (unary D_max) (Decision.encodeIntPoly (D_max + 1) P)
      (encodeRat a) (encodeRat b) (encodeSturmData D_max st)).isEmpty) = true ↔
      IntervalPosOn P a b st := by
  unfold intervalPosOnWord
  dsimp only
  rw [not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, Bool.or_eq_true, ratLtWord_encodeRat, not_isEmpty_boolWord,
    decide_eq_true_eq, ratPolyEvalFromIntWord_encodeIntPoly P hP a,
    ratPolyEvalFromIntWord_encodeIntPoly P hP b, ratEqWord_encodeRat,
    intPolyDegUnaryWord_encodeIntPoly P hP,
    sturmDataValidWord_spec P st hP hS_deg hQ_deg hU_deg hV_deg hP0_deg hP1_deg]
  have ha_pos : 0 < (Polynomial.map (algebraMap ℤ ℚ) P).eval a ↔ 0 < Polynomial.aeval (a : ℝ) P := by
    rw [aeval_rat_pos_iff_real, Polynomial.aeval_def, Polynomial.eval_map]
  have hb0 := isEmpty_boolWord_eval_zero_iff P b
  have hdeg0 : (unary P.natDegree).isEmpty = true ↔ P.natDegree = 0 := by
    cases P.natDegree <;> simp [unary]
  rw [ha_pos, hb0, hdeg0]
  by_cases hP0 : P.natDegree = 0
  · simp [IntervalPosOn, hP0, and_assoc]
  · have hpos : 0 < P.natDegree := Nat.pos_of_ne_zero hP0
    by_cases hval : st.ValidFor P
    · have hSlen : st.S.length = st.m + 2 := hval.1
      have hstS : stS (encodeSturmData D_max st) =
          encodeList (Decision.encodeIntPoly (D_max + 1)) st.S := by simp [stS, encodeSturmData]
      simp only [hP0, false_or, hval, true_and, hstS, sturmVarQWord_eq st hSlen hS_deg, beq_iff_eq]
      constructor
      · rintro ⟨⟨⟨hab, ha⟩, hb⟩, heq⟩
        exact ⟨hab, ha, hb, Or.inr ⟨hpos, hval, encodeNat_injective heq⟩⟩
      · rintro ⟨hab, ha, hb, h0 | ⟨_, _, heq⟩⟩
        · exact absurd h0 hP0
        · exact ⟨⟨⟨hab, ha⟩, hb⟩, congrArg encodeNat heq⟩
    · simp [IntervalPosOn, hP0, hval]

theorem polyTime_intervalPosOn (kit : PolyTimeKit) {fDmax fp fa fb fst : Word → Word}
    (hDmax : TMPolyTime fDmax) (hp : TMPolyTime fp) (ha : TMPolyTime fa)
    (hb : TMPolyTime fb) (hst : TMPolyTime fst) :
    TMPolyTime (fun x => intervalPosOnWord (fDmax x) (fp x) (fa x) (fb x) (fst x)) := by
  have eva := polyTime_ratPolyEvalFromInt kit hp ha
  have evb := polyTime_ratPolyEvalFromInt kit hp hb
  have deg0 := kit.comp kit.isEmpty (polyTime_intPolyDegUnary kit hp)
  have main := polyTime_and kit (polyTime_sturmDataValid kit hDmax hp hst)
    (kit.wordEq (polyTime_sturmVarQ kit (polyTime_stS kit hst) ha)
      (polyTime_sturmVarQ kit (polyTime_stS kit hst) hb))
  have hcond := polyTime_and kit (polyTime_ratLt kit ha hb)
    (polyTime_and kit (polyTime_ratLt kit (kit.const (encodeRat 0)) eva)
      (polyTime_and kit (kit.comp kit.isEmpty (polyTime_ratEq kit evb (kit.const (encodeRat 0))))
        (polyTime_or kit deg0 main)))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold intervalPosOnWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-- Word checker for `IntervalUniqueRoot P a b st`. -/
def intervalUniqueRootWord (wDmax wp wa wb wst : Word) : Word :=
  let eva := ratPolyEvalFromIntWord wp wa
  let evb := ratPolyEvalFromIntWord wp wb
  if !(ratLtWord wa wb).isEmpty &&
     !(intPolyDegUnaryWord wp).isEmpty &&
     !(ratLtWord (ratMulWord eva evb) (encodeRat 0)).isEmpty &&
     !(sturmDataValidWord wDmax wp wst).isEmpty &&
     (sturmVarQWord (stS wst) wa == natAddWord (sturmVarQWord (stS wst) wb) (encodeNat 1))
  then [true] else []

theorem intervalUniqueRootWord_spec {D_max : ℕ} (P : ℤ[X]) (a b : ℚ) (st : SturmData)
    (hP : P.natDegree ≤ D_max + 1)
    (hS_deg : ∀ i : Fin (st.m + 2), (st.S.getD i.val 0).natDegree ≤ D_max + 1)
    (hQ_deg : ∀ k : Fin st.m, (st.Q.getD k.val 0).natDegree ≤ D_max + 1)
    (hU_deg : st.U.natDegree ≤ D_max + 1) (hV_deg : st.V.natDegree ≤ D_max + 1)
    (hP0_deg : st.P_cof0.natDegree ≤ D_max + 1) (hP1_deg : st.P_cof1.natDegree ≤ D_max + 1) :
    (!(intervalUniqueRootWord (unary D_max) (Decision.encodeIntPoly (D_max + 1) P)
      (encodeRat a) (encodeRat b) (encodeSturmData D_max st)).isEmpty) = true ↔
      IntervalUniqueRoot P a b st := by
  unfold intervalUniqueRootWord
  dsimp only
  rw [not_isEmpty_ite_bool, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    ratLtWord_encodeRat, not_isEmpty_boolWord, decide_eq_true_eq,
    intPolyDegUnaryWord_encodeIntPoly P hP,
    ratPolyEvalFromIntWord_encodeIntPoly P hP a, ratPolyEvalFromIntWord_encodeIntPoly P hP b,
    ratMulWord_encodeRat, ratLtWord_encodeRat, not_isEmpty_boolWord, decide_eq_true_eq,
    sturmDataValidWord_spec P st hP hS_deg hQ_deg hU_deg hV_deg hP0_deg hP1_deg]
  have hdeg_pos : (!(unary P.natDegree).isEmpty) = true ↔ 0 < P.natDegree := by
    cases P.natDegree <;> simp [unary]
  have hopp : ((Polynomial.map (algebraMap ℤ ℚ) P).eval a * (Polynomial.map (algebraMap ℤ ℚ) P).eval b < 0) ↔
      Polynomial.aeval (a : ℝ) P * Polynomial.aeval (b : ℝ) P < 0 := by
    have ha : Polynomial.aeval (a : ℝ) P = (((Polynomial.map (algebraMap ℤ ℚ) P).eval a : ℚ) : ℝ) := by
      rw [Polynomial.aeval_def, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, Rat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => by simp [eq_intCast]
    have hb : Polynomial.aeval (b : ℝ) P = (((Polynomial.map (algebraMap ℤ ℚ) P).eval b : ℚ) : ℝ) := by
      rw [Polynomial.aeval_def, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
        Polynomial.eval₂_eq_sum_range, Rat.cast_sum]
      refine Finset.sum_congr rfl fun k _ => by simp [eq_intCast]
    rw [ha, hb, ← Rat.cast_mul, Rat.cast_lt_zero]
  rw [hdeg_pos, hopp]
  by_cases hval : st.ValidFor P
  · have hSlen : st.S.length = st.m + 2 := hval.1
    have hstS : stS (encodeSturmData D_max st) =
        encodeList (Decision.encodeIntPoly (D_max + 1)) st.S := by simp [stS, encodeSturmData]
    simp only [hval, true_and, hstS, sturmVarQWord_eq st hSlen hS_deg, natAddWord_encodeNat, beq_iff_eq]
    constructor
    · rintro ⟨⟨⟨⟨hab, hpos⟩, hopp'⟩, _⟩, heq⟩
      exact ⟨hab, hpos, hopp', hval, encodeNat_injective heq⟩
    · rintro ⟨hab, hpos, hopp', _, heq⟩
      exact ⟨⟨⟨⟨hab, hpos⟩, hopp'⟩, trivial⟩, congrArg encodeNat heq⟩
  · simp [IntervalUniqueRoot, hval]

theorem polyTime_intervalUniqueRoot (kit : PolyTimeKit) {fDmax fp fa fb fst : Word → Word}
    (hDmax : TMPolyTime fDmax) (hp : TMPolyTime fp) (ha : TMPolyTime fa)
    (hb : TMPolyTime fb) (hst : TMPolyTime fst) :
    TMPolyTime (fun x => intervalUniqueRootWord (fDmax x) (fp x) (fa x) (fb x) (fst x)) := by
  have eva := polyTime_ratPolyEvalFromInt kit hp ha
  have evb := polyTime_ratPolyEvalFromInt kit hp hb
  have hpos := kit.ite (polyTime_intPolyDegUnary kit hp) (kit.const [true]) (kit.const [])
  have hvar := kit.wordEq (polyTime_sturmVarQ kit (polyTime_stS kit hst) ha)
    (polyTime_natAdd kit (polyTime_sturmVarQ kit (polyTime_stS kit hst) hb) (kit.const (encodeNat 1)))
  have hcond := polyTime_and kit (polyTime_ratLt kit ha hb)
    (polyTime_and kit hpos
      (polyTime_and kit (polyTime_ratLt kit (polyTime_ratMul kit eva evb) (kit.const (encodeRat 0)))
        (polyTime_and kit (polyTime_sturmDataValid kit hDmax hp hst) hvar)))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold intervalUniqueRootWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-- Word checker for `IntervalAtMostOneRoot P a b st`. -/
def intervalAtMostOneRootWord (wDmax wp wa wb wst : Word) : Word :=
  let eva := ratPolyEvalFromIntWord wp wa
  let evb := ratPolyEvalFromIntWord wp wb
  let deg0 := (intPolyDegUnaryWord wp).isEmpty
  let main := !(sturmDataValidWord wDmax wp wst).isEmpty &&
    (natLtWord (natAddWord (sturmVarQWord (stS wst) wb) (encodeNat 1))
      (sturmVarQWord (stS wst) wa)).isEmpty
  if !(ratLtWord wa wb).isEmpty &&
     (ratEqWord eva (encodeRat 0)).isEmpty &&
     (ratEqWord evb (encodeRat 0)).isEmpty &&
     (deg0 || main)
  then [true] else []

theorem intervalAtMostOneRootWord_spec {D_max : ℕ} (P : ℤ[X]) (a b : ℚ) (st : SturmData)
    (hP : P.natDegree ≤ D_max + 1)
    (hS_deg : ∀ i : Fin (st.m + 2), (st.S.getD i.val 0).natDegree ≤ D_max + 1)
    (hQ_deg : ∀ k : Fin st.m, (st.Q.getD k.val 0).natDegree ≤ D_max + 1)
    (hU_deg : st.U.natDegree ≤ D_max + 1) (hV_deg : st.V.natDegree ≤ D_max + 1)
    (hP0_deg : st.P_cof0.natDegree ≤ D_max + 1) (hP1_deg : st.P_cof1.natDegree ≤ D_max + 1) :
    (!(intervalAtMostOneRootWord (unary D_max) (Decision.encodeIntPoly (D_max + 1) P)
      (encodeRat a) (encodeRat b) (encodeSturmData D_max st)).isEmpty) = true ↔
      IntervalAtMostOneRoot P a b st := by
  unfold intervalAtMostOneRootWord
  dsimp only
  rw [not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, Bool.or_eq_true, ratLtWord_encodeRat, not_isEmpty_boolWord,
    decide_eq_true_eq, ratPolyEvalFromIntWord_encodeIntPoly P hP a,
    ratPolyEvalFromIntWord_encodeIntPoly P hP b, ratEqWord_encodeRat,
    intPolyDegUnaryWord_encodeIntPoly P hP,
    sturmDataValidWord_spec P st hP hS_deg hQ_deg hU_deg hV_deg hP0_deg hP1_deg]
  have ha0 := isEmpty_boolWord_eval_zero_iff P a
  have hb0 := isEmpty_boolWord_eval_zero_iff P b
  have hdeg0 : (unary P.natDegree).isEmpty = true ↔ P.natDegree = 0 := by
    cases P.natDegree <;> simp [unary]
  rw [ha0, hb0, hdeg0]
  by_cases hP0 : P.natDegree = 0
  · simp [IntervalAtMostOneRoot, hP0, and_assoc]
  · have hpos : 0 < P.natDegree := Nat.pos_of_ne_zero hP0
    by_cases hval : st.ValidFor P
    · have hSlen : st.S.length = st.m + 2 := hval.1
      have hstS : stS (encodeSturmData D_max st) =
          encodeList (Decision.encodeIntPoly (D_max + 1)) st.S := by simp [stS, encodeSturmData]
      simp only [hP0, false_or, hval, true_and, hstS, sturmVarQWord_eq st hSlen hS_deg,
        natAddWord_encodeNat, natLtWord_encodeNat]
      have hle_iff : (boolWord (decide (sturmVarQ st.S_fn b + 1 < sturmVarQ st.S_fn a))).isEmpty = true ↔
          sturmVarQ st.S_fn a ≤ sturmVarQ st.S_fn b + 1 := by
        by_cases h : sturmVarQ st.S_fn a ≤ sturmVarQ st.S_fn b + 1
        · simp [h, Nat.not_lt.mpr h]
        · simp [h, Nat.lt_of_not_le h]
      rw [hle_iff]
      constructor
      · rintro ⟨⟨⟨hab, ha⟩, hb⟩, hle⟩
        exact ⟨hab, ha, hb, Or.inr ⟨hpos, hval, hle⟩⟩
      · rintro ⟨hab, ha, hb, h0 | ⟨_, _, hle⟩⟩
        · exact absurd h0 hP0
        · exact ⟨⟨⟨hab, ha⟩, hb⟩, hle⟩
    · simp [IntervalAtMostOneRoot, hP0, hval]

theorem polyTime_intervalAtMostOneRoot (kit : PolyTimeKit) {fDmax fp fa fb fst : Word → Word}
    (hDmax : TMPolyTime fDmax) (hp : TMPolyTime fp) (ha : TMPolyTime fa)
    (hb : TMPolyTime fb) (hst : TMPolyTime fst) :
    TMPolyTime (fun x => intervalAtMostOneRootWord (fDmax x) (fp x) (fa x) (fb x) (fst x)) := by
  have eva := polyTime_ratPolyEvalFromInt kit hp ha
  have evb := polyTime_ratPolyEvalFromInt kit hp hb
  have deg0 := kit.comp kit.isEmpty (polyTime_intPolyDegUnary kit hp)
  have hle := kit.comp kit.isEmpty (polyTime_natLt kit
    (polyTime_natAdd kit (polyTime_sturmVarQ kit (polyTime_stS kit hst) hb) (kit.const (encodeNat 1)))
    (polyTime_sturmVarQ kit (polyTime_stS kit hst) ha))
  have main := polyTime_and kit (polyTime_sturmDataValid kit hDmax hp hst) hle
  have hcond := polyTime_and kit (polyTime_ratLt kit ha hb)
    (polyTime_and kit (kit.comp kit.isEmpty (polyTime_ratEq kit eva (kit.const (encodeRat 0))))
      (polyTime_and kit (kit.comp kit.isEmpty (polyTime_ratEq kit evb (kit.const (encodeRat 0))))
        (polyTime_or kit deg0 main)))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold intervalAtMostOneRootWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

/-- Word checker for `RayNoRootsGe P r st`. -/
def rayNoRootsGeWord (wDmax wp wr wst : Word) : Word :=
  let evr := ratPolyEvalFromIntWord wp wr
  let wQ := invRayPolyWord (true :: wDmax) wp wr
  let qdeg0 := (intPolyDegUnaryWord wQ).isEmpty
  let main := !(sturmDataValidWord wDmax wQ wst).isEmpty &&
    (ratEqWord (ratPolyEvalFromIntWord wQ (encodeRat 0)) (encodeRat 0)).isEmpty &&
    (ratEqWord (ratPolyEvalFromIntWord wQ (encodeRat 1)) (encodeRat 0)).isEmpty &&
    (sturmVarQWord (stS wst) (encodeRat 0) == sturmVarQWord (stS wst) (encodeRat 1))
  if !(ratLtWord (encodeRat 0) wr).isEmpty &&
     (ratEqWord evr (encodeRat 0)).isEmpty &&
     (intPolyIsZeroWord wp).isEmpty &&
     (qdeg0 || main)
  then [true] else []

theorem rayNoRootsGeWord_spec {D_max : ℕ} (P : ℤ[X]) (r : ℚ) (st : SturmData)
    (hP : P.natDegree ≤ D_max + 1)
    (hS_deg : ∀ i : Fin (st.m + 2), (st.S.getD i.val 0).natDegree ≤ D_max + 1)
    (hQ_deg : ∀ k : Fin st.m, (st.Q.getD k.val 0).natDegree ≤ D_max + 1)
    (hU_deg : st.U.natDegree ≤ D_max + 1) (hV_deg : st.V.natDegree ≤ D_max + 1)
    (hP0_deg : st.P_cof0.natDegree ≤ D_max + 1) (hP1_deg : st.P_cof1.natDegree ≤ D_max + 1) :
    (!(rayNoRootsGeWord (unary D_max) (Decision.encodeIntPoly (D_max + 1) P)
      (encodeRat r) (encodeSturmData D_max st)).isEmpty) = true ↔
      RayNoRootsGe P r st := by
  let Q := invRayPoly P.natDegree P r
  have hQ : Q.natDegree ≤ D_max + 1 := (invRayPoly_natDegree_le P r).trans hP
  have hwQ : invRayPolyWord (true :: unary D_max) (Decision.encodeIntPoly (D_max + 1) P) (encodeRat r) =
      Decision.encodeIntPoly (D_max + 1) Q :=
    invRayPolyWord_encodeIntPoly P hP r
  unfold rayNoRootsGeWord
  dsimp only
  rw [hwQ, not_isEmpty_ite_bool]
  simp only [Bool.and_eq_true, Bool.or_eq_true, ratLtWord_encodeRat, not_isEmpty_boolWord,
    decide_eq_true_eq, ratPolyEvalFromIntWord_encodeIntPoly P hP r, ratEqWord_encodeRat,
    intPolyDegUnaryWord_encodeIntPoly Q hQ,
    sturmDataValidWord_spec Q st hQ hS_deg hQ_deg hU_deg hV_deg hP0_deg hP1_deg,
    ratPolyEvalFromIntWord_encodeIntPoly Q hQ 0, ratPolyEvalFromIntWord_encodeIntPoly Q hQ 1]
  have hr0 := isEmpty_boolWord_eval_zero_iff P r
  have hlead : (intPolyIsZeroWord (Decision.encodeIntPoly (D_max + 1) P)).isEmpty = true ↔
      P.leadingCoeff ≠ 0 := by
    have hiz := intPolyIsZeroWord_encodeIntPoly P hP
    rw [ne_eq, Polynomial.leadingCoeff_eq_zero]
    by_cases h : P = 0
    · have ht : (!(intPolyIsZeroWord (Decision.encodeIntPoly (D_max + 1) P)).isEmpty) = true := hiz.mpr h
      have hf : (intPolyIsZeroWord (Decision.encodeIntPoly (D_max + 1) P)).isEmpty = false := by simpa using ht
      rw [hf]; simp [h]
    · have ht : (intPolyIsZeroWord (Decision.encodeIntPoly (D_max + 1) P)).isEmpty = true := by
        by_contra hf
        exact h (hiz.mp (by simpa using Bool.eq_false_of_not_eq_true hf))
      rw [ht]; simp [h]
  have hQ0 : (boolWord (decide ((Polynomial.map (algebraMap ℤ ℚ) Q).eval 0 = 0))).isEmpty = true ↔
      Polynomial.aeval (0 : ℝ) Q ≠ 0 := by
    simpa using isEmpty_boolWord_eval_zero_iff Q 0
  have hQ1 : (boolWord (decide ((Polynomial.map (algebraMap ℤ ℚ) Q).eval 1 = 0))).isEmpty = true ↔
      Polynomial.aeval (1 : ℝ) Q ≠ 0 := by
    simpa using isEmpty_boolWord_eval_zero_iff Q 1
  have hqdeg0 : (unary Q.natDegree).isEmpty = true ↔ Q.natDegree = 0 := by
    cases Q.natDegree <;> simp [unary]
  rw [hr0, hlead, hqdeg0, hQ0, hQ1]
  by_cases hQ0d : Q.natDegree = 0
  · simp [RayNoRootsGe, Q, hQ0d, and_assoc]
  · have hqpos : 0 < Q.natDegree := Nat.pos_of_ne_zero hQ0d
    by_cases hval : st.ValidFor Q
    · have hSlen : st.S.length = st.m + 2 := hval.1
      have hstS : stS (encodeSturmData D_max st) =
          encodeList (Decision.encodeIntPoly (D_max + 1)) st.S := by simp [stS, encodeSturmData]
      simp only [hQ0d, false_or, hval, true_and, hstS, sturmVarQWord_eq st hSlen hS_deg, beq_iff_eq]
      change _ ↔ 0 < r ∧ Polynomial.aeval (r : ℝ) P ≠ 0 ∧ P.leadingCoeff ≠ 0 ∧
        (Q.natDegree = 0 ∨ 0 < Q.natDegree ∧ st.ValidFor Q ∧
          Polynomial.aeval (0 : ℝ) Q ≠ 0 ∧ Polynomial.aeval (1 : ℝ) Q ≠ 0 ∧
          sturmVarQ st.S_fn 0 = sturmVarQ st.S_fn 1)
      constructor
      · rintro ⟨⟨⟨hr, hrn⟩, hl⟩, ⟨⟨hq0, hq1⟩, heq⟩⟩
        exact ⟨hr, hrn, hl, Or.inr ⟨hqpos, hval, hq0, hq1, encodeNat_injective heq⟩⟩
      · rintro ⟨hr, hrn, hl, h0 | ⟨_, _, hq0, hq1, heq⟩⟩
        · exact absurd h0 hQ0d
        · exact ⟨⟨⟨hr, hrn⟩, hl⟩, ⟨⟨hq0, hq1⟩, congrArg encodeNat heq⟩⟩
    · simp [RayNoRootsGe, Q, hQ0d, hval]

theorem polyTime_rayNoRootsGe (kit : PolyTimeKit) {fDmax fp fr fst : Word → Word}
    (hDmax : TMPolyTime fDmax) (hp : TMPolyTime fp) (hr : TMPolyTime fr) (hst : TMPolyTime fst) :
    TMPolyTime (fun x => rayNoRootsGeWord (fDmax x) (fp x) (fr x) (fst x)) := by
  have evr := polyTime_ratPolyEvalFromInt kit hp hr
  have wQ := polyTime_invRayPoly kit (kit.comp (kit.cons true) hDmax) hp hr
  have qdeg0 := kit.comp kit.isEmpty (polyTime_intPolyDegUnary kit wQ)
  have hQ0 := kit.comp kit.isEmpty (polyTime_ratEq kit (polyTime_ratPolyEvalFromInt kit wQ (kit.const (encodeRat 0))) (kit.const (encodeRat 0)))
  have hQ1 := kit.comp kit.isEmpty (polyTime_ratEq kit (polyTime_ratPolyEvalFromInt kit wQ (kit.const (encodeRat 1))) (kit.const (encodeRat 0)))
  have hvar := kit.wordEq (polyTime_sturmVarQ kit (polyTime_stS kit hst) (kit.const (encodeRat 0)))
    (polyTime_sturmVarQ kit (polyTime_stS kit hst) (kit.const (encodeRat 1)))
  have main := polyTime_and kit (polyTime_sturmDataValid kit hDmax wQ hst)
    (polyTime_and kit hQ0 (polyTime_and kit hQ1 hvar))
  have hcond := polyTime_and kit (polyTime_ratLt kit (kit.const (encodeRat 0)) hr)
    (polyTime_and kit (kit.comp kit.isEmpty (polyTime_ratEq kit evr (kit.const (encodeRat 0))))
      (polyTime_and kit (kit.comp kit.isEmpty (polyTime_intPolyIsZero kit hp))
        (polyTime_or kit qdeg0 main)))
  refine tmpoly_congr (fun x => ?_) (kit.ite hcond (kit.const [true]) (kit.const []))
  unfold rayNoRootsGeWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

end SturmWordCheckers

end SLC.Unconditional.VerifiersB
end