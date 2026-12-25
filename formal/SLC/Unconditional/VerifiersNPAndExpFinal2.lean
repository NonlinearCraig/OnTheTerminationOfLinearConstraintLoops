import SLC.Unconditional.VerifiersNPAndExpFinal

/-!
# Complexity Membership Verifiers A (Final Module 2: Theorem 45 `EXPTIME` Exports)

Proves `InEXPTIME Turing.turingCostModel` for:
- `Master.ratTimeLeLang`, `Master.realTimeLeLang`,
  `Thresholds.fieldRuntimeThresholdRatLang`, `Thresholds.fieldRuntimeThresholdRealLang`,
- `Master.ratDepthLeLang`, `Master.realDepthLeLang`,
  `Thresholds.fieldDepthThresholdRatLang`, `Thresholds.fieldDepthThresholdRealLang`,
- `Master.intDepthLeLang`, `Thresholds.integerDepthThresholdLang`.
-/

namespace SLC.Unconditional.VerifiersA

open Matrix Finset
open SLC.Complexity
open SLC.Complexity.Decision
open SLC.Complexity.AlgebraicOrbits
open SLC.Unconditional
open SLC.Unconditional.Arith

section ChainLPBuilder

private lemma length_encodeList_append (xs ys : List Word) :
    (encodeList id (xs ++ ys)).length =
      (encodeList id xs).length + (encodeList id ys).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, encodeList_cons, id_eq, length_pair, ih]
    omega

private lemma length_encodeList_reverse (xs : List Word) :
    (encodeList id xs.reverse).length = (encodeList id xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.reverse_cons, length_encodeList_append, encodeList_cons, encodeList_nil,
      id_eq, length_pair, List.length_nil, ih]
    omega

private lemma foldl_pair_reverse_encodeList (acc xs : List Word) :
    xs.reverse.foldl (fun a e => pair e a) (encodeList id acc) = encodeList id (xs ++ acc) := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
    rw [List.reverse_cons, List.foldl_concat, ih]
    rfl

private lemma foldl_pair_take_le (ys : List Word) (wb : Word) (k : ℕ) :
    ((ys.take k).foldl (fun a e => pair e a) wb).length ≤
      (encodeList id ys).length + wb.length := by
  induction ys generalizing wb k with
  | nil => simp
  | cons y ys ih =>
    cases k with
    | zero => simp
    | succ k =>
      simp only [List.take_succ_cons, List.foldl_cons, encodeList_cons, id_eq, length_pair]
      have h1 := ih (pair y wb) k
      rw [length_pair] at h1
      omega

def listAppendWord (wa wb : Word) : Word :=
  listFoldlGuarded (fun _ => [true]) (fun p => sndWord p)
    (fun q => pair (sndWord q) (fst q)) (fun p => listRevWord (fst p)) (pair wa wb)

theorem listAppendWord_encodeList (xs ys : List Word) :
    listAppendWord (encodeList id xs) (encodeList id ys) = encodeList id (xs ++ ys) := by
  unfold listAppendWord
  rw [listFoldlGuarded_encodeList _ _ _ _ _ xs.reverse
    (by rw [fst_pair, listRevWord_encodeList]) (fun _ _ => rfl)]
  rw [sndWord_pair]
  have h : xs.reverse.foldl (fun a e => pair (sndWord (pair a e)) (fst (pair a e))) (encodeList id ys) =
      xs.reverse.foldl (fun a e => pair e a) (encodeList id ys) := by
    apply List.foldl_ext
    intro a e _; simp [fst_pair, sndWord_pair]
  rw [h, foldl_pair_reverse_encodeList]

theorem polyTime_listAppend (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => listAppendWord (fa x) (fb x)) := by
  let g := listFoldlGuarded (fun _ => [true]) (fun p => sndWord p)
    (fun q => pair (sndWord q) (fst q)) (fun p => listRevWord (fst p))
  have hg : TMPolyTime g := by
    refine polyTime_listFoldlGuarded kit (kit.const [true]) kit.snd
      (kit.pair_fun kit.snd kit.fst) (polyTime_listRev kit kit.fst)
      (polyBound_constMul 2 (polyBound_power 1 1)) ?_
    intro x ys hlist _ k _
    have hstep_take : (ys.take k).foldl (fun a e => pair (sndWord (pair a e)) (fst (pair a e))) (sndWord x) =
        (ys.take k).foldl (fun a e => pair e a) (sndWord x) := by
      apply List.foldl_ext; intro a e _; simp [fst_pair, sndWord_pair]
    rw [hstep_take]
    have hlen : ((ys.take k).foldl (fun a e => pair e a) (sndWord x)).length ≤
        (listRevWord (fst x)).length + (sndWord x).length := by
      rw [hlist]
      exact foldl_pair_take_le ys (sndWord x) k
    have hrev_le : (listRevWord (fst x)).length ≤ (fst x).length := by
      unfold listRevWord
      have h1 := (length_listRevStep_iter_le [] (fst x) (fst x).length).1
      rw [List.length_nil, Nat.zero_add] at h1
      omega
    have hfst_le : (fst x).length ≤ x.length := by
      cases hu : unpair x with
      | none => rw [fst, hu]; simp
      | some ab =>
        have hp := pair_of_unpair hu
        simp only [fst, hu, Option.elim_some]
        rw [hp, length_pair]; omega
    have hsnd_le : (sndWord x).length ≤ x.length := by
      cases hu : unpair x with
      | none => rw [sndWord, hu]; simp
      | some ab =>
        have hp := pair_of_unpair hu
        simp only [sndWord, hu, Option.elim_some]
        rw [hp, length_pair]; omega
    have hpow : x.length ≤ _root_.Complexity.powerBound 1 1 x.length := by
      rw [_root_.Complexity.powerBound_eq]; simp
    omega
  exact kit.comp hg (kit.pair_fun ha hb)

private lemma length_encodeList_flatten (xss : List (List Word)) :
    (encodeList id xss.flatten).length ≤ (encodeList id (xss.map (encodeList id))).length := by
  induction xss with
  | nil => simp
  | cons xs xss ih =>
    simp only [List.flatten_cons, List.map_cons, encodeList_cons, id_eq,
      length_encodeList_append, length_pair]
    omega

private lemma listAppendWord_length_encodeList (xs ys : List Word) :
    listAppendWord (encodeList id xs) (encodeList id ys) = encodeList id (xs ++ ys) :=
  listAppendWord_encodeList xs ys

private lemma foldl_append_encodeList (acc : List Word) (yss : List (List Word)) :
    (yss.map (encodeList id)).foldl listAppendWord (encodeList id acc) =
    encodeList id (acc ++ yss.flatten) := by
  induction yss generalizing acc with
  | nil => simp
  | cons xs yss ih =>
    simp only [List.map_cons, List.foldl_cons, listAppendWord_encodeList, List.flatten_cons]
    exact (ih (acc ++ xs)).trans (by rw [List.append_assoc])

def listFlattenWord (w : Word) : Word :=
  listFoldlGuarded (isValidListWord (fun _ => [true])) (fun _ => [])
    (fun q => listAppendWord (fst q) (sndWord q)) (fun p => p) w

theorem listFlattenWord_encodeList (xss : List (List Word)) :
    listFlattenWord (encodeList id (xss.map (encodeList id))) = encodeList id xss.flatten := by
  unfold listFlattenWord
  have hmem : ∀ e ∈ xss.map (encodeList id),
      (!(isValidListWord (fun _ => [true]) e).isEmpty) = true := by
    intro e he
    rw [List.mem_map] at he
    obtain ⟨xs, _, rfl⟩ := he
    exact (isValidListWord_eq_true_iff _ _).mpr ⟨xs, rfl, fun _ _ => rfl⟩
  rw [listFoldlGuarded_encodeList _ _ _ _ _ _ rfl hmem]
  have hfn : (fun a e => listAppendWord (fst (pair a e)) (sndWord (pair a e))) = listAppendWord := by
    funext a e; simp [fst_pair, sndWord_pair]
  rw [hfn]
  simpa using foldl_append_encodeList [] xss

private lemma exists_list_of_isValidListWord (xs : List Word)
    (hmem : ∀ e ∈ xs, (!(isValidListWord (fun _ => [true]) e).isEmpty) = true) :
    ∃ yss : List (List Word), xs = yss.map (encodeList id) := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons e es ih =>
    have he := hmem e List.mem_cons_self
    obtain ⟨ys, rfl, _⟩ := (isValidListWord_eq_true_iff _ _).mp he
    obtain ⟨yss, hes⟩ := ih (fun u hu => hmem u (List.mem_cons_of_mem _ hu))
    exact ⟨ys :: yss, by rw [hes]; rfl⟩

theorem polyTime_listFlatten (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) :
    TMPolyTime (fun x => listFlattenWord (fw x)) := by
  let g := listFoldlGuarded (isValidListWord (fun _ => [true])) (fun _ => [])
    (fun q => listAppendWord (fst q) (sndWord q)) (fun p => p)
  have hg : TMPolyTime g := by
    refine polyTime_listFoldlGuarded kit
      (polyTime_isValidList kit (kit.const [true]) kit.id) (kit.const [])
      (polyTime_listAppend kit kit.fst kit.snd) kit.id
      (polyBound_power 1 1) ?_
    intro x xs hx hmem k _
    obtain ⟨yss, rfl⟩ := exists_list_of_isValidListWord xs hmem
    have htake : (yss.map (encodeList id)).take k = (yss.take k).map (encodeList id) :=
      (List.map_take).symm
    have hfn : (fun a e => listAppendWord (fst (pair a e)) (sndWord (pair a e))) = listAppendWord := by
      funext a e; simp [fst_pair, sndWord_pair]
    rw [htake, show [] = encodeList id [] from rfl, hfn, foldl_append_encodeList [] (yss.take k),
      List.nil_append]
    have h1 := length_encodeList_flatten (yss.take k)
    have h2 : (encodeList id ((yss.take k).map (encodeList id))).length ≤ x.length := by
      rw [hx, List.map_take]
      suffices hd : ∀ (ys : List Word) (m : ℕ),
          (encodeList id (ys.take m)).length ≤ (encodeList id ys).length from
        hd (yss.map (encodeList id)) k
      intro ys m
      induction ys generalizing m with
      | nil => simp
      | cons u us ihu =>
        cases m with
        | zero => simp
        | succ m =>
          simp only [List.take_succ_cons, encodeList_cons, id_eq, length_pair]
          have := ihu m
          omega
    have hpow : x.length ≤ _root_.Complexity.powerBound 1 1 x.length := by
      rw [_root_.Complexity.powerBound_eq]; simp
    exact (h1.trans h2).trans hpow
  exact kit.comp hg hw

private def chainABlkWord (isDepth : Bool) (wA_int wB_int : Word) : Word :=
  if isDepth then
    listMapWord (fun q => intToRatWord (intAddWord (fst q) (sndWord q))) (listZipWord wA_int wB_int)
  else
    listMapWord intToRatWord wA_int

private theorem polyTime_chainABlkWord (kit : PolyTimeKit) (isDepth : Bool) {fA fB : Word → Word}
    (hA : TMPolyTime fA) (hB : TMPolyTime fB) :
    TMPolyTime (fun p => chainABlkWord isDepth (fA p) (fB p)) := by
  cases isDepth
  · refine tmpoly_congr (fun p => ?_) (polyTime_listMap kit (polyTime_intToRat kit kit.id) hA)
    rfl
  · refine tmpoly_congr (fun p => ?_)
      (polyTime_listMap kit (polyTime_intToRat kit (polyTime_intAdd kit kit.fst kit.snd))
        (polyTime_listZip kit hA hB))
    rfl

def chainBlockRowCand (isDepth : Bool) (p : Word) : Word :=
  let outerArg := fst p
  let ui := sndWord p
  let wRows := fst outerArg
  let wZeros := sndWord outerArg
  let wZerosBefore := fst wZeros
  let wZerosAfter := sndWord wZeros
  let wRow := listGetWord ui wRows
  let wA_int := fst (sndWord wRow)
  let wB_int := sndWord (sndWord wRow)
  let wA_blk := chainABlkWord isDepth wA_int wB_int
  let wB_blk := listMapWord intToRatWord wB_int
  listAppendWord wZerosBefore (listAppendWord wA_blk (listAppendWord wB_blk wZerosAfter))

private theorem polyTime_chainBlockRowCand (kit : PolyTimeKit) (isDepth : Bool) :
    TMPolyTime (chainBlockRowCand isDepth) := by
  have hOuter := kit.fst
  have hui := kit.snd
  have hwRows := kit.comp kit.fst hOuter
  have hwZeros := kit.comp kit.snd hOuter
  have hZB := kit.comp kit.fst hwZeros
  have hZA := kit.comp kit.snd hwZeros
  have hwRow := polyTime_listGet kit hui hwRows
  have hwA := kit.comp kit.fst (kit.comp kit.snd hwRow)
  have hwB := kit.comp kit.snd (kit.comp kit.snd hwRow)
  have hABlk := polyTime_chainABlkWord kit isDepth hwA hwB
  have hBBlk := polyTime_listMap kit (polyTime_intToRat kit kit.id) hwB
  exact polyTime_listAppend kit hZB (polyTime_listAppend kit hABlk (polyTime_listAppend kit hBBlk hZA))

def chainBlockCand (isDepth : Bool) (p : Word) : Word :=
  let arg := fst p
  let ut := sndWord p
  let uD := fst3 (fst arg)
  let uR := snd3 (fst arg)
  let wRows := thd3 (fst arg)
  let uK := sndWord arg
  let wZerosBefore := ofFnUnaryWithWord (fun _ => encodeRat 0) (lpUnaryMulWord ut uD) []
  let wZerosAfter := ofFnUnaryWithWord (fun _ => encodeRat 0) (lpUnaryMulWord (unarySubWord uK ut) uD) []
  ofFnUnaryWithWord (chainBlockRowCand isDepth) uR (pair wRows (pair wZerosBefore wZerosAfter))

private theorem polyTime_chainBlockCand (kit : PolyTimeKit) (isDepth : Bool) :
    TMPolyTime (chainBlockCand isDepth) := by
  have harg := kit.fst
  have hut := kit.snd
  have hp := kit.comp kit.fst harg
  have huD := polyTime_fst3 kit hp
  have huR := polyTime_snd3 kit hp
  have hwRows := polyTime_thd3 kit hp
  have huK := kit.comp kit.snd harg
  have hZB := polyTime_ofFnUnaryWith2 kit (kit.const (encodeRat 0))
    (polyTime_lpUnaryMul kit hut huD) (kit.const [])
  have hZA := polyTime_ofFnUnaryWith2 kit (kit.const (encodeRat 0))
    (polyTime_lpUnaryMul kit (polyTime_unarySub kit huK hut) huD) (kit.const [])
  exact polyTime_ofFnUnaryWith2 kit (polyTime_chainBlockRowCand kit isDepth) huR
    (kit.pair_fun hwRows (kit.pair_fun hZB hZA))

def chainRhsRowCand (isDepth : Bool) (p : Word) : Word :=
  let outerArg := fst p
  let ui := sndWord p
  let wRows := fst outerArg
  let ut := sndWord outerArg
  if isDepth then
    if ut.isEmpty then intToRatWord (fst (listGetWord ui wRows))
    else encodeRat 0
  else
    intToRatWord (fst (listGetWord ui wRows))

private theorem polyTime_chainRhsRowCand (kit : PolyTimeKit) (isDepth : Bool) :
    TMPolyTime (chainRhsRowCand isDepth) := by
  have hOuter := kit.fst
  have hui := kit.snd
  have hwRows := kit.comp kit.fst hOuter
  have hut := kit.comp kit.snd hOuter
  have hwRhs := polyTime_intToRat kit (kit.comp kit.fst (polyTime_listGet kit hui hwRows))
  cases isDepth
  · refine tmpoly_congr (fun p => ?_) hwRhs
    unfold chainRhsRowCand; rfl
  · refine tmpoly_congr (fun p => ?_) (kit.ite (kit.comp kit.isEmpty hut) hwRhs (kit.const (encodeRat 0)))
    unfold chainRhsRowCand
    simp only [ite_true, not_isEmpty_ite_bool]

def chainRhsBlockCand (isDepth : Bool) (p : Word) : Word :=
  let arg := fst p
  let ut := sndWord p
  let uR := snd3 arg
  let wRows := thd3 arg
  ofFnUnaryWithWord (chainRhsRowCand isDepth) uR (pair wRows ut)

private theorem polyTime_chainRhsBlockCand (kit : PolyTimeKit) (isDepth : Bool) :
    TMPolyTime (chainRhsBlockCand isDepth) :=
  polyTime_ofFnUnaryWith2 kit (polyTime_chainRhsRowCand kit isDepth)
    (polyTime_snd3 kit kit.fst)
    (kit.pair_fun (polyTime_thd3 kit kit.fst) kit.snd)

def buildChainLPWord (isDepth : Bool) (wPacked uK : Word) : Word :=
  let uD := fst3 wPacked
  let uR := snd3 wPacked
  let uB := true :: uK
  let uDim := lpUnaryMulWord (true :: uB) uD
  let uM := lpUnaryMulWord uB uR
  let wA_blocks := ofFnUnaryWithWord (chainBlockCand isDepth) uB (pair wPacked uK)
  let wc_blocks := ofFnUnaryWithWord (chainRhsBlockCand isDepth) uB wPacked
  pair4 uDim uM (listFlattenWord wA_blocks) (listFlattenWord wc_blocks)

theorem polyTime_buildChainLP (kit : PolyTimeKit) (isDepth : Bool) {fPacked fuK : Word → Word}
    (hp : TMPolyTime fPacked) (hk : TMPolyTime fuK) :
    TMPolyTime (fun x => buildChainLPWord isDepth (fPacked x) (fuK x)) := by
  have huD := polyTime_fst3 kit hp
  have huR := polyTime_snd3 kit hp
  have huB := kit.comp (kit.cons true) hk
  have huDim := polyTime_lpUnaryMul kit (kit.comp (kit.cons true) huB) huD
  have huM := polyTime_lpUnaryMul kit huB huR
  have hwA := polyTime_listFlatten kit
    (polyTime_ofFnUnaryWith2 kit (polyTime_chainBlockCand kit isDepth) huB (kit.pair_fun hp hk))
  have hwc := polyTime_listFlatten kit
    (polyTime_ofFnUnaryWith2 kit (polyTime_chainRhsBlockCand kit isDepth) huB hp)
  exact polyTime_pair4 kit huDim huM hwA hwc

def chainLPA {n r : ℕ} (isDepth : Bool) (Q : Rows n r) (k : ℕ) :
    Fin ((k + 1) * r) → Fin ((k + 2) * n) → ℤ := fun row col =>
  let ti := finProdFinEquiv.symm row
  let sj := finProdFinEquiv.symm col
  if sj.1.val = ti.1.val then
    if isDepth then Q.A ti.2 sj.2 + Q.B ti.2 sj.2 else Q.A ti.2 sj.2
  else if sj.1.val = ti.1.val + 1 then
    Q.B ti.2 sj.2
  else 0

def chainLPc {n r : ℕ} (isDepth : Bool) (Q : Rows n r) (k : ℕ) :
    Fin ((k + 1) * r) → ℤ := fun row =>
  let ti := finProdFinEquiv.symm row
  if isDepth then (if ti.1.val = 0 then Q.rhs ti.2 else 0) else Q.rhs ti.2

private lemma list_ofFn_finProd_flatten {A B : ℕ} {α : Type} (f : Fin A → Fin B → α) :
    (List.ofFn fun t : Fin A => List.ofFn fun i : Fin B => f t i).flatten =
      List.ofFn fun idx : Fin (A * B) =>
        let p := finProdFinEquiv.symm idx
        f p.1 p.2 := by
  apply List.ext_getElem
  · simp [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  · intro idx h1 h2
    have hlt : idx < A * B := by simpa using h2
    have hB : 0 < B := by
      by_contra h0
      have hB0 : B = 0 := by omega
      subst hB0; simp at hlt
    rw [List.getElem_ofFn]
    have hq : idx / B < A := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hr : idx % B < B := Nat.mod_lt _ hB
    have hsym : finProdFinEquiv.symm ⟨idx, hlt⟩ = (⟨idx / B, hq⟩, ⟨idx % B, hr⟩) := by
      apply finProdFinEquiv.injective
      ext
      simp [Nat.div_add_mod]
    rw [hsym]
    have hflat : ∀ (xs : List (List α)) (hsz : ∀ l ∈ xs, l.length = B)
        (m : ℕ) (hm : m < xs.flatten.length),
        xs.flatten[m]'hm =
          (xs[m / B]'(Nat.div_lt_of_lt_mul (by
            have : xs.flatten.length = xs.length * B := by
              rw [List.length_flatten]
              have hmap : xs.map List.length = List.replicate xs.length B := by
                apply List.ext_getElem
                · simp
                · simp [*]
              rw [hmap, List.sum_replicate, smul_eq_mul]
            rw [mul_comm, ← this]; exact hm)))[m % B]'(by
              rw [hsz _ (List.getElem_mem _)]; exact Nat.mod_lt _ hB) := by
      intro xs
      induction xs with
      | nil => intro _ m hm; simp at hm
      | cons x xs ih =>
        intro hsz m hm
        have hxB : x.length = B := hsz x List.mem_cons_self
        by_cases hltB : m < B
        · have hdiv0 : m / B = 0 := Nat.div_eq_of_lt hltB
          have hmod : m % B = m := Nat.mod_eq_of_lt hltB
          simp only [List.flatten_cons, List.getElem_append_left (by omega : m < x.length),
            hdiv0, List.getElem_cons_zero, hmod]
        · have hgeB : B ≤ m := by omega
          have hm' : m - B < xs.flatten.length := by
            simp only [List.flatten_cons, List.length_append, hxB] at hm; omega
          have hdiv : m / B = (m - B) / B + 1 := by
            have := Nat.div_eq_sub_div hB hgeB; omega
          have hmod : m % B = (m - B) % B := by
            have := Nat.mod_eq_sub_mod hgeB; omega
          have hxlen : x.length ≤ m := by omega
          simp only [List.flatten_cons]
          rw [List.getElem_append_right hxlen]
          simp only [hxB, hdiv, hmod, List.getElem_cons_succ]
          exact ih (fun l hl => hsz l (List.mem_cons_of_mem x hl)) (m - B) hm'
    rw [hflat _ (fun l hl => by
      rw [List.mem_ofFn] at hl; obtain ⟨t, rfl⟩ := hl; simp)]
    simp [List.getElem_ofFn]

private lemma encodeRow_unpack {n : ℕ} (a b : Fin n → ℤ) (c : ℤ) :
    fst (encodeRow n a b c) = encodeInt c ∧
    fst (sndWord (encodeRow n a b c)) = encodeList encodeInt (List.ofFn a) ∧
    sndWord (sndWord (encodeRow n a b c)) = encodeList encodeInt (List.ofFn b) := by
  simp [encodeRow]

private lemma list_getElem_blocks4 {α : Type} {n : ℕ} (x0 : α) (fA fB : Fin n → α)
    (t k : ℕ) (ht : t ≤ k) (c : ℕ) (hc : c < (k + 2) * n) (hn : 0 < n) :
    (List.replicate (t * n) x0 ++ (List.ofFn fA ++ (List.ofFn fB ++ List.replicate ((k - t) * n) x0)))[c]'(by
      simp only [List.length_append, List.length_replicate, List.length_ofFn]
      have hsum : t + 1 + 1 + (k - t) = k + 2 := by omega
      have hmul : t * n + (n + (n + (k - t) * n)) = (k + 2) * n := by
        calc t * n + (n + (n + (k - t) * n)) = (t + 1 + 1 + (k - t)) * n := by ring
          _ = (k + 2) * n := by rw [hsum]
      omega) =
    if c / n = t then fA ⟨c % n, Nat.mod_lt _ hn⟩
    else if c / n = t + 1 then fB ⟨c % n, Nat.mod_lt _ hn⟩
    else x0 := by
  have hdiv_mod : c = (c / n) * n + c % n := by rw [mul_comm, Nat.div_add_mod]
  have hmod_lt : c % n < n := Nat.mod_lt _ hn
  simp only [List.getElem_append, List.length_replicate, List.length_ofFn]
  by_cases h1 : c < t * n
  · have hdn : c / n < t := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    simp only [h1, ↓reduceDIte, List.getElem_replicate]
    rw [if_neg (by omega), if_neg (by omega)]
  · have hge0 : t * n ≤ c := Nat.le_of_not_lt h1
    by_cases h2 : c - t * n < n
    · have hdn : c / n = t := by
        have hlt : c < (t + 1) * n := by rw [Nat.add_mul, one_mul]; omega
        have hlt' : c / n < t + 1 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hge' : t ≤ c / n := (Nat.le_div_iff_mul_le hn).mpr hge0
        omega
      have hj : c - t * n = c % n := by
        conv_lhs => rw [hdiv_mod, hdn]
        exact Nat.add_sub_cancel_left _ _
      simp only [h1, ↓reduceDIte, h2, hj, dif_pos hmod_lt, List.getElem_ofFn]
      rw [if_pos hdn]
    · have hge1 : t * n + n ≤ c := by omega
      by_cases h3 : c - t * n - n < n
      · have hdn : c / n = t + 1 := by
          have hlt : c < (t + 2) * n := by rw [Nat.add_mul]; omega
          have hlt' : c / n < t + 2 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
          have hge' : t + 1 ≤ c / n := (Nat.le_div_iff_mul_le hn).mpr
            (by rw [Nat.add_mul, one_mul]; exact hge1)
          omega
        have hj : c - t * n - n = c % n := by
          have hmul : (t + 1) * n = t * n + n := by ring
          conv_lhs => rw [hdiv_mod, hdn, hmul, Nat.sub_sub]
          exact Nat.add_sub_cancel_left _ _
        simp only [h1, ↓reduceDIte, h2, h3, hj, dif_pos hmod_lt, List.getElem_ofFn]
        rw [if_neg (by omega), if_pos hdn]
      · have hge' : t + 2 ≤ c / n := (Nat.le_div_iff_mul_le hn).mpr
          (by rw [Nat.add_mul]; omega)
        simp only [h1, ↓reduceDIte, h2, h3, List.getElem_replicate]
        rw [if_neg (by omega), if_neg (by omega)]

theorem buildChainLPWord_encode {n r : ℕ} (isDepth : Bool) (Q : Rows n r) (k : ℕ) :
    buildChainLPWord isDepth (encodePackedRows ⟨n, r, Q⟩) (unary k) =
      encodeLP (chainLPA isDepth Q k) (chainLPc isDepth Q k) := by
  have h0_eq : encodeInt 0 = [false, false] := by decide
  have huB : true :: unary k = unary (k + 1) := (List.replicate_succ).symm
  have huBp1 : true :: true :: unary k = unary (k + 2) := by
    rw [huB]; exact (List.replicate_succ).symm
  have hfst3 : fst3 (encodePackedRows ⟨n, r, Q⟩) = unary n := by simp [encodePackedRows]
  have hsnd3 : snd3 (encodePackedRows ⟨n, r, Q⟩) = unary r := by simp [encodePackedRows]
  have hthd3 : thd3 (encodePackedRows ⟨n, r, Q⟩) =
      encodeList (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)
        (List.ofFn fun i : Fin r => (Q.A i, Q.B i, Q.rhs i)) := by
    simp [encodePackedRows]
  unfold buildChainLPWord encodeLP
  dsimp only
  rw [hfst3, hsnd3, huBp1, huB, lpUnaryMulWord_unary, lpUnaryMulWord_unary]
  congr 1
  · congr 1
    rw [ofFnUnaryWithWord_eq]
    have hmap_A : (List.finRange (k + 1)).map
        (fun t : Fin (k + 1) =>
          chainBlockCand isDepth (pair (pair (encodePackedRows ⟨n, r, Q⟩) (unary k)) (unary t.val))) =
        List.map (encodeList id)
          (List.ofFn fun t : Fin (k + 1) => List.ofFn fun i : Fin r =>
            encodeFinVec encodeRat (fun col => (chainLPA isDepth Q k (finProdFinEquiv (t, i)) col : ℚ))) := by
      rw [List.ofFn_eq_map, List.map_map]
      apply List.map_congr_left
      intro t _
      unfold chainBlockCand
      dsimp only
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair, hfst3, hsnd3, hthd3,
        lpUnaryMulWord_unary, unarySubWord_unary, lpUnaryMulWord_unary,
        ofFnUnaryWithWord_eq, ofFnUnaryWithWord_eq, ofFnUnaryWithWord_eq]
      have hZB : encodeList id ((List.finRange (t.val * n)).map fun _ => encodeRat 0) =
          encodeList id (List.replicate (t.val * n) (encodeRat 0)) := by
        refine congrArg (encodeList id) ?_
        apply List.ext_getElem <;> simp
      have hZA : encodeList id ((List.finRange ((k - t.val) * n)).map fun _ => encodeRat 0) =
          encodeList id (List.replicate ((k - t.val) * n) (encodeRat 0)) := by
        refine congrArg (encodeList id) ?_
        apply List.ext_getElem <;> simp
      rw [hZB, hZA]
      simp only [List.ofFn_eq_map]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro i _
      unfold chainBlockRowCand
      dsimp only
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair, fst_pair, sndWord_pair]
      rw [encodeList_eq_encodeList_id (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2) _,
        listGetWord_encodeList i.val _ (by simp)]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
      rcases encodeRow_unpack (Q.A i) (Q.B i) (Q.rhs i) with ⟨_, hA_raw, hB_raw⟩
      rw [hA_raw, hB_raw, encodeList_eq_encodeList_id encodeInt (List.ofFn (Q.A i)),
        encodeList_eq_encodeList_id encodeInt (List.ofFn (Q.B i)), List.map_ofFn, List.map_ofFn]
      simp only [Function.comp_def]
      have hB_blk : listMapWord intToRatWord (encodeList id (List.ofFn fun j => encodeInt (Q.B i j))) =
          encodeList id (List.ofFn fun j => encodeRat (Q.B i j : ℚ)) := by
        rw [listMapWord_encodeList]
        refine congrArg (encodeList id) ?_
        apply List.ext_getElem
        · simp
        · simp [intToRatWord_encodeInt]
      have hA_blk : chainABlkWord isDepth (encodeList id (List.ofFn fun j => encodeInt (Q.A i j)))
            (encodeList id (List.ofFn fun j => encodeInt (Q.B i j))) =
          encodeList id (List.ofFn fun j : Fin n =>
            encodeRat ((if isDepth then Q.A i j + Q.B i j else Q.A i j : ℤ) : ℚ)) := by
        unfold chainABlkWord
        cases isDepth
        · simp only [Bool.false_eq_true, ↓reduceIte, listMapWord_encodeList]
          refine congrArg (encodeList id) ?_
          apply List.ext_getElem
          · simp
          · simp [intToRatWord_encodeInt]
        · simp only [↓reduceIte, listZipWord_encodeList, listMapWord_encodeList]
          refine congrArg (encodeList id) ?_
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            have hj' : j < n := by simpa using hj2
            simp only [List.getElem_map, List.getElem_zipWith, List.getElem_ofFn,
              fst_pair, sndWord_pair, intAddWord_encodeInt, intToRatWord_encodeInt, Int.cast_add]
      rw [hA_blk, hB_blk, listAppendWord_encodeList, listAppendWord_encodeList,
        listAppendWord_encodeList, encodeFinVec_eq_encodeList_id]
      refine congrArg (encodeList id) ?_
      apply List.ext_getElem
      · simp only [List.length_append, List.length_replicate, List.length_ofFn]
        have hsum : t.val + 1 + 1 + (k - t.val) = k + 2 := by omega
        calc t.val * n + (n + (n + (k - t.val) * n)) = (t.val + 1 + 1 + (k - t.val)) * n := by ring
          _ = (k + 2) * n := by rw [hsum]
      · intro c hc1 hc2
        have hc' : c < (k + 2) * n := by simpa using hc2
        rw [List.getElem_ofFn]
        have hn : 0 < n := Nat.pos_of_ne_zero fun h0 => by
          rw [h0, mul_zero] at hc'; exact absurd hc' (Nat.not_lt_zero _)
        let s : ℕ := c / n
        let j : ℕ := c % n
        have hs : s < k + 2 := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
        have hj : j < n := Nat.mod_lt _ hn
        have hsym : finProdFinEquiv.symm ⟨c, hc'⟩ = (⟨s, hs⟩, ⟨j, hj⟩) := by
          apply finProdFinEquiv.injective
          ext
          simp [s, j, Nat.div_add_mod]
        have hfin_row : finProdFinEquiv.symm (finProdFinEquiv (t, i)) = (t, i) :=
          finProdFinEquiv.symm_apply_apply (t, i)
        rw [list_getElem_blocks4 (encodeRat 0)
          (fun j => encodeRat ((if isDepth then Q.A i j + Q.B i j else Q.A i j : ℤ) : ℚ))
          (fun j => encodeRat (Q.B i j : ℚ)) t.val k (Nat.le_of_lt_succ t.isLt) c hc' hn]
        simp only [chainLPA, hsym, hfin_row]
        by_cases hct : c / n = t.val
        · simp [hct, s, j]
        · by_cases hct1 : c / n = t.val + 1
          · simp [hct, hct1, s, j]
          · simp [hct, hct1, s]
    rw [hmap_A, listFlattenWord_encodeList, list_ofFn_finProd_flatten, encodeFinMatrix_eq_encodeList_id]
    refine congrArg (encodeList id) ?_
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      simp only [List.getElem_ofFn, finProdFinEquiv.apply_symm_apply, encodeFinVec_eq_encodeList_id]
  · rw [ofFnUnaryWithWord_eq]
    have hmap_c : (List.finRange (k + 1)).map
        (fun t : Fin (k + 1) => chainRhsBlockCand isDepth (pair (encodePackedRows ⟨n, r, Q⟩) (unary t.val))) =
        List.map (encodeList id)
          (List.ofFn fun t : Fin (k + 1) => List.ofFn fun i : Fin r =>
            encodeRat (chainLPc isDepth Q k (finProdFinEquiv (t, i)) : ℚ)) := by
      rw [List.ofFn_eq_map, List.map_map]
      apply List.map_congr_left
      intro t _
      unfold chainRhsBlockCand
      dsimp only
      rw [fst_pair, sndWord_pair, hsnd3, hthd3, ofFnUnaryWithWord_eq]
      simp only [List.ofFn_eq_map]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro i _
      unfold chainRhsRowCand
      dsimp only
      rw [fst_pair, sndWord_pair, fst_pair, sndWord_pair,
        encodeList_eq_encodeList_id (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2) _,
        listGetWord_encodeList i.val _ (by simp)]
      simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
      rcases encodeRow_unpack (Q.A i) (Q.B i) (Q.rhs i) with ⟨hRhs_raw, _, _⟩
      have hfin_row : finProdFinEquiv.symm (finProdFinEquiv (t, i)) = (t, i) :=
        finProdFinEquiv.symm_apply_apply (t, i)
      cases isDepth
      · simp only [Bool.false_eq_true, ↓reduceIte, hRhs_raw, intToRatWord_encodeInt,
          chainLPc, hfin_row]
      · simp only [↓reduceIte, hRhs_raw, intToRatWord_encodeInt, chainLPc, hfin_row]
        by_cases ht0 : t.val = 0
        · simp [ht0, unary]
        · have hem : (unary t.val).isEmpty = false := by
            cases hv : t.val with | zero => contradiction | succ _ => rfl
          simp [ht0, hem]
    rw [hmap_c, listFlattenWord_encodeList, list_ofFn_finProd_flatten, encodeFinVec_eq_encodeList_id]
    refine congrArg (encodeList id) ?_
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      simp only [List.getElem_ofFn, finProdFinEquiv.apply_symm_apply]

end ChainLPBuilder

section FieldEXPTIME

private lemma chainLP_time_iff {n r : ℕ} (P : Rows n r) (k : ℕ) :
    (¬ ∃ x : Fin ((k + 2) * n) → ℚ,
      ∀ row : Fin ((k + 1) * r),
        (chainLPc false P k row : ℚ) ≤ ∑ col, (chainLPA false P k row col : ℚ) * x col) ↔
    (∀ z l, PathFrom (SLC.Separations.Over ℚ P) z l → l ≤ k) := by
  let A := SLC.Transfer.ratRows (SLC.IntegerHull.ratA P)
  let B := SLC.Transfer.ratRows (SLC.IntegerHull.ratB P)
  let c := SLC.IntegerHull.ratC P
  have hEdge : SLC.Chain.Edge A B c = SLC.Separations.Over ℚ P :=
    SLC.IntegerHull.relation_eq_over P
  rw [← hEdge, SLC.Dual.all_lengths_iff,
    show (∃ u, SLC.Dual.TimeCert A B c k u) ↔
      ∃ u, SLC.Dual.Kernel A B k u ∧ 0 < ∑ t ∈ Finset.range (k + 1), ∑ i, u t i * c i from Iff.rfl,
    ← SLC.Dual.block_alternative A B (fun _ => c) k]
  apply not_congr
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨fun t j => if ht : t < k + 2 then x (finProdFinEquiv (⟨t, ht⟩, j)) else 0, ?_⟩
    intro t ht i
    have ht1 : t < k + 1 := Nat.lt_succ_of_le ht
    have ht2 : t < k + 2 := by omega
    have htp1 : t + 1 < k + 2 := by omega
    have hrow := hx (finProdFinEquiv (⟨t, ht1⟩, i))
    have hsum : (∑ col : Fin ((k + 2) * n), (chainLPA false P k (finProdFinEquiv (⟨t, ht1⟩, i)) col : ℚ) * x col) =
        (∑ j : Fin n, (P.A i j : ℚ) * x (finProdFinEquiv (⟨t, ht2⟩, j))) +
        (∑ j : Fin n, (P.B i j : ℚ) * x (finProdFinEquiv (⟨t + 1, htp1⟩, j))) := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have hsplit : ∀ s : Fin (k + 2),
          (∑ j : Fin n, (chainLPA false P k (finProdFinEquiv (⟨t, ht1⟩, i)) (finProdFinEquiv (s, j)) : ℚ) *
            x (finProdFinEquiv (s, j))) =
          if s = ⟨t, ht2⟩ then ∑ j : Fin n, (P.A i j : ℚ) * x (finProdFinEquiv (⟨t, ht2⟩, j))
          else if s = ⟨t + 1, htp1⟩ then ∑ j : Fin n, (P.B i j : ℚ) * x (finProdFinEquiv (⟨t + 1, htp1⟩, j))
          else 0 := by
        intro s
        by_cases hs1 : s = ⟨t, ht2⟩
        · subst hs1
          simp [chainLPA, finProdFinEquiv.symm_apply_apply]
        · have hs1' : s.val ≠ t := fun he => hs1 (Fin.ext he)
          by_cases hs2 : s = ⟨t + 1, htp1⟩
          · subst hs2
            simp [chainLPA, finProdFinEquiv.symm_apply_apply, (by omega : t + 1 ≠ t)]
          · have hs2' : s.val ≠ t + 1 := fun he => hs2 (Fin.ext he)
            simp [chainLPA, finProdFinEquiv.symm_apply_apply, hs1, hs2, hs1', hs2']
      simp_rw [hsplit]
      have hsum_split : (∑ s : Fin (k + 2),
          if s = ⟨t, ht2⟩ then ∑ j, (P.A i j : ℚ) * x (finProdFinEquiv (⟨t, ht2⟩, j))
          else if s = ⟨t + 1, htp1⟩ then ∑ j, (P.B i j : ℚ) * x (finProdFinEquiv (⟨t + 1, htp1⟩, j)) else 0) =
          (∑ s : Fin (k + 2), if s = ⟨t, ht2⟩ then
            ∑ j, (P.A i j : ℚ) * x (finProdFinEquiv (⟨t, ht2⟩, j)) else 0) +
          (∑ s : Fin (k + 2), if s = ⟨t + 1, htp1⟩ then
            ∑ j, (P.B i j : ℚ) * x (finProdFinEquiv (⟨t + 1, htp1⟩, j)) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h1 : s = ⟨t, ht2⟩
        · subst h1
          have hne : (⟨t, ht2⟩ : Fin (k + 2)) ≠ ⟨t + 1, htp1⟩ := by simp [Fin.ext_iff]
          simp [hne]
        · by_cases h2 : s = ⟨t + 1, htp1⟩ <;> simp [h1, h2]
      have hite1 : (∑ s : Fin (k + 2), if s = ⟨t, ht2⟩ then
          ∑ j, (P.A i j : ℚ) * x (finProdFinEquiv (⟨t, ht2⟩, j)) else 0) =
          ∑ j, (P.A i j : ℚ) * x (finProdFinEquiv (⟨t, ht2⟩, j)) := by
        rw [Finset.sum_ite_eq' Finset.univ (⟨t, ht2⟩ : Fin (k + 2)), if_pos (Finset.mem_univ _)]
      have hite2 : (∑ s : Fin (k + 2), if s = ⟨t + 1, htp1⟩ then
          ∑ j, (P.B i j : ℚ) * x (finProdFinEquiv (⟨t + 1, htp1⟩, j)) else 0) =
          ∑ j, (P.B i j : ℚ) * x (finProdFinEquiv (⟨t + 1, htp1⟩, j)) := by
        rw [Finset.sum_ite_eq' Finset.univ (⟨t + 1, htp1⟩ : Fin (k + 2)), if_pos (Finset.mem_univ _)]
      rw [hsum_split, hite1, hite2]
    rw [hsum] at hrow
    simpa [A, B, c, chainLPc, finProdFinEquiv.symm_apply_apply, SLC.Transfer.ratRows,
      SLC.Chain.row_apply, SLC.IntegerHull.ratA, SLC.IntegerHull.ratB, SLC.IntegerHull.ratC,
      ht, ht2, htp1] using hrow
  · rintro ⟨z, hz⟩
    refine ⟨fun col => let sj := finProdFinEquiv.symm col; z sj.1.val sj.2, fun row => ?_⟩
    rcases hti : finProdFinEquiv.symm row with ⟨t, i⟩
    have hrow : row = finProdFinEquiv (t, i) := by rw [← hti, finProdFinEquiv.apply_symm_apply]
    rw [hrow]
    have hzi := hz t.val (Nat.le_of_lt_succ t.isLt) i
    have hsum : (∑ col : Fin ((k + 2) * n), (chainLPA false P k (finProdFinEquiv (t, i)) col : ℚ) *
        (let sj := finProdFinEquiv.symm col; z sj.1.val sj.2)) =
        (∑ j : Fin n, (P.A i j : ℚ) * z t.val j) +
        (∑ j : Fin n, (P.B i j : ℚ) * z (t.val + 1) j) := by
      rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have ht2 : t.val < k + 2 := by omega
      have htp1 : t.val + 1 < k + 2 := by omega
      have hsplit : ∀ s : Fin (k + 2),
          (∑ j : Fin n, (chainLPA false P k (finProdFinEquiv (t, i)) (finProdFinEquiv (s, j)) : ℚ) *
            z s.val j) =
          if s = ⟨t.val, ht2⟩ then ∑ j : Fin n, (P.A i j : ℚ) * z t.val j
          else if s = ⟨t.val + 1, htp1⟩ then ∑ j : Fin n, (P.B i j : ℚ) * z (t.val + 1) j
          else 0 := by
        intro s
        by_cases hs1 : s = ⟨t.val, ht2⟩
        · subst hs1; simp [chainLPA, finProdFinEquiv.symm_apply_apply]
        · have hs1' : s.val ≠ t.val := fun he => hs1 (Fin.ext he)
          by_cases hs2 : s = ⟨t.val + 1, htp1⟩
          · subst hs2; simp [chainLPA, finProdFinEquiv.symm_apply_apply, (by omega : t.val + 1 ≠ t.val)]
          · have hs2' : s.val ≠ t.val + 1 := fun he => hs2 (Fin.ext he)
            simp [chainLPA, finProdFinEquiv.symm_apply_apply, hs1, hs2, hs1', hs2']
      have hsum_congr : ∀ s : Fin (k + 2),
          (∑ j : Fin n, (chainLPA false P k (finProdFinEquiv (t, i)) (finProdFinEquiv (s, j)) : ℚ) *
            (let sj := finProdFinEquiv.symm (finProdFinEquiv (s, j)); z sj.1.val sj.2)) =
          (if s = ⟨t.val, ht2⟩ then ∑ j : Fin n, (P.A i j : ℚ) * z t.val j
          else if s = ⟨t.val + 1, htp1⟩ then ∑ j : Fin n, (P.B i j : ℚ) * z (t.val + 1) j
          else 0) := by
        intro s
        simpa only [finProdFinEquiv.symm_apply_apply] using hsplit s
      simp_rw [hsum_congr]
      have hsum_split : (∑ s : Fin (k + 2),
          if s = ⟨t.val, ht2⟩ then ∑ j, (P.A i j : ℚ) * z t.val j
          else if s = ⟨t.val + 1, htp1⟩ then ∑ j, (P.B i j : ℚ) * z (t.val + 1) j else 0) =
          (∑ s : Fin (k + 2), if s = ⟨t.val, ht2⟩ then ∑ j, (P.A i j : ℚ) * z t.val j else 0) +
          (∑ s : Fin (k + 2), if s = ⟨t.val + 1, htp1⟩ then ∑ j, (P.B i j : ℚ) * z (t.val + 1) j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases h1 : s = ⟨t.val, ht2⟩
        · subst h1
          have hne : (⟨t.val, ht2⟩ : Fin (k + 2)) ≠ ⟨t.val + 1, htp1⟩ := by simp [Fin.ext_iff]
          simp [hne]
        · by_cases h2 : s = ⟨t.val + 1, htp1⟩ <;> simp [h1, h2]
      have hite1 : (∑ s : Fin (k + 2), if s = ⟨t.val, ht2⟩ then
          ∑ j, (P.A i j : ℚ) * z t.val j else 0) = ∑ j, (P.A i j : ℚ) * z t.val j := by
        rw [Finset.sum_ite_eq' Finset.univ (⟨t.val, ht2⟩ : Fin (k + 2)), if_pos (Finset.mem_univ _)]
      have hite2 : (∑ s : Fin (k + 2), if s = ⟨t.val + 1, htp1⟩ then
          ∑ j, (P.B i j : ℚ) * z (t.val + 1) j else 0) = ∑ j, (P.B i j : ℚ) * z (t.val + 1) j := by
        rw [Finset.sum_ite_eq' Finset.univ (⟨t.val + 1, htp1⟩ : Fin (k + 2)), if_pos (Finset.mem_univ _)]
      rw [hsum_split, hite1, hite2]
    rw [hsum]
    simpa [A, B, c, chainLPc, finProdFinEquiv.symm_apply_apply, SLC.Transfer.ratRows,
      SLC.Chain.row_apply, SLC.IntegerHull.ratA, SLC.IntegerHull.ratB, SLC.IntegerHull.ratC] using hzi

theorem chainLP_depth_iff {n r : ℕ} (P : Rows n r) {k : ℕ} (hk : 1 ≤ k) :
    (¬ ∃ x : Fin ((k + 2) * n) → ℚ,
      ∀ row : Fin ((k + 1) * r),
        (chainLPc true P k row : ℚ) ≤ ∑ col, (chainLPA true P k row col : ℚ) * x col) ↔
    SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) k := by
  let A := SLC.Transfer.ratRows (SLC.IntegerHull.ratA P)
  let B := SLC.Transfer.ratRows (SLC.IntegerHull.ratB P)
  let c := SLC.IntegerHull.ratC P
  have hEdge : SLC.Chain.Edge A B c = SLC.Separations.Over ℚ P :=
    SLC.IntegerHull.relation_eq_over P
  change _ ↔ ∃ a b, Chain.Rank (K := ℚ) (SLC.Separations.Over ℚ P) k a b
  rw [← hEdge, SLC.Dual.rank_iff A B c hk,
    show (∃ u, SLC.Dual.RankCert A B c k u) ↔
      ∃ u, SLC.Dual.Kernel (fun i => A i + B i) B k u ∧
        0 < ∑ t ∈ Finset.range (k + 1), ∑ i, u t i * (if t = 0 then c i else 0) by
      simp [SLC.Dual.RankCert, mul_ite, Finset.sum_ite_irrel],
    ← SLC.Dual.block_alternative (fun i => A i + B i) B (fun t i => if t = 0 then c i else 0) k]
  · apply not_congr
    constructor
    · rintro ⟨x, hx⟩
      refine ⟨fun t j => if ht : t < k + 2 then x (finProdFinEquiv (⟨t, ht⟩, j)) else 0, ?_⟩
      intro t ht i
      have ht1 : t < k + 1 := Nat.lt_succ_of_le ht
      have ht2 : t < k + 2 := by omega
      have htp1 : t + 1 < k + 2 := by omega
      have hrow := hx (finProdFinEquiv (⟨t, ht1⟩, i))
      have hsum : (∑ col : Fin ((k + 2) * n), (chainLPA true P k (finProdFinEquiv (⟨t, ht1⟩, i)) col : ℚ) * x col) =
          (∑ j : Fin n, ((P.A i j : ℚ) + (P.B i j : ℚ)) * x (finProdFinEquiv (⟨t, ht2⟩, j))) +
          (∑ j : Fin n, (P.B i j : ℚ) * x (finProdFinEquiv (⟨t + 1, htp1⟩, j))) := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        have hsplit : ∀ s : Fin (k + 2),
            (∑ j : Fin n, (chainLPA true P k (finProdFinEquiv (⟨t, ht1⟩, i)) (finProdFinEquiv (s, j)) : ℚ) *
              x (finProdFinEquiv (s, j))) =
            if s = ⟨t, ht2⟩ then ∑ j : Fin n, ((P.A i j : ℚ) + (P.B i j : ℚ)) * x (finProdFinEquiv (⟨t, ht2⟩, j))
            else if s = ⟨t + 1, htp1⟩ then ∑ j : Fin n, (P.B i j : ℚ) * x (finProdFinEquiv (⟨t + 1, htp1⟩, j))
            else 0 := by
          intro s
          by_cases hs1 : s = ⟨t, ht2⟩
          · subst hs1; simp [chainLPA, finProdFinEquiv.symm_apply_apply]
          · have hs1' : s.val ≠ t := fun he => hs1 (Fin.ext he)
            by_cases hs2 : s = ⟨t + 1, htp1⟩
            · subst hs2; simp [chainLPA, finProdFinEquiv.symm_apply_apply, (by omega : t + 1 ≠ t)]
            · have hs2' : s.val ≠ t + 1 := fun he => hs2 (Fin.ext he)
              simp [chainLPA, finProdFinEquiv.symm_apply_apply, hs1, hs2, hs1', hs2']
        simp_rw [hsplit]
        have hsum_split : (∑ s : Fin (k + 2),
            if s = ⟨t, ht2⟩ then ∑ j, ((P.A i j : ℚ) + (P.B i j : ℚ)) * x (finProdFinEquiv (⟨t, ht2⟩, j))
            else if s = ⟨t + 1, htp1⟩ then ∑ j, (P.B i j : ℚ) * x (finProdFinEquiv (⟨t + 1, htp1⟩, j)) else 0) =
            (∑ s : Fin (k + 2), if s = ⟨t, ht2⟩ then
              ∑ j, ((P.A i j : ℚ) + (P.B i j : ℚ)) * x (finProdFinEquiv (⟨t, ht2⟩, j)) else 0) +
            (∑ s : Fin (k + 2), if s = ⟨t + 1, htp1⟩ then
              ∑ j, (P.B i j : ℚ) * x (finProdFinEquiv (⟨t + 1, htp1⟩, j)) else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases h1 : s = ⟨t, ht2⟩
          · subst h1
            have hne : (⟨t, ht2⟩ : Fin (k + 2)) ≠ ⟨t + 1, htp1⟩ := by simp [Fin.ext_iff]
            simp [hne]
          · by_cases h2 : s = ⟨t + 1, htp1⟩ <;> simp [h1, h2]
        have hite1 : (∑ s : Fin (k + 2), if s = ⟨t, ht2⟩ then
            ∑ j, ((P.A i j : ℚ) + (P.B i j : ℚ)) * x (finProdFinEquiv (⟨t, ht2⟩, j)) else 0) =
            ∑ j, ((P.A i j : ℚ) + (P.B i j : ℚ)) * x (finProdFinEquiv (⟨t, ht2⟩, j)) := by
          rw [Finset.sum_ite_eq' Finset.univ (⟨t, ht2⟩ : Fin (k + 2)), if_pos (Finset.mem_univ _)]
        have hite2 : (∑ s : Fin (k + 2), if s = ⟨t + 1, htp1⟩ then
            ∑ j, (P.B i j : ℚ) * x (finProdFinEquiv (⟨t + 1, htp1⟩, j)) else 0) =
            ∑ j, (P.B i j : ℚ) * x (finProdFinEquiv (⟨t + 1, htp1⟩, j)) := by
          rw [Finset.sum_ite_eq' Finset.univ (⟨t + 1, htp1⟩ : Fin (k + 2)), if_pos (Finset.mem_univ _)]
        rw [hsum_split, hite1, hite2]
      rw [hsum] at hrow
      by_cases ht0 : t = 0
      · subst ht0
        simpa [A, B, c, chainLPc, finProdFinEquiv.symm_apply_apply, SLC.Transfer.ratRows,
          SLC.Chain.row_apply, SLC.IntegerHull.ratA, SLC.IntegerHull.ratB, SLC.IntegerHull.ratC,
          ht, ht2, htp1, add_mul, Finset.sum_add_distrib] using hrow
      · simpa [A, B, c, chainLPc, finProdFinEquiv.symm_apply_apply, SLC.Transfer.ratRows,
          SLC.Chain.row_apply, SLC.IntegerHull.ratA, SLC.IntegerHull.ratB, SLC.IntegerHull.ratC,
          ht, ht2, htp1, add_mul, Finset.sum_add_distrib, ht0] using hrow
    · rintro ⟨z, hz⟩
      refine ⟨fun col => let sj := finProdFinEquiv.symm col; z sj.1.val sj.2, fun row => ?_⟩
      rcases hti : finProdFinEquiv.symm row with ⟨t, i⟩
      have hrow : row = finProdFinEquiv (t, i) := by rw [← hti, finProdFinEquiv.apply_symm_apply]
      rw [hrow]
      have hzi := hz t.val (Nat.le_of_lt_succ t.isLt) i
      have ht2 : t.val < k + 2 := by omega
      have htp1 : t.val + 1 < k + 2 := by omega
      have hsum : (∑ col : Fin ((k + 2) * n), (chainLPA true P k (finProdFinEquiv (t, i)) col : ℚ) *
          (let sj := finProdFinEquiv.symm col; z sj.1.val sj.2)) =
          (∑ j : Fin n, ((P.A i j : ℚ) + (P.B i j : ℚ)) * z t.val j) +
          (∑ j : Fin n, (P.B i j : ℚ) * z (t.val + 1) j) := by
        rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
        have hsplit : ∀ s : Fin (k + 2),
            (∑ j : Fin n, (chainLPA true P k (finProdFinEquiv (t, i)) (finProdFinEquiv (s, j)) : ℚ) *
              (let sj := finProdFinEquiv.symm (finProdFinEquiv (s, j)); z sj.1.val sj.2)) =
            if s = ⟨t.val, ht2⟩ then ∑ j : Fin n, ((P.A i j : ℚ) + (P.B i j : ℚ)) * z t.val j
            else if s = ⟨t.val + 1, htp1⟩ then ∑ j : Fin n, (P.B i j : ℚ) * z (t.val + 1) j
            else 0 := by
          intro s
          simp only [finProdFinEquiv.symm_apply_apply]
          by_cases hs1 : s = ⟨t.val, ht2⟩
          · subst hs1; simp [chainLPA, finProdFinEquiv.symm_apply_apply]
          · have hs1' : s.val ≠ t.val := fun he => hs1 (Fin.ext he)
            by_cases hs2 : s = ⟨t.val + 1, htp1⟩
            · subst hs2; simp [chainLPA, finProdFinEquiv.symm_apply_apply, (by omega : t.val + 1 ≠ t.val)]
            · have hs2' : s.val ≠ t.val + 1 := fun he => hs2 (Fin.ext he)
              simp [chainLPA, finProdFinEquiv.symm_apply_apply, hs1, hs2, hs1', hs2']
        simp_rw [hsplit]
        have hsum_split : (∑ s : Fin (k + 2),
            if s = ⟨t.val, ht2⟩ then ∑ j, ((P.A i j : ℚ) + (P.B i j : ℚ)) * z t.val j
            else if s = ⟨t.val + 1, htp1⟩ then ∑ j, (P.B i j : ℚ) * z (t.val + 1) j else 0) =
            (∑ s : Fin (k + 2), if s = ⟨t.val, ht2⟩ then
              ∑ j, ((P.A i j : ℚ) + (P.B i j : ℚ)) * z t.val j else 0) +
            (∑ s : Fin (k + 2), if s = ⟨t.val + 1, htp1⟩ then
              ∑ j, (P.B i j : ℚ) * z (t.val + 1) j else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases h1 : s = ⟨t.val, ht2⟩
          · subst h1
            have hne : (⟨t.val, ht2⟩ : Fin (k + 2)) ≠ ⟨t.val + 1, htp1⟩ := by simp [Fin.ext_iff]
            simp [hne]
          · by_cases h2 : s = ⟨t.val + 1, htp1⟩ <;> simp [h1, h2]
        have hite1 : (∑ s : Fin (k + 2), if s = ⟨t.val, ht2⟩ then
            ∑ j, ((P.A i j : ℚ) + (P.B i j : ℚ)) * z t.val j else 0) =
            ∑ j, ((P.A i j : ℚ) + (P.B i j : ℚ)) * z t.val j := by
          rw [Finset.sum_ite_eq' Finset.univ (⟨t.val, ht2⟩ : Fin (k + 2)), if_pos (Finset.mem_univ _)]
        have hite2 : (∑ s : Fin (k + 2), if s = ⟨t.val + 1, htp1⟩ then
            ∑ j, (P.B i j : ℚ) * z (t.val + 1) j else 0) =
            ∑ j, (P.B i j : ℚ) * z (t.val + 1) j := by
          rw [Finset.sum_ite_eq' Finset.univ (⟨t.val + 1, htp1⟩ : Fin (k + 2)), if_pos (Finset.mem_univ _)]
        rw [hsum_split, hite1, hite2]
      rw [hsum]
      by_cases ht0 : t.val = 0
      · simpa [A, B, c, chainLPc, finProdFinEquiv.symm_apply_apply, SLC.Transfer.ratRows,
          SLC.Chain.row_apply, SLC.IntegerHull.ratA, SLC.IntegerHull.ratB, SLC.IntegerHull.ratC,
          ht0, add_mul, Finset.sum_add_distrib] using hzi
      · simpa [A, B, c, chainLPc, finProdFinEquiv.symm_apply_apply, SLC.Transfer.ratRows,
          SLC.Chain.row_apply, SLC.IntegerHull.ratA, SLC.IntegerHull.ratB, SLC.IntegerHull.ratC,
          ht0, add_mul, Finset.sum_add_distrib] using hzi

private lemma chainLP_depth_zero_iff {n r : ℕ} (P : Rows n r) :
    (¬ ∃ x : Fin ((0 + 2) * n) → ℚ,
      ∀ row : Fin ((0 + 1) * r),
        (chainLPc false P 0 row : ℚ) ≤ ∑ col, (chainLPA false P 0 row col : ℚ) * x col) ↔
    SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) 0 := by
  rw [chainLP_time_iff P 0]
  constructor
  · intro hall
    refine ⟨fun _ => 0, fun _ => 0, fun x y hxy => ?_⟩
    have hpath : PathFrom (SLC.Separations.Over ℚ P) x 1 := by
      refine ⟨fun i => if i = 0 then x else y, rfl, fun t ht => ?_⟩
      have ht0 : t = 0 := by omega
      subst ht0; exact hxy
    exact absurd (hall x 1 hpath) (by decide)
  · rintro ⟨a, b, rk⟩ x l ⟨seq, h0, hstep⟩
    by_contra hgt
    have hpos : 0 < l := by omega
    obtain ⟨i, hi, _⟩ := rk (seq 0) (seq 1) (hstep 0 hpos)
    exact (Nat.not_lt_zero _ hi).elim

def fieldThreshStep (s : Word) : Word :=
  let x := fst s
  let uK := sndWord s
  if !(isValidThresholdInputWord x).isEmpty then
    if !(natLtWord (unaryToEncodeNatWord uK) (sndWord x)).isEmpty then
      pair x (true :: uK)
    else s
  else s

private theorem polyTime_fieldThreshStep (kit : PolyTimeKit) : TMPolyTime fieldThreshStep := by
  have hx := kit.fst
  have huK := kit.snd
  have hval := polyTime_isValidThresholdInput kit hx
  have hlt := polyTime_natLt kit (polyTime_unaryToEncodeNat kit huK) (kit.comp kit.snd hx)
  refine tmpoly_congr (fun s => ?_)
    (kit.ite hval (kit.ite hlt (kit.pair_fun hx (kit.comp (kit.cons true) huK)) kit.id) kit.id)
  unfold fieldThreshStep
  simp only [not_isEmpty_ite_bool]

private lemma fieldThreshStep_iter_invalid (x : Word) (hx : (isValidThresholdInputWord x).isEmpty = true) :
    ∀ t, (fieldThreshStep^[t]) (pair x []) = pair x [] := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold fieldThreshStep
    dsimp only
    rw [fst_pair, hx, Bool.not_true, if_neg (by simp)]

private lemma fieldThreshStep_iter_valid {n r : ℕ} (P : Rows n r) (k : ℕ) :
    let x := Thresholds.encodeThresholdInput (⟨n, r, P⟩, k)
    ∀ t, (fieldThreshStep^[t]) (pair x []) = pair x (unary (min t k)) := by
  intro x t
  have hval : (!(isValidThresholdInputWord x).isEmpty) = true :=
    (isValidThresholdInputWord_iff x).mpr ⟨n, r, P, k, rfl⟩
  have hsnd : sndWord x = encodeNat k := by simp [x, Thresholds.encodeThresholdInput]
  induction t with
  | zero => simp [unary]
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold fieldThreshStep
    dsimp only
    rw [fst_pair, sndWord_pair, hval, if_pos rfl, hsnd, unaryToEncodeNatWord_unary, natLtWord_encodeNat]
    by_cases htk : t < k
    · have hlt : decide (min t k < k) = true := by rw [Nat.min_eq_left htk.le]; simp [htk]
      rw [hlt, not_isEmpty_boolWord, if_pos rfl]
      have hmin : min (t + 1) k = min t k + 1 := by omega
      rw [hmin]; rfl
    · have hlt : decide (min t k < k) = false := by rw [Nat.min_eq_right (by omega)]; simp
      rw [hlt, not_isEmpty_boolWord, if_neg (by decide)]
      have hmin : min (t + 1) k = min t k := by omega
      rw [hmin]

private noncomputable def fieldThreshSpacePoly : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 4

private lemma fieldThreshStep_len_le :
    ∀ x i, i ≤ 2 ^ x.length →
      ((fieldThreshStep^[i]) (pair x [])).length ≤ 2 ^ fieldThreshSpacePoly.eval x.length := by
  intro x i hi
  by_cases hv : (!(isValidThresholdInputWord x).isEmpty) = true
  · obtain ⟨n, r, P, k, rfl⟩ := (isValidThresholdInputWord_iff x).mp hv
    rw [fieldThreshStep_iter_valid P k i, length_pair, length_unary]
    have hmin : min i k ≤ 2 ^ (Thresholds.encodeThresholdInput (⟨n, r, P⟩, k)).length :=
      (Nat.min_le_left i k).trans hi
    have hle1 : (Thresholds.encodeThresholdInput (⟨n, r, P⟩, k)).length <
        2 ^ (Thresholds.encodeThresholdInput (⟨n, r, P⟩, k)).length :=
      Nat.lt_two_pow_self
    set L := (Thresholds.encodeThresholdInput (⟨n, r, P⟩, k)).length
    have hev : fieldThreshSpacePoly.eval L = 4 * L + 4 := by
      simp [fieldThreshSpacePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
    rw [hev]
    have h2L : 2 * L + 2 + 2 ^ L ≤ 4 * 2 ^ L := by
      have : 1 ≤ 2 ^ L := Nat.one_le_two_pow
      omega
    have hpow : 4 * 2 ^ L ≤ 2 ^ (4 * L + 4) := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · have hve : (isValidThresholdInputWord x).isEmpty = true := by
      cases h0 : (isValidThresholdInputWord x).isEmpty <;> simp_all
    rw [fieldThreshStep_iter_invalid x hve i, length_pair, List.length_nil]
    have h1 : x.length < 2 ^ x.length := Nat.lt_two_pow_self
    have hev : fieldThreshSpacePoly.eval x.length = 4 * x.length + 4 := by
      simp [fieldThreshSpacePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
    rw [hev]
    have h2L : 2 * x.length + 2 + 0 ≤ 4 * 2 ^ x.length := by
      have : 1 ≤ 2 ^ x.length := Nat.one_le_two_pow
      omega
    have hpow : 4 * 2 ^ x.length ≤ 2 ^ (4 * x.length + 4) := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega

def fieldThreshFinalWord (mode : Fin 3) (s : Word) : Word :=
  let x := fst s
  let uK := sndWord s
  if !(isValidThresholdInputWord x).isEmpty then
    match mode with
    | ⟨0, _⟩ => boolWord (ratLPFeasibleWord (buildChainLPWord false (fst x) uK)).isEmpty
    | ⟨1, _⟩ =>
      if uK.isEmpty then []
      else boolWord (ratLPFeasibleWord (buildChainLPWord true (fst x) uK)).isEmpty
    | ⟨2, _⟩ =>
      if uK.isEmpty then
        boolWord (ratLPFeasibleWord (buildChainLPWord false (fst x) [])).isEmpty
      else
        boolWord (ratLPFeasibleWord (buildChainLPWord true (fst x) uK)).isEmpty
  else []

private theorem polyTime_fieldThreshFinal (kit : PolyTimeKit) (mode : Fin 3) :
    TMPolyTime (fieldThreshFinalWord mode) := by
  have hx := kit.fst
  have huK := kit.snd
  have hval := polyTime_isValidThresholdInput kit hx
  let isEmp : (Word → Word) → Word → Word := fun f s => if (f s).isEmpty then [true] else []
  have hIsEmp : ∀ {f : Word → Word}, TMPolyTime f → TMPolyTime (isEmp f) := fun hf => by
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty hf) (kit.const [true]) (kit.const []))
    simp only [isEmp, not_isEmpty_ite_bool]
  have hF0 := hIsEmp (kit.comp (polyTime_ratLPFeasibleWord kit) (polyTime_buildChainLP kit false (kit.comp kit.fst hx) huK))
  have hFT := hIsEmp (kit.comp (polyTime_ratLPFeasibleWord kit) (polyTime_buildChainLP kit true (kit.comp kit.fst hx) huK))
  have hF0_nil := hIsEmp (kit.comp (polyTime_ratLPFeasibleWord kit) (polyTime_buildChainLP kit false (kit.comp kit.fst hx) (kit.const [])))
  rcases mode with ⟨mv, hmv⟩
  rcases mv with _ | _ | _ | mv
  · refine tmpoly_congr (fun s => ?_) (kit.ite hval hF0 (kit.const []))
    unfold fieldThreshFinalWord; simp only [isEmp, not_isEmpty_ite_bool, boolWord]
  · refine tmpoly_congr (fun s => ?_)
      (kit.ite hval (kit.ite (kit.comp kit.isEmpty huK) (kit.const []) hFT) (kit.const []))
    unfold fieldThreshFinalWord; simp only [isEmp, not_isEmpty_ite_bool, boolWord]
  · refine tmpoly_congr (fun s => ?_)
      (kit.ite hval (kit.ite (kit.comp kit.isEmpty huK) hF0_nil hFT) (kit.const []))
    unfold fieldThreshFinalWord; simp only [isEmp, not_isEmpty_ite_bool, boolWord]
  · omega

private lemma fieldThresh_loop_eq (mode : Fin 3) (x : Word) :
    (!(fieldThreshFinalWord mode ((fieldThreshStep^[2 ^ x.length]) (pair x []))).isEmpty) = true ↔
      ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
        x = Thresholds.encodeThresholdInput (⟨n, r, P⟩, k) ∧
        match mode with
        | ⟨0, _⟩ => ∀ z l, PathFrom (SLC.Separations.Over ℚ P) z l → l ≤ k
        | ⟨1, _⟩ => 1 ≤ k ∧ SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) k
        | ⟨2, _⟩ => SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) k := by
  by_cases hv : (!(isValidThresholdInputWord x).isEmpty) = true
  · obtain ⟨n, r, P, k, rfl⟩ := (isValidThresholdInputWord_iff x).mp hv
    have hk_lt : k < 2 ^ (Thresholds.encodeThresholdInput (⟨n, r, P⟩, k)).length :=
      (Thresholds.encodeThresholdInput_converse_bounds P k).1
    rw [fieldThreshStep_iter_valid P k _, Nat.min_eq_right hk_lt.le]
    have hfst : fst (Thresholds.encodeThresholdInput (⟨n, r, P⟩, k)) = encodePackedRows ⟨n, r, P⟩ :=
      fst_pair _ _
    rcases mode with ⟨mv, hmv⟩
    rcases mv with _ | _ | _ | mv
    · unfold fieldThreshFinalWord
      simp only [fst_pair, sndWord_pair, hv, ↓reduceIte, hfst]
      rw [buildChainLPWord_encode false P k, not_isEmpty_boolWord]
      constructor
      · intro hem
        refine ⟨n, r, P, k, rfl, ?_⟩
        rw [← chainLP_time_iff P k]
        intro hsat
        have h1 := (ratLPFeasibleWord_iff (chainLPA false P k) (chainLPc false P k)).mpr hsat
        rw [hem] at h1; exact Bool.false_ne_true h1
      · rintro ⟨n', r', P', k', heq, hall⟩
        have hidx := Thresholds.encodeThresholdInput_injective heq
        obtain ⟨h1, h2⟩ := Prod.mk.inj hidx
        cases h1; cases h2
        rw [← chainLP_time_iff P k] at hall
        cases h0 : (ratLPFeasibleWord (encodeLP (chainLPA false P k) (chainLPc false P k))).isEmpty
        · have h1 : (!(ratLPFeasibleWord (encodeLP (chainLPA false P k) (chainLPc false P k))).isEmpty) = true := by
            simp [h0]
          exact absurd ((ratLPFeasibleWord_iff _ _).mp h1) hall
        · rfl
    · unfold fieldThreshFinalWord
      simp only [fst_pair, sndWord_pair, hv, ↓reduceIte, hfst]
      by_cases hk0 : k = 0
      · subst hk0
        simp only [unary, List.replicate_zero, List.isEmpty_nil, ↓reduceIte, List.isEmpty_cons,
          Bool.not_true, Bool.false_eq_true, false_iff]
        rintro ⟨n', r', P', k', heq, hk1, _⟩
        have hidx := Thresholds.encodeThresholdInput_injective heq
        obtain ⟨_, h2⟩ := Prod.mk.inj hidx
        omega
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hne : (unary k).isEmpty = false := by
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0; rfl
        rw [if_neg (by simp [hne]), buildChainLPWord_encode true P k, not_isEmpty_boolWord]
        constructor
        · intro hem
          refine ⟨n, r, P, k, rfl, hk1, ?_⟩
          rw [← chainLP_depth_iff P hk1]
          intro hsat
          have h1 := (ratLPFeasibleWord_iff (chainLPA true P k) (chainLPc true P k)).mpr hsat
          rw [hem] at h1; exact Bool.false_ne_true h1
        · rintro ⟨n', r', P', k', heq, _, hdep⟩
          have hidx := Thresholds.encodeThresholdInput_injective heq
          obtain ⟨h1, h2⟩ := Prod.mk.inj hidx
          cases h1; cases h2
          rw [← chainLP_depth_iff P hk1] at hdep
          cases h0 : (ratLPFeasibleWord (encodeLP (chainLPA true P k) (chainLPc true P k))).isEmpty
          · have h1 : (!(ratLPFeasibleWord (encodeLP (chainLPA true P k) (chainLPc true P k))).isEmpty) = true := by
              simp [h0]
            exact absurd ((ratLPFeasibleWord_iff _ _).mp h1) hdep
          · rfl
    · unfold fieldThreshFinalWord
      simp only [fst_pair, sndWord_pair, hv, ↓reduceIte, hfst]
      by_cases hk0 : k = 0
      · subst hk0
        have hem : (unary 0).isEmpty = true := rfl
        rw [if_pos hem, show ([] : Word) = unary 0 from rfl,
          buildChainLPWord_encode false P 0, not_isEmpty_boolWord]
        constructor
        · intro hem0
          refine ⟨n, r, P, 0, rfl, ?_⟩
          rw [← chainLP_depth_zero_iff P]
          intro hsat
          have h1 := (ratLPFeasibleWord_iff (chainLPA false P 0) (chainLPc false P 0)).mpr hsat
          rw [hem0] at h1; exact Bool.false_ne_true h1
        · rintro ⟨n', r', P', k', heq, hdep⟩
          have hidx := Thresholds.encodeThresholdInput_injective heq
          obtain ⟨h1, h2⟩ := Prod.mk.inj hidx
          cases h1; cases h2
          rw [← chainLP_depth_zero_iff P] at hdep
          cases h0 : (ratLPFeasibleWord (encodeLP (chainLPA false P 0) (chainLPc false P 0))).isEmpty
          · have h1 : (!(ratLPFeasibleWord (encodeLP (chainLPA false P 0) (chainLPc false P 0))).isEmpty) = true := by
              simp [h0]
            exact absurd ((ratLPFeasibleWord_iff _ _).mp h1) hdep
          · rfl
      · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
        have hne : (unary k).isEmpty = false := by
          obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0; rfl
        rw [if_neg (by simp [hne]), buildChainLPWord_encode true P k, not_isEmpty_boolWord]
        constructor
        · intro hem
          refine ⟨n, r, P, k, rfl, ?_⟩
          rw [← chainLP_depth_iff P hk1]
          intro hsat
          have h1 := (ratLPFeasibleWord_iff (chainLPA true P k) (chainLPc true P k)).mpr hsat
          rw [hem] at h1; exact Bool.false_ne_true h1
        · rintro ⟨n', r', P', k', heq, hdep⟩
          have hidx := Thresholds.encodeThresholdInput_injective heq
          obtain ⟨h1, h2⟩ := Prod.mk.inj hidx
          cases h1; cases h2
          rw [← chainLP_depth_iff P hk1] at hdep
          cases h0 : (ratLPFeasibleWord (encodeLP (chainLPA true P k) (chainLPc true P k))).isEmpty
          · have h1 : (!(ratLPFeasibleWord (encodeLP (chainLPA true P k) (chainLPc true P k))).isEmpty) = true := by
              simp [h0]
            exact absurd ((ratLPFeasibleWord_iff _ _).mp h1) hdep
          · rfl
    · omega
  · have hve : (isValidThresholdInputWord x).isEmpty = true := by
      cases h0 : (isValidThresholdInputWord x).isEmpty <;> simp_all
    rw [fieldThreshStep_iter_invalid x hve _]
    unfold fieldThreshFinalWord
    simp only [fst_pair, hve, Bool.not_true, ↓reduceIte, List.isEmpty_nil, Bool.not_true,
      Bool.false_eq_true, false_iff]
    rintro ⟨n, r, P, k, rfl, _⟩
    exact hv ((isValidThresholdInputWord_iff _).mpr ⟨n, r, P, k, rfl⟩)

private lemma fieldThresh_inEXPTIME (mode : Fin 3) :
    InEXPTIME Turing.turingCostModel fun x =>
      ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
        x = Thresholds.encodeThresholdInput (⟨n, r, P⟩, k) ∧
        match mode with
        | ⟨0, _⟩ => ∀ z l, PathFrom (SLC.Separations.Over ℚ P) z l → l ≤ k
        | ⟨1, _⟩ => 1 ≤ k ∧ SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) k
        | ⟨2, _⟩ => SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) k := by
  have heq : (fun x => (!(fieldThreshFinalWord mode ((fieldThreshStep^[2 ^ x.length]) (pair x []))).isEmpty) = true) =
      fun x => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
        x = Thresholds.encodeThresholdInput (⟨n, r, P⟩, k) ∧
        match mode with
        | ⟨0, _⟩ => ∀ z l, PathFrom (SLC.Separations.Over ℚ P) z l → l ≤ k
        | ⟨1, _⟩ => 1 ≤ k ∧ SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) k
        | ⟨2, _⟩ => SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) k :=
    funext fun x => propext (fieldThresh_loop_eq mode x)
  rw [← heq]
  convert inEXPTIME_of_expBinaryLoop_then
    (init := fun x => pair x []) (step := fieldThreshStep)
    (finalEval := fieldThreshFinalWord mode) (expBits := fun x => x.length)
    (q_space := fieldThreshSpacePoly)
    (RegDSL.regDSL_kit.pair_fun RegDSL.regDSL_kit.id (RegDSL.regDSL_kit.const []))
    (polyTime_fieldThreshStep RegDSL.regDSL_kit)
    RegDSL.regDSL_kit.unaryLen
    (polyTime_fieldThreshFinal RegDSL.regDSL_kit mode)
    fieldThreshStep_len_le
  cases fieldThreshFinalWord mode ((fieldThreshStep^[2 ^ _]) (pair _ [])) <;> rfl

theorem fieldRuntimeThresholdRatLang_inEXPTIME :
    InEXPTIME Turing.turingCostModel Thresholds.fieldRuntimeThresholdRatLang := by
  have heq : Thresholds.fieldRuntimeThresholdRatLang = fun x =>
      ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
        x = Thresholds.encodeThresholdInput (⟨n, r, P⟩, k) ∧
        ∀ z l, PathFrom (SLC.Separations.Over ℚ P) z l → l ≤ k := by
    funext x; apply propext
    constructor
    · rintro ⟨n, r, P, k, hdec, hall⟩
      exact ⟨n, r, P, k, (Thresholds.decodeThresholdInput_eq_some_iff x (⟨n, r, P⟩, k)).mp hdec, hall⟩
    · rintro ⟨n, r, P, k, rfl, hall⟩
      exact ⟨n, r, P, k, Thresholds.decodeThresholdInput_encodeThresholdInput _, hall⟩
  rw [heq]
  exact fieldThresh_inEXPTIME ⟨0, by decide⟩

theorem fieldRuntimeThresholdRealLang_inEXPTIME :
    InEXPTIME Turing.turingCostModel Thresholds.fieldRuntimeThresholdRealLang := by
  rw [← Thresholds.fieldRuntimeThresholdRatLang_eq_real]
  exact fieldRuntimeThresholdRatLang_inEXPTIME

theorem ratTimeLeLang_inEXPTIME :
    InEXPTIME Turing.turingCostModel SLC.Master.ratTimeLeLang := by
  have heq : SLC.Master.ratTimeLeLang = Thresholds.fieldRuntimeThresholdRatLang := rfl
  rw [heq]
  exact fieldRuntimeThresholdRatLang_inEXPTIME

theorem realTimeLeLang_inEXPTIME :
    InEXPTIME Turing.turingCostModel SLC.Master.realTimeLeLang := by
  rw [← SLC.Master.ratTimeLeLang_eq_real]
  exact ratTimeLeLang_inEXPTIME

theorem fieldDepthThresholdRatLang_inEXPTIME :
    InEXPTIME Turing.turingCostModel Thresholds.fieldDepthThresholdRatLang := by
  have heq : Thresholds.fieldDepthThresholdRatLang = fun x =>
      ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
        x = Thresholds.encodeThresholdInput (⟨n, r, P⟩, k) ∧
        SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) k := by
    funext x; apply propext
    constructor
    · rintro ⟨n, r, P, k, hdec, hdep⟩
      exact ⟨n, r, P, k, (Thresholds.decodeThresholdInput_eq_some_iff x (⟨n, r, P⟩, k)).mp hdec, hdep⟩
    · rintro ⟨n, r, P, k, rfl, hdep⟩
      exact ⟨n, r, P, k, Thresholds.decodeThresholdInput_encodeThresholdInput _, hdep⟩
  rw [heq]
  exact fieldThresh_inEXPTIME ⟨2, by decide⟩

theorem fieldDepthThresholdRealLang_inEXPTIME :
    InEXPTIME Turing.turingCostModel Thresholds.fieldDepthThresholdRealLang := by
  rw [← Thresholds.fieldDepthThresholdRatLang_eq_real]
  exact fieldDepthThresholdRatLang_inEXPTIME

theorem ratDepthLeLang_inEXPTIME :
    InEXPTIME Turing.turingCostModel SLC.Master.ratDepthLeLang := by
  have heq : SLC.Master.ratDepthLeLang = fun x =>
      ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
        x = Thresholds.encodeThresholdInput (⟨n, r, P⟩, k) ∧
        1 ≤ k ∧ SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) k := by
    funext x; apply propext
    constructor
    · rintro ⟨n, r, P, k, hdec, hk, hdep⟩
      exact ⟨n, r, P, k, (SLC.Master.decodeRowsThreshold_eq_some_iff x (⟨n, r, P⟩, k)).mp hdec, hk, hdep⟩
    · rintro ⟨n, r, P, k, rfl, hk, hdep⟩
      exact ⟨n, r, P, k, SLC.Master.decodeRowsThreshold_encodeRowsThreshold _, hk, hdep⟩
  rw [heq]
  exact fieldThresh_inEXPTIME ⟨1, by decide⟩

theorem realDepthLeLang_inEXPTIME :
    InEXPTIME Turing.turingCostModel SLC.Master.realDepthLeLang := by
  rw [← SLC.Master.ratDepthLeLang_eq_real]
  exact ratDepthLeLang_inEXPTIME

end FieldEXPTIME

end SLC.Unconditional.VerifiersA
