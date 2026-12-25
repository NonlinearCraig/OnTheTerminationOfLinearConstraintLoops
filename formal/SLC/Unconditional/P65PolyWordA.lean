import SLC.Unconditional.VerifiersPSPACEFinal5d

/-! # Unconditional `PSPACE` Theorem 65: Poly-Word Quantifiers, Word-Savitch & `Prop68Cert` Word Codec (`P65PolyWordA`) -/

noncomputable section

namespace SLC.Unconditional.P65

open Matrix Polynomial Finset
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Unconditional VerifiersB Arith
open SLC.Concise.BranchingComplete (matrixWidthPoly boxWidthPoly periodBitsPoly)

/-! ## Section 1: Universal Polynomial-Length `Word` Quantifier & Word-Savitch -/

section PolyWordQuantifiers

private def natListToWordStep (s : Word) : Word :=
  let out := fst s
  let rem := sndWord s
  if rem.isEmpty then s
  else pair ((if fst rem == [false] then false else true) :: out) (sndWord rem)

private def natListToWord (wk wRem : Word) : Word :=
  (fst ((natListToWordStep^[wk.length]) (pair [] wRem))).reverse

private lemma polyTime_natListToWordStep (kit : PolyTimeKit) :
    TMPolyTime natListToWordStep := by
  have hbit : TMPolyTime (fun s =>
      if !(if fst (sndWord s) == [false] then [true] else []).isEmpty
      then false :: fst s else true :: fst s) :=
    kit.ite (kit.wordEq (kit.comp kit.fst kit.snd) (kit.const [false]))
      (kit.comp (kit.cons false) kit.fst)
      (kit.comp (kit.cons true) kit.fst)
  have hnext := kit.pair_fun hbit (kit.comp kit.snd kit.snd)
  refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty kit.snd) kit.id hnext)
  unfold natListToWordStep
  dsimp only
  cases (sndWord s).isEmpty <;> cases (fst (sndWord s) == [false]) <;> rfl

private lemma natListToWordStep_iter_len (w0 : Word) (i : ℕ) :
    (fst ((natListToWordStep^[i]) (pair [] w0))).length ≤ i ∧
      (sndWord ((natListToWordStep^[i]) (pair [] w0))).length ≤ w0.length ∧
      ∃ a b, (natListToWordStep^[i]) (pair [] w0) = pair a b := by
  induction i with
  | zero =>
    exact ⟨by simp only [Function.iterate_zero, id_eq, fst_pair, List.length_nil, le_refl],
      by simp only [Function.iterate_zero, id_eq, sndWord_pair, le_refl], [], w0, rfl⟩
  | succ i ih =>
    obtain ⟨ha, hb, a, b, hab⟩ := ih
    rw [hab] at ha hb
    simp only [fst_pair, sndWord_pair] at ha hb
    rw [Function.iterate_succ_apply', hab]
    unfold natListToWordStep
    dsimp only
    rw [fst_pair, sndWord_pair]
    by_cases hbe : b.isEmpty = true
    · rw [if_pos hbe, fst_pair, sndWord_pair]
      exact ⟨ha.trans (Nat.le_succ i), hb, a, b, rfl⟩
    · rw [if_neg hbe, fst_pair, sndWord_pair]
      have hlen_snd : (sndWord b).length ≤ b.length := length_sndWord_le b
      refine ⟨?_, hlen_snd.trans hb, _, sndWord b, rfl⟩
      simp only [List.length_cons]
      omega

private lemma polyTime_natListToWord (kit : PolyTimeKit) {fk fRem : Word → Word}
    (hk : TMPolyTime fk) (hRem : TMPolyTime fRem) :
    TMPolyTime (fun x => natListToWord (fk x) (fRem x)) := by
  obtain ⟨ck, kk, hbk⟩ := tmpoly_length_bound hk
  obtain ⟨cr, kr, hbr⟩ := tmpoly_length_bound hRem
  let B : ℕ → ℕ := fun n =>
    2 * _root_.Complexity.powerBound ck kk n + 2 * _root_.Complexity.powerBound cr kr n + 4
  have hB : TMPolyBound B :=
    polyBound_addConst
      (polyBound_add (polyBound_constMul 2 (polyBound_power ck kk))
        (polyBound_constMul 2 (polyBound_power cr kr))) 4
  have hloop : TMPolyTime (fun x => (natListToWordStep^[(fk x).length]) (pair [] (fRem x))) := by
    refine kit.boundedLoop (kit.pair_fun (kit.const []) hRem) (polyTime_natListToWordStep kit)
      (kit.comp kit.unaryLen hk) hB ?_
    intro x i hi
    obtain ⟨ha, hb, a, b, hab⟩ := natListToWordStep_iter_len (fRem x) i
    rw [hab] at ha hb ⊢
    simp only [fst_pair, sndWord_pair] at ha hb
    rw [length_pair]
    have hkx := hbk x
    have hrx := hbr x
    dsimp only [B]
    omega
  exact kit.comp kit.reverse (kit.comp kit.fst hloop)

private lemma natListToWordStep_encodeList (k : ℕ) (ts : List ℕ) (hk : k ≤ ts.length) (acc : Word) :
    (natListToWordStep^[k]) (pair acc (encodeList encodeNat ts)) =
      pair (((ts.take k).map (fun c => decide (c ≠ 0))).reverse ++ acc)
        (encodeList encodeNat (ts.drop k)) := by
  induction k generalizing ts acc with
  | zero => simp
  | succ k ih =>
    cases ts with
    | nil => simp at hk
    | cons c cs =>
      rw [Function.iterate_succ_apply]
      have hstep : natListToWordStep (pair acc (encodeList encodeNat (c :: cs))) =
          pair (decide (c ≠ 0) :: acc) (encodeList encodeNat cs) := by
        unfold natListToWordStep
        dsimp only
        rw [fst_pair, sndWord_pair, encodeList_cons]
        have hne : (pair (encodeNat c) (encodeList encodeNat cs)).isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
        rw [if_neg (by simp [hne]), fst_pair, sndWord_pair]
        by_cases hc : c = 0
        · subst hc; rfl
        · have hne0 : encodeNat c ≠ [false] := mt (fun h => encodeNat_injective h) hc
          have hbeq : (encodeNat c == [false]) = false := beq_false_of_ne hne0
          simp [hbeq, hc]
      rw [hstep, ih cs (by simp at hk; omega) (decide (c ≠ 0) :: acc)]
      simp only [List.take_succ_cons, List.map_cons, List.reverse_cons, List.append_assoc,
        List.singleton_append, List.drop_succ_cons]

private lemma natListToWord_encodeList {k : ℕ} {ts : List ℕ} (hk : k ≤ ts.length) :
    natListToWord (unary k) (encodeList encodeNat ts) =
      (ts.take k).map (fun c => decide (c ≠ 0)) := by
  unfold natListToWord
  rw [length_unary, natListToWordStep_encodeList k ts hk [], List.append_nil, fst_pair,
    List.reverse_reverse]

private lemma natListToWord_encodeList_any (k : ℕ) (ts : List ℕ) :
    natListToWord (unary k) (encodeList encodeNat ts) =
      (ts.take k).map (fun c => decide (c ≠ 0)) := by
  by_cases hk_ts : k ≤ ts.length
  · exact natListToWord_encodeList hk_ts
  · have hlt_ts : ts.length ≤ k := by omega
    have h1 := natListToWordStep_encodeList ts.length ts le_rfl []
    rw [List.drop_length, List.take_length, List.append_nil] at h1
    have hfix : ∀ t u, (natListToWordStep^[t]) (pair u []) = pair u [] := by
      intro t u
      induction t with
      | zero => rfl
      | succ t iht => rw [Function.iterate_succ_apply', iht]; unfold natListToWordStep; simp
    have hstep_full : (natListToWordStep^[k]) (pair [] (encodeList encodeNat ts)) =
        pair (ts.map (fun c => decide (c ≠ 0))).reverse [] := by
      rw [show k = (k - ts.length) + ts.length from by omega, Function.iterate_add_apply, h1]
      exact hfix (k - ts.length) _
    unfold natListToWord
    rw [length_unary, hstep_full, fst_pair, List.reverse_reverse, List.take_of_length_le hlt_ts]

/-- Universal polynomial-length `Word` existential quantifier closure for `HasBinaryLoop`. -/
theorem HasBinaryLoop.existsPolyWord (p : Polynomial ℕ) {L : SLC.Complexity.Lang}
    (hL : VerifiersB.HasBinaryLoop L) :
    VerifiersB.HasBinaryLoop
      (fun x => ∃ u : Word, u.length ≤ p.eval x.length ∧ L (pair x u)) := by
  let kit := RegDSL.regDSL_kit
  let dim : Word → ℕ := fun x => p.eval x.length + 1
  let bound : Word → ℕ := fun x => max 2 (p.eval x.length + 1)
  have hdim_pt : TMPolyTime (fun x => unary (dim x)) :=
    kit.comp (kit.cons true) (VerifiersB.polyTime_unaryPolyEval kit p)
  have hbound_pt : TMPolyTime (fun x => encodeNat (bound x)) := by
    have hdim_nat : TMPolyTime (fun x => encodeNat (dim x)) :=
      tmpoly_congr (fun x => VerifiersB.unaryToNatWord_unary (dim x))
        (VerifiersB.polyTime_unaryToNat kit hdim_pt)
    refine tmpoly_congr (fun x => ?_)
      (kit.ite (polyTime_natLt kit hdim_nat (kit.const (encodeNat 2)))
        (kit.const (encodeNat 2)) hdim_nat)
    simp only [bound, dim, natLtWord_encodeNat, not_isEmpty_boolWord, decide_eq_true_eq]
    split_ifs with h
    · rw [max_eq_left h.le]
    · rw [max_eq_right (Nat.le_of_not_lt h)]
  have hbound_pos : ∀ x, 0 < bound x := fun x => by dsimp [bound]; omega
  let pred : Word → List ℕ → Prop := fun x xs =>
    xs ≠ [] ∧ xs.head! ≤ p.eval x.length ∧
      L (pair x ((xs.tail.take xs.head!).map (fun c => decide (c ≠ 0))))
  let chkWord : Word → Word := fun q =>
    if isPair2 q then
      let x := fst q
      let wxs := sndWord q
      if isPair2 wxs &&
         !(isValidListWord isValidNatWord wxs).isEmpty &&
         !(natLeWord (fst wxs) (unaryToNatWord (unary (p.eval x.length)))).isEmpty then
        [true]
      else []
    else []
  have hchk_pt : TMPolyTime chkWord := by
    have hp := kit.comp kit.isPair kit.id
    have hx := kit.fst
    have hwxs := kit.snd
    have hwxsP := kit.comp kit.isPair hwxs
    have hval := polyTime_isValidList kit (polyTime_isValidNat kit kit.id) hwxs
    have hp_nat := tmpoly_congr (fun q => rfl)
      (VerifiersB.polyTime_unaryToNat kit (kit.comp (VerifiersB.polyTime_unaryPolyEval kit p) hx))
    have hle := polyTime_natLe kit (kit.comp kit.fst hwxs) hp_nat
    have hcond := polyTime_and kit hwxsP (polyTime_and kit hval hle)
    refine tmpoly_congr (fun q => ?_) (kit.ite hp (kit.ite hcond (kit.const [true]) (kit.const [])) (kit.const []))
    unfold chkWord isPair2
    dsimp only
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]
  let extractFn : Word → Word := fun q =>
    let x := fst q
    let wxs := sndWord q
    let wp := unary (p.eval x.length)
    let wk := natToUnaryBounded wp (fst wxs)
    pair x (natListToWord wk (sndWord wxs))
  have hextract_pt : TMPolyTime extractFn := by
    have hx := kit.fst
    have hwxs := kit.snd
    have hwp := kit.comp (VerifiersB.polyTime_unaryPolyEval kit p) hx
    have hwk := VerifiersB.polyTime_natToUnaryBounded kit hwp (kit.comp kit.fst hwxs)
    exact kit.pair_fun hx (polyTime_natListToWord kit hwk (kit.comp kit.snd hwxs))
  have hchk_bl : VerifiersB.HasBinaryLoop (fun q => (!(chkWord q).isEmpty) = true) :=
    VerifiersB.HasBinaryLoop.ofPolyTimeBool hchk_pt (fun _ => Iff.rfl)
  have hL_pre : VerifiersB.HasBinaryLoop (fun q => L (extractFn q)) :=
    VerifiersB.HasBinaryLoop.preimage hL hextract_pt
  have hpred : VerifiersB.HasBinaryLoop
      (fun q => ∃ x xs, q = pair x (encodeList encodeNat xs) ∧ pred x xs) := by
    refine VerifiersB.HasBinaryLoop.congr (fun q => ?_) (VerifiersB.HasBinaryLoop.inter hchk_bl hL_pre)
    constructor
    · rintro ⟨hchk, hLex⟩
      by_cases hqP : isPair2 q = true
      · dsimp only [chkWord] at hchk
        rw [if_pos hqP] at hchk
        split_ifs at hchk with hc
        · simp only [Bool.and_eq_true] at hc
          rcases hc with ⟨⟨hwxsP, hval⟩, hle⟩
          unfold isPair2 at hqP
          obtain ⟨⟨x, wxs⟩, hq_eq⟩ := Option.isSome_iff_exists.mp hqP
          have hq_pair := pair_of_unpair hq_eq
          subst hq_pair
          simp only [fst_pair, sndWord_pair] at hwxsP hval hle hLex
          obtain ⟨xs, hxs_eq, hxs_nat⟩ := (isValidListWord_eq_true_iff isValidNatWord wxs).mp hval
          have hxs_dec : ∃ ns : List ℕ, xs = ns.map encodeNat := by
            clear * - hxs_nat
            induction xs with
            | nil => exact ⟨[], rfl⟩
            | cons u us ih =>
              obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp
                ((isValidNatWord_eq_true_iff u).mp (hxs_nat u (by simp)))
              obtain ⟨ns, hns⟩ := ih (fun v hv => hxs_nat v (by simp [hv]))
              exact ⟨n :: ns, by rw [List.map_cons, (decodeNat_eq_some_iff u n).mp hn, hns]⟩
          obtain ⟨ns, rfl⟩ := hxs_dec
          rw [← encodeList_eq_encodeList_id] at hxs_eq
          subst hxs_eq
          cases ns with
          | nil => exact absurd hwxsP (by decide)
          | cons k ts =>
            simp only [encodeList_cons, fst_pair, sndWord_pair,
              VerifiersB.unaryToNatWord_unary, natLeWord_encodeNat,
              not_isEmpty_boolWord, decide_eq_true_eq] at hle hLex
            refine ⟨x, k :: ts, rfl, ?_⟩
            dsimp only [pred]
            refine ⟨by simp, hle, ?_⟩
            dsimp only [extractFn] at hLex
            simp only [fst_pair, sndWord_pair, VerifiersB.natToUnaryBounded_encodeNat hle,
              natListToWord_encodeList_any] at hLex
            exact hLex
        · simp at hchk
      · exfalso
        dsimp only [chkWord] at hchk
        rw [if_neg (by simp [hqP])] at hchk
        simp at hchk
    · rintro ⟨x, ns, rfl, hne, hk, hLns⟩
      cases ns with
      | nil => exact absurd rfl hne
      | cons k ts =>
        simp only [List.head!_cons, List.tail_cons] at hk hLns
        have hchk : (!(chkWord (pair x (encodeList encodeNat (k :: ts)))).isEmpty) = true := by
          dsimp only [chkWord]
          have hp1 : isPair2 (pair x (encodeList encodeNat (k :: ts))) = true := by simp [isPair2]
          have hp2 : isPair2 (encodeList encodeNat (k :: ts)) = true := by simp [isPair2, encodeList]
          have hval : (!(isValidListWord isValidNatWord (encodeList encodeNat (k :: ts))).isEmpty) = true := by
            rw [isValidListWord_iff_decodeList_isSome decodeNat_eq_some_iff isValidNatWord
              isValidNatWord_eq_true_iff, decodeList_encodeList decodeNat_encodeNat]; rfl
          have hle : (!(natLeWord (encodeNat k) (unaryToNatWord (unary (p.eval x.length)))).isEmpty) = true := by
            rw [VerifiersB.unaryToNatWord_unary, natLeWord_encodeNat, not_isEmpty_boolWord, decide_eq_true_eq]
            exact hk
          rw [if_pos hp1, fst_pair, sndWord_pair, hp2, hval, encodeList_cons, fst_pair, hle]; rfl
        refine ⟨hchk, ?_⟩
        dsimp only [extractFn]
        simp only [fst_pair, sndWord_pair, encodeList_cons, VerifiersB.natToUnaryBounded_encodeNat hk,
          natListToWord_encodeList_any]
        exact hLns
  have hbt := VerifiersB.HasBinaryLoop.existsBoundedTuple pred hpred dim bound
    hdim_pt hbound_pt hbound_pos
  refine VerifiersB.HasBinaryLoop.congr (fun x => ?_) hbt
  constructor
  · rintro ⟨xs, hlen, _, hne, hk, hLxs⟩
    refine ⟨(xs.tail.take xs.head!).map (fun c => decide (c ≠ 0)), ?_, hLxs⟩
    simp only [List.length_map, List.length_take]
    exact (Nat.min_le_left _ _).trans hk
  · rintro ⟨u, hu, hLu⟩
    let ts : List ℕ := u.map (fun (b : Bool) => if b then 1 else 0) ++
      List.replicate (p.eval x.length - u.length) 0
    refine ⟨u.length :: ts, ?_, ?_, by simp, by simp [hu], ?_⟩
    · simp only [List.length_cons, List.length_append, List.length_map, List.length_replicate, ts, dim]
      omega
    · intro c hc
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_replicate, ts] at hc
      rcases hc with rfl | ⟨b, _, rfl⟩ | ⟨_, rfl⟩
      · dsimp [bound]; omega
      · cases b <;> dsimp [bound] <;> omega
      · dsimp [bound]; omega
    · simp only [List.head!_cons, List.tail_cons, ts]
      have htake : (u.map (fun (b : Bool) => if b then 1 else 0) ++
          List.replicate (p.eval x.length - u.length) 0).take u.length =
          u.map (fun (b : Bool) => if b then 1 else 0) := by
        rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
      rw [htake, List.map_map]
      have hmap : u.map ((fun c => decide (c ≠ 0)) ∘ fun (b : Bool) => if b then 1 else 0) = u := by
        clear * -
        induction u with
        | nil => rfl
        | cons b bs ih => cases b <;> simpa [Function.comp] using ih
      rw [hmap]
      exact hLu

/-- Universal polynomial-length `Word` universal quantifier closure for `HasBinaryLoop`. -/
theorem HasBinaryLoop.forallPolyWord (p : Polynomial ℕ) {L : SLC.Complexity.Lang}
    (hL : VerifiersB.HasBinaryLoop L) :
    VerifiersB.HasBinaryLoop
      (fun x => ∀ u : Word, u.length ≤ p.eval x.length → L (pair x u)) := by
  have hcoL : VerifiersB.HasBinaryLoop (SLC.Complexity.co L) := VerifiersB.HasBinaryLoop.co hL
  have hex : VerifiersB.HasBinaryLoop
      (fun x => ∃ u : Word, u.length ≤ p.eval x.length ∧ SLC.Complexity.co L (pair x u)) :=
    HasBinaryLoop.existsPolyWord p hcoL
  have hco2 := VerifiersB.HasBinaryLoop.co hex
  refine VerifiersB.HasBinaryLoop.congr (fun x => ?_) hco2
  simp only [SLC.Complexity.co]
  push Not
  rfl

/-- Encode a word `w` as a positive natural number `bitsToNat (w ++ [true])`. -/
def wordToPosNat (w : Word) : ℕ :=
  bitsToNat (w ++ [true])

/-- Decode a positive natural number's `encodeNat` back to `Word`. -/
def posNatToWord (u : ℕ) : Word :=
  (encodeNat u).reverse.tail.reverse

private lemma one_le_wordToPosNat (w : Word) : 1 ≤ wordToPosNat w := by
  unfold wordToPosNat
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [List.cons_append, bitsToNat]
    cases b <;> (simp; try omega)

private lemma wordToPosNat_lt_two_pow (w : Word) : wordToPosNat w < 2 ^ (w.length + 1) := by
  unfold wordToPosNat
  simpa [List.length_append] using bitsToNat_lt_two_pow (w ++ [true])

private lemma encodeNat_wordToPosNat (w : Word) : encodeNat (wordToPosNat w) = w ++ [true] :=
  encodeNat_of_snoc_true w

private lemma posNatToWord_wordToPosNat (w : Word) : posNatToWord (wordToPosNat w) = w := by
  unfold posNatToWord
  rw [encodeNat_wordToPosNat]
  simp

private lemma encodeNat_eq_snoc_true_of_pos {u : ℕ} (hu : 0 < u) :
    ∃ w : Word, w.length = u.log2 ∧ encodeNat u = w ++ [true] := by
  have hge : 2 ^ u.log2 ≤ u := (Nat.le_log2 hu.ne').mp le_rfl
  have hlt : u < 2 ^ (u.log2 + 1) := lt_two_pow_log2_succ u
  suffices h : ∀ k m : ℕ, 2 ^ k ≤ m → m < 2 ^ (k + 1) →
      ∃ w : Word, w.length = k ∧ natToBits (k + 1) m = w ++ [true] from
    h u.log2 u hge hlt
  intro k
  induction k with
  | zero =>
    intro m hm1 hm2
    have hm : m = 1 := by simp at hm1 hm2; omega
    subst hm
    exact ⟨[], rfl, rfl⟩
  | succ k ih =>
    intro m hm1 hm2
    rw [pow_succ'] at hm1 hm2
    obtain ⟨w, hwlen, hweq⟩ := ih (m / 2) (by omega) (by omega)
    refine ⟨decide (m % 2 = 1) :: w, by simp [hwlen], ?_⟩
    rw [natToBits, hweq]
    rfl

private lemma wordToPosNat_posNatToWord {u : ℕ} (hu : 0 < u) :
    wordToPosNat (posNatToWord u) = u := by
  obtain ⟨w, _, hw⟩ := encodeNat_eq_snoc_true_of_pos hu
  have hpos : posNatToWord u = w := by
    unfold posNatToWord
    rw [hw]
    simp
  rw [hpos]
  apply encodeNat_injective
  rw [encodeNat_wordToPosNat, ← hw]

private lemma length_posNatToWord_le {u B : ℕ} (hu : 0 < u) (hlt : u < 2 ^ (B + 1)) :
    (posNatToWord u).length ≤ B := by
  obtain ⟨w, hwlen, hw⟩ := encodeNat_eq_snoc_true_of_pos hu
  have hpos : posNatToWord u = w := by
    unfold posNatToWord
    rw [hw]
    simp
  rw [hpos, hwlen]
  exact Nat.lt_succ_iff.mp (log2_lt_of_lt_two_pow hu hlt)

/-- Word-vertex Savitch reachability wrapper around `VerifiersB.savitchExistsPath_binaryLoop`. -/
theorem savitchExistsWordPath_binaryLoop
    (vertLen targetLen : Word → ℕ)
    (startW goalW : Word → Word → Prop)
    (edgeW : Word → Word → Word → Prop)
    (isStartW isGoalW isEdgeW : Word → Word)
    (hvl_pt : TMPolyTime (fun x => unary (vertLen x)))
    (htl_pt : TMPolyTime (fun x => Decision.encodeNat (targetLen x)))
    (hstart_pt : TMPolyTime isStartW)
    (hgoal_pt : TMPolyTime isGoalW)
    (hedge_pt : TMPolyTime isEdgeW)
    (htl_pos : ∀ x, 1 ≤ targetLen x)
    (hstart_spec : ∀ x w, w.length ≤ vertLen x →
      (!(isStartW (pair x w)).isEmpty = true ↔ startW x w))
    (hgoal_spec : ∀ x w, w.length ≤ vertLen x →
      (!(isGoalW (pair x w)).isEmpty = true ↔ goalW x w))
    (hedge_spec : ∀ x u v, u.length ≤ vertLen x → v.length ≤ vertLen x →
      (!(isEdgeW (pair x (pair u v))).isEmpty = true ↔ edgeW x u v)) :
    VerifiersB.HasBinaryLoop
      (fun x => ∃ z : ℕ → Word,
        (∀ t ≤ targetLen x, (z t).length ≤ vertLen x) ∧
        startW x (z 0) ∧ goalW x (z (targetLen x)) ∧
        ∀ t < targetLen x, edgeW x (z t) (z (t + 1))) := by
  let kit := RegDSL.regDSL_kit
  let vertBits : Word → ℕ := fun x => vertLen x + 1
  let startP : Word → ℕ → Prop := fun x u => 0 < u ∧ startW x (posNatToWord u)
  let goalP : Word → ℕ → Prop := fun x u => 0 < u ∧ goalW x (posNatToWord u)
  let edgeP : Word → ℕ → ℕ → Prop := fun x u v =>
    0 < u ∧ 0 < v ∧ edgeW x (posNatToWord u) (posNatToWord v)
  let decWordFn : Word → Word := fun wu => wu.reverse.tail.reverse
  have hdec_pt : TMPolyTime decWordFn :=
    kit.comp kit.reverse (kit.comp kit.tail kit.reverse)
  let isStartWord : Word → Word := fun p =>
    if !(sndWord p == [false]) then isStartW (pair (fst p) (decWordFn (sndWord p))) else []
  let isGoalWord : Word → Word := fun p =>
    if !(sndWord p == [false]) then isGoalW (pair (fst p) (decWordFn (sndWord p))) else []
  let isEdgeWord : Word → Word := fun p =>
    let x := fst p
    let uv := sndWord p
    let u := fst uv
    let v := sndWord uv
    if !(u == [false]) && !(v == [false]) then
      isEdgeW (pair x (pair (decWordFn u) (decWordFn v)))
    else []
  have hvb_pt : TMPolyTime (fun x => unary (vertBits x)) :=
    kit.comp (kit.cons true) hvl_pt
  have hstart_pt' : TMPolyTime isStartWord := by
    refine tmpoly_congr (fun p => ?_)
      (kit.ite (polyTime_not kit (kit.wordEq kit.snd (kit.const [false])))
        (kit.comp hstart_pt (kit.pair_fun kit.fst (kit.comp hdec_pt kit.snd)))
        (kit.const []))
    unfold isStartWord
    cases sndWord p == [false] <;> rfl
  have hgoal_pt' : TMPolyTime isGoalWord := by
    refine tmpoly_congr (fun p => ?_)
      (kit.ite (polyTime_not kit (kit.wordEq kit.snd (kit.const [false])))
        (kit.comp hgoal_pt (kit.pair_fun kit.fst (kit.comp hdec_pt kit.snd)))
        (kit.const []))
    unfold isGoalWord
    cases sndWord p == [false] <;> rfl
  have hedge_pt' : TMPolyTime isEdgeWord := by
    have hx := kit.fst
    have hu := kit.comp kit.fst kit.snd
    have hv := kit.comp kit.snd kit.snd
    have hcond := polyTime_and kit (polyTime_not kit (kit.wordEq hu (kit.const [false])))
      (polyTime_not kit (kit.wordEq hv (kit.const [false])))
    have hcall := kit.comp hedge_pt
      (kit.pair_fun hx (kit.pair_fun (kit.comp hdec_pt hu) (kit.comp hdec_pt hv)))
    refine tmpoly_congr (fun p => ?_) (kit.ite hcond hcall (kit.const []))
    unfold isEdgeWord
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
    cases fst (sndWord p) == [false] <;> cases sndWord (sndWord p) == [false] <;> rfl
  have hstart_spec' : ∀ x u, u < 2 ^ vertBits x →
      (!(isStartWord (pair x (encodeNat u))).isEmpty = true ↔ startP x u) := by
    intro x u hu; dsimp only [isStartWord, startP]; simp only [fst_pair, sndWord_pair]
    by_cases hu0 : u = 0
    · subst hu0; simp [show (encodeNat 0 == [false]) = true from rfl]
    · have hupos : 0 < u := Nat.pos_of_ne_zero hu0
      have hbeq : (encodeNat u == [false]) = false := beq_false_of_ne (mt (fun h => encodeNat_injective h) hu0)
      rw [if_pos (by simp [hbeq])]
      change !(isStartW (pair x (posNatToWord u))).isEmpty = true ↔ _
      rw [hstart_spec x (posNatToWord u) (length_posNatToWord_le hupos hu)]; simp [hupos]
  have hgoal_spec' : ∀ x u, u < 2 ^ vertBits x →
      (!(isGoalWord (pair x (encodeNat u))).isEmpty = true ↔ goalP x u) := by
    intro x u hu; dsimp only [isGoalWord, goalP]; simp only [fst_pair, sndWord_pair]
    by_cases hu0 : u = 0
    · subst hu0; simp [show (encodeNat 0 == [false]) = true from rfl]
    · have hupos : 0 < u := Nat.pos_of_ne_zero hu0
      have hbeq : (encodeNat u == [false]) = false := beq_false_of_ne (mt (fun h => encodeNat_injective h) hu0)
      rw [if_pos (by simp [hbeq])]
      change !(isGoalW (pair x (posNatToWord u))).isEmpty = true ↔ _
      rw [hgoal_spec x (posNatToWord u) (length_posNatToWord_le hupos hu)]; simp [hupos]
  have hedge_spec' : ∀ x u v, u < 2 ^ vertBits x → v < 2 ^ vertBits x →
      (!(isEdgeWord (pair x (pair (encodeNat u) (encodeNat v)))).isEmpty = true ↔ edgeP x u v) := by
    intro x u v hu hv; dsimp only [isEdgeWord, edgeP]; simp only [fst_pair, sndWord_pair]
    by_cases hu0 : u = 0
    · subst hu0; simp [show (encodeNat 0 == [false]) = true from rfl]
    · by_cases hv0 : v = 0
      · subst hv0; simp [show (encodeNat 0 == [false]) = true from rfl]
      · have hupos : 0 < u := Nat.pos_of_ne_zero hu0; have hvpos : 0 < v := Nat.pos_of_ne_zero hv0
        have hne_u : (encodeNat u == [false]) = false := beq_false_of_ne (mt (fun h => encodeNat_injective h) hu0)
        have hne_v : (encodeNat v == [false]) = false := beq_false_of_ne (mt (fun h => encodeNat_injective h) hv0)
        rw [if_pos (by simp [hne_u, hne_v])]
        change !(isEdgeW (pair x (pair (posNatToWord u) (posNatToWord v)))).isEmpty = true ↔ _
        rw [hedge_spec x (posNatToWord u) (posNatToWord v) (length_posNatToWord_le hupos hu) (length_posNatToWord_le hvpos hv)]
        simp [hupos, hvpos]
  have hsav := VerifiersB.savitchExistsPath_binaryLoop vertBits targetLen startP goalP edgeP
    isStartWord isGoalWord isEdgeWord hvb_pt htl_pt hstart_pt' hgoal_pt' hedge_pt' htl_pos
    hstart_spec' hgoal_spec' hedge_spec'
  refine VerifiersB.HasBinaryLoop.congr (fun x => ?_) hsav
  constructor
  · rintro ⟨z, hz_bd, hz0, hzt, hze⟩
    refine ⟨fun t => posNatToWord (z t), fun t ht => ?_, hz0.2, hzt.2, fun t ht => (hze t ht).2.2⟩
    have hpos : 0 < z t := by
      cases t with
      | zero => exact hz0.1
      | succ t' => exact (hze t' (by omega)).2.1
    exact length_posNatToWord_le hpos (hz_bd t ht)
  · rintro ⟨z, hz_bd, hz0, hzt, hze⟩
    refine ⟨fun t => wordToPosNat (z t), fun t ht => ?_,
      ⟨one_le_wordToPosNat _, by rwa [posNatToWord_wordToPosNat]⟩,
      ⟨one_le_wordToPosNat _, by rwa [posNatToWord_wordToPosNat]⟩,
      fun t ht => ⟨one_le_wordToPosNat _, one_le_wordToPosNat _,
        by simpa [posNatToWord_wordToPosNat] using hze t ht⟩⟩
    exact (wordToPosNat_lt_two_pow (z t)).trans_le
      (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (hz_bd t ht) 1))

end PolyWordQuantifiers

/-! ## Section 2: Canonical 5-Subword `Word` Codec for `VerifiersB.Prop68Cert n r` -/

section Prop68CertCodec

/-- Sturm degree bound `2 * D_max + n * n + n + 2` covering all `SturmData` fields of `Prop68Cert`. -/
def p65SturmDeg (n D_max : ℕ) : ℕ :=
  2 * D_max + n * n + n + 2

/-- Unary `TMPolyTime` computation of `p65SturmDeg n D_max`. -/
def p65SturmDegWord (wn wDmax : Word) : Word :=
  wDmax ++ wDmax ++ unaryMulWord wn wn ++ wn ++ [true, true]

theorem p65SturmDegWord_unary (n D_max : ℕ) :
    p65SturmDegWord (unary n) (unary D_max) = unary (p65SturmDeg n D_max) := by
  unfold p65SturmDegWord p65SturmDeg
  rw [unaryMulWord_unary, show ([true, true] : Word) = unary 2 from rfl]
  simp only [unary, ← List.replicate_add]
  congr 1
  ring

theorem polyTime_p65SturmDeg (kit : PolyTimeKit) {fn fDmax : Word → Word}
    (hn : TMPolyTime fn) (hDmax : TMPolyTime fDmax) :
    TMPolyTime (fun x => p65SturmDegWord (fn x) (fDmax x)) :=
  kit.append (kit.append (kit.append (kit.append hDmax hDmax) (polyTime_unaryMul kit hn hn)) hn)
    (kit.const [true, true])

/-- Subword 1 of `Prop68Cert`: `M_mat`, `tightMask`, `v_loose`, `Φ_A`, `Φ_F`, `cyc*`, `U_AF/V_AF/c_AF`, `U_cyc/V_cyc/c_cyc`. -/
def encodeSub1 (n r : ℕ) (C : VerifiersB.Prop68Cert n r) : Word :=
  pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.M_mat)
    (pair (AlgebraicOrbits.encodeFinVec Arith.boolWord C.tightMask)
      (pair (AlgebraicOrbits.encodeFinVec (AlgebraicOrbits.encodeFinVec Decision.encodeInt) C.v_loose)
        (pair (Decision.encodeIntPoly n C.Φ_A)
          (pair (Decision.encodeIntPoly n C.Φ_F)
            (pair (AlgebraicOrbits.encodeFinVec unary C.cycDegs)
              (pair (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly n) C.cycFacs)
                (pair (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly (max 1 (2 * n ^ 2))) C.cycQuots)
                  (pair (pair (Decision.encodeIntPoly n C.U_AF)
                      (pair (Decision.encodeIntPoly n C.V_AF) (Decision.encodeNat C.c_AF)))
                    (AlgebraicOrbits.encodeFinVec
                      (fun m_i : Fin (max 1 (2 * n ^ 2)) =>
                        pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (C.U_cyc m_i))
                          (pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (C.V_cyc m_i))
                            (Decision.encodeNat (C.c_cyc m_i))))
                      (fun m_i => m_i))))))))))

/-- Subword 2 of `Prop68Cert`: adapted basis `d_A`, `d_V`, `k_F`, `C_bas`, `C_inv`, `c_C`. -/
def encodeSub2 (n r : ℕ) (C : VerifiersB.Prop68Cert n r) : Word :=
  pair (unary C.d_A)
    (pair (unary C.d_V)
      (pair (unary C.k_F)
        (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_bas)
          (pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.C_inv)
            (Decision.encodeNat C.c_C)))))

/-- Subword 3 of `Prop68Cert`: real-root isolation and `System` witnesses. -/
def encodeSub3 (n r D_max : ℕ) (C : VerifiersB.Prop68Cert n r) : Word :=
  let D_st := p65SturmDeg n D_max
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

/-- Subword 4 of `Prop68Cert`: per-row Z/E spectral and Sturm witnesses. -/
def encodeSub4 (n r D_max : ℕ) (C : VerifiersB.Prop68Cert n r) : Word :=
  let D_st := p65SturmDeg n D_max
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

/-- Subword 5 of `Prop68Cert`: periodic label seed `(a_lbl, s_per)` and initial state `x_init`. -/
def encodeSub5 (n r : ℕ) (C : VerifiersB.Prop68Cert n r) : Word :=
  pair (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt C.a_lbl)
    (pair (Decision.encodeNat C.s_per)
      (AlgebraicOrbits.encodeFinVec Decision.encodeInt C.x_init))

/-- Canonical 5-subword `Word` encoding of `VerifiersB.Prop68Cert n r`. -/
def encodeProp68CertWord (n r D_max : ℕ) (C : VerifiersB.Prop68Cert n r) : Word :=
  pair (encodeSub1 n r C)
    (pair (encodeSub2 n r C)
      (pair (encodeSub3 n r D_max C)
        (pair (encodeSub4 n r D_max C) (encodeSub5 n r C))))

end Prop68CertCodec

/-! ## Section 3a: Degree Shapes, Root Normalization, and Polynomial Bit-Length Bound -/

section CertShapeAndLength

/-- Canonical empty `SturmData` used for unused `idx ≥ m_roots` slots. -/
def emptySturmData : VerifiersB.SturmData where
  m := 0; S := [0, 0]; Q := []; α := []; β := []
  U := 0; V := 0; c := 1; P_cof0 := 0; P_cof1 := 0; c_div := 1

theorem emptySturmData_boundedBy (D_max W : ℕ) : emptySturmData.BoundedBy D_max W := by
  refine ⟨Nat.zero_le _, by simp [emptySturmData], by simp [emptySturmData],
    by simp [emptySturmData], by simp [emptySturmData],
    fun i => ?_, fun k => Fin.elim0 k, by simp [emptySturmData], fun j => by simp [emptySturmData],
    by simp [emptySturmData], fun j => by simp [emptySturmData], one_pos, Nat.one_le_two_pow,
    by simp [emptySturmData], fun j => by simp [emptySturmData], by simp [emptySturmData],
    fun j => by simp [emptySturmData], one_pos, Nat.one_le_two_pow⟩
  fin_cases i <;> simp [emptySturmData]

/-- Degree shape for `VerifiersB.SturmData` matching `encodeSturmData D_st` and `sturmDataValidWord_spec`. -/
def SturmDegShape (D_st : ℕ) (st : VerifiersB.SturmData) : Prop :=
  (∀ p ∈ st.S, p.natDegree ≤ D_st + 1) ∧
  (∀ q ∈ st.Q, q.natDegree ≤ D_st + 1) ∧
  st.U.natDegree ≤ D_st + 1 ∧
  st.V.natDegree ≤ D_st + 1 ∧
  st.P_cof0.natDegree ≤ D_st + 1 ∧
  st.P_cof1.natDegree ≤ D_st + 1

lemma sturmDegShape_S_getD {D_st : ℕ} {st : VerifiersB.SturmData}
    (h : SturmDegShape D_st st) (i : ℕ) : (st.S.getD i 0).natDegree ≤ D_st + 1 := by
  by_cases hi : i < st.S.length
  · rw [List.getD_eq_getElem _ _ hi]
    exact h.1 _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]
    simp

lemma sturmDegShape_Q_getD {D_st : ℕ} {st : VerifiersB.SturmData}
    (h : SturmDegShape D_st st) (k : ℕ) : (st.Q.getD k 0).natDegree ≤ D_st + 1 := by
  by_cases hk : k < st.Q.length
  · rw [List.getD_eq_getElem _ _ hk]
    exact h.2.1 _ (List.getElem_mem hk)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hk)]
    simp

theorem sturmDegShape_empty (D_st : ℕ) : SturmDegShape D_st emptySturmData := by
  refine ⟨fun p hp => ?_, fun q hq => ?_, by simp [emptySturmData], by simp [emptySturmData],
    by simp [emptySturmData], by simp [emptySturmData]⟩
  · simp [emptySturmData] at hp
    rcases hp with rfl
    simp
  · simp [emptySturmData] at hq

theorem sturmDegShape_of_boundedBy {D_max D_st W : ℕ} {st : VerifiersB.SturmData}
    (hD : D_max ≤ D_st) (hb : st.BoundedBy D_max W) : SturmDegShape D_st st := by
  refine ⟨fun p hp => ?_, fun q hq => ?_,
    hb.2.2.2.2.2.2.2.1.trans (by omega),
    hb.2.2.2.2.2.2.2.2.2.1.trans (by omega),
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by omega),
    hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (by omega)⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have hi' : i < st.m + 2 := by rw [← hb.2.1]; exact hi
    have hs := (hb.2.2.2.2.2.1 ⟨i, hi'⟩).1
    rw [List.getD_eq_getElem _ _ hi] at hs
    omega
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
    have hk' : k < st.m := by rw [← hb.2.2.1]; exact hk
    have hq' := (hb.2.2.2.2.2.2.1 ⟨k, hk'⟩).1
    rw [List.getD_eq_getElem _ _ hk] at hq'
    omega

/-- Unconditional degree-shape invariant for all fields of `VerifiersB.Prop68Cert n r`. -/
def CertDegShape (n r D_max : ℕ) (C : VerifiersB.Prop68Cert n r) : Prop :=
  let D_st := p65SturmDeg n D_max
  C.Φ_A.natDegree ≤ n ∧
  C.Φ_F.natDegree ≤ n ∧
  (∀ i : Fin n, C.cycDegs i ≤ max 1 (2 * n ^ 2)) ∧
  (∀ i : Fin n, (C.cycFacs i).natDegree ≤ n) ∧
  (∀ i : Fin n, (C.cycQuots i).natDegree ≤ max 1 (2 * n ^ 2)) ∧
  C.U_AF.natDegree ≤ n ∧
  C.V_AF.natDegree ≤ n ∧
  (∀ m_i : Fin (max 1 (2 * n ^ 2)), (C.U_cyc m_i).natDegree ≤ max 1 (2 * n ^ 2)) ∧
  (∀ m_i : Fin (max 1 (2 * n ^ 2)), (C.V_cyc m_i).natDegree ≤ max 1 (2 * n ^ 2)) ∧
  C.d_A ≤ n ∧ C.d_V ≤ n ∧ C.k_F ≤ n ∧
  C.m_roots ≤ n ∧
  (∀ idx : Fin n, (C.roots_p idx).natDegree ≤ n) ∧
  (∀ idx : Fin n, (C.roots_q idx).natDegree ≤ n) ∧
  (∀ idx : Fin n, SturmDegShape D_st (C.roots_W idx)) ∧
  (∀ idx l : Fin n, (C.roots_w_poly idx l).natDegree ≤ D_max) ∧
  (∀ idx : Fin n, (C.roots_d_poly idx).natDegree ≤ D_max) ∧
  (∀ idx : Fin n, SturmDegShape D_st (C.roots_d_W idx)) ∧
  (∀ idx i : Fin n, (C.roots_eq_quots idx i).natDegree ≤ D_max) ∧
  (∀ j : Fin r, (C.ψ j).natDegree ≤ n) ∧
  (∀ j : Fin r, (C.ψ_rest j).natDegree ≤ n) ∧
  (∀ j : Fin r, (C.ψ_eq j).natDegree ≤ n) ∧
  (∀ j : Fin r, (C.ψ_div_quot j).natDegree ≤ D_max) ∧
  (∀ j : Fin r, (C.U_sq j).natDegree ≤ n) ∧
  (∀ j : Fin r, (C.V_sq j).natDegree ≤ n) ∧
  (∀ j : Fin r, (C.K_rest j).natDegree ≤ n * n) ∧
  (∀ j : Fin r, (C.K_eq j).natDegree ≤ n * n) ∧
  (∀ j : Fin r, SturmDegShape D_st (C.W_Krest_int j)) ∧
  (∀ j : Fin r, SturmDegShape D_st (C.W_Krest_ray j)) ∧
  (∀ j : Fin r, SturmDegShape D_st (C.W_Keq_int j)) ∧
  (∀ j : Fin r, SturmDegShape D_st (C.W_Keq_ray j)) ∧
  (∀ j : Fin r, SturmDegShape D_st (C.W_in_pos j))

/-- Normalize unused `idx ≥ C.m_roots` root-table slots to `0` / `emptySturmData`. -/
def normalizeCertRoots {n r : ℕ} (C : VerifiersB.Prop68Cert n r) : VerifiersB.Prop68Cert n r :=
  { C with
    roots_p := fun idx => if idx.val < C.m_roots then C.roots_p idx else 0
    roots_q := fun idx => if idx.val < C.m_roots then C.roots_q idx else 0
    roots_a := fun idx => if idx.val < C.m_roots then C.roots_a idx else 0
    roots_b := fun idx => if idx.val < C.m_roots then C.roots_b idx else 0
    roots_W := fun idx => if idx.val < C.m_roots then C.roots_W idx else emptySturmData
    roots_w_poly := fun idx => if idx.val < C.m_roots then C.roots_w_poly idx else fun _ => 0
    roots_d_poly := fun idx => if idx.val < C.m_roots then C.roots_d_poly idx else 0
    roots_d_W := fun idx => if idx.val < C.m_roots then C.roots_d_W idx else emptySturmData
    roots_eq_quots := fun idx => if idx.val < C.m_roots then C.roots_eq_quots idx else fun _ => 0 }

theorem normalizeCertRoots_bounded {n r : ℕ} {P : Rows n r} {C : VerifiersB.Prop68Cert n r}
    (h : C.Bounded P) : (normalizeCertRoots C).Bounded P := by
  unfold VerifiersB.Prop68Cert.Bounded at h ⊢
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, hroots, hrows, hx⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
    h19, h20, h21, h22, h23, h24, fun idx hidx => ?_, hrows, hx⟩
  have hidx' : idx.val < C.m_roots := hidx
  dsimp only [normalizeCertRoots]
  have hi := hroots idx hidx
  refine ⟨fun hnxt hnxt2 => ?_, ?_⟩
  · have hnxt2' : idx.val + 1 < C.m_roots := hnxt2
    simp only [if_pos hidx', if_pos hnxt2']; exact hi.1 hnxt hnxt2
  · simp only [if_pos hidx']; exact hi.2

theorem normalizeCertRoots_algValid {n r : ℕ} {P : Rows n r} {C : VerifiersB.Prop68Cert n r}
    (h : C.AlgValid P) : (normalizeCertRoots C).AlgValid P := by
  unfold VerifiersB.Prop68Cert.AlgValid at h ⊢
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    hm, hroots, hrows⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, hm,
    fun idx hidx => ?_, fun j => ?_⟩
  · have hidx' : idx.val < C.m_roots := hidx
    dsimp only [normalizeCertRoots]
    have hi := hroots idx hidx
    refine ⟨fun hnxt hnxt2 => ?_, ?_⟩
    · have hnxt2' : idx.val + 1 < C.m_roots := hnxt2
      simp only [if_pos hidx', if_pos hnxt2']; exact hi.1 hnxt hnxt2
    · simp only [if_pos hidx']; exact hi.2
  · have hj := hrows j
    by_cases hE : C.σ_isE j = false
    · simpa only [normalizeCertRoots, hE, ↓reduceIte] using hj
    · have hEt : C.σ_isE j = true := Bool.eq_true_of_not_eq_false hE
      dsimp only [normalizeCertRoots] at hj ⊢
      rw [if_neg (by simp [hEt])] at hj ⊢
      rcases hj with ⟨hn, hidx_lt, hpm, hrm, hem, hann, hmul, hcsq, hbez, hKr, hKe, hin⟩
      have hidx_lt' : (C.σ_rootIdx j).val < C.m_roots := hidx_lt
      simp only [if_pos hidx_lt']
      exact ⟨hn, hidx_lt, hpm, hrm, hem, hann, hmul, hcsq, hbez, hKr, hKe,
        by simpa only [if_pos hidx_lt'] using hin⟩

theorem normalizeCertRoots_tightValid {n r : ℕ} {P : Rows n r} {C : VerifiersB.Prop68Cert n r}
    (h : C.TightValid P) : (normalizeCertRoots C).TightValid P := h

theorem normalizeCertRoots_orbitValid {n r : ℕ} {P : Rows n r} {C : VerifiersB.Prop68Cert n r}
    (h : C.OrbitValid P) : (normalizeCertRoots C).OrbitValid P := h

theorem certDegShape_normalize_of_bounded {n r : ℕ} {P : Rows n r} {C : VerifiersB.Prop68Cert n r}
    (h : C.Bounded P) :
    CertDegShape n r (VerifiersB.certDegMaxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
      (normalizeCertRoots C) := by
  let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
  let D_max := VerifiersB.certDegMaxPoly.eval L
  let D_st := p65SturmDeg n D_max
  have hD_le : D_max ≤ D_st := by dsimp [D_st, p65SturmDeg]; omega
  unfold VerifiersB.Prop68Cert.Bounded at h
  rcases h with ⟨_, _, _, _, _, _, hΦA_d, _, hΦF_d, _, hcyc, hUAF_d, _, hVAF_d, _, _, _, hUcyc,
    hd_sum, _, _, _, _, hm_le, hroots, hrows, _⟩
  dsimp only [CertDegShape, normalizeCertRoots]
  refine ⟨hΦA_d, hΦF_d, fun i => (hcyc i).1, fun i => (hcyc i).2.1, fun i => (hcyc i).2.2.2.1,
    hUAF_d, hVAF_d, fun m_i => (hUcyc m_i).1, fun m_i => (hUcyc m_i).2.2.1,
    by omega, by omega, by omega, hm_le,
    fun idx => by split_ifs with hidx; exact (hroots idx hidx).2.1; simp,
    fun idx => by split_ifs with hidx; exact (hroots idx hidx).2.2.2.1; simp,
    fun idx => by split_ifs with hidx; exact sturmDegShape_of_boundedBy hD_le (hroots idx hidx).2.2.2.2.2.2.2.2.2.1; exact sturmDegShape_empty D_st,
    fun idx l => by split_ifs with hidx; exact ((hroots idx hidx).2.2.2.2.2.2.2.2.2.2.1 l).1; simp,
    fun idx => by split_ifs with hidx; exact (hroots idx hidx).2.2.2.2.2.2.2.2.2.2.2.1; simp,
    fun idx => by split_ifs with hidx; exact sturmDegShape_of_boundedBy hD_le (hroots idx hidx).2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact sturmDegShape_empty D_st,
    fun idx i => by split_ifs with hidx; exact ((hroots idx hidx).2.2.2.2.2.2.2.2.2.2.2.2.2.2 i).1; simp,
    fun j => (hrows j).1, fun j => (hrows j).2.2.1, fun j => (hrows j).2.2.2.2.1,
    fun j => (hrows j).2.2.2.2.2.2.1, fun j => (hrows j).2.2.2.2.2.2.2.2.1,
    fun j => (hrows j).2.2.2.2.2.2.2.2.2.2.1, fun j => (hrows j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun j => (hrows j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun j => sturmDegShape_of_boundedBy hD_le (hrows j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun j => sturmDegShape_of_boundedBy hD_le (hrows j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun j => sturmDegShape_of_boundedBy hD_le (hrows j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun j => sturmDegShape_of_boundedBy hD_le (hrows j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    fun j => sturmDegShape_of_boundedBy hD_le (hrows j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private lemma length_encodeFinMatrix_le {α : Type} {enc : α → Word} {a b B : ℕ}
    {M : Matrix (Fin a) (Fin b) α} (hB : ∀ i j, (enc (M i j)).length ≤ B) :
    (AlgebraicOrbits.encodeFinMatrix enc M).length ≤ a * (2 * (b * (2 * B + 2)) + 2) := by
  unfold AlgebraicOrbits.encodeFinMatrix
  refine (Decision.length_encodeList_le (B := b * (2 * B + 2)) fun row hrow => ?_).trans (by simp)
  rw [List.mem_ofFn] at hrow
  obtain ⟨i, rfl⟩ := hrow
  refine (Decision.length_encodeList_le (B := B) fun x hx => ?_).trans (by simp)
  rw [List.mem_ofFn] at hx
  obtain ⟨j, rfl⟩ := hx
  exact hB i j

private lemma length_encodeRat_zero_le : (Decision.encodeRat 0).length ≤ 16 := by
  unfold Decision.encodeRat
  rw [length_pair, Decision.length_encodeInt, Decision.length_encodeNat]
  norm_num

private lemma length_encodeSturmData_le {D_max D_st W : ℕ} {st : VerifiersB.SturmData}
    (_hD : D_max ≤ D_st) (hb : st.BoundedBy D_max W) :
    let P_len := (D_st + 2) * (2 * W + 6)
    let S_len := (D_max + 2) * (2 * P_len + 2)
    (VerifiersB.encodeSturmData D_st st).length ≤ 21 * S_len + 20 := by
  intro P_len S_len
  have hP_pos : W + 1 ≤ P_len := by
    dsimp [P_len]
    have h1 : 2 * (2 * W + 6) ≤ (D_st + 2) * (2 * W + 6) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hPS : P_len ≤ S_len := by
    dsimp [S_len]
    have h1 : 2 * (2 * P_len + 2) ≤ (D_max + 2) * (2 * P_len + 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hm_len : (unary st.m).length ≤ S_len := by
    rw [length_unary]
    have hm_le : st.m ≤ D_max := hb.1
    have h1 : D_max + 2 ≤ S_len := by
      dsimp [S_len]
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hS_len : (encodeList (Decision.encodeIntPoly (D_st + 1)) st.S).length ≤ S_len := by
    refine (Decision.length_encodeList_le (B := P_len) fun p hp => ?_).trans ?_
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
      have hi' : i < st.m + 2 := by rw [← hb.2.1]; exact hi
      have hc := (hb.2.2.2.2.2.1 ⟨i, hi'⟩).2
      rw [List.getD_eq_getElem _ _ hi] at hc
      exact Decision.length_encodeIntPoly_le _ hc
    · rw [hb.2.1]
      exact Nat.mul_le_mul_right _ (by have := hb.1; omega)
  have hQ_len : (encodeList (Decision.encodeIntPoly (D_st + 1)) st.Q).length ≤ S_len := by
    refine (Decision.length_encodeList_le (B := P_len) fun q hq => ?_).trans ?_
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
      have hk' : k < st.m := by rw [← hb.2.2.1]; exact hk
      have hc := (hb.2.2.2.2.2.2.1 ⟨k, hk'⟩).2.1
      rw [List.getD_eq_getElem _ _ hk] at hc
      exact Decision.length_encodeIntPoly_le _ hc
    · rw [hb.2.2.1]
      exact Nat.mul_le_mul_right _ (by have := hb.1; omega)
  have hA_len : (encodeList Decision.encodeNat st.α).length ≤ S_len := by
    refine (Decision.length_encodeList_le (B := P_len) fun a ha => ?_).trans ?_
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
      have hk' : k < st.m := by rw [← hb.2.2.2.1]; exact hk
      have hc := (hb.2.2.2.2.2.2.1 ⟨k, hk'⟩).2.2.2.1
      rw [List.getD_eq_getElem _ _ hk] at hc
      exact (Decision.length_encodeNat_le_of_le hc).trans hP_pos
    · rw [hb.2.2.2.1]
      exact Nat.mul_le_mul_right _ (by have := hb.1; omega)
  have hB_len : (encodeList Decision.encodeNat st.β).length ≤ S_len := by
    refine (Decision.length_encodeList_le (B := P_len) fun b hb_mem => ?_).trans ?_
    · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hb_mem
      have hk' : k < st.m := by rw [← hb.2.2.2.2.1]; exact hk
      have hc := (hb.2.2.2.2.2.2.1 ⟨k, hk'⟩).2.2.2.2.2
      rw [List.getD_eq_getElem _ _ hk] at hc
      exact (Decision.length_encodeNat_le_of_le hc).trans hP_pos
    · rw [hb.2.2.2.2.1]
      exact Nat.mul_le_mul_right _ (by have := hb.1; omega)
  have hU_len : (Decision.encodeIntPoly (D_st + 1) st.U).length ≤ S_len :=
    (Decision.length_encodeIntPoly_le _ hb.2.2.2.2.2.2.2.2.1).trans hPS
  have hV_len : (Decision.encodeIntPoly (D_st + 1) st.V).length ≤ S_len :=
    (Decision.length_encodeIntPoly_le _ hb.2.2.2.2.2.2.2.2.2.2.1).trans hPS
  have hc_len : (Decision.encodeNat st.c).length ≤ S_len :=
    (Decision.length_encodeNat_le_of_le hb.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (hP_pos.trans hPS)
  have hP0_len : (Decision.encodeIntPoly (D_st + 1) st.P_cof0).length ≤ S_len :=
    (Decision.length_encodeIntPoly_le _ hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans hPS
  have hP1_len : (Decision.encodeIntPoly (D_st + 1) st.P_cof1).length ≤ S_len :=
    (Decision.length_encodeIntPoly_le _ hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1).trans hPS
  have hcd_len : (Decision.encodeNat st.c_div).length ≤ S_len :=
    (Decision.length_encodeNat_le_of_le hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2).trans (hP_pos.trans hPS)
  unfold VerifiersB.encodeSturmData
  simp only [length_pair]
  omega

private def certDstPoly : Polynomial ℕ :=
  Polynomial.C 2 * VerifiersB.certDegMaxPoly + Polynomial.X * Polynomial.X + Polynomial.X + Polynomial.C 2

private def certN2Poly : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 1

private def certPmaxPoly : Polynomial ℕ :=
  (certDstPoly + Polynomial.C 2) * (Polynomial.C 2 * VerifiersB.certMainWidthPoly + Polynomial.C 6)

private def certSturmLenPoly : Polynomial ℕ :=
  Polynomial.C 21 * ((VerifiersB.certDegMaxPoly + Polynomial.C 2) * (Polynomial.C 2 * certPmaxPoly + Polynomial.C 2)) +
    Polynomial.C 20

private def certMatMaxPoly : Polynomial ℕ :=
  Polynomial.X * (Polynomial.C 2 * (Polynomial.X *
    (Polynomial.C 2 * (VerifiersB.certMainWidthPoly + Polynomial.C 2) + Polynomial.C 2)) + Polynomial.C 2)

private def certSub1ElemPoly : Polynomial ℕ :=
  Polynomial.C 4 * certPmaxPoly + VerifiersB.certMainWidthPoly + Polynomial.C 5

private def certSub1Poly : Polynomial ℕ :=
  Polynomial.C 21 * (certMatMaxPoly + certN2Poly * (Polynomial.C 2 * certSub1ElemPoly + Polynomial.C 2) +
    certPmaxPoly + VerifiersB.certMainWidthPoly + Polynomial.C 5) + Polynomial.C 20

private def certSub2Poly : Polynomial ℕ :=
  Polynomial.C 11 * (Polynomial.X + certMatMaxPoly + VerifiersB.certMainWidthPoly + Polynomial.C 1) +
    Polynomial.C 10

private def certSub3ElemPoly : Polynomial ℕ :=
  Polynomial.C 17 * (certPmaxPoly + VerifiersB.certMainWidthPoly + certSturmLenPoly +
    Polynomial.X * (Polynomial.C 2 * certPmaxPoly + Polynomial.C 2)) + Polynomial.C 16

private def certSub3Poly : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + Polynomial.X * (Polynomial.C 2 * certSub3ElemPoly + Polynomial.C 2) +
    Polynomial.C 2

private def certSub4ElemPoly : Polynomial ℕ :=
  Polynomial.C 33 * (Polynomial.C 1 + Polynomial.X + certPmaxPoly + VerifiersB.certMainWidthPoly +
    certSturmLenPoly) + Polynomial.C 32

private def certSub4Poly : Polynomial ℕ :=
  Polynomial.X * (Polynomial.C 2 * certSub4ElemPoly + Polynomial.C 2)

private def certSub5Poly : Polynomial ℕ :=
  Polynomial.C 5 * (certMatMaxPoly + VerifiersB.certMainWidthPoly + Polynomial.C 1 +
    Polynomial.X * (Polynomial.C 2 * (VerifiersB.certMainWidthPoly + Polynomial.C 2) + Polynomial.C 2)) +
    Polynomial.C 4

/-- Explicit `Polynomial ℕ` upper bound on `(encodeProp68CertWord n r D_max (normalizeCertRoots C)).length`. -/
def certWordBitsPoly : Polynomial ℕ :=
  Polynomial.C 2 * (certSub1Poly + certSub2Poly + certSub3Poly + certSub4Poly + certSub5Poly) +
    Polynomial.C 8

private lemma cert_mat_le {L W a b : ℕ} (M : Matrix (Fin a) (Fin b) ℤ)
    (hW_eq : W = VerifiersB.certMainWidthPoly.eval L) (ha : a ≤ L) (hb : b ≤ L)
    (hc : ∀ i j, (M i j).natAbs ≤ 2 ^ W) :
    (AlgebraicOrbits.encodeFinMatrix Decision.encodeInt M).length ≤ certMatMaxPoly.eval L := by
  refine (length_encodeFinMatrix_le (fun i j => Decision.length_encodeInt_le_of_le (hc i j))).trans ?_
  dsimp only [certMatMaxPoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, ← hW_eq]
  exact Nat.mul_le_mul ha (Nat.add_le_add_right (Nat.mul_le_mul_left 2
    (Nat.mul_le_mul hb (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (le_refl _)) 2))) 2)

private lemma cert_sturm_le' {n L : ℕ} (hn : n ≤ L) (st : VerifiersB.SturmData)
    (hst : st.BoundedBy (VerifiersB.certDegMaxPoly.eval L) (VerifiersB.certMainWidthPoly.eval L)) :
    (VerifiersB.encodeSturmData (p65SturmDeg n (VerifiersB.certDegMaxPoly.eval L)) st).length ≤
      certSturmLenPoly.eval L := by
  have hD : VerifiersB.certDegMaxPoly.eval L ≤ p65SturmDeg n (VerifiersB.certDegMaxPoly.eval L) := by
    dsimp [p65SturmDeg]; omega
  have hDst : p65SturmDeg n (VerifiersB.certDegMaxPoly.eval L) ≤ certDstPoly.eval L := by
    dsimp [p65SturmDeg, certDstPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  refine (length_encodeSturmData_le hD hst).trans ?_
  dsimp only [certSturmLenPoly, certPmaxPoly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have hmul : (VerifiersB.certDegMaxPoly.eval L + 2) *
      (2 * ((p65SturmDeg n (VerifiersB.certDegMaxPoly.eval L) + 2) *
        (2 * VerifiersB.certMainWidthPoly.eval L + 6)) + 2) ≤
      (VerifiersB.certDegMaxPoly.eval L + 2) *
      (2 * ((certDstPoly.eval L + 2) * (2 * VerifiersB.certMainWidthPoly.eval L + 6)) + 2) :=
    Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right _ (by omega))) 2)
  omega

private lemma cert_width_le (L : ℕ) :
    matrixWidthPoly.eval L ≤ VerifiersB.certMainWidthPoly.eval L ∧
    VerifiersB.tightWidthPoly.eval L ≤ VerifiersB.certMainWidthPoly.eval L ∧
    boxWidthPoly.eval L ≤ VerifiersB.certMainWidthPoly.eval L ∧
    periodBitsPoly.eval L ≤ VerifiersB.certMainWidthPoly.eval L ∧
    VerifiersB.rootIntervalWidthPoly.eval L ≤ VerifiersB.certMainWidthPoly.eval L ∧
    16 ≤ VerifiersB.certMainWidthPoly.eval L := by
  dsimp only [VerifiersB.certMainWidthPoly]
  simp only [Polynomial.eval_add, Polynomial.eval_C]
  omega

private lemma cert_dst_ge (L : ℕ) :
    L ^ 2 ≤ certDstPoly.eval L ∧ L ≤ certDstPoly.eval L ∧
    VerifiersB.certDegMaxPoly.eval L ≤ certDstPoly.eval L ∧
    max 1 (2 * L ^ 2) ≤ certDstPoly.eval L := by
  dsimp only [certDstPoly, VerifiersB.certDegMaxPoly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  refine ⟨by nlinarith, by nlinarith, by omega, ?_⟩
  rcases Nat.eq_zero_or_pos L with rfl | hpos
  · simp
  · have : 1 ≤ 2 * L ^ 2 := by nlinarith
    rw [max_eq_right this]
    nlinarith

private lemma cert_poly_le {L W Pmax d : ℕ} (p : ℤ[X])
    (hd : d ≤ certDstPoly.eval L)
    (hPmax : Pmax = (certDstPoly.eval L + 2) * (2 * W + 6))
    (hc : ∀ k, (p.coeff k).natAbs ≤ 2 ^ W) :
    (Decision.encodeIntPoly d p).length ≤ Pmax := by
  rw [hPmax]
  exact (Decision.length_encodeIntPoly_le p hc).trans (Nat.mul_le_mul_right _ (by omega))

private lemma le_certN2Poly {n L : ℕ} (hn : n ≤ L) : n ≤ certN2Poly.eval L := by
  simp only [certN2Poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]
  nlinarith

private lemma mask_le_certMatMaxPoly {r L W : ℕ} (hr : r ≤ L)
    (hW : W = VerifiersB.certMainWidthPoly.eval L)
    {v : Fin r → Bool} :
    (AlgebraicOrbits.encodeFinVec Arith.boolWord v).length ≤ certMatMaxPoly.eval L := by
  have h1 : (AlgebraicOrbits.encodeFinVec Arith.boolWord v).length ≤ r * (2 * 1 + 2) :=
    AlgebraicOrbits.length_encodeFinVec_le (fun _ => Arith.length_boolWord_le _)
  dsimp only [certMatMaxPoly]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, ← hW]
  rcases Nat.eq_zero_or_pos L with rfl | hLpos
  · have hr0 : r = 0 := by omega
    simpa [hr0] using h1
  · have h4 : 4 ≤ 2 * (L * (2 * (W + 2) + 2)) + 2 := by nlinarith
    exact h1.trans (Nat.mul_le_mul hr h4)

private lemma length_pair_bound {x y : Word} {A B : ℕ} (hx : x.length ≤ A) (hy : y.length ≤ B) :
    (pair x y).length ≤ 2 * A + B + 2 := by
  rw [length_pair]; omega

private lemma length_encodeFinVec_id_le {a B : ℕ} {f : Fin a → Word}
    (hf : ∀ i : Fin a, (f i).length ≤ B) :
    (AlgebraicOrbits.encodeFinVec f (fun i => i)).length ≤ a * (2 * B + 2) :=
  AlgebraicOrbits.length_encodeFinVec_le (enc := f) (v := fun i => i) hf

private lemma length_encodeSub1_le {n r L W : ℕ} {P : Rows n r}
    {C : VerifiersB.Prop68Cert n r} (hL : L = (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hW_eq : W = VerifiersB.certMainWidthPoly.eval L) (h : C.Bounded P) :
    (encodeSub1 n r C).length ≤ certSub1Poly.eval L := by
  have hconv := Decision.encodePackedRows_converse_bounds P
  dsimp only at hconv
  rw [← hL] at hconv
  have hn_L : n ≤ L := hconv.1
  have hr_L : r ≤ L := hconv.2.1
  have hW := cert_width_le L
  have hD := cert_dst_ge L
  unfold VerifiersB.Prop68Cert.Bounded at h
  dsimp only at h
  rw [← hL, ← hW_eq] at h
  rw [← hW_eq] at hW
  have hPmax_eq : certPmaxPoly.eval L = (certDstPoly.eval L + 2) * (2 * W + 6) := by
    dsimp only [certPmaxPoly]; simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, ← hW_eq]
  have hP_pos : W + 1 ≤ certPmaxPoly.eval L := by
    rw [hPmax_eq]
    have h1 : 2 * (2 * W + 6) ≤ (certDstPoly.eval L + 2) * (2 * W + 6) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hn2_L : n ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hn_L 2
  have hN2_le : max 1 (2 * n ^ 2) ≤ certN2Poly.eval L := by
    simp only [certN2Poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hPoly : ∀ (d : ℕ) (p : ℤ[X]), d ≤ certDstPoly.eval L →
      (∀ k, (p.coeff k).natAbs ≤ 2 ^ W) → (Decision.encodeIntPoly d p).length ≤ certPmaxPoly.eval L :=
    fun d p hd hc => cert_poly_le p hd hPmax_eq hc
  rcases h with ⟨hM_bd, hv_bd, _, _, _, _, _, hΦA_c, _, hΦF_c, hcyc,
    _, hUAF_c, _, hVAF_c, _, hcAF_bd, hUcyc, _, _, _, _, _, _, _, _, _⟩
  have hM_len := cert_mat_le C.M_mat hW_eq hn_L hn_L
    (fun i j => (hM_bd i j).trans (Nat.pow_le_pow_right (by decide) hW.1))
  have hMask_len := mask_le_certMatMaxPoly hr_L hW_eq (v := C.tightMask)
  have hv_len : (AlgebraicOrbits.encodeFinVec (AlgebraicOrbits.encodeFinVec Decision.encodeInt)
      C.v_loose).length ≤ certMatMaxPoly.eval L := by
    have h1 := AlgebraicOrbits.length_encodeFinVec_le (a := r) (B := n * (2 * (W + 2) + 2))
      (enc := AlgebraicOrbits.encodeFinVec Decision.encodeInt) (v := C.v_loose)
      (fun i => AlgebraicOrbits.length_encodeFinVec_le (fun j =>
        Decision.length_encodeInt_le_of_le ((hv_bd i j).trans (Nat.pow_le_pow_right (by decide) hW.2.1))))
    refine h1.trans ?_
    dsimp only [certMatMaxPoly]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X, ← hW_eq]
    exact Nat.mul_le_mul hr_L (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul_right _ hn_L)) 2)
  have hΦA_len := hPoly n C.Φ_A (hn_L.trans hD.2.1) hΦA_c
  have hΦF_len := hPoly n C.Φ_F (hn_L.trans hD.2.1) hΦF_c
  have hP_sub : certPmaxPoly.eval L ≤ certSub1ElemPoly.eval L := by
    dsimp only [certSub1ElemPoly]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
  have hn_N2 := le_certN2Poly hn_L
  have hCycDeg_len : (AlgebraicOrbits.encodeFinVec unary C.cycDegs).length ≤
      certN2Poly.eval L * (2 * certSub1ElemPoly.eval L + 2) := by
    have h1 : (AlgebraicOrbits.encodeFinVec unary C.cycDegs).length ≤ n * (2 * max 1 (2 * n ^ 2) + 2) := by
      refine AlgebraicOrbits.length_encodeFinVec_le (fun i => ?_)
      rw [length_unary]; exact (hcyc i).1
    have hN2_sub : max 1 (2 * n ^ 2) ≤ certSub1ElemPoly.eval L := by
      have hP1 : L ^ 2 ≤ certPmaxPoly.eval L := by
        rw [hPmax_eq]
        have h12 : 1 ≤ 2 * W + 6 := by omega
        exact hD.1.trans ((Nat.le_mul_of_pos_right _ h12).trans (Nat.mul_le_mul_right _ (by omega)))
      dsimp only [certSub1ElemPoly]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]; omega
    exact h1.trans (Nat.mul_le_mul hn_N2 (by omega))
  have hCycFac_len : (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly n) C.cycFacs).length ≤
      certN2Poly.eval L * (2 * certSub1ElemPoly.eval L + 2) :=
    (AlgebraicOrbits.length_encodeFinVec_le (B := certPmaxPoly.eval L)
      (fun i => hPoly n _ (hn_L.trans hD.2.1) (hcyc i).2.2.1)).trans
      (Nat.mul_le_mul hn_N2 (by omega))
  have hCycQuot_len : (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly (max 1 (2 * n ^ 2)))
      C.cycQuots).length ≤ certN2Poly.eval L * (2 * certSub1ElemPoly.eval L + 2) :=
    (AlgebraicOrbits.length_encodeFinVec_le (B := certPmaxPoly.eval L)
      (fun i => hPoly (max 1 (2 * n ^ 2)) _ (by omega) (hcyc i).2.2.2.2)).trans
      (Nat.mul_le_mul hn_N2 (by omega))
  have hAF_len : (pair (Decision.encodeIntPoly n C.U_AF)
      (pair (Decision.encodeIntPoly n C.V_AF) (Decision.encodeNat C.c_AF))).length ≤
      certSub1ElemPoly.eval L := by
    have hU := hPoly n _ (hn_L.trans hD.2.1) hUAF_c
    have hV := hPoly n _ (hn_L.trans hD.2.1) hVAF_c
    have hc := Decision.length_encodeNat_le_of_le hcAF_bd
    simp only [length_pair]
    dsimp only [certSub1ElemPoly]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, ← hW_eq]
    omega
  have hCycBez_len : (AlgebraicOrbits.encodeFinVec
      (fun m_i : Fin (max 1 (2 * n ^ 2)) =>
        pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (C.U_cyc m_i))
          (pair (Decision.encodeIntPoly (max 1 (2 * n ^ 2)) (C.V_cyc m_i))
            (Decision.encodeNat (C.c_cyc m_i))))
      (fun m_i => m_i)).length ≤ certN2Poly.eval L * (2 * certSub1ElemPoly.eval L + 2) := by
    refine (AlgebraicOrbits.length_encodeFinVec_le (B := certSub1ElemPoly.eval L) fun m_i => ?_).trans
      (Nat.mul_le_mul_right _ hN2_le)
    have hU := hPoly (max 1 (2 * n ^ 2)) _ (by omega) (hUcyc m_i).2.1
    have hV := hPoly (max 1 (2 * n ^ 2)) _ (by omega) (hUcyc m_i).2.2.2.1
    have hc := Decision.length_encodeNat_le_of_le (hUcyc m_i).2.2.2.2.2
    simp only [length_pair]
    dsimp only [certSub1ElemPoly]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, ← hW_eq]
    omega
  have h2AF_le_N : 2 * certSub1ElemPoly.eval L ≤
      certN2Poly.eval L * (2 * certSub1ElemPoly.eval L + 2) := by
    have hN2_pos : 1 ≤ certN2Poly.eval L := by
      simp only [certN2Poly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]; omega
    exact (by omega : 2 * certSub1ElemPoly.eval L ≤ 1 * (2 * certSub1ElemPoly.eval L + 2)).trans
      (Nat.mul_le_mul_right _ hN2_pos)
  unfold encodeSub1
  refine (length_pair_bound hM_len (length_pair_bound hMask_len (length_pair_bound hv_len
    (length_pair_bound hΦA_len (length_pair_bound hΦF_len (length_pair_bound hCycDeg_len
      (length_pair_bound hCycFac_len (length_pair_bound hCycQuot_len
        (length_pair_bound hAF_len hCycBez_len))))))))).trans ?_
  dsimp only [certSub1Poly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, ← hW_eq]
  omega

private lemma length_encodeSub2_le {n r L W : ℕ} {P : Rows n r}
    {C : VerifiersB.Prop68Cert n r} (hL : L = (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hW_eq : W = VerifiersB.certMainWidthPoly.eval L) (h : C.Bounded P) :
    (encodeSub2 n r C).length ≤ certSub2Poly.eval L := by
  have hn_L := (Decision.encodePackedRows_converse_bounds P).1
  rw [← hL] at hn_L
  unfold VerifiersB.Prop68Cert.Bounded at h
  dsimp only at h
  rw [← hL, ← hW_eq] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hCbas_bd, hCinv_bd, _, hcC_bd, _, _, _, _⟩
  have hbas := cert_mat_le C.C_bas hW_eq hn_L hn_L hCbas_bd
  have hinv := cert_mat_le C.C_inv hW_eq hn_L hn_L hCinv_bd
  have hc := Decision.length_encodeNat_le_of_le hcC_bd
  unfold encodeSub2
  simp only [length_pair, length_unary]
  dsimp only [certSub2Poly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← hW_eq]
  omega

private lemma length_encodeSub3_le {n r L W D_max : ℕ} {P : Rows n r}
    {C : VerifiersB.Prop68Cert n r} (hL : L = (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hW_eq : W = VerifiersB.certMainWidthPoly.eval L)
    (hD_eq : D_max = VerifiersB.certDegMaxPoly.eval L) (h : C.Bounded P) :
    (encodeSub3 n r D_max (normalizeCertRoots C)).length ≤ certSub3Poly.eval L := by
  have hn_L := (Decision.encodePackedRows_converse_bounds P).1
  rw [← hL] at hn_L
  have hW := cert_width_le L
  have hD := cert_dst_ge L
  rw [← hW_eq] at hW
  rw [← hD_eq] at hD
  have hPmax_eq : certPmaxPoly.eval L = (certDstPoly.eval L + 2) * (2 * W + 6) := by
    dsimp only [certPmaxPoly]; simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, ← hW_eq]
  have hPoly : ∀ (d : ℕ) (p : ℤ[X]), d ≤ certDstPoly.eval L →
      (∀ k, (p.coeff k).natAbs ≤ 2 ^ W) → (Decision.encodeIntPoly d p).length ≤ certPmaxPoly.eval L :=
    fun d p hd hc => cert_poly_le p hd hPmax_eq hc
  have hSturm : ∀ st : VerifiersB.SturmData, st.BoundedBy D_max W →
      (VerifiersB.encodeSturmData (p65SturmDeg n D_max) st).length ≤ certSturmLenPoly.eval L := by
    intro st hst; rw [hD_eq, hW_eq] at hst; rw [hD_eq]; exact cert_sturm_le' hn_L st hst
  unfold VerifiersB.Prop68Cert.Bounded at h
  dsimp only at h
  rw [← hL, ← hW_eq, ← hD_eq] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hm_le, hroots, _, _⟩
  have helem : ∀ idx : Fin n,
      (pair (Decision.encodeIntPoly n ((normalizeCertRoots C).roots_p idx))
        (pair (Decision.encodeIntPoly n ((normalizeCertRoots C).roots_q idx))
          (pair (Decision.encodeRat ((normalizeCertRoots C).roots_a idx))
            (pair (Decision.encodeRat ((normalizeCertRoots C).roots_b idx))
              (pair (VerifiersB.encodeSturmData (p65SturmDeg n D_max) ((normalizeCertRoots C).roots_W idx))
                (pair (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max)
                    ((normalizeCertRoots C).roots_w_poly idx))
                  (pair (Decision.encodeIntPoly D_max ((normalizeCertRoots C).roots_d_poly idx))
                    (pair (VerifiersB.encodeSturmData (p65SturmDeg n D_max) ((normalizeCertRoots C).roots_d_W idx))
                      (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max)
                        ((normalizeCertRoots C).roots_eq_quots idx)))))))))).length ≤
      certSub3ElemPoly.eval L := by
    intro idx
    have hp_len : (Decision.encodeIntPoly n ((normalizeCertRoots C).roots_p idx)).length ≤ certPmaxPoly.eval L :=
      hPoly n _ (hn_L.trans hD.2.1) fun k => by dsimp only [normalizeCertRoots]; split_ifs with hidx; exact (hroots idx hidx).2.2.1 k; simp
    have hq_len : (Decision.encodeIntPoly n ((normalizeCertRoots C).roots_q idx)).length ≤ certPmaxPoly.eval L :=
      hPoly n _ (hn_L.trans hD.2.1) fun k => by dsimp only [normalizeCertRoots]; split_ifs with hidx; exact (hroots idx hidx).2.2.2.2.1 k; simp
    have ha_len : (Decision.encodeRat ((normalizeCertRoots C).roots_a idx)).length ≤ W := by
      dsimp only [normalizeCertRoots]; split_ifs with hidx
      · exact (hroots idx hidx).2.2.2.2.2.2.2.1.trans hW.2.2.2.2.1
      · exact length_encodeRat_zero_le.trans hW.2.2.2.2.2
    have hb_len : (Decision.encodeRat ((normalizeCertRoots C).roots_b idx)).length ≤ W := by
      dsimp only [normalizeCertRoots]; split_ifs with hidx
      · exact (hroots idx hidx).2.2.2.2.2.2.2.2.1.trans hW.2.2.2.2.1
      · exact length_encodeRat_zero_le.trans hW.2.2.2.2.2
    have hW_len : (VerifiersB.encodeSturmData (p65SturmDeg n D_max) ((normalizeCertRoots C).roots_W idx)).length ≤ certSturmLenPoly.eval L :=
      hSturm _ (by dsimp only [normalizeCertRoots]; split_ifs with hidx; exact (hroots idx hidx).2.2.2.2.2.2.2.2.2.1; exact emptySturmData_boundedBy D_max W)
    have hw_len : (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) ((normalizeCertRoots C).roots_w_poly idx)).length ≤ L * (2 * certPmaxPoly.eval L + 2) :=
      (AlgebraicOrbits.length_encodeFinVec_le (B := certPmaxPoly.eval L) fun l => hPoly D_max _ hD.2.2.1 fun k => by
        dsimp only [normalizeCertRoots]; split_ifs with hidx; exact ((hroots idx hidx).2.2.2.2.2.2.2.2.2.2.1 l).2 k; simp).trans (Nat.mul_le_mul_right _ hn_L)
    have hd_len : (Decision.encodeIntPoly D_max ((normalizeCertRoots C).roots_d_poly idx)).length ≤ certPmaxPoly.eval L :=
      hPoly D_max _ hD.2.2.1 fun k => by dsimp only [normalizeCertRoots]; split_ifs with hidx; exact (hroots idx hidx).2.2.2.2.2.2.2.2.2.2.2.2.1 k; simp
    have hdW_len : (VerifiersB.encodeSturmData (p65SturmDeg n D_max) ((normalizeCertRoots C).roots_d_W idx)).length ≤ certSturmLenPoly.eval L :=
      hSturm _ (by dsimp only [normalizeCertRoots]; split_ifs with hidx; exact (hroots idx hidx).2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact emptySturmData_boundedBy D_max W)
    have heq_len : (AlgebraicOrbits.encodeFinVec (Decision.encodeIntPoly D_max) ((normalizeCertRoots C).roots_eq_quots idx)).length ≤ L * (2 * certPmaxPoly.eval L + 2) :=
      (AlgebraicOrbits.length_encodeFinVec_le (B := certPmaxPoly.eval L) fun i => hPoly D_max _ hD.2.2.1 fun k => by
        dsimp only [normalizeCertRoots]; split_ifs with hidx; exact ((hroots idx hidx).2.2.2.2.2.2.2.2.2.2.2.2.2.2 i).2 k; simp).trans (Nat.mul_le_mul_right _ hn_L)
    simp only [length_pair]
    dsimp only [certSub3ElemPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← hW_eq]
    omega
  have hvec := (length_encodeFinVec_id_le helem).trans (Nat.mul_le_mul_right _ hn_L)
  unfold encodeSub3
  simp only [length_pair, length_unary]
  dsimp only [certSub3Poly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hm_L : (normalizeCertRoots C).m_roots ≤ L := by dsimp [normalizeCertRoots]; omega
  omega

private lemma length_encodeSub4_le {n r L W D_max : ℕ} {P : Rows n r}
    {C : VerifiersB.Prop68Cert n r} (hL : L = (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hW_eq : W = VerifiersB.certMainWidthPoly.eval L)
    (hD_eq : D_max = VerifiersB.certDegMaxPoly.eval L) (h : C.Bounded P) :
    (encodeSub4 n r D_max C).length ≤ certSub4Poly.eval L := by
  have hconv := Decision.encodePackedRows_converse_bounds P
  dsimp only at hconv
  rw [← hL] at hconv
  have hn_L := hconv.1
  have hr_L := hconv.2.1
  have hD := cert_dst_ge L
  rw [← hD_eq] at hD
  have hnn_L : n * n ≤ L ^ 2 := by simpa [sq] using Nat.mul_le_mul hn_L hn_L
  have hPmax_eq : certPmaxPoly.eval L = (certDstPoly.eval L + 2) * (2 * W + 6) := by
    dsimp only [certPmaxPoly]; simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, ← hW_eq]
  have hPoly : ∀ (d : ℕ) (p : ℤ[X]), d ≤ certDstPoly.eval L →
      (∀ k, (p.coeff k).natAbs ≤ 2 ^ W) → (Decision.encodeIntPoly d p).length ≤ certPmaxPoly.eval L :=
    fun d p hd hc => cert_poly_le p hd hPmax_eq hc
  have hSturm : ∀ st : VerifiersB.SturmData, st.BoundedBy D_max W →
      (VerifiersB.encodeSturmData (p65SturmDeg n D_max) st).length ≤ certSturmLenPoly.eval L := by
    intro st hst; rw [hD_eq, hW_eq] at hst; rw [hD_eq]; exact cert_sturm_le' hn_L st hst
  unfold VerifiersB.Prop68Cert.Bounded at h
  dsimp only at h
  rw [← hL, ← hW_eq, ← hD_eq] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrows, _⟩
  have helem : ∀ j : Fin r,
      (pair (Arith.boolWord (C.σ_isE j))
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
                              (pair (VerifiersB.encodeSturmData (p65SturmDeg n D_max) (C.W_Krest_int j))
                                (pair (VerifiersB.encodeSturmData (p65SturmDeg n D_max) (C.W_Krest_ray j))
                                  (pair (VerifiersB.encodeSturmData (p65SturmDeg n D_max) (C.W_Keq_int j))
                                    (pair (VerifiersB.encodeSturmData (p65SturmDeg n D_max) (C.W_Keq_ray j))
                                      (VerifiersB.encodeSturmData (p65SturmDeg n D_max) (C.W_in_pos j)))))))))))))))))).length ≤
      certSub4ElemPoly.eval L := by
    intro j
    rcases hrows j with ⟨_, hψc, _, hψrc, _, hψec, _, hψqc, _, hUc, _, hVc, _, hcsqc,
      _, hKrc, _, hKec, hW1, hW2, hW3, hW4, hW5⟩
    have hb_len := Arith.length_boolWord_le (C.σ_isE j)
    have hri_len : (unary (C.σ_rootIdx j).val).length ≤ L := by
      rw [length_unary]; exact ((C.σ_rootIdx j).isLt.le).trans hn_L
    have hord_len : (unary (C.σ_order j).val).length ≤ L := by
      rw [length_unary]; exact ((C.σ_order j).isLt.le).trans hn_L
    have hψ_len := hPoly n _ (hn_L.trans hD.2.1) hψc; have hψr_len := hPoly n _ (hn_L.trans hD.2.1) hψrc
    have hψe_len := hPoly n _ (hn_L.trans hD.2.1) hψec; have hψq_len := hPoly D_max _ hD.2.2.1 hψqc
    have hU_len := hPoly n _ (hn_L.trans hD.2.1) hUc; have hV_len := hPoly n _ (hn_L.trans hD.2.1) hVc
    have hcsq_len := Decision.length_encodeNat_le_of_le hcsqc
    have hKr_len := hPoly (n * n) _ (hnn_L.trans hD.1) hKrc; have hKe_len := hPoly (n * n) _ (hnn_L.trans hD.1) hKec
    have hW1' := hSturm _ hW1; have hW2' := hSturm _ hW2; have hW3' := hSturm _ hW3
    have hW4' := hSturm _ hW4; have hW5' := hSturm _ hW5
    refine (length_pair_bound hb_len (length_pair_bound hri_len (length_pair_bound hord_len
      (length_pair_bound hψ_len (length_pair_bound hψr_len (length_pair_bound hψe_len
        (length_pair_bound hψq_len (length_pair_bound hU_len (length_pair_bound hV_len
          (length_pair_bound hcsq_len (length_pair_bound hKr_len (length_pair_bound hKe_len
            (length_pair_bound hW1' (length_pair_bound hW2' (length_pair_bound hW3'
              (length_pair_bound hW4' hW5')))))))))))))))).trans ?_
    dsimp only [certSub4ElemPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← hW_eq]
    omega
  have hvec := (length_encodeFinVec_id_le helem).trans (Nat.mul_le_mul_right _ hr_L)
  unfold encodeSub4
  exact hvec.trans_eq (by
    dsimp only [certSub4Poly]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X])

private lemma length_encodeSub5_le {n r L W : ℕ} {P : Rows n r}
    {C : VerifiersB.Prop68Cert n r} (hL : L = (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hW_eq : W = VerifiersB.certMainWidthPoly.eval L) (h : C.Bounded P) :
    (encodeSub5 n r C).length ≤ certSub5Poly.eval L := by
  have hconv := Decision.encodePackedRows_converse_bounds P
  dsimp only at hconv
  rw [← hL] at hconv
  have hn_L := hconv.1
  have hr_L := hconv.2.1
  have hW := cert_width_le L
  rw [← hW_eq] at hW
  unfold VerifiersB.Prop68Cert.Bounded at h
  dsimp only at h
  rw [← hL, ← hW_eq] at h
  rcases h with ⟨_, _, ha_in, _, _, hs_len, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hx_bd⟩
  have ha_len := cert_mat_le (M := (C.a_lbl : Matrix (Fin n) (Fin r) ℤ)) hW_eq hn_L hr_L
    (fun j i => (ha_in j i).trans (Nat.pow_le_pow_right (by decide) hW.2.2.1))
  have hs_len' : (Decision.encodeNat C.s_per).length ≤ W := hs_len.trans hW.2.2.2.1
  have hx_len : (AlgebraicOrbits.encodeFinVec Decision.encodeInt C.x_init).length ≤
      L * (2 * (W + 2) + 2) :=
    (AlgebraicOrbits.length_encodeFinVec_le fun i => Decision.length_encodeInt_le_of_le (hx_bd i)).trans
      (Nat.mul_le_mul_right _ hn_L)
  unfold encodeSub5
  simp only [length_pair]
  dsimp only [certSub5Poly]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← hW_eq]
  omega

theorem length_encodeProp68CertWord_normalize_le {n r : ℕ} {P : Rows n r}
    {C : VerifiersB.Prop68Cert n r} (h : C.Bounded P) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    (encodeProp68CertWord n r (VerifiersB.certDegMaxPoly.eval L) (normalizeCertRoots C)).length ≤
      certWordBitsPoly.eval L := by
  intro L
  dsimp only [L]
  have h1 := length_encodeSub1_le rfl rfl (normalizeCertRoots_bounded h)
  have h2 := length_encodeSub2_le rfl rfl (normalizeCertRoots_bounded h)
  have h3 := length_encodeSub3_le rfl rfl rfl h
  have h4 := length_encodeSub4_le rfl rfl rfl (normalizeCertRoots_bounded h)
  have h5 := length_encodeSub5_le rfl rfl (normalizeCertRoots_bounded h)
  unfold encodeProp68CertWord certWordBitsPoly
  simp only [length_pair, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  omega

end CertShapeAndLength

end SLC.Unconditional.P65
end
