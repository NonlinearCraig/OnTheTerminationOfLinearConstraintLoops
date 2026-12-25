import SLC.Unconditional.PolyTimeKit
import SLC.Paper.DecisionComplexity
import SLC.Paper.AlgebraicOrbitsComplexity
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Polynomial-Time Binary Arithmetic, Codecs, and Rational Linear Algebra

Built purely from `PolyTimeKit` (`SLC.Unconditional.PolyTimeKit`) with zero Turing-machine
tape manipulation:
1. Derived `PolyTimeKit` combinators, boolean/tuple helpers, and canonical `encodeList` operations.
2. Canonical `ℕ`, `ℤ`, `ℚ` codecs and exact polynomial-time binary arithmetic.
3. Exact polynomial-time rational linear algebra (`ratRREFWord`, `ratRankWord`, `ratDetWord`,
   `intDetWord`, `ratSolveLinearWord`) via Edmonds's RREF subdeterminant bound.
-/

namespace SLC.Unconditional.Arith

open SLC.Complexity
open SLC.Complexity.Decision
open SLC.Complexity.AlgebraicOrbits

/-! ## 0. `TMPolyTime` and `TMPolyBound` helpers -/

theorem tmpoly_congr {f g : Word → Word} (h : ∀ x, f x = g x) (hf : TMPolyTime f) :
    TMPolyTime g :=
  _root_.Complexity.polyTime_congr h hf

theorem tmpoly_length_bound {f : Word → Word} (hf : TMPolyTime f) :
    ∃ c k, ∀ x, (f x).length ≤ _root_.Complexity.powerBound c k x.length :=
  _root_.Complexity.polyTime_output_length hf

theorem polyBound_const (c : ℕ) : TMPolyBound (fun _ => c) :=
  _root_.Complexity.PolynomialBound.constant c

theorem polyBound_id : TMPolyBound (fun n => n) :=
  _root_.Complexity.PolynomialBound.identity

theorem polyBound_weaken {f g : ℕ → ℕ} (h : TMPolyBound g) (hle : ∀ n, f n ≤ g n) :
    TMPolyBound f :=
  _root_.Complexity.PolynomialBound.weaken h hle

theorem polyBound_add {f g : ℕ → ℕ} (hf : TMPolyBound f) (hg : TMPolyBound g) :
    TMPolyBound (fun n => f n + g n) :=
  _root_.Complexity.PolynomialBound.add hf hg

theorem polyBound_mul {f g : ℕ → ℕ} (hf : TMPolyBound f) (hg : TMPolyBound g) :
    TMPolyBound (fun n => f n * g n) :=
  _root_.Complexity.PolynomialBound.mul hf hg

theorem polyBound_pow {f : ℕ → ℕ} (hf : TMPolyBound f) (k : ℕ) :
    TMPolyBound (fun n => f n ^ k) :=
  _root_.Complexity.PolynomialBound.pow hf k

theorem polyBound_power (c k : ℕ) : TMPolyBound (_root_.Complexity.powerBound c k) :=
  _root_.Complexity.PolynomialBound.power c k

theorem polyBound_comp {f g : ℕ → ℕ} (hf : TMPolyBound f) (hg : TMPolyBound g) :
    TMPolyBound (fun n => f (g n)) :=
  _root_.Complexity.PolynomialBound.comp hf hg

theorem polyBound_constMul (c : ℕ) {f : ℕ → ℕ} (hf : TMPolyBound f) :
    TMPolyBound (fun n => c * f n) :=
  polyBound_mul (polyBound_const c) hf

theorem polyBound_addConst {f : ℕ → ℕ} (hf : TMPolyBound f) (c : ℕ) :
    TMPolyBound (fun n => f n + c) :=
  polyBound_add hf (polyBound_const c)

/-! ## 1. Boolean Helpers, Tuples, Unary Ops, and Canonical `encodeList` Combinators -/

/-- Canonical boolean encoding as `Word`: `[true]` for `true`, `[]` for `false`. -/
def boolWord (b : Bool) : Word :=
  if b then [true] else []

@[simp] theorem boolWord_true : boolWord true = [true] := rfl
@[simp] theorem boolWord_false : boolWord false = [] := rfl

@[simp] theorem not_isEmpty_boolWord (b : Bool) : (!(boolWord b).isEmpty) = b := by
  cases b <;> rfl

@[simp] theorem not_isEmpty_ite_bool (b : Bool) :
    (!(if b then [true] else ([] : Word)).isEmpty) = b := by
  cases b <;> rfl

@[simp] theorem length_boolWord_le (b : Bool) : (boolWord b).length ≤ 1 := by
  cases b <;> simp

/-- Head bit of a word, defaulting to `false` on `[]`. -/
def headBit (x : Word) : Bool :=
  match x with
  | b :: _ => b
  | [] => false

@[simp] theorem headBit_nil : headBit [] = false := rfl
@[simp] theorem headBit_cons (b : Bool) (bs : Word) : headBit (b :: bs) = b := rfl

theorem polyTime_not (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => if (f x).isEmpty then [true] else []) :=
  kit.comp kit.isEmpty hf

theorem polyTime_and (kit : PolyTimeKit) {f g : Word → Word}
    (hf : TMPolyTime f) (hg : TMPolyTime g) :
    TMPolyTime (fun x => if !(f x).isEmpty && !(g x).isEmpty then [true] else []) := by
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hf (kit.ite hg (kit.const [true]) (kit.const [])) (kit.const []))
  cases (f x).isEmpty <;> cases (g x).isEmpty <;> rfl

theorem polyTime_or (kit : PolyTimeKit) {f g : Word → Word}
    (hf : TMPolyTime f) (hg : TMPolyTime g) :
    TMPolyTime (fun x => if !(f x).isEmpty || !(g x).isEmpty then [true] else []) := by
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hf (kit.const [true]) (kit.ite hg (kit.const [true]) (kit.const [])))
  cases (f x).isEmpty <;> cases (g x).isEmpty <;> rfl

theorem polyTime_decide_iff (kit : PolyTimeKit) (P : Word → Prop) [DecidablePred P]
    {f : Word → Word} (hf : TMPolyTime f) (hiff : ∀ x, P x ↔ (!(f x).isEmpty) = true) :
    TMPolyTime (fun x => if P x then [true] else []) := by
  refine tmpoly_congr (fun x => ?_) (kit.ite hf (kit.const [true]) (kit.const []))
  by_cases hp : P x
  · rw [if_pos hp, (hiff x).mp hp]; rfl
  · have hne : (!(f x).isEmpty) = false := by
      cases h : !(f x).isEmpty
      · rfl
      · exact absurd ((hiff x).mpr h) hp
    rw [if_neg hp, hne]; rfl

theorem polyTime_iteEq (kit : PolyTimeKit) {f g t e : Word → Word}
    (hf : TMPolyTime f) (hg : TMPolyTime g) (ht : TMPolyTime t) (he : TMPolyTime e) :
    TMPolyTime (fun x => if f x = g x then t x else e x) := by
  refine tmpoly_congr (fun x => ?_) (kit.ite (kit.wordEq hf hg) ht he)
  by_cases h : f x = g x
  · simp [h]
  · simp [h]

theorem polyTime_iteBool (kit : PolyTimeKit) {c : Word → Bool} {t e : Word → Word}
    (hc : TMPolyTime (fun x => boolWord (c x))) (ht : TMPolyTime t) (he : TMPolyTime e) :
    TMPolyTime (fun x => if c x then t x else e x) := by
  refine tmpoly_congr (fun x => ?_) (kit.ite hc ht he)
  cases c x <;> rfl

theorem polyTime_headBitWord (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => boolWord (headBit (f x))) := by
  refine tmpoly_congr (fun x => ?_)
    (kit.wordEq (kit.comp kit.headBool hf) (kit.const [true]))
  cases f x with
  | nil => rfl
  | cons b bs => cases b <;> rfl

theorem polyTime_consIf (kit : PolyTimeKit) {c : Word → Bool} {f : Word → Word}
    (hc : TMPolyTime (fun x => boolWord (c x))) (hf : TMPolyTime f) :
    TMPolyTime (fun x => c x :: f x) := by
  refine tmpoly_congr (fun x => ?_)
    (polyTime_iteBool kit hc (kit.comp (kit.cons true) hf) (kit.comp (kit.cons false) hf))
  cases c x <;> rfl

/-! ### Tuples (`pair3`, `pair4`, projections, validity checks) -/

abbrev pair3 (a b c : Word) : Word := pair a (pair b c)
abbrev pair4 (a b c d : Word) : Word := pair a (pair b (pair c d))

abbrev fst3 (z : Word) : Word := fst z
abbrev snd3 (z : Word) : Word := fst (sndWord z)
abbrev thd3 (z : Word) : Word := sndWord (sndWord z)

abbrev fst4 (z : Word) : Word := fst z
abbrev snd4 (z : Word) : Word := fst (sndWord z)
abbrev thd4 (z : Word) : Word := fst (sndWord (sndWord z))
abbrev fth4 (z : Word) : Word := sndWord (sndWord (sndWord z))

@[simp] theorem fst3_pair3 (a b c : Word) : fst3 (pair3 a b c) = a := fst_pair a (pair b c)
@[simp] theorem snd3_pair3 (a b c : Word) : snd3 (pair3 a b c) = b := by
  dsimp only [snd3]; rw [sndWord_pair, fst_pair]
@[simp] theorem thd3_pair3 (a b c : Word) : thd3 (pair3 a b c) = c := by
  dsimp only [thd3]; rw [sndWord_pair, sndWord_pair]

@[simp] theorem fst4_pair4 (a b c d : Word) : fst4 (pair4 a b c d) = a := fst_pair a _
@[simp] theorem snd4_pair4 (a b c d : Word) : snd4 (pair4 a b c d) = b := by
  dsimp only [snd4]; rw [sndWord_pair, fst_pair]
@[simp] theorem thd4_pair4 (a b c d : Word) : thd4 (pair4 a b c d) = c := by
  dsimp only [thd4]; rw [sndWord_pair, sndWord_pair, fst_pair]
@[simp] theorem fth4_pair4 (a b c d : Word) : fth4 (pair4 a b c d) = d := by
  dsimp only [fth4]; rw [sndWord_pair, sndWord_pair, sndWord_pair]

@[simp] theorem length_pair3 (a b c : Word) :
    (pair3 a b c).length = 2 * a.length + 2 * b.length + c.length + 4 := by
  simp only [length_pair]; omega

@[simp] theorem length_pair4 (a b c d : Word) :
    (pair4 a b c d).length = 2 * a.length + 2 * b.length + 2 * c.length + d.length + 6 := by
  simp only [length_pair]; omega

theorem polyTime_pair3 (kit : PolyTimeKit) {a b c : Word → Word}
    (ha : TMPolyTime a) (hb : TMPolyTime b) (hc : TMPolyTime c) :
    TMPolyTime (fun x => pair3 (a x) (b x) (c x)) :=
  kit.pair_fun ha (kit.pair_fun hb hc)

theorem polyTime_pair4 (kit : PolyTimeKit) {a b c d : Word → Word}
    (ha : TMPolyTime a) (hb : TMPolyTime b) (hc : TMPolyTime c) (hd : TMPolyTime d) :
    TMPolyTime (fun x => pair4 (a x) (b x) (c x) (d x)) :=
  kit.pair_fun ha (kit.pair_fun hb (kit.pair_fun hc hd))

theorem polyTime_fst3 (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => fst3 (f x)) :=
  kit.comp (g := fst) kit.fst hf

theorem polyTime_snd3 (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => snd3 (f x)) :=
  kit.comp (g := fst) kit.fst (kit.comp (g := sndWord) kit.snd hf)

theorem polyTime_thd3 (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => thd3 (f x)) :=
  kit.comp (g := sndWord) kit.snd (kit.comp (g := sndWord) kit.snd hf)

theorem polyTime_fst4 (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => fst4 (f x)) :=
  kit.comp (g := fst) kit.fst hf

theorem polyTime_snd4 (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => snd4 (f x)) :=
  kit.comp (g := fst) kit.fst (kit.comp (g := sndWord) kit.snd hf)

theorem polyTime_thd4 (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => thd4 (f x)) :=
  kit.comp (g := fst) kit.fst (kit.comp (g := sndWord) kit.snd (kit.comp (g := sndWord) kit.snd hf))

theorem polyTime_fth4 (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => fth4 (f x)) :=
  kit.comp (g := sndWord) kit.snd
    (kit.comp (g := sndWord) kit.snd (kit.comp (g := sndWord) kit.snd hf))

def isPair2 (z : Word) : Bool := (unpair z).isSome

def isPair3 (z : Word) : Bool := (unpair z).isSome && (unpair (sndWord z)).isSome

def isPair4 (z : Word) : Bool :=
  (unpair z).isSome && (unpair (sndWord z)).isSome && (unpair (sndWord (sndWord z))).isSome

theorem isPair3_iff (z : Word) : isPair3 z = true ↔ ∃ a b c, z = pair3 a b c := by
  unfold isPair3
  constructor
  · intro h
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    rcases h with ⟨⟨⟨a, rest⟩, hz⟩, ⟨⟨b, c⟩, hr⟩⟩
    have h1 := pair_of_unpair hz
    subst h1
    simp only [sndWord_pair] at hr
    have h2 := pair_of_unpair hr
    exact ⟨a, b, c, by rw [h2]⟩
  · rintro ⟨a, b, c, rfl⟩
    simp

theorem isPair4_iff (z : Word) : isPair4 z = true ↔ ∃ a b c d, z = pair4 a b c d := by
  unfold isPair4
  constructor
  · intro h
    simp only [Bool.and_eq_true, Option.isSome_iff_exists] at h
    rcases h with ⟨⟨⟨⟨a, r1⟩, hz⟩, ⟨⟨b, r2⟩, h1⟩⟩, ⟨⟨c, d⟩, h2⟩⟩
    have p1 := pair_of_unpair hz
    subst p1
    simp only [sndWord_pair] at h1 h2
    have p2 := pair_of_unpair h1
    rw [p2] at h2 ⊢
    simp only [sndWord_pair] at h2
    have p3 := pair_of_unpair h2
    exact ⟨a, b, c, d, by rw [p3]⟩
  · rintro ⟨a, b, c, d, rfl⟩
    simp

theorem polyTime_isPair (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => boolWord (isPair2 (f x))) := by
  refine tmpoly_congr (fun x => ?_) (kit.comp kit.isPair hf)
  unfold isPair2
  cases (unpair (f x)).isSome <;> rfl

theorem polyTime_isPair3 (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => boolWord (isPair3 (f x))) := by
  refine tmpoly_congr (fun x => ?_)
    (polyTime_and kit (kit.comp kit.isPair hf) (kit.comp kit.isPair (kit.comp kit.snd hf)))
  unfold isPair3
  cases (unpair (f x)).isSome <;> cases (unpair (sndWord (f x))).isSome <;> rfl

theorem polyTime_isPair4 (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => boolWord (isPair4 (f x))) := by
  refine tmpoly_congr (fun x => ?_)
    (polyTime_and kit
      (polyTime_and kit (kit.comp kit.isPair hf) (kit.comp kit.isPair (kit.comp kit.snd hf)))
      (kit.comp kit.isPair (kit.comp kit.snd (kit.comp kit.snd hf))))
  unfold isPair4
  cases (unpair (f x)).isSome <;> cases (unpair (sndWord (f x))).isSome <;>
    cases (unpair (sndWord (sndWord (f x)))).isSome <;> rfl

/-! ### Unary helpers (`unaryLtWord`, `unaryLeWord`) -/

def unaryLtStep (s : Word) : Word :=
  if (fst s).isEmpty || (sndWord s).isEmpty then s
  else pair (fst s).tail (sndWord s).tail

def unaryLtWord (a b : Word) : Word :=
  boolWord !((sndWord ((unaryLtStep^[a.length]) (pair a b))).isEmpty)

theorem unaryLtStep_iter (i : ℕ) (a b : Word) :
    (unaryLtStep^[i]) (pair a b) =
      pair (a.drop (min i (min a.length b.length))) (b.drop (min i (min a.length b.length))) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold unaryLtStep
    rw [fst_pair, sndWord_pair]
    by_cases h : i < min a.length b.length
    · have ha_lt : min i (min a.length b.length) < a.length := by omega
      have hb_lt : min i (min a.length b.length) < b.length := by omega
      have ha_ne : (a.drop (min i (min a.length b.length))).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]; omega
      have hb_ne : (b.drop (min i (min a.length b.length))).isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ne_eq, List.drop_eq_nil_iff]; omega
      rw [ha_ne, hb_ne]
      simp only [Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hmin : min (i + 1) (min a.length b.length) = i + 1 := by omega
      have hmin0 : min i (min a.length b.length) = i := by omega
      rw [hmin, hmin0]
      have hda : (a.drop i).tail = a.drop (i + 1) := by
        cases hda' : a.drop i with
        | nil => exfalso; have := List.drop_eq_nil_iff.mp hda'; omega
        | cons x xs =>
          have h1 : a.drop (i + 1) = (a.drop i).drop 1 := by rw [List.drop_drop, Nat.add_comm]
          rw [h1, hda']; rfl
      have hdb : (b.drop i).tail = b.drop (i + 1) := by
        cases hdb' : b.drop i with
        | nil => exfalso; have := List.drop_eq_nil_iff.mp hdb'; omega
        | cons y ys =>
          have h1 : b.drop (i + 1) = (b.drop i).drop 1 := by rw [List.drop_drop, Nat.add_comm]
          rw [h1, hdb']; rfl
      rw [hda, hdb]
    · have hmin_eq : min (i + 1) (min a.length b.length) = min a.length b.length := by omega
      have hmin_eq0 : min i (min a.length b.length) = min a.length b.length := by omega
      rw [hmin_eq, hmin_eq0]
      have hor : ((a.drop (min a.length b.length)).isEmpty ||
          (b.drop (min a.length b.length)).isEmpty) = true := by
        by_cases hab : a.length ≤ b.length
        · have : min a.length b.length = a.length := by omega
          simp [this]
        · have : min a.length b.length = b.length := by omega
          simp [this]
      rw [if_pos hor]

theorem unaryLtWord_eq (a b : Word) : unaryLtWord a b = boolWord (decide (a.length < b.length)) := by
  unfold unaryLtWord
  rw [unaryLtStep_iter, sndWord_pair]
  by_cases h : a.length < b.length
  · have hmin : min a.length (min a.length b.length) = a.length := by omega
    rw [hmin]
    have hne : (b.drop a.length).isEmpty = false :=
      List.isEmpty_eq_false_iff.mpr (fun hd => by have := List.drop_eq_nil_iff.mp hd; omega)
    simp [hne, h]
  · have hmin : min a.length (min a.length b.length) = b.length := by omega
    rw [hmin, List.drop_length, List.isEmpty_nil]
    simp [h]

theorem polyTime_unaryLt (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => unaryLtWord (fa x) (fb x)) := by
  have hstep : TMPolyTime unaryLtStep := by
    refine tmpoly_congr (fun s => ?_)
      (kit.ite (polyTime_or kit (kit.comp kit.isEmpty kit.fst) (kit.comp kit.isEmpty kit.snd))
        kit.id (kit.pair_fun (kit.comp kit.tail kit.fst) (kit.comp kit.tail kit.snd)))
    unfold unaryLtStep
    simp only [not_isEmpty_ite_bool]
  have hloop : TMPolyTime (fun x => (unaryLtStep^[(fa x).length]) (pair (fa x) (fb x))) := by
    obtain ⟨ca, ka, hba⟩ := tmpoly_length_bound ha
    obtain ⟨cb, kb, hbb⟩ := tmpoly_length_bound hb
    refine kit.boundedLoop (kit.pair_fun ha hb) hstep (kit.comp kit.unaryLen ha)
      (polyBound_add (polyBound_addConst (polyBound_constMul 2 (polyBound_power ca ka)) 2)
        (polyBound_power cb kb)) ?_
    intro x i _
    rw [unaryLtStep_iter, length_pair]
    have h1 : ((fa x).drop (min i (min (fa x).length (fb x).length))).length ≤ (fa x).length := by simp
    have h2 : ((fb x).drop (min i (min (fa x).length (fb x).length))).length ≤ (fb x).length := by simp
    have ha1 := hba x
    have hb1 := hbb x
    omega
  refine tmpoly_congr (fun x => ?_) (kit.comp kit.isEmpty (kit.comp kit.isEmpty (kit.comp kit.snd hloop)))
  unfold unaryLtWord
  cases (sndWord ((unaryLtStep^[(fa x).length]) (pair (fa x) (fb x)))).isEmpty <;> rfl

theorem polyTime_unaryLe (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => boolWord (decide ((fa x).length ≤ (fb x).length))) := by
  refine tmpoly_congr (fun x => ?_) (polyTime_not kit (polyTime_unaryLt kit hb ha))
  rw [unaryLtWord_eq]
  by_cases h : (fa x).length ≤ (fb x).length
  · have hnot : ¬ (fb x).length < (fa x).length := by omega
    simp [h, hnot]
  · have hlt : (fb x).length < (fa x).length := by omega
    simp [h, hlt]

/-! ### Canonical `encodeList` combinators -/

def isValidListStep (validElem : Word → Word) (s : Word) : Word :=
  if !(fst s).isEmpty then
    let cur := sndWord s
    if cur.isEmpty then pair [true] []
    else if (unpair cur).isSome then
      if !(validElem (fst cur)).isEmpty then pair [true] (sndWord cur)
      else pair [] []
    else pair [] []
  else pair [] []

def isValidListWord (validElem : Word → Word) (w : Word) : Word :=
  fst (((isValidListStep validElem)^[w.length]) (pair [true] w))

private theorem isValidListStep_true_nil (validElem : Word → Word) (t : ℕ) :
    ((isValidListStep validElem)^[t]) (pair [true] []) = pair [true] [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold isValidListStep
    rw [fst_pair, sndWord_pair]
    rfl

private theorem isValidListStep_false_nil (validElem : Word → Word) (t : ℕ) :
    ((isValidListStep validElem)^[t]) (pair [] []) = pair [] [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold isValidListStep
    rw [fst_pair]
    rfl

private theorem isValidListStep_pair_cons (validElem : Word → Word) (x rest : Word)
    (hval : (!(validElem x).isEmpty) = true) :
    isValidListStep validElem (pair [true] (pair x rest)) = pair [true] rest := by
  unfold isValidListStep
  dsimp only
  rw [fst_pair, sndWord_pair]
  have hne1 : (!([true] : Word).isEmpty) = true := rfl
  have hne2 : (pair x rest).isEmpty = false := List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
  rw [if_pos hne1, if_neg (by simp [hne2]), if_pos (by simp [unpair_pair]), fst_pair, sndWord_pair,
    if_pos hval]

private theorem isValidListStep_pair_bad (validElem : Word → Word) (x rest : Word)
    (hval : (!(validElem x).isEmpty) = false) :
    isValidListStep validElem (pair [true] (pair x rest)) = pair [] [] := by
  unfold isValidListStep
  dsimp only
  rw [fst_pair, sndWord_pair]
  have hne1 : (!([true] : Word).isEmpty) = true := rfl
  have hne2 : (pair x rest).isEmpty = false := List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
  rw [if_pos hne1, if_neg (by simp [hne2]), if_pos (by simp [unpair_pair]), fst_pair,
    if_neg (by simp [hval])]

theorem length_isValidListStep_iter_le (validElem : Word → Word) (w : Word) (i : ℕ) :
    (((isValidListStep validElem)^[i]) (pair [true] w)).length ≤ w.length + 4 := by
  suffices h : ∀ k, (fst (((isValidListStep validElem)^[k]) (pair [true] w))).length ≤ 1 ∧
      (sndWord (((isValidListStep validElem)^[k]) (pair [true] w))).length ≤ w.length ∧
      ∃ a b, ((isValidListStep validElem)^[k]) (pair [true] w) = pair a b by
    obtain ⟨h1, h2, a, b, hab⟩ := h i
    rw [hab] at h1 h2 ⊢
    simp only [fst_pair, sndWord_pair] at h1 h2
    rw [length_pair]
    omega
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, [true], w, rfl⟩
    · simp only [Function.iterate_zero, id_eq, fst_pair, List.length_cons, List.length_nil, le_refl]
    · simp only [Function.iterate_zero, id_eq, sndWord_pair, le_refl]
  | succ k ih =>
    obtain ⟨_, h2, a, b, hab⟩ := ih
    rw [hab] at h2
    simp only [sndWord_pair] at h2
    rw [Function.iterate_succ_apply', hab]
    unfold isValidListStep
    dsimp only
    rw [fst_pair, sndWord_pair]
    split
    · split
      · exact ⟨by simp only [fst_pair, List.length_cons, List.length_nil, le_refl],
          by simp only [sndWord_pair, List.length_nil, Nat.zero_le], [true], [], rfl⟩
      · cases hu : unpair b with
        | none =>
          simp only [hu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          exact ⟨by simp only [fst_pair, List.length_nil, Nat.zero_le],
            by simp only [sndWord_pair, List.length_nil, Nat.zero_le], [], [], rfl⟩
        | some p =>
          have hp := pair_of_unpair hu
          have hp_len : p.2.length ≤ b.length := by
            have := congrArg List.length hp
            rw [length_pair] at this
            omega
          have hsnd : sndWord b = p.2 := by rw [hp, sndWord_pair]
          simp only [hu, Option.isSome_some, ↓reduceIte]
          split
          · refine ⟨by simp only [fst_pair, List.length_cons, List.length_nil, le_refl],
              ?_, [true], sndWord b, rfl⟩
            rw [sndWord_pair, hsnd]
            exact hp_len.trans h2
          · exact ⟨by simp only [fst_pair, List.length_nil, Nat.zero_le],
              by simp only [sndWord_pair, List.length_nil, Nat.zero_le], [], [], rfl⟩
    · exact ⟨by simp only [fst_pair, List.length_nil, Nat.zero_le],
        by simp only [sndWord_pair, List.length_nil, Nat.zero_le], [], [], rfl⟩

private theorem isValidListStep_true_pair_nil (validElem : Word → Word) :
    isValidListStep validElem (pair [true] []) = pair [true] [] := by
  unfold isValidListStep; dsimp only; rw [fst_pair, sndWord_pair]; rfl

private theorem isValidListStep_bad_unpair (validElem : Word → Word) (u : Word)
    (hne : u ≠ []) (hnone : unpair u = none) :
    isValidListStep validElem (pair [true] u) = pair [] [] := by
  unfold isValidListStep; dsimp only; rw [fst_pair, sndWord_pair]
  have hne' : u.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
  simp [hne', hnone]

theorem isValidListWord_eq_true_iff (validElem : Word → Word) (w : Word) :
    (!(isValidListWord validElem w).isEmpty) = true ↔
      ∃ xs : List Word, w = encodeList id xs ∧ ∀ x ∈ xs, (!(validElem x).isEmpty) = true := by
  have hstep : ∀ k (u : Word), u.length ≤ k →
      ((!(fst (((isValidListStep validElem)^[k]) (pair [true] u))).isEmpty) = true ↔
        ∃ xs : List Word, u = encodeList id xs ∧ ∀ x ∈ xs, (!(validElem x).isEmpty) = true) := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have hnil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [Function.iterate_zero, id_eq, fst_pair]
      constructor
      · intro _; exact ⟨[], rfl, by simp⟩
      · intro _; rfl
    | succ k ih =>
      intro u hu
      rw [Function.iterate_succ_apply]
      by_cases hnil : u = []
      · subst hnil
        rw [isValidListStep_true_pair_nil, isValidListStep_true_nil, fst_pair]
        constructor
        · intro _; exact ⟨[], rfl, by simp⟩
        · intro _; rfl
      · cases hu_pair : unpair u with
        | none =>
          rw [isValidListStep_bad_unpair validElem u hnil hu_pair, isValidListStep_false_nil, fst_pair]
          constructor
          · intro h; simp at h
          · rintro ⟨xs, hxs, _⟩
            cases xs with
            | nil => exact False.elim (hnil hxs)
            | cons x xs => simp [encodeList_cons, hxs] at hu_pair
        | some p =>
          have hp := pair_of_unpair hu_pair
          have hp_len : p.2.length < u.length := length_unpair_snd_lt hu_pair
          subst hp
          by_cases hval : (!(validElem p.1).isEmpty) = true
          · rw [isValidListStep_pair_cons validElem p.1 p.2 hval, ih p.2 (by omega)]
            constructor
            · rintro ⟨xs, hxs, hmem⟩
              refine ⟨p.1 :: xs, by rw [hxs]; rfl, ?_⟩
              intro z hz
              simp only [List.mem_cons] at hz
              rcases hz with rfl | hz
              · exact hval
              · exact hmem z hz
            · rintro ⟨xs, hxs, hmem⟩
              cases xs with
              | nil => exact absurd hxs (pair_ne_nil _ _)
              | cons y ys =>
                simp only [encodeList_cons, id_eq] at hxs
                obtain ⟨rfl, hys⟩ := pair_inj hxs
                exact ⟨ys, hys, fun z hz => hmem z (by simp [hz])⟩
          · have hvalf : (!(validElem p.1).isEmpty) = false := Bool.eq_false_iff.mpr hval
            rw [isValidListStep_pair_bad validElem p.1 p.2 hvalf, isValidListStep_false_nil, fst_pair]
            constructor
            · intro h; simp at h
            · rintro ⟨xs, hxs, hmem⟩
              cases xs with
              | nil => exact absurd hxs (pair_ne_nil _ _)
              | cons y ys =>
                simp only [encodeList_cons, id_eq] at hxs
                obtain ⟨rfl, _⟩ := pair_inj hxs
                exact False.elim (hval (hmem p.1 (by simp)))
  exact hstep w.length w le_rfl

private theorem encodeList_map_id {α : Type} (enc : α → Word) (as : List α) :
    encodeList id (as.map enc) = encodeList enc as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [encodeList_cons, ih]

theorem isValidListWord_iff_decodeList_isSome {α : Type} {enc : α → Word} {dec : Word → Option α}
    (hiff : ∀ w x, dec w = some x ↔ w = enc x) (validElem : Word → Word)
    (hval : ∀ u, (!(validElem u).isEmpty) = true ↔ (dec u).isSome) (w : Word) :
    (!(isValidListWord validElem w).isEmpty) = true ↔ (decodeList dec w).isSome := by
  rw [isValidListWord_eq_true_iff]
  constructor
  · rintro ⟨xs, rfl, hmem⟩
    have hdec_all : ∃ as : List α, xs = as.map enc := by
      induction xs with
      | nil => exact ⟨[], rfl⟩
      | cons u us ih =>
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ((hval u).mp (hmem u (by simp)))
        obtain ⟨as, has⟩ := ih (fun v hv => hmem v (by simp [hv]))
        exact ⟨a :: as, by rw [List.map_cons, (hiff u a).mp ha, has]⟩
    obtain ⟨as, rfl⟩ := hdec_all
    rw [encodeList_map_id, decodeList_encodeList (fun a => (hiff (enc a) a).mpr rfl)]
    rfl
  · intro hs
    obtain ⟨as, has⟩ := Option.isSome_iff_exists.mp hs
    have hw := (decodeList_eq_some_iff hiff w as).mp has
    refine ⟨as.map enc, ?_, ?_⟩
    · rw [hw, encodeList_map_id]
    · intro u hu
      rw [List.mem_map] at hu
      obtain ⟨a, _, rfl⟩ := hu
      rw [hval, (hiff (enc a) a).mpr rfl]
      rfl

theorem polyTime_isValidList (kit : PolyTimeKit) {validElem listFn : Word → Word}
    (hval : TMPolyTime validElem) (hlist : TMPolyTime listFn) :
    TMPolyTime (fun x => isValidListWord validElem (listFn x)) := by
  have hstep : TMPolyTime (isValidListStep validElem) := by
    have h2 := kit.comp kit.isEmpty kit.snd
    have h3 := kit.comp kit.isPair kit.snd
    have h4 := kit.comp hval (kit.comp kit.fst kit.snd)
    have hinner := kit.ite h4
      (kit.pair_fun (kit.const [true]) (kit.comp kit.snd kit.snd))
      (kit.const (pair [] []))
    have hmid := kit.ite h3 hinner (kit.const (pair [] []))
    have houter := kit.ite h2 (kit.const (pair [true] [])) hmid
    have htop := kit.ite kit.fst houter (kit.const (pair [] []))
    refine tmpoly_congr (fun s => ?_) htop
    unfold isValidListStep
    dsimp only
    simp only [not_isEmpty_ite_bool]
  have hloop : TMPolyTime (fun x =>
      ((isValidListStep validElem)^[(listFn x).length]) (pair [true] (listFn x))) := by
    obtain ⟨c, k, hb⟩ := tmpoly_length_bound hlist
    refine kit.boundedLoop (kit.pair_fun (kit.const [true]) hlist) hstep
      (kit.comp kit.unaryLen hlist) (polyBound_addConst (polyBound_power c k) 4) ?_
    intro x i _
    exact (length_isValidListStep_iter_le validElem (listFn x) i).trans (by have := hb x; omega)
  exact kit.comp (g := fst) (f := fun x =>
    ((isValidListStep validElem)^[(listFn x).length]) (pair [true] (listFn x))) kit.fst hloop

/-! ### List reversal, map, zip, guarded foldl, length, get, set, ofFn -/

def listRevStep (s : Word) : Word :=
  let acc := fst s
  let rem := sndWord s
  if rem.isEmpty then s
  else if (unpair rem).isSome then pair (pair (fst rem) acc) (sndWord rem)
  else pair [] []

def listRevWord (w : Word) : Word :=
  fst ((listRevStep^[w.length]) (pair [] w))

private theorem listRevStep_pair_nil (acc : Word) :
    listRevStep (pair acc []) = pair acc [] := by
  unfold listRevStep; dsimp only; rw [fst_pair, sndWord_pair]; rfl

private theorem listRevStep_pair_cons (acc x rest : Word) :
    listRevStep (pair acc (pair x rest)) = pair (pair x acc) rest := by
  unfold listRevStep; dsimp only; rw [fst_pair, sndWord_pair]
  have hne : (pair x rest).isEmpty = false := List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
  rw [if_neg (by simp [hne]), if_pos (by simp [unpair_pair]), fst_pair, sndWord_pair]

private theorem listRevStep_nil_right (acc : Word) (t : ℕ) :
    (listRevStep^[t]) (pair acc []) = pair acc [] := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, listRevStep_pair_nil]

theorem length_listRevStep_iter_le (acc0 rem0 : Word) (i : ℕ) :
    (fst ((listRevStep^[i]) (pair acc0 rem0))).length +
      (sndWord ((listRevStep^[i]) (pair acc0 rem0))).length ≤ acc0.length + rem0.length ∧
      ∃ a b, (listRevStep^[i]) (pair acc0 rem0) = pair a b := by
  induction i with
  | zero =>
    exact ⟨by rw [Function.iterate_zero, id_eq, fst_pair, sndWord_pair], acc0, rem0, rfl⟩
  | succ i ih =>
    obtain ⟨hlen, a, b, hab⟩ := ih
    rw [hab] at hlen
    simp only [fst_pair, sndWord_pair] at hlen
    rw [Function.iterate_succ_apply', hab]
    unfold listRevStep
    dsimp only
    rw [fst_pair, sndWord_pair]
    split
    · exact ⟨by rw [fst_pair, sndWord_pair]; exact hlen, a, b, rfl⟩
    · cases hu : unpair b with
      | none =>
        simp only [hu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [fst_pair, sndWord_pair]
        exact ⟨by simp, [], [], rfl⟩
      | some p =>
        have hp := pair_of_unpair hu
        have hlenb : b.length = 2 * p.1.length + 2 + p.2.length := by
          rw [hp, length_pair]
        have hfst : fst b = p.1 := by rw [hp, fst_pair]
        have hsnd : sndWord b = p.2 := by rw [hp, sndWord_pair]
        simp only [hu, Option.isSome_some, ↓reduceIte, hfst, hsnd]
        rw [fst_pair, sndWord_pair, length_pair]
        exact ⟨by omega, pair p.1 a, p.2, rfl⟩

theorem listRevStep_encodeList (k : ℕ) (acc rem : List Word) (hk : (encodeList id rem).length ≤ k) :
    (listRevStep^[k]) (pair (encodeList id acc) (encodeList id rem)) =
      pair (encodeList id (rem.reverse ++ acc)) [] := by
  induction k generalizing acc rem with
  | zero =>
    have hnil : encodeList id rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases rem with
    | nil => simp
    | cons x xs => exact absurd hnil (pair_ne_nil _ _)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases rem with
    | nil =>
      rw [encodeList_nil, listRevStep_pair_nil, listRevStep_nil_right]
      simp
    | cons x xs =>
      simp only [encodeList_cons, id_eq]
      rw [listRevStep_pair_cons]
      have hlt : (encodeList id xs).length ≤ k := by
        simp only [encodeList_cons, id_eq, length_pair] at hk
        omega
      have hcons : pair x (encodeList id acc) = encodeList id (x :: acc) := rfl
      rw [hcons, ih (x :: acc) xs hlt]
      simp

theorem listRevWord_encodeList (xs : List Word) :
    listRevWord (encodeList id xs) = encodeList id xs.reverse := by
  unfold listRevWord
  rw [← encodeList_nil id, listRevStep_encodeList _ [] xs le_rfl, fst_pair]
  simp

theorem polyTime_listRev (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => listRevWord (f x)) := by
  have hstep : TMPolyTime listRevStep := by
    have hrem := kit.comp kit.snd kit.id
    have h1 := kit.comp kit.isEmpty hrem
    have h2 := kit.comp kit.isPair hrem
    have hpush := kit.pair_fun (kit.pair_fun (kit.comp kit.fst hrem) kit.fst) (kit.comp kit.snd hrem)
    have hmid := kit.ite h2 hpush (kit.const (pair [] []))
    refine tmpoly_congr (fun s => ?_) (kit.ite h1 kit.id hmid)
    unfold listRevStep
    dsimp only
    simp only [not_isEmpty_ite_bool]
  obtain ⟨c, k, hb⟩ := tmpoly_length_bound hf
  have hloop : TMPolyTime (fun x => (listRevStep^[(f x).length]) (pair [] (f x))) := by
    refine kit.boundedLoop (kit.pair_fun (kit.const []) hf) hstep (kit.comp kit.unaryLen hf)
      (polyBound_addConst (polyBound_constMul 2 (polyBound_power c k)) 2) ?_
    intro x i _
    obtain ⟨hlen, a, b, hab⟩ := length_listRevStep_iter_le [] (f x) i
    rw [hab] at hlen ⊢
    simp only [fst_pair, sndWord_pair, List.length_nil, Nat.zero_add] at hlen
    rw [length_pair]
    have hx := hb x
    omega
  exact kit.comp (g := fst) (f := fun x => (listRevStep^[(f x).length]) (pair [] (f x)))
    kit.fst hloop

def listMapPass1Step (f : Word → Word) (s : Word) : Word :=
  let acc := fst s
  let rem := sndWord s
  if rem.isEmpty then s
  else if (unpair rem).isSome then pair (pair (f (fst rem)) acc) (sndWord rem)
  else pair [] []

def listMapWord (f : Word → Word) (w : Word) : Word :=
  listRevWord (fst (((listMapPass1Step f)^[w.length]) (pair [] w)))

private theorem listMapPass1Step_pair_nil (f : Word → Word) (acc : Word) :
    listMapPass1Step f (pair acc []) = pair acc [] := by
  unfold listMapPass1Step; dsimp only; rw [fst_pair, sndWord_pair]; rfl

private theorem listMapPass1Step_pair_cons (f : Word → Word) (acc x rest : Word) :
    listMapPass1Step f (pair acc (pair x rest)) = pair (pair (f x) acc) rest := by
  unfold listMapPass1Step; dsimp only; rw [fst_pair, sndWord_pair]
  have hne : (pair x rest).isEmpty = false := List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
  rw [if_neg (by simp [hne]), if_pos (by simp [unpair_pair]), fst_pair, sndWord_pair]

private theorem listMapPass1Step_nil_right (f : Word → Word) (acc : Word) (t : ℕ) :
    ((listMapPass1Step f)^[t]) (pair acc []) = pair acc [] := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, listMapPass1Step_pair_nil]

theorem length_listMapPass1Step_iter_le (f : Word → Word) (w : Word) {Bf : ℕ}
    (hB : ∀ u : Word, u.length ≤ w.length → (f u).length ≤ Bf) :
    ∀ i, (sndWord (((listMapPass1Step f)^[i]) (pair [] w))).length ≤ w.length ∧
      (fst (((listMapPass1Step f)^[i]) (pair [] w))).length ≤ i * (2 * Bf + 2) ∧
      ∃ a b, ((listMapPass1Step f)^[i]) (pair [] w) = pair a b := by
  intro i
  induction i with
  | zero => exact ⟨by rw [Function.iterate_zero, id_eq, sndWord_pair],
      by rw [Function.iterate_zero, id_eq, fst_pair]; simp, [], w, rfl⟩
  | succ i ih =>
    obtain ⟨hrem, hacc, a, b, hab⟩ := ih
    rw [hab] at hrem hacc
    simp only [fst_pair, sndWord_pair] at hrem hacc
    rw [Function.iterate_succ_apply', hab]
    unfold listMapPass1Step
    dsimp only
    rw [fst_pair, sndWord_pair]
    split
    · exact ⟨by rw [sndWord_pair]; exact hrem,
        by rw [fst_pair]; exact hacc.trans (Nat.mul_le_mul_right _ (Nat.le_succ i)), a, b, rfl⟩
    · cases hu : unpair b with
      | none =>
        simp only [hu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [fst_pair, sndWord_pair]
        exact ⟨by simp, by simp, [], [], rfl⟩
      | some p =>
        have hp := pair_of_unpair hu
        have hlenb : b.length = 2 * p.1.length + 2 + p.2.length := by
          rw [hp, length_pair]
        have hp1 : p.1.length ≤ w.length := by omega
        have hfp1 : (f p.1).length ≤ Bf := hB p.1 hp1
        have hfst : fst b = p.1 := by rw [hp, fst_pair]
        have hsnd : sndWord b = p.2 := by rw [hp, sndWord_pair]
        simp only [hu, Option.isSome_some, ↓reduceIte, hfst, hsnd]
        rw [fst_pair, sndWord_pair, length_pair]
        refine ⟨by omega, ?_, pair (f p.1) a, p.2, rfl⟩
        calc 2 * (f p.1).length + 2 + a.length
            ≤ 2 * Bf + 2 + i * (2 * Bf + 2) := by omega
          _ = (i + 1) * (2 * Bf + 2) := by ring

theorem listMapPass1Step_encodeList (f : Word → Word) (k : ℕ) (acc rem : List Word)
    (hk : (encodeList id rem).length ≤ k) :
    ((listMapPass1Step f)^[k]) (pair (encodeList id acc) (encodeList id rem)) =
      pair (encodeList id ((rem.map f).reverse ++ acc)) [] := by
  induction k generalizing acc rem with
  | zero =>
    have hnil : encodeList id rem = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases rem with
    | nil => simp
    | cons x xs => exact absurd hnil (pair_ne_nil _ _)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases rem with
    | nil =>
      rw [encodeList_nil, listMapPass1Step_pair_nil, listMapPass1Step_nil_right]
      simp
    | cons x xs =>
      simp only [encodeList_cons, id_eq]
      rw [listMapPass1Step_pair_cons]
      have hlt : (encodeList id xs).length ≤ k := by
        simp only [encodeList_cons, id_eq, length_pair] at hk
        omega
      have hcons : pair (f x) (encodeList id acc) = encodeList id (f x :: acc) := rfl
      rw [hcons, ih (f x :: acc) xs hlt]
      simp

theorem listMapWord_encodeList (f : Word → Word) (xs : List Word) :
    listMapWord f (encodeList id xs) = encodeList id (xs.map f) := by
  unfold listMapWord
  rw [← encodeList_nil id, listMapPass1Step_encodeList f _ [] xs le_rfl, fst_pair]
  simp [listRevWord_encodeList]

theorem polyTime_listMap (kit : PolyTimeKit) {f listFn : Word → Word}
    (hf : TMPolyTime f) (hlist : TMPolyTime listFn) :
    TMPolyTime (fun x => listMapWord f (listFn x)) := by
  have hstep : TMPolyTime (listMapPass1Step f) := by
    have hrem := kit.comp kit.snd kit.id
    have h1 := kit.comp kit.isEmpty hrem
    have h2 := kit.comp kit.isPair hrem
    have hpush := kit.pair_fun
      (kit.pair_fun (kit.comp hf (kit.comp kit.fst hrem)) kit.fst)
      (kit.comp kit.snd hrem)
    have hmid := kit.ite h2 hpush (kit.const (pair [] []))
    refine tmpoly_congr (fun s => ?_) (kit.ite h1 kit.id hmid)
    unfold listMapPass1Step
    dsimp only
    simp only [not_isEmpty_ite_bool]
  obtain ⟨cf, kf, hbf⟩ := tmpoly_length_bound hf
  obtain ⟨cl, kl, hbl⟩ := tmpoly_length_bound hlist
  have hB : TMPolyBound (fun n =>
      2 * (_root_.Complexity.powerBound cl kl n *
        (2 * _root_.Complexity.powerBound cf kf (_root_.Complexity.powerBound cl kl n) + 2)) +
      2 + _root_.Complexity.powerBound cl kl n) :=
    polyBound_add
      (polyBound_addConst
        (polyBound_constMul 2
          (polyBound_mul (polyBound_power cl kl)
            (polyBound_addConst
              (polyBound_constMul 2 (polyBound_comp (polyBound_power cf kf) (polyBound_power cl kl)))
              2)))
        2)
      (polyBound_power cl kl)
  have hpass1 : TMPolyTime (fun x =>
      ((listMapPass1Step f)^[(listFn x).length]) (pair [] (listFn x))) := by
    refine kit.boundedLoop (kit.pair_fun (kit.const []) hlist) hstep
      (kit.comp kit.unaryLen hlist) hB ?_
    intro x i hi
    have hfu : ∀ u : Word, u.length ≤ (listFn x).length →
        (f u).length ≤ _root_.Complexity.powerBound cf kf (listFn x).length := by
      intro u hu
      exact (hbf u).trans (_root_.Complexity.powerBound_mono cf kf hu)
    obtain ⟨hrem, hacc, a, b, hab⟩ := length_listMapPass1Step_iter_le f (listFn x) hfu i
    rw [hab] at hrem hacc ⊢
    simp only [fst_pair, sndWord_pair] at hrem hacc
    rw [length_pair]
    have h1 : (listFn x).length ≤ _root_.Complexity.powerBound cl kl x.length := hbl x
    have hmono : _root_.Complexity.powerBound cf kf (listFn x).length ≤
        _root_.Complexity.powerBound cf kf (_root_.Complexity.powerBound cl kl x.length) :=
      _root_.Complexity.powerBound_mono cf kf h1
    have hacc' : a.length ≤ _root_.Complexity.powerBound cl kl x.length *
        (2 * _root_.Complexity.powerBound cf kf (_root_.Complexity.powerBound cl kl x.length) + 2) := by
      calc a.length ≤ i * (2 * _root_.Complexity.powerBound cf kf (listFn x).length + 2) := hacc
        _ ≤ (listFn x).length * (2 * _root_.Complexity.powerBound cf kf (listFn x).length + 2) :=
          Nat.mul_le_mul_right _ hi
        _ ≤ _root_.Complexity.powerBound cl kl x.length *
            (2 * _root_.Complexity.powerBound cf kf (_root_.Complexity.powerBound cl kl x.length) + 2) :=
          Nat.mul_le_mul h1 (by omega)
    omega
  exact polyTime_listRev kit (kit.comp (g := fst) (f := fun x =>
    ((listMapPass1Step f)^[(listFn x).length]) (pair [] (listFn x))) kit.fst hpass1)

/-! ### List zip, guarded foldl, length, get, set, ofFn -/

def listZipPass1Step (s : Word) : Word :=
  let acc := fst3 s
  let ra := snd3 s
  let rb := thd3 s
  if ra.isEmpty || rb.isEmpty then s
  else if (unpair ra).isSome && (unpair rb).isSome then
    pair3 (pair (pair (fst ra) (fst rb)) acc) (sndWord ra) (sndWord rb)
  else pair3 [] [] []

def listZipWord (wa wb : Word) : Word :=
  listRevWord (fst3 ((listZipPass1Step^[wa.length]) (pair3 [] wa wb)))

private theorem listZipPass1Step_stop_one (a b c : Word) (h : (b.isEmpty || c.isEmpty) = true) :
    listZipPass1Step (pair3 a b c) = pair3 a b c := by
  unfold listZipPass1Step; dsimp only; rw [fst3_pair3, snd3_pair3, thd3_pair3]; simp [h]

private theorem listZipPass1Step_stop (a b c : Word) (h : (b.isEmpty || c.isEmpty) = true) (t : ℕ) :
    (listZipPass1Step^[t]) (pair3 a b c) = pair3 a b c := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, listZipPass1Step_stop_one _ _ _ h]

private theorem listZipPass1Step_pair_cons (acc x rxs y rys : Word) :
    listZipPass1Step (pair3 acc (pair x rxs) (pair y rys)) =
      pair3 (pair (pair x y) acc) rxs rys := by
  unfold listZipPass1Step; dsimp only; rw [fst3_pair3, snd3_pair3, thd3_pair3]
  have hne1 : (pair x rxs).isEmpty = false := List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
  have hne2 : (pair y rys).isEmpty = false := List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
  rw [if_neg (by simp [hne1, hne2]), if_pos (by simp [unpair_pair]), fst_pair, sndWord_pair,
    fst_pair, sndWord_pair]

theorem length_listZipPass1Step_iter_le (wa wb : Word) (i : ℕ) :
    (fst3 ((listZipPass1Step^[i]) (pair3 [] wa wb))).length +
      2 * (snd3 ((listZipPass1Step^[i]) (pair3 [] wa wb))).length +
      2 * (thd3 ((listZipPass1Step^[i]) (pair3 [] wa wb))).length ≤ 2 * wa.length + 2 * wb.length ∧
      ∃ a b c, (listZipPass1Step^[i]) (pair3 [] wa wb) = pair3 a b c := by
  induction i with
  | zero =>
    refine ⟨?_, [], wa, wb, rfl⟩
    rw [Function.iterate_zero, id_eq, fst3_pair3, snd3_pair3, thd3_pair3, List.length_nil]
    omega
  | succ i ih =>
    obtain ⟨hlen, a, b, c, habc⟩ := ih
    rw [habc] at hlen
    simp only [fst3_pair3, snd3_pair3, thd3_pair3] at hlen
    rw [Function.iterate_succ_apply', habc]
    unfold listZipPass1Step
    dsimp only
    rw [fst3_pair3, snd3_pair3, thd3_pair3]
    split
    · exact ⟨by simp only [fst3_pair3, snd3_pair3, thd3_pair3]; exact hlen, a, b, c, rfl⟩
    · cases hua : unpair b with
      | none =>
        simp only [hua, Option.isSome_none, Bool.false_and]
        rw [if_neg Bool.false_ne_true]
        exact ⟨by rw [fst3_pair3, snd3_pair3, thd3_pair3]; simp, [], [], [], rfl⟩
      | some pa =>
        cases hub : unpair c with
        | none =>
          simp only [hua, hub, Option.isSome_none, Bool.and_false]
          rw [if_neg Bool.false_ne_true]
          exact ⟨by rw [fst3_pair3, snd3_pair3, thd3_pair3]; simp, [], [], [], rfl⟩
        | some pb =>
          have hpa := pair_of_unpair hua
          have hpb := pair_of_unpair hub
          have hlenb : b.length = 2 * pa.1.length + 2 + pa.2.length := by rw [hpa, length_pair]
          have hlenc : c.length = 2 * pb.1.length + 2 + pb.2.length := by rw [hpb, length_pair]
          have hfa : fst b = pa.1 := by rw [hpa, fst_pair]
          have hsa : sndWord b = pa.2 := by rw [hpa, sndWord_pair]
          have hfb : fst c = pb.1 := by rw [hpb, fst_pair]
          have hsb : sndWord c = pb.2 := by rw [hpb, sndWord_pair]
          simp only [hua, hub, Option.isSome_some, Bool.and_self, ↓reduceIte, hfa, hsa, hfb, hsb,
            fst3_pair3, snd3_pair3, thd3_pair3, length_pair]
          exact ⟨by omega, pair (pair pa.1 pb.1) a, pa.2, pb.2, rfl⟩

theorem listZipPass1Step_encodeList (k : ℕ) (acc xs ys : List Word)
    (hk : (encodeList id xs).length ≤ k) :
    (listZipPass1Step^[k]) (pair3 (encodeList id acc) (encodeList id xs) (encodeList id ys)) =
      pair3 (encodeList id ((List.zipWith pair xs ys).reverse ++ acc))
        (encodeList id (xs.drop ys.length)) (encodeList id (ys.drop xs.length)) := by
  induction k generalizing acc xs ys with
  | zero =>
    have hnil : encodeList id xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases xs with
    | nil => simp
    | cons x xs => exact absurd hnil (pair_ne_nil _ _)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      rw [encodeList_nil, listZipPass1Step_stop_one _ _ _ (by simp),
        listZipPass1Step_stop _ _ _ (by simp)]
      simp
    | cons x xs =>
      cases ys with
      | nil =>
        rw [encodeList_nil, listZipPass1Step_stop_one _ _ _ (by simp),
          listZipPass1Step_stop _ _ _ (by simp)]
        simp
      | cons y ys =>
        simp only [encodeList_cons, id_eq]
        rw [listZipPass1Step_pair_cons]
        have hlt : (encodeList id xs).length ≤ k := by
          simp only [encodeList_cons, id_eq, length_pair] at hk
          omega
        have hcons : pair (pair x y) (encodeList id acc) = encodeList id (pair x y :: acc) := rfl
        rw [hcons, ih (pair x y :: acc) xs ys hlt]
        simp [List.zipWith_cons_cons, List.drop_succ_cons]

theorem listZipWord_encodeList (xs ys : List Word) :
    listZipWord (encodeList id xs) (encodeList id ys) = encodeList id (List.zipWith pair xs ys) := by
  unfold listZipWord
  rw [← encodeList_nil id, listZipPass1Step_encodeList _ [] xs ys le_rfl, fst3_pair3]
  simp [listRevWord_encodeList]

theorem polyTime_listZip (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => listZipWord (fa x) (fb x)) := by
  have hstep : TMPolyTime listZipPass1Step := by
    have hacc := polyTime_fst3 kit kit.id
    have hra := polyTime_snd3 kit kit.id
    have hrb := polyTime_thd3 kit kit.id
    have hstop := polyTime_or kit (kit.comp kit.isEmpty hra) (kit.comp kit.isEmpty hrb)
    have hpair := polyTime_and kit (kit.comp kit.isPair hra) (kit.comp kit.isPair hrb)
    have hnext := polyTime_pair3 kit
      (kit.pair_fun (kit.pair_fun (kit.comp kit.fst hra) (kit.comp kit.fst hrb)) hacc)
      (kit.comp kit.snd hra) (kit.comp kit.snd hrb)
    refine tmpoly_congr (fun s => ?_)
      (kit.ite hstop kit.id (kit.ite hpair hnext (kit.const (pair3 [] [] []))))
    unfold listZipPass1Step
    dsimp only
    simp only [not_isEmpty_ite_bool]
  obtain ⟨ca, ka, hba⟩ := tmpoly_length_bound ha
  obtain ⟨cb, kb, hbb⟩ := tmpoly_length_bound hb
  have hpass1 : TMPolyTime (fun x =>
      (listZipPass1Step^[(fa x).length]) (pair3 [] (fa x) (fb x))) := by
    refine kit.boundedLoop (polyTime_pair3 kit (kit.const []) ha hb) hstep
      (kit.comp kit.unaryLen ha)
      (polyBound_addConst
        (polyBound_constMul 4 (polyBound_add (polyBound_power ca ka) (polyBound_power cb kb))) 4) ?_
    intro x i _
    obtain ⟨hlen, a, b, c, habc⟩ := length_listZipPass1Step_iter_le (fa x) (fb x) i
    rw [habc] at hlen ⊢
    simp only [fst3_pair3, snd3_pair3, thd3_pair3] at hlen
    rw [length_pair3]
    have ha1 := hba x
    have hb1 := hbb x
    omega
  exact polyTime_listRev kit (polyTime_fst3 kit hpass1)

def listFoldlStep (stepAcc : Word → Word) (s : Word) : Word :=
  let acc := fst s
  let rem := sndWord s
  if rem.isEmpty then s
  else if (unpair rem).isSome then pair (stepAcc (pair acc (fst rem))) (sndWord rem)
  else pair [] []

def listFoldlGuarded (validElem initAcc stepAcc listFn : Word → Word) (x : Word) : Word :=
  if !(isValidListWord validElem (listFn x)).isEmpty then
    fst (((listFoldlStep stepAcc)^[(listFn x).length]) (pair (initAcc x) (listFn x)))
  else []

private theorem listFoldlStep_pair_nil (stepAcc : Word → Word) (acc : Word) :
    listFoldlStep stepAcc (pair acc []) = pair acc [] := by
  unfold listFoldlStep; dsimp only; rw [fst_pair, sndWord_pair]; rfl

private theorem listFoldlStep_pair_cons (stepAcc : Word → Word) (acc y rest : Word) :
    listFoldlStep stepAcc (pair acc (pair y rest)) = pair (stepAcc (pair acc y)) rest := by
  unfold listFoldlStep; dsimp only; rw [fst_pair, sndWord_pair]
  have hne : (pair y rest).isEmpty = false := List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
  rw [if_neg (by simp [hne]), if_pos (by simp [unpair_pair]), fst_pair, sndWord_pair]

private theorem listFoldlStep_nil_right (stepAcc : Word → Word) (acc : Word) (t : ℕ) :
    ((listFoldlStep stepAcc)^[t]) (pair acc []) = pair acc [] := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, listFoldlStep_pair_nil]

theorem listFoldlStep_encodeList (stepAcc : Word → Word) (k : ℕ) (acc : Word) (xs : List Word)
    (hk : (encodeList id xs).length ≤ k) :
    ((listFoldlStep stepAcc)^[k]) (pair acc (encodeList id xs)) =
      pair (xs.foldl (fun a e => stepAcc (pair a e)) acc) [] := by
  induction k generalizing acc xs with
  | zero =>
    have hnil : encodeList id xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases xs with
    | nil => simp
    | cons y ys => exact absurd hnil (pair_ne_nil _ _)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      rw [encodeList_nil, listFoldlStep_pair_nil, listFoldlStep_nil_right]
      rfl
    | cons y ys =>
      simp only [encodeList_cons, id_eq]
      rw [listFoldlStep_pair_cons]
      have hlt : (encodeList id ys).length ≤ k := by
        simp only [encodeList_cons, id_eq, length_pair] at hk
        omega
      rw [ih (stepAcc (pair acc y)) ys hlt, List.foldl_cons]

theorem listFoldlStep_prefix (stepAcc : Word → Word) (i : ℕ) (acc : Word) (xs : List Word) :
    ((listFoldlStep stepAcc)^[i]) (pair acc (encodeList id xs)) =
      pair ((xs.take i).foldl (fun a e => stepAcc (pair a e)) acc)
        (encodeList id (xs.drop i)) := by
  induction i generalizing acc xs with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      rw [encodeList_nil, listFoldlStep_pair_nil, listFoldlStep_nil_right]
      simp
    | cons y ys =>
      simp only [encodeList_cons, id_eq]
      rw [listFoldlStep_pair_cons, ih (stepAcc (pair acc y)) ys,
        List.take_succ_cons, List.foldl_cons, List.drop_succ_cons]

theorem listFoldlGuarded_encodeList (validElem initAcc stepAcc listFn : Word → Word) (x : Word)
    (xs : List Word) (hlist : listFn x = encodeList id xs)
    (hmem : ∀ e ∈ xs, (!(validElem e).isEmpty) = true) :
    listFoldlGuarded validElem initAcc stepAcc listFn x =
      xs.foldl (fun a e => stepAcc (pair a e)) (initAcc x) := by
  unfold listFoldlGuarded
  have hval : (!(isValidListWord validElem (listFn x)).isEmpty) = true := by
    rw [hlist, isValidListWord_eq_true_iff]
    exact ⟨xs, rfl, hmem⟩
  rw [if_pos hval, hlist, listFoldlStep_encodeList _ _ _ _ le_rfl, fst_pair]

theorem polyTime_listFoldlGuarded (kit : PolyTimeKit)
    {validElem initAcc stepAcc listFn : Word → Word} {Bacc : ℕ → ℕ}
    (hval : TMPolyTime validElem) (hinit : TMPolyTime initAcc)
    (hstepAcc : TMPolyTime stepAcc) (hlist : TMPolyTime listFn)
    (hB : TMPolyBound Bacc)
    (hlen : ∀ x (xs : List Word),
      listFn x = encodeList id xs →
      (∀ e ∈ xs, (!(validElem e).isEmpty) = true) →
      ∀ k ≤ xs.length,
        ((xs.take k).foldl (fun a e => stepAcc (pair a e)) (initAcc x)).length ≤ Bacc x.length) :
    TMPolyTime (listFoldlGuarded validElem initAcc stepAcc listFn) := by
  have hvalidFn : TMPolyTime (fun x => isValidListWord validElem (listFn x)) :=
    polyTime_isValidList kit hval hlist
  have hstep : TMPolyTime (listFoldlStep stepAcc) := by
    have hrem := kit.comp kit.snd kit.id
    have hnext := kit.pair_fun
      (kit.comp hstepAcc (kit.pair_fun kit.fst (kit.comp kit.fst hrem)))
      (kit.comp kit.snd hrem)
    have hmid := kit.ite (kit.comp kit.isPair hrem) hnext (kit.const (pair [] []))
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty hrem) kit.id hmid)
    unfold listFoldlStep
    dsimp only
    simp only [not_isEmpty_ite_bool]
  obtain ⟨cl, kl, hbl⟩ := tmpoly_length_bound hlist
  have hloop : TMPolyTime (fun x =>
      ((listFoldlStep stepAcc)^[(listFn x).length])
        (if !(isValidListWord validElem (listFn x)).isEmpty then pair (initAcc x) (listFn x)
         else pair [] [])) := by
    refine kit.boundedLoop
      (kit.ite hvalidFn (kit.pair_fun hinit hlist) (kit.const (pair [] [])))
      hstep (kit.comp kit.unaryLen hlist)
      (polyBound_add (polyBound_addConst (polyBound_constMul 2 hB) 2) (polyBound_power cl kl)) ?_
    intro x i _
    by_cases hv : (!(isValidListWord validElem (listFn x)).isEmpty) = true
    · rw [if_pos hv]
      obtain ⟨xs, hxs, hmem⟩ := (isValidListWord_eq_true_iff validElem (listFn x)).mp hv
      rw [hxs, listFoldlStep_prefix]
      have hk : min i xs.length ≤ xs.length := Nat.min_le_right i xs.length
      have hacc_eq : xs.take i = xs.take (min i xs.length) := by
        by_cases hle : i ≤ xs.length
        · simp [Nat.min_eq_left hle]
        · have h1 : xs.length ≤ i := by omega
          rw [Nat.min_eq_right h1, List.take_of_length_le h1, List.take_of_length_le le_rfl]
      have hacc_len : ((xs.take i).foldl (fun a e => stepAcc (pair a e)) (initAcc x)).length ≤
          Bacc x.length := by
        rw [hacc_eq]
        exact hlen x xs hxs hmem (min i xs.length) hk
      have hrem_len : (encodeList id (xs.drop i)).length ≤ (listFn x).length := by
        rw [hxs]
        suffices hdrop : ∀ (k : ℕ) (ys : List Word),
            (encodeList id (ys.drop k)).length ≤ (encodeList id ys).length from hdrop i xs
        intro k
        induction k with
        | zero => intro ys; simp
        | succ k ihk =>
          intro ys
          cases ys with
          | nil => simp
          | cons y ys =>
            simp only [List.drop_succ_cons, encodeList_cons, id_eq, length_pair]
            have := ihk ys
            omega
      rw [length_pair]
      have hblx := hbl x
      omega
    · have hvf : (!(isValidListWord validElem (listFn x)).isEmpty) = false :=
        Bool.eq_false_iff.mpr hv
      rw [if_neg (by simp [hvf]), listFoldlStep_nil_right, length_pair]
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero]
      omega
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hvalidFn (kit.comp (g := fst) (f := fun x =>
      ((listFoldlStep stepAcc)^[(listFn x).length])
        (if !(isValidListWord validElem (listFn x)).isEmpty then pair (initAcc x) (listFn x)
         else pair [] [])) kit.fst hloop) (kit.const []))
  unfold listFoldlGuarded
  by_cases hv : (!(isValidListWord validElem (listFn x)).isEmpty) = true
  · simp [hv]
  · have hvf : (!(isValidListWord validElem (listFn x)).isEmpty) = false :=
      Bool.eq_false_iff.mpr hv
    simp [hvf]

/-! ### `listLengthUnaryWord`, `listGetWord`, `listSetWord`, `ofFnUnaryWithWord` -/

def listLengthUnaryStep (s : Word) : Word :=
  let acc := fst s
  let rem := sndWord s
  if rem.isEmpty then s
  else if (unpair rem).isSome then pair (true :: acc) (sndWord rem)
  else pair [] []

def listLengthUnaryWord (w : Word) : Word :=
  fst ((listLengthUnaryStep^[w.length]) (pair [] w))

private theorem listLengthUnaryStep_pair_nil (acc : Word) :
    listLengthUnaryStep (pair acc []) = pair acc [] := by
  unfold listLengthUnaryStep; dsimp only; rw [fst_pair, sndWord_pair]; rfl

private theorem listLengthUnaryStep_pair_cons (acc y rest : Word) :
    listLengthUnaryStep (pair acc (pair y rest)) = pair (true :: acc) rest := by
  unfold listLengthUnaryStep; dsimp only; rw [fst_pair, sndWord_pair]
  have hne : (pair y rest).isEmpty = false := List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
  rw [if_neg (by simp [hne]), if_pos (by simp [unpair_pair]), sndWord_pair]

private theorem listLengthUnaryStep_nil_right (acc : Word) (t : ℕ) :
    (listLengthUnaryStep^[t]) (pair acc []) = pair acc [] := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, listLengthUnaryStep_pair_nil]

theorem length_listLengthUnaryStep_iter_le (w : Word) (i : ℕ) :
    (fst ((listLengthUnaryStep^[i]) (pair [] w))).length ≤ i ∧
      (sndWord ((listLengthUnaryStep^[i]) (pair [] w))).length ≤ w.length ∧
      ∃ a b, (listLengthUnaryStep^[i]) (pair [] w) = pair a b := by
  induction i with
  | zero =>
    refine ⟨by rw [Function.iterate_zero, id_eq, fst_pair]; simp,
      by rw [Function.iterate_zero, id_eq, sndWord_pair], [], w, rfl⟩
  | succ i ih =>
    obtain ⟨ha, hb, a, b, hab⟩ := ih
    rw [hab] at ha hb
    simp only [fst_pair, sndWord_pair] at ha hb
    rw [Function.iterate_succ_apply', hab]
    unfold listLengthUnaryStep
    dsimp only
    rw [fst_pair, sndWord_pair]
    split
    · exact ⟨by rw [fst_pair]; omega, by rw [sndWord_pair]; exact hb, a, b, rfl⟩
    · cases hu : unpair b with
      | none =>
        simp only [hu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [fst_pair, sndWord_pair]
        exact ⟨by simp, by simp, [], [], rfl⟩
      | some p =>
        have hp := pair_of_unpair hu
        have hlenb : b.length = 2 * p.1.length + 2 + p.2.length := by rw [hp, length_pair]
        have hsnd : sndWord b = p.2 := by rw [hp, sndWord_pair]
        simp only [hu, Option.isSome_some, ↓reduceIte, hsnd]
        rw [fst_pair, sndWord_pair, List.length_cons]
        exact ⟨by omega, by omega, true :: a, p.2, rfl⟩

theorem listLengthUnaryStep_encodeList (k : ℕ) (acc : ℕ) (xs : List Word)
    (hk : (encodeList id xs).length ≤ k) :
    (listLengthUnaryStep^[k]) (pair (unary acc) (encodeList id xs)) =
      pair (unary (acc + xs.length)) [] := by
  induction k generalizing acc xs with
  | zero =>
    have hnil : encodeList id xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases xs with
    | nil => simp
    | cons y ys => exact absurd hnil (pair_ne_nil _ _)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil =>
      rw [encodeList_nil, listLengthUnaryStep_pair_nil, listLengthUnaryStep_nil_right]
      simp
    | cons y ys =>
      simp only [encodeList_cons, id_eq]
      rw [listLengthUnaryStep_pair_cons]
      have hlt : (encodeList id ys).length ≤ k := by
        simp only [encodeList_cons, id_eq, length_pair] at hk
        omega
      have hcons : true :: unary acc = unary (acc + 1) := by
        simp [unary, List.replicate_succ]
      rw [hcons, ih (acc + 1) ys hlt]
      congr 2
      simp only [List.length_cons]
      omega

theorem listLengthUnaryWord_encodeList (xs : List Word) :
    listLengthUnaryWord (encodeList id xs) = unary xs.length := by
  unfold listLengthUnaryWord
  have h0 : ([] : Word) = unary 0 := rfl
  rw [h0, listLengthUnaryStep_encodeList _ 0 xs le_rfl, fst_pair, Nat.zero_add]

theorem polyTime_listLengthUnary (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => listLengthUnaryWord (f x)) := by
  have hstep : TMPolyTime listLengthUnaryStep := by
    have hrem := kit.comp kit.snd kit.id
    have hnext := kit.pair_fun (kit.comp (kit.cons true) kit.fst) (kit.comp kit.snd hrem)
    have hmid := kit.ite (kit.comp kit.isPair hrem) hnext (kit.const (pair [] []))
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty hrem) kit.id hmid)
    unfold listLengthUnaryStep
    dsimp only
    simp only [not_isEmpty_ite_bool]
  obtain ⟨c, k, hb⟩ := tmpoly_length_bound hf
  have hloop : TMPolyTime (fun x => (listLengthUnaryStep^[(f x).length]) (pair [] (f x))) := by
    refine kit.boundedLoop (kit.pair_fun (kit.const []) hf) hstep (kit.comp kit.unaryLen hf)
      (polyBound_addConst (polyBound_constMul 3 (polyBound_power c k)) 2) ?_
    intro x i hi
    obtain ⟨ha, hb', a, b, hab⟩ := length_listLengthUnaryStep_iter_le (f x) i
    rw [hab] at ha hb' ⊢
    simp only [fst_pair, sndWord_pair] at ha hb'
    rw [length_pair]
    have hx := hb x
    omega
  exact kit.comp (g := fst) (f := fun x => (listLengthUnaryStep^[(f x).length]) (pair [] (f x)))
    kit.fst hloop

def listGetStep (s : Word) : Word :=
  let k := fst s
  let rem := sndWord s
  if k.isEmpty || rem.isEmpty then s
  else if (unpair rem).isSome then pair k.tail (sndWord rem)
  else pair [] []

def listGetWord (idxUnary w : Word) : Word :=
  let s := (listGetStep^[idxUnary.length]) (pair idxUnary w)
  if (fst s).isEmpty && (unpair (sndWord s)).isSome then fst (sndWord s) else []

private theorem listGetStep_pair_succ (k y rest : Word) :
    listGetStep (pair (true :: k) (pair y rest)) = pair k rest := by
  unfold listGetStep; dsimp only; rw [fst_pair, sndWord_pair]
  have hne1 : (true :: k).isEmpty = false := rfl
  have hne2 : (pair y rest).isEmpty = false := List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
  rw [if_neg (by simp [hne1, hne2]), if_pos (by simp [unpair_pair]), List.tail_cons, sndWord_pair]

theorem length_listGetStep_iter_le (idx0 w0 : Word) (i : ℕ) :
    (fst ((listGetStep^[i]) (pair idx0 w0))).length ≤ idx0.length ∧
      (sndWord ((listGetStep^[i]) (pair idx0 w0))).length ≤ w0.length ∧
      ∃ a b, (listGetStep^[i]) (pair idx0 w0) = pair a b := by
  induction i with
  | zero =>
    exact ⟨by rw [Function.iterate_zero, id_eq, fst_pair],
      by rw [Function.iterate_zero, id_eq, sndWord_pair], idx0, w0, rfl⟩
  | succ i ih =>
    obtain ⟨ha, hb, a, b, hab⟩ := ih
    rw [hab] at ha hb
    simp only [fst_pair, sndWord_pair] at ha hb
    rw [Function.iterate_succ_apply', hab]
    unfold listGetStep
    dsimp only
    rw [fst_pair, sndWord_pair]
    split
    · exact ⟨by rw [fst_pair]; exact ha, by rw [sndWord_pair]; exact hb, a, b, rfl⟩
    · cases hu : unpair b with
      | none =>
        simp only [hu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [fst_pair, sndWord_pair]
        exact ⟨by simp, by simp, [], [], rfl⟩
      | some p =>
        have hp := pair_of_unpair hu
        have hlenb : b.length = 2 * p.1.length + 2 + p.2.length := by rw [hp, length_pair]
        have hsnd : sndWord b = p.2 := by rw [hp, sndWord_pair]
        simp only [hu, Option.isSome_some, ↓reduceIte, hsnd]
        rw [fst_pair, sndWord_pair]
        exact ⟨by simp; omega, by omega, a.tail, p.2, rfl⟩

theorem listGetStep_encodeList (k : ℕ) (xs : List Word) (hk : k ≤ xs.length) :
    (listGetStep^[k]) (pair (unary k) (encodeList id xs)) =
      pair [] (encodeList id (xs.drop k)) := by
  induction k generalizing xs with
  | zero => simp [unary]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases xs with
    | nil => simp at hk
    | cons y ys =>
      simp only [unary, List.replicate_succ, encodeList_cons, id_eq]
      rw [listGetStep_pair_succ]
      have hky : k ≤ ys.length := by simp at hk; omega
      exact ih ys hky

theorem listGetWord_encodeList (idx : ℕ) (xs : List Word) (hidx : idx < xs.length) :
    listGetWord (unary idx) (encodeList id xs) = xs[idx] := by
  unfold listGetWord
  dsimp only
  rw [length_unary, listGetStep_encodeList idx xs hidx.le, fst_pair, sndWord_pair, List.isEmpty_nil]
  have hdrop : xs.drop idx = xs[idx] :: xs.drop (idx + 1) := List.drop_eq_getElem_cons hidx
  rw [hdrop, encodeList_cons, id_eq, unpair_pair]
  simp

theorem polyTime_listGet (kit : PolyTimeKit) {idxFn listFn : Word → Word}
    (hidx : TMPolyTime idxFn) (hlist : TMPolyTime listFn) :
    TMPolyTime (fun x => listGetWord (idxFn x) (listFn x)) := by
  have hstep : TMPolyTime listGetStep := by
    have hstop := polyTime_or kit (kit.comp kit.isEmpty kit.fst) (kit.comp kit.isEmpty kit.snd)
    have hnext := kit.pair_fun (kit.comp kit.tail kit.fst) (kit.comp kit.snd kit.snd)
    have hmid := kit.ite (kit.comp kit.isPair kit.snd) hnext (kit.const (pair [] []))
    refine tmpoly_congr (fun s => ?_) (kit.ite hstop kit.id hmid)
    unfold listGetStep
    dsimp only
    simp only [not_isEmpty_ite_bool]
  obtain ⟨ci, ki, hbi⟩ := tmpoly_length_bound hidx
  obtain ⟨cl, kl, hbl⟩ := tmpoly_length_bound hlist
  have hloop : TMPolyTime (fun x =>
      (listGetStep^[(idxFn x).length]) (pair (idxFn x) (listFn x))) := by
    refine kit.boundedLoop (kit.pair_fun hidx hlist) hstep (kit.comp kit.unaryLen hidx)
      (polyBound_add (polyBound_addConst (polyBound_constMul 2 (polyBound_power ci ki)) 2)
        (polyBound_power cl kl)) ?_
    intro x i _
    obtain ⟨ha, hb, a, b, hab⟩ := length_listGetStep_iter_le (idxFn x) (listFn x) i
    rw [hab] at ha hb ⊢
    simp only [fst_pair, sndWord_pair] at ha hb
    rw [length_pair]
    have hi := hbi x
    have hl := hbl x
    omega
  refine tmpoly_congr (fun x => ?_)
    (kit.ite
      (polyTime_and kit (kit.comp kit.isEmpty (kit.comp kit.fst hloop))
        (kit.comp kit.isPair (kit.comp kit.snd hloop)))
      (kit.comp kit.fst (kit.comp kit.snd hloop))
      (kit.const []))
  unfold listGetWord
  dsimp only
  simp only [not_isEmpty_ite_bool]

def listSetPass1Step (s : Word) : Word :=
  let k := fst3 s
  let pref := snd3 s
  let rem := thd3 s
  if k.isEmpty || rem.isEmpty then s
  else if (unpair rem).isSome then pair3 k.tail (pair (fst rem) pref) (sndWord rem)
  else pair3 [] [] []

def listRevAppendStep (s : Word) : Word :=
  let pref := fst s
  let acc := sndWord s
  if pref.isEmpty then s
  else if (unpair pref).isSome then pair (sndWord pref) (pair (fst pref) acc)
  else pair [] []

def listSetWord (idxUnary newVal w : Word) : Word :=
  let s1 := (listSetPass1Step^[idxUnary.length]) (pair3 idxUnary [] w)
  let k := fst3 s1
  let pref := snd3 s1
  let rem := thd3 s1
  if k.isEmpty && (unpair rem).isSome then
    let rem' := pair newVal (sndWord rem)
    sndWord ((listRevAppendStep^[w.length]) (pair pref rem'))
  else w

private theorem listSetPass1Step_pair_succ (k pref y rest : Word) :
    listSetPass1Step (pair3 (true :: k) pref (pair y rest)) = pair3 k (pair y pref) rest := by
  unfold listSetPass1Step; dsimp only; rw [fst3_pair3, snd3_pair3, thd3_pair3]
  have hne1 : (true :: k).isEmpty = false := rfl
  have hne2 : (pair y rest).isEmpty = false := List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
  rw [if_neg (by simp [hne1, hne2]), if_pos (by simp [unpair_pair]), List.tail_cons,
    fst_pair, sndWord_pair]

private theorem listRevAppendStep_pair_nil (acc : Word) :
    listRevAppendStep (pair [] acc) = pair [] acc := by
  unfold listRevAppendStep; dsimp only; rw [fst_pair, sndWord_pair]; rfl

private theorem listRevAppendStep_pair_cons (y rest acc : Word) :
    listRevAppendStep (pair (pair y rest) acc) = pair rest (pair y acc) := by
  unfold listRevAppendStep; dsimp only; rw [fst_pair, sndWord_pair]
  have hne : (pair y rest).isEmpty = false := List.isEmpty_eq_false_iff.mpr (pair_ne_nil _ _)
  rw [if_neg (by simp [hne]), if_pos (by simp [unpair_pair]), fst_pair, sndWord_pair]

private theorem listRevAppendStep_nil_left (acc : Word) (t : ℕ) :
    (listRevAppendStep^[t]) (pair [] acc) = pair [] acc := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, listRevAppendStep_pair_nil]

theorem length_listSetPass1Step_iter_le (idx0 w0 : Word) (i : ℕ) :
    (fst3 ((listSetPass1Step^[i]) (pair3 idx0 [] w0))).length ≤ idx0.length ∧
      (snd3 ((listSetPass1Step^[i]) (pair3 idx0 [] w0))).length +
        (thd3 ((listSetPass1Step^[i]) (pair3 idx0 [] w0))).length ≤ w0.length ∧
      ∃ a b c, (listSetPass1Step^[i]) (pair3 idx0 [] w0) = pair3 a b c := by
  induction i with
  | zero =>
    refine ⟨?_, ?_, idx0, [], w0, rfl⟩
    · rw [Function.iterate_zero, id_eq, fst3_pair3]
    · rw [Function.iterate_zero, id_eq, snd3_pair3, thd3_pair3]; simp
  | succ i ih =>
    obtain ⟨hk, hpr, a, b, c, habc⟩ := ih
    rw [habc] at hk hpr
    simp only [fst3_pair3, snd3_pair3, thd3_pair3] at hk hpr
    rw [Function.iterate_succ_apply', habc]
    unfold listSetPass1Step
    dsimp only
    rw [fst3_pair3, snd3_pair3, thd3_pair3]
    split
    · exact ⟨by rw [fst3_pair3]; exact hk,
        by rw [snd3_pair3, thd3_pair3]; exact hpr, a, b, c, rfl⟩
    · cases hu : unpair c with
      | none =>
        simp only [hu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [fst3_pair3, snd3_pair3, thd3_pair3]
        exact ⟨by simp, by simp, [], [], [], rfl⟩
      | some p =>
        have hp := pair_of_unpair hu
        have hlenc : c.length = 2 * p.1.length + 2 + p.2.length := by rw [hp, length_pair]
        have hfc : fst c = p.1 := by rw [hp, fst_pair]
        have hsc : sndWord c = p.2 := by rw [hp, sndWord_pair]
        simp only [hu, Option.isSome_some, ↓reduceIte, hfc, hsc]
        rw [fst3_pair3, snd3_pair3, thd3_pair3, length_pair]
        exact ⟨by simp; omega, by omega, a.tail, pair p.1 b, p.2, rfl⟩

theorem length_listRevAppendStep_iter_le (pref0 acc0 : Word) (i : ℕ) :
    (fst ((listRevAppendStep^[i]) (pair pref0 acc0))).length +
      (sndWord ((listRevAppendStep^[i]) (pair pref0 acc0))).length ≤ pref0.length + acc0.length ∧
      ∃ a b, (listRevAppendStep^[i]) (pair pref0 acc0) = pair a b := by
  induction i with
  | zero =>
    exact ⟨by rw [Function.iterate_zero, id_eq, fst_pair, sndWord_pair], pref0, acc0, rfl⟩
  | succ i ih =>
    obtain ⟨hlen, a, b, hab⟩ := ih
    rw [hab] at hlen
    simp only [fst_pair, sndWord_pair] at hlen
    rw [Function.iterate_succ_apply', hab]
    unfold listRevAppendStep
    dsimp only
    rw [fst_pair, sndWord_pair]
    split
    · exact ⟨by rw [fst_pair, sndWord_pair]; exact hlen, a, b, rfl⟩
    · cases hu : unpair a with
      | none =>
        simp only [hu, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        rw [fst_pair, sndWord_pair]
        exact ⟨by simp, [], [], rfl⟩
      | some p =>
        have hp := pair_of_unpair hu
        have hlena : a.length = 2 * p.1.length + 2 + p.2.length := by rw [hp, length_pair]
        have hfa : fst a = p.1 := by rw [hp, fst_pair]
        have hsa : sndWord a = p.2 := by rw [hp, sndWord_pair]
        simp only [hu, Option.isSome_some, ↓reduceIte, hfa, hsa]
        rw [fst_pair, sndWord_pair, length_pair]
        exact ⟨by omega, p.2, pair p.1 b, rfl⟩

theorem listSetPass1Step_encodeList (k : ℕ) (pref rem : List Word) (hk : k ≤ rem.length) :
    (listSetPass1Step^[k]) (pair3 (unary k) (encodeList id pref) (encodeList id rem)) =
      pair3 [] (encodeList id ((rem.take k).reverse ++ pref)) (encodeList id (rem.drop k)) := by
  induction k generalizing pref rem with
  | zero => simp only [unary, List.replicate_zero, Function.iterate_zero, id_eq, List.take_zero,
      List.reverse_nil, List.nil_append, List.drop_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases rem with
    | nil => simp at hk
    | cons y ys =>
      simp only [unary, List.replicate_succ, encodeList_cons, id_eq]
      rw [listSetPass1Step_pair_succ]
      have hky : k ≤ ys.length := by simp at hk; omega
      have hcons : pair y (encodeList id pref) = encodeList id (y :: pref) := rfl
      have hrep : List.replicate k true = unary k := rfl
      rw [hcons, hrep, ih (y :: pref) ys hky]
      simp [List.take_succ_cons, List.drop_succ_cons]

theorem listRevAppendStep_encodeList (k : ℕ) (pref acc : List Word)
    (hk : (encodeList id pref).length ≤ k) :
    (listRevAppendStep^[k]) (pair (encodeList id pref) (encodeList id acc)) =
      pair [] (encodeList id (pref.reverse ++ acc)) := by
  induction k generalizing pref acc with
  | zero =>
    have hnil : encodeList id pref = [] := List.eq_nil_of_length_eq_zero (by omega)
    cases pref with
    | nil => simp
    | cons y ys => exact absurd hnil (pair_ne_nil _ _)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    cases pref with
    | nil =>
      rw [encodeList_nil, listRevAppendStep_pair_nil, listRevAppendStep_nil_left]
      simp
    | cons y ys =>
      simp only [encodeList_cons, id_eq]
      rw [listRevAppendStep_pair_cons]
      have hlt : (encodeList id ys).length ≤ k := by
        simp only [encodeList_cons, id_eq, length_pair] at hk
        omega
      have hcons : pair y (encodeList id acc) = encodeList id (y :: acc) := rfl
      rw [hcons, ih ys (y :: acc) hlt]
      simp

theorem listSetWord_encodeList (idx : ℕ) (v : Word) (xs : List Word) (hidx : idx < xs.length) :
    listSetWord (unary idx) v (encodeList id xs) = encodeList id (xs.set idx v) := by
  unfold listSetWord
  dsimp only
  rw [length_unary, ← encodeList_nil id, listSetPass1Step_encodeList idx [] xs hidx.le,
    fst3_pair3, snd3_pair3, thd3_pair3, List.append_nil]
  have hdrop : xs.drop idx = xs[idx] :: xs.drop (idx + 1) := List.drop_eq_getElem_cons hidx
  rw [hdrop, encodeList_cons, id_eq, unpair_pair]
  simp only [List.isEmpty_nil, Option.isSome_some, Bool.and_self, ↓reduceIte, sndWord_pair]
  have hlen : (encodeList id (xs.take idx).reverse).length ≤ (encodeList id xs).length := by
    have hlen_app : ∀ l1 l2 : List Word,
        (encodeList id (l1 ++ l2)).length =
          (encodeList id l1).length + (encodeList id l2).length := by
      intro l1 l2
      induction l1 with
      | nil => simp
      | cons b l1 ih1 => simp [encodeList_cons, length_pair, ih1]; omega
    have hrev : ∀ l : List Word, (encodeList id l.reverse).length = (encodeList id l).length := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp [List.reverse_cons, hlen_app, ih, encodeList_cons, length_pair]; omega
    rw [hrev]
    have hsplit : xs = xs.take idx ++ xs.drop idx := (List.take_append_drop idx xs).symm
    conv_rhs => rw [hsplit, hlen_app]
    omega
  have hcons_v : pair v (encodeList id (xs.drop (idx + 1))) = encodeList id (v :: xs.drop (idx + 1)) := rfl
  rw [hcons_v,
    listRevAppendStep_encodeList _ (xs.take idx).reverse (v :: xs.drop (idx + 1)) hlen,
    sndWord_pair, List.reverse_reverse, List.set_eq_take_cons_drop v hidx]

theorem polyTime_listSet (kit : PolyTimeKit) {idxFn valFn listFn : Word → Word}
    (hidx : TMPolyTime idxFn) (hval : TMPolyTime valFn) (hlist : TMPolyTime listFn) :
    TMPolyTime (fun x => listSetWord (idxFn x) (valFn x) (listFn x)) := by
  have hstep1 : TMPolyTime listSetPass1Step := by
    have hk := polyTime_fst3 kit kit.id
    have hpref := polyTime_snd3 kit kit.id
    have hrem := polyTime_thd3 kit kit.id
    have hstop := polyTime_or kit (kit.comp kit.isEmpty hk) (kit.comp kit.isEmpty hrem)
    have hnext := polyTime_pair3 kit (kit.comp kit.tail hk)
      (kit.pair_fun (kit.comp kit.fst hrem) hpref) (kit.comp kit.snd hrem)
    have hmid := kit.ite (kit.comp kit.isPair hrem) hnext (kit.const (pair3 [] [] []))
    refine tmpoly_congr (fun s => ?_) (kit.ite hstop kit.id hmid)
    unfold listSetPass1Step
    dsimp only
    simp only [not_isEmpty_ite_bool]
  have hstep2 : TMPolyTime listRevAppendStep := by
    have hnext := kit.pair_fun (kit.comp kit.snd kit.fst) (kit.pair_fun (kit.comp kit.fst kit.fst) kit.snd)
    have hmid := kit.ite (kit.comp kit.isPair kit.fst) hnext (kit.const (pair [] []))
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty kit.fst) kit.id hmid)
    unfold listRevAppendStep
    dsimp only
    simp only [not_isEmpty_ite_bool]
  obtain ⟨ci, ki, hbi⟩ := tmpoly_length_bound hidx
  obtain ⟨cv, kv, hbv⟩ := tmpoly_length_bound hval
  obtain ⟨cl, kl, hbl⟩ := tmpoly_length_bound hlist
  have hloop1 : TMPolyTime (fun x =>
      (listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x))) := by
    refine kit.boundedLoop (polyTime_pair3 kit hidx (kit.const []) hlist) hstep1
      (kit.comp kit.unaryLen hidx)
      (polyBound_addConst
        (polyBound_constMul 2 (polyBound_add (polyBound_power ci ki) (polyBound_power cl kl))) 4) ?_
    intro x i _
    obtain ⟨hk, hpr, a, b, c, habc⟩ := length_listSetPass1Step_iter_le (idxFn x) (listFn x) i
    rw [habc] at hk hpr ⊢
    simp only [fst3_pair3, snd3_pair3, thd3_pair3] at hk hpr
    rw [length_pair3]
    have hi := hbi x
    have hl := hbl x
    omega
  have hcond : TMPolyTime (fun x =>
      boolWord ((fst3 ((listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x)))).isEmpty &&
        (unpair (thd3 ((listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x))))).isSome)) := by
    refine tmpoly_congr (fun x => ?_)
      (polyTime_and kit (kit.comp kit.isEmpty (polyTime_fst3 kit hloop1))
        (kit.comp kit.isPair (polyTime_thd3 kit hloop1)))
    cases (fst3 ((listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x)))).isEmpty <;>
      cases (unpair (thd3 ((listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x))))).isSome <;>
      rfl
  have hrem' : TMPolyTime (fun x =>
      pair (valFn x) (sndWord (thd3 ((listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x)))))) :=
    kit.pair_fun hval (kit.comp (g := sndWord) kit.snd (polyTime_thd3 kit hloop1))
  have hinit2 : TMPolyTime (fun x =>
      pair (snd3 ((listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x))))
        (pair (valFn x) (sndWord (thd3 ((listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x))))))) :=
    kit.pair_fun (polyTime_snd3 kit hloop1) hrem'
  have hloop2 : TMPolyTime (fun x =>
      (listRevAppendStep^[(listFn x).length])
        (pair (snd3 ((listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x))))
          (pair (valFn x) (sndWord (thd3 ((listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x)))))))) := by
    refine kit.boundedLoop hinit2 hstep2 (kit.comp kit.unaryLen hlist)
      (polyBound_addConst
        (polyBound_constMul 2 (polyBound_add (polyBound_power cl kl)
          (polyBound_addConst (polyBound_constMul 2 (polyBound_power cv kv)) 2)))
        2) ?_
    intro x i _
    set p0 := snd3 ((listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x)))
    set a0 := pair (valFn x) (sndWord (thd3 ((listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x)))))
    obtain ⟨hlen, a, b, hab⟩ := length_listRevAppendStep_iter_le p0 a0 i
    rw [hab] at hlen ⊢
    simp only [fst_pair, sndWord_pair] at hlen
    have hpr : p0.length +
        (thd3 ((listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x)))).length ≤
        (listFn x).length :=
      (length_listSetPass1Step_iter_le (idxFn x) (listFn x) (idxFn x).length).2.1
    have hsnd_le : (sndWord (thd3 ((listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x))))).length ≤
        (thd3 ((listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x)))).length :=
      length_sndWord_le _
    rw [length_pair]
    have ha0 : a0.length = 2 * (valFn x).length + 2 +
        (sndWord (thd3 ((listSetPass1Step^[(idxFn x).length]) (pair3 (idxFn x) [] (listFn x))))).length :=
      length_pair _ _
    dsimp only [p0, a0] at hlen ha0 hpr
    have hv := hbv x
    have hl := hbl x
    omega
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hcond (kit.comp (g := sndWord) kit.snd hloop2) hlist)
  unfold listSetWord
  dsimp only
  simp only [not_isEmpty_boolWord]

def ofFnUnaryWithStep (f : Word → Word) (x : Word) (s : Word) : Word :=
  let k := fst s
  let acc := sndWord s
  if k.isEmpty then s
  else pair k.tail (pair (f (pair x k.tail)) acc)

def ofFnUnaryWithWord (f : Word → Word) (nUnary x : Word) : Word :=
  sndWord (((ofFnUnaryWithStep f x)^[nUnary.length]) (pair nUnary []))

theorem ofFnUnaryWithStep_iter (f : Word → Word) (x : Word) (k t : ℕ) (acc : List Word)
    (ht : t ≤ k) :
    ((ofFnUnaryWithStep f x)^[t]) (pair (unary k) (encodeList id acc)) =
      pair (unary (k - t))
        (encodeList id (((List.finRange t).map (fun j : Fin t => f (pair x (unary (k - t + j.val))))) ++ acc)) := by
  induction t generalizing acc with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rw [ih acc (by omega)]
    unfold ofFnUnaryWithStep
    dsimp only
    rw [fst_pair, sndWord_pair]
    have hpos : 0 < k - t := by omega
    have hsub : k - t = (k - (t + 1)) + 1 := by omega
    have hne : (unary (k - t)).isEmpty = false := by
      rw [hsub, unary, List.replicate_succ']; simp
    rw [if_neg (by simp [hne])]
    have htail : (unary (k - t)).tail = unary (k - (t + 1)) := by
      rw [hsub, unary, List.replicate_succ]; simp [unary]
    rw [htail]
    have hcons : pair (f (pair x (unary (k - (t + 1)))))
        (encodeList id (List.map (fun j : Fin t => f (pair x (unary (k - t + j.val)))) (List.finRange t) ++ acc)) =
        encodeList id (f (pair x (unary (k - (t + 1)))) ::
          (List.map (fun j : Fin t => f (pair x (unary (k - t + j.val)))) (List.finRange t) ++ acc)) := rfl
    rw [hcons]
    congr 1
    congr 1
    simp only [List.finRange_succ, List.map_cons, Fin.val_zero, Nat.add_zero, List.map_map,
      Function.comp_def, Fin.val_succ, List.cons_append]
    congr 2
    apply List.map_congr_left
    intro j _
    congr 3
    omega

theorem ofFnUnaryWithWord_eq (f : Word → Word) (n : ℕ) (x : Word) :
    ofFnUnaryWithWord f (unary n) x =
      encodeList id ((List.finRange n).map (fun i : Fin n => f (pair x (unary i.val)))) := by
  unfold ofFnUnaryWithWord
  rw [length_unary, ← encodeList_nil id, ofFnUnaryWithStep_iter f x n n [] le_rfl, sndWord_pair]
  simp only [Nat.sub_self, Nat.zero_add, List.append_nil]

theorem polyTime_ofFnUnaryWith (kit : PolyTimeKit) {f nFn : Word → Word}
    (hf : TMPolyTime f) (hn : TMPolyTime nFn) :
    TMPolyTime (fun x => ofFnUnaryWithWord f (nFn x) x) := by
  let step3 : Word → Word := fun s =>
    let x := fst3 s
    let k := snd3 s
    let acc := thd3 s
    if k.isEmpty then s
    else pair3 x k.tail (pair (f (pair x k.tail)) acc)
  have hstep3 : TMPolyTime step3 := by
    have hx := polyTime_fst3 kit kit.id
    have hk := polyTime_snd3 kit kit.id
    have hacc := polyTime_thd3 kit kit.id
    have htail := kit.comp kit.tail hk
    have hnext := polyTime_pair3 kit hx htail (kit.pair_fun (kit.comp hf (kit.pair_fun hx htail)) hacc)
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty hk) kit.id hnext)
    dsimp only [step3]
    simp only [not_isEmpty_ite_bool]
  have hstep_rel : ∀ x t s,
      (step3^[t]) (pair3 x (fst s) (sndWord s)) =
        pair3 x (fst (((ofFnUnaryWithStep f x)^[t]) s))
          (sndWord (((ofFnUnaryWithStep f x)^[t]) s)) := by
    intro x t
    induction t with
    | zero => intro s; simp only [Function.iterate_zero, id_eq]
    | succ t ih =>
      intro s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      dsimp only [step3]
      unfold ofFnUnaryWithStep
      dsimp only
      rw [fst3_pair3, snd3_pair3, thd3_pair3]
      split
      · rfl
      · simp only [fst_pair, sndWord_pair]
  obtain ⟨cf, kf, hbf⟩ := tmpoly_length_bound hf
  obtain ⟨cn, kn, hbn⟩ := tmpoly_length_bound hn
  have hbound : TMPolyBound (fun m =>
      2 * m + 2 * (_root_.Complexity.powerBound cn kn m) +
        _root_.Complexity.powerBound cn kn m *
          (2 * _root_.Complexity.powerBound cf kf (2 * m + 2 + _root_.Complexity.powerBound cn kn m) + 2) +
        4) :=
    polyBound_addConst
      (polyBound_add
        (polyBound_add (polyBound_constMul 2 polyBound_id) (polyBound_constMul 2 (polyBound_power cn kn)))
        (polyBound_mul (polyBound_power cn kn)
          (polyBound_addConst
            (polyBound_constMul 2
              (polyBound_comp (polyBound_power cf kf)
                (polyBound_add (polyBound_addConst (polyBound_constMul 2 polyBound_id) 2) (polyBound_power cn kn))))
            2)))
      4
  have hloop : TMPolyTime (fun x => (step3^[(nFn x).length]) (pair3 x (nFn x) [])) := by
    refine kit.boundedLoop (polyTime_pair3 kit kit.id hn (kit.const [])) hstep3
      (kit.comp kit.unaryLen hn) hbound ?_
    intro x i hi
    have hstep_len : ∀ t ≤ (nFn x).length,
        (fst3 ((step3^[t]) (pair3 x (nFn x) []))) = x ∧
        (snd3 ((step3^[t]) (pair3 x (nFn x) []))).length ≤ (nFn x).length ∧
        (thd3 ((step3^[t]) (pair3 x (nFn x) []))).length ≤
          t * (2 * _root_.Complexity.powerBound cf kf (2 * x.length + 2 + (nFn x).length) + 2) ∧
        ∃ k a, (step3^[t]) (pair3 x (nFn x) []) = pair3 x k a := by
      intro t ht
      induction t with
      | zero =>
        refine ⟨?_, ?_, ?_, nFn x, [], rfl⟩
        · rw [Function.iterate_zero, id_eq, fst3_pair3]
        · rw [Function.iterate_zero, id_eq, snd3_pair3]
        · rw [Function.iterate_zero, id_eq, thd3_pair3]; simp only [List.length_nil, Nat.zero_mul,
            le_refl]
      | succ t ih =>
        obtain ⟨_, hk, hacc, k, a, hka⟩ := ih (by omega)
        rw [hka] at hk hacc
        simp only [snd3_pair3, thd3_pair3] at hk hacc
        rw [Function.iterate_succ_apply', hka]
        dsimp only [step3]
        rw [fst3_pair3, snd3_pair3, thd3_pair3]
        split
        · exact ⟨by rw [fst3_pair3], by rw [snd3_pair3]; exact hk,
            by rw [thd3_pair3]; exact hacc.trans (Nat.mul_le_mul_right _ (Nat.le_succ t)), k, a, rfl⟩
        · have hpair_len : (pair x k.tail).length ≤ 2 * x.length + 2 + (nFn x).length := by
            rw [length_pair]
            have : k.tail.length ≤ k.length := by simp
            omega
          have hfl : (f (pair x k.tail)).length ≤
              _root_.Complexity.powerBound cf kf (2 * x.length + 2 + (nFn x).length) :=
            (hbf _).trans (_root_.Complexity.powerBound_mono cf kf hpair_len)
          rw [fst3_pair3, snd3_pair3, thd3_pair3, length_pair]
          refine ⟨rfl, by simp; omega, ?_, k.tail, pair (f (pair x k.tail)) a, rfl⟩
          calc 2 * (f (pair x k.tail)).length + 2 + a.length
              ≤ 2 * _root_.Complexity.powerBound cf kf (2 * x.length + 2 + (nFn x).length) + 2 +
                  t * (2 * _root_.Complexity.powerBound cf kf (2 * x.length + 2 + (nFn x).length) + 2) := by
                omega
            _ = (t + 1) * (2 * _root_.Complexity.powerBound cf kf (2 * x.length + 2 + (nFn x).length) + 2) := by
                ring
    obtain ⟨_, hk, hacc, k, a, hka⟩ := hstep_len i hi
    rw [hka] at hk hacc ⊢
    simp only [snd3_pair3, thd3_pair3] at hk hacc
    rw [length_pair3]
    have hnx := hbn x
    have hmono : _root_.Complexity.powerBound cf kf (2 * x.length + 2 + (nFn x).length) ≤
        _root_.Complexity.powerBound cf kf (2 * x.length + 2 + _root_.Complexity.powerBound cn kn x.length) :=
      _root_.Complexity.powerBound_mono cf kf (by omega)
    have hacc' : a.length ≤ _root_.Complexity.powerBound cn kn x.length *
        (2 * _root_.Complexity.powerBound cf kf
          (2 * x.length + 2 + _root_.Complexity.powerBound cn kn x.length) + 2) := by
      calc a.length ≤ i * (2 * _root_.Complexity.powerBound cf kf (2 * x.length + 2 + (nFn x).length) + 2) := hacc
        _ ≤ (nFn x).length * (2 * _root_.Complexity.powerBound cf kf (2 * x.length + 2 + (nFn x).length) + 2) :=
          Nat.mul_le_mul_right _ hi
        _ ≤ _root_.Complexity.powerBound cn kn x.length *
            (2 * _root_.Complexity.powerBound cf kf
              (2 * x.length + 2 + _root_.Complexity.powerBound cn kn x.length) + 2) :=
          Nat.mul_le_mul hnx (by omega)
    omega
  refine tmpoly_congr (fun x => ?_) (polyTime_thd3 kit hloop)
  have h := hstep_rel x (nFn x).length (pair (nFn x) [])
  rw [fst_pair, sndWord_pair] at h
  rw [h, thd3_pair3]
  rfl

def ofFnUnaryWord (f : Word → Word) (nUnary : Word) : Word :=
  ofFnUnaryWithWord (fun p => f (sndWord p)) nUnary []

theorem ofFnUnaryWord_eq (f : Word → Word) (n : ℕ) :
    ofFnUnaryWord f (unary n) =
      encodeList id ((List.finRange n).map (fun i : Fin n => f (unary i.val))) := by
  unfold ofFnUnaryWord
  rw [ofFnUnaryWithWord_eq]
  simp only [sndWord_pair]

private theorem ofFnUnaryWithStep_ignore_fst (f : Word → Word) (x y : Word) (t : ℕ) (s : Word) :
    ((ofFnUnaryWithStep (fun p => f (sndWord p)) x)^[t]) s =
      ((ofFnUnaryWithStep (fun p => f (sndWord p)) y)^[t]) s := by
  induction t generalizing s with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : ofFnUnaryWithStep (fun p => f (sndWord p)) x s =
        ofFnUnaryWithStep (fun p => f (sndWord p)) y s := by
      unfold ofFnUnaryWithStep
      dsimp only
      rw [sndWord_pair, sndWord_pair]
    rw [h1, ih]

theorem polyTime_ofFnUnary (kit : PolyTimeKit) {f nFn : Word → Word}
    (hf : TMPolyTime f) (hn : TMPolyTime nFn) :
    TMPolyTime (fun x => ofFnUnaryWord f (nFn x)) := by
  refine tmpoly_congr (fun x => ?_)
    (polyTime_ofFnUnaryWith kit (kit.comp hf kit.snd) hn)
  unfold ofFnUnaryWord ofFnUnaryWithWord
  rw [ofFnUnaryWithStep_ignore_fst f [] x]

/-! ## 2. Canonical `ℕ`, `ℤ`, `ℚ` Codecs and Exact Polynomial-Time Binary Arithmetic -/

/-! ### Bitwise canonicalization and `encodeNat` characterization -/

def stripLeadingFalseStep (s : Word) : Word :=
  if s.isEmpty then s
  else if headBit s then s
  else s.tail

def stripLeadingFalseWord (w : Word) : Word :=
  (stripLeadingFalseStep^[w.length]) w

def canonBitsWord (bs : Word) : Word :=
  let r := stripLeadingFalseWord bs.reverse
  if r.isEmpty then [false] else r.reverse

theorem length_stripLeadingFalseStep_iter_le (w : Word) (i : ℕ) :
    ((stripLeadingFalseStep^[i]) w).length ≤ w.length := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    unfold stripLeadingFalseStep
    split
    · exact ih
    · split
      · exact ih
      · exact (by simp : ((stripLeadingFalseStep^[i]) w).tail.length ≤ ((stripLeadingFalseStep^[i]) w).length).trans ih

private theorem stripLeadingFalseStep_nil (t : ℕ) :
    (stripLeadingFalseStep^[t]) [] = [] := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem stripLeadingFalseStep_cons_true (bs : Word) (t : ℕ) :
    (stripLeadingFalseStep^[t]) (true :: bs) = true :: bs := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

private theorem stripLeadingFalse_all_false (n : ℕ) :
    ∀ k, n ≤ k → (stripLeadingFalseStep^[k]) (List.replicate n false) = [] := by
  induction n with
  | zero => intro k _; simp [stripLeadingFalseStep_nil]
  | succ n ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply, List.replicate_succ]
      have h1 : stripLeadingFalseStep (false :: List.replicate n false) = List.replicate n false := by
        rfl
      rw [h1]
      exact ih k (by omega)

theorem stripLeadingFalse_spec (w : Word) :
    ∃ k, w = List.replicate k false ++ stripLeadingFalseWord w ∧
      (stripLeadingFalseWord w = [] ∨ headBit (stripLeadingFalseWord w) = true) := by
  have hgen : ∀ n (u : Word), u.length ≤ n →
      ∃ k, u = List.replicate k false ++ (stripLeadingFalseStep^[n]) u ∧
        ((stripLeadingFalseStep^[n]) u = [] ∨ headBit ((stripLeadingFalseStep^[n]) u) = true) := by
    intro n
    induction n with
    | zero =>
      intro u hu
      have hnil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      exact ⟨0, rfl, Or.inl rfl⟩
    | succ n ih =>
      intro u hu
      rw [Function.iterate_succ_apply]
      cases u with
      | nil =>
        have h0 : stripLeadingFalseStep [] = [] := rfl
        rw [h0, stripLeadingFalseStep_nil]
        exact ⟨0, rfl, Or.inl rfl⟩
      | cons b bs =>
        cases b
        · have hstep : stripLeadingFalseStep (false :: bs) = bs := rfl
          rw [hstep]
          obtain ⟨k, hbk, hhead⟩ := ih bs (by simp at hu; omega)
          refine ⟨k + 1, ?_, hhead⟩
          rw [List.replicate_succ, List.cons_append, ← hbk]
        · have h0 : stripLeadingFalseStep (true :: bs) = true :: bs := rfl
          rw [h0, stripLeadingFalseStep_cons_true]
          exact ⟨0, rfl, Or.inr rfl⟩
  exact hgen w.length w le_rfl

theorem bitsToNat_append_replicate_false (w : Word) (k : ℕ) :
    bitsToNat (w ++ List.replicate k false) = bitsToNat w := by
  induction w with
  | nil =>
    simp only [List.nil_append]
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, bitsToNat, ih]
  | cons b bs ih => simp [bitsToNat, ih]

theorem natToBits_length_bitsToNat (w : Word) :
    natToBits w.length (bitsToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, natToBits, bitsToNat]
    cases b
    · simp [ih]
    · have hmod : (1 + 2 * bitsToNat bs) % 2 = 1 := by omega
      have hdiv : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
      simp [hmod, hdiv, ih]

private theorem bitsToNat_append_true (w : Word) :
    bitsToNat (w ++ [true]) = bitsToNat w + 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [List.cons_append, bitsToNat, ih, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

theorem encodeNat_of_snoc_true (w : Word) :
    encodeNat (bitsToNat (w ++ [true])) = w ++ [true] := by
  have hge : 2 ^ w.length ≤ bitsToNat (w ++ [true]) := by
    rw [bitsToNat_append_true]; omega
  have hlt : bitsToNat (w ++ [true]) < 2 ^ (w.length + 1) := by
    simpa [List.length_append] using bitsToNat_lt_two_pow (w ++ [true])
  have hpos : bitsToNat (w ++ [true]) ≠ 0 := by
    have : 0 < 2 ^ w.length := Nat.pow_pos (by decide)
    omega
  have hlog : (bitsToNat (w ++ [true])).log2 = w.length := by
    have h1 : w.length ≤ (bitsToNat (w ++ [true])).log2 :=
      (Nat.le_log2 hpos).mpr hge
    have h2 : (bitsToNat (w ++ [true])).log2 < w.length + 1 :=
      (Nat.log2_lt hpos).mpr hlt
    omega
  unfold encodeNat
  rw [hlog]
  simpa [List.length_append] using natToBits_length_bitsToNat (w ++ [true])

theorem canonBitsWord_eq_encodeNat (bs : Word) :
    canonBitsWord bs = encodeNat (bitsToNat bs) := by
  unfold canonBitsWord
  obtain ⟨k, hrev, hhead⟩ := stripLeadingFalse_spec bs.reverse
  generalize hr_eq : stripLeadingFalseWord bs.reverse = r at hrev hhead ⊢
  have hbs : bs = r.reverse ++ List.replicate k false := by
    have := congrArg List.reverse hrev
    simpa [List.reverse_append, List.reverse_replicate] using this
  have hval : bitsToNat bs = bitsToNat r.reverse := by
    conv_lhs => rw [hbs, bitsToNat_append_replicate_false]
  rcases hhead with hr | htrue
  · subst hr
    simp only [List.isEmpty_nil, ↓reduceIte, hval, List.reverse_nil]
    rfl
  · cases r with
    | nil => simp [headBit] at htrue
    | cons b rs =>
      simp only [headBit_cons] at htrue
      subst htrue
      dsimp only
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hval, List.reverse_cons]
      exact (encodeNat_of_snoc_true rs.reverse).symm

theorem length_canonBitsWord_le (bs : Word) :
    (canonBitsWord bs).length ≤ max 1 bs.length := by
  unfold canonBitsWord
  dsimp only
  split
  · simp
  · have h := length_stripLeadingFalseStep_iter_le bs.reverse bs.reverse.length
    change (stripLeadingFalseWord bs.reverse).length ≤ bs.reverse.length at h
    rw [List.length_reverse] at h ⊢
    omega

theorem polyTime_canonBits (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => canonBitsWord (f x)) := by
  have hstep : TMPolyTime stripLeadingFalseStep := by
    have hnext := kit.ite (polyTime_headBitWord kit kit.id) kit.id kit.tail
    refine tmpoly_congr (fun s => ?_) (kit.ite kit.isEmpty kit.id hnext)
    unfold stripLeadingFalseStep
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  obtain ⟨c, k, hb⟩ := tmpoly_length_bound hf
  have hrev : TMPolyTime (fun x => (f x).reverse) := kit.comp kit.reverse hf
  have hstrip : TMPolyTime (fun x => stripLeadingFalseWord (f x).reverse) := by
    refine kit.boundedLoop hrev hstep (kit.comp kit.unaryLen hrev) (polyBound_power c k) ?_
    intro x i _
    exact (length_stripLeadingFalseStep_iter_le (f x).reverse i).trans (by simpa using hb x)
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (kit.comp kit.isEmpty hstrip) (kit.const [false]) (kit.comp kit.reverse hstrip))
  unfold canonBitsWord
  dsimp only
  simp only [not_isEmpty_ite_bool]

/-! ### Validity recognizers (`isValidUnaryWord`, `isValidNatWord`, `isValidIntWord`) -/

def isValidUnaryStep (s : Word) : Word :=
  let ok := fst s
  let rem := sndWord s
  if ok.isEmpty || rem.isEmpty then s
  else if headBit rem then pair [true] rem.tail
  else pair [] []

def isValidUnaryWord (w : Word) : Word :=
  fst ((isValidUnaryStep^[w.length]) (pair [true] w))

private theorem isValidUnaryStep_true_nil (t : ℕ) :
    (isValidUnaryStep^[t]) (pair [true] []) = pair [true] [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold isValidUnaryStep; dsimp only; rw [fst_pair, sndWord_pair]; rfl

private theorem isValidUnaryStep_false_nil (t : ℕ) :
    (isValidUnaryStep^[t]) (pair [] []) = pair [] [] := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold isValidUnaryStep; dsimp only; rw [fst_pair, sndWord_pair]; rfl

theorem length_isValidUnaryStep_iter_le (w : Word) (i : ℕ) :
    (fst ((isValidUnaryStep^[i]) (pair [true] w))).length ≤ 1 ∧
      (sndWord ((isValidUnaryStep^[i]) (pair [true] w))).length ≤ w.length ∧
      ∃ a b, (isValidUnaryStep^[i]) (pair [true] w) = pair a b := by
  induction i with
  | zero =>
    exact ⟨by simp only [Function.iterate_zero, id_eq, fst_pair, List.length_cons, List.length_nil,
        le_refl],
      by simp only [Function.iterate_zero, id_eq, sndWord_pair, le_refl], [true], w, rfl⟩
  | succ i ih =>
    obtain ⟨h1, h2, a, b, hab⟩ := ih
    rw [hab] at h1 h2
    simp only [fst_pair, sndWord_pair] at h1 h2
    rw [Function.iterate_succ_apply', hab]
    unfold isValidUnaryStep; dsimp only; rw [fst_pair, sndWord_pair]
    split
    · exact ⟨by simp only [fst_pair]; exact h1, by simp only [sndWord_pair]; exact h2, a, b, rfl⟩
    · split
      · exact ⟨by simp only [fst_pair, List.length_cons, List.length_nil, le_refl],
          by simp only [sndWord_pair, List.length_tail]; omega, [true], b.tail, rfl⟩
      · exact ⟨by simp only [fst_pair, List.length_nil, Nat.zero_le],
          by simp only [sndWord_pair, List.length_nil, Nat.zero_le], [], [], rfl⟩

theorem isValidUnaryWord_eq_true_iff (w : Word) :
    (!(isValidUnaryWord w).isEmpty) = true ↔ (decodeUnary w).isSome := by
  have hstep : ∀ k (u : Word), u.length ≤ k →
      ((!(fst ((isValidUnaryStep^[k]) (pair [true] u))).isEmpty) = true ↔
        u.all (fun b => b) = true) := by
    intro k
    induction k with
    | zero =>
      intro u hu
      have hnil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [Function.iterate_zero, id_eq, fst_pair]
      simp
    | succ k ih =>
      intro u hu
      rw [Function.iterate_succ_apply]
      cases u with
      | nil =>
        have h0 : isValidUnaryStep (pair [true] []) = pair [true] [] := by
          unfold isValidUnaryStep; dsimp only; rw [fst_pair, sndWord_pair]; rfl
        rw [h0, isValidUnaryStep_true_nil, fst_pair]
        simp
      | cons b bs =>
        have h0 : isValidUnaryStep (pair [true] (b :: bs)) =
            if b then pair [true] bs else pair [] [] := by
          unfold isValidUnaryStep; dsimp only; rw [fst_pair, sndWord_pair]
          cases b <;> rfl
        rw [h0]
        cases b
        · rw [if_neg Bool.false_ne_true, isValidUnaryStep_false_nil, fst_pair]
          simp
        · simp only [↓reduceIte, List.all_cons, Bool.true_and]
          exact ih bs (by simp at hu; omega)
  unfold isValidUnaryWord decodeUnary
  rw [hstep w.length w le_rfl]
  cases w.all (fun b => b) <;> simp

theorem polyTime_isValidUnary (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => isValidUnaryWord (f x)) := by
  have hstep : TMPolyTime isValidUnaryStep := by
    have hstop := polyTime_or kit (kit.comp kit.isEmpty kit.fst) (kit.comp kit.isEmpty kit.snd)
    have hnext := kit.ite (polyTime_headBitWord kit kit.snd)
      (kit.pair_fun (kit.const [true]) (kit.comp kit.tail kit.snd)) (kit.const (pair [] []))
    refine tmpoly_congr (fun s => ?_) (kit.ite hstop kit.id hnext)
    unfold isValidUnaryStep
    dsimp only
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  obtain ⟨c, k, hb⟩ := tmpoly_length_bound hf
  have hloop : TMPolyTime (fun x => (isValidUnaryStep^[(f x).length]) (pair [true] (f x))) := by
    refine kit.boundedLoop (kit.pair_fun (kit.const [true]) hf) hstep (kit.comp kit.unaryLen hf)
      (polyBound_addConst (polyBound_power c k) 4) ?_
    intro x i _
    obtain ⟨h1, h2, a, b, hab⟩ := length_isValidUnaryStep_iter_le (f x) i
    rw [hab] at h1 h2 ⊢
    simp only [fst_pair, sndWord_pair] at h1 h2
    rw [length_pair]
    have hx := hb x
    omega
  exact kit.comp (g := fst) (f := fun x => (isValidUnaryStep^[(f x).length]) (pair [true] (f x)))
    kit.fst hloop

def isValidNatWord (w : Word) : Word :=
  boolWord (w == canonBitsWord w)

theorem isValidNatWord_eq_true_iff (w : Word) :
    (!(isValidNatWord w).isEmpty) = true ↔ (decodeNat w).isSome := by
  unfold isValidNatWord
  rw [not_isEmpty_boolWord, beq_iff_eq, canonBitsWord_eq_encodeNat]
  constructor
  · intro hw
    rw [hw, decodeNat_encodeNat]
    rfl
  · intro hs
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp hs
    have hwn := (decodeNat_eq_some_iff w n).mp hn
    rw [hwn]
    unfold encodeNat
    rw [natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ n)]

theorem polyTime_isValidNat (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => isValidNatWord (f x)) := by
  refine tmpoly_congr (fun x => ?_) (kit.wordEq hf (polyTime_canonBits kit hf))
  unfold isValidNatWord
  cases (f x == canonBitsWord (f x)) <;> rfl

def isValidIntWord (w : Word) : Word :=
  boolWord (!(w.isEmpty) && !(isValidNatWord w.tail).isEmpty && !(w == [true, false]))

theorem isValidIntWord_eq_true_iff (w : Word) :
    (!(isValidIntWord w).isEmpty) = true ↔ (decodeInt w).isSome := by
  unfold isValidIntWord
  rw [not_isEmpty_boolWord]
  cases w with
  | nil => simp [decodeInt]
  | cons neg rest =>
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.tail_cons,
      Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
    have hnat_iff := isValidNatWord_eq_true_iff rest
    have hnat_empty : (isValidNatWord rest).isEmpty = false ↔ (!(isValidNatWord rest).isEmpty) = true := by
      cases (isValidNatWord rest).isEmpty <;> simp
    rw [hnat_empty, hnat_iff]
    unfold decodeInt
    dsimp only
    constructor
    · rintro ⟨hnat, hne⟩
      obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp hnat
      have hrest : rest = encodeNat m := (decodeNat_eq_some_iff rest m).mp hm
      have hcond : rest = natToBits ((bitsToNat rest).log2 + 1) (bitsToNat rest) ∧
          (neg = false ∨ 0 < bitsToNat rest) := by
        have hbits : bitsToNat rest = m := by
          rw [hrest]; exact natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ m)
        rw [hbits]
        refine ⟨hrest, ?_⟩
        cases neg
        · left; rfl
        · right
          by_contra hm0
          have hm' : m = 0 := by omega
          subst hm'
          exact hne (by rw [hrest]; rfl)
      rw [if_pos hcond]
      rfl
    · intro hs
      split at hs
      · rename_i hcond
        rcases hcond with ⟨hrest, hsign⟩
        refine ⟨?_, ?_⟩
        · rw [hrest]
          have hm : encodeNat (bitsToNat rest) = natToBits ((bitsToNat rest).log2 + 1) (bitsToNat rest) := rfl
          rw [← hm, decodeNat_encodeNat]
          rfl
        · intro htf
          have h1 := List.cons.inj htf
          rcases h1 with ⟨rfl, rfl⟩
          simp [bitsToNat] at hsign
      · simp at hs

theorem polyTime_isValidInt (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => isValidIntWord (f x)) := by
  have h1 := polyTime_not kit (kit.comp kit.isEmpty hf)
  have h2 := polyTime_isValidNat kit (kit.comp kit.tail hf)
  have h3 := polyTime_not kit (kit.wordEq hf (kit.const [true, false]))
  refine tmpoly_congr (fun x => ?_) (polyTime_and kit (polyTime_and kit h1 h2) h3)
  unfold isValidIntWord
  simp only [not_isEmpty_ite_bool]
  cases (f x).isEmpty <;> cases (isValidNatWord (f x).tail).isEmpty <;>
    cases (f x == [true, false]) <;> rfl

/-! ### Exact `ℕ` arithmetic (`natAddWord`, `natLtWord`, `natLeWord`, `natEqWord`, `natSubWord`, `natMulWord`) -/

def natAddStep (s : Word) : Word :=
  let acc := fst4 s
  let carry := snd4 s
  let ra := thd4 s
  let rb := fth4 s
  if ra.isEmpty && rb.isEmpty && carry.isEmpty then s
  else
    let ba := headBit ra
    let bb := headBit rb
    let bc := !carry.isEmpty
    let sumBit := xor (xor ba bb) bc
    let newCarry := (ba && bb) || (ba && bc) || (bb && bc)
    pair4 (sumBit :: acc) (boolWord newCarry) ra.tail rb.tail

def natAddWord (wa wb : Word) : Word :=
  let s := (natAddStep^[(pair wa wb).length]) (pair4 [] [] wa wb)
  canonBitsWord (fst4 s).reverse

private theorem bitsToNat_snoc (w : Word) (b : Bool) :
    bitsToNat (w ++ [b]) = bitsToNat w + 2 ^ w.length * (if b then 1 else 0) := by
  induction w with
  | nil => cases b <;> simp [bitsToNat]
  | cons a w ih =>
    simp only [List.cons_append, bitsToNat, ih, List.length_cons, pow_succ']
    ring

private theorem bitsToNat_eq_headBit_add_two_mul_tail (w : Word) :
    bitsToNat w = (if headBit w then 1 else 0) + 2 * bitsToNat w.tail := by
  cases w with
  | nil => simp [bitsToNat, headBit]
  | cons b bs => simp [bitsToNat, headBit]

private theorem natAddStep_inv (wa wb : Word) (i : ℕ) :
    (fst4 ((natAddStep^[i]) (pair4 [] [] wa wb))).length ≤ i ∧
    (snd4 ((natAddStep^[i]) (pair4 [] [] wa wb))).length ≤ 1 ∧
    (thd4 ((natAddStep^[i]) (pair4 [] [] wa wb))).length ≤ wa.length - min i wa.length ∧
    (fth4 ((natAddStep^[i]) (pair4 [] [] wa wb))).length ≤ wb.length - min i wb.length ∧
    (max wa.length wb.length + 1 ≤ i →
      thd4 ((natAddStep^[i]) (pair4 [] [] wa wb)) = [] ∧
      fth4 ((natAddStep^[i]) (pair4 [] [] wa wb)) = [] ∧
      snd4 ((natAddStep^[i]) (pair4 [] [] wa wb)) = []) ∧
    bitsToNat (fst4 ((natAddStep^[i]) (pair4 [] [] wa wb))).reverse +
      2 ^ (fst4 ((natAddStep^[i]) (pair4 [] [] wa wb))).length *
        ((if !(snd4 ((natAddStep^[i]) (pair4 [] [] wa wb))).isEmpty then 1 else 0) +
          bitsToNat (thd4 ((natAddStep^[i]) (pair4 [] [] wa wb))) +
          bitsToNat (fth4 ((natAddStep^[i]) (pair4 [] [] wa wb)))) =
      bitsToNat wa + bitsToNat wb ∧
    ∃ a b c d, (natAddStep^[i]) (pair4 [] [] wa wb) = pair4 a b c d := by
  induction i with
  | zero =>
    refine ⟨by simp only [Function.iterate_zero, id_eq, fst4_pair4, List.length_nil, le_refl],
      by simp only [Function.iterate_zero, id_eq, snd4_pair4, List.length_nil, Nat.zero_le],
      by simp only [Function.iterate_zero, id_eq, thd4_pair4, Nat.zero_min, Nat.sub_zero, le_refl],
      by simp only [Function.iterate_zero, id_eq, fth4_pair4, Nat.zero_min, Nat.sub_zero, le_refl], ?_, ?_,
      [], [], wa, wb, rfl⟩
    · intro h; omega
    · simp only [Function.iterate_zero, id_eq, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
        List.reverse_nil, bitsToNat, List.length_nil, pow_zero, List.isEmpty_nil, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.one_mul]
  | succ i ih =>
    rcases ih with ⟨ha, hb, hc, hd, hstop, hval, a, b, c, d, habcd⟩
    rw [habcd] at ha hb hc hd hstop hval
    simp only [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4] at ha hb hc hd hstop hval
    rw [Function.iterate_succ_apply', habcd]
    unfold natAddStep
    dsimp only
    rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4]
    by_cases hdone : (c.isEmpty && d.isEmpty && b.isEmpty) = true
    · rw [if_pos hdone]
      simp only [Bool.and_eq_true, List.isEmpty_iff] at hdone
      rcases hdone with ⟨⟨hc0, hd0⟩, hb0⟩
      refine ⟨by rw [fst4_pair4]; omega, by rw [snd4_pair4]; exact hb,
        by rw [thd4_pair4, hc0]; simp, by rw [fth4_pair4, hd0]; simp, ?_, ?_, a, b, c, d, rfl⟩
      · intro _; rw [thd4_pair4, fth4_pair4, snd4_pair4]; exact ⟨hc0, hd0, hb0⟩
      · rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4]; exact hval
    · rw [if_neg hdone]
      rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4]
      have hlen_c : c.tail.length ≤ wa.length - min (i + 1) wa.length := by
        simp only [List.length_tail]; omega
      have hlen_d : d.tail.length ≤ wb.length - min (i + 1) wb.length := by
        simp only [List.length_tail]; omega
      refine ⟨by simp only [List.length_cons]; omega, length_boolWord_le _, hlen_c, hlen_d, ?_, ?_,
        _ :: a, boolWord _, c.tail, d.tail, rfl⟩
      · intro hge
        have hprev : max wa.length wb.length ≤ i := by omega
        have hct0 : c = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hdt0 : d = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hct0 hdt0
        simp [headBit]
      · rw [List.reverse_cons, bitsToNat_snoc, List.length_reverse, List.length_cons]
        have hca := bitsToNat_eq_headBit_add_two_mul_tail c
        have hdb := bitsToNat_eq_headBit_add_two_mul_tail d
        have hbit : (if headBit c then 1 else 0) + (if headBit d then 1 else 0) +
            (if !b.isEmpty then 1 else 0) =
            (if xor (xor (headBit c) (headBit d)) (!b.isEmpty) then 1 else 0) +
              2 * (if (headBit c && headBit d) || (headBit c && !b.isEmpty) ||
                (headBit d && !b.isEmpty) then 1 else 0) := by
          cases headBit c <;> cases headBit d <;> cases !b.isEmpty <;> decide
        rw [not_isEmpty_boolWord, pow_succ]
        have hmul := congrArg (2 ^ a.length * ·) hbit
        rw [← hval, hca, hdb]
        linarith [hmul]

theorem natAddWord_eq (wa wb : Word) :
    natAddWord wa wb = encodeNat (bitsToNat wa + bitsToNat wb) := by
  unfold natAddWord
  dsimp only
  have hinv := natAddStep_inv wa wb (pair wa wb).length
  have hlen : max wa.length wb.length + 1 ≤ (pair wa wb).length := by
    rw [length_pair]; omega
  obtain ⟨hc, hd, hb⟩ := hinv.2.2.2.2.1 hlen
  have hval := hinv.2.2.2.2.2.1
  rw [hc, hd, hb] at hval
  simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, bitsToNat,
    Nat.add_zero, Nat.mul_zero] at hval
  rw [canonBitsWord_eq_encodeNat, hval]

theorem natAddWord_encodeNat (a b : ℕ) :
    natAddWord (encodeNat a) (encodeNat b) = encodeNat (a + b) := by
  rw [natAddWord_eq]
  simp only [encodeNat, natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ a),
    natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ b)]

theorem polyTime_natAdd (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => natAddWord (fa x) (fb x)) := by
  have hstep : TMPolyTime natAddStep := by
    have hacc := polyTime_fst4 kit kit.id
    have hcar := polyTime_snd4 kit kit.id
    have hra := polyTime_thd4 kit kit.id
    have hrb := polyTime_fth4 kit kit.id
    have hstop := polyTime_and kit
      (polyTime_and kit (kit.comp kit.isEmpty hra) (kit.comp kit.isEmpty hrb))
      (kit.comp kit.isEmpty hcar)
    have hba := polyTime_headBitWord kit hra
    have hbb := polyTime_headBitWord kit hrb
    have hbc := polyTime_not kit (kit.comp kit.isEmpty hcar)
    let sumBitFn : Word → Bool := fun s => xor (xor (headBit (thd4 s)) (headBit (fth4 s))) (!(snd4 s).isEmpty)
    let carryFn : Word → Bool := fun s =>
      (headBit (thd4 s) && headBit (fth4 s)) ||
      (headBit (thd4 s) && !(snd4 s).isEmpty) ||
      (headBit (fth4 s) && !(snd4 s).isEmpty)
    have hsumBit : TMPolyTime (fun s => boolWord (sumBitFn s)) := by
      have hx1 : TMPolyTime (fun s => boolWord (xor (headBit (thd4 s)) (headBit (fth4 s)))) := by
        refine tmpoly_congr (fun s => ?_)
          (kit.ite hba (polyTime_not kit hbb) hbb)
        cases headBit (thd4 s) <;> cases headBit (fth4 s) <;> rfl
      refine tmpoly_congr (fun s => ?_)
        (kit.ite hx1 (polyTime_not kit hbc) hbc)
      dsimp only [sumBitFn]
      cases headBit (thd4 s) <;> cases headBit (fth4 s) <;> cases (snd4 s).isEmpty <;> rfl
    have hnewCarry : TMPolyTime (fun s => boolWord (carryFn s)) := by
      have ht1 := polyTime_and kit hba hbb
      have ht2 := polyTime_and kit hba hbc
      have ht3 := polyTime_and kit hbb hbc
      refine tmpoly_congr (fun s => ?_) (polyTime_or kit (polyTime_or kit ht1 ht2) ht3)
      dsimp only [carryFn]
      cases headBit (thd4 s) <;> cases headBit (fth4 s) <;> cases (snd4 s).isEmpty <;> rfl
    have hnext := polyTime_pair4 kit
      (polyTime_consIf kit hsumBit hacc) hnewCarry
      (kit.comp kit.tail hra) (kit.comp kit.tail hrb)
    refine tmpoly_congr (fun s => ?_) (kit.ite hstop kit.id hnext)
    unfold natAddStep
    dsimp only [sumBitFn, carryFn]
    simp only [not_isEmpty_ite_bool]
  obtain ⟨ca, ka, hba⟩ := tmpoly_length_bound ha
  obtain ⟨cb, kb, hbb⟩ := tmpoly_length_bound hb
  have hloop : TMPolyTime (fun x =>
      (natAddStep^[(pair (fa x) (fb x)).length]) (pair4 [] [] (fa x) (fb x))) := by
    refine kit.boundedLoop
      (polyTime_pair4 kit (kit.const []) (kit.const []) ha hb) hstep
      (kit.comp kit.unaryLen (kit.pair_fun ha hb))
      (polyBound_addConst
        (polyBound_constMul 8 (polyBound_add (polyBound_power ca ka) (polyBound_power cb kb))) 12) ?_
    intro x i hi
    have hinv := natAddStep_inv (fa x) (fb x) i
    rcases hinv with ⟨h1, h2, h3, h4, _, _, a, b, c, d, habcd⟩
    rw [habcd] at h1 h2 h3 h4 ⊢
    simp only [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4] at h1 h2 h3 h4
    rw [length_pair4]
    have hpair_len : (pair (fa x) (fb x)).length = 2 * (fa x).length + 2 + (fb x).length :=
      length_pair _ _
    have hax := hba x
    have hbx := hbb x
    omega
  exact polyTime_canonBits kit (kit.comp kit.reverse (polyTime_fst4 kit hloop))

def natEqWord (wa wb : Word) : Word :=
  if wa == wb then [true] else []

theorem natEqWord_encodeNat (a b : ℕ) :
    natEqWord (encodeNat a) (encodeNat b) = boolWord (decide (a = b)) := by
  unfold natEqWord
  by_cases h : a = b
  · subst h; simp
  · have hne : encodeNat a ≠ encodeNat b := fun heq => h (encodeNat_injective heq)
    simp [h, hne]

theorem polyTime_natEq (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => natEqWord (fa x) (fb x)) :=
  kit.wordEq ha hb

def lexLtStep (s : Word) : Word :=
  let res := fst3 s
  let ru := snd3 s
  let rv := thd3 s
  if !res.isEmpty || ru.isEmpty || rv.isEmpty then s
  else if headBit ru == headBit rv then pair3 [] ru.tail rv.tail
  else pair3 (if headBit rv then [true] else [false]) [] []

def lexLtWord (u v : Word) : Word :=
  boolWord (fst3 ((lexLtStep^[u.length]) (pair3 [] u v)) == [true])

theorem length_lexLtStep_iter_le (u v : Word) (i : ℕ) :
    (fst3 ((lexLtStep^[i]) (pair3 [] u v))).length ≤ 1 ∧
      (snd3 ((lexLtStep^[i]) (pair3 [] u v))).length ≤ u.length ∧
      (thd3 ((lexLtStep^[i]) (pair3 [] u v))).length ≤ v.length ∧
      ∃ a b c, (lexLtStep^[i]) (pair3 [] u v) = pair3 a b c := by
  induction i with
  | zero =>
    exact ⟨by simp only [Function.iterate_zero, id_eq, fst3_pair3, List.length_nil, Nat.zero_le],
      by simp only [Function.iterate_zero, id_eq, snd3_pair3, le_refl],
      by simp only [Function.iterate_zero, id_eq, thd3_pair3, le_refl], [], u, v, rfl⟩
  | succ i ih =>
    rcases ih with ⟨h1, h2, h3, a, b, c, habc⟩
    rw [habc] at h1 h2 h3
    simp only [fst3_pair3, snd3_pair3, thd3_pair3] at h1 h2 h3
    rw [Function.iterate_succ_apply', habc]
    unfold lexLtStep; dsimp only; rw [fst3_pair3, snd3_pair3, thd3_pair3]
    split
    · exact ⟨by simp only [fst3_pair3]; exact h1, by simp only [snd3_pair3]; exact h2,
        by simp only [thd3_pair3]; exact h3, a, b, c, rfl⟩
    · split
      · exact ⟨by simp only [fst3_pair3, List.length_nil, Nat.zero_le],
          by simp only [snd3_pair3, List.length_tail]; omega,
          by simp only [thd3_pair3, List.length_tail]; omega, [], b.tail, c.tail, rfl⟩
      · refine ⟨?_, by simp only [snd3_pair3, List.length_nil, Nat.zero_le],
          by simp only [thd3_pair3, List.length_nil, Nat.zero_le],
          (if headBit c then [true] else [false]), [], [], rfl⟩
        rw [fst3_pair3]
        cases headBit c <;> simp

private theorem lexLtStep_stop (a b c : Word)
    (h : (!a.isEmpty || b.isEmpty || c.isEmpty) = true) (t : ℕ) :
    (lexLtStep^[t]) (pair3 a b c) = pair3 a b c := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold lexLtStep; dsimp only; rw [fst3_pair3, snd3_pair3, thd3_pair3, if_pos h]

theorem lexLtWord_eq_decide (u v : Word) (hlen : u.length = v.length) :
    lexLtWord u v = boolWord (decide (bitsToNat u.reverse < bitsToNat v.reverse)) := by
  have hgen : ∀ k (u v : Word), u.length = k → v.length = k →
      lexLtWord u v = boolWord (decide (bitsToNat u.reverse < bitsToNat v.reverse)) := by
    intro k
    induction k with
    | zero =>
      intro u v hu hv
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero hu
      have hv0 : v = [] := List.eq_nil_of_length_eq_zero hv
      subst hu0 hv0
      unfold lexLtWord
      rw [List.length_nil, Function.iterate_zero, id_eq, fst3_pair3]
      simp [bitsToNat]
    | succ k ih =>
      intro u v hu hv
      cases u with
      | nil => simp at hu
      | cons bu u' =>
        cases v with
        | nil => simp at hv
        | cons bv v' =>
          have hu' : u'.length = k := by simp at hu; omega
          have hv' : v'.length = k := by simp at hv; omega
          unfold lexLtWord
          rw [List.length_cons, Function.iterate_succ_apply]
          have h1 : lexLtStep (pair3 [] (bu :: u') (bv :: v')) =
              if bu == bv then pair3 [] u' v'
              else pair3 (if bv then [true] else [false]) [] [] := by
            unfold lexLtStep; dsimp only; rw [fst3_pair3, snd3_pair3, thd3_pair3]; rfl
          rw [h1]
          have hru : bitsToNat (bu :: u').reverse =
              bitsToNat u'.reverse + 2 ^ k * (if bu then 1 else 0) := by
            rw [List.reverse_cons, bitsToNat_snoc, List.length_reverse, hu']
          have hrv : bitsToNat (bv :: v').reverse =
              bitsToNat v'.reverse + 2 ^ k * (if bv then 1 else 0) := by
            rw [List.reverse_cons, bitsToNat_snoc, List.length_reverse, hv']
          have hbu_lt : bitsToNat u'.reverse < 2 ^ k := by
            simpa [hu'] using bitsToNat_lt_two_pow u'.reverse
          have hbv_lt : bitsToNat v'.reverse < 2 ^ k := by
            simpa [hv'] using bitsToNat_lt_two_pow v'.reverse
          cases bu <;> cases bv
          · simp only [beq_self_eq_true, ↓reduceIte]
            have ih' := ih u' v' hu' hv'
            unfold lexLtWord at ih'
            rw [hu'] at ih' ⊢
            rw [ih', hru, hrv]
            simp
          · have hft : (false == true) = false := rfl
            rw [hft]
            simp only [Bool.false_eq_true, ↓reduceIte, lexLtStep_stop [true] [] [] (by simp), fst3_pair3]
            have hlt : bitsToNat (false :: u').reverse < bitsToNat (true :: v').reverse := by
              rw [hru, hrv]; simp; omega
            rw [List.reverse_cons, List.reverse_cons] at hlt
            simp [hlt]
          · have htf : (true == false) = false := rfl
            rw [htf]
            simp only [Bool.false_eq_true, ↓reduceIte, lexLtStep_stop [false] [] [] (by simp), fst3_pair3]
            have hnlt : ¬ bitsToNat (true :: u').reverse < bitsToNat (false :: v').reverse := by
              rw [hru, hrv]; simp; omega
            rw [List.reverse_cons, List.reverse_cons] at hnlt
            simp [hnlt]
          · simp only [beq_self_eq_true, ↓reduceIte]
            have ih' := ih u' v' hu' hv'
            unfold lexLtWord at ih'
            rw [hu'] at ih' ⊢
            rw [ih', hru, hrv]
            simp
  exact hgen u.length u v rfl hlen.symm

theorem polyTime_lexLt (kit : PolyTimeKit) {fu fv : Word → Word}
    (hu : TMPolyTime fu) (hv : TMPolyTime fv) :
    TMPolyTime (fun x => lexLtWord (fu x) (fv x)) := by
  have hstep : TMPolyTime lexLtStep := by
    have hres := polyTime_fst3 kit kit.id
    have hru := polyTime_snd3 kit kit.id
    have hrv := polyTime_thd3 kit kit.id
    have hstop := polyTime_or kit
      (polyTime_or kit (polyTime_not kit (kit.comp kit.isEmpty hres)) (kit.comp kit.isEmpty hru))
      (kit.comp kit.isEmpty hrv)
    have hbu := polyTime_headBitWord kit hru
    have hbv := polyTime_headBitWord kit hrv
    have heqb := kit.wordEq hbu hbv
    have hdiff := polyTime_pair3 kit
      (kit.ite hbv (kit.const [true]) (kit.const [false])) (kit.const []) (kit.const [])
    have hsame := polyTime_pair3 kit (kit.const []) (kit.comp kit.tail hru) (kit.comp kit.tail hrv)
    refine tmpoly_congr (fun s => ?_) (kit.ite hstop kit.id (kit.ite heqb hsame hdiff))
    unfold lexLtStep; dsimp only; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
    cases (fst3 s).isEmpty <;> cases (snd3 s).isEmpty <;> cases (thd3 s).isEmpty <;>
      simp only [Bool.not_true, Bool.not_false, Bool.or_self, Bool.or_true, Bool.true_or,
        Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    all_goals (try rfl)
    cases headBit (snd3 s) <;> cases headBit (thd3 s) <;> rfl
  obtain ⟨cu, ku, hbu⟩ := tmpoly_length_bound hu
  obtain ⟨cv, kv, hbv⟩ := tmpoly_length_bound hv
  have hloop : TMPolyTime (fun x => (lexLtStep^[(fu x).length]) (pair3 [] (fu x) (fv x))) := by
    refine kit.boundedLoop (polyTime_pair3 kit (kit.const []) hu hv) hstep
      (kit.comp kit.unaryLen hu)
      (polyBound_addConst
        (polyBound_add (polyBound_constMul 2 (polyBound_power cu ku)) (polyBound_power cv kv)) 6) ?_
    intro x i _
    rcases length_lexLtStep_iter_le (fu x) (fv x) i with ⟨h1, h2, h3, a, b, c, habc⟩
    rw [habc] at h1 h2 h3 ⊢
    simp only [fst3_pair3, snd3_pair3, thd3_pair3] at h1 h2 h3
    rw [length_pair3]
    have hux := hbu x
    have hvx := hbv x
    omega
  refine tmpoly_congr (fun x => ?_)
    (kit.wordEq (polyTime_fst3 kit hloop) (kit.const [true]))
  unfold lexLtWord
  cases (fst3 ((lexLtStep^[(fu x).length]) (pair3 [] (fu x) (fv x))) == [true]) <;> rfl

def natLtWord (wa wb : Word) : Word :=
  if !(unaryLtWord wa wb).isEmpty then [true]
  else if !(unaryLtWord wb wa).isEmpty then []
  else lexLtWord wa.reverse wb.reverse

def natLeWord (wa wb : Word) : Word :=
  if (natLtWord wb wa).isEmpty then [true] else []

theorem natLtWord_encodeNat (a b : ℕ) :
    natLtWord (encodeNat a) (encodeNat b) = boolWord (decide (a < b)) := by
  unfold natLtWord
  rw [unaryLtWord_eq, unaryLtWord_eq, not_isEmpty_boolWord, not_isEmpty_boolWord]
  by_cases h1 : (encodeNat a).length < (encodeNat b).length
  · rw [if_pos (by simp only [decide_eq_true_eq]; exact h1)]
    rw [length_encodeNat, length_encodeNat] at h1
    have hb_pos : 0 < b := by
      by_contra hb0
      have : b = 0 := by omega
      subst this; simp at h1
    have hlt : a < b := by
      have hlog : a.log2 < b.log2 := by omega
      have ha_lt := lt_two_pow_log2_succ a
      have hpow : 2 ^ (a.log2 + 1) ≤ 2 ^ b.log2 := Nat.pow_le_pow_right (by decide) (by omega)
      have hb_ge : 2 ^ b.log2 ≤ b := Nat.log2_self_le hb_pos.ne'
      omega
    simp [hlt]
  · rw [if_neg (by simp only [decide_eq_true_eq]; exact h1)]
    by_cases h2 : (encodeNat b).length < (encodeNat a).length
    · rw [if_pos (by simp only [decide_eq_true_eq]; exact h2)]
      rw [length_encodeNat, length_encodeNat] at h2
      have ha_pos : 0 < a := by
        by_contra ha0
        have : a = 0 := by omega
        subst this; simp at h2
      have hlt : b < a := by
        have hlog : b.log2 < a.log2 := by omega
        have hb_lt := lt_two_pow_log2_succ b
        have hpow : 2 ^ (b.log2 + 1) ≤ 2 ^ a.log2 := Nat.pow_le_pow_right (by decide) (by omega)
        have ha_ge : 2 ^ a.log2 ≤ a := Nat.log2_self_le ha_pos.ne'
        omega
      have hnlt : ¬ a < b := by omega
      simp [hnlt]
    · rw [if_neg (by simp only [decide_eq_true_eq]; exact h2)]
      have heq : (encodeNat a).length = (encodeNat b).length := by
        omega
      rw [lexLtWord_eq_decide _ _ (by simp [heq])]
      simp only [List.reverse_reverse, encodeNat,
        natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ a),
        natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ b)]

theorem natLeWord_encodeNat (a b : ℕ) :
    natLeWord (encodeNat a) (encodeNat b) = boolWord (decide (a ≤ b)) := by
  unfold natLeWord
  rw [natLtWord_encodeNat]
  by_cases h : a ≤ b
  · have hnot : ¬ b < a := by omega
    simp [h, hnot]
  · have hlt : b < a := by omega
    simp [h, hlt]

theorem polyTime_natLt (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => natLtWord (fa x) (fb x)) :=
  kit.ite (polyTime_unaryLt kit ha hb) (kit.const [true])
    (kit.ite (polyTime_unaryLt kit hb ha) (kit.const [])
      (polyTime_lexLt kit (kit.comp kit.reverse ha) (kit.comp kit.reverse hb)))

theorem polyTime_natLe (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => natLeWord (fa x) (fb x)) :=
  polyTime_not kit (polyTime_natLt kit hb ha)

def natSubStep (s : Word) : Word :=
  let acc := fst4 s
  let borrow := snd4 s
  let ra := thd4 s
  let rb := fth4 s
  if ra.isEmpty then s
  else
    let ba := headBit ra
    let bb := headBit rb
    let bc := !borrow.isEmpty
    let diff := xor (xor ba bb) bc
    let newBorrow := (!ba && (bb || bc)) || (bb && bc)
    pair4 (diff :: acc) (boolWord newBorrow) ra.tail rb.tail

def natSubWord (wa wb : Word) : Word :=
  if !(natLtWord wa wb).isEmpty then [false]
  else canonBitsWord (fst4 ((natSubStep^[wa.length]) (pair4 [] [] wa wb))).reverse

private theorem natSubStep_inv (wa wb : Word) (i : ℕ) (hi : i ≤ wa.length) :
    (fst4 ((natSubStep^[i]) (pair4 [] [] wa wb))).length = i ∧
    (snd4 ((natSubStep^[i]) (pair4 [] [] wa wb))).length ≤ 1 ∧
    thd4 ((natSubStep^[i]) (pair4 [] [] wa wb)) = wa.drop i ∧
    fth4 ((natSubStep^[i]) (pair4 [] [] wa wb)) = wb.drop i ∧
    (bitsToNat (fst4 ((natSubStep^[i]) (pair4 [] [] wa wb))).reverse : ℤ) +
      (2 ^ i : ℤ) * ((bitsToNat (thd4 ((natSubStep^[i]) (pair4 [] [] wa wb))) : ℤ) -
        (bitsToNat (fth4 ((natSubStep^[i]) (pair4 [] [] wa wb))) : ℤ) -
        (if !(snd4 ((natSubStep^[i]) (pair4 [] [] wa wb))).isEmpty then 1 else 0)) =
      (bitsToNat wa : ℤ) - (bitsToNat wb : ℤ) ∧
    ∃ a b c d, (natSubStep^[i]) (pair4 [] [] wa wb) = pair4 a b c d := by
  induction i with
  | zero =>
    refine ⟨by simp only [Function.iterate_zero, id_eq, fst4_pair4, List.length_nil],
      by simp only [Function.iterate_zero, id_eq, snd4_pair4, List.length_nil, Nat.zero_le],
      by simp only [Function.iterate_zero, id_eq, thd4_pair4, List.drop_zero],
      by simp only [Function.iterate_zero, id_eq, fth4_pair4, List.drop_zero], ?_, [], [], wa, wb, rfl⟩
    simp only [Function.iterate_zero, id_eq, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
      List.reverse_nil, bitsToNat, List.length_nil, pow_zero, List.isEmpty_nil, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, CharP.cast_eq_zero, sub_zero, one_mul, zero_add]
  | succ i ih =>
    rcases ih (by omega) with ⟨h1, h2, h3, h4, hval, a, b, c, d, habcd⟩
    rw [habcd] at h1 h2 h3 h4 hval
    simp only [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4] at h1 h2 h3 h4 hval
    rw [Function.iterate_succ_apply', habcd]
    unfold natSubStep; dsimp only; rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4]
    have hne : c.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, h3, ne_eq, List.drop_eq_nil_iff]; omega
    rw [if_neg (by simp [hne])]
    have hc_tail : c.tail = wa.drop (i + 1) := by
      rw [h3]
      cases hwa : wa.drop i with
      | nil => exfalso; have := List.drop_eq_nil_iff.mp hwa; omega
      | cons x xs =>
        have : wa.drop (i + 1) = (wa.drop i).drop 1 := by rw [List.drop_drop, Nat.add_comm]
        rw [this, hwa]; rfl
    have hd_tail : d.tail = wb.drop (i + 1) := by
      rw [h4]
      cases hwb : wb.drop i with
      | nil =>
        have hle := List.drop_eq_nil_iff.mp hwb
        rw [List.drop_eq_nil_of_le (by omega)]; rfl
      | cons y ys =>
        have : wb.drop (i + 1) = (wb.drop i).drop 1 := by rw [List.drop_drop, Nat.add_comm]
        rw [this, hwb]; rfl
    refine ⟨by simp only [fst4_pair4, List.length_cons, h1],
      by rw [snd4_pair4]; exact length_boolWord_le _,
      by simp only [thd4_pair4, hc_tail], by simp only [fth4_pair4, hd_tail], ?_,
      _ :: a, boolWord _, c.tail, d.tail, rfl⟩
    simp only [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4, not_isEmpty_boolWord]
    rw [List.reverse_cons, bitsToNat_snoc, List.length_reverse, h1]
    have hca := bitsToNat_eq_headBit_add_two_mul_tail c
    have hdb := bitsToNat_eq_headBit_add_two_mul_tail d
    have hca_z : (bitsToNat c : ℤ) = (if headBit c then 1 else 0) + 2 * (bitsToNat c.tail : ℤ) := by
      exact_mod_cast hca
    have hdb_z : (bitsToNat d : ℤ) = (if headBit d then 1 else 0) + 2 * (bitsToNat d.tail : ℤ) := by
      exact_mod_cast hdb
    have hbit_z : ((if headBit c then (1 : ℤ) else 0) - (if headBit d then 1 else 0) -
        (if !b.isEmpty then 1 else 0)) =
        (if xor (xor (headBit c) (headBit d)) (!b.isEmpty) then (1 : ℤ) else 0) -
          2 * (if (!headBit c && (headBit d || !b.isEmpty)) || (headBit d && !b.isEmpty) then 1 else 0) := by
      cases headBit c <;> cases headBit d <;> cases !b.isEmpty <;> decide
    rw [← hval, hca_z, hdb_z]
    push_cast [pow_succ]
    linear_combination -(2 ^ i : ℤ) * hbit_z

theorem natSubWord_encodeNat (a b : ℕ) :
    natSubWord (encodeNat a) (encodeNat b) = encodeNat (a - b) := by
  unfold natSubWord
  rw [natLtWord_encodeNat, not_isEmpty_boolWord]
  by_cases hlt : a < b
  · rw [if_pos (by simp [hlt])]
    have : a - b = 0 := by omega
    rw [this]; rfl
  · rw [if_neg (by simp [hlt])]
    have hle : b ≤ a := by omega
    have hlen_le : (encodeNat b).length ≤ (encodeNat a).length := by
      rw [length_encodeNat, length_encodeNat]
      by_cases hb0 : b = 0
      · simp [hb0]
      · have ha0 : a ≠ 0 := by omega
        have hlog : b.log2 ≤ a.log2 := (Nat.le_log2 ha0).mpr ((Nat.log2_self_le hb0).trans hle)
        omega
    have hinv := natSubStep_inv (encodeNat a) (encodeNat b) (encodeNat a).length le_rfl
    rcases hinv with ⟨h1, _, h3, h4, hval, _, _, _, _, _⟩
    rw [h3, h4, List.drop_length, List.drop_eq_nil_of_le hlen_le] at hval
    have ha_val : bitsToNat (encodeNat a) = a := natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ a)
    have hb_val : bitsToNat (encodeNat b) = b := natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ b)
    rw [ha_val, hb_val] at hval
    simp only [bitsToNat, CharP.cast_eq_zero, sub_self, zero_sub] at hval
    set acc := fst4 ((natSubStep^[(encodeNat a).length]) (pair4 [] [] (encodeNat a) (encodeNat b)))
    set bc := !(snd4 ((natSubStep^[(encodeNat a).length]) (pair4 [] [] (encodeNat a) (encodeNat b)))).isEmpty
    have hacc_lt : bitsToNat acc.reverse < 2 ^ (encodeNat a).length := by
      simpa [List.length_reverse, h1] using bitsToNat_lt_two_pow acc.reverse
    have hacc_lt_z : (bitsToNat acc.reverse : ℤ) < (2 ^ (encodeNat a).length : ℤ) := by
      exact_mod_cast hacc_lt
    have hbc_false : bc = false := by
      cases hbc : bc
      · rfl
      · exfalso
        rw [hbc] at hval
        simp only [↓reduceIte, mul_one] at hval
        omega
    rw [hbc_false] at hval
    simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, sub_zero] at hval
    have heq : bitsToNat acc.reverse = a - b := by omega
    rw [canonBitsWord_eq_encodeNat, heq]

theorem polyTime_natSub (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => natSubWord (fa x) (fb x)) := by
  have hstep : TMPolyTime natSubStep := by
    have hacc := polyTime_fst4 kit kit.id
    have hbor := polyTime_snd4 kit kit.id
    have hra := polyTime_thd4 kit kit.id
    have hrb := polyTime_fth4 kit kit.id
    have hba := polyTime_headBitWord kit hra
    have hbb := polyTime_headBitWord kit hrb
    have hbc := polyTime_not kit (kit.comp kit.isEmpty hbor)
    let diffFn : Word → Bool := fun s => xor (xor (headBit (thd4 s)) (headBit (fth4 s))) (!(snd4 s).isEmpty)
    let borFn : Word → Bool := fun s =>
      (!headBit (thd4 s) && (headBit (fth4 s) || !(snd4 s).isEmpty)) ||
      (headBit (fth4 s) && !(snd4 s).isEmpty)
    have hdiff : TMPolyTime (fun s => boolWord (diffFn s)) := by
      have hx1 : TMPolyTime (fun s => boolWord (xor (headBit (thd4 s)) (headBit (fth4 s)))) := by
        refine tmpoly_congr (fun s => ?_) (kit.ite hba (polyTime_not kit hbb) hbb)
        cases headBit (thd4 s) <;> cases headBit (fth4 s) <;> rfl
      refine tmpoly_congr (fun s => ?_) (kit.ite hx1 (polyTime_not kit hbc) hbc)
      dsimp only [diffFn]
      cases headBit (thd4 s) <;> cases headBit (fth4 s) <;> cases (snd4 s).isEmpty <;> rfl
    have hnewBor : TMPolyTime (fun s => boolWord (borFn s)) := by
      have hn1 := polyTime_not kit hba
      have hor := polyTime_or kit hbb hbc
      have ht1 := polyTime_and kit hn1 hor
      have ht2 := polyTime_and kit hbb hbc
      refine tmpoly_congr (fun s => ?_) (polyTime_or kit ht1 ht2)
      dsimp only [borFn]
      cases headBit (thd4 s) <;> cases headBit (fth4 s) <;> cases (snd4 s).isEmpty <;> rfl
    have hnext := polyTime_pair4 kit
      (polyTime_consIf kit hdiff hacc) hnewBor
      (kit.comp kit.tail hra) (kit.comp kit.tail hrb)
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty hra) kit.id hnext)
    unfold natSubStep; dsimp only; simp only [not_isEmpty_ite_bool]
    cases (thd4 s).isEmpty <;> rfl
  obtain ⟨ca, ka, hba⟩ := tmpoly_length_bound ha
  obtain ⟨cb, kb, hbb⟩ := tmpoly_length_bound hb
  have hloop : TMPolyTime (fun x =>
      (natSubStep^[(fa x).length]) (pair4 [] [] (fa x) (fb x))) := by
    refine kit.boundedLoop
      (polyTime_pair4 kit (kit.const []) (kit.const []) ha hb) hstep
      (kit.comp kit.unaryLen ha)
      (polyBound_addConst
        (polyBound_add (polyBound_constMul 4 (polyBound_power ca ka)) (polyBound_power cb kb)) 8) ?_
    intro x i hi
    rcases natSubStep_inv (fa x) (fb x) i hi with ⟨h1, h2, h3, h4, _, a, b, c, d, habcd⟩
    rw [habcd] at h1 h2 h3 h4 ⊢
    simp only [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4] at h1 h2 h3 h4
    rw [length_pair4, h3, h4]
    have h3' : ((fa x).drop i).length ≤ (fa x).length := by simp
    have h4' : ((fb x).drop i).length ≤ (fb x).length := by simp
    have hax := hba x
    have hbx := hbb x
    omega
  exact kit.ite (polyTime_natLt kit ha hb) (kit.const [false])
    (polyTime_canonBits kit (kit.comp kit.reverse (polyTime_fst4 kit hloop)))

private theorem bitsToNat_encodeNat (n : ℕ) :
    bitsToNat (encodeNat n) = n :=
  natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ n)

private theorem bitsToNat_natAddWord (x y : Word) :
    bitsToNat (natAddWord x y) = bitsToNat x + bitsToNat y := by
  rw [natAddWord_eq, bitsToNat_encodeNat]

private theorem bitsToNat_canonBitsWord (x : Word) :
    bitsToNat (canonBitsWord x) = bitsToNat x := by
  rw [canonBitsWord_eq_encodeNat, bitsToNat_encodeNat]

/-! ### `natMulWord` -/

def natMulStep (s : Word) : Word :=
  let acc := fst3 s
  let shift := snd3 s
  let rb := thd3 s
  if rb.isEmpty then s
  else
    let acc' := if headBit rb then natAddWord acc shift else acc
    pair3 acc' (false :: shift) rb.tail

def natMulWord (wa wb : Word) : Word :=
  canonBitsWord (fst3 ((natMulStep^[wb.length]) (pair3 [false] wa wb)))

private theorem natMulStep_inv (wa wb : Word) (i : ℕ) :
    bitsToNat (fst3 ((natMulStep^[i]) (pair3 [false] wa wb))) < 2 ^ (wa.length + i + 1) ∧
    (fst3 ((natMulStep^[i]) (pair3 [false] wa wb))).length ≤ wa.length + i + 2 ∧
    (snd3 ((natMulStep^[i]) (pair3 [false] wa wb))).length ≤ wa.length + i ∧
    (thd3 ((natMulStep^[i]) (pair3 [false] wa wb))).length ≤ wb.length - min i wb.length ∧
    bitsToNat (fst3 ((natMulStep^[i]) (pair3 [false] wa wb))) +
      bitsToNat (snd3 ((natMulStep^[i]) (pair3 [false] wa wb))) *
        bitsToNat (thd3 ((natMulStep^[i]) (pair3 [false] wa wb))) =
      bitsToNat wa * bitsToNat wb ∧
    ∃ a b c, (natMulStep^[i]) (pair3 [false] wa wb) = pair3 a b c := by
  induction i with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, [false], wa, wb, rfl⟩
    · simp only [Function.iterate_zero, id_eq, fst3_pair3, bitsToNat, zero_mul, add_zero]
      exact Nat.pow_pos (by decide)
    · simp only [Function.iterate_zero, id_eq, fst3_pair3, List.length_cons, List.length_nil]
      omega
    · simp only [Function.iterate_zero, id_eq, snd3_pair3, Nat.add_zero, le_refl]
    · simp only [Function.iterate_zero, id_eq, thd3_pair3, Nat.zero_min, Nat.sub_zero, le_refl]
    · simp only [Function.iterate_zero, id_eq, fst3_pair3, snd3_pair3, thd3_pair3,
        bitsToNat, Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, zero_add]
  | succ i ih =>
    rcases ih with ⟨hval_lt, hlen1, hlen2, hlen3, heq, a, b, c, habc⟩
    rw [habc] at hval_lt hlen1 hlen2 hlen3 heq
    simp only [fst3_pair3, snd3_pair3, thd3_pair3] at hval_lt hlen1 hlen2 hlen3 heq
    rw [Function.iterate_succ_apply', habc]
    unfold natMulStep; dsimp only; rw [fst3_pair3, snd3_pair3, thd3_pair3]
    by_cases hnil : c.isEmpty = true
    · rw [if_pos hnil]
      rw [fst3_pair3, snd3_pair3, thd3_pair3]
      have hc0 : c = [] := List.isEmpty_iff.mp hnil
      refine ⟨hval_lt.trans (Nat.pow_lt_pow_right (by decide) (by omega)), by omega,
        by omega, ?_, heq, a, b, c, rfl⟩
      rw [hc0]; simp
    · rw [if_neg hnil]
      rw [fst3_pair3, snd3_pair3, thd3_pair3]
      have hb_lt : bitsToNat b < 2 ^ (wa.length + i) :=
        (bitsToNat_lt_two_pow b).trans_le (Nat.pow_le_pow_right (by decide) hlen2)
      have hc_eq := bitsToNat_eq_headBit_add_two_mul_tail c
      have hsum_lt : bitsToNat (if headBit c then natAddWord a b else a) < 2 ^ (wa.length + (i + 1) + 1) := by
        cases hhc : headBit c
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact hval_lt.trans (Nat.pow_lt_pow_right (by decide) (by omega))
        · simp only [↓reduceIte, bitsToNat_natAddWord]
          have hpow1 : 2 ^ (wa.length + i) ≤ 2 ^ (wa.length + i + 1) :=
            Nat.pow_le_pow_right (by decide) (by omega)
          have hpow2 : 2 ^ (wa.length + i + 1) + 2 ^ (wa.length + i + 1) = 2 ^ (wa.length + (i + 1) + 1) := by
            rw [show wa.length + (i + 1) + 1 = (wa.length + i + 1) + 1 by omega, pow_succ]; omega
          omega
      have hlen_acc' : (if headBit c then natAddWord a b else a).length ≤ wa.length + (i + 1) + 2 := by
        cases hhc : headBit c
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [↓reduceIte]
          have hlt2 : bitsToNat a + bitsToNat b < 2 ^ (wa.length + i + 2) := by
            have h1 : 2 ^ (wa.length + i) ≤ 2 ^ (wa.length + i + 1) :=
              Nat.pow_le_pow_right (by decide) (by omega)
            have h2 : 2 ^ (wa.length + i + 1) + 2 ^ (wa.length + i + 1) = 2 ^ (wa.length + i + 2) := by
              rw [show wa.length + i + 2 = (wa.length + i + 1) + 1 by omega, pow_succ]; omega
            omega
          rw [natAddWord_eq]
          have := length_encodeNat_le_of_lt hlt2
          omega
      have hlen3' : c.tail.length ≤ wb.length - min (i + 1) wb.length := by
        simp only [List.length_tail]; omega
      have heq' : bitsToNat (if headBit c then natAddWord a b else a) +
          bitsToNat (false :: b) * bitsToNat c.tail = bitsToNat wa * bitsToNat wb := by
        have hfb : bitsToNat (false :: b) = 2 * bitsToNat b := by simp [bitsToNat]
        rw [hfb]
        cases hhc : headBit c
        · simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [hhc, Bool.false_eq_true, ↓reduceIte, zero_add] at hc_eq
          rw [← heq, hc_eq]; ring
        · simp only [↓reduceIte, bitsToNat_natAddWord]
          simp only [hhc, ↓reduceIte] at hc_eq
          rw [← heq, hc_eq]; ring
      refine ⟨hsum_lt, hlen_acc', by simp only [List.length_cons]; omega, hlen3', heq',
        _, false :: b, c.tail, rfl⟩

theorem natMulWord_eq (wa wb : Word) :
    natMulWord wa wb = encodeNat (bitsToNat wa * bitsToNat wb) := by
  unfold natMulWord
  have hinv := natMulStep_inv wa wb wb.length
  rcases hinv with ⟨_, _, _, hlen3, heq, _, _, _, _⟩
  simp only [min_self, Nat.sub_self, Nat.le_zero, List.length_eq_zero_iff] at hlen3
  rw [hlen3, bitsToNat, mul_zero, add_zero] at heq
  rw [canonBitsWord_eq_encodeNat, heq]

theorem natMulWord_encodeNat (a b : ℕ) :
    natMulWord (encodeNat a) (encodeNat b) = encodeNat (a * b) := by
  rw [natMulWord_eq]
  simp only [encodeNat, natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ a),
    natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ b)]

theorem polyTime_natMul (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => natMulWord (fa x) (fb x)) := by
  have hstep : TMPolyTime natMulStep := by
    have hacc := polyTime_fst3 kit kit.id
    have hsh := polyTime_snd3 kit kit.id
    have hrb := polyTime_thd3 kit kit.id
    have hnext := polyTime_pair3 kit
      (kit.ite (polyTime_headBitWord kit hrb) (polyTime_natAdd kit hacc hsh) hacc)
      (kit.comp (kit.cons false) hsh)
      (kit.comp kit.tail hrb)
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty hrb) kit.id hnext)
    unfold natMulStep; dsimp only; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  obtain ⟨ca, ka, hba⟩ := tmpoly_length_bound ha
  obtain ⟨cb, kb, hbb⟩ := tmpoly_length_bound hb
  have hloop : TMPolyTime (fun x =>
      (natMulStep^[(fb x).length]) (pair3 [false] (fa x) (fb x))) := by
    refine kit.boundedLoop
      (polyTime_pair3 kit (kit.const [false]) ha hb) hstep
      (kit.comp kit.unaryLen hb)
      (polyBound_addConst
        (polyBound_constMul 5 (polyBound_add (polyBound_power ca ka) (polyBound_power cb kb))) 14) ?_
    intro x i hi
    rcases natMulStep_inv (fa x) (fb x) i with ⟨_, h1, h2, h3, _, a, b, c, habc⟩
    rw [habc] at h1 h2 h3 ⊢
    simp only [fst3_pair3, snd3_pair3, thd3_pair3] at h1 h2 h3
    rw [length_pair3]
    have hax := hba x
    have hbx := hbb x
    omega
  exact polyTime_canonBits kit (polyTime_fst3 kit hloop)

/-! ### `natDivModWord` (MSB-to-LSB binary long division) -/

private theorem bitsToNat_append (x y : Word) :
    bitsToNat (x ++ y) = bitsToNat x + 2 ^ x.length * bitsToNat y := by
  induction x with
  | nil => simp [bitsToNat]
  | cons b xs ih =>
    simp only [List.cons_append, bitsToNat, ih, List.length_cons, pow_succ]
    ring

def natDivModStep (s : Word) : Word :=
  let qrev := fst4 s
  let rem := snd4 s
  let bits := thd4 s
  let wb := fth4 s
  if bits.isEmpty then s
  else
    let rem2 := canonBitsWord (headBit bits :: rem)
    if !(natLtWord rem2 wb).isEmpty then
      pair4 (false :: qrev) rem2 bits.tail wb
    else
      pair4 (true :: qrev) (natSubWord rem2 wb) bits.tail wb

def natDivModWord (wa wb : Word) : Word :=
  if !(isValidNatWord wa).isEmpty && !(isValidNatWord wb).isEmpty then
    if wb == [false] then pair [false] wa
    else
      let s := (natDivModStep^[wa.length]) (pair4 [] [false] wa.reverse wb)
      pair (canonBitsWord (fst4 s)) (snd4 s)
  else pair [false] [false]

private theorem natDivModStep_inv (wa wb : Word) (hd : 0 < bitsToNat wb)
    (hwb : wb = encodeNat (bitsToNat wb)) (i : ℕ) (hi : i ≤ wa.length) :
    (fst4 ((natDivModStep^[i]) (pair4 [] [false] wa.reverse wb))).length = i ∧
    bitsToNat (snd4 ((natDivModStep^[i]) (pair4 [] [false] wa.reverse wb))) < bitsToNat wb ∧
    snd4 ((natDivModStep^[i]) (pair4 [] [false] wa.reverse wb)) =
      encodeNat (bitsToNat (snd4 ((natDivModStep^[i]) (pair4 [] [false] wa.reverse wb)))) ∧
    thd4 ((natDivModStep^[i]) (pair4 [] [false] wa.reverse wb)) = wa.reverse.drop i ∧
    fth4 ((natDivModStep^[i]) (pair4 [] [false] wa.reverse wb)) = wb ∧
    bitsToNat (wa.reverse.take i).reverse =
      bitsToNat (fst4 ((natDivModStep^[i]) (pair4 [] [false] wa.reverse wb))) * bitsToNat wb +
        bitsToNat (snd4 ((natDivModStep^[i]) (pair4 [] [false] wa.reverse wb))) ∧
    ∃ q r u v, (natDivModStep^[i]) (pair4 [] [false] wa.reverse wb) = pair4 q r u v := by
  induction i with
  | zero =>
    refine ⟨by simp only [Function.iterate_zero, id_eq, fst4_pair4, List.length_nil],
      by simp only [Function.iterate_zero, id_eq, snd4_pair4, bitsToNat]; exact hd,
      by simp only [Function.iterate_zero, id_eq, snd4_pair4, bitsToNat]; rfl,
      by simp only [Function.iterate_zero, id_eq, thd4_pair4, List.drop_zero],
      by simp only [Function.iterate_zero, id_eq, fth4_pair4],
      by simp only [Function.iterate_zero, id_eq, fst4_pair4, snd4_pair4, List.take_zero,
        List.reverse_nil, bitsToNat, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero],
      [], [false], wa.reverse, wb, rfl⟩
  | succ i ih =>
    rcases ih (by omega) with ⟨h1, hrem_lt, hrem_can, h3, h4, heq, q, r, u, v, hquv⟩
    rw [hquv] at h1 hrem_lt hrem_can h3 h4 heq
    simp only [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4] at h1 hrem_lt hrem_can h3 h4 heq
    rw [Function.iterate_succ_apply', hquv]
    unfold natDivModStep; dsimp only; rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4]
    have hne : u.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, h3, ne_eq, List.drop_eq_nil_iff, List.length_reverse]
      omega
    rw [if_neg (by simp [hne]), h4]
    have hu_tail : u.tail = wa.reverse.drop (i + 1) := by
      rw [h3]
      cases hdrop : wa.reverse.drop i with
      | nil =>
        exfalso
        have := List.drop_eq_nil_iff.mp hdrop
        rw [List.length_reverse] at this
        omega
      | cons b bs =>
        have : wa.reverse.drop (i + 1) = (wa.reverse.drop i).drop 1 := by
          rw [List.drop_drop, Nat.add_comm]
        rw [this, hdrop]; rfl
    have hpref : (wa.reverse.take (i + 1)).reverse = headBit u :: (wa.reverse.take i).reverse := by
      have hdrop_cons : wa.reverse.drop i = (wa.reverse[i]'(by rw [List.length_reverse]; omega)) ::
          wa.reverse.drop (i + 1) := List.drop_eq_getElem_cons (by rw [List.length_reverse]; omega)
      have hhead : headBit u = wa.reverse[i]'(by rw [List.length_reverse]; omega) := by
        rw [h3, hdrop_cons, headBit_cons]
      have htake : wa.reverse.take (i + 1) = wa.reverse.take i ++
          [wa.reverse[i]'(by rw [List.length_reverse]; omega)] := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by rw [List.length_reverse]; omega)]
        rfl
      rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append, hhead]
    have hpref_val : bitsToNat (wa.reverse.take (i + 1)).reverse =
        (if headBit u then 1 else 0) + 2 * bitsToNat (wa.reverse.take i).reverse := by
      rw [hpref]; simp [bitsToNat]
    set rem2 := canonBitsWord (headBit u :: r)
    have hrem2_val : bitsToNat rem2 = (if headBit u then 1 else 0) + 2 * bitsToNat r := by
      dsimp only [rem2]; rw [bitsToNat_canonBitsWord]; simp [bitsToNat]
    have hrem2_can : rem2 = encodeNat (bitsToNat rem2) := by
      rw [bitsToNat_canonBitsWord]; exact canonBitsWord_eq_encodeNat (headBit u :: r)
    have hlt_eq : (!(natLtWord rem2 wb).isEmpty) = decide (bitsToNat rem2 < bitsToNat wb) := by
      conv_lhs => rw [hrem2_can, hwb, natLtWord_encodeNat, not_isEmpty_boolWord]
    by_cases hcmp : bitsToNat rem2 < bitsToNat wb
    · rw [if_pos (by simp [hlt_eq, hcmp])]
      rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4]
      refine ⟨by simp only [List.length_cons, h1], hcmp, hrem2_can, hu_tail, rfl, ?_,
        false :: q, rem2, u.tail, wb, rfl⟩
      have hq' : bitsToNat (false :: q) = 2 * bitsToNat q := by simp [bitsToNat]
      rw [hq', hpref_val, heq, hrem2_val]; ring
    · rw [if_neg (by simp [hlt_eq, hcmp])]
      rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4]
      have hsub_eq : natSubWord rem2 wb = encodeNat (bitsToNat rem2 - bitsToNat wb) := by
        conv_lhs => rw [hrem2_can, hwb, natSubWord_encodeNat]
      have hsub_val : bitsToNat (natSubWord rem2 wb) = bitsToNat rem2 - bitsToNat wb := by
        rw [hsub_eq, bitsToNat_encodeNat]
      have hsub_lt : bitsToNat (natSubWord rem2 wb) < bitsToNat wb := by
        have hupper : bitsToNat rem2 ≤ 2 * bitsToNat r + 1 := by
          rw [hrem2_val]
          cases headBit u
          · simp
          · simp; omega
        rw [hsub_val]; omega
      have hsub_can : natSubWord rem2 wb = encodeNat (bitsToNat (natSubWord rem2 wb)) := by
        rw [hsub_eq, bitsToNat_encodeNat]
      refine ⟨by simp only [List.length_cons, h1], hsub_lt, hsub_can, hu_tail, rfl, ?_,
        true :: q, natSubWord rem2 wb, u.tail, wb, rfl⟩
      have hq' : bitsToNat (true :: q) = 1 + 2 * bitsToNat q := by simp [bitsToNat]
      rw [hq', hpref_val, heq, hsub_val]
      have hge : bitsToNat wb ≤ bitsToNat rem2 := Nat.le_of_not_lt hcmp
      have hmul : (1 + 2 * bitsToNat q) * bitsToNat wb = bitsToNat wb + 2 * (bitsToNat q * bitsToNat wb) := by ring
      rw [hmul]
      omega

theorem natDivModWord_encodeNat (a b : ℕ) :
    natDivModWord (encodeNat a) (encodeNat b) = pair (encodeNat (a / b)) (encodeNat (a % b)) := by
  unfold natDivModWord
  have hval_a : (!(isValidNatWord (encodeNat a)).isEmpty) = true :=
    (isValidNatWord_eq_true_iff (encodeNat a)).mpr (by simp)
  have hval_b : (!(isValidNatWord (encodeNat b)).isEmpty) = true :=
    (isValidNatWord_eq_true_iff (encodeNat b)).mpr (by simp)
  rw [hval_a, hval_b]
  simp only [Bool.true_and, ↓reduceIte]
  by_cases hb0 : b = 0
  · subst hb0
    have h0 : (encodeNat 0 == [false]) = true := rfl
    rw [if_pos h0]; simp only [Nat.div_zero, Nat.mod_zero]; rfl
  · have hne0 : (encodeNat b == [false]) = false := by
      rw [beq_eq_false_iff_ne]
      intro heq
      have : encodeNat b = encodeNat 0 := heq
      exact hb0 (encodeNat_injective this)
    rw [if_neg (by simp [hne0])]
    have hb_pos : 0 < bitsToNat (encodeNat b) := by
      rw [bitsToNat_encodeNat]; omega
    have hwb_can : encodeNat b = encodeNat (bitsToNat (encodeNat b)) := by
      rw [bitsToNat_encodeNat]
    have hinv := natDivModStep_inv (encodeNat a) (encodeNat b) hb_pos hwb_can (encodeNat a).length le_rfl
    rcases hinv with ⟨_, hrem_lt, hrem_can, _, _, heq, _, _, _, _⟩
    have htake : ((encodeNat a).reverse.take (encodeNat a).length).reverse = encodeNat a := by
      have h1 : (encodeNat a).length = (encodeNat a).reverse.length := (List.length_reverse).symm
      rw [h1, List.take_length, List.reverse_reverse]
    rw [htake] at heq
    have ha_val : bitsToNat (encodeNat a) = a := bitsToNat_encodeNat a
    have hb_val : bitsToNat (encodeNat b) = b := bitsToNat_encodeNat b
    rw [ha_val] at heq
    rw [hb_val] at heq hrem_lt
    set q := bitsToNat (fst4 ((natDivModStep^[(encodeNat a).length])
      (pair4 [] [false] (encodeNat a).reverse (encodeNat b))))
    set r := bitsToNat (snd4 ((natDivModStep^[(encodeNat a).length])
      (pair4 [] [false] (encodeNat a).reverse (encodeNat b))))
    have hdiv : a / b = q := by
      rw [heq, add_comm, Nat.add_mul_div_right _ _ (Nat.pos_of_ne_zero hb0),
        Nat.div_eq_of_lt hrem_lt, zero_add]
    have hmod : a % b = r := by
      rw [heq, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrem_lt]
    rw [canonBitsWord_eq_encodeNat, hrem_can]
    change pair (encodeNat q) (encodeNat r) = pair (encodeNat (a / b)) (encodeNat (a % b))
    rw [← hdiv, ← hmod]

theorem polyTime_natDivMod (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => natDivModWord (fa x) (fb x)) := by
  have hstep : TMPolyTime natDivModStep := by
    have hq := polyTime_fst4 kit kit.id
    have hr := polyTime_snd4 kit kit.id
    have hbits := polyTime_thd4 kit kit.id
    have hwb := polyTime_fth4 kit kit.id
    have hrem2 := polyTime_canonBits kit (polyTime_consIf kit (polyTime_headBitWord kit hbits) hr)
    have hlt := polyTime_natLt kit hrem2 hwb
    have hbr_lt := polyTime_pair4 kit (kit.comp (kit.cons false) hq) hrem2 (kit.comp kit.tail hbits) hwb
    have hbr_ge := polyTime_pair4 kit (kit.comp (kit.cons true) hq)
      (polyTime_natSub kit hrem2 hwb) (kit.comp kit.tail hbits) hwb
    refine tmpoly_congr (fun s => ?_)
      (kit.ite (kit.comp kit.isEmpty hbits) kit.id (kit.ite hlt hbr_lt hbr_ge))
    unfold natDivModStep; dsimp only; simp only [not_isEmpty_ite_bool]
  let okCond : Word → Word := fun x =>
    if !(isValidNatWord (fa x)).isEmpty && !(isValidNatWord (fb x)).isEmpty && !(fb x == [false])
    then [true] else []
  have hok : TMPolyTime okCond := by
    have h1 := polyTime_isValidNat kit ha
    have h2 := polyTime_isValidNat kit hb
    have h3 := polyTime_not kit (kit.wordEq hb (kit.const [false]))
    refine tmpoly_congr (fun x => ?_) (polyTime_and kit (polyTime_and kit h1 h2) h3)
    dsimp only [okCond]
    cases (isValidNatWord (fa x)).isEmpty <;> cases (isValidNatWord (fb x)).isEmpty <;>
      cases (fb x == [false]) <;> rfl
  let init : Word → Word := fun x =>
    if !(okCond x).isEmpty then pair4 [] [false] (fa x).reverse (fb x) else pair4 [] [] [] []
  have hinit : TMPolyTime init :=
    kit.ite hok
      (polyTime_pair4 kit (kit.const []) (kit.const [false]) (kit.comp kit.reverse ha) hb)
      (kit.const (pair4 [] [] [] []))
  obtain ⟨ca, ka, hba⟩ := tmpoly_length_bound ha
  obtain ⟨cb, kb, hbb⟩ := tmpoly_length_bound hb
  have hloop : TMPolyTime (fun x => (natDivModStep^[(fa x).length]) (init x)) := by
    refine kit.boundedLoop hinit hstep (kit.comp kit.unaryLen ha)
      (polyBound_addConst
        (polyBound_constMul 12 (polyBound_add (polyBound_power ca ka) (polyBound_power cb kb))) 16) ?_
    intro x i hi
    dsimp only [init, okCond]
    by_cases hvalid : (!(isValidNatWord (fa x)).isEmpty && !(isValidNatWord (fb x)).isEmpty &&
        !(fb x == [false])) = true
    · rw [if_pos (by simp [hvalid])]
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hvalid
      rcases hvalid with ⟨⟨hva, hvb⟩, hnz⟩
      have hva' : (decodeNat (fa x)).isSome = true := (isValidNatWord_eq_true_iff _).mp (by simp [hva])
      have hvb' : (decodeNat (fb x)).isSome = true := (isValidNatWord_eq_true_iff _).mp (by simp [hvb])
      obtain ⟨a, ha_dec⟩ := Option.isSome_iff_exists.mp hva'
      obtain ⟨b, hb_dec⟩ := Option.isSome_iff_exists.mp hvb'
      have hfa_eq := (decodeNat_eq_some_iff (fa x) a).mp ha_dec
      have hfb_eq := (decodeNat_eq_some_iff (fb x) b).mp hb_dec
      have hb_pos : 0 < bitsToNat (fb x) := by
        rw [hfb_eq, bitsToNat_encodeNat]
        by_contra hb0
        have hb0' : b = 0 := by omega
        subst hb0'
        rw [hfb_eq] at hnz
        simp [encodeNat, natToBits] at hnz
      have hwb_can : fb x = encodeNat (bitsToNat (fb x)) := by
        rw [hfb_eq, bitsToNat_encodeNat]
      have hinv := natDivModStep_inv (fa x) (fb x) hb_pos hwb_can i hi
      rcases hinv with ⟨h1, hrem_lt, hrem_can, h3, h4, _, q, r, u, v, hquv⟩
      rw [hquv] at h1 hrem_lt hrem_can h3 h4 ⊢
      simp only [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4] at h1 hrem_lt hrem_can h3 h4
      have hrem_len : r.length ≤ (fb x).length := by
        have hlt_pow : bitsToNat r < 2 ^ (fb x).length :=
          hrem_lt.trans (bitsToNat_lt_two_pow (fb x))
        rw [hrem_can, length_encodeNat]
        by_cases hr0 : bitsToNat r = 0
        · rw [hr0, Nat.log2_zero]
          have hne_b : fb x ≠ [] := by rw [hfb_eq, ← List.length_pos_iff_ne_nil, length_encodeNat]; omega
          have := List.length_pos_iff_ne_nil.mpr hne_b
          omega
        · have hlog : (bitsToNat r).log2 < (fb x).length :=
            log2_lt_of_lt_two_pow (Nat.pos_of_ne_zero hr0) hlt_pow
          omega
      have hu_len : u.length ≤ (fa x).length := by
        rw [h3, List.length_drop, List.length_reverse]; omega
      rw [length_pair4, h4]
      have hax := hba x
      have hbx := hbb x
      omega
    · rw [if_neg (by simp [hvalid])]
      have hfix : ∀ t, (natDivModStep^[t]) (pair4 [] [] [] []) = pair4 [] [] [] [] := by
        intro t; induction t with
        | zero => rfl
        | succ t ih =>
          rw [Function.iterate_succ_apply', ih]
          unfold natDivModStep; dsimp only; rw [thd4_pair4]; rfl
      rw [hfix]
      simp only [length_pair4, List.length_nil]
      omega
  have hvalid12 : TMPolyTime (fun x =>
      if !(isValidNatWord (fa x)).isEmpty && !(isValidNatWord (fb x)).isEmpty then [true] else []) :=
    polyTime_and kit (polyTime_isValidNat kit ha) (polyTime_isValidNat kit hb)
  have hres_main := kit.pair_fun (polyTime_canonBits kit (polyTime_fst4 kit hloop)) (polyTime_snd4 kit hloop)
  have hbranch2 := kit.ite (kit.wordEq hb (kit.const [false])) (kit.pair_fun (kit.const [false]) ha) hres_main
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hvalid12 hbranch2 (kit.const (pair [false] [false])))
  unfold natDivModWord
  simp only [not_isEmpty_ite_bool]
  cases hva : (isValidNatWord (fa x)).isEmpty <;> cases hvb : (isValidNatWord (fb x)).isEmpty <;>
    simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · cases hnz : (fb x == [false])
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hok_true : (!(okCond x).isEmpty) = true := by
        dsimp only [okCond]; rw [hva, hvb, hnz]; rfl
      dsimp only [init]
      rw [if_pos hok_true]
    · simp only [↓reduceIte]

/-! ### `natGcdWord` (Euclidean algorithm in `2 * (|wa| + |wb|) + 2` steps) -/

def natGcdStep (s : Word) : Word :=
  let a := fst s
  let b := sndWord s
  if b == [false] then s
  else pair b (sndWord (natDivModWord a b))

def natGcdWord (wa wb : Word) : Word :=
  if !(isValidNatWord wa).isEmpty && !(isValidNatWord wb).isEmpty then
    fst ((natGcdStep^[2 * (wa.length + wb.length) + 2]) (pair wa wb))
  else [false]

private def gcdNatStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 = 0 then p else (p.2, p.1 % p.2)

private theorem gcdNatStep_gcd (p : ℕ × ℕ) :
    Nat.gcd (gcdNatStep p).1 (gcdNatStep p).2 = Nat.gcd p.1 p.2 := by
  unfold gcdNatStep
  split
  · rfl
  · rw [Nat.gcd_comm p.2 (p.1 % p.2), ← Nat.gcd_rec p.2 p.1, Nat.gcd_comm]

private theorem gcdNatStep_iter_gcd (p : ℕ × ℕ) (t : ℕ) :
    Nat.gcd ((gcdNatStep^[t]) p).1 ((gcdNatStep^[t]) p).2 = Nat.gcd p.1 p.2 := by
  induction t generalizing p with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply, ih, gcdNatStep_gcd]

private theorem gcdNatStep_max_le (p : ℕ × ℕ) (t : ℕ) :
    ((gcdNatStep^[t]) p).1 ≤ max p.1 p.2 ∧ ((gcdNatStep^[t]) p).2 ≤ max p.1 p.2 := by
  induction t generalizing p with
  | zero => exact ⟨le_max_left _ _, le_max_right _ _⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have ih1 := ih (gcdNatStep p)
    have hstep : (gcdNatStep p).1 ≤ max p.1 p.2 ∧ (gcdNatStep p).2 ≤ max p.1 p.2 := by
      unfold gcdNatStep
      split
      · exact ⟨le_max_left _ _, le_max_right _ _⟩
      · rename_i hne
        exact ⟨le_max_right _ _, (Nat.mod_lt _ (Nat.pos_of_ne_zero hne)).le.trans (le_max_right _ _)⟩
    omega

private theorem gcdNatStep_zero_fix (a : ℕ) (t : ℕ) :
    (gcdNatStep^[t]) (a, 0) = (a, 0) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; simp [gcdNatStep]

private theorem gcdNatStep_two_steps (a b : ℕ) (hba : b ≤ a) (hb : 0 < b) :
    (gcdNatStep^[2] (a, b)).2 = 0 ∨
      (2 * ((gcdNatStep^[2] (a, b)).1 + (gcdNatStep^[2] (a, b)).2) < a + b ∧
        (gcdNatStep^[2] (a, b)).2 ≤ (gcdNatStep^[2] (a, b)).1) := by
  have h1 : gcdNatStep (a, b) = (b, a % b) := by simp [gcdNatStep, hb.ne']
  by_cases hmod : a % b = 0
  · left
    have h2 : gcdNatStep (b, 0) = (b, 0) := by simp [gcdNatStep]
    change (gcdNatStep (gcdNatStep (a, b))).2 = 0
    rw [h1, hmod, h2]
  · right
    have hmod_pos : 0 < a % b := Nat.pos_of_ne_zero hmod
    have h2 : gcdNatStep (b, a % b) = (a % b, b % (a % b)) := by simp [gcdNatStep, hmod]
    change 2 * ((gcdNatStep (gcdNatStep (a, b))).1 + (gcdNatStep (gcdNatStep (a, b))).2) < a + b ∧
      (gcdNatStep (gcdNatStep (a, b))).2 ≤ (gcdNatStep (gcdNatStep (a, b))).1
    rw [h1, h2]
    have hrem1 : a % b < b := Nat.mod_lt a hb
    have hrem2 : b % (a % b) < a % b := Nat.mod_lt b hmod_pos
    have hmul1 : 2 * (a % b) < a := by
      have hdiv : 1 ≤ a / b := Nat.div_pos hba hb
      have heq := Nat.div_add_mod a b
      have : b ≤ b * (a / b) := Nat.le_mul_of_pos_right b hdiv
      omega
    have hmul2 : 2 * (b % (a % b)) < b := by
      have hdiv : 1 ≤ b / (a % b) := Nat.div_pos hrem1.le hmod_pos
      have heq := Nat.div_add_mod b (a % b)
      have : a % b ≤ (a % b) * (b / (a % b)) := Nat.le_mul_of_pos_right (a % b) hdiv
      omega
    exact ⟨by omega, hrem2.le⟩

private theorem gcdNatStep_stabilizes_ge :
    ∀ (k a b : ℕ), b ≤ a → a + b < 2 ^ k → ((gcdNatStep^[2 * k]) (a, b)).2 = 0 := by
  intro k
  induction k with
  | zero =>
    intro a b _ hlt
    have : b = 0 := by omega
    subst this
    rw [gcdNatStep_zero_fix]
  | succ k ih =>
    intro a b hba hlt
    by_cases hb : b = 0
    · subst hb; rw [gcdNatStep_zero_fix]
    · have hb_pos : 0 < b := Nat.pos_of_ne_zero hb
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, Function.iterate_add_apply]
      rcases gcdNatStep_two_steps a b hba hb_pos with hzero | ⟨hdrop, hge'⟩
      · have heq : (gcdNatStep^[2]) (a, b) = (((gcdNatStep^[2]) (a, b)).1, 0) :=
          Prod.ext rfl hzero
        rw [heq, gcdNatStep_zero_fix]
      · have hlt' : (gcdNatStep^[2] (a, b)).1 + (gcdNatStep^[2] (a, b)).2 < 2 ^ k := by
          rw [pow_succ'] at hlt; omega
        exact ih _ _ hge' hlt'

private theorem gcdNatStep_stabilizes (k a b : ℕ) (hlt : a + b < 2 ^ k) :
    ((gcdNatStep^[2 * k + 1]) (a, b)).2 = 0 := by
  rw [Function.iterate_succ_apply]
  by_cases hba : b ≤ a
  · by_cases hb : b = 0
    · subst hb
      have : gcdNatStep (a, 0) = (a, 0) := by simp [gcdNatStep]
      rw [this, gcdNatStep_zero_fix]
    · have h1 := gcdNatStep_stabilizes_ge k a b hba hlt
      have : (gcdNatStep^[2 * k]) (a, b) = (((gcdNatStep^[2 * k]) (a, b)).1, 0) := by
        ext <;> simp [h1]
      rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', this]
      simp [gcdNatStep]
  · have hab : a < b := Nat.lt_of_not_le hba
    have ha_pos : 0 < b := by omega
    have h1 : gcdNatStep (a, b) = (b, a) := by
      simp [gcdNatStep, ha_pos.ne', Nat.mod_eq_of_lt hab]
    rw [h1]
    exact gcdNatStep_stabilizes_ge k b a hab.le (by omega)

private theorem natGcdStep_iter_encode (a b t : ℕ) :
    (natGcdStep^[t]) (pair (encodeNat a) (encodeNat b)) =
      pair (encodeNat ((gcdNatStep^[t]) (a, b)).1) (encodeNat ((gcdNatStep^[t]) (a, b)).2) := by
  induction t generalizing a b with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 : natGcdStep (pair (encodeNat a) (encodeNat b)) =
        pair (encodeNat (gcdNatStep (a, b)).1) (encodeNat (gcdNatStep (a, b)).2) := by
      unfold natGcdStep gcdNatStep
      rw [fst_pair, sndWord_pair]
      by_cases hb : b = 0
      · subst hb
        have h0 : (encodeNat 0 == [false]) = true := rfl
        rw [if_pos h0, if_pos rfl]
      · have hne : (encodeNat b == [false]) = false := by
          rw [beq_eq_false_iff_ne]
          intro h
          exact hb (encodeNat_injective h)
        rw [if_neg (by simp [hne]), if_neg hb, natDivModWord_encodeNat, sndWord_pair]
    rw [h1, ih]

theorem natGcdWord_encodeNat (a b : ℕ) :
    natGcdWord (encodeNat a) (encodeNat b) = encodeNat (Nat.gcd a b) := by
  unfold natGcdWord
  have hva : (!(isValidNatWord (encodeNat a)).isEmpty) = true :=
    (isValidNatWord_eq_true_iff _).mpr (by simp)
  have hvb : (!(isValidNatWord (encodeNat b)).isEmpty) = true :=
    (isValidNatWord_eq_true_iff _).mpr (by simp)
  rw [hva, hvb]
  simp only [Bool.true_and, ↓reduceIte]
  rw [natGcdStep_iter_encode, fst_pair]
  set t := 2 * ((encodeNat a).length + (encodeNat b).length) + 2
  have hlt : a + b < 2 ^ ((encodeNat a).length + (encodeNat b).length) := by
    have ha_lt := lt_two_pow_length_encodeNat a
    have hb_lt := lt_two_pow_length_encodeNat b
    have hla : 1 ≤ (encodeNat a).length := by rw [length_encodeNat]; omega
    have hlb : 1 ≤ (encodeNat b).length := by rw [length_encodeNat]; omega
    have hmax : max (encodeNat a).length (encodeNat b).length + 1 ≤
        (encodeNat a).length + (encodeNat b).length := by omega
    have ha' : a < 2 ^ max (encodeNat a).length (encodeNat b).length :=
      ha_lt.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hb' : b < 2 ^ max (encodeNat a).length (encodeNat b).length :=
      hb_lt.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    have hpow : 2 ^ max (encodeNat a).length (encodeNat b).length +
        2 ^ max (encodeNat a).length (encodeNat b).length =
        2 ^ (max (encodeNat a).length (encodeNat b).length + 1) := by
      rw [pow_succ]; omega
    have hpow2 : 2 ^ (max (encodeNat a).length (encodeNat b).length + 1) ≤
        2 ^ ((encodeNat a).length + (encodeNat b).length) :=
      Nat.pow_le_pow_right (by decide) hmax
    omega
  have h2k : ((gcdNatStep^[2 * ((encodeNat a).length + (encodeNat b).length) + 1]) (a, b)).2 = 0 :=
    gcdNatStep_stabilizes ((encodeNat a).length + (encodeNat b).length) a b hlt
  have ht : ((gcdNatStep^[t]) (a, b)).2 = 0 := by
    have ht_eq : t = (2 * ((encodeNat a).length + (encodeNat b).length) + 1) + 1 := rfl
    rw [ht_eq, Function.iterate_succ_apply']
    have hp : (gcdNatStep^[2 * ((encodeNat a).length + (encodeNat b).length) + 1]) (a, b) =
        (((gcdNatStep^[2 * ((encodeNat a).length + (encodeNat b).length) + 1]) (a, b)).1, 0) :=
      Prod.ext rfl h2k
    rw [hp]
    rfl
  have hgcd := gcdNatStep_iter_gcd (a, b) t
  rw [ht, Nat.gcd_zero_right] at hgcd
  rw [hgcd]

theorem polyTime_natGcd (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => natGcdWord (fa x) (fb x)) := by
  have hstep : TMPolyTime natGcdStep := by
    have ha' := kit.comp kit.fst kit.id
    have hb' := kit.comp kit.snd kit.id
    have hdm := polyTime_natDivMod kit ha' hb'
    have hnext := kit.pair_fun hb' (kit.comp kit.snd hdm)
    refine tmpoly_congr (fun s => ?_)
      (kit.ite (kit.wordEq hb' (kit.const [false])) kit.id hnext)
    unfold natGcdStep; dsimp only; simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  let okCond : Word → Word := fun x =>
    if !(isValidNatWord (fa x)).isEmpty && !(isValidNatWord (fb x)).isEmpty then [true] else []
  have hok : TMPolyTime okCond :=
    polyTime_and kit (polyTime_isValidNat kit ha) (polyTime_isValidNat kit hb)
  let init : Word → Word := fun x =>
    if !(okCond x).isEmpty then pair (fa x) (fb x) else pair [false] [false]
  have hinit : TMPolyTime init :=
    kit.ite hok (kit.pair_fun ha hb) (kit.const (pair [false] [false]))
  have hcnt : TMPolyTime (fun x => unary (2 * ((fa x).length + (fb x).length) + 2)) := by
    have hua := kit.comp kit.unaryLen ha
    have hub := kit.comp kit.unaryLen hb
    have huab := kit.append hua hub
    have hu2 := kit.append huab huab
    refine tmpoly_congr (fun x => ?_) (kit.comp (kit.cons true) (kit.comp (kit.cons true) hu2))
    simp only [unary, ← List.replicate_add]
    rw [← List.replicate_succ, ← List.replicate_succ]
    congr 1
    omega
  obtain ⟨ca, ka, hba⟩ := tmpoly_length_bound ha
  obtain ⟨cb, kb, hbb⟩ := tmpoly_length_bound hb
  have hloop : TMPolyTime (fun x =>
      (natGcdStep^[2 * ((fa x).length + (fb x).length) + 2]) (init x)) := by
    refine kit.boundedLoop hinit hstep hcnt
      (polyBound_addConst
        (polyBound_constMul 4 (polyBound_add (polyBound_power ca ka) (polyBound_power cb kb))) 8) ?_
    intro x i _
    dsimp only [init, okCond]
    by_cases hvalid : (!(isValidNatWord (fa x)).isEmpty && !(isValidNatWord (fb x)).isEmpty) = true
    · rw [if_pos (by simp [hvalid])]
      simp only [Bool.and_eq_true] at hvalid
      obtain ⟨a, ha_dec⟩ := Option.isSome_iff_exists.mp ((isValidNatWord_eq_true_iff _).mp hvalid.1)
      obtain ⟨b, hb_dec⟩ := Option.isSome_iff_exists.mp ((isValidNatWord_eq_true_iff _).mp hvalid.2)
      have hfa_eq := (decodeNat_eq_some_iff (fa x) a).mp ha_dec
      have hfb_eq := (decodeNat_eq_some_iff (fb x) b).mp hb_dec
      rw [hfa_eq, hfb_eq, natGcdStep_iter_encode, length_pair]
      have hm := gcdNatStep_max_le (a, b) i
      have hle1 : (encodeNat ((gcdNatStep^[i]) (a, b)).1).length ≤ max (encodeNat a).length (encodeNat b).length := by
        rcases le_total a b with hab | hba
        · have hle : ((gcdNatStep^[i]) (a, b)).1 ≤ b := by omega
          by_cases hz : ((gcdNatStep^[i]) (a, b)).1 = 0
          · rw [hz, length_encodeNat, Nat.log2_zero, length_encodeNat]; omega
          · have hlog := log2_lt_of_lt_two_pow (Nat.pos_of_ne_zero hz)
              (hle.trans_lt (lt_two_pow_length_encodeNat b))
            rw [length_encodeNat]
            omega
        · have hle : ((gcdNatStep^[i]) (a, b)).1 ≤ a := by omega
          by_cases hz : ((gcdNatStep^[i]) (a, b)).1 = 0
          · rw [hz, length_encodeNat, Nat.log2_zero, length_encodeNat]; omega
          · have hlog := log2_lt_of_lt_two_pow (Nat.pos_of_ne_zero hz)
              (hle.trans_lt (lt_two_pow_length_encodeNat a))
            rw [length_encodeNat]
            omega
      have hle2 : (encodeNat ((gcdNatStep^[i]) (a, b)).2).length ≤ max (encodeNat a).length (encodeNat b).length := by
        rcases le_total a b with hab | hba
        · have hle : ((gcdNatStep^[i]) (a, b)).2 ≤ b := by omega
          by_cases hz : ((gcdNatStep^[i]) (a, b)).2 = 0
          · rw [hz, length_encodeNat, Nat.log2_zero, length_encodeNat]; omega
          · have hlog := log2_lt_of_lt_two_pow (Nat.pos_of_ne_zero hz)
              (hle.trans_lt (lt_two_pow_length_encodeNat b))
            rw [length_encodeNat]
            omega
        · have hle : ((gcdNatStep^[i]) (a, b)).2 ≤ a := by omega
          by_cases hz : ((gcdNatStep^[i]) (a, b)).2 = 0
          · rw [hz, length_encodeNat, Nat.log2_zero, length_encodeNat]; omega
          · have hlog := log2_lt_of_lt_two_pow (Nat.pos_of_ne_zero hz)
              (hle.trans_lt (lt_two_pow_length_encodeNat a))
            rw [length_encodeNat]
            omega
      rw [← hfa_eq, ← hfb_eq] at hle1 hle2
      have hax := hba x
      have hbx := hbb x
      omega
    · rw [if_neg (by simp [hvalid])]
      have h0 : natGcdStep (pair (encodeNat 0) (encodeNat 0)) = pair (encodeNat 0) (encodeNat 0) := by
        unfold natGcdStep; rw [fst_pair, sndWord_pair]; rfl
      have hfix : ∀ t, (natGcdStep^[t]) (pair [false] [false]) = pair [false] [false] := by
        intro t; induction t with
        | zero => rfl
        | succ t ih => rw [Function.iterate_succ_apply', ih]; exact h0
      rw [hfix]
      simp only [length_pair, List.length_cons, List.length_nil]
      omega
  refine tmpoly_congr (fun x => ?_) (kit.ite hok (kit.comp kit.fst hloop) (kit.const [false]))
  unfold natGcdWord
  dsimp only [okCond]
  simp only [not_isEmpty_ite_bool]
  cases hva : (isValidNatWord (fa x)).isEmpty <;> cases hvb : (isValidNatWord (fb x)).isEmpty <;>
    simp only [Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  · have hok_x : (!(okCond x).isEmpty) = true := by dsimp only [okCond]; rw [hva, hvb]; rfl
    dsimp only [init]
    rw [if_pos hok_x]

/-! ### `unaryToEncodeNatWord` and `natToBitsFixedWord` -/

def unaryToNatStep (s : Word) : Word :=
  let acc := fst s
  let u := sndWord s
  if u.isEmpty then s else pair (natAddWord acc [true]) u.tail

def unaryToEncodeNatWord (u : Word) : Word :=
  fst ((unaryToNatStep^[u.length]) (pair [false] u))

private theorem unaryToNatStep_inv (u : Word) (i : ℕ) (hi : i ≤ u.length) :
    fst ((unaryToNatStep^[i]) (pair [false] u)) = encodeNat i ∧
    sndWord ((unaryToNatStep^[i]) (pair [false] u)) = u.drop i ∧
    ∃ a b, (unaryToNatStep^[i]) (pair [false] u) = pair a b := by
  induction i with
  | zero =>
    exact ⟨by simp only [Function.iterate_zero, id_eq, fst_pair]; rfl,
      by simp only [Function.iterate_zero, id_eq, sndWord_pair, List.drop_zero],
      [false], u, rfl⟩
  | succ i ih =>
    rcases ih (by omega) with ⟨h1, h2, a, b, hab⟩
    rw [hab] at h1 h2; simp only [fst_pair, sndWord_pair] at h1 h2
    rw [Function.iterate_succ_apply', hab]
    unfold unaryToNatStep; dsimp only; rw [fst_pair, sndWord_pair]
    have hne : b.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, h2, ne_eq, List.drop_eq_nil_iff]; omega
    rw [if_neg (by simp [hne]), fst_pair, sndWord_pair, h1]
    have h1_enc : natAddWord (encodeNat i) [true] = encodeNat (i + 1) :=
      natAddWord_encodeNat i 1
    have hdrop : b.tail = u.drop (i + 1) := by
      rw [h2]
      cases hd : u.drop i with
      | nil => exfalso; have := List.drop_eq_nil_iff.mp hd; omega
      | cons _ _ =>
        have : u.drop (i + 1) = (u.drop i).drop 1 := by rw [List.drop_drop, Nat.add_comm]
        rw [this, hd]; rfl
    exact ⟨h1_enc, hdrop, _, b.tail, rfl⟩

theorem unaryToEncodeNatWord_unary (n : ℕ) :
    unaryToEncodeNatWord (unary n) = encodeNat n := by
  unfold unaryToEncodeNatWord
  have hlen : (unary n).length = n := length_unary n
  rw [hlen]
  exact (unaryToNatStep_inv (unary n) n (by omega)).1

theorem polyTime_unaryToEncodeNat (kit : PolyTimeKit) {fu : Word → Word} (hu : TMPolyTime fu) :
    TMPolyTime (fun x => unaryToEncodeNatWord (fu x)) := by
  have hstep : TMPolyTime unaryToNatStep := by
    have hnext := kit.pair_fun (polyTime_natAdd kit (kit.comp kit.fst kit.id) (kit.const [true]))
      (kit.comp kit.tail (kit.comp kit.snd kit.id))
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty (kit.comp kit.snd kit.id)) kit.id hnext)
    unfold unaryToNatStep; dsimp only; simp only [not_isEmpty_ite_bool]
  obtain ⟨cu, ku, hbu⟩ := tmpoly_length_bound hu
  have hloop : TMPolyTime (fun x => (unaryToNatStep^[(fu x).length]) (pair [false] (fu x))) := by
    refine kit.boundedLoop (kit.pair_fun (kit.const [false]) hu) hstep (kit.comp kit.unaryLen hu)
      (polyBound_addConst (polyBound_constMul 3 (polyBound_power cu ku)) 6) ?_
    intro x i hi
    rcases unaryToNatStep_inv (fu x) i hi with ⟨h1, h2, a, b, hab⟩
    rw [hab] at h1 h2 ⊢
    simp only [fst_pair, sndWord_pair] at h1 h2
    rw [length_pair, h1, h2]
    have hlen1 : (encodeNat i).length ≤ i + 1 := by
      rw [length_encodeNat]
      by_cases hi0 : i = 0
      · simp [hi0]
      · have := log2_lt_of_lt_two_pow (Nat.pos_of_ne_zero hi0) (Nat.lt_two_pow_self (n := i))
        omega
    have hux := hbu x
    have : ((fu x).drop i).length ≤ (fu x).length := by simp
    omega
  exact kit.comp (g := fst) (f := fun x => (unaryToNatStep^[(fu x).length]) (pair [false] (fu x)))
    kit.fst hloop

def natToBitsFixedStep (s : Word) : Word :=
  let accRev := fst3 s
  let uk := snd3 s
  let wn := thd3 s
  if uk.isEmpty then s
  else pair3 (headBit wn :: accRev) uk.tail wn.tail

def natToBitsFixedWord (wk wn : Word) : Word :=
  (fst3 ((natToBitsFixedStep^[wk.length]) (pair3 [] wk wn))).reverse

private theorem natToBits_eq_take_append (k l n : ℕ) (hn : n < 2 ^ l) :
    natToBits k n = List.ofFn (fun i : Fin k => ((natToBits l n ++ List.replicate k false)[i.val]'(by
      simp; omega))) := by
  induction k generalizing l n with
  | zero => simp [natToBits]
  | succ k ih =>
    cases l with
    | zero =>
      have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      simp only [natToBits, Nat.zero_mod, beq_self_eq_true, Nat.zero_div, List.nil_append]
      rw [ih 0 0 (by simp)]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rcases i with _ | i
        · simp
        · simp only [List.getElem_ofFn, List.getElem_cons_succ, natToBits, List.nil_append,
            List.getElem_replicate]
    | succ l =>
      have hdiv : n / 2 < 2 ^ l := by rw [pow_succ'] at hn; omega
      simp only [natToBits, List.cons_append]
      rw [ih l (n / 2) hdiv]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        rcases i with _ | i
        · simp
        · simp only [List.getElem_ofFn, List.getElem_cons_succ]
          have hi_k : i < k := by simpa [List.length_cons, List.length_ofFn] using hi1
          by_cases hlt : i < (natToBits l (n / 2)).length
          · rw [List.getElem_append_left hlt, List.getElem_append_left hlt]
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
              List.getElem_replicate, List.getElem_replicate]

private theorem natToBitsFixedStep_inv (wk wn : Word) (i : ℕ) (hi : i ≤ wk.length) :
    fst3 ((natToBitsFixedStep^[i]) (pair3 [] wk wn)) =
      (List.ofFn (fun j : Fin i => headBit (wn.drop j.val))).reverse ∧
    snd3 ((natToBitsFixedStep^[i]) (pair3 [] wk wn)) = wk.drop i ∧
    thd3 ((natToBitsFixedStep^[i]) (pair3 [] wk wn)) = wn.drop i ∧
    ∃ a b c, (natToBitsFixedStep^[i]) (pair3 [] wk wn) = pair3 a b c := by
  induction i with
  | zero =>
    exact ⟨by simp only [Function.iterate_zero, id_eq, fst3_pair3, List.ofFn_zero, List.reverse_nil],
      by simp only [Function.iterate_zero, id_eq, snd3_pair3, List.drop_zero],
      by simp only [Function.iterate_zero, id_eq, thd3_pair3, List.drop_zero], [], wk, wn, rfl⟩
  | succ i ih =>
    rcases ih (by omega) with ⟨h1, h2, h3, a, b, c, habc⟩
    rw [habc] at h1 h2 h3
    simp only [fst3_pair3, snd3_pair3, thd3_pair3] at h1 h2 h3
    rw [Function.iterate_succ_apply', habc]
    unfold natToBitsFixedStep; dsimp only; rw [fst3_pair3, snd3_pair3, thd3_pair3]
    have hne : b.isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, h2, ne_eq, List.drop_eq_nil_iff]; omega
    rw [if_neg (by simp [hne]), fst3_pair3, snd3_pair3, thd3_pair3]
    have hb' : b.tail = wk.drop (i + 1) := by
      rw [h2]
      cases hd : wk.drop i with
      | nil => exfalso; have := List.drop_eq_nil_iff.mp hd; omega
      | cons _ _ =>
        have : wk.drop (i + 1) = (wk.drop i).drop 1 := by rw [List.drop_drop, Nat.add_comm]
        rw [this, hd]; rfl
    have hc' : c.tail = wn.drop (i + 1) := by
      rw [h3]
      cases hd : wn.drop i with
      | nil =>
        have hle := List.drop_eq_nil_iff.mp hd
        rw [List.drop_eq_nil_of_le (by omega)]; rfl
      | cons _ _ =>
        have : wn.drop (i + 1) = (wn.drop i).drop 1 := by rw [List.drop_drop, Nat.add_comm]
        rw [this, hd]; rfl
    have h1' : headBit c :: a =
        (List.ofFn (fun j : Fin (i + 1) => headBit (wn.drop j.val))).reverse := by
      rw [h1, h3, List.ofFn_succ', List.concat_eq_append, List.reverse_append,
        List.reverse_singleton, List.singleton_append]
      simp only [Fin.val_last, Fin.val_castSucc]
    exact ⟨h1', hb', hc', _, b.tail, c.tail, rfl⟩

theorem natToBitsFixedWord_spec (k n : ℕ) :
    natToBitsFixedWord (unary k) (encodeNat n) = natToBits k n := by
  unfold natToBitsFixedWord
  have hlen : (unary k).length = k := length_unary k
  rw [hlen]
  have hinv := natToBitsFixedStep_inv (unary k) (encodeNat n) k (by omega)
  rw [hinv.1, List.reverse_reverse, natToBits_eq_take_append k (n.log2 + 1) n (lt_two_pow_log2_succ n)]
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [List.getElem_ofFn]
    have hi_k : i < k := by simpa [List.length_ofFn] using hi1
    by_cases hlt : i < (encodeNat n).length
    · rw [List.drop_eq_getElem_cons hlt, headBit_cons]
      have hlt2 : i < (natToBits (n.log2 + 1) n).length := hlt
      rw [List.getElem_append_left hlt2]
      rfl
    · have hnil : (encodeNat n).drop i = [] := List.drop_eq_nil_of_le (by omega)
      have hge2 : (natToBits (n.log2 + 1) n).length ≤ i := by
        change (encodeNat n).length ≤ i; omega
      rw [hnil, headBit_nil, List.getElem_append_right hge2, List.getElem_replicate]

theorem polyTime_natToBitsFixed (kit : PolyTimeKit) {fk fn : Word → Word}
    (hk : TMPolyTime fk) (hn : TMPolyTime fn) :
    TMPolyTime (fun x => natToBitsFixedWord (fk x) (fn x)) := by
  have hstep : TMPolyTime natToBitsFixedStep := by
    have ha := polyTime_fst3 kit kit.id
    have huk := polyTime_snd3 kit kit.id
    have hwn := polyTime_thd3 kit kit.id
    have hnext := polyTime_pair3 kit (polyTime_consIf kit (polyTime_headBitWord kit hwn) ha)
      (kit.comp kit.tail huk) (kit.comp kit.tail hwn)
    refine tmpoly_congr (fun s => ?_) (kit.ite (kit.comp kit.isEmpty huk) kit.id hnext)
    unfold natToBitsFixedStep; dsimp only; simp only [not_isEmpty_ite_bool]
  obtain ⟨ck, kk, hbk⟩ := tmpoly_length_bound hk
  obtain ⟨cn, kn, hbn⟩ := tmpoly_length_bound hn
  have hloop : TMPolyTime (fun x => (natToBitsFixedStep^[(fk x).length]) (pair3 [] (fk x) (fn x))) := by
    refine kit.boundedLoop (polyTime_pair3 kit (kit.const []) hk hn) hstep
      (kit.comp kit.unaryLen hk)
      (polyBound_addConst
        (polyBound_constMul 4 (polyBound_add (polyBound_power ck kk) (polyBound_power cn kn))) 6) ?_
    intro x i hi
    rcases natToBitsFixedStep_inv (fk x) (fn x) i hi with ⟨h1, h2, h3, a, b, c, habc⟩
    rw [habc] at h1 h2 h3 ⊢
    simp only [fst3_pair3, snd3_pair3, thd3_pair3] at h1 h2 h3
    rw [length_pair3, h1, h2, h3]
    simp only [List.length_reverse, List.length_ofFn, List.length_drop]
    have hkx := hbk x
    have hnx := hbn x
    omega
  exact kit.comp kit.reverse (polyTime_fst3 kit hloop)

/-! ### Exact `ℤ` Arithmetic on `encodeInt` -/

def intOfNatWord (wn : Word) : Word :=
  false :: canonBitsWord wn

def intAbsNatWord (wz : Word) : Word :=
  canonBitsWord wz.tail

def intFromSignAbs (neg : Bool) (wn : Word) : Word :=
  let w := canonBitsWord wn
  if w == [false] then [false, false] else neg :: w

def intNegWord (wz : Word) : Word :=
  if wz.isEmpty || wz == [false, false] then [false, false]
  else (!headBit wz) :: canonBitsWord wz.tail

def intEqWord (wa wb : Word) : Word :=
  boolWord (wa == wb)

def intLtWord (wa wb : Word) : Word :=
  let sa := headBit wa
  let sb := headBit wb
  let ma := canonBitsWord wa.tail
  let mb := canonBitsWord wb.tail
  if sa && !sb then [true]
  else if !sa && sb then []
  else if sa then natLtWord mb ma
  else natLtWord ma mb

def intLeWord (wa wb : Word) : Word :=
  boolWord (intLtWord wb wa).isEmpty

def intAddWord (wa wb : Word) : Word :=
  let sa := headBit wa
  let sb := headBit wb
  let ma := canonBitsWord wa.tail
  let mb := canonBitsWord wb.tail
  if sa == sb then intFromSignAbs sa (natAddWord ma mb)
  else if !(natLtWord ma mb).isEmpty then intFromSignAbs sb (natSubWord mb ma)
  else intFromSignAbs sa (natSubWord ma mb)

def intSubWord (wa wb : Word) : Word :=
  intAddWord wa (intNegWord wb)

def intMulWord (wa wb : Word) : Word :=
  intFromSignAbs (xor (headBit wa) (headBit wb)) (natMulWord wa.tail wb.tail)

theorem intOfNatWord_encodeNat (n : ℕ) :
    intOfNatWord (encodeNat n) = encodeInt (n : ℤ) := by
  unfold intOfNatWord encodeInt
  rw [canonBitsWord_eq_encodeNat, bitsToNat_encodeNat]
  rfl

theorem intAbsNatWord_encodeInt (z : ℤ) :
    intAbsNatWord (encodeInt z) = encodeNat z.natAbs := by
  unfold intAbsNatWord encodeInt
  rw [List.tail_cons, canonBitsWord_eq_encodeNat]
  change encodeNat (bitsToNat (encodeNat z.natAbs)) = encodeNat z.natAbs
  rw [bitsToNat_encodeNat]

theorem intFromSignAbs_encodeNat (neg : Bool) (n : ℕ) :
    intFromSignAbs neg (encodeNat n) = encodeInt (if neg then -(n : ℤ) else (n : ℤ)) := by
  unfold intFromSignAbs
  rw [canonBitsWord_eq_encodeNat, bitsToNat_encodeNat]
  by_cases hn : n = 0
  · subst hn
    have h0 : (encodeNat 0 == [false]) = true := rfl
    rw [if_pos h0]
    cases neg <;> rfl
  · have hne : (encodeNat n == [false]) = false := by
      rw [beq_eq_false_iff_ne]
      intro h; exact hn (encodeNat_injective h)
    rw [if_neg (by simp [hne])]
    cases neg
    · rfl
    · have hlt : -(n : ℤ) < 0 := by omega
      have hpos : 0 < n := by omega
      simp [encodeInt, encodeNat, hlt, hpos]

theorem intNegWord_encodeInt (z : ℤ) :
    intNegWord (encodeInt z) = encodeInt (-z) := by
  unfold intNegWord
  have hne : (encodeInt z).isEmpty = false := by simp [encodeInt]
  by_cases hz : z = 0
  · subst hz; rfl
  · have hne0 : (encodeInt z == [false, false]) = false := by
      rw [beq_eq_false_iff_ne]
      intro h; exact hz (encodeInt_injective h)
    rw [if_neg (by simp [hne, hne0])]
    unfold encodeInt
    rw [headBit_cons, List.tail_cons, canonBitsWord_eq_encodeNat]
    change (!decide (z < 0)) :: encodeNat (bitsToNat (encodeNat z.natAbs)) =
      decide (-z < 0) :: encodeNat (-z).natAbs
    rw [bitsToNat_encodeNat]
    have hneg_iff : decide (-z < 0) = !decide (z < 0) := by
      by_cases h : z < 0 <;> simp [h] <;> omega
    rw [hneg_iff, Int.natAbs_neg]

theorem intEqWord_encodeInt (a b : ℤ) :
    intEqWord (encodeInt a) (encodeInt b) = boolWord (decide (a = b)) := by
  unfold intEqWord
  by_cases h : a = b
  · subst h; simp
  · have hne : encodeInt a ≠ encodeInt b := fun heq => h (encodeInt_injective heq)
    simp only [h, decide_false, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte,
      boolWord_false]

private theorem encodeInt_canon_tail (z : ℤ) :
    canonBitsWord (encodeInt z).tail = encodeNat z.natAbs :=
  intAbsNatWord_encodeInt z

theorem intLtWord_encodeInt (a b : ℤ) :
    intLtWord (encodeInt a) (encodeInt b) = boolWord (decide (a < b)) := by
  unfold intLtWord
  rw [encodeInt_canon_tail a, encodeInt_canon_tail b]
  have hsa : headBit (encodeInt a) = decide (a < 0) := rfl
  have hsb : headBit (encodeInt b) = decide (b < 0) := rfl
  rw [hsa, hsb]
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp only [ha, hb, decide_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      natLtWord_encodeNat]
    have hiff : b.natAbs < a.natAbs ↔ a < b := by omega
    simp [hiff]
  · have hlt : a < b := by omega
    simp [ha, hb, hlt]
  · have hnlt : ¬ a < b := by omega
    simp [ha, hb, hnlt]
  · simp only [ha, hb, decide_false, Bool.not_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
      natLtWord_encodeNat]
    have hiff : a.natAbs < b.natAbs ↔ a < b := by omega
    simp [hiff]

theorem intLeWord_encodeInt (a b : ℤ) :
    intLeWord (encodeInt a) (encodeInt b) = boolWord (decide (a ≤ b)) := by
  unfold intLeWord
  rw [intLtWord_encodeInt]
  by_cases h : a ≤ b
  · have hnot : ¬ b < a := by omega
    simp [h, hnot]
  · have hlt : b < a := by omega
    simp [h, hlt]

theorem intAddWord_encodeInt (a b : ℤ) :
    intAddWord (encodeInt a) (encodeInt b) = encodeInt (a + b) := by
  unfold intAddWord
  rw [encodeInt_canon_tail a, encodeInt_canon_tail b]
  have hsa : headBit (encodeInt a) = decide (a < 0) := rfl
  have hsb : headBit (encodeInt b) = decide (b < 0) := rfl
  rw [hsa, hsb]
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · simp only [ha, hb, decide_true, beq_self_eq_true, ↓reduceIte, natAddWord_encodeNat,
      intFromSignAbs_encodeNat]
    congr 1; omega
  · simp only [ha, hb, decide_true, decide_false, natLtWord_encodeNat, not_isEmpty_boolWord]
    have hft : (true == false) = false := rfl
    rw [hft, if_neg Bool.false_ne_true]
    have ha' : (a.natAbs : ℤ) = -a := by omega
    have hb' : (b.natAbs : ℤ) = b := by omega
    by_cases hlt : a.natAbs < b.natAbs
    · simp only [hlt, decide_true, ↓reduceIte, natSubWord_encodeNat, intFromSignAbs_encodeNat,
        Bool.false_eq_true]
      have hadd : b.natAbs = a.natAbs + (b.natAbs - a.natAbs) := (Nat.add_sub_of_le hlt.le).symm
      have hadd_z : (b.natAbs : ℤ) = (a.natAbs : ℤ) + ((b.natAbs - a.natAbs : ℕ) : ℤ) := by
        exact_mod_cast hadd
      congr 1; linarith
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, natSubWord_encodeNat,
        intFromSignAbs_encodeNat]
      have hadd : a.natAbs = b.natAbs + (a.natAbs - b.natAbs) :=
        (Nat.add_sub_of_le (Nat.le_of_not_lt hlt)).symm
      have hadd_z : (a.natAbs : ℤ) = (b.natAbs : ℤ) + ((a.natAbs - b.natAbs : ℕ) : ℤ) := by
        exact_mod_cast hadd
      congr 1; linarith
  · simp only [ha, hb, decide_false, decide_true, natLtWord_encodeNat, not_isEmpty_boolWord]
    have htf : (false == true) = false := rfl
    rw [htf, if_neg Bool.false_ne_true]
    have ha' : (a.natAbs : ℤ) = a := by omega
    have hb' : (b.natAbs : ℤ) = -b := by omega
    by_cases hlt : a.natAbs < b.natAbs
    · simp only [hlt, decide_true, ↓reduceIte, natSubWord_encodeNat, intFromSignAbs_encodeNat]
      have hadd : b.natAbs = a.natAbs + (b.natAbs - a.natAbs) := (Nat.add_sub_of_le hlt.le).symm
      have hadd_z : (b.natAbs : ℤ) = (a.natAbs : ℤ) + ((b.natAbs - a.natAbs : ℕ) : ℤ) := by
        exact_mod_cast hadd
      congr 1; linarith
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, natSubWord_encodeNat,
        intFromSignAbs_encodeNat, Bool.false_eq_true]
      have hadd : a.natAbs = b.natAbs + (a.natAbs - b.natAbs) :=
        (Nat.add_sub_of_le (Nat.le_of_not_lt hlt)).symm
      have hadd_z : (a.natAbs : ℤ) = (b.natAbs : ℤ) + ((a.natAbs - b.natAbs : ℕ) : ℤ) := by
        exact_mod_cast hadd
      congr 1; linarith
  · simp only [ha, hb, decide_false, beq_self_eq_true, ↓reduceIte, natAddWord_encodeNat,
      intFromSignAbs_encodeNat, Bool.false_eq_true]
    congr 1; omega

theorem intSubWord_encodeInt (a b : ℤ) :
    intSubWord (encodeInt a) (encodeInt b) = encodeInt (a - b) := by
  unfold intSubWord
  rw [intNegWord_encodeInt, intAddWord_encodeInt, sub_eq_add_neg]

theorem intMulWord_encodeInt (a b : ℤ) :
    intMulWord (encodeInt a) (encodeInt b) = encodeInt (a * b) := by
  unfold intMulWord
  have hta : (encodeInt a).tail = encodeNat a.natAbs := rfl
  have htb : (encodeInt b).tail = encodeNat b.natAbs := rfl
  have hsa : headBit (encodeInt a) = decide (a < 0) := rfl
  have hsb : headBit (encodeInt b) = decide (b < 0) := rfl
  rw [hta, htb, hsa, hsb, natMulWord_encodeNat, intFromSignAbs_encodeNat]
  congr 1
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · have ha' : (a.natAbs : ℤ) = -a := by omega
    have hb' : (b.natAbs : ℤ) = -b := by omega
    simp only [ha, hb, decide_true, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, ha', hb']
    ring
  · have ha' : (a.natAbs : ℤ) = -a := by omega
    have hb' : (b.natAbs : ℤ) = b := by omega
    simp only [ha, hb, decide_true, decide_false, Bool.xor_false, ↓reduceIte, Nat.cast_mul, ha', hb']
    ring
  · have ha' : (a.natAbs : ℤ) = a := by omega
    have hb' : (b.natAbs : ℤ) = -b := by omega
    simp only [ha, hb, decide_false, decide_true, Bool.false_xor, ↓reduceIte, Nat.cast_mul, ha', hb']
    ring
  · have ha' : (a.natAbs : ℤ) = a := by omega
    have hb' : (b.natAbs : ℤ) = b := by omega
    simp only [ha, hb, decide_false, Bool.xor_self, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, ha', hb']

theorem polyTime_intOfNat (kit : PolyTimeKit) {fn : Word → Word} (hn : TMPolyTime fn) :
    TMPolyTime (fun x => intOfNatWord (fn x)) :=
  kit.comp (g := fun w => false :: w) (kit.cons false) (polyTime_canonBits kit hn)

theorem polyTime_intAbsNat (kit : PolyTimeKit) {fz : Word → Word} (hz : TMPolyTime fz) :
    TMPolyTime (fun x => intAbsNatWord (fz x)) :=
  polyTime_canonBits kit (kit.comp kit.tail hz)

theorem polyTime_intFromSignAbs (kit : PolyTimeKit) {fneg fn : Word → Word}
    (hneg : TMPolyTime fneg) (hn : TMPolyTime fn) :
    TMPolyTime (fun x => intFromSignAbs (!(fneg x).isEmpty) (fn x)) := by
  have hcan := polyTime_canonBits kit hn
  have hnegb : TMPolyTime (fun x => boolWord (!(fneg x).isEmpty)) := by
    refine tmpoly_congr (fun x => ?_) (polyTime_not kit (polyTime_not kit hneg))
    cases (fneg x).isEmpty <;> rfl
  have hcons := polyTime_consIf kit hnegb hcan
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (kit.wordEq hcan (kit.const [false])) (kit.const [false, false]) hcons)
  unfold intFromSignAbs
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

theorem polyTime_intNeg (kit : PolyTimeKit) {fz : Word → Word} (hz : TMPolyTime fz) :
    TMPolyTime (fun x => intNegWord (fz x)) := by
  have hcond := polyTime_or kit (kit.comp kit.isEmpty hz) (kit.wordEq hz (kit.const [false, false]))
  have hnot := polyTime_not kit (polyTime_headBitWord kit hz)
  have hcan := polyTime_canonBits kit (kit.comp kit.tail hz)
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hcond (kit.const [false, false]) (polyTime_consIf kit hnot hcan))
  unfold intNegWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  cases (fz x).isEmpty <;> cases (fz x == [false, false]) <;> cases headBit (fz x) <;> rfl

theorem polyTime_intEq (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => intEqWord (fa x) (fb x)) :=
  kit.wordEq ha hb

theorem polyTime_intLt (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => intLtWord (fa x) (fb x)) := by
  have hsa := polyTime_headBitWord kit ha
  have hsb := polyTime_headBitWord kit hb
  have hma := polyTime_canonBits kit (kit.comp kit.tail ha)
  have hmb := polyTime_canonBits kit (kit.comp kit.tail hb)
  have hc1 := polyTime_and kit hsa (polyTime_not kit hsb)
  have hc2 := polyTime_and kit (polyTime_not kit hsa) hsb
  have h3 := kit.ite hsa (polyTime_natLt kit hmb hma) (polyTime_natLt kit hma hmb)
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hc1 (kit.const [true]) (kit.ite hc2 (kit.const []) h3))
  unfold intLtWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  cases headBit (fa x) <;> cases headBit (fb x) <;> rfl

theorem polyTime_intLe (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => intLeWord (fa x) (fb x)) :=
  polyTime_not kit (polyTime_intLt kit hb ha)

theorem polyTime_intAdd (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => intAddWord (fa x) (fb x)) := by
  have hsa := polyTime_headBitWord kit ha
  have hsb := polyTime_headBitWord kit hb
  have hma := polyTime_canonBits kit (kit.comp kit.tail ha)
  have hmb := polyTime_canonBits kit (kit.comp kit.tail hb)
  have heqs := kit.wordEq hsa hsb
  have hlt := polyTime_natLt kit hma hmb
  have hsame := polyTime_intFromSignAbs kit hsa (polyTime_natAdd kit hma hmb)
  have hsub1 := polyTime_intFromSignAbs kit hsb (polyTime_natSub kit hmb hma)
  have hsub2 := polyTime_intFromSignAbs kit hsa (polyTime_natSub kit hma hmb)
  refine tmpoly_congr (fun x => ?_) (kit.ite heqs hsame (kit.ite hlt hsub1 hsub2))
  unfold intAddWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  have hbe : (boolWord (headBit (fa x)) == boolWord (headBit (fb x))) = (headBit (fa x) == headBit (fb x)) := by
    cases headBit (fa x) <;> cases headBit (fb x) <;> rfl
  rw [hbe]

theorem polyTime_intSub (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => intSubWord (fa x) (fb x)) :=
  polyTime_intAdd kit ha (polyTime_intNeg kit hb)

theorem polyTime_intMul (kit : PolyTimeKit) {fa fb : Word → Word}
    (ha : TMPolyTime fa) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => intMulWord (fa x) (fb x)) := by
  have hsa := polyTime_headBitWord kit ha
  have hsb := polyTime_headBitWord kit hb
  have hxor : TMPolyTime (fun x => boolWord (xor (headBit (fa x)) (headBit (fb x)))) := by
    refine tmpoly_congr (fun x => ?_) (kit.ite hsa (polyTime_not kit hsb) hsb)
    cases headBit (fa x) <;> cases headBit (fb x) <;> rfl
  refine tmpoly_congr (fun x => ?_)
    (polyTime_intFromSignAbs kit hxor (polyTime_natMul kit (kit.comp kit.tail ha) (kit.comp kit.tail hb)))
  simp only [not_isEmpty_boolWord]
  rfl

/-! ### Canonical `ℚ` Validity, Reduction (`ratReduceWord`), and Exact `ℚ` Arithmetic -/

private theorem isPair2_iff (w : Word) : isPair2 w = true ↔ ∃ a b, w = pair a b := by
  unfold isPair2
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab⟩ := Option.isSome_iff_exists.mp h
    exact ⟨a, b, pair_of_unpair hab⟩
  · rintro ⟨a, b, rfl⟩
    simp

def isValidRatWord (w : Word) : Word :=
  boolWord
    (isPair2 w &&
     !(isValidIntWord (fst w)).isEmpty &&
     !(isValidNatWord (sndWord w)).isEmpty &&
     !(sndWord w == [false]) &&
     (natGcdWord (intAbsNatWord (fst w)) (sndWord w) == [true]))

theorem isValidRatWord_eq_true_iff (w : Word) :
    (!(isValidRatWord w).isEmpty) = true ↔ (decodeRat w).isSome := by
  unfold isValidRatWord decodeRat
  rw [not_isEmpty_boolWord]
  constructor
  · intro hw
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hw
    rcases hw with ⟨⟨⟨⟨hp, hvi⟩, hvn⟩, hnz⟩, hgcd⟩
    rw [isPair2_iff] at hp
    obtain ⟨a, b, rfl⟩ := hp
    simp only [fst_pair, sndWord_pair] at hvi hvn hnz hgcd
    obtain ⟨n, hn⟩ := Option.isSome_iff_exists.mp ((isValidIntWord_eq_true_iff _).mp (by rw [hvi]; rfl))
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp ((isValidNatWord_eq_true_iff _).mp (by rw [hvn]; rfl))
    have ha_eq := (decodeInt_eq_some_iff a n).mp hn
    have hb_eq := (decodeNat_eq_some_iff b d).mp hd
    rw [ha_eq, hb_eq, intAbsNatWord_encodeInt, natGcdWord_encodeNat] at hgcd
    have hd_pos : 0 < d := by
      by_contra hd0
      have : d = 0 := by omega
      subst this; exact hnz hb_eq
    have hcop : Nat.Coprime n.natAbs d := by
      have : encodeNat (Nat.gcd n.natAbs d) = encodeNat 1 := hgcd
      exact encodeNat_injective this
    rw [unpair_pair]
    dsimp only
    rw [hn, hd]
    dsimp only
    rw [dif_pos ⟨hd_pos, hcop⟩]
    rfl
  · intro hs
    cases hu : unpair w with
    | none => simp [hu] at hs
    | some p =>
      rcases p with ⟨wn, wd⟩
      simp only [hu] at hs
      cases hdn : decodeInt wn with
      | none => simp [hdn] at hs
      | some n =>
        cases hdd : decodeNat wd with
        | none => simp [hdn, hdd] at hs
        | some d =>
          simp only [hdn, hdd] at hs
          split at hs
          · rename_i hcond
            have hw_eq : w = pair wn wd := pair_of_unpair hu
            have hwn_eq := (decodeInt_eq_some_iff wn n).mp hdn
            have hwd_eq := (decodeNat_eq_some_iff wd d).mp hdd
            rw [hw_eq, hwn_eq, hwd_eq]
            have hp : isPair2 (pair (encodeInt n) (encodeNat d)) = true :=
              (isPair2_iff _).mpr ⟨_, _, rfl⟩
            have hvi : (!(isValidIntWord (encodeInt n)).isEmpty) = true :=
              (isValidIntWord_eq_true_iff _).mpr (by simp)
            have hvn : (!(isValidNatWord (encodeNat d)).isEmpty) = true :=
              (isValidNatWord_eq_true_iff _).mpr (by simp)
            have hnz : (encodeNat d == [false]) = false := by
              rw [beq_eq_false_iff_ne]
              intro h
              have : d = 0 := encodeNat_injective h
              omega
            have hgcd : (natGcdWord (intAbsNatWord (encodeInt n)) (encodeNat d) == [true]) = true := by
              rw [intAbsNatWord_encodeInt, natGcdWord_encodeNat]
              have hc : Nat.gcd n.natAbs d = 1 := hcond.2
              rw [hc]; rfl
            simp [fst_pair, sndWord_pair, hp, hvi, hvn, hnz, hgcd]
          · simp at hs

theorem polyTime_isValidRat (kit : PolyTimeKit) {f : Word → Word} (hf : TMPolyTime f) :
    TMPolyTime (fun x => isValidRatWord (f x)) := by
  have h1 := polyTime_isPair kit hf
  have h2 := polyTime_isValidInt kit (kit.comp kit.fst hf)
  have h3 := polyTime_isValidNat kit (kit.comp kit.snd hf)
  have h4 := polyTime_not kit (kit.wordEq (kit.comp kit.snd hf) (kit.const [false]))
  have h5 := kit.wordEq
    (polyTime_natGcd kit (polyTime_intAbsNat kit (kit.comp kit.fst hf)) (kit.comp kit.snd hf))
    (kit.const [true])
  refine tmpoly_congr (fun x => ?_)
    (polyTime_and kit (polyTime_and kit (polyTime_and kit (polyTime_and kit h1 h2) h3) h4) h5)
  unfold isValidRatWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  cases isPair2 (f x) <;> cases (isValidIntWord (fst (f x))).isEmpty <;>
    cases (isValidNatWord (sndWord (f x))).isEmpty <;> cases (sndWord (f x) == [false]) <;>
    cases (natGcdWord (intAbsNatWord (fst (f x))) (sndWord (f x)) == [true]) <;> rfl

def ratMakeWord (wn wd : Word) : Word :=
  let g := natGcdWord (intAbsNatWord wn) wd
  let qabs := fst (natDivModWord (intAbsNatWord wn) g)
  let qden := fst (natDivModWord wd g)
  let qnum := intFromSignAbs (headBit wn) qabs
  pair qnum qden

def ratReduceWord (w : Word) : Word :=
  ratMakeWord (fst w) (sndWord w)

theorem ratMakeWord_spec (num : ℤ) (den : ℕ) (hd : 0 < den) :
    ratMakeWord (encodeInt num) (encodeNat den) = encodeRat ((num : ℚ) / (den : ℚ)) := by
  unfold ratMakeWord
  dsimp only
  rw [intAbsNatWord_encodeInt, natGcdWord_encodeNat, natDivModWord_encodeNat,
    natDivModWord_encodeNat, fst_pair, fst_pair]
  have hsign : headBit (encodeInt num) = decide (num < 0) := rfl
  rw [hsign, intFromSignAbs_encodeNat]
  set g := Nat.gcd num.natAbs den
  set n' := num.natAbs / g
  set d' := den / g
  set snum : ℤ := if num < 0 then -(n' : ℤ) else (n' : ℤ)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hg_dvd_n : g ∣ num.natAbs := Nat.gcd_dvd_left _ _
  have hg_dvd_d : g ∣ den := Nat.gcd_dvd_right _ _
  have hn_mul : n' * g = num.natAbs := Nat.div_mul_cancel hg_dvd_n
  have hd_mul : d' * g = den := Nat.div_mul_cancel hg_dvd_d
  have hd'_pos : 0 < d' := by
    by_contra hd0
    have hz : d' = 0 := Nat.eq_zero_of_not_pos hd0
    rw [hz, zero_mul] at hd_mul
    omega
  have hcop : Nat.Coprime n' d' := Nat.coprime_div_gcd_div_gcd hg_pos
  have hsnum_mul : snum * (g : ℤ) = num := by
    dsimp only [snum]
    by_cases hneg : num < 0
    · simp only [hneg, ↓reduceIte]
      have : -(num.natAbs : ℤ) = num := by omega
      have hmul_z : (n' : ℤ) * (g : ℤ) = (num.natAbs : ℤ) := by exact_mod_cast hn_mul
      linarith
    · simp only [hneg, ↓reduceIte]
      have : (num.natAbs : ℤ) = num := by omega
      have hmul_z : (n' : ℤ) * (g : ℤ) = (num.natAbs : ℤ) := by exact_mod_cast hn_mul
      linarith
  set q : ℚ := (num : ℚ) / (den : ℚ)
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (snum : ℚ) / (d' : ℚ) := by
    rw [Rat.num_div_den]
    dsimp only [q]
    have hg_q : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
    have hnum_q : (num : ℚ) = (snum : ℚ) * (g : ℚ) := by exact_mod_cast hsnum_mul.symm
    have hden_q : (den : ℚ) = (d' : ℚ) * (g : ℚ) := by exact_mod_cast hd_mul.symm
    rw [hnum_q, hden_q, mul_div_mul_right _ _ hg_q]
  have hq_den_q : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hd'_q : (d' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd'_pos.ne'
  have hcross_q : (q.num : ℚ) * (d' : ℚ) = (snum : ℚ) * (q.den : ℚ) := by
    field_simp [hq_den_q, hd'_q] at hq_eq
    linarith
  have hcross_z : q.num * (d' : ℤ) = snum * (q.den : ℤ) := by exact_mod_cast hcross_q
  have hsnum_abs : snum.natAbs = n' := by
    dsimp only [snum]
    split <;> simp
  have hcross_nat : q.num.natAbs * d' = n' * q.den := by
    have := congrArg Int.natAbs hcross_z
    simpa [Int.natAbs_mul, hsnum_abs] using this
  have hdvd1 : q.den ∣ d' := q.reduced.symm.dvd_of_dvd_mul_left ⟨n', by nlinarith⟩
  have hdvd2 : d' ∣ q.den := hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by nlinarith⟩
  have hden_eq : q.den = d' := Nat.dvd_antisymm hdvd1 hdvd2
  have hnum_eq : q.num = snum := by
    rw [hden_eq] at hcross_z
    exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr hd'_pos.ne') hcross_z
  have hdec : (if decide (num < 0) = true then -(n' : ℤ) else (n' : ℤ)) = snum := by
    dsimp only [snum]; by_cases h : num < 0 <;> simp [h]
  unfold encodeRat
  rw [hnum_eq, hden_eq, hdec]

theorem ratReduceWord_spec (num : ℤ) (den : ℕ) (hd : 0 < den) :
    ratReduceWord (pair (encodeInt num) (encodeNat den)) = encodeRat ((num : ℚ) / (den : ℚ)) := by
  unfold ratReduceWord
  rw [fst_pair, sndWord_pair]
  exact ratMakeWord_spec num den hd

def ratNegWord (w : Word) : Word :=
  pair (intNegWord (fst w)) (sndWord w)

def ratAddWord (w1 w2 : Word) : Word :=
  let n1 := fst w1; let d1 := sndWord w1
  let n2 := fst w2; let d2 := sndWord w2
  ratMakeWord
    (intAddWord (intMulWord n1 (intOfNatWord d2)) (intMulWord n2 (intOfNatWord d1)))
    (natMulWord d1 d2)

def ratSubWord (w1 w2 : Word) : Word :=
  ratAddWord w1 (ratNegWord w2)

def ratMulWord (w1 w2 : Word) : Word :=
  ratMakeWord (intMulWord (fst w1) (fst w2)) (natMulWord (sndWord w1) (sndWord w2))

def ratInvWord (w : Word) : Word :=
  if fst w == [false, false] then encodeRat 0
  else pair (intFromSignAbs (headBit (fst w)) (sndWord w)) (intAbsNatWord (fst w))

def ratDivWord (w1 w2 : Word) : Word :=
  ratMulWord w1 (ratInvWord w2)

def ratEqWord (w1 w2 : Word) : Word :=
  boolWord (w1 == w2)

def ratLtWord (w1 w2 : Word) : Word :=
  intLtWord
    (intMulWord (fst w1) (intOfNatWord (sndWord w2)))
    (intMulWord (fst w2) (intOfNatWord (sndWord w1)))

def ratLeWord (w1 w2 : Word) : Word :=
  boolWord (ratLtWord w2 w1).isEmpty

theorem ratNegWord_encodeRat (q : ℚ) :
    ratNegWord (encodeRat q) = encodeRat (-q) := by
  unfold ratNegWord encodeRat
  rw [fst_pair, sndWord_pair, intNegWord_encodeInt]
  have hnum : (-q).num = -q.num := Rat.neg_num q
  have hden : (-q).den = q.den := Rat.neg_den q
  rw [hnum, hden]

theorem ratAddWord_encodeRat (p q : ℚ) :
    ratAddWord (encodeRat p) (encodeRat q) = encodeRat (p + q) := by
  unfold ratAddWord encodeRat
  simp only [fst_pair, sndWord_pair, intOfNatWord_encodeNat, intMulWord_encodeInt,
    intAddWord_encodeInt, natMulWord_encodeNat]
  have hd : 0 < p.den * q.den := Nat.mul_pos p.den_pos q.den_pos
  rw [ratMakeWord_spec _ _ hd]
  congr 1
  have hp_den : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_nz
  have hq_den : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  calc ((p.num * (q.den : ℤ) + q.num * (p.den : ℤ) : ℤ) : ℚ) / ((p.den * q.den : ℕ) : ℚ)
      = ((p.num : ℚ) * (q.den : ℚ) + (q.num : ℚ) * (p.den : ℚ)) / ((p.den : ℚ) * (q.den : ℚ)) := by
        push_cast; ring
    _ = (p.num : ℚ) / (p.den : ℚ) + (q.num : ℚ) / (q.den : ℚ) := by
        field_simp [hp_den, hq_den]
    _ = p + q := by rw [Rat.num_div_den, Rat.num_div_den]

theorem ratSubWord_encodeRat (p q : ℚ) :
    ratSubWord (encodeRat p) (encodeRat q) = encodeRat (p - q) := by
  unfold ratSubWord
  rw [ratNegWord_encodeRat, ratAddWord_encodeRat, sub_eq_add_neg]

theorem ratMulWord_encodeRat (p q : ℚ) :
    ratMulWord (encodeRat p) (encodeRat q) = encodeRat (p * q) := by
  unfold ratMulWord encodeRat
  simp only [fst_pair, sndWord_pair, intMulWord_encodeInt, natMulWord_encodeNat]
  have hd : 0 < p.den * q.den := Nat.mul_pos p.den_pos q.den_pos
  rw [ratMakeWord_spec _ _ hd]
  congr 1
  calc ((p.num * q.num : ℤ) : ℚ) / ((p.den * q.den : ℕ) : ℚ)
      = ((p.num : ℚ) / (p.den : ℚ)) * ((q.num : ℚ) / (q.den : ℚ)) := by
        push_cast; ring
    _ = p * q := by rw [Rat.num_div_den, Rat.num_div_den]

theorem ratInvWord_encodeRat (q : ℚ) :
    ratInvWord (encodeRat q) = encodeRat q⁻¹ := by
  unfold ratInvWord encodeRat
  rw [fst_pair, sndWord_pair]
  by_cases hq : q = 0
  · subst hq
    have h0 : (0 : ℚ)⁻¹ = 0 := inv_zero
    rw [h0]
    rfl
  · have hnum0 : q.num ≠ 0 := Rat.num_ne_zero.mpr hq
    have hne : (encodeInt q.num == [false, false]) = false := by
      rw [beq_eq_false_iff_ne]
      intro h; exact hnum0 (encodeInt_injective h)
    rw [if_neg (by simp [hne]), intAbsNatWord_encodeInt]
    have hs : headBit (encodeInt q.num) = decide (q.num < 0) := rfl
    rw [hs, intFromSignAbs_encodeNat]
    set snum : ℤ := if q.num < 0 then -(q.den : ℤ) else (q.den : ℤ)
    have hsnum_abs : snum.natAbs = q.den := by dsimp only [snum]; split <;> simp
    have hna_pos : 0 < q.num.natAbs := Int.natAbs_pos.mpr hnum0
    have hqi : q⁻¹ = (snum : ℚ) / (q.num.natAbs : ℚ) := by
      have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
      have hnum_q : (q.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hnum0
      have hna_q : ((q.num.natAbs : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hna_pos.ne'
      conv_lhs => rw [hq_eq, inv_div]
      rw [div_eq_div_iff hnum_q hna_q]
      have hid_z : (q.den : ℤ) * (q.num.natAbs : ℤ) = snum * q.num := by
        dsimp only [snum]
        by_cases hneg : q.num < 0
        · have hna_z : (q.num.natAbs : ℤ) = -q.num := by omega
          rw [if_pos hneg, hna_z]; ring
        · have hna_z : (q.num.natAbs : ℤ) = q.num := by omega
          rw [if_neg hneg, hna_z]
      have hid_q : (((q.den : ℤ) * (q.num.natAbs : ℤ) : ℤ) : ℚ) = ((snum * q.num : ℤ) : ℚ) :=
        congrArg Int.cast hid_z
      rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_mul] at hid_q
      exact hid_q
    have hcross_q : (q⁻¹.num : ℚ) / (q⁻¹.den : ℚ) = (snum : ℚ) / (q.num.natAbs : ℚ) := by
      rw [Rat.num_div_den, hqi]
    have hq1 : (q⁻¹.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q⁻¹.den_nz
    have hq2 : (q.num.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hna_pos.ne'
    have hcross_q' : (q⁻¹.num : ℚ) * (q.num.natAbs : ℚ) = (snum : ℚ) * (q⁻¹.den : ℚ) :=
      (div_eq_div_iff hq1 hq2).mp hcross_q
    have hcross : q⁻¹.num * (q.num.natAbs : ℤ) = snum * (q⁻¹.den : ℤ) := by
      have hcast : ((q⁻¹.num * (q.num.natAbs : ℤ) : ℤ) : ℚ) = ((snum * (q⁻¹.den : ℤ) : ℤ) : ℚ) := by
        rw [Int.cast_mul, Int.cast_natCast, Int.cast_mul, Int.cast_natCast]
        exact hcross_q'
      exact Int.cast_injective hcast
    have hcross_n : q⁻¹.num.natAbs * q.num.natAbs = q.den * q⁻¹.den := by
      have := congrArg Int.natAbs hcross
      simp only [Int.natAbs_mul, Int.natAbs_natCast, hsnum_abs] at this
      exact this
    have hcop_symm : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
    have hd1 : q⁻¹.den ∣ q.num.natAbs :=
      q⁻¹.reduced.symm.dvd_of_dvd_mul_left ⟨q.den, by nlinarith⟩
    have hd2 : q.num.natAbs ∣ q⁻¹.den :=
      hcop_symm.symm.dvd_of_dvd_mul_left ⟨q⁻¹.num.natAbs, by nlinarith⟩
    have hqi_den : q⁻¹.den = q.num.natAbs := Nat.dvd_antisymm hd1 hd2
    have hqi_num : q⁻¹.num = snum := by
      rw [hqi_den] at hcross
      exact mul_right_cancel₀ (Int.natCast_ne_zero.mpr hna_pos.ne') hcross
    have hdecide : (if decide (q.num < 0) = true then -(q.den : ℤ) else (q.den : ℤ)) = snum := by
      dsimp only [snum]; by_cases h : q.num < 0 <;> simp [h]
    rw [hqi_num, hqi_den, hdecide]

theorem ratDivWord_encodeRat (p q : ℚ) :
    ratDivWord (encodeRat p) (encodeRat q) = encodeRat (p / q) := by
  unfold ratDivWord
  rw [ratInvWord_encodeRat, ratMulWord_encodeRat, div_eq_mul_inv]

theorem ratEqWord_encodeRat (p q : ℚ) :
    ratEqWord (encodeRat p) (encodeRat q) = boolWord (decide (p = q)) := by
  unfold ratEqWord
  by_cases h : p = q
  · subst h; simp
  · have hne : encodeRat p ≠ encodeRat q := fun heq => h (encodeRat_injective heq)
    simp only [h, decide_false, beq_eq_false_iff_ne.mpr hne, Bool.false_eq_true, ↓reduceIte,
      boolWord_false]

theorem ratLtWord_encodeRat (p q : ℚ) :
    ratLtWord (encodeRat p) (encodeRat q) = boolWord (decide (p < q)) := by
  unfold ratLtWord encodeRat
  simp only [fst_pair, sndWord_pair, intOfNatWord_encodeNat, intMulWord_encodeInt, intLtWord_encodeInt]
  have hp_den : (0 : ℚ) < p.den := Nat.cast_pos.mpr p.den_pos
  have hq_den : (0 : ℚ) < q.den := Nat.cast_pos.mpr q.den_pos
  have hiff : (p.num * (q.den : ℤ) < q.num * (p.den : ℤ)) ↔ p < q := by
    have hq1 : p = (p.num : ℚ) / (p.den : ℚ) := (Rat.num_div_den p).symm
    have hq2 : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
    conv_rhs => rw [hq1, hq2]
    rw [div_lt_div_iff₀ hp_den hq_den]
    exact_mod_cast Iff.rfl
  simp [hiff]

theorem ratLeWord_encodeRat (p q : ℚ) :
    ratLeWord (encodeRat p) (encodeRat q) = boolWord (decide (p ≤ q)) := by
  unfold ratLeWord
  rw [ratLtWord_encodeRat]
  by_cases h : p ≤ q
  · have hnot : ¬ q < p := by linarith
    simp [h, hnot]
  · have hlt : q < p := by linarith
    simp [h, hlt]

theorem polyTime_ratMake (kit : PolyTimeKit) {fn fd : Word → Word}
    (hn : TMPolyTime fn) (hd : TMPolyTime fd) :
    TMPolyTime (fun x => ratMakeWord (fn x) (fd x)) := by
  have habs := polyTime_intAbsNat kit hn
  have hg := polyTime_natGcd kit habs hd
  have hqabs := kit.comp kit.fst (polyTime_natDivMod kit habs hg)
  have hqden := kit.comp kit.fst (polyTime_natDivMod kit hd hg)
  have hqnum := polyTime_intFromSignAbs kit (polyTime_headBitWord kit hn) hqabs
  refine tmpoly_congr (fun x => ?_) (kit.pair_fun hqnum hqden)
  simp only [not_isEmpty_boolWord]
  rfl

theorem polyTime_ratReduce (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) :
    TMPolyTime (fun x => ratReduceWord (fw x)) :=
  polyTime_ratMake kit (kit.comp kit.fst hw) (kit.comp kit.snd hw)

theorem polyTime_ratNeg (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) :
    TMPolyTime (fun x => ratNegWord (fw x)) :=
  kit.pair_fun (polyTime_intNeg kit (kit.comp kit.fst hw)) (kit.comp kit.snd hw)

theorem polyTime_ratAdd (kit : PolyTimeKit) {f1 f2 : Word → Word}
    (h1 : TMPolyTime f1) (h2 : TMPolyTime f2) :
    TMPolyTime (fun x => ratAddWord (f1 x) (f2 x)) :=
  polyTime_ratMake kit
    (polyTime_intAdd kit
      (polyTime_intMul kit (kit.comp kit.fst h1) (polyTime_intOfNat kit (kit.comp kit.snd h2)))
      (polyTime_intMul kit (kit.comp kit.fst h2) (polyTime_intOfNat kit (kit.comp kit.snd h1))))
    (polyTime_natMul kit (kit.comp kit.snd h1) (kit.comp kit.snd h2))

theorem polyTime_ratSub (kit : PolyTimeKit) {f1 f2 : Word → Word}
    (h1 : TMPolyTime f1) (h2 : TMPolyTime f2) :
    TMPolyTime (fun x => ratSubWord (f1 x) (f2 x)) :=
  polyTime_ratAdd kit h1 (polyTime_ratNeg kit h2)

theorem polyTime_ratMul (kit : PolyTimeKit) {f1 f2 : Word → Word}
    (h1 : TMPolyTime f1) (h2 : TMPolyTime f2) :
    TMPolyTime (fun x => ratMulWord (f1 x) (f2 x)) :=
  polyTime_ratMake kit
    (polyTime_intMul kit (kit.comp kit.fst h1) (kit.comp kit.fst h2))
    (polyTime_natMul kit (kit.comp kit.snd h1) (kit.comp kit.snd h2))

theorem polyTime_ratInv (kit : PolyTimeKit) {fw : Word → Word} (hw : TMPolyTime fw) :
    TMPolyTime (fun x => ratInvWord (fw x)) := by
  have hn := kit.comp kit.fst hw
  have hd := kit.comp kit.snd hw
  have hzero := kit.wordEq hn (kit.const [false, false])
  have hnz := kit.pair_fun
    (polyTime_intFromSignAbs kit (polyTime_headBitWord kit hn) hd)
    (polyTime_intAbsNat kit hn)
  refine tmpoly_congr (fun x => ?_) (kit.ite hzero (kit.const (encodeRat 0)) hnz)
  unfold ratInvWord
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]

theorem polyTime_ratDiv (kit : PolyTimeKit) {f1 f2 : Word → Word}
    (h1 : TMPolyTime f1) (h2 : TMPolyTime f2) :
    TMPolyTime (fun x => ratDivWord (f1 x) (f2 x)) :=
  polyTime_ratMul kit h1 (polyTime_ratInv kit h2)

theorem polyTime_ratEq (kit : PolyTimeKit) {f1 f2 : Word → Word}
    (h1 : TMPolyTime f1) (h2 : TMPolyTime f2) :
    TMPolyTime (fun x => ratEqWord (f1 x) (f2 x)) :=
  kit.wordEq h1 h2

theorem polyTime_ratLt (kit : PolyTimeKit) {f1 f2 : Word → Word}
    (h1 : TMPolyTime f1) (h2 : TMPolyTime f2) :
    TMPolyTime (fun x => ratLtWord (f1 x) (f2 x)) :=
  polyTime_intLt kit
    (polyTime_intMul kit (kit.comp kit.fst h1) (polyTime_intOfNat kit (kit.comp kit.snd h2)))
    (polyTime_intMul kit (kit.comp kit.fst h2) (polyTime_intOfNat kit (kit.comp kit.snd h1)))

theorem polyTime_ratLe (kit : PolyTimeKit) {f1 f2 : Word → Word}
    (h1 : TMPolyTime f1) (h2 : TMPolyTime f2) :
    TMPolyTime (fun x => ratLeWord (f1 x) (f2 x)) :=
  polyTime_not kit (polyTime_ratLt kit h2 h1)

/-! ## 3. Polynomial-Time Rational Linear Algebra & Edmonds's RREF Subdeterminant Bound -/

/-! ### `encodeFinVec` / `encodeFinMatrix` bridging lemmas & validity checks -/

theorem encodeList_eq_encodeList_id {α : Type} (enc : α → Word) (xs : List α) :
    encodeList enc xs = encodeList id (xs.map enc) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [encodeList, ih]

theorem encodeFinVec_eq_encodeList_id {α : Type} (enc : α → Word) {n : ℕ} (v : Fin n → α) :
    encodeFinVec enc v = encodeList id (List.ofFn (fun i : Fin n => enc (v i))) := by
  unfold encodeFinVec
  rw [encodeList_eq_encodeList_id, List.map_ofFn]
  rfl

theorem encodeFinMatrix_eq_encodeList_id {α : Type} (enc : α → Word) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) α) :
    encodeFinMatrix enc M =
      encodeList id (List.ofFn (fun i : Fin m => encodeList id (List.ofFn (fun j : Fin n => enc (M i j))))) := by
  unfold encodeFinMatrix
  rw [encodeList_eq_encodeList_id, List.map_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp only [List.getElem_ofFn, Function.comp_apply]
    rw [encodeList_eq_encodeList_id, List.map_ofFn]
    rfl

theorem length_encodeList_id_mem_le {e : Word} {xs : List Word} (he : e ∈ xs) :
    e.length ≤ (encodeList id xs).length := by
  induction xs with
  | nil => cases he
  | cons y ys ih =>
    simp only [List.mem_cons] at he
    simp only [encodeList_cons, id_eq, length_pair]
    rcases he with rfl | hmem
    · omega
    · have := ih hmem; omega

theorem length_encodeList_id_le_count {xs : List Word} :
    xs.length ≤ (encodeList id xs).length := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    simp only [List.length_cons, encodeList_cons, id_eq, length_pair]
    omega

theorem isValidRatVec_iff (n : ℕ) (w : Word) :
    ((!(isValidListWord isValidRatWord w).isEmpty) && (listLengthUnaryWord w == unary n)) = true ↔
      ∃ v : Fin n → ℚ, w = encodeFinVec encodeRat v := by
  constructor
  · intro h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hval, hlen⟩
    obtain ⟨ws, hw, hmem⟩ := (isValidListWord_eq_true_iff isValidRatWord w).mp hval
    rw [hw, listLengthUnaryWord_encodeList] at hlen
    have hws_len : ws.length = n := by
      have := congrArg List.length hlen
      simpa [length_unary] using this
    have hex : ∀ i : Fin n, ∃ q : ℚ, ws[i.val]'(by omega) = encodeRat q := by
      intro i
      have hmi : (!(isValidRatWord (ws[i.val]'(by omega))).isEmpty) = true :=
        hmem _ (List.getElem_mem (by omega))
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((isValidRatWord_eq_true_iff _).mp hmi)
      exact ⟨q, (decodeRat_eq_some_iff _ q).mp hq⟩
    choose v hv using hex
    refine ⟨v, ?_⟩
    rw [hw, encodeFinVec_eq_encodeList_id]
    congr 1
    apply List.ext_getElem
    · simp [hws_len]
    · intro i hi1 hi2
      simp only [List.getElem_ofFn]
      exact hv ⟨i, by omega⟩
  · rintro ⟨v, rfl⟩
    rw [encodeFinVec_eq_encodeList_id]
    have hval : (!(isValidListWord isValidRatWord
        (encodeList id (List.ofFn (fun i : Fin n => encodeRat (v i))))).isEmpty) = true := by
      rw [isValidListWord_eq_true_iff]
      refine ⟨_, rfl, ?_⟩
      intro e he
      rw [List.mem_ofFn] at he
      obtain ⟨i, rfl⟩ := he
      exact (isValidRatWord_eq_true_iff _).mpr (by simp)
    have hlen : listLengthUnaryWord (encodeList id (List.ofFn (fun i : Fin n => encodeRat (v i)))) = unary n := by
      rw [listLengthUnaryWord_encodeList, List.length_ofFn]
    simp [hval, hlen]

theorem polyTime_ofFnUnaryWith2 (kit : PolyTimeKit) {f nFn argFn : Word → Word}
    (hf : TMPolyTime f) (hn : TMPolyTime nFn) (harg : TMPolyTime argFn) :
    TMPolyTime (fun x => ofFnUnaryWithWord f (nFn x) (argFn x)) := by
  let f' : Word → Word := fun q => f (pair (sndWord (fst q)) (sndWord q))
  have hf' : TMPolyTime f' := kit.comp hf (kit.pair_fun (kit.comp kit.snd kit.fst) kit.snd)
  have h1 := polyTime_ofFnUnaryWith kit hf' kit.fst
  have hcomp := kit.comp h1 (kit.pair_fun hn harg)
  have hrel : ∀ (a b : Word) (t : ℕ) (s : Word),
      ((ofFnUnaryWithStep f' (pair a b))^[t]) s = ((ofFnUnaryWithStep f b)^[t]) s := by
    intro a b t
    induction t with
    | zero => intro s; rfl
    | succ t ih =>
      intro s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      unfold ofFnUnaryWithStep
      dsimp only [f']
      rw [fst_pair, sndWord_pair]
      split
      · rfl
      · rw [sndWord_pair]
  refine tmpoly_congr (fun x => ?_) hcomp
  unfold ofFnUnaryWithWord
  rw [fst_pair, hrel]

def isValidRatMatrixWord (wm wn wM : Word) : Word :=
  let okU := !(isValidUnaryWord wm).isEmpty && !(isValidUnaryWord wn).isEmpty
  let okList := !(isValidListWord (isValidListWord isValidRatWord) wM).isEmpty
  let okRows := listLengthUnaryWord wM == wm
  let rowChecks := ofFnUnaryWithWord
    (fun p => boolWord (listLengthUnaryWord (listGetWord (sndWord p) (fst (fst p))) == sndWord (fst p)))
    wm (pair wM wn)
  let allTrue := ofFnUnaryWord (fun _ => [true]) wm
  boolWord (okU && okList && okRows && (rowChecks == allTrue))

theorem isValidRatMatrixWord_iff (m n : ℕ) (wM : Word) :
    (!(isValidRatMatrixWord (unary m) (unary n) wM).isEmpty) = true ↔
      ∃ M : Matrix (Fin m) (Fin n) ℚ, wM = encodeFinMatrix encodeRat M := by
  unfold isValidRatMatrixWord
  rw [not_isEmpty_boolWord]
  have hu1 : (!(isValidUnaryWord (unary m)).isEmpty) = true := (isValidUnaryWord_eq_true_iff _).mpr (by simp)
  have hu2 : (!(isValidUnaryWord (unary n)).isEmpty) = true := (isValidUnaryWord_eq_true_iff _).mpr (by simp)
  constructor
  · intro h
    simp only [hu1, hu2, Bool.and_self, Bool.true_and, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨okL, okR⟩, hchk⟩
    obtain ⟨rows, hrows, hmem_rows⟩ := (isValidListWord_eq_true_iff (isValidListWord isValidRatWord) wM).mp okL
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
    have hcell : ∀ (i : Fin m) (j : Fin n), ∃ q : ℚ,
        ∃ row_ws : List Word, ∃ hlen : row_ws.length = n,
          (rows[i.val]'(by omega)) = encodeList id row_ws ∧
          (row_ws[j.val]'(hlen ▸ j.isLt)) = encodeRat q := by
      intro i j
      have hri := hmem_rows _ (List.getElem_mem (show i.val < rows.length by omega))
      obtain ⟨rws, hrws, hrws_mem⟩ := (isValidListWord_eq_true_iff isValidRatWord _).mp hri
      have hlen_r := hall_len i
      rw [hrws, listLengthUnaryWord_encodeList] at hlen_r
      have hrws_len : rws.length = n := by
        have := congrArg List.length hlen_r
        simpa [length_unary] using this
      have hmj : (!(isValidRatWord (rws[j.val]'(by omega))).isEmpty) = true :=
        hrws_mem _ (List.getElem_mem (by omega))
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp ((isValidRatWord_eq_true_iff _).mp hmj)
      exact ⟨q, rws, hrws_len, hrws, (decodeRat_eq_some_iff _ q).mp hq⟩
    let M : Matrix (Fin m) (Fin n) ℚ := Matrix.of fun i j => Classical.choose (hcell i j)
    refine ⟨M, ?_⟩
    rw [hrows, encodeFinMatrix_eq_encodeList_id]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp [hrows_len]
    · intro i hi1 hi2
      have hi_m : i < m := by simpa [List.length_ofFn] using hi2
      simp only [List.getElem_ofFn]
      have hri := hmem_rows _ (List.getElem_mem (show i < rows.length by omega))
      obtain ⟨rws, hrws, _⟩ := (isValidListWord_eq_true_iff isValidRatWord _).mp hri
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
        rcases hspec with ⟨rws', _, hrws', hq'⟩
        have heq_rws : encodeList id rws' = encodeList id rws := hrws'.symm.trans hrws
        have hdec_eq := congrArg (decodeList (some : Word → Option Word)) heq_rws
        rw [hid1, hid1] at hdec_eq
        injection hdec_eq with hdec_eq
        subst hdec_eq
        exact hq'
  · rintro ⟨M, rfl⟩
    rw [encodeFinMatrix_eq_encodeList_id]
    have hmem : ∀ row ∈ List.ofFn (fun i : Fin m =>
        encodeList id (List.ofFn (fun j : Fin n => encodeRat (M i j)))),
        (!(isValidListWord isValidRatWord row).isEmpty) = true := by
      intro row hrow
      rw [List.mem_ofFn] at hrow
      obtain ⟨i, rfl⟩ := hrow
      rw [isValidListWord_eq_true_iff]
      refine ⟨_, rfl, ?_⟩
      intro e he
      rw [List.mem_ofFn] at he
      obtain ⟨j, rfl⟩ := he
      exact (isValidRatWord_eq_true_iff _).mpr (by simp)
    have okL : (!(isValidListWord (isValidListWord isValidRatWord)
        (encodeList id (List.ofFn (fun i : Fin m =>
          encodeList id (List.ofFn (fun j : Fin n => encodeRat (M i j))))))).isEmpty) = true :=
      (isValidListWord_eq_true_iff _ _).mpr ⟨_, rfl, hmem⟩
    have okR : listLengthUnaryWord (encodeList id (List.ofFn (fun i : Fin m =>
        encodeList id (List.ofFn (fun j : Fin n => encodeRat (M i j)))))) = unary m := by
      rw [listLengthUnaryWord_encodeList, List.length_ofFn]
    have hchk : ofFnUnaryWithWord
        (fun p => boolWord (listLengthUnaryWord (listGetWord (sndWord p) (fst (fst p))) == sndWord (fst p)))
        (unary m) (pair (encodeList id (List.ofFn (fun i : Fin m =>
          encodeList id (List.ofFn (fun j : Fin n => encodeRat (M i j)))))) (unary n)) =
        ofFnUnaryWord (fun _ => [true]) (unary m) := by
      rw [ofFnUnaryWithWord_eq, ofFnUnaryWord_eq]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, fst_pair, sndWord_pair]
        have hi_m : i < m := by simpa [List.length_map, List.length_finRange] using hi1
        rw [listGetWord_encodeList i (List.ofFn (fun i : Fin m =>
          encodeList id (List.ofFn (fun j : Fin n => encodeRat (M i j))))) (by simp; exact hi_m)]
        simp only [List.getElem_ofFn, listLengthUnaryWord_encodeList, List.length_ofFn, beq_self_eq_true,
          boolWord_true]
    simp [hu1, hu2, okL, okR, hchk]

theorem polyTime_isValidRatMatrix (kit : PolyTimeKit) {fm fn fM : Word → Word}
    (hm : TMPolyTime fm) (hn : TMPolyTime fn) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => isValidRatMatrixWord (fm x) (fn x) (fM x)) := by
  have hu1 := polyTime_isValidUnary kit hm
  have hu2 := polyTime_isValidUnary kit hn
  have hrat := polyTime_isValidRat kit kit.id
  have hrow := polyTime_isValidList kit hrat kit.id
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
  unfold isValidRatMatrixWord
  dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
  set b1 := (isValidUnaryWord (fm x)).isEmpty
  set b2 := (isValidUnaryWord (fn x)).isEmpty
  set b3 := (isValidListWord (isValidListWord isValidRatWord) (fM x)).isEmpty
  set b4 := (listLengthUnaryWord (fM x) == fm x)
  set b5 := (ofFnUnaryWithWord
    (fun p => boolWord (listLengthUnaryWord (listGetWord (sndWord p) (fst (fst p))) == sndWord (fst p)))
    (fm x) (pair (fM x) (fn x)) == ofFnUnaryWord (fun _ => [true]) (fm x))
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

/-! ### Rational Dot Product, Matrix-Vector Product, Transpose, Matrix Product -/

private theorem length_encodeRat_sum_aux (B : ℕ) (ps : List (ℚ × ℚ))
    (hps : ∀ p ∈ ps, (encodeRat p.1).length ≤ B ∧ (encodeRat p.2).length ≤ B) :
    ∃ (z : ℤ) (d : ℕ), 0 < d ∧
      (ps.map (fun p => p.1 * p.2)).sum = (z : ℚ) / (d : ℚ) ∧
      z.natAbs ≤ ps.length * 2 ^ (2 * ps.length * B) ∧
      d ≤ 2 ^ (2 * ps.length * B) := by
  induction ps with
  | nil =>
    exact ⟨0, 1, Nat.one_pos, by simp, by simp, by simp⟩
  | cons p ps ih =>
    have hp := hps p (List.mem_cons_self)
    obtain ⟨z', d', hd'_pos, hsum', hz', hd'⟩ := ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))
    have h1 := rat_parts_lt_two_pow_encodeRat p.1
    have h2 := rat_parts_lt_two_pow_encodeRat p.2
    have h1n : p.1.num.natAbs ≤ 2 ^ B := h1.1.le.trans (Nat.pow_le_pow_right (by decide) hp.1)
    have h1d : p.1.den ≤ 2 ^ B := h1.2.le.trans (Nat.pow_le_pow_right (by decide) hp.1)
    have h2n : p.2.num.natAbs ≤ 2 ^ B := h2.1.le.trans (Nat.pow_le_pow_right (by decide) hp.2)
    have h2d : p.2.den ≤ 2 ^ B := h2.2.le.trans (Nat.pow_le_pow_right (by decide) hp.2)
    set pd := p.1.den * p.2.den
    set pn : ℤ := p.1.num * p.2.num
    have hpd_pos : 0 < pd := Nat.mul_pos p.1.den_pos p.2.den_pos
    have hpd_le : pd ≤ 2 ^ (2 * B) := by
      calc p.1.den * p.2.den ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul h1d h2d
        _ = 2 ^ (2 * B) := by rw [← pow_add, show B + B = 2 * B by ring]
    have hpn_le : pn.natAbs ≤ 2 ^ (2 * B) := by
      rw [Int.natAbs_mul]
      calc p.1.num.natAbs * p.2.num.natAbs ≤ 2 ^ B * 2 ^ B := Nat.mul_le_mul h1n h2n
        _ = 2 ^ (2 * B) := by rw [← pow_add, show B + B = 2 * B by ring]
    refine ⟨pn * (d' : ℤ) + z' * (pd : ℤ), pd * d', Nat.mul_pos hpd_pos hd'_pos, ?_, ?_, ?_⟩
    · simp only [List.map_cons, List.sum_cons, hsum']
      have hp12 : p.1 * p.2 = (pn : ℚ) / (pd : ℚ) := by
        dsimp only [pn, pd]
        conv_lhs => rw [← Rat.num_div_den p.1, ← Rat.num_div_den p.2]
        push_cast; ring
      rw [hp12]
      have hpd_q : (pd : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hpd_pos.ne'
      have hd'_q : (d' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd'_pos.ne'
      field_simp [hpd_q, hd'_q]
      push_cast; ring
    · simp only [List.length_cons]
      have hpow : 2 ^ (2 * B) * 2 ^ (2 * ps.length * B) = 2 ^ (2 * (ps.length + 1) * B) := by
        rw [← pow_add, show 2 * B + 2 * ps.length * B = 2 * (ps.length + 1) * B by ring]
      calc (pn * (d' : ℤ) + z' * (pd : ℤ)).natAbs
          ≤ (pn * (d' : ℤ)).natAbs + (z' * (pd : ℤ)).natAbs := Int.natAbs_add_le _ _
        _ = pn.natAbs * d' + z'.natAbs * pd := by simp [Int.natAbs_mul]
        _ ≤ 2 ^ (2 * B) * 2 ^ (2 * ps.length * B) +
              (ps.length * 2 ^ (2 * ps.length * B)) * 2 ^ (2 * B) := by
            gcongr
        _ = (ps.length + 1) * (2 ^ (2 * B) * 2 ^ (2 * ps.length * B)) := by ring
        _ = (ps.length + 1) * 2 ^ (2 * (ps.length + 1) * B) := by rw [hpow]
    · simp only [List.length_cons]
      calc pd * d' ≤ 2 ^ (2 * B) * 2 ^ (2 * ps.length * B) := Nat.mul_le_mul hpd_le hd'
        _ = 2 ^ (2 * (ps.length + 1) * B) := by
            rw [← pow_add, show 2 * B + 2 * ps.length * B = 2 * (ps.length + 1) * B by ring]

theorem length_encodeRat_sum_le (B : ℕ) (ps : List (ℚ × ℚ))
    (hps : ∀ p ∈ ps, (encodeRat p.1).length ≤ B ∧ (encodeRat p.2).length ≤ B) :
    (encodeRat (ps.foldl (fun acc p => acc + p.1 * p.2) 0)).length ≤
      3 * (ps.length + 2 * ps.length * B) + 7 := by
  have hfold : ∀ (init : ℚ) (qs : List (ℚ × ℚ)),
      qs.foldl (fun acc p => acc + p.1 * p.2) init = init + (qs.map (fun p => p.1 * p.2)).sum := by
    intro init qs
    induction qs generalizing init with
    | nil => simp
    | cons q qs ih => simp [ih, add_assoc]
  rw [hfold, zero_add]
  obtain ⟨z, d, hd_pos, hsum, hz, hd⟩ := length_encodeRat_sum_aux B ps hps
  have hzW : z.natAbs ≤ 2 ^ (ps.length + 2 * ps.length * B) := by
    calc z.natAbs ≤ ps.length * 2 ^ (2 * ps.length * B) := hz
      _ ≤ 2 ^ ps.length * 2 ^ (2 * ps.length * B) :=
          Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := ps.length)).le
      _ = 2 ^ (ps.length + 2 * ps.length * B) := by rw [← pow_add]
  have hdW : (d : ℤ).natAbs ≤ 2 ^ (ps.length + 2 * ps.length * B) := by
    simpa using hd.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact length_encodeRat_le_of_le (Int.natCast_ne_zero.mpr hd_pos.ne') hsum hzW hdW

def isValidRatPairWord (w : Word) : Word :=
  boolWord (isPair2 w && !(isValidRatWord (fst w)).isEmpty && !(isValidRatWord (sndWord w)).isEmpty)

def ratDotWord (vu vv : Word) : Word :=
  if !(isValidListWord isValidRatWord vu).isEmpty &&
     !(isValidListWord isValidRatWord vv).isEmpty &&
     (listLengthUnaryWord vu == listLengthUnaryWord vv) then
    listFoldlGuarded isValidRatPairWord (fun _ => encodeRat 0)
      (fun s => ratAddWord (fst s) (ratMulWord (fst (sndWord s)) (sndWord (sndWord s))))
      (fun w => listZipWord (fst w) (sndWord w)) (pair vu vv)
  else encodeRat 0

theorem ratDotWord_encodeFinVec {n : ℕ} (u v : Fin n → ℚ) :
    ratDotWord (encodeFinVec encodeRat u) (encodeFinVec encodeRat v) =
      encodeRat (∑ i : Fin n, u i * v i) := by
  unfold ratDotWord
  rw [encodeFinVec_eq_encodeList_id, encodeFinVec_eq_encodeList_id]
  have hval_u : (!(isValidListWord isValidRatWord
      (encodeList id (List.ofFn (fun i : Fin n => encodeRat (u i))))).isEmpty) = true := by
    rw [isValidListWord_eq_true_iff]
    refine ⟨_, rfl, fun e he => ?_⟩
    rw [List.mem_ofFn] at he; obtain ⟨i, rfl⟩ := he
    exact (isValidRatWord_eq_true_iff _).mpr (by simp)
  have hval_v : (!(isValidListWord isValidRatWord
      (encodeList id (List.ofFn (fun i : Fin n => encodeRat (v i))))).isEmpty) = true := by
    rw [isValidListWord_eq_true_iff]
    refine ⟨_, rfl, fun e he => ?_⟩
    rw [List.mem_ofFn] at he; obtain ⟨i, rfl⟩ := he
    exact (isValidRatWord_eq_true_iff _).mpr (by simp)
  have hlen : listLengthUnaryWord (encodeList id (List.ofFn (fun i : Fin n => encodeRat (u i)))) =
      listLengthUnaryWord (encodeList id (List.ofFn (fun i : Fin n => encodeRat (v i)))) := by
    simp [listLengthUnaryWord_encodeList]
  rw [if_pos (by simp [hval_u, hval_v, hlen])]
  have hzip : (fun w => listZipWord (fst w) (sndWord w))
      (pair (encodeList id (List.ofFn (fun i : Fin n => encodeRat (u i))))
        (encodeList id (List.ofFn (fun i : Fin n => encodeRat (v i))))) =
      encodeList id (List.ofFn (fun i : Fin n => pair (encodeRat (u i)) (encodeRat (v i)))) := by
    dsimp only
    rw [fst_pair, sndWord_pair, listZipWord_encodeList]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp [List.getElem_zipWith]
  have hmem : ∀ e ∈ List.ofFn (fun i : Fin n => pair (encodeRat (u i)) (encodeRat (v i))),
      (!(isValidRatPairWord e).isEmpty) = true := by
    intro e he
    rw [List.mem_ofFn] at he
    obtain ⟨i, rfl⟩ := he
    unfold isValidRatPairWord
    rw [not_isEmpty_boolWord, fst_pair, sndWord_pair]
    simp [(isPair2_iff _).mpr ⟨_, _, rfl⟩,
      (isValidRatWord_eq_true_iff (encodeRat (u i))).mpr (by simp),
      (isValidRatWord_eq_true_iff (encodeRat (v i))).mpr (by simp)]
  rw [listFoldlGuarded_encodeList isValidRatPairWord (fun _ => encodeRat 0)
    (fun s => ratAddWord (fst s) (ratMulWord (fst (sndWord s)) (sndWord (sndWord s))))
    (fun w => listZipWord (fst w) (sndWord w)) _ _ hzip hmem]
  have hfold_gen : ∀ (k : ℕ) (ps : List (ℚ × ℚ)) (init : ℚ),
      (ps.map (fun p => pair (encodeRat p.1) (encodeRat p.2))).foldl
        (fun a e => ratAddWord a (ratMulWord (fst e) (sndWord e))) (encodeRat init) =
      encodeRat (ps.foldl (fun acc p => acc + p.1 * p.2) init) := by
    intro _ ps
    induction ps with
    | nil => intro init; rfl
    | cons p ps ih =>
      intro init
      simp only [List.map_cons, List.foldl_cons, fst_pair, sndWord_pair,
        ratMulWord_encodeRat, ratAddWord_encodeRat]
      exact ih (init + p.1 * p.2)
  have hmap_ofFn : List.ofFn (fun i : Fin n => pair (encodeRat (u i)) (encodeRat (v i))) =
      (List.ofFn (fun i : Fin n => (u i, v i))).map (fun p => pair (encodeRat p.1) (encodeRat p.2)) := by
    rw [List.map_ofFn]; rfl
  simp only [fst_pair, sndWord_pair]
  rw [hmap_ofFn, hfold_gen n _ 0]
  congr 1
  have hsum_fold : ∀ (init : ℚ) (qs : List (ℚ × ℚ)),
      qs.foldl (fun acc p => acc + p.1 * p.2) init = init + (qs.map (fun p => p.1 * p.2)).sum := by
    intro init qs
    induction qs generalizing init with
    | nil => simp
    | cons q qs ih => simp [ih, add_assoc]
  rw [hsum_fold, zero_add, List.map_ofFn]
  simp [Fin.sum_univ_def, List.sum_ofFn]

theorem polyTime_ratDot (kit : PolyTimeKit) {fu fv : Word → Word}
    (hu : TMPolyTime fu) (hv : TMPolyTime fv) :
    TMPolyTime (fun x => ratDotWord (fu x) (fv x)) := by
  have hvalidRat := polyTime_isValidRat kit kit.id
  have hvalidPair : TMPolyTime isValidRatPairWord := by
    have hp := polyTime_isPair kit kit.id
    have h1 := polyTime_isValidRat kit kit.fst
    have h2 := polyTime_isValidRat kit kit.snd
    refine tmpoly_congr (fun w => ?_) (polyTime_and kit (polyTime_and kit hp h1) h2)
    unfold isValidRatPairWord
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
    cases isPair2 w <;> cases (isValidRatWord (fst w)).isEmpty <;>
      cases (isValidRatWord (sndWord w)).isEmpty <;> rfl
  have hstepAcc : TMPolyTime (fun s =>
      ratAddWord (fst s) (ratMulWord (fst (sndWord s)) (sndWord (sndWord s)))) :=
    polyTime_ratAdd kit kit.fst
      (polyTime_ratMul kit (kit.comp kit.fst kit.snd) (kit.comp kit.snd kit.snd))
  have hzip : TMPolyTime (fun w => listZipWord (fst w) (sndWord w)) :=
    polyTime_listZip kit kit.fst kit.snd
  obtain ⟨cz, kz, hbz⟩ := tmpoly_length_bound hzip
  let foldFn : Word → Word := listFoldlGuarded isValidRatPairWord (fun _ => encodeRat 0)
    (fun s => ratAddWord (fst s) (ratMulWord (fst (sndWord s)) (sndWord (sndWord s))))
    (fun w => listZipWord (fst w) (sndWord w))
  have hfold : TMPolyTime foldFn := by
    refine polyTime_listFoldlGuarded kit hvalidPair (kit.const (encodeRat 0)) hstepAcc hzip
      (polyBound_addConst (polyBound_constMul 3
        (polyBound_add (polyBound_power cz kz)
          (polyBound_constMul 2 (polyBound_mul (polyBound_power cz kz) (polyBound_power cz kz))))) 7) ?_
    intro x xs hxs hmem k hk
    have hpair_mem : ∀ e ∈ xs, ∃ q1 q2 : ℚ, e = pair (encodeRat q1) (encodeRat q2) ∧
        (encodeRat q1).length ≤ _root_.Complexity.powerBound cz kz x.length ∧
        (encodeRat q2).length ≤ _root_.Complexity.powerBound cz kz x.length := by
      intro e he
      have hv := hmem e he
      unfold isValidRatPairWord at hv
      rw [not_isEmpty_boolWord] at hv
      simp only [Bool.and_eq_true] at hv
      rcases hv with ⟨⟨hp, h1⟩, h2⟩
      obtain ⟨a, b, rfl⟩ := (isPair2_iff e).mp hp
      simp only [fst_pair, sndWord_pair] at h1 h2
      obtain ⟨q1, hq1⟩ := Option.isSome_iff_exists.mp ((isValidRatWord_eq_true_iff _).mp h1)
      obtain ⟨q2, hq2⟩ := Option.isSome_iff_exists.mp ((isValidRatWord_eq_true_iff _).mp h2)
      have ha_eq := (decodeRat_eq_some_iff a q1).mp hq1
      have hb_eq := (decodeRat_eq_some_iff b q2).mp hq2
      have hlen_e : (pair a b).length ≤ (encodeList id xs).length := length_encodeList_id_mem_le he
      rw [← hxs] at hlen_e
      have hlen_z := hbz x
      rw [length_pair] at hlen_e
      refine ⟨q1, q2, by rw [ha_eq, hb_eq], ?_, ?_⟩
      · rw [← ha_eq]; omega
      · rw [← hb_eq]; omega
    have hex : ∀ i : Fin (xs.take k).length, ∃ q1 q2 : ℚ,
        (xs.take k)[i.val] = pair (encodeRat q1) (encodeRat q2) ∧
        (encodeRat q1).length ≤ _root_.Complexity.powerBound cz kz x.length ∧
        (encodeRat q2).length ≤ _root_.Complexity.powerBound cz kz x.length := by
      intro i
      exact hpair_mem _ (List.take_subset k xs (List.getElem_mem i.isLt))
    choose q1 q2 hq_spec using hex
    let ps : List (ℚ × ℚ) := List.ofFn (fun i : Fin (xs.take k).length => (q1 i, q2 i))
    have hxs_eq : xs.take k = ps.map (fun p => pair (encodeRat p.1) (encodeRat p.2)) := by
      dsimp only [ps]
      rw [List.map_ofFn]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.getElem_ofFn, Function.comp_def]
        exact (hq_spec ⟨i, by simpa using hi1⟩).1
    have hfold_gen : ∀ (qs : List (ℚ × ℚ)) (init : ℚ),
        (qs.map (fun p => pair (encodeRat p.1) (encodeRat p.2))).foldl
          (fun a e => ratAddWord a (ratMulWord (fst e) (sndWord e))) (encodeRat init) =
        encodeRat (qs.foldl (fun acc p => acc + p.1 * p.2) init) := by
      intro qs
      induction qs with
      | nil => intro init; rfl
      | cons q qs ih =>
        intro init
        simp only [List.map_cons, List.foldl_cons, fst_pair, sndWord_pair,
          ratMulWord_encodeRat, ratAddWord_encodeRat]
        exact ih (init + q.1 * q.2)
    simp only [fst_pair, sndWord_pair]
    rw [hxs_eq, hfold_gen ps 0]
    have hps_b : ∀ p ∈ ps, (encodeRat p.1).length ≤ _root_.Complexity.powerBound cz kz x.length ∧
        (encodeRat p.2).length ≤ _root_.Complexity.powerBound cz kz x.length := by
      intro p hp
      dsimp only [ps] at hp
      rw [List.mem_ofFn] at hp
      obtain ⟨i, rfl⟩ := hp
      exact ⟨(hq_spec i).2.1, (hq_spec i).2.2⟩
    have hlen_sum := length_encodeRat_sum_le (_root_.Complexity.powerBound cz kz x.length) ps hps_b
    have hps_len : ps.length ≤ _root_.Complexity.powerBound cz kz x.length := by
      have h1 : ps.length = (xs.take k).length := by simp [ps]
      have h2 : (xs.take k).length ≤ xs.length := (List.length_take_le k xs).trans hk
      have h3 : xs.length ≤ (encodeList id xs).length := length_encodeList_id_le_count
      rw [← hxs] at h3
      exact (h1.trans_le h2).trans (h3.trans (hbz x))
    refine hlen_sum.trans ?_
    have hmul : ps.length * _root_.Complexity.powerBound cz kz x.length ≤
        _root_.Complexity.powerBound cz kz x.length * _root_.Complexity.powerBound cz kz x.length :=
      Nat.mul_le_mul_right _ hps_len
    rw [mul_assoc]
    omega
  have hcond : TMPolyTime (fun x =>
      if !(isValidListWord isValidRatWord (fu x)).isEmpty &&
         !(isValidListWord isValidRatWord (fv x)).isEmpty &&
         (listLengthUnaryWord (fu x) == listLengthUnaryWord (fv x))
      then [true] else []) := by
    have h1 := polyTime_isValidList kit hvalidRat hu
    have h2 := polyTime_isValidList kit hvalidRat hv
    have h3 := kit.wordEq (polyTime_listLengthUnary kit hu) (polyTime_listLengthUnary kit hv)
    refine tmpoly_congr (fun x => ?_) (polyTime_and kit (polyTime_and kit h1 h2) h3)
    cases (isValidListWord isValidRatWord (fu x)).isEmpty <;>
      cases (isValidListWord isValidRatWord (fv x)).isEmpty <;>
      cases (listLengthUnaryWord (fu x) == listLengthUnaryWord (fv x)) <;> rfl
  refine tmpoly_congr (fun x => ?_)
    (kit.ite hcond (kit.comp hfold (kit.pair_fun hu hv)) (kit.const (encodeRat 0)))
  unfold ratDotWord
  simp only [not_isEmpty_ite_bool]
  cases (isValidListWord isValidRatWord (fu x)).isEmpty <;>
    cases (isValidListWord isValidRatWord (fv x)).isEmpty <;>
    cases (listLengthUnaryWord (fu x) == listLengthUnaryWord (fv x)) <;> rfl

def ratMatVecWord (wM wv : Word) : Word :=
  ofFnUnaryWithWord (fun p => ratDotWord (listGetWord (sndWord p) (fst (fst p))) (sndWord (fst p)))
    (listLengthUnaryWord wM) (pair wM wv)

theorem ratMatVecWord_encode {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (v : Fin n → ℚ) :
    ratMatVecWord (encodeFinMatrix encodeRat M) (encodeFinVec encodeRat v) =
      encodeFinVec encodeRat (Matrix.mulVec M v) := by
  unfold ratMatVecWord
  rw [encodeFinMatrix_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_ofFn,
    ofFnUnaryWithWord_eq]
  rw [encodeFinVec_eq_encodeList_id encodeRat (Matrix.mulVec M v)]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi_m : i < m := by simpa [List.length_ofFn] using hi2
    simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn,
      fst_pair, sndWord_pair]
    rw [listGetWord_encodeList i _ (by simp [List.length_ofFn]; exact hi_m)]
    simp only [List.getElem_ofFn]
    have hrow : encodeList id (List.ofFn (fun j : Fin n => encodeRat (M ⟨i, hi_m⟩ j))) =
        encodeFinVec encodeRat (M ⟨i, hi_m⟩) :=
      (encodeFinVec_eq_encodeList_id encodeRat _).symm
    rw [hrow, ratDotWord_encodeFinVec]
    rfl

theorem polyTime_ratMatVec (kit : PolyTimeKit) {fM fv : Word → Word}
    (hM : TMPolyTime fM) (hv : TMPolyTime fv) :
    TMPolyTime (fun x => ratMatVecWord (fM x) (fv x)) := by
  have hcell : TMPolyTime (fun p =>
      ratDotWord (listGetWord (sndWord p) (fst (fst p))) (sndWord (fst p))) :=
    polyTime_ratDot kit
      (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst))
      (kit.comp kit.snd kit.fst)
  have hfn := polyTime_ofFnUnaryWith kit hcell (polyTime_listLengthUnary kit kit.fst)
  refine tmpoly_congr (fun x => ?_) (kit.comp hfn (kit.pair_fun hM hv))
  unfold ratMatVecWord
  rw [fst_pair]

def matTransposeWord (wn wM : Word) : Word :=
  ofFnUnaryWithWord
    (fun p => ofFnUnaryWithWord
      (fun q => listGetWord (sndWord (fst q)) (listGetWord (sndWord q) (fst (fst q))))
      (listLengthUnaryWord (fst p)) p)
    wn wM

theorem matTransposeWord_encode {α : Type} (enc : α → Word) {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) α) :
    matTransposeWord (unary n) (encodeFinMatrix enc M) = encodeFinMatrix enc (Matrix.transpose M) := by
  unfold matTransposeWord
  rw [encodeFinMatrix_eq_encodeList_id, ofFnUnaryWithWord_eq]
  rw [encodeFinMatrix_eq_encodeList_id]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    have hj_n : j < n := by simpa [List.length_ofFn] using hj2
    simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn,
      fst_pair, sndWord_pair, listLengthUnaryWord_encodeList, List.length_ofFn, ofFnUnaryWithWord_eq]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      have hi_m : i < m := by simpa [List.length_ofFn] using hi2
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn,
        fst_pair, sndWord_pair]
      rw [listGetWord_encodeList i _ (by simp [List.length_ofFn]; exact hi_m)]
      simp only [List.getElem_ofFn]
      rw [listGetWord_encodeList j _ (by simp [List.length_ofFn]; exact hj_n)]
      simp only [List.getElem_ofFn, Matrix.transpose_apply]

theorem polyTime_matTranspose (kit : PolyTimeKit) {fn fM : Word → Word}
    (hn : TMPolyTime fn) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => matTransposeWord (fn x) (fM x)) := by
  have hinnerCell : TMPolyTime (fun q =>
      listGetWord (sndWord (fst q)) (listGetWord (sndWord q) (fst (fst q)))) :=
    polyTime_listGet kit (kit.comp kit.snd kit.fst)
      (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst))
  have hrow := polyTime_ofFnUnaryWith kit hinnerCell (polyTime_listLengthUnary kit kit.fst)
  exact polyTime_ofFnUnaryWith2 kit hrow hn hM

def ratMatMulWord (wn wA wB : Word) : Word :=
  let wBT := matTransposeWord wn wB
  ofFnUnaryWithWord
    (fun p => ofFnUnaryWithWord
      (fun q => ratDotWord
        (listGetWord (sndWord (fst q)) (fst (fst (fst q))))
        (listGetWord (sndWord q) (sndWord (fst (fst q)))))
      (listLengthUnaryWord (sndWord (fst p))) p)
    (listLengthUnaryWord wA) (pair wA wBT)

theorem ratMatMulWord_encode {m k n : ℕ}
    (A : Matrix (Fin m) (Fin k) ℚ) (B : Matrix (Fin k) (Fin n) ℚ) :
    ratMatMulWord (unary n) (encodeFinMatrix encodeRat A) (encodeFinMatrix encodeRat B) =
      encodeFinMatrix encodeRat (A * B) := by
  unfold ratMatMulWord
  rw [matTransposeWord_encode, encodeFinMatrix_eq_encodeList_id,
    encodeFinMatrix_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_ofFn,
    ofFnUnaryWithWord_eq]
  rw [encodeFinMatrix_eq_encodeList_id]
  apply congrArg (encodeList id)
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    have hi_m : i < m := by simpa [List.length_ofFn] using hi2
    simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn,
      fst_pair, sndWord_pair, listLengthUnaryWord_encodeList, List.length_ofFn, ofFnUnaryWithWord_eq]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro j hj1 hj2
      have hj_n : j < n := by simpa [List.length_ofFn] using hj2
      simp only [List.getElem_map, List.getElem_finRange, Fin.coe_cast, List.getElem_ofFn,
        fst_pair, sndWord_pair]
      rw [listGetWord_encodeList i _ (by simp [List.length_ofFn]; exact hi_m)]
      rw [listGetWord_encodeList j _ (by simp [List.length_ofFn]; exact hj_n)]
      simp only [List.getElem_ofFn, Matrix.transpose_apply]
      have hrowA : encodeList id (List.ofFn (fun t : Fin k => encodeRat (A ⟨i, hi_m⟩ t))) =
          encodeFinVec encodeRat (A ⟨i, hi_m⟩) :=
        (encodeFinVec_eq_encodeList_id encodeRat _).symm
      have hcolB : encodeList id (List.ofFn (fun t : Fin k => encodeRat (B t ⟨j, hj_n⟩))) =
          encodeFinVec encodeRat (fun t => B t ⟨j, hj_n⟩) :=
        (encodeFinVec_eq_encodeList_id encodeRat _).symm
      rw [hrowA, hcolB, ratDotWord_encodeFinVec]
      simp [Matrix.mul_apply]

theorem polyTime_ratMatMul (kit : PolyTimeKit) {fn fA fB : Word → Word}
    (hn : TMPolyTime fn) (hA : TMPolyTime fA) (hB : TMPolyTime fB) :
    TMPolyTime (fun x => ratMatMulWord (fn x) (fA x) (fB x)) := by
  have hBT := polyTime_matTranspose kit hn hB
  have hcell : TMPolyTime (fun q =>
      ratDotWord
        (listGetWord (sndWord (fst q)) (fst (fst (fst q))))
        (listGetWord (sndWord q) (sndWord (fst (fst q))))) :=
    polyTime_ratDot kit
      (polyTime_listGet kit (kit.comp kit.snd kit.fst)
        (kit.comp kit.fst (kit.comp kit.fst kit.fst)))
      (polyTime_listGet kit kit.snd (kit.comp kit.snd (kit.comp kit.fst kit.fst)))
  have hrow := polyTime_ofFnUnaryWith kit hcell (polyTime_listLengthUnary kit (kit.comp kit.snd kit.fst))
  exact polyTime_ofFnUnaryWith2 kit hrow (polyTime_listLengthUnary kit hA) (kit.pair_fun hA hBT)

/-! ### Pure Mathematical RREF, Correctness (`det`, `rank`, `solveLinear`), and Edmonds's Subdeterminant Bound -/

structure RREFState (m ncols : ℕ) where
  curRow : ℕ
  curRow_le : curRow ≤ m
  pivCols : List (Fin ncols)
  pivLen : pivCols.length = curRow
  detAcc : ℚ
  mat : Matrix (Fin m) (Fin ncols) ℚ

def rrefInitMath {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ) : RREFState m ncols :=
  ⟨0, Nat.zero_le m, [], rfl, 1, A⟩

noncomputable def findPivotFin {m ncols : ℕ} (curRow : ℕ) (M : Matrix (Fin m) (Fin ncols) ℚ)
    (c : Fin ncols) : Option (Fin m) :=
  (List.finRange m).find? (fun p : Fin m => decide (curRow ≤ p.val) && decide (M p c ≠ 0))

private theorem findPivotFin_eq_some {m ncols : ℕ} {curRow : ℕ}
    {M : Matrix (Fin m) (Fin ncols) ℚ} {c : Fin ncols} {p : Fin m}
    (h : findPivotFin curRow M c = some p) :
    curRow ≤ p.val ∧ M p c ≠ 0 := by
  unfold findPivotFin at h
  have hpred := List.find?_some h
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hpred

private theorem findPivotFin_eq_none {m ncols : ℕ} {curRow : ℕ}
    {M : Matrix (Fin m) (Fin ncols) ℚ} {c : Fin ncols}
    (h : findPivotFin curRow M c = none) :
    ∀ i : Fin m, curRow ≤ i.val → M i c = 0 := by
  intro i hi
  unfold findPivotFin at h
  have hnone := List.find?_eq_none.mp h i (List.mem_finRange i)
  by_contra hnz
  simp [hi, hnz] at hnone

noncomputable def rrefStepMath {m ncols : ℕ} (st : RREFState m ncols) (c : Fin ncols) :
    RREFState m ncols :=
  match hfind : findPivotFin st.curRow st.mat c with
  | none => st
  | some p =>
    let hp := findPivotFin_eq_some hfind
    let r : Fin m := ⟨st.curRow, Nat.lt_of_le_of_lt hp.1 p.isLt⟩
    let mat1 := st.mat.submatrix (Equiv.swap r p) id
    let det1 := if r = p then st.detAcc else -st.detAcc
    let piv := mat1 r c
    let det2 := det1 * piv
    let row_r : Fin ncols → ℚ := fun j => mat1 r j / piv
    let mat2 : Matrix (Fin m) (Fin ncols) ℚ :=
      Matrix.of fun i j => if i = r then row_r j else mat1 i j - mat1 i c * row_r j
    ⟨st.curRow + 1, Nat.lt_of_le_of_lt hp.1 p.isLt, st.pivCols ++ [c],
      by simp [st.pivLen], det2, mat2⟩

noncomputable def rrefRunMath {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ) (limit : ℕ) :
    RREFState m ncols :=
  (List.finRange (min limit ncols)).foldl
    (fun st c => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (Nat.min_le_right _ _)⟩)
    (rrefInitMath A)

def RREFInv {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ) (c : ℕ)
    (st : RREFState m ncols) : Prop :=
  ∃ (σ : Equiv.Perm (Fin m)) (E : Matrix (Fin m) (Fin m) ℚ)
    (C : Matrix (Fin st.curRow) (Fin st.curRow) ℚ),
    E.det ≠ 0 ∧
    E * A = st.mat ∧
    st.detAcc * E.det = 1 ∧
    (let I : Fin st.curRow → Fin m := fun s => σ ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩
     let J : Fin st.curRow → Fin ncols := fun s => st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)
     (∀ s : Fin st.curRow, (J s).val < c) ∧
     (∀ s t : Fin st.curRow, st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ (J t) = if s = t then 1 else 0) ∧
     (∀ (i : Fin m) (t : Fin st.curRow), st.curRow ≤ i.val → st.mat i (J t) = 0) ∧
     (∀ (i : Fin m) (j : Fin ncols), st.curRow ≤ i.val → j.val < c → st.mat i j = 0) ∧
     (∀ (s : Fin st.curRow) (j : Fin ncols),
       st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ j = ∑ u : Fin st.curRow, C s u * A (I u) j) ∧
     (∀ (i : Fin m) (j : Fin ncols), st.curRow ≤ i.val →
       st.mat i j = A (σ i) j - ∑ s : Fin st.curRow, A (σ i) (J s) *
         st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ j) ∧
     (st.detAcc = (A.submatrix I J).det ∨ st.detAcc = -(A.submatrix I J).det))

theorem rrefInitMath_inv {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ) :
    RREFInv A 0 (rrefInitMath A) := by
  refine ⟨1, 1, 0, by simp, by simp [rrefInitMath], by simp [rrefInitMath], ?_⟩
  refine ⟨fun s => Fin.elim0 s, fun s => Fin.elim0 s, fun _ t => Fin.elim0 t,
    fun _ j _ hj => by omega, fun s => Fin.elim0 s, ?_, ?_⟩
  · intro i j _
    simp [rrefInitMath]
  · left
    simp [rrefInitMath]

private theorem det_transvection_col {m : ℕ} (r : Fin m) (v : Fin m → ℚ) :
    (Matrix.of (fun i k : Fin m =>
      (if i = k then (1 : ℚ) else 0) - if i ≠ r ∧ k = r then v i else 0)).det = 1 := by
  set T : Matrix (Fin m) (Fin m) ℚ :=
    Matrix.of fun i k => (if i = k then (1 : ℚ) else 0) - if i ≠ r ∧ k = r then v i else 0
  rw [Matrix.det_apply']
  have hsingle : ∀ τ : Equiv.Perm (Fin m), τ ≠ 1 →
      (Equiv.Perm.sign τ : ℚ) * (∏ i : Fin m, T (τ i) i) = 0 := by
    intro τ hne
    suffices hprod : (∏ i : Fin m, T (τ i) i) = 0 by simp [hprod]
    have hnot : ∃ i0 : Fin m, τ i0 ≠ i0 := by
      by_contra hall
      push Not at hall
      exact hne (Equiv.ext hall)
    by_cases hfix : τ r = r
    · obtain ⟨i0, hi0⟩ := hnot
      have hi0_ner : i0 ≠ r := fun h => by subst h; exact hi0 hfix
      apply Finset.prod_eq_zero (Finset.mem_univ i0)
      dsimp only [T, Matrix.of_apply]
      rw [if_neg hi0, if_neg (fun h => hi0_ner h.2)]
      simp
    · apply Finset.prod_eq_zero (Finset.mem_univ (τ.symm r))
      dsimp only [T, Matrix.of_apply]
      have hsymm_ne : τ.symm r ≠ r := fun h => hfix (by
        calc τ r = τ (τ.symm r) := congrArg τ h.symm
          _ = r := Equiv.apply_symm_apply τ r)
      have hne2 : ¬ (r ≠ r ∧ τ.symm r = r) := fun h => h.1 rfl
      rw [Equiv.apply_symm_apply, if_neg hsymm_ne.symm, if_neg hne2]
      simp
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin m)) (fun τ _ hne => hsingle τ hne) (by simp)]
  simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
  apply Finset.prod_eq_one
  intro i _
  dsimp only [T, Matrix.of_apply]
  rw [if_pos rfl, if_neg (fun h => h.1 h.2), sub_zero]

private theorem schur_nonpivot_identity {m ncols r : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ)
    (I : Fin r → Fin m) (J : Fin r → Fin ncols) (C : Matrix (Fin r) (Fin r) ℚ)
    (hCB : C * A.submatrix I J = 1) (i_orig : Fin m) (j : Fin ncols)
    (row_vals : Fin r → ℚ)
    (hrow_vals : ∀ s : Fin r, row_vals s = ∑ u : Fin r, C s u * A (I u) j) :
    (A.submatrix I J).det * (A i_orig j - ∑ s : Fin r, A i_orig (J s) * row_vals s) =
      (A.submatrix (Fin.snoc I i_orig) (Fin.snoc J j)).det := by
  let B : Matrix (Fin r) (Fin r) ℚ := A.submatrix I J
  have hdetC : C.det * B.det = 1 := by
    have := congrArg Matrix.det hCB
    simpa [Matrix.det_mul, B] using this
  have hB_nz : B.det ≠ 0 := right_ne_zero_of_mul_eq_one hdetC
  letI : Invertible B.det := invertibleOfNonzero hB_nz
  letI : Invertible B := Matrix.invertibleOfDetInvertible B
  have hinvB : ⅟B = C := by
    calc ⅟B = 1 * ⅟B := (Matrix.one_mul _).symm
      _ = (C * B) * ⅟B := by rw [hCB]
      _ = C * (B * ⅟B) := Matrix.mul_assoc _ _ _
      _ = C * 1 := by rw [mul_invOf_self]
      _ = C := Matrix.mul_one _
  let colB : Matrix (Fin r) (Fin 1) ℚ := Matrix.of fun u _ => A (I u) j
  let rowC : Matrix (Fin 1) (Fin r) ℚ := Matrix.of fun _ s => A i_orig (J s)
  let botD : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => A i_orig j
  have hblock : Matrix.fromBlocks B colB rowC botD =
      (A.submatrix (Fin.snoc I i_orig) (Fin.snoc J j)).reindex
        (finSumFinEquiv (m := r) (n := 1)).symm (finSumFinEquiv (m := r) (n := 1)).symm := by
    have h_inl : ∀ a : Fin r, finSumFinEquiv (m := r) (n := 1) (Sum.inl a) = a.castSucc :=
      fun _ => rfl
    have h_inr : finSumFinEquiv (m := r) (n := 1) (Sum.inr (0 : Fin 1)) = Fin.last r := rfl
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · simp only [Matrix.fromBlocks_apply₁₁, B, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, h_inl, Fin.snoc_castSucc]
    · have hy0 : y = 0 := Fin.eq_zero y
      subst hy0
      simp only [Matrix.fromBlocks_apply₁₂, colB, Matrix.of_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, h_inl, h_inr, Fin.snoc_castSucc, Fin.snoc_last]
    · have hx0 : x = 0 := Fin.eq_zero x
      subst hx0
      simp only [Matrix.fromBlocks_apply₂₁, rowC, Matrix.of_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, h_inl, h_inr, Fin.snoc_castSucc, Fin.snoc_last]
    · have hx0 : x = 0 := Fin.eq_zero x
      have hy0 : y = 0 := Fin.eq_zero y
      subst hx0; subst hy0
      simp only [Matrix.fromBlocks_apply₂₂, botD, Matrix.of_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Equiv.symm_symm, h_inr, Fin.snoc_last]
  have hdet_block : (Matrix.fromBlocks B colB rowC botD).det =
      (A.submatrix (Fin.snoc I i_orig) (Fin.snoc J j)).det := by
    rw [hblock, Matrix.det_reindex_self]
  rw [← hdet_block, Matrix.det_fromBlocks₁₁]
  congr 1
  have h1x1 : ∀ M : Matrix (Fin 1) (Fin 1) ℚ, M.det = M 0 0 := fun M => by
    simp [Matrix.det_fin_one]
  rw [h1x1]
  simp only [Matrix.sub_apply, Matrix.mul_apply, botD, rowC, colB, Matrix.of_apply, hinvB,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [hrow_vals s, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

private theorem rref_pivot_inv_mul {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ)
    {r : ℕ} (hr : r ≤ m) (I : Fin r → Fin m) (J : Fin r → Fin ncols)
    (C : Matrix (Fin r) (Fin r) ℚ) (M : Matrix (Fin m) (Fin ncols) ℚ)
    (hJ_ident : ∀ s t : Fin r, M ⟨s.val, lt_of_lt_of_le s.isLt hr⟩ (J t) = if s = t then 1 else 0)
    (hspan : ∀ (s : Fin r) (j : Fin ncols),
      M ⟨s.val, lt_of_lt_of_le s.isLt hr⟩ j = ∑ u : Fin r, C s u * A (I u) j) :
    C * A.submatrix I J = 1 := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  rw [← hspan s (J t), hJ_ident s t]

private theorem schur_pivot_identity {m ncols r : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ)
    (I : Fin r → Fin m) (J : Fin r → Fin ncols) (C : Matrix (Fin r) (Fin r) ℚ)
    (M : Matrix (Fin r) (Fin ncols) ℚ)
    (hCB : C * A.submatrix I J = 1)
    (hspan : ∀ (s : Fin r) (j : Fin ncols), M s j = ∑ u : Fin r, C s u * A (I u) j)
    (s : Fin r) (j : Fin ncols) :
    (A.submatrix I J).det * M s j = (A.submatrix I (Function.update J s j)).det := by
  let B := A.submatrix I J
  let B' := A.submatrix I (Function.update J s j)
  let U := C * B'
  have hU_entry : ∀ u t : Fin r,
      U u t = if t = s then M u j else if u = t then 1 else 0 := by
    intro u t
    simp only [U, Matrix.mul_apply, B', Matrix.submatrix_apply]
    by_cases hts : t = s
    · subst hts
      simp only [Function.update_self, ↓reduceIte, ← hspan u j]
    · rw [if_neg hts, Function.update_of_ne hts]
      have hcb := congrFun (congrFun hCB u) t
      simpa [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, B] using hcb
  have hU_det : U.det = M s j := by
    rw [Matrix.det_apply']
    have hsingle : ∀ τ : Equiv.Perm (Fin r), τ ≠ 1 →
        (Equiv.Perm.sign τ : ℚ) * (∏ u : Fin r, U (τ u) u) = 0 := by
      intro τ hne
      suffices hprod : (∏ u : Fin r, U (τ u) u) = 0 by simp [hprod]
      by_cases hfix : τ s = s
      · have hnot : ∃ u0 : Fin r, τ u0 ≠ u0 := by
          by_contra hall; push Not at hall; exact hne (Equiv.ext hall)
        obtain ⟨u0, hu0⟩ := hnot
        have hu0_nes : u0 ≠ s := fun h => by subst h; exact hu0 hfix
        apply Finset.prod_eq_zero (Finset.mem_univ u0)
        rw [hU_entry, if_neg hu0_nes, if_neg hu0]
      · apply Finset.prod_eq_zero (Finset.mem_univ (τ.symm s))
        rw [hU_entry, Equiv.apply_symm_apply]
        have hne_s : τ.symm s ≠ s := fun h => hfix (by
          calc τ s = τ (τ.symm s) := congrArg τ h.symm
            _ = s := Equiv.apply_symm_apply τ s)
        rw [if_neg hne_s, if_neg (fun h => hne_s h.symm)]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r)) (fun τ _ hne => hsingle τ hne) (by simp)]
    simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, Equiv.Perm.coe_one, id_eq]
    rw [Finset.prod_eq_single s]
    · rw [hU_entry, if_pos rfl]
    · intro u _ hus; rw [hU_entry, if_neg hus, if_pos rfl]
    · intro hs; exact absurd (Finset.mem_univ s) hs
  have hdet_mul : C.det * B'.det = U.det := (Matrix.det_mul C B').symm
  have hdetCB : C.det * B.det = 1 := by
    have := congrArg Matrix.det hCB
    simpa [Matrix.det_mul, B] using this
  calc B.det * M s j = B.det * (C.det * B'.det) := by rw [← hU_det, ← hdet_mul]
    _ = (C.det * B.det) * B'.det := by ring
    _ = B'.det := by rw [hdetCB, one_mul]

theorem rrefStepMath_preserves_inv {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ)
    {c : Fin ncols} {st : RREFState m ncols} (hinv : RREFInv A c.val st) :
    RREFInv A (c.val + 1) (rrefStepMath st c) := by
  unfold rrefStepMath
  split
  · rename_i hfind
    rcases hinv with ⟨σ, E, C, hE_nz, hEA, hdetE, hJ_lt, hJ_id, hJ_below, hcol_below, hspan, hnonpiv, hdetSub⟩
    refine ⟨σ, E, C, hE_nz, hEA, hdetE, ?_, hJ_id, hJ_below, ?_, hspan, hnonpiv, hdetSub⟩
    · intro s; exact Nat.lt_trans (hJ_lt s) (Nat.lt_succ_self _)
    · intro i j hi hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | hj_eq
      · exact hcol_below i j hi hj_lt
      · have hjc : j = c := Fin.ext hj_eq
        subst hjc
        exact findPivotFin_eq_none hfind i hi
  · rename_i p hfind
    simp only
    rcases hinv with ⟨σ, E, C, hE_nz, hEA, hdetE, hJ_lt, hJ_id, hJ_below, hcol_below, hspan, hnonpiv, hdetSub⟩
    have hp := findPivotFin_eq_some hfind
    let r : Fin m := ⟨st.curRow, Nat.lt_of_le_of_lt hp.1 p.isLt⟩
    let sw : Equiv.Perm (Fin m) := Equiv.swap r p
    let mat1 := st.mat.submatrix sw id
    let det1 := if r = p then st.detAcc else -st.detAcc
    let piv := mat1 r c
    have hpiv_eq : piv = st.mat p c := by simp [piv, mat1, sw]
    have hpiv_nz : piv ≠ 0 := by rw [hpiv_eq]; exact hp.2
    let row_r : Fin ncols → ℚ := fun j => mat1 r j / piv
    let mat2 : Matrix (Fin m) (Fin ncols) ℚ :=
      Matrix.of fun i j => if i = r then row_r j else mat1 i j - mat1 i c * row_r j
    let E_swap : Matrix (Fin m) (Fin m) ℚ := (1 : Matrix (Fin m) (Fin m) ℚ).submatrix sw id
    let E_scale : Matrix (Fin m) (Fin m) ℚ := Matrix.diagonal (Function.update 1 r piv⁻¹)
    let E_trans : Matrix (Fin m) (Fin m) ℚ :=
      Matrix.of fun i k => (if i = k then 1 else 0) - if i ≠ r ∧ k = r then mat1 i c else 0
    let E' := E_trans * E_scale * E_swap * E
    let σ' := σ * sw
    have hE_swap_mul : ∀ M : Matrix (Fin m) (Fin ncols) ℚ, E_swap * M = M.submatrix sw id := by
      intro M; ext i j
      simp only [E_swap, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply, id_eq]
      rw [Finset.sum_eq_single (sw i)]
      · simp
      · intro k _ hkne; simp [hkne.symm]
      · intro h; exact absurd (Finset.mem_univ (sw i)) h
    have hE_scale_mul : ∀ M : Matrix (Fin m) (Fin ncols) ℚ,
        E_scale * M = Matrix.of fun i j => if i = r then M r j / piv else M i j := by
      intro M; ext i j
      simp only [E_scale, Matrix.diagonal_mul, Matrix.of_apply]
      by_cases hir : i = r
      · subst hir; simp [div_eq_mul_inv, mul_comm]
      · simp [hir]
    have hE_trans_mul : ∀ M : Matrix (Fin m) (Fin ncols) ℚ,
        E_trans * M = Matrix.of fun i j => if i = r then M r j else M i j - mat1 i c * M r j := by
      intro M; ext i j
      simp only [E_trans, Matrix.mul_apply, Matrix.of_apply]
      by_cases hir : i = r
      · subst hir
        simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, sub_zero, ite_mul, one_mul,
          zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
      · have hsum1 : (∑ x : Fin m, (if i = x then (1 : ℚ) else 0) * M x j) = M i j := by
          simp
        have hsum2 : (∑ x : Fin m, (if i ≠ r ∧ x = r then mat1 i c else 0) * M x j) =
            mat1 i c * M r j := by
          rw [Finset.sum_eq_single r]
          · simp [hir]
          · intro x _ hxr; simp [hxr]
          · intro hr; exact absurd (Finset.mem_univ r) hr
        simp only [sub_mul, Finset.sum_sub_distrib, hsum1, hsum2, if_neg hir]
    have hEA' : E' * A = mat2 := by
      calc E' * A = E_trans * (E_scale * (E_swap * (E * A))) := by simp [E', Matrix.mul_assoc]
        _ = E_trans * (E_scale * mat1) := by rw [hEA, hE_swap_mul]
        _ = mat2 := by
          rw [hE_scale_mul, hE_trans_mul]
          ext i j
          by_cases hir : i = r
          · subst hir; simp [mat2, row_r]
          · simp [mat2, row_r, hir]
    have hsign_sw : (Equiv.Perm.sign sw : ℚ) = if r = p then 1 else -1 := by
      by_cases hrp : r = p
      · rw [if_pos hrp]; simp [sw, hrp]
      · rw [if_neg hrp]; simp [sw, Equiv.Perm.sign_swap hrp]
    have hE_swap_det : E_swap.det = if r = p then 1 else -1 := by
      rw [← hsign_sw]
      simpa [E_swap] using Matrix.det_permute sw (1 : Matrix (Fin m) (Fin m) ℚ)
    have hE_scale_det : E_scale.det = piv⁻¹ := by
      rw [Matrix.det_diagonal]
      rw [Finset.prod_eq_single r]
      · simp
      · intro k _ hkr; simp [hkr]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    have hE_trans_det : E_trans.det = 1 := det_transvection_col r (fun i => mat1 i c)
    have hE'_det : E'.det = (if r = p then 1 else -1) * piv⁻¹ * E.det := by
      dsimp only [E']
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, hE_trans_det, hE_scale_det, hE_swap_det]
      ring
    have hdetE' : (det1 * piv) * E'.det = 1 := by
      dsimp only [det1]
      rw [hE'_det]
      have hsgn : (if r = p then (1 : ℚ) else -1) * (if r = p then 1 else -1) = 1 := by
        split <;> norm_num
      calc (if r = p then st.detAcc else -st.detAcc) * piv * ((if r = p then 1 else -1) * piv⁻¹ * E.det)
          = ((if r = p then (1 : ℚ) else -1) * (if r = p then 1 else -1)) * (piv * piv⁻¹) *
              (st.detAcc * E.det) := by
            by_cases hrp : r = p <;> simp [hrp] <;> ring
        _ = 1 * 1 * 1 := by rw [hsgn, mul_inv_cancel₀ hpiv_nz, hdetE]
        _ = 1 := by norm_num
    have hE'_nz : E'.det ≠ 0 := right_ne_zero_of_mul_eq_one hdetE'
    let st' := rrefStepMath st c
    have hst'_eq : st' = ⟨st.curRow + 1, Nat.lt_of_le_of_lt hp.1 p.isLt, st.pivCols ++ [c],
        by simp [st.pivLen], det1 * piv, mat2⟩ := by
      dsimp only [st']
      unfold rrefStepMath
      split
      · rename_i h'; rw [hfind] at h'; cases h'
      · rename_i p' h'; rw [hfind] at h'; obtain rfl := Option.some.inj h'; rfl
    let I_old : Fin st.curRow → Fin m := fun s => σ ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩
    let J_old : Fin st.curRow → Fin ncols := fun s => st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)
    let I_new : Fin (st.curRow + 1) → Fin m := fun s =>
      σ' ⟨s.val, lt_of_lt_of_le s.isLt (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩
    let J_new : Fin (st.curRow + 1) → Fin ncols := fun s =>
      (st.pivCols ++ [c])[s.val]'(Nat.lt_of_lt_of_eq s.isLt (by simp [st.pivLen]))
    have hsw_lt : ∀ s : Fin st.curRow, sw ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ =
        ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ := by
      intro s
      have hs_ne_r : (⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ : Fin m) ≠ r := by
        intro h; have := congrArg Fin.val h; dsimp [r] at this; omega
      have hs_ne_p : (⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ : Fin m) ≠ p := by
        intro h; have := congrArg Fin.val h; dsimp only at this; have := s.isLt; have := hp.1; omega
      exact Equiv.swap_apply_of_ne_of_ne hs_ne_r hs_ne_p
    have hI_new_cast : ∀ s : Fin st.curRow, I_new s.castSucc = I_old s := by
      intro s
      dsimp only [I_new, I_old, σ', Equiv.Perm.mul_apply]
      rw [show (⟨s.castSucc.val, lt_of_lt_of_le s.castSucc.isLt (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ : Fin m) =
        ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ from rfl]
      rw [hsw_lt s]
    have hI_new_last : I_new (Fin.last st.curRow) = σ p := by
      dsimp only [I_new, σ', Equiv.Perm.mul_apply]
      have : (⟨(Fin.last st.curRow).val, lt_of_lt_of_le (Fin.last st.curRow).isLt
          (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ : Fin m) = r := rfl
      rw [this, Equiv.swap_apply_left]
    have hJ_new_cast : ∀ s : Fin st.curRow, J_new s.castSucc = J_old s := by
      intro s
      dsimp only [J_new, J_old]
      simp [List.getElem_append_left (Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)]
    have hJ_new_last : J_new (Fin.last st.curRow) = c := by
      dsimp only [J_new]
      simp [List.getElem_append_right, st.pivLen]
    have hmat1_top : ∀ (s : Fin st.curRow) (j : Fin ncols),
        mat1 ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ j =
          st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ j := by
      intro s j
      dsimp only [mat1, Matrix.submatrix_apply, id_eq]
      rw [hsw_lt s]
    have hmat1_r : ∀ j : Fin ncols, mat1 r j = st.mat p j := by
      intro j; simp [mat1, sw]
    have hmat1_ge : ∀ i : Fin m, st.curRow + 1 ≤ i.val →
        ∃ i0 : Fin m, st.curRow ≤ i0.val ∧ (∀ j, mat1 i j = st.mat i0 j) ∧ σ' i = σ i0 := by
      intro i hi
      refine ⟨sw i, ?_, fun _ => rfl, rfl⟩
      have hi_ne_r : i ≠ r := fun h => by subst h; dsimp [r] at hi; omega
      by_cases hip : i = p
      · subst hip; rw [Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hi_ne_r hip]; omega
    have hJ_lt' : ∀ s : Fin (st.curRow + 1), (J_new s).val < c.val + 1 := by
      intro s
      refine Fin.lastCases ?_ ?_ s
      · rw [hJ_new_last]; omega
      · intro s'; rw [hJ_new_cast]; exact Nat.lt_trans (hJ_lt s') (Nat.lt_succ_self _)
    have hmat2_r_c : row_r c = 1 := by
      dsimp only [row_r]
      exact div_self hpiv_nz
    have hmat2_r_old : ∀ t : Fin st.curRow, row_r (J_old t) = 0 := by
      intro t
      dsimp only [row_r]
      rw [hmat1_r, hJ_below p t hp.1, zero_div]
    have hJ_id' : ∀ s t : Fin (st.curRow + 1),
        mat2 ⟨s.val, lt_of_lt_of_le s.isLt (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ (J_new t) =
          if s = t then 1 else 0 := by
      intro s t
      refine Fin.lastCases ?_ ?_ s
      · refine Fin.lastCases ?_ ?_ t
        · rw [hJ_new_last, if_pos rfl]
          have hsr : (⟨(Fin.last st.curRow).val, lt_of_lt_of_le (Fin.last st.curRow).isLt
              (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ : Fin m) = r := Fin.ext rfl
          dsimp only [mat2, Matrix.of_apply]
          rw [if_pos hsr, hmat2_r_c]
        · intro t'
          rw [hJ_new_cast, if_neg (Fin.castSucc_ne_last t').symm]
          have hsr : (⟨(Fin.last st.curRow).val, lt_of_lt_of_le (Fin.last st.curRow).isLt
              (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ : Fin m) = r := Fin.ext rfl
          dsimp only [mat2, Matrix.of_apply]
          rw [if_pos hsr, hmat2_r_old t']
      · intro s'
        refine Fin.lastCases ?_ ?_ t
        · rw [hJ_new_last, if_neg (Fin.castSucc_ne_last s')]
          have hs_ne : (⟨s'.castSucc.val, lt_of_lt_of_le s'.castSucc.isLt
              (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ : Fin m) ≠ r := by
            intro h; have := congrArg Fin.val h; dsimp [r] at this; omega
          dsimp only [mat2, Matrix.of_apply]
          rw [if_neg hs_ne, hmat2_r_c, mul_one, sub_self]
        · intro t'
          rw [hJ_new_cast]
          have hs_ne : (⟨s'.castSucc.val, lt_of_lt_of_le s'.castSucc.isLt
              (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ : Fin m) ≠ r := by
            intro h; have := congrArg Fin.val h; dsimp [r] at this; omega
          have hst : (⟨s'.castSucc.val, lt_of_lt_of_le s'.castSucc.isLt
              (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ : Fin m) =
              ⟨s'.val, lt_of_lt_of_le s'.isLt st.curRow_le⟩ := rfl
          dsimp only [mat2, Matrix.of_apply]
          rw [if_neg hs_ne, hmat2_r_old t', mul_zero, sub_zero, hst, hmat1_top s' (J_old t'), hJ_id s' t']
          by_cases hst' : s' = t'
          · subst hst'; simp
          · simp [hst', Fin.castSucc_inj]
    have hJ_below' : ∀ (i : Fin m) (t : Fin (st.curRow + 1)), st.curRow + 1 ≤ i.val →
        mat2 i (J_new t) = 0 := by
      intro i t hi
      have hir : i ≠ r := fun h => by subst h; dsimp [r] at hi; omega
      obtain ⟨i0, hi0_ge, hi0_mat, _⟩ := hmat1_ge i hi
      refine Fin.lastCases ?_ ?_ t
      · rw [hJ_new_last]
        simp [mat2, hir, hmat2_r_c]
      · intro t'
        rw [hJ_new_cast]
        simp only [mat2, Matrix.of_apply, if_neg hir, hmat2_r_old t', mul_zero, sub_zero]
        rw [hi0_mat]
        exact hJ_below i0 t' hi0_ge
    have hcol_below' : ∀ (i : Fin m) (j : Fin ncols), st.curRow + 1 ≤ i.val →
        j.val < c.val + 1 → mat2 i j = 0 := by
      intro i j hi hj
      have hir : i ≠ r := fun h => by subst h; dsimp [r] at hi; omega
      obtain ⟨i0, hi0_ge, hi0_mat, _⟩ := hmat1_ge i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj_lt | hj_eq
      · have hmat1_r_j : mat1 r j = 0 := by
          rw [hmat1_r]
          exact hcol_below p j hp.1 hj_lt
        have hrow_r_j : row_r j = 0 := by simp [row_r, hmat1_r_j]
        simp only [mat2, Matrix.of_apply, if_neg hir, hrow_r_j, mul_zero, sub_zero]
        rw [hi0_mat]
        exact hcol_below i0 j hi0_ge hj_lt
      · have hjc : j = c := Fin.ext hj_eq
        subst hjc
        simp [mat2, hir, hmat2_r_c]
    let β : Fin st.curRow → ℚ := fun u => ∑ t : Fin st.curRow, A (σ p) (J_old t) * C t u
    let row_r_coeff : Fin (st.curRow + 1) → ℚ :=
      Fin.lastCases piv⁻¹ (fun u => -piv⁻¹ * β u)
    let C' : Matrix (Fin (st.curRow + 1)) (Fin (st.curRow + 1)) ℚ :=
      Matrix.of fun s u =>
        Fin.lastCases (row_r_coeff u)
          (fun s' => Fin.lastCases (-mat1 ⟨s'.val, lt_of_lt_of_le s'.isLt st.curRow_le⟩ c * row_r_coeff u)
            (fun u' => C s' u' - mat1 ⟨s'.val, lt_of_lt_of_le s'.isLt st.curRow_le⟩ c * row_r_coeff u'.castSucc) u) s
    have hrow_r_span : ∀ j : Fin ncols, row_r j = ∑ u : Fin (st.curRow + 1), row_r_coeff u * A (I_new u) j := by
      intro j
      rw [Fin.sum_univ_castSucc]
      dsimp only [row_r_coeff]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc, hI_new_last]
      have h1 : mat1 r j = A (σ p) j - ∑ u : Fin st.curRow, β u * A (I_old u) j := by
        rw [hmat1_r, hnonpiv p j hp.1]
        congr 1
        simp_rw [hspan, Finset.mul_sum, β, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro t _
        ring
      dsimp only [row_r]
      rw [h1, sub_div, sub_eq_add_neg, add_comm]
      congr 1
      · rw [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro u _
        rw [hI_new_cast u]
        ring
      · ring
    have hspan' : ∀ (s : Fin (st.curRow + 1)) (j : Fin ncols),
        mat2 ⟨s.val, lt_of_lt_of_le s.isLt (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ j =
          ∑ u : Fin (st.curRow + 1), C' s u * A (I_new u) j := by
      intro s j
      refine Fin.lastCases ?_ ?_ s
      · have hsr : (⟨(Fin.last st.curRow).val, lt_of_lt_of_le (Fin.last st.curRow).isLt
            (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ : Fin m) = r := Fin.ext rfl
        dsimp only [mat2, Matrix.of_apply]
        rw [if_pos hsr, hrow_r_span j]
        apply Finset.sum_congr rfl
        intro u _
        simp [C']
      · intro s'
        have hs_ne : (⟨s'.castSucc.val, lt_of_lt_of_le s'.castSucc.isLt
            (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ : Fin m) ≠ r := by
          intro h; have := congrArg Fin.val h; dsimp [r] at this; omega
        dsimp only [mat2, Matrix.of_apply]
        rw [if_neg hs_ne]
        have hst : (⟨s'.castSucc.val, lt_of_lt_of_le s'.castSucc.isLt
            (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ : Fin m) =
            ⟨s'.val, lt_of_lt_of_le s'.isLt st.curRow_le⟩ := rfl
        rw [hst, hmat1_top s' j, hspan s' j, hrow_r_span j, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
        have hlast_term : C' s'.castSucc (Fin.last st.curRow) * A (I_new (Fin.last st.curRow)) j =
            -(mat1 ⟨s'.val, lt_of_lt_of_le s'.isLt st.curRow_le⟩ c *
              (row_r_coeff (Fin.last st.curRow) * A (I_new (Fin.last st.curRow)) j)) := by
          dsimp only [C', Matrix.of_apply]
          simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
          ring
        rw [hlast_term]
        have hcast_sum : (∑ u' : Fin st.curRow, C' s'.castSucc u'.castSucc * A (I_new u'.castSucc) j) =
            (∑ u' : Fin st.curRow, C s' u' * A (I_old u') j) -
            (∑ u' : Fin st.curRow, mat1 ⟨s'.val, lt_of_lt_of_le s'.isLt st.curRow_le⟩ c *
              (row_r_coeff u'.castSucc * A (I_new u'.castSucc) j)) := by
          rw [← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro u' _
          dsimp only [C', Matrix.of_apply]
          simp only [Fin.lastCases_castSucc, hI_new_cast u']
          ring
        rw [hcast_sum, mul_add, Finset.mul_sum]
        dsimp only [I_old]
        ring
    have hnonpiv' : ∀ (i : Fin m) (j : Fin ncols), st.curRow + 1 ≤ i.val →
        mat2 i j = A (σ' i) j - ∑ s : Fin (st.curRow + 1), A (σ' i) (J_new s) *
          mat2 ⟨s.val, lt_of_lt_of_le s.isLt (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ j := by
      intro i j hi
      obtain ⟨i0, hi0_ge, hi0_mat, hi0_σ⟩ := hmat1_ge i hi
      have hir : i ≠ r := fun h => by subst h; dsimp [r] at hi; omega
      have hLHS : mat2 i j = st.mat i0 j - st.mat i0 c * row_r j := by
        simp only [mat2, Matrix.of_apply, if_neg hir, hi0_mat]
      have hmat_old_in_new : ∀ (t : Fin st.curRow) (k : Fin ncols),
          st.mat ⟨t.val, lt_of_lt_of_le t.isLt st.curRow_le⟩ k =
            mat2 ⟨t.val, lt_of_lt_of_le t.isLt st.curRow_le⟩ k +
              mat1 ⟨t.val, lt_of_lt_of_le t.isLt st.curRow_le⟩ c * row_r k := by
        intro t k
        have ht_ne : (⟨t.val, lt_of_lt_of_le t.isLt st.curRow_le⟩ : Fin m) ≠ r := by
          intro h; have := congrArg Fin.val h; dsimp [r] at this; omega
        dsimp only [mat2, Matrix.of_apply]
        rw [if_neg ht_ne, hmat1_top t k]
        ring
      have hrow_r_new : ∀ k, row_r k = mat2 ⟨(Fin.last st.curRow).val,
          lt_of_lt_of_le (Fin.last st.curRow).isLt (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ k := by
        intro k
        have hsr : (⟨(Fin.last st.curRow).val, lt_of_lt_of_le (Fin.last st.curRow).isLt
            (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ : Fin m) = r := Fin.ext rfl
        dsimp only [mat2, Matrix.of_apply]
        rw [if_pos hsr]
      have hcoeff_sum : ∃ μ : Fin (st.curRow + 1) → ℚ, ∀ k : Fin ncols,
          (mat2 i k - (A (σ' i) k - ∑ s : Fin (st.curRow + 1), A (σ' i) (J_new s) *
            mat2 ⟨s.val, lt_of_lt_of_le s.isLt (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ k)) =
            ∑ s : Fin (st.curRow + 1), μ s *
              mat2 ⟨s.val, lt_of_lt_of_le s.isLt (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ k := by
        let μ : Fin (st.curRow + 1) → ℚ := Fin.lastCases
          (-st.mat i0 c - (∑ t : Fin st.curRow, A (σ' i) (J_old t) *
            mat1 ⟨t.val, lt_of_lt_of_le t.isLt st.curRow_le⟩ c) + A (σ' i) c)
          (fun t => 0)
        refine ⟨μ, fun k => ?_⟩
        have hLHS_k : mat2 i k = A (σ' i) k -
            (∑ t : Fin st.curRow, A (σ' i) (J_old t) * st.mat ⟨t.val, lt_of_lt_of_le t.isLt st.curRow_le⟩ k) -
            st.mat i0 c * row_r k := by
          simp only [mat2, Matrix.of_apply, if_neg hir, hi0_mat, hi0_σ, hnonpiv i0 k hi0_ge]
          rfl
        have hcast_row : ∀ t : Fin st.curRow,
            (⟨t.castSucc.val, lt_of_lt_of_le t.castSucc.isLt (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ : Fin m) =
              ⟨t.val, lt_of_lt_of_le t.isLt st.curRow_le⟩ := fun _ => rfl
        rw [hLHS_k, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, hJ_new_last]
        simp_rw [hJ_new_cast, hcast_row, hmat_old_in_new _ k]
        rw [← hrow_r_new k]
        simp only [μ, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, Finset.sum_const_zero,
          zero_add, mul_add, Finset.sum_add_distrib, Finset.sum_mul, add_mul, sub_mul]
        ring_nf
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        ring
      obtain ⟨μ, hμ⟩ := hcoeff_sum
      have hμ_zero : ∀ t : Fin (st.curRow + 1), μ t = 0 := by
        intro t
        have hval := hμ (J_new t)
        have h1 : mat2 i (J_new t) = 0 := hJ_below' i t hi
        have h2 : (A (σ' i) (J_new t) - ∑ s : Fin (st.curRow + 1), A (σ' i) (J_new s) *
            mat2 ⟨s.val, lt_of_lt_of_le s.isLt (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ (J_new t)) = 0 := by
          simp_rw [hJ_id' _ t]
          simp
        have h3 : (∑ s : Fin (st.curRow + 1), μ s *
            mat2 ⟨s.val, lt_of_lt_of_le s.isLt (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ (J_new t)) = μ t := by
          simp_rw [hJ_id' _ t]
          simp
        rw [h1, h2, sub_zero, h3] at hval
        exact hval.symm
      have hj_eq := hμ j
      have hzero_sum : (∑ s : Fin (st.curRow + 1), μ s *
          mat2 ⟨s.val, lt_of_lt_of_le s.isLt (Nat.lt_of_le_of_lt hp.1 p.isLt)⟩ j) = 0 := by
        apply Finset.sum_eq_zero
        intro s _; simp [hμ_zero s]
      rw [hzero_sum, sub_eq_zero] at hj_eq
      exact hj_eq
    have hCB_old : C * A.submatrix I_old J_old = 1 :=
      rref_pivot_inv_mul A st.curRow_le I_old J_old C st.mat hJ_id hspan
    have hpiv_schur : (A.submatrix I_old J_old).det * piv = (A.submatrix I_new J_new).det := by
      have hnonpiv_p : st.mat p c = A (σ p) c - ∑ s : Fin st.curRow, A (σ p) (J_old s) *
          st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ c := hnonpiv p c hp.1
      have hschur := schur_nonpivot_identity A I_old J_old C hCB_old (σ p) c
        (fun s => st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ c)
        (fun s => hspan s c)
      rw [← hnonpiv_p, ← hpiv_eq] at hschur
      have hI_eq : Fin.snoc I_old (σ p) = I_new := by
        ext k
        refine Fin.lastCases ?_ ?_ k
        · simp [Fin.snoc_last, hI_new_last]
        · intro k'; simp [Fin.snoc_castSucc, hI_new_cast k']
      have hJ_eq : Fin.snoc J_old c = J_new := by
        ext k
        refine Fin.lastCases ?_ ?_ k
        · simp [Fin.snoc_last, hJ_new_last]
        · intro k'; simp [Fin.snoc_castSucc, hJ_new_cast k']
      rwa [hI_eq, hJ_eq] at hschur
    have hdetSub' : (det1 * piv) = (A.submatrix I_new J_new).det ∨
        (det1 * piv) = -(A.submatrix I_new J_new).det := by
      rw [← hpiv_schur]
      dsimp only [det1]
      change st.detAcc = (A.submatrix I_old J_old).det ∨
          st.detAcc = -(A.submatrix I_old J_old).det at hdetSub
      rcases hdetSub with hpos | hneg
      · by_cases hrp : r = p <;> simp [hrp, hpos]
      · by_cases hrp : r = p <;> simp [hrp, hneg]
    change RREFInv A (c.val + 1) ⟨st.curRow + 1, Nat.lt_of_le_of_lt hp.1 p.isLt,
      st.pivCols ++ [c], by simp [st.pivLen], det1 * piv, mat2⟩
    exact ⟨σ', E', C', hE'_nz, hEA', hdetE', hJ_lt', hJ_id', hJ_below', hcol_below',
      hspan', hnonpiv', hdetSub'⟩

theorem rrefRunMath_inv {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ) (limit : ℕ) :
    RREFInv A (min limit ncols) (rrefRunMath A limit) := by
  unfold rrefRunMath
  suffices hgen : ∀ k (hk : k ≤ min limit ncols),
      RREFInv A k ((List.finRange k).foldl
        (fun st (c : Fin k) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk.trans (Nat.min_le_right limit ncols))⟩)
        (rrefInitMath A)) by
    exact hgen (min limit ncols) le_rfl
  intro k hk
  induction k with
  | zero => exact rrefInitMath_inv A
  | succ k ih =>
    have hk_le : k ≤ min limit ncols := Nat.le_of_lt hk
    have ih' := ih hk_le
    rw [List.finRange_succ_last, List.foldl_concat]
    have hcast : ((List.finRange k).map Fin.castSucc).foldl
        (fun st (c : Fin (k + 1)) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk.trans (Nat.min_le_right limit ncols))⟩) (rrefInitMath A) =
        (List.finRange k).foldl
          (fun st (c : Fin k) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk_le.trans (Nat.min_le_right limit ncols))⟩)
          (rrefInitMath A) := by
      rw [List.foldl_map]
      rfl
    rw [hcast]
    exact rrefStepMath_preserves_inv A (c := ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans (Nat.min_le_right limit ncols))⟩) ih'

private theorem rrefRunMath_curRow_le_step {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ)
    (limit : ℕ) :
    (rrefRunMath A limit).curRow ≤ min m (min limit ncols) := by
  refine le_min (rrefRunMath A limit).curRow_le ?_
  unfold rrefRunMath
  suffices hgen : ∀ k (hk : k ≤ min limit ncols),
      ((List.finRange k).foldl
        (fun st (c : Fin k) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk.trans (Nat.min_le_right limit ncols))⟩)
        (rrefInitMath A)).curRow ≤ k by
    exact hgen (min limit ncols) le_rfl
  intro k hk
  induction k with
  | zero => simp [rrefInitMath]
  | succ k ih =>
    have hk_le : k ≤ min limit ncols := Nat.le_of_lt hk
    have ih' := ih hk_le
    rw [List.finRange_succ_last, List.foldl_concat]
    have hcast : ((List.finRange k).map Fin.castSucc).foldl
        (fun st (c : Fin (k + 1)) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk.trans (Nat.min_le_right limit ncols))⟩) (rrefInitMath A) =
        (List.finRange k).foldl
          (fun st (c : Fin k) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk_le.trans (Nat.min_le_right limit ncols))⟩)
          (rrefInitMath A) := by
      rw [List.foldl_map]; rfl
    rw [hcast]
    set st0 := (List.finRange k).foldl
      (fun st (c : Fin k) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk_le.trans (Nat.min_le_right limit ncols))⟩)
      (rrefInitMath A)
    unfold rrefStepMath
    split
    · exact Nat.le_succ_of_le ih'
    · exact Nat.succ_le_succ ih'

private theorem rrefRunMath_pivCols_pairwise_lt {m ncols : ℕ}
    (A : Matrix (Fin m) (Fin ncols) ℚ) (limit : ℕ) :
    (rrefRunMath A limit).pivCols.Pairwise (· < ·) ∧
      ∀ c ∈ (rrefRunMath A limit).pivCols, c.val < min limit ncols := by
  unfold rrefRunMath
  suffices hgen : ∀ k (hk : k ≤ min limit ncols),
      let st := (List.finRange k).foldl
        (fun st (c : Fin k) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk.trans (Nat.min_le_right limit ncols))⟩)
        (rrefInitMath A)
      st.pivCols.Pairwise (· < ·) ∧ ∀ c ∈ st.pivCols, c.val < k by
    exact hgen (min limit ncols) le_rfl
  intro k hk
  induction k with
  | zero =>
    simp [rrefInitMath]
  | succ k ih =>
    have hk_le : k ≤ min limit ncols := Nat.le_of_lt hk
    obtain ⟨hpw, hlt⟩ := ih hk_le
    rw [List.finRange_succ_last, List.foldl_concat]
    have hcast : ((List.finRange k).map Fin.castSucc).foldl
        (fun st (c : Fin (k + 1)) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk.trans (Nat.min_le_right limit ncols))⟩) (rrefInitMath A) =
        (List.finRange k).foldl
          (fun st (c : Fin k) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk_le.trans (Nat.min_le_right limit ncols))⟩)
          (rrefInitMath A) := by
      rw [List.foldl_map]; rfl
    rw [hcast]
    set st0 := (List.finRange k).foldl
      (fun st (c : Fin k) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk_le.trans (Nat.min_le_right limit ncols))⟩)
      (rrefInitMath A)
    unfold rrefStepMath
    split
    · refine ⟨hpw, fun c hc => Nat.lt_succ_of_lt (hlt c hc)⟩
    · refine ⟨List.pairwise_append.mpr ⟨hpw, List.pairwise_singleton _ _, ?_⟩, ?_⟩
      · intro c1 hc1 c2 hc2
        rw [List.mem_singleton] at hc2; subst hc2
        exact Fin.mk_lt_mk.mpr (hlt c1 hc1)
      · intro c hc
        rcases List.mem_append.mp hc with hc1 | hc2
        · exact Nat.lt_succ_of_lt (hlt c hc1)
        · rw [List.mem_singleton] at hc2; subst hc2; exact Nat.lt_succ_self k

theorem rrefRunMath_det {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    A.det = if (rrefRunMath A n).curRow = n then (rrefRunMath A n).detAcc else 0 := by
  set st := rrefRunMath A n
  have hinv := rrefRunMath_inv A n
  simp only [min_self] at hinv
  rcases hinv with ⟨σ, E, C, hE_nz, hEA, hdetE, hJ_lt, hJ_id, _, hcol_below, _, _, _⟩
  by_cases hfull : st.curRow = n
  · rw [if_pos hfull]
    obtain ⟨hpw, _⟩ := rrefRunMath_pivCols_pairwise_lt A n
    let J : Fin st.curRow → Fin n := fun s => st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)
    have hJ_strict : StrictMono J := by
      intro s₁ s₂ hs
      exact (List.pairwise_iff_getElem.mp hpw) s₁.val s₂.val
        (Nat.lt_of_lt_of_eq s₁.isLt st.pivLen.symm) (Nat.lt_of_lt_of_eq s₂.isLt st.pivLen.symm) hs
    have hJ_ge : ∀ s : Fin st.curRow, s.val ≤ (J s).val := by
      intro s
      induction hs_val : s.val generalizing s with
      | zero => exact Nat.zero_le _
      | succ k ih =>
        have hk_lt : k < st.curRow := by omega
        have hlt := hJ_strict (a := ⟨k, hk_lt⟩) (b := s) (by simp [Fin.lt_def, hs_val])
        have hih := ih ⟨k, hk_lt⟩ rfl
        have : (J ⟨k, hk_lt⟩).val < (J s).val := hlt
        omega
    have hJ_le : ∀ d (s : Fin st.curRow), n - 1 - s.val = d → (J s).val ≤ s.val := by
      intro d
      induction d with
      | zero =>
        intro s hd
        have hs_lt_n : s.val < n := Nat.lt_of_lt_of_eq s.isLt hfull
        have hJ_lt_n : (J s).val < n := (J s).isLt
        omega
      | succ d ih =>
        intro s hd
        have hs_lt_n : s.val < n := Nat.lt_of_lt_of_eq s.isLt hfull
        have hs_succ : s.val + 1 < st.curRow := by omega
        have hlt := hJ_strict (a := s) (b := ⟨s.val + 1, hs_succ⟩) (by simp [Fin.lt_def])
        have hih : (J ⟨s.val + 1, hs_succ⟩).val ≤ s.val + 1 := ih ⟨s.val + 1, hs_succ⟩ (by dsimp only; omega)
        have : (J s).val < (J ⟨s.val + 1, hs_succ⟩).val := hlt
        omega
    have hJ_val : ∀ s : Fin st.curRow, (J s).val = s.val := fun s =>
      Nat.le_antisymm (hJ_le (n - 1 - s.val) s rfl) (hJ_ge s)
    have hmat_one : st.mat = 1 := by
      ext i j
      let si : Fin st.curRow := ⟨i.val, Nat.lt_of_lt_of_eq i.isLt hfull.symm⟩
      let tj : Fin st.curRow := ⟨j.val, Nat.lt_of_lt_of_eq j.isLt hfull.symm⟩
      have hJ_tj : J tj = j := Fin.ext (hJ_val tj)
      have hi_eq : (⟨si.val, lt_of_lt_of_le si.isLt st.curRow_le⟩ : Fin n) = i := Fin.ext rfl
      have h : st.mat ⟨si.val, lt_of_lt_of_le si.isLt st.curRow_le⟩ (J tj) = if si = tj then 1 else 0 :=
        hJ_id si tj
      rw [hi_eq, hJ_tj] at h
      rw [h, Matrix.one_apply]
      by_cases hij : i = j
      · have : si = tj := Fin.ext (congrArg (Fin.val : Fin n → ℕ) hij)
        simp [hij, this]
      · have : si ≠ tj := fun hst => hij (Fin.ext (congrArg (Fin.val : Fin st.curRow → ℕ) hst))
        simp [hij, this]
    have hdet_EA : E.det * A.det = 1 := by
      have := congrArg Matrix.det hEA
      rw [Matrix.det_mul, hmat_one, Matrix.det_one] at this
      exact this
    calc A.det = 1 * A.det := (one_mul _).symm
      _ = (st.detAcc * E.det) * A.det := by rw [hdetE]
      _ = st.detAcc * (E.det * A.det) := by ring
      _ = st.detAcc := by rw [hdet_EA, mul_one]
  · rw [if_neg hfull]
    have hlt_n : st.curRow < n := lt_of_le_of_ne st.curRow_le hfull
    let i0 : Fin n := ⟨st.curRow, hlt_n⟩
    have hrow_zero : st.mat i0 = 0 := by
      ext j
      exact hcol_below i0 j (le_refl _) j.isLt
    have hmat_det : st.mat.det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero i0 (fun j => congrFun hrow_zero j)
    have hdet_EA : E.det * A.det = 0 := by
      have := congrArg Matrix.det hEA
      rw [Matrix.det_mul, hmat_det] at this
      exact this
    exact (mul_eq_zero.mp hdet_EA).resolve_left hE_nz

theorem rrefRunMath_rank {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ) :
    A.rank = (rrefRunMath A ncols).curRow := by
  set st := rrefRunMath A ncols
  have hinv := rrefRunMath_inv A ncols
  simp only [min_self] at hinv
  rcases hinv with ⟨σ, E, C, hE_nz, hEA, hdetE, hJ_lt, hJ_id, _, hcol_below, _, _, _⟩
  have hrank_eq : A.rank = st.mat.rank := by
    rw [← hEA, Matrix.rank_mul_eq_right_of_det_ne_zero E A hE_nz]
  let M_top : Matrix (Fin st.curRow) (Fin ncols) ℚ :=
    Matrix.of fun s j => st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ j
  let J : Fin st.curRow → Fin ncols := fun s => st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)
  have hli : LinearIndependent ℚ M_top.row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg t
    have hg_eval := congrFun hg (J t)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, M_top,
      Matrix.row_apply, Matrix.of_apply] at hg_eval
    dsimp only [J] at hg_eval
    have hJ_id' : ∀ s : Fin st.curRow,
        st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩
          (st.pivCols[t.val]'(Nat.lt_of_lt_of_eq t.isLt st.pivLen.symm)) =
          if s = t then 1 else 0 := fun s => hJ_id s t
    simp_rw [hJ_id'] at hg_eval
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hg_eval
    exact hg_eval
  have hrank_top : M_top.rank = st.curRow := by
    simpa using hli.rank_matrix
  have hspan_eq : Submodule.span ℚ (Set.range st.mat.row) =
      Submodule.span ℚ (Set.range M_top.row) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i.val < st.curRow
      · apply Submodule.subset_span
        refine ⟨⟨i.val, hi⟩, ?_⟩
        ext j
        rfl
      · have hi_ge : st.curRow ≤ i.val := Nat.le_of_not_lt hi
        have hzero : st.mat.row i = 0 := by
          ext j
          exact hcol_below i j hi_ge j.isLt
        rw [hzero]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      apply Submodule.subset_span
      refine ⟨⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩, ?_⟩
      ext j
      rfl
  calc A.rank = st.mat.rank := hrank_eq
    _ = Module.finrank ℚ (Submodule.span ℚ (Set.range st.mat.row)) :=
        st.mat.finrank_span_range_row.symm
    _ = Module.finrank ℚ (Submodule.span ℚ (Set.range M_top.row)) := by rw [hspan_eq]
    _ = M_top.rank := M_top.finrank_span_range_row
    _ = st.curRow := hrank_top

noncomputable def rrefSolveFromAug {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) : Option (Fin n → ℚ) :=
  let Aug : Matrix (Fin m) (Fin (n + 1)) ℚ :=
    Matrix.of fun i j => if hj : j.val < n then A i ⟨j.val, hj⟩ else b i
  let st := rrefRunMath Aug n
  if _ : ∀ i : Fin m, st.curRow ≤ i.val → st.mat i (Fin.last n) = 0 then
    some (fun j : Fin n =>
      match (List.finRange st.curRow).find?
          (fun s => decide ((st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)).val = j.val)) with
      | some s => st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ (Fin.last n)
      | none => 0)
  else none

private theorem rrefSolveFromAug_mulVec_of_cond {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ)
    (hcond : ∀ i : Fin m, (rrefRunMath
      (Matrix.of fun i (j : Fin (n + 1)) =>
        if hj : j.val < n then A i ⟨j.val, hj⟩ else b i) n).curRow ≤ i.val →
      (rrefRunMath (Matrix.of fun i (j : Fin (n + 1)) =>
        if hj : j.val < n then A i ⟨j.val, hj⟩ else b i) n).mat i (Fin.last n) = 0) :
    let Aug : Matrix (Fin m) (Fin (n + 1)) ℚ :=
      Matrix.of fun i j => if hj : j.val < n then A i ⟨j.val, hj⟩ else b i
    let st := rrefRunMath Aug n
    let x : Fin n → ℚ := fun j =>
      match (List.finRange st.curRow).find?
          (fun s => decide ((st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)).val = j.val)) with
      | some s => st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ (Fin.last n)
      | none => 0
    Matrix.mulVec A x = b := by
  let Aug : Matrix (Fin m) (Fin (n + 1)) ℚ :=
    Matrix.of fun i j => if hj : j.val < n then A i ⟨j.val, hj⟩ else b i
  set st := rrefRunMath Aug n
  have hinv := rrefRunMath_inv Aug n
  have hmin : min n (n + 1) = n := min_eq_left (Nat.le_succ n)
  rw [hmin] at hinv
  rcases hinv with ⟨σ, E, C, hE_nz, hEA, _, hJ_lt, hJ_id, _, hcol_below, _, _, _⟩
  let J : Fin st.curRow → Fin (n + 1) := fun s => st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)
  let x : Fin n → ℚ := fun j =>
    match (List.finRange st.curRow).find? (fun s => decide ((J s).val = j.val)) with
    | some s => st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ (Fin.last n)
    | none => 0
  have hEA_col : ∀ i (j : Fin n), (E * A) i j = st.mat i j.castSucc := by
    intro i j
    have := congrFun (congrFun hEA i) j.castSucc
    simp only [Matrix.mul_apply] at this ⊢
    rw [← this]
    apply Finset.sum_congr rfl
    intro k _
    simp [Aug, j.isLt]
  have hEb : ∀ i, Matrix.mulVec E b i = st.mat i (Fin.last n) := by
    intro i
    have := congrFun (congrFun hEA i) (Fin.last n)
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply] at this ⊢
    rw [← this]
    apply Finset.sum_congr rfl
    intro k _
    simp [Aug]
  have hJ_inj : Function.Injective J := by
    intro s₁ s₂ h
    have he : st.mat ⟨s₁.val, lt_of_lt_of_le s₁.isLt st.curRow_le⟩ (J s₂) =
        if s₁ = s₂ then 1 else 0 := hJ_id s₁ s₂
    have he1 : st.mat ⟨s₁.val, lt_of_lt_of_le s₁.isLt st.curRow_le⟩ (J s₁) = 1 := by
      simpa using hJ_id s₁ s₁
    rw [← h, he1] at he
    by_contra hne
    rw [if_neg hne] at he
    exact one_ne_zero he
  have hx_at_J : ∀ s : Fin st.curRow,
      x ⟨(J s).val, hJ_lt s⟩ = st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ (Fin.last n) := by
    intro s
    dsimp only [x]
    have hfind : ∃ s' ∈ List.finRange st.curRow, decide ((J s').val = (J s).val) = true :=
      ⟨s, List.mem_finRange s, by simp⟩
    cases hres : (List.finRange st.curRow).find? (fun s' => decide ((J s').val = (J s).val)) with
    | none =>
      obtain ⟨s', hs'_mem, hs'_eq⟩ := hfind
      have := List.find?_eq_none.mp hres s' hs'_mem
      simp [hs'_eq] at this
    | some s' =>
      have hpred := List.find?_some hres
      have heq : (J s').val = (J s).val := by simpa only [decide_eq_true_eq] using hpred
      have hs's : s' = s := hJ_inj (Fin.ext heq)
      subst hs's
      rfl
  have hx_zero : ∀ j : Fin n, (∀ s : Fin st.curRow, (J s).val ≠ j.val) → x j = 0 := by
    intro j hj
    dsimp only [x]
    have hnone : (List.finRange st.curRow).find? (fun s => decide ((J s).val = j.val)) = none := by
      rw [List.find?_eq_none]
      intro s _
      simpa only [decide_eq_true_eq] using hj s
    rw [hnone]
  have hEAx_eq_Eb : Matrix.mulVec (E * A) x = Matrix.mulVec E b := by
    ext i
    rw [hEb i]
    simp only [Matrix.mulVec, dotProduct]
    simp_rw [hEA_col i _]
    by_cases hi : i.val < st.curRow
    · let r : Fin st.curRow := ⟨i.val, hi⟩
      have hi_eq : (⟨r.val, lt_of_lt_of_le r.isLt st.curRow_le⟩ : Fin m) = i := Fin.ext rfl
      let Jn : Fin st.curRow → Fin n := fun s => ⟨(J s).val, hJ_lt s⟩
      have hJn_inj : Function.Injective Jn := fun s₁ s₂ h =>
        hJ_inj (show J s₁ = J s₂ from Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
      have hsplit : (∑ j : Fin n, st.mat i j.castSucc * x j) =
          ∑ s : Fin st.curRow, st.mat i (Jn s).castSucc * x (Jn s) := by
        have himg : (∑ s : Fin st.curRow, st.mat i (Jn s).castSucc * x (Jn s)) =
            ∑ j ∈ Finset.univ.image Jn, st.mat i j.castSucc * x j :=
          (Finset.sum_image (f := fun j : Fin n => st.mat i j.castSucc * x j)
            (fun a _ b _ h => hJn_inj h)).symm
        rw [himg]
        symm
        apply Finset.sum_subset (Finset.subset_univ _)
        intro j _ hj_not
        have hj_not' : ∀ s : Fin st.curRow, (J s).val ≠ j.val := by
          intro s hs
          apply hj_not
          refine Finset.mem_image.mpr ⟨s, Finset.mem_univ s, Fin.ext hs⟩
        rw [hx_zero j hj_not', mul_zero]
      rw [hsplit]
      have hsum : (∑ s : Fin st.curRow, st.mat i (Jn s).castSucc * x (Jn s)) =
          st.mat i (Fin.last n) := by
        rw [Finset.sum_eq_single r]
        · have hJn_eq : (Jn r).castSucc = J r := Fin.ext rfl
          rw [hJn_eq, ← hi_eq, hJ_id r r, if_pos rfl, one_mul]
          simpa [Jn, hi_eq] using hx_at_J r
        · intro s _ hsr
          have hJn_eq : (Jn s).castSucc = J s := Fin.ext rfl
          rw [hJn_eq, ← hi_eq, hJ_id r s, if_neg hsr.symm, zero_mul]
        · intro hr; exact absurd (Finset.mem_univ r) hr
      exact hsum
    · have hi_ge : st.curRow ≤ i.val := Nat.le_of_not_lt hi
      rw [hcond i hi_ge]
      apply Finset.sum_eq_zero
      intro j _
      rw [hcol_below i j.castSucc hi_ge j.isLt, zero_mul]
  have hmul_assoc : Matrix.mulVec E (Matrix.mulVec A x) = Matrix.mulVec E b := by
    rwa [Matrix.mulVec_mulVec]
  letI : Invertible E.det := invertibleOfNonzero hE_nz
  letI : Invertible E := Matrix.invertibleOfDetInvertible E
  calc Matrix.mulVec A x = Matrix.mulVec ((1 : Matrix (Fin m) (Fin m) ℚ) * A) x := by rw [Matrix.one_mul]
    _ = Matrix.mulVec ((⅟E * E) * A) x := by rw [invOf_mul_self]
    _ = Matrix.mulVec (⅟E) (Matrix.mulVec E (Matrix.mulVec A x)) := by
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    _ = Matrix.mulVec (⅟E) (Matrix.mulVec E b) := by rw [hmul_assoc]
    _ = b := by rw [Matrix.mulVec_mulVec, invOf_mul_self, Matrix.one_mulVec]

theorem rrefRunMath_solveLinear {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    ((rrefSolveFromAug A b).isSome ↔ ∃ x : Fin n → ℚ, Matrix.mulVec A x = b) ∧
      (∀ x, rrefSolveFromAug A b = some x → Matrix.mulVec A x = b) := by
  let Aug : Matrix (Fin m) (Fin (n + 1)) ℚ :=
    Matrix.of fun i j => if hj : j.val < n then A i ⟨j.val, hj⟩ else b i
  set st := rrefRunMath Aug n
  have hinv := rrefRunMath_inv Aug n
  have hmin : min n (n + 1) = n := min_eq_left (Nat.le_succ n)
  rw [hmin] at hinv
  rcases hinv with ⟨σ, E, C, hE_nz, hEA, _, _, _, _, hcol_below, _, _, _⟩
  have hEA_col : ∀ i (j : Fin n), (E * A) i j = st.mat i j.castSucc := by
    intro i j
    have := congrFun (congrFun hEA i) j.castSucc
    simp only [Matrix.mul_apply] at this ⊢
    rw [← this]
    apply Finset.sum_congr rfl
    intro k _
    simp [Aug, j.isLt]
  have hEb : ∀ i, Matrix.mulVec E b i = st.mat i (Fin.last n) := by
    intro i
    have := congrFun (congrFun hEA i) (Fin.last n)
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply] at this ⊢
    rw [← this]
    apply Finset.sum_congr rfl
    intro k _
    simp [Aug]
  have hsound : ∀ x, rrefSolveFromAug A b = some x → Matrix.mulVec A x = b := by
    intro x hx
    unfold rrefSolveFromAug at hx
    dsimp only at hx
    split at hx
    · rename_i hcond
      obtain rfl := Option.some.inj hx
      exact rrefSolveFromAug_mulVec_of_cond A b hcond
    · cases hx
  refine ⟨?_, hsound⟩
  constructor
  · intro hsome
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    exact ⟨x, hsound x hx⟩
  · rintro ⟨x, hx⟩
    have hcond : ∀ i : Fin m, st.curRow ≤ i.val → st.mat i (Fin.last n) = 0 := by
      intro i hi
      rw [← hEb i, ← hx, Matrix.mulVec_mulVec]
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      rw [hEA_col i j, hcol_below i j.castSucc hi j.isLt, zero_mul]
    unfold rrefSolveFromAug
    dsimp only
    rw [dif_pos hcond]
    rfl

theorem rrefSolveFromAug_eq_some_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) {x : Fin n → ℚ} (h : rrefSolveFromAug A b = some x) :
    Matrix.mulVec A x = b :=
  (rrefRunMath_solveLinear A b).2 x h

private theorem nat_factorial_le_two_pow_sq (d : ℕ) : d.factorial ≤ 2 ^ (d * d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.factorial_succ]
    have h1 : d + 1 ≤ 2 ^ (2 * d + 1) :=
      (Nat.lt_two_pow_self (n := d + 1)).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hmul : (d + 1) * d.factorial ≤ 2 ^ (2 * d + 1) * 2 ^ (d * d) :=
      Nat.mul_le_mul h1 ih
    calc (d + 1) * d.factorial ≤ 2 ^ (2 * d + 1) * 2 ^ (d * d) := hmul
      _ = 2 ^ (2 * d + 1 + d * d) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ ((d + 1) * (d + 1)) := by congr 1; ring

private theorem submatrix_det_parts_le {m ncols d L : ℕ}
    (A : Matrix (Fin m) (Fin ncols) ℚ)
    (hL : ∀ i j, (encodeRat (A i j)).length ≤ L)
    (I : Fin d → Fin m) (J : Fin d → Fin ncols) :
    ∃ (z denom : ℤ), denom ≠ 0 ∧ (A.submatrix I J).det = (z : ℚ) / (denom : ℚ) ∧
      z.natAbs ≤ 2 ^ (d * d * (L + 1)) ∧ denom.natAbs ≤ 2 ^ (d * d * (L + 1)) := by
  have hparts : ∀ i j, (A i j).num.natAbs ≤ 2 ^ L ∧ (A i j).den ≤ 2 ^ L := by
    intro i j
    have hp := rat_parts_lt_two_pow_encodeRat (A i j)
    exact ⟨hp.1.le.trans (Nat.pow_le_pow_right (by decide) (hL i j)),
      hp.2.le.trans (Nat.pow_le_pow_right (by decide) (hL i j))⟩
  let D_row : Fin d → ℤ := fun u => ∏ v : Fin d, ((A (I u) (J v)).den : ℤ)
  let Z : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun u v =>
    (A (I u) (J v)).num * ∏ v' ∈ Finset.univ.erase v, ((A (I u) (J v')).den : ℤ)
  let D : ℤ := ∏ u : Fin d, D_row u
  have hD_row_ne : ∀ u : Fin d, D_row u ≠ 0 := by
    intro u
    rw [Finset.prod_ne_zero_iff]
    intro v _
    exact Int.ofNat_ne_zero.mpr (A (I u) (J v)).den_nz
  have hD_ne : D ≠ 0 := by
    dsimp only [D]
    rw [Finset.prod_ne_zero_iff]
    intro u _
    exact hD_row_ne u
  have hD_row_abs : ∀ u : Fin d, (D_row u).natAbs ≤ 2 ^ (d * L) := by
    intro u
    dsimp only [D_row]
    rw [Int.natAbs_prod]
    calc ∏ v : Fin d, ((A (I u) (J v)).den : ℤ).natAbs
        ≤ ∏ _v : Fin d, 2 ^ L := by
          apply Finset.prod_le_prod'
          intro v _
          simpa using (hparts (I u) (J v)).2
      _ = (2 ^ L) ^ d := by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = 2 ^ (d * L) := by rw [← Nat.pow_mul, mul_comm L d]
  have hD_abs : D.natAbs ≤ 2 ^ (d * d * (L + 1)) := by
    dsimp only [D]
    rw [Int.natAbs_prod]
    calc ∏ u : Fin d, (D_row u).natAbs
        ≤ ∏ _u : Fin d, 2 ^ (d * L) := by
          apply Finset.prod_le_prod'
          intro u _
          exact hD_row_abs u
      _ = (2 ^ (d * L)) ^ d := by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = 2 ^ (d * d * L) := by rw [← Nat.pow_mul]; congr 1; ring
      _ ≤ 2 ^ (d * d * (L + 1)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_succ L))
  have hZ_abs : ∀ u v : Fin d, (Z u v).natAbs ≤ 2 ^ (d * L) := by
    intro u v
    dsimp only [Z, Matrix.of_apply]
    rw [Int.natAbs_mul, Int.natAbs_prod]
    have hnum_le := (hparts (I u) (J v)).1
    have hprod_le : (∏ v' ∈ Finset.univ.erase v, ((A (I u) (J v')).den : ℤ).natAbs) ≤
        2 ^ ((d - 1) * L) := by
      calc ∏ v' ∈ Finset.univ.erase v, ((A (I u) (J v')).den : ℤ).natAbs
          ≤ ∏ _v' ∈ Finset.univ.erase v, 2 ^ L := by
            apply Finset.prod_le_prod'
            intro v' _
            simpa using (hparts (I u) (J v')).2
        _ = (2 ^ L) ^ (Finset.univ.erase v).card := Finset.prod_const _
        _ = (2 ^ L) ^ (d - 1) := by simp [Finset.card_erase_of_mem (Finset.mem_univ v)]
        _ = 2 ^ ((d - 1) * L) := by rw [← Nat.pow_mul, mul_comm L (d - 1)]
    have hd_pos : 1 ≤ d := Fin.pos u
    calc (A (I u) (J v)).num.natAbs *
          (∏ v' ∈ Finset.univ.erase v, ((A (I u) (J v')).den : ℤ).natAbs)
        ≤ 2 ^ L * 2 ^ ((d - 1) * L) := Nat.mul_le_mul hnum_le hprod_le
      _ = 2 ^ (L + (d - 1) * L) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (d * L) := by
          congr 1
          rcases Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd_pos) with ⟨k, rfl⟩
          simp; ring
  have hZdet_abs : Z.det.natAbs ≤ 2 ^ (d * d * (L + 1)) := by
    rw [Matrix.det_apply']
    calc (∑ τ : Equiv.Perm (Fin d), (Equiv.Perm.sign τ : ℤ) * ∏ u : Fin d, Z (τ u) u).natAbs
        ≤ ∑ τ : Equiv.Perm (Fin d),
            ((Equiv.Perm.sign τ : ℤ) * ∏ u : Fin d, Z (τ u) u).natAbs :=
          Int.natAbs_sum_le _ _
      _ = ∑ τ : Equiv.Perm (Fin d), ∏ u : Fin d, (Z (τ u) u).natAbs := by
          apply Finset.sum_congr rfl
          intro τ _
          rw [Int.natAbs_mul, Int.natAbs_prod]
          have hsgn : (Equiv.Perm.sign τ : ℤ).natAbs = 1 := by
            rcases Equiv.Perm.sign τ with ⟨v, inv, h1, _⟩
            have hab := congrArg Int.natAbs h1
            rw [Int.natAbs_mul] at hab
            have hv_nz : v.natAbs ≠ 0 := by intro h0; rw [h0, zero_mul] at hab; cases hab
            have hi_nz : inv.natAbs ≠ 0 := by intro h0; rw [h0, mul_zero] at hab; cases hab
            have hle := Nat.le_mul_of_pos_right v.natAbs (Nat.pos_of_ne_zero hi_nz)
            change v.natAbs = 1
            omega
          rw [hsgn, one_mul]
      _ ≤ ∑ _τ : Equiv.Perm (Fin d), (2 ^ (d * L)) ^ d := by
          apply Finset.sum_le_sum
          intro τ _
          calc ∏ u : Fin d, (Z (τ u) u).natAbs
              ≤ ∏ _u : Fin d, 2 ^ (d * L) := by
                apply Finset.prod_le_prod'
                intro u _
                exact hZ_abs (τ u) u
            _ = (2 ^ (d * L)) ^ d := by simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ = d.factorial * 2 ^ (d * d * L) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            smul_eq_mul, ← Nat.pow_mul, Nat.mul_right_comm d L d]
      _ ≤ 2 ^ (d * d) * 2 ^ (d * d * L) :=
          Nat.mul_le_mul_right _ (nat_factorial_le_two_pow_sq d)
      _ = 2 ^ (d * d * (L + 1)) := by
          rw [← Nat.pow_add]; congr 1; ring
  have hmat_eq : Matrix.diagonal (fun u : Fin d => (D_row u : ℚ)) * A.submatrix I J =
      Z.map (Int.cast : ℤ → ℚ) := by
    ext u v
    simp only [Matrix.diagonal_mul, Matrix.submatrix_apply, Matrix.map_apply, Z, Matrix.of_apply,
      D_row]
    have hprod_split : (∏ v' : Fin d, ((A (I u) (J v')).den : ℚ)) =
        ((A (I u) (J v)).den : ℚ) * ∏ v' ∈ Finset.univ.erase v, ((A (I u) (J v')).den : ℚ) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun v' => ((A (I u) (J v')).den : ℚ)) (Finset.mem_univ v)]
    have hq : A (I u) (J v) = ((A (I u) (J v)).num : ℚ) / ((A (I u) (J v)).den : ℚ) :=
      (Rat.num_div_den (A (I u) (J v))).symm
    have hden_ne : ((A (I u) (J v)).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (A (I u) (J v)).den_nz
    push_cast
    conv_lhs =>
      lhs; rw [hprod_split]
    conv_lhs =>
      rhs; rw [hq]
    field_simp [hden_ne]
  have hdet_eq : (D : ℚ) * (A.submatrix I J).det = (Z.det : ℚ) := by
    have h := congrArg Matrix.det hmat_eq
    rw [Matrix.det_mul, Matrix.det_diagonal] at h
    have hZdet : (Z.map (Int.cast : ℤ → ℚ)).det = (Z.det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) Z).symm
    rw [hZdet] at h
    simpa [D] using h
  refine ⟨Z.det, D, hD_ne, ?_, hZdet_abs, hD_abs⟩
  have hDq_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_ne
  exact eq_div_of_mul_eq hDq_ne (by rw [mul_comm]; exact hdet_eq)

theorem edmonds_rref_bound {m ncols L : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ)
    (hL : ∀ i j, (encodeRat (A i j)).length ≤ L) (limit : ℕ) :
    let st := rrefRunMath A limit
    let d := min m ncols + 1
    let B := 6 * (d * d * (L + 1)) + 7
    (∀ i j, (encodeRat (st.mat i j)).length ≤ B) ∧
      (encodeRat st.detAcc).length ≤ B := by
  set st := rrefRunMath A limit
  have hinv := rrefRunMath_inv A limit
  rcases hinv with ⟨σ, E, C, _, _, hdetE, _, hJ_id, _, _, hspan, hnonpiv, hdetSub⟩
  have hr_le : st.curRow ≤ min m ncols :=
    (rrefRunMath_curRow_le_step A limit).trans (min_le_min_left m (Nat.min_le_right _ _))
  let I : Fin st.curRow → Fin m := fun s => σ ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩
  let J : Fin st.curRow → Fin ncols := fun s => st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)
  have hCB : C * A.submatrix I J = 1 :=
    rref_pivot_inv_mul A st.curRow_le I J C st.mat hJ_id hspan
  have hB_nz : (A.submatrix I J).det ≠ 0 := by
    rcases hdetSub with hpos | hneg
    · rw [← hpos]; exact left_ne_zero_of_mul_eq_one hdetE
    · intro h0; rw [h0, neg_zero] at hneg; rw [hneg, zero_mul] at hdetE; exact zero_ne_one hdetE
  obtain ⟨zB, dB, hdB_ne, hB_eq, hzB_le, hdB_le⟩ := submatrix_det_parts_le A hL I J
  have hzB_ne : zB ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_div] at hB_eq
    exact hB_nz hB_eq
  let d := min m ncols + 1
  let W := 2 * (d * d * (L + 1))
  have hdiv_bound : ∀ {r_dim : ℕ} (hr_dim : r_dim ≤ d) (I' : Fin r_dim → Fin m) (J' : Fin r_dim → Fin ncols),
      (encodeRat ((A.submatrix I' J').det / (A.submatrix I J).det)).length ≤ 3 * W + 7 := by
    intro r_dim hr_dim I' J'
    obtain ⟨zN, dN, hdN_ne, hN_eq, hzN_le, hdN_le⟩ := submatrix_det_parts_le A hL I' J'
    have hpow_r : r_dim * r_dim * (L + 1) ≤ d * d * (L + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hr_dim hr_dim)
    have hpow_B : st.curRow * st.curRow * (L + 1) ≤ d * d * (L + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (hr_le.trans (Nat.le_succ _)) (hr_le.trans (Nat.le_succ _)))
    have hzN_W : zN.natAbs ≤ 2 ^ (d * d * (L + 1)) :=
      hzN_le.trans (Nat.pow_le_pow_right (by decide) hpow_r)
    have hdN_W : dN.natAbs ≤ 2 ^ (d * d * (L + 1)) :=
      hdN_le.trans (Nat.pow_le_pow_right (by decide) hpow_r)
    have hzB_W : zB.natAbs ≤ 2 ^ (d * d * (L + 1)) :=
      hzB_le.trans (Nat.pow_le_pow_right (by decide) hpow_B)
    have hdB_W : dB.natAbs ≤ 2 ^ (d * d * (L + 1)) :=
      hdB_le.trans (Nat.pow_le_pow_right (by decide) hpow_B)
    have hq : (A.submatrix I' J').det / (A.submatrix I J).det =
        ((zN * dB : ℤ) : ℚ) / ((dN * zB : ℤ) : ℚ) := by
      rw [hN_eq, hB_eq]
      have hdNq : (dN : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdN_ne
      have hdBq : (dB : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hdB_ne
      have hzBq : (zB : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hzB_ne
      push_cast
      field_simp [hdNq, hdBq, hzBq]
    have hnum_W : (zN * dB).natAbs ≤ 2 ^ W := by
      rw [Int.natAbs_mul]
      calc zN.natAbs * dB.natAbs ≤ 2 ^ (d * d * (L + 1)) * 2 ^ (d * d * (L + 1)) :=
            Nat.mul_le_mul hzN_W hdB_W
        _ = 2 ^ W := by rw [← Nat.pow_add]; congr 1; omega
    have hden_W : (dN * zB).natAbs ≤ 2 ^ W := by
      rw [Int.natAbs_mul]
      calc dN.natAbs * zB.natAbs ≤ 2 ^ (d * d * (L + 1)) * 2 ^ (d * d * (L + 1)) :=
            Nat.mul_le_mul hdN_W hzB_W
        _ = 2 ^ W := by rw [← Nat.pow_add]; congr 1; omega
    exact length_encodeRat_le_of_le (Int.mul_ne_zero hdN_ne hzB_ne) hq hnum_W hden_W
  have hB_eq_len : 6 * (d * d * (L + 1)) + 7 = 3 * W + 7 := by dsimp [W]; omega
  dsimp only
  rw [hB_eq_len]
  refine ⟨?_, ?_⟩
  · intro i j
    by_cases hi : i.val < st.curRow
    · let s : Fin st.curRow := ⟨i.val, hi⟩
      have hi_eq : (⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ : Fin m) = i := Fin.ext rfl
      let M_top : Matrix (Fin st.curRow) (Fin ncols) ℚ :=
        Matrix.of fun u k => st.mat ⟨u.val, lt_of_lt_of_le u.isLt st.curRow_le⟩ k
      have hschur := schur_pivot_identity A I J C M_top hCB
        (fun u k => hspan u k) s j
      have hdiv : st.mat i j = (A.submatrix I (Function.update J s j)).det / (A.submatrix I J).det := by
        have hm : M_top s j = st.mat i j := rfl
        rw [← hm, eq_div_iff hB_nz, mul_comm]
        exact hschur
      rw [hdiv]
      exact hdiv_bound (hr_le.trans (Nat.le_succ _)) I (Function.update J s j)
    · have hi_ge : st.curRow ≤ i.val := Nat.le_of_not_lt hi
      have hschur := schur_nonpivot_identity A I J C hCB (σ i) j
        (fun s => st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ j)
        (fun s => hspan s j)
      rw [← hnonpiv i j hi_ge] at hschur
      have hdiv : st.mat i j =
          (A.submatrix (Fin.snoc I (σ i)) (Fin.snoc J j)).det / (A.submatrix I J).det := by
        rw [eq_div_iff hB_nz, mul_comm]
        exact hschur
      rw [hdiv]
      exact hdiv_bound (Nat.succ_le_succ hr_le) (Fin.snoc I (σ i)) (Fin.snoc J j)
  · have hpow_B : st.curRow * st.curRow * (L + 1) ≤ d * d * (L + 1) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (hr_le.trans (Nat.le_succ _)) (hr_le.trans (Nat.le_succ _)))
    have hzB_W : zB.natAbs ≤ 2 ^ W :=
      hzB_le.trans (Nat.pow_le_pow_right (by decide) (hpow_B.trans (by dsimp [W]; omega)))
    have hdB_W : dB.natAbs ≤ 2 ^ W :=
      hdB_le.trans (Nat.pow_le_pow_right (by decide) (hpow_B.trans (by dsimp [W]; omega)))
    rcases hdetSub with hpos | hneg
    · have hq : st.detAcc = (zB : ℚ) / (dB : ℚ) := hpos.trans hB_eq
      exact length_encodeRat_le_of_le hdB_ne hq hzB_W hdB_W
    · have hq : st.detAcc = ((-zB : ℤ) : ℚ) / (dB : ℚ) := by
        rw [hneg, hB_eq]; push_cast; ring
      exact length_encodeRat_le_of_le hdB_ne hq (by simpa using hzB_W) hdB_W

/-! ### Executable `PolyTimeKit` Rational Linear Algebra (`RREF`, `rank`, `det`, `solveLinear`) -/

private theorem encodeFinVec_eq_finRange {n : ℕ} (v : Fin n → ℚ) :
    encodeFinVec encodeRat v = encodeList id ((List.finRange n).map (fun j : Fin n => encodeRat (v j))) := by
  rw [encodeFinVec_eq_encodeList_id, List.ofFn_eq_map]

private theorem encodeFinMatrix_eq_finRange {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) :
    encodeFinMatrix encodeRat M =
      encodeList id ((List.finRange m).map (fun i : Fin m => encodeFinVec encodeRat (M i))) := by
  rw [encodeFinMatrix_eq_encodeList_id, List.ofFn_eq_map]
  simp only [encodeFinVec_eq_encodeList_id]

private theorem listGetWord_encodeFinVec {n : ℕ} (v : Fin n → ℚ) (j : Fin n) :
    listGetWord (unary j.val) (encodeFinVec encodeRat v) = encodeRat (v j) := by
  rw [encodeFinVec_eq_finRange, listGetWord_encodeList _ _ (by simp [j.isLt])]
  simp

private theorem listGetWord_encodeFinMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (i : Fin m) :
    listGetWord (unary i.val) (encodeFinMatrix encodeRat M) = encodeFinVec encodeRat (M i) := by
  rw [encodeFinMatrix_eq_finRange, listGetWord_encodeList _ _ (by simp [i.isLt])]
  simp

def listFirstNonEmptyWord (validElem listFn : Word → Word) (x : Word) : Word :=
  listFoldlGuarded validElem (fun _ => [])
    (fun p => if (fst p).isEmpty then sndWord p else fst p) listFn x

theorem listFirstNonEmptyWord_encodeList (validElem listFn : Word → Word) (x : Word)
    (xs : List Word) (hx : listFn x = encodeList id xs)
    (hval : ∀ e ∈ xs, (!(validElem e).isEmpty) = true) :
    listFirstNonEmptyWord validElem listFn x = (xs.find? (fun e => !e.isEmpty)).getD [] := by
  unfold listFirstNonEmptyWord
  rw [listFoldlGuarded_encodeList validElem _ _ listFn x xs hx hval]
  have hstep : (fun a e => if (fst (pair a e)).isEmpty then sndWord (pair a e) else fst (pair a e)) =
      (fun a e => if a.isEmpty then e else a) := by
    funext a e
    rw [fst_pair, sndWord_pair]
  have hgen : ∀ (acc : Word) (ys : List Word),
      ys.foldl (fun a e => if a.isEmpty then e else a) acc =
        if acc.isEmpty then (ys.find? (fun e => !e.isEmpty)).getD [] else acc := by
    intro acc ys
    induction ys generalizing acc with
    | nil =>
      cases h : acc.isEmpty
      · simp [h]
      · simp [h, List.isEmpty_iff.mp h]
    | cons y ys ih =>
      simp only [List.foldl_cons, List.find?_cons]
      by_cases ha : acc.isEmpty = true
      · rw [if_pos ha, ih y]
        by_cases hy : y.isEmpty = true
        · simp [hy, ha]
        · have hyf : y.isEmpty = false := Bool.eq_false_iff.mpr hy
          simp [hyf, ha]
      · have haf : acc.isEmpty = false := Bool.eq_false_iff.mpr ha
        rw [if_neg ha, ih acc, haf]
        simp
  rw [hstep, hgen [] xs]
  rfl

theorem polyTime_listFirstNonEmpty (kit : PolyTimeKit) {validElem listFn : Word → Word}
    (hval : TMPolyTime validElem) (hlist : TMPolyTime listFn) :
    TMPolyTime (listFirstNonEmptyWord validElem listFn) := by
  obtain ⟨cl, kl, hbl⟩ := tmpoly_length_bound hlist
  have hstepAcc : TMPolyTime (fun p => if (fst p).isEmpty then sndWord p else fst p) :=
    tmpoly_congr (fun p => by simp only [not_isEmpty_ite_bool])
      (kit.ite (kit.comp kit.isEmpty kit.fst) kit.snd kit.fst)
  refine polyTime_listFoldlGuarded kit hval (kit.const []) hstepAcc hlist
    (polyBound_power cl kl) ?_
  intro x xs hxs _ k _
  have hmem_le : ∀ (a : Word) (ys : List Word), (∀ e ∈ ys, e.length ≤ (listFn x).length) →
      a.length ≤ (listFn x).length →
      (ys.foldl (fun (acc : Word) (e : Word) => if acc.isEmpty then e else acc) a).length ≤
        (listFn x).length := by
    intro a ys hys ha
    induction ys generalizing a with
    | nil => exact ha
    | cons y ys ih =>
      simp only [List.foldl_cons]
      split
      · exact ih y (fun e he => hys e (List.mem_cons_of_mem _ he)) (hys y List.mem_cons_self)
      · exact ih a (fun e he => hys e (List.mem_cons_of_mem _ he)) ha
  have hstep : (fun (a e : Word) =>
      if (fst (pair a e)).isEmpty then sndWord (pair a e) else fst (pair a e)) =
      (fun (a e : Word) => if a.isEmpty then e else a) := by
    funext a e; rw [fst_pair, sndWord_pair]
  rw [hstep]
  refine (hmem_le [] (xs.take k) (fun e he => ?_) (by simp)).trans (hbl x)
  rw [hxs]
  exact mem_length_le_encodeList (enc := id) (List.mem_of_mem_take he)

private def findPivotRowCand (q : Word) : Word :=
  let arg := fst q
  let iU := sndWord q
  let curRowU := fst3 arg
  let colU := snd3 arg
  let matW := thd3 arg
  let entry := listGetWord colU (listGetWord iU matW)
  if (unaryLtWord iU curRowU).isEmpty && (ratEqWord entry (encodeRat 0)).isEmpty then
    true :: iU
  else []

private theorem polyTime_findPivotRowCand (kit : PolyTimeKit) : TMPolyTime findPivotRowCand := by
  let fcur := polyTime_fst3 kit kit.fst
  let fcol := polyTime_snd3 kit kit.fst
  let fmat := polyTime_thd3 kit kit.fst
  let fi := kit.snd
  let fentry := polyTime_listGet kit fcol (polyTime_listGet kit fi fmat)
  let fcond := polyTime_and kit
    (polyTime_not kit (polyTime_unaryLt kit fi fcur))
    (polyTime_not kit (polyTime_ratEq kit fentry (kit.const (encodeRat 0))))
  have hf := kit.ite fcond (kit.comp (kit.cons true) fi) (kit.const [])
  refine tmpoly_congr (fun q => ?_) hf
  unfold findPivotRowCand
  dsimp only [fst3, snd3, thd3]
  cases hb1 : (unaryLtWord (sndWord q) (fst (fst q))).isEmpty <;>
    cases hb2 : (ratEqWord (listGetWord (fst (sndWord (fst q))) (listGetWord (sndWord q) (sndWord (sndWord (fst q))))) (encodeRat 0)).isEmpty <;>
    simp [hb1, hb2]

def findPivotRowWord (mU curRowU colU matW : Word) : Word :=
  listFirstNonEmptyWord (fun _ => [true])
    (fun x => ofFnUnaryWithWord findPivotRowCand (fst x) (sndWord x))
    (pair mU (pair3 curRowU colU matW))

theorem polyTime_findPivotRow (kit : PolyTimeKit) {fm fcur fcol fmat : Word → Word}
    (hm : TMPolyTime fm) (hcur : TMPolyTime fcur) (hcol : TMPolyTime fcol) (hmat : TMPolyTime fmat) :
    TMPolyTime (fun x => findPivotRowWord (fm x) (fcur x) (fcol x) (fmat x)) := by
  have hfn := polyTime_listFirstNonEmpty kit (kit.const [true])
    (polyTime_ofFnUnaryWith2 kit (polyTime_findPivotRowCand kit) kit.fst kit.snd)
  exact kit.comp hfn (kit.pair_fun hm (polyTime_pair3 kit hcur hcol hmat))

theorem findPivotRowWord_eq {m ncols : ℕ} (curRow : ℕ) (c : Fin ncols)
    (M : Matrix (Fin m) (Fin ncols) ℚ) :
    findPivotRowWord (unary m) (unary curRow) (unary c.val) (encodeFinMatrix encodeRat M) =
      match findPivotFin curRow M c with
      | some p => true :: unary p.val
      | none => [] := by
  unfold findPivotRowWord
  have hlist : ofFnUnaryWithWord findPivotRowCand (unary m)
      (pair3 (unary curRow) (unary c.val) (encodeFinMatrix encodeRat M)) =
      encodeList id ((List.finRange m).map (fun p : Fin m =>
        if curRow ≤ p.val ∧ M p c ≠ 0 then true :: unary p.val else [])) := by
    rw [ofFnUnaryWithWord_eq]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro p _
    unfold findPivotRowCand
    dsimp only
    rw [sndWord_pair, fst_pair, fst3_pair3, snd3_pair3, thd3_pair3,
      listGetWord_encodeFinMatrix, listGetWord_encodeFinVec, unaryLtWord_eq,
      ratEqWord_encodeRat]
    by_cases h1 : curRow ≤ p.val <;> by_cases h2 : M p c = 0
    · simp [h1, h2]
    · have h1' : ¬ p.val < curRow := by omega
      simp [h1, h1', h2]
    · have h1' : p.val < curRow := by omega
      simp [h1, h1', h2]
    · have h1' : p.val < curRow := by omega
      simp [h1, h1', h2]
  have hlist' : (fun x => ofFnUnaryWithWord findPivotRowCand (fst x) (sndWord x))
      (pair (unary m) (pair3 (unary curRow) (unary c.val) (encodeFinMatrix encodeRat M))) =
      encodeList id ((List.finRange m).map (fun p : Fin m =>
        if curRow ≤ p.val ∧ M p c ≠ 0 then true :: unary p.val else [])) := by
    dsimp only; rw [fst_pair, sndWord_pair]; exact hlist
  have hfirst := listFirstNonEmptyWord_encodeList (fun _ => [true])
    (fun x => ofFnUnaryWithWord findPivotRowCand (fst x) (sndWord x))
    (pair (unary m) (pair3 (unary curRow) (unary c.val) (encodeFinMatrix encodeRat M)))
    _ hlist' (fun _ _ => rfl)
  rw [hfirst]
  unfold findPivotFin
  rw [List.find?_map]
  have hcomp : ((fun e : Word => !e.isEmpty) ∘ fun p : Fin m =>
      if curRow ≤ p.val ∧ M p c ≠ 0 then true :: unary p.val else []) =
      (fun p : Fin m => decide (curRow ≤ p.val) && decide (M p c ≠ 0)) := by
    ext p
    by_cases h1 : curRow ≤ p.val <;> by_cases h2 : M p c = 0 <;> simp [h1, h2]
  rw [hcomp]
  cases hfind : List.find? (fun p : Fin m => decide (curRow ≤ p.val) && decide (M p c ≠ 0)) (List.finRange m) with
  | none => rfl
  | some p =>
    simp only [Option.map_some, Option.getD_some]
    have hp : curRow ≤ p.val ∧ M p c ≠ 0 := by
      simpa using List.find?_some hfind
    simp [hp]

private def rrefSwapRowsCand (q : Word) : Word :=
  let arg := fst q
  let iU := sndWord q
  let curRowU := fst3 arg
  let pU := snd3 arg
  let matW := thd3 arg
  let i' := if iU == curRowU then pU
            else if iU == pU then curRowU
            else iU
  listGetWord i' matW

private theorem polyTime_rrefSwapRowsCand (kit : PolyTimeKit) : TMPolyTime rrefSwapRowsCand := by
  let fcur := polyTime_fst3 kit kit.fst
  let fp := polyTime_snd3 kit kit.fst
  let fmat := polyTime_thd3 kit kit.fst
  let fi := kit.snd
  let fi' := kit.ite (kit.wordEq fi fcur) fp
    (kit.ite (kit.wordEq fi fp) fcur fi)
  exact tmpoly_congr (fun q => by
    unfold rrefSwapRowsCand; dsimp only; simp only [not_isEmpty_ite_bool])
    (polyTime_listGet kit fi' fmat)

private def rrefScaleRowCand (q : Word) : Word :=
  let arg := fst q
  let jU := sndWord q
  let rowR := fst arg
  let pivW := sndWord arg
  ratDivWord (listGetWord jU rowR) pivW

private theorem polyTime_rrefScaleRowCand (kit : PolyTimeKit) : TMPolyTime rrefScaleRowCand :=
  polyTime_ratDiv kit
    (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst))
    (kit.comp kit.snd kit.fst)

private def rrefElimEntryCand (q : Word) : Word :=
  let arg := fst q
  let jU := sndWord q
  let rowI := fst3 arg
  let fac := snd3 arg
  let rowR := thd3 arg
  ratSubWord (listGetWord jU rowI) (ratMulWord fac (listGetWord jU rowR))

private theorem polyTime_rrefElimEntryCand (kit : PolyTimeKit) : TMPolyTime rrefElimEntryCand :=
  polyTime_ratSub kit
    (polyTime_listGet kit kit.snd (polyTime_fst3 kit kit.fst))
    (polyTime_ratMul kit (polyTime_snd3 kit kit.fst)
      (polyTime_listGet kit kit.snd (polyTime_thd3 kit kit.fst)))

private def rrefElimRowCand (q : Word) : Word :=
  let arg := fst q
  let iU := sndWord q
  let curRowU := fst4 arg
  let colU := snd4 arg
  let ncolsU := thd4 arg
  let rr_mat1 := fth4 arg
  let rowR := fst rr_mat1
  let mat1W := sndWord rr_mat1
  if iU == curRowU then rowR
  else
    let rowI := listGetWord iU mat1W
    let fac := listGetWord colU rowI
    ofFnUnaryWithWord rrefElimEntryCand ncolsU (pair3 rowI fac rowR)

private theorem polyTime_rrefElimRowCand (kit : PolyTimeKit) : TMPolyTime rrefElimRowCand := by
  let fi := kit.snd
  let fcur := polyTime_fst4 kit kit.fst
  let fcol := polyTime_snd4 kit kit.fst
  let fnc := polyTime_thd4 kit kit.fst
  let frr_mat := polyTime_fth4 kit kit.fst
  let frr := kit.comp kit.fst frr_mat
  let fmat1 := kit.comp kit.snd frr_mat
  let frowI := polyTime_listGet kit fi fmat1
  let ffac := polyTime_listGet kit fcol frowI
  let felse := polyTime_ofFnUnaryWith2 kit (polyTime_rrefElimEntryCand kit) fnc
    (polyTime_pair3 kit frowI ffac frr)
  exact tmpoly_congr (fun q => by
    unfold rrefElimRowCand; dsimp only; simp only [not_isEmpty_ite_bool])
    (kit.ite (kit.wordEq fi fcur) frr felse)

def rrefStepWord (s : Word) : Word :=
  let hdr := fst4 s
  let mU := fst3 hdr
  let ncolsU := snd3 hdr
  let colU := thd3 hdr
  let curRowU := snd4 s
  let piv_det := thd4 s
  let pivColsRevW := fst piv_det
  let detAccW := sndWord piv_det
  let matW := fth4 s
  let pivFound := findPivotRowWord mU curRowU colU matW
  if pivFound.isEmpty then
    pair4 (pair3 mU ncolsU (true :: colU)) curRowU (pair pivColsRevW detAccW) matW
  else
    let pU := pivFound.tail
    let mat1W := ofFnUnaryWithWord rrefSwapRowsCand mU (pair3 curRowU pU matW)
    let rowROrig := listGetWord curRowU mat1W
    let pivW := listGetWord colU rowROrig
    let rowRW := ofFnUnaryWithWord rrefScaleRowCand ncolsU (pair rowROrig pivW)
    let det1W := if curRowU == pU then detAccW else ratNegWord detAccW
    let det2W := ratMulWord det1W pivW
    let mat2W := ofFnUnaryWithWord rrefElimRowCand mU (pair4 curRowU colU ncolsU (pair rowRW mat1W))
    pair4 (pair3 mU ncolsU (true :: colU)) (true :: curRowU) (pair (pair colU pivColsRevW) det2W) mat2W

theorem polyTime_rrefStepWord (kit : PolyTimeKit) : TMPolyTime rrefStepWord := by
  let fhdr := polyTime_fst4 kit kit.id
  let fm := polyTime_fst3 kit fhdr
  let fnc := polyTime_snd3 kit fhdr
  let fcol := polyTime_thd3 kit fhdr
  let fcur := polyTime_snd4 kit kit.id
  let fpivdet := polyTime_thd4 kit kit.id
  let fpivRev := kit.comp kit.fst fpivdet
  let fdetAcc := kit.comp kit.snd fpivdet
  let fmat := polyTime_fth4 kit kit.id
  let fpivFound := polyTime_findPivotRow kit fm fcur fcol fmat
  let fp := kit.comp kit.tail fpivFound
  let fmat1 := polyTime_ofFnUnaryWith2 kit (polyTime_rrefSwapRowsCand kit) fm
    (polyTime_pair3 kit fcur fp fmat)
  let frowROrig := polyTime_listGet kit fcur fmat1
  let fpivW := polyTime_listGet kit fcol frowROrig
  let frowRW := polyTime_ofFnUnaryWith2 kit (polyTime_rrefScaleRowCand kit) fnc
    (kit.pair_fun frowROrig fpivW)
  let fdet1 := kit.ite (kit.wordEq fcur fp) fdetAcc (polyTime_ratNeg kit fdetAcc)
  let fdet2 := polyTime_ratMul kit fdet1 fpivW
  let fmat2 := polyTime_ofFnUnaryWith2 kit (polyTime_rrefElimRowCand kit) fm
    (polyTime_pair4 kit fcur fcol fnc (kit.pair_fun frowRW fmat1))
  let fnone := polyTime_pair4 kit (polyTime_pair3 kit fm fnc (kit.comp (kit.cons true) fcol))
    fcur (kit.pair_fun fpivRev fdetAcc) fmat
  let fsome := polyTime_pair4 kit (polyTime_pair3 kit fm fnc (kit.comp (kit.cons true) fcol))
    (kit.comp (kit.cons true) fcur) (kit.pair_fun (kit.pair_fun fcol fpivRev) fdet2) fmat2
  exact tmpoly_congr (fun s => by
    unfold rrefStepWord
    dsimp only
    simp only [not_isEmpty_ite_bool]) (kit.ite (kit.comp kit.isEmpty fpivFound) fnone fsome)

private theorem rrefStepMath_none {m ncols : ℕ} {st : RREFState m ncols} {c : Fin ncols}
    (h : findPivotFin st.curRow st.mat c = none) :
    rrefStepMath st c = st := by
  unfold rrefStepMath
  split
  · rfl
  · rename_i p h'; rw [h] at h'; cases h'

private theorem rrefStepMath_some {m ncols : ℕ} {st : RREFState m ncols} {c : Fin ncols} {p : Fin m}
    (h : findPivotFin st.curRow st.mat c = some p) :
    rrefStepMath st c =
      let hp := findPivotFin_eq_some h
      let r : Fin m := ⟨st.curRow, Nat.lt_of_le_of_lt hp.1 p.isLt⟩
      let mat1 := st.mat.submatrix (Equiv.swap r p) id
      let det1 := if r = p then st.detAcc else -st.detAcc
      let piv := mat1 r c
      let det2 := det1 * piv
      let row_r : Fin ncols → ℚ := fun j => mat1 r j / piv
      let mat2 : Matrix (Fin m) (Fin ncols) ℚ :=
        Matrix.of fun i j => if i = r then row_r j else mat1 i j - mat1 i c * row_r j
      ⟨st.curRow + 1, Nat.lt_of_le_of_lt hp.1 p.isLt, st.pivCols ++ [c],
        by simp [st.pivLen], det2, mat2⟩ := by
  unfold rrefStepMath
  split
  · rename_i h'; rw [h] at h'; cases h'
  · rename_i p' h'; rw [h] at h'; obtain rfl := Option.some.inj h'; rfl

noncomputable def rrefPackState {m ncols : ℕ} (c : ℕ) (st : RREFState m ncols) : Word :=
  pair4 (pair3 (unary m) (unary ncols) (unary c)) (unary st.curRow)
    (pair (encodeList id (st.pivCols.reverse.map (fun j : Fin ncols => unary j.val))) (encodeRat st.detAcc))
    (encodeFinMatrix encodeRat st.mat)

theorem rrefStepWord_spec {m ncols : ℕ} {c : Fin ncols} (st : RREFState m ncols) :
    rrefStepWord (rrefPackState c.val st) = rrefPackState (c.val + 1) (rrefStepMath st c) := by
  unfold rrefStepWord rrefPackState
  dsimp only
  rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4, fst3_pair3, snd3_pair3, thd3_pair3,
    fst_pair, sndWord_pair, findPivotRowWord_eq]
  cases hfind : findPivotFin st.curRow st.mat c with
  | none =>
    rw [rrefStepMath_none hfind]
    have hcons : true :: unary c.val = unary (c.val + 1) := (List.replicate_succ).symm
    simp only [List.isEmpty_nil, ↓reduceIte, hcons]
  | some p =>
    rw [rrefStepMath_some hfind]
    have hp := findPivotFin_eq_some hfind
    let r : Fin m := ⟨st.curRow, Nat.lt_of_le_of_lt hp.1 p.isLt⟩
    let mat1 : Matrix (Fin m) (Fin ncols) ℚ := st.mat.submatrix (Equiv.swap r p) id
    let det1 : ℚ := if r = p then st.detAcc else -st.detAcc
    let piv : ℚ := mat1 r c
    let det2 : ℚ := det1 * piv
    let row_r : Fin ncols → ℚ := fun j => mat1 r j / piv
    let mat2 : Matrix (Fin m) (Fin ncols) ℚ :=
      Matrix.of fun i j => if i = r then row_r j else mat1 i j - mat1 i c * row_r j
    have htail : (true :: unary p.val).tail = unary p.val := rfl
    have hmat1 : ofFnUnaryWithWord rrefSwapRowsCand (unary m)
        (pair3 (unary st.curRow) (unary p.val) (encodeFinMatrix encodeRat st.mat)) =
        encodeFinMatrix encodeRat mat1 := by
      rw [ofFnUnaryWithWord_eq]
      conv_rhs => rw [encodeFinMatrix_eq_finRange]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro i _
      unfold rrefSwapRowsCand
      dsimp only
      rw [sndWord_pair, fst_pair, fst3_pair3, snd3_pair3, thd3_pair3]
      simp only [mat1, Matrix.submatrix_apply, id_eq]
      by_cases hir : i = r <;> by_cases hip : i = p
      · have h1 : i.val = st.curRow := congrArg Fin.val hir
        have heq1 : (unary i.val == unary st.curRow) = true := by rw [h1, beq_self_eq_true]
        rw [if_pos heq1, listGetWord_encodeFinMatrix]
        congr 1; ext j; simp [mat1, hir, hip]
      · have h1 : i.val = st.curRow := congrArg Fin.val hir
        have heq1 : (unary i.val == unary st.curRow) = true := by rw [h1, beq_self_eq_true]
        rw [if_pos heq1, listGetWord_encodeFinMatrix]
        congr 1; ext j; simp [mat1, hir]
      · have h1 : unary i.val ≠ unary st.curRow := fun hu =>
          hir (Fin.ext (by simpa using congrArg List.length hu))
        have h2 : i.val = p.val := congrArg Fin.val hip
        have hne1 : (unary i.val == unary st.curRow) = false := beq_false_of_ne h1
        have heq2 : (unary i.val == unary p.val) = true := by rw [h2, beq_self_eq_true]
        rw [if_neg (by simp [hne1]), if_pos heq2,
          show unary st.curRow = unary r.val from rfl, listGetWord_encodeFinMatrix]
        congr 1; ext j; simp [mat1, hip]
      · have h1 : unary i.val ≠ unary st.curRow := fun hu =>
          hir (Fin.ext (by simpa using congrArg List.length hu))
        have h2 : unary i.val ≠ unary p.val := fun hu =>
          hip (Fin.ext (by simpa using congrArg List.length hu))
        have hne1 : (unary i.val == unary st.curRow) = false := beq_false_of_ne h1
        have hne2 : (unary i.val == unary p.val) = false := beq_false_of_ne h2
        rw [if_neg (by simp [hne1]), if_neg (by simp [hne2]), listGetWord_encodeFinMatrix]
        congr 1; ext j; simp [mat1, Equiv.swap_apply_of_ne_of_ne hir hip]
    have hrow_r_orig : listGetWord (unary st.curRow) (encodeFinMatrix encodeRat mat1) =
        encodeFinVec encodeRat (mat1 r) := by
      have : r.val = st.curRow := rfl
      rw [← this, listGetWord_encodeFinMatrix]
    have hpiv : listGetWord (unary c.val) (encodeFinVec encodeRat (mat1 r)) = encodeRat piv :=
      listGetWord_encodeFinVec (mat1 r) c
    have hrow_rW : ofFnUnaryWithWord rrefScaleRowCand (unary ncols)
        (pair (encodeFinVec encodeRat (mat1 r)) (encodeRat piv)) =
        encodeFinVec encodeRat row_r := by
      rw [ofFnUnaryWithWord_eq]
      conv_rhs => rw [encodeFinVec_eq_finRange]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro j _
      unfold rrefScaleRowCand
      dsimp only
      rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, listGetWord_encodeFinVec, ratDivWord_encodeRat]
    have hdet1 : (if (unary st.curRow == unary p.val) then encodeRat st.detAcc
        else ratNegWord (encodeRat st.detAcc)) = encodeRat det1 := by
      dsimp only [det1]
      by_cases hrp : r = p
      · have : st.curRow = p.val := congrArg Fin.val hrp
        simp [hrp, this]
      · have hne : unary st.curRow ≠ unary p.val := fun hu =>
          hrp (Fin.ext (by simpa using congrArg List.length hu))
        simp [hrp, hne, ratNegWord_encodeRat]
    have hdet2 : ratMulWord (encodeRat det1) (encodeRat piv) = encodeRat det2 :=
      ratMulWord_encodeRat det1 piv
    have hmat2 : ofFnUnaryWithWord rrefElimRowCand (unary m)
        (pair4 (unary st.curRow) (unary c.val) (unary ncols)
          (pair (encodeFinVec encodeRat row_r) (encodeFinMatrix encodeRat mat1))) =
        encodeFinMatrix encodeRat mat2 := by
      rw [ofFnUnaryWithWord_eq]
      conv_rhs => rw [encodeFinMatrix_eq_finRange]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro i _
      unfold rrefElimRowCand
      dsimp only
      rw [sndWord_pair, fst_pair, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4, fst_pair, sndWord_pair]
      by_cases hir : i = r
      · have hr_val : r.val = st.curRow := rfl
        simp [hir, hr_val, mat2, Matrix.of_apply, encodeFinVec_eq_finRange]
      · have hne : unary i.val ≠ unary st.curRow := fun hu =>
          hir (Fin.ext (by simpa using congrArg List.length hu))
        simp only [beq_iff_eq, hne, ↓reduceIte]
        rw [listGetWord_encodeFinMatrix, listGetWord_encodeFinVec, ofFnUnaryWithWord_eq]
        conv_rhs => rw [encodeFinVec_eq_finRange]
        apply congrArg (encodeList id)
        apply List.map_congr_left
        intro j _
        unfold rrefElimEntryCand
        dsimp only
        rw [sndWord_pair, fst_pair, fst3_pair3, snd3_pair3, thd3_pair3,
          listGetWord_encodeFinVec, listGetWord_encodeFinVec, ratMulWord_encodeRat, ratSubWord_encodeRat]
        simp [mat2, hir]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, htail]
    rw [hmat1, hrow_r_orig, hpiv, hrow_rW, hdet1, hdet2, hmat2]
    have hcons1 : true :: unary c.val = unary (c.val + 1) := (List.replicate_succ).symm
    have hcons2 : true :: unary st.curRow = unary (st.curRow + 1) := (List.replicate_succ).symm
    rw [hcons1, hcons2]
    simp only [List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons,
      encodeList_cons, id_eq]
    rfl

def rrefValidInput (wm wn wlimit wM : Word) : Bool :=
  !(isValidRatMatrixWord wm wn wM).isEmpty &&
    !(isValidUnaryWord wlimit).isEmpty &&
    (unaryLtWord wn wlimit).isEmpty

private def rrefBadInit : Word :=
  pair4 (pair3 [] [] []) [] (pair [] (encodeRat 1)) []

private theorem rrefStepWord_badInit_iter (i : ℕ) :
    (rrefStepWord^[i]) rrefBadInit = pair4 (pair3 [] [] (unary i)) [] (pair [] (encodeRat 1)) [] := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold rrefStepWord
    dsimp only
    rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4, fst3_pair3, snd3_pair3, thd3_pair3,
      fst_pair, sndWord_pair]
    have hfind0 : findPivotRowWord [] [] (unary i) [] = [] := by
      unfold findPivotRowWord
      have h0 : (fun x => ofFnUnaryWithWord findPivotRowCand (fst x) (sndWord x))
          (pair [] (pair3 [] (unary i) [])) = encodeList id [] := by
        dsimp only
        rw [fst_pair, sndWord_pair]
        change ofFnUnaryWithWord findPivotRowCand (unary 0) (pair3 [] (unary i) []) = encodeList id []
        rw [ofFnUnaryWithWord_eq]
        rfl
      rw [listFirstNonEmptyWord_encodeList (fun _ => [true])
        (fun x => ofFnUnaryWithWord findPivotRowCand (fst x) (sndWord x))
        (pair [] (pair3 [] (unary i) [])) _ h0 (fun _ h => by simp at h)]
      rfl
    rw [hfind0]
    have hcons : true :: unary i = unary (i + 1) := (List.replicate_succ).symm
    simp only [List.isEmpty_nil, ↓reduceIte, hcons]

private def ratRREFStatePacked (x : Word) : Word :=
  let wm := fst4 x
  let wn := snd4 x
  let wlimit := thd4 x
  let wM := fth4 x
  if rrefValidInput wm wn wlimit wM then
    (rrefStepWord^[wlimit.length]) (pair4 (pair3 wm wn []) [] (pair [] (encodeRat 1)) wM)
  else []

def ratRREFStateWord (wm wn wlimit wM : Word) : Word :=
  ratRREFStatePacked (pair4 wm wn wlimit wM)

private theorem rrefRunMath_foldl_eq {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ)
    (limit : ℕ) (hlim : limit ≤ ncols) :
    rrefRunMath A limit =
      (List.finRange limit).foldl
        (fun st (c : Fin limit) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt hlim⟩)
        (rrefInitMath A) := by
  unfold rrefRunMath
  have hgen : ∀ a b (h : a = b) (ha : a ≤ ncols) (hb : b ≤ ncols),
      (List.finRange a).foldl
        (fun st (c : Fin a) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt ha⟩)
        (rrefInitMath A) =
      (List.finRange b).foldl
        (fun st (c : Fin b) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt hb⟩)
        (rrefInitMath A) := by
    intro a b h _ _; subst h; rfl
  exact hgen (min limit ncols) limit (min_eq_left hlim) (Nat.min_le_right _ _) hlim

theorem ratRREFStateWord_encodeFinMatrix {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ)
    {limit : ℕ} (hlim : limit ≤ ncols) :
    ratRREFStateWord (unary m) (unary ncols) (unary limit) (encodeFinMatrix encodeRat A) =
      rrefPackState limit (rrefRunMath A limit) := by
  unfold ratRREFStateWord ratRREFStatePacked
  rw [fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4]
  have hval : rrefValidInput (unary m) (unary ncols) (unary limit) (encodeFinMatrix encodeRat A) = true := by
    unfold rrefValidInput
    have h1 := (isValidRatMatrixWord_iff m ncols (encodeFinMatrix encodeRat A)).mpr ⟨A, rfl⟩
    have h2 : (!(isValidUnaryWord (unary limit)).isEmpty) = true :=
      (isValidUnaryWord_eq_true_iff _).mpr (by simp)
    have h3 : (unaryLtWord (unary ncols) (unary limit)).isEmpty = true := by
      rw [unaryLtWord_eq]
      simp [Nat.not_lt.mpr hlim]
    simp [h1, h2, h3]
  rw [if_pos hval, length_unary, rrefRunMath_foldl_eq A limit hlim]
  suffices hgen : ∀ k (hk : k ≤ limit),
      (rrefStepWord^[k]) (pair4 (pair3 (unary m) (unary ncols) []) [] (pair [] (encodeRat 1))
        (encodeFinMatrix encodeRat A)) =
        rrefPackState k ((List.finRange k).foldl
          (fun st (c : Fin k) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk.trans hlim)⟩)
          (rrefInitMath A)) from hgen limit le_rfl
  intro k hk
  induction k with
  | zero =>
    simp [rrefPackState, rrefInitMath, unary]
  | succ k ih =>
    have hk_le : k ≤ limit := Nat.le_of_lt hk
    rw [Function.iterate_succ_apply', ih hk_le,
      rrefStepWord_spec (c := ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans hlim)⟩)]
    rw [List.finRange_succ_last, List.foldl_concat]
    have hcast : ((List.finRange k).map Fin.castSucc).foldl
        (fun st (c : Fin (k + 1)) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk.trans hlim)⟩)
        (rrefInitMath A) =
        (List.finRange k).foldl
          (fun st (c : Fin k) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk_le.trans hlim)⟩)
          (rrefInitMath A) := by
      rw [List.foldl_map]; rfl
    rw [hcast]
    rfl

private theorem eq_unary_of_isValidUnary {w : Word}
    (h : (!(isValidUnaryWord w).isEmpty) = true) : ∃ n, w = unary n := by
  have hsome := (isValidUnaryWord_eq_true_iff w).mp h
  cases hdec : decodeUnary w with
  | none => simp [hdec] at hsome
  | some n =>
    unfold decodeUnary at hdec
    split at hdec
    · rename_i hall
      obtain rfl := Option.some.inj hdec
      exact ⟨w.length, List.eq_replicate_iff.mpr ⟨rfl, fun b hb => by simpa using (List.all_eq_true.mp hall) b hb⟩⟩
    · cases hdec

private theorem polyTime_ratRREFStatePacked (kit : PolyTimeKit) :
    TMPolyTime ratRREFStatePacked := by
  let fwm := polyTime_fst4 kit kit.id
  let fwn := polyTime_snd4 kit kit.id
  let fwlim := polyTime_thd4 kit kit.id
  let fwM := polyTime_fth4 kit kit.id
  have hok : TMPolyTime (fun x => boolWord (rrefValidInput (fst4 x) (snd4 x) (thd4 x) (fth4 x))) := by
    have h1 := polyTime_isValidRatMatrix kit fwm fwn fwM
    have h2 := polyTime_isValidUnary kit fwlim
    have h3 := polyTime_not kit (polyTime_unaryLt kit fwn fwlim)
    refine tmpoly_congr (fun x => ?_) (polyTime_and kit (polyTime_and kit h1 h2) h3)
    unfold rrefValidInput
    simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord]
    cases b1 : (isValidRatMatrixWord (fst4 x) (snd4 x) (fth4 x)).isEmpty <;>
      cases b2 : (isValidUnaryWord (thd4 x)).isEmpty <;>
      cases b3 : (unaryLtWord (snd4 x) (thd4 x)).isEmpty <;>
      simp [boolWord, b1, b2, b3]
  let goodInit : Word → Word := fun x =>
    pair4 (pair3 (fst4 x) (snd4 x) []) [] (pair [] (encodeRat 1)) (fth4 x)
  have hgoodInit : TMPolyTime goodInit :=
    polyTime_pair4 kit (polyTime_pair3 kit fwm fwn (kit.const [])) (kit.const [])
      (kit.pair_fun (kit.const []) (kit.const (encodeRat 1))) fwM
  let initFn : Word → Word := fun x =>
    if rrefValidInput (fst4 x) (snd4 x) (thd4 x) (fth4 x) then goodInit x else rrefBadInit
  have hinitFn : TMPolyTime initFn := by
    refine tmpoly_congr (fun x => ?_) (kit.ite hok hgoodInit (kit.const rrefBadInit))
    cases h : rrefValidInput (fst4 x) (snd4 x) (thd4 x) (fth4 x) <;> simp [boolWord, h, initFn]
  let Bfn : ℕ → ℕ := fun n => 6 * ((n + 1) * (n + 1) * (n + 1)) + 7
  have hBfn : TMPolyBound Bfn :=
    polyBound_addConst (polyBound_constMul 6
      (polyBound_mul (polyBound_mul (polyBound_addConst polyBound_id 1) (polyBound_addConst polyBound_id 1))
        (polyBound_addConst polyBound_id 1))) 7
  let matBound : ℕ → ℕ := fun n => n * (2 * (n * (2 * Bfn n + 2)) + 2)
  have hmatBound : TMPolyBound matBound :=
    polyBound_mul polyBound_id
      (polyBound_addConst (polyBound_constMul 2
        (polyBound_mul polyBound_id (polyBound_addConst (polyBound_constMul 2 hBfn) 2))) 2)
  let pivBound : ℕ → ℕ := fun n => n * (2 * n + 2)
  have hpivBound : TMPolyBound pivBound :=
    polyBound_mul polyBound_id (polyBound_addConst (polyBound_constMul 2 polyBound_id) 2)
  let totalBound : ℕ → ℕ := fun n =>
    2 * (6 * n + 6) + 2 * n + 2 * (2 * pivBound n + Bfn n + 2) + matBound n + 100
  have htotalBound : TMPolyBound totalBound :=
    polyBound_addConst
      (polyBound_add
        (polyBound_add
          (polyBound_add (polyBound_constMul 2 (polyBound_addConst (polyBound_constMul 6 polyBound_id) 6))
            (polyBound_constMul 2 polyBound_id))
          (polyBound_constMul 2 (polyBound_addConst (polyBound_add (polyBound_constMul 2 hpivBound) hBfn) 2)))
        hmatBound) 100
  have hloop : TMPolyTime (fun x => (rrefStepWord^[(thd4 x).length]) (initFn x)) := by
    refine kit.boundedLoop hinitFn (polyTime_rrefStepWord kit) (kit.comp kit.unaryLen fwlim)
      htotalBound ?_
    intro x i hi
    by_cases hval : rrefValidInput (fst4 x) (snd4 x) (thd4 x) (fth4 x) = true
    · simp only [initFn, if_pos hval]
      have hparts := hval
      unfold rrefValidInput at hparts
      simp only [Bool.and_eq_true] at hparts
      obtain ⟨⟨hmat_ok, hlim_ok⟩, hlt_ok⟩ := hparts
      have hmat_ok' := hmat_ok
      unfold isValidRatMatrixWord at hmat_ok'
      simp only [not_isEmpty_boolWord, Bool.and_eq_true, Bool.and_assoc] at hmat_ok'
      rcases hmat_ok' with ⟨hm_ok, hn_ok, _⟩
      obtain ⟨m, hwm⟩ := eq_unary_of_isValidUnary hm_ok
      obtain ⟨ncols, hwn⟩ := eq_unary_of_isValidUnary hn_ok
      rw [hwm, hwn] at hmat_ok
      obtain ⟨A, hwM⟩ := (isValidRatMatrixWord_iff m ncols (fth4 x)).mp hmat_ok
      obtain ⟨limit, hwlim⟩ := eq_unary_of_isValidUnary hlim_ok
      have hlim_le : limit ≤ ncols := by
        rw [hwn, hwlim, unaryLtWord_eq] at hlt_ok
        by_contra hlt
        have hlt' : ncols < limit := Nat.lt_of_not_le hlt
        simp [boolWord, hlt'] at hlt_ok
      have hi_le : i ≤ limit := by rw [hwlim, length_unary] at hi; exact hi
      have hrun : (rrefStepWord^[i]) (goodInit x) = rrefPackState i (rrefRunMath A i) := by
        dsimp only [goodInit]
        rw [hwm, hwn, hwM, rrefRunMath_foldl_eq A i (hi_le.trans hlim_le)]
        suffices hgen : ∀ k (hk : k ≤ i),
            (rrefStepWord^[k]) (pair4 (pair3 (unary m) (unary ncols) []) [] (pair [] (encodeRat 1))
              (encodeFinMatrix encodeRat A)) =
              rrefPackState k ((List.finRange k).foldl
                (fun st (c : Fin k) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk.trans (hi_le.trans hlim_le))⟩)
                (rrefInitMath A)) from hgen i le_rfl
        intro k hk
        induction k with
        | zero => simp [rrefPackState, rrefInitMath, unary]
        | succ k ih =>
          have hk_le : k ≤ i := Nat.le_of_lt hk
          rw [Function.iterate_succ_apply', ih hk_le,
            rrefStepWord_spec (c := ⟨k, lt_of_lt_of_le (Nat.lt_succ_self k) (hk.trans (hi_le.trans hlim_le))⟩)]
          rw [List.finRange_succ_last, List.foldl_concat]
          have hcast : ((List.finRange k).map Fin.castSucc).foldl
              (fun st (c : Fin (k + 1)) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk.trans (hi_le.trans hlim_le))⟩)
              (rrefInitMath A) =
              (List.finRange k).foldl
                (fun st (c : Fin k) => rrefStepMath st ⟨c.val, lt_of_lt_of_le c.isLt (hk_le.trans (hi_le.trans hlim_le))⟩)
                (rrefInitMath A) := by
            rw [List.foldl_map]; rfl
          rw [hcast]; rfl
      rw [hrun]
      set st := rrefRunMath A i
      have hm_x : m ≤ x.length := by
        have := length_fst_le x; change (fst4 x).length ≤ x.length at this
        rw [hwm, length_unary] at this; exact this
      have hn_x : ncols ≤ x.length := by
        have := (length_fst_le _).trans (length_sndWord_le x)
        change (snd4 x).length ≤ x.length at this
        rw [hwn, length_unary] at this; exact this
      have hlim_x : limit ≤ x.length := by
        have := (length_fst_le _).trans ((length_sndWord_le _).trans (length_sndWord_le x))
        change (thd4 x).length ≤ x.length at this
        rw [hwlim, length_unary] at this; exact this
      have hM_x : (encodeFinMatrix encodeRat A).length ≤ x.length := by
        have := (length_sndWord_le _).trans ((length_sndWord_le _).trans (length_sndWord_le x))
        change (fth4 x).length ≤ x.length at this
        rw [hwM] at this; exact this
      have hL : ∀ r c, (encodeRat (A r c)).length ≤ x.length := fun r c =>
        (mem_length_le_encodeFinMatrix A r c).trans hM_x
      have hed := edmonds_rref_bound A hL i
      have hd_le : min m ncols + 1 ≤ x.length + 1 :=
        Nat.succ_le_succ ((min_le_left m ncols).trans hm_x)
      have hB_mon : 6 * ((min m ncols + 1) * (min m ncols + 1) * (x.length + 1)) + 7 ≤ Bfn x.length := by
        dsimp only [Bfn]
        have hmul : (min m ncols + 1) * (min m ncols + 1) ≤ (x.length + 1) * (x.length + 1) :=
          Nat.mul_le_mul hd_le hd_le
        have hmul3 : (min m ncols + 1) * (min m ncols + 1) * (x.length + 1) ≤
            (x.length + 1) * (x.length + 1) * (x.length + 1) :=
          Nat.mul_le_mul_right _ hmul
        omega
      have hentry_B : ∀ r c, (encodeRat (st.mat r c)).length ≤ Bfn x.length := fun r c =>
        (hed.1 r c).trans hB_mon
      have hdet_B : (encodeRat st.detAcc).length ≤ Bfn x.length :=
        hed.2.trans hB_mon
      have hhdr_le : (pair3 (unary m) (unary ncols) (unary i)).length ≤ 6 * x.length + 6 := by
        rw [length_pair3, length_unary, length_unary, length_unary]
        omega
      have hcur_le : (unary st.curRow).length ≤ x.length := by
        rw [length_unary]; exact st.curRow_le.trans hm_x
      have hpiv_le : (encodeList id (st.pivCols.reverse.map (fun j : Fin ncols => unary j.val))).length ≤
          pivBound x.length := by
        have hlen_list : (st.pivCols.reverse.map (fun j : Fin ncols => unary j.val)).length ≤ x.length := by
          simp only [List.length_map, List.length_reverse, st.pivLen]
          exact st.curRow_le.trans hm_x
        have hmem_piv : ∀ e ∈ st.pivCols.reverse.map (fun j : Fin ncols => unary j.val),
            e.length ≤ x.length := by
          intro e he
          rw [List.mem_map] at he
          obtain ⟨j, _, rfl⟩ := he
          rw [length_unary]
          exact j.isLt.le.trans hn_x
        exact (length_encodeList_le (enc := id) hmem_piv).trans (Nat.mul_le_mul_right _ hlen_list)
      have hmat_le : (encodeFinMatrix encodeRat st.mat).length ≤ matBound x.length := by
        rw [encodeFinMatrix_eq_finRange]
        have hlen_rows : ((List.finRange m).map (fun r : Fin m => encodeFinVec encodeRat (st.mat r))).length ≤
            x.length := by
          simp [hm_x]
        have hrow_le : ∀ rW ∈ (List.finRange m).map (fun r : Fin m => encodeFinVec encodeRat (st.mat r)),
            rW.length ≤ x.length * (2 * Bfn x.length + 2) := by
          intro rW hrW
          rw [List.mem_map] at hrW
          obtain ⟨r, _, rfl⟩ := hrW
          rw [encodeFinVec_eq_finRange]
          have hlen_cols : ((List.finRange ncols).map (fun c : Fin ncols => encodeRat (st.mat r c))).length ≤
              x.length := by simp [hn_x]
          have hcol_le : ∀ e ∈ (List.finRange ncols).map (fun c : Fin ncols => encodeRat (st.mat r c)),
              e.length ≤ Bfn x.length := by
            intro e he
            rw [List.mem_map] at he
            obtain ⟨c, _, rfl⟩ := he
            exact hentry_B r c
          exact (length_encodeList_le (enc := id) hcol_le).trans (Nat.mul_le_mul_right _ hlen_cols)
        exact (length_encodeList_le (enc := id) hrow_le).trans (Nat.mul_le_mul_right _ hlen_rows)
      have hpivdet_le : (pair (encodeList id (st.pivCols.reverse.map (fun j : Fin ncols => unary j.val)))
          (encodeRat st.detAcc)).length ≤ 2 * pivBound x.length + Bfn x.length + 2 := by
        rw [length_pair]
        omega
      have hlen_p4 := length_pair4 (pair3 (unary m) (unary ncols) (unary i)) (unary st.curRow)
        (pair (encodeList id (st.pivCols.reverse.map (fun j : Fin ncols => unary j.val)))
          (encodeRat st.detAcc))
        (encodeFinMatrix encodeRat st.mat)
      unfold rrefPackState
      rw [hlen_p4]
      dsimp only [totalBound]
      omega
    · have hvalf : rrefValidInput (fst4 x) (snd4 x) (thd4 x) (fth4 x) = false :=
        Bool.eq_false_iff.mpr hval
      simp only [initFn, hvalf, Bool.false_eq_true, ↓reduceIte]
      rw [rrefStepWord_badInit_iter, length_pair4, length_pair3, length_pair, length_unary]
      have hlim_x : (thd4 x).length ≤ x.length := by
        dsimp only [thd4]
        exact (length_fst_le _).trans ((length_sndWord_le _).trans (length_sndWord_le x))
      have hi_x : i ≤ x.length := hi.trans hlim_x
      have hlen1 : (encodeRat 1).length ≤ 20 := by decide
      simp only [List.length_nil]
      dsimp only [totalBound]
      omega
  refine tmpoly_congr (fun x => ?_) (kit.ite hok hloop (kit.const []))
  unfold ratRREFStatePacked
  cases h : rrefValidInput (fst4 x) (snd4 x) (thd4 x) (fth4 x) <;>
    simp [boolWord, h, initFn, goodInit]

theorem polyTime_ratRREFState (kit : PolyTimeKit) {fm fn flimit fM : Word → Word}
    (hm : TMPolyTime fm) (hn : TMPolyTime fn) (hlim : TMPolyTime flimit) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => ratRREFStateWord (fm x) (fn x) (flimit x) (fM x)) :=
  kit.comp (polyTime_ratRREFStatePacked kit) (polyTime_pair4 kit hm hn hlim hM)

def ratRREFWord (wm wn wM : Word) : Word :=
  if !(isValidRatMatrixWord wm wn wM).isEmpty then
    let s := ratRREFStateWord wm wn wn wM
    pair3 (snd4 s) (listRevWord (fst (thd4 s))) (fth4 s)
  else []

theorem ratRREFWord_encodeFinMatrix {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ) :
    ratRREFWord (unary m) (unary ncols) (encodeFinMatrix encodeRat A) =
      let st := rrefRunMath A ncols
      pair3 (unary st.curRow) (encodeList id (st.pivCols.map (fun c => unary c.val)))
        (encodeFinMatrix encodeRat st.mat) := by
  unfold ratRREFWord
  have hok : (!(isValidRatMatrixWord (unary m) (unary ncols) (encodeFinMatrix encodeRat A)).isEmpty) = true := by
    rw [isValidRatMatrixWord_iff]; exact ⟨A, rfl⟩
  rw [if_pos hok, ratRREFStateWord_encodeFinMatrix A le_rfl]
  dsimp only
  unfold rrefPackState
  rw [snd4_pair4, thd4_pair4, fth4_pair4, fst_pair, listRevWord_encodeList]
  simp

theorem polyTime_ratRREF (kit : PolyTimeKit) {fm fn fM : Word → Word}
    (hm : TMPolyTime fm) (hn : TMPolyTime fn) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => ratRREFWord (fm x) (fn x) (fM x)) := by
  let fs := polyTime_ratRREFState kit hm hn hn hM
  let fres := polyTime_pair3 kit (polyTime_snd4 kit fs)
    (polyTime_listRev kit (kit.comp kit.fst (polyTime_thd4 kit fs)))
    (polyTime_fth4 kit fs)
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (polyTime_isValidRatMatrix kit hm hn hM) fres (kit.const []))
  unfold ratRREFWord
  rfl

def ratRankWord (wm wn wM : Word) : Word :=
  if !(isValidRatMatrixWord wm wn wM).isEmpty then
    snd4 (ratRREFStateWord wm wn wn wM)
  else []

theorem ratRankWord_encodeFinMatrix {m ncols : ℕ} (A : Matrix (Fin m) (Fin ncols) ℚ) :
    ratRankWord (unary m) (unary ncols) (encodeFinMatrix encodeRat A) = unary A.rank := by
  unfold ratRankWord
  have hok : (!(isValidRatMatrixWord (unary m) (unary ncols) (encodeFinMatrix encodeRat A)).isEmpty) = true := by
    rw [isValidRatMatrixWord_iff]; exact ⟨A, rfl⟩
  rw [if_pos hok, ratRREFStateWord_encodeFinMatrix A le_rfl]
  unfold rrefPackState
  rw [snd4_pair4, rrefRunMath_rank A]

theorem polyTime_ratRank (kit : PolyTimeKit) {fm fn fM : Word → Word}
    (hm : TMPolyTime fm) (hn : TMPolyTime fn) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => ratRankWord (fm x) (fn x) (fM x)) := by
  let fs := polyTime_ratRREFState kit hm hn hn hM
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (polyTime_isValidRatMatrix kit hm hn hM)
      (polyTime_snd4 kit fs) (kit.const []))
  unfold ratRankWord
  rfl

def ratDetWord (wn wM : Word) : Word :=
  if !(isValidRatMatrixWord wn wn wM).isEmpty then
    let s := ratRREFStateWord wn wn wn wM
    if snd4 s == wn then sndWord (thd4 s) else encodeRat 0
  else encodeRat 0

theorem ratDetWord_encodeFinMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    ratDetWord (unary n) (encodeFinMatrix encodeRat A) = encodeRat A.det := by
  unfold ratDetWord
  have hok : (!(isValidRatMatrixWord (unary n) (unary n) (encodeFinMatrix encodeRat A)).isEmpty) = true := by
    rw [isValidRatMatrixWord_iff]; exact ⟨A, rfl⟩
  rw [if_pos hok, ratRREFStateWord_encodeFinMatrix A le_rfl]
  dsimp only
  unfold rrefPackState
  rw [snd4_pair4, thd4_pair4, sndWord_pair, rrefRunMath_det A]
  by_cases hfull : (rrefRunMath A n).curRow = n
  · simp [hfull]
  · have hne : unary (rrefRunMath A n).curRow ≠ unary n := fun hu =>
      hfull (by simpa using congrArg List.length hu)
    simp [hfull, hne]

theorem polyTime_ratDet (kit : PolyTimeKit) {fn fM : Word → Word}
    (hn : TMPolyTime fn) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => ratDetWord (fn x) (fM x)) := by
  let fs := polyTime_ratRREFState kit hn hn hn hM
  let finner := kit.ite (kit.wordEq (polyTime_snd4 kit fs) hn)
    (kit.comp kit.snd (polyTime_thd4 kit fs)) (kit.const (encodeRat 0))
  refine tmpoly_congr (fun x => ?_)
    (kit.ite (polyTime_isValidRatMatrix kit hn hn hM)
      finner (kit.const (encodeRat 0)))
  unfold ratDetWord
  dsimp only
  simp only [not_isEmpty_ite_bool]

def intDetWord (wn wM : Word) : Word :=
  fst (ratDetWord wn (listMapWord (listMapWord (fun wz => pair wz [true])) wM))

theorem intDetWord_encodeFinMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    intDetWord (unary n) (encodeFinMatrix encodeInt A) = encodeInt A.det := by
  unfold intDetWord
  have hmap : listMapWord (listMapWord (fun wz => pair wz [true])) (encodeFinMatrix encodeInt A) =
      encodeFinMatrix encodeRat (A.map (Int.cast : ℤ → ℚ)) := by
    rw [encodeFinMatrix_eq_encodeList_id, encodeFinMatrix_eq_encodeList_id, listMapWord_encodeList,
      List.map_ofFn]
    apply congrArg (encodeList id)
    apply List.ext_getElem
    · simp
    · intro i hi _
      simp only [List.getElem_map, List.getElem_ofFn, List.length_map, List.length_ofFn, Fin.coe_cast,
        Function.comp_apply]
      rw [listMapWord_encodeList, List.map_ofFn]
      apply congrArg (encodeList id)
      apply List.ext_getElem
      · simp
      · intro j hj _
        simp [encodeRat, encodeNat, natToBits]
  rw [hmap, ratDetWord_encodeFinMatrix]
  have hdet : (A.map (Int.cast : ℤ → ℚ)).det = (A.det : ℚ) :=
    (RingHom.map_det (Int.castRingHom ℚ) A).symm
  rw [hdet]
  simp [encodeRat, fst_pair]

theorem polyTime_intDet (kit : PolyTimeKit) {fn fM : Word → Word}
    (hn : TMPolyTime fn) (hM : TMPolyTime fM) :
    TMPolyTime (fun x => intDetWord (fn x) (fM x)) := by
  let frow : Word → Word := listMapWord (fun wz => pair wz [true])
  have hrow : TMPolyTime frow :=
    polyTime_listMap kit (kit.pair_fun kit.id (kit.const [true])) kit.id
  let fmatQ : Word → Word := fun x => listMapWord frow (fM x)
  have hmatQ : TMPolyTime fmatQ := polyTime_listMap kit hrow hM
  exact kit.comp kit.fst (polyTime_ratDet kit hn hmatQ)

private def ratSolveAugRowCand (q : Word) : Word :=
  let wA := fst (fst q)
  let wb := sndWord (fst q)
  let iU := sndWord q
  listRevWord (pair (listGetWord iU wb) (listRevWord (listGetWord iU wA)))

private theorem polyTime_ratSolveAugRowCand (kit : PolyTimeKit) : TMPolyTime ratSolveAugRowCand :=
  polyTime_listRev kit
    (kit.pair_fun (polyTime_listGet kit kit.snd (kit.comp kit.snd kit.fst))
      (polyTime_listRev kit (polyTime_listGet kit kit.snd (kit.comp kit.fst kit.fst))))

private def ratSolveBadRowCand (q : Word) : Word :=
  let arg := fst q
  let iU := sndWord q
  let curRowU := fst3 arg
  let wn := snd3 arg
  let matW := thd3 arg
  if (unaryLtWord iU curRowU).isEmpty &&
     (ratEqWord (listGetWord wn (listGetWord iU matW)) (encodeRat 0)).isEmpty then
    [true]
  else []

private theorem polyTime_ratSolveBadRowCand (kit : PolyTimeKit) : TMPolyTime ratSolveBadRowCand := by
  let fcur := polyTime_fst3 kit kit.fst
  let fn := polyTime_snd3 kit kit.fst
  let fmat := polyTime_thd3 kit kit.fst
  let fi := kit.snd
  let fentry := polyTime_listGet kit fn (polyTime_listGet kit fi fmat)
  let fcond := polyTime_and kit
    (polyTime_not kit (polyTime_unaryLt kit fi fcur))
    (polyTime_not kit (polyTime_ratEq kit fentry (kit.const (encodeRat 0))))
  refine tmpoly_congr (fun q => ?_) (kit.ite fcond (kit.const [true]) (kit.const []))
  unfold ratSolveBadRowCand
  dsimp only [fst3, snd3, thd3]
  cases hb1 : (unaryLtWord (sndWord q) (fst (fst q))).isEmpty <;>
    cases hb2 : (ratEqWord (listGetWord (fst (sndWord (fst q))) (listGetWord (sndWord q) (sndWord (sndWord (fst q))))) (encodeRat 0)).isEmpty <;>
    simp [hb1, hb2]

private def ratSolvePivotEntryCand (q : Word) : Word :=
  let arg := fst q
  let sU := sndWord q
  let jU := fst4 arg
  let pivColsU := snd4 arg
  let wn := thd4 arg
  let matW := fth4 arg
  if listGetWord sU pivColsU == jU then
    true :: listGetWord wn (listGetWord sU matW)
  else []

private theorem polyTime_ratSolvePivotEntryCand (kit : PolyTimeKit) :
    TMPolyTime ratSolvePivotEntryCand := by
  let fj := polyTime_fst4 kit kit.fst
  let fpiv := polyTime_snd4 kit kit.fst
  let fn := polyTime_thd4 kit kit.fst
  let fmat := polyTime_fth4 kit kit.fst
  let fs := kit.snd
  let fcond := kit.wordEq (polyTime_listGet kit fs fpiv) fj
  let fval := kit.comp (kit.cons true) (polyTime_listGet kit fn (polyTime_listGet kit fs fmat))
  exact tmpoly_congr (fun q => by
    unfold ratSolvePivotEntryCand; dsimp only; simp only [not_isEmpty_ite_bool])
    (kit.ite fcond fval (kit.const []))

private def ratSolveExtractEntryCand (q : Word) : Word :=
  let arg := fst q
  let jU := sndWord q
  let curRowU := fst4 arg
  let pivColsU := snd4 arg
  let wn := thd4 arg
  let matW := fth4 arg
  let found := listFirstNonEmptyWord (fun _ => [true])
    (fun x => ofFnUnaryWithWord ratSolvePivotEntryCand (fst x) (sndWord x))
    (pair curRowU (pair4 jU pivColsU wn matW))
  if found.isEmpty then encodeRat 0 else found.tail

private theorem polyTime_ratSolveExtractEntryCand (kit : PolyTimeKit) :
    TMPolyTime ratSolveExtractEntryCand := by
  let fcur := polyTime_fst4 kit kit.fst
  let fpiv := polyTime_snd4 kit kit.fst
  let fn := polyTime_thd4 kit kit.fst
  let fmat := polyTime_fth4 kit kit.fst
  let fj := kit.snd
  let fsearch := polyTime_listFirstNonEmpty kit (kit.const [true])
    (polyTime_ofFnUnaryWith2 kit (polyTime_ratSolvePivotEntryCand kit) kit.fst kit.snd)
  let ffound := kit.comp fsearch (kit.pair_fun fcur (polyTime_pair4 kit fj fpiv fn fmat))
  exact tmpoly_congr (fun q => by
    unfold ratSolveExtractEntryCand; dsimp only; simp only [not_isEmpty_ite_bool])
    (kit.ite (kit.comp kit.isEmpty ffound) (kit.const (encodeRat 0)) (kit.comp kit.tail ffound))

def ratSolveLinearWord (wm wn wA wb : Word) : Word :=
  if !(isValidRatMatrixWord wm wn wA).isEmpty &&
     !(isValidListWord isValidRatWord wb).isEmpty &&
     (listLengthUnaryWord wb == wm) then
    let augW := ofFnUnaryWithWord ratSolveAugRowCand wm (pair wA wb)
    let s := ratRREFStateWord wm (true :: wn) wn augW
    let curRowU := snd4 s
    let pivColsU := listRevWord (fst (thd4 s))
    let matW := fth4 s
    let badRows := ofFnUnaryWithWord ratSolveBadRowCand wm (pair3 curRowU wn matW)
    if badRows == ofFnUnaryWord (fun _ => []) wm then
      let xW := ofFnUnaryWithWord ratSolveExtractEntryCand wn (pair4 curRowU pivColsU wn matW)
      pair [true] xW
    else []
  else []

theorem ratSolveLinearWord_encodeFinMatrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ)
    (b : Fin m → ℚ) :
    ratSolveLinearWord (unary m) (unary n) (encodeFinMatrix encodeRat A) (encodeFinVec encodeRat b) =
      match rrefSolveFromAug A b with
      | some x => pair [true] (encodeFinVec encodeRat x)
      | none => [] := by
  unfold ratSolveLinearWord
  have hA_ok : (!(isValidRatMatrixWord (unary m) (unary n) (encodeFinMatrix encodeRat A)).isEmpty) = true := by
    rw [isValidRatMatrixWord_iff]; exact ⟨A, rfl⟩
  have hb_ok : (!(isValidListWord isValidRatWord (encodeFinVec encodeRat b)).isEmpty) = true := by
    rw [encodeFinVec_eq_encodeList_id, isValidListWord_eq_true_iff]
    refine ⟨_, rfl, fun e he => ?_⟩
    rw [List.mem_ofFn] at he; obtain ⟨i, rfl⟩ := he
    exact (isValidRatWord_eq_true_iff _).mpr (by simp)
  have hlen_ok : listLengthUnaryWord (encodeFinVec encodeRat b) = unary m := by
    rw [encodeFinVec_eq_encodeList_id, listLengthUnaryWord_encodeList, List.length_ofFn]
  rw [if_pos (by simp [hA_ok, hb_ok, hlen_ok])]
  dsimp only
  let Aug : Matrix (Fin m) (Fin (n + 1)) ℚ :=
    Matrix.of fun i j => if hj : j.val < n then A i ⟨j.val, hj⟩ else b i
  have haugW : ofFnUnaryWithWord ratSolveAugRowCand (unary m)
      (pair (encodeFinMatrix encodeRat A) (encodeFinVec encodeRat b)) =
      encodeFinMatrix encodeRat Aug := by
    rw [ofFnUnaryWithWord_eq]
    conv_rhs => rw [encodeFinMatrix_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro i _
    unfold ratSolveAugRowCand
    dsimp only
    rw [sndWord_pair, fst_pair, fst_pair, sndWord_pair, listGetWord_encodeFinMatrix,
      listGetWord_encodeFinVec, encodeFinVec_eq_finRange, listRevWord_encodeList]
    have hcons : pair (encodeRat (b i))
        (encodeList id ((List.finRange n).map (fun j : Fin n => encodeRat (A i j))).reverse) =
        encodeList id ((encodeRat (b i)) ::
          ((List.finRange n).map (fun j : Fin n => encodeRat (A i j))).reverse) := rfl
    rw [hcons, listRevWord_encodeList, List.reverse_cons, List.reverse_reverse, encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    rw [List.finRange_succ_last, List.map_append, List.map_singleton, List.map_map]
    congr 1
    · apply List.map_congr_left
      intro j _
      simp [Aug, j.isLt]
    · simp [Aug]
  have htrue_wn : true :: unary n = unary (n + 1) := (List.replicate_succ).symm
  rw [haugW, htrue_wn, ratRREFStateWord_encodeFinMatrix Aug (Nat.le_succ n)]
  unfold rrefPackState
  rw [snd4_pair4, thd4_pair4, fth4_pair4, fst_pair, listRevWord_encodeList, List.map_reverse,
    List.reverse_reverse]
  set st := rrefRunMath Aug n
  have hbad : ofFnUnaryWithWord ratSolveBadRowCand (unary m)
      (pair3 (unary st.curRow) (unary n) (encodeFinMatrix encodeRat st.mat)) =
      encodeList id ((List.finRange m).map (fun i : Fin m =>
        if st.curRow ≤ i.val ∧ st.mat i (Fin.last n) ≠ 0 then [true] else [])) := by
    rw [ofFnUnaryWithWord_eq]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro i _
    unfold ratSolveBadRowCand
    dsimp only
    rw [sndWord_pair, fst_pair, fst3_pair3, snd3_pair3, thd3_pair3, listGetWord_encodeFinMatrix]
    have hlast : unary n = unary (Fin.last n).val := rfl
    rw [hlast, listGetWord_encodeFinVec, unaryLtWord_eq, ratEqWord_encodeRat]
    by_cases h1 : st.curRow ≤ i.val <;> by_cases h2 : st.mat i (Fin.last n) = 0
    · simp [h1, h2]
    · have h1' : ¬ i.val < st.curRow := by omega
      simp [h1, h1', h2]
    · have h1' : i.val < st.curRow := by omega
      simp [h1, h1', h2]
    · have h1' : i.val < st.curRow := by omega
      simp [h1, h1', h2]
  have hbad_eq : (ofFnUnaryWithWord ratSolveBadRowCand (unary m)
      (pair3 (unary st.curRow) (unary n) (encodeFinMatrix encodeRat st.mat)) ==
      ofFnUnaryWord (fun _ => []) (unary m)) =
      decide (∀ i : Fin m, st.curRow ≤ i.val → st.mat i (Fin.last n) = 0) := by
    rw [hbad]
    unfold ofFnUnaryWord
    rw [ofFnUnaryWithWord_eq]
    by_cases hcond : ∀ i : Fin m, st.curRow ≤ i.val → st.mat i (Fin.last n) = 0
    · have hlist_eq : encodeList id ((List.finRange m).map (fun i : Fin m =>
          if st.curRow ≤ i.val ∧ st.mat i (Fin.last n) ≠ 0 then [true] else [])) =
          encodeList id ((List.finRange m).map (fun _ : Fin m => [])) := by
        apply congrArg (encodeList id)
        apply List.map_congr_left
        intro i _
        by_cases hi : st.curRow ≤ i.val
        · simp [hi, hcond i hi]
        · simp [hi]
      rw [hlist_eq, beq_self_eq_true, decide_eq_true hcond]
    · simp only [decide_eq_false hcond, beq_eq_false_iff_ne, ne_eq]
      intro heq
      have hinj := congrArg (decodeList some) heq
      rw [decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl),
        decodeList_encodeList (enc := id) (dec := some) (fun _ => rfl)] at hinj
      have hmap := Option.some.inj hinj
      apply hcond
      intro i hi
      by_contra hne
      have hget := congrArg (fun l : List Word => l[i.val]?) hmap
      simp [i.isLt, hi, hne] at hget
  rw [hbad_eq]
  unfold rrefSolveFromAug
  dsimp only
  by_cases hcond : ∀ i : Fin m, st.curRow ≤ i.val → st.mat i (Fin.last n) = 0
  · have hcond' : ∀ i : Fin m,
        (rrefRunMath Aug n).curRow ≤ i.val → (rrefRunMath Aug n).mat i (Fin.last n) = 0 := hcond
    rw [if_pos (decide_eq_true hcond), dif_pos hcond']
    dsimp only
    apply congrArg (pair [true])
    rw [ofFnUnaryWithWord_eq, encodeFinVec_eq_finRange]
    apply congrArg (encodeList id)
    apply List.map_congr_left
    intro j _
    unfold ratSolveExtractEntryCand
    dsimp only
    rw [sndWord_pair, fst_pair, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4]
    have hcand : (fun x => ofFnUnaryWithWord ratSolvePivotEntryCand (fst x) (sndWord x))
        (pair (unary st.curRow) (pair4 (unary j.val)
          (encodeList id (st.pivCols.map (fun c : Fin (n + 1) => unary c.val)))
          (unary n) (encodeFinMatrix encodeRat st.mat))) =
        encodeList id ((List.finRange st.curRow).map (fun s : Fin st.curRow =>
          if (st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)).val = j.val then
            true :: encodeRat (st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ (Fin.last n))
          else [])) := by
      dsimp only
      rw [fst_pair, sndWord_pair, ofFnUnaryWithWord_eq]
      apply congrArg (encodeList id)
      apply List.map_congr_left
      intro s _
      unfold ratSolvePivotEntryCand
      dsimp only
      rw [sndWord_pair, fst_pair, fst4_pair4, snd4_pair4, thd4_pair4, fth4_pair4,
        listGetWord_encodeList _ _ (by simp [st.pivLen, s.isLt]), List.getElem_map]
      have hmat_row : listGetWord (unary s.val) (encodeFinMatrix encodeRat st.mat) =
          encodeFinVec encodeRat (st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩) := by
        rw [show unary s.val = unary (⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ : Fin m).val from rfl,
          listGetWord_encodeFinMatrix]
      have hlast : unary n = unary (Fin.last n).val := rfl
      rw [hmat_row, hlast, listGetWord_encodeFinVec]
      by_cases hj : (st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)).val = j.val
      · simp [hj]
      · have hu : unary (st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)).val ≠
            unary j.val := fun heq => hj (by simpa using congrArg List.length heq)
        simp [hj, hu]
    have hfirst := listFirstNonEmptyWord_encodeList (fun _ => [true])
      (fun x => ofFnUnaryWithWord ratSolvePivotEntryCand (fst x) (sndWord x))
      (pair (unary st.curRow) (pair4 (unary j.val)
        (encodeList id (st.pivCols.map (fun c : Fin (n + 1) => unary c.val)))
        (unary n) (encodeFinMatrix encodeRat st.mat))) _ hcand (fun _ _ => rfl)
    rw [hfirst, List.find?_map]
    have hcomp : ((fun e : Word => !e.isEmpty) ∘ fun s : Fin st.curRow =>
        if (st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)).val = j.val then
          true :: encodeRat (st.mat ⟨s.val, lt_of_lt_of_le s.isLt st.curRow_le⟩ (Fin.last n))
        else []) =
        (fun s : Fin st.curRow =>
          decide ((st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)).val = j.val)) := by
      ext s
      by_cases hj : (st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)).val = j.val
      · simp [hj]
      · simp [hj]
    rw [hcomp]
    cases hfind : List.find? (fun s : Fin st.curRow =>
        decide ((st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)).val = j.val))
        (List.finRange st.curRow) with
    | none => simp
    | some s =>
      have hs : (st.pivCols[s.val]'(Nat.lt_of_lt_of_eq s.isLt st.pivLen.symm)).val = j.val := by
        simpa using List.find?_some hfind
      simp [hs]
      rfl
  · have hcond' : ¬ ∀ i : Fin m,
        (rrefRunMath Aug n).curRow ≤ i.val → (rrefRunMath Aug n).mat i (Fin.last n) = 0 := hcond
    rw [if_neg (by simp [hcond]), dif_neg hcond']

theorem ratSolveLinearWord_spec {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (b : Fin m → ℚ) :
    ((!(ratSolveLinearWord (unary m) (unary n) (encodeFinMatrix encodeRat A)
        (encodeFinVec encodeRat b)).isEmpty) ↔
      ∃ x : Fin n → ℚ, Matrix.mulVec A x = b) ∧
    (∀ wx, ratSolveLinearWord (unary m) (unary n) (encodeFinMatrix encodeRat A)
        (encodeFinVec encodeRat b) = pair [true] wx →
      ∃ x : Fin n → ℚ, wx = encodeFinVec encodeRat x ∧ Matrix.mulVec A x = b) := by
  have hsol := rrefRunMath_solveLinear A b
  rw [ratSolveLinearWord_encodeFinMatrix A b]
  refine ⟨?_, ?_⟩
  · cases h : rrefSolveFromAug A b with
    | none =>
      have hns : (rrefSolveFromAug A b).isSome = false := by simp [h]
      simp [hns] at hsol
      simp [hsol]
    | some x =>
      have hs : (rrefSolveFromAug A b).isSome = true := by simp [h]
      have hex := hsol.1.mp hs
      simp [hex, pair_ne_nil]
  · intro wx hwx
    cases h : rrefSolveFromAug A b with
    | none =>
      simp only [h] at hwx
      exact absurd hwx.symm (pair_ne_nil _ _)
    | some x =>
      simp only [h] at hwx
      have h1 := congrArg sndWord hwx
      rw [sndWord_pair, sndWord_pair] at h1
      exact ⟨x, h1.symm, hsol.2 x h⟩

theorem polyTime_ratSolveLinear (kit : PolyTimeKit) {fm fn fA fb : Word → Word}
    (hm : TMPolyTime fm) (hn : TMPolyTime fn) (hA : TMPolyTime fA) (hb : TMPolyTime fb) :
    TMPolyTime (fun x => ratSolveLinearWord (fm x) (fn x) (fA x) (fb x)) := by
  let hguard := polyTime_and kit
    (polyTime_and kit (polyTime_isValidRatMatrix kit hm hn hA)
      (polyTime_isValidList kit (polyTime_isValidRat kit kit.id) hb))
    (kit.wordEq (polyTime_listLengthUnary kit hb) hm)
  let faug := polyTime_ofFnUnaryWith2 kit (polyTime_ratSolveAugRowCand kit) hm (kit.pair_fun hA hb)
  let fs := polyTime_ratRREFState kit hm (kit.comp (kit.cons true) hn) hn faug
  let fcur := polyTime_snd4 kit fs
  let fpiv := polyTime_listRev kit (kit.comp kit.fst (polyTime_thd4 kit fs))
  let fmat := polyTime_fth4 kit fs
  let fbad := polyTime_ofFnUnaryWith2 kit (polyTime_ratSolveBadRowCand kit) hm
    (polyTime_pair3 kit fcur hn fmat)
  let fzeros := polyTime_ofFnUnary kit (kit.const []) hm
  let fx := polyTime_ofFnUnaryWith2 kit (polyTime_ratSolveExtractEntryCand kit) hn
    (polyTime_pair4 kit fcur fpiv hn fmat)
  let finner := kit.ite (kit.wordEq fbad fzeros) (kit.pair_fun (kit.const [true]) fx) (kit.const [])
  refine tmpoly_congr (fun x => ?_) (kit.ite hguard finner (kit.const []))
  unfold ratSolveLinearWord
  dsimp only
  simp only [not_isEmpty_ite_bool, not_isEmpty_boolWord, Bool.and_assoc]

end SLC.Unconditional.Arith
