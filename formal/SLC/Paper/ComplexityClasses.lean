import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Computability.Encoding
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Basic
import SLC.Routes.Cert
import SLC.Paper.SubsetCodes
import SLC.Paper.SubsetPairs
import SLC.Paper.SeparationPromise
import SLC.Routes.CoverDecision

/-!
# Complexity Classes and SLC Reduction Bridges

This module formalizes bitstring complexity classes and reduction bridges for
linear constraint loops (`SLC`), covering:

1. Bitstring words, languages, complementation, self-delimiting pairing, and
   `Polynomial ℕ` bounds (`PolyBounded`, `PolyTime`), including automatic
   monotonicity of `Polynomial ℕ` evaluation.
2. Mathlib `Turing.TM2ComputableInPolyTime` complexity definitions (`InP_TM2`,
   `PolyReduction_TM2`), reflexivity, complementation closure, and conditional
   transitivity (noting that Mathlib 4.28.0 marks `TM2ComputableInPolyTime.comp`
   as `proof_wanted`).
3. A compositional `CostModel` interface extending `Complexity.Model` with space
   bounds and pairing/projection/witness-guard primitives, defining `InP`, `InNP`,
   `InCoNP`, `InDP`, `InPSPACE`, `InEXPTIME`, `InNEXPTIME`, and `InCoNEXPTIME`,
   together with inclusions, reduction closure, completeness duality, and the
   `DP`-hardness wedge lemma (`dpHard_wedge` / `dpHard_of_wedge`).
4. Concrete bridges to `SLC.FixedCert.theorem13_bounded`,
   `SLC.SubsetRows.reduction`, `SLC.SubsetRows.Depth.theorem29_reduction`,
   `SLC.CoverDecision.reduction`, `SLC.Separations.Promise.corollary41`, and
   `SLC.SubsetRows.pairs` (Theorems 1(ii), 13, 17, 21, 29, 39, and Corollary 41).
-/

namespace SLC.Complexity

open Computability Polynomial Turing

/-! ## 1. Words, languages, pairing, and binary bit helpers -/

/-- A binary word over `Bool`. -/
abbrev Word := List Bool

/-- A decision problem over binary words. -/
abbrev Lang := Word → Prop

/-- Language complement. -/
def co (L : Lang) : Lang := fun x => ¬ L x

@[simp] theorem mem_co (L : Lang) (x : Word) : co L x ↔ ¬ L x := Iff.rfl

@[simp] theorem co_co (L : Lang) : co (co L) = L := by
  funext x
  exact propext not_not

/-- Double every bit of a word so `10` never occurs at an even offset. -/
def dbl : Word → Word
  | [] => []
  | b :: bs => b :: b :: dbl bs

@[simp] theorem dbl_nil : dbl [] = [] := rfl
@[simp] theorem dbl_cons (b : Bool) (bs : Word) : dbl (b :: bs) = b :: b :: dbl bs := rfl

@[simp] theorem length_dbl (w : Word) : (dbl w).length = 2 * w.length := by
  induction w with
  | nil => simp
  | cons b bs ih => simp [ih]; omega

/-- Self-delimiting separator. -/
def sep : Word := [true, false]

/-- Self-delimiting pairing of two binary words. -/
def pair (x y : Word) : Word := dbl x ++ (sep ++ y)

@[simp] theorem pair_nil (y : Word) : pair [] y = true :: false :: y := rfl

@[simp] theorem pair_cons (b : Bool) (bs y : Word) :
    pair (b :: bs) y = b :: b :: pair bs y := rfl

@[simp] theorem length_pair (x y : Word) :
    (pair x y).length = 2 * x.length + 2 + y.length := by
  induction x with
  | nil => simp; omega
  | cons b bs ih => simp [ih]; omega

/-- Pairing is injective in both arguments simultaneously. -/
theorem pair_inj {x y x' y' : Word} (h : pair x y = pair x' y') : x = x' ∧ y = y' := by
  induction x generalizing x' with
  | nil =>
    cases x' with
    | nil => simpa using h
    | cons b' bs' =>
      simp only [pair_nil, pair_cons, List.cons.injEq] at h
      exact absurd (h.1.trans h.2.1.symm) (by simp)
  | cons b bs ih =>
    cases x' with
    | nil =>
      simp only [pair_nil, pair_cons, List.cons.injEq] at h
      exact absurd (h.1.symm.trans h.2.1) (by simp)
    | cons b' bs' =>
      simp only [pair_cons, List.cons.injEq] at h
      obtain ⟨hbs, hy⟩ := ih h.2.2
      exact ⟨by rw [h.1, hbs], hy⟩

theorem pair_injective : Function.Injective (fun p : Word × Word => pair p.1 p.2) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  obtain ⟨rfl, rfl⟩ := pair_inj h
  rfl

/-- Total decoder for self-delimiting pairs. -/
def unpair : Word → Option (Word × Word)
  | true :: false :: y => some ([], y)
  | b₁ :: b₂ :: rest =>
    if b₁ = b₂ then (unpair rest).map (fun p => (b₁ :: p.1, p.2)) else none
  | _ => none

@[simp] theorem unpair_pair (x y : Word) : unpair (pair x y) = some (x, y) := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [pair_cons, unpair, ih]

theorem pair_of_unpair {z x y : Word} (h : unpair z = some (x, y)) : z = pair x y := by
  induction x generalizing z with
  | nil =>
    rcases z with _ | ⟨b₁, _ | ⟨b₂, rest⟩⟩
    · simp [unpair] at h
    · simp [unpair] at h
    · cases b₁ <;> cases b₂
      · simp [unpair] at h
      · simp [unpair] at h
      · simp only [unpair, Option.some.injEq, Prod.mk.injEq, true_and] at h
        rw [h]
        rfl
      · simp [unpair] at h
  | cons b bs ih =>
    rcases z with _ | ⟨b₁, _ | ⟨b₂, rest⟩⟩
    · simp [unpair] at h
    · simp [unpair] at h
    · cases b₁ <;> cases b₂
      · simp only [unpair, ↓reduceIte, Option.map_eq_some_iff, Prod.exists] at h
        obtain ⟨u, v, huv, hp⟩ := h
        obtain ⟨h1, rfl⟩ := Prod.mk.inj hp
        obtain ⟨rfl, rfl⟩ := List.cons.inj h1
        rw [ih huv]
        rfl
      · simp [unpair] at h
      · simp [unpair] at h
      · simp only [unpair, ↓reduceIte, Option.map_eq_some_iff, Prod.exists] at h
        obtain ⟨u, v, huv, hp⟩ := h
        obtain ⟨h1, rfl⟩ := Prod.mk.inj hp
        obtain ⟨rfl, rfl⟩ := List.cons.inj h1
        rw [ih huv]
        rfl

/-- First component of a self-delimiting pair, or `[]` on malformed words. -/
def fst (z : Word) : Word := (unpair z).elim [] Prod.fst

@[simp] theorem fst_pair (x y : Word) : fst (pair x y) = x := by
  simp [fst]

theorem length_fst_le (z : Word) : (fst z).length ≤ z.length := by
  unfold fst
  cases hz : unpair z with
  | none => simp
  | some p =>
    have hp := pair_of_unpair hz
    subst hp
    simp only [Option.elim_some, length_pair]
    omega

/-- Map `g` over the first component of a self-delimiting pair, leaving non-pairs unchanged. -/
def mapFstWord (g : Word → Word) (z : Word) : Word :=
  match unpair z with
  | some (x, y) => pair (g x) y
  | none => z

@[simp] theorem mapFstWord_pair (g : Word → Word) (x y : Word) :
    mapFstWord g (pair x y) = pair (g x) y := by
  simp [mapFstWord]

theorem length_mapFstWord_le {g : Word → Word} {t : ℕ → ℕ}
    (ht : Monotone t) (hout : ∀ x, (g x).length ≤ t x.length) (z : Word) :
    (mapFstWord g z).length ≤ 2 * t z.length + z.length + 2 := by
  unfold mapFstWord
  cases hz : unpair z with
  | none => simp; omega
  | some p =>
    have hp := pair_of_unpair hz
    subst hp
    have hx : p.1.length ≤ (pair p.1 p.2).length := by simp; omega
    have hg : (g p.1).length ≤ t (pair p.1 p.2).length := (hout p.1).trans (ht hx)
    simp only [length_pair] at hg ⊢
    omega

/-- Unary representation `1ⁿ`. -/
def unary (n : ℕ) : Word := List.replicate n true

@[simp] theorem length_unary (n : ℕ) : (unary n).length = n := by simp [unary]

theorem unary_injective : Function.Injective unary := by
  intro m n h
  simpa using congrArg List.length h

/-- Fixed-width little-endian binary representation of a natural number. -/
def natToBits : ℕ → ℕ → Word
  | 0, _ => []
  | k + 1, n => decide (n % 2 = 1) :: natToBits k (n / 2)

/-- Little-endian binary decoding of a word to a natural number. -/
def bitsToNat : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

@[simp] theorem length_natToBits (k n : ℕ) : (natToBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natToBits, ih]

private lemma mod_two_mul (n m : ℕ) (hm : 0 < m) :
    n % (2 * m) = n % 2 + 2 * ((n / 2) % m) := by
  have h1 : n = 2 * (n / 2) + n % 2 := by omega
  have h2 : n / 2 = m * ((n / 2) / m) + (n / 2) % m := by
    simpa [Nat.mul_comm] using (Nat.div_add_mod (n / 2) m).symm
  have h3 : n = (2 * m) * ((n / 2) / m) + (n % 2 + 2 * ((n / 2) % m)) := by
    calc n = 2 * (m * ((n / 2) / m) + (n / 2) % m) + n % 2 := by rw [← h2]; exact h1
      _ = (2 * m) * ((n / 2) / m) + (n % 2 + 2 * ((n / 2) % m)) := by ring
  have hlt : n % 2 + 2 * ((n / 2) % m) < 2 * m := by
    have ha : n % 2 < 2 := by omega
    have hb : (n / 2) % m < m := Nat.mod_lt _ hm
    omega
  conv_lhs => rw [h3]
  rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlt]

@[simp] theorem bitsToNat_natToBits (k n : ℕ) : bitsToNat (natToBits k n) = n % 2 ^ k := by
  induction k generalizing n with
  | zero => simp [natToBits, bitsToNat, Nat.mod_one]
  | succ k ih =>
    rw [natToBits, bitsToNat, ih, pow_succ', mod_two_mul n (2 ^ k) (Nat.pow_pos (by decide))]
    have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
    rcases hmod with h | h <;> simp [h]

theorem bitsToNat_lt_two_pow (bs : Word) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-! ## 2. Polynomial bounds and closure lemmas -/

/-- `f` is bounded on all natural inputs by some polynomial with natural coefficients. -/
def PolyBounded (f : ℕ → ℕ) : Prop :=
  ∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n

/-- Every polynomial with natural coefficients has monotone evaluation on `ℕ`. -/
theorem monotone_eval_nat (p : Polynomial ℕ) : Monotone p.eval := by
  intro a b hab
  dsimp only
  rw [Polynomial.eval_eq_sum, Polynomial.eval_eq_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

theorem polyBounded_of_le {f g : ℕ → ℕ} (h : ∀ n, f n ≤ g n) (hg : PolyBounded g) :
    PolyBounded f := by
  obtain ⟨p, hp⟩ := hg
  exact ⟨p, fun n => (h n).trans (hp n)⟩

theorem polyBounded_const (c : ℕ) : PolyBounded (fun _ => c) :=
  ⟨Polynomial.C c, fun n => by simp⟩

theorem polyBounded_id : PolyBounded id :=
  ⟨Polynomial.X, fun n => by simp⟩

theorem polyBounded_add {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n + g n) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨p + q, fun n => ?_⟩
  simpa [Polynomial.eval_add] using Nat.add_le_add (hp n) (hq n)

theorem polyBounded_mul {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f n * g n) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨p * q, fun n => ?_⟩
  simpa [Polynomial.eval_mul] using Nat.mul_le_mul (hp n) (hq n)

/-- Composition of polynomial bounds needs no monotonicity assumption on `f`
because every `p : Polynomial ℕ` is monotone on `ℕ`. -/
theorem polyBounded_comp {f g : ℕ → ℕ} (hf : PolyBounded f) (hg : PolyBounded g) :
    PolyBounded (fun n => f (g n)) := by
  obtain ⟨p, hp⟩ := hf
  obtain ⟨q, hq⟩ := hg
  refine ⟨p.comp q, fun n => ?_⟩
  calc f (g n) ≤ p.eval (g n) := hp (g n)
    _ ≤ p.eval (q.eval n) := monotone_eval_nat p (hq n)
    _ = (p.comp q).eval n := (Polynomial.eval_comp ..).symm

/-- A monotone polynomially bounded time/space bound. -/
structure PolyTime (t : ℕ → ℕ) : Prop where
  poly : PolyBounded t
  mono : Monotone t

namespace PolyTime

theorem of_eval (p : Polynomial ℕ) : PolyTime (fun n => p.eval n) :=
  ⟨⟨p, fun _ => le_rfl⟩, monotone_eval_nat p⟩

theorem add {t u : ℕ → ℕ} (ht : PolyTime t) (hu : PolyTime u) :
    PolyTime (fun n => t n + u n) :=
  ⟨polyBounded_add ht.poly hu.poly, fun _ _ h => Nat.add_le_add (ht.mono h) (hu.mono h)⟩

theorem mul {t u : ℕ → ℕ} (ht : PolyTime t) (hu : PolyTime u) :
    PolyTime (fun n => t n * u n) :=
  ⟨polyBounded_mul ht.poly hu.poly, fun _ _ h => Nat.mul_le_mul (ht.mono h) (hu.mono h)⟩

theorem addConst {t : ℕ → ℕ} (ht : PolyTime t) (c : ℕ) :
    PolyTime (fun n => t n + c) :=
  ht.add ⟨polyBounded_const c, fun _ _ _ => le_rfl⟩

theorem constMul {t : ℕ → ℕ} (c : ℕ) (ht : PolyTime t) :
    PolyTime (fun n => c * t n) :=
  ⟨polyBounded_mul (polyBounded_const c) ht.poly,
    fun _ _ h => Nat.mul_le_mul_left c (ht.mono h)⟩

theorem comp {t u : ℕ → ℕ} (ht : PolyTime t) (hu : PolyTime u) :
    PolyTime (fun n => u (t n)) :=
  ⟨polyBounded_comp hu.poly ht.poly, fun _ _ h => hu.mono (ht.mono h)⟩

end PolyTime

theorem polyTime_const (c : ℕ) : PolyTime (fun _ => c) :=
  ⟨polyBounded_const c, fun _ _ _ => le_rfl⟩

theorem polyTime_id : PolyTime id :=
  ⟨polyBounded_id, fun _ _ h => h⟩

theorem polyTime_id_add (c : ℕ) : PolyTime (fun n => n + c) :=
  polyTime_id.addConst c

/-- Every polynomially bounded function is bounded by a `PolyTime` function. -/
theorem exists_polyTime_ge {f : ℕ → ℕ} (hf : PolyBounded f) :
    ∃ t : ℕ → ℕ, PolyTime t ∧ ∀ n, f n ≤ t n := by
  obtain ⟨p, hp⟩ := hf
  exact ⟨fun n => p.eval n, PolyTime.of_eval p, hp⟩

private theorem add_two_pow_le (a b : ℕ) : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b + 1) := by
  have ha : 2 ^ a ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by decide) (Nat.le_add_right a b)
  have hb : 2 ^ b ≤ 2 ^ (a + b) := Nat.pow_le_pow_right (by decide) (Nat.le_add_left b a)
  rw [pow_succ]
  omega

private theorem le_two_pow_self (n : ℕ) : n ≤ 2 ^ n :=
  Nat.lt_two_pow_self.le

private theorem six_terms_two_pow_le (a b c d e f : ℕ) :
    2 ^ a + 2 ^ b + 2 ^ c + 2 ^ d + 2 ^ e + f ≤ 2 ^ (a + b + c + d + e + f + 5) := by
  have h1 : 2 ^ a + 2 ^ b ≤ 2 ^ (a + b + 1) := add_two_pow_le _ _
  have h2 : 2 ^ (a + b + 1) + 2 ^ c ≤ 2 ^ (a + b + c + 2) :=
    (add_two_pow_le (a + b + 1) c).trans_eq (congrArg (2 ^ ·) (by omega))
  have h3 : 2 ^ (a + b + c + 2) + 2 ^ d ≤ 2 ^ (a + b + c + d + 3) :=
    (add_two_pow_le (a + b + c + 2) d).trans_eq (congrArg (2 ^ ·) (by omega))
  have h4 : 2 ^ (a + b + c + d + 3) + 2 ^ e ≤ 2 ^ (a + b + c + d + e + 4) :=
    (add_two_pow_le (a + b + c + d + 3) e).trans_eq (congrArg (2 ^ ·) (by omega))
  have h5 : 2 ^ (a + b + c + d + e + 4) + f ≤ 2 ^ (a + b + c + d + e + f + 5) :=
    (Nat.add_le_add_left (le_two_pow_self f) _).trans
      ((add_two_pow_le (a + b + c + d + e + 4) f).trans_eq (congrArg (2 ^ ·) (by omega)))
  omega

private theorem poly_eval_two_pow_le (p : Polynomial ℕ) (k : ℕ) :
    p.eval (2 ^ k) ≤ 2 ^ (p.natDegree * k + p.eval 1) := by
  rw [Polynomial.eval_eq_sum]
  have hterm : ∀ i ∈ p.support, p.coeff i * (2 ^ k) ^ i ≤ p.coeff i * 2 ^ (p.natDegree * k) := by
    intro i hi
    refine Nat.mul_le_mul_left _ ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left k (Polynomial.le_natDegree_of_mem_supp i hi) |>.trans_eq (Nat.mul_comm _ _))
  have heval1 : (∑ i ∈ p.support, p.coeff i) = p.eval 1 := by
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
    simp
  calc ∑ i ∈ p.support, p.coeff i * (2 ^ k) ^ i
      ≤ ∑ i ∈ p.support, p.coeff i * 2 ^ (p.natDegree * k) := Finset.sum_le_sum hterm
    _ = (∑ i ∈ p.support, p.coeff i) * 2 ^ (p.natDegree * k) := (Finset.sum_mul ..).symm
    _ = p.eval 1 * 2 ^ (p.natDegree * k) := by rw [heval1]
    _ ≤ 2 ^ p.eval 1 * 2 ^ (p.natDegree * k) := Nat.mul_le_mul_right _ (le_two_pow_self _)
    _ = 2 ^ (p.natDegree * k + p.eval 1) := by rw [← pow_add, add_comm]

/-! ## 3. Mathlib `TM2ComputableInPolyTime` complexity classes -/

/-- Direct `Encoding` of `Word = List Bool` in `Bool`. -/
def finEncodingListBool : Computability.Encoding Word Bool where
  encode := id
  decode := some
  decode_encode _ := rfl

/-- `L` is in `P` via Mathlib's `Turing.TM2ComputableInPolyTime`. -/
def InP_TM2 (L : Lang) : Prop :=
  ∃ (f : Word → Bool), (∀ x, L x ↔ f x = true) ∧
    Nonempty (Turing.TM2ComputableInPolyTime
      finEncodingListBool.encode Computability.encodeBool f)

/-- A polynomial-time many-one reduction via `TM2ComputableInPolyTime`. -/
structure PolyReduction_TM2 (L₁ L₂ : Lang) where
  f : Word → Word
  comp : Nonempty (Turing.TM2ComputableInPolyTime
    finEncodingListBool.encode finEncodingListBool.encode f)
  correct : ∀ x, L₁ x ↔ L₂ (f x)

/-- `L₁` polynomial-time many-one reduces to `L₂` via `TM2ComputableInPolyTime`. -/
def PolyReducible_TM2 (L₁ L₂ : Lang) : Prop :=
  Nonempty (PolyReduction_TM2 L₁ L₂)

infix:50 " ≤ₚₜ " => PolyReducible_TM2

theorem PolyReduction_TM2.refl (L : Lang) : L ≤ₚₜ L :=
  ⟨⟨id, ⟨Turing.idComputableInPolyTime finEncodingListBool.encode⟩, fun _ => Iff.rfl⟩⟩

/-- Transitivity of `≤ₚₜ` given a TM2 polynomial-time composition witness
(Mathlib 4.28.0 marks `TM2ComputableInPolyTime.comp` as `proof_wanted`). -/
theorem PolyReduction_TM2.trans_of_comp {L₁ L₂ L₃ : Lang}
    (hcomp : ∀ {f g : Word → Word},
      Turing.TM2ComputableInPolyTime finEncodingListBool.encode finEncodingListBool.encode f →
      Turing.TM2ComputableInPolyTime finEncodingListBool.encode finEncodingListBool.encode g →
      Nonempty (Turing.TM2ComputableInPolyTime finEncodingListBool.encode finEncodingListBool.encode (g ∘ f)))
    (h₁₂ : L₁ ≤ₚₜ L₂) (h₂₃ : L₂ ≤ₚₜ L₃) : L₁ ≤ₚₜ L₃ := by
  obtain ⟨⟨f, ⟨hf⟩, hf'⟩⟩ := h₁₂
  obtain ⟨⟨g, ⟨hg⟩, hg'⟩⟩ := h₂₃
  exact ⟨⟨g ∘ f, hcomp hf hg, fun x => (hf' x).trans (hg' (f x))⟩⟩

/-- Closure of `InP_TM2` under `≤ₚₜ` given a TM2 polynomial-time composition witness. -/
theorem InP_TM2_of_reduces_of_comp {L₁ L₂ : Lang}
    (hcomp : ∀ {f : Word → Word} {g : Word → Bool},
      Turing.TM2ComputableInPolyTime finEncodingListBool.encode finEncodingListBool.encode f →
      Turing.TM2ComputableInPolyTime finEncodingListBool.encode Computability.encodeBool g →
      Nonempty (Turing.TM2ComputableInPolyTime finEncodingListBool.encode Computability.encodeBool (g ∘ f)))
    (hred : L₁ ≤ₚₜ L₂) (h₂ : InP_TM2 L₂) : InP_TM2 L₁ := by
  obtain ⟨⟨f, ⟨hf⟩, hcorr⟩⟩ := hred
  obtain ⟨g, hg, ⟨hgM⟩⟩ := h₂
  refine ⟨g ∘ f, fun x => (hcorr x).trans (hg (f x)), hcomp hf hgM⟩

/-- Boolean negation equivalence for relabeling `TM2ComputableAux.outputAlphabet`. -/
def boolNotEquiv : Bool ≃ Bool where
  toFun := Bool.not
  invFun := Bool.not
  left_inv := Bool.not_not
  right_inv := Bool.not_not

/-- `InP_TM2` is closed under complementation by relabeling the boolean output alphabet. -/
theorem InP_TM2_co {L : Lang} : InP_TM2 L ↔ InP_TM2 (co L) := by
  suffices h : ∀ {A : Lang}, InP_TM2 A → InP_TM2 (co A) by
    exact ⟨h, fun hc => by simpa [co_co] using h hc⟩
  rintro A ⟨f, hf, ⟨m⟩⟩
  refine ⟨fun x => !(f x), fun x => ?_, ⟨?_⟩⟩
  · simp [co, hf x]
  · refine
      { tm := m.tm
        inputAlphabet := m.inputAlphabet
        outputAlphabet := m.outputAlphabet.trans boolNotEquiv
        time := m.time
        outputsFun := fun a => ?_ }
    have hinv : List.map (⇑(m.outputAlphabet.trans boolNotEquiv).symm)
        (Computability.encodeBool (!(f a))) =
        List.map (⇑m.outputAlphabet.symm) (Computability.encodeBool (f a)) := by
      change List.map (fun b => (m.outputAlphabet.trans boolNotEquiv).symm b) [!(f a)] =
        List.map (fun b => m.outputAlphabet.symm b) [f a]
      simp [boolNotEquiv]
    change Turing.TM2OutputsInTime m.tm
      (List.map (⇑m.inputAlphabet.symm) (finEncodingListBool.encode a))
      (some (List.map (⇑(m.outputAlphabet.trans boolNotEquiv).symm)
        (Computability.encodeBool (!(f a)))))
      (m.time.eval (finEncodingListBool.encode a).length)
    rw [hinv]
    exact m.outputsFun a

/-! ## 4. Parametric `CostModel` and the full complexity hierarchy -/

/-- A compositional model of computation with both step counts and space bounds. -/
structure CostModel where
  /-- The type of programs. -/
  Program : Type
  /-- Programs are data and can be encoded as binary words. -/
  encode : Program → Word
  /-- Distinct programs have distinct encodings. -/
  encode_injective : Function.Injective encode
  /-- `Halts p x w out n`: `p` on input `x` and certificate `w` halts with `out` within `n` steps. -/
  Halts : Program → Word → Word → Word → ℕ → Prop
  /-- `HaltsSpace p x w out s`: `p` on input `x` and certificate `w` halts with `out` using at most `s` space. -/
  HaltsSpace : Program → Word → Word → Word → ℕ → Prop
  halts_out_unique : ∀ {p x w o₁ o₂ n₁ n₂},
    Halts p x w o₁ n₁ → Halts p x w o₂ n₂ → o₁ = o₂
  haltsSpace_out_unique : ∀ {p x w o₁ o₂ s₁ s₂},
    HaltsSpace p x w o₁ s₁ → HaltsSpace p x w o₂ s₂ → o₁ = o₂
  halts_mono : ∀ {p x w o n n'}, Halts p x w o n → n ≤ n' → Halts p x w o n'
  haltsSpace_mono : ∀ {p x w o s s'}, HaltsSpace p x w o s → s ≤ s' → HaltsSpace p x w o s'
  /-- Time upper-bounds working space plus input length. -/
  haltsSpace_of_halts : ∀ {p x w o n},
    Halts p x w o n → HaltsSpace p x w o (x.length + n)
  /-- Sequential composition of programs. -/
  seq : Program → Program → Program
  seqCost : ℕ
  halts_seq : ∀ {p q x w y z n m},
    Halts p x w y n → (∀ w', Halts q y w' z m) → Halts (seq p q) x w z (n + m + seqCost)
  seqSpaceOverhead : ℕ
  haltsSpace_seq : ∀ {p q x w y z s₁ s₂},
    HaltsSpace p x w y s₁ → (∀ w', HaltsSpace q y w' z s₂) →
    HaltsSpace (seq p q) x w z (max s₁ s₂ + seqSpaceOverhead)
  /-- Identity program. -/
  idProgram : Program
  idCost : ℕ
  halts_idProgram : ∀ x w, Halts idProgram x w x idCost
  idSpace : ℕ
  haltsSpace_idProgram : ∀ x w, HaltsSpace idProgram x w x (x.length + idSpace)
  /-- Constant-boolean decider program. -/
  constProgram : Bool → Program
  constCost : ℕ
  halts_constProgram : ∀ (b : Bool) x w,
    Halts (constProgram b) x w (if b then [true] else []) constCost
  constSpace : ℕ
  haltsSpace_constProgram : ∀ (b : Bool) x w,
    HaltsSpace (constProgram b) x w (if b then [true] else []) constSpace
  /-- Complement a boolean-output program (empty vs nonempty output). -/
  negProgram : Program → Program
  negCost : ℕ
  halts_negProgram : ∀ {p x w out n},
    Halts p x w out n →
    Halts (negProgram p) x w (if out.isEmpty then [true] else []) (n + negCost)
  negSpaceOverhead : ℕ
  haltsSpace_negProgram : ∀ {p x w out s},
    HaltsSpace p x w out s →
    HaltsSpace (negProgram p) x w (if out.isEmpty then [true] else []) (s + negSpaceOverhead)
  /-- Extract `fst z` on any input word `z` in linear time. -/
  projFst : Program
  projFstCost : ℕ
  halts_projFst : ∀ z w, Halts projFst z w (fst z) (z.length + projFstCost)
  /-- Apply `p` to the first component of a self-delimiting pair (`mapFstWord g z`). -/
  mapFst : Program → Program
  mapFstCost : ℕ
  halts_mapFst : ∀ {p g t z w},
    (∀ x w', Halts p x w' (g x) (t x.length)) → PolyTime t →
    Halts (mapFst p) z w (mapFstWord g z) (t z.length + z.length + mapFstCost)
  /-- Run `p₁` and `p₂` on the same input `x` and pair their outputs `pair y₁ y₂`. -/
  prodProgram : Program → Program → Program
  prodCost : ℕ
  halts_prodProgram : ∀ {p₁ p₂ x w y₁ y₂ n₁ n₂},
    (∀ w₁, Halts p₁ x w₁ y₁ n₁) → (∀ w₂, Halts p₂ x w₂ y₂ n₂) →
    Halts (prodProgram p₁ p₂) x w (pair y₁ y₂) (n₁ + n₂ + x.length + prodCost)
  /-- Guard a verifier `p` with a polynomial witness-length check `y.length ≤ q.eval x.length`. -/
  guardWitnessPoly : Polynomial ℕ → Program → Program
  guardPolyBound : Polynomial ℕ → Polynomial ℕ
  halts_guardWitnessPoly_ok : ∀ {q : Polynomial ℕ} {p : Program} {x y w out n},
    y.length ≤ q.eval x.length → Halts p (pair x y) w out n →
    Halts (guardWitnessPoly q p) (pair x y) w out (n + (guardPolyBound q).eval (pair x y).length)
  halts_guardWitnessPoly_fail : ∀ {q : Polynomial ℕ} {p : Program} {z w},
    (∀ x y, z = pair x y → ¬ y.length ≤ q.eval x.length) →
    Halts (guardWitnessPoly q p) z w [] ((guardPolyBound q).eval z.length)
  /-- Guard a verifier `p` with an exponential witness-length check `y.length ≤ 2 ^ q.eval x.length`. -/
  guardWitnessExp : Polynomial ℕ → Program → Program
  guardExpBound : Polynomial ℕ → Polynomial ℕ
  halts_guardWitnessExp_ok : ∀ {q : Polynomial ℕ} {p : Program} {x y w out n},
    y.length ≤ 2 ^ q.eval x.length → Halts p (pair x y) w out n →
    Halts (guardWitnessExp q p) (pair x y) w out
      (n + 2 ^ (guardExpBound q).eval x.length + (pair x y).length)
  halts_guardWitnessExp_fail : ∀ {q : Polynomial ℕ} {p : Program} {z w},
    (∀ x y, z = pair x y → ¬ y.length ≤ 2 ^ q.eval x.length) →
    Halts (guardWitnessExp q p) z w [] (2 ^ (guardExpBound q).eval (fst z).length + z.length)

section Classes

variable (M : CostModel)

/-- `p` decides `L` in time `t` of the input length, with canonical output independent of leftovers. -/
def Decides (p : M.Program) (L : Lang) (t : ℕ → ℕ) : Prop :=
  ∀ x : Word, ∃ out : Word, (∀ w : Word, M.Halts p x w out (t x.length)) ∧ (L x ↔ out ≠ [])

/-- `p` decides `L` in space `s` of the input length. -/
def DecidesSpace (p : M.Program) (L : Lang) (s : ℕ → ℕ) : Prop :=
  ∀ x : Word, ∃ out : Word, (∀ w : Word, M.HaltsSpace p x w out (s x.length)) ∧ (L x ↔ out ≠ [])

/-- `p` computes `g` in time `t` with output length bounded by `t`. -/
structure Computes (p : M.Program) (g : Word → Word) (t : ℕ → ℕ) : Prop where
  runs : ∀ x w : Word, M.Halts p x w (g x) (t x.length)
  out_len : ∀ x : Word, (g x).length ≤ t x.length

/-- Polynomial-time many-one reduction in `M`. -/
def PolyReducible (A B : Lang) : Prop :=
  ∃ (g : Word → Word) (p : M.Program) (t : ℕ → ℕ),
    PolyTime t ∧ Computes M p g t ∧ ∀ x : Word, A x ↔ B (g x)

theorem polyReducible_refl (A : Lang) : PolyReducible M A A := by
  refine ⟨id, M.idProgram, fun n => n + M.idCost, polyTime_id_add _, ⟨?_, ?_⟩, fun _ => Iff.rfl⟩
  · exact fun x w => M.halts_mono (M.halts_idProgram x w) (Nat.le_add_left _ _)
  · exact fun x => Nat.le_add_right _ _

theorem polyReducible_trans {A B C : Lang}
    (hAB : PolyReducible M A B) (hBC : PolyReducible M B C) : PolyReducible M A C := by
  obtain ⟨g, p, t, ht, hp, hg⟩ := hAB
  obtain ⟨h, q, u, hu, hq, hh⟩ := hBC
  refine ⟨fun x => h (g x), M.seq p q, fun n => t n + u (t n) + M.seqCost,
    ((ht.add (ht.comp hu)).addConst _), ⟨?_, ?_⟩, ?_⟩
  · intro x w
    have hsecond : ∀ w', M.Halts q (g x) w' (h (g x)) (u (t x.length)) := fun w' =>
      M.halts_mono (hq.runs (g x) w') (hu.mono (hp.out_len x))
    exact M.halts_seq (hp.runs x w) hsecond
  · intro x
    exact ((hq.out_len (g x)).trans (hu.mono (hp.out_len x))).trans (by omega)
  · intro x
    rw [hg, hh]

theorem polyReducible_co {A B : Lang} (h : PolyReducible M A B) :
    PolyReducible M (co A) (co B) := by
  obtain ⟨g, p, t, ht, hp, hcorr⟩ := h
  exact ⟨g, p, t, ht, hp, fun x => not_congr (hcorr x)⟩

/-! ### The Complexity-Class Hierarchy (Theorem 17) -/

/-- `L ∈ P`. -/
def InP (L : Lang) : Prop :=
  ∃ (p : M.Program) (t : ℕ → ℕ), PolyTime t ∧ Decides M p L t

/-- `L ∈ NP` via a polynomial-length certificate `w` checked in polynomial time on `pair x w`. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : Lang) (v : M.Program) (t : ℕ → ℕ) (q : Polynomial ℕ),
    PolyTime t ∧ Decides M v V t ∧
    ∀ x : Word, L x ↔ ∃ w : Word, w.length ≤ q.eval x.length ∧ V (pair x w)

/-- `L ∈ coNP`. -/
def InCoNP (L : Lang) : Prop :=
  InNP M (co L)

/-- `L ∈ DP` (Papadimitriou–Yannakakis difference class `NP ∧ coNP`). -/
def InDP (L : Lang) : Prop :=
  ∃ L₁ L₂ : Lang, InNP M L₁ ∧ InCoNP M L₂ ∧ ∀ x : Word, L x ↔ L₁ x ∧ L₂ x

/-- `L ∈ PSPACE`. -/
def InPSPACE (L : Lang) : Prop :=
  ∃ (p : M.Program) (s : ℕ → ℕ), PolyTime s ∧ DecidesSpace M p L s

/-- `L ∈ EXPTIME`. -/
def InEXPTIME (L : Lang) : Prop :=
  ∃ (p : M.Program) (e : Polynomial ℕ), Decides M p L (fun n => 2 ^ e.eval n)

/-- `L ∈ NEXPTIME` via an exponential-length certificate checked in exponential time in `x.length`. -/
def InNEXPTIME (L : Lang) : Prop :=
  ∃ (V : Lang) (v : M.Program) (p q : Polynomial ℕ),
    (∀ x w : Word, w.length ≤ 2 ^ q.eval x.length →
      ∃ out : Word, (∀ w' : Word, M.Halts v (pair x w) w' out (2 ^ p.eval x.length)) ∧
        (V (pair x w) ↔ out ≠ [])) ∧
    (∀ x : Word, L x ↔ ∃ w : Word, w.length ≤ 2 ^ q.eval x.length ∧ V (pair x w))

/-- `L ∈ coNEXPTIME`. -/
def InCoNEXPTIME (L : Lang) : Prop :=
  InNEXPTIME M (co L)

/-! ### Basic inclusions and complementation -/

theorem inP_const (b : Bool) : InP M (fun _ => b = true) := by
  refine ⟨M.constProgram b, fun _ => M.constCost, polyTime_const _, fun x => ?_⟩
  refine ⟨if b then [true] else [], fun w => M.halts_constProgram b x w, ?_⟩
  cases b <;> simp

theorem inP_univ : InP M (fun _ => True) := by
  simpa using inP_const M true

theorem inP_empty : InP M (fun _ => False) := by
  simpa using inP_const M false

theorem inP_co_iff {L : Lang} : InP M (co L) ↔ InP M L := by
  suffices h : ∀ {A : Lang}, InP M A → InP M (co A) by
    exact ⟨fun hc => by simpa [co_co] using h hc, h⟩
  rintro A ⟨p, t, ht, hdec⟩
  refine ⟨M.negProgram p, fun n => t n + M.negCost, ht.addConst _, fun x => ?_⟩
  obtain ⟨out, hhalt, hiff⟩ := hdec x
  refine ⟨if out.isEmpty then [true] else [], fun w => M.halts_negProgram (hhalt w), ?_⟩
  cases out <;> simp [co, hiff]

theorem inNP_of_inP {L : Lang} (h : InP M L) : InNP M L := by
  obtain ⟨p, t, ht, hdec⟩ := h
  refine ⟨fun z => L (fst z), M.seq M.projFst p,
    fun n => n + M.projFstCost + t n + M.seqCost, 0,
    ((polyTime_id_add _).add ht).addConst _, ?_, ?_⟩
  · intro z
    obtain ⟨out, hhalt, hiff⟩ := hdec (fst z)
    refine ⟨out, fun w => ?_, hiff⟩
    exact M.halts_seq (M.halts_projFst z w)
      (fun u => M.halts_mono (hhalt u) (ht.mono (length_fst_le z)))
  · intro x
    exact ⟨fun hx => ⟨[], by simp, by simpa⟩, fun ⟨_, _, hx⟩ => by simpa using hx⟩

theorem inCoNP_of_inP {L : Lang} (h : InP M L) : InCoNP M L :=
  inNP_of_inP M ((inP_co_iff M).mpr h)

theorem inDP_of_inNP {L : Lang} (h : InNP M L) : InDP M L :=
  ⟨L, fun _ => True, h, inCoNP_of_inP M (inP_univ M), fun _ => ⟨fun hx => ⟨hx, trivial⟩, And.left⟩⟩

theorem inDP_of_inCoNP {L : Lang} (h : InCoNP M L) : InDP M L :=
  ⟨fun _ => True, L, inNP_of_inP M (inP_univ M), h, fun _ => ⟨fun hx => ⟨trivial, hx⟩, And.right⟩⟩

theorem inPSPACE_of_inP {L : Lang} (h : InP M L) : InPSPACE M L := by
  obtain ⟨p, t, ht, hdec⟩ := h
  refine ⟨p, fun n => n + t n, polyTime_id.add ht, fun x => ?_⟩
  obtain ⟨out, hhalt, hiff⟩ := hdec x
  exact ⟨out, fun w => M.haltsSpace_of_halts (hhalt w), hiff⟩

theorem inPSPACE_co_iff {L : Lang} : InPSPACE M (co L) ↔ InPSPACE M L := by
  suffices h : ∀ {A : Lang}, InPSPACE M A → InPSPACE M (co A) by
    exact ⟨fun hc => by simpa [co_co] using h hc, h⟩
  rintro A ⟨p, s, hs, hdec⟩
  refine ⟨M.negProgram p, fun n => s n + M.negSpaceOverhead, hs.addConst _, fun x => ?_⟩
  obtain ⟨out, hhalt, hiff⟩ := hdec x
  refine ⟨if out.isEmpty then [true] else [], fun w => M.haltsSpace_negProgram (hhalt w), ?_⟩
  cases out <;> simp [co, hiff]

theorem inEXPTIME_of_inP {L : Lang} (h : InP M L) : InEXPTIME M L := by
  obtain ⟨p, t, ⟨⟨e, he⟩, _⟩, hdec⟩ := h
  refine ⟨p, e, fun x => ?_⟩
  obtain ⟨out, hhalt, hiff⟩ := hdec x
  exact ⟨out, fun w => M.halts_mono (hhalt w) ((he x.length).trans (le_two_pow_self _)), hiff⟩

theorem inEXPTIME_co_iff {L : Lang} : InEXPTIME M (co L) ↔ InEXPTIME M L := by
  suffices h : ∀ {A : Lang}, InEXPTIME M A → InEXPTIME M (co A) by
    exact ⟨fun hc => by simpa [co_co] using h hc, h⟩
  rintro A ⟨p, e, hdec⟩
  refine ⟨M.negProgram p, e + Polynomial.C (M.negCost + 1), fun x => ?_⟩
  obtain ⟨out, hhalt, hiff⟩ := hdec x
  refine ⟨if out.isEmpty then [true] else [], fun w => ?_, ?_⟩
  · have hstep := M.halts_negProgram (hhalt w)
    refine M.halts_mono hstep ?_
    calc 2 ^ e.eval x.length + M.negCost
        ≤ 2 ^ e.eval x.length + 2 ^ M.negCost :=
          Nat.add_le_add_left (le_two_pow_self _) _
      _ ≤ 2 ^ (e.eval x.length + M.negCost + 1) := add_two_pow_le _ _
      _ = 2 ^ (e + Polynomial.C (M.negCost + 1)).eval x.length := by
          simp [Polynomial.eval_add, add_assoc]
  · cases out <;> simp [co, hiff]

theorem inNEXPTIME_of_inEXPTIME {L : Lang} (h : InEXPTIME M L) : InNEXPTIME M L := by
  obtain ⟨p, e, hdec⟩ := h
  let p' : Polynomial ℕ :=
    (Polynomial.C 2 * Polynomial.X + Polynomial.C (2 + M.projFstCost + M.seqCost)) + e + 2
  refine ⟨fun z => L (fst z), M.seq M.projFst p, p', 0, ?_, ?_⟩
  · intro x w hw
    obtain ⟨out, hhalt, hiff⟩ := hdec x
    refine ⟨out, fun w' => ?_, ?_⟩
    · have h1 := M.halts_projFst (pair x w) w'
      have h2 : ∀ u, M.Halts p (fst (pair x w)) u out (2 ^ e.eval x.length) := by
        simpa using hhalt
      have hseq := M.halts_seq h1 h2
      refine M.halts_mono hseq ?_
      have hw1 : w.length ≤ 1 := by simpa using hw
      have hlen : (pair x w).length + M.projFstCost + M.seqCost ≤
          2 * x.length + (2 + M.projFstCost + M.seqCost) + 1 := by
        simp only [length_pair]
        omega
      have hpow1 : (pair x w).length + M.projFstCost + M.seqCost ≤
          2 ^ (2 * x.length + (2 + M.projFstCost + M.seqCost) + 1) :=
        hlen.trans (le_two_pow_self _)
      calc (pair x w).length + M.projFstCost + 2 ^ e.eval x.length + M.seqCost
          = ((pair x w).length + M.projFstCost + M.seqCost) + 2 ^ e.eval x.length := by omega
        _ ≤ 2 ^ (2 * x.length + (2 + M.projFstCost + M.seqCost) + 1) + 2 ^ e.eval x.length :=
            Nat.add_le_add_right hpow1 _
        _ ≤ 2 ^ (2 * x.length + (2 + M.projFstCost + M.seqCost) + 1 + e.eval x.length + 1) :=
            add_two_pow_le _ _
        _ ≤ 2 ^ p'.eval x.length := by
            refine Nat.pow_le_pow_right (by decide) ?_
            simp only [p', Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X, Polynomial.eval_ofNat]
            omega
    · simpa using hiff
  · intro x
    exact ⟨fun hx => ⟨[], by simp, by simpa⟩, fun ⟨_, _, hx⟩ => by simpa using hx⟩

theorem inCoNEXPTIME_of_inEXPTIME {L : Lang} (h : InEXPTIME M L) : InCoNEXPTIME M L :=
  inNEXPTIME_of_inEXPTIME M ((inEXPTIME_co_iff M).mpr h)

theorem inNEXPTIME_of_inNP {L : Lang} (h : InNP M L) : InNEXPTIME M L := by
  obtain ⟨V, v, t, q, ⟨⟨pt, hpt⟩, htmono⟩, hdec, hspec⟩ := h
  let gb := M.guardPolyBound q
  let combined : Polynomial ℕ := pt + gb
  let expBound : Polynomial ℕ :=
    Polynomial.C combined.natDegree * (Polynomial.C 2 * Polynomial.X + Polynomial.C 3 + q) +
      Polynomial.C (combined.eval 1)
  let V' : Lang := fun z =>
    match unpair z with
    | some (x, w) => w.length ≤ q.eval x.length ∧ V (pair x w)
    | none => False
  refine ⟨V', M.guardWitnessPoly q v, expBound, q, ?_, ?_⟩
  · intro x w hw
    have hlen : (pair x w).length ≤ 2 ^ (2 * x.length + 3 + q.eval x.length) := by
      simp only [length_pair]
      have hx : 2 * x.length + 2 ≤ 2 ^ (2 * x.length + 2) := le_two_pow_self _
      calc 2 * x.length + 2 + w.length
          ≤ 2 ^ (2 * x.length + 2) + 2 ^ q.eval x.length := Nat.add_le_add hx hw
        _ ≤ 2 ^ (2 * x.length + 2 + q.eval x.length + 1) := add_two_pow_le _ _
        _ = 2 ^ (2 * x.length + 3 + q.eval x.length) := by ring_nf
    have hbound : combined.eval (pair x w).length ≤ 2 ^ expBound.eval x.length := by
      calc combined.eval (pair x w).length
          ≤ combined.eval (2 ^ (2 * x.length + 3 + q.eval x.length)) :=
            monotone_eval_nat combined hlen
        _ ≤ 2 ^ (combined.natDegree * (2 * x.length + 3 + q.eval x.length) + combined.eval 1) :=
            poly_eval_two_pow_le combined _
        _ = 2 ^ expBound.eval x.length := by
            simp only [expBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_X]
    by_cases hq : w.length ≤ q.eval x.length
    · obtain ⟨out, hhalt, hiff⟩ := hdec (pair x w)
      refine ⟨out, fun w' => ?_, ?_⟩
      · have hg := M.halts_guardWitnessPoly_ok hq (M.halts_mono (hhalt w') (hpt _))
        refine M.halts_mono hg ?_
        simpa [combined, Polynomial.eval_add] using hbound
      · simp [V', hq, hiff]
    · refine ⟨[], fun w' => ?_, by simp [V', hq]⟩
      have hfail := M.halts_guardWitnessPoly_fail (q := q) (p := v) (z := pair x w) (w := w')
        (fun x' y' hxy => by
          obtain ⟨rfl, rfl⟩ := pair_inj hxy
          exact hq)
      refine M.halts_mono hfail ?_
      have hle : gb.eval (pair x w).length ≤ combined.eval (pair x w).length := by
        simp [combined]
      exact hle.trans hbound
  · intro x
    rw [hspec x]
    constructor
    · rintro ⟨w, hw, hv⟩
      exact ⟨w, hw.trans (le_two_pow_self _), by simp [V', hw, hv]⟩
    · rintro ⟨w, _, hv⟩
      simp only [V', unpair_pair] at hv
      exact ⟨w, hv.1, hv.2⟩

theorem inCoNEXPTIME_of_inCoNP {L : Lang} (h : InCoNP M L) : InCoNEXPTIME M L :=
  inNEXPTIME_of_inNP M h

/-! ### Closure under polynomial-time many-one reductions -/

theorem inP_of_reducible {A B : Lang} (hAB : PolyReducible M A B) (hB : InP M B) : InP M A := by
  obtain ⟨g, p, t, ht, hp, hcorr⟩ := hAB
  obtain ⟨q, u, hu, hdec⟩ := hB
  refine ⟨M.seq p q, fun n => t n + u (t n) + M.seqCost,
    (ht.add (ht.comp hu)).addConst _, fun x => ?_⟩
  obtain ⟨out, hhalt, hiff⟩ := hdec (g x)
  refine ⟨out, fun w => ?_, (hcorr x).trans hiff⟩
  exact M.halts_seq (hp.runs x w) (fun w' => M.halts_mono (hhalt w') (hu.mono (hp.out_len x)))

theorem inPSPACE_of_reducible {A B : Lang} (hAB : PolyReducible M A B) (hB : InPSPACE M B) :
    InPSPACE M A := by
  obtain ⟨g, p, t, ht, hp, hcorr⟩ := hAB
  obtain ⟨q, s, hs, hdec⟩ := hB
  refine ⟨M.seq p q, fun n => n + t n + s (t n) + M.seqSpaceOverhead,
    ((polyTime_id.add ht).add (ht.comp hs)).addConst _, fun x => ?_⟩
  obtain ⟨out, hhalt, hiff⟩ := hdec (g x)
  refine ⟨out, fun w => ?_, (hcorr x).trans hiff⟩
  have h1 := M.haltsSpace_of_halts (hp.runs x w)
  have h2 : ∀ w', M.HaltsSpace q (g x) w' out (s (t x.length)) := fun w' =>
    M.haltsSpace_mono (hhalt w') (hs.mono (hp.out_len x))
  refine M.haltsSpace_mono (M.haltsSpace_seq h1 h2) ?_
  dsimp only
  omega

theorem inEXPTIME_of_reducible {A B : Lang} (hAB : PolyReducible M A B) (hB : InEXPTIME M B) :
    InEXPTIME M A := by
  obtain ⟨g, p, t, ⟨⟨pt, hpt⟩, _⟩, hp, hcorr⟩ := hAB
  obtain ⟨q, e, hdec⟩ := hB
  refine ⟨M.seq p q, pt + e.comp pt + Polynomial.C (M.seqCost + 2), fun x => ?_⟩
  obtain ⟨out, hhalt, hiff⟩ := hdec (g x)
  refine ⟨out, fun w => ?_, (hcorr x).trans hiff⟩
  have h1 := M.halts_mono (hp.runs x w) (hpt x.length)
  have h2 : ∀ w', M.Halts q (g x) w' out (2 ^ (e.comp pt).eval x.length) := fun w' =>
    M.halts_mono (hhalt w') (Nat.pow_le_pow_right (by decide) (by
      rw [Polynomial.eval_comp]
      exact monotone_eval_nat e ((hp.out_len x).trans (hpt x.length))))
  refine M.halts_mono (M.halts_seq h1 h2) ?_
  calc pt.eval x.length + 2 ^ (e.comp pt).eval x.length + M.seqCost
      ≤ 2 ^ pt.eval x.length + 2 ^ (e.comp pt).eval x.length + 2 ^ M.seqCost := by
        exact Nat.add_le_add (Nat.add_le_add (le_two_pow_self _) le_rfl) (le_two_pow_self _)
    _ ≤ 2 ^ (pt.eval x.length + (e.comp pt).eval x.length + 1) + 2 ^ M.seqCost :=
        Nat.add_le_add_right (add_two_pow_le _ _) _
    _ ≤ 2 ^ (pt.eval x.length + (e.comp pt).eval x.length + 1 + M.seqCost + 1) :=
        add_two_pow_le _ _
    _ = 2 ^ (pt + e.comp pt + Polynomial.C (M.seqCost + 2)).eval x.length := by
        simp [Polynomial.eval_add]; ring_nf

theorem inNP_of_reducible {A B : Lang} (hAB : PolyReducible M A B) (hB : InNP M B) :
    InNP M A := by
  obtain ⟨g, p, t, ⟨⟨pt, hpt⟩, _⟩, hp, hcorr⟩ := hAB
  obtain ⟨V, v, u, q, hu, hdec, hspec⟩ := hB
  let V' : Lang := fun z =>
    match unpair (mapFstWord g z) with
    | some (y, w) => w.length ≤ q.eval y.length ∧ V (pair y w)
    | none => False
  let mapLen : ℕ → ℕ := fun n => 2 * pt.eval n + n + 2
  have hmap : PolyTime mapLen :=
    (((PolyTime.of_eval pt).constMul 2).add polyTime_id).addConst 2
  let t' : ℕ → ℕ := fun n =>
    (pt.eval n + n + M.mapFstCost) +
    (u (mapLen n) + (M.guardPolyBound q).eval (mapLen n)) +
    M.seqCost
  have ht' : PolyTime t' :=
    ((((PolyTime.of_eval pt).add polyTime_id).addConst _).add
      ((hmap.comp hu).add (hmap.comp (PolyTime.of_eval (M.guardPolyBound q))))).addConst _
  refine ⟨V', M.seq (M.mapFst p) (M.guardWitnessPoly q v), t', q.comp pt, ht', ?_, ?_⟩
  · intro z
    have hp' : ∀ x w', M.Halts p x w' (g x) (pt.eval x.length) := fun x w' =>
      M.halts_mono (hp.runs x w') (hpt x.length)
    have hmapz : (mapFstWord g z).length ≤ mapLen z.length :=
      length_mapFstWord_le (monotone_eval_nat pt) (fun x => (hp.out_len x).trans (hpt x.length)) z
    cases hz : unpair (mapFstWord g z) with
    | none =>
      refine ⟨[], fun w => ?_, by simp [V', hz]⟩
      have h1w := M.halts_mapFst hp' (PolyTime.of_eval pt) (z := z) (w := w)
      have hfail : ∀ w', M.Halts (M.guardWitnessPoly q v) (mapFstWord g z) w' []
          (u (mapLen z.length) + (M.guardPolyBound q).eval (mapLen z.length)) := fun w' =>
        M.halts_mono
          (M.halts_mono
            (M.halts_guardWitnessPoly_fail fun x y hxy => by simp [hxy] at hz)
            (monotone_eval_nat (M.guardPolyBound q) hmapz))
          (Nat.le_add_left ((M.guardPolyBound q).eval (mapLen z.length)) (u (mapLen z.length)))
      have hseq := M.halts_seq h1w hfail
      refine M.halts_mono hseq ?_
      dsimp only [t', mapLen]
      omega
    | some yw =>
      rcases yw with ⟨y, w_wit⟩
      have hpyw : mapFstWord g z = pair y w_wit := pair_of_unpair hz
      by_cases hlen : w_wit.length ≤ q.eval y.length
      · obtain ⟨out, hhalt, hiff⟩ := hdec (pair y w_wit)
        refine ⟨out, fun w => ?_, by simp [V', hlen, hpyw, hiff]⟩
        have h1w := M.halts_mapFst hp' (PolyTime.of_eval pt) (z := z) (w := w)
        have h2 : ∀ w', M.Halts (M.guardWitnessPoly q v) (mapFstWord g z) w' out
            (u (mapLen z.length) + (M.guardPolyBound q).eval (mapLen z.length)) := fun w' => by
          rw [hpyw]
          exact M.halts_mono
            (M.halts_guardWitnessPoly_ok hlen (hhalt w'))
            (Nat.add_le_add
              (hu.mono (hpyw ▸ hmapz))
              (monotone_eval_nat (M.guardPolyBound q) (hpyw ▸ hmapz)))
        refine M.halts_mono (M.halts_seq h1w h2) ?_
        dsimp only [t', mapLen]
        omega
      · refine ⟨[], fun w => ?_, by simp [V', hz, hlen]⟩
        have h1w := M.halts_mapFst hp' (PolyTime.of_eval pt) (z := z) (w := w)
        have hfail : ∀ w', M.Halts (M.guardWitnessPoly q v) (mapFstWord g z) w' []
            (u (mapLen z.length) + (M.guardPolyBound q).eval (mapLen z.length)) := fun w' =>
          M.halts_mono
            (M.halts_mono
              (M.halts_guardWitnessPoly_fail fun x' y' hxy => by
                rw [hpyw] at hxy
                obtain ⟨rfl, rfl⟩ := pair_inj hxy
                exact hlen)
              (monotone_eval_nat (M.guardPolyBound q) hmapz))
            (Nat.le_add_left ((M.guardPolyBound q).eval (mapLen z.length)) (u (mapLen z.length)))
        have hseq := M.halts_seq h1w hfail
        refine M.halts_mono hseq ?_
        dsimp only [t', mapLen]
        omega
  · intro x
    rw [hcorr x, hspec (g x)]
    constructor
    · rintro ⟨w, hw, hv⟩
      have hgx : (g x).length ≤ pt.eval x.length := (hp.out_len x).trans (hpt x.length)
      refine ⟨w, hw.trans ?_, ?_⟩
      · rw [Polynomial.eval_comp]
        exact monotone_eval_nat q hgx
      · simp [V', hw, hv]
    · rintro ⟨w, _, hv⟩
      simp only [V', mapFstWord_pair, unpair_pair] at hv
      exact ⟨w, hv.1, hv.2⟩

theorem inCoNP_of_reducible {A B : Lang} (hAB : PolyReducible M A B) (hB : InCoNP M B) :
    InCoNP M A :=
  inNP_of_reducible M (polyReducible_co M hAB) hB

theorem inDP_of_reducible {A B : Lang} (hAB : PolyReducible M A B) (hB : InDP M B) :
    InDP M A := by
  obtain ⟨L₁, L₂, h1, h2, hiff⟩ := hB
  obtain ⟨g, p, t, ht, hp, hcorr⟩ := hAB
  have hg : PolyReducible M (fun x => L₁ (g x)) L₁ := ⟨g, p, t, ht, hp, fun _ => Iff.rfl⟩
  have hg' : PolyReducible M (fun x => L₂ (g x)) L₂ := ⟨g, p, t, ht, hp, fun _ => Iff.rfl⟩
  refine ⟨fun x => L₁ (g x), fun x => L₂ (g x),
    inNP_of_reducible M hg h1, inCoNP_of_reducible M hg' h2, ?_⟩
  intro x
  rw [hcorr x, hiff (g x)]

theorem inNEXPTIME_of_reducible {A B : Lang} (hAB : PolyReducible M A B) (hB : InNEXPTIME M B) :
    InNEXPTIME M A := by
  obtain ⟨g, p, t, ⟨⟨pt, hpt⟩, _⟩, hp, hcorr⟩ := hAB
  obtain ⟨V, v, pB, qB, hdec, hspec⟩ := hB
  let V' : Lang := fun z =>
    match unpair (mapFstWord g z) with
    | some (y, w) => w.length ≤ 2 ^ qB.eval y.length ∧ V (pair y w)
    | none => False
  let qA : Polynomial ℕ := qB.comp pt
  let L₁ : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.C 3 + qA
  let L₂ : Polynomial ℕ := Polynomial.C 2 * pt + Polynomial.C 3 + qA
  let expBound : Polynomial ℕ :=
    (Polynomial.C pt.natDegree * L₁ + Polynomial.C (pt.eval 1)) +
    L₁ + (pB.comp pt) + ((M.guardExpBound qB).comp pt) + L₂ +
    Polynomial.C (M.mapFstCost + M.seqCost + 5)
  refine ⟨V', M.seq (M.mapFst p) (M.guardWitnessExp qB v), expBound, qA, ?_, ?_⟩
  · intro x w hw
    have hp' : ∀ u w', M.Halts p u w' (g u) (pt.eval u.length) := fun u w' =>
      M.halts_mono (hp.runs u w') (hpt u.length)
    have hgx : (g x).length ≤ pt.eval x.length := (hp.out_len x).trans (hpt x.length)
    have hlen_pow : (pair x w).length ≤ 2 ^ L₁.eval x.length := by
      simp only [length_pair, L₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
      calc 2 * x.length + 2 + w.length
          ≤ 2 ^ (2 * x.length + 2) + 2 ^ qA.eval x.length :=
            Nat.add_le_add (le_two_pow_self _) hw
        _ ≤ 2 ^ (2 * x.length + 2 + qA.eval x.length + 1) := add_two_pow_le _ _
        _ = 2 ^ (2 * x.length + 3 + qA.eval x.length) := by ring_nf
    have hpt_pair : pt.eval (pair x w).length ≤
        2 ^ (pt.natDegree * L₁.eval x.length + pt.eval 1) :=
      (monotone_eval_nat pt hlen_pow).trans (poly_eval_two_pow_le pt _)
    have hpairgx : (pair (g x) w).length ≤ 2 ^ L₂.eval x.length := by
      simp only [length_pair, L₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      calc 2 * (g x).length + 2 + w.length
          ≤ 2 * pt.eval x.length + 2 + 2 ^ qA.eval x.length :=
            Nat.add_le_add (by omega) hw
        _ ≤ 2 ^ (2 * pt.eval x.length + 2) + 2 ^ qA.eval x.length :=
            Nat.add_le_add (le_two_pow_self _) le_rfl
        _ ≤ 2 ^ (2 * pt.eval x.length + 2 + qA.eval x.length + 1) := add_two_pow_le _ _
        _ = 2 ^ (2 * pt.eval x.length + 3 + qA.eval x.length) := by ring_nf
    have hexp_ge : pt.eval (pair x w).length + (pair x w).length + M.mapFstCost +
        (2 ^ pB.eval (g x).length + 2 ^ (M.guardExpBound qB).eval (g x).length +
          (pair (g x) w).length) + M.seqCost ≤ 2 ^ expBound.eval x.length := by
      have hpB_le : pB.eval (g x).length ≤ (pB.comp pt).eval x.length := by
        rw [Polynomial.eval_comp]; exact monotone_eval_nat pB hgx
      have hgb_le : (M.guardExpBound qB).eval (g x).length ≤
          ((M.guardExpBound qB).comp pt).eval x.length := by
        rw [Polynomial.eval_comp]; exact monotone_eval_nat (M.guardExpBound qB) hgx
      have hpB_pow : 2 ^ pB.eval (g x).length ≤ 2 ^ (pB.comp pt).eval x.length :=
        Nat.pow_le_pow_right (by decide) hpB_le
      have hgb_pow : 2 ^ (M.guardExpBound qB).eval (g x).length ≤
          2 ^ ((M.guardExpBound qB).comp pt).eval x.length :=
        Nat.pow_le_pow_right (by decide) hgb_le
      have hsum := six_terms_two_pow_le
        (pt.natDegree * L₁.eval x.length + pt.eval 1)
        (L₁.eval x.length)
        ((pB.comp pt).eval x.length)
        (((M.guardExpBound qB).comp pt).eval x.length)
        (L₂.eval x.length)
        (M.mapFstCost + M.seqCost)
      have hsum2 : pt.eval (pair x w).length + (pair x w).length + M.mapFstCost +
          (2 ^ pB.eval (g x).length + 2 ^ (M.guardExpBound qB).eval (g x).length +
            (pair (g x) w).length) + M.seqCost ≤
          2 ^ (pt.natDegree * L₁.eval x.length + pt.eval 1) + 2 ^ L₁.eval x.length +
            2 ^ (pB.comp pt).eval x.length + 2 ^ ((M.guardExpBound qB).comp pt).eval x.length +
            2 ^ L₂.eval x.length + (M.mapFstCost + M.seqCost) := by
        calc pt.eval (pair x w).length + (pair x w).length + M.mapFstCost +
              (2 ^ pB.eval (g x).length + 2 ^ (M.guardExpBound qB).eval (g x).length +
                (pair (g x) w).length) + M.seqCost
            = pt.eval (pair x w).length + (pair x w).length +
                2 ^ pB.eval (g x).length + 2 ^ (M.guardExpBound qB).eval (g x).length +
                (pair (g x) w).length + (M.mapFstCost + M.seqCost) := by omega
          _ ≤ 2 ^ (pt.natDegree * L₁.eval x.length + pt.eval 1) + 2 ^ L₁.eval x.length +
                2 ^ (pB.comp pt).eval x.length + 2 ^ ((M.guardExpBound qB).comp pt).eval x.length +
                2 ^ L₂.eval x.length + (M.mapFstCost + M.seqCost) :=
              Nat.add_le_add_right
                (Nat.add_le_add
                  (Nat.add_le_add
                    (Nat.add_le_add (Nat.add_le_add hpt_pair hlen_pow) hpB_pow) hgb_pow)
                  hpairgx)
                _
      refine hsum2.trans (hsum.trans ?_)
      refine Nat.pow_le_pow_right (by decide) ?_
      simp only [expBound, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
      omega
    by_cases hlen : w.length ≤ 2 ^ qB.eval (g x).length
    · obtain ⟨out, hhalt, hiff⟩ := hdec (g x) w hlen
      refine ⟨out, fun w' => ?_, by simp [V', hlen, hiff]⟩
      have h1w := M.halts_mapFst hp' (PolyTime.of_eval pt) (z := pair x w) (w := w')
      have h2 : ∀ u, M.Halts (M.guardWitnessExp qB v) (mapFstWord g (pair x w)) u out
          (2 ^ pB.eval (g x).length + 2 ^ (M.guardExpBound qB).eval (g x).length +
            (pair (g x) w).length) := fun u => by
        rw [mapFstWord_pair]
        exact M.halts_guardWitnessExp_ok hlen (hhalt u)
      exact M.halts_mono (M.halts_seq h1w h2) hexp_ge
    · refine ⟨[], fun w' => ?_, by simp [V', hlen]⟩
      have h1w := M.halts_mapFst hp' (PolyTime.of_eval pt) (z := pair x w) (w := w')
      have hfail : ∀ u, M.Halts (M.guardWitnessExp qB v) (mapFstWord g (pair x w)) u []
          (2 ^ pB.eval (g x).length + 2 ^ (M.guardExpBound qB).eval (g x).length +
            (pair (g x) w).length) := fun u => by
        rw [mapFstWord_pair]
        refine M.halts_mono
          (M.halts_guardWitnessExp_fail (q := qB) (p := v) (z := pair (g x) w) (w := u)
            fun x' y' hxy => by
              obtain ⟨rfl, rfl⟩ := pair_inj hxy
              exact hlen) ?_
        simp only [fst_pair]
        exact (Nat.le_add_left _ (2 ^ pB.eval (g x).length)).trans_eq (Nat.add_assoc _ _ _).symm
      exact M.halts_mono (M.halts_seq h1w hfail) hexp_ge
  · intro x
    rw [hcorr x, hspec (g x)]
    constructor
    · rintro ⟨w, hw, hv⟩
      have hgx : (g x).length ≤ pt.eval x.length := (hp.out_len x).trans (hpt x.length)
      refine ⟨w, hw.trans ?_, ?_⟩
      · refine Nat.pow_le_pow_right (by decide) ?_
        rw [Polynomial.eval_comp]
        exact monotone_eval_nat qB hgx
      · simp [V', hw, hv]
    · rintro ⟨w, _, hv⟩
      simp only [V', mapFstWord_pair, unpair_pair] at hv
      exact ⟨w, hv.1, hv.2⟩

theorem inCoNEXPTIME_of_reducible {A B : Lang} (hAB : PolyReducible M A B)
    (hB : InCoNEXPTIME M B) : InCoNEXPTIME M A :=
  inNEXPTIME_of_reducible M (polyReducible_co M hAB) hB

/-! ## 5. Hardness, completeness, duality, and the `DP`-hardness wedge lemma -/

/-- `L` is `NP`-hard in `M`. -/
def NPHard (L : Lang) : Prop := ∀ A : Lang, InNP M A → PolyReducible M A L
/-- `L` is `NP`-complete in `M`. -/
structure NPComplete (L : Lang) : Prop where
  mem : InNP M L
  hard : NPHard M L

/-- `L` is `coNP`-hard in `M`. -/
def CoNPHard (L : Lang) : Prop := ∀ A : Lang, InCoNP M A → PolyReducible M A L
/-- `L` is `coNP`-complete in `M`. -/
structure CoNPComplete (L : Lang) : Prop where
  mem : InCoNP M L
  hard : CoNPHard M L

/-- `L` is `DP`-hard in `M`. -/
def DPHard (L : Lang) : Prop := ∀ A : Lang, InDP M A → PolyReducible M A L
/-- `L` is `DP`-complete in `M`. -/
structure DPComplete (L : Lang) : Prop where
  mem : InDP M L
  hard : DPHard M L

/-- `L` is `PSPACE`-hard in `M`. -/
def PSPACEHard (L : Lang) : Prop := ∀ A : Lang, InPSPACE M A → PolyReducible M A L
/-- `L` is `PSPACE`-complete in `M`. -/
structure PSPACEComplete (L : Lang) : Prop where
  mem : InPSPACE M L
  hard : PSPACEHard M L

/-- `L` is `EXPTIME`-hard in `M`. -/
def EXPTIMEHard (L : Lang) : Prop := ∀ A : Lang, InEXPTIME M A → PolyReducible M A L
/-- `L` is `EXPTIME`-complete in `M`. -/
structure EXPTIMEComplete (L : Lang) : Prop where
  mem : InEXPTIME M L
  hard : EXPTIMEHard M L

/-- `L` is `NEXPTIME`-hard in `M`. -/
def NEXPTIMEHard (L : Lang) : Prop := ∀ A : Lang, InNEXPTIME M A → PolyReducible M A L
/-- `L` is `NEXPTIME`-complete in `M`. -/
structure NEXPTIMEComplete (L : Lang) : Prop where
  mem : InNEXPTIME M L
  hard : NEXPTIMEHard M L

/-- `L` is `coNEXPTIME`-hard in `M`. -/
def CoNEXPTIMEHard (L : Lang) : Prop := ∀ A : Lang, InCoNEXPTIME M A → PolyReducible M A L
/-- `L` is `coNEXPTIME`-complete in `M`. -/
structure CoNEXPTIMEComplete (L : Lang) : Prop where
  mem : InCoNEXPTIME M L
  hard : CoNEXPTIMEHard M L

theorem NPHard.of_reducible {A B : Lang} (hA : NPHard M A) (hAB : PolyReducible M A B) :
    NPHard M B := fun C hC => polyReducible_trans M (hA C hC) hAB

theorem CoNPHard.of_reducible {A B : Lang} (hA : CoNPHard M A) (hAB : PolyReducible M A B) :
    CoNPHard M B := fun C hC => polyReducible_trans M (hA C hC) hAB

theorem DPHard.of_reducible {A B : Lang} (hA : DPHard M A) (hAB : PolyReducible M A B) :
    DPHard M B := fun C hC => polyReducible_trans M (hA C hC) hAB

theorem PSPACEHard.of_reducible {A B : Lang} (hA : PSPACEHard M A) (hAB : PolyReducible M A B) :
    PSPACEHard M B := fun C hC => polyReducible_trans M (hA C hC) hAB

theorem EXPTIMEHard.of_reducible {A B : Lang} (hA : EXPTIMEHard M A) (hAB : PolyReducible M A B) :
    EXPTIMEHard M B := fun C hC => polyReducible_trans M (hA C hC) hAB

theorem NEXPTIMEHard.of_reducible {A B : Lang} (hA : NEXPTIMEHard M A) (hAB : PolyReducible M A B) :
    NEXPTIMEHard M B := fun C hC => polyReducible_trans M (hA C hC) hAB

theorem CoNEXPTIMEHard.of_reducible {A B : Lang}
    (hA : CoNEXPTIMEHard M A) (hAB : PolyReducible M A B) :
    CoNEXPTIMEHard M B := fun C hC => polyReducible_trans M (hA C hC) hAB

theorem coNPHard_co_iff_npHard {L : Lang} : CoNPHard M (co L) ↔ NPHard M L := by
  constructor
  · intro h A hA
    have hco : InCoNP M (co A) := by simpa [InCoNP, co_co] using hA
    simpa [co_co] using polyReducible_co M (h (co A) hco)
  · intro h A hA
    simpa [co_co] using polyReducible_co M (h (co A) hA)

theorem coNPComplete_co_iff_npComplete {L : Lang} : CoNPComplete M (co L) ↔ NPComplete M L := by
  constructor
  · rintro ⟨hmem, hhard⟩
    exact ⟨by simpa [InCoNP, co_co] using hmem, (coNPHard_co_iff_npHard M).mp hhard⟩
  · rintro ⟨hmem, hhard⟩
    exact ⟨by simpa [InCoNP, co_co] using hmem, (coNPHard_co_iff_npHard M).mpr hhard⟩

theorem coNEXPTIMEHard_co_iff_nexptimeHard {L : Lang} :
    CoNEXPTIMEHard M (co L) ↔ NEXPTIMEHard M L := by
  constructor
  · intro h A hA
    have hco : InCoNEXPTIME M (co A) := by simpa [InCoNEXPTIME, co_co] using hA
    simpa [co_co] using polyReducible_co M (h (co A) hco)
  · intro h A hA
    simpa [co_co] using polyReducible_co M (h (co A) hA)

theorem coNEXPTIMEComplete_co_iff_nexptimeComplete {L : Lang} :
    CoNEXPTIMEComplete M (co L) ↔ NEXPTIMEComplete M L := by
  constructor
  · rintro ⟨hmem, hhard⟩
    exact ⟨by simpa [InCoNEXPTIME, co_co] using hmem,
      (coNEXPTIMEHard_co_iff_nexptimeHard M).mp hhard⟩
  · rintro ⟨hmem, hhard⟩
    exact ⟨by simpa [InCoNEXPTIME, co_co] using hmem,
      (coNEXPTIMEHard_co_iff_nexptimeHard M).mpr hhard⟩

/-- Paired conjunction language `A ∧ B` encoded via self-delimiting pairs. -/
def Wedge (A B : Lang) : Lang :=
  fun z => ∃ u v : Word, z = pair u v ∧ A u ∧ B v

@[simp] theorem wedge_pair (A B : Lang) (u v : Word) :
    Wedge A B (pair u v) ↔ A u ∧ B v := by
  constructor
  · rintro ⟨u', v', heq, hu, hv⟩
    obtain ⟨rfl, rfl⟩ := pair_inj heq
    exact ⟨hu, hv⟩
  · rintro ⟨hu, hv⟩
    exact ⟨u, v, rfl, hu, hv⟩

/-- Pairing an `NP`-hard language and a `coNP`-hard language gives a `DP`-hard wedge. -/
theorem dpHard_wedge {A B : Lang} (hA : NPHard M A) (hB : CoNPHard M B) :
    DPHard M (Wedge A B) := by
  intro D hD
  obtain ⟨L₁, L₂, h1, h2, hiff⟩ := hD
  obtain ⟨g₁, p₁, t₁, ht₁, hp₁, hcorr₁⟩ := hA L₁ h1
  obtain ⟨g₂, p₂, t₂, ht₂, hp₂, hcorr₂⟩ := hB L₂ h2
  let t : ℕ → ℕ := fun n => 2 * t₁ n + 2 + t₂ n + n + M.prodCost
  have ht : PolyTime t :=
    ((((ht₁.constMul 2).addConst 2).add ht₂).add polyTime_id).addConst _
  refine ⟨fun x => pair (g₁ x) (g₂ x), M.prodProgram p₁ p₂, t, ht, ⟨?_, ?_⟩, ?_⟩
  · intro x w
    have hprod := M.halts_prodProgram (x := x) (w := w)
      (fun w₁ => hp₁.runs x w₁) (fun w₂ => hp₂.runs x w₂)
    exact M.halts_mono hprod (by dsimp only [t]; omega)
  · intro x
    rw [length_pair]
    have o₁ := hp₁.out_len x
    have o₂ := hp₂.out_len x
    dsimp only [t]
    omega
  · intro x
    rw [hiff x, wedge_pair, hcorr₁ x, hcorr₂ x]

/-- Transferring `DP`-hardness from an `(NP, coNP)` wedge along a polynomial-time reduction. -/
theorem dpHard_of_wedge {A B L : Lang} (hA : NPHard M A) (hB : CoNPHard M B)
    (hred : PolyReducible M (Wedge A B) L) : DPHard M L :=
  DPHard.of_reducible M (dpHard_wedge M hA hB) hred

end Classes

/-! ## 6. Concrete Bridges to `SLC` Theorems -/

/-! ### 6A. Theorem 13: Bounded Weak-Row Certificate Encoding & `NP`/`coNP` Membership -/

/-- Encode a vector `v : Fin m → Fin (2 ^ k)` into a fixed-length bitstring of length `m * k`. -/
def encodeVec (k : ℕ) : (m : ℕ) → (Fin m → Fin (2 ^ k)) → Word
  | 0, _ => []
  | m + 1, v => natToBits k (v 0).val ++ encodeVec k m (Fin.tail v)

/-- Decode a fixed-length bitstring of length `m * k` into `Fin m → Fin (2 ^ k)`. -/
def decodeVec (k : ℕ) : (m : ℕ) → Word → Option (Fin m → Fin (2 ^ k))
  | 0, [] => some Fin.elim0
  | 0, _ :: _ => none
  | m + 1, bs =>
    if _ : k ≤ bs.length then
      (decodeVec k m (bs.drop k)).map fun rest =>
        Fin.cons ⟨bitsToNat (bs.take k), by
          calc bitsToNat (bs.take k) < 2 ^ (bs.take k).length := bitsToNat_lt_two_pow _
            _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (List.length_take_le (i := k) (l := bs))⟩ rest
    else none

theorem length_encodeVec (k m : ℕ) (v : Fin m → Fin (2 ^ k)) :
    (encodeVec k m v).length = k * m := by
  induction m with
  | zero => simp [encodeVec]
  | succ m ih =>
    simp only [encodeVec, List.length_append, length_natToBits, ih, Nat.mul_succ]
    omega

theorem decode_encodeVec (k m : ℕ) (v : Fin m → Fin (2 ^ k)) :
    decodeVec k m (encodeVec k m v) = some v := by
  induction m with
  | zero =>
    simp only [encodeVec, decodeVec, Option.some.injEq]
    exact Subsingleton.elim _ _
  | succ m ih =>
    have hlen : k ≤ (natToBits k (v 0).val ++ encodeVec k m (Fin.tail v)).length := by
      simp
    have htake : (natToBits k (v 0).val ++ encodeVec k m (Fin.tail v)).take k =
        natToBits k (v 0).val := by
      rw [List.take_left' (length_natToBits k _)]
    have hdrop : (natToBits k (v 0).val ++ encodeVec k m (Fin.tail v)).drop k =
        encodeVec k m (Fin.tail v) := by
      rw [List.drop_left' (length_natToBits k _)]
    simp only [encodeVec, decodeVec, dif_pos hlen, hdrop, ih, Option.map_some, Option.some.injEq]
    have h0 : bitsToNat (natToBits k (v 0).val) = (v 0).val := by
      rw [bitsToNat_natToBits, Nat.mod_eq_of_lt (v 0).isLt]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]
      apply Fin.ext
      dsimp only
      rw [htake, h0]
    · simp [Fin.cons_succ, Fin.tail]

/-- Bitstring encoding of a fixed-point witness `SLC.FixedCert.Word d b`. -/
def encodeFixedWord {d b : ℕ} (w : SLC.FixedCert.Word d b) : Word :=
  encodeVec (SLC.FixedCert.width d b + 1) (d + 1) w

/-- Bitstring decoder for `SLC.FixedCert.Word d b`. -/
def decodeFixedWord (d b : ℕ) (bs : Word) : Option (SLC.FixedCert.Word d b) :=
  decodeVec (SLC.FixedCert.width d b + 1) (d + 1) bs

theorem length_encodeFixedWord {d b : ℕ} (w : SLC.FixedCert.Word d b) :
    (encodeFixedWord w).length = (SLC.FixedCert.width d b + 1) * (d + 1) :=
  length_encodeVec (SLC.FixedCert.width d b + 1) (d + 1) w

theorem decode_encodeFixedWord {d b : ℕ} (w : SLC.FixedCert.Word d b) :
    decodeFixedWord d b (encodeFixedWord w) = some w :=
  decode_encodeVec (SLC.FixedCert.width d b + 1) (d + 1) w

/-- `SLC.FixedCert.width d b` is bounded by a quadratic polynomial in `d + b`. -/
theorem fixedCert_width_polyBounded :
    ∃ p : Polynomial ℕ, ∀ d b : ℕ, SLC.FixedCert.width d b ≤ p.eval (d + b) := by
  let p : Polynomial ℕ :=
    (Polynomial.C 4 * (Polynomial.X + 1) + 1) +
    ((Polynomial.X + 3) * (Polynomial.X + 2) + 1) +
    (1 + (Polynomial.C 4 * (Polynomial.X + 1) + 1) + (Polynomial.X + 1)) *
      (Polynomial.C 4 * (Polynomial.X + 1) + 1)
  refine ⟨p, fun d b => ?_⟩
  change SLC.IntegerHull.Box.edgeBits (d + 1) (b + 1) ((b + 3) * (d + 2) + 1) ≤ p.eval (d + b)
  unfold SLC.IntegerHull.Box.edgeBits SLC.IntegerHull.Box.rayExponent
  have h1 : d ≤ d + b := Nat.le_add_right d b
  have h2 : b ≤ d + b := Nat.le_add_left b d
  simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_one, Polynomial.eval_ofNat]
  nlinarith

/-- Witness bitstring length `(width d b + 1) * (d + 1)` is bounded by a cubic polynomial in `d + b`. -/
theorem fixedCert_witness_bits_polyBounded :
    ∃ q : Polynomial ℕ, ∀ d b : ℕ,
      (SLC.FixedCert.width d b + 1) * (d + 1) ≤ q.eval (d + b) := by
  obtain ⟨p, hp⟩ := fixedCert_width_polyBounded
  refine ⟨(p + 1) * (Polynomial.X + 1), fun d b => ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X]
  exact Nat.mul_le_mul (Nat.add_le_add_right (hp d b) 1) (by omega)

/-- A bundled bounded weak-row system meeting the hypotheses of `SLC.FixedCert.theorem13_bounded`. -/
structure BoundedWeakSystem where
  d : ℕ
  r : ℕ
  b : ℕ
  P : Rows d r
  height : SLC.IntegerHull.Box.Height P (2 ^ b)
  bounded : SLC.Isolation.Bounded ℝ P

section Theorem13Bridge

variable (M : CostModel) (encSys : BoundedWeakSystem → Word)

/-- Real nontermination language on encoded bounded weak-row systems. -/
def BoundedNT_Real : Lang :=
  fun x => ∃ S : BoundedWeakSystem, x = encSys S ∧ Nontermination (SLC.Isolation.FE S.P (K := ℝ))

/-- Rational nontermination language on encoded bounded weak-row systems. -/
def BoundedNT_Rat : Lang :=
  fun x => ∃ S : BoundedWeakSystem, x = encSys S ∧ Nontermination (SLC.Isolation.FE S.P (K := ℚ))

/-- Common-grid nontermination language on encoded bounded weak-row systems. -/
def BoundedNT_Grid : Lang :=
  fun x => ∃ S : BoundedWeakSystem, x = encSys S ∧
    ∃ q : ℕ, 0 < q ∧ Nontermination (SLC.Grid.OnGrid S.P q)

/-- On bounded weak-row systems, `theorem13_bounded` identifies all three domains
with acceptance of `FixedCert.Expr.check`. -/
theorem theorem13_bounded_domains_eq :
    BoundedNT_Real encSys = BoundedNT_Rat encSys ∧
    BoundedNT_Real encSys = BoundedNT_Grid encSys := by
  constructor <;> funext x <;> apply propext <;> constructor
  · rintro ⟨S, rfl, hnt⟩
    have h13 := SLC.FixedCert.theorem13_bounded S.P S.height S.bounded
    exact ⟨S, rfl, h13.2.1.mpr (h13.1.mp hnt)⟩
  · rintro ⟨S, rfl, hnt⟩
    have h13 := SLC.FixedCert.theorem13_bounded S.P S.height S.bounded
    exact ⟨S, rfl, h13.1.mpr (h13.2.1.mp hnt)⟩
  · rintro ⟨S, rfl, hnt⟩
    have h13 := SLC.FixedCert.theorem13_bounded S.P S.height S.bounded
    exact ⟨S, rfl, h13.2.2.1.mpr (h13.1.mp hnt)⟩
  · rintro ⟨S, rfl, hnt⟩
    have h13 := SLC.FixedCert.theorem13_bounded S.P S.height S.bounded
    exact ⟨S, rfl, h13.1.mpr (h13.2.2.1.mp hnt)⟩

/-- Whenever `encSys` is injective with polynomially bounded dimensions `d + b`
and `M` implements `FixedCert.Expr.check` in polynomial time on `pair (encSys S) bs`,
all three bounded weak-row nontermination languages lie in `NP` and their
termination complements lie in `coNP` (`Theorem 13`). -/
theorem theorem13_bounded_inNP_and_coNP
    (hdim : ∃ pd : Polynomial ℕ, ∀ S : BoundedWeakSystem, S.d + S.b ≤ pd.eval (encSys S).length)
    (v : M.Program) (t : ℕ → ℕ) (ht : PolyTime t)
    (V : Lang)
    (hV_dec : Decides M v V t)
    (hV_spec : ∀ x bs : Word,
      V (pair x bs) ↔ ∃ (S : BoundedWeakSystem) (w : SLC.FixedCert.Word S.d S.b),
        x = encSys S ∧ decodeFixedWord S.d S.b bs = some w ∧
          SLC.FixedCert.Expr.check S.P (fun _ => false) w = true) :
    InNP M (BoundedNT_Real encSys) ∧
    InNP M (BoundedNT_Rat encSys) ∧
    InNP M (BoundedNT_Grid encSys) ∧
    InCoNP M (co (BoundedNT_Real encSys)) ∧
    InCoNP M (co (BoundedNT_Rat encSys)) := by
  obtain ⟨pd, hpd⟩ := hdim
  obtain ⟨qw, hqw⟩ := fixedCert_witness_bits_polyBounded
  have hreal : InNP M (BoundedNT_Real encSys) := by
    refine ⟨V, v, t, qw.comp pd, ht, hV_dec, fun x => ?_⟩
    constructor
    · rintro ⟨S, rfl, hnt⟩
      have h13 := SLC.FixedCert.theorem13_bounded S.P S.height S.bounded
      obtain ⟨w, hw⟩ := h13.1.mp hnt
      refine ⟨encodeFixedWord w, ?_, ?_⟩
      · rw [length_encodeFixedWord, Polynomial.eval_comp]
        exact (hqw S.d S.b).trans (monotone_eval_nat qw (hpd S))
      · exact (hV_spec _ _).mpr ⟨S, w, rfl, decode_encodeFixedWord w, hw⟩
    · rintro ⟨bs, _, hbs⟩
      obtain ⟨S, w, rfl, _, hchk⟩ := (hV_spec _ _).mp hbs
      have h13 := SLC.FixedCert.theorem13_bounded S.P S.height S.bounded
      exact ⟨S, rfl, h13.1.mpr ⟨w, hchk⟩⟩
  have hrat : InNP M (BoundedNT_Rat encSys) := by
    simpa only [(theorem13_bounded_domains_eq encSys).1] using hreal
  have hgrid : InNP M (BoundedNT_Grid encSys) := by
    simpa only [(theorem13_bounded_domains_eq encSys).2] using hreal
  have hcoreal : InCoNP M (co (BoundedNT_Real encSys)) := by
    simpa [InCoNP, co_co] using hreal
  have hcorat : InCoNP M (co (BoundedNT_Rat encSys)) := by
    simpa [InCoNP, co_co] using hrat
  exact ⟨hreal, hrat, hgrid, hcoreal, hcorat⟩

end Theorem13Bridge

/-! ### 6B. Canonical empty-relation `C1` loop and `depthLoop` -/

open SLC.Separations (Over)

/-- A trivial infeasible system (`0` variables, `1` row with `0 ≥ 1`). -/
def trivialC1Rows : Rows 0 1 where
  rhs := fun _ => 1
  lhs := 0

/-- Canonical `C1` loop with no valid transitions over any domain (`ℤ`, `ℚ`, `ℝ`). -/
def trivialC1Loop : SLC.Separations.Loop := ⟨0, 1, trivialC1Rows⟩

theorem trivialC1_no_over (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (x y : Fin 0 → K) : ¬ Over K trivialC1Loop.data x y := by
  intro h
  have h0 := h ⟨0, by decide⟩
  simp [trivialC1Loop, trivialC1Rows, Rows.A, Rows.B] at h0
  change (1 : K) ≤ 0 at h0
  exact absurd h0 (by norm_num)

theorem trivialC1_no_step (x y : Vec 0) : ¬ trivialC1Loop.data.Step x y := by
  intro h
  have h0 := h ⟨0, by decide⟩
  simp [trivialC1Loop, trivialC1Rows] at h0

theorem trivialC1_not_nt (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    ¬ Nontermination (Over K trivialC1Loop.data) := by
  rintro ⟨_, x, _, hx⟩
  exact trivialC1_no_over K (x 0) (x 1) (hx 0)

theorem trivialC1_not_nt_grid (q : ℕ) (hq : 0 < q) :
    ¬ Nontermination (SLC.Grid.OnGrid trivialC1Loop.data q) := by
  rintro ⟨_, x, _, hx⟩
  exact trivialC1_no_over ℚ (fun j => (x 0 j : ℚ) / q) (fun j => (x 1 j : ℚ) / q)
    ((SLC.Grid.grid_iff trivialC1Loop.data hq _ _).mp (hx 0))

theorem trivialC1_in_C1 : trivialC1Loop ∈ SLC.Separations.C1 := by
  refine ⟨0, fun z ⟨x, _, hx⟩ => ?_⟩
  exact trivialC1_no_over ℚ (x 0) (x 1) (hx 0 (Nat.zero_lt_one))

theorem trivialC1_in_level (i : Fin 5) : trivialC1Loop ∈ SLC.SubsetRows.level i :=
  SLC.SubsetRows.level_strict.monotone (Fin.zero_le i) trivialC1_in_C1

theorem trivialC1_not_diff (i j : Fin 5) :
    trivialC1Loop ∉ SLC.SubsetRows.level j \ SLC.SubsetRows.level i :=
  fun h => h.2 (trivialC1_in_level i)

theorem trivialC1_hasCover (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    SLC.Chain.HasCover K (Over K trivialC1Loop.data) :=
  ⟨0, fun _ => 0, fun _ => 0, fun x y hxy => False.elim (trivialC1_no_over K x y hxy)⟩

theorem trivialC1_hasDTI (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    SLC.Chain.HasDTI K (Over K trivialC1Loop.data) :=
  ⟨0, fun _ => 0, fun _ => 0, fun x y _ hxy _ => False.elim (trivialC1_no_over K x y hxy)⟩

theorem trivialC1_hasRanking (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    SLC.Chain.HasRanking K (Over K trivialC1Loop.data) :=
  ⟨1, le_rfl, fun _ => 0, fun _ => 0, fun x y hxy => False.elim (trivialC1_no_over K x y hxy)⟩

theorem trivialC1_hasDepth : SLC.Ranking.HasDepth trivialC1Loop.data.Step :=
  ⟨0, fun _ => ⟨fun _ => 0, 0⟩, fun x y hxy => False.elim (trivialC1_no_step x y hxy)⟩

/-- Dense `Loop` packaging `SLC.SubsetRows.Depth.outputA/outputB/outputC` for Theorem 29 and Corollary 21. -/
noncomputable def depthLoop (I : SLC.SubsetRows.FiniteInstance) : SLC.Separations.Loop :=
  let e := Fintype.equivFin (Option (SLC.SubsetRows.Row I.n))
  let A' : Fin (Fintype.card (Option (SLC.SubsetRows.Row I.n))) →
      Vec (SLC.SubsetRows.dimension I.n) := fun i => SLC.SubsetRows.Depth.outputA I.data (e.symm i)
  let B' : Fin (Fintype.card (Option (SLC.SubsetRows.Row I.n))) →
      Vec (SLC.SubsetRows.dimension I.n) := fun i => SLC.SubsetRows.Depth.outputB I.data (e.symm i)
  let c' : Vec (Fintype.card (Option (SLC.SubsetRows.Row I.n))) :=
    fun i => SLC.SubsetRows.Depth.outputC (e.symm i)
  ⟨SLC.SubsetRows.dimension I.n, Fintype.card (Option (SLC.SubsetRows.Row I.n)),
    SLC.Separations.Sync.rows A' B' c'⟩

theorem depthLoop_over_rat (I : SLC.SubsetRows.FiniteInstance) :
    Over ℚ (depthLoop I).data =
      SLC.Chain.Edge
        (SLC.Transfer.ratRows (SLC.Chain.Cone.left (SLC.SubsetRows.Depth.U I.data)
          (SLC.SubsetRows.Depth.V I.data) (SLC.SubsetRows.Depth.H I.data)))
        (SLC.Transfer.ratRows (SLC.Chain.Cone.right (SLC.SubsetRows.Depth.V I.data)))
        SLC.Chain.Cone.rhs := by
  funext x y
  apply propext
  unfold Over depthLoop
  simp only [SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B,
    SLC.Separations.Sync.rows_rhs]
  let e := Fintype.equivFin (Option (SLC.SubsetRows.Row I.n))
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

theorem depthLoop_over_real (I : SLC.SubsetRows.FiniteInstance) :
    Over ℝ (depthLoop I).data =
      SLC.Chain.Edge
        (SLC.Transfer.realRows (SLC.Chain.Cone.left (SLC.SubsetRows.Depth.U I.data)
          (SLC.SubsetRows.Depth.V I.data) (SLC.SubsetRows.Depth.H I.data)))
        (SLC.Transfer.realRows (SLC.Chain.Cone.right (SLC.SubsetRows.Depth.V I.data)))
        (SLC.Transfer.realRhs SLC.Chain.Cone.rhs) := by
  funext x y
  apply propext
  unfold Over depthLoop
  simp only [SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B,
    SLC.Separations.Sync.rows_rhs]
  let e := Fintype.equivFin (Option (SLC.SubsetRows.Row I.n))
  constructor
  · intro h i
    have hi := h (e i)
    simp only [e, Equiv.symm_apply_apply] at hi
    obtain ⟨hc, hAB⟩ := SLC.SubsetRows.Depth.coefficients I.data i
    change SLC.Transfer.realRhs SLC.Chain.Cone.rhs i ≤
      SLC.Transfer.realRows (SLC.Chain.Cone.left (SLC.SubsetRows.Depth.U I.data)
        (SLC.SubsetRows.Depth.V I.data) (SLC.SubsetRows.Depth.H I.data)) i x +
      SLC.Transfer.realRows (SLC.Chain.Cone.right (SLC.SubsetRows.Depth.V I.data)) i y
    simp only [SLC.Transfer.realRows, SLC.Transfer.up, SLC.Chain.row_apply]
    have hcR : ((SLC.SubsetRows.Depth.outputC i : ℤ) : ℝ) = SLC.Transfer.realRhs SLC.Chain.Cone.rhs i := by
      unfold SLC.Transfer.realRhs; exact_mod_cast hc
    rw [← hcR]
    refine hi.trans_eq (congrArg₂ (· + ·) ?_ ?_)
    · exact Finset.sum_congr rfl fun j _ => by
        have hq := (hAB j).1
        have hr : ((SLC.SubsetRows.Depth.outputA I.data i j : ℤ) : ℝ) =
            (SLC.Chain.Cone.left (SLC.SubsetRows.Depth.U I.data)
              (SLC.SubsetRows.Depth.V I.data) (SLC.SubsetRows.Depth.H I.data) i j : ℝ) := by
          exact_mod_cast hq
        rw [hr]
    · exact Finset.sum_congr rfl fun j _ => by
        have hq := (hAB j).2
        have hr : ((SLC.SubsetRows.Depth.outputB I.data i j : ℤ) : ℝ) =
            (SLC.Chain.Cone.right (SLC.SubsetRows.Depth.V I.data) i j : ℝ) := by
          exact_mod_cast hq
        rw [hr]
  · intro h i
    have hi := h (e.symm i)
    obtain ⟨hc, hAB⟩ := SLC.SubsetRows.Depth.coefficients I.data (e.symm i)
    change SLC.Transfer.realRhs SLC.Chain.Cone.rhs (e.symm i) ≤
      SLC.Transfer.realRows (SLC.Chain.Cone.left (SLC.SubsetRows.Depth.U I.data)
        (SLC.SubsetRows.Depth.V I.data) (SLC.SubsetRows.Depth.H I.data)) (e.symm i) x +
      SLC.Transfer.realRows (SLC.Chain.Cone.right (SLC.SubsetRows.Depth.V I.data)) (e.symm i) y at hi
    simp only [SLC.Transfer.realRows, SLC.Transfer.up, SLC.Chain.row_apply] at hi
    have hcR : ((SLC.SubsetRows.Depth.outputC (e.symm i) : ℤ) : ℝ) =
        SLC.Transfer.realRhs SLC.Chain.Cone.rhs (e.symm i) := by
      unfold SLC.Transfer.realRhs; exact_mod_cast hc
    rw [← hcR] at hi
    refine hi.trans_eq (congrArg₂ (· + ·) ?_ ?_)
    · exact Finset.sum_congr rfl fun j _ => by
        have hq := (hAB j).1
        have hr : ((SLC.SubsetRows.Depth.outputA I.data (e.symm i) j : ℤ) : ℝ) =
            (SLC.Chain.Cone.left (SLC.SubsetRows.Depth.U I.data)
              (SLC.SubsetRows.Depth.V I.data) (SLC.SubsetRows.Depth.H I.data) (e.symm i) j : ℝ) := by
          exact_mod_cast hq
        rw [hr]
    · exact Finset.sum_congr rfl fun j _ => by
        have hq := (hAB j).2
        have hr : ((SLC.SubsetRows.Depth.outputB I.data (e.symm i) j : ℤ) : ℝ) =
            (SLC.Chain.Cone.right (SLC.SubsetRows.Depth.V I.data) (e.symm i) j : ℝ) := by
          exact_mod_cast hq
        rw [hr]

theorem depthLoop_coverDecision (I : SLC.SubsetRows.FiniteInstance) :
    SLC.CoverDecision.Both ℚ (Over ℚ (depthLoop I).data) (¬ I.Yes) ∧
    SLC.CoverDecision.Both ℝ (Over ℝ (depthLoop I).data) (¬ I.Yes) := by
  rw [depthLoop_over_rat, depthLoop_over_real, ← I.yes_iff]
  exact SLC.CoverDecision.reduction I.data

theorem depthLoop_in_C2 (I : SLC.SubsetRows.FiniteInstance) :
    depthLoop I ∈ SLC.Separations.C2 ↔ ¬ I.Yes := by
  have h := (depthLoop_coverDecision I).1.1
  have h19 := SLC.Chain.theorem19
    (fun i => SLC.Chain.row (fun j => ((depthLoop I).data.A i j : ℚ)))
    (fun i => SLC.Chain.row (fun j => ((depthLoop I).data.B i j : ℚ)))
    (fun i => ((depthLoop I).data.rhs i : ℚ))
  have hEdge : SLC.Chain.Edge
      (fun i => SLC.Chain.row (fun j => ((depthLoop I).data.A i j : ℚ)))
      (fun i => SLC.Chain.row (fun j => ((depthLoop I).data.B i j : ℚ)))
      (fun i => ((depthLoop I).data.rhs i : ℚ)) = Over ℚ (depthLoop I).data := by
    funext x y
    simp [SLC.Chain.Edge, SLC.Chain.row_apply, Over]
  rw [hEdge] at h19
  exact h19.1.symm.trans h

/-! ### 6C. Subset-Sum Hardness Bridges (Theorems 1(ii), 13, 17, 21, 29, 39, Corollary 41) -/

/-- Finite Subset-Sum instance from `SLC.SubsetRows`. -/
abbrev SSInstance := SLC.SubsetRows.FiniteInstance

/-- Encoded Subset-Sum language over binary words. -/
def SubsetSumLang (encSS : SSInstance → Word) : Lang :=
  fun x => ∃ I : SSInstance, x = encSS I ∧ I.Yes

/-- Encoded complement Subset-Sum language on valid instances. -/
def SubsetSumNoLang (encSS : SSInstance → Word) : Lang :=
  fun x => ∃ I : SSInstance, x = encSS I ∧ ¬ I.Yes

theorem subsetSumLang_iff {encSS : SSInstance → Word} (hinj : Function.Injective encSS)
    (I : SSInstance) : SubsetSumLang encSS (encSS I) ↔ I.Yes := by
  constructor
  · rintro ⟨I', heq, hy⟩
    obtain rfl := hinj heq
    exact hy
  · intro hy
    exact ⟨I, rfl, hy⟩

theorem subsetSumNoLang_iff {encSS : SSInstance → Word} (hinj : Function.Injective encSS)
    (I : SSInstance) : SubsetSumNoLang encSS (encSS I) ↔ ¬ I.Yes := by
  constructor
  · rintro ⟨I', heq, hno⟩
    obtain rfl := hinj heq
    exact hno
  · intro hno
    exact ⟨I, rfl, hno⟩

section HardnessBridges

variable (M : CostModel) (encSS : SSInstance → Word)
  (encCode : SLC.Coding.Input → Word) (encLoop : SLC.Separations.Loop → Word)

/-- Encoded integer nontermination language on `SLC.Coding.Input`. -/
def CodeNT : Lang := fun x => ∃ c : SLC.Coding.Input, x = encCode c ∧ SLC.Coding.NT c
/-- Encoded integer termination language on `SLC.Coding.Input`. -/
def CodeTerm : Lang := co (CodeNT encCode)

/-- Encoded rational nontermination language on `SLC.Separations.Loop`. -/
def LoopNT_Rat : Lang :=
  fun x => ∃ P : SLC.Separations.Loop, x = encLoop P ∧ Nontermination (Over ℚ P.data)
/-- Encoded real nontermination language on `SLC.Separations.Loop`. -/
def LoopNT_Real : Lang :=
  fun x => ∃ P : SLC.Separations.Loop, x = encLoop P ∧ Nontermination (Over ℝ P.data)
/-- Encoded common-grid nontermination language on `SLC.Separations.Loop`. -/
def LoopNT_Grid : Lang :=
  fun x => ∃ P : SLC.Separations.Loop, x = encLoop P ∧
    ∃ q : ℕ, 0 < q ∧ Nontermination (SLC.Grid.OnGrid P.data q)
/-- Encoded rational termination language on `SLC.Separations.Loop`. -/
def LoopTerm_Rat : Lang := co (LoopNT_Rat encLoop)
/-- Encoded real termination language on `SLC.Separations.Loop`. -/
def LoopTerm_Real : Lang := co (LoopNT_Real encLoop)

/-- Encoded finite rational depth language (`C2`). -/
def LoopHasDepth_Rat : Lang :=
  fun x => ∃ P : SLC.Separations.Loop, x = encLoop P ∧ P ∈ SLC.Separations.C2
/-- Encoded finite real depth language. -/
def LoopHasDepth_Real : Lang :=
  fun x => ∃ P : SLC.Separations.Loop, x = encLoop P ∧
    SLC.Chain.HasRanking ℝ (Over ℝ P.data)
/-- Encoded finite integer depth language. -/
def LoopHasDepth_Int : Lang :=
  fun x => ∃ P : SLC.Separations.Loop, x = encLoop P ∧ SLC.Ranking.HasDepth P.data.Step
/-- Encoded finite rational cover language. -/
def LoopHasCover_Rat : Lang :=
  fun x => ∃ P : SLC.Separations.Loop, x = encLoop P ∧
    SLC.Chain.HasCover ℚ (Over ℚ P.data)
/-- Encoded finite real cover language. -/
def LoopHasCover_Real : Lang :=
  fun x => ∃ P : SLC.Separations.Loop, x = encLoop P ∧
    SLC.Chain.HasCover ℝ (Over ℝ P.data)
/-- Encoded rational disjunctive transition invariant language. -/
def LoopHasDTI_Rat : Lang :=
  fun x => ∃ P : SLC.Separations.Loop, x = encLoop P ∧
    SLC.Chain.HasDTI ℚ (Over ℚ P.data)
/-- Encoded real disjunctive transition invariant language. -/
def LoopHasDTI_Real : Lang :=
  fun x => ∃ P : SLC.Separations.Loop, x = encLoop P ∧
    SLC.Chain.HasDTI ℝ (Over ℝ P.data)

/-- Encoded level-difference language `level j \ level i` for Theorem 39 (`i < j`). -/
def LoopDiff (i j : Fin 5) : Lang :=
  fun x => ∃ P : SLC.Separations.Loop, x = encLoop P ∧
    P ∈ SLC.SubsetRows.level j \ SLC.SubsetRows.level i

/-- Helper reducing `SubsetSumLang` to any loop predicate `Q` via a polytime compiler. -/
theorem polyReducible_of_loopCompiler
    (hinjSS : Function.Injective encSS) (hinjL : Function.Injective encLoop)
    {Q : SLC.Separations.Loop → Prop}
    (compile : SSInstance → SLC.Separations.Loop)
    (hcompile : ∀ I : SSInstance, Q (compile I) ↔ I.Yes)
    (htrivial : ¬ Q trivialC1Loop)
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance, g (encSS I) = encLoop (compile I))
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encSS I) → g x = encLoop trivialC1Loop) :
    PolyReducible M (SubsetSumLang encSS) (fun x => ∃ P, x = encLoop P ∧ Q P) := by
  refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
  by_cases hx : ∃ I : SSInstance, x = encSS I
  · obtain ⟨I, rfl⟩ := hx
    rw [subsetSumLang_iff hinjSS I, hg_valid I]
    constructor
    · intro hy
      exact ⟨compile I, rfl, (hcompile I).mpr hy⟩
    · rintro ⟨P, heq, hQ⟩
      obtain rfl := hinjL heq
      exact (hcompile I).mp hQ
  · rw [hg_bad x hx]
    constructor
    · rintro ⟨I, rfl, _⟩
      exact absurd ⟨I, rfl⟩ hx
    · rintro ⟨P, heq, hQ⟩
      obtain rfl := hinjL heq
      exact False.elim (htrivial hQ)

/-- Helper reducing `co (SubsetSumLang)` to any loop predicate `Q` accepting `¬ I.Yes`. -/
theorem polyReducible_co_of_loopCompiler
    (hinjSS : Function.Injective encSS) (hinjL : Function.Injective encLoop)
    {Q : SLC.Separations.Loop → Prop}
    (compile : SSInstance → SLC.Separations.Loop)
    (hcompile : ∀ I : SSInstance, Q (compile I) ↔ ¬ I.Yes)
    (htrivial : Q trivialC1Loop)
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance, g (encSS I) = encLoop (compile I))
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encSS I) → g x = encLoop trivialC1Loop) :
    PolyReducible M (co (SubsetSumLang encSS)) (fun x => ∃ P, x = encLoop P ∧ Q P) := by
  refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
  by_cases hx : ∃ I : SSInstance, x = encSS I
  · obtain ⟨I, rfl⟩ := hx
    rw [mem_co, subsetSumLang_iff hinjSS I, hg_valid I]
    constructor
    · intro hno
      exact ⟨compile I, rfl, (hcompile I).mpr hno⟩
    · rintro ⟨P, heq, hQ⟩
      obtain rfl := hinjL heq
      exact (hcompile I).mp hQ
  · rw [hg_bad x hx, mem_co]
    constructor
    · intro _
      exact ⟨trivialC1Loop, rfl, htrivial⟩
    · rintro _ ⟨I, rfl, _⟩
      exact hx ⟨I, rfl⟩

/-- **Theorem 1(ii) & Theorem 13 (`SubsetRows.reduction`)**:
`NP`-hardness of `SubsetSum` transfers to integer-code, rational, real, and common-grid
nontermination (and `coNP`-hardness to termination) whenever matrix compilation is polytime. -/
theorem theorem1_13_loop_npHard
    (hinjSS : Function.Injective encSS) (hinjL : Function.Injective encLoop)
    (hNP : NPHard M (SubsetSumLang encSS))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance, g (encSS I) = encLoop I.toLoop)
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encSS I) → g x = encLoop trivialC1Loop) :
    NPHard M (LoopNT_Rat encLoop) ∧
    NPHard M (LoopNT_Real encLoop) ∧
    NPHard M (LoopNT_Grid encLoop) ∧
    CoNPHard M (LoopTerm_Rat encLoop) ∧
    CoNPHard M (LoopTerm_Real encLoop) := by
  have hred_rat_iff : ∀ I : SSInstance, Nontermination (Over ℚ I.toLoop.data) ↔ I.Yes := by
    intro I
    have hred := (SLC.SubsetRows.reduction I.a I.target).2.1
    change Nontermination (Over ℚ (SLC.SubsetRows.asRows I.data)) ↔ I.Yes
    rw [SLC.SubsetRows.asRows_over ℚ I.data]
    exact hred
  have hred_real_iff : ∀ I : SSInstance, Nontermination (Over ℝ I.toLoop.data) ↔ I.Yes := by
    intro I
    have hred := (SLC.SubsetRows.reduction I.a I.target).2.2.1
    change Nontermination (Over ℝ (SLC.SubsetRows.asRows I.data)) ↔ I.Yes
    rw [SLC.SubsetRows.asRows_over ℝ I.data]
    exact hred
  have hred_grid_iff : ∀ I : SSInstance,
      (∃ q : ℕ, 0 < q ∧ Nontermination (SLC.Grid.OnGrid I.toLoop.data q)) ↔ I.Yes := by
    intro I
    have hred := (SLC.SubsetRows.reduction I.a I.target).2.2.2
    refine Iff.trans ?_ hred
    constructor
    · rintro ⟨d, hd, _, x, _, hx⟩
      refine ⟨d, hd, x, fun k => ?_⟩
      have hk : Over ℚ (SLC.SubsetRows.asRows I.data) _ _ :=
        (SLC.Grid.grid_iff I.toLoop.data hd _ _).mp (hx k)
      rw [SLC.SubsetRows.asRows_over ℚ I.data] at hk
      exact hk
    · rintro ⟨d, hd, x, hx⟩
      refine ⟨d, hd, x 0, x, rfl, fun k => (SLC.Grid.grid_iff I.toLoop.data hd _ _).mpr ?_⟩
      change Over ℚ (SLC.SubsetRows.asRows I.data) _ _
      rw [SLC.SubsetRows.asRows_over ℚ I.data]
      exact hx k
  have hnp_rat : NPHard M (LoopNT_Rat encLoop) :=
    NPHard.of_reducible M hNP
      (polyReducible_of_loopCompiler M encSS encLoop hinjSS hinjL
        (fun I => I.toLoop) hred_rat_iff (trivialC1_not_nt ℚ) g p t ht hcomp hg_valid hg_bad)
  have hnp_real : NPHard M (LoopNT_Real encLoop) :=
    NPHard.of_reducible M hNP
      (polyReducible_of_loopCompiler M encSS encLoop hinjSS hinjL
        (fun I => I.toLoop) hred_real_iff (trivialC1_not_nt ℝ) g p t ht hcomp hg_valid hg_bad)
  have hnp_grid : NPHard M (LoopNT_Grid encLoop) :=
    NPHard.of_reducible M hNP
      (polyReducible_of_loopCompiler M encSS encLoop hinjSS hinjL
        (fun I => I.toLoop) hred_grid_iff
        (fun ⟨q, hq, h⟩ => trivialC1_not_nt_grid q hq h) g p t ht hcomp hg_valid hg_bad)
  have hco_rat : CoNPHard M (LoopTerm_Rat encLoop) :=
    (coNPHard_co_iff_npHard M).mpr hnp_rat
  have hco_real : CoNPHard M (LoopTerm_Real encLoop) :=
    (coNPHard_co_iff_npHard M).mpr hnp_real
  exact ⟨hnp_rat, hnp_real, hnp_grid, hco_rat, hco_real⟩

/-- **Theorem 1(ii) & Theorem 13 (`Coding.NT`)**:
`NP`-hardness of integer-input `SLC.Coding.NT` and `coNP`-hardness of its complement. -/
theorem theorem1_13_code_npHard
    (hinjSS : Function.Injective encSS) (hinjC : Function.Injective encCode)
    (hNP : NPHard M (SubsetSumLang encSS))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance, g (encSS I) = encCode (SLC.SubsetRows.code I.data))
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encSS I) →
      g x = encCode trivialC1Loop.data.toInput) :
    NPHard M (CodeNT encCode) ∧ CoNPHard M (CodeTerm encCode) := by
  have htriv : ¬ SLC.Coding.NT trivialC1Loop.data.toInput := by
    rw [SLC.Rows.decode_nt]
    rintro ⟨_, x, _, hx⟩
    exact trivialC1_no_step (x 0) (x 1) (hx 0)
  have hred : PolyReducible M (SubsetSumLang encSS) (CodeNT encCode) := by
    refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
    by_cases hx : ∃ I : SSInstance, x = encSS I
    · obtain ⟨I, rfl⟩ := hx
      rw [subsetSumLang_iff hinjSS I, hg_valid I]
      have hnt := (SLC.SubsetRows.reduction I.a I.target).1
      constructor
      · intro hy
        exact ⟨SLC.SubsetRows.code I.data, rfl, hnt.mpr hy⟩
      · rintro ⟨c, heq, hntc⟩
        obtain rfl := hinjC heq
        exact hnt.mp hntc
    · rw [hg_bad x hx]
      constructor
      · rintro ⟨I, rfl, _⟩
        exact absurd ⟨I, rfl⟩ hx
      · rintro ⟨c, heq, hntc⟩
        obtain rfl := hinjC heq
        exact False.elim (htriv hntc)
  have hnp_code := NPHard.of_reducible M hNP hred
  exact ⟨hnp_code, (coNPHard_co_iff_npHard M).mpr hnp_code⟩

/-- **Theorem 17, Corollary 21 & Theorem 29 (`CoverDecision.reduction` & `theorem29_reduction`)**:
`coNP`-hardness of `HasDepth` (over `ℚ` and `ℝ`), `HasCover` (over `ℚ` and `ℝ`),
and `HasDTI` (over `ℚ` and `ℝ`) from `NP`-hardness of `SubsetSum`. -/
theorem theorem21_29_coNPHard
    (hinjSS : Function.Injective encSS) (hinjL : Function.Injective encLoop)
    (hNP : NPHard M (SubsetSumLang encSS))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance, g (encSS I) = encLoop (depthLoop I))
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encSS I) → g x = encLoop trivialC1Loop) :
    CoNPHard M (LoopHasDepth_Rat encLoop) ∧
    CoNPHard M (LoopHasDepth_Real encLoop) ∧
    CoNPHard M (LoopHasCover_Rat encLoop) ∧
    CoNPHard M (LoopHasCover_Real encLoop) ∧
    CoNPHard M (LoopHasDTI_Rat encLoop) ∧
    CoNPHard M (LoopHasDTI_Real encLoop) := by
  have hcoSS : CoNPHard M (co (SubsetSumLang encSS)) :=
    (coNPHard_co_iff_npHard M).mpr hNP
  have htriv_C2 : trivialC1Loop ∈ SLC.Separations.C2 :=
    SLC.Separations.incl12 trivialC1_in_C1
  have htriv_R : SLC.Chain.HasRanking ℝ (Over ℝ trivialC1Loop.data) :=
    trivialC1_hasRanking ℝ
  have hc2_real : ∀ I : SSInstance,
      SLC.Chain.HasRanking ℝ (Over ℝ (depthLoop I).data) ↔ ¬ I.Yes := by
    intro I
    change (∃ d, 1 ≤ d ∧ ∃ a b, SLC.Chain.Rank (K := ℝ) (Over ℝ (depthLoop I).data) d a b) ↔ ¬ I.Yes
    rw [← SLC.Separations.c2_real (depthLoop I)]
    exact depthLoop_in_C2 I
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact CoNPHard.of_reducible M hcoSS
      (polyReducible_co_of_loopCompiler M encSS encLoop hinjSS hinjL
        depthLoop depthLoop_in_C2 htriv_C2 g p t ht hcomp hg_valid hg_bad)
  · exact CoNPHard.of_reducible M hcoSS
      (polyReducible_co_of_loopCompiler M encSS encLoop hinjSS hinjL
        depthLoop hc2_real htriv_R g p t ht hcomp hg_valid hg_bad)
  · exact CoNPHard.of_reducible M hcoSS
      (polyReducible_co_of_loopCompiler M encSS encLoop hinjSS hinjL
        depthLoop (fun I => (depthLoop_coverDecision I).1.1)
        (trivialC1_hasCover ℚ) g p t ht hcomp hg_valid hg_bad)
  · exact CoNPHard.of_reducible M hcoSS
      (polyReducible_co_of_loopCompiler M encSS encLoop hinjSS hinjL
        depthLoop (fun I => (depthLoop_coverDecision I).2.1)
        (trivialC1_hasCover ℝ) g p t ht hcomp hg_valid hg_bad)
  · exact CoNPHard.of_reducible M hcoSS
      (polyReducible_co_of_loopCompiler M encSS encLoop hinjSS hinjL
        depthLoop (fun I => (depthLoop_coverDecision I).1.2)
        (trivialC1_hasDTI ℚ) g p t ht hcomp hg_valid hg_bad)
  · exact CoNPHard.of_reducible M hcoSS
      (polyReducible_co_of_loopCompiler M encSS encLoop hinjSS hinjL
        depthLoop (fun I => (depthLoop_coverDecision I).2.2)
        (trivialC1_hasDTI ℝ) g p t ht hcomp hg_valid hg_bad)

/-- **Corollary 41 (`Separations.Promise.corollary41`)**:
`coNP`-hardness of rational, real, and integer finite-depth ranking even on
real-terminating (`C3`) loops with unbounded integer paths. -/
theorem corollary41_promise_coNPHard
    (hinjSS : Function.Injective encSS) (hinjL : Function.Injective encLoop)
    (hNP : NPHard M (SubsetSumLang encSS))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance,
      g (encSS I) = encLoop (SLC.Separations.Promise.out I.toLoop))
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encSS I) → g x = encLoop trivialC1Loop) :
    (∀ I : SSInstance,
      SLC.Separations.Promise.out I.toLoop ∈ SLC.Separations.C3 ∧
      ∀ n, ∃ z, PathFrom (SLC.Separations.Promise.out I.toLoop).data.Step z n) ∧
    CoNPHard M (LoopHasDepth_Rat encLoop) ∧
    CoNPHard M (LoopHasDepth_Real encLoop) ∧
    CoNPHard M (LoopHasDepth_Int encLoop) := by
  have hcoSS : CoNPHard M (co (SubsetSumLang encSS)) :=
    (coNPHard_co_iff_npHard M).mpr hNP
  have hprom : ∀ I : SSInstance,
      SLC.Separations.Promise.out I.toLoop ∈ SLC.Separations.C3 ∧
      ∀ n, ∃ z, PathFrom (SLC.Separations.Promise.out I.toLoop).data.Step z n := fun I =>
    ⟨(SLC.Separations.Promise.corollary41 I).1, (SLC.Separations.Promise.corollary41 I).2.1⟩
  have hrat_iff : ∀ I : SSInstance,
      SLC.Separations.Promise.out I.toLoop ∈ SLC.Separations.C2 ↔ ¬ I.Yes := fun I =>
    (SLC.Separations.Promise.corollary41 I).2.2.1
  have hreal_iff : ∀ I : SSInstance,
      SLC.Chain.HasRanking ℝ (Over ℝ (SLC.Separations.Promise.out I.toLoop).data) ↔ ¬ I.Yes :=
    fun I => (SLC.Separations.Promise.corollary41 I).2.2.2.1
  have hint_iff : ∀ I : SSInstance,
      SLC.Ranking.HasDepth (SLC.Separations.Promise.out I.toLoop).data.Step ↔ ¬ I.Yes :=
    fun I => (SLC.Separations.Promise.corollary41 I).2.2.2.2
  refine ⟨hprom, ?_, ?_, ?_⟩
  · exact CoNPHard.of_reducible M hcoSS
      (polyReducible_co_of_loopCompiler M encSS encLoop hinjSS hinjL
        (fun I => SLC.Separations.Promise.out I.toLoop) hrat_iff
        (SLC.Separations.incl12 trivialC1_in_C1) g p t ht hcomp hg_valid hg_bad)
  · exact CoNPHard.of_reducible M hcoSS
      (polyReducible_co_of_loopCompiler M encSS encLoop hinjSS hinjL
        (fun I => SLC.Separations.Promise.out I.toLoop) hreal_iff
        (trivialC1_hasRanking ℝ) g p t ht hcomp hg_valid hg_bad)
  · exact CoNPHard.of_reducible M hcoSS
      (polyReducible_co_of_loopCompiler M encSS encLoop hinjSS hinjL
        (fun I => SLC.Separations.Promise.out I.toLoop) hint_iff
        trivialC1_hasDepth g p t ht hcomp hg_valid hg_bad)

/-- **Theorem 17 row 2 & Theorem 39 (`SubsetRows.pairs`)**:
For every strict inclusion `level i ⊂ level j` (`i < j : Fin 5`), the difference
language `level j \ level i` is `DP`-hard via `dpHard_of_wedge` whenever
`SubsetSumLang` is `NP`-hard, `SubsetSumNoLang` is `coNP`-hard, and the
pair compiler `pair (encSS I) (encSS J) ↦ encLoop (pairLoop I J i)` is polytime. -/
theorem theorem39_dpHard
    (hinjSS : Function.Injective encSS) (hinjL : Function.Injective encLoop)
    (hNP : NPHard M (SubsetSumLang encSS))
    (hCoNP : CoNPHard M (SubsetSumNoLang encSS))
    (i j : Fin 5) (hij : i < j)
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I J : SSInstance,
      g (pair (encSS I) (encSS J)) = encLoop (SLC.SubsetRows.pairLoop I J i))
    (hg_bad : ∀ z : Word, (¬ ∃ I J : SSInstance, z = pair (encSS I) (encSS J)) →
      g z = encLoop trivialC1Loop) :
    DPHard M (LoopDiff encLoop i j) := by
  refine dpHard_of_wedge M hNP hCoNP ⟨g, p, t, ht, hcomp, fun z => ?_⟩
  by_cases hz : ∃ I J : SSInstance, z = pair (encSS I) (encSS J)
  · obtain ⟨I, J, rfl⟩ := hz
    rw [wedge_pair, subsetSumLang_iff hinjSS I, subsetSumNoLang_iff hinjSS J, hg_valid I J]
    have hpairs := SLC.SubsetRows.pairs I J i j hij
    constructor
    · intro hIJ
      exact ⟨SLC.SubsetRows.pairLoop I J i, rfl, hpairs.mpr hIJ⟩
    · rintro ⟨P, heq, hdiff⟩
      obtain rfl := hinjL heq
      exact hpairs.mp hdiff
  · rw [hg_bad z hz]
    constructor
    · rintro ⟨u, v, rfl, ⟨I, rfl, _⟩, ⟨J, rfl, _⟩⟩
      exact absurd ⟨I, J, rfl⟩ hz
    · rintro ⟨P, heq, hdiff⟩
      obtain rfl := hinjL heq
      exact False.elim (trivialC1_not_diff i j hdiff)

/-- **Theorem 17 (row 2)**: `DP`-hardness of `C3 \ C2` ("Real-terminating and ¬HasDepth"). -/
theorem theorem17_row2_dpHard
    (hinjSS : Function.Injective encSS) (hinjL : Function.Injective encLoop)
    (hNP : NPHard M (SubsetSumLang encSS))
    (hCoNP : CoNPHard M (SubsetSumNoLang encSS))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I J : SSInstance,
      g (pair (encSS I) (encSS J)) = encLoop (SLC.SubsetRows.pairLoop I J 1))
    (hg_bad : ∀ z : Word, (¬ ∃ I J : SSInstance, z = pair (encSS I) (encSS J)) →
      g z = encLoop trivialC1Loop) :
    DPHard M (LoopDiff encLoop 1 2) :=
  theorem39_dpHard M encSS encLoop hinjSS hinjL hNP hCoNP 1 2 (by decide)
    g p t ht hcomp hg_valid hg_bad

end HardnessBridges

end SLC.Complexity
