import SLC.Paper.ComplexityClasses
import Mathlib.Data.Nat.Pairing

/-!
# Concrete Word-Machine Cost Model

This module instantiates `SLC.Complexity.CostModel` with an explicit,
Turing-complete operational word-machine model `wordCostModel` over binary words
`Word = List Bool`.

## Contents

1. **Syntax & Injective Serialization (`WProg`)**:
   - Primitive word operations (`nil`, `input`, `cons`, `tail`, `ifEmpty`, `ifHead`,
     `seq`, `whileNonEmpty`) together with the structural `CostModel` combinators
     (`constBool`, `neg`, `projFst`, `mapFst`, `prod`, `guardPoly`, `guardExp`).
   - Constructive injective encoding `polyToNat : Polynomial ℕ → ℕ` and
     `encodeWProg : WProg → Word`.
2. **Fuel-Indexed Operational Semantics (`WProg.eval`)**:
   - Returns `some (out, steps, space)` tracking both exact step count and working space.
   - Proves fuel monotonicity (`eval_mono`), determinism (`eval_det`), space bounded by
     steps (`eval_space_le_steps`), and exact fuel sufficiency at the step count
     (`eval_at_steps`).
3. **Instantiation (`wordCostModel : CostModel`)**:
   - Proves `Nonempty SLC.Complexity.CostModel`.
4. **Decidability Extraction, Loop Examples & Unconditional Diagonalization**:
   - Extracts total boolean deciders (`runBounded`, `inP_computable_decider`,
     `inNP_computable_decider`, `inCoNP_computable_decider`, `inDP_computable_decider`,
     `inEXPTIME_computable_decider`, `inNEXPTIME_computable_decider`,
     `inCoNEXPTIME_computable_decider`).
   - Gives an explicit `whileNonEmpty` linear-time loop example (`allTrueProg`).
   - Constructs a diagonal language `diagLang` outside `InP`, `InNP`, `InCoNP`,
     `InDP`, `InPSPACE`, `InEXPTIME`, `InNEXPTIME`, and `InCoNEXPTIME`.
-/

namespace SLC.Complexity.Concrete

open SLC.Complexity

/-! ## 1. Injective serialization of `List ℕ`, `Polynomial ℕ`, and `WProg` -/

/-- Injective encoding of a list of natural numbers into `ℕ`. -/
def listToNat : List ℕ → ℕ
  | [] => 0
  | a :: as => Nat.pair (a + 1) (listToNat as) + 1

theorem listToNat_inj : Function.Injective listToNat := by
  intro xs ys h
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp [listToNat] at h
  | cons x xs ih =>
    cases ys with
    | nil => simp [listToNat] at h
    | cons y ys =>
      simp only [listToNat, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
      obtain ⟨hx, hxs⟩ := h
      have hxy : x = y := by omega
      rw [hxy, ih hxs]

/-- Injective encoding of `Polynomial ℕ` into `ℕ` via its coefficient list up to `natDegree`. -/
noncomputable def polyToNat (p : Polynomial ℕ) : ℕ :=
  listToNat (List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i))

theorem polyToNat_inj : Function.Injective polyToNat := by
  intro p q h
  have hlist := listToNat_inj h
  have hlen : p.natDegree + 1 = q.natDegree + 1 := by
    have hp := congrArg List.length hlist
    simpa using hp
  have hdeg : p.natDegree = q.natDegree := by omega
  ext k
  by_cases hk : k ≤ p.natDegree
  · have h1 : (List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i))[k]? = some (p.coeff k) := by
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
    have h2 : (List.ofFn (fun i : Fin (q.natDegree + 1) => q.coeff i))[k]? = some (q.coeff k) := by
      rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
    have hget : (List.ofFn (fun i : Fin (p.natDegree + 1) => p.coeff i))[k]? =
        (List.ofFn (fun i : Fin (q.natDegree + 1) => q.coeff i))[k]? :=
      congrArg (fun l : List ℕ => l[k]?) hlist
    rw [h1, h2, Option.some.injEq] at hget
    exact hget
  · have hp0 : p.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have hq0 : q.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rw [hp0, hq0]

/-- Syntax of the Turing-complete word machine with compositional `CostModel` combinators. -/
inductive WProg where
  | nil : WProg
  | input : WProg
  | cons : Bool → WProg → WProg
  | tail : WProg → WProg
  | ifEmpty : WProg → WProg → WProg → WProg
  | ifHead : WProg → WProg → WProg → WProg
  | seq : WProg → WProg → WProg
  | whileNonEmpty : WProg → WProg → WProg
  | constBool : Bool → WProg
  | neg : WProg → WProg
  | projFst : WProg
  | mapFst : WProg → WProg
  | prod : WProg → WProg → WProg
  | guardPoly : Polynomial ℕ → WProg → WProg
  | guardExp : Polynomial ℕ → WProg → WProg
  deriving Inhabited

/-- Encode `WProg` injectively into `ℕ`. -/
noncomputable def WProg.toNat : WProg → ℕ
  | .nil => Nat.pair 0 0
  | .input => Nat.pair 1 0
  | .cons b p => Nat.pair 2 (Nat.pair (if b then 1 else 0) p.toNat)
  | .tail p => Nat.pair 3 p.toNat
  | .ifEmpty c t e => Nat.pair 4 (Nat.pair c.toNat (Nat.pair t.toNat e.toNat))
  | .ifHead c t e => Nat.pair 5 (Nat.pair c.toNat (Nat.pair t.toNat e.toNat))
  | .seq p q => Nat.pair 6 (Nat.pair p.toNat q.toNat)
  | .whileNonEmpty c b => Nat.pair 7 (Nat.pair c.toNat b.toNat)
  | .constBool b => Nat.pair 8 (if b then 1 else 0)
  | .neg p => Nat.pair 9 p.toNat
  | .projFst => Nat.pair 10 0
  | .mapFst p => Nat.pair 11 p.toNat
  | .prod p₁ p₂ => Nat.pair 12 (Nat.pair p₁.toNat p₂.toNat)
  | .guardPoly q p => Nat.pair 13 (Nat.pair (polyToNat q) p.toNat)
  | .guardExp q p => Nat.pair 14 (Nat.pair (polyToNat q) p.toNat)

private theorem bool_ite_inj {b₁ b₂ : Bool}
    (h : (if b₁ then (1 : ℕ) else 0) = (if b₂ then 1 else 0)) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp_all

theorem WProg.toNat_inj : Function.Injective WProg.toNat := by
  intro a
  induction a with
  | nil => intro b h; cases b <;> simp_all [WProg.toNat, Nat.pair_eq_pair]
  | input => intro b h; cases b <;> simp_all [WProg.toNat, Nat.pair_eq_pair]
  | cons bb p ih =>
    intro b h
    cases b with
    | cons bc q =>
      simp only [WProg.toNat, Nat.pair_eq_pair, true_and] at h
      rw [bool_ite_inj h.1, ih h.2]
    | _ => simp [WProg.toNat, Nat.pair_eq_pair] at h
  | tail p ih =>
    intro b h
    cases b with
    | tail q =>
      simp only [WProg.toNat, Nat.pair_eq_pair, true_and] at h
      rw [ih h]
    | _ => simp [WProg.toNat, Nat.pair_eq_pair] at h
  | ifEmpty c t e ihc iht ihe =>
    intro b h
    cases b with
    | ifEmpty c' t' e' =>
      simp only [WProg.toNat, Nat.pair_eq_pair, true_and] at h
      rw [ihc h.1, iht h.2.1, ihe h.2.2]
    | _ => simp [WProg.toNat, Nat.pair_eq_pair] at h
  | ifHead c t e ihc iht ihe =>
    intro b h
    cases b with
    | ifHead c' t' e' =>
      simp only [WProg.toNat, Nat.pair_eq_pair, true_and] at h
      rw [ihc h.1, iht h.2.1, ihe h.2.2]
    | _ => simp [WProg.toNat, Nat.pair_eq_pair] at h
  | seq p q ihp ihq =>
    intro b h
    cases b with
    | seq p' q' =>
      simp only [WProg.toNat, Nat.pair_eq_pair, true_and] at h
      rw [ihp h.1, ihq h.2]
    | _ => simp [WProg.toNat, Nat.pair_eq_pair] at h
  | whileNonEmpty c body ihc ihb =>
    intro d h
    cases d with
    | whileNonEmpty c' body' =>
      simp only [WProg.toNat, Nat.pair_eq_pair, true_and] at h
      rw [ihc h.1, ihb h.2]
    | _ => simp [WProg.toNat, Nat.pair_eq_pair] at h
  | constBool bb =>
    intro d h
    cases d with
    | constBool bc =>
      simp only [WProg.toNat, Nat.pair_eq_pair, true_and] at h
      rw [bool_ite_inj h]
    | _ => simp [WProg.toNat, Nat.pair_eq_pair] at h
  | neg p ih =>
    intro d h
    cases d with
    | neg q =>
      simp only [WProg.toNat, Nat.pair_eq_pair, true_and] at h
      rw [ih h]
    | _ => simp [WProg.toNat, Nat.pair_eq_pair] at h
  | projFst => intro d h; cases d <;> simp_all [WProg.toNat, Nat.pair_eq_pair]
  | mapFst p ih =>
    intro d h
    cases d with
    | mapFst q =>
      simp only [WProg.toNat, Nat.pair_eq_pair, true_and] at h
      rw [ih h]
    | _ => simp [WProg.toNat, Nat.pair_eq_pair] at h
  | prod p₁ p₂ ih₁ ih₂ =>
    intro d h
    cases d with
    | prod q₁ q₂ =>
      simp only [WProg.toNat, Nat.pair_eq_pair, true_and] at h
      rw [ih₁ h.1, ih₂ h.2]
    | _ => simp [WProg.toNat, Nat.pair_eq_pair] at h
  | guardPoly q p ih =>
    intro d h
    cases d with
    | guardPoly q' p' =>
      simp only [WProg.toNat, Nat.pair_eq_pair, true_and] at h
      rw [polyToNat_inj h.1, ih h.2]
    | _ => simp [WProg.toNat, Nat.pair_eq_pair] at h
  | guardExp q p ih =>
    intro d h
    cases d with
    | guardExp q' p' =>
      simp only [WProg.toNat, Nat.pair_eq_pair, true_and] at h
      rw [polyToNat_inj h.1, ih h.2]
    | _ => simp [WProg.toNat, Nat.pair_eq_pair] at h

/-- Injective encoding of `WProg` as binary words. -/
noncomputable def encodeWProg (p : WProg) : Word :=
  unary p.toNat

theorem encodeWProg_injective : Function.Injective encodeWProg :=
  fun _ _ h => WProg.toNat_inj (unary_injective h)

/-! ## 2. Fuel-indexed operational semantics `WProg.eval` -/

/-- Select branch based on whether `v` is empty. -/
def emptyBranch (v : Word) (t e : WProg) : WProg :=
  if v.isEmpty then t else e

/-- Select branch based on whether the leading bit of `v` is `true`. -/
def headBranch (v : Word) (t e : WProg) : WProg :=
  match v with
  | true :: _ => t
  | _ => e

/-- Fuel-indexed big-step evaluator returning `(output, steps, space)`.
Every branch preserves `space ≤ steps` and `1 ≤ steps`. -/
noncomputable def WProg.eval : ℕ → WProg → Word → Option (Word × ℕ × ℕ)
  | 0, _, _ => none
  | _ + 1, .nil, _ => some ([], 1, 0)
  | _ + 1, .input, x => some (x, 1, 0)
  | f + 1, .cons b p, x =>
    match WProg.eval f p x with
    | none => none
    | some (v, k, s) => some (b :: v, k + 1, s + 1)
  | f + 1, .tail p, x =>
    match WProg.eval f p x with
    | none => none
    | some (v, k, s) => some (v.tail, k + 1, s)
  | f + 1, .ifEmpty c t e, x =>
    match WProg.eval f c x with
    | none => none
    | some (v, k₁, s₁) =>
      match WProg.eval f (emptyBranch v t e) x with
      | none => none
      | some (u, k₂, s₂) => some (u, k₁ + k₂ + 1, max s₁ s₂)
  | f + 1, .ifHead c t e, x =>
    match WProg.eval f c x with
    | none => none
    | some (v, k₁, s₁) =>
      match WProg.eval f (headBranch v t e) x with
      | none => none
      | some (u, k₂, s₂) => some (u, k₁ + k₂ + 1, max s₁ s₂)
  | f + 1, .seq p q, x =>
    match WProg.eval f p x with
    | none => none
    | some (y, k₁, s₁) =>
      match WProg.eval f q y with
      | none => none
      | some (z, k₂, s₂) => some (z, k₁ + k₂ + 1, max s₁ s₂)
  | f + 1, .whileNonEmpty c b, x =>
    match WProg.eval f c x with
    | none => none
    | some (v, k₁, s₁) =>
      if v.isEmpty then
        some (x, k₁ + 1, s₁)
      else
        match WProg.eval f b x with
        | none => none
        | some (y, k₂, s₂) =>
          match WProg.eval f (.whileNonEmpty c b) y with
          | none => none
          | some (z, k₃, s₃) =>
            some (z, k₁ + k₂ + k₃ + y.length + 1, max s₁ (max s₂ (max s₃ y.length)))
  | _ + 1, .constBool b, _ => some (if b then [true] else [], 1, 0)
  | f + 1, .neg p, x =>
    match WProg.eval f p x with
    | none => none
    | some (out, k, s) => some (if out.isEmpty then [true] else [], k + 1, s)
  | _ + 1, .projFst, z => some (fst z, z.length + 1, 1)
  | f + 1, .mapFst p, z =>
    match unpair z with
    | some (x, y) =>
      match WProg.eval f p x with
      | none => none
      | some (gx, k, s) => some (pair gx y, k + z.length + 1, s + 1)
    | none => some (z, z.length + 1, 1)
  | f + 1, .prod p₁ p₂, x =>
    match WProg.eval f p₁ x with
    | none => none
    | some (y₁, k₁, s₁) =>
      match WProg.eval f p₂ x with
      | none => none
      | some (y₂, k₂, s₂) => some (pair y₁ y₂, k₁ + k₂ + x.length + 1, max s₁ s₂ + 1)
  | f + 1, .guardPoly q p, z =>
    match unpair z with
    | some (x, y) =>
      if y.length ≤ q.eval x.length then
        match WProg.eval f p z with
        | none => none
        | some (out, k, s) => some (out, k + z.length + 1, max s 1)
      else
        some ([], z.length + 1, 1)
    | none => some ([], z.length + 1, 1)
  | f + 1, .guardExp q p, z =>
    match unpair z with
    | some (x, y) =>
      if y.length ≤ 2 ^ q.eval x.length then
        match WProg.eval f p z with
        | none => none
        | some (out, k, s) => some (out, k + 2 ^ q.eval x.length + z.length, max s 1)
      else
        some ([], 2 ^ q.eval (fst z).length + z.length, 1)
    | none => some ([], 2 ^ q.eval (fst z).length + z.length, 1)

@[simp] theorem eval_zero (p : WProg) (x : Word) : WProg.eval 0 p x = none := rfl

/-- Fuel monotonicity: increasing fuel preserves successful evaluations. -/
theorem eval_mono : ∀ {f f' : ℕ} {p : WProg} {x : Word} {r : Word × ℕ × ℕ},
    WProg.eval f p x = some r → f ≤ f' → WProg.eval f' p x = some r := by
  intro f
  induction f with
  | zero =>
    intro f' p x r h
    simp at h
  | succ f ih =>
    intro f' p x r h hle
    obtain ⟨f'', rfl⟩ : ∃ m, f' = m + 1 := by
      cases f' with
      | zero => omega
      | succ m => exact ⟨m, rfl⟩
    have hle' : f ≤ f'' := by omega
    cases p with
    | nil => simpa [WProg.eval] using h
    | input => simpa [WProg.eval] using h
    | constBool b => simpa [WProg.eval] using h
    | projFst => simpa [WProg.eval] using h
    | cons b p =>
      simp only [WProg.eval] at h ⊢
      cases hp : WProg.eval f p x with
      | none => simp [hp] at h
      | some r₁ =>
        simp only [hp] at h
        simp only [ih hp hle']
        exact h
    | tail p =>
      simp only [WProg.eval] at h ⊢
      cases hp : WProg.eval f p x with
      | none => simp [hp] at h
      | some r₁ =>
        simp only [hp] at h
        simp only [ih hp hle']
        exact h
    | neg p =>
      simp only [WProg.eval] at h ⊢
      cases hp : WProg.eval f p x with
      | none => simp [hp] at h
      | some r₁ =>
        simp only [hp] at h
        simp only [ih hp hle']
        exact h
    | ifEmpty c t e =>
      simp only [WProg.eval] at h ⊢
      cases hc : WProg.eval f c x with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨v, k₁, s₁⟩
        simp only [hc] at h
        cases hb : WProg.eval f (emptyBranch v t e) x with
        | none => simp [hb] at h
        | some r₂ =>
          simp only [hb] at h
          simp only [ih hc hle', ih hb hle']
          exact h
    | ifHead c t e =>
      simp only [WProg.eval] at h ⊢
      cases hc : WProg.eval f c x with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨v, k₁, s₁⟩
        simp only [hc] at h
        cases hb : WProg.eval f (headBranch v t e) x with
        | none => simp [hb] at h
        | some r₂ =>
          simp only [hb] at h
          simp only [ih hc hle', ih hb hle']
          exact h
    | seq p q =>
      simp only [WProg.eval] at h ⊢
      cases hp : WProg.eval f p x with
      | none => simp [hp] at h
      | some r₁ =>
        rcases r₁ with ⟨y, k₁, s₁⟩
        simp only [hp] at h
        cases hq : WProg.eval f q y with
        | none => simp [hq] at h
        | some r₂ =>
          simp only [hq] at h
          simp only [ih hp hle', ih hq hle']
          exact h
    | whileNonEmpty c b =>
      simp only [WProg.eval] at h ⊢
      cases hc : WProg.eval f c x with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨v, k₁, s₁⟩
        simp only [hc] at h
        simp only [ih hc hle']
        by_cases hv : v.isEmpty
        · simpa [hv] using h
        · simp only [hv] at h ⊢
          cases hb : WProg.eval f b x with
          | none => simp [hb] at h
          | some r₂ =>
            rcases r₂ with ⟨y, k₂, s₂⟩
            simp only [hb] at h
            cases hw : WProg.eval f (.whileNonEmpty c b) y with
            | none => simp [hw] at h
            | some r₃ =>
              simp only [hw] at h
              simp only [ih hb hle', ih hw hle']
              exact h
    | mapFst p =>
      simp only [WProg.eval] at h ⊢
      cases hz : unpair x with
      | none => simpa [hz] using h
      | some xy =>
        rcases xy with ⟨x₁, x₂⟩
        simp only [hz] at h ⊢
        cases hp : WProg.eval f p x₁ with
        | none => simp [hp] at h
        | some r₁ =>
          simp only [hp] at h
          simp only [ih hp hle']
          exact h
    | prod p₁ p₂ =>
      simp only [WProg.eval] at h ⊢
      cases h1 : WProg.eval f p₁ x with
      | none => simp [h1] at h
      | some r₁ =>
        simp only [h1] at h
        cases h2 : WProg.eval f p₂ x with
        | none => simp [h2] at h
        | some r₂ =>
          simp only [h2] at h
          simp only [ih h1 hle', ih h2 hle']
          exact h
    | guardPoly q p =>
      simp only [WProg.eval] at h ⊢
      cases hz : unpair x with
      | none => simpa [hz] using h
      | some xy =>
        rcases xy with ⟨x₁, y₁⟩
        simp only [hz] at h ⊢
        by_cases hlen : y₁.length ≤ q.eval x₁.length
        · simp only [hlen, ↓reduceIte] at h ⊢
          cases hp : WProg.eval f p x with
          | none => simp [hp] at h
          | some r₁ =>
            simp only [hp] at h
            simp only [ih hp hle']
            exact h
        · simpa [hlen] using h
    | guardExp q p =>
      simp only [WProg.eval] at h ⊢
      cases hz : unpair x with
      | none => simpa [hz] using h
      | some xy =>
        rcases xy with ⟨x₁, y₁⟩
        simp only [hz] at h ⊢
        by_cases hlen : y₁.length ≤ 2 ^ q.eval x₁.length
        · simp only [hlen, ↓reduceIte] at h ⊢
          cases hp : WProg.eval f p x with
          | none => simp [hp] at h
          | some r₁ =>
            simp only [hp] at h
            simp only [ih hp hle']
            exact h
        · simpa [hlen] using h

/-- Determinism of `WProg.eval` across arbitrary fuel levels. -/
theorem eval_det {f₁ f₂ : ℕ} {p : WProg} {x : Word} {r₁ r₂ : Word × ℕ × ℕ}
    (h₁ : WProg.eval f₁ p x = some r₁) (h₂ : WProg.eval f₂ p x = some r₂) : r₁ = r₂ := by
  have e₁ := eval_mono h₁ (le_max_left f₁ f₂)
  have e₂ := eval_mono h₂ (le_max_right f₁ f₂)
  rw [e₁] at e₂
  exact Option.some.inj e₂

/-- Every terminating evaluation uses working space at most its step count and takes ≥ 1 step. -/
theorem eval_space_le_steps_and_pos :
    ∀ {f : ℕ} {p : WProg} {x out : Word} {k s : ℕ},
      WProg.eval f p x = some (out, k, s) → s ≤ k ∧ 1 ≤ k := by
  intro f
  induction f with
  | zero =>
    intro p x out k s h
    simp at h
  | succ f ih =>
    intro p x out k s h
    cases p with
    | nil =>
      simp only [WProg.eval, Option.some.injEq, Prod.mk.injEq] at h
      omega
    | input =>
      simp only [WProg.eval, Option.some.injEq, Prod.mk.injEq] at h
      omega
    | constBool b =>
      simp only [WProg.eval, Option.some.injEq, Prod.mk.injEq] at h
      omega
    | projFst =>
      simp only [WProg.eval, Option.some.injEq, Prod.mk.injEq] at h
      omega
    | cons b p =>
      simp only [WProg.eval] at h
      cases hp : WProg.eval f p x with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨v, k₀, s₀⟩
        simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        obtain ⟨hs, hk⟩ := ih hp
        omega
    | tail p =>
      simp only [WProg.eval] at h
      cases hp : WProg.eval f p x with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨v, k₀, s₀⟩
        simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        obtain ⟨hs, hk⟩ := ih hp
        omega
    | neg p =>
      simp only [WProg.eval] at h
      cases hp : WProg.eval f p x with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨v, k₀, s₀⟩
        simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        obtain ⟨hs, hk⟩ := ih hp
        omega
    | ifEmpty c t e =>
      simp only [WProg.eval] at h
      cases hc : WProg.eval f c x with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨v, k₁, s₁⟩
        simp only [hc] at h
        cases hb : WProg.eval f (emptyBranch v t e) x with
        | none => simp [hb] at h
        | some r₂ =>
          rcases r₂ with ⟨u, k₂, s₂⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h
          obtain ⟨hs₁, hk₁⟩ := ih hc
          obtain ⟨hs₂, hk₂⟩ := ih hb
          omega
    | ifHead c t e =>
      simp only [WProg.eval] at h
      cases hc : WProg.eval f c x with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨v, k₁, s₁⟩
        simp only [hc] at h
        cases hb : WProg.eval f (headBranch v t e) x with
        | none => simp [hb] at h
        | some r₂ =>
          rcases r₂ with ⟨u, k₂, s₂⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h
          obtain ⟨hs₁, hk₁⟩ := ih hc
          obtain ⟨hs₂, hk₂⟩ := ih hb
          omega
    | seq p q =>
      simp only [WProg.eval] at h
      cases hp : WProg.eval f p x with
      | none => simp [hp] at h
      | some r₁ =>
        rcases r₁ with ⟨y, k₁, s₁⟩
        simp only [hp] at h
        cases hq : WProg.eval f q y with
        | none => simp [hq] at h
        | some r₂ =>
          rcases r₂ with ⟨z, k₂, s₂⟩
          simp only [hq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h
          obtain ⟨hs₁, hk₁⟩ := ih hp
          obtain ⟨hs₂, hk₂⟩ := ih hq
          omega
    | whileNonEmpty c b =>
      simp only [WProg.eval] at h
      cases hc : WProg.eval f c x with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨v, k₁, s₁⟩
        simp only [hc] at h
        obtain ⟨hs₁, hk₁⟩ := ih hc
        by_cases hv : v.isEmpty
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h
          omega
        · have hvf : v.isEmpty = false := by
            cases hve : v.isEmpty <;> simp_all
          simp only [hvf, Bool.false_eq_true, ↓reduceIte] at h
          cases hb : WProg.eval f b x with
          | none => simp [hb] at h
          | some r₂ =>
            rcases r₂ with ⟨y, k₂, s₂⟩
            simp only [hb] at h
            cases hw : WProg.eval f (.whileNonEmpty c b) y with
            | none => simp [hw] at h
            | some r₃ =>
              rcases r₃ with ⟨z, k₃, s₃⟩
              simp only [hw, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl, rfl⟩ := h
              obtain ⟨hs₂, hk₂⟩ := ih hb
              obtain ⟨hs₃, hk₃⟩ := ih hw
              omega
    | mapFst p =>
      simp only [WProg.eval] at h
      cases hz : unpair x with
      | none =>
        simp only [hz, Option.some.injEq, Prod.mk.injEq] at h
        omega
      | some xy =>
        rcases xy with ⟨x₁, x₂⟩
        simp only [hz] at h
        cases hp : WProg.eval f p x₁ with
        | none => simp [hp] at h
        | some r =>
          rcases r with ⟨gx, k₀, s₀⟩
          simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h
          obtain ⟨hs, hk⟩ := ih hp
          omega
    | prod p₁ p₂ =>
      simp only [WProg.eval] at h
      cases h1 : WProg.eval f p₁ x with
      | none => simp [h1] at h
      | some r₁ =>
        rcases r₁ with ⟨y₁, k₁, s₁⟩
        simp only [h1] at h
        cases h2 : WProg.eval f p₂ x with
        | none => simp [h2] at h
        | some r₂ =>
          rcases r₂ with ⟨y₂, k₂, s₂⟩
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, rfl⟩ := h
          obtain ⟨hs₁, hk₁⟩ := ih h1
          obtain ⟨hs₂, hk₂⟩ := ih h2
          omega
    | guardPoly q p =>
      simp only [WProg.eval] at h
      cases hz : unpair x with
      | none =>
        simp only [hz, Option.some.injEq, Prod.mk.injEq] at h
        omega
      | some xy =>
        rcases xy with ⟨x₁, y₁⟩
        simp only [hz] at h
        by_cases hlen : y₁.length ≤ q.eval x₁.length
        · simp only [hlen, ↓reduceIte] at h
          cases hp : WProg.eval f p x with
          | none => simp [hp] at h
          | some r =>
            rcases r with ⟨o, k₀, s₀⟩
            simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, rfl⟩ := h
            obtain ⟨hs, hk⟩ := ih hp
            omega
        · simp only [hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          omega
    | guardExp q p =>
      simp only [WProg.eval] at h
      cases hz : unpair x with
      | none =>
        simp only [hz, Option.some.injEq, Prod.mk.injEq] at h
        have hpow : 1 ≤ 2 ^ q.eval (fst x).length := Nat.one_le_two_pow
        omega
      | some xy =>
        rcases xy with ⟨x₁, y₁⟩
        simp only [hz] at h
        by_cases hlen : y₁.length ≤ 2 ^ q.eval x₁.length
        · simp only [hlen, ↓reduceIte] at h
          cases hp : WProg.eval f p x with
          | none => simp [hp] at h
          | some r =>
            rcases r with ⟨o, k₀, s₀⟩
            simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, rfl⟩ := h
            obtain ⟨hs, hk⟩ := ih hp
            have hpow : 1 ≤ 2 ^ q.eval x₁.length := Nat.one_le_two_pow
            omega
        · simp only [hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          have hpow : 1 ≤ 2 ^ q.eval (fst x).length := Nat.one_le_two_pow
          omega

theorem eval_space_le_steps {f : ℕ} {p : WProg} {x out : Word} {k s : ℕ}
    (h : WProg.eval f p x = some (out, k, s)) : s ≤ k :=
  (eval_space_le_steps_and_pos h).1

theorem eval_steps_pos {f : ℕ} {p : WProg} {x out : Word} {k s : ℕ}
    (h : WProg.eval f p x = some (out, k, s)) : 1 ≤ k :=
  (eval_space_le_steps_and_pos h).2

/-- Fuel equal to the exact step count `k` suffices for any terminating evaluation. -/
theorem eval_at_steps :
    ∀ {f : ℕ} {p : WProg} {x out : Word} {k s : ℕ},
      WProg.eval f p x = some (out, k, s) → WProg.eval k p x = some (out, k, s) := by
  intro f
  induction f with
  | zero =>
    intro p x out k s h
    simp at h
  | succ f ih =>
    intro p x out k s h
    cases p with
    | nil =>
      simp only [WProg.eval, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    | input =>
      simp only [WProg.eval, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    | constBool b =>
      simp only [WProg.eval, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    | projFst =>
      simp only [WProg.eval, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    | cons b p =>
      simp only [WProg.eval] at h
      cases hp : WProg.eval f p x with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨v, k₀, s₀⟩
        simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [WProg.eval, ih hp]
    | tail p =>
      simp only [WProg.eval] at h
      cases hp : WProg.eval f p x with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨v, k₀, s₀⟩
        simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [WProg.eval, ih hp]
    | neg p =>
      simp only [WProg.eval] at h
      cases hp : WProg.eval f p x with
      | none => simp [hp] at h
      | some r =>
        rcases r with ⟨v, k₀, s₀⟩
        simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp only [WProg.eval, ih hp]
    | ifEmpty c t e =>
      simp only [WProg.eval] at h
      cases hc : WProg.eval f c x with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨v, k₁, s₁⟩
        simp only [hc] at h
        cases hb : WProg.eval f (emptyBranch v t e) x with
        | none => simp [hb] at h
        | some r₂ =>
          rcases r₂ with ⟨u, k₂, s₂⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hc' := eval_mono (ih hc) (by omega : k₁ ≤ k₁ + k₂)
          have hb' := eval_mono (ih hb) (by omega : k₂ ≤ k₁ + k₂)
          change WProg.eval ((k₁ + k₂) + 1) (WProg.ifEmpty c t e) x = _
          simp only [WProg.eval, hc', hb']
    | ifHead c t e =>
      simp only [WProg.eval] at h
      cases hc : WProg.eval f c x with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨v, k₁, s₁⟩
        simp only [hc] at h
        cases hb : WProg.eval f (headBranch v t e) x with
        | none => simp [hb] at h
        | some r₂ =>
          rcases r₂ with ⟨u, k₂, s₂⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hc' := eval_mono (ih hc) (by omega : k₁ ≤ k₁ + k₂)
          have hb' := eval_mono (ih hb) (by omega : k₂ ≤ k₁ + k₂)
          change WProg.eval ((k₁ + k₂) + 1) (WProg.ifHead c t e) x = _
          simp only [WProg.eval, hc', hb']
    | seq p q =>
      simp only [WProg.eval] at h
      cases hp : WProg.eval f p x with
      | none => simp [hp] at h
      | some r₁ =>
        rcases r₁ with ⟨y, k₁, s₁⟩
        simp only [hp] at h
        cases hq : WProg.eval f q y with
        | none => simp [hq] at h
        | some r₂ =>
          rcases r₂ with ⟨z, k₂, s₂⟩
          simp only [hq, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hp' := eval_mono (ih hp) (by omega : k₁ ≤ k₁ + k₂)
          have hq' := eval_mono (ih hq) (by omega : k₂ ≤ k₁ + k₂)
          change WProg.eval ((k₁ + k₂) + 1) (WProg.seq p q) x = _
          simp only [WProg.eval, hp', hq']
    | whileNonEmpty c b =>
      simp only [WProg.eval] at h
      cases hc : WProg.eval f c x with
      | none => simp [hc] at h
      | some r₁ =>
        rcases r₁ with ⟨v, k₁, s₁⟩
        simp only [hc] at h
        by_cases hv : v.isEmpty
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp only [WProg.eval, ih hc, hv, ↓reduceIte]
        · have hvf : v.isEmpty = false := by
            cases hve : v.isEmpty <;> simp_all
          simp only [hvf, Bool.false_eq_true, ↓reduceIte] at h
          cases hb : WProg.eval f b x with
          | none => simp [hb] at h
          | some r₂ =>
            rcases r₂ with ⟨y, k₂, s₂⟩
            simp only [hb] at h
            cases hw : WProg.eval f (.whileNonEmpty c b) y with
            | none => simp [hw] at h
            | some r₃ =>
              rcases r₃ with ⟨z, k₃, s₃⟩
              simp only [hw, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              have hc' := eval_mono (ih hc) (by omega : k₁ ≤ k₁ + k₂ + k₃ + y.length)
              have hb' := eval_mono (ih hb) (by omega : k₂ ≤ k₁ + k₂ + k₃ + y.length)
              have hw' := eval_mono (ih hw) (by omega : k₃ ≤ k₁ + k₂ + k₃ + y.length)
              change WProg.eval ((k₁ + k₂ + k₃ + y.length) + 1) (WProg.whileNonEmpty c b) x = _
              simp only [WProg.eval, hc', hvf, Bool.false_eq_true, ↓reduceIte, hb', hw']
    | mapFst p =>
      simp only [WProg.eval] at h
      cases hz : unpair x with
      | none =>
        simp only [hz, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [WProg.eval, hz]
      | some xy =>
        rcases xy with ⟨x₁, x₂⟩
        simp only [hz] at h
        cases hp : WProg.eval f p x₁ with
        | none => simp [hp] at h
        | some r =>
          rcases r with ⟨gx, k₀, s₀⟩
          simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hp' := eval_mono (ih hp) (by omega : k₀ ≤ k₀ + x.length)
          change WProg.eval ((k₀ + x.length) + 1) (WProg.mapFst p) x = _
          simp [WProg.eval, hz, hp']
    | prod p₁ p₂ =>
      simp only [WProg.eval] at h
      cases h1 : WProg.eval f p₁ x with
      | none => simp [h1] at h
      | some r₁ =>
        rcases r₁ with ⟨y₁, k₁, s₁⟩
        simp only [h1] at h
        cases h2 : WProg.eval f p₂ x with
        | none => simp [h2] at h
        | some r₂ =>
          rcases r₂ with ⟨y₂, k₂, s₂⟩
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have h1' := eval_mono (ih h1) (by omega : k₁ ≤ k₁ + k₂ + x.length)
          have h2' := eval_mono (ih h2) (by omega : k₂ ≤ k₁ + k₂ + x.length)
          change WProg.eval ((k₁ + k₂ + x.length) + 1) (WProg.prod p₁ p₂) x = _
          simp [WProg.eval, h1', h2']
    | guardPoly q p =>
      simp only [WProg.eval] at h
      cases hz : unpair x with
      | none =>
        simp only [hz, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp [WProg.eval, hz]
      | some xy =>
        rcases xy with ⟨x₁, y₁⟩
        simp only [hz] at h
        by_cases hlen : y₁.length ≤ q.eval x₁.length
        · simp only [hlen, ↓reduceIte] at h
          cases hp : WProg.eval f p x with
          | none => simp [hp] at h
          | some r =>
            rcases r with ⟨o, k₀, s₀⟩
            simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hp' := eval_mono (ih hp) (by omega : k₀ ≤ k₀ + x.length)
            change WProg.eval ((k₀ + x.length) + 1) (WProg.guardPoly q p) x = _
            simp [WProg.eval, hz, hlen, hp']
        · simp only [hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          simp [WProg.eval, hz, hlen]
    | guardExp q p =>
      simp only [WProg.eval] at h
      cases hz : unpair x with
      | none =>
        simp only [hz, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have hpow : 1 ≤ 2 ^ q.eval (fst x).length := Nat.one_le_two_pow
        obtain ⟨m, hm⟩ : ∃ m, 2 ^ q.eval (fst x).length + x.length = m + 1 :=
          ⟨2 ^ q.eval (fst x).length + x.length - 1, by omega⟩
        conv_lhs => rw [hm]
        simp [WProg.eval, hz]
      | some xy =>
        rcases xy with ⟨x₁, y₁⟩
        simp only [hz] at h
        by_cases hlen : y₁.length ≤ 2 ^ q.eval x₁.length
        · simp only [hlen, ↓reduceIte] at h
          cases hp : WProg.eval f p x with
          | none => simp [hp] at h
          | some r =>
            rcases r with ⟨o, k₀, s₀⟩
            simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have hpow : 1 ≤ 2 ^ q.eval x₁.length := Nat.one_le_two_pow
            obtain ⟨m, hm⟩ : ∃ m, k₀ + 2 ^ q.eval x₁.length + x.length = m + 1 :=
              ⟨k₀ + 2 ^ q.eval x₁.length + x.length - 1, by omega⟩
            have hp' := eval_mono (ih hp) (by omega : k₀ ≤ m)
            conv_lhs => rw [hm]
            simp [WProg.eval, hz, hlen, hp']
        · simp only [hlen, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have hpow : 1 ≤ 2 ^ q.eval (fst x).length := Nat.one_le_two_pow
          obtain ⟨m, hm⟩ : ∃ m, 2 ^ q.eval (fst x).length + x.length = m + 1 :=
            ⟨2 ^ q.eval (fst x).length + x.length - 1, by omega⟩
          conv_lhs => rw [hm]
          simp [WProg.eval, hz, hlen]

/-! ## 3. Halting relations and `wordCostModel : SLC.Complexity.CostModel` -/

/-- `p` halts on `x` with output `out` in at most `n` steps. -/
def Halts (p : WProg) (x _w out : Word) (n : ℕ) : Prop :=
  ∃ f k s, k ≤ n ∧ WProg.eval f p x = some (out, k, s)

/-- `p` halts on `x` with output `out` using at most `m` working space. -/
def HaltsSpace (p : WProg) (x _w out : Word) (m : ℕ) : Prop :=
  ∃ f k s, s ≤ m ∧ WProg.eval f p x = some (out, k, s)

theorem halts_iff_eval_bound {p : WProg} {x w out : Word} {n : ℕ} :
    Halts p x w out n ↔ ∃ k s, k ≤ n ∧ WProg.eval n p x = some (out, k, s) := by
  constructor
  · rintro ⟨f, k, s, hk, hev⟩
    exact ⟨k, s, hk, eval_mono (eval_at_steps hev) hk⟩
  · rintro ⟨k, s, hk, hev⟩
    exact ⟨n, k, s, hk, hev⟩

theorem halts_out_unique {p : WProg} {x w o₁ o₂ : Word} {n₁ n₂ : ℕ}
    (h₁ : Halts p x w o₁ n₁) (h₂ : Halts p x w o₂ n₂) : o₁ = o₂ := by
  obtain ⟨f₁, k₁, s₁, -, e₁⟩ := h₁
  obtain ⟨f₂, k₂, s₂, -, e₂⟩ := h₂
  exact congrArg Prod.fst (eval_det e₁ e₂)

theorem haltsSpace_out_unique {p : WProg} {x w o₁ o₂ : Word} {s₁ s₂ : ℕ}
    (h₁ : HaltsSpace p x w o₁ s₁) (h₂ : HaltsSpace p x w o₂ s₂) : o₁ = o₂ := by
  obtain ⟨f₁, k₁, sp₁, -, e₁⟩ := h₁
  obtain ⟨f₂, k₂, sp₂, -, e₂⟩ := h₂
  exact congrArg Prod.fst (eval_det e₁ e₂)

theorem halts_mono {p : WProg} {x w out : Word} {n n' : ℕ}
    (h : Halts p x w out n) (hn : n ≤ n') : Halts p x w out n' := by
  obtain ⟨f, k, s, hk, hev⟩ := h
  exact ⟨f, k, s, hk.trans hn, hev⟩

theorem haltsSpace_mono {p : WProg} {x w out : Word} {s s' : ℕ}
    (h : HaltsSpace p x w out s) (hs : s ≤ s') : HaltsSpace p x w out s' := by
  obtain ⟨f, k, sp, hsp, hev⟩ := h
  exact ⟨f, k, sp, hsp.trans hs, hev⟩

theorem haltsSpace_of_halts {p : WProg} {x w out : Word} {n : ℕ}
    (h : Halts p x w out n) : HaltsSpace p x w out (x.length + n) := by
  obtain ⟨f, k, s, hk, hev⟩ := h
  exact ⟨f, k, s, (eval_space_le_steps hev).trans (hk.trans (Nat.le_add_left n x.length)), hev⟩

theorem halts_seq {p q : WProg} {x w y z : Word} {n m : ℕ}
    (hp : Halts p x w y n) (hq : ∀ w', Halts q y w' z m) :
    Halts (.seq p q) x w z (n + m + 1) := by
  obtain ⟨f₁, k₁, s₁, hk₁, e₁⟩ := hp
  obtain ⟨f₂, k₂, s₂, hk₂, e₂⟩ := hq []
  refine ⟨max f₁ f₂ + 1, k₁ + k₂ + 1, max s₁ s₂, by omega, ?_⟩
  simp only [WProg.eval, eval_mono e₁ (le_max_left f₁ f₂), eval_mono e₂ (le_max_right f₁ f₂)]

theorem haltsSpace_seq {p q : WProg} {x w y z : Word} {s₁ s₂ : ℕ}
    (hp : HaltsSpace p x w y s₁) (hq : ∀ w', HaltsSpace q y w' z s₂) :
    HaltsSpace (.seq p q) x w z (max s₁ s₂ + 0) := by
  obtain ⟨f₁, k₁, sp₁, hs₁, e₁⟩ := hp
  obtain ⟨f₂, k₂, sp₂, hs₂, e₂⟩ := hq []
  refine ⟨max f₁ f₂ + 1, k₁ + k₂ + 1, max sp₁ sp₂, by omega, ?_⟩
  simp only [WProg.eval, eval_mono e₁ (le_max_left f₁ f₂), eval_mono e₂ (le_max_right f₁ f₂)]

theorem halts_idProgram (x w : Word) : Halts .input x w x 1 :=
  ⟨1, 1, 0, le_rfl, rfl⟩

theorem haltsSpace_idProgram (x w : Word) : HaltsSpace .input x w x (x.length + 0) :=
  ⟨1, 1, 0, Nat.zero_le _, rfl⟩

theorem halts_constProgram (b : Bool) (x w : Word) :
    Halts (.constBool b) x w (if b then [true] else []) 1 :=
  ⟨1, 1, 0, le_rfl, rfl⟩

theorem haltsSpace_constProgram (b : Bool) (x w : Word) :
    HaltsSpace (.constBool b) x w (if b then [true] else []) 0 :=
  ⟨1, 1, 0, le_rfl, rfl⟩

theorem halts_negProgram {p : WProg} {x w out : Word} {n : ℕ}
    (h : Halts p x w out n) :
    Halts (.neg p) x w (if out.isEmpty then [true] else []) (n + 1) := by
  obtain ⟨f, k, s, hk, hev⟩ := h
  refine ⟨f + 1, k + 1, s, by omega, ?_⟩
  simp only [WProg.eval, hev]

theorem haltsSpace_negProgram {p : WProg} {x w out : Word} {s : ℕ}
    (h : HaltsSpace p x w out s) :
    HaltsSpace (.neg p) x w (if out.isEmpty then [true] else []) (s + 0) := by
  obtain ⟨f, k, sp, hsp, hev⟩ := h
  refine ⟨f + 1, k + 1, sp, by omega, ?_⟩
  simp only [WProg.eval, hev]

theorem halts_projFst (z w : Word) : Halts .projFst z w (fst z) (z.length + 1) :=
  ⟨1, z.length + 1, 1, le_rfl, rfl⟩

theorem halts_mapFst {p : WProg} {g : Word → Word} {t : ℕ → ℕ} {z w : Word}
    (hp : ∀ x w', Halts p x w' (g x) (t x.length)) (ht : PolyTime t) :
    Halts (.mapFst p) z w (mapFstWord g z) (t z.length + z.length + 1) := by
  cases hz : unpair z with
  | none =>
    refine ⟨1, z.length + 1, 1, by omega, ?_⟩
    simp [WProg.eval, hz, mapFstWord]
  | some xy =>
    rcases xy with ⟨x, y⟩
    have hzx : z = pair x y := pair_of_unpair hz
    have hlen : x.length ≤ z.length := by
      rw [hzx, length_pair]
      omega
    obtain ⟨f, k, s, hk, hev⟩ := hp x []
    have hk' : k ≤ t z.length := hk.trans (ht.mono hlen)
    refine ⟨f + 1, k + z.length + 1, s + 1, by omega, ?_⟩
    simp [WProg.eval, hz, hev, mapFstWord]

theorem halts_prodProgram {p₁ p₂ : WProg} {x w y₁ y₂ : Word} {n₁ n₂ : ℕ}
    (h₁ : ∀ w₁, Halts p₁ x w₁ y₁ n₁) (h₂ : ∀ w₂, Halts p₂ x w₂ y₂ n₂) :
    Halts (.prod p₁ p₂) x w (pair y₁ y₂) (n₁ + n₂ + x.length + 1) := by
  obtain ⟨f₁, k₁, s₁, hk₁, e₁⟩ := h₁ []
  obtain ⟨f₂, k₂, s₂, hk₂, e₂⟩ := h₂ []
  refine ⟨max f₁ f₂ + 1, k₁ + k₂ + x.length + 1, max s₁ s₂ + 1, by omega, ?_⟩
  simp only [WProg.eval, eval_mono e₁ (le_max_left f₁ f₂), eval_mono e₂ (le_max_right f₁ f₂)]

theorem halts_guardWitnessPoly_ok {q : Polynomial ℕ} {p : WProg} {x y w out : Word} {n : ℕ}
    (hy : y.length ≤ q.eval x.length) (hp : Halts p (pair x y) w out n) :
    Halts (.guardPoly q p) (pair x y) w out (n + (q + Polynomial.X + 1).eval (pair x y).length) := by
  obtain ⟨f, k, s, hk, hev⟩ := hp
  refine ⟨f + 1, k + (pair x y).length + 1, max s 1, ?_, ?_⟩
  · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    omega
  · simp [WProg.eval, hy, hev]

theorem halts_guardWitnessPoly_fail {q : Polynomial ℕ} {p : WProg} {z w : Word}
    (hfail : ∀ x y, z = pair x y → ¬ y.length ≤ q.eval x.length) :
    Halts (.guardPoly q p) z w [] ((q + Polynomial.X + 1).eval z.length) := by
  cases hz : unpair z with
  | none =>
    refine ⟨1, z.length + 1, 1, ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      omega
    · simp [WProg.eval, hz]
  | some xy =>
    rcases xy with ⟨x, y⟩
    have hnot : ¬ y.length ≤ q.eval x.length := hfail x y (pair_of_unpair hz)
    refine ⟨1, z.length + 1, 1, ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
      omega
    · simp [WProg.eval, hz, hnot]

theorem halts_guardWitnessExp_ok {q : Polynomial ℕ} {p : WProg} {x y w out : Word} {n : ℕ}
    (hy : y.length ≤ 2 ^ q.eval x.length) (hp : Halts p (pair x y) w out n) :
    Halts (.guardExp q p) (pair x y) w out (n + 2 ^ q.eval x.length + (pair x y).length) := by
  obtain ⟨f, k, s, hk, hev⟩ := hp
  refine ⟨f + 1, k + 2 ^ q.eval x.length + (pair x y).length, max s 1, by omega, ?_⟩
  simp [WProg.eval, hy, hev]

theorem halts_guardWitnessExp_fail {q : Polynomial ℕ} {p : WProg} {z w : Word}
    (hfail : ∀ x y, z = pair x y → ¬ y.length ≤ 2 ^ q.eval x.length) :
    Halts (.guardExp q p) z w [] (2 ^ q.eval (fst z).length + z.length) := by
  cases hz : unpair z with
  | none =>
    refine ⟨1, 2 ^ q.eval (fst z).length + z.length, 1, le_rfl, ?_⟩
    simp [WProg.eval, hz]
  | some xy =>
    rcases xy with ⟨x, y⟩
    have hpair : z = pair x y := pair_of_unpair hz
    have hnot : ¬ y.length ≤ 2 ^ q.eval x.length := hfail x y hpair
    refine ⟨1, 2 ^ q.eval (fst z).length + z.length, 1, le_rfl, ?_⟩
    simp [WProg.eval, hnot, hpair]

/-- Explicit, Turing-complete, computable instantiation of `SLC.Complexity.CostModel`. -/
noncomputable def wordCostModel : SLC.Complexity.CostModel where
  Program := WProg
  encode := encodeWProg
  encode_injective := encodeWProg_injective
  Halts := Halts
  HaltsSpace := HaltsSpace
  halts_out_unique := halts_out_unique
  haltsSpace_out_unique := haltsSpace_out_unique
  halts_mono := halts_mono
  haltsSpace_mono := haltsSpace_mono
  haltsSpace_of_halts := haltsSpace_of_halts
  seq := WProg.seq
  seqCost := 1
  halts_seq := halts_seq
  seqSpaceOverhead := 0
  haltsSpace_seq := haltsSpace_seq
  idProgram := WProg.input
  idCost := 1
  halts_idProgram := halts_idProgram
  idSpace := 0
  haltsSpace_idProgram := haltsSpace_idProgram
  constProgram := WProg.constBool
  constCost := 1
  halts_constProgram := halts_constProgram
  constSpace := 0
  haltsSpace_constProgram := haltsSpace_constProgram
  negProgram := WProg.neg
  negCost := 1
  halts_negProgram := halts_negProgram
  negSpaceOverhead := 0
  haltsSpace_negProgram := haltsSpace_negProgram
  projFst := WProg.projFst
  projFstCost := 1
  halts_projFst := halts_projFst
  mapFst := WProg.mapFst
  mapFstCost := 1
  halts_mapFst := halts_mapFst
  prodProgram := WProg.prod
  prodCost := 1
  halts_prodProgram := halts_prodProgram
  guardWitnessPoly := WProg.guardPoly
  guardPolyBound := fun q => q + Polynomial.X + 1
  halts_guardWitnessPoly_ok := halts_guardWitnessPoly_ok
  halts_guardWitnessPoly_fail := halts_guardWitnessPoly_fail
  guardWitnessExp := WProg.guardExp
  guardExpBound := fun q => q
  halts_guardWitnessExp_ok := halts_guardWitnessExp_ok
  halts_guardWitnessExp_fail := halts_guardWitnessExp_fail

theorem nonempty_costModel : Nonempty SLC.Complexity.CostModel :=
  ⟨wordCostModel⟩

/-! ## 4. Computable decider extraction, concrete loop example, and diagonalization -/

/-- Bounded deterministic boolean runner for `WProg`. -/
noncomputable def runBounded (p : WProg) (x : Word) (n : ℕ) : Bool :=
  match WProg.eval n p x with
  | some (out, k, _) => decide (k ≤ n ∧ out ≠ [])
  | none => false

theorem decides_iff_runBounded {p : WProg} {L : Lang} {t : ℕ → ℕ}
    (hdec : Decides wordCostModel p L t) (x : Word) :
    L x ↔ runBounded p x (t x.length) = true := by
  obtain ⟨out, hhalt, hiff⟩ := hdec x
  have hh : Halts p x [] out (t x.length) := hhalt []
  obtain ⟨k, s, hk, hev⟩ := halts_iff_eval_bound.mp hh
  simp only [runBounded, hev, decide_eq_true_eq, hk, true_and, hiff]

/-- Exhaustive finite list of all binary words of length at most `n`. -/
def allWordsUpTo : ℕ → List Word
  | 0 => [[]]
  | n + 1 => [] :: ((allWordsUpTo n).map (false :: ·) ++ (allWordsUpTo n).map (true :: ·))

theorem mem_allWordsUpTo : ∀ (n : ℕ) (w : Word), w ∈ allWordsUpTo n ↔ w.length ≤ n := by
  intro n
  induction n with
  | zero =>
    intro w
    cases w <;> simp [allWordsUpTo]
  | succ n ih =>
    intro w
    cases w with
    | nil => simp [allWordsUpTo]
    | cons b ws =>
      cases b <;> simp [allWordsUpTo, ih]

/-- Bounded existential verifier runner over all certificates up to length `bound`. -/
noncomputable def runBoundedExists (v : WProg) (bound : ℕ → ℕ) (stepBound : ℕ → ℕ)
    (x : Word) : Bool :=
  (allWordsUpTo (bound x.length)).any (fun w => runBounded v (pair x w) (stepBound (pair x w).length))

theorem inP_computable_decider {L : Lang} (h : InP wordCostModel L) :
    ∃ f : Word → Bool, ∀ x, L x ↔ f x = true := by
  obtain ⟨p, t, _, hdec⟩ := h
  exact ⟨fun x => runBounded p x (t x.length), decides_iff_runBounded hdec⟩

theorem inEXPTIME_computable_decider {L : Lang} (h : InEXPTIME wordCostModel L) :
    ∃ f : Word → Bool, ∀ x, L x ↔ f x = true := by
  obtain ⟨p, e, hdec⟩ := h
  exact ⟨fun x => runBounded p x (2 ^ e.eval x.length), decides_iff_runBounded hdec⟩

theorem inNP_computable_decider {L : Lang} (h : InNP wordCostModel L) :
    ∃ f : Word → Bool, ∀ x, L x ↔ f x = true := by
  obtain ⟨V, v, t, q, _, hdec, hspec⟩ := h
  refine ⟨runBoundedExists v (fun n => q.eval n) t, fun x => ?_⟩
  rw [hspec x]
  simp only [runBoundedExists, List.any_eq_true, mem_allWordsUpTo]
  constructor
  · rintro ⟨w, hw, hv⟩
    exact ⟨w, hw, (decides_iff_runBounded hdec (pair x w)).mp hv⟩
  · rintro ⟨w, hw, hv⟩
    exact ⟨w, hw, (decides_iff_runBounded hdec (pair x w)).mpr hv⟩

theorem inCoNP_computable_decider {L : Lang} (h : InCoNP wordCostModel L) :
    ∃ f : Word → Bool, ∀ x, L x ↔ f x = true := by
  obtain ⟨f, hf⟩ := inNP_computable_decider h
  refine ⟨fun x => !(f x), fun x => ?_⟩
  have hco : ¬ L x ↔ f x = true := hf x
  rw [← not_not (a := L x), hco]
  simp

theorem inDP_computable_decider {L : Lang} (h : InDP wordCostModel L) :
    ∃ f : Word → Bool, ∀ x, L x ↔ f x = true := by
  obtain ⟨L₁, L₂, h1, h2, hiff⟩ := h
  obtain ⟨f₁, hf₁⟩ := inNP_computable_decider h1
  obtain ⟨f₂, hf₂⟩ := inCoNP_computable_decider h2
  refine ⟨fun x => f₁ x && f₂ x, fun x => ?_⟩
  simp [hiff x, hf₁ x, hf₂ x]

theorem inNEXPTIME_computable_decider {L : Lang} (h : InNEXPTIME wordCostModel L) :
    ∃ f : Word → Bool, ∀ x, L x ↔ f x = true := by
  obtain ⟨V, v, p, q, hdec, hspec⟩ := h
  refine ⟨fun x => (allWordsUpTo (2 ^ q.eval x.length)).any
    (fun w => runBounded v (pair x w) (2 ^ p.eval x.length)), fun x => ?_⟩
  rw [hspec x]
  simp only [List.any_eq_true, mem_allWordsUpTo]
  constructor
  · rintro ⟨w, hw, hv⟩
    obtain ⟨out, hhalt, hiff⟩ := hdec x w hw
    have hh : Halts v (pair x w) [] out (2 ^ p.eval x.length) := hhalt []
    obtain ⟨k, s, hk, hev⟩ := halts_iff_eval_bound.mp hh
    refine ⟨w, hw, ?_⟩
    simp [runBounded, hev, hk, hiff.mp hv]
  · rintro ⟨w, hw, hrun⟩
    obtain ⟨out, hhalt, hiff⟩ := hdec x w hw
    have hh : Halts v (pair x w) [] out (2 ^ p.eval x.length) := hhalt []
    obtain ⟨k, s, hk, hev⟩ := halts_iff_eval_bound.mp hh
    simp only [runBounded, hev, decide_eq_true_eq, hk, true_and] at hrun
    exact ⟨w, hw, hiff.mpr hrun⟩

theorem inCoNEXPTIME_computable_decider {L : Lang} (h : InCoNEXPTIME wordCostModel L) :
    ∃ f : Word → Bool, ∀ x, L x ↔ f x = true := by
  obtain ⟨f, hf⟩ := inNEXPTIME_computable_decider h
  refine ⟨fun x => !(f x), fun x => ?_⟩
  have hco : ¬ L x ↔ f x = true := hf x
  rw [← not_not (a := L x), hco]
  simp

/-! ### Concrete loop example: `allTrueProg` -/

/-- A `whileNonEmpty` program that checks whether every bit of the input word is `true`. -/
def allTrueProg : WProg :=
  .seq (.whileNonEmpty (.ifHead .input .input .nil) (.tail .input)) (.neg .input)

private lemma eval_ifHead_true (bs : Word) (f : ℕ) :
    WProg.eval (f + 2) (.ifHead .input .input .nil) (true :: bs) = some (true :: bs, 3, 0) := by
  simp [WProg.eval, headBranch]

private lemma eval_tail_cons (b : Bool) (bs : Word) (f : ℕ) :
    WProg.eval (f + 2) (.tail .input) (b :: bs) = some (bs, 2, 0) := by
  simp [WProg.eval]

private theorem eval_allTrue_loop (x : Word) :
    ∃ k s, k ≤ x.length * x.length + 6 * x.length + 4 ∧ s ≤ x.length + 1 ∧
      WProg.eval (x.length * x.length + 6 * x.length + 4)
        (.whileNonEmpty (.ifHead .input .input .nil) (.tail .input)) x =
        some (if x.all (· == true) then [] else x.dropWhile (· == true), k, s) := by
  induction x with
  | nil =>
    refine ⟨4, 0, by simp, by simp, ?_⟩
    rw [show ([].length * [].length + 6 * [].length + 4 : ℕ) = 3 + 1 by simp]
    simp [WProg.eval, headBranch]
  | cons b bs ih =>
    cases b with
    | false =>
      refine ⟨4, 0, by simp, by simp, ?_⟩
      rw [show ((false :: bs).length * (false :: bs).length + 6 * (false :: bs).length + 4 : ℕ) =
        ((bs.length + 1) * (bs.length + 1) + 6 * (bs.length + 1) + 3) + 1 by simp]
      simp [WProg.eval, headBranch]
    | true =>
      obtain ⟨k, s, hk, hs, hev⟩ := ih
      let F : ℕ := (bs.length + 1) * (bs.length + 1) + 6 * (bs.length + 1) + 3
      have hF : (true :: bs).length * (true :: bs).length + 6 * (true :: bs).length + 4 = F + 1 := by
        simp [F]
      have hF2 : F = (F - 2) + 2 := by
        dsimp [F]
        omega
      have hcond :
          WProg.eval F (.ifHead .input .input .nil) (true :: bs) = some (true :: bs, 3, 0) := by
        rw [hF2]; exact eval_ifHead_true bs (F - 2)
      have htail : WProg.eval F (.tail .input) (true :: bs) = some (bs, 2, 0) := by
        rw [hF2]; exact eval_tail_cons true bs (F - 2)
      have hev' :
          WProg.eval F (.whileNonEmpty (.ifHead .input .input .nil) (.tail .input)) bs =
            some (if bs.all (· == true) then [] else bs.dropWhile (· == true), k, s) := by
        refine eval_mono hev ?_
        dsimp [F]
        nlinarith
      refine ⟨3 + 2 + k + bs.length + 1, max 0 (max 0 (max s bs.length)), ?_, ?_, ?_⟩
      · simp only [List.length_cons]
        nlinarith
      · simp only [List.length_cons]
        omega
      · rw [hF]
        rw [WProg.eval, hcond]
        simp [htail, hev']

private theorem dropWhile_true_not_empty {x : Word} (hx : ¬ (x.all (· == true) = true)) :
    (x.dropWhile (· == true)).isEmpty = false := by
  induction x with
  | nil => simp at hx
  | cons b bs ih =>
    cases b with
    | false => simp
    | true =>
      simp only [List.all_cons, beq_self_eq_true, Bool.true_and] at hx
      simpa using ih hx

theorem allTrueProg_inP : InP wordCostModel (fun x => ∀ b ∈ x, b = true) := by
  refine ⟨allTrueProg, fun n => n * n + 6 * n + 7,
    ((polyTime_id.mul polyTime_id).add ((polyTime_id.constMul 6).addConst 7)), fun x => ?_⟩
  obtain ⟨k, s, hk, _, hev⟩ := eval_allTrue_loop x
  let loopOut := if x.all (· == true) then [] else x.dropWhile (· == true)
  refine ⟨if loopOut.isEmpty then [true] else [], fun w => ?_, ?_⟩
  · refine ⟨x.length * x.length + 6 * x.length + 7, k + 2 + 1, max s 0,
      by dsimp only; omega, ?_⟩
    have hloop :
        WProg.eval (x.length * x.length + 6 * x.length + 6)
          (.whileNonEmpty (.ifHead .input .input .nil) (.tail .input)) x =
          some (loopOut, k, s) :=
      eval_mono hev (by omega)
    have hneg :
        WProg.eval (x.length * x.length + 6 * x.length + 6) (.neg .input) loopOut =
          some (if loopOut.isEmpty then [true] else [], 2, 0) := by
      rw [show x.length * x.length + 6 * x.length + 6 =
        (x.length * x.length + 6 * x.length + 5) + 1 by omega]
      simp [WProg.eval]
    rw [show x.length * x.length + 6 * x.length + 7 =
      (x.length * x.length + 6 * x.length + 6) + 1 by omega]
    rw [allTrueProg, WProg.eval, hloop]
    dsimp only
    rw [hneg]
  · by_cases hall : x.all (· == true) = true
    · have hall' : ∀ b ∈ x, b = true := fun b hb =>
        of_decide_eq_true (List.all_eq_true.mp hall b hb)
      simp only [loopOut, hall, ↓reduceIte, List.isEmpty_nil, ne_eq, List.cons_ne_self,
        not_false_eq_true, iff_true]
      exact hall'
    · have hne : (x.dropWhile (· == true)).isEmpty = false := dropWhile_true_not_empty hall
      have hnot : ¬ ∀ b ∈ x, b = true := fun h =>
        hall (List.all_eq_true.mpr (fun b hb => by simp [h b hb]))
      simp only [loopOut, hall, ↓reduceIte, hne, Bool.false_eq_true, ne_eq, not_true_eq_false,
        iff_false]
      exact hnot

/-! ### Unconditional non-triviality via Cantor diagonalization -/

/-- A diagonal language that lies outside every bounded class of `wordCostModel`. -/
noncomputable def diagLang : Lang := fun x =>
  (∀ (v : WProg) (q : Polynomial ℕ),
    x = unary (Nat.pair 0 (Nat.pair v.toNat (polyToNat q))) →
      ¬ ∃ w : Word, w.length ≤ 2 ^ q.eval x.length ∧
        ∃ f k s out, WProg.eval f v (pair x w) = some (out, k, s) ∧ out ≠ []) ∧
  (∀ p : WProg,
    x = unary (Nat.pair 1 p.toNat) →
      ¬ ∃ f k s out, WProg.eval f p x = some (out, k, s) ∧ out ≠ []) ∧
  (∀ (v : WProg) (q : Polynomial ℕ),
    x = unary (Nat.pair 2 (Nat.pair v.toNat (polyToNat q))) →
      ∃ w : Word, w.length ≤ 2 ^ q.eval x.length ∧
        ∃ f k s out, WProg.eval f v (pair x w) = some (out, k, s) ∧ out ≠ []) ∧
  (∀ (v₁ v₂ : WProg) (q₁ q₂ : Polynomial ℕ),
    x = unary (Nat.pair 3 (Nat.pair (Nat.pair v₁.toNat (polyToNat q₁))
      (Nat.pair v₂.toNat (polyToNat q₂)))) →
      ¬ ((∃ w : Word, w.length ≤ q₁.eval x.length ∧
            ∃ f k s out, WProg.eval f v₁ (pair x w) = some (out, k, s) ∧ out ≠ []) ∧
         (¬ ∃ w : Word, w.length ≤ q₂.eval x.length ∧
            ∃ f k s out, WProg.eval f v₂ (pair x w) = some (out, k, s) ∧ out ≠ [])))

private lemma unary_pair_tag_ne {t₁ t₂ a b : ℕ} (ht : t₁ ≠ t₂) :
    unary (Nat.pair t₁ a) ≠ unary (Nat.pair t₂ b) := by
  intro h
  have hp := unary_injective h
  rw [Nat.pair_eq_pair] at hp
  exact ht hp.1

theorem diagLang_not_inNEXPTIME : ¬ InNEXPTIME wordCostModel diagLang := by
  rintro ⟨V, v, p, q, hdec, hspec⟩
  let x := unary (Nat.pair 0 (Nat.pair v.toNat (polyToNat q)))
  have h1 : x = unary (Nat.pair 0 (Nat.pair v.toNat (polyToNat q))) := rfl
  have hdiag : diagLang x ↔
      ¬ ∃ w : Word, w.length ≤ 2 ^ q.eval x.length ∧
        ∃ f k s out, WProg.eval f v (pair x w) = some (out, k, s) ∧ out ≠ [] := by
    constructor
    · intro hd
      exact hd.1 v q rfl
    · intro hnot
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v' q' hx'
        have hpair := Nat.pair_eq_pair.mp (unary_injective (h1.symm.trans hx'))
        have hp2 := Nat.pair_eq_pair.mp hpair.2
        have hv : v = v' := WProg.toNat_inj hp2.1
        have hq : q = q' := polyToNat_inj hp2.2
        subst hv hq
        exact hnot
      · intro p' hx'
        exact absurd (h1.symm.trans hx') (unary_pair_tag_ne (by decide))
      · intro v' q' hx'
        exact absurd (h1.symm.trans hx') (unary_pair_tag_ne (by decide))
      · intro v₁ v₂ q₁ q₂ hx'
        exact absurd (h1.symm.trans hx') (unary_pair_tag_ne (by decide))
  have hV : ∀ w, w.length ≤ 2 ^ q.eval x.length →
      (V (pair x w) ↔ ∃ f k s out, WProg.eval f v (pair x w) = some (out, k, s) ∧ out ≠ []) := by
    intro w hw
    obtain ⟨out, hhalt, hiff⟩ := hdec x w hw
    obtain ⟨f, k, s, _, hev⟩ := hhalt []
    constructor
    · intro hv
      exact ⟨f, k, s, out, hev, hiff.mp hv⟩
    · rintro ⟨f', k', s', out', hev', hne⟩
      have heq : out = out' := congrArg Prod.fst (eval_det hev hev')
      rw [← heq] at hne
      exact hiff.mpr hne
  have hspecx := hspec x
  rw [hdiag] at hspecx
  have hequiv :
      (∃ w : Word, w.length ≤ 2 ^ q.eval x.length ∧ V (pair x w)) ↔
      (∃ w : Word, w.length ≤ 2 ^ q.eval x.length ∧
        ∃ f k s out, WProg.eval f v (pair x w) = some (out, k, s) ∧ out ≠ []) := by
    constructor <;> rintro ⟨w, hw, h⟩
    · exact ⟨w, hw, (hV w hw).mp h⟩
    · exact ⟨w, hw, (hV w hw).mpr h⟩
  rw [hequiv] at hspecx
  exact iff_not_self hspecx.symm

theorem diagLang_not_inCoNEXPTIME : ¬ InCoNEXPTIME wordCostModel diagLang := by
  rintro ⟨V, v, p, q, hdec, hspec⟩
  let x := unary (Nat.pair 2 (Nat.pair v.toNat (polyToNat q)))
  have h2 : x = unary (Nat.pair 2 (Nat.pair v.toNat (polyToNat q))) := rfl
  have hdiag : diagLang x ↔
      ∃ w : Word, w.length ≤ 2 ^ q.eval x.length ∧
        ∃ f k s out, WProg.eval f v (pair x w) = some (out, k, s) ∧ out ≠ [] := by
    constructor
    · intro hd
      exact hd.2.2.1 v q rfl
    · intro hex
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v' q' hx'
        exact absurd (h2.symm.trans hx') (unary_pair_tag_ne (by decide))
      · intro p' hx'
        exact absurd (h2.symm.trans hx') (unary_pair_tag_ne (by decide))
      · intro v' q' hx'
        have hpair := Nat.pair_eq_pair.mp (unary_injective (h2.symm.trans hx'))
        have hp2 := Nat.pair_eq_pair.mp hpair.2
        have hv : v = v' := WProg.toNat_inj hp2.1
        have hq : q = q' := polyToNat_inj hp2.2
        subst hv hq
        exact hex
      · intro v₁ v₂ q₁ q₂ hx'
        exact absurd (h2.symm.trans hx') (unary_pair_tag_ne (by decide))
  have hV : ∀ w, w.length ≤ 2 ^ q.eval x.length →
      (V (pair x w) ↔ ∃ f k s out, WProg.eval f v (pair x w) = some (out, k, s) ∧ out ≠ []) := by
    intro w hw
    obtain ⟨out, hhalt, hiff⟩ := hdec x w hw
    obtain ⟨f, k, s, _, hev⟩ := hhalt []
    constructor
    · intro hv
      exact ⟨f, k, s, out, hev, hiff.mp hv⟩
    · rintro ⟨f', k', s', out', hev', hne⟩
      have heq : out = out' := congrArg Prod.fst (eval_det hev hev')
      rw [← heq] at hne
      exact hiff.mpr hne
  have hspecx : ¬ diagLang x ↔ ∃ w : Word, w.length ≤ 2 ^ q.eval x.length ∧ V (pair x w) :=
    hspec x
  rw [hdiag] at hspecx
  have hequiv :
      (∃ w : Word, w.length ≤ 2 ^ q.eval x.length ∧ V (pair x w)) ↔
      (∃ w : Word, w.length ≤ 2 ^ q.eval x.length ∧
        ∃ f k s out, WProg.eval f v (pair x w) = some (out, k, s) ∧ out ≠ []) := by
    constructor <;> rintro ⟨w, hw, h⟩
    · exact ⟨w, hw, (hV w hw).mp h⟩
    · exact ⟨w, hw, (hV w hw).mpr h⟩
  rw [hequiv] at hspecx
  exact iff_not_self hspecx.symm

theorem diagLang_not_inPSPACE : ¬ InPSPACE wordCostModel diagLang := by
  rintro ⟨p, s, _, hdec⟩
  let x := unary (Nat.pair 1 p.toNat)
  have h1 : x = unary (Nat.pair 1 p.toNat) := rfl
  have hdiag : diagLang x ↔
      ¬ ∃ f k s out, WProg.eval f p x = some (out, k, s) ∧ out ≠ [] := by
    constructor
    · intro hd
      exact hd.2.1 p rfl
    · intro hnot
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v' q' hx'
        exact absurd (h1.symm.trans hx') (unary_pair_tag_ne (by decide))
      · intro p' hx'
        have hp := Nat.pair_eq_pair.mp (unary_injective (h1.symm.trans hx'))
        have hp' : p = p' := WProg.toNat_inj hp.2
        subst hp'
        exact hnot
      · intro v' q' hx'
        exact absurd (h1.symm.trans hx') (unary_pair_tag_ne (by decide))
      · intro v₁ v₂ q₁ q₂ hx'
        exact absurd (h1.symm.trans hx') (unary_pair_tag_ne (by decide))
  obtain ⟨out, hhalt, hiff⟩ := hdec x
  obtain ⟨f, k, sp, _, hev⟩ := hhalt []
  have hrun : diagLang x ↔ ∃ f' k' s' out', WProg.eval f' p x = some (out', k', s') ∧ out' ≠ [] := by
    rw [hiff]
    constructor
    · intro hne
      exact ⟨f, k, sp, out, hev, hne⟩
    · rintro ⟨f', k', s', out', hev', hne⟩
      have heq : out = out' := congrArg Prod.fst (eval_det hev hev')
      rw [← heq] at hne
      exact hne
  rw [hdiag] at hrun
  exact iff_not_self hrun.symm

theorem diagLang_not_inDP : ¬ InDP wordCostModel diagLang := by
  rintro ⟨L₁, L₂, ⟨V₁, v₁, t₁, q₁, _, hdec₁, hspec₁⟩, ⟨V₂, v₂, t₂, q₂, _, hdec₂, hspec₂⟩, hiff⟩
  let x := unary (Nat.pair 3 (Nat.pair (Nat.pair v₁.toNat (polyToNat q₁))
    (Nat.pair v₂.toNat (polyToNat q₂))))
  have h3 : x = unary (Nat.pair 3 (Nat.pair (Nat.pair v₁.toNat (polyToNat q₁))
    (Nat.pair v₂.toNat (polyToNat q₂)))) := rfl
  have hdiag : diagLang x ↔
      ¬ ((∃ w : Word, w.length ≤ q₁.eval x.length ∧
            ∃ f k s out, WProg.eval f v₁ (pair x w) = some (out, k, s) ∧ out ≠ []) ∧
         (¬ ∃ w : Word, w.length ≤ q₂.eval x.length ∧
            ∃ f k s out, WProg.eval f v₂ (pair x w) = some (out, k, s) ∧ out ≠ [])) := by
    constructor
    · intro hd
      exact hd.2.2.2 v₁ v₂ q₁ q₂ rfl
    · intro hnot
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v' q' hx'
        exact absurd (h3.symm.trans hx') (unary_pair_tag_ne (by decide))
      · intro p' hx'
        exact absurd (h3.symm.trans hx') (unary_pair_tag_ne (by decide))
      · intro v' q' hx'
        exact absurd (h3.symm.trans hx') (unary_pair_tag_ne (by decide))
      · intro v₁' v₂' q₁' q₂' hx'
        have hp0 := Nat.pair_eq_pair.mp (unary_injective (h3.symm.trans hx'))
        have hp1 := Nat.pair_eq_pair.mp hp0.2
        have hpL := Nat.pair_eq_pair.mp hp1.1
        have hpR := Nat.pair_eq_pair.mp hp1.2
        have hv1 : v₁ = v₁' := WProg.toNat_inj hpL.1
        have hq1 : q₁ = q₁' := polyToNat_inj hpL.2
        have hv2 : v₂ = v₂' := WProg.toNat_inj hpR.1
        have hq2 : q₂ = q₂' := polyToNat_inj hpR.2
        subst hv1 hq1 hv2 hq2
        exact hnot
  have hV₁ : ∀ w, V₁ (pair x w) ↔
      ∃ f k s out, WProg.eval f v₁ (pair x w) = some (out, k, s) ∧ out ≠ [] := by
    intro w
    obtain ⟨out, hhalt, hiff1⟩ := hdec₁ (pair x w)
    obtain ⟨f, k, s, _, hev⟩ := hhalt []
    constructor
    · intro hv
      exact ⟨f, k, s, out, hev, hiff1.mp hv⟩
    · rintro ⟨f', k', s', out', hev', hne⟩
      have heq : out = out' := congrArg Prod.fst (eval_det hev hev')
      rw [← heq] at hne
      exact hiff1.mpr hne
  have hV₂ : ∀ w, V₂ (pair x w) ↔
      ∃ f k s out, WProg.eval f v₂ (pair x w) = some (out, k, s) ∧ out ≠ [] := by
    intro w
    obtain ⟨out, hhalt, hiff2⟩ := hdec₂ (pair x w)
    obtain ⟨f, k, s, _, hev⟩ := hhalt []
    constructor
    · intro hv
      exact ⟨f, k, s, out, hev, hiff2.mp hv⟩
    · rintro ⟨f', k', s', out', hev', hne⟩
      have heq : out = out' := congrArg Prod.fst (eval_det hev hev')
      rw [← heq] at hne
      exact hiff2.mpr hne
  have hL₁ : L₁ x ↔ ∃ w : Word, w.length ≤ q₁.eval x.length ∧
      ∃ f k s out, WProg.eval f v₁ (pair x w) = some (out, k, s) ∧ out ≠ [] := by
    rw [hspec₁ x]
    constructor <;> rintro ⟨w, hw, h⟩
    · exact ⟨w, hw, (hV₁ w).mp h⟩
    · exact ⟨w, hw, (hV₁ w).mpr h⟩
  have hL₂ : L₂ x ↔ ¬ ∃ w : Word, w.length ≤ q₂.eval x.length ∧
      ∃ f k s out, WProg.eval f v₂ (pair x w) = some (out, k, s) ∧ out ≠ [] := by
    have hs2 : ¬ L₂ x ↔ ∃ w : Word, w.length ≤ q₂.eval x.length ∧ V₂ (pair x w) := hspec₂ x
    constructor
    · intro hl2 ⟨w, hw, h⟩
      exact (hs2.mpr ⟨w, hw, (hV₂ w).mpr h⟩) hl2
    · intro hnot
      by_contra hl2
      obtain ⟨w, hw, hv2⟩ := hs2.mp hl2
      exact hnot ⟨w, hw, (hV₂ w).mp hv2⟩
  have hcomb := hiff x
  rw [hdiag, hL₁, hL₂] at hcomb
  exact iff_not_self hcomb.symm

theorem diagLang_not_inNP : ¬ InNP wordCostModel diagLang :=
  fun h => diagLang_not_inNEXPTIME (inNEXPTIME_of_inNP wordCostModel h)

theorem diagLang_not_inCoNP : ¬ InCoNP wordCostModel diagLang :=
  fun h => diagLang_not_inCoNEXPTIME (inCoNEXPTIME_of_inCoNP wordCostModel h)

theorem diagLang_not_inEXPTIME : ¬ InEXPTIME wordCostModel diagLang :=
  fun h => diagLang_not_inNEXPTIME (inNEXPTIME_of_inEXPTIME wordCostModel h)

theorem diagLang_not_inP : ¬ InP wordCostModel diagLang :=
  fun h => diagLang_not_inNP (inNP_of_inP wordCostModel h)

/-- Unconditional non-degeneracy: there exists a language outside every bounded class of
`wordCostModel`. -/
theorem exists_lang_not_decidable :
    ∃ L : Lang,
      ¬ InEXPTIME wordCostModel L ∧
      ¬ InPSPACE wordCostModel L ∧
      ¬ InNP wordCostModel L ∧
      ¬ InCoNP wordCostModel L ∧
      ¬ InDP wordCostModel L ∧
      ¬ InNEXPTIME wordCostModel L ∧
      ¬ InCoNEXPTIME wordCostModel L ∧
      ¬ InP wordCostModel L :=
  ⟨diagLang,
   diagLang_not_inEXPTIME,
   diagLang_not_inPSPACE,
   diagLang_not_inNP,
   diagLang_not_inCoNP,
   diagLang_not_inDP,
   diagLang_not_inNEXPTIME,
   diagLang_not_inCoNEXPTIME,
   diagLang_not_inP⟩

end SLC.Complexity.Concrete
