import SLC.Paper.ComplexityClasses
import SLC.Paper.PolyaAndDepthComplete
import SLC.Paper.IntegerLiftTime
import SLC.Paper.BoundedGraphReduction
import SLC.Paper.PencilBasis

/-!
# Binary Serialization, Polynomial Bit-Width Bounds, and Complexity Bridges

This module formalizes Items #21, #27, #31, #32, and #34 on canonical
self-delimiting binary encodings (`Word = List Bool`):

1. **Canonical self-delimiting binary serializers**:
   - `encodeInt` / `decodeInt`, `encodeNat` / `decodeNat`,
     `encodeList` / `decodeList`, and `encodePackedRows` / `decodePackedRows`
     for `(Σ n r, Rows n r)`, with round-trip decoding and injectivity.
   - Explicit `Polynomial ℕ` upper bounds on serialized lengths in `(N + b)`
     and converse bounds `n, r ≤ w.length`, `IntegerLift.inputWidth P ≤ 3 * w.length + 4`.
2. **Proposition 21, Theorem 27, and Theorem 31 on raw `Word` languages**:
   - Domain-equivalence theorems equating rational and real finite depth,
     rational and real finite time, and rational/real `HasCover` and `HasDTI`.
   - `PolyBounded` certificate bit-width bounds (`q31`) for Theorem 31's
     `≤ 2n + 1` integer generator witnesses and `numbered P` extended matrices,
     plus `CoNPHard` and `CoNPComplete` bridges for `CostModel`.
3. **Lemma 34 polynomial bit-size bounds & Theorem 32 (`PSPACE`-completeness)**:
   - `lemma34_polyBounded_bits` bounding the serialized representations of
     `E`, `U`, `V`, and `m` from `basis_and_modulus_bits` by a `Polynomial ℕ` in
     `(n + s + L)` (and affine in `L` for fixed `n`).
   - Canonical serialization of `BoundedGraph.Tape` instances (`boundedTapeRejectsLang`),
     linear bit-length bound for the compiled fixed-dimension bounded
     deterministic loop `P`, and `theorem32_pspaceHard` / `theorem32_pspaceComplete`.
-/

namespace SLC.Complexity.Decision

open SLC.Complexity

/-! ## 1. Bit-length helpers and canonical self-delimiting serializers -/

theorem lt_two_pow_log2_succ (n : ℕ) : n < 2 ^ (n.log2 + 1) := by
  by_cases hn : n = 0
  · subst hn; decide
  · exact (Nat.log2_lt hn).mp (Nat.lt_succ_self n.log2)

theorem log2_le_of_le_two_pow {n b : ℕ} (h : n ≤ 2 ^ b) : n.log2 ≤ b := by
  by_cases hn : n = 0
  · simp [hn]
  · have hlt : n < 2 ^ (b + 1) := by
      refine lt_of_le_of_lt h ?_
      rw [pow_succ]
      exact lt_mul_of_one_lt_right (Nat.pow_pos (by decide)) (by decide)
    have hlog : n.log2 < b + 1 := (Nat.log2_lt hn).mpr hlt
    omega

theorem log2_lt_of_lt_two_pow {n b : ℕ} (hn : 0 < n) (h : n < 2 ^ b) : n.log2 < b :=
  (Nat.log2_lt hn.ne').mpr h

theorem natToBits_bitsToNat_of_lt {k n : ℕ} (h : n < 2 ^ k) :
    bitsToNat (natToBits k n) = n := by
  rw [bitsToNat_natToBits, Nat.mod_eq_of_lt h]

/-- Canonical binary encoding of a natural number (`n.log2 + 1` bits). -/
def encodeNat (n : ℕ) : Word :=
  natToBits (n.log2 + 1) n

/-- Total decoder for `encodeNat`. -/
def decodeNat (w : Word) : Option ℕ :=
  let m := bitsToNat w
  if w = natToBits (m.log2 + 1) m then some m else none

@[simp] theorem length_encodeNat (n : ℕ) : (encodeNat n).length = n.log2 + 1 :=
  length_natToBits (n.log2 + 1) n

@[simp] theorem decodeNat_encodeNat (n : ℕ) : decodeNat (encodeNat n) = some n := by
  unfold decodeNat encodeNat
  have hm : bitsToNat (natToBits (n.log2 + 1) n) = n :=
    natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ n)
  simp [hm]

theorem decodeNat_eq_some_iff (w : Word) (n : ℕ) :
    decodeNat w = some n ↔ w = encodeNat n := by
  constructor
  · intro h
    dsimp only [decodeNat] at h
    split at h
    · rename_i hw
      obtain rfl := Option.some.inj h
      exact hw
    · simp at h
  · rintro rfl
    exact decodeNat_encodeNat n

theorem encodeNat_injective : Function.Injective encodeNat := by
  intro a b h
  have hd := congrArg decodeNat h
  simpa using hd

theorem lt_two_pow_length_encodeNat (n : ℕ) : n < 2 ^ (encodeNat n).length := by
  rw [length_encodeNat]
  exact lt_two_pow_log2_succ n

theorem length_encodeNat_le_of_lt {n b : ℕ} (h : n < 2 ^ b) :
    (encodeNat n).length ≤ b + 1 := by
  rw [length_encodeNat]
  by_cases hn : n = 0
  · simp [hn]
  · have hlt : n.log2 < b := log2_lt_of_lt_two_pow (Nat.pos_of_ne_zero hn) h
    omega

theorem length_encodeNat_le_of_le {n b : ℕ} (h : n ≤ 2 ^ b) :
    (encodeNat n).length ≤ b + 1 := by
  rw [length_encodeNat]
  have hlog := log2_le_of_le_two_pow h
  omega

/-- Canonical binary encoding of an integer (`sign :: magnitude`). -/
def encodeInt (z : ℤ) : Word :=
  decide (z < 0) :: natToBits (z.natAbs.log2 + 1) z.natAbs

/-- Total decoder for `encodeInt`. -/
def decodeInt : Word → Option ℤ
  | neg :: rest =>
    let m := bitsToNat rest
    if rest = natToBits (m.log2 + 1) m ∧ (neg = false ∨ 0 < m) then
      some (if neg then -(m : ℤ) else (m : ℤ))
    else none
  | [] => none

@[simp] theorem length_encodeInt (z : ℤ) : (encodeInt z).length = z.natAbs.log2 + 2 := by
  simp [encodeInt]

theorem length_encodeInt_le (z : ℤ) : (encodeInt z).length ≤ 2 * z.natAbs.log2 + 6 := by
  rw [length_encodeInt]
  omega

theorem length_encodeInt_le_of_lt {z : ℤ} {b : ℕ} (h : z.natAbs < 2 ^ b) :
    (encodeInt z).length ≤ b + 2 := by
  rw [length_encodeInt]
  by_cases hz : z.natAbs = 0
  · simp [hz]
  · have hlt : z.natAbs.log2 < b := log2_lt_of_lt_two_pow (Nat.pos_of_ne_zero hz) h
    omega

theorem length_encodeInt_le_of_le {z : ℤ} {b : ℕ} (h : z.natAbs ≤ 2 ^ b) :
    (encodeInt z).length ≤ b + 2 := by
  rw [length_encodeInt]
  have hlog := log2_le_of_le_two_pow h
  omega

theorem natAbs_lt_two_pow_encodeInt (z : ℤ) : z.natAbs < 2 ^ (encodeInt z).length := by
  rw [length_encodeInt]
  exact (lt_two_pow_log2_succ z.natAbs).trans (Nat.pow_lt_pow_right (by decide) (by omega))

@[simp] theorem decodeInt_encodeInt (z : ℤ) : decodeInt (encodeInt z) = some z := by
  unfold encodeInt decodeInt
  have hm : bitsToNat (natToBits (z.natAbs.log2 + 1) z.natAbs) = z.natAbs :=
    natToBits_bitsToNat_of_lt (lt_two_pow_log2_succ z.natAbs)
  dsimp only
  rw [hm]
  have hcond : natToBits (z.natAbs.log2 + 1) z.natAbs = natToBits (z.natAbs.log2 + 1) z.natAbs ∧
      (decide (z < 0) = false ∨ 0 < z.natAbs) := by
    refine ⟨rfl, ?_⟩
    by_cases hz : z < 0
    · right; omega
    · left; simp [hz]
  rw [if_pos hcond]
  congr 1
  by_cases hz : z < 0
  · simp [hz, Int.ofNat_natAbs_of_nonpos hz.le]
  · simp [hz, Int.natAbs_of_nonneg (Int.not_lt.mp hz)]

theorem decodeInt_eq_some_iff (w : Word) (z : ℤ) :
    decodeInt w = some z ↔ w = encodeInt z := by
  constructor
  · intro hw
    cases w with
    | nil => simp [decodeInt] at hw
    | cons neg rest =>
      unfold decodeInt at hw
      dsimp only at hw
      split at hw
      · rename_i hcond
        obtain rfl := Option.some.inj hw
        rcases hcond with ⟨hrest, hsign⟩
        set m := bitsToNat rest
        have habs : (if neg then -(m : ℤ) else (m : ℤ)).natAbs = m := by
          cases neg <;> simp
        have hneg : decide ((if neg then -(m : ℤ) else (m : ℤ)) < 0) = neg := by
          rcases hsign with rfl | hm
          · simp
          · cases neg
            · simp
            · simp [hm]
        unfold encodeInt
        rw [hneg, habs, hrest]
      · simp at hw
  · rintro rfl
    exact decodeInt_encodeInt z

theorem encodeInt_injective : Function.Injective encodeInt := by
  intro a b h
  have hd := congrArg decodeInt h
  simpa using hd

/-- Canonical unary decoder matching `SLC.Complexity.unary`. -/
def decodeUnary (w : Word) : Option ℕ :=
  if w.all (fun b => b) then some w.length else none

@[simp] theorem decodeUnary_unary (n : ℕ) : decodeUnary (unary n) = some n := by
  unfold decodeUnary unary
  simp

theorem decodeUnary_eq_some_iff (w : Word) (n : ℕ) :
    decodeUnary w = some n ↔ w = unary n := by
  constructor
  · intro h
    unfold decodeUnary at h
    split at h
    · rename_i hall
      obtain rfl := Option.some.inj h
      apply List.ext_getElem
      · simp [unary]
      · intro i hi _
        simp only [unary, List.getElem_replicate]
        exact List.all_eq_true.mp hall _ (List.getElem_mem hi)
    · simp at h
  · rintro rfl
    exact decodeUnary_unary n

theorem pair_ne_nil (x y : Word) : pair x y ≠ [] := by
  intro h
  have hl := congrArg List.length h
  simp only [length_pair, List.length_nil] at hl
  omega

theorem length_unpair_snd_lt {w x y : Word} (h : unpair w = some (x, y)) :
    y.length < w.length := by
  have hp := pair_of_unpair h
  have hl := congrArg List.length hp
  simp only [length_pair] at hl
  omega

/-- Self-delimiting list encoder via `SLC.Complexity.pair`. -/
def encodeList {α : Type} (enc : α → Word) : List α → Word
  | [] => []
  | x :: xs => pair (enc x) (encodeList enc xs)

/-- Total self-delimiting list decoder matching `encodeList`. -/
def decodeList {α : Type} (dec : Word → Option α) (w : Word) : Option (List α) :=
  if w = [] then some []
  else
    match h : unpair w with
    | some (hx, rest) =>
      match dec hx, decodeList dec rest with
      | some x, some xs => some (x :: xs)
      | _, _ => none
    | none =>
      let _ := h
      none
termination_by w.length
decreasing_by
  exact length_unpair_snd_lt h

@[simp] theorem encodeList_nil {α : Type} (enc : α → Word) : encodeList enc [] = [] := rfl

@[simp] theorem encodeList_cons {α : Type} (enc : α → Word) (x : α) (xs : List α) :
    encodeList enc (x :: xs) = pair (enc x) (encodeList enc xs) := rfl

theorem decodeList_encodeList {α : Type} {enc : α → Word} {dec : Word → Option α}
    (hdec : ∀ x, dec (enc x) = some x) (xs : List α) :
    decodeList dec (encodeList enc xs) = some xs := by
  induction xs with
  | nil => simp [decodeList]
  | cons x xs ih =>
    rw [encodeList_cons, decodeList, if_neg (pair_ne_nil _ _)]
    split
    · rename_i hx rest hu
      rw [unpair_pair] at hu
      cases hu
      simp [hdec x, ih]
    · rename_i hu
      rw [unpair_pair] at hu
      simp at hu

theorem decodeList_eq_some_iff {α : Type} {enc : α → Word} {dec : Word → Option α}
    (hiff : ∀ w x, dec w = some x ↔ w = enc x) (w : Word) (xs : List α) :
    decodeList dec w = some xs ↔ w = encodeList enc xs := by
  constructor
  · suffices h : ∀ k (w : Word) (xs : List α),
        w.length ≤ k → decodeList dec w = some xs → w = encodeList enc xs from
      h w.length w xs le_rfl
    intro k
    induction k with
    | zero =>
      intro w xs hw hd
      have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp only [decodeList, ↓reduceIte, Option.some.injEq] at hd
      subst hd
      rfl
    | succ k ih =>
      intro w xs hw hd
      by_cases hnil : w = []
      · subst hnil
        simp only [decodeList, ↓reduceIte, Option.some.injEq] at hd
        subst hd
        rfl
      · rw [decodeList, if_neg hnil] at hd
        split at hd
        · rename_i hx rest hu
          cases hdx : dec hx with
          | none => simp [hdx] at hd
          | some x =>
            cases hdr : decodeList dec rest with
            | none => simp [hdx, hdr] at hd
            | some xs' =>
              simp only [hdx, hdr, Option.some.injEq] at hd
              subst hd
              have hp := pair_of_unpair hu
              have hlt := length_unpair_snd_lt hu
              have hrest : rest = encodeList enc xs' := ih rest xs' (by omega) hdr
              have hhx : hx = enc x := (hiff hx x).mp hdx
              rw [hp, hhx, hrest, encodeList_cons]
        · simp at hd
  · rintro rfl
    exact decodeList_encodeList (fun x => (hiff (enc x) x).mpr rfl) xs

theorem length_encodeList_le {α : Type} {enc : α → Word} {xs : List α} {B : ℕ}
    (hB : ∀ x ∈ xs, (enc x).length ≤ B) :
    (encodeList enc xs).length ≤ xs.length * (2 * B + 2) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : (enc x).length ≤ B := hB x (by simp)
    have hxs : (encodeList enc xs).length ≤ xs.length * (2 * B + 2) :=
      ih (fun y hy => hB y (by simp [hy]))
    simp only [encodeList_cons, length_pair, List.length_cons]
    nlinarith

theorem length_le_encodeList {α : Type} (enc : α → Word) (xs : List α) :
    2 * xs.length ≤ (encodeList enc xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [encodeList_cons, length_pair, List.length_cons]
    omega

theorem mem_length_le_encodeList {α : Type} {enc : α → Word} {xs : List α} {x : α}
    (hx : x ∈ xs) : (enc x).length ≤ (encodeList enc xs).length := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hy
    · simp only [encodeList_cons, length_pair]; omega
    · have := ih hy
      simp only [encodeList_cons, length_pair]
      omega

/-- Every `Rows n r` is reconstructed identically from `P.A`, `P.B`, and `P.rhs`. -/
theorem sync_rows_eta {n r : ℕ} (P : Rows n r) :
    SLC.Separations.Sync.rows P.A P.B P.rhs = P := by
  cases P with
  | mk lhs rhs =>
    unfold SLC.Separations.Sync.rows
    congr 1
    funext i
    ext z
    exact (Rows.lhs_eq ⟨lhs, rhs⟩ i z.1 z.2).symm

/-- Encode a single row `(a, b, c)` of dimension `n`. -/
def encodeRow (n : ℕ) (a b : Fin n → ℤ) (c : ℤ) : Word :=
  pair (encodeInt c) (pair (encodeList encodeInt (List.ofFn a)) (encodeList encodeInt (List.ofFn b)))

/-- Decode a single row `(a, b, c)` of dimension `n`. -/
def decodeRow (n : ℕ) (w : Word) : Option ((Fin n → ℤ) × (Fin n → ℤ) × ℤ) :=
  match unpair w with
  | some (wc, rest) =>
    match decodeInt wc, unpair rest with
    | some c, some (wa, wb) =>
      match decodeList decodeInt wa, decodeList decodeInt wb with
      | some la, some lb =>
        if ha : la.length = n then
          if hb : lb.length = n then
            some (fun j => la[j.val]'(ha ▸ j.isLt), fun j => lb[j.val]'(hb ▸ j.isLt), c)
          else none
        else none
      | _, _ => none
    | _, _ => none
  | none => none

@[simp] theorem decodeRow_encodeRow (n : ℕ) (a b : Fin n → ℤ) (c : ℤ) :
    decodeRow n (encodeRow n a b c) = some (a, b, c) := by
  unfold decodeRow encodeRow
  simp only [unpair_pair, decodeInt_encodeInt, decodeList_encodeList decodeInt_encodeInt]
  have ha : (List.ofFn a).length = n := List.length_ofFn
  have hb : (List.ofFn b).length = n := List.length_ofFn
  rw [dif_pos ha, dif_pos hb]
  congr 1
  ext1
  · funext j; simp
  · ext1
    · funext j; simp
    · rfl

private theorem list_ofFn_getElem {α : Type} {n : ℕ} (l : List α) (hl : l.length = n) :
    List.ofFn (fun j : Fin n => l[j.val]'(hl ▸ j.isLt)) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi1 hi2
    simp

theorem decodeRow_eq_some_iff (n : ℕ) (w : Word) (t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ) :
    decodeRow n w = some t ↔ w = encodeRow n t.1 t.2.1 t.2.2 := by
  constructor
  · intro hw
    unfold decodeRow at hw
    cases hu : unpair w with
    | none => simp [hu] at hw
    | some p1 =>
      rcases p1 with ⟨wc, rest⟩
      simp only [hu] at hw
      cases hdc : decodeInt wc with
      | none => simp [hdc] at hw
      | some c =>
        cases hur : unpair rest with
        | none => simp [hdc, hur] at hw
        | some p2 =>
          rcases p2 with ⟨wa, wb⟩
          simp only [hdc, hur] at hw
          cases hda : decodeList decodeInt wa with
          | none => simp [hda] at hw
          | some la =>
            cases hdb : decodeList decodeInt wb with
            | none => simp [hda, hdb] at hw
            | some lb =>
              simp only [hda, hdb] at hw
              split at hw
              · rename_i ha
                split at hw
                · rename_i hb
                  obtain rfl := Option.some.inj hw
                  have hwp := pair_of_unpair hu
                  have hrp := pair_of_unpair hur
                  have hwc := (decodeInt_eq_some_iff wc c).mp hdc
                  have hwa := (decodeList_eq_some_iff decodeInt_eq_some_iff wa la).mp hda
                  have hwb := (decodeList_eq_some_iff decodeInt_eq_some_iff wb lb).mp hdb
                  unfold encodeRow
                  dsimp only
                  rw [list_ofFn_getElem la ha, list_ofFn_getElem lb hb, ← hwc, ← hwa, ← hwb,
                    ← hrp, ← hwp]
                · simp at hw
              · simp at hw
  · rintro rfl
    exact decodeRow_encodeRow n t.1 t.2.1 t.2.2

/-- Canonical self-delimiting binary serializer for packed integer linear loops `(Σ n r, Rows n r)`. -/
def encodePackedRows (X : Σ n r : ℕ, Rows n r) : Word :=
  pair (unary X.1)
    (pair (unary X.2.1)
      (encodeList (fun t : (Fin X.1 → ℤ) × (Fin X.1 → ℤ) × ℤ => encodeRow X.1 t.1 t.2.1 t.2.2)
        (List.ofFn fun i : Fin X.2.1 => (X.2.2.A i, X.2.2.B i, X.2.2.rhs i))))

/-- Total inverse decoder for `encodePackedRows`. -/
def decodePackedRows (w : Word) : Option (Σ n r : ℕ, Rows n r) :=
  match unpair w with
  | some (wn, rest1) =>
    match decodeUnary wn, unpair rest1 with
    | some n, some (wr, wrows) =>
      match decodeUnary wr, decodeList (decodeRow n) wrows with
      | some r, some rows =>
        if hlen : rows.length = r then
          let A : Fin r → Vec n := fun i => (rows[i.val]'(hlen ▸ i.isLt)).1
          let B : Fin r → Vec n := fun i => (rows[i.val]'(hlen ▸ i.isLt)).2.1
          let c : Vec r := fun i => (rows[i.val]'(hlen ▸ i.isLt)).2.2
          some ⟨n, r, SLC.Separations.Sync.rows A B c⟩
        else none
      | _, _ => none
    | _, _ => none
  | none => none

@[simp] theorem decodePackedRows_encodePackedRows (n r : ℕ) (P : Rows n r) :
    decodePackedRows (encodePackedRows ⟨n, r, P⟩) = some ⟨n, r, P⟩ := by
  unfold decodePackedRows encodePackedRows
  simp only [unpair_pair, decodeUnary_unary]
  have hdec : decodeList (decodeRow n)
      (encodeList (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)
        (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i))) =
      some (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i)) :=
    decodeList_encodeList (fun t => decodeRow_encodeRow n t.1 t.2.1 t.2.2) _
  rw [hdec]
  dsimp only
  have hlen : (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i)).length = r := List.length_ofFn
  rw [dif_pos hlen]
  congr 2
  have hA : (fun i : Fin r => ((List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i))[i.val]'(by rw [hlen]; exact i.isLt)).1) = P.A := by
    funext i; simp
  have hB : (fun i : Fin r => ((List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i))[i.val]'(by rw [hlen]; exact i.isLt)).2.1) = P.B := by
    funext i; simp
  have hc : (fun i : Fin r => ((List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i))[i.val]'(by rw [hlen]; exact i.isLt)).2.2) = P.rhs := by
    funext i; simp
  rw [hA, hB, hc, sync_rows_eta]

theorem decodePackedRows_eq_some_iff (w : Word) (X : Σ n r : ℕ, Rows n r) :
    decodePackedRows w = some X ↔ w = encodePackedRows X := by
  constructor
  · intro hw
    unfold decodePackedRows at hw
    cases hu : unpair w with
    | none => simp [hu] at hw
    | some p1 =>
      rcases p1 with ⟨wn, rest1⟩
      simp only [hu] at hw
      cases hun : decodeUnary wn with
      | none => simp [hun] at hw
      | some n =>
        cases hu1 : unpair rest1 with
        | none => simp [hun, hu1] at hw
        | some p2 =>
          rcases p2 with ⟨wr, wrows⟩
          simp only [hun, hu1] at hw
          cases hur : decodeUnary wr with
          | none => simp [hur] at hw
          | some r =>
            cases hdl : decodeList (decodeRow n) wrows with
            | none => simp [hur, hdl] at hw
            | some rows =>
              simp only [hur, hdl] at hw
              split at hw
              · rename_i hlen
                obtain rfl := Option.some.inj hw
                have hwp := pair_of_unpair hu
                have hrp := pair_of_unpair hu1
                have hwn := (decodeUnary_eq_some_iff wn n).mp hun
                have hwr := (decodeUnary_eq_some_iff wr r).mp hur
                have hwrows := (decodeList_eq_some_iff (decodeRow_eq_some_iff n) wrows rows).mp hdl
                let A : Fin r → Vec n := fun i => (rows[i.val]'(hlen ▸ i.isLt)).1
                let B : Fin r → Vec n := fun i => (rows[i.val]'(hlen ▸ i.isLt)).2.1
                let c : Vec r := fun i => (rows[i.val]'(hlen ▸ i.isLt)).2.2
                have hrows_eq : List.ofFn (fun i : Fin r =>
                    ((SLC.Separations.Sync.rows A B c).A i,
                     (SLC.Separations.Sync.rows A B c).B i,
                     (SLC.Separations.Sync.rows A B c).rhs i)) = rows := by
                  simp only [SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B,
                    SLC.Separations.Sync.rows_rhs]
                  apply List.ext_getElem
                  · simp [hlen]
                  · intro i hi1 hi2
                    simp [A, B, c]
                unfold encodePackedRows
                dsimp only
                rw [hrows_eq, ← hwrows, ← hwn, ← hwr, ← hrp, ← hwp]
              · simp at hw
  · rintro rfl
    exact decodePackedRows_encodePackedRows X.1 X.2.1 X.2.2

theorem encodePackedRows_injective : Function.Injective encodePackedRows := by
  rintro ⟨n₁, r₁, P₁⟩ ⟨n₂, r₂, P₂⟩ h
  have hd := congrArg decodePackedRows h
  rw [decodePackedRows_encodePackedRows, decodePackedRows_encodePackedRows] at hd
  exact Option.some.inj hd

/-! ### Bit-width bounds for `encodePackedRows` -/

theorem length_encodeRow_le {n b : ℕ} {a b_vec : Fin n → ℤ} {c : ℤ}
    (ha : ∀ j, (a j).natAbs < 2 ^ b) (hb : ∀ j, (b_vec j).natAbs < 2 ^ b)
    (hc : c.natAbs < 2 ^ b) :
    (encodeRow n a b_vec c).length ≤ 3 * n * (2 * b + 6) + 2 * b + 8 := by
  have hca : ∀ x ∈ List.ofFn a, (encodeInt x).length ≤ b + 2 := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact length_encodeInt_le_of_lt (ha j)
  have hcb : ∀ x ∈ List.ofFn b_vec, (encodeInt x).length ≤ b + 2 := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact length_encodeInt_le_of_lt (hb j)
  have hla : (encodeList encodeInt (List.ofFn a)).length ≤ n * (2 * (b + 2) + 2) := by
    simpa [List.length_ofFn] using length_encodeList_le hca
  have hlb : (encodeList encodeInt (List.ofFn b_vec)).length ≤ n * (2 * (b + 2) + 2) := by
    simpa [List.length_ofFn] using length_encodeList_le hcb
  have hcc : (encodeInt c).length ≤ b + 2 := length_encodeInt_le_of_lt hc
  unfold encodeRow
  simp only [length_pair]
  nlinarith

/-- Explicit `Polynomial ℕ` upper bound on `(encodePackedRows ⟨n, r, P⟩).length`
when `n, r ≤ N` and all entries of `P` have `natAbs < 2 ^ b`. -/
noncomputable def packedRowsSizePoly : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 4 +
    Polynomial.X * (Polynomial.C 6 * Polynomial.X * (Polynomial.C 2 * Polynomial.X + Polynomial.C 6) +
      Polynomial.C 4 * Polynomial.X + Polynomial.C 18)

theorem length_encodePackedRows_le_poly {n r N b : ℕ} (P : Rows n r)
    (hn : n ≤ N) (hr : r ≤ N)
    (hA : ∀ i j, (P.A i j).natAbs < 2 ^ b)
    (hB : ∀ i j, (P.B i j).natAbs < 2 ^ b)
    (hc : ∀ i, (P.rhs i).natAbs < 2 ^ b) :
    (encodePackedRows ⟨n, r, P⟩).length ≤ packedRowsSizePoly.eval (N + b) := by
  let rowCap := 3 * n * (2 * b + 6) + 2 * b + 8
  have hrows : ∀ t ∈ List.ofFn (fun i : Fin r => (P.A i, P.B i, P.rhs i)),
      (encodeRow n t.1 t.2.1 t.2.2).length ≤ rowCap := by
    intro t ht
    rw [List.mem_ofFn] at ht
    obtain ⟨i, rfl⟩ := ht
    exact length_encodeRow_le (hA i) (hB i) (hc i)
  have hlist : (encodeList (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)
      (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i))).length ≤ r * (2 * rowCap + 2) := by
    simpa [List.length_ofFn] using length_encodeList_le hrows
  have hlen : (encodePackedRows ⟨n, r, P⟩).length ≤ 2 * n + 2 + (2 * r + 2 + r * (2 * rowCap + 2)) := by
    unfold encodePackedRows
    simp only [length_pair, length_unary]
    omega
  have hn' : n ≤ N + b := hn.trans (Nat.le_add_right N b)
  have hr' : r ≤ N + b := hr.trans (Nat.le_add_right N b)
  have hb' : b ≤ N + b := Nat.le_add_left b N
  have hrowCap : rowCap ≤ 3 * (N + b) * (2 * (N + b) + 6) + 2 * (N + b) + 8 := by
    dsimp only [rowCap]
    nlinarith
  have hmul : r * (2 * rowCap + 2) ≤ (N + b) * (2 * (3 * (N + b) * (2 * (N + b) + 6) + 2 * (N + b) + 8) + 2) :=
    Nat.mul_le_mul hr' (by omega)
  simp only [packedRowsSizePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  nlinarith

/-- Converse bit-width bounds: `n ≤ w.length`, `r ≤ w.length`, all entries have
`natAbs < 2 ^ w.length`, and `IntegerLift.inputWidth P ≤ 3 * w.length + 4`. -/
theorem encodePackedRows_converse_bounds {n r : ℕ} (P : Rows n r) :
    let w := encodePackedRows ⟨n, r, P⟩
    n ≤ w.length ∧ r ≤ w.length ∧ r < 2 ^ w.length ∧
    SLC.IntegerHull.Box.Height P (2 ^ w.length) ∧
    SLC.IntegerLift.inputWidth P ≤ 3 * w.length + 4 := by
  intro w
  have hn : n ≤ w.length := by
    simp only [w, encodePackedRows, length_pair, length_unary]
    omega
  have hr : r ≤ w.length := by
    simp only [w, encodePackedRows, length_pair, length_unary]
    omega
  have hrpow : r < 2 ^ w.length := hr.trans_lt Nat.lt_two_pow_self
  have hentry : ∀ i : Fin r,
      (encodeInt (P.rhs i)).length ≤ w.length ∧
      ∀ j : Fin n,
        (encodeInt (P.A i j)).length ≤ w.length ∧
        (encodeInt (P.B i j)).length ≤ w.length := by
    intro i
    have hi_mem : (P.A i, P.B i, P.rhs i) ∈
        List.ofFn (fun k : Fin r => (P.A k, P.B k, P.rhs k)) := by
      rw [List.mem_ofFn]; exact ⟨i, rfl⟩
    have hrow_le := mem_length_le_encodeList
      (enc := fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2) hi_mem
    have hwrow : (encodeRow n (P.A i) (P.B i) (P.rhs i)).length ≤ w.length := by
      have : (encodeList (fun t : (Fin n → ℤ) × (Fin n → ℤ) × ℤ => encodeRow n t.1 t.2.1 t.2.2)
          (List.ofFn (fun k : Fin r => (P.A k, P.B k, P.rhs k)))).length ≤ w.length := by
        simp only [w, encodePackedRows, length_pair]
        omega
      exact hrow_le.trans this
    refine ⟨?_, fun j => ⟨?_, ?_⟩⟩
    · have : (encodeInt (P.rhs i)).length ≤ (encodeRow n (P.A i) (P.B i) (P.rhs i)).length := by
        unfold encodeRow; simp only [length_pair]; omega
      exact this.trans hwrow
    · have hj_mem : P.A i j ∈ List.ofFn (P.A i) := by rw [List.mem_ofFn]; exact ⟨j, rfl⟩
      have ha_le := mem_length_le_encodeList (enc := encodeInt) hj_mem
      have : (encodeList encodeInt (List.ofFn (P.A i))).length ≤
          (encodeRow n (P.A i) (P.B i) (P.rhs i)).length := by
        unfold encodeRow; simp only [length_pair]; omega
      exact (ha_le.trans this).trans hwrow
    · have hj_mem : P.B i j ∈ List.ofFn (P.B i) := by rw [List.mem_ofFn]; exact ⟨j, rfl⟩
      have hb_le := mem_length_le_encodeList (enc := encodeInt) hj_mem
      have : (encodeList encodeInt (List.ofFn (P.B i))).length ≤
          (encodeRow n (P.A i) (P.B i) (P.rhs i)).length := by
        unfold encodeRow; simp only [length_pair]; omega
      exact (hb_le.trans this).trans hwrow
  have hHeight : SLC.IntegerHull.Box.Height P (2 ^ w.length) := by
    intro i
    have hci := (natAbs_lt_two_pow_encodeInt (P.rhs i)).trans_le
      (Nat.pow_le_pow_right (by decide) (hentry i).1)
    refine ⟨hci.le, fun j => ?_, fun j => ?_⟩
    · exact ((natAbs_lt_two_pow_encodeInt (P.A i j)).trans_le
        (Nat.pow_le_pow_right (by decide) ((hentry i).2 j).1)).le
    · exact ((natAbs_lt_two_pow_encodeInt (P.B i j)).trans_le
        (Nat.pow_le_pow_right (by decide) ((hentry i).2 j).2)).le
  have hWidth : SLC.IntegerLift.inputWidth P ≤ 3 * w.length + 4 := by
    unfold SLC.IntegerLift.inputWidth
    have hsum : r + ∑ i : Fin r, ∑ j : Fin n, ((P.A i j).natAbs + (P.B i j).natAbs) ≤
        2 ^ (3 * w.length + 3) := by
      have hterm : ∀ i : Fin r, ∀ j : Fin n,
          (P.A i j).natAbs + (P.B i j).natAbs ≤ 2 * 2 ^ w.length := fun i j => by
        have hA := hHeight i
        have hAj := hA.2.1 j
        have hBj := hA.2.2 j
        omega
      have hsum_le : ∑ i : Fin r, ∑ j : Fin n, ((P.A i j).natAbs + (P.B i j).natAbs) ≤
          r * n * (2 * 2 ^ w.length) := by
        calc ∑ i : Fin r, ∑ j : Fin n, ((P.A i j).natAbs + (P.B i j).natAbs)
            ≤ ∑ _ : Fin r, ∑ _ : Fin n, (2 * 2 ^ w.length) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
          _ = r * (n * (2 * 2 ^ w.length)) := by simp [Finset.sum_const, smul_eq_mul]
          _ = r * n * (2 * 2 ^ w.length) := by ring
      have hr2 : r ≤ 2 ^ w.length := hr.trans Nat.lt_two_pow_self.le
      have hn2 : n ≤ 2 ^ w.length := hn.trans Nat.lt_two_pow_self.le
      have hprod : r * n * (2 * 2 ^ w.length) ≤ 2 ^ (3 * w.length + 1) := by
        calc r * n * (2 * 2 ^ w.length)
            ≤ 2 ^ w.length * 2 ^ w.length * (2 * 2 ^ w.length) :=
              Nat.mul_le_mul (Nat.mul_le_mul hr2 hn2) le_rfl
          _ = 2 ^ (3 * w.length + 1) := by
              rw [show 3 * w.length + 1 = w.length + w.length + (w.length + 1) by omega,
                pow_add, pow_add, pow_succ']
      have hpow1 : 2 ^ w.length ≤ 2 ^ (3 * w.length + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      have hpow2 : 2 ^ (3 * w.length + 1) ≤ 2 ^ (3 * w.length + 2) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      rw [show 3 * w.length + 3 = (3 * w.length + 2) + 1 by omega, pow_succ]
      omega
    have hlog := log2_le_of_le_two_pow hsum
    omega
  exact ⟨hn, hr, hrpow, hHeight, hWidth⟩

/-! ## 2. Proposition 21, Theorem 27 & Theorem 31 on raw binary `Word`s -/

/-- Rational left matrix extracted from `P : Rows n r`. -/
abbrev ratA {n r : ℕ} (P : Rows n r) := SLC.IntegerHull.ratA P
/-- Rational right matrix extracted from `P : Rows n r`. -/
abbrev ratB {n r : ℕ} (P : Rows n r) := SLC.IntegerHull.ratB P
/-- Rational right-hand vector extracted from `P : Rows n r`. -/
abbrev ratC {n r : ℕ} (P : Rows n r) := SLC.IntegerHull.ratC P

/-- Real left matrix extracted from `P : Rows n r`. -/
def realA {n r : ℕ} (P : Rows n r) : Fin r → Fin n → ℝ := fun i j => (P.A i j : ℝ)
/-- Real right matrix extracted from `P : Rows n r`. -/
def realB {n r : ℕ} (P : Rows n r) : Fin r → Fin n → ℝ := fun i j => (P.B i j : ℝ)
/-- Real right-hand vector extracted from `P : Rows n r`. -/
def realC {n r : ℕ} (P : Rows n r) : Fin r → ℝ := fun i => (P.rhs i : ℝ)

theorem real_relation_eq_over {n r : ℕ} (P : Rows n r) :
    SLC.Saturated.relation (realA P) (realB P) (realC P) = SLC.Separations.Over ℝ P := by
  funext x y
  rfl

theorem cast_ratA_eq_realA {n r : ℕ} (P : Rows n r) :
    (fun i j => (ratA P i j : ℝ)) = realA P := by
  funext i j; simp [ratA, SLC.IntegerHull.ratA, realA]

theorem cast_ratB_eq_realB {n r : ℕ} (P : Rows n r) :
    (fun i j => (ratB P i j : ℝ)) = realB P := by
  funext i j; simp [ratB, SLC.IntegerHull.ratB, realB]

theorem cast_ratC_eq_realC {n r : ℕ} (P : Rows n r) :
    (fun i => (ratC P i : ℝ)) = realC P := by
  funext i; simp [ratC, SLC.IntegerHull.ratC, realC]

/-- Raw serialized language for rational finite-depth ranking (Theorem 27). -/
def fieldFiniteDepthRatLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧
    SLC.Saturated.FiniteDepth (ratA P) (ratB P) (ratC P)

/-- Raw serialized language for real finite-depth ranking (Theorem 27). -/
def fieldFiniteDepthRealLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧
    SLC.Saturated.FiniteDepth (realA P) (realB P) (realC P)

/-- Raw serialized language for rational finite uniform runtime (Theorem 27). -/
def fieldFiniteTimeRatLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧
    SLC.Saturated.FiniteTime (ratA P) (ratB P) (ratC P)

/-- Raw serialized language for real finite uniform runtime (Theorem 27). -/
def fieldFiniteTimeRealLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧
    SLC.Saturated.FiniteTime (realA P) (realB P) (realC P)

/-- Raw serialized language for integer finite-depth ranking (Theorem 31). -/
def integerFiniteDepthLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧
    SLC.Ranking.HasDepth P.Step

/-- Raw serialized language for rational finite covers (Proposition 21). -/
def ratCoverLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧
    SLC.Chain.HasCover ℚ (SLC.Separations.Over ℚ P)

/-- Raw serialized language for real finite covers (Proposition 21). -/
def realCoverLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧
    SLC.Chain.HasCover ℝ (SLC.Separations.Over ℝ P)

/-- Raw serialized language for rational disjunctive transition invariants (Proposition 21). -/
def ratDTILang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧
    SLC.Chain.HasDTI ℚ (SLC.Separations.Over ℚ P)

/-- Raw serialized language for real disjunctive transition invariants (Proposition 21). -/
def realDTILang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧
    SLC.Chain.HasDTI ℝ (SLC.Separations.Over ℝ P)

/-- Domain equivalence on serialized languages for finite depth (Theorem 27). -/
theorem fieldFiniteDepthRatLang_eq_real :
    fieldFiniteDepthRatLang = fieldFiniteDepthRealLang := by
  funext w
  apply propext
  constructor <;> rintro ⟨n, r, P, hw, hfin⟩
  · have h := (SLC.Saturated.finiteDepth_cast (ratA P) (ratB P) (ratC P)).mp hfin
    rw [cast_ratA_eq_realA, cast_ratB_eq_realB, cast_ratC_eq_realC] at h
    exact ⟨n, r, P, hw, h⟩
  · rw [← cast_ratA_eq_realA, ← cast_ratB_eq_realB, ← cast_ratC_eq_realC] at hfin
    have h := (SLC.Saturated.finiteDepth_cast (ratA P) (ratB P) (ratC P)).mpr hfin
    exact ⟨n, r, P, hw, h⟩

/-- Domain equivalence on serialized languages for finite time (Theorem 27). -/
theorem fieldFiniteTimeRatLang_eq_real :
    fieldFiniteTimeRatLang = fieldFiniteTimeRealLang := by
  funext w
  apply propext
  constructor <;> rintro ⟨n, r, P, hw, hfin⟩
  · have h := (SLC.Saturated.finiteTime_cast (ratA P) (ratB P) (ratC P)).mp hfin
    rw [cast_ratA_eq_realA, cast_ratB_eq_realB, cast_ratC_eq_realC] at h
    exact ⟨n, r, P, hw, h⟩
  · rw [← cast_ratA_eq_realA, ← cast_ratB_eq_realB, ← cast_ratC_eq_realC] at hfin
    have h := (SLC.Saturated.finiteTime_cast (ratA P) (ratB P) (ratC P)).mpr hfin
    exact ⟨n, r, P, hw, h⟩

private theorem finiteDepth_iff_hasRanking_rat {n r : ℕ} (P : Rows n r) :
    SLC.Saturated.FiniteDepth (ratA P) (ratB P) (ratC P) ↔
      SLC.Chain.HasRanking ℚ (SLC.Separations.Over ℚ P) := by
  rw [← SLC.IntegerHull.depth_exists_iff_finiteDepth P]
  constructor
  · rintro ⟨k, a, b, h⟩
    exact ⟨k + 1, Nat.succ_pos k, a, b, h⟩
  · rintro ⟨d, hd, a, b, h⟩
    cases d with
    | zero => omega
    | succ k => exact ⟨k, a, b, h⟩

/-- Proposition 21 & Theorem 27 domain equivalences from `CoverDecision.common_trace`. -/
theorem prop21_domain_equiv :
    ratCoverLang = realCoverLang ∧
    ratDTILang = realDTILang ∧
    ratCoverLang = fieldFiniteDepthRatLang ∧
    ratDTILang = fieldFiniteDepthRatLang := by
  have hcover_real : ∀ {n r : ℕ} (P : Rows n r),
      SLC.Chain.HasCover ℚ (SLC.Separations.Over ℚ P) ↔
        SLC.Chain.HasCover ℝ (SLC.Separations.Over ℝ P) := by
    intro n r P
    obtain ⟨_, _, _, _, hq, hr⟩ := SLC.CoverDecision.common_trace (ratA P) (ratB P) (ratC P)
    rw [SLC.IntegerHull.relation_eq_over] at hq
    have hrelR : SLC.Saturated.relation (fun i j => (ratA P i j : ℝ))
        (fun i j => (ratB P i j : ℝ)) (fun i => (ratC P i : ℝ)) =
        SLC.Separations.Over ℝ P := by
      rw [cast_ratA_eq_realA, cast_ratB_eq_realB, cast_ratC_eq_realC, real_relation_eq_over]
    rw [hrelR] at hr
    exact hq.1.trans hr.1.symm
  have hdti_real : ∀ {n r : ℕ} (P : Rows n r),
      SLC.Chain.HasDTI ℚ (SLC.Separations.Over ℚ P) ↔
        SLC.Chain.HasDTI ℝ (SLC.Separations.Over ℝ P) := by
    intro n r P
    obtain ⟨_, _, _, _, hq, hr⟩ := SLC.CoverDecision.common_trace (ratA P) (ratB P) (ratC P)
    rw [SLC.IntegerHull.relation_eq_over] at hq
    have hrelR : SLC.Saturated.relation (fun i j => (ratA P i j : ℝ))
        (fun i j => (ratB P i j : ℝ)) (fun i => (ratC P i : ℝ)) =
        SLC.Separations.Over ℝ P := by
      rw [cast_ratA_eq_realA, cast_ratB_eq_realB, cast_ratC_eq_realC, real_relation_eq_over]
    rw [hrelR] at hr
    exact hq.2.trans hr.2.symm
  have hcover_depth : ∀ {n r : ℕ} (P : Rows n r),
      SLC.Chain.HasCover ℚ (SLC.Separations.Over ℚ P) ↔
        SLC.Saturated.FiniteDepth (ratA P) (ratB P) (ratC P) := by
    intro n r P
    have h19 := SLC.Chain.theorem19
      (fun i => SLC.Chain.row (ratA P i))
      (fun i => SLC.Chain.row (ratB P i))
      (ratC P)
    have hEdge : SLC.Chain.Edge (fun i => SLC.Chain.row (ratA P i))
        (fun i => SLC.Chain.row (ratB P i)) (ratC P) = SLC.Separations.Over ℚ P :=
      SLC.IntegerHull.relation_eq_over P
    rw [hEdge] at h19
    exact h19.1.trans (finiteDepth_iff_hasRanking_rat P).symm
  have hdti_depth : ∀ {n r : ℕ} (P : Rows n r),
      SLC.Chain.HasDTI ℚ (SLC.Separations.Over ℚ P) ↔
        SLC.Saturated.FiniteDepth (ratA P) (ratB P) (ratC P) := by
    intro n r P
    have h19 := SLC.Chain.theorem19
      (fun i => SLC.Chain.row (ratA P i))
      (fun i => SLC.Chain.row (ratB P i))
      (ratC P)
    have hEdge : SLC.Chain.Edge (fun i => SLC.Chain.row (ratA P i))
        (fun i => SLC.Chain.row (ratB P i)) (ratC P) = SLC.Separations.Over ℚ P :=
      SLC.IntegerHull.relation_eq_over P
    rw [hEdge] at h19
    exact h19.2.symm.trans (finiteDepth_iff_hasRanking_rat P).symm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> funext w <;> apply propext <;> constructor <;>
    rintro ⟨n, r, P, hw, h⟩
  · exact ⟨n, r, P, hw, (hcover_real P).mp h⟩
  · exact ⟨n, r, P, hw, (hcover_real P).mpr h⟩
  · exact ⟨n, r, P, hw, (hdti_real P).mp h⟩
  · exact ⟨n, r, P, hw, (hdti_real P).mpr h⟩
  · exact ⟨n, r, P, hw, (hcover_depth P).mp h⟩
  · exact ⟨n, r, P, hw, (hcover_depth P).mpr h⟩
  · exact ⟨n, r, P, hw, (hdti_depth P).mp h⟩
  · exact ⟨n, r, P, hw, (hdti_depth P).mpr h⟩

/-- Canonical loop encoder into `encodePackedRows`. -/
def encLoopPacked (L : SLC.Separations.Loop) : Word :=
  encodePackedRows ⟨L.dim, L.rows, L.data⟩

theorem encLoopPacked_injective : Function.Injective encLoopPacked := by
  intro L₁ L₂ h
  have hs := encodePackedRows_injective h
  cases L₁; cases L₂
  simp only [Sigma.mk.inj_iff] at hs
  obtain ⟨rfl, hs2⟩ := hs
  simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
  obtain ⟨rfl, hs3⟩ := hs2
  cases eq_of_heq hs3
  rfl

private theorem packedRows_exists_loop_iff (w : Word) (Q : SLC.Separations.Loop → Prop) :
    (∃ (n r : ℕ) (P : Rows n r), decodePackedRows w = some ⟨n, r, P⟩ ∧ Q ⟨n, r, P⟩) ↔
    (∃ L : SLC.Separations.Loop, w = encLoopPacked L ∧ Q L) := by
  constructor
  · rintro ⟨n, r, P, hw, hQ⟩
    exact ⟨⟨n, r, P⟩, (decodePackedRows_eq_some_iff w ⟨n, r, P⟩).mp hw, hQ⟩
  · rintro ⟨L, rfl, hQ⟩
    exact ⟨L.dim, L.rows, L.data, decodePackedRows_encodePackedRows L.dim L.rows L.data, hQ⟩

theorem fieldFiniteDepthRatLang_eq_loop :
    fieldFiniteDepthRatLang = LoopHasDepth_Rat encLoopPacked := by
  funext w
  apply propext
  refine Iff.trans ?_ (packedRows_exists_loop_iff w (· ∈ SLC.Separations.C2))
  constructor <;> rintro ⟨n, r, P, hw, h⟩
  · exact ⟨n, r, P, hw, (finiteDepth_iff_hasRanking_rat P).mp h⟩
  · exact ⟨n, r, P, hw, (finiteDepth_iff_hasRanking_rat P).mpr h⟩

theorem fieldFiniteDepthRealLang_eq_loop :
    fieldFiniteDepthRealLang = LoopHasDepth_Real encLoopPacked := by
  rw [← fieldFiniteDepthRatLang_eq_real, fieldFiniteDepthRatLang_eq_loop]
  funext w
  apply propext
  constructor <;> rintro ⟨L, rfl, hL⟩
  · exact ⟨L, rfl, (SLC.Separations.c2_real L).mp hL⟩
  · exact ⟨L, rfl, (SLC.Separations.c2_real L).mpr hL⟩

theorem integerFiniteDepthLang_eq_loop :
    integerFiniteDepthLang = LoopHasDepth_Int encLoopPacked := by
  funext w
  exact propext (packedRows_exists_loop_iff w (fun L => SLC.Ranking.HasDepth L.data.Step))

theorem ratCoverLang_eq_loop :
    ratCoverLang = LoopHasCover_Rat encLoopPacked := by
  funext w
  exact propext (packedRows_exists_loop_iff w (fun L => SLC.Chain.HasCover ℚ (SLC.Separations.Over ℚ L.data)))

theorem realCoverLang_eq_loop :
    realCoverLang = LoopHasCover_Real encLoopPacked := by
  funext w
  exact propext (packedRows_exists_loop_iff w (fun L => SLC.Chain.HasCover ℝ (SLC.Separations.Over ℝ L.data)))

theorem ratDTILang_eq_loop :
    ratDTILang = LoopHasDTI_Rat encLoopPacked := by
  funext w
  exact propext (packedRows_exists_loop_iff w (fun L => SLC.Chain.HasDTI ℚ (SLC.Separations.Over ℚ L.data)))

theorem realDTILang_eq_loop :
    realDTILang = LoopHasDTI_Real encLoopPacked := by
  funext w
  exact propext (packedRows_exists_loop_iff w (fun L => SLC.Chain.HasDTI ℝ (SLC.Separations.Over ℝ L.data)))

/-! ### Theorem 31: Polynomial certificate & `numbered` extended-matrix bit bounds -/

/-- Canonical serializer for an integer edge `ZEdge n = Vec n × Vec n`. -/
def encodeZEdge {n : ℕ} (e : SLC.IntegerHull.ZEdge n) : Word :=
  pair (encodeList encodeInt (List.ofFn e.1)) (encodeList encodeInt (List.ofFn e.2))

/-- Total decoder for `ZEdge n`. -/
def decodeZEdge (n : ℕ) (w : Word) : Option (SLC.IntegerHull.ZEdge n) :=
  match unpair w with
  | some (wa, wb) =>
    match decodeList decodeInt wa, decodeList decodeInt wb with
    | some la, some lb =>
      if ha : la.length = n then
        if hb : lb.length = n then
          some (fun j => la[j.val]'(ha ▸ j.isLt), fun j => lb[j.val]'(hb ▸ j.isLt))
        else none
      else none
    | _, _ => none
  | none => none

@[simp] theorem decodeZEdge_encodeZEdge {n : ℕ} (e : SLC.IntegerHull.ZEdge n) :
    decodeZEdge n (encodeZEdge e) = some e := by
  unfold decodeZEdge encodeZEdge
  simp only [unpair_pair, decodeList_encodeList decodeInt_encodeInt]
  have ha : (List.ofFn e.1).length = n := List.length_ofFn
  have hb : (List.ofFn e.2).length = n := List.length_ofFn
  rw [dif_pos ha, dif_pos hb]
  congr 1
  ext1
  · funext j; simp
  · funext j; simp

/-- Canonical serializer for a finite generator tuple `(s, v : Fin s → ZEdge n)`. -/
def encodeZEdgeSigma {n : ℕ} (X : Σ s : ℕ, Fin s → SLC.IntegerHull.ZEdge n) : Word :=
  pair (unary X.1) (encodeList encodeZEdge (List.ofFn X.2))

/-- Total decoder for `(Σ s : ℕ, Fin s → ZEdge n)`. -/
def decodeZEdgeSigma (n : ℕ) (w : Word) : Option (Σ s : ℕ, Fin s → SLC.IntegerHull.ZEdge n) :=
  match unpair w with
  | some (ws, wv) =>
    match decodeUnary ws, decodeList (decodeZEdge n) wv with
    | some s, some vs =>
      if hlen : vs.length = s then
        some ⟨s, fun i => vs[i.val]'(hlen ▸ i.isLt)⟩
      else none
    | _, _ => none
  | none => none

@[simp] theorem decodeZEdgeSigma_encodeZEdgeSigma {n s : ℕ}
    (v : Fin s → SLC.IntegerHull.ZEdge n) :
    decodeZEdgeSigma n (encodeZEdgeSigma ⟨s, v⟩) = some ⟨s, v⟩ := by
  unfold decodeZEdgeSigma encodeZEdgeSigma
  simp only [unpair_pair, decodeUnary_unary, decodeList_encodeList (decodeZEdge_encodeZEdge (n := n))]
  have hlen : (List.ofFn v).length = s := List.length_ofFn
  rw [dif_pos hlen]
  congr 1
  ext1
  · rfl
  · refine heq_of_eq ?_
    funext i
    simp

theorem length_encodeZEdge_le {n wbits : ℕ} {e : SLC.IntegerHull.ZEdge n}
    (h : SLC.IntegerHull.Box.Fits wbits e) :
    (encodeZEdge e).length ≤ 3 * n * (2 * wbits + 6) + 2 := by
  have h1 : ∀ x ∈ List.ofFn e.1, (encodeInt x).length ≤ wbits + 2 := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact length_encodeInt_le_of_lt (h.1 j)
  have h2 : ∀ x ∈ List.ofFn e.2, (encodeInt x).length ≤ wbits + 2 := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨j, rfl⟩ := hx
    exact length_encodeInt_le_of_lt (h.2 j)
  have l1 : (encodeList encodeInt (List.ofFn e.1)).length ≤ n * (2 * (wbits + 2) + 2) := by
    simpa [List.length_ofFn] using length_encodeList_le h1
  have l2 : (encodeList encodeInt (List.ofFn e.2)).length ≤ n * (2 * (wbits + 2) + 2) := by
    simpa [List.length_ofFn] using length_encodeList_le h2
  unfold encodeZEdge
  simp only [length_pair]
  nlinarith

/-- Explicit polynomial `q31EdgeBitsPoly` bounding `Box.edgeBits n wlen wlen`. -/
noncomputable def q31EdgeBitsPoly : Polynomial ℕ :=
  (Polynomial.C 4 * Polynomial.X + Polynomial.C 1) + Polynomial.X +
    (Polynomial.C 2 + Polynomial.C 4 * Polynomial.X + Polynomial.X) *
      (Polynomial.C 4 * Polynomial.X + Polynomial.C 1)

/-- Explicit polynomial `q_31 : Polynomial ℕ` bounding the bit-length of Theorem 31's
`≤ 2n + 1` generator witness in `(encodePackedRows ⟨n, r, P⟩).length`. -/
noncomputable def q31 : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 4 +
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 1) *
      (Polynomial.C 2 * (Polynomial.C 3 * Polynomial.X *
        (Polynomial.C 2 * q31EdgeBitsPoly + Polynomial.C 6) + Polynomial.C 2) + Polynomial.C 2)

theorem edgeBits_le_q31EdgeBitsPoly {n w : ℕ} (hn : n ≤ w) :
    SLC.IntegerHull.Box.edgeBits n w w ≤ q31EdgeBitsPoly.eval w := by
  unfold SLC.IntegerHull.Box.edgeBits SLC.IntegerHull.Box.rayExponent
  simp only [q31EdgeBitsPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  nlinarith

theorem length_encodeZEdgeSigma_le_q31 {n r s : ℕ} (P : Rows n r)
    (v : Fin s → SLC.IntegerHull.ZEdge n) (hs : s ≤ 2 * n + 1)
    (hfits : ∀ i, SLC.IntegerHull.Box.Fits
      (SLC.IntegerHull.Box.edgeBits n (encodePackedRows ⟨n, r, P⟩).length
        (encodePackedRows ⟨n, r, P⟩).length) (v i)) :
    (encodeZEdgeSigma ⟨s, v⟩).length ≤ q31.eval (encodePackedRows ⟨n, r, P⟩).length := by
  set wlen := (encodePackedRows ⟨n, r, P⟩).length
  have hconv := encodePackedRows_converse_bounds P
  have hn : n ≤ wlen := hconv.1
  have hedges : ∀ e ∈ List.ofFn v, (encodeZEdge e).length ≤
      3 * wlen * (2 * q31EdgeBitsPoly.eval wlen + 6) + 2 := by
    intro e he
    rw [List.mem_ofFn] at he
    obtain ⟨i, rfl⟩ := he
    have hle := length_encodeZEdge_le (hfits i)
    have hbits := edgeBits_le_q31EdgeBitsPoly hn
    have hmul : 3 * n * (2 * SLC.IntegerHull.Box.edgeBits n wlen wlen + 6) + 2 ≤
        3 * wlen * (2 * q31EdgeBitsPoly.eval wlen + 6) + 2 := by nlinarith
    exact hle.trans hmul
  have hlist := length_encodeList_le hedges
  rw [List.length_ofFn] at hlist
  have htotal : (encodeZEdgeSigma ⟨s, v⟩).length ≤
      2 * s + 2 + s * (2 * (3 * wlen * (2 * q31EdgeBitsPoly.eval wlen + 6) + 2) + 2) := by
    unfold encodeZEdgeSigma
    simp only [length_pair, length_unary]
    omega
  have hs' : s ≤ 2 * wlen + 1 := hs.trans (by omega)
  have hmul_s : s * (2 * (3 * wlen * (2 * q31EdgeBitsPoly.eval wlen + 6) + 2) + 2) ≤
      (2 * wlen + 1) * (2 * (3 * wlen * (2 * q31EdgeBitsPoly.eval wlen + 6) + 2) + 2) :=
    Nat.mul_le_mul_right _ hs'
  simp only [q31, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega

/-- Explicit polynomial `p31Numbered : Polynomial ℕ` bounding the bit-length of the
`numbered P` extended matrix `Q : Rows (n + s) (3 * s + r + 2)` in `(encodePackedRows ⟨n, r, P⟩).length`. -/
noncomputable def p31Numbered : Polynomial ℕ :=
  packedRowsSizePoly.comp
    ((Polynomial.C 7 * Polynomial.X + Polynomial.C 5) +
      (Polynomial.C 4 * Polynomial.X + q31EdgeBitsPoly))

theorem length_numbered_le_p31 {n r s : ℕ} (P : Rows n r)
    (hs : s ≤ 2 * n + 1) (Q : Rows (n + s) (3 * s + r + 2))
    (hQ : SLC.IntegerHull.Box.Height Q
      (2 ^ SLC.IntegerHull.matrixExponent n (encodePackedRows ⟨n, r, P⟩).length
        (encodePackedRows ⟨n, r, P⟩).length)) :
    (encodePackedRows ⟨n + s, 3 * s + r + 2, Q⟩).length ≤
      p31Numbered.eval (encodePackedRows ⟨n, r, P⟩).length := by
  set wlen := (encodePackedRows ⟨n, r, P⟩).length
  have hconv := encodePackedRows_converse_bounds P
  have hn : n ≤ wlen := hconv.1
  have hr : r ≤ wlen := hconv.2.1
  have hQlt : ∀ i j, (Q.A i j).natAbs < 2 ^ (SLC.IntegerHull.matrixExponent n wlen wlen + 1) := by
    intro i j
    exact lt_of_le_of_lt ((hQ i).2.1 j) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hQltB : ∀ i j, (Q.B i j).natAbs < 2 ^ (SLC.IntegerHull.matrixExponent n wlen wlen + 1) := by
    intro i j
    exact lt_of_le_of_lt ((hQ i).2.2 j) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hQltC : ∀ i, (Q.rhs i).natAbs < 2 ^ (SLC.IntegerHull.matrixExponent n wlen wlen + 1) := by
    intro i
    exact lt_of_le_of_lt (hQ i).1 (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hdim1 : n + s ≤ 7 * wlen + 5 := by omega
  have hdim2 : 3 * s + r + 2 ≤ 7 * wlen + 5 := by omega
  have hpoly := length_encodePackedRows_le_poly Q hdim1 hdim2 hQlt hQltB hQltC
  have hexp : SLC.IntegerHull.matrixExponent n wlen wlen + 1 ≤
      4 * wlen + q31EdgeBitsPoly.eval wlen := by
    unfold SLC.IntegerHull.matrixExponent SLC.IntegerHull.Box.auxExponent
    have hbits := edgeBits_le_q31EdgeBitsPoly hn
    by_cases hw0 : wlen = 0
    · exfalso
      have : 2 ≤ wlen := by
        simp only [wlen, encodePackedRows, length_pair]
        omega
      omega
    · omega
  refine hpoly.trans ?_
  rw [p31Numbered, Polynomial.eval_comp]
  apply monotone_eval_nat packedRowsSizePoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  exact Nat.add_le_add_left hexp (7 * wlen + 5)

private theorem numbered_fin {n r s b u : ℕ} (P : Rows n r)
    (height : SLC.IntegerHull.Box.Height P (2 ^ b))
    (v : Fin s → SLC.IntegerHull.ZEdge n)
    (fits : ∀ i, SLC.IntegerHull.Box.Fits u (v i)) :
    ∃ Q : Rows (n + s) (3 * s + r + 2),
      SLC.IntegerHull.Box.Height Q (2 ^ SLC.IntegerHull.Box.auxExponent n b u) ∧
      ∀ k, SLC.IntegerHull.Depth (SLC.Separations.Over ℚ Q) k ↔
        ∃ a b, SLC.Chain.Rank (K := ℚ)
          (SLC.IntegerHull.Aux.edge P (fun i => SLC.IntegerHull.liftPair (v i)) 1) k a b := by
  classical
  let e := Fintype.equivFinOfCardEq (show Fintype.card (Fin n ⊕ Fin s) = n + s by simp)
  let f := Fintype.equivFinOfCardEq
    (show Fintype.card (SLC.IntegerHull.Aux.Index r (Fin s)) = 3 * s + r + 2 by
      simp [SLC.IntegerHull.Aux.Index]; omega)
  obtain ⟨Q, hQ, eq⟩ := SLC.IntegerHull.Box.compiled P height v fits e f
  refine ⟨Q, hQ, fun k => ⟨?_, ?_⟩⟩
  · rintro ⟨a, b, rk⟩
    refine ⟨fun i => (a i).comp (SLC.IntegerHull.Box.encodeAux e), b, fun x y hx => ?_⟩
    apply rk (SLC.IntegerHull.Box.encodeAux e x) (SLC.IntegerHull.Box.encodeAux e y)
    rw [eq, SLC.IntegerHull.Box.decode_encode, SLC.IntegerHull.Box.decode_encode]
    exact hx
  · rintro ⟨a, b, rk⟩
    exact ⟨fun i => (a i).comp (SLC.IntegerHull.Box.decode e), b,
      fun x y hx => rk _ _ ((eq x y).mp hx)⟩

theorem theorem31_numbered_polyBounded {n r s : ℕ} (P : Rows n r)
    (v : Fin s → SLC.IntegerHull.ZEdge n) (hs : s ≤ 2 * n + 1)
    (hfits : ∀ i, SLC.IntegerHull.Box.Fits
      (SLC.IntegerHull.Box.edgeBits n (encodePackedRows ⟨n, r, P⟩).length
        (encodePackedRows ⟨n, r, P⟩).length) (v i)) :
    ∃ Q : Rows (n + s) (3 * s + r + 2),
      SLC.IntegerHull.Box.Height Q
        (2 ^ SLC.IntegerHull.matrixExponent n (encodePackedRows ⟨n, r, P⟩).length
          (encodePackedRows ⟨n, r, P⟩).length) ∧
      (∀ k : ℕ, SLC.IntegerHull.Depth (SLC.Separations.Over ℚ Q) k ↔
        ∃ a b, SLC.Chain.Rank (K := ℚ)
          (SLC.IntegerHull.Aux.edge P (fun i => SLC.IntegerHull.liftPair (v i)) 1) k a b) ∧
      (encodePackedRows ⟨n + s, 3 * s + r + 2, Q⟩).length ≤
        p31Numbered.eval (encodePackedRows ⟨n, r, P⟩).length := by
  have hconv := encodePackedRows_converse_bounds P
  obtain ⟨Q, hQ, hdepth⟩ := numbered_fin P hconv.2.2.2.1 v hfits
  exact ⟨Q, hQ, hdepth, length_numbered_le_p31 P hs Q hQ⟩

/-- Combined `PolyBounded` Theorem 31 certificate equivalence on raw binary `Word`s:
`co integerFiniteDepthLang` reduces via `theorem31_certificate` and `numbered` to
a bounded `≤ 2n + 1` generator tuple `w_gen` (`length ≤ q31.eval x.length`) and an
extended matrix `Q` (`length ≤ p31Numbered.eval x.length`) in `co fieldFiniteDepthRatLang`. -/
theorem theorem31_certificate_reduction (x : Word) :
    co integerFiniteDepthLang x ↔
      match decodePackedRows x with
      | none => True
      | some ⟨n, r, P⟩ =>
        ∃ (s : ℕ) (v : Fin s → SLC.IntegerHull.ZEdge n)
          (Q : Rows (n + s) (3 * s + r + 2)),
          s ≤ 2 * n + 1 ∧
          (∀ i, SLC.IntegerHull.valid P (v i) ∧
            SLC.IntegerHull.Box.Fits (SLC.IntegerHull.Box.edgeBits n x.length x.length) (v i)) ∧
          SLC.IntegerHull.Box.Height Q
            (2 ^ SLC.IntegerHull.matrixExponent n x.length x.length) ∧
          (encodeZEdgeSigma ⟨s, v⟩).length ≤ q31.eval x.length ∧
          (encodePackedRows ⟨n + s, 3 * s + r + 2, Q⟩).length ≤ p31Numbered.eval x.length ∧
          (∀ k : ℕ, SLC.IntegerHull.Depth (SLC.Separations.Over ℚ Q) k ↔
            ∃ a b, SLC.Chain.Rank (K := ℚ)
              (SLC.IntegerHull.Aux.edge P (fun i => SLC.IntegerHull.liftPair (v i)) 1) k a b) ∧
          co fieldFiniteDepthRatLang (encodePackedRows ⟨n + s, 3 * s + r + 2, Q⟩) := by
  rw [mem_co]
  cases hx : decodePackedRows x with
  | none =>
    simp only [integerFiniteDepthLang]
    constructor
    · intro _; trivial
    · rintro _ ⟨n, r, P, hbad, _⟩
      rw [hx] at hbad
      simp at hbad
  | some X =>
    rcases X with ⟨n, r, P⟩
    have hx_eq : x = encodePackedRows ⟨n, r, P⟩ := (decodePackedRows_eq_some_iff x ⟨n, r, P⟩).mp hx
    have hconv := encodePackedRows_converse_bounds P
    rw [← hx_eq] at hconv
    have hleft : ¬ integerFiniteDepthLang x ↔ ¬ SLC.Ranking.HasDepth P.Step := by
      simp only [integerFiniteDepthLang]
      constructor
      · intro h hdep
        exact h ⟨n, r, P, hx, hdep⟩
      · rintro h ⟨n', r', P', hx', hdep⟩
        rw [hx] at hx'
        cases Option.some.inj hx'
        exact h hdep
    rw [hleft, SLC.IntegerHull.theorem31_certificate P hconv.2.2.2.1 hconv.2.2.1]
    constructor
    · rintro ⟨I, inst, v, hsize, hok, Q₀, _, hdep₀, hno⟩
      let e := Fintype.equivFin I
      let s := Fintype.card I
      let v' : Fin s → SLC.IntegerHull.ZEdge n := fun i => v (e.symm i)
      have hfits' : ∀ i, SLC.IntegerHull.Box.Fits
          (SLC.IntegerHull.Box.edgeBits n x.length x.length) (v' i) := fun i => (hok (e.symm i)).2
      have hfits_enc : ∀ i, SLC.IntegerHull.Box.Fits
          (SLC.IntegerHull.Box.edgeBits n (encodePackedRows ⟨n, r, P⟩).length
            (encodePackedRows ⟨n, r, P⟩).length) (v' i) := by
        simpa [hx_eq] using hfits'
      obtain ⟨Q, hQ_ht, hdepQ, hlenQ⟩ := theorem31_numbered_polyBounded P v' hsize hfits_enc
      have hlen_v := length_encodeZEdgeSigma_le_q31 P v' hsize hfits_enc
      rw [← hx_eq] at hlenQ hlen_v hQ_ht
      have hcoQ : co fieldFiniteDepthRatLang (encodePackedRows ⟨n + s, 3 * s + r + 2, Q⟩) := by
        rw [mem_co]
        rintro ⟨n', r', Q', hdec', hfin⟩
        rw [decodePackedRows_encodePackedRows] at hdec'
        cases Option.some.inj hdec'
        obtain ⟨k₀, hk₀⟩ := (SLC.IntegerHull.depth_exists_iff_finiteDepth Q).mpr hfin
        have haux := (hdepQ (k₀ + 1)).mp hk₀
        have hback : ∃ a b, SLC.Chain.Rank (K := ℚ)
            (SLC.IntegerHull.Aux.edge P (fun i => SLC.IntegerHull.liftPair (v i)) 1)
            (k₀ + 1) a b := by
          obtain ⟨a, b, rk⟩ := haux
          let φ : SLC.IntegerHull.Aux.State n I →ₗ[ℚ]
              SLC.IntegerHull.Aux.State n (Fin s) :=
            { toFun := fun z => (z.1, fun i => z.2 (e.symm i))
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          refine ⟨fun k => (a k).comp φ, b, fun z₁ z₂ hz => ?_⟩
          apply rk (φ z₁) (φ z₂)
          rw [SLC.IntegerHull.Aux.edge_iff] at hz ⊢
          refine ⟨fun i => hz.1 (e.symm i), ?_, ?_, ?_⟩
          · rw [← hz.2.1]
            exact Equiv.sum_comp e.symm (fun i => z₁.2 i)
          · funext i; exact congrFun hz.2.2.1 (e.symm i)
          · convert hz.2.2.2 using 2
            change ∑ i : Fin s, z₁.2 (e.symm i) • SLC.IntegerHull.liftPair (v (e.symm i)) =
              ∑ i : I, z₁.2 i • SLC.IntegerHull.liftPair (v i)
            exact Equiv.sum_comp e.symm (fun i => z₁.2 i • SLC.IntegerHull.liftPair (v i))
        exact hno k₀ ((hdep₀ (k₀ + 1)).mpr hback)
      exact ⟨s, v', Q, hsize, fun i => hok (e.symm i), hQ_ht, hlen_v, hlenQ, hdepQ, hcoQ⟩
    · rintro ⟨s, v, Q, hsize, hok, _, _, _, hdepQ, hcoQ⟩
      obtain ⟨Q₁, hQ₁, hdep₁⟩ := SLC.IntegerHull.Box.numbered P hconv.2.2.2.1 v (fun i => (hok i).2)
      refine ⟨Fin s, inferInstance, v, by simpa using hsize, hok, Q₁, hQ₁, hdep₁, fun k hdep => ?_⟩
      rw [mem_co] at hcoQ
      apply hcoQ
      refine ⟨n + s, 3 * s + r + 2, Q, decodePackedRows_encodePackedRows _ _ Q, ?_⟩
      have haux := (hdep₁ (k + 1)).mp hdep
      exact (SLC.IntegerHull.depth_exists_iff_finiteDepth Q).mp ⟨k, (hdepQ (k + 1)).mpr haux⟩

/-- Verifier predicate for `co integerFiniteDepthLang` induced by a `coNP` verifier
`V_field` (with witness polynomial `q_field`) for `fieldFiniteDepthRatLang`. -/
def Theorem31Verifier (V_field : Lang) (q_field : Polynomial ℕ) (x w : Word) : Prop :=
  match decodePackedRows x with
  | none => True
  | some ⟨n, r, P⟩ =>
    ∃ (w_gen w_cert : Word) (s : ℕ) (v : Fin s → SLC.IntegerHull.ZEdge n)
      (Q : Rows (n + s) (3 * s + r + 2)),
      w = pair w_gen w_cert ∧
      decodeZEdgeSigma n w_gen = some ⟨s, v⟩ ∧
      s ≤ 2 * n + 1 ∧
      (∀ i, SLC.IntegerHull.valid P (v i) ∧
        SLC.IntegerHull.Box.Fits (SLC.IntegerHull.Box.edgeBits n x.length x.length) (v i)) ∧
      SLC.IntegerHull.Box.Height Q
        (2 ^ SLC.IntegerHull.matrixExponent n x.length x.length) ∧
      (∀ k : ℕ, SLC.IntegerHull.Depth (SLC.Separations.Over ℚ Q) k ↔
        ∃ a b, SLC.Chain.Rank (K := ℚ)
          (SLC.IntegerHull.Aux.edge P (fun i => SLC.IntegerHull.liftPair (v i)) 1) k a b) ∧
      w_cert.length ≤ q_field.eval (encodePackedRows ⟨n + s, 3 * s + r + 2, Q⟩).length ∧
      V_field (pair (encodePackedRows ⟨n + s, 3 * s + r + 2, Q⟩) w_cert)

noncomputable def q31Total (q_field : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.C 2 * q31 + Polynomial.C 2 + q_field.comp p31Numbered

/-- **Theorem 31 (`InCoNP` transfer)**: given a `coNP` verifier `(V_field, q_field)`
for `fieldFiniteDepthRatLang` and a polynomial-time decider for `Theorem31Verifier V_field q_field`
in `M`, `integerFiniteDepthLang ∈ coNP`. -/
theorem theorem31_inCoNP (M : CostModel)
    (V_field : Lang) (q_field : Polynomial ℕ)
    (hField_spec : ∀ y : Word, co fieldFiniteDepthRatLang y ↔
      ∃ c : Word, c.length ≤ q_field.eval y.length ∧ V_field (pair y c))
    (v31 : M.Program) (t31 : ℕ → ℕ) (ht31 : PolyTime t31)
    (hV31_dec : Decides M v31 (fun z => match unpair z with
      | some (x, w) => Theorem31Verifier V_field q_field x w
      | none => False) t31) :
    InCoNP M integerFiniteDepthLang := by
  let V' : Lang := fun z => match unpair z with
    | some (x, w) => Theorem31Verifier V_field q_field x w
    | none => False
  refine ⟨V', v31, t31, q31Total q_field, ht31, hV31_dec, fun x => ?_⟩
  rw [theorem31_certificate_reduction x]
  cases hx : decodePackedRows x with
  | none =>
    constructor
    · intro _
      refine ⟨[], Nat.zero_le _, ?_⟩
      simp [V', unpair_pair, Theorem31Verifier, hx]
    · intro _; trivial
  | some X =>
    rcases X with ⟨n, r, P⟩
    constructor
    · rintro ⟨s, v, Q, hs, hok, hQ_ht, hwgen_len, hQ_len, hdepQ, hcoQ⟩
      obtain ⟨w_cert, hwcert_len, hVf⟩ := (hField_spec _).mp hcoQ
      refine ⟨pair (encodeZEdgeSigma ⟨s, v⟩) w_cert, ?_, ?_⟩
      · have hcert_le : w_cert.length ≤ (q_field.comp p31Numbered).eval x.length := by
          rw [Polynomial.eval_comp]
          exact hwcert_len.trans (monotone_eval_nat q_field hQ_len)
        simp only [length_pair, q31Total, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_C]
        omega
      · simp only [V', unpair_pair, Theorem31Verifier, hx]
        exact ⟨encodeZEdgeSigma ⟨s, v⟩, w_cert, s, v, Q, rfl,
          decodeZEdgeSigma_encodeZEdgeSigma v, hs, hok, hQ_ht, hdepQ, hwcert_len, hVf⟩
    · rintro ⟨w, _, hw⟩
      simp only [V', unpair_pair, Theorem31Verifier, hx] at hw
      obtain ⟨w_gen, w_cert, s, v, Q, _, hdec_gen, hs, hok, hQ_ht, hdepQ, hwcert_len, hVf⟩ := hw
      have hx_eq : x = encodePackedRows ⟨n, r, P⟩ := (decodePackedRows_eq_some_iff x ⟨n, r, P⟩).mp hx
      have hfits_enc : ∀ i, SLC.IntegerHull.Box.Fits
          (SLC.IntegerHull.Box.edgeBits n (encodePackedRows ⟨n, r, P⟩).length
            (encodePackedRows ⟨n, r, P⟩).length) (v i) := by
        simpa [hx_eq] using fun i => (hok i).2
      have hlen_v := length_encodeZEdgeSigma_le_q31 P v hs hfits_enc
      have hQ_ht_enc : SLC.IntegerHull.Box.Height Q
          (2 ^ SLC.IntegerHull.matrixExponent n (encodePackedRows ⟨n, r, P⟩).length
            (encodePackedRows ⟨n, r, P⟩).length) := by
        simpa [hx_eq] using hQ_ht
      have hlenQ := length_numbered_le_p31 P hs Q hQ_ht_enc
      rw [← hx_eq] at hlen_v hlenQ
      have hcoQ : co fieldFiniteDepthRatLang (encodePackedRows ⟨n + s, 3 * s + r + 2, Q⟩) :=
        (hField_spec _).mpr ⟨w_cert, hwcert_len, hVf⟩
      exact ⟨s, v, Q, hs, hok, hQ_ht, hlen_v, hlenQ, hdepQ, hcoQ⟩

/-- Alternative `InCoNP` transfer via `inNP_of_reducible`: if a `CostModel` `M`
computes the `numbered` matrix map `numMap : pair x w_gen ↦ encodePackedRows Q` in
polynomial time, then `InCoNP M fieldFiniteDepthRatLang` immediately places the
paired generator language `L_pair z := co fieldFiniteDepthRatLang (numMap z)` in `NP`. -/
theorem theorem31_pair_inNP_of_fieldCoNP (M : CostModel)
    (hField : InCoNP M fieldFiniteDepthRatLang)
    (numMap : Word → Word) (p_num : M.Program) (t_num : ℕ → ℕ)
    (ht_num : PolyTime t_num) (hcomp_num : Computes M p_num numMap t_num) :
    InNP M (fun z => co fieldFiniteDepthRatLang (numMap z)) := by
  exact inNP_of_reducible M
    ⟨numMap, p_num, t_num, ht_num, hcomp_num, fun _ => Iff.rfl⟩ hField

/-! ### `CoNPHard` and `CoNPComplete` for Proposition 21, Theorem 27 & Theorem 31 -/

/-- **Proposition 21 & Theorem 27 (depth) `coNP`-hardness** on raw `Word` languages. -/
theorem prop21_theorem27_depth_coNPHard (M : CostModel)
    (encSS : SSInstance → Word) (hinjSS : Function.Injective encSS)
    (hNP : NPHard M (SubsetSumLang encSS))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance, g (encSS I) = encLoopPacked (depthLoop I))
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encSS I) →
      g x = encLoopPacked trivialC1Loop) :
    CoNPHard M fieldFiniteDepthRatLang ∧
    CoNPHard M fieldFiniteDepthRealLang ∧
    CoNPHard M ratCoverLang ∧
    CoNPHard M realCoverLang ∧
    CoNPHard M ratDTILang ∧
    CoNPHard M realDTILang := by
  have h21 := theorem21_29_coNPHard M encSS encLoopPacked hinjSS encLoopPacked_injective
    hNP g p t ht hcomp hg_valid hg_bad
  rw [← fieldFiniteDepthRatLang_eq_loop, ← fieldFiniteDepthRealLang_eq_loop,
    ← ratCoverLang_eq_loop, ← realCoverLang_eq_loop,
    ← ratDTILang_eq_loop, ← realDTILang_eq_loop] at h21
  exact h21

private theorem trivialC1_finiteTime (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    SLC.Saturated.FiniteTime
      (fun (i : Fin 1) (j : Fin 0) => (trivialC1Loop.data.A i j : K))
      (fun (i : Fin 1) (j : Fin 0) => (trivialC1Loop.data.B i j : K))
      (fun (i : Fin 1) => (trivialC1Loop.data.rhs i : K)) := by
  refine ⟨0, fun z t ⟨x, _, hx⟩ => ?_⟩
  cases t with
  | zero => exact le_rfl
  | succ t' =>
    have h0 := hx 0 (Nat.zero_lt_succ t')
    have h_over : SLC.Separations.Over K trivialC1Loop.data (x 0) (x 1) := h0
    exact False.elim (trivialC1_no_over K (x 0) (x 1) h_over)

/-- **Theorem 27 (time) `coNP`-hardness** on raw `Word` languages (`fieldFiniteTimeRatLang`
and `fieldFiniteTimeRealLang`). -/
theorem theorem27_time_coNPHard (M : CostModel)
    (encSS : SSInstance → Word) (hinjSS : Function.Injective encSS)
    (hNP : NPHard M (SubsetSumLang encSS))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance, g (encSS I) = encLoopPacked I.toLoop)
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encSS I) →
      g x = encLoopPacked trivialC1Loop) :
    CoNPHard M fieldFiniteTimeRatLang ∧ CoNPHard M fieldFiniteTimeRealLang := by
  have hcoSS : CoNPHard M (co (SubsetSumLang encSS)) :=
    (coNPHard_co_iff_npHard M).mpr hNP
  have hiff_rat : ∀ I : SSInstance,
      SLC.Saturated.FiniteTime (ratA I.toLoop.data) (ratB I.toLoop.data) (ratC I.toLoop.data) ↔
        ¬ I.Yes := by
    intro I
    have hrel : SLC.Saturated.relation (ratA I.toLoop.data) (ratB I.toLoop.data) (ratC I.toLoop.data) =
        SLC.SubsetRows.Relation (K := ℚ) I.data := by
      rw [SLC.IntegerHull.relation_eq_over]
      exact SLC.SubsetRows.asRows_over ℚ I.data
    have htime : SLC.Saturated.FiniteTime (ratA I.toLoop.data) (ratB I.toLoop.data) (ratC I.toLoop.data) ↔
        SLC.SubsetRows.Depth.Time ℚ I.data := by
      dsimp only [SLC.Saturated.FiniteTime, SLC.SubsetRows.Depth.Time]
      rw [hrel]
      rfl
    exact htime.trans ((SLC.SubsetRows.Depth.theorem29_reduction I.data).2.2.2.1.trans
      (not_congr I.yes_iff))
  have hrat_eq : fieldFiniteTimeRatLang =
      fun w => ∃ L : SLC.Separations.Loop, w = encLoopPacked L ∧
        SLC.Saturated.FiniteTime (ratA L.data) (ratB L.data) (ratC L.data) := by
    funext w
    exact propext (packedRows_exists_loop_iff w (fun L =>
      SLC.Saturated.FiniteTime (ratA L.data) (ratB L.data) (ratC L.data)))
  have hrat_hard : CoNPHard M fieldFiniteTimeRatLang := by
    rw [hrat_eq]
    exact CoNPHard.of_reducible M hcoSS
      (polyReducible_co_of_loopCompiler M encSS encLoopPacked hinjSS encLoopPacked_injective
        (fun I => I.toLoop) hiff_rat (trivialC1_finiteTime ℚ) g p t ht hcomp hg_valid hg_bad)
  have hreal_hard : CoNPHard M fieldFiniteTimeRealLang := by
    simpa only [fieldFiniteTimeRatLang_eq_real] using hrat_hard
  exact ⟨hrat_hard, hreal_hard⟩

/-- **Theorem 31 `coNP`-hardness** on raw `Word` languages (`integerFiniteDepthLang`). -/
theorem theorem31_coNPHard (M : CostModel)
    (encSS : SSInstance → Word) (hinjSS : Function.Injective encSS)
    (hNP : NPHard M (SubsetSumLang encSS))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance,
      g (encSS I) = encLoopPacked (SLC.Separations.Promise.out I.toLoop))
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encSS I) →
      g x = encLoopPacked trivialC1Loop) :
    CoNPHard M integerFiniteDepthLang := by
  have h41 := corollary41_promise_coNPHard M encSS encLoopPacked hinjSS encLoopPacked_injective
    hNP g p t ht hcomp hg_valid hg_bad
  rw [← integerFiniteDepthLang_eq_loop] at h41
  exact h41.2.2.2

/-- **Proposition 21 & Theorem 27 (depth) `coNP`-completeness** on raw `Word` languages. -/
theorem prop21_theorem27_depth_coNPComplete (M : CostModel)
    (hMem : InCoNP M fieldFiniteDepthRatLang)
    (hHard : CoNPHard M fieldFiniteDepthRatLang) :
    CoNPComplete M fieldFiniteDepthRatLang ∧
    CoNPComplete M fieldFiniteDepthRealLang ∧
    CoNPComplete M ratCoverLang ∧
    CoNPComplete M realCoverLang ∧
    CoNPComplete M ratDTILang ∧
    CoNPComplete M realDTILang := by
  have hC : CoNPComplete M fieldFiniteDepthRatLang := ⟨hMem, hHard⟩
  have hRatCover : CoNPComplete M ratCoverLang := by
    simpa only [prop21_domain_equiv.2.2.1] using hC
  have hRatDTI : CoNPComplete M ratDTILang := by
    simpa only [prop21_domain_equiv.2.2.2] using hC
  refine ⟨hC, ?_, hRatCover, ?_, hRatDTI, ?_⟩
  · simpa only [fieldFiniteDepthRatLang_eq_real] using hC
  · simpa only [prop21_domain_equiv.1] using hRatCover
  · simpa only [prop21_domain_equiv.2.1] using hRatDTI

/-- **Theorem 27 (time) `coNP`-completeness** on raw `Word` languages. -/
theorem theorem27_time_coNPComplete (M : CostModel)
    (hMem : InCoNP M fieldFiniteTimeRatLang)
    (hHard : CoNPHard M fieldFiniteTimeRatLang) :
    CoNPComplete M fieldFiniteTimeRatLang ∧ CoNPComplete M fieldFiniteTimeRealLang := by
  have hC : CoNPComplete M fieldFiniteTimeRatLang := ⟨hMem, hHard⟩
  exact ⟨hC, by simpa only [fieldFiniteTimeRatLang_eq_real] using hC⟩

/-- **Theorem 31 `coNP`-completeness** on raw `Word` languages. -/
theorem theorem31_coNPComplete (M : CostModel)
    (V_field : Lang) (q_field : Polynomial ℕ)
    (hField_spec : ∀ y : Word, co fieldFiniteDepthRatLang y ↔
      ∃ c : Word, c.length ≤ q_field.eval y.length ∧ V_field (pair y c))
    (v31 : M.Program) (t31 : ℕ → ℕ) (ht31 : PolyTime t31)
    (hV31_dec : Decides M v31 (fun z => match unpair z with
      | some (x, w) => Theorem31Verifier V_field q_field x w
      | none => False) t31)
    (hHard : CoNPHard M integerFiniteDepthLang) :
    CoNPComplete M integerFiniteDepthLang :=
  ⟨theorem31_inCoNP M V_field q_field hField_spec v31 t31 ht31 hV31_dec, hHard⟩

/-- Polynomial bit-length bound for the compiled `depthLoop I` in Proposition 21 / Theorem 27. -/
theorem length_encLoopPacked_depthLoop_le (I : SSInstance) (b : ℕ)
    (ha : ∀ i < I.data.n, I.data.a i < 2 ^ b) (ht : I.data.target < 2 ^ b) :
    (encLoopPacked (depthLoop I)).length ≤
      packedRowsSizePoly.eval (max (SLC.SubsetRows.dimension I.n)
        (Fintype.card (Option (SLC.SubsetRows.Row I.n))) + (6 * I.n + b + 4)) := by
  refine length_encodePackedRows_le_poly (depthLoop I).data
    (le_max_left _ _) (le_max_right _ _) ?_ ?_ ?_
  · intro i j
    simpa [depthLoop, SLC.SubsetRows.FiniteInstance.data, SLC.SubsetRows.finite] using
      (SLC.SubsetRows.Depth.output_bits I.data b ha ht _).2 j |>.1
  · intro i j
    simpa [depthLoop, SLC.SubsetRows.FiniteInstance.data, SLC.SubsetRows.finite] using
      (SLC.SubsetRows.Depth.output_bits I.data b ha ht _).2 j |>.2
  · intro i
    have h1 := (SLC.SubsetRows.Depth.output_bits I.data b ha ht
      ((Fintype.equivFin (Option (SLC.SubsetRows.Row I.n))).symm i)).1
    have hpow : 1 < 2 ^ (6 * I.n + b + 4) := Nat.one_lt_two_pow (by omega)
    simpa [depthLoop] using lt_of_le_of_lt h1 hpow

/-! ## 3. Lemma 34 (`PencilBasis`) Polynomial Bit-Size Bounds & Theorem 32 (`PSPACE`) -/

/-- Canonical serializer for rationals (`(num, den)`). -/
def encodeRat (q : ℚ) : Word :=
  pair (encodeInt q.num) (encodeNat q.den)

/-- Total decoder for `encodeRat`. -/
def decodeRat (w : Word) : Option ℚ :=
  match unpair w with
  | some (wn, wd) =>
    match decodeInt wn, decodeNat wd with
    | some n, some d =>
      if h : 0 < d ∧ Nat.Coprime n.natAbs d then
        some (Rat.mk' n d (Nat.ne_of_gt h.1) h.2)
      else none
    | _, _ => none
  | none => none

@[simp] theorem decodeRat_encodeRat (q : ℚ) : decodeRat (encodeRat q) = some q := by
  unfold decodeRat encodeRat
  simp only [unpair_pair, decodeInt_encodeInt, decodeNat_encodeNat]
  have hcond : 0 < q.den ∧ Nat.Coprime q.num.natAbs q.den := ⟨q.den_pos, q.reduced⟩
  rw [dif_pos hcond]

theorem rat_parts_le_of_eq_div {q : ℚ} {z d : ℤ} (hd : d ≠ 0) (hq : q = (z : ℚ) / (d : ℚ)) :
    q.num.natAbs ≤ z.natAbs ∧ q.den ≤ d.natAbs := by
  have hd_q : (d : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hd
  have hden_q : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have heq_q : (q.num : ℚ) * (d : ℚ) = (z : ℚ) * (q.den : ℚ) := by
    have h1 : (q.num : ℚ) / (q.den : ℚ) = (z : ℚ) / (d : ℚ) := (Rat.num_div_den q).trans hq
    field_simp [hd_q, hden_q] at h1 ⊢
    exact h1
  have heq_z : q.num * d = z * (q.den : ℤ) := by exact_mod_cast heq_q
  have heq_nat : q.num.natAbs * d.natAbs = z.natAbs * q.den := by
    have := congrArg Int.natAbs heq_z
    simpa [Int.natAbs_mul] using this
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have hdvd_den : q.den ∣ d.natAbs :=
    hcop.symm.dvd_of_dvd_mul_left ⟨z.natAbs, by nlinarith⟩
  have hdvd_num : q.num.natAbs ∣ z.natAbs :=
    hcop.dvd_of_dvd_mul_right ⟨d.natAbs, by nlinarith⟩
  have hden_le : q.den ≤ d.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdvd_den
  have hnum_le : q.num.natAbs ≤ z.natAbs := by
    by_cases hz : z = 0
    · subst hz
      simp only [Int.cast_zero, zero_div] at hq
      simp [hq]
    · exact Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hdvd_num
  exact ⟨hnum_le, hden_le⟩

theorem length_encodeRat_le_of_le {q : ℚ} {z d : ℤ} {W : ℕ}
    (hd : d ≠ 0) (hq : q = (z : ℚ) / (d : ℚ))
    (hzW : z.natAbs ≤ 2 ^ W) (hdW : d.natAbs ≤ 2 ^ W) :
    (encodeRat q).length ≤ 3 * W + 7 := by
  obtain ⟨hnum, hden⟩ := rat_parts_le_of_eq_div hd hq
  have hn := length_encodeInt_le_of_le (hnum.trans hzW)
  have hd' := length_encodeNat_le_of_le (hden.trans hdW)
  unfold encodeRat
  simp only [length_pair]
  omega

/-- Serialize an integer polynomial truncated at degree `deg`. -/
def encodeIntPoly (deg : ℕ) (p : Polynomial ℤ) : Word :=
  encodeList encodeInt (List.ofFn fun k : Fin (deg + 1) => p.coeff k.val)

/-- Decode an integer polynomial truncated at degree `deg`. -/
noncomputable def decodeIntPoly (deg : ℕ) (w : Word) : Option (Polynomial ℤ) :=
  match decodeList decodeInt w with
  | some cs =>
    if hlen : cs.length = deg + 1 then
      some (∑ k : Fin (deg + 1), Polynomial.C (cs[k.val]'(by omega)) * Polynomial.X ^ k.val)
    else none
  | none => none

/-- Serialize an `a × b` integer polynomial matrix with entry degree bound `deg`. -/
def encodeIntPolyMatrix {a b : ℕ} (deg : ℕ) (M : Matrix (Fin a) (Fin b) (Polynomial ℤ)) : Word :=
  encodeList (fun i : Fin a => encodeList (encodeIntPoly deg) (List.ofFn (M i))) (List.finRange a)

/-- Serialize a rational polynomial truncated at degree `deg`. -/
def encodeRatPoly (deg : ℕ) (p : Polynomial ℚ) : Word :=
  encodeList encodeRat (List.ofFn fun k : Fin (deg + 1) => p.coeff k.val)

/-- Serialize an `a × b` rational polynomial matrix with entry degree bound `deg`. -/
def encodeRatPolyMatrix {a b : ℕ} (deg : ℕ) (M : Matrix (Fin a) (Fin b) (Polynomial ℚ)) : Word :=
  encodeList (fun i : Fin a => encodeList (encodeRatPoly deg) (List.ofFn (M i))) (List.finRange a)

theorem length_encodeIntPoly_le {deg W : ℕ} (p : Polynomial ℤ)
    (hc : ∀ k, (p.coeff k).natAbs ≤ 2 ^ W) :
    (encodeIntPoly deg p).length ≤ (deg + 1) * (2 * W + 6) := by
  have hmem : ∀ x ∈ List.ofFn (fun k : Fin (deg + 1) => p.coeff k.val), (encodeInt x).length ≤ W + 2 := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨k, rfl⟩ := hx
    exact length_encodeInt_le_of_le (hc k.val)
  unfold encodeIntPoly
  refine (length_encodeList_le hmem).trans_eq ?_
  simp only [List.length_ofFn]
  ring

theorem length_encodeIntPolyMatrix_le {a b deg W : ℕ}
    (M : Matrix (Fin a) (Fin b) (Polynomial ℤ))
    (hc : ∀ i j k, ((M i j).coeff k).natAbs ≤ 2 ^ W) :
    (encodeIntPolyMatrix deg M).length ≤
      a * (2 * (b * (2 * ((deg + 1) * (2 * W + 6)) + 2)) + 2) := by
  have hrow : ∀ i ∈ List.finRange a,
      (encodeList (encodeIntPoly deg) (List.ofFn (M i))).length ≤
        b * (2 * ((deg + 1) * (2 * W + 6)) + 2) := by
    intro i _
    have hent : ∀ p ∈ List.ofFn (M i), (encodeIntPoly deg p).length ≤ (deg + 1) * (2 * W + 6) := by
      intro p hp
      rw [List.mem_ofFn] at hp
      obtain ⟨j, rfl⟩ := hp
      exact length_encodeIntPoly_le (M i j) (hc i j)
    simpa [List.length_ofFn] using length_encodeList_le hent
  simpa [encodeIntPolyMatrix, List.length_finRange] using length_encodeList_le hrow

theorem length_encodeRatPolyMatrix_le {a b deg W : ℕ}
    (M : Matrix (Fin a) (Fin b) (Polynomial ℚ))
    (hRow : SLC.IntegerLift.RowHeight M (2 ^ W)) :
    (encodeRatPolyMatrix deg M).length ≤
      a * (2 * (b * (2 * ((deg + 1) * (2 * (3 * W + 7) + 2)) + 2)) + 2) := by
  have hrow : ∀ i ∈ List.finRange a,
      (encodeList (encodeRatPoly deg) (List.ofFn (M i))).length ≤
        b * (2 * ((deg + 1) * (2 * (3 * W + 7) + 2)) + 2) := by
    intro i _
    obtain ⟨d, hd0, hdW, hrow_i⟩ := hRow i
    have hent : ∀ p ∈ List.ofFn (M i),
        (encodeRatPoly deg p).length ≤ (deg + 1) * (2 * (3 * W + 7) + 2) := by
      intro p hp
      rw [List.mem_ofFn] at hp
      obtain ⟨j, rfl⟩ := hp
      have hcoeff : ∀ q ∈ List.ofFn (fun k : Fin (deg + 1) => (M i j).coeff k.val),
          (encodeRat q).length ≤ 3 * W + 7 := by
        intro q hq
        rw [List.mem_ofFn] at hq
        obtain ⟨k, rfl⟩ := hq
        obtain ⟨z, hzW, hzk⟩ := hrow_i j k.val
        exact length_encodeRat_le_of_le hd0 hzk hzW hdW
      simpa [encodeRatPoly, List.length_ofFn] using length_encodeList_le hcoeff
    simpa [List.length_ofFn] using length_encodeList_le hent
  simpa [encodeRatPolyMatrix, List.length_finRange] using length_encodeList_le hrow

/-- Explicit polynomial `lemma34TotalPoly : Polynomial ℕ` bounding the combined
serialized bit-lengths of `E`, `U`, `V`, and `m` in `(n + s + L)` for Lemma 34. -/
noncomputable def lemma34MultWidthPoly : Polynomial ℕ :=
  (Polynomial.X + (Polynomial.X + Polynomial.C 1) * Polynomial.X + (Polynomial.X + Polynomial.C 1) +
    Polynomial.C 3) * (Polynomial.X + (Polynomial.X + Polynomial.C 1) * Polynomial.X + Polynomial.C 1)

noncomputable def lemma34RowWidthPoly : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + lemma34MultWidthPoly + Polynomial.C 2

noncomputable def lemma34RevWidthPoly : Polynomial ℕ :=
  (Polynomial.C 3 * Polynomial.X + lemma34RowWidthPoly + Polynomial.C 3) *
    (Polynomial.C 3 * Polynomial.X + Polynomial.C 1)

noncomputable def lemma34ModWidthPoly : Polynomial ℕ :=
  (Polynomial.X + (lemma34RowWidthPoly + Polynomial.C 1)) * Polynomial.X + Polynomial.C 1

noncomputable def lemma34TotalPoly : Polynomial ℕ :=
  Polynomial.X * (Polynomial.C 2 * (Polynomial.X *
    (Polynomial.C 2 * (Polynomial.C 2 * (Polynomial.C 2 * lemma34RowWidthPoly + Polynomial.C 6)) +
      Polynomial.C 2)) + Polynomial.C 2) +
  Polynomial.X * (Polynomial.C 2 * (Polynomial.X *
    (Polynomial.C 2 * ((Polynomial.X + Polynomial.C 1) *
      (Polynomial.C 2 * lemma34MultWidthPoly + Polynomial.C 6)) + Polynomial.C 2)) + Polynomial.C 2) +
  Polynomial.X * (Polynomial.C 2 * (Polynomial.X *
    (Polynomial.C 2 * (Polynomial.C 2 * (Polynomial.C 2 *
      (Polynomial.C 3 * lemma34RevWidthPoly + Polynomial.C 7) + Polynomial.C 2)) +
      Polynomial.C 2)) + Polynomial.C 2) +
  lemma34ModWidthPoly

theorem widths_le_polys (n s L : ℕ) :
    SLC.PencilBasis.multWidth n L ≤ lemma34MultWidthPoly.eval (n + s + L) ∧
    SLC.PencilBasis.rowWidth n L ≤ lemma34RowWidthPoly.eval (n + s + L) ∧
    SLC.IntegerLift.reverseWidth n L ≤ lemma34RevWidthPoly.eval (n + s + L) ∧
    SLC.IntegerLift.modulusWidth n L ≤ lemma34ModWidthPoly.eval (n + s + L) := by
  have hn : n ≤ n + s + L := by omega
  have hL : L ≤ n + s + L := by omega
  have hm : SLC.PencilBasis.multWidth n L ≤ lemma34MultWidthPoly.eval (n + s + L) := by
    unfold SLC.PencilBasis.multWidth lemma34MultWidthPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h1 : (n + 1) * n ≤ (n + s + L + 1) * (n + s + L) :=
      Nat.mul_le_mul (by omega) hn
    exact Nat.mul_le_mul (by omega) (by omega)
  have hr : SLC.PencilBasis.rowWidth n L ≤ lemma34RowWidthPoly.eval (n + s + L) := by
    unfold SLC.PencilBasis.rowWidth lemma34RowWidthPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hrev : SLC.IntegerLift.reverseWidth n L ≤ lemma34RevWidthPoly.eval (n + s + L) := by
    unfold SLC.IntegerLift.reverseWidth lemma34RevWidthPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hmod : SLC.IntegerLift.modulusWidth n L ≤ lemma34ModWidthPoly.eval (n + s + L) := by
    unfold SLC.IntegerLift.modulusWidth lemma34ModWidthPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) hn) 1
  exact ⟨hm, hr, hrev, hmod⟩

/-- **Lemma 34 (`PolyBounded` Bit-Size & Fixed-Dimension Affine Bound)**:
For any integral `s × n` pencil `pencil A B` with entries `≤ H ≤ 2^L` and `s ≤ 2^L`,
the row basis `E` (`deg ≤ 1`), multiplier `U` (`deg ≤ n`), reverse factor `V` (`deg ≤ 1`),
and minor modulus `m` from `basis_and_modulus_bits` have serialized binary representations
bounded simultaneously by `lemma34TotalPoly.eval (n + s + L)`, and for fixed `n` the
modulus `m`, basis `E`, and each row/entry of `U` and `V` have bit-widths affine in `L`. -/
theorem lemma34_polyBounded_bits {s n H L : ℕ} {A B : Matrix (Fin s) (Fin n) ℤ}
    (h : SLC.PencilBasis.Bounded A B H) (hs : s ≤ 2 ^ L) (hh : H ≤ 2 ^ L) :
    ∃ (r : ℕ) (E : Matrix (Fin r) (Fin n) (Polynomial ℤ))
      (U : Matrix (Fin r) (Fin s) (Polynomial ℤ))
      (V : Matrix (Fin s) (Fin r) (Polynomial ℚ))
      (I : Fin r → Fin n),
      r ≤ s ∧ r ≤ n ∧
      SLC.PencilBasis.genericRank (SLC.PencilBasis.pencil A B) = r ∧
      E = U * SLC.PencilBasis.pencil A B ∧
      SLC.IntegerLift.rational (SLC.PencilBasis.pencil A B) =
        V * SLC.IntegerLift.rational E ∧
      SLC.IntegerLift.rational U * V = 1 ∧
      LinearIndependent SLC.PencilBasis.Qz (SLC.PencilBasis.generic E).row ∧
      (∀ i j, (E i j).natDegree ≤ 1) ∧
      (∀ i j, (U i j).natDegree ≤ n) ∧
      (∀ i j, (V i j).natDegree ≤ 1) ∧
      (E.submatrix id I).det ≠ 0 ∧
      SLC.IntegerLift.Correct A B (SLC.IntegerLift.P₀ U V) (SLC.IntegerLift.modulus E I) ∧
      (encodeIntPolyMatrix 1 E).length + (encodeIntPolyMatrix n U).length +
        (encodeRatPolyMatrix 1 V).length +
        (encodeNat (SLC.IntegerLift.modulus E I)).length ≤
          lemma34TotalPoly.eval (n + s + L) ∧
      ((encodeNat (SLC.IntegerLift.modulus E I)).length ≤
        ((n + (n + 1) * n + 3) * n) * L + SLC.IntegerLift.modulusWidth n 0 ∧
       (encodeIntPolyMatrix 1 E).length ≤
        n * (2 * (n * (2 * (2 * (2 * ((n + (n + 1) * n + 3) * L +
          ((n + (n + 1) * n + 4) * (n + (n + 1) * n + 1) + 2)) + 6)) + 2)) + 2) ∧
       (∀ i j, (encodeIntPoly n (U i j)).length ≤
        (n + 1) * (2 * ((n + (n + 1) * n + 1) * L +
          (n + (n + 1) * n + 4) * (n + (n + 1) * n + 1)) + 6)) ∧
       (∀ i j, (encodeRatPoly 1 (V i j)).length ≤
        2 * (2 * (3 * (((n + (n + 1) * n + 3) * (n * 3 + 1)) * L +
          SLC.IntegerLift.reverseWidth n 0) + 7) + 2))) := by
  obtain ⟨r, E, U, V, hrank, hE, hM, hUV, hind, dE, dU, dV, hU, hE_coeff, hRowV, ⟨I, hI⟩, hmod⟩ :=
    SLC.IntegerLift.basis_and_modulus_bits h hs hh
  obtain ⟨hmod_bits, hcorr⟩ := hmod I hI
  have hrs : r ≤ s := by
    rw [← hrank, SLC.PencilBasis.genericRank]
    simpa using (SLC.PencilBasis.generic (SLC.IntegerLift.pencil A B)).rank_le_card_height
  have hrn : r ≤ n := by
    rw [← hrank, SLC.PencilBasis.genericRank]
    simpa using (SLC.PencilBasis.generic (SLC.IntegerLift.pencil A B)).rank_le_card_width
  have hE_len := length_encodeIntPolyMatrix_le (deg := 1) E hE_coeff
  have hU_len := length_encodeIntPolyMatrix_le (deg := n) U hU
  have hV_len := length_encodeRatPolyMatrix_le (deg := 1) V hRowV
  have hm_len : (encodeNat (SLC.IntegerLift.modulus E I)).length ≤
      SLC.IntegerLift.modulusWidth n L := by
    rw [length_encodeNat]
    exact hmod_bits
  obtain ⟨hmW, hrW, hrevW, hmodW⟩ := widths_le_polys n s L
  have hn_le : n ≤ n + s + L := by omega
  have hs_le : s ≤ n + s + L := by omega
  have hr_le : r ≤ n + s + L := hrs.trans hs_le
  have hE_poly : (encodeIntPolyMatrix 1 E).length ≤
      (n + s + L) * (2 * ((n + s + L) *
        (2 * (2 * (2 * lemma34RowWidthPoly.eval (n + s + L) + 6)) + 2)) + 2) := by
    refine hE_len.trans ?_
    exact Nat.mul_le_mul hr_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul hn_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hrW) 6))) 2))) 2)
  have hU_poly : (encodeIntPolyMatrix n U).length ≤
      (n + s + L) * (2 * ((n + s + L) *
        (2 * ((n + s + L + 1) * (2 * lemma34MultWidthPoly.eval (n + s + L) + 6)) + 2)) + 2) := by
    refine hU_len.trans ?_
    exact Nat.mul_le_mul hr_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul hs_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul (Nat.add_le_add_right hn_le 1)
          (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hmW) 6))) 2))) 2)
  have hV_poly : (encodeRatPolyMatrix 1 V).length ≤
      (n + s + L) * (2 * ((n + s + L) *
        (2 * (2 * (2 * (3 * lemma34RevWidthPoly.eval (n + s + L) + 7) + 2)) + 2)) + 2) := by
    refine hV_len.trans ?_
    exact Nat.mul_le_mul hs_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul hr_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left 2
          (Nat.add_le_add_right (Nat.mul_le_mul_left 3 hrevW) 7)) 2))) 2))) 2)
  have htotal : (encodeIntPolyMatrix 1 E).length + (encodeIntPolyMatrix n U).length +
      (encodeRatPolyMatrix 1 V).length + (encodeNat (SLC.IntegerLift.modulus E I)).length ≤
        lemma34TotalPoly.eval (n + s + L) := by
    have hm_poly : (encodeNat (SLC.IntegerLift.modulus E I)).length ≤ lemma34ModWidthPoly.eval (n + s + L) :=
      hm_len.trans hmodW
    simp only [lemma34TotalPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X] at *
    omega
  obtain ⟨hrev_aff, hmod_aff⟩ := SLC.IntegerLift.widths_affine n L
  obtain ⟨hmult_aff, hrow_aff⟩ := SLC.PencilBasis.width_affine n L
  refine ⟨r, E, U, V, I, hrs, hrn, hrank, hE, hM, hUV, hind, dE, dU, dV, hI, hcorr, htotal,
    ?_, ?_, ?_, ?_⟩
  · simpa [hmod_aff] using hm_len
  · refine hE_len.trans ?_
    rw [hrow_aff]
    exact Nat.mul_le_mul hrn (le_rfl)
  · intro i j
    have hUij := length_encodeIntPoly_le (deg := n) (U i j) (hU i j)
    rwa [hmult_aff] at hUij
  · intro i j
    obtain ⟨d, hd0, hdW, hrow_i⟩ := hRowV i
    have hcoeff : ∀ q ∈ List.ofFn (fun k : Fin 2 => (V i j).coeff k.val),
        (encodeRat q).length ≤ 3 * (SLC.IntegerLift.reverseWidth n L) + 7 := by
      intro q hq
      rw [List.mem_ofFn] at hq
      obtain ⟨k, rfl⟩ := hq
      obtain ⟨z, hzW, hzk⟩ := hrow_i j k.val
      exact length_encodeRat_le_of_le hd0 hzk hzW hdW
    have hVij : (encodeRatPoly 1 (V i j)).length ≤
        2 * (2 * (3 * SLC.IntegerLift.reverseWidth n L + 7) + 2) := by
      simpa [encodeRatPoly, List.length_ofFn] using length_encodeList_le hcoeff
    rwa [hrev_aff] at hVij

/-! ### Theorem 32: `PSPACE`-Completeness of Integer Uniform Runtime `T_ℤ < ∞` -/

/-- Raw serialized language for finite integer uniform runtime (`T_ℤ(P) < ∞`). -/
def integerFiniteRuntimeLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧ SLC.IntegerLift.FiniteRuntime P

/-- Restricted language of fixed-dimension, fixed-row-count, bounded, deterministic
loops with finite integer uniform runtime (`T_ℤ(P) < ∞`). -/
def boundedDetFiniteRuntimeLang (d r : ℕ) : Lang :=
  fun w => ∃ P : Rows d r,
    w = encodePackedRows ⟨d, r, P⟩ ∧
    SLC.Isolation.Bounded ℚ P ∧
    SLC.Isolation.Deterministic P ∧
    SLC.IntegerLift.FiniteRuntime P

theorem finiteRuntime_iff_finiteTime {n r : ℕ} (P : Rows n r) :
    SLC.IntegerLift.FiniteRuntime P ↔ SLC.BoundedGraph.FiniteTime P.Step := by
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, fun x k h => (hj k ⟨x, h⟩).le⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, fun m ⟨x, h⟩ => Nat.lt_succ_of_le (hk x m h)⟩

/-- Canonical serializer for `BoundedGraph.Tape.Direction`. -/
def encodeDirection : SLC.BoundedGraph.Tape.Direction → Word
  | .left => [false, false]
  | .right => [false, true]
  | .stay => [true, false]

/-- Total decoder for `encodeDirection`. -/
def decodeDirection : Word → Option SLC.BoundedGraph.Tape.Direction
  | [false, false] => some .left
  | [false, true] => some .right
  | [true, false] => some .stay
  | _ => none

@[simp] theorem decodeDirection_encodeDirection (d : SLC.BoundedGraph.Tape.Direction) :
    decodeDirection (encodeDirection d) = some d := by
  cases d <;> rfl

/-- Canonical serializer for `BoundedGraph.Tape.Action Q b`. -/
def encodeAction {Q b : ℕ} : SLC.BoundedGraph.Tape.Action Q b → Word
  | .accept => [false, false]
  | .reject => [false, true]
  | .move q a dir => true :: pair (encodeNat q.val) (pair (encodeNat a.val) (encodeDirection dir))

/-- Total decoder for `BoundedGraph.Tape.Action Q b`. -/
def decodeAction (Q b : ℕ) : Word → Option (SLC.BoundedGraph.Tape.Action Q b)
  | [false, false] => some .accept
  | [false, true] => some .reject
  | true :: rest =>
    match unpair rest with
    | some (wq, r1) =>
      match decodeNat wq, unpair r1 with
      | some q, some (wa, wdir) =>
        match decodeNat wa, decodeDirection wdir with
        | some a, some dir =>
          if hq : q < Q then
            if ha : a < b then
              some (.move ⟨q, hq⟩ ⟨a, ha⟩ dir)
            else none
          else none
        | _, _ => none
      | _, _ => none
    | none => none
  | _ => none

@[simp] theorem decodeAction_encodeAction {Q b : ℕ} (act : SLC.BoundedGraph.Tape.Action Q b) :
    decodeAction Q b (encodeAction act) = some act := by
  cases act with
  | accept => rfl
  | reject => rfl
  | move q a dir =>
    simp [encodeAction, decodeAction, unpair_pair, decodeNat_encodeNat,
      decodeDirection_encodeDirection, q.isLt, a.isLt]

/-- Canonical serializer for `BoundedGraph.Tape.Machine Q b`. -/
def encodeMachine {Q b : ℕ} (M : SLC.BoundedGraph.Tape.Machine Q b) : Word :=
  encodeList (fun row : List (SLC.BoundedGraph.Tape.Action Q b) => encodeList encodeAction row)
    (List.ofFn fun q : Fin Q => List.ofFn fun a : Fin b => M q a)

/-- Total decoder for `BoundedGraph.Tape.Machine Q b`. -/
def decodeMachine (Q b : ℕ) (w : Word) : Option (SLC.BoundedGraph.Tape.Machine Q b) :=
  match decodeList (decodeList (decodeAction Q b)) w with
  | some rows =>
    if hlen : rows.length = Q then
      if hrows : ∀ q : Fin Q, (rows[q.val]'(by omega)).length = b then
        some (fun q a => (rows[q.val]'(by omega))[a.val]'(by have := hrows q; omega))
      else none
    else none
  | none => none

@[simp] theorem decodeMachine_encodeMachine {Q b : ℕ} (M : SLC.BoundedGraph.Tape.Machine Q b) :
    decodeMachine Q b (encodeMachine M) = some M := by
  unfold decodeMachine encodeMachine
  have hdec1 : ∀ row : List (SLC.BoundedGraph.Tape.Action Q b),
      decodeList (decodeAction Q b) (encodeList encodeAction row) = some row :=
    decodeList_encodeList (decodeAction_encodeAction (Q := Q) (b := b))
  rw [decodeList_encodeList hdec1]
  dsimp only
  have hlen : (List.ofFn fun q : Fin Q => List.ofFn fun a : Fin b => M q a).length = Q :=
    List.length_ofFn
  have hrows : ∀ q : Fin Q,
      ((List.ofFn fun q : Fin Q => List.ofFn fun a : Fin b => M q a)[q.val]'(by rw [hlen]; exact q.isLt)).length = b := by
    intro q; simp
  rw [dif_pos hlen, dif_pos hrows]
  congr 1
  funext q a
  simp

/-- Canonical serializer for `BoundedGraph.Tape.Config Q b s`. -/
def encodeConfig {Q b s : ℕ} (c : SLC.BoundedGraph.Tape.Config Q b s) : Word :=
  pair (encodeNat c.1.1.val)
    (pair (encodeNat c.1.2.1.val)
      (pair (encodeNat c.1.2.2.1.val)
        (pair (encodeNat c.1.2.2.2.val)
          (pair (encodeNat c.2.1.val) (encodeNat c.2.2.val)))))

/-- Total decoder for `BoundedGraph.Tape.Config Q b s`. -/
def decodeConfig (Q b s : ℕ) (w : Word) : Option (SLC.BoundedGraph.Tape.Config Q b s) :=
  match unpair w with
  | some (wq, r1) =>
    match decodeNat wq, unpair r1 with
    | some q, some (wh, r2) =>
      match decodeNat wh, unpair r2 with
      | some h, some (wl, r3) =>
        match decodeNat wl, unpair r3 with
        | some l, some (wr, r4) =>
          match decodeNat wr, unpair r4 with
          | some r, some (wu, wv) =>
            match decodeNat wu, decodeNat wv with
            | some u, some v =>
              if hcond : q < Q ∧ h < b ∧ l < b ∧ r < b ∧ u < b ^ s ∧ v < b ^ s then
                some ((⟨q, hcond.1⟩, ⟨h, hcond.2.1⟩, ⟨l, hcond.2.2.1⟩, ⟨r, hcond.2.2.2.1⟩),
                  ⟨u, hcond.2.2.2.2.1⟩, ⟨v, hcond.2.2.2.2.2⟩)
              else none
            | _, _ => none
          | _, _ => none
        | _, _ => none
      | _, _ => none
    | _, _ => none
  | none => none

@[simp] theorem decodeConfig_encodeConfig {Q b s : ℕ} (c : SLC.BoundedGraph.Tape.Config Q b s) :
    decodeConfig Q b s (encodeConfig c) = some c := by
  unfold decodeConfig encodeConfig
  simp only [unpair_pair, decodeNat_encodeNat]
  have hcond : c.1.1.val < Q ∧ c.1.2.1.val < b ∧ c.1.2.2.1.val < b ∧
      c.1.2.2.2.val < b ∧ c.2.1.val < b ^ s ∧ c.2.2.val < b ^ s :=
    ⟨c.1.1.isLt, c.1.2.1.isLt, c.1.2.2.1.isLt, c.1.2.2.2.isLt, c.2.1.isLt, c.2.2.isLt⟩
  rw [dif_pos hcond]

/-- Canonical serializer for a bounded-tape TM instance `(s, M, init)` with `s` in unary. -/
def encodeTapeInstance {Q b : ℕ} (X : Σ s : ℕ, SLC.BoundedGraph.Tape.Machine Q b ×
    SLC.BoundedGraph.Tape.Config Q b s) : Word :=
  pair (unary X.1) (pair (encodeMachine X.2.1) (encodeConfig X.2.2))

/-- Total decoder for `encodeTapeInstance`. -/
def decodeTapeInstance (Q b : ℕ) (w : Word) :
    Option (Σ s : ℕ, SLC.BoundedGraph.Tape.Machine Q b × SLC.BoundedGraph.Tape.Config Q b s) :=
  match unpair w with
  | some (ws, rest) =>
    match decodeUnary ws, unpair rest with
    | some s, some (wm, wc) =>
      match decodeMachine Q b wm, decodeConfig Q b s wc with
      | some M, some c => some ⟨s, M, c⟩
      | _, _ => none
    | _, _ => none
  | none => none

@[simp] theorem decodeTapeInstance_encodeTapeInstance {Q b s : ℕ}
    (M : SLC.BoundedGraph.Tape.Machine Q b) (c : SLC.BoundedGraph.Tape.Config Q b s) :
    decodeTapeInstance Q b (encodeTapeInstance ⟨s, M, c⟩) = some ⟨s, M, c⟩ := by
  unfold decodeTapeInstance encodeTapeInstance
  simp only [unpair_pair, decodeUnary_unary, decodeMachine_encodeMachine, decodeConfig_encodeConfig]

theorem le_length_encodeTapeInstance {Q b s : ℕ}
    (M : SLC.BoundedGraph.Tape.Machine Q b) (c : SLC.BoundedGraph.Tape.Config Q b s) :
    s ≤ (encodeTapeInstance ⟨s, M, c⟩).length := by
  unfold encodeTapeInstance
  simp only [length_pair, length_unary]
  omega

theorem decodeDirection_eq_some_iff (w : Word) (d : SLC.BoundedGraph.Tape.Direction) :
    decodeDirection w = some d ↔ w = encodeDirection d := by
  constructor
  · intro h
    cases w with
    | nil => simp [decodeDirection] at h
    | cons b1 r1 =>
      cases r1 with
      | nil => simp [decodeDirection] at h
      | cons b2 r2 =>
        cases r2 with
        | nil =>
          cases b1 <;> cases b2 <;> simp [decodeDirection] at h <;> subst h <;> rfl
        | cons _ _ => simp [decodeDirection] at h
  · rintro rfl
    exact decodeDirection_encodeDirection d

theorem decodeAction_eq_some_iff {Q b : ℕ} (w : Word) (act : SLC.BoundedGraph.Tape.Action Q b) :
    decodeAction Q b w = some act ↔ w = encodeAction act := by
  constructor
  · intro hw
    cases w with
    | nil => simp [decodeAction] at hw
    | cons b0 r0 =>
      cases b0
      · cases r0 with
        | nil => simp [decodeAction] at hw
        | cons b1 r1 =>
          cases r1 with
          | nil =>
            cases b1 <;> simp [decodeAction] at hw <;> subst hw <;> rfl
          | cons _ _ => simp [decodeAction] at hw
      · unfold decodeAction at hw
        cases hu : unpair r0 with
        | none => simp [hu] at hw
        | some p1 =>
          rcases p1 with ⟨wq, r1⟩
          simp only [hu] at hw
          cases hdq : decodeNat wq with
          | none => simp [hdq] at hw
          | some q =>
            cases hu1 : unpair r1 with
            | none => simp [hdq, hu1] at hw
            | some p2 =>
              rcases p2 with ⟨wa, wdir⟩
              simp only [hdq, hu1] at hw
              cases hda : decodeNat wa with
              | none => simp [hda] at hw
              | some a =>
                cases hdd : decodeDirection wdir with
                | none => simp [hda, hdd] at hw
                | some dir =>
                  simp only [hda, hdd] at hw
                  split at hw
                  · rename_i hq
                    split at hw
                    · rename_i ha
                      obtain rfl := Option.some.inj hw
                      rw [pair_of_unpair hu, pair_of_unpair hu1,
                        (decodeNat_eq_some_iff wq q).mp hdq,
                        (decodeNat_eq_some_iff wa a).mp hda,
                        (decodeDirection_eq_some_iff wdir dir).mp hdd]
                      rfl
                    · simp at hw
                  · simp at hw
  · rintro rfl
    exact decodeAction_encodeAction act

theorem decodeMachine_eq_some_iff {Q b : ℕ} (w : Word) (M : SLC.BoundedGraph.Tape.Machine Q b) :
    decodeMachine Q b w = some M ↔ w = encodeMachine M := by
  constructor
  · intro hw
    unfold decodeMachine at hw
    cases hdl : decodeList (decodeList (decodeAction Q b)) w with
    | none => simp [hdl] at hw
    | some rows =>
      simp only [hdl] at hw
      split at hw
      · rename_i hlen
        split at hw
        · rename_i hrows
          obtain rfl := Option.some.inj hw
          have hdec1 : ∀ u (xs : List (SLC.BoundedGraph.Tape.Action Q b)),
              decodeList (decodeAction Q b) u = some xs ↔ u = encodeList encodeAction xs :=
            fun u xs => decodeList_eq_some_iff (decodeAction_eq_some_iff (Q := Q) (b := b)) u xs
          have hw_eq := (decodeList_eq_some_iff hdec1 w rows).mp hdl
          have hrows_eq : List.ofFn (fun q : Fin Q => List.ofFn fun a : Fin b =>
              (rows[q.val]'(by omega))[a.val]'(by have := hrows q; omega)) = rows := by
            apply List.ext_getElem
            · simp [hlen]
            · intro i hi1 hi2
              simp only [List.getElem_ofFn]
              exact list_ofFn_getElem _ (hrows ⟨i, hlen ▸ hi2⟩)
          unfold encodeMachine
          rw [hrows_eq, hw_eq]
        · simp at hw
      · simp at hw
  · rintro rfl
    exact decodeMachine_encodeMachine M

theorem decodeConfig_eq_some_iff {Q b s : ℕ} (w : Word) (c : SLC.BoundedGraph.Tape.Config Q b s) :
    decodeConfig Q b s w = some c ↔ w = encodeConfig c := by
  constructor
  · intro hw
    unfold decodeConfig at hw
    cases hu0 : unpair w with
    | none => simp [hu0] at hw
    | some p0 =>
      rcases p0 with ⟨wq, r1⟩
      simp only [hu0] at hw
      cases hdq : decodeNat wq with
      | none => simp [hdq] at hw
      | some q =>
        cases hu1 : unpair r1 with
        | none => simp [hdq, hu1] at hw
        | some p1 =>
          rcases p1 with ⟨wh, r2⟩
          simp only [hdq, hu1] at hw
          cases hdh : decodeNat wh with
          | none => simp [hdh] at hw
          | some h =>
            cases hu2 : unpair r2 with
            | none => simp [hdh, hu2] at hw
            | some p2 =>
              rcases p2 with ⟨wl, r3⟩
              simp only [hdh, hu2] at hw
              cases hdl : decodeNat wl with
              | none => simp [hdl] at hw
              | some l =>
                cases hu3 : unpair r3 with
                | none => simp [hdl, hu3] at hw
                | some p3 =>
                  rcases p3 with ⟨wr, r4⟩
                  simp only [hdl, hu3] at hw
                  cases hdr : decodeNat wr with
                  | none => simp [hdr] at hw
                  | some r =>
                    cases hu4 : unpair r4 with
                    | none => simp [hdr, hu4] at hw
                    | some p4 =>
                      rcases p4 with ⟨wu, wv⟩
                      simp only [hdr, hu4] at hw
                      cases hdu : decodeNat wu with
                      | none => simp [hdu] at hw
                      | some u =>
                        cases hdv : decodeNat wv with
                        | none => simp [hdu, hdv] at hw
                        | some v =>
                          simp only [hdu, hdv] at hw
                          split at hw
                          · obtain rfl := Option.some.inj hw
                            rw [pair_of_unpair hu0, pair_of_unpair hu1, pair_of_unpair hu2,
                              pair_of_unpair hu3, pair_of_unpair hu4,
                              (decodeNat_eq_some_iff wq q).mp hdq,
                              (decodeNat_eq_some_iff wh h).mp hdh,
                              (decodeNat_eq_some_iff wl l).mp hdl,
                              (decodeNat_eq_some_iff wr r).mp hdr,
                              (decodeNat_eq_some_iff wu u).mp hdu,
                              (decodeNat_eq_some_iff wv v).mp hdv]
                            rfl
                          · simp at hw
  · rintro rfl
    exact decodeConfig_encodeConfig c

theorem decodeTapeInstance_eq_some_iff {Q b : ℕ} (w : Word)
    (X : Σ s : ℕ, SLC.BoundedGraph.Tape.Machine Q b × SLC.BoundedGraph.Tape.Config Q b s) :
    decodeTapeInstance Q b w = some X ↔ w = encodeTapeInstance X := by
  constructor
  · intro hw
    unfold decodeTapeInstance at hw
    cases hu0 : unpair w with
    | none => simp [hu0] at hw
    | some p0 =>
      rcases p0 with ⟨ws, rest⟩
      simp only [hu0] at hw
      cases hds : decodeUnary ws with
      | none => simp [hds] at hw
      | some s =>
        cases hu1 : unpair rest with
        | none => simp [hds, hu1] at hw
        | some p1 =>
          rcases p1 with ⟨wm, wc⟩
          simp only [hds, hu1] at hw
          cases hdm : decodeMachine Q b wm with
          | none => simp [hdm] at hw
          | some M =>
            cases hdc : decodeConfig Q b s wc with
            | none => simp [hdm, hdc] at hw
            | some c =>
              simp only [hdm, hdc, Option.some.injEq] at hw
              obtain rfl := hw
              rw [pair_of_unpair hu0, pair_of_unpair hu1,
                (decodeUnary_eq_some_iff ws s).mp hds,
                (decodeMachine_eq_some_iff wm M).mp hdm,
                (decodeConfig_eq_some_iff wc c).mp hdc]
              rfl
  · rintro rfl
    exact decodeTapeInstance_encodeTapeInstance X.2.1 X.2.2

/-- Language of bounded-tape TM instances `(M, s, init)` that do NOT accept (`¬ Accepts`). -/
def boundedTapeRejectsLang (Q b : ℕ) : Lang :=
  fun w => ∃ (s : ℕ) (M : SLC.BoundedGraph.Tape.Machine Q b)
    (init : SLC.BoundedGraph.Tape.Config Q b s),
    decodeTapeInstance Q b w = some ⟨s, M, init⟩ ∧
    ¬ SLC.BoundedGraph.Reset.Accepts (SLC.BoundedGraph.Tape.Next M)
      (SLC.BoundedGraph.Tape.End M) init

/-- Canonical compiled loop `P` from `BoundedGraph.Tape.reductions` for fixed `(Q, b)`. -/
noncomputable def tapeCompiledLoop {Q b s : ℕ}
    (M : SLC.BoundedGraph.Tape.Machine Q b)
    (init : SLC.BoundedGraph.Tape.Config Q b s) :
    Rows (Fintype.card (SLC.BoundedGraph.Tape.Col Q b))
      (Fintype.card (SLC.BoundedGraph.Tape.Row Q b)) :=
  SLC.BoundedGraph.Tape.rows M init
    (Fintype.equivFin (SLC.BoundedGraph.Tape.Col Q b))
    (Fintype.equivFin (SLC.BoundedGraph.Tape.Row Q b))

/-- Properties of `tapeCompiledLoop M init` and its **linear bit-length bound** in
`(encodeTapeInstance ⟨s, M, init⟩).length` for fixed `(Q, b)`. -/
theorem tapeCompiledLoop_spec {Q b s : ℕ}
    (M : SLC.BoundedGraph.Tape.Machine Q b)
    (init : SLC.BoundedGraph.Tape.Config Q b s) :
    let P := tapeCompiledLoop M init
    SLC.Isolation.Bounded ℚ P ∧
    SLC.Isolation.Bounded ℝ P ∧
    SLC.Isolation.Deterministic P ∧
    (¬ SLC.BoundedGraph.Reset.Accepts (SLC.BoundedGraph.Tape.Next M)
        (SLC.BoundedGraph.Tape.End M) init ↔
      SLC.IntegerLift.FiniteRuntime P) ∧
    (encodePackedRows ⟨Fintype.card (SLC.BoundedGraph.Tape.Col Q b),
      Fintype.card (SLC.BoundedGraph.Tape.Row Q b), P⟩).length ≤
      (Fintype.card (SLC.BoundedGraph.Tape.Row Q b) *
        (12 * Fintype.card (SLC.BoundedGraph.Tape.Col Q b) + 4) * (2 * Q + b + 4) * 2 + 4) *
        (encodeTapeInstance ⟨s, M, init⟩).length +
      packedRowsSizePoly.eval
        (max (Fintype.card (SLC.BoundedGraph.Tape.Col Q b))
          (Fintype.card (SLC.BoundedGraph.Tape.Row Q b)) +
          (8 * (b + 1) ^ 2 + (2 * Q + b + 4) * 4 + 1)) := by
  intro P
  let σ := Fintype.equivFin (SLC.BoundedGraph.Tape.Col Q b)
  let τ := Fintype.equivFin (SLC.BoundedGraph.Tape.Row Q b)
  have hb : 0 < b := Nat.zero_lt_of_lt init.1.2.1.isLt
  have hB_q : SLC.Isolation.Bounded ℚ P := SLC.BoundedGraph.Tape.bounded_rows M init σ τ
  have hB_r : SLC.Isolation.Bounded ℝ P := SLC.BoundedGraph.Tape.bounded_rows M init σ τ
  have hdet : SLC.Isolation.Deterministic P := SLC.BoundedGraph.Tape.deterministic_rows M init σ τ
  have hbox : SLC.BoundedGraph.Boxed P (SLC.BoundedGraph.Tape.radius Q b s) :=
    SLC.BoundedGraph.Tape.boxed_rows M init σ τ
  have haccept : SLC.BoundedGraph.Reset.Accepts (SLC.BoundedGraph.Tape.Next M)
      (SLC.BoundedGraph.Tape.End M) init ↔ Nontermination P.Step :=
    (SLC.BoundedGraph.Tape.simulation M init).1.trans (SLC.BoundedGraph.Tape.nt_iff M init σ τ).symm
  have hreject : ¬ SLC.BoundedGraph.Reset.Accepts (SLC.BoundedGraph.Tape.Next M)
      (SLC.BoundedGraph.Tape.End M) init ↔ SLC.IntegerLift.FiniteRuntime P := by
    rw [finiteRuntime_iff_finiteTime]
    exact (not_congr haccept).trans (SLC.BoundedGraph.terminates_iff hbox)
  have hht : SLC.Isolation.Height P (4 * SLC.BoundedGraph.Tape.relax Q b s) :=
    SLC.BoundedGraph.Tape.height M init σ τ
  have hcb : 4 * SLC.BoundedGraph.Tape.relax Q b s <
      (2 : ℤ) ^ SLC.BoundedGraph.Tape.coeffBits Q b s :=
    SLC.BoundedGraph.Tape.coefficient_bits Q s hb
  have hentry_lt : ∀ (z : ℤ), |z| ≤ 4 * SLC.BoundedGraph.Tape.relax Q b s →
      z.natAbs < 2 ^ SLC.BoundedGraph.Tape.coeffBits Q b s := by
    intro z hz
    have hlt : |z| < (2 : ℤ) ^ SLC.BoundedGraph.Tape.coeffBits Q b s := hz.trans_lt hcb
    have hnat : (z.natAbs : ℤ) < ((2 ^ SLC.BoundedGraph.Tape.coeffBits Q b s : ℕ) : ℤ) := by
      simpa using hlt
    exact_mod_cast hnat
  have hA : ∀ i j, (P.A i j).natAbs < 2 ^ SLC.BoundedGraph.Tape.coeffBits Q b s :=
    fun i j => hentry_lt _ ((hht i).2 j).1
  have hB : ∀ i j, (P.B i j).natAbs < 2 ^ SLC.BoundedGraph.Tape.coeffBits Q b s :=
    fun i j => hentry_lt _ ((hht i).2 j).2
  have hc : ∀ i, (P.rhs i).natAbs < 2 ^ SLC.BoundedGraph.Tape.coeffBits Q b s :=
    fun i => hentry_lt _ (hht i).1
  let d := Fintype.card (SLC.BoundedGraph.Tape.Col Q b)
  let r := Fintype.card (SLC.BoundedGraph.Tape.Row Q b)
  let cbits := SLC.BoundedGraph.Tape.coeffBits Q b s
  have hrowCap : ∀ t ∈ List.ofFn (fun i : Fin r => (P.A i, P.B i, P.rhs i)),
      (encodeRow d t.1 t.2.1 t.2.2).length ≤ 3 * d * (2 * cbits + 6) + 2 * cbits + 8 := by
    intro t ht
    rw [List.mem_ofFn] at ht
    obtain ⟨i, rfl⟩ := ht
    exact length_encodeRow_le (hA i) (hB i) (hc i)
  have hlist_len := length_encodeList_le hrowCap
  rw [List.length_ofFn] at hlist_len
  have hlen_raw : (encodePackedRows ⟨d, r, P⟩).length ≤
      2 * d + 2 + (2 * r + 2 + r * (2 * (3 * d * (2 * cbits + 6) + 2 * cbits + 8) + 2)) := by
    have h_enc : (encodePackedRows ⟨d, r, P⟩).length =
        2 * d + 2 + (2 * r + 2 + (encodeList (fun t : (Fin d → ℤ) × (Fin d → ℤ) × ℤ =>
          encodeRow d t.1 t.2.1 t.2.2) (List.ofFn fun i : Fin r => (P.A i, P.B i, P.rhs i))).length) := by
      unfold encodePackedRows
      simp only [length_pair, length_unary]
    rw [h_enc]
    exact Nat.add_le_add_left (Nat.add_le_add_left hlist_len _) _
  let cbits0 := 8 * (b + 1) ^ 2 + (2 * Q + b + 4) * 4 + 1
  have hcb_split : cbits = cbits0 + (2 * Q + b + 4) * 2 * s := by
    dsimp only [cbits, cbits0, SLC.BoundedGraph.Tape.coeffBits, SLC.BoundedGraph.Tape.bits]
    ring
  have hs_le : s ≤ (encodeTapeInstance ⟨s, M, init⟩).length := le_length_encodeTapeInstance M init
  have hpoly0 : 2 * d + 2 + (2 * r + 2 + r * (2 * (3 * d * (2 * cbits0 + 6) + 2 * cbits0 + 8) + 2)) ≤
      packedRowsSizePoly.eval (max d r + cbits0) := by
    have hd_le : d ≤ max d r + cbits0 := (le_max_left d r).trans (Nat.le_add_right _ _)
    have hr_le : r ≤ max d r + cbits0 := (le_max_right d r).trans (Nat.le_add_right _ _)
    have hc_le : cbits0 ≤ max d r + cbits0 := Nat.le_add_left _ _
    have h1 : 3 * d * (2 * cbits0 + 6) ≤
        3 * (max d r + cbits0) * (2 * (max d r + cbits0) + 6) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 3 hd_le) (by omega)
    have h2 : r * (2 * (3 * d * (2 * cbits0 + 6) + 2 * cbits0 + 8) + 2) ≤
        (max d r + cbits0) *
          (2 * (3 * (max d r + cbits0) * (2 * (max d r + cbits0) + 6) +
            2 * (max d r + cbits0) + 8) + 2) :=
      Nat.mul_le_mul hr_le (by omega)
    simp only [packedRowsSizePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    nlinarith
  have hlen_bound : (encodePackedRows ⟨d, r, P⟩).length ≤
      (r * (12 * d + 4) * (2 * Q + b + 4) * 2 + 4) * (encodeTapeInstance ⟨s, M, init⟩).length +
      packedRowsSizePoly.eval (max d r + cbits0) := by
    rw [hcb_split] at hlen_raw
    have hdiff : 2 * d + 2 + (2 * r + 2 +
        r * (2 * (3 * d * (2 * (cbits0 + (2 * Q + b + 4) * 2 * s) + 6) +
          2 * (cbits0 + (2 * Q + b + 4) * 2 * s) + 8) + 2)) =
        (2 * d + 2 + (2 * r + 2 + r * (2 * (3 * d * (2 * cbits0 + 6) + 2 * cbits0 + 8) + 2))) +
        r * (12 * d + 4) * (2 * Q + b + 4) * 2 * s := by ring
    rw [hdiff] at hlen_raw
    have hmul : r * (12 * d + 4) * (2 * Q + b + 4) * 2 * s ≤
        (r * (12 * d + 4) * (2 * Q + b + 4) * 2 + 4) * (encodeTapeInstance ⟨s, M, init⟩).length :=
      Nat.mul_le_mul (by omega) hs_le
    exact (hlen_raw.trans (Nat.add_le_add hpoly0 hmul)).trans_eq (Nat.add_comm _ _)
  exact ⟨hB_q, hB_r, hdet, hreject, hlen_bound⟩

/-- **Theorem 32 (`PSPACE`-hardness, restricted to fixed dimension, fixed inequality count,
and bounded deterministic polyhedra)** and general **`PSPACE`-hardness** on `integerFiniteRuntimeLang`. -/
theorem theorem32_pspaceHard (M : CostModel) (Q b : ℕ)
    (hTapeHard : PSPACEHard M (boundedTapeRejectsLang Q b))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ (s : ℕ) (TM : SLC.BoundedGraph.Tape.Machine Q b)
      (init : SLC.BoundedGraph.Tape.Config Q b s),
      g (encodeTapeInstance ⟨s, TM, init⟩) =
        encodePackedRows ⟨Fintype.card (SLC.BoundedGraph.Tape.Col Q b),
          Fintype.card (SLC.BoundedGraph.Tape.Row Q b),
          tapeCompiledLoop TM init⟩)
    (hg_bad : ∀ x : Word, decodeTapeInstance Q b x = none → g x = []) :
    PSPACEHard M (boundedDetFiniteRuntimeLang
      (Fintype.card (SLC.BoundedGraph.Tape.Col Q b))
      (Fintype.card (SLC.BoundedGraph.Tape.Row Q b))) ∧
    PSPACEHard M integerFiniteRuntimeLang := by
  set d := Fintype.card (SLC.BoundedGraph.Tape.Col Q b)
  set r := Fintype.card (SLC.BoundedGraph.Tape.Row Q b)
  have hnil_enc : ∀ X, encodePackedRows X ≠ [] := fun X => pair_ne_nil _ _
  have hnil_dec : decodePackedRows [] = none := by simp [decodePackedRows, unpair]
  have hred_det : PolyReducible M (boundedTapeRejectsLang Q b)
      (boundedDetFiniteRuntimeLang d r) := by
    refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
    cases hx : decodeTapeInstance Q b x with
    | none =>
      rw [hg_bad x hx]
      constructor
      · rintro ⟨s, TM, init, hbad, _⟩
        rw [hx] at hbad
        simp at hbad
      · rintro ⟨P, heq, _⟩
        exact absurd heq.symm (hnil_enc _)
    | some X =>
      rcases X with ⟨s, TM, init⟩
      have hx_eq : x = encodeTapeInstance ⟨s, TM, init⟩ :=
        (decodeTapeInstance_eq_some_iff x ⟨s, TM, init⟩).mp hx
      have hspec := tapeCompiledLoop_spec TM init
      rw [hx_eq, hg_valid s TM init]
      constructor
      · rintro ⟨s', TM', init', hdec', hrej⟩
        rw [decodeTapeInstance_encodeTapeInstance] at hdec'
        cases Option.some.inj hdec'
        exact ⟨tapeCompiledLoop TM init, rfl, hspec.1, hspec.2.2.1, hspec.2.2.2.1.mp hrej⟩
      · rintro ⟨P', heq, _, _, hfin⟩
        have hs := encodePackedRows_injective heq
        simp only [Sigma.mk.inj_iff] at hs
        obtain ⟨_, hs2⟩ := hs
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
        obtain ⟨_, hs3⟩ := hs2
        have hP' : tapeCompiledLoop TM init = P' := hs3
        subst hP'
        exact ⟨s, TM, init, decodeTapeInstance_encodeTapeInstance TM init, hspec.2.2.2.1.mpr hfin⟩
  have hred_gen : PolyReducible M (boundedTapeRejectsLang Q b) integerFiniteRuntimeLang := by
    refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
    cases hx : decodeTapeInstance Q b x with
    | none =>
      rw [hg_bad x hx]
      constructor
      · rintro ⟨s, TM, init, hbad, _⟩
        rw [hx] at hbad
        simp at hbad
      · rintro ⟨n, r', P, hbad, _⟩
        rw [hnil_dec] at hbad
        simp at hbad
    | some X =>
      rcases X with ⟨s, TM, init⟩
      have hx_eq : x = encodeTapeInstance ⟨s, TM, init⟩ :=
        (decodeTapeInstance_eq_some_iff x ⟨s, TM, init⟩).mp hx
      have hspec := tapeCompiledLoop_spec TM init
      rw [hx_eq, hg_valid s TM init]
      constructor
      · rintro ⟨s', TM', init', hdec', hrej⟩
        rw [decodeTapeInstance_encodeTapeInstance] at hdec'
        cases Option.some.inj hdec'
        exact ⟨d, r, tapeCompiledLoop TM init,
          decodePackedRows_encodePackedRows d r _, hspec.2.2.2.1.mp hrej⟩
      · rintro ⟨n, r', P', hdec', hfin⟩
        rw [decodePackedRows_encodePackedRows] at hdec'
        cases Option.some.inj hdec'
        exact ⟨s, TM, init, decodeTapeInstance_encodeTapeInstance TM init, hspec.2.2.2.1.mpr hfin⟩
  exact ⟨PSPACEHard.of_reducible M hTapeHard hred_det,
    PSPACEHard.of_reducible M hTapeHard hred_gen⟩

/-- Explicit polynomial `theorem32ExponentPoly` bounding `IntegerLift.exponent n (inputWidth P) K`
and the `Vertex` bit-width of `IntegerLift.timeCheck` in `w.length + K`, confirming that
`lengthCheck` / `timeCheck` inspect paths of length `2^poly` using `poly` space. -/
noncomputable def theorem32ExponentPoly : Polynomial ℕ :=
  ((Polynomial.X + (Polynomial.X + Polynomial.C 1) * Polynomial.X + Polynomial.C 3) *
      Polynomial.X * Polynomial.X * (Polynomial.C 3 * Polynomial.X + Polynomial.C 4)) +
    (Polynomial.C 2 * Polynomial.X * (Polynomial.X + Polynomial.C 1) + Polynomial.C 1) * Polynomial.X +
    ((Polynomial.X + Polynomial.C 1) *
      ((Polynomial.X + (Polynomial.X + Polynomial.C 1) * Polynomial.X +
        (Polynomial.C 3 * Polynomial.X + Polynomial.C 4 + Polynomial.C 1) + Polynomial.C 3) *
        (Polynomial.X + (Polynomial.X + Polynomial.C 1) * Polynomial.X + Polynomial.C 1) +
        Polynomial.C 3 + Polynomial.C 2 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 4)) +
      Polynomial.C 1) * Polynomial.X + Polynomial.X + Polynomial.C 3

private lemma theorem32_poly_step (m : ℕ) :
    ((m + ((m + (m + 1) * m + 4) * (m + (m + 1) * m + 1) + 2 + 1)) * m + 1) * m ≤
    ((m + 1) * ((m + (m + 1) * m + (3 * m + 4 + 1) + 3) * (m + (m + 1) * m + 1) + 3 +
      2 * (3 * m + 4)) + 1) * m := by
  have h_f : (m + (m + 1) * m + 4) * (m + (m + 1) * m + 1) ≤
      (m + (m + 1) * m + (3 * m + 4 + 1) + 3) * (m + (m + 1) * m + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have h_a : m + ((m + (m + 1) * m + 4) * (m + (m + 1) * m + 1) + 2 + 1) ≤
      (m + (m + 1) * m + (3 * m + 4 + 1) + 3) * (m + (m + 1) * m + 1) + 3 + 2 * (3 * m + 4) := by
    omega
  have h_am : (m + ((m + (m + 1) * m + 4) * (m + (m + 1) * m + 1) + 2 + 1)) * m ≤
      (m + 1) * ((m + (m + 1) * m + (3 * m + 4 + 1) + 3) * (m + (m + 1) * m + 1) + 3 +
        2 * (3 * m + 4)) := by
    calc (m + ((m + (m + 1) * m + 4) * (m + (m + 1) * m + 1) + 2 + 1)) * m
        ≤ ((m + (m + 1) * m + (3 * m + 4 + 1) + 3) * (m + (m + 1) * m + 1) + 3 +
            2 * (3 * m + 4)) * (m + 1) := Nat.mul_le_mul h_a (Nat.le_succ m)
      _ = (m + 1) * ((m + (m + 1) * m + (3 * m + 4 + 1) + 3) * (m + (m + 1) * m + 1) + 3 +
            2 * (3 * m + 4)) := Nat.mul_comm _ _
  exact Nat.mul_le_mul_right m (Nat.add_le_add_right h_am 1)

theorem theorem32_spaceCutoff_polyBounded {n r D U K : ℕ} (P : Rows n r)
    (hD : D ≤ 2 ^ K) (hU : U + 1 ≤ 2 ^ K) :
    let w := encodePackedRows ⟨n, r, P⟩
    SLC.IntegerLift.bound n (SLC.IntegerLift.inputWidth P) D U ≤
      2 ^ theorem32ExponentPoly.eval (w.length + K) ∧
    SLC.IntegerLift.modulusWidth n (SLC.IntegerLift.inputWidth P) * n + K * r * (n + 1) ≤
      theorem32ExponentPoly.eval (w.length + K) := by
  intro w
  have hconv := encodePackedRows_converse_bounds P
  have hn : n ≤ w.length + K := hconv.1.trans (Nat.le_add_right _ _)
  have hr : r ≤ w.length + K := hconv.2.1.trans (Nat.le_add_right _ _)
  have hK : K ≤ w.length + K := Nat.le_add_left _ _
  have hL : SLC.IntegerLift.inputWidth P ≤ 3 * (w.length + K) + 4 := by
    have hw : SLC.IntegerLift.inputWidth P ≤ 3 * w.length + 4 := hconv.2.2.2.2
    omega
  have hb := SLC.IntegerLift.bound_bits (n := n) (L := SLC.IntegerLift.inputWidth P) hD hU
  have hexp_eq : SLC.IntegerLift.exponent n (SLC.IntegerLift.inputWidth P) K =
      ((n + (n + 1) * n + 3) * n * n) * SLC.IntegerLift.inputWidth P +
      (2 * n * (n + 1) + 1) * K + SLC.IntegerLift.exponent n 0 0 :=
    SLC.IntegerLift.exponent_affine n (SLC.IntegerLift.inputWidth P) K
  have hrow0 : SLC.PencilBasis.rowWidth n 0 =
      (n + (n + 1) * n + 4) * (n + (n + 1) * n + 1) + 2 := by
    simp [SLC.PencilBasis.rowWidth, SLC.PencilBasis.multWidth]
  have hmod0 : SLC.IntegerLift.modulusWidth n 0 =
      (n + (SLC.PencilBasis.rowWidth n 0 + 1)) * n + 1 := rfl
  have hexp0 : SLC.IntegerLift.exponent n 0 0 =
      SLC.IntegerLift.modulusWidth n 0 * n + (n + 1) + 2 := by
    simp [SLC.IntegerLift.exponent]
  have hmod_gen : SLC.IntegerLift.modulusWidth n (SLC.IntegerLift.inputWidth P) =
      ((n + (n + 1) * n + 3) * n) * SLC.IntegerLift.inputWidth P +
      SLC.IntegerLift.modulusWidth n 0 :=
    (SLC.IntegerLift.widths_affine n (SLC.IntegerLift.inputWidth P)).2
  have h_nn1 : n + (n + 1) * n ≤ (w.length + K) + ((w.length + K) + 1) * (w.length + K) := by
    have : (n + 1) * n ≤ ((w.length + K) + 1) * (w.length + K) := Nat.mul_le_mul (by omega) hn
    omega
  have h_row0_le : SLC.PencilBasis.rowWidth n 0 ≤
      ((w.length + K) + ((w.length + K) + 1) * (w.length + K) + 4) *
        ((w.length + K) + ((w.length + K) + 1) * (w.length + K) + 1) + 2 := by
    rw [hrow0]
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 2
  have h_mod0_le : SLC.IntegerLift.modulusWidth n 0 ≤
      ((w.length + K) + (((w.length + K) + ((w.length + K) + 1) * (w.length + K) + 4) *
        ((w.length + K) + ((w.length + K) + 1) * (w.length + K) + 1) + 2 + 1)) *
        (w.length + K) + 1 := by
    rw [hmod0]
    exact Nat.add_le_add_right
      (Nat.mul_le_mul (Nat.add_le_add hn (Nat.add_le_add_right h_row0_le 1)) hn) 1
  have h_t1 : ((n + (n + 1) * n + 3) * n * n) * SLC.IntegerLift.inputWidth P ≤
      (((w.length + K) + ((w.length + K) + 1) * (w.length + K) + 3) *
        (w.length + K) * (w.length + K)) * (3 * (w.length + K) + 4) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) hn) hn) hL
  have h_t2 : (2 * n * (n + 1) + 1) * K ≤
      (2 * (w.length + K) * ((w.length + K) + 1) + 1) * (w.length + K) :=
    Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1) hK
  have h_t3 : SLC.IntegerLift.modulusWidth n 0 * n ≤
      (((w.length + K) + (((w.length + K) + ((w.length + K) + 1) * (w.length + K) + 4) *
        ((w.length + K) + ((w.length + K) + 1) * (w.length + K) + 1) + 2 + 1)) *
        (w.length + K) + 1) * (w.length + K) :=
    Nat.mul_le_mul h_mod0_le hn
  have h_step := theorem32_poly_step (w.length + K)
  have hexp_le : SLC.IntegerLift.exponent n (SLC.IntegerLift.inputWidth P) K ≤
      theorem32ExponentPoly.eval (w.length + K) := by
    rw [hexp_eq, hexp0]
    simp only [theorem32ExponentPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  have hvert_le : SLC.IntegerLift.modulusWidth n (SLC.IntegerLift.inputWidth P) * n + K * r * (n + 1) ≤
      theorem32ExponentPoly.eval (w.length + K) := by
    have h_m1 : ((n + (n + 1) * n + 3) * n * SLC.IntegerLift.inputWidth P) * n ≤
        (((w.length + K) + ((w.length + K) + 1) * (w.length + K) + 3) *
          (w.length + K) * (w.length + K)) * (3 * (w.length + K) + 4) := by
      calc ((n + (n + 1) * n + 3) * n * SLC.IntegerLift.inputWidth P) * n
          = ((n + (n + 1) * n + 3) * n * n) * SLC.IntegerLift.inputWidth P := by ring
        _ ≤ _ := h_t1
    have h_krn : K * r * (n + 1) ≤
        (2 * (w.length + K) * ((w.length + K) + 1) + 1) * (w.length + K) := by
      have h1 : K * r * (n + 1) ≤ (w.length + K) * (w.length + K) * ((w.length + K) + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul hK hr) (by omega)
      have h2 : (w.length + K) * ((w.length + K) + 1) ≤
          2 * (w.length + K) * ((w.length + K) + 1) + 1 :=
        (Nat.mul_le_mul_right ((w.length + K) + 1) (by omega : w.length + K ≤ 2 * (w.length + K))).trans
          (Nat.le_succ _)
      calc K * r * (n + 1)
          ≤ (w.length + K) * (w.length + K) * ((w.length + K) + 1) := h1
        _ = (w.length + K) * ((w.length + K) + 1) * (w.length + K) := by ring
        _ ≤ (2 * (w.length + K) * ((w.length + K) + 1) + 1) * (w.length + K) :=
            Nat.mul_le_mul_right _ h2
    rw [hmod_gen, Nat.add_mul]
    have h_m_le := Nat.add_le_add h_m1 h_t3
    have h_tot := Nat.add_le_add h_m_le h_krn
    simp only [theorem32ExponentPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  exact ⟨hb.trans (Nat.pow_le_pow_right (by decide) hexp_le), hvert_le⟩

/-- **Theorem 32 (`PSPACE`-completeness)**: combining `theorem32_pspaceHard` with a
polynomial-space verifier in `M` for `integerFiniteRuntimeLang` (implementing
`IntegerLift.runtimeCheck` / `timeCheck` in `poly` space) yields `PSPACEComplete M integerFiniteRuntimeLang`. -/
theorem theorem32_pspaceComplete (M : CostModel) (Q b : ℕ)
    (hTapeHard : PSPACEHard M (boundedTapeRejectsLang Q b))
    (g : Word → Word) (p_comp : M.Program) (t_comp : ℕ → ℕ)
    (ht_comp : PolyTime t_comp) (hcomp : Computes M p_comp g t_comp)
    (hg_valid : ∀ (s : ℕ) (TM : SLC.BoundedGraph.Tape.Machine Q b)
      (init : SLC.BoundedGraph.Tape.Config Q b s),
      g (encodeTapeInstance ⟨s, TM, init⟩) =
        encodePackedRows ⟨Fintype.card (SLC.BoundedGraph.Tape.Col Q b),
          Fintype.card (SLC.BoundedGraph.Tape.Row Q b),
          tapeCompiledLoop TM init⟩)
    (hg_bad : ∀ x : Word, decodeTapeInstance Q b x = none → g x = [])
    (p_space : M.Program) (s_space : ℕ → ℕ) (hs_space : PolyTime s_space)
    (hSpaceDec : DecidesSpace M p_space integerFiniteRuntimeLang s_space) :
    PSPACEComplete M integerFiniteRuntimeLang :=
  ⟨⟨p_space, s_space, hs_space, hSpaceDec⟩,
    (theorem32_pspaceHard M Q b hTapeHard g p_comp t_comp ht_comp hcomp hg_valid hg_bad).2⟩

end SLC.Complexity.Decision
