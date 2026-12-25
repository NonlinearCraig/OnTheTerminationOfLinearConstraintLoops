import SLC.Paper.DecisionComplexity
import SLC.Paper.AffineThresholdBits
import SLC.Paper.MarkovEmbedFull
import SLC.Paper.DeterminantOracleSize
import SLC.Paper.PinTime

/-!
# Binary Serialization, Polynomial Bit Bounds, and Complexity Bridges for Affine/Markov Thresholds

This module formalizes canonical binary serializers, explicit `Polynomial ℕ` bit-length bounds,
and `CostModel` polynomial-time / oracle reductions for Theorems 50, 51, 52, and Lemma 53:

1. **Canonical Binary Serializers & Converse Bit-Bounds**:
   - `encodeAffineInput` / `decodeAffineInput` for
     `AffineLoopInput := Σ m n : ℕ, AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m) × ℕ`,
     with round-trip decoding, injectivity, polynomial forward length bounds, and converse
     `Markov.Fits` / `AffineThreshold.Level.Fits` bounds.
   - `encodeMarkovInput` / `decodeMarkovInput` for
     `MarkovInput := Σ d l : ℕ, MarkovEmbed.Instance d l × ℕ`,
     with round-trip decoding, injectivity, polynomial forward length bounds, and converse
     `Markov.Fits` bounds.
2. **Theorem 50**: `affineTimeRatLang = affineTimeRealLang`, `affineDepthRatLang = affineDepthRealLang`,
   polynomial bit-size bounds for `toTime`, `toDepth`, and bounded-substochastic normalization,
   and `PolyReducible` equivalences.
3. **Theorem 51**: `markovHitRatLang = markovHitRealLang`, polynomial bit-size bounds for
   `toOrbit`, `depthOrbit`, and the reverse `Markov.loop` / `toDepth`, and two-way
   `PolyReducible` equivalences.
4. **Theorem 52**: `encodeGuess` / `decodeGuess` and `encodeBlockMatrix` / `decodeBlockMatrix`,
   `Polynomial ℕ` query/witness bounds from `Determinant.verification_size`, and
   `theorem52_inNP_of_signOracle`.
5. **Lemma 53**: `encodePinTimeInput` / `decodePinTimeInput` for `PinTime.Input ℚ n m r` with
   binary exponents, `Polynomial ℕ` bit-size bound on the compiled deterministic affine guard loop,
   and `PolyReducible` equivalences for prescribed-time feasibility over `ℚ` and `ℝ`.
-/

namespace SLC.Complexity.AffineMarkov

open SLC.Complexity SLC.Complexity.Decision
open SLC.AffineThreshold SLC.Markov SLC.MarkovEmbed

/-! ## 1. Rational & Matrix Canonical Serializers -/

theorem decodeRat_eq_some_iff (w : Word) (q : ℚ) :
    decodeRat w = some q ↔ w = encodeRat q := by
  constructor
  · intro hw
    unfold decodeRat at hw
    cases hu : unpair w with
    | none => simp [hu] at hw
    | some p =>
      rcases p with ⟨wn, wd⟩
      simp only [hu] at hw
      cases hdn : decodeInt wn with
      | none => simp [hdn] at hw
      | some n =>
        cases hdd : decodeNat wd with
        | none => simp [hdn, hdd] at hw
        | some d =>
          simp only [hdn, hdd] at hw
          split at hw
          · rename_i hcond
            obtain rfl := Option.some.inj hw
            have hwp := pair_of_unpair hu
            have hwn := (decodeInt_eq_some_iff wn n).mp hdn
            have hwd := (decodeNat_eq_some_iff wd d).mp hdd
            unfold encodeRat
            have hnum : (Rat.mk' n d (Nat.ne_of_gt hcond.1) hcond.2).num = n := rfl
            have hden : (Rat.mk' n d (Nat.ne_of_gt hcond.1) hcond.2).den = d := rfl
            rw [hnum, hden, ← hwn, ← hwd, ← hwp]
          · simp at hw
  · rintro rfl
    exact decodeRat_encodeRat q

theorem encodeRat_injective : Function.Injective encodeRat := by
  intro a b h
  have hd := congrArg decodeRat h
  simpa using hd

theorem length_encodeRat_le_of_fits {q : ℚ} {b : ℕ} (hq : Markov.Fits b q) :
    (encodeRat q).length ≤ 3 * b + 7 := by
  have hn := length_encodeInt_le_of_lt hq.1
  have hd := length_encodeNat_le_of_lt hq.2
  unfold encodeRat
  simp only [length_pair]
  omega

theorem fits_of_length_encodeRat_le {q : ℚ} {b : ℕ} (hle : (encodeRat q).length ≤ b) :
    Markov.Fits b q := by
  have hn_len : (encodeInt q.num).length ≤ b := by
    have h1 : (encodeInt q.num).length ≤ (encodeRat q).length := by
      unfold encodeRat; simp only [length_pair]; omega
    exact h1.trans hle
  have hd_len : (encodeNat q.den).length ≤ b := by
    have h2 : (encodeNat q.den).length ≤ (encodeRat q).length := by
      unfold encodeRat; simp only [length_pair]; omega
    exact h2.trans hle
  exact ⟨(natAbs_lt_two_pow_encodeInt q.num).trans_le (Nat.pow_le_pow_right (by decide) hn_len),
    (lt_two_pow_length_encodeNat q.den).trans_le (Nat.pow_le_pow_right (by decide) hd_len)⟩

theorem fits_neg_iff {b : ℕ} {q : ℚ} : Markov.Fits b (-q) ↔ Markov.Fits b q := by
  simp [Markov.Fits]

theorem fits_mono {b b' : ℕ} {q : ℚ} (h : b ≤ b') (hq : Markov.Fits b q) : Markov.Fits b' q :=
  ⟨hq.1.trans_le (Nat.pow_le_pow_right (by decide) h),
    hq.2.trans_le (Nat.pow_le_pow_right (by decide) h)⟩

theorem fits_zero_of_pos {b : ℕ} (hb : 0 < b) : Markov.Fits b 0 := by
  have h1 : 1 < 2 ^ b := Nat.one_lt_two_pow hb.ne'
  simp [Markov.Fits, zero_lt_one.trans h1, h1]

theorem fits_one_of_pos {b : ℕ} (hb : 0 < b) : Markov.Fits b 1 := by
  have h1 : 1 < 2 ^ b := Nat.one_lt_two_pow hb.ne'
  simp [Markov.Fits, h1]

theorem list_ofFn_getElem {α : Type} {n : ℕ} (l : List α) (hl : l.length = n) :
    List.ofFn (fun j : Fin n => l[j.val]'(hl ▸ j.isLt)) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i _ _
    simp

/-- Helper to encode a matrix `Fin a → Fin b → α` as a list of row lists. -/
def encodeMatrixList {a b : ℕ} {α : Type} (enc : α → Word) (M : Fin a → Fin b → α) : Word :=
  encodeList (fun row : List α => encodeList enc row)
    (List.ofFn fun i : Fin a => List.ofFn (M i))

/-- Helper to decode a matrix `Fin a → Fin b → α` from a list of row lists. -/
def decodeMatrixList {α : Type} (a b : ℕ) (dec : Word → Option α) (w : Word) :
    Option (Fin a → Fin b → α) :=
  match decodeList (decodeList dec) w with
  | some rows =>
    if ha : rows.length = a then
      if hb : ∀ i : Fin a, (rows[i.val]'(by rw [ha]; exact i.isLt)).length = b then
        some (fun i j => (rows[i.val]'(by rw [ha]; exact i.isLt))[j.val]'(by rw [hb i]; exact j.isLt))
      else none
    else none
  | none => none

@[simp] theorem decodeMatrixList_encodeMatrixList {a b : ℕ} {α : Type}
    {enc : α → Word} {dec : Word → Option α} (hdec : ∀ x, dec (enc x) = some x)
    (M : Fin a → Fin b → α) :
    decodeMatrixList a b dec (encodeMatrixList enc M) = some M := by
  unfold decodeMatrixList encodeMatrixList
  have h1 : ∀ row : List α, decodeList dec (encodeList enc row) = some row :=
    decodeList_encodeList hdec
  rw [decodeList_encodeList h1]
  dsimp only
  have ha : (List.ofFn fun i : Fin a => List.ofFn (M i)).length = a := List.length_ofFn
  have hb : ∀ i : Fin a,
      ((List.ofFn fun i : Fin a => List.ofFn (M i))[i.val]'(by rw [ha]; exact i.isLt)).length = b := by
    intro i; simp
  rw [dif_pos ha, dif_pos hb]
  congr 1
  funext i j
  simp

theorem decodeMatrixList_eq_some_iff {a b : ℕ} {α : Type}
    {enc : α → Word} {dec : Word → Option α} (hiff : ∀ w x, dec w = some x ↔ w = enc x)
    (w : Word) (M : Fin a → Fin b → α) :
    decodeMatrixList a b dec w = some M ↔ w = encodeMatrixList enc M := by
  constructor
  · intro hw
    unfold decodeMatrixList at hw
    cases hdl : decodeList (decodeList dec) w with
    | none => simp [hdl] at hw
    | some rows =>
      simp only [hdl] at hw
      split at hw
      · rename_i ha
        split at hw
        · rename_i hb
          obtain rfl := Option.some.inj hw
          have hdec1 : ∀ u (xs : List α), decodeList dec u = some xs ↔ u = encodeList enc xs :=
            fun u xs => decodeList_eq_some_iff hiff u xs
          have hw_eq := (decodeList_eq_some_iff hdec1 w rows).mp hdl
          have hrows_eq : List.ofFn (fun i : Fin a => List.ofFn fun j : Fin b =>
              (rows[i.val]'(by rw [ha]; exact i.isLt))[j.val]'(by rw [hb i]; exact j.isLt)) = rows := by
            apply List.ext_getElem
            · simp [ha]
            · intro i _ hi2
              simp only [List.getElem_ofFn]
              exact list_ofFn_getElem _ (hb ⟨i, ha ▸ hi2⟩)
          unfold encodeMatrixList
          rw [hrows_eq, hw_eq]
        · simp at hw
      · simp at hw
  · rintro rfl
    exact decodeMatrixList_encodeMatrixList (fun x => (hiff (enc x) x).mpr rfl) M

theorem length_encodeMatrixList_le {a b : ℕ} {α : Type} {enc : α → Word}
    (M : Fin a → Fin b → α) {B : ℕ} (hB : ∀ i j, (enc (M i j)).length ≤ B) :
    (encodeMatrixList enc M).length ≤ a * (2 * (b * (2 * B + 2)) + 2) := by
  have hrow : ∀ r ∈ List.ofFn (fun i : Fin a => List.ofFn (M i)),
      (encodeList enc r).length ≤ b * (2 * B + 2) := by
    intro r hr
    rw [List.mem_ofFn] at hr
    obtain ⟨i, rfl⟩ := hr
    have hent : ∀ x ∈ List.ofFn (M i), (enc x).length ≤ B := by
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      exact hB i j
    simpa [List.length_ofFn] using length_encodeList_le hent
  simpa [encodeMatrixList, List.length_ofFn] using length_encodeList_le hrow

theorem mem_length_le_encodeMatrixList {a b : ℕ} {α : Type} {enc : α → Word}
    (M : Fin a → Fin b → α) (i : Fin a) (j : Fin b) :
    (enc (M i j)).length ≤ (encodeMatrixList enc M).length := by
  have hi_mem : List.ofFn (M i) ∈ List.ofFn (fun i : Fin a => List.ofFn (M i)) := by
    rw [List.mem_ofFn]; exact ⟨i, rfl⟩
  have h1 := mem_length_le_encodeList (enc := fun row : List α => encodeList enc row) hi_mem
  have hj_mem : M i j ∈ List.ofFn (M i) := by rw [List.mem_ofFn]; exact ⟨j, rfl⟩
  have h2 := mem_length_le_encodeList (enc := enc) hj_mem
  exact h2.trans h1

/-! ## 2. Canonical Serializer for `AffineLoopInput` -/

/-- Bundled rational affine loop with binary horizon `k`. -/
abbrev AffineLoopInput := Σ m n : ℕ, AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m) × ℕ

/-- Construct `AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m)` from explicit coordinate arrays. -/
def mkAffineLoop {m n : ℕ} (M_mat : Matrix (Fin n) (Fin n) ℚ) (u : Fin n → ℚ)
    (G_mat : Fin m → Fin n → ℚ) (b : Fin m → ℚ) :
    AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m) where
  G i := SLC.Chain.row (G_mat i)
  b := b
  F :=
    { toFun := fun x i => ∑ j, M_mat i j * x j
      map_add' := fun x y => by funext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _ }
  u := u

theorem mkAffineLoop_eta {m n : ℕ} (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m)) :
    mkAffineLoop (Matrix.of fun i j => P.F (Pi.single j 1) i) P.u
      (fun i j => P.G i (Pi.single j 1)) P.b = P := by
  have unit_sum (x : Fin n → ℚ) : ∑ j, x j • (Pi.single j 1 : Fin n → ℚ) = x := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  cases P with
  | mk G b F u =>
    unfold mkAffineLoop
    congr 1
    · funext i
      apply LinearMap.ext
      intro x
      have e := congrArg (G i) (unit_sum x)
      simp only [map_sum, map_smul, smul_eq_mul] at e
      change ∑ j, G i (Pi.single j 1) * x j = G i x
      conv_rhs => rw [← e]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    · apply LinearMap.ext
      intro x
      funext i
      have e := congrFun (congrArg F (unit_sum x)) i
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
      change ∑ j, F (Pi.single j 1) i * x j = F x i
      conv_rhs => rw [← e]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Canonical self-delimiting binary serializer for `AffineLoopInput`. -/
def encodeAffineInput (X : AffineLoopInput) : Word :=
  let m := X.1
  let n := X.2.1
  let P := X.2.2.1
  let k := X.2.2.2
  pair (unary m)
    (pair (unary n)
      (pair (encodeNat k)
        (pair (encodeMatrixList encodeRat (fun i j => P.F (Pi.single j 1) i))
          (pair (encodeList encodeRat (List.ofFn P.u))
            (pair (encodeMatrixList encodeRat (fun i j => P.G i (Pi.single j 1)))
              (encodeList encodeRat (List.ofFn P.b)))))))

/-- Total inverse decoder for `encodeAffineInput`. -/
def decodeAffineInput (w : Word) : Option AffineLoopInput :=
  match unpair w with
  | some (wm, r1) =>
    match decodeUnary wm, unpair r1 with
    | some m, some (wn, r2) =>
      match decodeUnary wn, unpair r2 with
      | some n, some (wk, r3) =>
        match decodeNat wk, unpair r3 with
        | some k, some (wM, r4) =>
          match decodeMatrixList n n decodeRat wM, unpair r4 with
          | some M_mat, some (wu, r5) =>
            match decodeList decodeRat wu, unpair r5 with
            | some lu, some (wG, wb) =>
              match decodeMatrixList m n decodeRat wG, decodeList decodeRat wb with
              | some G_mat, some lb =>
                if hu : lu.length = n then
                  if hb : lb.length = m then
                    let u : Fin n → ℚ := fun i => lu[i.val]'(hu ▸ i.isLt)
                    let b : Fin m → ℚ := fun i => lb[i.val]'(hb ▸ i.isLt)
                    some ⟨m, n, mkAffineLoop (Matrix.of M_mat) u G_mat b, k⟩
                  else none
                else none
              | _, _ => none
            | _, _ => none
          | _, _ => none
        | _, _ => none
      | _, _ => none
    | _, _ => none
  | none => none

@[simp] theorem decodeAffineInput_encodeAffineInput (X : AffineLoopInput) :
    decodeAffineInput (encodeAffineInput X) = some X := by
  rcases X with ⟨m, n, P, k⟩
  unfold decodeAffineInput encodeAffineInput
  simp only [unpair_pair, decodeUnary_unary, decodeNat_encodeNat,
    decodeMatrixList_encodeMatrixList decodeRat_encodeRat,
    decodeList_encodeList decodeRat_encodeRat]
  have hu : (List.ofFn P.u).length = n := List.length_ofFn
  have hb : (List.ofFn P.b).length = m := List.length_ofFn
  rw [dif_pos (by simp), dif_pos (by simp)]
  congr 2
  ext1
  · rfl
  · refine heq_of_eq ?_
    ext1
    · have hu_eq : (fun i : Fin n => (List.ofFn P.u)[i.val]'(by simp)) = P.u := by
        funext i; simp
      have hb_eq : (fun i : Fin m => (List.ofFn P.b)[i.val]'(by simp)) = P.b := by
        funext i; simp
      rw [hu_eq, hb_eq]
      exact mkAffineLoop_eta P
    · rfl

theorem decodeAffineInput_eq_some_iff (w : Word) (X : AffineLoopInput) :
    decodeAffineInput w = some X ↔ w = encodeAffineInput X := by
  constructor
  · intro hw
    unfold decodeAffineInput at hw
    cases hu0 : unpair w with
    | none => simp [hu0] at hw
    | some p0 =>
      rcases p0 with ⟨wm, r1⟩
      simp only [hu0] at hw
      cases hdm : decodeUnary wm with
      | none => simp [hdm] at hw
      | some m =>
        cases hu1 : unpair r1 with
        | none => simp [hdm, hu1] at hw
        | some p1 =>
          rcases p1 with ⟨wn, r2⟩
          simp only [hdm, hu1] at hw
          cases hdn : decodeUnary wn with
          | none => simp [hdn] at hw
          | some n =>
            cases hu2 : unpair r2 with
            | none => simp [hdn, hu2] at hw
            | some p2 =>
              rcases p2 with ⟨wk, r3⟩
              simp only [hdn, hu2] at hw
              cases hdk : decodeNat wk with
              | none => simp [hdk] at hw
              | some k =>
                cases hu3 : unpair r3 with
                | none => simp [hdk, hu3] at hw
                | some p3 =>
                  rcases p3 with ⟨wM, r4⟩
                  simp only [hdk, hu3] at hw
                  cases hdM : decodeMatrixList n n decodeRat wM with
                  | none => simp [hdM] at hw
                  | some M_mat =>
                    cases hu4 : unpair r4 with
                    | none => simp [hdM, hu4] at hw
                    | some p4 =>
                      rcases p4 with ⟨wu, r5⟩
                      simp only [hdM, hu4] at hw
                      cases hdu : decodeList decodeRat wu with
                      | none => simp [hdu] at hw
                      | some lu =>
                        cases hu5 : unpair r5 with
                        | none => simp [hdu, hu5] at hw
                        | some p5 =>
                          rcases p5 with ⟨wG, wb⟩
                          simp only [hdu, hu5] at hw
                          cases hdG : decodeMatrixList m n decodeRat wG with
                          | none => simp [hdG] at hw
                          | some G_mat =>
                            cases hdb : decodeList decodeRat wb with
                            | none => simp [hdG, hdb] at hw
                            | some lb =>
                              simp only [hdG, hdb] at hw
                              split at hw
                              · rename_i hu
                                split at hw
                                · rename_i hb
                                  obtain rfl := Option.some.inj hw
                                  have hwm := (decodeUnary_eq_some_iff wm m).mp hdm
                                  have hwn := (decodeUnary_eq_some_iff wn n).mp hdn
                                  have hwk := (decodeNat_eq_some_iff wk k).mp hdk
                                  have hwM := (decodeMatrixList_eq_some_iff decodeRat_eq_some_iff wM M_mat).mp hdM
                                  have hwu := (decodeList_eq_some_iff decodeRat_eq_some_iff wu lu).mp hdu
                                  have hwG := (decodeMatrixList_eq_some_iff decodeRat_eq_some_iff wG G_mat).mp hdG
                                  have hwb := (decodeList_eq_some_iff decodeRat_eq_some_iff wb lb).mp hdb
                                  have hlu : List.ofFn (fun i : Fin n => lu[i.val]'(hu ▸ i.isLt)) = lu :=
                                    list_ofFn_getElem lu hu
                                  have hlb : List.ofFn (fun i : Fin m => lb[i.val]'(hb ▸ i.isLt)) = lb :=
                                    list_ofFn_getElem lb hb
                                  have hF : (fun (i j : Fin n) =>
                                      (mkAffineLoop (Matrix.of M_mat)
                                        (fun i => lu[i.val]'(hu ▸ i.isLt)) G_mat
                                        (fun i => lb[i.val]'(hb ▸ i.isLt))).F (Pi.single j 1) i) =
                                      M_mat := by
                                    funext i j
                                    simp [mkAffineLoop, Pi.single_apply]
                                  have hG : (fun (i : Fin m) (j : Fin n) =>
                                      (mkAffineLoop (Matrix.of M_mat)
                                        (fun i => lu[i.val]'(hu ▸ i.isLt)) G_mat
                                        (fun i => lb[i.val]'(hb ▸ i.isLt))).G i (Pi.single j 1)) =
                                      G_mat := by
                                    funext i j
                                    simp [mkAffineLoop, SLC.Chain.row_apply, Pi.single_apply]
                                  unfold encodeAffineInput
                                  dsimp only
                                  rw [hF, hG, show (mkAffineLoop (Matrix.of M_mat) _ G_mat _).u =
                                      (fun i => lu[i.val]'(hu ▸ i.isLt)) from rfl,
                                    show (mkAffineLoop (Matrix.of M_mat) _ G_mat _).b =
                                      (fun i => lb[i.val]'(hb ▸ i.isLt)) from rfl,
                                    hlu, hlb, ← hwm, ← hwn, ← hwk, ← hwM, ← hwu, ← hwG, ← hwb,
                                    ← pair_of_unpair hu5, ← pair_of_unpair hu4,
                                    ← pair_of_unpair hu3, ← pair_of_unpair hu2,
                                    ← pair_of_unpair hu1, ← pair_of_unpair hu0]
                                · simp at hw
                              · simp at hw
  · rintro rfl
    exact decodeAffineInput_encodeAffineInput X

theorem encodeAffineInput_injective : Function.Injective encodeAffineInput := by
  intro a b h
  have hd := congrArg decodeAffineInput h
  simpa using hd

/-- Explicit polynomial bounding `(encodeAffineInput ⟨m, n, P, k⟩).length` in `(D + s)`
when `m, n ≤ D`, `k < 2 ^ s`, and all entries of `tableM P` and `tableW P` satisfy `Markov.Fits s`. -/
noncomputable def affineSizePoly : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 14 +
    Polynomial.C 4 * (Polynomial.X + Polynomial.C 1) +
    Polynomial.C 8 * (Polynomial.X * (Polynomial.C 2 * (Polynomial.X *
      (Polynomial.C 2 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 7) + Polynomial.C 2)) +
      Polynomial.C 2)) +
    Polynomial.C 6 * (Polynomial.X * (Polynomial.C 2 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 7) +
      Polynomial.C 2))

theorem length_encodeAffineInput_le_poly {m n k D s : ℕ}
    (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m))
    (hm : m ≤ D) (hn : n ≤ D) (hk : k < 2 ^ s)
    (hM : ∀ i, Markov.Fits s (tableM P i)) (hW : ∀ i, Markov.Fits s (tableW P i)) :
    (encodeAffineInput ⟨m, n, P, k⟩).length ≤ affineSizePoly.eval (D + s) := by
  set E := D + s
  have hmE : m ≤ E := hm.trans (Nat.le_add_right D s)
  have hnE : n ≤ E := hn.trans (Nat.le_add_right D s)
  have hsE : s ≤ E := Nat.le_add_left s D
  have hF_fits : ∀ i j : Fin n, (encodeRat (P.F (Pi.single j 1) i)).length ≤ 3 * E + 7 := fun i j => by
    have hq : Markov.Fits s (P.F (Pi.single j 1) i) := by
      simpa [tableM, Markov.M] using hM (i.castSucc, j.castSucc)
    exact (length_encodeRat_le_of_fits hq).trans (by omega)
  have hu_fits : ∀ q ∈ List.ofFn P.u, (encodeRat q).length ≤ 3 * E + 7 := by
    intro q hq
    rw [List.mem_ofFn] at hq
    obtain ⟨i, rfl⟩ := hq
    have hf : Markov.Fits s (P.u i) := by
      simpa [tableM, Markov.M] using hM (i.castSucc, Fin.last n)
    exact (length_encodeRat_le_of_fits hf).trans (by omega)
  have hG_fits : ∀ (i : Fin m) (j : Fin n), (encodeRat (P.G i (Pi.single j 1))).length ≤ 3 * E + 7 :=
    fun i j => by
      have hq : Markov.Fits s (P.G i (Pi.single j 1)) := by
        simpa [tableW, Markov.W] using hW (i, j.castSucc)
      exact (length_encodeRat_le_of_fits hq).trans (by omega)
  have hb_fits : ∀ q ∈ List.ofFn P.b, (encodeRat q).length ≤ 3 * E + 7 := by
    intro q hq
    rw [List.mem_ofFn] at hq
    obtain ⟨i, rfl⟩ := hq
    have hf : Markov.Fits s (P.b i) := by
      have hneg : Markov.Fits s (-P.b i) := by
        simpa [tableW, Markov.W] using hW (i, Fin.last n)
      exact fits_neg_iff.mp hneg
    exact (length_encodeRat_le_of_fits hf).trans (by omega)
  have hM_len : (encodeMatrixList encodeRat (fun i j => P.F (Pi.single j 1) i)).length ≤
      E * (2 * (E * (2 * (3 * E + 7) + 2)) + 2) :=
    (length_encodeMatrixList_le _ hF_fits).trans
      (Nat.mul_le_mul hnE (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_right _ hnE)) 2))
  have hu_len : (encodeList encodeRat (List.ofFn P.u)).length ≤ E * (2 * (3 * E + 7) + 2) := by
    have h1 := length_encodeList_le hu_fits
    rw [List.length_ofFn] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hnE)
  have hG_len : (encodeMatrixList encodeRat (fun i j => P.G i (Pi.single j 1))).length ≤
      E * (2 * (E * (2 * (3 * E + 7) + 2)) + 2) :=
    (length_encodeMatrixList_le _ hG_fits).trans
      (Nat.mul_le_mul hmE (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_right _ hnE)) 2))
  have hb_len : (encodeList encodeRat (List.ofFn P.b)).length ≤ E * (2 * (3 * E + 7) + 2) := by
    have h1 := length_encodeList_le hb_fits
    rw [List.length_ofFn] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hmE)
  have hk_len : (encodeNat k).length ≤ E + 1 :=
    (length_encodeNat_le_of_lt hk).trans (by omega)
  unfold encodeAffineInput
  simp only [length_pair, length_unary, affineSizePoly, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Converse bit-width bounds extracted directly from `w = encodeAffineInput ⟨m, n, P, k⟩`. -/
theorem encodeAffineInput_converse_bounds {m n : ℕ} (k : ℕ)
    (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m)) :
    let w := encodeAffineInput ⟨m, n, P, k⟩
    2 ≤ w.length ∧
    m ≤ w.length ∧ n ≤ w.length ∧ k < 2 ^ w.length ∧
    (∀ i, Markov.Fits w.length (tableM P i)) ∧
    (∀ i, Markov.Fits w.length (tableW P i)) ∧
    AffineThreshold.Level.Fits (tableM P) w.length ∧
    AffineThreshold.Level.Fits (tableW P) w.length := by
  intro w
  have hw2 : 2 ≤ w.length := by
    simp only [w, encodeAffineInput, length_pair]; omega
  have hm : m ≤ w.length := by
    simp only [w, encodeAffineInput, length_pair, length_unary]; omega
  have hn : n ≤ w.length := by
    simp only [w, encodeAffineInput, length_pair, length_unary]; omega
  have hk_len : (encodeNat k).length ≤ w.length := by
    simp only [w, encodeAffineInput, length_pair]; omega
  have hk : k < 2 ^ w.length :=
    (lt_two_pow_length_encodeNat k).trans_le (Nat.pow_le_pow_right (by decide) hk_len)
  have hM_len : (encodeMatrixList encodeRat (fun i j => P.F (Pi.single j 1) i)).length ≤ w.length := by
    simp only [w, encodeAffineInput, length_pair]; omega
  have hu_len : (encodeList encodeRat (List.ofFn P.u)).length ≤ w.length := by
    simp only [w, encodeAffineInput, length_pair]; omega
  have hG_len : (encodeMatrixList encodeRat (fun i j => P.G i (Pi.single j 1))).length ≤ w.length := by
    simp only [w, encodeAffineInput, length_pair]; omega
  have hb_len : (encodeList encodeRat (List.ofFn P.b)).length ≤ w.length := by
    simp only [w, encodeAffineInput, length_pair]; omega
  have hM : ∀ i, Markov.Fits w.length (tableM P i) := by
    rintro ⟨i, j⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [tableM, Markov.M] using fits_one_of_pos (by omega)
      · simpa [tableM, Markov.M] using fits_zero_of_pos (by omega)
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · have hmem : P.u i ∈ List.ofFn P.u := by rw [List.mem_ofFn]; exact ⟨i, rfl⟩
        have hle := (mem_length_le_encodeList (enc := encodeRat) hmem).trans hu_len
        simpa [tableM, Markov.M] using fits_of_length_encodeRat_le hle
      · have hle := (mem_length_le_encodeMatrixList
            (enc := encodeRat) (fun i j => P.F (Pi.single j 1) i) i j).trans hM_len
        simpa [tableM, Markov.M] using fits_of_length_encodeRat_le hle
  have hW : ∀ i, Markov.Fits w.length (tableW P i) := by
    rintro ⟨i, j⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · have hmem : P.b i ∈ List.ofFn P.b := by rw [List.mem_ofFn]; exact ⟨i, rfl⟩
      have hle := (mem_length_le_encodeList (enc := encodeRat) hmem).trans hb_len
      simpa [tableW, Markov.W, fits_neg_iff] using fits_of_length_encodeRat_le hle
    · have hle := (mem_length_le_encodeMatrixList
          (enc := encodeRat) (fun i j => P.G i (Pi.single j 1)) i j).trans hG_len
      simpa [tableW, Markov.W] using fits_of_length_encodeRat_le hle
  have hLM : AffineThreshold.Level.Fits (tableM P) w.length := fun i =>
    ⟨(hM i).2.le, (hM i).1.le⟩
  have hLW : AffineThreshold.Level.Fits (tableW P) w.length := fun i =>
    ⟨(hW i).2.le, (hW i).1.le⟩
  exact ⟨hw2, hm, hn, hk, hM, hW, hLM, hLW⟩

/-! ## 3. Canonical Serializer for `MarkovInput` -/

/-- Bundled Markov hitting instance with binary horizon `N`. -/
abbrev MarkovInput := Σ d l : ℕ, MarkovEmbed.Instance d l × ℕ

/-- Canonical self-delimiting binary serializer for `MarkovInput`. -/
def encodeMarkovInput (X : MarkovInput) : Word :=
  let d := X.1
  let l := X.2.1
  let L := X.2.2.1
  let N := X.2.2.2
  pair (unary d)
    (pair (unary l)
      (pair (encodeNat N)
        (pair (encodeMatrixList encodeRat L.P)
          (pair (encodeList encodeRat (List.ofFn L.p))
            (pair (encodeList encodeNat (List.ofFn fun i : Fin l => (L.a i).val))
              (encodeList encodeNat (List.ofFn fun i : Fin l => (L.c i).val)))))))

/-- Total inverse decoder for `encodeMarkovInput`. -/
def decodeMarkovInput (w : Word) : Option MarkovInput :=
  match unpair w with
  | some (wd, r1) =>
    match decodeUnary wd, unpair r1 with
    | some d, some (wl, r2) =>
      match decodeUnary wl, unpair r2 with
      | some l, some (wN, r3) =>
        match decodeNat wN, unpair r3 with
        | some N, some (wP, r4) =>
          match decodeMatrixList d d decodeRat wP, unpair r4 with
          | some P, some (wp, r5) =>
            match decodeList decodeRat wp, unpair r5 with
            | some lp, some (wa, wc) =>
              match decodeList decodeNat wa, decodeList decodeNat wc with
              | some la, some lc =>
                if hp : lp.length = d then
                  if ha : la.length = l then
                    if hc : lc.length = l then
                      if hab : (∀ i : Fin l, la[i.val]'(ha ▸ i.isLt) < d ∧
                          lc[i.val]'(hc ▸ i.isLt) < d) then
                        let L : MarkovEmbed.Instance d l :=
                          { P := Matrix.of P
                            p := fun i => lp[i.val]'(hp ▸ i.isLt)
                            a := fun i => ⟨la[i.val]'(ha ▸ i.isLt), (hab i).1⟩
                            c := fun i => ⟨lc[i.val]'(hc ▸ i.isLt), (hab i).2⟩ }
                        some ⟨d, l, L, N⟩
                      else none
                    else none
                  else none
                else none
              | _, _ => none
            | _, _ => none
          | _, _ => none
        | _, _ => none
      | _, _ => none
    | _, _ => none
  | none => none

@[simp] theorem decodeMarkovInput_encodeMarkovInput (X : MarkovInput) :
    decodeMarkovInput (encodeMarkovInput X) = some X := by
  rcases X with ⟨d, l, L, N⟩
  unfold decodeMarkovInput encodeMarkovInput
  simp only [unpair_pair, decodeUnary_unary, decodeNat_encodeNat,
    decodeMatrixList_encodeMatrixList decodeRat_encodeRat,
    decodeList_encodeList decodeRat_encodeRat,
    decodeList_encodeList decodeNat_encodeNat]
  have hp : (List.ofFn L.p).length = d := List.length_ofFn
  have ha : (List.ofFn fun i : Fin l => (L.a i).val).length = l := List.length_ofFn
  have hc : (List.ofFn fun i : Fin l => (L.c i).val).length = l := List.length_ofFn
  rw [dif_pos (by simp), dif_pos (by simp), dif_pos (by simp), dif_pos (by intro i; simp [(L.a i).isLt, (L.c i).isLt])]
  congr 2
  ext1
  · rfl
  · refine heq_of_eq ?_
    ext1
    · rcases L with ⟨LP, Lp, La, Lc⟩
      dsimp only
      congr 1
      · funext i; simp
      · funext i; simp
      · funext i; simp
    · rfl

theorem decodeMarkovInput_eq_some_iff (w : Word) (X : MarkovInput) :
    decodeMarkovInput w = some X ↔ w = encodeMarkovInput X := by
  constructor
  · intro hw
    unfold decodeMarkovInput at hw
    cases hu0 : unpair w with
    | none => simp [hu0] at hw
    | some p0 =>
      rcases p0 with ⟨wd, r1⟩
      simp only [hu0] at hw
      cases hdd : decodeUnary wd with
      | none => simp [hdd] at hw
      | some d =>
        cases hu1 : unpair r1 with
        | none => simp [hdd, hu1] at hw
        | some p1 =>
          rcases p1 with ⟨wl, r2⟩
          simp only [hdd, hu1] at hw
          cases hdl : decodeUnary wl with
          | none => simp [hdl] at hw
          | some l =>
            cases hu2 : unpair r2 with
            | none => simp [hdl, hu2] at hw
            | some p2 =>
              rcases p2 with ⟨wN, r3⟩
              simp only [hdl, hu2] at hw
              cases hdN : decodeNat wN with
              | none => simp [hdN] at hw
              | some N =>
                cases hu3 : unpair r3 with
                | none => simp [hdN, hu3] at hw
                | some p3 =>
                  rcases p3 with ⟨wP, r4⟩
                  simp only [hdN, hu3] at hw
                  cases hdP : decodeMatrixList d d decodeRat wP with
                  | none => simp [hdP] at hw
                  | some P =>
                    cases hu4 : unpair r4 with
                    | none => simp [hdP, hu4] at hw
                    | some p4 =>
                      rcases p4 with ⟨wp, r5⟩
                      simp only [hdP, hu4] at hw
                      cases hdp : decodeList decodeRat wp with
                      | none => simp [hdp] at hw
                      | some lp =>
                        cases hu5 : unpair r5 with
                        | none => simp [hdp, hu5] at hw
                        | some p5 =>
                          rcases p5 with ⟨wa, wc⟩
                          simp only [hdp, hu5] at hw
                          cases hda : decodeList decodeNat wa with
                          | none => simp [hda] at hw
                          | some la =>
                            cases hdc : decodeList decodeNat wc with
                            | none => simp [hda, hdc] at hw
                            | some lc =>
                              simp only [hda, hdc] at hw
                              split at hw
                              · rename_i hp
                                split at hw
                                · rename_i ha
                                  split at hw
                                  · rename_i hc
                                    split at hw
                                    · rename_i hab
                                      obtain rfl := Option.some.inj hw
                                      have hwd := (decodeUnary_eq_some_iff wd d).mp hdd
                                      have hwl := (decodeUnary_eq_some_iff wl l).mp hdl
                                      have hwN := (decodeNat_eq_some_iff wN N).mp hdN
                                      have hwP := (decodeMatrixList_eq_some_iff decodeRat_eq_some_iff wP P).mp hdP
                                      have hwp := (decodeList_eq_some_iff decodeRat_eq_some_iff wp lp).mp hdp
                                      have hwa := (decodeList_eq_some_iff decodeNat_eq_some_iff wa la).mp hda
                                      have hwc := (decodeList_eq_some_iff decodeNat_eq_some_iff wc lc).mp hdc
                                      have hlp : List.ofFn (fun i : Fin d => lp[i.val]'(hp ▸ i.isLt)) = lp :=
                                        list_ofFn_getElem lp hp
                                      have hla : List.ofFn (fun i : Fin l => la[i.val]'(ha ▸ i.isLt)) = la :=
                                        list_ofFn_getElem la ha
                                      have hlc : List.ofFn (fun i : Fin l => lc[i.val]'(hc ▸ i.isLt)) = lc :=
                                        list_ofFn_getElem lc hc
                                      have hP_of : (Matrix.of P : Fin d → Fin d → ℚ) = P := rfl
                                      unfold encodeMarkovInput
                                      dsimp only
                                      rw [hP_of, hlp, hla, hlc, ← hwd, ← hwl, ← hwN, ← hwP, ← hwp,
                                        ← hwa, ← hwc, ← pair_of_unpair hu5, ← pair_of_unpair hu4,
                                        ← pair_of_unpair hu3, ← pair_of_unpair hu2,
                                        ← pair_of_unpair hu1, ← pair_of_unpair hu0]
                                    · simp at hw
                                  · simp at hw
                                · simp at hw
                              · simp at hw
  · rintro rfl
    exact decodeMarkovInput_encodeMarkovInput X

theorem encodeMarkovInput_injective : Function.Injective encodeMarkovInput := by
  intro a b h
  have hd := congrArg decodeMarkovInput h
  simpa using hd

/-- Explicit polynomial bounding `(encodeMarkovInput ⟨d, l, L, N⟩).length` in `(D + s + u)`
when `d, l ≤ D`, `L.fitsBits s`, `∀ i, (L.a i).val < 2^D ∧ (L.c i).val < 2^D`, and `N < 2^u`. -/
noncomputable def markovSizePoly : Polynomial ℕ :=
  Polynomial.C 4 * Polynomial.X + Polynomial.C 14 +
    Polynomial.C 2 * (Polynomial.X + Polynomial.C 1) +
    Polynomial.C 4 * (Polynomial.X * (Polynomial.C 2 * (Polynomial.X *
      (Polynomial.C 2 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 7) + Polynomial.C 2)) +
      Polynomial.C 2)) +
    Polynomial.C 4 * (Polynomial.X * (Polynomial.C 2 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 7) +
      Polynomial.C 2)) +
    Polynomial.C 6 * (Polynomial.X * (Polynomial.C 2 * (Polynomial.X + Polynomial.C 1) + Polynomial.C 2))

theorem length_encodeMarkovInput_le_poly {d l N D s u : ℕ}
    (L : MarkovEmbed.Instance d l)
    (hd : d ≤ D) (hl : l ≤ D)
    (hbits : L.fitsBits s) (hN : N < 2 ^ u) :
    (encodeMarkovInput ⟨d, l, L, N⟩).length ≤ markovSizePoly.eval (D + s + u) := by
  set E := D + s + u
  have hdE : d ≤ E := hd.trans (by omega)
  have hlE : l ≤ E := hl.trans (by omega)
  have hP_fits : ∀ i j : Fin d, (encodeRat (L.P i j)).length ≤ 3 * E + 7 := fun i j =>
    (length_encodeRat_le_of_fits (hbits.1 i j)).trans (by omega)
  have hp_fits : ∀ q ∈ List.ofFn L.p, (encodeRat q).length ≤ 3 * E + 7 := by
    intro q hq
    rw [List.mem_ofFn] at hq
    obtain ⟨i, rfl⟩ := hq
    exact (length_encodeRat_le_of_fits (hbits.2 i)).trans (by omega)
  have ha_fits : ∀ x ∈ List.ofFn (fun i : Fin l => (L.a i).val), (encodeNat x).length ≤ E + 1 := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    have hlt : (L.a i).val < 2 ^ E := (L.a i).isLt.trans_le
      ((Nat.lt_two_pow_self (n := d)).le.trans (Nat.pow_le_pow_right (by decide) hdE))
    exact length_encodeNat_le_of_lt hlt
  have hc_fits : ∀ x ∈ List.ofFn (fun i : Fin l => (L.c i).val), (encodeNat x).length ≤ E + 1 := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    have hlt : (L.c i).val < 2 ^ E := (L.c i).isLt.trans_le
      ((Nat.lt_two_pow_self (n := d)).le.trans (Nat.pow_le_pow_right (by decide) hdE))
    exact length_encodeNat_le_of_lt hlt
  have hP_len : (encodeMatrixList encodeRat L.P).length ≤
      E * (2 * (E * (2 * (3 * E + 7) + 2)) + 2) :=
    (length_encodeMatrixList_le L.P hP_fits).trans
      (Nat.mul_le_mul hdE (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_right _ hdE)) 2))
  have hp_len : (encodeList encodeRat (List.ofFn L.p)).length ≤ E * (2 * (3 * E + 7) + 2) := by
    have h1 := length_encodeList_le hp_fits
    rw [List.length_ofFn] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hdE)
  have ha_len : (encodeList encodeNat (List.ofFn fun i : Fin l => (L.a i).val)).length ≤
      E * (2 * (E + 1) + 2) := by
    have h1 := length_encodeList_le ha_fits
    rw [List.length_ofFn] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hlE)
  have hc_len : (encodeList encodeNat (List.ofFn fun i : Fin l => (L.c i).val)).length ≤
      E * (2 * (E + 1) + 2) := by
    have h1 := length_encodeList_le hc_fits
    rw [List.length_ofFn] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hlE)
  have hN_len : (encodeNat N).length ≤ E + 1 :=
    (length_encodeNat_le_of_lt hN).trans (by omega)
  unfold encodeMarkovInput
  simp only [length_pair, length_unary, markovSizePoly, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Converse bit-width bounds extracted directly from `w = encodeMarkovInput ⟨d, l, L, N⟩`. -/
theorem encodeMarkovInput_converse_bounds {d l N : ℕ} (L : MarkovEmbed.Instance d l) :
    let w := encodeMarkovInput ⟨d, l, L, N⟩
    2 ≤ w.length ∧
    d ≤ w.length ∧ l ≤ w.length ∧ N < 2 ^ w.length ∧
    L.fitsBits w.length := by
  intro w
  have hw2 : 2 ≤ w.length := by
    simp only [w, encodeMarkovInput, length_pair]; omega
  have hd : d ≤ w.length := by
    simp only [w, encodeMarkovInput, length_pair, length_unary]; omega
  have hl : l ≤ w.length := by
    simp only [w, encodeMarkovInput, length_pair, length_unary]; omega
  have hN_len : (encodeNat N).length ≤ w.length := by
    simp only [w, encodeMarkovInput, length_pair]; omega
  have hN : N < 2 ^ w.length :=
    (lt_two_pow_length_encodeNat N).trans_le (Nat.pow_le_pow_right (by decide) hN_len)
  have hP_len : (encodeMatrixList encodeRat L.P).length ≤ w.length := by
    simp only [w, encodeMarkovInput, length_pair]; omega
  have hp_len : (encodeList encodeRat (List.ofFn L.p)).length ≤ w.length := by
    simp only [w, encodeMarkovInput, length_pair]; omega
  have hP : ∀ i j, Markov.Fits w.length (L.P i j) := fun i j =>
    fits_of_length_encodeRat_le ((mem_length_le_encodeMatrixList (enc := encodeRat) L.P i j).trans hP_len)
  have hp : ∀ i, Markov.Fits w.length (L.p i) := fun i => by
    have hmem : L.p i ∈ List.ofFn L.p := by rw [List.mem_ofFn]; exact ⟨i, rfl⟩
    exact fits_of_length_encodeRat_le ((mem_length_le_encodeList (enc := encodeRat) hmem).trans hp_len)
  exact ⟨hw2, hd, hl, hN, ⟨hP, hp⟩⟩

/-! ## 4. Theorem 50: Time, Depth, and Bounded-Substochastic Normalization -/

/-- Rational affine runtime threshold language (`1 ≤ k ∧ P.Time k`). -/
def affineTimeRatLang : Lang :=
  fun w => ∃ (m n : ℕ) (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m)) (k : ℕ),
    decodeAffineInput w = some ⟨m, n, P, k⟩ ∧ 1 ≤ k ∧ P.Time k

/-- Real affine runtime threshold language (`1 ≤ k ∧ (castLoop ℝ P).Time k`). -/
def affineTimeRealLang : Lang :=
  fun w => ∃ (m n : ℕ) (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m)) (k : ℕ),
    decodeAffineInput w = some ⟨m, n, P, k⟩ ∧ 1 ≤ k ∧ (castLoop ℝ P).Time k

/-- Rational affine depth threshold language (`1 ≤ k ∧ P.Depth k`). -/
def affineDepthRatLang : Lang :=
  fun w => ∃ (m n : ℕ) (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m)) (k : ℕ),
    decodeAffineInput w = some ⟨m, n, P, k⟩ ∧ 1 ≤ k ∧ P.Depth k

/-- Real affine depth threshold language (`1 ≤ k ∧ (castLoop ℝ P).Depth k`). -/
def affineDepthRealLang : Lang :=
  fun w => ∃ (m n : ℕ) (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m)) (k : ℕ),
    decodeAffineInput w = some ⟨m, n, P, k⟩ ∧ 1 ≤ k ∧ (castLoop ℝ P).Depth k

/-- Bounded state coordinates, substochastic linear update, and `TimeGap k` promise. -/
def IsBoundedSubstochastic {m n : ℕ} (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m)) (k : ℕ) :
    Prop :=
  (∀ x, (∀ i, P.b i ≤ P.G i x) → ∀ j, 0 ≤ x j ∧ x j ≤ max 1 (k : ℚ)) ∧
  (∀ i j, 0 ≤ P.F (Pi.single j 1) i) ∧
  (∀ i, (∑ j, P.F (Pi.single j 1) i) ≤ 1) ∧
  P.TimeGap k

/-- Normalized bounded-substochastic affine runtime threshold language. -/
def affineBoundedSubstochasticLang : Lang :=
  fun w => ∃ (m n : ℕ) (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m)) (k : ℕ),
    decodeAffineInput w = some ⟨m, n, P, k⟩ ∧ 1 ≤ k ∧ IsBoundedSubstochastic P k ∧ P.Time k

/-- Domain equivalence for affine runtime threshold over `ℚ` and `ℝ`. -/
theorem affineTimeRatLang_eq_real : affineTimeRatLang = affineTimeRealLang := by
  funext w
  apply propext
  constructor <;> rintro ⟨m, n, P, k, hw, hk, ht⟩
  · exact ⟨m, n, P, k, hw, hk, (time_castLoop ℝ P k).mpr ht⟩
  · exact ⟨m, n, P, k, hw, hk, (time_castLoop ℝ P k).mp ht⟩

/-- Domain equivalence for affine depth threshold over `ℚ` and `ℝ`. -/
theorem affineDepthRatLang_eq_real : affineDepthRatLang = affineDepthRealLang := by
  funext w
  apply propext
  constructor <;> rintro ⟨m, n, P, k, hw, hk, hd⟩
  · exact ⟨m, n, P, k, hw, hk, (depth_realLoop P hk).mpr hd⟩
  · exact ⟨m, n, P, k, hw, hk, (depth_realLoop P hk).mp hd⟩

/-- Helper: `Loop.numbered` preserves `Depth k` over any ordered field. -/
theorem loop_depth_numbered {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup X] [Module K X] {m n : ℕ}
    (Q : AffineThreshold.Loop K X I) (e : Chart K X (Fin n)) (r : Fin m ≃ I) (k : ℕ) :
    (Q.numbered e r).Depth k ↔ Q.Depth k := by
  constructor
  · rintro ⟨a, b, rk⟩
    refine ⟨fun i => (a i).comp e.toLinearMap, b, fun x y hxy => ?_⟩
    exact rk (e x) (e y) ((Q.numbered_edge e r x y).mpr hxy)
  · rintro ⟨a, b, rk⟩
    refine ⟨fun i => (a i).comp e.symm.toLinearMap, b, fun x y hxy => ?_⟩
    have hxy' : Q.Edge (e.symm x) (e.symm y) := by
      rw [← Q.numbered_edge e r]
      simpa only [LinearEquiv.apply_symm_apply] using hxy
    exact rk (e.symm x) (e.symm y) hxy'

/-- Explicit `compileToTime` map (`flatten (P.toTime k)`) for Theorem 50. -/
noncomputable def compileToTime (w : Word) : Word :=
  match decodeAffineInput w with
  | some ⟨m, n, P, k⟩ =>
    if 1 ≤ k then encodeAffineInput ⟨m + 4, n + 2, flatten (P.toTime k), k⟩
    else []
  | none => []

theorem decodeAffineInput_nil : decodeAffineInput [] = none := by
  simp [decodeAffineInput, unpair]

theorem compileToTime_correct (w : Word) :
    affineDepthRatLang w ↔ affineTimeRatLang (compileToTime w) := by
  unfold compileToTime
  cases hw : decodeAffineInput w with
  | none =>
    simp only [affineDepthRatLang, affineTimeRatLang, hw, decodeAffineInput_nil]
    constructor
    · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad
    · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad
  | some X =>
    rcases X with ⟨m, n, P, k⟩
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte, affineDepthRatLang, affineTimeRatLang]
      constructor
      · rintro ⟨m', n', P', k', hdec, _, hd⟩
        rw [hw] at hdec
        cases Option.some.inj hdec
        refine ⟨m + 4, n + 2, flatten (P.toTime k), k, decodeAffineInput_encodeAffineInput _, hk, ?_⟩
        rw [flatten_time]
        exact (P.toTime_iff (columns ℚ (Fin n)) hk).mpr hd
      · rintro ⟨m', n', P', k', hdec, _, ht⟩
        rw [decodeAffineInput_encodeAffineInput] at hdec
        cases Option.some.inj hdec
        refine ⟨m, n, P, k, hw, hk, ?_⟩
        rw [flatten_time] at ht
        exact (P.toTime_iff (columns ℚ (Fin n)) hk).mp ht
    · simp only [hk, ↓reduceIte, affineDepthRatLang, affineTimeRatLang, decodeAffineInput_nil]
      constructor
      · rintro ⟨m', n', P', k', hdec, hk', _⟩
        rw [hw] at hdec
        cases Option.some.inj hdec
        exact absurd hk' hk
      · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad

noncomputable def theorem50ToTimePoly : Polynomial ℕ :=
  affineSizePoly.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 5)

theorem length_compileToTime_le (w : Word) :
    (compileToTime w).length ≤ theorem50ToTimePoly.eval w.length := by
  unfold compileToTime
  cases hw : decodeAffineInput w with
  | none => simp
  | some X =>
    rcases X with ⟨m, n, P, k⟩
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]
      have hw_eq : w = encodeAffineInput ⟨m, n, P, k⟩ := (decodeAffineInput_eq_some_iff w _).mp hw
      have hconv := encodeAffineInput_converse_bounds k P
      rw [← hw_eq] at hconv
      obtain ⟨_, hm, hn, hk_lt, hM, hW, _⟩ := hconv
      have hM' := clock_M_fits P k hM
      have hW' := clock_W_fits P hk_lt hW
      have hk_lt' : k < 2 ^ (w.length + 1) :=
        hk_lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      have hlen := length_encodeAffineInput_le_poly (flatten (P.toTime k))
        (show m + 4 ≤ w.length + 4 by omega) (show n + 2 ≤ w.length + 4 by omega)
        hk_lt' hM' hW'
      refine hlen.trans ?_
      rw [theorem50ToTimePoly, Polynomial.eval_comp]
      apply monotone_eval_nat affineSizePoly
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · simp [hk]

/-- Coordinate chart flattening `(ClockState n × ℚ)` to `Fin (n + 3) → ℚ`. -/
def depthChart (n : ℕ) : Chart ℚ (ClockState n × ℚ) (Fin (n + 3)) where
  toFun z := append (n + 2) (pack n z.1, z.2)
  invFun y := (unpack n (strip (n + 2) y).1, (strip (n + 2) y).2)
  left_inv z := by
    change (unpack n (strip (n + 2) (append (n + 2) (pack n z.1, z.2))).1,
      (strip (n + 2) (append (n + 2) (pack n z.1, z.2))).2) = z
    rw [strip_append, unpack_pack]
  right_inv y := by
    change append (n + 2) (pack n (unpack n (strip (n + 2) y).1), (strip (n + 2) y).2) = y
    rw [pack_unpack]
    exact append_strip y
  map_add' x y := by
    change append (n + 2) (pack n (x.1 + y.1), x.2 + y.2) = _
    rw [map_add]
    exact map_add (append (n + 2)) (pack n x.1, x.2) (pack n y.1, y.2)
  map_smul' a x := by
    change append (n + 2) (pack n (a • x.1), a * x.2) = _
    rw [map_smul]
    exact map_smul (append (n + 2)) a (pack n x.1, x.2)

private def optionEquivSumUnit (α : Type) : Option α ≃ α ⊕ Unit where
  toFun
    | some a => .inl a
    | none => .inr ()
  invFun
    | .inl a => some a
    | .inr () => none
  left_inv
    | some _ => rfl
    | none => rfl
  right_inv
    | .inl _ => rfl
    | .inr () => rfl

/-- Guard index numbering for `P.toDepth k`. -/
def depthGuards (m : ℕ) : Option (ClockIndex m) ≃ Fin (m + 5) :=
  (((Equiv.optionCongr (guards m)).trans (optionEquivSumUnit (Fin (m + 4)))).trans
    (Equiv.sumCongr (Equiv.refl (Fin (m + 4))) finOneEquiv.symm)).trans finSumFinEquiv

/-- Flattened column-vector affine loop for `P.toDepth k`. -/
def flattenDepth {m n : ℕ} (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m)) (k : ℕ) :
    AffineThreshold.Loop ℚ (Fin (n + 3) → ℚ) (Fin (m + 5)) :=
  (P.toDepth k).numbered (depthChart n) (depthGuards m).symm

theorem flattenDepth_depth_iff {m n k : ℕ}
    (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m)) (hk : 1 ≤ k) :
    (flattenDepth P k).Depth k ↔ P.Time k :=
  (loop_depth_numbered (P.toDepth k) (depthChart n) (depthGuards m).symm k).trans
    (P.toDepth_iff (columns ℚ (Fin n)) hk)

private theorem plus_one_fits {s : ℕ} {x : ℚ} (h : Markov.Fits s x) :
    Markov.Fits (s + 1) (x + 1) := by
  have h1 : x + 1 = ((x.num + x.den : ℤ) : ℚ) / (x.den : ℚ) := by
    have hd : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
    field_simp [hd]
    rw [add_mul, one_mul, mul_comm x (x.den : ℚ), Rat.den_mul_eq_num, Int.cast_add, Int.cast_natCast]
  obtain ⟨hnum, hden⟩ := rat_parts_le_of_eq_div (Int.natCast_ne_zero.mpr x.den_nz) h1
  have hnum_lt : (x.num + (x.den : ℤ)).natAbs < 2 ^ (s + 1) := by
    have ha := h.1
    have hb := h.2
    rw [pow_succ]
    omega
  have hden_lt : (x.den : ℤ).natAbs < 2 ^ (s + 1) := by
    have hb := h.2
    rw [pow_succ]
    omega
  exact ⟨hnum.trans_lt hnum_lt, hden.trans_lt hden_lt⟩

private theorem depthChart_symm_data {n : ℕ} (j : Fin n) :
    (depthChart n).symm (Pi.single j.castSucc.castSucc.castSucc 1) =
      (((Pi.single j 1, 0), 0), 0) := by
  apply (depthChart n).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun l => ?_) i) i) i
  all_goals simp [depthChart, append, pack, Pi.single_apply, Fin.ext_iff]
  all_goals omega

private theorem depthChart_symm_scale (n : ℕ) :
    (depthChart n).symm (Pi.single (Fin.last n).castSucc.castSucc 1) = (((0, 1), 0), 0) := by
  apply (depthChart n).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun l => ?_) i) i) i
  all_goals simp [depthChart, append, pack, Pi.single_apply, Fin.ext_iff]
  all_goals omega

private theorem depthChart_symm_clock (n : ℕ) :
    (depthChart n).symm (Pi.single (Fin.last (n + 1)).castSucc 1) = (((0, 0), 1), 0) := by
  apply (depthChart n).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun l => ?_) i) i) i
  all_goals simp [depthChart, append, pack, Pi.single_apply, Fin.ext_iff]
  all_goals omega

private theorem depthChart_symm_lift (n : ℕ) :
    (depthChart n).symm (Pi.single (Fin.last (n + 2)) 1) = (((0, 0), 0), 1) := by
  apply (depthChart n).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  refine Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun i => Fin.lastCases ?_ (fun l => ?_) i) i) i
  all_goals simp [depthChart, append, pack, Pi.single_apply, Fin.ext_iff]
  all_goals omega

private theorem depthChart_fits {n s : ℕ} {z : ClockState n × ℚ}
    (hdata : ∀ i, Markov.Fits s (z.1.1.1 i)) (hscale : Markov.Fits s z.1.1.2)
    (hclock : Markov.Fits s z.1.2) (hlift : Markov.Fits s z.2) (i : Fin (n + 3)) :
    Markov.Fits s (depthChart n z i) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [depthChart, append] using hlift
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · simpa [depthChart, append, pack] using hclock
    · refine Fin.lastCases ?_ (fun r => ?_) l
      · simpa [depthChart, append, pack] using hscale
      · simpa [depthChart, append, pack] using hdata r

theorem flattenDepth_M_fits {m n k s : ℕ}
    (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m))
    (hs : 1 ≤ s) (hM : ∀ i, Markov.Fits s (tableM P i)) :
    ∀ i, Markov.Fits (s + 1) (tableM (flattenDepth P k) i) := by
  have h0 : Markov.Fits (s + 1) 0 := fits_zero_of_pos (Nat.succ_pos s)
  have h1 : Markov.Fits (s + 1) 1 := fits_one_of_pos (Nat.succ_pos s)
  have h2 : Markov.Fits (s + 1) 2 := by
    have hpow : 2 < 2 ^ (s + 1) := by
      calc (2 : ℕ) < 2 ^ 2 := by decide
        _ ≤ 2 ^ (s + 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa [Markov.Fits] using hpow
  rintro ⟨i, j⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · cases j using Fin.lastCases <;> simp [tableM, Markov.M, h0, h1]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [tableM, Markov.M, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last]
      change Markov.Fits (s + 1) (depthChart n (0 : ClockState n × ℚ) i)
      rw [map_zero]
      exact h0
    · simp only [tableM, Markov.M, Matrix.of_apply, Fin.snoc_castSucc]
      change Markov.Fits (s + 1) (depthChart n ((P.toDepth k).F ((depthChart n).symm (Pi.single j 1))) i)
      have hu (l : Fin n) : Markov.Fits (s + 1) (P.u l) :=
        fits_mono (Nat.le_succ s) (by simpa [tableM, Markov.M] using hM (l.castSucc, Fin.last n))
      have hf (l r : Fin n) : Markov.Fits s (P.F (Pi.single r 1) l) := by
        simpa [tableM, Markov.M] using hM (l.castSucc, r.castSucc)
      have hF_eq : ∀ z : ClockState n × ℚ,
          (P.toDepth k).F z = (((P.F z.1.1.1 + z.1.1.2 • P.u + z.1.1.1, z.1.1.2 + z.1.1.2),
            z.1.2 + z.2 + z.1.2), z.2 + z.2) := by
        intro z
        simp only [Loop.toDepth, Loop.lift, Loop.clock, Loop.homogeneous, one_mul]
        ext <;> simp <;> ring
      rw [hF_eq]
      refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [depthChart_symm_lift]
        simp only [map_zero, zero_smul, add_zero, zero_add, show (1 + 1 : ℚ) = 2 by norm_num]
        exact depthChart_fits (fun _ => h0) h0 h1 h2 i
      · refine Fin.lastCases ?_ (fun j => ?_) j
        · rw [depthChart_symm_clock]
          simp only [map_zero, zero_smul, add_zero, show (1 + 1 : ℚ) = 2 by norm_num]
          exact depthChart_fits (fun _ => h0) h0 h2 h0 i
        · refine Fin.lastCases ?_ (fun r => ?_) j
          · rw [depthChart_symm_scale]
            simp only [map_zero, one_smul, zero_add, add_zero, show (1 + 1 : ℚ) = 2 by norm_num]
            exact depthChart_fits hu h2 h0 h0 i
          · rw [depthChart_symm_data]
            simp only [zero_smul, add_zero]
            refine depthChart_fits (fun l => ?_) h0 h0 h0 i
            simp only [Pi.add_apply, Pi.single_apply]
            split
            · exact plus_one_fits (hf l r)
            · rw [add_zero]; exact fits_mono (Nat.le_succ s) (hf l r)

theorem flattenDepth_W_fits {m n k s : ℕ}
    (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m))
    (hs : 1 ≤ s) (hk : k < 2 ^ s) (hW : ∀ i, Markov.Fits s (tableW P i)) :
    ∀ i, Markov.Fits (s + 1) (tableW (flattenDepth P k) i) := by
  have h0 : Markov.Fits (s + 1) 0 := fits_zero_of_pos (Nat.succ_pos s)
  have h1 : Markov.Fits (s + 1) 1 := fits_one_of_pos (Nat.succ_pos s)
  have hn1 : Markov.Fits (s + 1) (-1) := fits_neg_iff.mpr h1
  have hk_fits : Markov.Fits (s + 1) (k : ℚ) := by
    have hlt : k < 2 ^ (s + 1) := hk.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have h1lt : 1 < 2 ^ (s + 1) := Nat.one_lt_two_pow (by omega)
    simpa [Markov.Fits, h1lt] using hlt
  rintro ⟨i, j⟩
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [tableW, Markov.W, Fin.snoc_last, flattenDepth, Loop.numbered]
    rcases (depthGuards m).symm i with _ | _
    · simp [Loop.toDepth, Loop.lift, hn1]
    · simp [Loop.toDepth, Loop.lift, h0]
  · simp only [tableW, Markov.W, Fin.snoc_castSucc, flattenDepth, Loop.numbered,
      LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hb (l : Fin m) : Markov.Fits (s + 1) (P.b l) :=
      fits_mono (Nat.le_succ s) (fits_neg_iff.mp (by simpa [tableW, Markov.W] using hW (l, Fin.last n)))
    have hnb (l : Fin m) : Markov.Fits (s + 1) (-P.b l) := fits_neg_iff.mpr (hb l)
    have hg (l : Fin m) (r : Fin n) : Markov.Fits (s + 1) (P.G l (Pi.single r 1)) :=
      fits_mono (Nat.le_succ s) (by simpa [tableW, Markov.W] using hW (l, r.castSucc))
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun r => ?_) j) j) j
    · rw [depthChart_symm_lift]
      rcases (depthGuards m).symm i with _ | j'
      · simp [Loop.toDepth, Loop.lift, Loop.sndL, h1]
      · rcases j' with l | ⟨_|_, _|_⟩ <;>
          simp [Loop.toDepth, Loop.lift, Loop.clock, Loop.homogenizedGuard, Loop.fstL, Loop.sndL]
        all_goals first | exact h0 | exact h1 | exact hk_fits
    · rw [depthChart_symm_clock]
      rcases (depthGuards m).symm i with _ | j'
      · simp [Loop.toDepth, Loop.lift, Loop.sndL, h0]
      · rcases j' with l | ⟨_|_, _|_⟩ <;>
          simp [Loop.toDepth, Loop.lift, Loop.clock, Loop.homogenizedGuard, Loop.fstL, Loop.sndL]
        all_goals first | exact h0 | exact h1
    · rw [depthChart_symm_scale]
      rcases (depthGuards m).symm i with _ | j'
      · simp [Loop.toDepth, Loop.lift, Loop.sndL, h0]
      · rcases j' with l | ⟨_|_, _|_⟩ <;>
          simp [Loop.toDepth, Loop.lift, Loop.clock, Loop.homogenizedGuard, Loop.fstL, Loop.sndL]
        all_goals first | exact h0 | exact h1 | exact hnb _
    · rw [depthChart_symm_data]
      rcases (depthGuards m).symm i with _ | j'
      · simp [Loop.toDepth, Loop.lift, Loop.sndL, h0]
      · rcases j' with l | ⟨_|_, _|_⟩ <;>
          simp [Loop.toDepth, Loop.lift, Loop.clock, Loop.homogenizedGuard, Loop.fstL, Loop.sndL]
        all_goals first | exact h0 | exact hg _ _

/-- Explicit `compileToDepth` map (`flattenDepth P k`) for Theorem 50. -/
def compileToDepth (w : Word) : Word :=
  match decodeAffineInput w with
  | some ⟨m, n, P, k⟩ =>
    if 1 ≤ k then encodeAffineInput ⟨m + 5, n + 3, flattenDepth P k, k⟩
    else []
  | none => []

theorem compileToDepth_correct (w : Word) :
    affineTimeRatLang w ↔ affineDepthRatLang (compileToDepth w) := by
  unfold compileToDepth
  cases hw : decodeAffineInput w with
  | none =>
    simp only [affineTimeRatLang, affineDepthRatLang, hw, decodeAffineInput_nil]
    constructor
    · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad
    · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad
  | some X =>
    rcases X with ⟨m, n, P, k⟩
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte, affineTimeRatLang, affineDepthRatLang]
      constructor
      · rintro ⟨m', n', P', k', hdec, _, ht⟩
        rw [hw] at hdec
        cases Option.some.inj hdec
        exact ⟨m + 5, n + 3, flattenDepth P k, k, decodeAffineInput_encodeAffineInput _, hk,
          (flattenDepth_depth_iff P hk).mpr ht⟩
      · rintro ⟨m', n', P', k', hdec, _, hd⟩
        rw [decodeAffineInput_encodeAffineInput] at hdec
        cases Option.some.inj hdec
        exact ⟨m, n, P, k, hw, hk, (flattenDepth_depth_iff P hk).mp hd⟩
    · simp only [hk, ↓reduceIte, affineTimeRatLang, affineDepthRatLang, decodeAffineInput_nil]
      constructor
      · rintro ⟨m', n', P', k', hdec, hk', _⟩
        rw [hw] at hdec
        cases Option.some.inj hdec
        exact absurd hk' hk
      · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad

noncomputable def theorem50ToDepthPoly : Polynomial ℕ :=
  affineSizePoly.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 6)

theorem length_compileToDepth_le (w : Word) :
    (compileToDepth w).length ≤ theorem50ToDepthPoly.eval w.length := by
  unfold compileToDepth
  cases hw : decodeAffineInput w with
  | none => simp
  | some X =>
    rcases X with ⟨m, n, P, k⟩
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]
      have hw_eq : w = encodeAffineInput ⟨m, n, P, k⟩ := (decodeAffineInput_eq_some_iff w _).mp hw
      have hconv := encodeAffineInput_converse_bounds k P
      rw [← hw_eq] at hconv
      obtain ⟨hw2, hm, hn, hk_lt, hM, hW, _⟩ := hconv
      have hM' := flattenDepth_M_fits P (k := k) (by omega) hM
      have hW' := flattenDepth_W_fits P (by omega) hk_lt hW
      have hk_lt' : k < 2 ^ (w.length + 1) :=
        hk_lt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      have hlen := length_encodeAffineInput_le_poly (flattenDepth P k)
        (show m + 5 ≤ w.length + 5 by omega) (show n + 3 ≤ w.length + 5 by omega)
        hk_lt' hM' hW'
      refine hlen.trans ?_
      rw [theorem50ToDepthPoly, Polynomial.eval_comp]
      apply monotone_eval_nat affineSizePoly
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · simp [hk]

/-- Flattened normalized bounded-substochastic affine loop from Theorem 50. -/
noncomputable def normFlat {m n : ℕ} (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m)) (k : ℕ) :
    AffineThreshold.Loop ℚ
      (Fin (Fintype.card (Loop.StateIx (Option (Option (Fin n))))) → ℚ)
      (Fin (Fintype.card (Loop.Index (Fin m ⊕ Bool × Bool) (Option (Option (Fin n)))))) :=
  (P.toBoundedTime (Chart.vector ℚ (Fin n)) k).numbered
    ((Loop.stateChart ℚ (Option (Option (Fin n)))).number (Fintype.equivFin _).symm)
    (Fintype.equivFin _).symm

private theorem chart_number_symm_unit {K X I : Type} [Field K] [AddCommGroup X] [Module K X]
    {N : ℕ} (e : Chart K X I) (q : Fin N ≃ I) (j : Fin N) [DecidableEq I] :
    (e.number q).symm (Pi.single j 1) = e.symm (Pi.single (q j) 1) := by
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  funext t
  have hval := congrFun (LinearEquiv.apply_symm_apply (e.number q) (Pi.single j 1)) (q.symm t)
  change e ((e.number q).symm (Pi.single j 1)) (q (q.symm t)) =
    (Pi.single j (1 : K) : Fin N → K) (q.symm t) at hval
  rw [Equiv.apply_symm_apply] at hval
  rw [hval, Pi.single_apply, Pi.single_apply]
  simp only [Equiv.symm_apply_eq]

private theorem normFlat_spec_aux {m n k N M : ℕ}
    (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m)) (hk : 1 ≤ k)
    (q : Fin N ≃ Loop.StateIx (Option (Option (Fin n))))
    (r : Fin M ≃ Loop.Index (Fin m ⊕ Bool × Bool) (Option (Option (Fin n)))) :
    let e := Chart.vector ℚ (Fin n)
    let Q_flat := (P.toBoundedTime e k).numbered ((Loop.stateChart ℚ (Option (Option (Fin n)))).number q) r
    (Q_flat.Time k ↔ P.Depth k) ∧ IsBoundedSubstochastic Q_flat k := by
  intro e Q_flat
  classical
  let q₀_unused := (0 : ℕ)
  clear q₀_unused
  let Q := P.toBoundedTime e k
  obtain ⟨htime, hgap, hbox, hsub⟩ := P.toBoundedTime_spec e hk
  have hpath : ∀ l, Q_flat.Path l ↔ Q.Path l := fun l => Q.path_numbered _ r l
  have htime' : Q_flat.Time k ↔ P.Depth k := (not_congr (hpath (k + 1))).trans htime
  have hbox' : ∀ x, (∀ i, Q_flat.b i ≤ Q_flat.G i x) →
      ∀ j, 0 ≤ x j ∧ x j ≤ max 1 (k : ℚ) := by
    intro x hx j
    let z := ((Loop.stateChart ℚ (Option (Option (Fin n)))).number q).symm x
    have hz : ∀ i, Q.b i ≤ Q.G i z := by
      intro i
      have hi := hx (r.symm i)
      simpa [Q_flat, Q, Loop.numbered, Equiv.apply_symm_apply] using hi
    have hzj := hbox z hz (q j)
    have hxq : x j = Loop.stateChart ℚ (Option (Option (Fin n))) z (q j) := by
      have hsymm : Loop.stateChart ℚ (Option (Option (Fin n))) z (q j) =
          ((Loop.stateChart ℚ (Option (Option (Fin n)))).number q) z j := rfl
      rw [hsymm, LinearEquiv.apply_symm_apply]
    rwa [hxq]
  have hF_entry : ∀ i j, Q_flat.F (Pi.single j 1) i =
      Sign.coeff Q.updateMatrix (q i) (q j) := by
    intro i j
    have hbase : ((Loop.stateChart ℚ (Option (Option (Fin n)))).number q).symm (Pi.single j 1) =
        (Loop.stateChart ℚ (Option (Option (Fin n)))).symm (Sign.base ℚ (q j)) := by
      rw [chart_number_symm_unit]
      congr 1
      funext l
      simp [Sign.base, Pi.single_apply, eq_comm]
    change Loop.stateChart ℚ _ (Q.F (((Loop.stateChart ℚ _).number q).symm (Pi.single j 1))) (q i) = _
    rw [hbase]
    rfl
  have hsub1 : ∀ i j, 0 ≤ Q_flat.F (Pi.single j 1) i := fun i j => by
    rw [hF_entry]; convert hsub.1 (q i) (q j)
  have hsub2 : ∀ i, (∑ j, Q_flat.F (Pi.single j 1) i) ≤ 1 := fun i => by
    simp_rw [hF_entry]; rw [Equiv.sum_comp q]; convert hsub.2 (q i)
  have hgap' : Q_flat.TimeGap k :=
    ⟨(hpath k).mpr hgap.1, fun h => hgap.2 ((hpath (k + 1 + 1)).mp h)⟩
  exact ⟨htime', hbox', hsub1, hsub2, hgap'⟩

theorem normFlat_spec {m n k : ℕ} (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m)) (hk : 1 ≤ k) :
    ((normFlat P k).Time k ↔ P.Depth k) ∧ IsBoundedSubstochastic (normFlat P k) k :=
  normFlat_spec_aux P hk _ _

private theorem common_den_scaled {I : Type} [Fintype I] {s : ℕ} (f : I → ℚ)
    (hf : ∀ i, Markov.Fits s (f i)) :
    let D := productDen f
    0 < D ∧ D ≤ 2 ^ (s * Fintype.card I) ∧
    ∀ i, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * f i ∧ z.natAbs ≤ 2 ^ (s * Fintype.card I + s) := by
  intro D
  have hDpos : 0 < D := productDen_pos f
  have hDle : D ≤ 2 ^ (s * Fintype.card I) := by
    calc D = ∏ i : I, (f i).den := rfl
      _ ≤ ∏ _i : I, 2 ^ s := Finset.prod_le_prod' fun i _ => (hf i).2.le
      _ = (2 ^ s) ^ Fintype.card I := by simp
      _ = 2 ^ (s * Fintype.card I) := (pow_mul 2 s _).symm
  refine ⟨hDpos, hDle, fun i => ?_⟩
  obtain ⟨z, hz⟩ := productDen_cast f i
  refine ⟨z, hz, ?_⟩
  have habs := productDen_abs f i
  rw [← hz, ← Int.cast_abs, ← Nat.cast_natAbs] at habs
  have hz_le : z.natAbs ≤ D * heightOf f := by exact_mod_cast habs
  have hht : heightOf f ≤ 2 ^ s := Finset.sup_le fun j _ => (hf j).1.le
  rw [pow_add]
  exact hz_le.trans (Nat.mul_le_mul hDle hht)

private theorem ext_ext_symm_unit {n : ℕ} (i : Option (Option (Fin n))) :
    ∃ j : Fin (n + 2),
      ((Chart.vector ℚ (Fin n)).extend.extend).symm (Pi.single i 1) =
        unpack n (Pi.single j 1) := by
  rcases i with _ | (_ | r)
  · refine ⟨Fin.last (n + 1), ?_⟩
    rw [show unpack n (Pi.single (Fin.last (n + 1)) 1) = ((0, 0), 1) by
      simp [unpack, strip]; rfl]
    rfl
  · refine ⟨(Fin.last n).castSucc, ?_⟩
    rw [show unpack n (Pi.single (Fin.last n).castSucc 1) = ((0, 1), 0) by
      simp [unpack, strip]; rfl]
    rfl
  · refine ⟨r.castSucc.castSucc, ?_⟩
    have hu : unpack n (Pi.single r.castSucc.castSucc 1) = ((Pi.single r 1, 0), 0) := by
      simp [unpack, strip, Pi.single_apply]
      funext l; simp [Pi.single_apply]
    rw [hu]
    apply ((Chart.vector ℚ (Fin n)).extend.extend).injective
    rw [LinearEquiv.apply_symm_apply]
    funext t
    rcases t with _ | (_ | t')
    · rfl
    · rfl
    · simp [Chart.extend, Chart.vector, Pi.single_apply, eq_comm]

private theorem ext_ext_coord_pack {n : ℕ} (i : Option (Option (Fin n))) :
    ∃ l : Fin (n + 2), ∀ z : ClockState n,
      ((Chart.vector ℚ (Fin n)).extend.extend) z i = pack n z l := by
  rcases i with _ | (_ | r)
  · exact ⟨Fin.last (n + 1), fun z => by simp [Chart.extend, pack, append]⟩
  · exact ⟨(Fin.last n).castSucc, fun z => by simp [Chart.extend, pack, append]⟩
  · exact ⟨r.castSucc.castSucc, fun z => by simp [Chart.extend, Chart.vector, pack, append]⟩

private theorem toTime_numbered_fits {m n k s : ℕ}
    (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m))
    (hk : k < 2 ^ s) (hM : ∀ i, Markov.Fits s (tableM P i))
    (hW : ∀ i, Markov.Fits s (tableW P i)) :
    let e := (Chart.vector ℚ (Fin n)).extend.extend
    let q₀ := (Fintype.equivFin (Option (Option (Fin n)))).symm
    let r₀ := (Fintype.equivFin (Fin m ⊕ Bool × Bool)).symm
    let P_num := (P.toTime k).numbered (e.number q₀) r₀
    (∀ i, Markov.Fits (s + 1) (tableM P_num i)) ∧
    (∀ i, Markov.Fits (s + 1) (tableW P_num i)) := by
  intro e q₀ r₀ P_num
  have hflatM := clock_M_fits P k hM
  have hflatW := clock_W_fits P hk hW
  have h0 : Markov.Fits (s + 1) 0 := fits_zero_of_pos (Nat.succ_pos s)
  have h1 : Markov.Fits (s + 1) 1 := fits_one_of_pos (Nat.succ_pos s)
  constructor
  · rintro ⟨i, j⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [tableM, Markov.M] using h1
      · simpa [tableM, Markov.M] using h0
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [tableM, Markov.M, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last]
        obtain ⟨l, hl⟩ := ext_ext_coord_pack (q₀ i)
        change Markov.Fits (s + 1) (e (P.toTime k).u (q₀ i))
        rw [hl]
        simpa [tableM, Markov.M, flatten] using hflatM (l.castSucc, Fin.last (n + 2))
      · simp only [tableM, Markov.M, Matrix.of_apply, Fin.snoc_castSucc]
        obtain ⟨l, hl⟩ := ext_ext_coord_pack (q₀ i)
        obtain ⟨j', hj'⟩ := ext_ext_symm_unit (q₀ j)
        have hsymm : ((e.number q₀).symm (Pi.single j 1)) = e.symm (Pi.single (q₀ j) 1) :=
          chart_number_symm_unit e q₀ j
        change Markov.Fits (s + 1) (e ((P.toTime k).F ((e.number q₀).symm (Pi.single j 1))) (q₀ i))
        rw [hsymm, hj', hl]
        simpa [tableM, Markov.M, flatten] using hflatM (l.castSucc, j'.castSucc)
  · rintro ⟨i, j⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [tableW, Markov.W, Fin.snoc_last]
      change Markov.Fits (s + 1) (-((P.toTime k).b (r₀ i)))
      have hi := hflatW (guards m (r₀ i), Fin.last (n + 2))
      simpa [tableW, Markov.W, flatten] using hi
    · simp only [tableW, Markov.W, Fin.snoc_castSucc]
      obtain ⟨j', hj'⟩ := ext_ext_symm_unit (q₀ j)
      have hsymm : ((e.number q₀).symm (Pi.single j 1)) = e.symm (Pi.single (q₀ j) 1) :=
        chart_number_symm_unit e q₀ j
      change Markov.Fits (s + 1) ((P.toTime k).G (r₀ i) ((e.number q₀).symm (Pi.single j 1)))
      rw [hsymm, hj']
      simpa [tableW, Markov.W, flatten] using hflatW (guards m (r₀ i), j'.castSucc)

private theorem nat_add_three_le_pow (n : ℕ) : n + 3 ≤ 2 ^ (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

private theorem stateChart_symm_unit (n : ℕ)
    [DecidableEq (Loop.StateIx (Option (Option (Fin n))))]
    (l : Loop.StateIx (Option (Option (Fin n)))) :
    (Loop.stateChart ℚ (Option (Option (Fin n)))).symm (Pi.single l 1) =
    match l with
    | none => (((0, 0), 0), 1)
    | some none => (((0, 0), 1), 0)
    | some (some none) => (((0, 1), 0), 0)
    | some (some (some u)) => (((Pi.single u 1, 0), 0), 0) := by
  apply (Loop.stateChart ℚ (Option (Option (Fin n)))).injective
  rw [LinearEquiv.apply_symm_apply]
  rcases l with _ | _ | _ | u <;> funext t <;> rcases t with _ | _ | _ | t' <;>
    simp [Loop.stateChart, Chart.extend, Chart.vector, Pi.single_apply, eq_comm]

private theorem normalG_fin10_fits {X I J : Type} [AddCommGroup X] [Module ℚ X]
    (e : Chart ℚ X J) (q : Fin 10)
    (z : Loop.State ℚ J)
    (ht : Loop.tVar z ∈ ({0, 1, -1} : Set ℚ))
    (ha : Loop.aVar z ∈ ({0, 1, -1} : Set ℚ))
    (hd : Loop.dVar z ∈ ({0, 1, -1} : Set ℚ))
    (hh : Loop.height e z ∈ ({0, 1, -1} : Set ℚ))
    (hdisj : (Loop.tVar z = 0 ∧ Loop.aVar z = 0 ∧ Loop.dVar z = 0) ∨
      (Loop.aVar z = 0 ∧ Loop.dVar z = 0 ∧ Loop.height e z = 0) ∨
      (Loop.tVar z = 0 ∧ Loop.dVar z = 0 ∧ Loop.height e z = 0) ∨
      (Loop.tVar z = 0 ∧ Loop.aVar z = 0 ∧ Loop.height e z = 0))
    {b : ℕ} (h0 : Markov.Fits b 0) (h1 : Markov.Fits b 1) (hn1 : Markov.Fits b (-1)) :
    ∀ (P : AffineThreshold.Loop ℚ X I),
      Markov.Fits b (Loop.normalG P e (.inr (.inr q)) z) := by
  intro P
  have hmem : ∀ x : ℚ, x ∈ ({0, 1, -1} : Set ℚ) → Markov.Fits b x := by
    rintro x (rfl | rfl | rfl)
    · exact h0
    · exact h1
    · exact hn1
  have hmem_neg : ∀ x : ℚ, x ∈ ({0, 1, -1} : Set ℚ) → Markov.Fits b (-x) := by
    intro x hx
    exact fits_neg_iff.mpr (hmem x hx)
  change Markov.Fits b (![Loop.tVar, -Loop.tVar, Loop.aVar, -Loop.aVar, Loop.dVar, -Loop.dVar,
    Loop.dVar + Loop.tVar, Loop.tVar + Loop.aVar - Loop.height e,
    Loop.tVar + Loop.height e - Loop.aVar, Loop.aVar - Loop.dVar - Loop.tVar] q z)
  fin_cases q
  · exact hmem _ ht
  · exact hmem_neg _ ht
  · exact hmem _ ha
  · exact hmem_neg _ ha
  · exact hmem _ hd
  · exact hmem_neg _ hd
  · change Markov.Fits b (Loop.dVar z + Loop.tVar z)
    rcases hdisj with ⟨ht0, _, hd0⟩ | ⟨_, hd0, _⟩ | ⟨ht0, hd0, _⟩ | ⟨ht0, _, _⟩
    · rw [ht0, hd0, add_zero]; exact h0
    · rw [hd0, zero_add]; exact hmem _ ht
    · rw [ht0, hd0, add_zero]; exact h0
    · rw [ht0, add_zero]; exact hmem _ hd
  · change Markov.Fits b (Loop.tVar z + Loop.aVar z - Loop.height e z)
    rcases hdisj with ⟨ht0, ha0, _⟩ | ⟨ha0, _, hh0⟩ | ⟨ht0, _, hh0⟩ | ⟨ht0, ha0, hh0⟩
    · rw [ht0, ha0, zero_add, zero_sub]; exact hmem_neg _ hh
    · rw [ha0, hh0, add_zero, sub_zero]; exact hmem _ ht
    · rw [ht0, hh0, zero_add, sub_zero]; exact hmem _ ha
    · rw [ht0, ha0, hh0, zero_add, sub_zero]; exact h0
  · change Markov.Fits b (Loop.tVar z + Loop.height e z - Loop.aVar z)
    rcases hdisj with ⟨ht0, ha0, _⟩ | ⟨ha0, _, hh0⟩ | ⟨ht0, _, hh0⟩ | ⟨ht0, ha0, hh0⟩
    · rw [ht0, ha0, zero_add, sub_zero]; exact hmem _ hh
    · rw [ha0, hh0, add_zero, sub_zero]; exact hmem _ ht
    · rw [ht0, hh0, zero_add, zero_sub]; exact hmem_neg _ ha
    · rw [ht0, ha0, hh0, zero_add, sub_zero]; exact h0
  · change Markov.Fits b (Loop.aVar z - Loop.dVar z - Loop.tVar z)
    rcases hdisj with ⟨ht0, ha0, hd0⟩ | ⟨ha0, hd0, _⟩ | ⟨ht0, hd0, _⟩ | ⟨ht0, ha0, _⟩
    · rw [ht0, ha0, hd0, sub_zero, sub_zero]; exact h0
    · rw [ha0, hd0, zero_sub, neg_zero, zero_sub]; exact hmem_neg _ ht
    · rw [ht0, hd0, sub_zero, sub_zero]; exact hmem _ ha
    · rw [ht0, ha0, zero_sub, sub_zero]; exact hmem_neg _ hd

private theorem normFlat_bits_aux {m n k s N M : ℕ}
    (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m))
    (hs : 1 ≤ s) (hk : k < 2 ^ s)
    (hM : ∀ i, Markov.Fits s (tableM P i)) (hW : ∀ i, Markov.Fits s (tableW P i))
    (q_norm : Fin N ≃ Loop.StateIx (Option (Option (Fin n))))
    (r_norm : Fin M ≃ Loop.Index (Fin m ⊕ Bool × Bool) (Option (Option (Fin n)))) :
    let e := (Chart.vector ℚ (Fin n)).extend.extend
    let Q := ((P.toTime k).normal e k (Sign.scale ((P.toTime k).matrix e))
      ((P.toTime k).boundBase e (Fintype.equivFin _).symm (Fintype.equivFin _).symm)).numbered
      ((Loop.stateChart ℚ (Option (Option (Fin n)))).number q_norm) r_norm
    let b := Level.baseBits (m + 4) (n + 2) (s + 1) + (s + 1) * ((n + 3) ^ 2 + 1) + 2 * (n + 2) + 4
    (∀ i, Markov.Fits b (tableM Q i)) ∧ (∀ i, Markov.Fits b (tableW Q i)) := by
  classical
  intro e Q b
  let q₀ := (Fintype.equivFin (Option (Option (Fin n)))).symm
  let r₀ := (Fintype.equivFin (Fin m ⊕ Bool × Bool)).symm
  let P_num := (P.toTime k).numbered (e.number q₀) r₀
  obtain ⟨hnumM, hnumW⟩ := toTime_numbered_fits P hk hM hW
  have hLM : AffineThreshold.Level.Fits (tableM P_num) (s + 1) := fun i =>
    ⟨(hnumM i).2.le, (hnumM i).1.le⟩
  have hLW : AffineThreshold.Level.Fits (tableW P_num) (s + 1) := fun i =>
    ⟨(hnumW i).2.le, (hnumW i).1.le⟩
  have hL_lt : (P.toTime k).boundBase e q₀ r₀ < 2 ^ (Level.baseBits (m + 4) (n + 2) (s + 1) + 1) := by
    have hcard_m : Fintype.card (Fin m ⊕ Bool × Bool) = m + 4 := by simp
    have hcard_n : Fintype.card (Option (Option (Fin n))) = n + 2 := by simp
    have hlen := Level.sizeBase_length P_num hLM hLW
    have hbb_eq : Level.baseBits (Fintype.card (Fin m ⊕ Bool × Bool))
        (Fintype.card (Option (Option (Fin n)))) (s + 1) =
        Level.baseBits (m + 4) (n + 2) (s + 1) := by rw [hcard_m, hcard_n]
    rw [hbb_eq] at hlen
    exact hlen
  have hL_pos : 0 < (P.toTime k).boundBase e q₀ r₀ := (P.toTime k).boundBase_pos e q₀ r₀
  have hb_L : Level.baseBits (m + 4) (n + 2) (s + 1) + 1 ≤ b := by dsimp only [b]; omega
  have hb_s : s + 1 ≤ b := by
    have hmul_s : s + 1 ≤ (s + 1) * ((n + 3) ^ 2 + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    dsimp only [b]; omega
  have h0 : Markov.Fits b 0 := fits_zero_of_pos (by omega)
  have h1 : Markov.Fits b 1 := fits_one_of_pos (by omega)
  have hn1 : Markov.Fits b (-1) := fits_neg_iff.mpr h1
  have hk_fits : Markov.Fits b (k : ℚ) := by
    have hlt : k < 2 ^ b := hk.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have h1lt : 1 < 2 ^ b := Nat.one_lt_two_pow (by omega)
    simpa [Markov.Fits, h1lt] using hlt
  have hnk_fits : Markov.Fits b (-(k : ℚ)) := fits_neg_iff.mpr hk_fits
  have hLinv_fits : Markov.Fits b (((P.toTime k).boundBase e q₀ r₀ : ℚ)⁻¹) := by
    have h1eq : (((P.toTime k).boundBase e q₀ r₀ : ℚ)⁻¹) =
        ((1 : ℤ) : ℚ) / (((P.toTime k).boundBase e q₀ r₀ : ℤ) : ℚ) := by
      simp [one_div]
    obtain ⟨hnum, hden⟩ := rat_parts_le_of_eq_div (Int.natCast_ne_zero.mpr hL_pos.ne') h1eq
    have h1b : 1 < 2 ^ b := Nat.one_lt_two_pow (by omega)
    have hden_lt : ((P.toTime k).boundBase e q₀ r₀ : ℤ).natAbs < 2 ^ b := by
      simpa using hL_lt.trans_le (Nat.pow_le_pow_right (by decide) hb_L)
    exact ⟨hnum.trans_lt h1b, hden.trans_lt hden_lt⟩
  have hmat_entry : ∀ i j : Option (Option (Option (Fin n))),
      Markov.Fits (s + 1) (Sign.coeff ((P.toTime k).matrix e) i j) := by
    intro i j
    have hbase : Sign.base ℚ j = Pi.single j 1 := by
      funext l; simp [Sign.base, Pi.single_apply, eq_comm]
    change Markov.Fits (s + 1) (e.extend ((P.toTime k).total (e.extend.symm (Sign.base ℚ j))) i)
    rw [hbase]
    rcases j with _ | j'
    · have hsymm : e.extend.symm (Pi.single none 1) = (0, 1) := by rfl
      rw [hsymm]
      rcases i with _ | i'
      · change Markov.Fits (s + 1) (1 : ℚ)
        exact fits_one_of_pos (Nat.succ_pos s)
      · rw [show (P.toTime k).total (0, 1) = ((P.toTime k).u, 1) by
          simp [Loop.total, Loop.homogeneous]]
        have hflatM := clock_M_fits P k hM
        obtain ⟨l, hl⟩ := ext_ext_coord_pack i'
        change Markov.Fits (s + 1) (e (P.toTime k).u i')
        rw [hl]
        simpa [tableM, Markov.M, flatten] using hflatM (l.castSucc, Fin.last (n + 2))
    · have hsymm : e.extend.symm (Pi.single (some j') 1) = (e.symm (Pi.single j' 1), 0) := by
        apply e.extend.injective
        rw [LinearEquiv.apply_symm_apply]
        funext l
        cases l with
        | none => rfl
        | some l' =>
          change (Pi.single (some j') 1 : Option (Option (Option (Fin n))) → ℚ) (some l') =
            e.extend (e.symm (Pi.single j' 1), 0) (some l')
          have heval : e.extend (e.symm (Pi.single j' 1), 0) (some l') =
              e (e.symm (Pi.single j' 1)) l' := rfl
          rw [heval, LinearEquiv.apply_symm_apply]
          simp [Pi.single_apply, eq_comm]
      rw [hsymm]
      rcases i with _ | i'
      · change Markov.Fits (s + 1) (0 : ℚ)
        exact fits_zero_of_pos (Nat.succ_pos s)
      · rw [show (P.toTime k).total (e.symm (Pi.single j' 1), 0) =
            ((P.toTime k).F (e.symm (Pi.single j' 1)), 0) by
          simp [Loop.total, Loop.homogeneous]]
        have hflatM := clock_M_fits P k hM
        obtain ⟨l, hl⟩ := ext_ext_coord_pack i'
        obtain ⟨j'', hj''⟩ := ext_ext_symm_unit j'
        change Markov.Fits (s + 1) (e ((P.toTime k).F (e.symm (Pi.single j' 1))) i')
        rw [hj'', hl]
        simpa [tableM, Markov.M, flatten] using hflatM (l.castSucc, j''.castSucc)
  let M_mat := (P.toTime k).matrix e
  let fM : Option (Option (Option (Fin n))) × Option (Option (Option (Fin n))) → ℚ :=
    fun p => Sign.coeff M_mat p.1 p.2
  obtain ⟨hDpos, hDle, hz_spec⟩ := common_den_scaled fM (fun p => hmat_entry p.1 p.2)
  let D_M := productDen fM
  have hcard_opt3 : Fintype.card (Option (Option (Option (Fin n))) ×
      Option (Option (Option (Fin n)))) = (n + 3) ^ 2 := by
    simp [sq]
  rw [hcard_opt3] at hDle hz_spec
  choose z hz_eq hz_abs using hz_spec
  let numB : ℕ := D_M + ∑ i, ∑ j, (z (i, j)).natAbs
  have hnumB_pos : 0 < numB := Nat.add_pos_left hDpos _
  have hnumB_eq : (numB : ℚ) = (D_M : ℚ) * Sign.scale M_mat := by
    have habs_eq : ∀ i j, |Sign.coeff M_mat i j| = ((z (i, j)).natAbs : ℚ) / (D_M : ℚ) := by
      intro i j
      have hDne : (D_M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
      have heq := hz_eq (i, j)
      have hdiv : Sign.coeff M_mat i j = (z (i, j) : ℚ) / (D_M : ℚ) := by
        rw [eq_div_iff hDne, mul_comm]
        exact heq.symm
      rw [hdiv, abs_div, abs_of_pos (show (0 : ℚ) < (D_M : ℚ) from Nat.cast_pos.mpr hDpos),
        ← Int.cast_abs, ← Nat.cast_natAbs]
    simp only [numB, Sign.scale, Nat.cast_add, Nat.cast_sum, mul_add, Finset.mul_sum, habs_eq]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hDne : (D_M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
      field_simp [hDne]
  have hpow_n3 : (n + 3) ^ 2 ≤ 2 ^ (2 * (n + 2)) := by
    calc (n + 3) ^ 2 ≤ (2 ^ (n + 2)) ^ 2 := Nat.pow_le_pow_left (nat_add_three_le_pow n) 2
      _ = 2 ^ (2 * (n + 2)) := by rw [← pow_mul, Nat.mul_comm]
  have hnumB_lt : numB < 2 ^ b := by
    have hsum_abs : ∑ i, ∑ j, (z (i, j)).natAbs ≤
        2 ^ (2 * (n + 2)) * 2 ^ ((s + 1) * (n + 3) ^ 2 + (s + 1)) := by
      calc ∑ i : Option (Option (Option (Fin n))),
              ∑ j : Option (Option (Option (Fin n))), (z (i, j)).natAbs
          ≤ ∑ _i : Option (Option (Option (Fin n))),
              ∑ _j : Option (Option (Option (Fin n))),
                2 ^ ((s + 1) * (n + 3) ^ 2 + (s + 1)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hz_abs (i, j)
        _ = (n + 3) ^ 2 * 2 ^ ((s + 1) * (n + 3) ^ 2 + (s + 1)) := by
            simp [sq]; ring
        _ ≤ 2 ^ (2 * (n + 2)) * 2 ^ ((s + 1) * (n + 3) ^ 2 + (s + 1)) :=
            Nat.mul_le_mul_right _ hpow_n3
    have hpow_sum : 2 ^ (2 * (n + 2)) * 2 ^ ((s + 1) * (n + 3) ^ 2 + (s + 1)) =
        2 ^ ((s + 1) * ((n + 3) ^ 2 + 1) + 2 * (n + 2)) := by
      rw [← pow_add, Nat.mul_add (s + 1)]; ring_nf
    have hD_le2 : D_M ≤ 2 ^ ((s + 1) * ((n + 3) ^ 2 + 1) + 2 * (n + 2)) :=
      hDle.trans (Nat.pow_le_pow_right (by decide) (by rw [Nat.mul_add]; omega))
    have h_sum_lt : numB ≤ 2 ^ ((s + 1) * ((n + 3) ^ 2 + 1) + 2 * (n + 2) + 1) := by
      rw [pow_succ]
      change D_M + ∑ i, ∑ j, (z (i, j)).natAbs ≤ _
      rw [hpow_sum] at hsum_abs
      omega
    exact h_sum_lt.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  have hweight_fits : ∀ i j : Loop.Bits (Option (Option (Fin n))),
      Markov.Fits b (Sign.weight M_mat (Sign.scale M_mat) i j) := by
    intro i j
    unfold Sign.weight
    set c := if i.1 = j.1 then Sign.coeff M_mat i.2 j.2 else -Sign.coeff M_mat i.2 j.2
    rcases le_total c 0 with hc | hc
    · rw [max_eq_right hc, mul_zero]
      exact h0
    · rw [max_eq_left hc]
      let zc : ℤ := if i.1 = j.1 then z (i.2, j.2) else -z (i.2, j.2)
      have hzc_eq : (zc : ℚ) = (D_M : ℚ) * c := by
        by_cases hij : i.1 = j.1 <;>
          (simp [zc, c, hij, hz_eq (i.2, j.2)]; dsimp only [D_M, fM])
      have hdiv : (Sign.scale M_mat)⁻¹ * c = (zc : ℚ) / (numB : ℚ) := by
        have hDne : (D_M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDpos.ne'
        have hBne : Sign.scale M_mat ≠ 0 := by
          have : 1 ≤ Sign.scale M_mat := (Sign.scale_ok M_mat).1
          linarith
        rw [hnumB_eq, hzc_eq]
        field_simp [hDne, hBne]
      obtain ⟨hnum, hden⟩ := rat_parts_le_of_eq_div (Int.natCast_ne_zero.mpr hnumB_pos.ne') hdiv
      have hzc_abs : zc.natAbs ≤ 2 ^ ((s + 1) * (n + 3) ^ 2 + (s + 1)) := by
        have habs_eq : zc.natAbs = (z (i.2, j.2)).natAbs := by
          by_cases hij : i.1 = j.1 <;> simp [zc, hij]
        rw [habs_eq]
        exact hz_abs (i.2, j.2)
      have hzc_lt : zc.natAbs < 2 ^ b := by
        dsimp only [b]
        exact hzc_abs.trans_lt (Nat.pow_lt_pow_right (by decide) (by rw [Nat.mul_add, Nat.mul_one]; omega))
      exact ⟨hnum.trans_lt hzc_lt, hden.trans_lt (by simpa using hnumB_lt)⟩
  have hQ_u : ∀ i, Markov.Fits b (Q.u i) := by
    intro i
    change Markov.Fits b (Loop.stateChart ℚ _ ((P.toTime k).normal e k (Sign.scale M_mat)
      ((P.toTime k).boundBase e q₀ r₀)).u (q_norm i))
    rcases q_norm i with _ | _ | _ | _ <;> simp [Loop.normal, Loop.stateChart, Chart.extend, h0, h1]
  have hQ_F : ∀ i j, Markov.Fits b (Q.F (Pi.single j 1) i) := by
    intro i j
    change Markov.Fits b (Loop.stateChart ℚ _
      (((P.toTime k).normal e k (Sign.scale M_mat) ((P.toTime k).boundBase e q₀ r₀)).F
        (((Loop.stateChart ℚ _).number q_norm).symm (Pi.single j 1))) (q_norm i))
    have hsymm : ((Loop.stateChart ℚ _).number q_norm).symm (Pi.single j 1) =
        (Loop.stateChart ℚ _).symm (Pi.single (q_norm j) 1) :=
      chart_number_symm_unit (Loop.stateChart ℚ _) q_norm j
    rw [hsymm, stateChart_symm_unit]
    rcases q_norm j with _ | _ | _ | u <;> rcases q_norm i with _ | _ | _ | v <;>
      simp [Loop.normal, Loop.stateChart, Chart.extend, Chart.vector, h0, h1, hLinv_fits]
    change Markov.Fits b (Sign.act M_mat (Sign.scale M_mat) (Pi.single u 1) v)
    have hact : Sign.act M_mat (Sign.scale M_mat) (Pi.single u 1) v =
        Sign.weight M_mat (Sign.scale M_mat) v u := by
      simp [Sign.act, Pi.single_apply, mul_ite]
    rw [hact]
    exact hweight_fits v u
  have hQ_b : ∀ i, Markov.Fits b (Q.b i) := by
    intro i
    change Markov.Fits b (Loop.normalB k (r_norm i))
    rcases r_norm i with _ | ⟨_, _ | _⟩ | q
    · exact h0
    · exact h0
    · exact hn1
    · fin_cases q <;> simp [Loop.normalB, h0, h1, hn1, hnk_fits]
  have hQ_G : ∀ i j, Markov.Fits b (Q.G i (Pi.single j 1)) := by
    intro i j
    change Markov.Fits b (Loop.normalG (P.toTime k) e (r_norm i)
      (((Loop.stateChart ℚ _).number q_norm).symm (Pi.single j 1)))
    have hsymm : ((Loop.stateChart ℚ _).number q_norm).symm (Pi.single j 1) =
        (Loop.stateChart ℚ _).symm (Pi.single (q_norm j) 1) :=
      chart_number_symm_unit (Loop.stateChart ℚ _) q_norm j
    rw [hsymm, stateChart_symm_unit]
    rcases r_norm i with i' | ⟨⟨sgn', j'⟩, _ | _⟩ | q
    · rcases q_norm j with _ | _ | _ | ⟨sgn, l⟩
      · simp [Loop.normalG, Loop.data, Loop.fstL, h0]
      · simp [Loop.normalG, Loop.data, Loop.fstL, h0]
      · simp [Loop.normalG, Loop.data, Loop.fstL, h0]
      · change Markov.Fits b ((P.toTime k).homogenizedGuard i' (e.extend.symm (Sign.read (Pi.single (sgn, l) 1))))
        have hread : Sign.read (Pi.single (sgn, l) 1 :
              Sign.Doubled ℚ (Option (Option (Option (Fin n))))) =
            (if sgn then (-1 : ℚ) else 1) • (Pi.single l 1 : Option (Option (Option (Fin n))) → ℚ) := by
          funext t
          rcases sgn
          · simp [Sign.read, Pi.single_apply]
          · simp [Sign.read, Pi.single_apply]; split <;> norm_num
        rw [hread, map_smul, map_smul, smul_eq_mul]
        have hguard_fits : Markov.Fits b ((P.toTime k).homogenizedGuard i' (e.extend.symm (Pi.single l 1))) := by
          rcases l with _ | l'
          · have he_none : e.extend.symm (Pi.single none 1) = (0, 1) := rfl
            rw [he_none]
            change Markov.Fits b ((P.toTime k).G i' 0 - (P.toTime k).b i' * 1)
            rw [map_zero, zero_sub, mul_one]
            have hflatW := clock_W_fits P hk hW
            exact fits_mono hb_s (by simpa [tableW, Markov.W, flatten] using hflatW (guards m i', Fin.last (n + 2)))
          · have he_some : e.extend.symm (Pi.single (some l') 1) = (e.symm (Pi.single l' 1), 0) := by
              apply e.extend.injective
              rw [LinearEquiv.apply_symm_apply]
              funext t
              cases t with
              | none => rfl
              | some t' =>
                change (Pi.single (some l') 1 : Option (Option (Option (Fin n))) → ℚ) (some t') =
                  e.extend (e.symm (Pi.single l' 1), 0) (some t')
                have heval : e.extend (e.symm (Pi.single l' 1), 0) (some t') =
                    e (e.symm (Pi.single l' 1)) t' := rfl
                rw [heval, LinearEquiv.apply_symm_apply]
                simp [Pi.single_apply, eq_comm]
            rw [he_some]
            change Markov.Fits b ((P.toTime k).G i' (e.symm (Pi.single l' 1)) - (P.toTime k).b i' * 0)
            rw [mul_zero, sub_zero]
            have hflatW := clock_W_fits P hk hW
            obtain ⟨l'', hl''⟩ := ext_ext_symm_unit l'
            rw [hl'']
            exact fits_mono hb_s (by simpa [tableW, Markov.W, flatten] using hflatW (guards m i', l''.castSucc))
        rcases sgn <;> simpa [fits_neg_iff] using hguard_fits
    · rcases q_norm j with _ | _ | _ | ⟨sgn, l⟩ <;>
        simp [Loop.normalG, Loop.data, Loop.fstL, columns, Pi.single_apply, h0]
      split <;> simp [h0, h1]
    · rcases q_norm j with _ | _ | _ | ⟨sgn, l⟩ <;>
        simp [Loop.normalG, Loop.data, Loop.fstL, columns, Pi.single_apply, h0]
      split <;> simp [h0, hn1]
    · rcases q_norm j with _ | _ | _ | ⟨sgn, l⟩
      · exact normalG_fin10_fits e q _ (by simp [Loop.tVar, Loop.sndL])
          (by simp [Loop.aVar, Loop.sndL, Loop.fstL]) (by simp [Loop.dVar, Loop.sndL, Loop.fstL])
          (by simp [Loop.height, Loop.unpack, Loop.data, Loop.fstL, Loop.sndL])
          (Or.inr (Or.inl ⟨rfl, rfl, by simp [Loop.height, Loop.unpack, Loop.data, Loop.fstL, Loop.sndL]⟩))
          h0 h1 hn1 _
      · exact normalG_fin10_fits e q _ (by simp [Loop.tVar, Loop.sndL])
          (by simp [Loop.aVar, Loop.sndL, Loop.fstL]) (by simp [Loop.dVar, Loop.sndL, Loop.fstL])
          (by simp [Loop.height, Loop.unpack, Loop.data, Loop.fstL, Loop.sndL])
          (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by simp [Loop.height, Loop.unpack, Loop.data, Loop.fstL, Loop.sndL]⟩)))
          h0 h1 hn1 _
      · exact normalG_fin10_fits e q _ (by simp [Loop.tVar, Loop.sndL])
          (by simp [Loop.aVar, Loop.sndL, Loop.fstL]) (by simp [Loop.dVar, Loop.sndL, Loop.fstL])
          (by simp [Loop.height, Loop.unpack, Loop.data, Loop.fstL, Loop.sndL])
          (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by simp [Loop.height, Loop.unpack, Loop.data, Loop.fstL, Loop.sndL]⟩)))
          h0 h1 hn1 _
      · have hht : Loop.height e (((Pi.single (sgn, l) 1, 0), 0), 0) ∈
            ({0, 1, -1} : Set ℚ) := by
          change (e.extend.symm (Sign.read (Pi.single (sgn, l) 1 :
            Sign.Doubled ℚ (Option (Option (Option (Fin n))))))).2 ∈ ({0, 1, -1} : Set ℚ)
          rcases l with _ | l' <;> rcases sgn <;> simp [Sign.read, Chart.extend, Pi.single_apply]
        exact normalG_fin10_fits e q _ (by simp [Loop.tVar, Loop.sndL])
          (by simp [Loop.aVar, Loop.sndL, Loop.fstL]) (by simp [Loop.dVar, Loop.sndL, Loop.fstL])
          hht (Or.inl ⟨rfl, rfl, rfl⟩) h0 h1 hn1 _
  constructor
  · rintro ⟨i, j⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [tableM, Markov.M] using h1
      · simpa [tableM, Markov.M] using h0
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [tableM, Markov.M] using hQ_u i
      · simpa [tableM, Markov.M] using hQ_F i j
  · rintro ⟨i, j⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [tableW, Markov.W, fits_neg_iff] using hQ_b i
    · simpa [tableW, Markov.W] using hQ_G i j

theorem normFlat_bits {m n k s : ℕ} (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m))
    (hs : 1 ≤ s) (hk : k < 2 ^ s)
    (hM : ∀ i, Markov.Fits s (tableM P i)) (hW : ∀ i, Markov.Fits s (tableW P i)) :
    let Q := normFlat P k
    let b := Level.baseBits (m + 4) (n + 2) (s + 1) + (s + 1) * ((n + 3) ^ 2 + 1) + 2 * (n + 2) + 4
    (∀ i, Markov.Fits b (tableM Q i)) ∧ (∀ i, Markov.Fits b (tableW Q i)) :=
  normFlat_bits_aux P hs hk hM hW _ _

/-- Explicit polynomial bounding `Level.baseBits (m + 4) (n + 2) (s + 1) + (s + 1) * ((n + 3) ^ 2 + 1) + 2 * (n + 2) + 4`
in `w.length` when `m, n ≤ w.length` and `s = w.length`. -/
noncomputable def theorem50NormEntryBitsPoly : Polynomial ℕ :=
  let s := Polynomial.X + Polynomial.C 1
  let m := Polynomial.X + Polynomial.C 4
  let n := Polynomial.X + Polynomial.C 2
  let hb := s * ((n + Polynomial.C 1) * (n + Polynomial.C 1) + m * (n + Polynomial.C 1)) + s
  let row := (n + hb + Polynomial.C 1) * Polynomial.C 2
  let bb := (Polynomial.C 3 + (Polynomial.C 1 + (m + n * Polynomial.C 2) + row)) *
    ((n + Polynomial.C 1) + Polynomial.C 1) + row
  bb + s * ((Polynomial.X + Polynomial.C 3) ^ 2 + Polynomial.C 1) +
    Polynomial.C 2 * (Polynomial.X + Polynomial.C 2) + Polynomial.C 4

theorem normEntryBits_le_poly {m n s : ℕ} (hm : m ≤ s) (hn : n ≤ s) :
    Level.baseBits (m + 4) (n + 2) (s + 1) + (s + 1) * ((n + 3) ^ 2 + 1) + 2 * (n + 2) + 4 ≤
      theorem50NormEntryBitsPoly.eval s := by
  have hhb : Level.heightBits (m + 4) (n + 2) (s + 1) ≤
      (s + 1) * (((s + 2) + 1) * ((s + 2) + 1) + (s + 4) * ((s + 2) + 1)) + (s + 1) := by
    unfold Level.heightBits
    have h1 : (n + 2 + 1) * (n + 2 + 1) ≤ (s + 2 + 1) * (s + 2 + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2 : (m + 4) * (n + 2 + 1) ≤ (s + 4) * (s + 2 + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 := Nat.mul_le_mul_left (s + 1) (Nat.add_le_add h1 h2)
    omega
  have hbb : Level.baseBits (m + 4) (n + 2) (s + 1) ≤
      (3 + (1 + ((s + 4) + (s + 2) * 2) +
        ((s + 2 + ((s + 1) * ((s + 2 + 1) * (s + 2 + 1) + (s + 4) * (s + 2 + 1)) + (s + 1)) + 1) * 2))) *
        ((s + 2 + 1) + 1) +
        ((s + 2 + ((s + 1) * ((s + 2 + 1) * (s + 2 + 1) + (s + 4) * (s + 2 + 1)) + (s + 1)) + 1) * 2) := by
    unfold Level.baseBits
    dsimp only
    have hrow : (n + 2 + Level.heightBits (m + 4) (n + 2) (s + 1) + 1) * 2 ≤
        (s + 2 + ((s + 1) * ((s + 2 + 1) * (s + 2 + 1) + (s + 4) * (s + 2 + 1)) + (s + 1)) + 1) * 2 := by
      omega
    have h1 := Nat.mul_le_mul (show 3 + (1 + (m + 4 + (n + 2) * 2) +
        (n + 2 + Level.heightBits (m + 4) (n + 2) (s + 1) + 1) * 2) ≤
        3 + (1 + (s + 4 + (s + 2) * 2) +
        (s + 2 + ((s + 1) * ((s + 2 + 1) * (s + 2 + 1) + (s + 4) * (s + 2 + 1)) + (s + 1)) + 1) * 2) by omega)
      (show n + 2 + 1 + 1 ≤ s + 2 + 1 + 1 by omega)
    omega
  have hsq : (n + 3) ^ 2 + 1 ≤ (s + 3) ^ 2 + 1 := by nlinarith
  have hmul : (s + 1) * ((n + 3) ^ 2 + 1) ≤ (s + 1) * ((s + 3) ^ 2 + 1) :=
    Nat.mul_le_mul_left _ hsq
  simp only [theorem50NormEntryBitsPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Explicit polynomial bounding the bit-length of `compileToNorm w`. -/
noncomputable def theorem50NormPoly : Polynomial ℕ :=
  affineSizePoly.comp ((Polynomial.C 5 * Polynomial.X + Polynomial.C 26) + theorem50NormEntryBitsPoly)

/-- Explicit `compileToNorm` map producing a normalized bounded-substochastic affine loop. -/
noncomputable def compileToNorm (w : Word) : Word :=
  match decodeAffineInput w with
  | some ⟨m, n, P, k⟩ =>
    if 1 ≤ k then
      encodeAffineInput
        ⟨Fintype.card (Loop.Index (Fin m ⊕ Bool × Bool) (Option (Option (Fin n)))),
         Fintype.card (Loop.StateIx (Option (Option (Fin n)))),
         normFlat P k, k⟩
    else []
  | none => []

theorem compileToNorm_correct (w : Word) :
    affineDepthRatLang w ↔ affineBoundedSubstochasticLang (compileToNorm w) := by
  unfold compileToNorm
  cases hw : decodeAffineInput w with
  | none =>
    simp only [affineDepthRatLang, affineBoundedSubstochasticLang, hw, decodeAffineInput_nil]
    constructor
    · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad
    · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad
  | some X =>
    rcases X with ⟨m, n, P, k⟩
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte, affineDepthRatLang, affineBoundedSubstochasticLang]
      obtain ⟨htime, hsub⟩ := normFlat_spec P hk
      constructor
      · rintro ⟨m', n', P', k', hdec, _, hd⟩
        rw [hw] at hdec
        cases Option.some.inj hdec
        exact ⟨_, _, normFlat P k, k, decodeAffineInput_encodeAffineInput _, hk, hsub, htime.mpr hd⟩
      · rintro ⟨m', n', P', k', hdec, _, _, ht⟩
        rw [decodeAffineInput_encodeAffineInput] at hdec
        cases Option.some.inj hdec
        exact ⟨m, n, P, k, hw, hk, htime.mp ht⟩
    · simp only [hk, ↓reduceIte, affineDepthRatLang, affineBoundedSubstochasticLang, decodeAffineInput_nil]
      constructor
      · rintro ⟨m', n', P', k', hdec, hk', _⟩
        rw [hw] at hdec
        cases Option.some.inj hdec
        exact absurd hk' hk
      · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad

theorem length_compileToNorm_le (w : Word) :
    (compileToNorm w).length ≤ theorem50NormPoly.eval w.length := by
  unfold compileToNorm
  cases hw : decodeAffineInput w with
  | none => simp
  | some X =>
    rcases X with ⟨m, n, P, k⟩
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]
      have hw_eq : w = encodeAffineInput ⟨m, n, P, k⟩ := (decodeAffineInput_eq_some_iff w _).mp hw
      have hconv := encodeAffineInput_converse_bounds k P
      rw [← hw_eq] at hconv
      obtain ⟨hw2, hm, hn, hk_lt, hM, hW, _⟩ := hconv
      obtain ⟨hM', hW'⟩ := normFlat_bits P (k := k) (by omega) hk_lt hM hW
      have hcard_m : Fintype.card (Loop.Index (Fin m ⊕ Bool × Bool) (Option (Option (Fin n)))) ≤
          5 * w.length + 26 := by
        simp [Loop.Index, Loop.Bits]; omega
      have hcard_n : Fintype.card (Loop.StateIx (Option (Option (Fin n)))) ≤ 5 * w.length + 26 := by
        simp [Loop.StateIx, Loop.Bits]; omega
      have hbits_le := normEntryBits_le_poly hm hn
      have hw_le_term : w.length ≤ (w.length + 1) * ((n + 3) ^ 2 + 1) :=
        (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      have hk_lt' : k < 2 ^ (Level.baseBits (m + 4) (n + 2) (w.length + 1) +
          (w.length + 1) * ((n + 3) ^ 2 + 1) + 2 * (n + 2) + 4) :=
        hk_lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hlen := length_encodeAffineInput_le_poly (normFlat P k) hcard_m hcard_n hk_lt' hM' hW'
      refine hlen.trans ?_
      rw [theorem50NormPoly, Polynomial.eval_comp]
      apply monotone_eval_nat affineSizePoly
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · simp [hk]

/-- **Theorem 50 (`PolyBounded` summary)**:
1. Rational and real affine runtime/depth languages coincide (`affineTimeRatLang = affineTimeRealLang`,
   `affineDepthRatLang = affineDepthRealLang`).
2. `compileToTime`, `compileToDepth`, and `compileToNorm` preserve decision membership and satisfy
   explicit `Polynomial ℕ` bit-length bounds (`theorem50ToTimePoly`, `theorem50ToDepthPoly`,
   `theorem50NormPoly`). -/
theorem theorem50_polyBounded :
    affineTimeRatLang = affineTimeRealLang ∧
    affineDepthRatLang = affineDepthRealLang ∧
    (∀ w, affineDepthRatLang w ↔ affineTimeRatLang (compileToTime w)) ∧
    (∀ w, (compileToTime w).length ≤ theorem50ToTimePoly.eval w.length) ∧
    (∀ w, affineTimeRatLang w ↔ affineDepthRatLang (compileToDepth w)) ∧
    (∀ w, (compileToDepth w).length ≤ theorem50ToDepthPoly.eval w.length) ∧
    (∀ w, affineDepthRatLang w ↔ affineBoundedSubstochasticLang (compileToNorm w)) ∧
    (∀ w, (compileToNorm w).length ≤ theorem50NormPoly.eval w.length) :=
  ⟨affineTimeRatLang_eq_real, affineDepthRatLang_eq_real,
    compileToTime_correct, length_compileToTime_le,
    compileToDepth_correct, length_compileToDepth_le,
    compileToNorm_correct, length_compileToNorm_le⟩

/-- **Theorem 50 (`PolyReducible` equivalences in `CostModel`)**:
Given polynomial-time computability of the Theorem 50 compilers in `M`, affine depth threshold,
affine runtime threshold, and normalized bounded-substochastic affine runtime threshold are
pairwise `PolyReducible M`-equivalent over both `ℚ` and `ℝ`. -/
theorem theorem50_polyReducible (M : CostModel)
    (p_time p_depth p_norm : M.Program) (t_time t_depth t_norm : ℕ → ℕ)
    (ht_time : PolyTime t_time) (hc_time : Computes M p_time compileToTime t_time)
    (ht_depth : PolyTime t_depth) (hc_depth : Computes M p_depth compileToDepth t_depth)
    (ht_norm : PolyTime t_norm) (hc_norm : Computes M p_norm compileToNorm t_norm) :
    PolyReducible M affineDepthRatLang affineTimeRatLang ∧
    PolyReducible M affineTimeRatLang affineDepthRatLang ∧
    PolyReducible M affineDepthRealLang affineTimeRealLang ∧
    PolyReducible M affineTimeRealLang affineDepthRealLang ∧
    PolyReducible M affineDepthRatLang affineBoundedSubstochasticLang ∧
    PolyReducible M affineDepthRealLang affineBoundedSubstochasticLang := by
  have hdt : PolyReducible M affineDepthRatLang affineTimeRatLang :=
    ⟨compileToTime, p_time, t_time, ht_time, hc_time, compileToTime_correct⟩
  have htd : PolyReducible M affineTimeRatLang affineDepthRatLang :=
    ⟨compileToDepth, p_depth, t_depth, ht_depth, hc_depth, compileToDepth_correct⟩
  have hdn : PolyReducible M affineDepthRatLang affineBoundedSubstochasticLang :=
    ⟨compileToNorm, p_norm, t_norm, ht_norm, hc_norm, compileToNorm_correct⟩
  refine ⟨hdt, htd, ?_, ?_, hdn, ?_⟩
  · simpa only [affineDepthRatLang_eq_real, affineTimeRatLang_eq_real] using hdt
  · simpa only [affineDepthRatLang_eq_real, affineTimeRatLang_eq_real] using htd
  · simpa only [affineDepthRatLang_eq_real] using hdn

/-! ## 5. Theorem 51: Two-Way Polynomial Reductions Between Affine Loops and Markov Hitting -/

/-- Rational Markov hitting language (`1 ≤ N`, valid instance, `L.hit N`). -/
def markovHitRatLang : Lang := fun w =>
  ∃ d l N : ℕ, ∃ L : MarkovEmbed.Instance d l,
    decodeMarkovInput w = some ⟨d, l, L, N⟩ ∧ 1 ≤ N ∧ L.valid ∧ L.hit N

/-- Real Markov hitting language (`1 ≤ N`, valid instance, `L.realHit N`). -/
def markovHitRealLang : Lang := fun w =>
  ∃ d l N : ℕ, ∃ L : MarkovEmbed.Instance d l,
    decodeMarkovInput w = some ⟨d, l, L, N⟩ ∧ 1 ≤ N ∧ L.valid ∧ L.realHit N

theorem markovHitRatLang_eq_real : markovHitRatLang = markovHitRealLang := by
  funext w
  apply propext
  constructor
  · rintro ⟨d, l, N, L, hw, hN, hval, hhit⟩
    exact ⟨d, l, N, L, hw, hN, hval, (MarkovEmbed.Instance.realHit_iff L N).mpr hhit⟩
  · rintro ⟨d, l, N, L, hw, hN, hval, hhit⟩
    exact ⟨d, l, N, L, hw, hN, hval, (MarkovEmbed.Instance.realHit_iff L N).mp hhit⟩

theorem decodeMarkovInput_nil : decodeMarkovInput [] = none := by
  simp [decodeMarkovInput, unpair]

private theorem fitsBits_mono {d l s s' : ℕ} {L : MarkovEmbed.Instance d l}
    (h : s ≤ s') (hbits : L.fitsBits s) : L.fitsBits s' :=
  ⟨fun i j => fits_mono h (hbits.1 i j), fun i => fits_mono h (hbits.2 i)⟩

/-- Polynomial bound for `MarkovEmbed.order m (n + 1)` and `n + 2` when `m, n ≤ s`. -/
noncomputable def markovOrderPoly : Polynomial ℕ :=
  Polynomial.C 2 * ((Polynomial.X + Polynomial.C 2) *
    (Polynomial.X * (Polynomial.X + Polynomial.C 1) + Polynomial.C 2) +
    (Polynomial.X + Polynomial.C 2))

theorem order_le_markovOrderPoly {m n s : ℕ} (hm : m ≤ s) (hn : n ≤ s) :
    MarkovEmbed.order m (n + 1) ≤ markovOrderPoly.eval s ∧ n + 2 ≤ markovOrderPoly.eval s := by
  rw [MarkovEmbed.order_eq]
  have hmul : m * (n + 1) + 2 ≤ s * (s + 1) + 2 := by
    have := Nat.mul_le_mul hm (Nat.add_le_add_right hn 1)
    omega
  have hprod : (m + 2) * (m * (n + 1) + 2) ≤ (s + 2) * (s * (s + 1) + 2) :=
    Nat.mul_le_mul (by omega) hmul
  simp only [markovOrderPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  constructor <;> omega

/-- Polynomial bound for `MarkovEmbed.entryBudget m n s` when `m, n ≤ s`. -/
noncomputable def markovEntryBudgetPoly : Polynomial ℕ :=
  let h := Polynomial.X * ((Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) +
    Polynomial.X * (Polynomial.X + Polynomial.C 1) + Polynomial.C 1) + Polynomial.C 1
  let bb := (Polynomial.C 3 + (Polynomial.C 1 + Polynomial.X +
    (Polynomial.X + Polynomial.C 1 + h + Polynomial.C 1) * Polynomial.C 2)) *
    (Polynomial.X + Polynomial.C 2) + Polynomial.C 1
  let u := bb + h
  Polynomial.C 2 + Polynomial.C 2 * markovOrderPoly + Polynomial.C 2 * u

theorem entryBudget_le_markovEntryBudgetPoly {m n s : ℕ} (hm : m ≤ s) (hn : n ≤ s) :
    MarkovEmbed.entryBudget m n s ≤ markovEntryBudgetPoly.eval s := by
  have hh : Markov.heightBudget m n s ≤
      s * ((s + 1) * (s + 1) + s * (s + 1) + 1) + 1 := by
    unfold Markov.heightBudget
    have h1 : (n + 1) * (n + 1) ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : m * (n + 1) ≤ s * (s + 1) := Nat.mul_le_mul hm (by omega)
    have h3 := Nat.mul_le_mul_left s (show (n + 1) * (n + 1) + m * (n + 1) + 1 ≤
      (s + 1) * (s + 1) + s * (s + 1) + 1 by omega)
    omega
  have hbb : Markov.baseBudget m (n + 1) (Markov.heightBudget m n s) ≤
      (3 + (1 + s + (s + 1 + (s * ((s + 1) * (s + 1) + s * (s + 1) + 1) + 1) + 1) * 2)) *
        (s + 2) + 1 := by
    unfold Markov.baseBudget
    have hleft : 3 + (1 + m + (n + 1 + Markov.heightBudget m n s + 1) * 2) ≤
        3 + (1 + s + (s + 1 + (s * ((s + 1) * (s + 1) + s * (s + 1) + 1) + 1) + 1) * 2) := by
      omega
    have hmul := Nat.mul_le_mul hleft (show n + 1 + 1 ≤ s + 2 by omega)
    omega
  have hord := (order_le_markovOrderPoly hm hn).1
  unfold MarkovEmbed.entryBudget
  simp only [markovEntryBudgetPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Forward compiler from affine runtime inputs to Markov hitting inputs (`toOrbit`). -/
def compileAffineTimeToMarkov (w : Word) : Word :=
  match decodeAffineInput w with
  | some ⟨m, n, P, k⟩ =>
    if 1 ≤ k then
      encodeMarkovInput ⟨_, n + 2, MarkovEmbed.toOrbit P, MarkovEmbed.horizon m k⟩
    else []
  | none => []

theorem compileAffineTimeToMarkov_correct (w : Word) :
    affineTimeRatLang w ↔ markovHitRatLang (compileAffineTimeToMarkov w) := by
  unfold compileAffineTimeToMarkov
  cases hw : decodeAffineInput w with
  | none =>
    simp only [affineTimeRatLang, markovHitRatLang, hw, decodeMarkovInput_nil]
    constructor
    · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad
    · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad
  | some X =>
    rcases X with ⟨m, n, P, k⟩
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte, affineTimeRatLang, markovHitRatLang]
      have hcorr := MarkovEmbed.time_test P hk
      constructor
      · rintro ⟨m', n', P', k', hdec, _, htime⟩
        rw [hw] at hdec
        cases Option.some.inj hdec
        exact ⟨_, n + 2, MarkovEmbed.horizon m k, MarkovEmbed.toOrbit P,
          decodeMarkovInput_encodeMarkovInput _, hcorr.positive_horizon,
          hcorr.promises, hcorr.rational.mp htime⟩
      · rintro ⟨d', l', N', L', hdec, _, _, hhit⟩
        rw [decodeMarkovInput_encodeMarkovInput] at hdec
        cases Option.some.inj hdec
        exact ⟨m, n, P, k, hw, hk, hcorr.rational.mpr hhit⟩
    · simp only [hk, ↓reduceIte, affineTimeRatLang, markovHitRatLang, decodeMarkovInput_nil]
      constructor
      · rintro ⟨m', n', P', k', hdec, hk', _⟩
        rw [hw] at hdec
        cases Option.some.inj hdec
        exact absurd hk' hk
      · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad

noncomputable def theorem51ToMarkovTimePoly : Polynomial ℕ :=
  markovSizePoly.comp (markovOrderPoly + markovEntryBudgetPoly + (Polynomial.C 2 * Polynomial.X + Polynomial.C 1))

theorem length_compileAffineTimeToMarkov_le (w : Word) :
    (compileAffineTimeToMarkov w).length ≤ theorem51ToMarkovTimePoly.eval w.length := by
  unfold compileAffineTimeToMarkov
  cases hw : decodeAffineInput w with
  | none => simp
  | some X =>
    rcases X with ⟨m, n, P, k⟩
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]
      have hw_eq : w = encodeAffineInput ⟨m, n, P, k⟩ := (decodeAffineInput_eq_some_iff w _).mp hw
      have hconv := encodeAffineInput_converse_bounds k P
      rw [← hw_eq] at hconv
      obtain ⟨_, hm, hn, hk_lt, hM, hW, _⟩ := hconv
      have hbounds := (MarkovEmbed.output_bounds P w.length hk_lt hM hW).1
      have hord := order_le_markovOrderPoly hm hn
      have hbud := entryBudget_le_markovEntryBudgetPoly hm hn
      have hbits' : (MarkovEmbed.toOrbit P).fitsBits (markovEntryBudgetPoly.eval w.length) :=
        fitsBits_mono hbud hbounds.entries
      have hhor : MarkovEmbed.horizon m k < 2 ^ (2 * w.length + 1) :=
        hbounds.binary_horizon.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hlen := length_encodeMarkovInput_le_poly (MarkovEmbed.toOrbit P) hord.1 hord.2 hbits' hhor
      refine hlen.trans ?_
      rw [theorem51ToMarkovTimePoly, Polynomial.eval_comp]
      apply monotone_eval_nat markovSizePoly
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · simp [hk]

/-- Forward compiler from affine depth inputs to Markov hitting inputs (`depthOrbit`). -/
def compileAffineDepthToMarkov (w : Word) : Word :=
  match decodeAffineInput w with
  | some ⟨m, n, P, k⟩ =>
    if 1 ≤ k then
      encodeMarkovInput ⟨_, n + 4, MarkovEmbed.depthOrbit P k, MarkovEmbed.horizon (m + 4) k⟩
    else []
  | none => []

theorem compileAffineDepthToMarkov_correct (w : Word) :
    affineDepthRatLang w ↔ markovHitRatLang (compileAffineDepthToMarkov w) := by
  unfold compileAffineDepthToMarkov
  cases hw : decodeAffineInput w with
  | none =>
    simp only [affineDepthRatLang, markovHitRatLang, hw, decodeMarkovInput_nil]
    constructor
    · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad
    · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad
  | some X =>
    rcases X with ⟨m, n, P, k⟩
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte, affineDepthRatLang, markovHitRatLang]
      have hcorr := MarkovEmbed.depth_test P hk
      constructor
      · rintro ⟨m', n', P', k', hdec, _, hdepth⟩
        rw [hw] at hdec
        cases Option.some.inj hdec
        exact ⟨_, n + 4, MarkovEmbed.horizon (m + 4) k, MarkovEmbed.depthOrbit P k,
          decodeMarkovInput_encodeMarkovInput _, hcorr.positive_horizon,
          hcorr.promises, hcorr.rational.mp hdepth⟩
      · rintro ⟨d', l', N', L', hdec, _, _, hhit⟩
        rw [decodeMarkovInput_encodeMarkovInput] at hdec
        cases Option.some.inj hdec
        exact ⟨m, n, P, k, hw, hk, hcorr.rational.mpr hhit⟩
    · simp only [hk, ↓reduceIte, affineDepthRatLang, markovHitRatLang, decodeMarkovInput_nil]
      constructor
      · rintro ⟨m', n', P', k', hdec, hk', _⟩
        rw [hw] at hdec
        cases Option.some.inj hdec
        exact absurd hk' hk
      · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad

noncomputable def theorem51ToMarkovDepthPoly : Polynomial ℕ :=
  markovSizePoly.comp
    ((markovOrderPoly + markovEntryBudgetPoly).comp (Polynomial.X + Polynomial.C 4) +
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 5))

private theorem entryBudget_mono_s {m n s s' : ℕ} (h : s ≤ s') :
    MarkovEmbed.entryBudget m n s ≤ MarkovEmbed.entryBudget m n s' := by
  have hh : Markov.heightBudget m n s ≤ Markov.heightBudget m n s' := by
    unfold Markov.heightBudget
    have := Nat.mul_le_mul_right ((n + 1) * (n + 1) + m * (n + 1) + 1) h
    omega
  have hbb : Markov.baseBudget m (n + 1) (Markov.heightBudget m n s) ≤
      Markov.baseBudget m (n + 1) (Markov.heightBudget m n s') := by
    unfold Markov.baseBudget
    have h1 : 3 + (1 + m + (n + 1 + Markov.heightBudget m n s + 1) * 2) ≤
        3 + (1 + m + (n + 1 + Markov.heightBudget m n s' + 1) * 2) := by omega
    have h2 := Nat.mul_le_mul_right (n + 1 + 1) h1
    omega
  unfold MarkovEmbed.entryBudget
  dsimp only
  omega

theorem length_compileAffineDepthToMarkov_le (w : Word) :
    (compileAffineDepthToMarkov w).length ≤ theorem51ToMarkovDepthPoly.eval w.length := by
  unfold compileAffineDepthToMarkov
  cases hw : decodeAffineInput w with
  | none => simp
  | some X =>
    rcases X with ⟨m, n, P, k⟩
    by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]
      have hw_eq : w = encodeAffineInput ⟨m, n, P, k⟩ := (decodeAffineInput_eq_some_iff w _).mp hw
      have hconv := encodeAffineInput_converse_bounds k P
      rw [← hw_eq] at hconv
      obtain ⟨_, hm, hn, hk_lt, hM, hW, _⟩ := hconv
      have hbounds := (MarkovEmbed.output_bounds P w.length hk_lt hM hW).2
      have hord := order_le_markovOrderPoly (show m + 4 ≤ w.length + 4 by omega)
        (show n + 2 ≤ w.length + 4 by omega)
      have hbud := (entryBudget_mono_s (m := m + 4) (n := n + 2) (by omega : w.length + 1 ≤ w.length + 4)).trans
        (entryBudget_le_markovEntryBudgetPoly (show m + 4 ≤ w.length + 4 by omega)
          (show n + 2 ≤ w.length + 4 by omega))
      have hbits' : (MarkovEmbed.depthOrbit P k).fitsBits
          (markovEntryBudgetPoly.eval (w.length + 4)) :=
        fitsBits_mono hbud hbounds.entries
      have hhor : MarkovEmbed.horizon (m + 4) k < 2 ^ (2 * w.length + 5) :=
        hbounds.binary_horizon.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have hlen := length_encodeMarkovInput_le_poly (MarkovEmbed.depthOrbit P k)
        hord.1 (by omega : n + 4 ≤ markovOrderPoly.eval (w.length + 4)) hbits' hhor
      refine hlen.trans ?_
      rw [theorem51ToMarkovDepthPoly, Polynomial.eval_comp]
      apply monotone_eval_nat markovSizePoly
      simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]
      omega
    · simp [hk]

/-- Coordinate bijection for the reverse Theorem 51 affine loop. -/
def revAxisEquiv (l d : ℕ) : Markov.Axis l d ≃ Fin (l + d + 2) :=
  ((Equiv.sumCongr (Equiv.refl (Fin l))
    ((Equiv.sumCongr (Equiv.refl (Fin d)) finTwoEquiv.symm).trans finSumFinEquiv)).trans
    finSumFinEquiv).trans (finCongr (by omega))

/-- Guard-row bijection for the reverse Theorem 51 affine loop. -/
def revGuardsEquiv (d : ℕ) : Markov.TestRows d ≃ Fin (4 + 2 * d) :=
  ((Equiv.sumCongr
    ((Equiv.prodCongr finTwoEquiv.symm finTwoEquiv.symm).trans finProdFinEquiv)
    ((Equiv.prodCongr (Equiv.refl (Fin d)) finTwoEquiv.symm).trans finProdFinEquiv)).trans
    finSumFinEquiv).trans (finCongr (by omega))

/-- Linear chart on `Markov.State l d ℚ` indexed by `Fin (l + d + 2)`. -/
noncomputable def revChart (l d : ℕ) : Chart ℚ (Markov.State l d ℚ) (Fin (l + d + 2)) where
  toFun z i := (Markov.coordinates (K := ℚ) (m := l) (n := d)).read ((revAxisEquiv l d).symm i) z
  invFun w :=
    (fun j => w (revAxisEquiv l d (.inl j)),
     fun j => w (revAxisEquiv l d (.inr (.inl j))),
     w (revAxisEquiv l d (.inr (.inr false))),
     w (revAxisEquiv l d (.inr (.inr true))))
  map_add' x y := by
    funext i
    exact ((Markov.coordinates (K := ℚ) (m := l) (n := d)).read ((revAxisEquiv l d).symm i)).map_add x y
  map_smul' c x := by
    funext i
    exact ((Markov.coordinates (K := ℚ) (m := l) (n := d)).read ((revAxisEquiv l d).symm i)).map_smul c x
  left_inv z := by
    apply (Markov.coordinates (K := ℚ) (m := l) (n := d)).eq
    rintro (j | j | (_ | _)) <;> simp only [Equiv.symm_apply_apply] <;> rfl
  right_inv w := by
    funext i
    rw [← (revAxisEquiv l d).apply_symm_apply i]
    rcases (revAxisEquiv l d).symm i with j | j | (_ | _) <;>
      simp only [Equiv.symm_apply_apply] <;> rfl

private theorem revChart_symm_unit (l d : ℕ) (j : Fin (l + d + 2)) :
    (revChart l d).symm (Pi.single j 1) = Markov.basis ((revAxisEquiv l d).symm j) := by
  apply (revChart l d).injective
  rw [LinearEquiv.apply_symm_apply]
  funext i
  change (Pi.single j (1 : ℚ) : Fin (l + d + 2) → ℚ) i =
    (Markov.coordinates (K := ℚ) (m := l) (n := d)).read ((revAxisEquiv l d).symm i)
      (Markov.basis ((revAxisEquiv l d).symm j))
  rw [Markov.basis_read, Pi.single_apply]
  simp only [Equiv.symm_apply_eq, Equiv.apply_symm_apply, eq_comm]

/-- Flattened affine loop `Markov.loop L.P L.p L.a L.c N` over `Fin (l + d + 2) → ℚ`. -/
noncomputable def revAffineLoop {d l : ℕ} (L : MarkovEmbed.Instance d l) (N : ℕ) :
    AffineThreshold.Loop ℚ (Fin (l + d + 2) → ℚ) (Fin (4 + 2 * d)) :=
  (Markov.loop L.P L.p L.a L.c N).numbered (revChart l d) (revGuardsEquiv d).symm

theorem revAffineLoop_time_iff {d l N : ℕ} (L : MarkovEmbed.Instance d l) (hN : 1 ≤ N) :
    L.hit N ↔ (revAffineLoop L N).Time N := by
  have h1 : L.hit N ↔ (Markov.loop L.P L.p L.a L.c N).Time N :=
    (MarkovEmbed.threshold_tests L hN).timeQ
  have h2 : (revAffineLoop L N).Time N ↔ (Markov.loop L.P L.p L.a L.c N).Time N :=
    not_congr ((Markov.loop L.P L.p L.a L.c N).path_numbered (revChart l d) (revGuardsEquiv d).symm (N + 1))
  exact h1.trans h2.symm

theorem revAffineLoop_fits {d l N s : ℕ} (L : MarkovEmbed.Instance d l)
    (hs : 1 < 2 ^ s) (hN : N < 2 ^ s) (hbits : L.fitsBits s) :
    (∀ i, Markov.Fits s (tableM (revAffineLoop L N) i)) ∧
    (∀ i, Markov.Fits s (tableW (revAffineLoop L N) i)) := by
  obtain ⟨hb, hu, hF, hG⟩ := Markov.forward_bits L.a L.c N L.P L.p s hs hN hbits.1 hbits.2
  have h0 : Markov.Fits s 0 := by simp [Markov.Fits, hs, zero_lt_one.trans hs]
  have h1 : Markov.Fits s 1 := by simp [Markov.Fits, hs]
  constructor
  · rintro ⟨i, j⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [tableM, Markov.M] using h1
      · simpa [tableM, Markov.M] using h0
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [tableM, Markov.M, revAffineLoop, Loop.numbered, revChart] using
          hu ((revAxisEquiv l d).symm i)
      · simp only [tableM, Markov.M, Matrix.of_apply, Fin.snoc_castSucc,
          revAffineLoop, Loop.numbered, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [revChart_symm_unit]
        exact hF ((revAxisEquiv l d).symm i) ((revAxisEquiv l d).symm j)
  · rintro ⟨i, j⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simpa [tableW, Markov.W, revAffineLoop, Loop.numbered, fits_neg_iff] using
        hb ((revGuardsEquiv d).symm i)
    · simp only [tableW, Markov.W, Fin.snoc_castSucc,
        revAffineLoop, Loop.numbered, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [revChart_symm_unit]
      exact hG ((revGuardsEquiv d).symm i) ((revAxisEquiv l d).symm j)

open Classical in
/-- Reverse compiler from Markov hitting inputs to affine runtime inputs. -/
noncomputable def compileMarkovToAffineTime (w : Word) : Word :=
  match decodeMarkovInput w with
  | some ⟨d, l, L, N⟩ =>
    if 1 ≤ N ∧ L.valid then
      encodeAffineInput ⟨4 + 2 * d, l + d + 2, revAffineLoop L N, N⟩
    else []
  | none => []

theorem compileMarkovToAffineTime_correct (w : Word) :
    markovHitRatLang w ↔ affineTimeRatLang (compileMarkovToAffineTime w) := by
  unfold compileMarkovToAffineTime
  cases hw : decodeMarkovInput w with
  | none =>
    simp only [markovHitRatLang, affineTimeRatLang, hw, decodeAffineInput_nil]
    constructor
    · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad
    · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad
  | some X =>
    rcases X with ⟨d, l, L, N⟩
    dsimp only
    by_cases hcond : 1 ≤ N ∧ L.valid
    · rw [if_pos hcond]
      simp only [markovHitRatLang, affineTimeRatLang]
      constructor
      · rintro ⟨d', l', N', L', hdec, _, _, hhit⟩
        rw [hw] at hdec
        cases Option.some.inj hdec
        exact ⟨4 + 2 * d, l + d + 2, revAffineLoop L N, N,
          decodeAffineInput_encodeAffineInput _, hcond.1,
          (revAffineLoop_time_iff L hcond.1).mp hhit⟩
      · rintro ⟨m', n', P', k', hdec, _, htime⟩
        rw [decodeAffineInput_encodeAffineInput] at hdec
        cases Option.some.inj hdec
        exact ⟨d, l, N, L, hw, hcond.1, hcond.2, (revAffineLoop_time_iff L hcond.1).mpr htime⟩
    · rw [if_neg hcond]
      simp only [markovHitRatLang, affineTimeRatLang, decodeAffineInput_nil]
      constructor
      · rintro ⟨d', l', N', L', hdec, hN', hval', _⟩
        rw [hw] at hdec
        cases Option.some.inj hdec
        exact absurd ⟨hN', hval'⟩ hcond
      · rintro ⟨_, _, _, _, hbad, _⟩; simp at hbad

noncomputable def theorem51ToAffineTimePoly : Polynomial ℕ :=
  affineSizePoly.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 4)

theorem length_compileMarkovToAffineTime_le (w : Word) :
    (compileMarkovToAffineTime w).length ≤ theorem51ToAffineTimePoly.eval w.length := by
  unfold compileMarkovToAffineTime
  cases hw : decodeMarkovInput w with
  | none => simp
  | some X =>
    rcases X with ⟨d, l, L, N⟩
    dsimp only
    by_cases hcond : 1 ≤ N ∧ L.valid
    · rw [if_pos hcond]
      have hw_eq : w = encodeMarkovInput ⟨d, l, L, N⟩ := (decodeMarkovInput_eq_some_iff w _).mp hw
      have hconv := encodeMarkovInput_converse_bounds L (N := N)
      rw [← hw_eq] at hconv
      obtain ⟨hw2, hd, hl, hN_lt, hbits⟩ := hconv
      have h1lt : 1 < 2 ^ w.length := Nat.one_lt_two_pow (by omega)
      obtain ⟨hM, hW⟩ := revAffineLoop_fits L h1lt hN_lt hbits
      have hlen := length_encodeAffineInput_le_poly (revAffineLoop L N)
        (show 4 + 2 * d ≤ 2 * w.length + 4 by omega)
        (show l + d + 2 ≤ 2 * w.length + 4 by omega) hN_lt hM hW
      refine hlen.trans ?_
      rw [theorem51ToAffineTimePoly, Polynomial.eval_comp]
      apply monotone_eval_nat affineSizePoly
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    · rw [if_neg hcond]; simp

/-- Reverse compiler from Markov hitting inputs to affine depth inputs (`compileToDepth ∘ compileMarkovToAffineTime`). -/
noncomputable def compileMarkovToAffineDepth (w : Word) : Word :=
  compileToDepth (compileMarkovToAffineTime w)

theorem compileMarkovToAffineDepth_correct (w : Word) :
    markovHitRatLang w ↔ affineDepthRatLang (compileMarkovToAffineDepth w) :=
  (compileMarkovToAffineTime_correct w).trans (compileToDepth_correct _)

noncomputable def theorem51ToAffineDepthPoly : Polynomial ℕ :=
  theorem50ToDepthPoly.comp theorem51ToAffineTimePoly

theorem length_compileMarkovToAffineDepth_le (w : Word) :
    (compileMarkovToAffineDepth w).length ≤ theorem51ToAffineDepthPoly.eval w.length := by
  refine (length_compileToDepth_le (compileMarkovToAffineTime w)).trans ?_
  rw [theorem51ToAffineDepthPoly, Polynomial.eval_comp]
  exact monotone_eval_nat theorem50ToDepthPoly (length_compileMarkovToAffineTime_le w)

/-- **Theorem 51 (`PolyBounded` summary)**:
1. `markovHitRatLang = markovHitRealLang`.
2. Both forward compilers (`compileAffineTimeToMarkov`, `compileAffineDepthToMarkov`) and both
   reverse compilers (`compileMarkovToAffineTime`, `compileMarkovToAffineDepth`) preserve decision
   membership and satisfy explicit `Polynomial ℕ` bit-length bounds. -/
theorem theorem51_polyBounded :
    markovHitRatLang = markovHitRealLang ∧
    (∀ w, affineTimeRatLang w ↔ markovHitRatLang (compileAffineTimeToMarkov w)) ∧
    (∀ w, (compileAffineTimeToMarkov w).length ≤ theorem51ToMarkovTimePoly.eval w.length) ∧
    (∀ w, affineDepthRatLang w ↔ markovHitRatLang (compileAffineDepthToMarkov w)) ∧
    (∀ w, (compileAffineDepthToMarkov w).length ≤ theorem51ToMarkovDepthPoly.eval w.length) ∧
    (∀ w, markovHitRatLang w ↔ affineTimeRatLang (compileMarkovToAffineTime w)) ∧
    (∀ w, (compileMarkovToAffineTime w).length ≤ theorem51ToAffineTimePoly.eval w.length) ∧
    (∀ w, markovHitRatLang w ↔ affineDepthRatLang (compileMarkovToAffineDepth w)) ∧
    (∀ w, (compileMarkovToAffineDepth w).length ≤ theorem51ToAffineDepthPoly.eval w.length) :=
  ⟨markovHitRatLang_eq_real,
    compileAffineTimeToMarkov_correct, length_compileAffineTimeToMarkov_le,
    compileAffineDepthToMarkov_correct, length_compileAffineDepthToMarkov_le,
    compileMarkovToAffineTime_correct, length_compileMarkovToAffineTime_le,
    compileMarkovToAffineDepth_correct, length_compileMarkovToAffineDepth_le⟩

/-- **Theorem 51 (`PolyReducible` equivalences in `CostModel`)**:
Given polynomial-time computability of the forward and reverse Theorem 51 compilers in `M`,
affine runtime/depth thresholds over `ℚ` and `ℝ` are pairwise `PolyReducible M`-equivalent
to Markov hitting over `ℚ` and `ℝ`. -/
theorem theorem51_polyReducible (M : CostModel)
    (p_tm p_dm p_mt p_md : M.Program) (t_tm t_dm t_mt t_md : ℕ → ℕ)
    (ht_tm : PolyTime t_tm) (hc_tm : Computes M p_tm compileAffineTimeToMarkov t_tm)
    (ht_dm : PolyTime t_dm) (hc_dm : Computes M p_dm compileAffineDepthToMarkov t_dm)
    (ht_mt : PolyTime t_mt) (hc_mt : Computes M p_mt compileMarkovToAffineTime t_mt)
    (ht_md : PolyTime t_md) (hc_md : Computes M p_md compileMarkovToAffineDepth t_md) :
    PolyReducible M affineTimeRatLang markovHitRatLang ∧
    PolyReducible M affineDepthRatLang markovHitRatLang ∧
    PolyReducible M markovHitRatLang affineTimeRatLang ∧
    PolyReducible M markovHitRatLang affineDepthRatLang ∧
    PolyReducible M affineTimeRealLang markovHitRealLang ∧
    PolyReducible M affineDepthRealLang markovHitRealLang ∧
    PolyReducible M markovHitRealLang affineTimeRealLang ∧
    PolyReducible M markovHitRealLang affineDepthRealLang := by
  have htm : PolyReducible M affineTimeRatLang markovHitRatLang :=
    ⟨compileAffineTimeToMarkov, p_tm, t_tm, ht_tm, hc_tm, compileAffineTimeToMarkov_correct⟩
  have hdm : PolyReducible M affineDepthRatLang markovHitRatLang :=
    ⟨compileAffineDepthToMarkov, p_dm, t_dm, ht_dm, hc_dm, compileAffineDepthToMarkov_correct⟩
  have hmt : PolyReducible M markovHitRatLang affineTimeRatLang :=
    ⟨compileMarkovToAffineTime, p_mt, t_mt, ht_mt, hc_mt, compileMarkovToAffineTime_correct⟩
  have hmd : PolyReducible M markovHitRatLang affineDepthRatLang :=
    ⟨compileMarkovToAffineDepth, p_md, t_md, ht_md, hc_md, compileMarkovToAffineDepth_correct⟩
  refine ⟨htm, hdm, hmt, hmd, ?_, ?_, ?_, ?_⟩
  · simpa only [affineTimeRatLang_eq_real, markovHitRatLang_eq_real] using htm
  · simpa only [affineDepthRatLang_eq_real, markovHitRatLang_eq_real] using hdm
  · simpa only [affineTimeRatLang_eq_real, markovHitRatLang_eq_real] using hmt
  · simpa only [affineDepthRatLang_eq_real, markovHitRatLang_eq_real] using hmd

/-! ## 6. Theorem 52: Nondeterministic Polynomial Verification in `NP^DetSign` -/

/-- Canonical binary serializer for `Determinant.Label m n k`. -/
def encodeLabel {m n k : ℕ} : Determinant.Label m n k → Word
  | .inl (t, l) => pair [true] (pair (encodeNat t.val) (encodeNat l.val))
  | .inr j => pair [false] (encodeNat j.val)

/-- Total inverse decoder for `Determinant.Label m n k`. -/
def decodeLabel (m n k : ℕ) (w : Word) : Option (Determinant.Label m n k) :=
  match unpair w with
  | some ([true], body) =>
    match unpair body with
    | some (wt, wl) =>
      match decodeNat wt, decodeNat wl with
      | some t, some l =>
        if ht : t < k + 1 then
          if hl : l < m then some (.inl (⟨t, ht⟩, ⟨l, hl⟩)) else none
        else none
      | _, _ => none
    | none => none
  | some ([false], wj) =>
    match decodeNat wj with
    | some j => if hj : j < n + 1 then some (.inr ⟨j, hj⟩) else none
    | none => none
  | _ => none

@[simp] theorem decodeLabel_encodeLabel {m n k : ℕ} (x : Determinant.Label m n k) :
    decodeLabel m n k (encodeLabel x) = some x := by
  rcases x with ⟨t, l⟩ | j
  · unfold encodeLabel decodeLabel
    simp only [unpair_pair, decodeNat_encodeNat, t.isLt, l.isLt, ↓reduceDIte]
  · unfold encodeLabel decodeLabel
    simp only [unpair_pair, decodeNat_encodeNat, j.isLt, ↓reduceDIte]

theorem decodeLabel_eq_some_iff {m n k : ℕ} (w : Word) (x : Determinant.Label m n k) :
    decodeLabel m n k w = some x ↔ w = encodeLabel x := by
  constructor
  · intro hw
    unfold decodeLabel at hw
    cases hu : unpair w with
    | none => simp [hu] at hw
    | some p =>
      rcases p with ⟨tag, body⟩
      simp only [hu] at hw
      cases tag with
      | nil => simp at hw
      | cons b bs =>
        cases bs with
        | cons _ _ => cases b <;> simp at hw
        | nil =>
          cases b
          · simp only at hw
            cases hdj : decodeNat body with
            | none => simp [hdj] at hw
            | some j =>
              simp only [hdj] at hw
              split at hw
              · rename_i hj
                obtain rfl := Option.some.inj hw
                have hwj := (decodeNat_eq_some_iff body j).mp hdj
                simp [encodeLabel, ← hwj, ← pair_of_unpair hu]
              · simp at hw
          · simp only at hw
            cases hu1 : unpair body with
            | none => simp [hu1] at hw
            | some p1 =>
              rcases p1 with ⟨wt, wl⟩
              simp only [hu1] at hw
              cases hdt : decodeNat wt with
              | none => simp [hdt] at hw
              | some t =>
                cases hdl : decodeNat wl with
                | none => simp [hdt, hdl] at hw
                | some l =>
                  simp only [hdt, hdl] at hw
                  split at hw
                  · rename_i ht
                    split at hw
                    · rename_i hl
                      obtain rfl := Option.some.inj hw
                      have hwt := (decodeNat_eq_some_iff wt t).mp hdt
                      have hwl := (decodeNat_eq_some_iff wl l).mp hdl
                      simp [encodeLabel, ← hwt, ← hwl, ← pair_of_unpair hu1, ← pair_of_unpair hu]
                    · simp at hw
                  · simp at hw
  · rintro rfl
    exact decodeLabel_encodeLabel x

/-- Canonical binary serializer for `Determinant.Guess m n k`. -/
def encodeGuess {m n k : ℕ} (g : Determinant.Guess m n k) : Word :=
  encodeList encodeLabel (List.ofFn g)

/-- Total inverse decoder for `Determinant.Guess m n k`. -/
def decodeGuess (m n k : ℕ) (w : Word) : Option (Determinant.Guess m n k) :=
  match decodeList (decodeLabel m n k) w with
  | some xs =>
    if hx : xs.length = n + 1 then some (fun i => xs[i.val]'(by rw [hx]; exact i.isLt)) else none
  | none => none

@[simp] theorem decodeGuess_encodeGuess {m n k : ℕ} (g : Determinant.Guess m n k) :
    decodeGuess m n k (encodeGuess g) = some g := by
  unfold decodeGuess encodeGuess
  rw [decodeList_encodeList decodeLabel_encodeLabel]
  dsimp only
  rw [dif_pos (by simp)]
  congr 1
  funext i
  rw [List.getElem_ofFn]

theorem decodeGuess_eq_some_iff {m n k : ℕ} (w : Word) (g : Determinant.Guess m n k) :
    decodeGuess m n k w = some g ↔ w = encodeGuess g := by
  constructor
  · intro hw
    unfold decodeGuess at hw
    cases hdl : decodeList (decodeLabel m n k) w with
    | none => simp [hdl] at hw
    | some xs =>
      simp only [hdl] at hw
      split at hw
      · rename_i hx
        obtain rfl := Option.some.inj hw
        have hw_eq := (decodeList_eq_some_iff decodeLabel_eq_some_iff w xs).mp hdl
        have hxs : List.ofFn (fun i : Fin (n + 1) => xs[i.val]'(by rw [hx]; exact i.isLt)) = xs :=
          list_ofFn_getElem xs hx
        unfold encodeGuess
        rw [hxs, hw_eq]
      · simp at hw
  · rintro rfl
    exact decodeGuess_encodeGuess g

/-- Canonical binary serializer for `TimedRows.Block 0`. -/
def encodeBlock0 (u : TimedRows.Block 0) : Word :=
  pair (unary u.dim)
    (pair (encodeNat u.e)
      (pair (encodeMatrixList encodeInt u.M)
        (pair (encodeList encodeInt (List.ofFn u.a))
          (encodeList encodeInt (List.ofFn u.b)))))

/-- Total inverse decoder for `TimedRows.Block 0`. -/
def decodeBlock0 (w : Word) : Option (TimedRows.Block 0) :=
  match unpair w with
  | some (wd, r1) =>
    match decodeUnary wd, unpair r1 with
    | some d, some (we, r2) =>
      match decodeNat we, unpair r2 with
      | some e, some (wM, r3) =>
        match decodeMatrixList d d decodeInt wM, unpair r3 with
        | some M, some (wa, wb) =>
          match decodeList decodeInt wa, decodeList decodeInt wb with
          | some la, some lb =>
            if ha : la.length = d then
              if hb : lb.length = d then
                some ⟨d, Matrix.of M, fun i => la[i.val]'(ha ▸ i.isLt),
                  fun i => lb[i.val]'(hb ▸ i.isLt), e, none⟩
              else none
            else none
          | _, _ => none
        | _, _ => none
      | _, _ => none
    | _, _ => none
  | none => none

@[simp] theorem decodeBlock0_encodeBlock0 (u : TimedRows.Block 0) :
    decodeBlock0 (encodeBlock0 u) = some u := by
  unfold decodeBlock0 encodeBlock0
  simp only [unpair_pair, decodeUnary_unary, decodeNat_encodeNat,
    decodeMatrixList_encodeMatrixList decodeInt_encodeInt,
    decodeList_encodeList decodeInt_encodeInt]
  have ha : (List.ofFn u.a).length = u.dim := List.length_ofFn
  have hb : (List.ofFn u.b).length = u.dim := List.length_ofFn
  rw [dif_pos ha, dif_pos hb]
  congr 1
  rcases u with ⟨d, M, a, b, e, arg⟩
  have harg : none = arg := by
    cases arg with
    | none => rfl
    | some j => exact Fin.elim0 j
  dsimp only
  congr 1
  · funext i; simp
  · funext i; simp

theorem decodeBlock0_eq_some_iff (w : Word) (u : TimedRows.Block 0) :
    decodeBlock0 w = some u ↔ w = encodeBlock0 u := by
  constructor
  · intro hw
    unfold decodeBlock0 at hw
    cases hu0 : unpair w with
    | none => simp [hu0] at hw
    | some p0 =>
      rcases p0 with ⟨wd, r1⟩
      simp only [hu0] at hw
      cases hdd : decodeUnary wd with
      | none => simp [hdd] at hw
      | some d =>
        cases hu1 : unpair r1 with
        | none => simp [hdd, hu1] at hw
        | some p1 =>
          rcases p1 with ⟨we, r2⟩
          simp only [hdd, hu1] at hw
          cases hde : decodeNat we with
          | none => simp [hde] at hw
          | some e =>
            cases hu2 : unpair r2 with
            | none => simp [hde, hu2] at hw
            | some p2 =>
              rcases p2 with ⟨wM, r3⟩
              simp only [hde, hu2] at hw
              cases hdM : decodeMatrixList d d decodeInt wM with
              | none => simp [hdM] at hw
              | some M =>
                cases hu3 : unpair r3 with
                | none => simp [hdM, hu3] at hw
                | some p3 =>
                  rcases p3 with ⟨wa, wb⟩
                  simp only [hdM, hu3] at hw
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
                          have hwd := (decodeUnary_eq_some_iff wd d).mp hdd
                          have hwe := (decodeNat_eq_some_iff we e).mp hde
                          have hwM := (decodeMatrixList_eq_some_iff decodeInt_eq_some_iff wM M).mp hdM
                          have hwa := (decodeList_eq_some_iff decodeInt_eq_some_iff wa la).mp hda
                          have hwb := (decodeList_eq_some_iff decodeInt_eq_some_iff wb lb).mp hdb
                          have hla : List.ofFn (fun i : Fin d => la[i.val]'(ha ▸ i.isLt)) = la :=
                            list_ofFn_getElem la ha
                          have hlb : List.ofFn (fun i : Fin d => lb[i.val]'(hb ▸ i.isLt)) = lb :=
                            list_ofFn_getElem lb hb
                          have hM_of : (Matrix.of M : Fin d → Fin d → ℤ) = M := rfl
                          unfold encodeBlock0
                          dsimp only
                          rw [hM_of, hla, hlb, ← hwd, ← hwe, ← hwM, ← hwa, ← hwb,
                            ← pair_of_unpair hu3, ← pair_of_unpair hu2,
                            ← pair_of_unpair hu1, ← pair_of_unpair hu0]
                        · simp at hw
                      · simp at hw
  · rintro rfl
    exact decodeBlock0_encodeBlock0 u

/-- Canonical binary serializer for `Determinant.Input r` (`r × r` matrix of `TimedRows.Block 0`). -/
def encodeBlockMatrix {r : ℕ} (A : Determinant.Input r) : Word :=
  pair (unary r) (encodeMatrixList encodeBlock0 A)

/-- Total inverse decoder for `Determinant.Input r`. -/
def decodeBlockMatrix (w : Word) : Option (Σ r : ℕ, Determinant.Input r) :=
  match unpair w with
  | some (wr, wA) =>
    match decodeUnary wr with
    | some r =>
      match decodeMatrixList r r decodeBlock0 wA with
      | some A => some ⟨r, A⟩
      | none => none
    | none => none
  | none => none

@[simp] theorem decodeBlockMatrix_encodeBlockMatrix {r : ℕ} (A : Determinant.Input r) :
    decodeBlockMatrix (encodeBlockMatrix A) = some ⟨r, A⟩ := by
  unfold decodeBlockMatrix encodeBlockMatrix
  simp [decodeMatrixList_encodeMatrixList decodeBlock0_encodeBlock0]

/-- Explicit polynomial bounding `(encodeGuess g).length` in `s` when `m, n ≤ s` and `k < 2 ^ s`. -/
noncomputable def guessLengthPoly : Polynomial ℕ :=
  (Polynomial.C 2 * (Polynomial.C 2 * (Polynomial.C 2 * (Polynomial.X + Polynomial.C 2) +
    (Polynomial.X + Polynomial.C 1) + Polynomial.C 2) + Polynomial.C 4) + Polynomial.C 2) *
    (Polynomial.X + Polynomial.C 1)

theorem length_encodeGuess_le_poly {m n k s : ℕ} (hm : m ≤ s) (hn : n ≤ s) (hk : k < 2 ^ s)
    (g : Determinant.Guess m n k) :
    (encodeGuess g).length ≤ guessLengthPoly.eval s := by
  have hlab : ∀ x ∈ List.ofFn g,
      (encodeLabel x).length ≤
        2 * (2 * (s + 2) + (s + 1) + 2) + 4 := by
    intro x _
    rcases x with ⟨t, l⟩ | j
    · have ht : t.val < 2 ^ (s + 1) := t.isLt.trans_le (by rw [pow_succ]; omega)
      have hl : l.val < 2 ^ s := l.isLt.trans_le (hm.trans (Nat.lt_two_pow_self (n := s)).le)
      have hlt := length_encodeNat_le_of_lt ht
      have hll := length_encodeNat_le_of_lt hl
      simp only [encodeLabel, length_pair, List.length_singleton]
      omega
    · have hj : j.val < 2 ^ (s + 1) := by
        have h1 : n + 1 ≤ 2 ^ (s + 1) := by rw [pow_succ]; have := Nat.lt_two_pow_self (n := s); omega
        exact j.isLt.trans_le h1
      have hlj := length_encodeNat_le_of_lt hj
      simp only [encodeLabel, length_pair, List.length_singleton]
      omega
  have hlen := length_encodeList_le hlab
  rw [List.length_ofFn] at hlen
  refine hlen.trans ?_
  have hmul : (n + 1) * (2 * (2 * (2 * (s + 2) + (s + 1) + 2) + 4) + 2) ≤
      (2 * (2 * (2 * (s + 2) + (s + 1) + 2) + 4) + 2) * (s + 1) := by
    rw [Nat.mul_comm _ (s + 1)]
    exact Nat.mul_le_mul_right _ (by omega)
  simp only [guessLengthPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  omega

/-- Explicit polynomial bounding `Determinant.questionBits m n s` when `m, n ≤ s`. -/
noncomputable def questionBitsPoly : Polynomial ℕ :=
  Polynomial.X * ((Polynomial.X + Polynomial.C 1) * (Polynomial.X + Polynomial.C 1) +
    Polynomial.X * (Polynomial.X + Polynomial.C 1) + Polynomial.C 1) +
    Polynomial.X + Polynomial.C 2

theorem questionBits_le_poly {m n s : ℕ} (hm : m ≤ s) (hn : n ≤ s) :
    Determinant.questionBits m n s ≤ questionBitsPoly.eval s := by
  unfold Determinant.questionBits Markov.heightBudget
  have h1 : (n + 1) * (n + 1) ≤ (s + 1) * (s + 1) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : m * (n + 1) ≤ s * (s + 1) := Nat.mul_le_mul hm (by omega)
  have h3 := Nat.mul_le_mul_left s (show (n + 1) * (n + 1) + m * (n + 1) + 1 ≤
    (s + 1) * (s + 1) + s * (s + 1) + 1 by omega)
  simp only [questionBitsPoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Explicit polynomial bounding `(encodeBlock0 u).length` for `Short n k b u`. -/
noncomputable def block0LengthPoly : Polynomial ℕ :=
  Polynomial.C 2 * (Polynomial.X + Polynomial.C 1) + Polynomial.C 10 +
    Polynomial.C 2 * (Polynomial.X + Polynomial.C 1) +
    Polynomial.C 2 * ((Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * ((Polynomial.X + Polynomial.C 1) *
      (Polynomial.C 2 * (Polynomial.X + Polynomial.C 2) + Polynomial.C 2)) + Polynomial.C 2)) +
    Polynomial.C 3 * ((Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * (Polynomial.X + Polynomial.C 2) + Polynomial.C 2))

theorem length_encodeBlock0_le_poly {n k b D : ℕ} {u : TimedRows.Block 0}
    (hshort : Determinant.Short n k b u) (hn : n ≤ D) (hb : b ≤ D) :
    (encodeBlock0 u).length ≤ block0LengthPoly.eval D := by
  set E := D + 1
  have hdim : u.dim ≤ E := hshort.dimension.trans (by omega)
  have hM : ∀ i j : Fin u.dim, (encodeInt (u.M i j)).length ≤ D + 2 := fun i j =>
    (length_encodeInt_le_of_lt (hshort.width.mat i j)).trans (by omega)
  have ha : ∀ z ∈ List.ofFn u.a, (encodeInt z).length ≤ D + 2 := by
    intro z hz
    rw [List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    exact (length_encodeInt_le_of_lt (hshort.width.left i)).trans (by omega)
  have hb_list : ∀ z ∈ List.ofFn u.b, (encodeInt z).length ≤ D + 2 := by
    intro z hz
    rw [List.mem_ofFn] at hz
    obtain ⟨i, rfl⟩ := hz
    exact (length_encodeInt_le_of_lt (hshort.width.right i)).trans (by omega)
  have he : (encodeNat u.e).length ≤ D + 1 :=
    (length_encodeNat_le_of_lt hshort.width.exp).trans (by omega)
  have hM_len : (encodeMatrixList encodeInt u.M).length ≤
      (D + 1) * (2 * ((D + 1) * (2 * (D + 2) + 2)) + 2) :=
    (length_encodeMatrixList_le u.M hM).trans
      (Nat.mul_le_mul hdim (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_right _ hdim)) 2))
  have ha_len : (encodeList encodeInt (List.ofFn u.a)).length ≤ (D + 1) * (2 * (D + 2) + 2) := by
    have h1 := length_encodeList_le ha
    rw [List.length_ofFn] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hdim)
  have hb_len : (encodeList encodeInt (List.ofFn u.b)).length ≤ (D + 1) * (2 * (D + 2) + 2) := by
    have h1 := length_encodeList_le hb_list
    rw [List.length_ofFn] at h1
    exact h1.trans (Nat.mul_le_mul_right _ hdim)
  unfold encodeBlock0
  simp only [length_pair, length_unary, block0LengthPoly, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  dsimp only [E] at hdim
  omega

/-- Explicit polynomial bounding `(encodeBlockMatrix (Determinant.questions P g q)).length` in `w.length`. -/
noncomputable def questionLengthPoly : Polynomial ℕ :=
  Polynomial.C 2 * (Polynomial.X + Polynomial.C 1) + Polynomial.C 2 +
    (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * ((Polynomial.X + Polynomial.C 1) *
      (Polynomial.C 2 * block0LengthPoly.comp questionBitsPoly + Polynomial.C 2)) + Polynomial.C 2)

theorem length_encodeBlockMatrix_questions_le_poly {m n k s : ℕ}
    (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m))
    (hm : m ≤ s) (hn : n ≤ s) (hk : k < 2 ^ s)
    (hM : ∀ i, Markov.Fits s (tableM P i)) (hW : ∀ i, Markov.Fits s (tableW P i))
    (g : Determinant.Guess m n k) (q : Determinant.Query (n + 1)) :
    (encodeBlockMatrix (Determinant.questions P g q)).length ≤ questionLengthPoly.eval s := by
  have hshort := Determinant.question_short P hk hM hW g q
  have hqb : Determinant.questionBits m n s ≤ questionBitsPoly.eval s := questionBits_le_poly hm hn
  have hsn : s ≤ questionBitsPoly.eval s := by
    simp only [questionBitsPoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hent : ∀ i j : Fin (n + 1),
      (encodeBlock0 (Determinant.questions P g q i j)).length ≤
        block0LengthPoly.eval (questionBitsPoly.eval s) := fun i j =>
    length_encodeBlock0_le_poly (hshort i j) (hn.trans hsn) hqb
  have hmat := (length_encodeMatrixList_le (Determinant.questions P g q) hent).trans
    (Nat.mul_le_mul (show n + 1 ≤ s + 1 by omega)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul_right _ (show n + 1 ≤ s + 1 by omega))) 2))
  unfold encodeBlockMatrix
  simp only [length_pair, length_unary, questionLengthPoly, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Polynomial bounding `(encodeGuess g).length` for the depth verification `(m + 4, n + 2)`. -/
noncomputable def depthGuessLengthPoly : Polynomial ℕ :=
  guessLengthPoly.comp (Polynomial.X + Polynomial.C 4)

/-- Polynomial bounding `(encodeBlockMatrix (Determinant.questions (flatten (P.toTime k)) g q)).length`. -/
noncomputable def depthQuestionLengthPoly : Polynomial ℕ :=
  questionLengthPoly.comp (Polynomial.X + Polynomial.C 4)

/-- **Theorem 52 (`PolyBounded` oracle verification summary)**:
For any valid serialized affine input `w = encodeAffineInput ⟨m, n, P, k⟩` with `1 ≤ k`,
1. Both runtime (`Guess m n k`) and depth (`Guess (m + 4) (n + 2) k`) witnesses have binary
   lengths bounded by `guessLengthPoly` and `depthGuessLengthPoly` evaluated at `w.length`.
2. Both nonadaptive query families have size `≤ 2 * w.length + 8` and each matrix-power
   determinant-sign query has binary length bounded by `questionLengthPoly` and
   `depthQuestionLengthPoly` evaluated at `w.length`. -/
theorem theorem52_polyBounded_oracle {m n k : ℕ}
    (P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m)) (hk : 1 ≤ k) :
    let w := encodeAffineInput ⟨m, n, P, k⟩
    (∀ g : Determinant.Guess m n k,
      (encodeGuess g).length ≤ guessLengthPoly.eval w.length ∧
      Fintype.card (Determinant.Query (n + 1)) ≤ 2 * w.length + 4 ∧
      ∀ q, (encodeBlockMatrix (Determinant.questions P g q)).length ≤ questionLengthPoly.eval w.length) ∧
    (∀ g : Determinant.Guess (m + 4) (n + 2) k,
      (encodeGuess g).length ≤ depthGuessLengthPoly.eval w.length ∧
      Fintype.card (Determinant.Query (n + 3)) ≤ 2 * w.length + 8 ∧
      ∀ q, (encodeBlockMatrix (Determinant.questions (MarkovEmbed.flatten (P.toTime k)) g q)).length ≤
        depthQuestionLengthPoly.eval w.length) ∧
    ((P.Time k ↔ ∃ g : Determinant.Guess m n k, Determinant.check P Determinant.signOracle g = true) ∧
     ((castLoop ℝ P).Time k ↔ ∃ g : Determinant.Guess m n k, Determinant.check P Determinant.signOracle g = true) ∧
     (P.Depth k ↔ ∃ g : Determinant.Guess (m + 4) (n + 2) k,
       Determinant.check (MarkovEmbed.flatten (P.toTime k)) Determinant.signOracle g = true) ∧
     ((castLoop ℝ P).Depth k ↔ ∃ g : Determinant.Guess (m + 4) (n + 2) k,
       Determinant.check (MarkovEmbed.flatten (P.toTime k)) Determinant.signOracle g = true)) := by
  intro w
  obtain ⟨_, hm, hn, hk_lt, hM, hW, _⟩ := encodeAffineInput_converse_bounds k P
  have hm' : m ≤ w.length := hm
  have hn' : n ≤ w.length := hn
  have hk_lt' : k < 2 ^ (w.length + 4) :=
    hk_lt.trans_le (Nat.pow_le_pow_right (by decide) (by dsimp only [w]; omega))
  have hM' := MarkovEmbed.clock_M_fits P k hM
  have hW' := MarkovEmbed.clock_W_fits P hk_lt hW
  have hM'' : ∀ i, Markov.Fits (w.length + 4) (tableM (MarkovEmbed.flatten (P.toTime k)) i) :=
    fun i => fits_mono (by dsimp only [w]; omega) (hM' i)
  have hW'' : ∀ i, Markov.Fits (w.length + 4) (tableW (MarkovEmbed.flatten (P.toTime k)) i) :=
    fun i => fits_mono (by dsimp only [w]; omega) (hW' i)
  refine ⟨?_, ?_, Determinant.theorem52_oracle P hk⟩
  · intro g
    refine ⟨length_encodeGuess_le_poly hm' hn' hk_lt g, ?_, ?_⟩
    · rw [Determinant.count_queries]; omega
    · exact fun q => length_encodeBlockMatrix_questions_le_poly P hm' hn' hk_lt hM hW g q
  · intro g
    refine ⟨?_, ?_, ?_⟩
    · rw [depthGuessLengthPoly, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      exact length_encodeGuess_le_poly (by omega) (by omega) hk_lt' g
    · rw [Determinant.count_queries]; omega
    · intro q
      rw [depthQuestionLengthPoly, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_C]
      exact length_encodeBlockMatrix_questions_le_poly _ (by omega) (by omega) hk_lt' hM'' hW'' g q

/-- Serialized Theorem 52 runtime verifier language relative to `Determinant.signOracle`. -/
noncomputable def theorem52TimeVerifier : Lang := fun z =>
  ∃ x gWord : Word, z = pair x gWord ∧
    ∃ m n k : ℕ, ∃ P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m),
    ∃ g : Determinant.Guess m n k,
      decodeAffineInput x = some ⟨m, n, P, k⟩ ∧ 1 ≤ k ∧
        decodeGuess m n k gWord = some g ∧
        Determinant.check P Determinant.signOracle g = true

/-- Serialized Theorem 52 depth verifier language relative to `Determinant.signOracle`. -/
noncomputable def theorem52DepthVerifier : Lang := fun z =>
  ∃ x gWord : Word, z = pair x gWord ∧
    ∃ m n k : ℕ, ∃ P : AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin m),
    ∃ g : Determinant.Guess (m + 4) (n + 2) k,
      decodeAffineInput x = some ⟨m, n, P, k⟩ ∧ 1 ≤ k ∧
        decodeGuess (m + 4) (n + 2) k gWord = some g ∧
        Determinant.check (MarkovEmbed.flatten (P.toTime k)) Determinant.signOracle g = true

/-- **Theorem 52 (`InNP` in a `DetSign`-oracle `CostModel`)**:
If `M` (representing `P^DetSign`) decides the serialized nonadaptive verifiers
`theorem52TimeVerifier` and `theorem52DepthVerifier` in polynomial time, then affine runtime
threshold and affine depth threshold (over both `ℚ` and `ℝ`) belong to `InNP M`. -/
theorem theorem52_inNP_of_signOracle (M : CostModel)
    (v_time v_depth : M.Program) (t_time t_depth : ℕ → ℕ)
    (ht_time : PolyTime t_time) (hd_time : Decides M v_time theorem52TimeVerifier t_time)
    (ht_depth : PolyTime t_depth) (hd_depth : Decides M v_depth theorem52DepthVerifier t_depth) :
    InNP M affineTimeRatLang ∧
    InNP M affineTimeRealLang ∧
    InNP M affineDepthRatLang ∧
    InNP M affineDepthRealLang := by
  have hNP_time : InNP M affineTimeRatLang := by
    refine ⟨theorem52TimeVerifier, v_time, t_time, guessLengthPoly, ht_time, hd_time, fun x => ?_⟩
    constructor
    · rintro ⟨m, n, P, k, hdec, hk, htime⟩
      have hx_eq : x = encodeAffineInput ⟨m, n, P, k⟩ := (decodeAffineInput_eq_some_iff x _).mp hdec
      obtain ⟨g, hg⟩ := (Determinant.time_verification P Determinant.signOracle
        Determinant.signOracle_correct k).mp htime
      have hlen : (encodeGuess g).length ≤ guessLengthPoly.eval x.length := by
        rw [hx_eq]
        exact ((theorem52_polyBounded_oracle P hk).1 g).1
      exact ⟨encodeGuess g, hlen, x, encodeGuess g, rfl, m, n, k, P, g,
        hdec, hk, decodeGuess_encodeGuess g, hg⟩
    · rintro ⟨gWord, _, x', gWord', hpair, m, n, k, P, g, hdec, hk, _, hchk⟩
      obtain ⟨rfl, rfl⟩ := pair_inj hpair
      have htime := (Determinant.time_verification P Determinant.signOracle
        Determinant.signOracle_correct k).mpr ⟨g, hchk⟩
      exact ⟨m, n, P, k, hdec, hk, htime⟩
  have hNP_depth : InNP M affineDepthRatLang := by
    refine ⟨theorem52DepthVerifier, v_depth, t_depth, depthGuessLengthPoly, ht_depth, hd_depth, fun x => ?_⟩
    constructor
    · rintro ⟨m, n, P, k, hdec, hk, hdepth⟩
      have hx_eq : x = encodeAffineInput ⟨m, n, P, k⟩ := (decodeAffineInput_eq_some_iff x _).mp hdec
      obtain ⟨g, hg⟩ := (Determinant.depth_verification P Determinant.signOracle
        Determinant.signOracle_correct hk).mp hdepth
      have hlen : (encodeGuess g).length ≤ depthGuessLengthPoly.eval x.length := by
        rw [hx_eq]
        exact ((theorem52_polyBounded_oracle P hk).2.1 g).1
      exact ⟨encodeGuess g, hlen, x, encodeGuess g, rfl, m, n, k, P, g,
        hdec, hk, decodeGuess_encodeGuess g, hg⟩
    · rintro ⟨gWord, _, x', gWord', hpair, m, n, k, P, g, hdec, hk, _, hchk⟩
      obtain ⟨rfl, rfl⟩ := pair_inj hpair
      have hdepth := (Determinant.depth_verification P Determinant.signOracle
        Determinant.signOracle_correct hk).mpr ⟨g, hchk⟩
      exact ⟨m, n, P, k, hdec, hk, hdepth⟩
  refine ⟨hNP_time, ?_, hNP_depth, ?_⟩
  · simpa only [affineTimeRatLang_eq_real] using hNP_time
  · simpa only [affineDepthRatLang_eq_real] using hNP_depth

/-! ## 7. Lemma 53: Prescribed-Time Matrix-Power Equations -/

/-- Canonical binary serializer for `Option ℕ`. -/
def encodeOptNat : Option ℕ → Word
  | none => [false]
  | some n => true :: encodeNat n

/-- Total inverse decoder for `Option ℕ`. -/
def decodeOptNat : Word → Option (Option ℕ)
  | [false] => some none
  | true :: rest => (decodeNat rest).map some
  | _ => none

@[simp] theorem decodeOptNat_encodeOptNat (x : Option ℕ) :
    decodeOptNat (encodeOptNat x) = some x := by
  cases x with
  | none => rfl
  | some n => simp [encodeOptNat, decodeOptNat]

theorem decodeOptNat_eq_some_iff (w : Word) (x : Option ℕ) :
    decodeOptNat w = some x ↔ w = encodeOptNat x := by
  constructor
  · intro hw
    cases w with
    | nil => simp [decodeOptNat] at hw
    | cons b bs =>
      cases b
      · cases bs with
        | nil =>
          simp only [decodeOptNat, Option.some.injEq] at hw
          subst hw; rfl
        | cons _ _ => simp [decodeOptNat] at hw
      · simp only [decodeOptNat, Option.map_eq_some_iff] at hw
        obtain ⟨n, hn, rfl⟩ := hw
        have hbs := (decodeNat_eq_some_iff bs n).mp hn
        simp [encodeOptNat, hbs]
  · rintro rfl
    exact decodeOptNat_encodeOptNat x

theorem length_encodeOptNat_le_of_lt {x : Option ℕ} {b : ℕ}
    (hx : ∀ n, x = some n → n < 2 ^ b) :
    (encodeOptNat x).length ≤ b + 2 := by
  cases x with
  | none => simp [encodeOptNat]
  | some n =>
    simp only [encodeOptNat, List.length_cons]
    have := length_encodeNat_le_of_lt (hx n rfl)
    omega

theorem sum_length_le_encodeList {α : Type} {enc : α → Word} (l : List α) :
    (l.map fun x => (enc x).length).sum ≤ (encodeList enc l).length := by
  induction l with
  | nil => simp [encodeList]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, encodeList, length_pair]
    omega

/-- Single matrix-power occurrence data for `PinTime.Input ℚ`. -/
structure PinOccurrence (n : ℕ) where
  dim : ℕ
  M : Matrix (Fin dim) (Fin dim) ℚ
  a : Fin dim → ℚ
  b : Fin dim → ℚ
  exponent : ℕ
  index : Option (Fin n)

/-- Canonical binary serializer for `PinOccurrence n` (storing `exponent` in binary via `encodeNat`). -/
def encodePinOccurrence {n : ℕ} (o : PinOccurrence n) : Word :=
  pair (unary o.dim)
    (pair (encodeNat o.exponent)
      (pair (encodeOptNat (o.index.map Fin.val))
        (pair (encodeMatrixList encodeRat o.M)
          (pair (encodeList encodeRat (List.ofFn o.a))
            (encodeList encodeRat (List.ofFn o.b))))))

/-- Total inverse decoder for `PinOccurrence n`. -/
def decodePinOccurrence (n : ℕ) (w : Word) : Option (PinOccurrence n) :=
  match unpair w with
  | some (wd, r1) =>
    match decodeUnary wd, unpair r1 with
    | some d, some (we, r2) =>
      match decodeNat we, unpair r2 with
      | some exp, some (widx, r3) =>
        match decodeOptNat widx, unpair r3 with
        | some idxOpt, some (wM, r4) =>
          match decodeMatrixList d d decodeRat wM, unpair r4 with
          | some M, some (wa, wb) =>
            match decodeList decodeRat wa, decodeList decodeRat wb with
            | some la, some lb =>
              if ha : la.length = d then
                if hb : lb.length = d then
                  match idxOpt with
                  | none =>
                    some ⟨d, Matrix.of M, fun i => la[i.val]'(ha ▸ i.isLt),
                      fun i => lb[i.val]'(hb ▸ i.isLt), exp, none⟩
                  | some j =>
                    if hj : j < n then
                      some ⟨d, Matrix.of M, fun i => la[i.val]'(ha ▸ i.isLt),
                        fun i => lb[i.val]'(hb ▸ i.isLt), exp, some ⟨j, hj⟩⟩
                    else none
                else none
              else none
            | _, _ => none
          | _, _ => none
        | _, _ => none
      | _, _ => none
    | _, _ => none
  | none => none

@[simp] theorem decodePinOccurrence_encodePinOccurrence {n : ℕ} (o : PinOccurrence n) :
    decodePinOccurrence n (encodePinOccurrence o) = some o := by
  rcases o with ⟨d, M, a, b, exp, idx⟩
  unfold decodePinOccurrence encodePinOccurrence
  simp only [unpair_pair, decodeUnary_unary, decodeNat_encodeNat, decodeOptNat_encodeOptNat,
    decodeMatrixList_encodeMatrixList decodeRat_encodeRat,
    decodeList_encodeList decodeRat_encodeRat]
  have ha : (List.ofFn a).length = d := List.length_ofFn
  have hb : (List.ofFn b).length = d := List.length_ofFn
  rw [dif_pos ha, dif_pos hb]
  cases idx with
  | none =>
    simp only [Option.map_none]
    congr 1
    have hM : (Matrix.of M : Fin d → Fin d → ℚ) = M := rfl
    congr 1
    · funext i; simp
    · funext i; simp
  | some j =>
    simp only [Option.map_some, dif_pos j.isLt]
    congr 1
    congr 1
    · funext i; simp
    · funext i; simp

theorem decodePinOccurrence_eq_some_iff {n : ℕ} (w : Word) (o : PinOccurrence n) :
    decodePinOccurrence n w = some o ↔ w = encodePinOccurrence o := by
  constructor
  · intro hw
    unfold decodePinOccurrence at hw
    cases hu0 : unpair w with
    | none => simp [hu0] at hw
    | some p0 =>
      rcases p0 with ⟨wd, r1⟩
      simp only [hu0] at hw
      cases hdd : decodeUnary wd with
      | none => simp [hdd] at hw
      | some d =>
        cases hu1 : unpair r1 with
        | none => simp [hdd, hu1] at hw
        | some p1 =>
          rcases p1 with ⟨we, r2⟩
          simp only [hdd, hu1] at hw
          cases hde : decodeNat we with
          | none => simp [hde] at hw
          | some exp =>
            cases hu2 : unpair r2 with
            | none => simp [hde, hu2] at hw
            | some p2 =>
              rcases p2 with ⟨widx, r3⟩
              simp only [hde, hu2] at hw
              cases hdidx : decodeOptNat widx with
              | none => simp [hdidx] at hw
              | some idxOpt =>
                cases hu3 : unpair r3 with
                | none => simp [hdidx, hu3] at hw
                | some p3 =>
                  rcases p3 with ⟨wM, r4⟩
                  simp only [hdidx, hu3] at hw
                  cases hdM : decodeMatrixList d d decodeRat wM with
                  | none => simp [hdM] at hw
                  | some M =>
                    cases hu4 : unpair r4 with
                    | none => simp [hdM, hu4] at hw
                    | some p4 =>
                      rcases p4 with ⟨wa, wb⟩
                      simp only [hdM, hu4] at hw
                      cases hda : decodeList decodeRat wa with
                      | none => simp [hda] at hw
                      | some la =>
                        cases hdb : decodeList decodeRat wb with
                        | none => simp [hda, hdb] at hw
                        | some lb =>
                          simp only [hda, hdb] at hw
                          split at hw
                          · rename_i ha
                            split at hw
                            · rename_i hb
                              have hwd := (decodeUnary_eq_some_iff wd d).mp hdd
                              have hwe := (decodeNat_eq_some_iff we exp).mp hde
                              have hwidx := (decodeOptNat_eq_some_iff widx idxOpt).mp hdidx
                              have hwM := (decodeMatrixList_eq_some_iff decodeRat_eq_some_iff wM M).mp hdM
                              have hwa := (decodeList_eq_some_iff decodeRat_eq_some_iff wa la).mp hda
                              have hwb := (decodeList_eq_some_iff decodeRat_eq_some_iff wb lb).mp hdb
                              have hla : List.ofFn (fun i : Fin d => la[i.val]'(ha ▸ i.isLt)) = la :=
                                list_ofFn_getElem la ha
                              have hlb : List.ofFn (fun i : Fin d => lb[i.val]'(hb ▸ i.isLt)) = lb :=
                                list_ofFn_getElem lb hb
                              have hM_of : (Matrix.of M : Fin d → Fin d → ℚ) = M := rfl
                              cases idxOpt with
                              | none =>
                                obtain rfl := Option.some.inj hw
                                unfold encodePinOccurrence
                                dsimp only
                                rw [hM_of, hla, hlb, Option.map_none, ← hwd, ← hwe, ← hwidx,
                                  ← hwM, ← hwa, ← hwb, ← pair_of_unpair hu4, ← pair_of_unpair hu3,
                                  ← pair_of_unpair hu2, ← pair_of_unpair hu1, ← pair_of_unpair hu0]
                              | some j =>
                                dsimp only at hw
                                split at hw
                                · rename_i hj
                                  obtain rfl := Option.some.inj hw
                                  unfold encodePinOccurrence
                                  dsimp only
                                  rw [hM_of, hla, hlb, Option.map_some, ← hwd, ← hwe, ← hwidx,
                                    ← hwM, ← hwa, ← hwb, ← pair_of_unpair hu4, ← pair_of_unpair hu3,
                                    ← pair_of_unpair hu2, ← pair_of_unpair hu1, ← pair_of_unpair hu0]
                                · simp at hw
                            · simp at hw
                          · simp at hw
  · rintro rfl
    exact decodePinOccurrence_encodePinOccurrence o

/-- Bundled rational prescribed-time matrix-power input. -/
abbrev PinTimeInput := Σ n m r : ℕ, PinTime.Input ℚ n m r

private def pinInputOcc {n m r : ℕ} (D : PinTime.Input ℚ n m r) (i : Fin m) : PinOccurrence n :=
  ⟨D.dim i, D.M i, D.a i, D.b i, D.exponent i, D.index i⟩

/-- Canonical self-delimiting binary serializer for `PinTimeInput`. -/
def encodePinTimeInput (X : PinTimeInput) : Word :=
  let n := X.1
  let m := X.2.1
  let r := X.2.2.1
  let D := X.2.2.2
  pair (unary n)
    (pair (unary m)
      (pair (unary r)
        (pair (encodeList encodePinOccurrence (List.ofFn (pinInputOcc D)))
          (pair (encodeMatrixList encodeRat D.weights)
            (encodeList encodeRat (List.ofFn D.rhs))))))

/-- Total inverse decoder for `PinTimeInput`. -/
def decodePinTimeInput (w : Word) : Option PinTimeInput :=
  match unpair w with
  | some (wn, r1) =>
    match decodeUnary wn, unpair r1 with
    | some n, some (wm, r2) =>
      match decodeUnary wm, unpair r2 with
      | some m, some (wr, r3) =>
        match decodeUnary wr, unpair r3 with
        | some r, some (wocc, r4) =>
          match decodeList (decodePinOccurrence n) wocc, unpair r4 with
          | some locc, some (wW, wrhs) =>
            match decodeMatrixList r m decodeRat wW, decodeList decodeRat wrhs with
            | some W_mat, some lrhs =>
              if hocc : locc.length = m then
                if hrhs : lrhs.length = r then
                  let occ : Fin m → PinOccurrence n := fun i => locc[i.val]'(hocc ▸ i.isLt)
                  let D : PinTime.Input ℚ n m r :=
                    { dim := fun i => (occ i).dim
                      M := fun i => (occ i).M
                      a := fun i => (occ i).a
                      b := fun i => (occ i).b
                      exponent := fun i => (occ i).exponent
                      index := fun i => (occ i).index
                      weights := W_mat
                      rhs := fun j => lrhs[j.val]'(hrhs ▸ j.isLt) }
                  some ⟨n, m, r, D⟩
                else none
              else none
            | _, _ => none
          | _, _ => none
        | _, _ => none
      | _, _ => none
    | _, _ => none
  | none => none

private theorem pinInput_ext {K : Type} {n m r : ℕ}
    {D₁ D₂ : PinTime.Input K n m r}
    (hdim : D₁.dim = D₂.dim)
    (hM : ∀ i, HEq (D₁.M i) (D₂.M i))
    (ha : ∀ i, HEq (D₁.a i) (D₂.a i))
    (hb : ∀ i, HEq (D₁.b i) (D₂.b i))
    (hexp : D₁.exponent = D₂.exponent)
    (hidx : D₁.index = D₂.index)
    (hW : D₁.weights = D₂.weights)
    (hrhs : D₁.rhs = D₂.rhs) : D₁ = D₂ := by
  cases D₁
  cases D₂
  dsimp only at hdim hexp hidx hW hrhs
  subst hdim hexp hidx hW hrhs
  have hM' : _ = _ := funext fun i => eq_of_heq (hM i)
  have ha' : _ = _ := funext fun i => eq_of_heq (ha i)
  have hb' : _ = _ := funext fun i => eq_of_heq (hb i)
  subst hM' ha' hb'
  rfl

@[simp] theorem decodePinTimeInput_encodePinTimeInput (X : PinTimeInput) :
    decodePinTimeInput (encodePinTimeInput X) = some X := by
  rcases X with ⟨n, m, r, D⟩
  unfold decodePinTimeInput encodePinTimeInput
  simp only [unpair_pair, decodeUnary_unary,
    decodeList_encodeList decodePinOccurrence_encodePinOccurrence,
    decodeMatrixList_encodeMatrixList decodeRat_encodeRat,
    decodeList_encodeList decodeRat_encodeRat]
  have hocc : (List.ofFn (pinInputOcc D)).length = m := List.length_ofFn
  have hrhs : (List.ofFn D.rhs).length = r := List.length_ofFn
  rw [dif_pos hocc, dif_pos hrhs]
  let D' : PinTime.Input ℚ n m r :=
    { dim := fun i => (List.ofFn (pinInputOcc D))[i.val]'(by rw [hocc]; exact i.isLt) |>.dim
      M := fun i => (List.ofFn (pinInputOcc D))[i.val]'(by rw [hocc]; exact i.isLt) |>.M
      a := fun i => (List.ofFn (pinInputOcc D))[i.val]'(by rw [hocc]; exact i.isLt) |>.a
      b := fun i => (List.ofFn (pinInputOcc D))[i.val]'(by rw [hocc]; exact i.isLt) |>.b
      exponent := fun i => (List.ofFn (pinInputOcc D))[i.val]'(by rw [hocc]; exact i.isLt) |>.exponent
      index := fun i => (List.ofFn (pinInputOcc D))[i.val]'(by rw [hocc]; exact i.isLt) |>.index
      weights := D.weights
      rhs := fun j => (List.ofFn D.rhs)[j.val]'(by rw [hrhs]; exact j.isLt) }
  have hi : ∀ i : Fin m, (List.ofFn (pinInputOcc D))[i.val]'(by rw [hocc]; exact i.isLt) =
      pinInputOcc D i := fun i => by simp
  have hD_eq : D' = D := by
    refine pinInput_ext ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_
    · funext i; simp [D', pinInputOcc]
    · intro i; dsimp only [D']; rw [hi i]; exact HEq.rfl
    · intro i; dsimp only [D']; rw [hi i]; exact HEq.rfl
    · intro i; dsimp only [D']; rw [hi i]; exact HEq.rfl
    · funext i; simp [D', pinInputOcc]
    · funext i; simp [D', pinInputOcc]
    · funext j; simp [D']
  change some (⟨n, m, r, D'⟩ : PinTimeInput) = some ⟨n, m, r, D⟩
  rw [hD_eq]

theorem decodePinTimeInput_eq_some_iff (w : Word) (X : PinTimeInput) :
    decodePinTimeInput w = some X ↔ w = encodePinTimeInput X := by
  constructor
  · intro hw
    unfold decodePinTimeInput at hw
    cases hu0 : unpair w with
    | none => simp [hu0] at hw
    | some p0 =>
      rcases p0 with ⟨wn, r1⟩
      simp only [hu0] at hw
      cases hdn : decodeUnary wn with
      | none => simp [hdn] at hw
      | some n =>
        cases hu1 : unpair r1 with
        | none => simp [hdn, hu1] at hw
        | some p1 =>
          rcases p1 with ⟨wm, r2⟩
          simp only [hdn, hu1] at hw
          cases hdm : decodeUnary wm with
          | none => simp [hdm] at hw
          | some m =>
            cases hu2 : unpair r2 with
            | none => simp [hdm, hu2] at hw
            | some p2 =>
              rcases p2 with ⟨wr, r3⟩
              simp only [hdm, hu2] at hw
              cases hdr : decodeUnary wr with
              | none => simp [hdr] at hw
              | some r =>
                cases hu3 : unpair r3 with
                | none => simp [hdr, hu3] at hw
                | some p3 =>
                  rcases p3 with ⟨wocc, r4⟩
                  simp only [hdr, hu3] at hw
                  cases hdocc : decodeList (decodePinOccurrence n) wocc with
                  | none => simp [hdocc] at hw
                  | some locc =>
                    cases hu4 : unpair r4 with
                    | none => simp [hdocc, hu4] at hw
                    | some p4 =>
                      rcases p4 with ⟨wW, wrhs⟩
                      simp only [hdocc, hu4] at hw
                      cases hdW : decodeMatrixList r m decodeRat wW with
                      | none => simp [hdW] at hw
                      | some W_mat =>
                        cases hdrhs : decodeList decodeRat wrhs with
                        | none => simp [hdW, hdrhs] at hw
                        | some lrhs =>
                          simp only [hdW, hdrhs] at hw
                          split at hw
                          · rename_i hocc
                            split at hw
                            · rename_i hrhs
                              obtain rfl := Option.some.inj hw
                              have hwn := (decodeUnary_eq_some_iff wn n).mp hdn
                              have hwm := (decodeUnary_eq_some_iff wm m).mp hdm
                              have hwr := (decodeUnary_eq_some_iff wr r).mp hdr
                              have hwocc := (decodeList_eq_some_iff decodePinOccurrence_eq_some_iff wocc locc).mp hdocc
                              have hwW := (decodeMatrixList_eq_some_iff decodeRat_eq_some_iff wW W_mat).mp hdW
                              have hwrhs := (decodeList_eq_some_iff decodeRat_eq_some_iff wrhs lrhs).mp hdrhs
                              have hlocc : List.ofFn (pinInputOcc
                                  { dim := fun i => (locc[i.val]'(hocc ▸ i.isLt)).dim
                                    M := fun i => (locc[i.val]'(hocc ▸ i.isLt)).M
                                    a := fun i => (locc[i.val]'(hocc ▸ i.isLt)).a
                                    b := fun i => (locc[i.val]'(hocc ▸ i.isLt)).b
                                    exponent := fun i => (locc[i.val]'(hocc ▸ i.isLt)).exponent
                                    index := fun i => (locc[i.val]'(hocc ▸ i.isLt)).index
                                    weights := W_mat
                                    rhs := fun j => lrhs[j.val]'(hrhs ▸ j.isLt) }) = locc := by
                                apply List.ext_getElem
                                · simp [hocc]
                                · intro i hi1 hi2
                                  simp [pinInputOcc]
                              have hlrhs : List.ofFn (fun j : Fin r => lrhs[j.val]'(hrhs ▸ j.isLt)) = lrhs :=
                                list_ofFn_getElem lrhs hrhs
                              unfold encodePinTimeInput
                              dsimp only
                              rw [hlocc, hlrhs, ← hwn, ← hwm, ← hwr, ← hwocc, ← hwW, ← hwrhs,
                                ← pair_of_unpair hu4, ← pair_of_unpair hu3, ← pair_of_unpair hu2,
                                ← pair_of_unpair hu1, ← pair_of_unpair hu0]
                            · simp at hw
                          · simp at hw
  · rintro rfl
    exact decodePinTimeInput_encodePinTimeInput X

theorem decodePinTimeInput_nil : decodePinTimeInput [] = none := by
  simp [decodePinTimeInput, unpair]

/-- Converse bit-width and dimension bounds extracted from `w = encodePinTimeInput ⟨n, m, r, D⟩`. -/
theorem encodePinTimeInput_converse_bounds {n m r : ℕ} (D : PinTime.Input ℚ n m r) :
    let w := encodePinTimeInput ⟨n, m, r, D⟩
    2 ≤ w.length ∧
    n ≤ w.length ∧ m ≤ w.length ∧ r ≤ w.length ∧
    (∑ i : Fin m, D.dim i) ≤ w.length ∧
    D.horizon < 2 ^ w.length ∧
    (∀ i j l, Markov.Fits w.length (D.M i j l)) ∧
    (∀ i j, Markov.Fits w.length (D.a i j)) ∧
    (∀ i j, Markov.Fits w.length (D.b i j)) ∧
    (∀ j i, Markov.Fits w.length (D.weights j i)) ∧
    (∀ j, Markov.Fits w.length (D.rhs j)) := by
  intro w
  have hw2 : 2 ≤ w.length := by
    simp only [w, encodePinTimeInput, length_pair]; omega
  have hn : n ≤ w.length := by
    simp only [w, encodePinTimeInput, length_pair, length_unary]; omega
  have hm : m ≤ w.length := by
    simp only [w, encodePinTimeInput, length_pair, length_unary]; omega
  have hr : r ≤ w.length := by
    simp only [w, encodePinTimeInput, length_pair, length_unary]; omega
  have hocc_list_len : (encodeList encodePinOccurrence (List.ofFn (pinInputOcc D))).length ≤ w.length := by
    simp only [w, encodePinTimeInput, length_pair]; omega
  have hW_len : (encodeMatrixList encodeRat D.weights).length ≤ w.length := by
    simp only [w, encodePinTimeInput, length_pair]; omega
  have hrhs_len : (encodeList encodeRat (List.ofFn D.rhs)).length ≤ w.length := by
    simp only [w, encodePinTimeInput, length_pair]; omega
  have hocc_len : ∀ i : Fin m, (encodePinOccurrence (pinInputOcc D i)).length ≤ w.length := by
    intro i
    have hmem : pinInputOcc D i ∈ List.ofFn (pinInputOcc D) := by rw [List.mem_ofFn]; exact ⟨i, rfl⟩
    exact (mem_length_le_encodeList (enc := encodePinOccurrence) hmem).trans hocc_list_len
  have hsum_dim : (∑ i : Fin m, D.dim i) ≤ w.length := by
    have hsum1 : ∑ i : Fin m, D.dim i ≤
        ∑ i : Fin m, (encodePinOccurrence (pinInputOcc D i)).length := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [encodePinOccurrence, pinInputOcc, length_pair, length_unary]
      omega
    have hsum2 : ∑ i : Fin m, (encodePinOccurrence (pinInputOcc D i)).length =
        ((List.ofFn (pinInputOcc D)).map fun x => (encodePinOccurrence x).length).sum := by
      rw [List.map_ofFn, List.sum_ofFn]
      rfl
    exact hsum1.trans (hsum2.le.trans ((sum_length_le_encodeList (List.ofFn (pinInputOcc D))).trans hocc_list_len))
  have hexp : ∀ i : Fin m, D.exponent i < 2 ^ w.length := by
    intro i
    have hlen : (encodeNat (D.exponent i)).length ≤ w.length := by
      have h1 : (encodeNat (D.exponent i)).length ≤ (encodePinOccurrence (pinInputOcc D i)).length := by
        simp only [encodePinOccurrence, pinInputOcc, length_pair]; omega
      exact h1.trans (hocc_len i)
    exact (lt_two_pow_length_encodeNat (D.exponent i)).trans_le (Nat.pow_le_pow_right (by decide) hlen)
  have hhor : D.horizon < 2 ^ w.length := by
    unfold PinTime.Input.horizon
    refine max_lt (Nat.one_lt_two_pow (by omega)) ?_
    rw [Finset.sup_lt_iff (Nat.pow_pos (by decide))]
    exact fun i _ => hexp i
  have hM : ∀ i j l, Markov.Fits w.length (D.M i j l) := by
    intro i j l
    have h1 : (encodeMatrixList encodeRat (D.M i)).length ≤
        (encodePinOccurrence (pinInputOcc D i)).length := by
      simp only [encodePinOccurrence, pinInputOcc, length_pair]; omega
    exact fits_of_length_encodeRat_le ((mem_length_le_encodeMatrixList (enc := encodeRat) (D.M i) j l).trans
      (h1.trans (hocc_len i)))
  have ha : ∀ i j, Markov.Fits w.length (D.a i j) := by
    intro i j
    have hmem : D.a i j ∈ List.ofFn (D.a i) := by rw [List.mem_ofFn]; exact ⟨j, rfl⟩
    have h1 : (encodeList encodeRat (List.ofFn (D.a i))).length ≤
        (encodePinOccurrence (pinInputOcc D i)).length := by
      simp only [encodePinOccurrence, pinInputOcc, length_pair]; omega
    exact fits_of_length_encodeRat_le ((mem_length_le_encodeList (enc := encodeRat) hmem).trans
      (h1.trans (hocc_len i)))
  have hb : ∀ i j, Markov.Fits w.length (D.b i j) := by
    intro i j
    have hmem : D.b i j ∈ List.ofFn (D.b i) := by rw [List.mem_ofFn]; exact ⟨j, rfl⟩
    have h1 : (encodeList encodeRat (List.ofFn (D.b i))).length ≤
        (encodePinOccurrence (pinInputOcc D i)).length := by
      simp only [encodePinOccurrence, pinInputOcc, length_pair]; omega
    exact fits_of_length_encodeRat_le ((mem_length_le_encodeList (enc := encodeRat) hmem).trans
      (h1.trans (hocc_len i)))
  have hW : ∀ j i, Markov.Fits w.length (D.weights j i) := fun j i =>
    fits_of_length_encodeRat_le ((mem_length_le_encodeMatrixList (enc := encodeRat) D.weights j i).trans hW_len)
  have hrhs : ∀ j, Markov.Fits w.length (D.rhs j) := by
    intro j
    have hmem : D.rhs j ∈ List.ofFn D.rhs := by rw [List.mem_ofFn]; exact ⟨j, rfl⟩
    exact fits_of_length_encodeRat_le ((mem_length_le_encodeList (enc := encodeRat) hmem).trans hrhs_len)
  exact ⟨hw2, hn, hm, hr, hsum_dim, hhor, hM, ha, hb, hW, hrhs⟩

section PinLoop
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Coordinate index type for `PinTime.Input.Space`. -/
abbrev PinSpaceIx (n : ℕ) {m : ℕ} (dim : Fin m → ℕ) :=
  Fin 3 ⊕ Fin n ⊕ Fin m ⊕ (Σ i : Fin m, Fin (dim i))

/-- Numbering bijection from `PinSpaceIx n dim` to `Fin (3 + n + m + ∑ i, dim i)`. -/
noncomputable def pinSpaceEquiv (n : ℕ) {m : ℕ} (dim : Fin m → ℕ) :
    PinSpaceIx n dim ≃ Fin (3 + n + m + ∑ i : Fin m, dim i) :=
  Fintype.equivFinOfCardEq (by
    simp only [PinSpaceIx, Fintype.card_sum, Fintype.card_fin, Fintype.card_sigma]
    omega)

/-- Numbering bijection from `D.Guard` to `Fin (5 + (r + (∑ i, D.dim i + m)) * 2)`. -/
noncomputable def pinGuardEquiv {n m r : ℕ} (D : PinTime.Input K n m r) :
    D.Guard ≃ Fin (5 + (r + (∑ i : Fin m, D.dim i + m)) * 2) :=
  Fintype.equivFinOfCardEq (PinTime.Input.guard_count D)

/-- Chart identifying `D.Space` with `Fin (3 + n + m + ∑ i, D.dim i) → K`. -/
noncomputable def pinSpaceChart {n m r : ℕ} (D : PinTime.Input K n m r) :
    Chart K D.Space (Fin (3 + n + m + ∑ i : Fin m, D.dim i)) where
  toFun x l :=
    match (pinSpaceEquiv n D.dim).symm l with
    | .inl 0 => x.1
    | .inl 1 => x.2.1
    | .inl 2 => x.2.2.1
    | .inr (.inl j) => x.2.2.2.1 j
    | .inr (.inr (.inl i)) => x.2.2.2.2.1 i
    | .inr (.inr (.inr ⟨i, j⟩)) => x.2.2.2.2.2 i j
  invFun w :=
    (w (pinSpaceEquiv n D.dim (.inl 0)),
     w (pinSpaceEquiv n D.dim (.inl 1)),
     w (pinSpaceEquiv n D.dim (.inl 2)),
     fun j => w (pinSpaceEquiv n D.dim (.inr (.inl j))),
     fun i => w (pinSpaceEquiv n D.dim (.inr (.inr (.inl i)))),
     fun i j => w (pinSpaceEquiv n D.dim (.inr (.inr (.inr ⟨i, j⟩)))))
  map_add' x y := by
    funext l
    rcases h : (pinSpaceEquiv n D.dim).symm l with c | j | i | ⟨i, j⟩ <;>
      (try fin_cases c) <;> simp [h]
  map_smul' a x := by
    funext l
    rcases h : (pinSpaceEquiv n D.dim).symm l with c | j | i | ⟨i, j⟩ <;>
      (try fin_cases c) <;> simp [h]
  left_inv x := by
    rcases x with ⟨h, p, q, vx, vv, vy⟩
    simp only [Equiv.symm_apply_apply]
  right_inv w := by
    funext l
    rw [← (pinSpaceEquiv n D.dim).apply_symm_apply l]
    rcases (pinSpaceEquiv n D.dim).symm l with c | j | i | ⟨i, j⟩
    · fin_cases c <;> simp [Equiv.symm_apply_apply]
    · simp [Equiv.symm_apply_apply]
    · simp [Equiv.symm_apply_apply]
    · simp [Equiv.symm_apply_apply]

/-- Unnumbered `AffineThreshold.Loop` over `D.Space` and `D.Guard` realizing `D.Loop`. -/
def pinRawLoop {n m r : ℕ} (D : PinTime.Input K n m r) :
    AffineThreshold.Loop K D.Space D.Guard where
  G g := -(D.linearGuard D.horizon g)
  b g := -(D.bound D.horizon g)
  F := D.update
  u := 0

theorem pinRawLoop_edge_iff {n m r : ℕ} (D : PinTime.Input K n m r) (x y : D.Space) :
    (pinRawLoop D).Edge x y ↔ D.Loop x y := by
  rw [Loop.edge_iff]
  simp only [pinRawLoop, PinTime.Input.Loop, LinearMap.neg_apply, neg_le_neg_iff, add_zero]

/-- Numbered `AffineThreshold.Loop` over `Fin (3 + n + m + ∑ i, D.dim i) → K`
and `Fin (5 + (r + (∑ i, D.dim i + m)) * 2)` compiling `D` for Lemma 53. -/
noncomputable def pinAffineLoop {n m r : ℕ} (D : PinTime.Input K n m r) :
    AffineThreshold.Loop K
      (Fin (3 + n + m + ∑ i : Fin m, D.dim i) → K)
      (Fin (5 + (r + (∑ i : Fin m, D.dim i + m)) * 2)) :=
  (pinRawLoop D).numbered (pinSpaceChart D) (pinGuardEquiv D).symm

theorem pinAffineLoop_time_iff {n m r : ℕ} (D : PinTime.Input K n m r) :
    ((pinAffineLoop D).Time D.horizon ↔ ¬ D.Feasible) ∧
    (pinAffineLoop D).TimeGap D.horizon := by
  have hpath_eq : ∀ l, (pinAffineLoop D).Path l ↔ ∃ x, PathFrom D.Loop x l := by
    intro l
    calc (pinAffineLoop D).Path l
        ↔ (pinRawLoop D).Path l := (pinRawLoop D).path_numbered (pinSpaceChart D) (pinGuardEquiv D).symm l
      _ ↔ ∃ x, PathFrom (pinRawLoop D).Edge x l := by
          constructor
          · rintro ⟨x, hx⟩; exact ⟨x 0, x, rfl, hx⟩
          · rintro ⟨_, x, _, hx⟩; exact ⟨x, hx⟩
      _ ↔ ∃ x, PathFrom D.Loop x l := by
          congr! 1 with x
          simp only [PathFrom, pinRawLoop_edge_iff]
  obtain ⟨_, _, hshort, hfull, _⟩ := D.lemma53_explicit
  have htime : (pinAffineLoop D).Time D.horizon ↔ ¬ D.Feasible := by
    unfold Loop.Time
    rw [hpath_eq (D.horizon + 1), hfull]
  have hgap : (pinAffineLoop D).TimeGap D.horizon := by
    refine ⟨(hpath_eq D.horizon).mpr hshort, ?_⟩
    unfold Loop.Time
    rw [hpath_eq (D.horizon + 1 + 1)]
    rintro ⟨x, hp⟩
    have hle := D.lemma53_explicit.2.2.2.2 (D.horizon + 1 + 1) x hp
    omega
  exact ⟨htime, hgap⟩

end PinLoop

/-- Cast a rational `PinTime.Input ℚ` to `PinTime.Input ℝ`. -/
noncomputable def realPinInput {n m r : ℕ} (D : PinTime.Input ℚ n m r) :
    PinTime.Input ℝ n m r where
  dim := D.dim
  M i := (Rat.castHom ℝ).mapMatrix (D.M i)
  a i j := (D.a i j : ℝ)
  b i j := (D.b i j : ℝ)
  exponent := D.exponent
  index := D.index
  weights j i := (D.weights j i : ℝ)
  rhs j := (D.rhs j : ℝ)

private theorem realPinInput_horizon {n m r : ℕ} (D : PinTime.Input ℚ n m r) :
    (realPinInput D).horizon = D.horizon := rfl

private theorem pinSpaceChart_symm_unit {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n m r : ℕ} (D : PinTime.Input K n m r)
    (j : Fin (3 + n + m + ∑ i : Fin m, D.dim i)) :
    (pinSpaceChart D).symm (Pi.single j 1) =
      match (pinSpaceEquiv n D.dim).symm j with
      | .inl 0 => (1, 0, 0, 0, 0, 0)
      | .inl 1 => (0, 1, 0, 0, 0, 0)
      | .inl 2 => (0, 0, 1, 0, 0, 0)
      | .inr (.inl l) => (0, 0, 0, Pi.single l 1, 0, 0)
      | .inr (.inr (.inl i)) => (0, 0, 0, 0, Pi.single i 1, 0)
      | .inr (.inr (.inr ⟨i, l⟩)) => (0, 0, 0, 0, 0, Pi.single i (Pi.single l 1)) := by
  classical
  apply (pinSpaceChart D).injective
  rw [LinearEquiv.apply_symm_apply]
  funext u
  rw [← (pinSpaceEquiv n D.dim).apply_symm_apply u, ← (pinSpaceEquiv n D.dim).apply_symm_apply j]
  generalize (pinSpaceEquiv n D.dim).symm j = a
  generalize (pinSpaceEquiv n D.dim).symm u = b
  simp only [Pi.single_apply, (pinSpaceEquiv n D.dim).apply_eq_iff_eq]
  rcases a with c | l | i | ⟨i, l⟩ <;> rcases b with c' | l' | i' | ⟨i', l'⟩
  · fin_cases c <;> fin_cases c' <;> simp [pinSpaceChart]
  · fin_cases c <;> simp [pinSpaceChart]
  · fin_cases c <;> simp [pinSpaceChart]
  · fin_cases c <;> simp [pinSpaceChart]
  · fin_cases c' <;> simp [pinSpaceChart]
  · simp [pinSpaceChart, Pi.single_apply, eq_comm]
  · simp [pinSpaceChart]
  · simp [pinSpaceChart]
  · fin_cases c' <;> simp [pinSpaceChart]
  · simp [pinSpaceChart]
  · simp [pinSpaceChart, Pi.single_apply, eq_comm]
  · simp [pinSpaceChart]
  · fin_cases c' <;> simp [pinSpaceChart]
  · simp [pinSpaceChart]
  · simp [pinSpaceChart]
  · simp only [pinSpaceChart, Equiv.symm_apply_apply]
    by_cases hi : i' = i
    · subst hi; simp [Pi.single_apply]
    · simp [hi]

private theorem pin_bound_eq {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n m r k : ℕ} (D : PinTime.Input K n m r) :
    (D.bound k (.inl none) = -1) ∧
    (D.bound k (.inl (some (false, false))) = 0) ∧
    (D.bound k (.inl (some (false, true))) = 0) ∧
    (D.bound k (.inl (some (true, false))) = 0) ∧
    (D.bound k (.inl (some (true, true))) = 0) ∧
    (∀ j b, D.bound k (.inr (.inl j, b)) = D.rhs j) ∧
    (∀ i l b, D.bound k (.inr (.inr (.inl ⟨i, l⟩), b)) =
      match D.index i with
      | none => if b then D.b i l else -D.b i l
      | some _ => 0) ∧
    (∀ i b, D.bound k (.inr (.inr (.inr i), b)) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show D.bound k (.inl none) = -(1 - (0 : K)) from rfl]; ring
  · rw [show D.bound k (.inl (some (false, false))) = -(-(0 : K)) from rfl]; ring
  · rw [show D.bound k (.inl (some (false, true))) = -(0 - (k : K) * 0) from rfl]; ring
  · rw [show D.bound k (.inl (some (true, false))) = -(-(0 : K)) from rfl]; ring
  · rw [show D.bound k (.inl (some (true, true))) = -(0 - (k : K) * 0) from rfl]; ring
  · intro j b
    rw [show D.bound k (.inr (.inl j, b)) =
      -(D.weights j ⬝ᵥ 0 - D.rhs j - (0 - 2 * ((0 : ℕ) : K) * 0 + ((0 : ℕ) : K) ^ 2 * 0)) from rfl]
    simp
  · intro i l b
    rw [show D.bound k (.inr (.inr (.inl ⟨i, l⟩), b)) =
      -((if b then (0 - D.factor 0 i * D.b i l) else -(0 - D.factor 0 i * D.b i l)) -
        (0 - 2 * ((0 : ℕ) : K) * 0 + ((0 : ℕ) : K) ^ 2 * 0)) from rfl]
    cases hi : D.index i <;> rcases b <;> simp [PinTime.Input.factor, hi]
  · intro i b
    rw [show D.bound k (.inr (.inr (.inr i), b)) =
      -((if b then ((0 : K) - D.a i ⬝ᵥ 0) else -((0 : K) - D.a i ⬝ᵥ 0)) -
        (0 - 2 * ((D.exponent i : ℕ) : K) * 0 + ((D.exponent i : ℕ) : K) ^ 2 * 0)) from rfl]
    rcases b <;> simp

private theorem pin_linearGuard_eq {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n m r k : ℕ} (D : PinTime.Input K n m r) (x : D.Space) :
    (D.linearGuard k (.inl none) x = -x.1) ∧
    (D.linearGuard k (.inl (some (false, false))) x = -x.2.1) ∧
    (D.linearGuard k (.inl (some (false, true))) x = x.2.1 - (k : K) * x.1) ∧
    (D.linearGuard k (.inl (some (true, false))) x = -x.2.2.1) ∧
    (D.linearGuard k (.inl (some (true, true))) x = x.2.2.1 - (k : K) * x.2.1) ∧
    (∀ j b, D.linearGuard k (.inr (.inl j, b)) x = D.weights j ⬝ᵥ x.2.2.2.2.1 - x.2.2.1) ∧
    (∀ i l b, D.linearGuard k (.inr (.inr (.inl ⟨i, l⟩), b)) x =
      (if b then (1 : K) else -1) *
        (x.2.2.2.2.2 i l - (match D.index i with | none => 0 | some j' => x.2.2.2.1 j') * D.b i l) -
        x.2.2.1) ∧
    (∀ i b, D.linearGuard k (.inr (.inr (.inr i), b)) x =
      (if b then (1 : K) else -1) * (x.2.2.2.2.1 i - D.a i ⬝ᵥ x.2.2.2.2.2 i) -
        (x.2.2.1 - 2 * (D.exponent i : K) * x.2.1 + (D.exponent i : K) ^ 2 * x.1)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show D.linearGuard k (.inl none) x = (1 - x.1) - (1 - 0) from rfl]; ring
  · rw [show D.linearGuard k (.inl (some (false, false))) x = -x.2.1 - (-0) from rfl]; ring
  · rw [show D.linearGuard k (.inl (some (false, true))) x =
      (x.2.1 - (k : K) * x.1) - (0 - (k : K) * 0) from rfl]; ring
  · rw [show D.linearGuard k (.inl (some (true, false))) x = -x.2.2.1 - (-0) from rfl]; ring
  · rw [show D.linearGuard k (.inl (some (true, true))) x =
      (x.2.2.1 - (k : K) * x.2.1) - (0 - (k : K) * 0) from rfl]; ring
  · intro j b
    rw [show D.linearGuard k (.inr (.inl j, b)) x =
      (D.weights j ⬝ᵥ x.2.2.2.2.1 - D.rhs j - (x.2.2.1 - 2 * ((0 : ℕ) : K) * x.2.1 + ((0 : ℕ) : K) ^ 2 * x.1)) -
      (D.weights j ⬝ᵥ 0 - D.rhs j - (0 - 2 * ((0 : ℕ) : K) * 0 + ((0 : ℕ) : K) ^ 2 * 0)) from rfl]
    simp; ring
  · intro i l b
    rw [show D.linearGuard k (.inr (.inr (.inl ⟨i, l⟩), b)) x =
      ((if b then (x.2.2.2.2.2 i l - D.factor x.2.2.2.1 i * D.b i l) else
          -(x.2.2.2.2.2 i l - D.factor x.2.2.2.1 i * D.b i l)) -
        (x.2.2.1 - 2 * ((0 : ℕ) : K) * x.2.1 + ((0 : ℕ) : K) ^ 2 * x.1)) -
      ((if b then (0 - D.factor 0 i * D.b i l) else -(0 - D.factor 0 i * D.b i l)) -
        (0 - 2 * ((0 : ℕ) : K) * 0 + ((0 : ℕ) : K) ^ 2 * 0)) from rfl]
    cases hi : D.index i <;> rcases b <;> (simp [PinTime.Input.factor, hi]; try ring)
  · intro i b
    rw [show D.linearGuard k (.inr (.inr (.inr i), b)) x =
      ((if b then (x.2.2.2.2.1 i - D.a i ⬝ᵥ x.2.2.2.2.2 i) else
          -(x.2.2.2.2.1 i - D.a i ⬝ᵥ x.2.2.2.2.2 i)) -
        (x.2.2.1 - 2 * ((D.exponent i : ℕ) : K) * x.2.1 + ((D.exponent i : ℕ) : K) ^ 2 * x.1)) -
      ((if b then (0 - D.a i ⬝ᵥ 0) else -(0 - D.a i ⬝ᵥ 0)) -
        (0 - 2 * ((D.exponent i : ℕ) : K) * 0 + ((D.exponent i : ℕ) : K) ^ 2 * 0)) from rfl]
    rcases b <;> (simp; try ring)

private theorem pinSpaceChart_cast_point {n m r : ℕ} (D : PinTime.Input ℚ n m r)
    (w : Fin (3 + n + m + ∑ i : Fin m, D.dim i) → ℚ) :
    let x := (pinSpaceChart D).symm w
    (pinSpaceChart (realPinInput D)).symm (fun i => (w i : ℝ)) =
      ((x.1 : ℝ), (x.2.1 : ℝ), (x.2.2.1 : ℝ),
        fun j => (x.2.2.2.1 j : ℝ),
        fun i => (x.2.2.2.2.1 i : ℝ),
        fun i l => (x.2.2.2.2.2 i l : ℝ)) := by
  rfl

theorem pinAffineLoop_real_time_iff {n m r : ℕ} (D : PinTime.Input ℚ n m r) :
    ((castLoop ℝ (pinAffineLoop D)).Time D.horizon ↔ ¬ (realPinInput D).Feasible) ∧
    ((pinAffineLoop D).Time D.horizon ↔ (castLoop ℝ (pinAffineLoop D)).Time D.horizon) ∧
    (D.Feasible ↔ (realPinInput D).Feasible) := by
  have hcast : (pinAffineLoop D).Time D.horizon ↔ (castLoop ℝ (pinAffineLoop D)).Time D.horizon :=
    (time_castLoop ℝ (pinAffineLoop D) D.horizon).symm
  have hcompat : Compatible (Chart.vector ℚ _) (Chart.vector ℝ _)
      (pinAffineLoop D) (pinAffineLoop (realPinInput D)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i w
      simp only [Chart.point, Chart.vector, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
        pinAffineLoop, Loop.numbered, pinRawLoop, LinearMap.neg_apply, LinearMap.comp_apply,
        LinearEquiv.coe_coe]
      have heq_g : (pinGuardEquiv (realPinInput D)).symm i = (pinGuardEquiv D).symm i := rfl
      rw [heq_g]
      erw [pinSpaceChart_cast_point, realPinInput_horizon]
      obtain ⟨hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7⟩ := pin_linearGuard_eq (realPinInput D) _
      obtain ⟨hQ0, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7⟩ := pin_linearGuard_eq D ((pinSpaceChart D).symm w)
      rcases (pinGuardEquiv D).symm i with (_ | ⟨_ | _, _ | _⟩) | ⟨j | ⟨i', l'⟩ | i', sgn⟩
      · rw [hR0, hQ0]; simp
      · rw [hR1, hQ1]; simp
      · rw [hR2, hQ2]; simp
      · rw [hR3, hQ3]; simp
      · rw [hR4, hQ4]; simp
      · rw [hR5, hQ5]; simp [realPinInput, dotProduct]
      · rw [hR6, hQ6]
        cases hidx : D.index i' <;> rcases sgn <;> simp [realPinInput, hidx]
      · rw [hR7, hQ7]; rcases sgn <;> simp [realPinInput, dotProduct]
    · intro i
      simp only [pinAffineLoop, Loop.numbered, pinRawLoop]
      have heq_g : (pinGuardEquiv (realPinInput D)).symm i = (pinGuardEquiv D).symm i := rfl
      rw [heq_g, realPinInput_horizon]
      obtain ⟨hR0, hR1, hR2, hR3, hR4, hR5, hR6, hR7⟩ := pin_bound_eq (k := D.horizon) (realPinInput D)
      obtain ⟨hQ0, hQ1, hQ2, hQ3, hQ4, hQ5, hQ6, hQ7⟩ := pin_bound_eq (k := D.horizon) D
      rcases (pinGuardEquiv D).symm i with (_ | ⟨_ | _, _ | _⟩) | ⟨j | ⟨i', l'⟩ | i', sgn⟩
      · rw [hR0, hQ0]; simp
      · rw [hR1, hQ1]; simp
      · rw [hR2, hQ2]; simp
      · rw [hR3, hQ3]; simp
      · rw [hR4, hQ4]; simp
      · rw [hR5, hQ5]; simp [realPinInput]
      · rw [hR6, hQ6]; cases hidx : D.index i' <;> rcases sgn <;> simp [realPinInput, hidx]
      · rw [hR7, hQ7]; simp
    · intro w
      funext u
      change (pinSpaceChart (realPinInput D))
          ((realPinInput D).update ((pinSpaceChart (realPinInput D)).symm (fun j => (w j : ℝ)))) u =
        ((pinSpaceChart D (D.update ((pinSpaceChart D).symm w))) u : ℝ)
      erw [pinSpaceChart_cast_point]
      simp only [pinSpaceChart, PinTime.Input.update, realPinInput, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk, LinearEquiv.coe_symm_mk]
      rcases (pinSpaceEquiv n D.dim).symm u with c | j | i | ⟨i, l⟩
      · fin_cases c <;> simp
      · rfl
      · rfl
      · simp [Matrix.mulVec, dotProduct]
    · funext u
      simp only [Chart.point, Chart.vector, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
        pinAffineLoop, Loop.numbered, pinRawLoop, map_zero, Pi.zero_apply, Rat.cast_zero]
  have hpath := not_congr (Compatible.vector_path hcompat D.horizon)
  have hreal_time : (pinAffineLoop (realPinInput D)).Time D.horizon ↔ ¬ (realPinInput D).Feasible :=
    (pinAffineLoop_time_iff (realPinInput D)).1
  have hq_time : (pinAffineLoop D).Time D.horizon ↔ ¬ D.Feasible :=
    (pinAffineLoop_time_iff D).1
  have hboth : (castLoop ℝ (pinAffineLoop D)).Time D.horizon ↔ ¬ (realPinInput D).Feasible :=
    hcast.symm.trans (hpath.symm.trans hreal_time)
  have hfeas : D.Feasible ↔ (realPinInput D).Feasible := by
    rw [← not_not (a := D.Feasible), ← not_not (a := (realPinInput D).Feasible)]
    exact not_congr (hq_time.symm.trans (hcast.trans hboth))
  exact ⟨hboth, hcast, hfeas⟩

theorem pinAffineLoop_fits {n m r s : ℕ} (D : PinTime.Input ℚ n m r)
    (hs : 1 ≤ s) (hhor : D.horizon < 2 ^ s)
    (hM : ∀ i j l, Markov.Fits s (D.M i j l))
    (ha : ∀ i j, Markov.Fits s (D.a i j))
    (hb : ∀ i j, Markov.Fits s (D.b i j))
    (hW : ∀ j i, Markov.Fits s (D.weights j i))
    (hrhs : ∀ j, Markov.Fits s (D.rhs j)) :
    (∀ i, Markov.Fits (2 * s + 2) (tableM (pinAffineLoop D) i)) ∧
    (∀ i, Markov.Fits (2 * s + 2) (tableW (pinAffineLoop D) i)) := by
  set B := 2 * s + 2
  have hBpos : 0 < B := by omega
  have hsB : s ≤ B := by omega
  have h0 : Markov.Fits B 0 := fits_zero_of_pos hBpos
  have h1 : Markov.Fits B 1 := fits_one_of_pos hBpos
  have hn1 : Markov.Fits B (-1) := fits_neg_iff.mpr h1
  have h2 : Markov.Fits B 2 := by
    have hlt : 2 < 2 ^ B := by
      have : 2 ^ 4 ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h1lt : 1 < 2 ^ B := by omega
    simp [Markov.Fits, hlt, h1lt]
  have hhorB : Markov.Fits B (D.horizon : ℚ) := by
    have hlt : D.horizon < 2 ^ B := hhor.trans_le (Nat.pow_le_pow_right (by decide) hsB)
    have h1lt : 1 < 2 ^ B := Nat.one_lt_two_pow hBpos.ne'
    simpa [Markov.Fits, h1lt] using hlt
  have hnhorB : Markov.Fits B (-(D.horizon : ℚ)) := fits_neg_iff.mpr hhorB
  have hdate_le : ∀ i : Fin m, D.exponent i < 2 ^ s := fun i =>
    (PinTime.Input.dates D (.inr (.inr i))).trans_lt hhor
  have h2exp : ∀ i : Fin m, Markov.Fits B (2 * (D.exponent i : ℚ)) := fun i => by
    have hlt : 2 * D.exponent i < 2 ^ B := by
      have hpow : 2 * 2 ^ s ≤ 2 ^ B := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (by omega)
      have := Nat.mul_lt_mul_of_pos_left (hdate_le i) (by decide : 0 < 2)
      omega
    have h1lt : 1 < 2 ^ B := Nat.one_lt_two_pow hBpos.ne'
    unfold Markov.Fits
    rw [show (2 * (D.exponent i : ℚ)) = ((2 * D.exponent i : ℕ) : ℚ) by push_cast; ring,
      Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
    exact ⟨hlt, h1lt⟩
  have hn2exp : ∀ i : Fin m, Markov.Fits B (-(2 * (D.exponent i : ℚ))) := fun i =>
    fits_neg_iff.mpr (h2exp i)
  have hexp2 : ∀ i : Fin m, Markov.Fits B ((D.exponent i : ℚ) ^ 2) := fun i => by
    have hlt : (D.exponent i) ^ 2 < 2 ^ B := by
      have hsq : (D.exponent i) ^ 2 < (2 ^ s) ^ 2 := Nat.pow_lt_pow_left (hdate_le i) (by decide)
      rw [← pow_mul] at hsq
      exact hsq.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have h1lt : 1 < 2 ^ B := Nat.one_lt_two_pow hBpos.ne'
    unfold Markov.Fits
    rw [show ((D.exponent i : ℚ) ^ 2) = (((D.exponent i) ^ 2 : ℕ) : ℚ) by push_cast; ring,
      Rat.num_natCast, Int.natAbs_natCast, Rat.den_natCast]
    exact ⟨hlt, h1lt⟩
  have hnexp2 : ∀ i : Fin m, Markov.Fits B (-((D.exponent i : ℚ) ^ 2)) := fun i =>
    fits_neg_iff.mpr (hexp2 i)
  have hM' : ∀ i j l, Markov.Fits B (D.M i j l) := fun i j l => fits_mono hsB (hM i j l)
  have ha' : ∀ i j, Markov.Fits B (D.a i j) := fun i j => fits_mono hsB (ha i j)
  have hb' : ∀ i j, Markov.Fits B (D.b i j) := fun i j => fits_mono hsB (hb i j)
  have hW' : ∀ j i, Markov.Fits B (D.weights j i) := fun j i => fits_mono hsB (hW j i)
  have hrhs' : ∀ j, Markov.Fits B (D.rhs j) := fun j => fits_mono hsB (hrhs j)
  obtain ⟨hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩ := pin_bound_eq (k := D.horizon) D
  constructor
  · rintro ⟨i, j⟩
    refine Fin.lastCases ?_ (fun i => ?_) i
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simpa [tableM, Markov.M] using h1
      · simpa [tableM, Markov.M] using h0
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [tableM, Markov.M, Matrix.of_apply, Fin.snoc_castSucc, Fin.snoc_last,
          pinAffineLoop, Loop.numbered, pinRawLoop, map_zero, Pi.zero_apply]
        exact h0
      · simp only [tableM, Markov.M, Matrix.of_apply, Fin.snoc_castSucc,
          pinAffineLoop, Loop.numbered, pinRawLoop, LinearMap.comp_apply, LinearEquiv.coe_coe]
        rw [pinSpaceChart_symm_unit]
        rcases (pinSpaceEquiv n D.dim).symm j with c | l | i' | ⟨i', l'⟩
        · fin_cases c <;>
          · rcases hi_eq : (pinSpaceEquiv n D.dim).symm i with c₂ | l₂ | i₂ | ⟨i₂, l₂⟩
            · fin_cases c₂ <;> simp [pinSpaceChart, hi_eq, PinTime.Input.update, h0, h1, h2]
            · simp [pinSpaceChart, hi_eq, PinTime.Input.update, h0]
            · simp [pinSpaceChart, hi_eq, PinTime.Input.update, h0]
            · simp [pinSpaceChart, hi_eq, PinTime.Input.update, h0]
        · rcases hi_eq : (pinSpaceEquiv n D.dim).symm i with c₂ | l₂ | i₂ | ⟨i₂, l₂⟩
          · fin_cases c₂ <;> simp [pinSpaceChart, hi_eq, PinTime.Input.update, h0]
          · by_cases hll : l = l₂ <;> simp [pinSpaceChart, hi_eq, PinTime.Input.update, hll, h0, h1]
          · simp [pinSpaceChart, hi_eq, PinTime.Input.update, h0]
          · simp [pinSpaceChart, hi_eq, PinTime.Input.update, h0]
        · rcases hi_eq : (pinSpaceEquiv n D.dim).symm i with c₂ | l₂ | i₂ | ⟨i₂, l₂⟩
          · fin_cases c₂ <;> simp [pinSpaceChart, hi_eq, PinTime.Input.update, h0]
          · simp [pinSpaceChart, hi_eq, PinTime.Input.update, h0]
          · by_cases hii : i' = i₂ <;> simp [pinSpaceChart, hi_eq, PinTime.Input.update, hii, h0, h1]
          · simp [pinSpaceChart, hi_eq, PinTime.Input.update, h0]
        · rcases hi_eq : (pinSpaceEquiv n D.dim).symm i with c₂ | l₂ | i₂ | ⟨i₂, l₂⟩
          · fin_cases c₂ <;> simp [pinSpaceChart, hi_eq, PinTime.Input.update, h0]
          · simp [pinSpaceChart, hi_eq, PinTime.Input.update, h0]
          · simp [pinSpaceChart, hi_eq, PinTime.Input.update, h0]
          · by_cases hi : i₂ = i'
            · subst hi
              have heval : (pinSpaceChart D) (D.update (0, 0, 0, 0, 0, Pi.single i₂ (Pi.single l' 1))) i =
                  D.M i₂ l₂ l' := by
                simp [pinSpaceChart, hi_eq, PinTime.Input.update, Matrix.mulVec, dotProduct,
                  Pi.single_apply]
              rw [heval]
              exact hM' i₂ l₂ l'
            · have heval : (pinSpaceChart D) (D.update (0, 0, 0, 0, 0, Pi.single i' (Pi.single l' 1))) i = 0 := by
                simp [pinSpaceChart, hi_eq, PinTime.Input.update, Matrix.mulVec,
                  Pi.single_eq_of_ne hi]
              rw [heval]
              exact h0
  · rintro ⟨i, j⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · simp only [tableW, Markov.W, Fin.snoc_last, pinAffineLoop, Loop.numbered, pinRawLoop, neg_neg]
      rcases (pinGuardEquiv D).symm i with (_ | ⟨_ | _, _ | _⟩) | ⟨j' | ⟨i', l'⟩ | i', sgn⟩
      · rw [hb0]; exact hn1
      · rw [hb1]; exact h0
      · rw [hb2]; exact h0
      · rw [hb3]; exact h0
      · rw [hb4]; exact h0
      · rw [hb5]; exact hrhs' j'
      · rw [hb6]
        cases D.index i'
        · rcases sgn <;> simp [hb', fits_neg_iff]
        · exact h0
      · rw [hb7]; exact h0
    · simp only [tableW, Markov.W, Fin.snoc_castSucc, pinAffineLoop, Loop.numbered, pinRawLoop,
        LinearMap.neg_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
      rw [pinSpaceChart_symm_unit]
      obtain ⟨hG0, hG1, hG2, hG3, hG4, hG5, hG6, hG7⟩ := pin_linearGuard_eq (k := D.horizon) D _
      rcases (pinGuardEquiv D).symm i with (_ | ⟨_ | _, _ | _⟩) | ⟨j' | ⟨i', l'⟩ | i', sgn⟩
      · rw [hG0]
        rcases (pinSpaceEquiv n D.dim).symm j with c | l | i₁ | ⟨i₁, l₁⟩
        · fin_cases c <;> simp [h0, h1]
        · simp [h0]
        · simp [h0]
        · simp [h0]
      · rw [hG1]
        rcases (pinSpaceEquiv n D.dim).symm j with c | l | i₁ | ⟨i₁, l₁⟩
        · fin_cases c <;> simp [h0, h1]
        · simp [h0]
        · simp [h0]
        · simp [h0]
      · rw [hG2]
        rcases (pinSpaceEquiv n D.dim).symm j with c | l | i₁ | ⟨i₁, l₁⟩
        · fin_cases c <;> simp [h0, hn1, hhorB]
        · simp [h0]
        · simp [h0]
        · simp [h0]
      · rw [hG3]
        rcases (pinSpaceEquiv n D.dim).symm j with c | l | i₁ | ⟨i₁, l₁⟩
        · fin_cases c <;> simp [h0, h1]
        · simp [h0]
        · simp [h0]
        · simp [h0]
      · rw [hG4]
        rcases (pinSpaceEquiv n D.dim).symm j with c | l | i₁ | ⟨i₁, l₁⟩
        · fin_cases c <;> simp [h0, hn1, hhorB]
        · simp [h0]
        · simp [h0]
        · simp [h0]
      · rw [hG5]
        rcases (pinSpaceEquiv n D.dim).symm j with c | l | i₁ | ⟨i₁, l₁⟩
        · fin_cases c <;> simp [h0, h1]
        · simp [h0]
        · simp [dotProduct, Pi.single_apply, hW', fits_neg_iff]
        · simp [h0]
      · rw [hG6]
        rcases (pinSpaceEquiv n D.dim).symm j with c | l | i₁ | ⟨i₁, l₁⟩
        · fin_cases c <;> cases D.index i' <;> rcases sgn <;> simp [h0, h1]
        · cases hidx : D.index i'
          · rcases sgn <;> simp [h0]
          · rename_i idx'
            by_cases hll : idx' = l
            · subst hll; rcases sgn <;> simp [hb', fits_neg_iff]
            · rcases sgn <;> simp [hll, h0]
        · cases D.index i' <;> rcases sgn <;> simp [h0]
        · cases D.index i'
          · by_cases hi : i₁ = i'
            · subst hi
              by_cases hl : l₁ = l'
              · subst hl; rcases sgn <;> simp [h1, hn1]
              · rcases sgn <;> simp [hl, h0]
            · rcases sgn <;> simp [hi, h0]
          · by_cases hi : i₁ = i'
            · subst hi
              by_cases hl : l₁ = l'
              · subst hl; rcases sgn <;> simp [h1, hn1]
              · rcases sgn <;> simp [hl, h0]
            · rcases sgn <;> simp [hi, h0]
      · rw [hG7]
        rcases (pinSpaceEquiv n D.dim).symm j with c | l | i₁ | ⟨i₁, l₁⟩
        · fin_cases c <;> rcases sgn <;> simp [h1, hn2exp, hexp2]
        · rcases sgn <;> simp [h0]
        · by_cases hii : i₁ = i'
          · subst hii; rcases sgn <;> simp [h1, hn1]
          · rcases sgn <;> simp [hii, h0]
        · by_cases hii : i₁ = i'
          · subst hii
            have hdot : D.a i₁ ⬝ᵥ Pi.single l₁ (1 : ℚ) = D.a i₁ l₁ := by simp
            rcases sgn <;> simp [hdot, fits_neg_iff, ha']
          · simp [dotProduct, hii, h0]

/-- Prescribed-time matrix-power feasibility language over `ℚ`. -/
def pinTimeFeasibleRatLang : Lang := fun w =>
  ∃ n m r : ℕ, ∃ D : PinTime.Input ℚ n m r,
    decodePinTimeInput w = some ⟨n, m, r, D⟩ ∧ D.Feasible

/-- Prescribed-time matrix-power feasibility language over `ℝ`. -/
def pinTimeFeasibleRealLang : Lang := fun w =>
  ∃ n m r : ℕ, ∃ D : PinTime.Input ℚ n m r,
    decodePinTimeInput w = some ⟨n, m, r, D⟩ ∧ (realPinInput D).Feasible

theorem pinTimeFeasibleRatLang_eq_real :
    pinTimeFeasibleRatLang = pinTimeFeasibleRealLang := by
  funext w
  apply propext
  constructor
  · rintro ⟨n, m, r, D, hw, hfeas⟩
    exact ⟨n, m, r, D, hw, (pinAffineLoop_real_time_iff D).2.2.mp hfeas⟩
  · rintro ⟨n, m, r, D, hw, hfeas⟩
    exact ⟨n, m, r, D, hw, (pinAffineLoop_real_time_iff D).2.2.mpr hfeas⟩

/-- Fixed trivial non-step affine loop (`1 ≤ 0` guard) witnessing `affineTimeRatLang`. -/
def dummyTrueAffineLoop : AffineThreshold.Loop ℚ (Fin 0 → ℚ) (Fin 1) where
  G _ := 0
  b _ := 1
  F := 0
  u := 0

theorem dummyTrueAffineLoop_time : dummyTrueAffineLoop.Time 1 := by
  rintro ⟨x, hx⟩
  have h0 := (hx 0 (by decide)).1 0
  simp [dummyTrueAffineLoop] at h0
  linarith

/-- Fixed serialized word belonging to `affineTimeRatLang` for invalid inputs under complementation. -/
def dummyTrueAffineWord : Word :=
  encodeAffineInput ⟨1, 0, dummyTrueAffineLoop, 1⟩

/-- Lemma 53 compiler from `PinTimeInput` to `AffineLoopInput` (runtime). -/
noncomputable def compilePinTimeToAffine (w : Word) : Word :=
  match decodePinTimeInput w with
  | some ⟨_, _, _, D⟩ => encodeAffineInput ⟨_, _, pinAffineLoop D, D.horizon⟩
  | none => dummyTrueAffineWord

/-- Lemma 53 compiler from `PinTimeInput` to `AffineLoopInput` (depth). -/
noncomputable def compilePinTimeToDepth (w : Word) : Word :=
  compileToDepth (compilePinTimeToAffine w)

theorem compilePinTimeToAffine_correct (w : Word) :
    (co pinTimeFeasibleRatLang) w ↔ affineTimeRatLang (compilePinTimeToAffine w) := by
  unfold compilePinTimeToAffine
  cases hw : decodePinTimeInput w with
  | none =>
    simp only [co, pinTimeFeasibleRatLang, affineTimeRatLang, hw]
    constructor
    · intro _
      exact ⟨1, 0, dummyTrueAffineLoop, 1, decodeAffineInput_encodeAffineInput _, le_rfl,
        dummyTrueAffineLoop_time⟩
    · rintro _ ⟨_, _, _, _, hbad, _⟩
      simp at hbad
  | some X =>
    rcases X with ⟨n, m, r, D⟩
    simp only [co, pinTimeFeasibleRatLang, affineTimeRatLang]
    have hhor : 1 ≤ D.horizon := D.lemma53_explicit.1
    have htime := (pinAffineLoop_time_iff D).1
    constructor
    · intro hno
      refine ⟨_, _, pinAffineLoop D, D.horizon, decodeAffineInput_encodeAffineInput _, hhor, ?_⟩
      apply htime.mpr
      intro hfeas
      exact hno ⟨n, m, r, D, hw, hfeas⟩
    · rintro ⟨m', n', P', k', hdec, _, hpt⟩
      rw [decodeAffineInput_encodeAffineInput] at hdec
      cases Option.some.inj hdec
      rintro ⟨n', m', r', D', hw', hfeas⟩
      rw [hw] at hw'
      cases Option.some.inj hw'
      exact htime.mp hpt hfeas

theorem compilePinTimeToDepth_correct (w : Word) :
    (co pinTimeFeasibleRatLang) w ↔ affineDepthRatLang (compilePinTimeToDepth w) :=
  (compilePinTimeToAffine_correct w).trans (compileToDepth_correct _)

noncomputable def lemma53Poly : Polynomial ℕ :=
  affineSizePoly.comp ((Polynomial.C 6 * Polynomial.X + Polynomial.C 5) +
    (Polynomial.C 2 * Polynomial.X + Polynomial.C 2)) +
    Polynomial.C dummyTrueAffineWord.length

noncomputable def lemma53DepthPoly : Polynomial ℕ :=
  theorem50ToDepthPoly.comp lemma53Poly

theorem length_compilePinTimeToAffine_le (w : Word) :
    (compilePinTimeToAffine w).length ≤ lemma53Poly.eval w.length := by
  unfold compilePinTimeToAffine
  cases hw : decodePinTimeInput w with
  | none =>
    simp only [lemma53Poly, Polynomial.eval_add, Polynomial.eval_C]
    omega
  | some X =>
    rcases X with ⟨n, m, r, D⟩
    have hw_eq : w = encodePinTimeInput ⟨n, m, r, D⟩ := (decodePinTimeInput_eq_some_iff w _).mp hw
    have hconv := encodePinTimeInput_converse_bounds D
    rw [← hw_eq] at hconv
    obtain ⟨hw2, hn, hm, hr, hsum, hhor, hM, ha, hb, hW, hrhs⟩ := hconv
    obtain ⟨hM', hW'⟩ := pinAffineLoop_fits D (by omega) hhor hM ha hb hW hrhs
    have hhor' : D.horizon < 2 ^ (2 * w.length + 2) :=
      hhor.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    have hlen := length_encodeAffineInput_le_poly (pinAffineLoop D)
      (show 5 + (r + (∑ i : Fin m, D.dim i + m)) * 2 ≤ 6 * w.length + 5 by omega)
      (show 3 + n + m + ∑ i : Fin m, D.dim i ≤ 6 * w.length + 5 by omega)
      hhor' hM' hW'
    refine hlen.trans ?_
    rw [lemma53Poly, Polynomial.eval_add, Polynomial.eval_comp]
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    apply monotone_eval_nat affineSizePoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega

theorem length_compilePinTimeToDepth_le (w : Word) :
    (compilePinTimeToDepth w).length ≤ lemma53DepthPoly.eval w.length := by
  refine (length_compileToDepth_le (compilePinTimeToAffine w)).trans ?_
  rw [lemma53DepthPoly, Polynomial.eval_comp]
  exact monotone_eval_nat theorem50ToDepthPoly (length_compilePinTimeToAffine_le w)

/-- **Lemma 53 (`PolyBounded` summary)**:
1. Rational and real prescribed-time matrix-power feasibility coincide
   (`pinTimeFeasibleRatLang = pinTimeFeasibleRealLang`).
2. `compilePinTimeToAffine` and `compilePinTimeToDepth` compile binary `PinTimeInput`
   (with binary exponents) to deterministic affine loops with `5 + (r + (∑ i, D.dim i + m)) * 2`
   guards, `TimeGap D.horizon`, and explicit `Polynomial ℕ` bit-length bounds `lemma53Poly`
   and `lemma53DepthPoly`. -/
theorem lemma53_polyBounded :
    pinTimeFeasibleRatLang = pinTimeFeasibleRealLang ∧
    (∀ w, (co pinTimeFeasibleRatLang) w ↔ affineTimeRatLang (compilePinTimeToAffine w)) ∧
    (∀ w, (compilePinTimeToAffine w).length ≤ lemma53Poly.eval w.length) ∧
    (∀ w, (co pinTimeFeasibleRatLang) w ↔ affineDepthRatLang (compilePinTimeToDepth w)) ∧
    (∀ w, (compilePinTimeToDepth w).length ≤ lemma53DepthPoly.eval w.length) :=
  ⟨pinTimeFeasibleRatLang_eq_real,
    compilePinTimeToAffine_correct, length_compilePinTimeToAffine_le,
    compilePinTimeToDepth_correct, length_compilePinTimeToDepth_le⟩

/-- **Lemma 53 (`PolyReducible` equivalences in `CostModel`)**:
Given polynomial-time computability of the Lemma 53 compiler(s) in `M`, the complement of
prescribed-time feasibility reduces to affine runtime and depth thresholds over `ℚ` and `ℝ`
(and equivalently prescribed-time feasibility reduces to their complements). -/
theorem lemma53_polyReducible (M : CostModel)
    (p_time p_depth : M.Program) (t_time t_depth : ℕ → ℕ)
    (ht_time : PolyTime t_time) (hc_time : Computes M p_time compilePinTimeToAffine t_time)
    (ht_depth : PolyTime t_depth) (hc_depth : Computes M p_depth compilePinTimeToDepth t_depth) :
    PolyReducible M (co pinTimeFeasibleRatLang) affineTimeRatLang ∧
    PolyReducible M (co pinTimeFeasibleRealLang) affineTimeRealLang ∧
    PolyReducible M (co pinTimeFeasibleRatLang) affineDepthRatLang ∧
    PolyReducible M (co pinTimeFeasibleRealLang) affineDepthRealLang ∧
    PolyReducible M pinTimeFeasibleRatLang (co affineTimeRatLang) ∧
    PolyReducible M pinTimeFeasibleRealLang (co affineTimeRealLang) := by
  have ht : PolyReducible M (co pinTimeFeasibleRatLang) affineTimeRatLang :=
    ⟨compilePinTimeToAffine, p_time, t_time, ht_time, hc_time, compilePinTimeToAffine_correct⟩
  have hd : PolyReducible M (co pinTimeFeasibleRatLang) affineDepthRatLang :=
    ⟨compilePinTimeToDepth, p_depth, t_depth, ht_depth, hc_depth, compilePinTimeToDepth_correct⟩
  have hco_t : PolyReducible M pinTimeFeasibleRatLang (co affineTimeRatLang) := by
    simpa only [co_co] using polyReducible_co M ht
  refine ⟨ht, ?_, hd, ?_, hco_t, ?_⟩
  · simpa only [pinTimeFeasibleRatLang_eq_real, affineTimeRatLang_eq_real] using ht
  · simpa only [pinTimeFeasibleRatLang_eq_real, affineDepthRatLang_eq_real] using hd
  · simpa only [pinTimeFeasibleRatLang_eq_real, affineTimeRatLang_eq_real] using hco_t

end SLC.Complexity.AffineMarkov
