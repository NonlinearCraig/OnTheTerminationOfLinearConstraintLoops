import SLC.Paper.DecisionComplexity
import SLC.Paper.AffineThresholdField
import SLC.Paper.AffineThresholdBits
import SLC.Paper.RootThresholdRun
import SLC.Paper.RootThresholdSize
import SLC.Paper.PeriodicRun
import SLC.Paper.PeriodicPrimes
import SLC.Paper.OrbitEquivalence

/-!
# Complexity and Binary Size Bounds for Algebraic Orbits (Theorem 54, Proposition 55, Corollary 64)

This module formalizes canonical self-delimiting binary serializers, explicit
`Polynomial ℕ` bit-length bounds, and `CostModel` hardness / oracle bridges for:

1. **Theorem 54 (`RootThreshold`)**:
   - Canonical serialization `encodeRootInput` / `decodeRootInput` for
     `(Σ m : ℕ, RootThreshold.Input m)`, serialized languages `sqrtSumNegLang`
     and `sqrtSumNonposLang`, explicit `Polynomial ℕ` bit-size bounds on the
     compiled deterministic affine threshold loops + binary horizon `P.k`, and
     `theorem54_polyReducible` over `ℚ` and `ℝ` with `{P.k, P.k + 1}` gaps.
2. **Proposition 55 (`Periodic`)**:
   - Canonical serialization `encodeFormula3SAT` / `decodeFormula3SAT` for
     `(Σ s c : ℕ, Periodic.Formula s c)` and `threeSATLang`, explicit
     `Polynomial ℕ` bit-size bounds for the permutation-matrix runtime and
     roots-of-unity Jordan-block depth compilations, and `prop55_npHard` /
     `prop55_coNPHard` over `ℚ` and `ℝ` with `{k, k + 1}` gaps.
3. **Corollary 64 (`SingleOrbit`)**:
   - Canonical serialization `encodeSingleOrbit` / `decodeSingleOrbit` and
     `encodePositivityQuery` / `decodePositivityQuery`, domain equivalence
     `corollary64_domain_equiv` (`ℤ` = `ℚ` = `ℝ`), polynomial bit-length bounds
     for the reverse reduction `(Q.clockLoop, Q.initial)` and `PolyReducible`
     reduction from `co positivityLang`, and polynomial bit-length bounds for the
     forward Positivity query `SingleOrbit.query` with oracle equivalence.
-/

namespace SLC.Complexity.AlgebraicOrbits

open SLC.Complexity SLC.Complexity.Decision

/-! ## 1. Generic Vector, Matrix, Rational, and Affine-Loop Serializers -/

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
            have hwn := (decodeInt_eq_some_iff wn n).mp hdn
            have hwd := (decodeNat_eq_some_iff wd d).mp hdd
            rw [pair_of_unpair hu, hwn, hwd]
            rfl
          · simp at hw
  · rintro rfl
    exact decodeRat_encodeRat q

theorem encodeRat_injective : Function.Injective encodeRat := by
  intro a b h
  have hd := congrArg decodeRat h
  simpa using hd

theorem length_encodeRat_le_of_parts {q : ℚ} {B : ℕ}
    (hnum : q.num.natAbs ≤ 2 ^ B) (hden : q.den ≤ 2 ^ B) :
    (encodeRat q).length ≤ 3 * B + 7 := by
  have hn := length_encodeInt_le_of_le hnum
  have hd := length_encodeNat_le_of_le hden
  unfold encodeRat
  simp only [length_pair]
  omega

theorem rat_parts_lt_two_pow_encodeRat (q : ℚ) :
    q.num.natAbs < 2 ^ (encodeRat q).length ∧ q.den < 2 ^ (encodeRat q).length := by
  have hlen1 : (encodeInt q.num).length ≤ (encodeRat q).length := by
    unfold encodeRat; simp only [length_pair]; omega
  have hlen2 : (encodeNat q.den).length ≤ (encodeRat q).length := by
    unfold encodeRat; simp only [length_pair]; omega
  exact ⟨(natAbs_lt_two_pow_encodeInt q.num).trans_le (Nat.pow_le_pow_right (by decide) hlen1),
    (lt_two_pow_length_encodeNat q.den).trans_le (Nat.pow_le_pow_right (by decide) hlen2)⟩

private theorem list_ofFn_getElem {α : Type} {n : ℕ} (l : List α) (hl : l.length = n) :
    List.ofFn (fun j : Fin n => l[j.val]'(hl ▸ j.isLt)) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i _ _
    simp

/-- Canonical serializer for `Fin a → α`. -/
def encodeFinVec {α : Type} (enc : α → Word) {a : ℕ} (v : Fin a → α) : Word :=
  encodeList enc (List.ofFn v)

/-- Total decoder for `encodeFinVec`. -/
def decodeFinVec {α : Type} (dec : Word → Option α) (a : ℕ) (w : Word) :
    Option (Fin a → α) :=
  match decodeList dec w with
  | some xs =>
    if h : xs.length = a then
      some (fun i => xs[i.val]'(h ▸ i.isLt))
    else none
  | none => none

theorem decodeFinVec_encodeFinVec {α : Type} {enc : α → Word} {dec : Word → Option α}
    (hdec : ∀ x, dec (enc x) = some x) {a : ℕ} (v : Fin a → α) :
    decodeFinVec dec a (encodeFinVec enc v) = some v := by
  unfold decodeFinVec encodeFinVec
  rw [decodeList_encodeList hdec]
  dsimp only
  have hlen : (List.ofFn v).length = a := List.length_ofFn
  rw [dif_pos hlen]
  congr 1
  funext i
  simp

theorem decodeFinVec_eq_some_iff {α : Type} {enc : α → Word} {dec : Word → Option α}
    (hiff : ∀ w x, dec w = some x ↔ w = enc x) (a : ℕ) (w : Word) (v : Fin a → α) :
    decodeFinVec dec a w = some v ↔ w = encodeFinVec enc v := by
  constructor
  · intro hw
    unfold decodeFinVec at hw
    cases hdl : decodeList dec w with
    | none => simp [hdl] at hw
    | some xs =>
      simp only [hdl] at hw
      split at hw
      · rename_i hlen
        obtain rfl := Option.some.inj hw
        have hw_eq := (decodeList_eq_some_iff hiff w xs).mp hdl
        unfold encodeFinVec
        rw [list_ofFn_getElem xs hlen, hw_eq]
      · simp at hw
  · rintro rfl
    exact decodeFinVec_encodeFinVec (fun x => (hiff (enc x) x).mpr rfl) v

theorem length_encodeFinVec_le {α : Type} {enc : α → Word} {a B : ℕ} {v : Fin a → α}
    (hB : ∀ i, (enc (v i)).length ≤ B) :
    (encodeFinVec enc v).length ≤ a * (2 * B + 2) := by
  have hmem : ∀ x ∈ List.ofFn v, (enc x).length ≤ B := by
    intro x hx
    rw [List.mem_ofFn] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hB i
  simpa [encodeFinVec, List.length_ofFn] using length_encodeList_le hmem

theorem mem_length_le_encodeFinVec {α : Type} {enc : α → Word} {a : ℕ} (v : Fin a → α)
    (i : Fin a) : (enc (v i)).length ≤ (encodeFinVec enc v).length := by
  apply mem_length_le_encodeList
  rw [List.mem_ofFn]
  exact ⟨i, rfl⟩

/-- Canonical serializer for `Matrix (Fin a) (Fin b) α`. -/
def encodeFinMatrix {α : Type} (enc : α → Word) {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) α) : Word :=
  encodeList (encodeList enc) (List.ofFn fun i : Fin a => List.ofFn (M i))

/-- Total decoder for `encodeFinMatrix`. -/
def decodeFinMatrix {α : Type} (dec : Word → Option α) (a b : ℕ) (w : Word) :
    Option (Matrix (Fin a) (Fin b) α) :=
  match decodeList (decodeList dec) w with
  | some rows =>
    if ha : rows.length = a then
      if hb : ∀ i : Fin a, (rows[i.val]'(by omega)).length = b then
        some (Matrix.of fun i j => (rows[i.val]'(by omega))[j.val]'(by have := hb i; omega))
      else none
    else none
  | none => none

theorem decodeFinMatrix_encodeFinMatrix {α : Type} {enc : α → Word} {dec : Word → Option α}
    (hdec : ∀ x, dec (enc x) = some x) {a b : ℕ} (M : Matrix (Fin a) (Fin b) α) :
    decodeFinMatrix dec a b (encodeFinMatrix enc M) = some M := by
  unfold decodeFinMatrix encodeFinMatrix
  rw [decodeList_encodeList (decodeList_encodeList hdec)]
  dsimp only
  have ha : (List.ofFn fun i : Fin a => List.ofFn (M i)).length = a := List.length_ofFn
  rw [dif_pos ha]
  have hb : ∀ i : Fin a,
      ((List.ofFn fun i : Fin a => List.ofFn (M i))[i.val]'(by rw [ha]; exact i.isLt)).length = b := by
    intro i; simp
  rw [dif_pos hb]
  congr 1
  ext i j
  simp

theorem decodeFinMatrix_eq_some_iff {α : Type} {enc : α → Word} {dec : Word → Option α}
    (hiff : ∀ w x, dec w = some x ↔ w = enc x) (a b : ℕ) (w : Word)
    (M : Matrix (Fin a) (Fin b) α) :
    decodeFinMatrix dec a b w = some M ↔ w = encodeFinMatrix enc M := by
  constructor
  · intro hw
    unfold decodeFinMatrix at hw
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
          have hrows_eq :
              (List.ofFn fun i : Fin a =>
                List.ofFn (Matrix.of (fun (i : Fin a) (j : Fin b) =>
                  (rows[i.val]'(by omega))[j.val]'(by have := hb i; omega)) i)) =
                rows := by
            apply List.ext_getElem
            · simp [ha]
            · intro i hi1 hi2
              simp only [List.getElem_ofFn]
              exact list_ofFn_getElem _ (hb ⟨i, ha ▸ hi2⟩)
          unfold encodeFinMatrix
          rw [hrows_eq, hw_eq]
        · simp at hw
      · simp at hw
  · rintro rfl
    exact decodeFinMatrix_encodeFinMatrix (fun x => (hiff (enc x) x).mpr rfl) M

theorem length_encodeFinMatrix_le {α : Type} {enc : α → Word} {a b B : ℕ}
    {M : Matrix (Fin a) (Fin b) α} (hB : ∀ i j, (enc (M i j)).length ≤ B) :
    (encodeFinMatrix enc M).length ≤ a * (2 * (b * (2 * B + 2)) + 2) := by
  have hrow : ∀ r ∈ List.ofFn (fun i : Fin a => List.ofFn (M i)),
      (encodeList enc r).length ≤ b * (2 * B + 2) := by
    intro r hr
    rw [List.mem_ofFn] at hr
    obtain ⟨i, rfl⟩ := hr
    have hmem : ∀ x ∈ List.ofFn (M i), (enc x).length ≤ B := by
      intro x hx
      rw [List.mem_ofFn] at hx
      obtain ⟨j, rfl⟩ := hx
      exact hB i j
    simpa [List.length_ofFn] using length_encodeList_le hmem
  simpa [encodeFinMatrix, List.length_ofFn] using length_encodeList_le hrow

theorem mem_length_le_encodeFinMatrix {α : Type} {enc : α → Word} {a b : ℕ}
    (M : Matrix (Fin a) (Fin b) α) (i : Fin a) (j : Fin b) :
    (enc (M i j)).length ≤ (encodeFinMatrix enc M).length := by
  have hrow : (encodeList enc (List.ofFn (M i))).length ≤ (encodeFinMatrix enc M).length := by
    apply mem_length_le_encodeList
    rw [List.mem_ofFn]
    exact ⟨i, rfl⟩
  have hent : (enc (M i j)).length ≤ (encodeList enc (List.ofFn (M i))).length := by
    apply mem_length_le_encodeList
    rw [List.mem_ofFn]
    exact ⟨j, rfl⟩
  exact hent.trans hrow

/-! ### Rational Affine Threshold Loop Data & Serialization -/

/-- Explicit matrix/vector data of an `n`-variable, `r`-guard deterministic affine loop over `ℚ`. -/
@[ext]
structure RatLoopData (n r : ℕ) where
  F : Matrix (Fin n) (Fin n) ℚ
  u : Fin n → ℚ
  G : Matrix (Fin r) (Fin n) ℚ
  b : Fin r → ℚ

/-- Lift `RatLoopData n r` to a concrete `AffineThreshold.Loop K (Fin n → K) (Fin r)`. -/
noncomputable def RatLoopData.toLoop {n r : ℕ} (D : RatLoopData n r) (K : Type) [Field K] :
    SLC.AffineThreshold.Loop K (Fin n → K) (Fin r) where
  G i := SLC.Chain.row (fun j => (D.G i j : K))
  b i := (D.b i : K)
  F :=
    { toFun := fun x i => ∑ j, (D.F i j : K) * x j
      map_add' := fun x y => by funext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _ }
  u i := (D.u i : K)

/-- Extract `RatLoopData n r` from any `Loop ℚ (Fin n → ℚ) (Fin r)`. -/
noncomputable def RatLoopData.ofLoop {n r : ℕ}
    (L : SLC.AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin r)) : RatLoopData n r where
  F := Matrix.of fun i j => L.F (Pi.single j 1) i
  u := L.u
  G := Matrix.of fun i j => L.G i (Pi.single j 1)
  b := L.b

theorem RatLoopData.ofLoop_toLoop {n r : ℕ}
    (L : SLC.AffineThreshold.Loop ℚ (Fin n → ℚ) (Fin r))
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    (RatLoopData.ofLoop L).toLoop K = SLC.Markov.castLoop K L := rfl

private theorem pi_single_comp_equiv {α : Type} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin (Fintype.card α)) (j : Fin (Fintype.card α)) :
    (fun x : α => (Pi.single j (1 : ℚ) : Fin (Fintype.card α) → ℚ) (e x)) =
      Pi.single (e.symm j) (1 : ℚ) := by
  funext x
  simp [Pi.single_apply, Equiv.apply_eq_iff_eq_symm_apply]

private theorem chart_number_symm_single {E I : Type} [AddCommGroup E] [Module ℚ E]
    [Fintype I] [DecidableEq I] (C : SLC.AffineThreshold.Chart ℚ E I)
    {n : ℕ} (e : I ≃ Fin n) (j : Fin n) :
    (C.number e.symm).symm (Pi.single j (1 : ℚ)) = C.symm (Pi.single (e.symm j) (1 : ℚ)) := by
  apply (C.number e.symm).injective
  funext i
  rw [LinearEquiv.apply_symm_apply]
  simp [SLC.AffineThreshold.Chart.number, Pi.single_apply]

/-- Canonical binary serializer for `RatLoopData n r`. -/
def encodeRatLoopData {n r : ℕ} (D : RatLoopData n r) : Word :=
  pair
    (pair (encodeFinMatrix encodeRat D.F) (encodeFinVec encodeRat D.u))
    (pair (encodeFinMatrix encodeRat D.G) (encodeFinVec encodeRat D.b))

/-- Total decoder for `RatLoopData n r`. -/
def decodeRatLoopData (n r : ℕ) (w : Word) : Option (RatLoopData n r) :=
  match unpair w with
  | some (w1, w2) =>
    match unpair w1, unpair w2 with
    | some (wF, wu), some (wG, wb) =>
      match decodeFinMatrix decodeRat n n wF, decodeFinVec decodeRat n wu,
            decodeFinMatrix decodeRat r n wG, decodeFinVec decodeRat r wb with
      | some F, some u, some G, some b => some ⟨F, u, G, b⟩
      | _, _, _, _ => none
    | _, _ => none
  | none => none

@[simp] theorem decodeRatLoopData_encodeRatLoopData {n r : ℕ} (D : RatLoopData n r) :
    decodeRatLoopData n r (encodeRatLoopData D) = some D := by
  unfold decodeRatLoopData encodeRatLoopData
  simp only [unpair_pair,
    decodeFinMatrix_encodeFinMatrix decodeRat_encodeRat,
    decodeFinVec_encodeFinVec decodeRat_encodeRat]

theorem decodeRatLoopData_eq_some_iff (n r : ℕ) (w : Word) (D : RatLoopData n r) :
    decodeRatLoopData n r w = some D ↔ w = encodeRatLoopData D := by
  constructor
  · intro hw
    unfold decodeRatLoopData at hw
    cases hu : unpair w with
    | none => simp [hu] at hw
    | some p =>
      rcases p with ⟨w1, w2⟩
      simp only [hu] at hw
      cases hu1 : unpair w1 with
      | none => simp [hu1] at hw
      | some p1 =>
        rcases p1 with ⟨wF, wu⟩
        cases hu2 : unpair w2 with
        | none => simp [hu1, hu2] at hw
        | some p2 =>
          rcases p2 with ⟨wG, wb⟩
          simp only [hu1, hu2] at hw
          cases hF : decodeFinMatrix decodeRat n n wF with
          | none => simp [hF] at hw
          | some F =>
            cases hU : decodeFinVec decodeRat n wu with
            | none => simp [hF, hU] at hw
            | some u =>
              cases hG : decodeFinMatrix decodeRat r n wG with
              | none => simp [hF, hU, hG] at hw
              | some G =>
                cases hB : decodeFinVec decodeRat r wb with
                | none => simp [hF, hU, hG, hB] at hw
                | some b =>
                  simp only [hF, hU, hG, hB, Option.some.injEq] at hw
                  subst hw
                  rw [pair_of_unpair hu, pair_of_unpair hu1, pair_of_unpair hu2,
                    (decodeFinMatrix_eq_some_iff decodeRat_eq_some_iff n n wF F).mp hF,
                    (decodeFinVec_eq_some_iff decodeRat_eq_some_iff n wu u).mp hU,
                    (decodeFinMatrix_eq_some_iff decodeRat_eq_some_iff r n wG G).mp hG,
                    (decodeFinVec_eq_some_iff decodeRat_eq_some_iff r wb b).mp hB]
                  rfl
  · rintro rfl
    exact decodeRatLoopData_encodeRatLoopData D

/-- Canonical binary serializer for `(Σ n r : ℕ, RatLoopData n r × ℕ)` with unary dimensions and binary horizon. -/
def encodeRatLoopInstance (X : Σ n r : ℕ, RatLoopData n r × ℕ) : Word :=
  pair (unary X.1) (pair (unary X.2.1) (pair (encodeNat X.2.2.2) (encodeRatLoopData X.2.2.1)))

/-- Total decoder for `encodeRatLoopInstance`. -/
def decodeRatLoopInstance (w : Word) : Option (Σ n r : ℕ, RatLoopData n r × ℕ) :=
  match unpair w with
  | some (wn, r1) =>
    match decodeUnary wn, unpair r1 with
    | some n, some (wr, r2) =>
      match decodeUnary wr, unpair r2 with
      | some r, some (wk, wD) =>
        match decodeNat wk, decodeRatLoopData n r wD with
        | some k, some D => some ⟨n, r, D, k⟩
        | _, _ => none
      | _, _ => none
    | _, _ => none
  | none => none

@[simp] theorem decodeRatLoopInstance_encodeRatLoopInstance {n r : ℕ}
    (D : RatLoopData n r) (k : ℕ) :
    decodeRatLoopInstance (encodeRatLoopInstance ⟨n, r, D, k⟩) = some ⟨n, r, D, k⟩ := by
  unfold decodeRatLoopInstance encodeRatLoopInstance
  simp only [unpair_pair, decodeUnary_unary, decodeNat_encodeNat,
    decodeRatLoopData_encodeRatLoopData]

theorem decodeRatLoopInstance_eq_some_iff (w : Word)
    (X : Σ n r : ℕ, RatLoopData n r × ℕ) :
    decodeRatLoopInstance w = some X ↔ w = encodeRatLoopInstance X := by
  constructor
  · intro hw
    unfold decodeRatLoopInstance at hw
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
          rcases p1 with ⟨wr, r2⟩
          simp only [hdn, hu1] at hw
          cases hdr : decodeUnary wr with
          | none => simp [hdr] at hw
          | some r =>
            cases hu2 : unpair r2 with
            | none => simp [hdr, hu2] at hw
            | some p2 =>
              rcases p2 with ⟨wk, wD⟩
              simp only [hdr, hu2] at hw
              cases hdk : decodeNat wk with
              | none => simp [hdk] at hw
              | some k =>
                cases hdD : decodeRatLoopData n r wD with
                | none => simp [hdk, hdD] at hw
                | some D =>
                  simp only [hdk, hdD, Option.some.injEq] at hw
                  subst hw
                  rw [pair_of_unpair hu0, pair_of_unpair hu1, pair_of_unpair hu2,
                    (decodeUnary_eq_some_iff wn n).mp hdn,
                    (decodeUnary_eq_some_iff wr r).mp hdr,
                    (decodeNat_eq_some_iff wk k).mp hdk,
                    (decodeRatLoopData_eq_some_iff n r wD D).mp hdD]
                  rfl
  · rintro rfl
    exact decodeRatLoopInstance_encodeRatLoopInstance X.2.2.1 X.2.2.2

theorem encodeRatLoopInstance_injective : Function.Injective encodeRatLoopInstance := by
  rintro ⟨n₁, r₁, D₁, k₁⟩ ⟨n₂, r₂, D₂, k₂⟩ h
  have hd := congrArg decodeRatLoopInstance h
  simpa using hd

/-- Explicit `Polynomial ℕ` bound on `(encodeRatLoopInstance ⟨n, r, D, k⟩).length`
when `n, r ≤ N`, every rational entry has parts `≤ 2 ^ B`, and `k < 2 ^ Kbits`. -/
noncomputable def ratLoopSizePoly : Polynomial ℕ :=
  let mat := Polynomial.X * (Polynomial.C 2 * (Polynomial.X *
    (Polynomial.C 2 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 7) + Polynomial.C 2)) +
    Polynomial.C 2)
  let vec := Polynomial.X * (Polynomial.C 2 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 7) +
    Polynomial.C 2)
  Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * Polynomial.X +
    Polynomial.C 7 * mat + Polynomial.C 3 * vec + Polynomial.C 16

theorem length_encodeRatLoopInstance_le {n r k N B Kbits : ℕ} (D : RatLoopData n r)
    (hn : n ≤ N) (hr : r ≤ N) (hk : k < 2 ^ Kbits)
    (hF : ∀ i j, (D.F i j).num.natAbs ≤ 2 ^ B ∧ (D.F i j).den ≤ 2 ^ B)
    (hu : ∀ i, (D.u i).num.natAbs ≤ 2 ^ B ∧ (D.u i).den ≤ 2 ^ B)
    (hG : ∀ i j, (D.G i j).num.natAbs ≤ 2 ^ B ∧ (D.G i j).den ≤ 2 ^ B)
    (hb : ∀ i, (D.b i).num.natAbs ≤ 2 ^ B ∧ (D.b i).den ≤ 2 ^ B) :
    (encodeRatLoopInstance ⟨n, r, D, k⟩).length ≤ ratLoopSizePoly.eval (N + B + Kbits) := by
  let M := N + B + Kbits
  have hnM : n ≤ M := hn.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  have hrM : r ≤ M := hr.trans (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _))
  have hBM : B ≤ M := (Nat.le_add_left B N).trans (Nat.le_add_right _ _)
  have hKM : Kbits ≤ M := Nat.le_add_left _ _
  have hF_len : (encodeFinMatrix encodeRat D.F).length ≤
      M * (2 * (M * (2 * (3 * M + 7) + 2)) + 2) := by
    refine (length_encodeFinMatrix_le (B := 3 * B + 7) fun i j =>
      length_encodeRat_le_of_parts (hF i j).1 (hF i j).2).trans ?_
    exact Nat.mul_le_mul hnM (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul hnM (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (by omega)) 2))) 2)
  have hG_len : (encodeFinMatrix encodeRat D.G).length ≤
      M * (2 * (M * (2 * (3 * M + 7) + 2)) + 2) := by
    refine (length_encodeFinMatrix_le (B := 3 * B + 7) fun i j =>
      length_encodeRat_le_of_parts (hG i j).1 (hG i j).2).trans ?_
    exact Nat.mul_le_mul hrM (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul hnM (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (by omega)) 2))) 2)
  have hu_len : (encodeFinVec encodeRat D.u).length ≤ M * (2 * (3 * M + 7) + 2) := by
    refine (length_encodeFinVec_le (B := 3 * B + 7) fun i =>
      length_encodeRat_le_of_parts (hu i).1 (hu i).2).trans ?_
    exact Nat.mul_le_mul hnM (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (by omega)) 2)
  have hb_len : (encodeFinVec encodeRat D.b).length ≤ M * (2 * (3 * M + 7) + 2) := by
    refine (length_encodeFinVec_le (B := 3 * B + 7) fun i =>
      length_encodeRat_le_of_parts (hb i).1 (hb i).2).trans ?_
    exact Nat.mul_le_mul hrM (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (by omega)) 2)
  have hk_len : (encodeNat k).length ≤ M + 1 := (length_encodeNat_le_of_lt hk).trans (by omega)
  have hD_len : (encodeRatLoopData D).length ≤
      7 * (M * (2 * (M * (2 * (3 * M + 7) + 2)) + 2)) + 3 * (M * (2 * (3 * M + 7) + 2)) + 8 := by
    unfold encodeRatLoopData
    simp only [length_pair]
    omega
  have htot : (encodeRatLoopInstance ⟨n, r, D, k⟩).length ≤
      2 * M + 2 + (2 * M + 2 + (2 * (M + 1) + 2 + (encodeRatLoopData D).length)) := by
    unfold encodeRatLoopInstance
    simp only [length_pair, length_unary]
    omega
  simp only [ratLoopSizePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  change (encodeRatLoopInstance ⟨n, r, D, k⟩).length ≤
    4 * M + 2 * M +
      7 * (M * (2 * (M * (2 * (3 * M + 7) + 2)) + 2)) +
      3 * (M * (2 * (3 * M + 7) + 2)) + 16
  omega

/-- Serialized deterministic affine runtime threshold language over `K` (`Time k`). -/
def affineTimeLang (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Lang :=
  fun w => ∃ (n r : ℕ) (D : RatLoopData n r) (k : ℕ),
    decodeRatLoopInstance w = some ⟨n, r, D, k⟩ ∧ (D.toLoop K).Time k

/-- Serialized deterministic affine depth threshold language over `K` (`Depth k`). -/
def affineDepthLang (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Lang :=
  fun w => ∃ (n r : ℕ) (D : RatLoopData n r) (k : ℕ),
    decodeRatLoopInstance w = some ⟨n, r, D, k⟩ ∧ (D.toLoop K).Depth k

/-! ### Compatibility and Numbering Transfer Helpers for `RatLoopData` -/

section LoopTransfer

open SLC.AffineThreshold

theorem compatible_lift {K X Y I J : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module K Y]
    {e : Chart ℚ X J} {f : Chart K Y J} {P : Loop ℚ X I} {Q : Loop K Y I}
    (h : Compatible e f P Q) :
    Compatible e.extend f.extend P.lift Q.lift := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (_ | i) z
    · rfl
    · change Q.G i (Chart.point e f z.1) - Q.b i * (z.2 : K) =
        ((P.G i z.1 - P.b i * z.2 : ℚ) : K)
      rw [h.guard, h.rhs, Rat.cast_sub, Rat.cast_mul]
  · rintro (_ | i)
    · exact Rat.cast_one.symm
    · exact Rat.cast_zero.symm
  · intro z
    change (Chart.point e f z.1 + (Q.F (Chart.point e f z.1) + (z.2 : K) • Q.u),
      (z.2 : K) + (z.2 : K)) =
      (Chart.point e f (z.1 + (P.F z.1 + z.2 • P.u)), ((z.2 + z.2 : ℚ) : K))
    rw [h.update, h.offset, Chart.point_add, Chart.point_add, Chart.point_smul, Rat.cast_add]
  · change ((0 : Y), (0 : K)) = (Chart.point e f 0, ((0 : ℚ) : K))
    rw [Chart.point_zero, Rat.cast_zero]

theorem compatible_edges_eq {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n m : ℕ} {L : Loop ℚ (Fin n → ℚ) (Fin m)}
    {Q₁ Q₂ : Loop K (Fin n → K) (Fin m)}
    (h₁ : Compatible (Chart.vector ℚ (Fin n)) (Chart.vector K (Fin n)) L Q₁)
    (h₂ : Compatible (Chart.vector ℚ (Fin n)) (Chart.vector K (Fin n)) L Q₂) :
    Q₁.Edge = Q₂.Edge := by
  have point_unit (j : Fin n) :
      Chart.point (Chart.vector ℚ (Fin n)) (Chart.vector K (Fin n)) (Pi.single j 1) =
        Pi.single j 1 := by
    funext i
    change (((Pi.single j 1 : Fin n → ℚ) i : ℚ) : K) = _
    simp [Pi.single_apply, apply_ite Rat.cast]
  have linear {V : Type} [AddCommGroup V] [Module K V]
      (A B : (Fin n → K) →ₗ[K] V)
      (eq : ∀ x, A (Chart.point (Chart.vector ℚ (Fin n)) (Chart.vector K (Fin n)) x) =
        B (Chart.point (Chart.vector ℚ (Fin n)) (Chart.vector K (Fin n)) x))
      (x : Fin n → K) : A x = B x := by
    have units (j : Fin n) : A (Pi.single j 1) = B (Pi.single j 1) := by
      rw [← point_unit]; exact eq _
    have expand : x = ∑ i, x i • (Pi.single i 1 : Fin n → K) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    rw [expand]
    simp only [map_sum, map_smul, units]
  funext x y
  apply propext
  rw [Loop.edge_iff, Loop.edge_iff]
  have hg (i) := linear (Q₁.G i) (Q₂.G i) (fun z => (h₁.guard i z).trans (h₂.guard i z).symm) x
  have hu := linear Q₁.F Q₂.F (fun z => (h₁.update z).trans (h₂.update z).symm) x
  simp only [hg, hu, h₁.rhs, h₂.rhs, h₁.offset, h₂.offset]

theorem loop_depth_iff_of_edges_eq {K X : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup X] [Module K X] {I₁ I₂ : Type} {Q₁ : Loop K X I₁} {Q₂ : Loop K X I₂}
    (heq : Q₁.Edge = Q₂.Edge) (k : ℕ) :
    (Q₁.Time k ↔ Q₂.Time k) ∧
    (Q₁.TimeGap k ↔ Q₂.TimeGap k) ∧
    (Q₁.Depth k ↔ Q₂.Depth k) ∧
    (Q₁.DepthGap k ↔ Q₂.DepthGap k) := by
  have hpath : ∀ l, Q₁.Path l ↔ Q₂.Path l := fun l => by simp only [Loop.Path, heq]
  have hdepth : ∀ l, Q₁.Depth l ↔ Q₂.Depth l := fun l => by simp only [Loop.Depth, heq]
  refine ⟨not_congr (hpath (k + 1)), and_congr (hpath k) (not_congr (hpath (k + 2))),
    hdepth k, and_congr (hdepth (k + 1)) ?_⟩
  exact forall_congr' fun j => forall_congr' fun _ => forall_congr' fun _ => not_congr (hdepth j)

theorem numbered_depth_iff {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup X] [Module K X] (Q : Loop K X I) {n m : ℕ}
    (f : Chart K X (Fin n)) (r : Fin m ≃ I) (k : ℕ) :
    (Q.numbered f r).Depth k ↔ Q.Depth k := by
  constructor
  · rintro ⟨a, b, rk⟩
    refine ⟨fun i => (a i).comp f.toLinearMap, b, fun x y hxy => ?_⟩
    exact rk (f x) (f y) ((Q.numbered_edge f r x y).mpr hxy)
  · rintro ⟨a, b, rk⟩
    refine ⟨fun i => (a i).comp f.symm.toLinearMap, b, fun x y hxy => ?_⟩
    have hxy' : Q.Edge (f.symm x) (f.symm y) := by
      rw [← Q.numbered_edge f r]
      simpa only [LinearEquiv.apply_symm_apply] using hxy
    exact rk (f.symm x) (f.symm y) hxy'

theorem numbered_all_iff {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup X] [Module K X] (Q : Loop K X I) {n m : ℕ}
    (f : Chart K X (Fin n)) (r : Fin m ≃ I) (k : ℕ) :
    ((Q.numbered f r).Time k ↔ Q.Time k) ∧
    ((Q.numbered f r).TimeGap k ↔ Q.TimeGap k) ∧
    ((Q.numbered f r).Depth k ↔ Q.Depth k) ∧
    ((Q.numbered f r).DepthGap k ↔ Q.DepthGap k) := by
  have hpath : ∀ l, (Q.numbered f r).Path l ↔ Q.Path l := fun l => Q.path_numbered f r l
  have hdepth : ∀ l, (Q.numbered f r).Depth l ↔ Q.Depth l := fun l => numbered_depth_iff Q f r l
  refine ⟨not_congr (hpath (k + 1)), and_congr (hpath k) (not_congr (hpath (k + 2))),
    hdepth k, and_congr (hdepth (k + 1)) ?_⟩
  exact forall_congr' fun j => forall_congr' fun _ => forall_congr' fun _ => not_congr (hdepth j)

theorem ratLoopData_transfer {K X Y I J : Type}
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module K Y]
    {n r : ℕ} {e : Chart ℚ X J} {f : Chart K Y J}
    {P : Loop ℚ X I} {Q : Loop K Y I} (h : Compatible e f P Q)
    (q : Fin n ≃ J) (s : Fin r ≃ I) (k : ℕ) :
    let D := RatLoopData.ofLoop (P.numbered (e.number q) s)
    ((D.toLoop K).Time k ↔ Q.Time k) ∧
    ((D.toLoop K).TimeGap k ↔ Q.TimeGap k) ∧
    ((D.toLoop K).Depth k ↔ Q.Depth k) ∧
    ((D.toLoop K).DepthGap k ↔ Q.DepthGap k) := by
  intro D
  have hcomp_num : Compatible (Chart.vector ℚ (Fin n)) (Chart.vector K (Fin n))
      (P.numbered (e.number q) s) (Q.numbered (f.number q) s) :=
    h.numbered q s
  have hcomp_cast : Compatible (Chart.vector ℚ (Fin n)) (Chart.vector K (Fin n))
      (P.numbered (e.number q) s) (D.toLoop K) := by
    rw [RatLoopData.ofLoop_toLoop]
    exact Compatible.cast K (P.numbered (e.number q) s)
  have hedges := compatible_edges_eq hcomp_cast hcomp_num
  have h1 := loop_depth_iff_of_edges_eq hedges k
  have h2 := numbered_all_iff Q (f.number q) s k
  exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1, h1.2.2.2.trans h2.2.2.2⟩

end LoopTransfer

/-! ## 2. Theorem 54: Signed Sum-of-Square-Roots Thresholds -/

section Theorem54

open SLC.RootThreshold

/-- Canonical serializer for a single `(a_i, sign_i)` term in `RootThreshold.Input`. -/
def encodeRootTerm (t : ℕ × Bool) : Word :=
  t.2 :: encodeNat t.1

/-- Total decoder for `encodeRootTerm`. -/
def decodeRootTerm : Word → Option (ℕ × Bool)
  | b :: rest => (decodeNat rest).map (·, b)
  | [] => none

@[simp] theorem decodeRootTerm_encodeRootTerm (t : ℕ × Bool) :
    decodeRootTerm (encodeRootTerm t) = some t := by
  cases t with
  | mk a b => simp [encodeRootTerm, decodeRootTerm]

theorem decodeRootTerm_eq_some_iff (w : Word) (t : ℕ × Bool) :
    decodeRootTerm w = some t ↔ w = encodeRootTerm t := by
  constructor
  · intro hw
    cases w with
    | nil => simp [decodeRootTerm] at hw
    | cons b rest =>
      simp only [decodeRootTerm, Option.map_eq_some_iff] at hw
      obtain ⟨a, ha, rfl⟩ := hw
      rw [(decodeNat_eq_some_iff rest a).mp ha]
      rfl
  · rintro rfl
    exact decodeRootTerm_encodeRootTerm t

/-- Canonical self-delimiting binary serializer for `(Σ m : ℕ, RootThreshold.Input m)`. -/
def encodeRootInput (X : Σ m : ℕ, RootThreshold.Input m) : Word :=
  encodeList encodeRootTerm (List.ofFn fun i : Fin X.1 => (X.2.a i, X.2.sign i))

/-- Total inverse decoder for `encodeRootInput`. -/
def decodeRootInput (w : Word) : Option (Σ m : ℕ, RootThreshold.Input m) :=
  match decodeList decodeRootTerm w with
  | some ts =>
    if hm : 1 ≤ ts.length then
      if hpos : ∀ i : Fin ts.length, 1 ≤ (ts[i.val]).1 then
        some ⟨ts.length, ⟨fun i => (ts[i.val]).1, fun i => (ts[i.val]).2, hpos, hm⟩⟩
      else none
    else none
  | none => none

private theorem rootInput_sigma_ext {m₁ m₂ : ℕ} (P₁ : RootThreshold.Input m₁)
    (P₂ : RootThreshold.Input m₂) (hm : m₁ = m₂)
    (ha : ∀ i : Fin m₁, P₁.a i = P₂.a ⟨i.val, hm ▸ i.isLt⟩)
    (hs : ∀ i : Fin m₁, P₁.sign i = P₂.sign ⟨i.val, hm ▸ i.isLt⟩) :
    (⟨m₁, P₁⟩ : Σ m : ℕ, RootThreshold.Input m) = ⟨m₂, P₂⟩ := by
  subst hm
  congr 1
  cases P₁; cases P₂
  simp only [Input.mk.injEq]
  exact ⟨funext ha, funext hs⟩

@[simp] theorem decodeRootInput_encodeRootInput {m : ℕ} (P : RootThreshold.Input m) :
    decodeRootInput (encodeRootInput ⟨m, P⟩) = some ⟨m, P⟩ := by
  unfold decodeRootInput encodeRootInput
  rw [decodeList_encodeList decodeRootTerm_encodeRootTerm]
  dsimp only
  have hm : 1 ≤ (List.ofFn fun i : Fin m => (P.a i, P.sign i)).length := by
    rw [List.length_ofFn]; exact P.many
  have hpos : ∀ i : Fin (List.ofFn fun i : Fin m => (P.a i, P.sign i)).length,
      1 ≤ ((List.ofFn fun i : Fin m => (P.a i, P.sign i))[i.val]).1 := by
    intro i
    simp only [List.getElem_ofFn]
    exact P.pos ⟨i.val, by simpa [List.length_ofFn] using i.isLt⟩
  rw [dif_pos hm, dif_pos hpos]
  congr 1
  exact rootInput_sigma_ext _ P List.length_ofFn
    (fun i => by simp) (fun i => by simp)

theorem decodeRootInput_eq_some_iff (w : Word) (X : Σ m : ℕ, RootThreshold.Input m) :
    decodeRootInput w = some X ↔ w = encodeRootInput X := by
  constructor
  · intro hw
    unfold decodeRootInput at hw
    cases hdl : decodeList decodeRootTerm w with
    | none => simp [hdl] at hw
    | some ts =>
      simp only [hdl] at hw
      split at hw
      · rename_i hm
        split at hw
        · rename_i hpos
          obtain rfl := Option.some.inj hw
          have hw_eq := (decodeList_eq_some_iff decodeRootTerm_eq_some_iff w ts).mp hdl
          have hts : (List.ofFn fun i : Fin ts.length => (ts[i.val].1, ts[i.val].2)) = ts := by
            apply List.ext_getElem
            · simp
            · intro i _ _; simp
          unfold encodeRootInput
          dsimp only
          rw [hts, hw_eq]
        · simp at hw
      · simp at hw
  · rintro rfl
    exact decodeRootInput_encodeRootInput X.2

theorem encodeRootInput_injective : Function.Injective encodeRootInput := by
  rintro ⟨m₁, P₁⟩ ⟨m₂, P₂⟩ h
  have hd := congrArg decodeRootInput h
  simpa using hd

/-- Converse bit-width bounds on `encodeRootInput`: `m ≤ w.length` and `∀ i, P.a i ≤ 2 ^ w.length`. -/
theorem encodeRootInput_converse_bounds {m : ℕ} (P : RootThreshold.Input m) :
    let w := encodeRootInput ⟨m, P⟩
    m ≤ w.length ∧ ∀ i : Fin m, P.a i ≤ 2 ^ w.length := by
  intro w
  have hm : 2 * m ≤ w.length := by
    have hl := length_le_encodeList encodeRootTerm
      (List.ofFn fun i : Fin m => (P.a i, P.sign i))
    simpa [w, encodeRootInput, List.length_ofFn] using hl
  refine ⟨by omega, fun i => ?_⟩
  have hmem : (P.a i, P.sign i) ∈ List.ofFn fun j : Fin m => (P.a j, P.sign j) := by
    rw [List.mem_ofFn]; exact ⟨i, rfl⟩
  have hle := mem_length_le_encodeList (enc := encodeRootTerm) hmem
  have hnat : (encodeNat (P.a i)).length ≤ w.length := by
    change (encodeRootTerm (P.a i, P.sign i)).length ≤ w.length at hle
    simp only [encodeRootTerm, List.length_cons] at hle
    omega
  exact (lt_two_pow_length_encodeNat (P.a i)).le.trans (Nat.pow_le_pow_right (by decide) hnat)

/-- Serialized language of strict negative signed square-root sums (`∑ ± √a_i < 0`). -/
def sqrtSumNegLang : Lang :=
  fun w => ∃ (m : ℕ) (P : RootThreshold.Input m),
    decodeRootInput w = some ⟨m, P⟩ ∧ P.total < 0

/-- Serialized language of nonpositive signed square-root sums (`∑ ± √a_i ≤ 0`). -/
def sqrtSumNonposLang : Lang :=
  fun w => ∃ (m : ℕ) (P : RootThreshold.Input m),
    decodeRootInput w = some ⟨m, P⟩ ∧ P.total ≤ 0

/-- Sign-flipped `RootThreshold.Input`, negating `P.total` while preserving `a` and `k`. -/
def rootFlip {m : ℕ} (P : RootThreshold.Input m) : RootThreshold.Input m where
  a := P.a
  sign := fun i => !(P.sign i)
  pos := P.pos
  many := P.many

theorem total_rootFlip {m : ℕ} (P : RootThreshold.Input m) :
    (rootFlip P).total = -P.total := by
  unfold Input.total Input.root rootFlip value
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : P.sign i <;> simp [h]

theorem k_rootFlip {m : ℕ} (P : RootThreshold.Input m) :
    (rootFlip P).k = P.k := rfl

private theorem length_encodeList_congr {α : Type} {enc : α → Word} :
    ∀ (l₁ l₂ : List α), l₁.length = l₂.length →
      (∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length),
        (enc (l₁[i]'h₁)).length = (enc (l₂[i]'h₂)).length) →
      (encodeList enc l₁).length = (encodeList enc l₂).length
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, hget => by
    simp only [encodeList_cons, length_pair, List.length_cons] at hl ⊢
    have h0 := hget 0 (by simp) (by simp)
    have hrest := length_encodeList_congr xs ys (by omega)
      fun i hi1 hi2 => hget (i + 1) (by simp; omega) (by simp; omega)
    simp only [List.getElem_cons_zero] at h0
    omega
  | [], _ :: _, hl, _ => by simp at hl
  | _ :: _, [], hl, _ => by simp at hl

theorem length_encodeRootInput_rootFlip {m : ℕ} (P : RootThreshold.Input m) :
    (encodeRootInput ⟨m, rootFlip P⟩).length = (encodeRootInput ⟨m, P⟩).length := by
  unfold encodeRootInput
  apply length_encodeList_congr
  · simp
  · intro i h₁ h₂
    simp only [List.getElem_ofFn, encodeRootTerm, rootFlip, List.length_cons]

/-- Compatibility between `P.runtime ℚ strict` and `P.runtime K strict`. -/
theorem rootThreshold_compatible {m : ℕ} (P : RootThreshold.Input m) (strict : Bool)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    SLC.AffineThreshold.Compatible (raw ℚ m) (raw K m)
      (P.runtime ℚ strict) (P.runtime K strict) := by
  let pt (x : State ℚ m) : State K m :=
    (fun i => (x.1 i : K),
     fun i => (((x.2.1 i).1 : K), ((x.2.1 i).2 : K)),
     fun i => (((x.2.2.1 i).1 : K), ((x.2.2.1 i).2 : K)),
     (x.2.2.2.1 : K), (x.2.2.2.2 : K))
  have hpoint_val : ∀ x : State ℚ m,
      SLC.AffineThreshold.Chart.point (raw ℚ m) (raw K m) x = pt x := by
    intro x
    apply (raw K m).injective
    funext j
    rw [SLC.AffineThreshold.Chart.point_coord]
    rcases j with (_ | _) | ⟨i, l⟩
    · rfl
    · rfl
    · fin_cases l <;> rfl
  have hscore : ∀ x : State ℚ m, P.score K (pt x) = (P.score ℚ x : K) := by
    intro x
    simp only [Input.score, LinearMap.coe_mk, AddHom.coe_mk, Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold value; cases P.sign i <;> simp [pt]
  have hpin : ∀ (i : Fin m) (l : Fin 4) (x : State ℚ m),
      pin i l (pt x) = ((pin i l x : ℚ) : K) := by
    intro i l x
    fin_cases l <;> simp [pin, cell, pt]
  have hgoal : ∀ (i : Fin m) (x : State ℚ m), P.goal K i (pt x) = (P.goal ℚ i x : K) := by
    intro i x
    simp only [Input.goal]
    cases P.sign i <;> simp [cell, pt]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r x
    rw [hpoint_val]
    rcases r with j | ⟨i, ⟨l, b⟩ | ⟨l, b⟩ | b⟩
    · fin_cases j
      · rfl
      · simp [Input.runtime, Input.rows, time, pt]
      · rfl
      · simp [Input.runtime, Input.rows, half, pt]
      · simp [Input.runtime, Input.rows, time, half, pt]
      · cases strict <;> simp [Input.runtime, Input.rows, time, half, hscore, pt]
    · cases b <;> fin_cases l <;> simp [Input.runtime, Input.rows, cell, pt]
    · cases b <;> simp [Input.runtime, Input.rows, time, hpin, pt]
    · cases b <;> simp [Input.runtime, Input.rows, time, hgoal, pt]
  · intro r
    rcases r with j | ⟨i, ⟨l, b⟩ | ⟨l, b⟩ | b⟩
    · fin_cases j <;> dsimp only [Input.runtime, Input.rhs]
      · exact Rat.cast_zero.symm
      · simp
      · exact Rat.cast_zero.symm
      · simp
      · exact Rat.cast_one.symm
      · cases strict <;> simp
    · cases b <;> simp [Input.runtime, Input.rhs]
    · cases b <;> fin_cases l <;> simp [Input.runtime, Input.rhs, RootThreshold.init]
    · simp [Input.runtime, Input.rhs]
  · intro x
    rw [hpoint_val, hpoint_val]
    dsimp only [Input.runtime, Input.linear, LinearMap.coe_mk, AddHom.coe_mk, pt]
    refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_)
      (Prod.ext ?_ rfl)))
    · ext <;> simp [Input.advance, pell]
    · ext <;> simp [Input.advance, pell]
    · simp
  · rw [hpoint_val]
    refine Prod.ext (funext fun _ => Rat.cast_zero.symm)
      (Prod.ext (funext fun _ => Prod.ext Rat.cast_zero.symm Rat.cast_zero.symm)
        (Prod.ext (funext fun _ => Prod.ext Rat.cast_zero.symm Rat.cast_zero.symm)
          (Prod.ext Rat.cast_zero.symm Rat.cast_one.symm)))

/-- Compiled rational affine loop data for `P.runtime ℚ strict`. -/
noncomputable def compileRootRuntime {m : ℕ} (P : RootThreshold.Input m) (strict : Bool) :
    RatLoopData (Fintype.card (Coord m)) (Fintype.card (Row m)) :=
  RatLoopData.ofLoop
    ((P.runtime ℚ strict).numbered
      (SLC.AffineThreshold.Chart.number (raw ℚ m) (Fintype.equivFin (Coord m)).symm)
      (Fintype.equivFin (Row m)).symm)

/-- Compiled rational affine loop data for `P.depth ℚ strict`. -/
noncomputable def compileRootDepth {m : ℕ} (P : RootThreshold.Input m) (strict : Bool) :
    RatLoopData (Fintype.card (Option (Coord m))) (Fintype.card (Option (Row m))) :=
  RatLoopData.ofLoop
    ((P.depth ℚ strict).numbered
      (SLC.AffineThreshold.Chart.number (SLC.AffineThreshold.Chart.extend (raw ℚ m))
        (Fintype.equivFin (Option (Coord m))).symm)
      (Fintype.equivFin (Option (Row m))).symm)

private theorem raw_unit_apply {m : ℕ} (j : Coord m) :
    (raw ℚ m).symm (Pi.single j 1) =
      ((fun i => if j = .inr (i, 0) then 1 else 0),
       (fun i => (if j = .inr (i, 1) then 1 else 0, if j = .inr (i, 2) then 1 else 0)),
       (fun i => (if j = .inr (i, 3) then 1 else 0, if j = .inr (i, 4) then 1 else 0)),
       (if j = .inl false then 1 else 0),
       (if j = .inl true then 1 else 0)) := by
  apply (raw ℚ m).injective
  funext c
  rw [LinearEquiv.apply_symm_apply]
  rcases c with (_ | _) | ⟨i, l⟩ <;> simp only [raw, LinearEquiv.coe_mk, coord, Pi.single_apply]
  · simp [half, eq_comm]
  · simp [time, eq_comm]
  · fin_cases l <;> simp [cell, eq_comm]

private theorem root_entry_pell_fits {a b d : ℕ} (ha : a ≤ 2 ^ d) (hb : b ≤ 2 ^ (d + 2))
    (hba : b + a ≤ 2 ^ (d + 3)) {x : ℚ}
    (hx : x = 0 ∨ x = 1 ∨ x = (b : ℚ) / (b + a : ℚ) ∨ x = (a : ℚ) / (b + a : ℚ) ∨
      x = 1 / (b + a : ℚ) ∨ x = 1 + (b : ℚ) / (b + a : ℚ) ∨ x = (2 : ℚ)⁻¹ ∨ x = 3 / 2)
    (hpos : 0 < b + a) :
    x.num.natAbs ≤ 2 ^ (d + 4) ∧ x.den ≤ 2 ^ (d + 3) := by
  have hd_ne : ((b + a : ℕ) : ℤ) ≠ 0 := by omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp; exact Nat.pow_pos (by decide)
  · simp; exact ⟨Nat.one_le_two_pow, Nat.one_le_two_pow⟩
  · have hp := rat_parts_le_of_eq_div hd_ne (by push_cast; rfl :
      (b : ℚ) / (b + a : ℚ) = ((b : ℤ) : ℚ) / (((b + a : ℕ) : ℤ) : ℚ))
    refine ⟨hp.1.trans (hb.trans (Nat.pow_le_pow_right (by decide) (by omega))), hp.2.trans hba⟩
  · have hp := rat_parts_le_of_eq_div hd_ne (by push_cast; rfl :
      (a : ℚ) / (b + a : ℚ) = ((a : ℤ) : ℚ) / (((b + a : ℕ) : ℤ) : ℚ))
    refine ⟨hp.1.trans (ha.trans (Nat.pow_le_pow_right (by decide) (by omega))), hp.2.trans hba⟩
  · have hp := rat_parts_le_of_eq_div hd_ne (by push_cast; rfl :
      (1 : ℚ) / (b + a : ℚ) = ((1 : ℤ) : ℚ) / (((b + a : ℕ) : ℤ) : ℚ))
    refine ⟨hp.1.trans (by simp; exact Nat.one_le_two_pow), hp.2.trans hba⟩
  · have heq : 1 + (b : ℚ) / (b + a : ℚ) =
        (((2 * b + a : ℕ) : ℤ) : ℚ) / (((b + a : ℕ) : ℤ) : ℚ) := by
      have hne : (b : ℚ) + (a : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
      push_cast
      field_simp [hne]
      ring
    have hp := rat_parts_le_of_eq_div hd_ne heq
    have h2ba : 2 * b + a ≤ 2 ^ (d + 4) := by
      rw [show d + 4 = (d + 2) + 2 by omega, pow_add]
      have hpow_da : 2 ^ d ≤ 2 ^ (d + 2) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact ⟨hp.1.trans (by simpa only [Int.natAbs_natCast] using h2ba),
      hp.2.trans (by simpa only [Int.natAbs_natCast] using hba)⟩
  · norm_num
    have h2 : 2 ≤ 2 ^ (d + 3) :=
      (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨Nat.one_le_two_pow, h2⟩
  · norm_num
    have h3 : 3 ≤ 2 ^ (d + 4) :=
      (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : 2 ≤ 2 ^ (d + 3) :=
      (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
    exact ⟨h3, h2⟩

private theorem rat_int_parts_le {q : ℚ} {z : ℤ} {B : ℕ} (hq : q = (z : ℚ))
    (hz : z.natAbs ≤ 2 ^ B) : q.num.natAbs ≤ 2 ^ B ∧ q.den ≤ 2 ^ B := by
  subst hq
  simp [hz, Nat.one_le_two_pow]

/-- Explicit `Polynomial ℕ` bit-size bound on `compileRootRuntime P strict` and
`compileRootDepth P strict` (plus binary horizon `P.k`) in `(encodeRootInput ⟨m, P⟩).length`. -/
noncomputable def rootCompiledSizePoly : Polynomial ℕ :=
  ratLoopSizePoly.comp (Polynomial.C 30 * Polynomial.X + Polynomial.C 33)

theorem rootThreshold_compiled_polyBounded {m : ℕ} (P : RootThreshold.Input m) (strict : Bool) :
    let w := encodeRootInput ⟨m, P⟩
    (encodeRatLoopInstance ⟨Fintype.card (Coord m), Fintype.card (Row m),
      compileRootRuntime P strict, P.k⟩).length ≤ rootCompiledSizePoly.eval w.length ∧
    (encodeRatLoopInstance ⟨Fintype.card (Option (Coord m)), Fintype.card (Option (Row m)),
      compileRootDepth P strict, P.k⟩).length ≤ rootCompiledSizePoly.eval w.length := by
  intro w
  obtain ⟨hm_le, ha_le⟩ := encodeRootInput_converse_bounds P
  set d := w.length
  have hB_le : P.b ≤ 2 ^ (d + 2) := P.size_b ha_le
  have hk_lt : P.k < 2 ^ (Input.clockBits m d + 1) :=
    (P.size_k ha_le).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have hclock_le : Input.clockBits m d + 1 ≤ 4 * d + 10 := by
    unfold Input.clockBits; omega
  have hcoeff_le : Input.coeffBits m d ≤ 6 * d + 13 := by
    unfold Input.coeffBits Input.clockBits; omega
  set B := 6 * d + 16
  have hcoeff_B : Input.coeffBits m d ≤ B := by omega
  have hB2_le : P.b ^ 2 ≤ 2 ^ B := by
    have h1 : P.b ^ 2 ≤ P.b ^ 2 * P.k := Nat.le_mul_of_pos_right _ P.k_pos
    exact (h1.trans (P.size_coefficient ha_le)).trans (Nat.pow_le_pow_right (by decide) hcoeff_B)
  have hd4_B : d + 4 ≤ B := by omega
  have hd3_B : d + 3 ≤ B := by omega
  have hdim_C : Fintype.card (Coord m) ≤ 20 * d + 7 := by
    rw [(Input.dimensions (m := m)).1]; omega
  have hdim_R : Fintype.card (Row m) ≤ 20 * d + 7 := by
    rw [(Input.dimensions (m := m)).2]; omega
  have hdim_OC : Fintype.card (Option (Coord m)) ≤ 20 * d + 7 := by
    simp only [Fintype.card_option, (Input.dimensions (m := m)).1]; omega
  have hdim_OR : Fintype.card (Option (Row m)) ≤ 20 * d + 7 := by
    simp only [Fintype.card_option, (Input.dimensions (m := m)).2]; omega
  have hba : ∀ i : Fin m, P.b + P.a i ≤ 2 ^ (d + 3) := P.size_denominator ha_le
  have hb_pos : ∀ i : Fin m, 0 < P.b + P.a i := fun i => Nat.add_pos_left P.b_pos _
  -- Entry bounds for runtime `P.runtime ℚ strict`
  have hF_run : ∀ (c₁ c₂ : Coord m),
      let q := raw ℚ m ((P.runtime ℚ strict).F ((raw ℚ m).symm (Pi.single c₂ 1))) c₁
      q.num.natAbs ≤ 2 ^ B ∧ q.den ≤ 2 ^ B := by
    intro c₁ c₂
    rw [raw_unit_apply]
    have h01 : ∀ (q : ℚ), (q = 0 ∨ q = 1) → q.num.natAbs ≤ 2 ^ B ∧ q.den ≤ 2 ^ B := by
      rintro q (rfl | rfl) <;> simp [Nat.one_le_two_pow]
    rcases c₁ with (_ | _) | ⟨i, l₁⟩
    · simp only [raw, Input.runtime, Input.linear, coord, half, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hc : c₂ = .inl false
      · simp only [hc, ↓reduceIte, mul_one]
        have hp := root_entry_pell_fits (ha_le ⟨0, P.many⟩) hB_le (hba ⟨0, P.many⟩)
          (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) (hb_pos ⟨0, P.many⟩)
        exact ⟨hp.1.trans (Nat.pow_le_pow_right (by decide) hd4_B),
          hp.2.trans (Nat.pow_le_pow_right (by decide) hd3_B)⟩
      · simp only [hc, ↓reduceIte, mul_zero]; exact h01 0 (Or.inl rfl)
    · apply h01
      simp only [raw, Input.runtime, Input.linear, coord, time, LinearEquiv.coe_mk,
        LinearMap.coe_mk, AddHom.coe_mk]
      by_cases hc : c₂ = .inl true <;> simp [hc]
    · fin_cases l₁ <;> dsimp only
      · apply h01
        simp only [raw, Input.runtime, Input.linear, coord, cell, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk]
        by_cases hc : c₂ = .inr (i, 0) <;> simp [hc]
      · simp only [raw, Input.runtime, Input.linear, coord, cell, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk]
        have hp := root_entry_pell_fits (ha_le i) hB_le (hba i)
          (x := ((P.b : ℚ) * (if c₂ = .inr (i, 1) then 1 else 0) +
            (P.a i : ℚ) * (if c₂ = .inr (i, 2) then 1 else 0)) / (P.b + P.a i : ℚ))
          (by by_cases h1 : c₂ = .inr (i, 1) <;> by_cases h2 : c₂ = .inr (i, 2)
              · subst h1; simp at h2
              · simp [h1]
              · simp [h2]
              · simp [h1, h2])
          (hb_pos i)
        exact ⟨hp.1.trans (Nat.pow_le_pow_right (by decide) hd4_B),
          hp.2.trans (Nat.pow_le_pow_right (by decide) hd3_B)⟩
      · simp only [raw, Input.runtime, Input.linear, coord, cell, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk]
        have hp := root_entry_pell_fits (ha_le i) hB_le (hba i)
          (x := ((if c₂ = .inr (i, 1) then (1 : ℚ) else 0) +
            (P.b : ℚ) * (if c₂ = .inr (i, 2) then 1 else 0)) / (P.b + P.a i : ℚ))
          (by by_cases h1 : c₂ = .inr (i, 1) <;> by_cases h2 : c₂ = .inr (i, 2)
              · subst h1; simp at h2
              · simp [h1]
              · simp [h2]
              · simp [h1, h2])
          (hb_pos i)
        exact ⟨hp.1.trans (Nat.pow_le_pow_right (by decide) hd4_B),
          hp.2.trans (Nat.pow_le_pow_right (by decide) hd3_B)⟩
      · simp only [raw, Input.runtime, Input.linear, coord, cell, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk]
        have hp := root_entry_pell_fits (ha_le i) hB_le (hba i)
          (x := ((P.b : ℚ) * (if c₂ = .inr (i, 3) then 1 else 0) +
            (P.a i : ℚ) * (if c₂ = .inr (i, 4) then 1 else 0)) / (P.b + P.a i : ℚ))
          (by by_cases h1 : c₂ = .inr (i, 3) <;> by_cases h2 : c₂ = .inr (i, 4)
              · subst h1; simp at h2
              · simp [h1]
              · simp [h2]
              · simp [h1, h2])
          (hb_pos i)
        exact ⟨hp.1.trans (Nat.pow_le_pow_right (by decide) hd4_B),
          hp.2.trans (Nat.pow_le_pow_right (by decide) hd3_B)⟩
      · simp only [raw, Input.runtime, Input.linear, coord, cell, LinearEquiv.coe_mk,
          LinearMap.coe_mk, AddHom.coe_mk]
        have hp := root_entry_pell_fits (ha_le i) hB_le (hba i)
          (x := ((if c₂ = .inr (i, 3) then (1 : ℚ) else 0) +
            (P.b : ℚ) * (if c₂ = .inr (i, 4) then 1 else 0)) / (P.b + P.a i : ℚ))
          (by by_cases h1 : c₂ = .inr (i, 3) <;> by_cases h2 : c₂ = .inr (i, 4)
              · subst h1; simp at h2
              · simp [h1]
              · simp [h2]
              · simp [h1, h2])
          (hb_pos i)
        exact ⟨hp.1.trans (Nat.pow_le_pow_right (by decide) hd4_B),
          hp.2.trans (Nat.pow_le_pow_right (by decide) hd3_B)⟩
  have hu_run : ∀ (c : Coord m),
      let q := raw ℚ m (P.runtime ℚ strict).u c
      q.num.natAbs ≤ 2 ^ B ∧ q.den ≤ 2 ^ B := by
    intro c
    rcases c with (_ | _) | ⟨i, l⟩ <;> simp [Input.runtime, raw, coord, half, time, cell,
      Nat.one_le_two_pow]
    fin_cases l <;> simp [Nat.one_le_two_pow]
  have hG_run : ∀ (r : Row m) (c : Coord m),
      let q := (P.runtime ℚ strict).G r ((raw ℚ m).symm (Pi.single c 1))
      q.num.natAbs ≤ 2 ^ B ∧ q.den ≤ 2 ^ B := by
    intro r c
    rw [raw_unit_apply]
    have hint_le : ∀ (z : ℤ), z.natAbs ≤ 2 ^ B →
        (z : ℚ).num.natAbs ≤ 2 ^ B ∧ (z : ℚ).den ≤ 2 ^ B := fun z hz =>
      rat_int_parts_le rfl hz
    have h01 : ∀ (q : ℚ), (q = 0 ∨ q = 1 ∨ q = -1) → q.num.natAbs ≤ 2 ^ B ∧ q.den ≤ 2 ^ B := by
      rintro q (rfl | rfl | rfl) <;> simp [Nat.one_le_two_pow]
    have hb_B : P.b ≤ 2 ^ B := hB_le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have ha_B : ∀ i, P.a i ≤ 2 ^ B := fun i =>
      (ha_le i).trans (Nat.pow_le_pow_right (by decide) (by omega))
    rcases r with j | ⟨i, ⟨l, b⟩ | ⟨l, b⟩ | b⟩
    · fin_cases j <;> dsimp only
      · apply h01; simp [Input.runtime, Input.rows, time]
        by_cases hc : c = .inl true <;> simp [hc]
      · apply h01; simp [Input.runtime, Input.rows, time]
        by_cases hc : c = .inl true <;> simp [hc]
      · apply h01; simp [Input.runtime, Input.rows, half]
        by_cases hc : c = .inl false <;> simp [hc]
      · apply h01; simp [Input.runtime, Input.rows, half]
        by_cases hc : c = .inl false <;> simp [hc]
      · apply h01
        simp only [Input.runtime, Input.rows, time, half]
        by_cases h1 : c = .inl true <;> by_cases h2 : c = .inl false <;> simp [h1, h2]
      · have hscore_unit : ∀ (i₀ : Fin m) (l₀ : Fin 5),
            P.score ℚ ((fun i => if (Sum.inr (i₀, l₀) : Coord m) = Sum.inr (i, (0 : Fin 5)) then (1 : ℚ) else 0),
              (fun i => (if (Sum.inr (i₀, l₀) : Coord m) = Sum.inr (i, 1) then 1 else 0,
                         if (Sum.inr (i₀, l₀) : Coord m) = Sum.inr (i, 2) then 1 else 0)),
              (fun i => (if (Sum.inr (i₀, l₀) : Coord m) = Sum.inr (i, 3) then 1 else 0,
                         if (Sum.inr (i₀, l₀) : Coord m) = Sum.inr (i, 4) then 1 else 0)),
              (if (Sum.inr (i₀, l₀) : Coord m) = Sum.inl false then 1 else 0),
              (if (Sum.inr (i₀, l₀) : Coord m) = Sum.inl true then 1 else 0)) =
              if l₀ = 0 then value (P.sign i₀) 1 else 0 := by
          intro i₀ l₀
          simp only [Input.score, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases hl : l₀ = 0
          · subst hl
            rw [if_pos rfl, Finset.sum_eq_single i₀]
            · simp
            · intro i _ hi
              have hne : (Sum.inr (i₀, (0 : Fin 5)) : Coord m) ≠ Sum.inr (i, 0) := fun he =>
                hi (by cases he; rfl)
              simp [hne, value]
            · intro h; exact absurd (Finset.mem_univ i₀) h
          · rw [if_neg hl]
            refine Finset.sum_eq_zero fun i _ => ?_
            have hne : (Sum.inr (i₀, l₀) : Coord m) ≠ Sum.inr (i, 0) := fun he =>
              hl (by cases he; rfl)
            simp [hne, value]
        have hG5 : ∀ (b : Bool) (h : 5 < 6) (z : State ℚ m),
            (P.runtime ℚ b).G (.inl ⟨5, h⟩) z =
              if b then P.score ℚ z - half z - time z else -P.score ℚ z := by
          intro b h z; cases b <;> rfl
        cases strict
        · apply h01
          rw [hG5]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rcases c with (_ | _) | ⟨i₀, l₀⟩
          · simp [Input.score, value]
          · simp [Input.score, value]
          · rw [hscore_unit]
            split
            · cases P.sign i₀ <;> simp [value]
            · simp
        · apply h01
          rw [hG5]
          simp only [↓reduceIte]
          rcases c with (_ | _) | ⟨i₀, l₀⟩
          · simp [Input.score, half, time, value]
          · simp [Input.score, half, time, value]
          · rw [hscore_unit]
            have hht : half
                ((fun i => if (Sum.inr (i₀, l₀) : Coord m) = Sum.inr (i, 0) then (1 : ℚ) else 0),
                 (fun i => (if (Sum.inr (i₀, l₀) : Coord m) = Sum.inr (i, 1) then 1 else 0,
                            if (Sum.inr (i₀, l₀) : Coord m) = Sum.inr (i, 2) then 1 else 0)),
                 (fun i => (if (Sum.inr (i₀, l₀) : Coord m) = Sum.inr (i, 3) then 1 else 0,
                            if (Sum.inr (i₀, l₀) : Coord m) = Sum.inr (i, 4) then 1 else 0)),
                 (if (Sum.inr (i₀, l₀) : Coord m) = Sum.inl false then 1 else 0),
                 (if (Sum.inr (i₀, l₀) : Coord m) = Sum.inl true then 1 else 0)) = 0 ∧
                time
                ((fun i => if (Sum.inr (i₀, l₀) : Coord m) = Sum.inr (i, 0) then (1 : ℚ) else 0),
                 (fun i => (if (Sum.inr (i₀, l₀) : Coord m) = Sum.inr (i, 1) then 1 else 0,
                            if (Sum.inr (i₀, l₀) : Coord m) = Sum.inr (i, 2) then 1 else 0)),
                 (fun i => (if (Sum.inr (i₀, l₀) : Coord m) = Sum.inr (i, 3) then 1 else 0,
                            if (Sum.inr (i₀, l₀) : Coord m) = Sum.inr (i, 4) then 1 else 0)),
                 (if (Sum.inr (i₀, l₀) : Coord m) = Sum.inl false then 1 else 0),
                 (if (Sum.inr (i₀, l₀) : Coord m) = Sum.inl true then 1 else 0)) = 0 := by
              simp [half, time]
            rw [hht.1, hht.2, sub_zero, sub_zero]
            split
            · cases P.sign i₀ <;> simp [value]
            · simp
    · cases b <;> apply h01
      · simp only [Input.runtime, Input.rows, cell]
        fin_cases l
        · by_cases hc : c = .inr (i, 0) <;> simp [hc]
        · by_cases hc : c = .inr (i, 1) <;> simp [hc]
        · by_cases hc : c = .inr (i, 2) <;> simp [hc]
        · by_cases hc : c = .inr (i, 3) <;> simp [hc]
        · by_cases hc : c = .inr (i, 4) <;> simp [hc]
      · simp only [Input.runtime, Input.rows, LinearMap.neg_apply, cell]
        fin_cases l
        · by_cases hc : c = .inr (i, 0) <;> simp [hc]
        · by_cases hc : c = .inr (i, 1) <;> simp [hc]
        · by_cases hc : c = .inr (i, 2) <;> simp [hc]
        · by_cases hc : c = .inr (i, 3) <;> simp [hc]
        · by_cases hc : c = .inr (i, 4) <;> simp [hc]
    · cases b
      · fin_cases l <;> dsimp only <;>
          simp only [Input.runtime, Input.rows, pin, time, cell,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            LinearMap.add_apply, LinearMap.smul_apply,
            smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
        · by_cases h1 : c = .inl true <;> by_cases h2 : c = .inr (i, 1)
          · subst h1; simp at h2
          · simpa [h1, h2] using hint_le (P.b : ℤ) (by simpa using hb_B)
          · exact h01 _ (Or.inr (Or.inl (by simp [h2])))
          · exact h01 _ (Or.inl (by simp [h1, h2]))
        · by_cases h1 : c = .inl true <;> by_cases h2 : c = .inr (i, 2)
          · subst h1; simp at h2
          · simpa [h1, h2] using hint_le (P.b : ℤ) (by simpa using hb_B)
          · exact h01 _ (Or.inr (Or.inl (by simp [h2])))
          · exact h01 _ (Or.inl (by simp [h1, h2]))
        · by_cases h1 : c = .inl true <;> by_cases h2 : c = .inr (i, 3)
          · subst h1; simp at h2
          · simpa [h1, h2] using hint_le (P.b : ℤ) (by simpa using hb_B)
          · exact h01 _ (Or.inr (Or.inl (by simp [h2])))
          · exact h01 _ (Or.inl (by simp [h1, h2]))
        · by_cases h1 : c = .inl true <;>
            by_cases h2 : c = .inr (i, 4) <;>
            by_cases h3 : c = .inr (i, 0)
          · subst h1; simp at h2
          · subst h1; simp at h2
          · subst h1; simp at h3
          · simpa [h1, h2, h3] using hint_le (P.b : ℤ) (by simpa using hb_B)
          · subst h2; simp at h3
          · exact h01 _ (Or.inr (Or.inl (by simp [h2])))
          · exact h01 _ (Or.inr (Or.inr (by simp [h3])))
          · exact h01 _ (Or.inl (by simp [h1, h2, h3]))
      · fin_cases l <;> dsimp only <;>
          simp only [Input.runtime, Input.rows, pin, time, cell,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
            LinearMap.coe_mk, AddHom.coe_mk]
        · by_cases h1 : c = .inl true <;> by_cases h2 : c = .inr (i, 1)
          · subst h1; simp at h2
          · simpa [h1, h2] using hint_le (P.b : ℤ) (by simpa using hb_B)
          · exact h01 _ (Or.inr (Or.inr (by simp [h2])))
          · exact h01 _ (Or.inl (by simp [h1, h2]))
        · by_cases h1 : c = .inl true <;> by_cases h2 : c = .inr (i, 2)
          · subst h1; simp at h2
          · simpa [h1, h2] using hint_le (P.b : ℤ) (by simpa using hb_B)
          · exact h01 _ (Or.inr (Or.inr (by simp [h2])))
          · exact h01 _ (Or.inl (by simp [h1, h2]))
        · by_cases h1 : c = .inl true <;> by_cases h2 : c = .inr (i, 3)
          · subst h1; simp at h2
          · simpa [h1, h2] using hint_le (P.b : ℤ) (by simpa using hb_B)
          · exact h01 _ (Or.inr (Or.inr (by simp [h2])))
          · exact h01 _ (Or.inl (by simp [h1, h2]))
        · by_cases h1 : c = .inl true <;>
            by_cases h2 : c = .inr (i, 4) <;>
            by_cases h3 : c = .inr (i, 0)
          · subst h1; simp at h2
          · subst h1; simp at h2
          · subst h1; simp at h3
          · simpa [h1, h2, h3] using hint_le (P.b : ℤ) (by simpa using hb_B)
          · subst h2; simp at h3
          · exact h01 _ (Or.inr (Or.inr (by simp [h2])))
          · exact h01 _ (Or.inr (Or.inl (by simp [h3])))
          · exact h01 _ (Or.inl (by simp [h1, h2, h3]))
    · cases b <;>
        simp only [Input.runtime, Input.rows, Input.goal, time, cell,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
          LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.coe_mk, AddHom.coe_mk]
      · by_cases hlt : c = .inl true
        · subst hlt
          have hB2_int : (-(P.b ^ 2 : ℤ)).natAbs ≤ 2 ^ B := by
            rw [Int.natAbs_neg, ← Nat.cast_pow, Int.natAbs_natCast]
            exact hB2_le
          cases hsg : P.sign i <;>
            simpa [hsg] using hint_le (-(P.b ^ 2 : ℤ)) hB2_int
        · cases hsg : P.sign i
          · by_cases h3 : c = .inr (i, 3) <;> by_cases h2 : c = .inr (i, 2)
            · subst h3; simp at h2
            · exact h01 _ (Or.inr (Or.inl (by simp [h3])))
            · simpa [hlt, h3, h2] using hint_le (-(P.a i : ℤ)) (by simpa using ha_B i)
            · exact h01 _ (Or.inl (by simp [hlt, h3, h2]))
          · by_cases h4 : c = .inr (i, 4) <;> by_cases h1 : c = .inr (i, 1)
            · subst h4; simp at h1
            · exact h01 _ (Or.inr (Or.inl (by simp [h4])))
            · exact h01 _ (Or.inr (Or.inr (by simp [h1])))
            · exact h01 _ (Or.inl (by simp [hlt, h4, h1]))
      · by_cases hlt : c = .inl true
        · subst hlt
          have hB2_int : (-(P.b ^ 2 : ℤ)).natAbs ≤ 2 ^ B := by
            rw [Int.natAbs_neg, ← Nat.cast_pow, Int.natAbs_natCast]
            exact hB2_le
          cases hsg : P.sign i <;>
            simpa [hsg] using hint_le (-(P.b ^ 2 : ℤ)) hB2_int
        · cases hsg : P.sign i
          · by_cases h3 : c = .inr (i, 3) <;> by_cases h2 : c = .inr (i, 2)
            · subst h3; simp at h2
            · exact h01 _ (Or.inr (Or.inr (by simp [h3])))
            · simpa [hlt, h3, h2] using hint_le (P.a i : ℤ) (by simpa using ha_B i)
            · exact h01 _ (Or.inl (by simp [hlt, h3, h2]))
          · by_cases h4 : c = .inr (i, 4) <;> by_cases h1 : c = .inr (i, 1)
            · subst h4; simp at h1
            · exact h01 _ (Or.inr (Or.inr (by simp [h4])))
            · exact h01 _ (Or.inr (Or.inl (by simp [h1])))
            · exact h01 _ (Or.inl (by simp [hlt, h4, h1]))
  have hb_run : ∀ (r : Row m),
      let q := (P.runtime ℚ strict).b r
      q.num.natAbs ≤ 2 ^ B ∧ q.den ≤ 2 ^ B := by
    intro r
    have hspec := P.size_rhs ha_le strict r
    have hr_int : ∃ z : ℤ, (P.runtime ℚ strict).b r = (z : ℚ) := by
      rcases r with j | ⟨i, ⟨l, b⟩ | ⟨l, b⟩ | b⟩
      · fin_cases j
        · exact ⟨0, rfl⟩
        · exact ⟨-(P.k : ℤ), by simp [Input.runtime, Input.rhs]⟩
        · exact ⟨0, rfl⟩
        · exact ⟨-1, by simp [Input.runtime, Input.rhs]⟩
        · exact ⟨1, by simp [Input.runtime, Input.rhs]⟩
        · cases strict
          · exact ⟨0, rfl⟩
          · exact ⟨-(P.k : ℤ), by simp [Input.runtime, Input.rhs]⟩
      · cases b <;> [exact ⟨0, rfl⟩; exact ⟨-(P.b : ℤ), by simp [Input.runtime, Input.rhs]⟩]
      · cases b <;> fin_cases l <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨0, rfl⟩; exact ⟨0, rfl⟩;
          exact ⟨0, by simp [Input.runtime, Input.rhs, RootThreshold.init]⟩;
          exact ⟨-1, by simp [Input.runtime, Input.rhs, RootThreshold.init]⟩;
          exact ⟨0, by simp [Input.runtime, Input.rhs, RootThreshold.init]⟩;
          exact ⟨0, by simp [Input.runtime, Input.rhs, RootThreshold.init]⟩]
      · exact ⟨-((P.b : ℤ)^2 * P.k), by push_cast; rfl⟩
    obtain ⟨z, hz⟩ := hr_int
    have hz_abs : z.natAbs ≤ 2 ^ B := by
      have hz' : |(z : ℚ)| ≤ 2 ^ Input.coeffBits m d := by rw [← hz]; exact hspec
      have hz_nat : (z.natAbs : ℚ) ≤ ((2 ^ Input.coeffBits m d : ℕ) : ℚ) := by
        simpa [← Int.cast_abs, ← Nat.cast_natAbs] using hz'
      exact (Nat.cast_le.mp hz_nat).trans (Nat.pow_le_pow_right (by decide) hcoeff_B)
    exact rat_int_parts_le hz hz_abs
  -- Bound for runtime
  have hrun_len := length_encodeRatLoopInstance_le (compileRootRuntime P strict)
    hdim_C hdim_R hk_lt
    (fun i j => by
      simp only [compileRootRuntime, RatLoopData.ofLoop, SLC.AffineThreshold.Loop.numbered,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap, Matrix.of_apply]
      rw [chart_number_symm_single]
      exact hF_run ((Fintype.equivFin (Coord m)).symm i) ((Fintype.equivFin (Coord m)).symm j))
    (fun i => by
      dsimp only [compileRootRuntime, RatLoopData.ofLoop, SLC.AffineThreshold.Loop.numbered]
      exact hu_run ((Fintype.equivFin (Coord m)).symm i))
    (fun i j => by
      simp only [compileRootRuntime, RatLoopData.ofLoop, SLC.AffineThreshold.Loop.numbered,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap, Matrix.of_apply]
      rw [chart_number_symm_single]
      exact hG_run ((Fintype.equivFin (Row m)).symm i) ((Fintype.equivFin (Coord m)).symm j))
    (fun i => by
      dsimp only [compileRootRuntime, RatLoopData.ofLoop, SLC.AffineThreshold.Loop.numbered]
      exact hb_run ((Fintype.equivFin (Row m)).symm i))
  -- Entry bounds for depth `P.depth ℚ strict = (P.runtime ℚ strict).lift`
  have hF_dep : ∀ (c₁ c₂ : Option (Coord m)),
      let q := (SLC.AffineThreshold.Chart.extend (raw ℚ m))
        ((P.depth ℚ strict).F ((SLC.AffineThreshold.Chart.extend (raw ℚ m)).symm (Pi.single c₂ 1))) c₁
      q.num.natAbs ≤ 2 ^ B ∧ q.den ≤ 2 ^ B := by
    intro c₁ c₂
    have hext : (SLC.AffineThreshold.Chart.extend (raw ℚ m)).symm (Pi.single c₂ 1) =
        match c₂ with
        | none => (0, 1)
        | some j => ((raw ℚ m).symm (Pi.single j 1), 0) := by
      cases c₂ with
      | none =>
        apply (SLC.AffineThreshold.Chart.extend (raw ℚ m)).injective
        funext i; cases i <;> simp [SLC.AffineThreshold.Chart.extend]
      | some j =>
        apply (SLC.AffineThreshold.Chart.extend (raw ℚ m)).injective
        funext i; cases i with
        | none => simp [SLC.AffineThreshold.Chart.extend]
        | some l => simp [SLC.AffineThreshold.Chart.extend, Pi.single_apply]
    rcases c₁ with _ | c₁
    · rcases c₂ with _ | c₂
      · rw [hext]
        simp only [Input.depth, SLC.AffineThreshold.Loop.lift, SLC.AffineThreshold.Chart.extend,
          LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
        norm_num
        have h2 : 2 ≤ 2 ^ B :=
          (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
        exact ⟨h2, Nat.one_le_two_pow⟩
      · rw [hext]
        simp [Input.depth, SLC.AffineThreshold.Loop.lift, SLC.AffineThreshold.Chart.extend,
          Nat.one_le_two_pow]
    · rcases c₂ with _ | c₂
      · rw [hext]
        simp only [Input.depth, SLC.AffineThreshold.Loop.lift, SLC.AffineThreshold.Chart.extend,
          SLC.AffineThreshold.Loop.homogeneous, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, map_zero, zero_add, one_smul, Prod.fst_add]
        exact hu_run c₁
      · rw [hext]
        simp only [Input.depth, SLC.AffineThreshold.Loop.lift, SLC.AffineThreshold.Chart.extend,
          SLC.AffineThreshold.Loop.homogeneous, LinearEquiv.coe_mk, LinearMap.coe_mk,
          AddHom.coe_mk, zero_smul, add_zero, map_add, Pi.add_apply,
          LinearEquiv.apply_symm_apply]
        by_cases heq : c₁ = c₂
        · subst heq
          rw [Pi.single_eq_same, raw_unit_apply]
          rcases c₁ with (_ | _) | ⟨i, l⟩
          · simp only [Input.runtime, Input.linear, raw, coord, half, LinearEquiv.coe_mk,
              LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, mul_one]
            have hp := root_entry_pell_fits (ha_le ⟨0, P.many⟩) hB_le (hba ⟨0, P.many⟩)
              (x := 3 / 2) (by right; right; right; right; right; right; right; rfl)
              (hb_pos ⟨0, P.many⟩)
            rw [show (1 + (2 : ℚ)⁻¹ : ℚ) = 3 / 2 by norm_num]
            exact ⟨hp.1.trans (Nat.pow_le_pow_right (by decide) hd4_B),
              hp.2.trans (Nat.pow_le_pow_right (by decide) hd3_B)⟩
          · simp only [Input.runtime, Input.linear, raw, coord, time, LinearEquiv.coe_mk,
              LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]
            norm_num
            have h2 : 2 ≤ 2 ^ B :=
              (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
            exact ⟨h2, Nat.one_le_two_pow⟩
          · fin_cases l <;> dsimp only
            · simp only [Input.runtime, Input.linear, raw, coord, cell,
                LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
              norm_num
              have h2 : 2 ≤ 2 ^ B :=
                (by decide : 2 ≤ 2 ^ 1).trans (Nat.pow_le_pow_right (by decide) (by omega))
              exact ⟨h2, Nat.one_le_two_pow⟩
            all_goals
              have hp1 := root_entry_pell_fits (ha_le i) hB_le (hba i)
                (x := 1 + (P.b : ℚ) / (P.b + P.a i : ℚ))
                (by right; right; right; right; right; left; rfl)
                (hb_pos i)
              have hp2 := root_entry_pell_fits (ha_le i) hB_le (hba i)
                (x := (P.b : ℚ) / (P.b + P.a i : ℚ))
                (by right; right; left; rfl)
                (hb_pos i)
              simp [Input.runtime, Input.linear, Input.advance, pell, raw, coord, cell]
              exact ⟨hp1.1.trans (Nat.pow_le_pow_right (by decide) hd4_B),
                hp2.2.trans (Nat.pow_le_pow_right (by decide) hd3_B)⟩
        · rw [Pi.single_eq_of_ne heq, zero_add]
          exact hF_run c₁ c₂
  have hu_dep : ∀ (c : Option (Coord m)),
      let q := (SLC.AffineThreshold.Chart.extend (raw ℚ m)) (P.depth ℚ strict).u c
      q.num.natAbs ≤ 2 ^ B ∧ q.den ≤ 2 ^ B := by
    intro c
    cases c <;> simp [Input.depth, SLC.AffineThreshold.Loop.lift, SLC.AffineThreshold.Chart.extend,
      Nat.one_le_two_pow]
  have hG_dep : ∀ (r : Option (Row m)) (c : Option (Coord m)),
      let q := (P.depth ℚ strict).G r
        ((SLC.AffineThreshold.Chart.extend (raw ℚ m)).symm (Pi.single c 1))
      q.num.natAbs ≤ 2 ^ B ∧ q.den ≤ 2 ^ B := by
    intro r c
    have hext : (SLC.AffineThreshold.Chart.extend (raw ℚ m)).symm (Pi.single c 1) =
        match c with
        | none => (0, 1)
        | some j => ((raw ℚ m).symm (Pi.single j 1), 0) := by
      cases c with
      | none =>
        apply (SLC.AffineThreshold.Chart.extend (raw ℚ m)).injective
        funext i; cases i <;> simp [SLC.AffineThreshold.Chart.extend]
      | some j =>
        apply (SLC.AffineThreshold.Chart.extend (raw ℚ m)).injective
        funext i; cases i with
        | none => simp [SLC.AffineThreshold.Chart.extend]
        | some l => simp [SLC.AffineThreshold.Chart.extend, Pi.single_apply]
    rcases r with _ | r <;> rcases c with _ | c
    · simp [hext, Input.depth, SLC.AffineThreshold.Loop.lift,
        SLC.AffineThreshold.Loop.sndL, Nat.one_le_two_pow]
    · simp [hext, Input.depth, SLC.AffineThreshold.Loop.lift,
        SLC.AffineThreshold.Loop.sndL, Nat.one_le_two_pow]
    · simp only [hext, Input.depth, SLC.AffineThreshold.Loop.lift,
        SLC.AffineThreshold.Loop.homogenizedGuard, LinearMap.sub_apply, LinearMap.comp_apply,
        SLC.AffineThreshold.Loop.fstL, SLC.AffineThreshold.Loop.sndL, LinearMap.smul_apply,
        smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, map_zero, mul_one, zero_sub]
      have hb := hb_run r
      simpa using hb
    · simp only [hext, Input.depth, SLC.AffineThreshold.Loop.lift,
        SLC.AffineThreshold.Loop.homogenizedGuard, LinearMap.sub_apply, LinearMap.comp_apply,
        SLC.AffineThreshold.Loop.fstL, SLC.AffineThreshold.Loop.sndL, LinearMap.smul_apply,
        smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, mul_zero, sub_zero]
      exact hG_run r c
  have hb_dep : ∀ (r : Option (Row m)),
      let q := (P.depth ℚ strict).b r
      q.num.natAbs ≤ 2 ^ B ∧ q.den ≤ 2 ^ B := by
    intro r
    cases r <;> simp [Input.depth, SLC.AffineThreshold.Loop.lift, Nat.one_le_two_pow]
  have hdep_len := length_encodeRatLoopInstance_le (compileRootDepth P strict)
    hdim_OC hdim_OR hk_lt
    (fun i j => by
      simp only [compileRootDepth, RatLoopData.ofLoop, SLC.AffineThreshold.Loop.numbered,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap, Matrix.of_apply]
      rw [chart_number_symm_single]
      exact hF_dep ((Fintype.equivFin (Option (Coord m))).symm i)
        ((Fintype.equivFin (Option (Coord m))).symm j))
    (fun i => by
      dsimp only [compileRootDepth, RatLoopData.ofLoop, SLC.AffineThreshold.Loop.numbered]
      exact hu_dep ((Fintype.equivFin (Option (Coord m))).symm i))
    (fun i j => by
      simp only [compileRootDepth, RatLoopData.ofLoop, SLC.AffineThreshold.Loop.numbered,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap, Matrix.of_apply]
      rw [chart_number_symm_single]
      exact hG_dep ((Fintype.equivFin (Option (Row m))).symm i)
        ((Fintype.equivFin (Option (Coord m))).symm j))
    (fun i => by
      dsimp only [compileRootDepth, RatLoopData.ofLoop, SLC.AffineThreshold.Loop.numbered]
      exact hb_dep ((Fintype.equivFin (Option (Row m))).symm i))
  have hcomp_eval : (20 * d + 7) + B + (Input.clockBits m d + 1) ≤
      (Polynomial.C 30 * Polynomial.X + Polynomial.C 33).eval d := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  refine ⟨hrun_len.trans ?_, hdep_len.trans ?_⟩
  all_goals
    rw [rootCompiledSizePoly, Polynomial.eval_comp]
    exact monotone_eval_nat ratLoopSizePoly hcomp_eval

/-- Dummy unsatisfiable `RootThreshold.Input 1` (`√2 > 0`) for malformed words. -/
def dummyRootInput : RootThreshold.Input 1 where
  a := ![2]
  sign := ![true]
  pos := fun i => by fin_cases i; decide
  many := le_rfl

theorem dummyRootInput_total_pos : 0 < dummyRootInput.total := by
  have h : dummyRootInput.total = Real.sqrt 2 := by
    simp [dummyRootInput, Input.total, Input.root, value]
  rw [h]
  positivity

/-- **Theorem 54 (`PolyReducible` Reductions)**:
Both `sqrtSumNegLang` (`< 0`) and `sqrtSumNonposLang` (`≤ 0`) reduce in polynomial time
to the `{P.k, P.k + 1}` deterministic affine runtime and depth threshold problems over `ℚ` and `ℝ`. -/
theorem theorem54_polyReducible (M : CostModel)
    -- Nonpositive (`≤ 0`) runtime & depth compilers
    (g_nonpos_run g_nonpos_dep : Word → Word)
    (p_nr p_nd : M.Program) (t_nr t_nd : ℕ → ℕ)
    (ht_nr : PolyTime t_nr) (ht_nd : PolyTime t_nd)
    (hc_nr : Computes M p_nr g_nonpos_run t_nr)
    (hc_nd : Computes M p_nd g_nonpos_dep t_nd)
    (hg_nr_valid : ∀ (m : ℕ) (P : RootThreshold.Input m),
      g_nonpos_run (encodeRootInput ⟨m, P⟩) =
        encodeRatLoopInstance ⟨Fintype.card (Coord m), Fintype.card (Row m),
          compileRootRuntime P true, P.k⟩)
    (hg_nr_bad : ∀ x : Word, decodeRootInput x = none →
      g_nonpos_run x = encodeRatLoopInstance ⟨Fintype.card (Coord 1), Fintype.card (Row 1),
        compileRootRuntime dummyRootInput true, dummyRootInput.k⟩)
    (hg_nd_valid : ∀ (m : ℕ) (P : RootThreshold.Input m),
      g_nonpos_dep (encodeRootInput ⟨m, P⟩) =
        encodeRatLoopInstance ⟨Fintype.card (Option (Coord m)), Fintype.card (Option (Row m)),
          compileRootDepth P true, P.k⟩)
    (hg_nd_bad : ∀ x : Word, decodeRootInput x = none →
      g_nonpos_dep x = encodeRatLoopInstance ⟨Fintype.card (Option (Coord 1)),
        Fintype.card (Option (Row 1)), compileRootDepth dummyRootInput true, dummyRootInput.k⟩)
    -- Strict negative (`< 0`) runtime & depth compilers
    (g_neg_run g_neg_dep : Word → Word)
    (p_sr p_sd : M.Program) (t_sr t_sd : ℕ → ℕ)
    (ht_sr : PolyTime t_sr) (ht_sd : PolyTime t_sd)
    (hc_sr : Computes M p_sr g_neg_run t_sr)
    (hc_sd : Computes M p_sd g_neg_dep t_sd)
    (hg_sr_valid : ∀ (m : ℕ) (P : RootThreshold.Input m),
      g_neg_run (encodeRootInput ⟨m, P⟩) =
        encodeRatLoopInstance ⟨Fintype.card (Coord m), Fintype.card (Row m),
          compileRootRuntime (rootFlip P) false, P.k⟩)
    (hg_sr_bad : ∀ x : Word, decodeRootInput x = none →
      g_neg_run x = encodeRatLoopInstance ⟨Fintype.card (Coord 1), Fintype.card (Row 1),
        compileRootRuntime dummyRootInput true, dummyRootInput.k⟩)
    (hg_sd_valid : ∀ (m : ℕ) (P : RootThreshold.Input m),
      g_neg_dep (encodeRootInput ⟨m, P⟩) =
        encodeRatLoopInstance ⟨Fintype.card (Option (Coord m)), Fintype.card (Option (Row m)),
          compileRootDepth (rootFlip P) false, P.k⟩)
    (hg_sd_bad : ∀ x : Word, decodeRootInput x = none →
      g_neg_dep x = encodeRatLoopInstance ⟨Fintype.card (Option (Coord 1)),
        Fintype.card (Option (Row 1)), compileRootDepth dummyRootInput true, dummyRootInput.k⟩) :
    -- Polytime reductions to affine Time & Depth over ℚ and ℝ
    PolyReducible M sqrtSumNonposLang (affineTimeLang ℚ) ∧
    PolyReducible M sqrtSumNonposLang (affineTimeLang ℝ) ∧
    PolyReducible M sqrtSumNonposLang (affineDepthLang ℚ) ∧
    PolyReducible M sqrtSumNonposLang (affineDepthLang ℝ) ∧
    PolyReducible M sqrtSumNegLang (affineTimeLang ℚ) ∧
    PolyReducible M sqrtSumNegLang (affineTimeLang ℝ) ∧
    PolyReducible M sqrtSumNegLang (affineDepthLang ℚ) ∧
    PolyReducible M sqrtSumNegLang (affineDepthLang ℝ) ∧
    -- `{P.k, P.k + 1}` TimeGap and DepthGap on all compiled instances over ℚ and ℝ
    (∀ (m : ℕ) (P : RootThreshold.Input m) (s : Bool),
      ((compileRootRuntime P s).toLoop ℚ).TimeGap P.k ∧
      ((compileRootRuntime P s).toLoop ℝ).TimeGap P.k ∧
      ((compileRootDepth P s).toLoop ℚ).DepthGap P.k ∧
      ((compileRootDepth P s).toLoop ℝ).DepthGap P.k) := by
  have hrun_eq : ∀ (m : ℕ) (P : RootThreshold.Input m) (s : Bool)
      (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      (((compileRootRuntime P s).toLoop K).Time P.k ↔ (P.runtime K s).Time P.k) ∧
      ((compileRootRuntime P s).toLoop K).TimeGap P.k := by
    intro m P s K _ _ _
    have htr := ratLoopData_transfer (rootThreshold_compatible P s K)
      (Fintype.equivFin (Coord m)).symm (Fintype.equivFin (Row m)).symm P.k
    exact ⟨htr.1, htr.2.1.mpr ((P.theorem54 K).2.2.2.2 s).1⟩
  have hdep_eq : ∀ (m : ℕ) (P : RootThreshold.Input m) (s : Bool)
      (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      (((compileRootDepth P s).toLoop K).Depth P.k ↔ (P.depth K s).Depth P.k) ∧
      ((compileRootDepth P s).toLoop K).DepthGap P.k := by
    intro m P s K _ _ _
    have htr := ratLoopData_transfer (compatible_lift (rootThreshold_compatible P s K))
      (Fintype.equivFin (Option (Coord m))).symm (Fintype.equivFin (Option (Row m))).symm P.k
    exact ⟨htr.2.2.1, htr.2.2.2.mpr ((P.theorem54 K).2.2.2.2 s).2⟩
  have hdummy_false_run : ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ¬ ((compileRootRuntime dummyRootInput true).toLoop K).Time dummyRootInput.k := by
    intro K _ _ _
    rw [(hrun_eq 1 dummyRootInput true K).1, (dummyRootInput.theorem54 K).2.1]
    exact dummyRootInput_total_pos.not_ge
  have hdummy_false_dep : ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ¬ ((compileRootDepth dummyRootInput true).toLoop K).Depth dummyRootInput.k := by
    intro K _ _ _
    rw [(hdep_eq 1 dummyRootInput true K).1, (dummyRootInput.theorem54 K).2.2.2.1]
    exact dummyRootInput_total_pos.not_ge
  have hred_nonpos_run : ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      PolyReducible M sqrtSumNonposLang (affineTimeLang K) := by
    intro K _ _ _
    refine ⟨g_nonpos_run, p_nr, t_nr, ht_nr, hc_nr, fun x => ?_⟩
    cases hx : decodeRootInput x with
    | none =>
      rw [hg_nr_bad x hx]
      constructor
      · rintro ⟨m, P, hbad, _⟩; simp [hx] at hbad
      · rintro ⟨n, r, D, k, hdec, htime⟩
        rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
        cases Option.some.inj hdec
        exact False.elim (hdummy_false_run K htime)
    | some X =>
      rcases X with ⟨m, P⟩
      have hx_eq := (decodeRootInput_eq_some_iff x ⟨m, P⟩).mp hx
      rw [hx_eq, hg_nr_valid m P]
      constructor
      · rintro ⟨m', P', hdec, htot⟩
        rw [decodeRootInput_encodeRootInput] at hdec
        cases Option.some.inj hdec
        exact ⟨_, _, compileRootRuntime P true, P.k,
          decodeRatLoopInstance_encodeRatLoopInstance _ _,
          (hrun_eq m P true K).1.mpr ((P.theorem54 K).2.1.mpr htot)⟩
      · rintro ⟨n, r, D, k, hdec, htime⟩
        rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
        cases Option.some.inj hdec
        exact ⟨m, P, decodeRootInput_encodeRootInput P,
          (P.theorem54 K).2.1.mp ((hrun_eq m P true K).1.mp htime)⟩
  have hred_nonpos_dep : ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      PolyReducible M sqrtSumNonposLang (affineDepthLang K) := by
    intro K _ _ _
    refine ⟨g_nonpos_dep, p_nd, t_nd, ht_nd, hc_nd, fun x => ?_⟩
    cases hx : decodeRootInput x with
    | none =>
      rw [hg_nd_bad x hx]
      constructor
      · rintro ⟨m, P, hbad, _⟩; simp [hx] at hbad
      · rintro ⟨n, r, D, k, hdec, hdep⟩
        rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
        cases Option.some.inj hdec
        exact False.elim (hdummy_false_dep K hdep)
    | some X =>
      rcases X with ⟨m, P⟩
      have hx_eq := (decodeRootInput_eq_some_iff x ⟨m, P⟩).mp hx
      rw [hx_eq, hg_nd_valid m P]
      constructor
      · rintro ⟨m', P', hdec, htot⟩
        rw [decodeRootInput_encodeRootInput] at hdec
        cases Option.some.inj hdec
        exact ⟨_, _, compileRootDepth P true, P.k,
          decodeRatLoopInstance_encodeRatLoopInstance _ _,
          (hdep_eq m P true K).1.mpr ((P.theorem54 K).2.2.2.1.mpr htot)⟩
      · rintro ⟨n, r, D, k, hdec, hdep⟩
        rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
        cases Option.some.inj hdec
        exact ⟨m, P, decodeRootInput_encodeRootInput P,
          (P.theorem54 K).2.2.2.1.mp ((hdep_eq m P true K).1.mp hdep)⟩
  have hred_neg_run : ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      PolyReducible M sqrtSumNegLang (affineTimeLang K) := by
    intro K _ _ _
    refine ⟨g_neg_run, p_sr, t_sr, ht_sr, hc_sr, fun x => ?_⟩
    cases hx : decodeRootInput x with
    | none =>
      rw [hg_sr_bad x hx]
      constructor
      · rintro ⟨m, P, hbad, _⟩; simp [hx] at hbad
      · rintro ⟨n, r, D, k, hdec, htime⟩
        rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
        cases Option.some.inj hdec
        exact False.elim (hdummy_false_run K htime)
    | some X =>
      rcases X with ⟨m, P⟩
      have hx_eq := (decodeRootInput_eq_some_iff x ⟨m, P⟩).mp hx
      rw [hx_eq, hg_sr_valid m P]
      have hflip_iff : P.total < 0 ↔ 0 < (rootFlip P).total := by
        rw [total_rootFlip P]; exact neg_pos.symm
      constructor
      · rintro ⟨m', P', hdec, htot⟩
        rw [decodeRootInput_encodeRootInput] at hdec
        cases Option.some.inj hdec
        exact ⟨_, _, compileRootRuntime (rootFlip P) false, P.k,
          decodeRatLoopInstance_encodeRatLoopInstance _ _,
          (hrun_eq m (rootFlip P) false K).1.mpr
            (((rootFlip P).theorem54 K).1.mpr (hflip_iff.mp htot))⟩
      · rintro ⟨n, r, D, k, hdec, htime⟩
        rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
        cases Option.some.inj hdec
        exact ⟨m, P, decodeRootInput_encodeRootInput P,
          hflip_iff.mpr (((rootFlip P).theorem54 K).1.mp
            ((hrun_eq m (rootFlip P) false K).1.mp htime))⟩
  have hred_neg_dep : ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      PolyReducible M sqrtSumNegLang (affineDepthLang K) := by
    intro K _ _ _
    refine ⟨g_neg_dep, p_sd, t_sd, ht_sd, hc_sd, fun x => ?_⟩
    cases hx : decodeRootInput x with
    | none =>
      rw [hg_sd_bad x hx]
      constructor
      · rintro ⟨m, P, hbad, _⟩; simp [hx] at hbad
      · rintro ⟨n, r, D, k, hdec, hdep⟩
        rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
        cases Option.some.inj hdec
        exact False.elim (hdummy_false_dep K hdep)
    | some X =>
      rcases X with ⟨m, P⟩
      have hx_eq := (decodeRootInput_eq_some_iff x ⟨m, P⟩).mp hx
      rw [hx_eq, hg_sd_valid m P]
      have hflip_iff : P.total < 0 ↔ 0 < (rootFlip P).total := by
        rw [total_rootFlip P]; exact neg_pos.symm
      constructor
      · rintro ⟨m', P', hdec, htot⟩
        rw [decodeRootInput_encodeRootInput] at hdec
        cases Option.some.inj hdec
        exact ⟨_, _, compileRootDepth (rootFlip P) false, P.k,
          decodeRatLoopInstance_encodeRatLoopInstance _ _,
          (hdep_eq m (rootFlip P) false K).1.mpr
            (((rootFlip P).theorem54 K).2.2.1.mpr (hflip_iff.mp htot))⟩
      · rintro ⟨n, r, D, k, hdec, hdep⟩
        rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
        cases Option.some.inj hdec
        exact ⟨m, P, decodeRootInput_encodeRootInput P,
          hflip_iff.mpr (((rootFlip P).theorem54 K).2.2.1.mp
            ((hdep_eq m (rootFlip P) false K).1.mp hdep))⟩
  refine ⟨hred_nonpos_run ℚ, hred_nonpos_run ℝ, hred_nonpos_dep ℚ, hred_nonpos_dep ℝ,
    hred_neg_run ℚ, hred_neg_run ℝ, hred_neg_dep ℚ, hred_neg_dep ℝ, fun m P s => ?_⟩
  exact ⟨(hrun_eq m P s ℚ).2, (hrun_eq m P s ℝ).2, (hdep_eq m P s ℚ).2, (hdep_eq m P s ℝ).2⟩

end Theorem54

/-! ## 3. Proposition 55: 3-SAT → Permutation & Roots-of-Unity Jordan Update Thresholds -/

section Prop55

open SLC.Periodic

/-- Canonical serializer for a single literal `(var_index, polarity)` in `Periodic.Formula`. -/
def encodeLiteral (l : ℕ × Bool) : Word :=
  l.2 :: encodeNat l.1

/-- Total decoder for `encodeLiteral`. -/
def decodeLiteral : Word → Option (ℕ × Bool)
  | b :: rest => (decodeNat rest).map (·, b)
  | [] => none

@[simp] theorem decodeLiteral_encodeLiteral (l : ℕ × Bool) :
    decodeLiteral (encodeLiteral l) = some l := by
  cases l with
  | mk v g => simp [encodeLiteral, decodeLiteral]

theorem decodeLiteral_eq_some_iff (w : Word) (l : ℕ × Bool) :
    decodeLiteral w = some l ↔ w = encodeLiteral l := by
  constructor
  · intro hw
    cases w with
    | nil => simp [decodeLiteral] at hw
    | cons b rest =>
      simp only [decodeLiteral, Option.map_eq_some_iff] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      rw [(decodeNat_eq_some_iff rest v).mp hv]
      rfl
  · rintro rfl
    exact decodeLiteral_encodeLiteral l

/-- Canonical serializer for a 3-CNF clause `((v₀, g₀), (v₁, g₁), (v₂, g₂))`. -/
def encodeClause3 (cl : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) : Word :=
  pair (encodeLiteral cl.1) (pair (encodeLiteral cl.2.1) (encodeLiteral cl.2.2))

/-- Total decoder for `encodeClause3`. -/
def decodeClause3 (w : Word) : Option ((ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :=
  match unpair w with
  | some (w0, rest) =>
    match decodeLiteral w0, unpair rest with
    | some l0, some (w1, w2) =>
      match decodeLiteral w1, decodeLiteral w2 with
      | some l1, some l2 => some (l0, l1, l2)
      | _, _ => none
    | _, _ => none
  | none => none

@[simp] theorem decodeClause3_encodeClause3 (cl : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    decodeClause3 (encodeClause3 cl) = some cl := by
  simp [decodeClause3, encodeClause3]

theorem decodeClause3_eq_some_iff (w : Word)
    (cl : (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)) :
    decodeClause3 w = some cl ↔ w = encodeClause3 cl := by
  constructor
  · intro hw
    unfold decodeClause3 at hw
    cases hu0 : unpair w with
    | none => simp [hu0] at hw
    | some p0 =>
      rcases p0 with ⟨w0, rest⟩
      simp only [hu0] at hw
      cases hl0 : decodeLiteral w0 with
      | none => simp [hl0] at hw
      | some l0 =>
        cases hu1 : unpair rest with
        | none => simp [hl0, hu1] at hw
        | some p1 =>
          rcases p1 with ⟨w1, w2⟩
          simp only [hl0, hu1] at hw
          cases hl1 : decodeLiteral w1 with
          | none => simp [hl1] at hw
          | some l1 =>
            cases hl2 : decodeLiteral w2 with
            | none => simp [hl1, hl2] at hw
            | some l2 =>
              simp only [hl1, hl2, Option.some.injEq] at hw
              subst hw
              rw [pair_of_unpair hu0, pair_of_unpair hu1,
                (decodeLiteral_eq_some_iff w0 l0).mp hl0,
                (decodeLiteral_eq_some_iff w1 l1).mp hl1,
                (decodeLiteral_eq_some_iff w2 l2).mp hl2]
              rfl
  · rintro rfl
    exact decodeClause3_encodeClause3 cl

/-- Canonical binary serializer for `(Σ s c : ℕ, Periodic.Formula s c)` with `s` in unary. -/
def encodeFormula3SAT (X : Σ s c : ℕ, Periodic.Formula s c) : Word :=
  pair (unary X.1)
    (encodeList encodeClause3
      (List.ofFn fun j : Fin X.2.1 =>
        ((X.2.2.var j 0 |>.val, X.2.2.goal j 0),
         (X.2.2.var j 1 |>.val, X.2.2.goal j 1),
         (X.2.2.var j 2 |>.val, X.2.2.goal j 2))))

/-- Total inverse decoder for `encodeFormula3SAT`. -/
def decodeFormula3SAT (w : Word) : Option (Σ s c : ℕ, Periodic.Formula s c) :=
  match unpair w with
  | some (ws, wclauses) =>
    match decodeUnary ws, decodeList decodeClause3 wclauses with
    | some s, some cls =>
      if hbounds : ∀ (j : Fin cls.length),
          (cls[j.val]).1.1 < s ∧ (cls[j.val]).2.1.1 < s ∧ (cls[j.val]).2.2.1 < s then
        let varFn : Fin cls.length → Fin 3 → Fin s := fun j l =>
          match l with
          | ⟨0, _⟩ => ⟨(cls[j.val]).1.1, (hbounds j).1⟩
          | ⟨1, _⟩ => ⟨(cls[j.val]).2.1.1, (hbounds j).2.1⟩
          | ⟨2, _⟩ => ⟨(cls[j.val]).2.2.1, (hbounds j).2.2⟩
        let goalFn : Fin cls.length → Fin 3 → Bool := fun j l =>
          match l with
          | ⟨0, _⟩ => (cls[j.val]).1.2
          | ⟨1, _⟩ => (cls[j.val]).2.1.2
          | ⟨2, _⟩ => (cls[j.val]).2.2.2
        some ⟨s, cls.length, ⟨varFn, goalFn⟩⟩
      else none
    | _, _ => none
  | none => none

private theorem formula_sigma_ext {s₁ c₁ s₂ c₂ : ℕ}
    (F₁ : Periodic.Formula s₁ c₁) (F₂ : Periodic.Formula s₂ c₂)
    (hs : s₁ = s₂) (hc : c₁ = c₂)
    (hvar : ∀ (j : Fin c₁) (l : Fin 3),
      (F₁.var j l).val = (F₂.var ⟨j.val, hc ▸ j.isLt⟩ l).val)
    (hgoal : ∀ (j : Fin c₁) (l : Fin 3),
      F₁.goal j l = F₂.goal ⟨j.val, hc ▸ j.isLt⟩ l) :
    (⟨s₁, c₁, F₁⟩ : Σ s c : ℕ, Periodic.Formula s c) = ⟨s₂, c₂, F₂⟩ := by
  subst hs; subst hc
  congr 1
  cases F₁; cases F₂
  simp
  exact ⟨funext fun j => funext fun l => Fin.ext (hvar j l), funext fun j => funext fun l => hgoal j l⟩

@[simp] theorem decodeFormula3SAT_encodeFormula3SAT {s c : ℕ} (F : Periodic.Formula s c) :
    decodeFormula3SAT (encodeFormula3SAT ⟨s, c, F⟩) = some ⟨s, c, F⟩ := by
  unfold decodeFormula3SAT encodeFormula3SAT
  simp only [unpair_pair, decodeUnary_unary,
    decodeList_encodeList decodeClause3_encodeClause3]
  have hlen : (List.ofFn fun j : Fin c =>
      (((F.var j 0).val, F.goal j 0),
       ((F.var j 1).val, F.goal j 1),
       ((F.var j 2).val, F.goal j 2))).length = c := List.length_ofFn
  have hb : ∀ j : Fin (List.ofFn fun j : Fin c =>
      (((F.var j 0).val, F.goal j 0),
       ((F.var j 1).val, F.goal j 1),
       ((F.var j 2).val, F.goal j 2))).length,
      ((List.ofFn fun j : Fin c =>
        (((F.var j 0).val, F.goal j 0),
         ((F.var j 1).val, F.goal j 1),
         ((F.var j 2).val, F.goal j 2)))[j.val]).1.1 < s ∧
      ((List.ofFn fun j : Fin c =>
        (((F.var j 0).val, F.goal j 0),
         ((F.var j 1).val, F.goal j 1),
         ((F.var j 2).val, F.goal j 2)))[j.val]).2.1.1 < s ∧
      ((List.ofFn fun j : Fin c =>
        (((F.var j 0).val, F.goal j 0),
         ((F.var j 1).val, F.goal j 1),
         ((F.var j 2).val, F.goal j 2)))[j.val]).2.2.1 < s := by
    intro j
    simp only [List.getElem_ofFn]
    exact ⟨(F.var ⟨j.val, by omega⟩ 0).isLt,
      (F.var ⟨j.val, by omega⟩ 1).isLt,
      (F.var ⟨j.val, by omega⟩ 2).isLt⟩
  rw [dif_pos hb]
  congr 1
  exact formula_sigma_ext _ F rfl hlen
    (fun j l => by fin_cases l <;> simp)
    (fun j l => by fin_cases l <;> simp)

theorem decodeFormula3SAT_eq_some_iff (w : Word) (X : Σ s c : ℕ, Periodic.Formula s c) :
    decodeFormula3SAT w = some X ↔ w = encodeFormula3SAT X := by
  constructor
  · intro hw
    unfold decodeFormula3SAT at hw
    cases hu : unpair w with
    | none => simp [hu] at hw
    | some p =>
      rcases p with ⟨ws, wcls⟩
      simp only [hu] at hw
      cases hds : decodeUnary ws with
      | none => simp [hds] at hw
      | some s =>
        cases hdl : decodeList decodeClause3 wcls with
        | none => simp [hds, hdl] at hw
        | some cls =>
          simp only [hds, hdl] at hw
          split at hw
          · rename_i hb
            obtain rfl := Option.some.inj hw
            have hws := (decodeUnary_eq_some_iff ws s).mp hds
            have hwcls := (decodeList_eq_some_iff decodeClause3_eq_some_iff wcls cls).mp hdl
            have hcls : (List.ofFn fun j : Fin cls.length =>
                ((cls[j.val].1.1, cls[j.val].1.2),
                 (cls[j.val].2.1.1, cls[j.val].2.1.2),
                 (cls[j.val].2.2.1, cls[j.val].2.2.2))) = cls := by
              apply List.ext_getElem
              · simp
              · intro i _ _; simp
            rw [pair_of_unpair hu, hws, hwcls]
            unfold encodeFormula3SAT
            dsimp only
            rw [hcls]
          · simp at hw
  · rintro rfl
    exact decodeFormula3SAT_encodeFormula3SAT X.2.2

theorem encodeFormula3SAT_injective : Function.Injective encodeFormula3SAT := by
  rintro ⟨s₁, c₁, F₁⟩ ⟨s₂, c₂, F₂⟩ h
  have hd := congrArg decodeFormula3SAT h
  simpa using hd

theorem encodeFormula3SAT_converse_bounds {s c : ℕ} (F : Periodic.Formula s c) :
    let w := encodeFormula3SAT ⟨s, c, F⟩
    s ≤ w.length ∧ c ≤ w.length := by
  intro w
  have hs : 2 * s + 2 ≤ w.length := by
    simp only [w, encodeFormula3SAT, length_pair, length_unary]; omega
  have hc : 2 * c ≤ w.length := by
    let cls := List.ofFn fun j : Fin c =>
      (((F.var j 0).val, F.goal j 0),
       ((F.var j 1).val, F.goal j 1),
       ((F.var j 2).val, F.goal j 2))
    have hle : 2 * cls.length ≤ (encodeList encodeClause3 cls).length :=
      length_le_encodeList encodeClause3 cls
    simp only [cls, List.length_ofFn] at hle
    have hpair : (encodeList encodeClause3 cls).length ≤ w.length := by
      simp only [w, encodeFormula3SAT, cls, length_pair]; omega
    exact hle.trans hpair
  omega

/-- Serialized 3-SAT decision language over binary words. -/
def threeSATLang : Lang :=
  fun w => ∃ (s c : ℕ) (F : Periodic.Formula s c),
    decodeFormula3SAT w = some ⟨s, c, F⟩ ∧ F.Satisfiable

/-- Permutation-matrix structural condition on `RatLoopData`. -/
def IsPermMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i j : Fin n, M i j = if i = σ j then 1 else 0

/-- Roots-of-unity Jordan-block structural condition on `RatLoopData`:
`u = 0` and `F - I` consists of a `2 × 2` Jordan block `[[1, 1], [0, 1]]` at eigenvalue `1`
together with a permutation on all remaining coordinates (whose eigenvalues are roots of unity). -/
def IsJordanRootOfUnityUpdate {n r : ℕ} (D : RatLoopData n r) : Prop :=
  D.u = 0 ∧
  ∃ c₀ c₁ : Fin n, c₀ ≠ c₁ ∧
    ∃ ρ : Equiv.Perm {i : Fin n // i ≠ c₀ ∧ i ≠ c₁},
    ∀ x : Fin n → ℚ,
      Matrix.mulVec (D.F - 1) x c₀ = x c₀ + x c₁ ∧
      Matrix.mulVec (D.F - 1) x c₁ = x c₁ ∧
      ∀ (i : Fin n) (hi : i ≠ c₀ ∧ i ≠ c₁), Matrix.mulVec (D.F - 1) x i = x (ρ ⟨i, hi⟩).val

/-- Serialized permutation-matrix affine threshold runtime language (`Time k`). -/
def permAffineTimeLang (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Lang :=
  fun w => ∃ (n r : ℕ) (D : RatLoopData n r) (k : ℕ),
    decodeRatLoopInstance w = some ⟨n, r, D, k⟩ ∧ IsPermMatrix D.F ∧ (D.toLoop K).Time k

/-- Serialized permutation-matrix affine threshold path language (`Path (k + 1) = ¬ Time k`). -/
def permAffinePathLang (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Lang :=
  fun w => ∃ (n r : ℕ) (D : RatLoopData n r) (k : ℕ),
    decodeRatLoopInstance w = some ⟨n, r, D, k⟩ ∧ IsPermMatrix D.F ∧ (D.toLoop K).Path (k + 1)

/-- Serialized roots-of-unity Jordan-block affine threshold depth language (`Depth k`). -/
def jordanAffineDepthLang (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Lang :=
  fun w => ∃ (n r : ℕ) (D : RatLoopData n r) (k : ℕ),
    decodeRatLoopInstance w = some ⟨n, r, D, k⟩ ∧ IsJordanRootOfUnityUpdate D ∧ (D.toLoop K).Depth k

/-- Serialized roots-of-unity Jordan-block affine threshold non-depth language (`¬ Depth k`). -/
def jordanAffineNotDepthLang (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Lang :=
  fun w => ∃ (n r : ℕ) (D : RatLoopData n r) (k : ℕ),
    decodeRatLoopInstance w = some ⟨n, r, D, k⟩ ∧ IsJordanRootOfUnityUpdate D ∧ ¬ (D.toLoop K).Depth k

/-- Compatibility between `S.loop ℚ k` and `S.loop K k`. -/
theorem periodic_compatible {B : Type} [Fintype B] (S : Schedule B) (k : ℕ)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    SLC.AffineThreshold.Compatible (SLC.AffineThreshold.Chart.vector ℚ S.Vars)
      (SLC.AffineThreshold.Chart.vector K S.Vars) (S.loop ℚ k) (S.loop K k) := by
  have hpoint : ∀ (z : S.Vars → ℚ),
      SLC.AffineThreshold.Chart.point (SLC.AffineThreshold.Chart.vector ℚ S.Vars)
        (SLC.AffineThreshold.Chart.vector K S.Vars) z = fun i => (z i : K) := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r z
    rw [hpoint]
    rcases r with q | ⟨i, _ | _, _ | _⟩
    · fin_cases q
      · rfl
      · exact (Rat.cast_neg _).symm
      · change (∑ b : B, (z (some (S.front b)) : K)) =
          ((∑ b : B, z (some (S.front b)) : ℚ) : K)
        rw [Rat.cast_sum]
    · rfl
    · exact (Rat.cast_neg _).symm
    · exact (Rat.cast_add _ _).symm
    · exact (Rat.cast_sub _ _).symm
  · intro r
    rcases r with q | ⟨i, _ | _, _ | _⟩
    · fin_cases q <;> simp [Schedule.loop]
    · exact Rat.cast_zero.symm
    · simp [Schedule.loop]
    · change S.initial K i = ((S.initial ℚ i : ℚ) : K)
      simp only [Schedule.initial, Schedule.bit]
      split <;> simp
    · change -S.initial K i = ((-S.initial ℚ i : ℚ) : K)
      simp only [Schedule.initial, Schedule.bit]
      split <;> simp
  · intro z
    rw [hpoint, hpoint]
    rfl
  · rw [hpoint]
    funext i
    cases i <;> simp [Schedule.loop]

/-- Compiled permutation-update affine loop data from `F.runtime (firstPrimes s) ℚ`. -/
noncomputable def compilePeriodicPerm {s c : ℕ} (F : Periodic.Formula s c) :
    RatLoopData (Fintype.card (F.schedule (firstPrimes s)).Vars)
      (Fintype.card (F.schedule (firstPrimes s)).Row) :=
  RatLoopData.ofLoop
    ((F.runtime (firstPrimes s) ℚ).numbered
      ((SLC.AffineThreshold.Chart.vector ℚ _).number
        (Fintype.equivFin (F.schedule (firstPrimes s)).Vars).symm)
      (Fintype.equivFin (F.schedule (firstPrimes s)).Row).symm)

/-- Compiled Jordan-block affine loop data from `F.depth (firstPrimes s) ℚ`. -/
noncomputable def compilePeriodicJordan {s c : ℕ} (F : Periodic.Formula s c) :
    RatLoopData (Fintype.card (Option (F.schedule (firstPrimes s)).Vars))
      (Fintype.card (Option (F.schedule (firstPrimes s)).Row)) :=
  RatLoopData.ofLoop
    ((F.depth (firstPrimes s) ℚ).numbered
      ((SLC.AffineThreshold.Chart.vector ℚ _).extend.number
        (Fintype.equivFin (Option (F.schedule (firstPrimes s)).Vars)).symm)
      (Fintype.equivFin (Option (F.schedule (firstPrimes s)).Row)).symm)

theorem compilePeriodicPerm_isPerm {s c : ℕ} (F : Periodic.Formula s c) :
    IsPermMatrix (compilePeriodicPerm F).F := by
  let S := F.schedule (firstPrimes s)
  let e := Fintype.equivFin S.Vars
  let σ : Equiv.Perm (Fin (Fintype.card S.Vars)) :=
    (e.symm.trans S.perm.symm).trans e
  refine ⟨σ, fun i j => ?_⟩
  change (Pi.single j (1 : ℚ) : Fin (Fintype.card S.Vars) → ℚ) (e.symm.symm (S.perm (e.symm i))) =
    if i = σ j then 1 else 0
  rw [Equiv.symm_symm]
  have heq : e (S.perm (e.symm i)) = j ↔ i = σ j := by
    simp only [σ, Equiv.trans_apply]
    constructor
    · intro h
      have h1 : S.perm (e.symm i) = e.symm j := by rw [← h, Equiv.symm_apply_apply]
      have h2 : e.symm i = S.perm.symm (e.symm j) := by rw [← h1, Equiv.symm_apply_apply]
      rw [← h2, Equiv.apply_symm_apply]
    · rintro rfl
      simp
  simp only [Pi.single_apply, heq]

theorem compilePeriodicJordan_isJordan {s c : ℕ} (F : Periodic.Formula s c) :
    IsJordanRootOfUnityUpdate (compilePeriodicJordan F) := by
  let S := F.schedule (firstPrimes s)
  let e := Fintype.equivFin (Option S.Vars)
  have hu : (compilePeriodicJordan F).u = 0 := by
    funext i
    change ((SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.number e.symm)
      (F.depth (firstPrimes s) ℚ).u i = 0
    simp [Formula.depth, SLC.AffineThreshold.Loop.lift, SLC.AffineThreshold.Chart.number,
      SLC.AffineThreshold.Chart.extend]
    cases e.symm i <;> rfl
  let c₀ : Fin (Fintype.card (Option S.Vars)) := e (some none)
  let c₁ : Fin (Fintype.card (Option S.Vars)) := e none
  have hc : c₀ ≠ c₁ := fun h => by
    have h' := e.injective h
    simp at h'
  let subEquiv : {i : Fin (Fintype.card (Option S.Vars)) // i ≠ c₀ ∧ i ≠ c₁} ≃ S.Cell :=
    { toFun := fun i =>
        match h : e.symm i.1 with
        | none => False.elim (i.2.2 (by rw [← e.apply_symm_apply i.1, h]))
        | some none => False.elim (i.2.1 (by rw [← e.apply_symm_apply i.1, h]))
        | some (some cell) => cell
      invFun := fun cell =>
        ⟨e (some (some cell)),
          fun h => by have := e.injective h; simp at this,
          fun h => by have := e.injective h; simp at this⟩
      left_inv := by
        rintro ⟨i, hi0, hi1⟩
        apply Subtype.ext
        dsimp only
        split <;> rename_i h
        · exact False.elim (hi1 (by rw [← e.apply_symm_apply i, h]))
        · exact False.elim (hi0 (by rw [← e.apply_symm_apply i, h]))
        · simp [← h]
      right_inv := fun cell => by
        dsimp only
        split <;> rename_i h <;> rw [Equiv.symm_apply_apply] at h
        · cases h
        · cases h
        · cases h; rfl }
  let ρ : Equiv.Perm {i : Fin (Fintype.card (Option S.Vars)) // i ≠ c₀ ∧ i ≠ c₁} :=
    (subEquiv.trans S.rotate).trans subEquiv.symm
  refine ⟨hu, c₀, c₁, hc, ρ, fun x => ?_⟩
  let z : S.Vars → ℚ := fun v => x (e (some v))
  let h : ℚ := x (e none)
  have hdiff_mul : ∀ i : Fin (Fintype.card (Option S.Vars)),
      Matrix.mulVec ((compilePeriodicJordan F).F - 1) x i =
        Option.casesOn (e.symm i) h ((F.depth (firstPrimes s) ℚ).diff.F (z, h)).1 := by
    intro i
    have hx_eq : ((SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.number e.symm).symm x =
        (z, h) := by
      apply (SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.injective
      funext v
      cases v with
      | none => simp [z, h, SLC.AffineThreshold.Chart.extend, SLC.AffineThreshold.Chart.number]
      | some v =>
        simp [z, h, SLC.AffineThreshold.Chart.extend, SLC.AffineThreshold.Chart.number]
        rfl
    have hsum_single : ∑ j : Fin (Fintype.card (Option S.Vars)),
        x j • (Pi.single j (1 : ℚ) : Fin (Fintype.card (Option S.Vars)) → ℚ) = x := by
      funext k; simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    have hF_eval : ∀ k, Matrix.mulVec (compilePeriodicJordan F).F x k =
        Option.casesOn (e.symm k)
          ((F.depth (firstPrimes s) ℚ).F (z, h)).2
          ((F.depth (firstPrimes s) ℚ).F (z, h)).1 := by
      intro k
      dsimp only [compilePeriodicJordan, RatLoopData.ofLoop, Matrix.mulVec, dotProduct,
        Matrix.of_apply]
      have hlin := congrFun (congrArg
        ((F.depth (firstPrimes s) ℚ).numbered
          ((SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.number e.symm)
          (Fintype.equivFin _).symm).F hsum_single) k
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hlin
      have hcomm : ∑ j, ((F.depth (firstPrimes s) ℚ).numbered
          ((SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.number e.symm)
          (Fintype.equivFin _).symm).F (Pi.single j 1) k * x j =
          ∑ j, x j * ((F.depth (firstPrimes s) ℚ).numbered
            ((SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.number e.symm)
            (Fintype.equivFin _).symm).F (Pi.single j 1) k :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm, hlin]
      rw [show ((F.depth (firstPrimes s) ℚ).numbered
          ((SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.number e.symm)
          (Fintype.equivFin _).symm).F x k =
          ((SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.number e.symm)
            ((F.depth (firstPrimes s) ℚ).F
              (((SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.number e.symm).symm x)) k from rfl]
      rw [hx_eq]
      have hnum : ∀ y k, ((SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.number e.symm) y k =
          (SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend y (e.symm k) := fun _ _ => rfl
      have hext : ∀ y (o : Option S.Vars),
          (SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend y o = Option.rec y.2 y.1 o :=
        fun _ _ => rfl
      rw [hnum, hext]
    have hFm1 : Matrix.mulVec ((compilePeriodicJordan F).F - 1) x i =
        Matrix.mulVec (compilePeriodicJordan F).F x i - x i := by
      simp [Matrix.sub_mulVec, Matrix.one_mulVec]
    rw [hFm1, hF_eval i]
    have hjor := S.jordan ℚ ((firstPrimes s).total - 1) z h
    cases he : e.symm i with
    | none =>
      have hi_eq : i = e none := by rw [← e.apply_symm_apply i, he]
      rw [hi_eq]
      have hr2 := hjor.2.2
      change ((F.depth (firstPrimes s) ℚ).F (z, h)).2 - h = h at hr2
      exact hr2
    | some v =>
      have hi_eq : i = e (some v) := by rw [← e.apply_symm_apply i, he]
      conv_lhs => rw [hi_eq]
      rfl
  refine ⟨?_, ?_, fun i hi => ?_⟩
  · rw [hdiff_mul c₀]
    simp only [c₀, Equiv.symm_apply_apply]
    exact (S.jordan ℚ ((firstPrimes s).total - 1) z h).2.1
  · rw [hdiff_mul c₁]
    simp only [c₁, Equiv.symm_apply_apply]
    rfl
  · rw [hdiff_mul i]
    have hcell : e.symm i = some (some (subEquiv ⟨i, hi⟩)) := by
      dsimp only [subEquiv, Equiv.coe_fn_mk]
      split <;> rename_i he
      · exact False.elim (hi.2 (by rw [← e.apply_symm_apply i, he]))
      · exact False.elim (hi.1 (by rw [← e.apply_symm_apply i, he]))
      · exact he
    rw [hcell]
    dsimp only
    change ((S.loop ℚ ((firstPrimes s).total - 1)).lift.diff.F (z, h)).1
      (some (subEquiv ⟨i, hi⟩)) = _
    rw [(S.jordan ℚ ((firstPrimes s).total - 1) z h).1 (subEquiv ⟨i, hi⟩)]
    have hrho : (ρ ⟨i, hi⟩).val = e (some (some (S.rotate (subEquiv ⟨i, hi⟩)))) := rfl
    rw [hrho]

/-- Explicit `Polynomial ℕ` bit-size bound on `compilePeriodicPerm F` and `compilePeriodicJordan F`
(plus binary horizon `(firstPrimes s).total - 1`) in `(encodeFormula3SAT ⟨s, c, F⟩).length`. -/
noncomputable def periodicCompiledSizePoly : Polynomial ℕ :=
  let H : Polynomial ℕ := Polynomial.C 8 * (Polynomial.X + Polynomial.C 1) ^ 2 + Polynomial.C 1
  let N : Polynomial ℕ := Polynomial.C 2 * Polynomial.X * H ^ 3 * Polynomial.C 4 + Polynomial.C 4
  let B : Polynomial ℕ := H * Polynomial.X + Polynomial.C 2
  let K : Polynomial ℕ := H * Polynomial.X + Polynomial.C 1
  ratLoopSizePoly.comp (N + B + K)

theorem periodic_compiled_polyBounded {s c : ℕ} (F : Periodic.Formula s c) :
    let w := encodeFormula3SAT ⟨s, c, F⟩
    let S := F.schedule (firstPrimes s)
    let k := (firstPrimes s).total - 1
    (encodeRatLoopInstance ⟨Fintype.card S.Vars, Fintype.card S.Row,
      compilePeriodicPerm F, k⟩).length ≤ periodicCompiledSizePoly.eval w.length ∧
    (encodeRatLoopInstance ⟨Fintype.card (Option S.Vars), Fintype.card (Option S.Row),
      compilePeriodicJordan F, k⟩).length ≤ periodicCompiledSizePoly.eval w.length := by
  set w := encodeFormula3SAT ⟨s, c, F⟩
  set S := F.schedule (firstPrimes s)
  set k := (firstPrimes s).total - 1
  obtain ⟨hs_le, hc_le⟩ := encodeFormula3SAT_converse_bounds F
  change s ≤ w.length at hs_le
  change c ≤ w.length at hc_le
  have hsz := F.polynomial_size
  set H := 8 * (s + 1) ^ 2 + 1
  have hH_le : H ≤ 8 * (w.length + 1) ^ 2 + 1 := by
    have : (s + 1) ^ 2 ≤ (w.length + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hV_tight : Fintype.card S.Vars ≤ 2 * w.length * (8 * (w.length + 1) ^ 2 + 1) ^ 3 + 1 := by
    have h1 : (s + c) * H ^ 3 + 1 ≤
        2 * w.length * (8 * (w.length + 1) ^ 2 + 1) ^ 3 + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hH_le 3)) 1
    exact hsz.2.1.trans h1
  have hR_tight : Fintype.card S.Row ≤ 3 + 2 * w.length * (8 * (w.length + 1) ^ 2 + 1) ^ 3 * 4 := by
    have h1 : 3 + (s + c) * H ^ 3 * 4 ≤
        3 + 2 * w.length * (8 * (w.length + 1) ^ 2 + 1) ^ 3 * 4 :=
      Nat.add_le_add_left (Nat.mul_le_mul_right 4
        (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hH_le 3))) 3
    exact hsz.2.2.1.trans h1
  have hN_V : Fintype.card S.Vars ≤ 2 * w.length * (8 * (w.length + 1) ^ 2 + 1) ^ 3 * 4 + 4 := by
    omega
  have hN_R : Fintype.card S.Row ≤ 2 * w.length * (8 * (w.length + 1) ^ 2 + 1) ^ 3 * 4 + 4 := by
    omega
  have hN_OV : Fintype.card (Option S.Vars) ≤
      2 * w.length * (8 * (w.length + 1) ^ 2 + 1) ^ 3 * 4 + 4 := by
    rw [Fintype.card_option]
    omega
  have hN_OR : Fintype.card (Option S.Row) ≤
      2 * w.length * (8 * (w.length + 1) ^ 2 + 1) ^ 3 * 4 + 4 := by
    rw [Fintype.card_option]
    omega
  have hk_lt : k < 2 ^ ((8 * (w.length + 1) ^ 2 + 1) * w.length + 1) := by
    have hHs : H * s ≤ (8 * (w.length + 1) ^ 2 + 1) * w.length := Nat.mul_le_mul hH_le hs_le
    exact hsz.2.2.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  set B := (8 * (w.length + 1) ^ 2 + 1) * w.length + 2
  have hk_B : k ≤ 2 ^ B := by
    have hk1 := hk_lt.le
    exact hk1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h01_B : ∀ q : ℚ, (q = 0 ∨ q = 1 ∨ q = -1 ∨ q = 2) →
      q.num.natAbs ≤ 2 ^ B ∧ q.den ≤ 2 ^ B := by
    rintro q (rfl | rfl | rfl | rfl)
    · simp [Nat.one_le_two_pow]
    · simp [Nat.one_le_two_pow]
    · simp [Nat.one_le_two_pow]
    · have h2B : 2 ≤ 2 ^ B :=
        (by decide : 2 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
      norm_num
      exact ⟨h2B, Nat.one_le_two_pow⟩
  have hF_perm : ∀ i j,
      ((compilePeriodicPerm F).F i j).num.natAbs ≤ 2 ^ B ∧
      ((compilePeriodicPerm F).F i j).den ≤ 2 ^ B := by
    intro i j
    obtain ⟨σ, hσ⟩ := compilePeriodicPerm_isPerm F
    rw [hσ i j]
    split <;> exact h01_B _ (by simp)
  have hu_perm : ∀ i,
      ((compilePeriodicPerm F).u i).num.natAbs ≤ 2 ^ B ∧
      ((compilePeriodicPerm F).u i).den ≤ 2 ^ B := by
    intro i
    have hu0 : (compilePeriodicPerm F).u i = (S.loop ℚ k).u ((Fintype.equivFin S.Vars).symm i) :=
      rfl
    rw [hu0]
    cases (Fintype.equivFin S.Vars).symm i <;> exact h01_B _ (by simp [Schedule.loop])
  have hG_perm : ∀ i j,
      ((compilePeriodicPerm F).G i j).num.natAbs ≤ 2 ^ B ∧
      ((compilePeriodicPerm F).G i j).den ≤ 2 ^ B := by
    intro i j
    apply h01_B
    have hG0 : (compilePeriodicPerm F).G i j =
        (S.loop ℚ k).G ((Fintype.equivFin S.Row).symm i)
          (Pi.single ((Fintype.equivFin S.Vars).symm j) 1) := by
      simp only [compilePeriodicPerm, RatLoopData.ofLoop, SLC.AffineThreshold.Loop.numbered,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap,
        Matrix.of_apply, Formula.runtime]
      rw [chart_number_symm_single]
      rfl
    rw [hG0]
    set r := (Fintype.equivFin S.Row).symm i
    set v := (Fintype.equivFin S.Vars).symm j
    rcases r with q | ⟨c₀, _ | _, _ | _⟩
    · rcases q with ⟨_ | _ | _ | n, hq⟩
      · have hrow : ((S.loop ℚ k).G (Sum.inl ⟨0, hq⟩)) (Pi.single v 1) =
            (Pi.single v (1 : ℚ) : S.Vars → ℚ) none := rfl
        rw [hrow, Pi.single_apply]; split <;> simp
      · have hrow : ((S.loop ℚ k).G (Sum.inl ⟨1, hq⟩)) (Pi.single v 1) =
            -(Pi.single v (1 : ℚ) : S.Vars → ℚ) none := rfl
        rw [hrow, Pi.single_apply]; split <;> simp
      · have hrow : ((S.loop ℚ k).G (Sum.inl ⟨2, hq⟩)) (Pi.single v 1) =
            ∑ b : Formula.Block s c, (Pi.single v (1 : ℚ) : S.Vars → ℚ) (some (S.front b)) := rfl
        rw [hrow]
        rcases v with _ | ⟨b₀, i₀⟩
        · simp
        · by_cases hi0 : i₀ = ⟨0, S.positive b₀⟩
          · have hsum : (∑ b : Formula.Block s c,
                (Pi.single (some ⟨b₀, i₀⟩) (1 : ℚ) : S.Vars → ℚ) (some (S.front b))) = 1 := by
              calc (∑ b : Formula.Block s c,
                    (Pi.single (some ⟨b₀, i₀⟩) (1 : ℚ) : S.Vars → ℚ) (some (S.front b)))
                  = (Pi.single (some ⟨b₀, i₀⟩) (1 : ℚ) : S.Vars → ℚ) (some (S.front b₀)) := by
                    refine Finset.sum_eq_single b₀ (fun b _ hb => ?_)
                      (fun h => absurd (Finset.mem_univ b₀) h)
                    rw [Pi.single_apply, if_neg]
                    intro heq
                    apply hb
                    have heq' : S.front b = ⟨b₀, i₀⟩ := Option.some.inj heq
                    cases heq'; rfl
                _ = 1 := by
                    have hfr : S.front b₀ = ⟨b₀, i₀⟩ := by
                      unfold Schedule.front; congr 1; exact hi0.symm
                    rw [hfr, Pi.single_eq_same]
            rw [hsum]; simp
          · have hsum : (∑ b : Formula.Block s c,
                (Pi.single (some ⟨b₀, i₀⟩) (1 : ℚ) : S.Vars → ℚ) (some (S.front b))) = 0 := by
              refine Finset.sum_eq_zero fun b _ => ?_
              rw [Pi.single_apply, if_neg]
              intro heq
              have heq' : S.front b = ⟨b₀, i₀⟩ := Option.some.inj heq
              unfold Schedule.front at heq'
              cases heq'
              exact hi0 rfl
            rw [hsum]; simp
      · omega
    · have hrow : ((S.loop ℚ k).G (Sum.inr (c₀, false, false))) (Pi.single v 1) =
          (Pi.single v (1 : ℚ) : S.Vars → ℚ) (some c₀) := rfl
      rw [hrow, Pi.single_apply]; split <;> simp
    · have hrow : ((S.loop ℚ k).G (Sum.inr (c₀, false, true))) (Pi.single v 1) =
          -(Pi.single v (1 : ℚ) : S.Vars → ℚ) (some c₀) := rfl
      rw [hrow, Pi.single_apply]; split <;> simp
    · have hrow : ((S.loop ℚ k).G (Sum.inr (c₀, true, false))) (Pi.single v 1) =
          (Pi.single v (1 : ℚ) : S.Vars → ℚ) none +
            (Pi.single v (1 : ℚ) : S.Vars → ℚ) (some c₀) := rfl
      rw [hrow, Pi.single_apply, Pi.single_apply]
      by_cases h1 : none = v <;> by_cases h2 : some c₀ = v <;> simp [h1, h2]
      exact absurd (h1.trans h2.symm) (by simp)
    · have hrow : ((S.loop ℚ k).G (Sum.inr (c₀, true, true))) (Pi.single v 1) =
          (Pi.single v (1 : ℚ) : S.Vars → ℚ) none -
            (Pi.single v (1 : ℚ) : S.Vars → ℚ) (some c₀) := rfl
      rw [hrow, Pi.single_apply, Pi.single_apply]
      by_cases h1 : none = v <;> by_cases h2 : some c₀ = v <;> simp [h1, h2]
  have hb_perm : ∀ i,
      ((compilePeriodicPerm F).b i).num.natAbs ≤ 2 ^ B ∧
      ((compilePeriodicPerm F).b i).den ≤ 2 ^ B := by
    intro i
    dsimp only [compilePeriodicPerm, RatLoopData.ofLoop, SLC.AffineThreshold.Loop.numbered,
      Formula.runtime]
    let r := (Fintype.equivFin S.Row).symm i
    change ((S.loop ℚ k).b r).num.natAbs ≤ _ ∧ ((S.loop ℚ k).b r).den ≤ _
    rcases r with q | ⟨c₀, _ | _, _ | _⟩
    · fin_cases q
      · exact h01_B _ (Or.inl rfl)
      · exact rat_int_parts_le (z := -(k : ℤ)) (by rfl) (by simpa using hk_B)
      · exact h01_B _ (Or.inr (Or.inl rfl))
    · exact h01_B _ (Or.inl rfl)
    · exact h01_B _ (Or.inr (Or.inr (Or.inl rfl)))
    · change (S.initial ℚ c₀).num.natAbs ≤ _ ∧ (S.initial ℚ c₀).den ≤ _
      simp only [Schedule.initial, Schedule.bit]
      split <;> exact h01_B _ (by simp)
    · change (-S.initial ℚ c₀).num.natAbs ≤ _ ∧ (-S.initial ℚ c₀).den ≤ _
      simp only [Schedule.initial, Schedule.bit]
      split <;> exact h01_B _ (by simp)
  have hperm_len := length_encodeRatLoopInstance_le (compilePeriodicPerm F)
    hN_V hN_R hk_lt hF_perm hu_perm hG_perm hb_perm
  -- Now entry bounds for `compilePeriodicJordan F`
  have hF_jor : ∀ i j,
      ((compilePeriodicJordan F).F i j).num.natAbs ≤ 2 ^ B ∧
      ((compilePeriodicJordan F).F i j).den ≤ 2 ^ B := by
    intro i j
    apply h01_B
    have hF0 : (compilePeriodicJordan F).F i j =
        (SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend
          ((F.depth (firstPrimes s) ℚ).F ((SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.symm
            (Pi.single ((Fintype.equivFin (Option S.Vars)).symm j) 1)))
          ((Fintype.equivFin (Option S.Vars)).symm i) := by
      simp only [compilePeriodicJordan, RatLoopData.ofLoop, SLC.AffineThreshold.Loop.numbered,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap, Matrix.of_apply]
      rw [chart_number_symm_single]
      rfl
    rw [hF0]
    set v₁ := (Fintype.equivFin (Option S.Vars)).symm i
    set v₂ := (Fintype.equivFin (Option S.Vars)).symm j
    have hstep_none : (SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.symm
        (Pi.single none (1 : ℚ)) = (0, 1) := by
      apply (SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.injective
      funext l; cases l <;> simp [SLC.AffineThreshold.Chart.extend]
    have hstep_some : ∀ u : S.Vars,
        (SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.symm
          (Pi.single (some u) (1 : ℚ)) = (Pi.single u 1, 0) := by
      intro u
      apply (SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.injective
      funext l; cases l with
      | none => simp [SLC.AffineThreshold.Chart.extend]
      | some x => simp [SLC.AffineThreshold.Chart.extend, SLC.AffineThreshold.Chart.vector,
          LinearEquiv.refl_apply, Pi.single_apply, eq_comm]
    rcases v₁ with _ | v₁ <;> rcases v₂ with _ | v₂
    · simp [Formula.depth, SLC.AffineThreshold.Loop.lift,
        SLC.AffineThreshold.Chart.extend]; norm_num
    · simp [Formula.depth, SLC.AffineThreshold.Loop.lift,
        SLC.AffineThreshold.Chart.extend]
    · rw [hstep_none]
      have hval : (SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend
          ((F.depth (firstPrimes s) ℚ).F (0, 1)) (some v₁) = (S.loop ℚ k).u v₁ := by
        change ((0 : S.Vars → ℚ) + ((S.loop ℚ k).F 0 + (1 : ℚ) • (S.loop ℚ k).u)) v₁ = _
        simp [map_zero, zero_add, one_smul]
      rw [hval]
      cases v₁ <;> simp [Schedule.loop]
    · rw [hstep_some]
      have hval : (SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend
          ((F.depth (firstPrimes s) ℚ).F (Pi.single v₂ (1 : ℚ), 0)) (some v₁) =
          (if v₁ = v₂ then (1 : ℚ) else 0) + (if v₁ = S.perm.symm v₂ then 1 else 0) := by
        change ((Pi.single v₂ (1 : ℚ) : S.Vars → ℚ) +
          ((S.loop ℚ k).F (Pi.single v₂ (1 : ℚ)) + (0 : ℚ) • (S.loop ℚ k).u)) v₁ = _
        have hF_val : (S.loop ℚ k).F (Pi.single v₂ (1 : ℚ)) v₁ =
            if v₁ = S.perm.symm v₂ then 1 else 0 := by
          change (Pi.single v₂ (1 : ℚ) : S.Vars → ℚ) (S.perm v₁) = _
          simp only [Pi.single_apply, Equiv.apply_eq_iff_eq_symm_apply]
        simp only [Pi.add_apply, zero_smul, add_zero, hF_val, Pi.single_apply]
      rw [hval]
      split_ifs <;> norm_num
  have hu_jor : ∀ i,
      ((compilePeriodicJordan F).u i).num.natAbs ≤ 2 ^ B ∧
      ((compilePeriodicJordan F).u i).den ≤ 2 ^ B := by
    intro i
    have hu0 : (compilePeriodicJordan F).u i =
        (SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend (F.depth (firstPrimes s) ℚ).u
          ((Fintype.equivFin (Option S.Vars)).symm i) := rfl
    rw [hu0]
    cases (Fintype.equivFin (Option S.Vars)).symm i <;>
      exact h01_B _ (Or.inl (by simp [Formula.depth, SLC.AffineThreshold.Loop.lift,
        SLC.AffineThreshold.Chart.extend]))
  have hG_jor : ∀ i j,
      ((compilePeriodicJordan F).G i j).num.natAbs ≤ 2 ^ B ∧
      ((compilePeriodicJordan F).G i j).den ≤ 2 ^ B := by
    intro i j
    simp only [compilePeriodicJordan, RatLoopData.ofLoop, SLC.AffineThreshold.Loop.numbered,
      LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap, Matrix.of_apply]
    rw [chart_number_symm_single]
    let r := (Fintype.equivFin (Option S.Row)).symm i
    let v := (Fintype.equivFin (Option S.Vars)).symm j
    change ((F.depth (firstPrimes s) ℚ).G r
      ((SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.symm (Pi.single v 1))).num.natAbs ≤ _ ∧
      ((F.depth (firstPrimes s) ℚ).G r
        ((SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.symm (Pi.single v 1))).den ≤ _
    have hstep_none : (SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.symm (Pi.single none (1 : ℚ)) = (0, 1) := by
      apply (SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.injective
      funext l; cases l <;> simp [SLC.AffineThreshold.Chart.extend]
    have hstep_some : ∀ u : S.Vars,
        (SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.symm (Pi.single (some u) (1 : ℚ)) =
          (Pi.single u 1, 0) := by
      intro u
      apply (SLC.AffineThreshold.Chart.vector ℚ S.Vars).extend.injective
      funext l; cases l with
      | none => simp [SLC.AffineThreshold.Chart.extend]
      | some x => simp [SLC.AffineThreshold.Chart.extend, SLC.AffineThreshold.Chart.vector,
          LinearEquiv.refl_apply, Pi.single_apply, eq_comm]
    rcases r with _ | r <;> rcases v with _ | v
    · simp [hstep_none, Formula.depth, SLC.AffineThreshold.Loop.lift,
        SLC.AffineThreshold.Loop.sndL, Nat.one_le_two_pow]
    · simp [hstep_some, Formula.depth, SLC.AffineThreshold.Loop.lift,
        SLC.AffineThreshold.Loop.sndL, Nat.one_le_two_pow]
    · simp only [hstep_none, Formula.depth, SLC.AffineThreshold.Loop.lift,
        SLC.AffineThreshold.Loop.homogenizedGuard, LinearMap.sub_apply, LinearMap.comp_apply,
        SLC.AffineThreshold.Loop.fstL, SLC.AffineThreshold.Loop.sndL, LinearMap.smul_apply,
        smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, map_zero, mul_one, zero_sub]
      have hb' := hb_perm (Fintype.equivFin (F.schedule (firstPrimes s)).Row r)
      simpa [compilePeriodicPerm, RatLoopData.ofLoop, SLC.AffineThreshold.Loop.numbered,
        Equiv.symm_apply_apply] using hb'
    · simp only [hstep_some, Formula.depth, SLC.AffineThreshold.Loop.lift,
        SLC.AffineThreshold.Loop.homogenizedGuard, LinearMap.sub_apply, LinearMap.comp_apply,
        SLC.AffineThreshold.Loop.fstL, SLC.AffineThreshold.Loop.sndL, LinearMap.smul_apply,
        smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, mul_zero, sub_zero]
      have hG' := hG_perm (Fintype.equivFin (F.schedule (firstPrimes s)).Row r)
        (Fintype.equivFin (F.schedule (firstPrimes s)).Vars v)
      simp only [compilePeriodicPerm, RatLoopData.ofLoop, SLC.AffineThreshold.Loop.numbered,
        LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_toLinearMap,
        Matrix.of_apply] at hG'
      rw [chart_number_symm_single] at hG'
      simpa [Equiv.symm_apply_apply, SLC.AffineThreshold.Chart.vector,
        LinearEquiv.refl_symm, LinearEquiv.refl_apply] using hG'
  have hb_jor : ∀ i,
      ((compilePeriodicJordan F).b i).num.natAbs ≤ 2 ^ B ∧
      ((compilePeriodicJordan F).b i).den ≤ 2 ^ B := by
    intro i
    have hb0 : (compilePeriodicJordan F).b i =
        (F.depth (firstPrimes s) ℚ).b ((Fintype.equivFin (Option S.Row)).symm i) := rfl
    rw [hb0]
    cases (Fintype.equivFin (Option S.Row)).symm i with
    | none => exact h01_B _ (Or.inr (Or.inl rfl))
    | some r => exact h01_B _ (Or.inl rfl)
  have hjor_len := length_encodeRatLoopInstance_le (compilePeriodicJordan F)
    hN_OV hN_OR hk_lt hF_jor hu_jor hG_jor hb_jor
  refine ⟨hperm_len.trans ?_, hjor_len.trans ?_⟩
  all_goals
    rw [periodicCompiledSizePoly, Polynomial.eval_comp]
    apply monotone_eval_nat ratLoopSizePoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    omega

/-- Satisfiable dummy 3-SAT formula `F₁ : Formula 1 0` (1 variable, 0 clauses), used for `s = 0, c = 0`. -/
def dummyTrueFormula : Periodic.Formula 1 0 where
  var j _ := Fin.elim0 j
  goal j _ := Fin.elim0 j

theorem dummyTrueFormula_sat : dummyTrueFormula.Satisfiable :=
  ⟨fun _ => true, fun j => Fin.elim0 j⟩

/-- Unsatisfiable dummy 3-SAT formula `F₀ : Formula 1 2` (`x₀ = true` and `x₀ = false`). -/
def dummyFalseFormula : Periodic.Formula 1 2 where
  var _ _ := 0
  goal j _ := if j.val = 0 then true else false

theorem dummyFalseFormula_unsat : ¬ dummyFalseFormula.Satisfiable := by
  rintro ⟨x, hx⟩
  obtain ⟨l₀, hl₀⟩ := hx 0
  obtain ⟨l₁, hl₁⟩ := hx 1
  simp only [dummyFalseFormula] at hl₀ hl₁
  have h1 : x 0 = true := hl₀
  have h2 : x 0 = false := hl₁
  simp [h1] at h2

/-- **Proposition 55 (`NPHard` and `CoNPHard`)**:
Reducing `threeSATLang` in polynomial time yields `NPHard` for `permAffineTimeLang K`
and `jordanAffineDepthLang K` (and `affineTimeLang K` / `affineDepthLang K`), and
`CoNPHard` for their complements `permAffinePathLang K`, `co (permAffineTimeLang K)`,
`jordanAffineNotDepthLang K`, and `co (jordanAffineDepthLang K)` over both `ℚ` and `ℝ`,
with `{k, k + 1}` gaps on all compiled instances. -/
theorem prop55_npHard_coNPHard (M : CostModel)
    (hNP : NPHard M threeSATLang)
    (g_perm g_jor : Word → Word)
    (p_perm p_jor : M.Program) (t_perm t_jor : ℕ → ℕ)
    (ht_perm : PolyTime t_perm) (ht_jor : PolyTime t_jor)
    (hc_perm : Computes M p_perm g_perm t_perm)
    (hc_jor : Computes M p_jor g_jor t_jor)
    (hg_perm_pos : ∀ {s c : ℕ} (F : Periodic.Formula s c), 1 ≤ s →
      g_perm (encodeFormula3SAT ⟨s, c, F⟩) =
        encodeRatLoopInstance ⟨Fintype.card (F.schedule (firstPrimes s)).Vars,
          Fintype.card (F.schedule (firstPrimes s)).Row,
          compilePeriodicPerm F, (firstPrimes s).total - 1⟩)
    (hg_perm_zero : ∀ (F : Periodic.Formula 0 0),
      g_perm (encodeFormula3SAT ⟨0, 0, F⟩) =
        encodeRatLoopInstance ⟨Fintype.card (dummyTrueFormula.schedule (firstPrimes 1)).Vars,
          Fintype.card (dummyTrueFormula.schedule (firstPrimes 1)).Row,
          compilePeriodicPerm dummyTrueFormula, (firstPrimes 1).total - 1⟩)
    (hg_perm_bad : ∀ x : Word, decodeFormula3SAT x = none →
      g_perm x =
        encodeRatLoopInstance ⟨Fintype.card (dummyFalseFormula.schedule (firstPrimes 1)).Vars,
          Fintype.card (dummyFalseFormula.schedule (firstPrimes 1)).Row,
          compilePeriodicPerm dummyFalseFormula, (firstPrimes 1).total - 1⟩)
    (hg_jor_pos : ∀ {s c : ℕ} (F : Periodic.Formula s c), 1 ≤ s →
      g_jor (encodeFormula3SAT ⟨s, c, F⟩) =
        encodeRatLoopInstance ⟨Fintype.card (Option (F.schedule (firstPrimes s)).Vars),
          Fintype.card (Option (F.schedule (firstPrimes s)).Row),
          compilePeriodicJordan F, (firstPrimes s).total - 1⟩)
    (hg_jor_zero : ∀ (F : Periodic.Formula 0 0),
      g_jor (encodeFormula3SAT ⟨0, 0, F⟩) =
        encodeRatLoopInstance
          ⟨Fintype.card (Option (dummyTrueFormula.schedule (firstPrimes 1)).Vars),
           Fintype.card (Option (dummyTrueFormula.schedule (firstPrimes 1)).Row),
           compilePeriodicJordan dummyTrueFormula, (firstPrimes 1).total - 1⟩)
    (hg_jor_bad : ∀ x : Word, decodeFormula3SAT x = none →
      g_jor x =
        encodeRatLoopInstance
          ⟨Fintype.card (Option (dummyFalseFormula.schedule (firstPrimes 1)).Vars),
           Fintype.card (Option (dummyFalseFormula.schedule (firstPrimes 1)).Row),
           compilePeriodicJordan dummyFalseFormula, (firstPrimes 1).total - 1⟩) :
    -- NP-hardness of permutation-matrix Time and Jordan-block Depth over ℚ and ℝ
    NPHard M (permAffineTimeLang ℚ) ∧
    NPHard M (permAffineTimeLang ℝ) ∧
    NPHard M (jordanAffineDepthLang ℚ) ∧
    NPHard M (jordanAffineDepthLang ℝ) ∧
    NPHard M (affineTimeLang ℚ) ∧
    NPHard M (affineTimeLang ℝ) ∧
    NPHard M (affineDepthLang ℚ) ∧
    NPHard M (affineDepthLang ℝ) ∧
    -- coNP-hardness of complements and explicit negative languages
    CoNPHard M (permAffinePathLang ℚ) ∧
    CoNPHard M (permAffinePathLang ℝ) ∧
    CoNPHard M (co (permAffineTimeLang ℚ)) ∧
    CoNPHard M (co (permAffineTimeLang ℝ)) ∧
    CoNPHard M (jordanAffineNotDepthLang ℚ) ∧
    CoNPHard M (jordanAffineNotDepthLang ℝ) ∧
    CoNPHard M (co (jordanAffineDepthLang ℚ)) ∧
    CoNPHard M (co (jordanAffineDepthLang ℝ)) ∧
    -- `{k, k + 1}` TimeGap and DepthGap on all compiled instances
    (∀ {s c : ℕ} (F : Periodic.Formula s c), 1 ≤ s →
      ((compilePeriodicPerm F).toLoop ℚ).TimeGap ((firstPrimes s).total - 1) ∧
      ((compilePeriodicPerm F).toLoop ℝ).TimeGap ((firstPrimes s).total - 1) ∧
      ((compilePeriodicJordan F).toLoop ℚ).DepthGap ((firstPrimes s).total - 1) ∧
      ((compilePeriodicJordan F).toLoop ℝ).DepthGap ((firstPrimes s).total - 1)) := by
  have hperm_eq : ∀ {s c : ℕ} (F : Periodic.Formula s c) (hs : 1 ≤ s)
      (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      (((compilePeriodicPerm F).toLoop K).Time ((firstPrimes s).total - 1) ↔ F.Satisfiable) ∧
      ((compilePeriodicPerm F).toLoop K).TimeGap ((firstPrimes s).total - 1) := by
    intro s c F hs K _ _ _
    have htr := ratLoopData_transfer
      (periodic_compatible (F.schedule (firstPrimes s)) ((firstPrimes s).total - 1) K)
      (Fintype.equivFin (F.schedule (firstPrimes s)).Vars).symm
      (Fintype.equivFin (F.schedule (firstPrimes s)).Row).symm
      ((firstPrimes s).total - 1)
    have hp55 := F.prop55 K hs
    exact ⟨htr.1.trans hp55.1, htr.2.1.mpr hp55.2.2.1⟩
  have hjor_eq : ∀ {s c : ℕ} (F : Periodic.Formula s c) (hs : 1 ≤ s)
      (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      (((compilePeriodicJordan F).toLoop K).Depth ((firstPrimes s).total - 1) ↔ F.Satisfiable) ∧
      ((compilePeriodicJordan F).toLoop K).DepthGap ((firstPrimes s).total - 1) := by
    intro s c F hs K _ _ _
    have htr := ratLoopData_transfer
      (compatible_lift
        (periodic_compatible (F.schedule (firstPrimes s)) ((firstPrimes s).total - 1) K))
      (Fintype.equivFin (Option (F.schedule (firstPrimes s)).Vars)).symm
      (Fintype.equivFin (Option (F.schedule (firstPrimes s)).Row)).symm
      ((firstPrimes s).total - 1)
    have hp55 := F.prop55 K hs
    exact ⟨htr.2.2.1.trans hp55.2.1, htr.2.2.2.mpr hp55.2.2.2.1⟩
  have hperm_red_core : ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ x : Word,
        (threeSATLang x ↔ permAffineTimeLang K (g_perm x)) ∧
        (threeSATLang x ↔ affineTimeLang K (g_perm x)) ∧
        (co threeSATLang x ↔ permAffinePathLang K (g_perm x)) := by
    intro K _ _ _ x
    cases hx : decodeFormula3SAT x with
    | none =>
      rw [hg_perm_bad x hx]
      have hts : ¬ threeSATLang x := by
        rintro ⟨s, c, F, hbad, _⟩; simp [hx] at hbad
      have htime : ¬ ((compilePeriodicPerm dummyFalseFormula).toLoop K).Time
          ((firstPrimes 1).total - 1) := by
        rw [(hperm_eq dummyFalseFormula le_rfl K).1]
        exact dummyFalseFormula_unsat
      have hpath : ((compilePeriodicPerm dummyFalseFormula).toLoop K).Path
          (((firstPrimes 1).total - 1) + 1) := by
        by_contra hp
        exact htime hp
      refine ⟨⟨fun h => absurd h hts, ?_⟩, ⟨fun h => absurd h hts, ?_⟩,
        ⟨fun _ => ⟨_, _, compilePeriodicPerm dummyFalseFormula, (firstPrimes 1).total - 1,
          decodeRatLoopInstance_encodeRatLoopInstance _ _,
          compilePeriodicPerm_isPerm dummyFalseFormula, hpath⟩,
        fun _ => hts⟩⟩
      · rintro ⟨n, r, D, k, hdec, _, ht⟩
        rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
        cases Option.some.inj hdec
        exact absurd ht htime
      · rintro ⟨n, r, D, k, hdec, ht⟩
        rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
        cases Option.some.inj hdec
        exact absurd ht htime
    | some X =>
      rcases X with ⟨s, c, F⟩
      have hx_eq := (decodeFormula3SAT_eq_some_iff x ⟨s, c, F⟩).mp hx
      have hsat_x : threeSATLang (encodeFormula3SAT ⟨s, c, F⟩) ↔ F.Satisfiable := by
        constructor
        · rintro ⟨s', c', F', hdec, hsat⟩
          rw [decodeFormula3SAT_encodeFormula3SAT] at hdec
          cases Option.some.inj hdec
          exact hsat
        · intro hsat
          exact ⟨s, c, F, decodeFormula3SAT_encodeFormula3SAT F, hsat⟩
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · cases c with
        | zero =>
          rw [hx_eq, hg_perm_zero F]
          have hF0 : F.Satisfiable := ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
          have htime : ((compilePeriodicPerm dummyTrueFormula).toLoop K).Time
              ((firstPrimes 1).total - 1) :=
            (hperm_eq dummyTrueFormula le_rfl K).1.mpr dummyTrueFormula_sat
          have hpath : ¬ ((compilePeriodicPerm dummyTrueFormula).toLoop K).Path
              (((firstPrimes 1).total - 1) + 1) := htime
          refine ⟨?_, ?_, ?_⟩
          · rw [hsat_x]
            constructor
            · intro _
              exact ⟨_, _, compilePeriodicPerm dummyTrueFormula, (firstPrimes 1).total - 1,
                decodeRatLoopInstance_encodeRatLoopInstance _ _,
                compilePeriodicPerm_isPerm dummyTrueFormula, htime⟩
            · intro _; exact hF0
          · rw [hsat_x]
            constructor
            · intro _
              exact ⟨_, _, compilePeriodicPerm dummyTrueFormula, (firstPrimes 1).total - 1,
                decodeRatLoopInstance_encodeRatLoopInstance _ _, htime⟩
            · intro _; exact hF0
          · rw [mem_co, hsat_x]
            constructor
            · intro hbad; exact absurd hF0 hbad
            · rintro ⟨n, r, D, k, hdec, _, hp⟩
              rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
              cases Option.some.inj hdec
              exact absurd hp hpath
        | succ c' => exact Fin.elim0 (F.var ⟨0, Nat.zero_lt_succ c'⟩ 0)
      · rw [hx_eq, hg_perm_pos F hs]
        have hpeq := (hperm_eq F hs K).1
        refine ⟨?_, ?_, ?_⟩
        · rw [hsat_x]
          constructor
          · intro hsat
            exact ⟨_, _, compilePeriodicPerm F, (firstPrimes s).total - 1,
              decodeRatLoopInstance_encodeRatLoopInstance _ _,
              compilePeriodicPerm_isPerm F, hpeq.mpr hsat⟩
          · rintro ⟨n, r, D, k, hdec, _, ht⟩
            rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
            cases Option.some.inj hdec
            exact hpeq.mp ht
        · rw [hsat_x]
          constructor
          · intro hsat
            exact ⟨_, _, compilePeriodicPerm F, (firstPrimes s).total - 1,
              decodeRatLoopInstance_encodeRatLoopInstance _ _, hpeq.mpr hsat⟩
          · rintro ⟨n, r, D, k, hdec, ht⟩
            rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
            cases Option.some.inj hdec
            exact hpeq.mp ht
        · rw [mem_co, hsat_x]
          constructor
          · intro hno
            refine ⟨_, _, compilePeriodicPerm F, (firstPrimes s).total - 1,
              decodeRatLoopInstance_encodeRatLoopInstance _ _,
              compilePeriodicPerm_isPerm F, ?_⟩
            by_contra ht
            exact hno (hpeq.mp ht)
          · rintro ⟨n, r, D, k, hdec, _, hp⟩
            rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
            cases Option.some.inj hdec
            exact fun hsat => (hpeq.mpr hsat) hp
  have hjor_red_core : ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
      ∀ x : Word,
        (threeSATLang x ↔ jordanAffineDepthLang K (g_jor x)) ∧
        (threeSATLang x ↔ affineDepthLang K (g_jor x)) ∧
        (co threeSATLang x ↔ jordanAffineNotDepthLang K (g_jor x)) := by
    intro K _ _ _ x
    cases hx : decodeFormula3SAT x with
    | none =>
      rw [hg_jor_bad x hx]
      have hts : ¬ threeSATLang x := by
        rintro ⟨s, c, F, hbad, _⟩; simp [hx] at hbad
      have hdep : ¬ ((compilePeriodicJordan dummyFalseFormula).toLoop K).Depth
          ((firstPrimes 1).total - 1) := by
        rw [(hjor_eq dummyFalseFormula le_rfl K).1]
        exact dummyFalseFormula_unsat
      refine ⟨⟨fun h => absurd h hts, ?_⟩, ⟨fun h => absurd h hts, ?_⟩,
        ⟨fun _ => ⟨_, _, compilePeriodicJordan dummyFalseFormula, (firstPrimes 1).total - 1,
          decodeRatLoopInstance_encodeRatLoopInstance _ _,
          compilePeriodicJordan_isJordan dummyFalseFormula, hdep⟩,
        fun _ => hts⟩⟩
      · rintro ⟨n, r, D, k, hdec, _, hd⟩
        rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
        cases Option.some.inj hdec
        exact absurd hd hdep
      · rintro ⟨n, r, D, k, hdec, hd⟩
        rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
        cases Option.some.inj hdec
        exact absurd hd hdep
    | some X =>
      rcases X with ⟨s, c, F⟩
      have hx_eq := (decodeFormula3SAT_eq_some_iff x ⟨s, c, F⟩).mp hx
      have hsat_x : threeSATLang (encodeFormula3SAT ⟨s, c, F⟩) ↔ F.Satisfiable := by
        constructor
        · rintro ⟨s', c', F', hdec, hsat⟩
          rw [decodeFormula3SAT_encodeFormula3SAT] at hdec
          cases Option.some.inj hdec
          exact hsat
        · intro hsat
          exact ⟨s, c, F, decodeFormula3SAT_encodeFormula3SAT F, hsat⟩
      rcases Nat.eq_zero_or_pos s with rfl | hs
      · cases c with
        | zero =>
          rw [hx_eq, hg_jor_zero F]
          have hF0 : F.Satisfiable := ⟨fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
          have hdep : ((compilePeriodicJordan dummyTrueFormula).toLoop K).Depth
              ((firstPrimes 1).total - 1) :=
            (hjor_eq dummyTrueFormula le_rfl K).1.mpr dummyTrueFormula_sat
          refine ⟨?_, ?_, ?_⟩
          · rw [hsat_x]
            constructor
            · intro _
              exact ⟨_, _, compilePeriodicJordan dummyTrueFormula, (firstPrimes 1).total - 1,
                decodeRatLoopInstance_encodeRatLoopInstance _ _,
                compilePeriodicJordan_isJordan dummyTrueFormula, hdep⟩
            · intro _; exact hF0
          · rw [hsat_x]
            constructor
            · intro _
              exact ⟨_, _, compilePeriodicJordan dummyTrueFormula, (firstPrimes 1).total - 1,
                decodeRatLoopInstance_encodeRatLoopInstance _ _, hdep⟩
            · intro _; exact hF0
          · rw [mem_co, hsat_x]
            constructor
            · intro hbad; exact absurd hF0 hbad
            · rintro ⟨n, r, D, k, hdec, _, hnd⟩
              rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
              cases Option.some.inj hdec
              exact absurd hdep hnd
        | succ c' => exact Fin.elim0 (F.var ⟨0, Nat.zero_lt_succ c'⟩ 0)
      · rw [hx_eq, hg_jor_pos F hs]
        have hjeq := (hjor_eq F hs K).1
        refine ⟨?_, ?_, ?_⟩
        · rw [hsat_x]
          constructor
          · intro hsat
            exact ⟨_, _, compilePeriodicJordan F, (firstPrimes s).total - 1,
              decodeRatLoopInstance_encodeRatLoopInstance _ _,
              compilePeriodicJordan_isJordan F, hjeq.mpr hsat⟩
          · rintro ⟨n, r, D, k, hdec, _, hd⟩
            rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
            cases Option.some.inj hdec
            exact hjeq.mp hd
        · rw [hsat_x]
          constructor
          · intro hsat
            exact ⟨_, _, compilePeriodicJordan F, (firstPrimes s).total - 1,
              decodeRatLoopInstance_encodeRatLoopInstance _ _, hjeq.mpr hsat⟩
          · rintro ⟨n, r, D, k, hdec, hd⟩
            rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
            cases Option.some.inj hdec
            exact hjeq.mp hd
        · rw [mem_co, hsat_x]
          constructor
          · intro hno
            exact ⟨_, _, compilePeriodicJordan F, (firstPrimes s).total - 1,
              decodeRatLoopInstance_encodeRatLoopInstance _ _,
              compilePeriodicJordan_isJordan F, fun hd => hno (hjeq.mp hd)⟩
          · rintro ⟨n, r, D, k, hdec, _, hnd⟩
            rw [decodeRatLoopInstance_encodeRatLoopInstance] at hdec
            cases Option.some.inj hdec
            exact fun hsat => hnd (hjeq.mpr hsat)
  have hco3SAT : CoNPHard M (co threeSATLang) := (coNPHard_co_iff_npHard M).mpr hNP
  have hnp_permQ : NPHard M (permAffineTimeLang ℚ) :=
    NPHard.of_reducible M hNP ⟨g_perm, p_perm, t_perm, ht_perm, hc_perm, fun x => (hperm_red_core ℚ x).1⟩
  have hnp_permR : NPHard M (permAffineTimeLang ℝ) :=
    NPHard.of_reducible M hNP ⟨g_perm, p_perm, t_perm, ht_perm, hc_perm, fun x => (hperm_red_core ℝ x).1⟩
  have hnp_jorQ : NPHard M (jordanAffineDepthLang ℚ) :=
    NPHard.of_reducible M hNP ⟨g_jor, p_jor, t_jor, ht_jor, hc_jor, fun x => (hjor_red_core ℚ x).1⟩
  have hnp_jorR : NPHard M (jordanAffineDepthLang ℝ) :=
    NPHard.of_reducible M hNP ⟨g_jor, p_jor, t_jor, ht_jor, hc_jor, fun x => (hjor_red_core ℝ x).1⟩
  have hnp_affTQ : NPHard M (affineTimeLang ℚ) :=
    NPHard.of_reducible M hNP ⟨g_perm, p_perm, t_perm, ht_perm, hc_perm, fun x => (hperm_red_core ℚ x).2.1⟩
  have hnp_affTR : NPHard M (affineTimeLang ℝ) :=
    NPHard.of_reducible M hNP ⟨g_perm, p_perm, t_perm, ht_perm, hc_perm, fun x => (hperm_red_core ℝ x).2.1⟩
  have hnp_affDQ : NPHard M (affineDepthLang ℚ) :=
    NPHard.of_reducible M hNP ⟨g_jor, p_jor, t_jor, ht_jor, hc_jor, fun x => (hjor_red_core ℚ x).2.1⟩
  have hnp_affDR : NPHard M (affineDepthLang ℝ) :=
    NPHard.of_reducible M hNP ⟨g_jor, p_jor, t_jor, ht_jor, hc_jor, fun x => (hjor_red_core ℝ x).2.1⟩
  have hco_pathQ : CoNPHard M (permAffinePathLang ℚ) :=
    CoNPHard.of_reducible M hco3SAT ⟨g_perm, p_perm, t_perm, ht_perm, hc_perm, fun x => (hperm_red_core ℚ x).2.2⟩
  have hco_pathR : CoNPHard M (permAffinePathLang ℝ) :=
    CoNPHard.of_reducible M hco3SAT ⟨g_perm, p_perm, t_perm, ht_perm, hc_perm, fun x => (hperm_red_core ℝ x).2.2⟩
  have hco_ndepQ : CoNPHard M (jordanAffineNotDepthLang ℚ) :=
    CoNPHard.of_reducible M hco3SAT ⟨g_jor, p_jor, t_jor, ht_jor, hc_jor, fun x => (hjor_red_core ℚ x).2.2⟩
  have hco_ndepR : CoNPHard M (jordanAffineNotDepthLang ℝ) :=
    CoNPHard.of_reducible M hco3SAT ⟨g_jor, p_jor, t_jor, ht_jor, hc_jor, fun x => (hjor_red_core ℝ x).2.2⟩
  refine ⟨hnp_permQ, hnp_permR, hnp_jorQ, hnp_jorR, hnp_affTQ, hnp_affTR, hnp_affDQ, hnp_affDR,
    hco_pathQ, hco_pathR,
    (coNPHard_co_iff_npHard M).mpr hnp_permQ, (coNPHard_co_iff_npHard M).mpr hnp_permR,
    hco_ndepQ, hco_ndepR,
    (coNPHard_co_iff_npHard M).mpr hnp_jorQ, (coNPHard_co_iff_npHard M).mpr hnp_jorR,
    fun F hs => ?_⟩
  exact ⟨(hperm_eq F hs ℚ).2, (hperm_eq F hs ℝ).2, (hjor_eq F hs ℚ).2, (hjor_eq F hs ℝ).2⟩

end Prop55

/-! ## 4. Corollary 64: Single-Start Deterministic Affine Orbit Ranking ↔ Positivity -/

section Corollary64

open SLC.SingleOrbit SLC.Reachable SLC.Ranking

/-- Canonical binary serializer for `(Σ n m : ℕ, SingleOrbit.Integral n m × Vec n)`. -/
def encodeSingleOrbit (X : Σ n m : ℕ, SingleOrbit.Integral n m × Vec n) : Word :=
  let n := X.1
  let m := X.2.1
  let P := X.2.2.1
  let x := X.2.2.2
  pair (unary n)
    (pair (unary m)
      (pair (encodeFinMatrix encodeInt P.A)
        (pair (encodeFinVec encodeInt P.u)
          (pair (encodeFinMatrix encodeRat P.G)
            (pair (encodeFinVec encodeRat P.b)
              (encodeFinVec encodeInt x))))))

/-- Total inverse decoder for `encodeSingleOrbit`. -/
def decodeSingleOrbit (w : Word) : Option (Σ n m : ℕ, SingleOrbit.Integral n m × Vec n) :=
  match unpair w with
  | some (wn, r1) =>
    match decodeUnary wn, unpair r1 with
    | some n, some (wm, r2) =>
      match decodeUnary wm, unpair r2 with
      | some m, some (wA, r3) =>
        match decodeFinMatrix decodeInt n n wA, unpair r3 with
        | some A, some (wu, r4) =>
          match decodeFinVec decodeInt n wu, unpair r4 with
          | some u, some (wG, r5) =>
            match decodeFinMatrix decodeRat m n wG, unpair r5 with
            | some G, some (wb, wx) =>
              match decodeFinVec decodeRat m wb, decodeFinVec decodeInt n wx with
              | some b, some x => some ⟨n, m, ⟨A, u, G, b⟩, x⟩
              | _, _ => none
            | _, _ => none
          | _, _ => none
        | _, _ => none
      | _, _ => none
    | _, _ => none
  | none => none

@[simp] theorem decodeSingleOrbit_encodeSingleOrbit {n m : ℕ}
    (P : SingleOrbit.Integral n m) (x : Vec n) :
    decodeSingleOrbit (encodeSingleOrbit ⟨n, m, P, x⟩) = some ⟨n, m, P, x⟩ := by
  cases P with
  | mk A u G b =>
    unfold decodeSingleOrbit encodeSingleOrbit
    simp only [unpair_pair, decodeUnary_unary,
      decodeFinMatrix_encodeFinMatrix decodeInt_encodeInt,
      decodeFinVec_encodeFinVec decodeInt_encodeInt,
      decodeFinMatrix_encodeFinMatrix decodeRat_encodeRat,
      decodeFinVec_encodeFinVec decodeRat_encodeRat]

theorem decodeSingleOrbit_eq_some_iff (w : Word)
    (X : Σ n m : ℕ, SingleOrbit.Integral n m × Vec n) :
    decodeSingleOrbit w = some X ↔ w = encodeSingleOrbit X := by
  constructor
  · intro hw
    unfold decodeSingleOrbit at hw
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
              rcases p2 with ⟨wA, r3⟩
              simp only [hdm, hu2] at hw
              cases hdA : decodeFinMatrix decodeInt n n wA with
              | none => simp [hdA] at hw
              | some A =>
                cases hu3 : unpair r3 with
                | none => simp [hdA, hu3] at hw
                | some p3 =>
                  rcases p3 with ⟨wu, r4⟩
                  simp only [hdA, hu3] at hw
                  cases hdu : decodeFinVec decodeInt n wu with
                  | none => simp [hdu] at hw
                  | some u =>
                    cases hu4 : unpair r4 with
                    | none => simp [hdu, hu4] at hw
                    | some p4 =>
                      rcases p4 with ⟨wG, r5⟩
                      simp only [hdu, hu4] at hw
                      cases hdG : decodeFinMatrix decodeRat m n wG with
                      | none => simp [hdG] at hw
                      | some G =>
                        cases hu5 : unpair r5 with
                        | none => simp [hdG, hu5] at hw
                        | some p5 =>
                          rcases p5 with ⟨wb, wx⟩
                          simp only [hdG, hu5] at hw
                          cases hdb : decodeFinVec decodeRat m wb with
                          | none => simp [hdb] at hw
                          | some b =>
                            cases hdx : decodeFinVec decodeInt n wx with
                            | none => simp [hdb, hdx] at hw
                            | some x =>
                              simp only [hdb, hdx, Option.some.injEq] at hw
                              subst hw
                              rw [pair_of_unpair hu0, pair_of_unpair hu1, pair_of_unpair hu2,
                                pair_of_unpair hu3, pair_of_unpair hu4, pair_of_unpair hu5,
                                (decodeUnary_eq_some_iff wn n).mp hdn,
                                (decodeUnary_eq_some_iff wm m).mp hdm,
                                (decodeFinMatrix_eq_some_iff decodeInt_eq_some_iff n n wA A).mp hdA,
                                (decodeFinVec_eq_some_iff decodeInt_eq_some_iff n wu u).mp hdu,
                                (decodeFinMatrix_eq_some_iff decodeRat_eq_some_iff m n wG G).mp hdG,
                                (decodeFinVec_eq_some_iff decodeRat_eq_some_iff m wb b).mp hdb,
                                (decodeFinVec_eq_some_iff decodeInt_eq_some_iff n wx x).mp hdx]
                              rfl
  · rintro rfl
    exact decodeSingleOrbit_encodeSingleOrbit X.2.2.1 X.2.2.2

theorem encodeSingleOrbit_injective : Function.Injective encodeSingleOrbit := by
  rintro ⟨n₁, m₁, P₁, x₁⟩ ⟨n₂, m₂, P₂, x₂⟩ h
  have hd := congrArg decodeSingleOrbit h
  simpa using hd

/-- Canonical binary serializer for `(Σ n : ℕ, SingleOrbit.Query n)`. -/
def encodePositivityQuery (X : Σ n : ℕ, SingleOrbit.Query n) : Word :=
  pair (unary X.1)
    (pair (encodeFinMatrix encodeInt X.2.M)
      (pair (encodeFinVec encodeInt X.2.a) (encodeFinVec encodeInt X.2.v)))

/-- Total inverse decoder for `encodePositivityQuery`. -/
def decodePositivityQuery (w : Word) : Option (Σ n : ℕ, SingleOrbit.Query n) :=
  match unpair w with
  | some (wn, r1) =>
    match decodeUnary wn, unpair r1 with
    | some n, some (wM, r2) =>
      match decodeFinMatrix decodeInt n n wM, unpair r2 with
      | some M, some (wa, wv) =>
        match decodeFinVec decodeInt n wa, decodeFinVec decodeInt n wv with
        | some a, some v => some ⟨n, ⟨M, a, v⟩⟩
        | _, _ => none
      | _, _ => none
    | _, _ => none
  | none => none

@[simp] theorem decodePositivityQuery_encodePositivityQuery {n : ℕ} (Q : SingleOrbit.Query n) :
    decodePositivityQuery (encodePositivityQuery ⟨n, Q⟩) = some ⟨n, Q⟩ := by
  cases Q with
  | mk M a v =>
    unfold decodePositivityQuery encodePositivityQuery
    simp only [unpair_pair, decodeUnary_unary,
      decodeFinMatrix_encodeFinMatrix decodeInt_encodeInt,
      decodeFinVec_encodeFinVec decodeInt_encodeInt]

theorem decodePositivityQuery_eq_some_iff (w : Word) (X : Σ n : ℕ, SingleOrbit.Query n) :
    decodePositivityQuery w = some X ↔ w = encodePositivityQuery X := by
  constructor
  · intro hw
    unfold decodePositivityQuery at hw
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
          rcases p1 with ⟨wM, r2⟩
          simp only [hdn, hu1] at hw
          cases hdM : decodeFinMatrix decodeInt n n wM with
          | none => simp [hdM] at hw
          | some M =>
            cases hu2 : unpair r2 with
            | none => simp [hdM, hu2] at hw
            | some p2 =>
              rcases p2 with ⟨wa, wv⟩
              simp only [hdM, hu2] at hw
              cases hda : decodeFinVec decodeInt n wa with
              | none => simp [hda] at hw
              | some a =>
                cases hdv : decodeFinVec decodeInt n wv with
                | none => simp [hda, hdv] at hw
                | some v =>
                  simp only [hda, hdv, Option.some.injEq] at hw
                  subst hw
                  rw [pair_of_unpair hu0, pair_of_unpair hu1, pair_of_unpair hu2,
                    (decodeUnary_eq_some_iff wn n).mp hdn,
                    (decodeFinMatrix_eq_some_iff decodeInt_eq_some_iff n n wM M).mp hdM,
                    (decodeFinVec_eq_some_iff decodeInt_eq_some_iff n wa a).mp hda,
                    (decodeFinVec_eq_some_iff decodeInt_eq_some_iff n wv v).mp hdv]
                  rfl
  · rintro rfl
    exact decodePositivityQuery_encodePositivityQuery X.2

theorem encodePositivityQuery_injective : Function.Injective encodePositivityQuery := by
  rintro ⟨n₁, Q₁⟩ ⟨n₂, Q₂⟩ h
  have hd := congrArg decodePositivityQuery h
  simpa using hd

/-! ### Serialized Languages & Domain Equivalence (`ℤ = ℚ = ℝ`) -/

/-- Serialized integer single-start affine orbit ranking language. -/
def singleOrbitRankedIntLang : Lang :=
  fun w => ∃ (n m : ℕ) (P : SingleOrbit.Integral n m) (x : Vec n),
    decodeSingleOrbit w = some ⟨n, m, P, x⟩ ∧ HasDepth (edges P.step {x})

/-- Serialized rational single-start affine orbit ranking language. -/
def singleOrbitRankedRatLang : Lang :=
  fun w => ∃ (n m : ℕ) (P : SingleOrbit.Integral n m) (x : Vec n),
    decodeSingleOrbit w = some ⟨n, m, P, x⟩ ∧ Ranked (reached P.loop (liftZ x))

/-- Serialized real single-start affine orbit ranking language. -/
def singleOrbitRankedRealLang : Lang :=
  fun w => ∃ (n m : ℕ) (P : SingleOrbit.Integral n m) (x : Vec n),
    decodeSingleOrbit w = some ⟨n, m, P, x⟩ ∧ Ranked (realEdges P.loop (liftZ x))

/-- Serialized Positivity language for integer matrix-power linear recurrences. -/
def positivityLang : Lang :=
  fun w => ∃ (n : ℕ) (Q : SingleOrbit.Query n),
    decodePositivityQuery w = some ⟨n, Q⟩ ∧ Q.Positive

/-- **Corollary 64 (Domain Equivalence)**:
On single-start integral affine orbits, integer, rational, and real ranking agree. -/
theorem corollary64_domain_equiv :
    singleOrbitRankedIntLang = singleOrbitRankedRatLang ∧
    singleOrbitRankedIntLang = singleOrbitRankedRealLang := by
  constructor <;> funext w <;> apply propext <;> constructor <;>
    rintro ⟨n, m, P, x, hdec, h⟩
  · exact ⟨n, m, P, x, hdec, (P.agree x).1.mp h⟩
  · exact ⟨n, m, P, x, hdec, (P.agree x).1.mpr h⟩
  · exact ⟨n, m, P, x, hdec, (P.agree x).2.mp h⟩
  · exact ⟨n, m, P, x, hdec, (P.agree x).2.mpr h⟩

/-! ### Bit-Width Bounds & Both Directions of Corollary 64 -/

/-- Explicit `Polynomial ℕ` bound on `(encodeSingleOrbit ⟨n, m, P, x⟩).length`
when `n, m ≤ N` and all integer/rational entries have parts `≤ 2 ^ B`. -/
noncomputable def singleOrbitSizePoly : Polynomial ℕ :=
  let matInt := Polynomial.X * (Polynomial.C 2 * (Polynomial.X *
    (Polynomial.C 2 * (Polynomial.X + Polynomial.C 2) + Polynomial.C 2)) + Polynomial.C 2)
  let vecInt := Polynomial.X * (Polynomial.C 2 * (Polynomial.X + Polynomial.C 2) + Polynomial.C 2)
  let matRat := Polynomial.X * (Polynomial.C 2 * (Polynomial.X *
    (Polynomial.C 2 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 7) + Polynomial.C 2)) +
    Polynomial.C 2)
  let vecRat := Polynomial.X * (Polynomial.C 2 * (Polynomial.C 3 * Polynomial.X + Polynomial.C 7) +
    Polynomial.C 2)
  Polynomial.C 4 * Polynomial.X + Polynomial.C 2 * matInt + Polynomial.C 2 * vecInt +
    Polynomial.C 2 * matRat + Polynomial.C 2 * vecRat + vecInt + Polynomial.C 12

theorem length_encodeSingleOrbit_le {n m N B : ℕ}
    (P : SingleOrbit.Integral n m) (x : Vec n)
    (hn : n ≤ N) (hm : m ≤ N)
    (hA : ∀ i j, (P.A i j).natAbs ≤ 2 ^ B)
    (hu : ∀ i, (P.u i).natAbs ≤ 2 ^ B)
    (hG : ∀ i j, (P.G i j).num.natAbs ≤ 2 ^ B ∧ (P.G i j).den ≤ 2 ^ B)
    (hb : ∀ i, (P.b i).num.natAbs ≤ 2 ^ B ∧ (P.b i).den ≤ 2 ^ B)
    (hx : ∀ i, (x i).natAbs ≤ 2 ^ B) :
    (encodeSingleOrbit ⟨n, m, P, x⟩).length ≤ singleOrbitSizePoly.eval (N + B) := by
  set M := N + B
  have hnM : n ≤ M := hn.trans (Nat.le_add_right _ _)
  have hmM : m ≤ M := hm.trans (Nat.le_add_right _ _)
  have hBM : B ≤ M := Nat.le_add_left _ _
  have hA_len : (encodeFinMatrix encodeInt P.A).length ≤
      M * (2 * (M * (2 * (M + 2) + 2)) + 2) := by
    refine (length_encodeFinMatrix_le (B := B + 2) fun i j =>
      length_encodeInt_le_of_le (hA i j)).trans ?_
    exact Nat.mul_le_mul hnM (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul hnM (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (by omega)) 2))) 2)
  have hu_len : (encodeFinVec encodeInt P.u).length ≤ M * (2 * (M + 2) + 2) := by
    refine (length_encodeFinVec_le (B := B + 2) fun i =>
      length_encodeInt_le_of_le (hu i)).trans ?_
    exact Nat.mul_le_mul hnM (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (by omega)) 2)
  have hG_len : (encodeFinMatrix encodeRat P.G).length ≤
      M * (2 * (M * (2 * (3 * M + 7) + 2)) + 2) := by
    refine (length_encodeFinMatrix_le (B := 3 * B + 7) fun i j =>
      length_encodeRat_le_of_parts (hG i j).1 (hG i j).2).trans ?_
    exact Nat.mul_le_mul hmM (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul hnM (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (by omega)) 2))) 2)
  have hb_len : (encodeFinVec encodeRat P.b).length ≤ M * (2 * (3 * M + 7) + 2) := by
    refine (length_encodeFinVec_le (B := 3 * B + 7) fun i =>
      length_encodeRat_le_of_parts (hb i).1 (hb i).2).trans ?_
    exact Nat.mul_le_mul hmM (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (by omega)) 2)
  have hx_len : (encodeFinVec encodeInt x).length ≤ M * (2 * (M + 2) + 2) := by
    refine (length_encodeFinVec_le (B := B + 2) fun i =>
      length_encodeInt_le_of_le (hx i)).trans ?_
    exact Nat.mul_le_mul hnM (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (by omega)) 2)
  have htot : (encodeSingleOrbit ⟨n, m, P, x⟩).length =
      2 * n + 2 + (2 * m + 2 + (2 * (encodeFinMatrix encodeInt P.A).length + 2 +
        (2 * (encodeFinVec encodeInt P.u).length + 2 +
          (2 * (encodeFinMatrix encodeRat P.G).length + 2 +
            (2 * (encodeFinVec encodeRat P.b).length + 2 + (encodeFinVec encodeInt x).length))))) := by
    unfold encodeSingleOrbit
    simp only [length_pair, length_unary]
  simp only [singleOrbitSizePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  dsimp only [M] at *
  omega

/-- Explicit `Polynomial ℕ` bound on `(encodePositivityQuery ⟨n, Q⟩).length`
when `n ≤ N` and all entries have `natAbs ≤ 2 ^ B`. -/
noncomputable def positivityQuerySizePoly : Polynomial ℕ :=
  let matInt := Polynomial.X * (Polynomial.C 2 * (Polynomial.X *
    (Polynomial.C 2 * (Polynomial.X + Polynomial.C 2) + Polynomial.C 2)) + Polynomial.C 2)
  let vecInt := Polynomial.X * (Polynomial.C 2 * (Polynomial.X + Polynomial.C 2) + Polynomial.C 2)
  Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * matInt + Polynomial.C 3 * vecInt + Polynomial.C 6

theorem length_encodePositivityQuery_le {n N B : ℕ} (Q : SingleOrbit.Query n)
    (hn : n ≤ N)
    (hM : ∀ i j, (Q.M i j).natAbs ≤ 2 ^ B)
    (ha : ∀ i, (Q.a i).natAbs ≤ 2 ^ B)
    (hv : ∀ i, (Q.v i).natAbs ≤ 2 ^ B) :
    (encodePositivityQuery ⟨n, Q⟩).length ≤ positivityQuerySizePoly.eval (N + B) := by
  set M := N + B
  have hnM : n ≤ M := hn.trans (Nat.le_add_right _ _)
  have hBM : B ≤ M := Nat.le_add_left _ _
  have hM_len : (encodeFinMatrix encodeInt Q.M).length ≤
      M * (2 * (M * (2 * (M + 2) + 2)) + 2) := by
    refine (length_encodeFinMatrix_le (B := B + 2) fun i j =>
      length_encodeInt_le_of_le (hM i j)).trans ?_
    exact Nat.mul_le_mul hnM (Nat.add_le_add_right (Nat.mul_le_mul_left 2
      (Nat.mul_le_mul hnM (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (by omega)) 2))) 2)
  have ha_len : (encodeFinVec encodeInt Q.a).length ≤ M * (2 * (M + 2) + 2) := by
    refine (length_encodeFinVec_le (B := B + 2) fun i =>
      length_encodeInt_le_of_le (ha i)).trans ?_
    exact Nat.mul_le_mul hnM (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (by omega)) 2)
  have hv_len : (encodeFinVec encodeInt Q.v).length ≤ M * (2 * (M + 2) + 2) := by
    refine (length_encodeFinVec_le (B := B + 2) fun i =>
      length_encodeInt_le_of_le (hv i)).trans ?_
    exact Nat.mul_le_mul hnM (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (by omega)) 2)
  have htot : (encodePositivityQuery ⟨n, Q⟩).length =
      2 * n + 2 + (2 * (encodeFinMatrix encodeInt Q.M).length + 2 +
        (2 * (encodeFinVec encodeInt Q.a).length + 2 + (encodeFinVec encodeInt Q.v).length)) := by
    unfold encodePositivityQuery
    simp only [length_pair, length_unary]
  simp only [positivityQuerySizePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  dsimp only [M] at *
  omega

theorem encodePositivityQuery_converse_bounds {n : ℕ} (Q : SingleOrbit.Query n) :
    let w := encodePositivityQuery ⟨n, Q⟩
    n ≤ w.length ∧
    (∀ i j, (Q.M i j).natAbs ≤ 2 ^ w.length) ∧
    (∀ i, (Q.a i).natAbs ≤ 2 ^ w.length) ∧
    (∀ i, (Q.v i).natAbs ≤ 2 ^ w.length) := by
  intro w
  have hn : n ≤ w.length := by
    simp only [w, encodePositivityQuery, length_pair, length_unary]; omega
  refine ⟨hn, fun i j => ?_, fun i => ?_, fun i => ?_⟩
  · have hm : (encodeFinMatrix encodeInt Q.M).length ≤ w.length := by
      simp only [w, encodePositivityQuery, length_pair]; omega
    exact (natAbs_lt_two_pow_encodeInt (Q.M i j)).le.trans
      (Nat.pow_le_pow_right (by decide) ((mem_length_le_encodeFinMatrix Q.M i j).trans hm))
  · have hm : (encodeFinVec encodeInt Q.a).length ≤ w.length := by
      simp only [w, encodePositivityQuery, length_pair]; omega
    exact (natAbs_lt_two_pow_encodeInt (Q.a i)).le.trans
      (Nat.pow_le_pow_right (by decide) ((mem_length_le_encodeFinVec Q.a i).trans hm))
  · have hm : (encodeFinVec encodeInt Q.v).length ≤ w.length := by
      simp only [w, encodePositivityQuery, length_pair]; omega
    exact (natAbs_lt_two_pow_encodeInt (Q.v i)).le.trans
      (Nat.pow_le_pow_right (by decide) ((mem_length_le_encodeFinVec Q.v i).trans hm))

theorem encodeSingleOrbit_converse_bounds {n m : ℕ}
    (P : SingleOrbit.Integral n m) (x : Vec n) :
    let w := encodeSingleOrbit ⟨n, m, P, x⟩
    n ≤ w.length ∧ m ≤ w.length ∧
    (∀ i j, (P.A i j).natAbs ≤ 2 ^ w.length) ∧
    (∀ i, (P.u i).natAbs ≤ 2 ^ w.length) ∧
    (∀ i j, (P.G i j).num.natAbs ≤ 2 ^ w.length ∧ (P.G i j).den ≤ 2 ^ w.length) ∧
    (∀ i, (P.b i).num.natAbs ≤ 2 ^ w.length ∧ (P.b i).den ≤ 2 ^ w.length) ∧
    (∀ i, (x i).natAbs ≤ 2 ^ w.length) := by
  intro w
  have hn : n ≤ w.length := by
    simp only [w, encodeSingleOrbit, length_pair, length_unary]; omega
  have hm : m ≤ w.length := by
    simp only [w, encodeSingleOrbit, length_pair, length_unary]; omega
  refine ⟨hn, hm, fun i j => ?_, fun i => ?_, fun i j => ?_, fun i => ?_, fun i => ?_⟩
  · have hA : (encodeFinMatrix encodeInt P.A).length ≤ w.length := by
      simp only [w, encodeSingleOrbit, length_pair]; omega
    exact (natAbs_lt_two_pow_encodeInt (P.A i j)).le.trans
      (Nat.pow_le_pow_right (by decide) ((mem_length_le_encodeFinMatrix P.A i j).trans hA))
  · have hu : (encodeFinVec encodeInt P.u).length ≤ w.length := by
      simp only [w, encodeSingleOrbit, length_pair]; omega
    exact (natAbs_lt_two_pow_encodeInt (P.u i)).le.trans
      (Nat.pow_le_pow_right (by decide) ((mem_length_le_encodeFinVec P.u i).trans hu))
  · have hG : (encodeFinMatrix encodeRat P.G).length ≤ w.length := by
      simp only [w, encodeSingleOrbit, length_pair]; omega
    have hle := (mem_length_le_encodeFinMatrix P.G i j).trans hG
    have hp := rat_parts_lt_two_pow_encodeRat (P.G i j)
    exact ⟨hp.1.le.trans (Nat.pow_le_pow_right (by decide) hle),
      hp.2.le.trans (Nat.pow_le_pow_right (by decide) hle)⟩
  · have hb : (encodeFinVec encodeRat P.b).length ≤ w.length := by
      simp only [w, encodeSingleOrbit, length_pair]; omega
    have hle := (mem_length_le_encodeFinVec P.b i).trans hb
    have hp := rat_parts_lt_two_pow_encodeRat (P.b i)
    exact ⟨hp.1.le.trans (Nat.pow_le_pow_right (by decide) hle),
      hp.2.le.trans (Nat.pow_le_pow_right (by decide) hle)⟩
  · have hx : (encodeFinVec encodeInt x).length ≤ w.length := by
      simp only [w, encodeSingleOrbit, length_pair]; omega
    exact (natAbs_lt_two_pow_encodeInt (x i)).le.trans
      (Nat.pow_le_pow_right (by decide) ((mem_length_le_encodeFinVec x i).trans hx))

/-- Explicit `Polynomial ℕ` bit-length bound for the reverse reduction
`Q ↦ (Q.clockLoop, Q.initial)` in Corollary 64. -/
noncomputable def corollary64ReverseSizePoly : Polynomial ℕ :=
  singleOrbitSizePoly.comp (Polynomial.C 2 * Polynomial.X + Polynomial.C 1)

theorem corollary64_reverse_polyBounded {n : ℕ} (Q : SingleOrbit.Query n) :
    (encodeSingleOrbit ⟨n + 1, 1, Q.clockLoop, Q.initial⟩).length ≤
      corollary64ReverseSizePoly.eval (encodePositivityQuery ⟨n, Q⟩).length := by
  obtain ⟨hn, hM, ha, hv⟩ := encodePositivityQuery_converse_bounds Q
  set wlen := (encodePositivityQuery ⟨n, Q⟩).length
  have h1_le : (1 : ℕ) ≤ 2 ^ wlen := Nat.one_le_two_pow
  have hA : ∀ i j, (Q.clockLoop.A i j).natAbs ≤ 2 ^ wlen := by
    intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Query.clockLoop, h1_le]
    · simp [Query.clockLoop]
    · simp [Query.clockLoop]
    · simpa [Query.clockLoop] using hM i' j'
  have hu : ∀ i, (Q.clockLoop.u i).natAbs ≤ 2 ^ wlen := by
    intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [Query.clockLoop, h1_le]
    · simp [Query.clockLoop]
  have hG : ∀ i j, (Q.clockLoop.G i j).num.natAbs ≤ 2 ^ wlen ∧
      (Q.clockLoop.G i j).den ≤ 2 ^ wlen := by
    intro i j
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp [Query.clockLoop, h1_le]
    · simpa [Query.clockLoop] using ⟨ha j', h1_le⟩
  have hb : ∀ i, (Q.clockLoop.b i).num.natAbs ≤ 2 ^ wlen ∧
      (Q.clockLoop.b i).den ≤ 2 ^ wlen := by
    intro i
    simp [Query.clockLoop, h1_le]
  have hx : ∀ i, (Q.initial i).natAbs ≤ 2 ^ wlen := by
    intro i
    refine Fin.cases ?_ (fun i' => ?_) i
    · simp [Query.initial, OrbitClock.start]
    · simpa [Query.initial, OrbitClock.start] using hv i'
  have hlen := length_encodeSingleOrbit_le Q.clockLoop Q.initial (N := wlen + 1) (B := wlen)
    (by omega) (by omega) hA hu hG hb hx
  refine hlen.trans ?_
  rw [corollary64ReverseSizePoly, Polynomial.eval_comp]
  apply monotone_eval_nat singleOrbitSizePoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  omega

/-- Trivial ranked `Integral 0 1` instance (guard `0 ≥ 1` infeasible) for malformed words. -/
def dummyRankedOrbit : SingleOrbit.Integral 0 1 where
  A := 0
  u := 0
  G := 0
  b := fun _ => 1

theorem dummyRankedOrbit_hasDepth : HasDepth (edges dummyRankedOrbit.step {0}) := by
  refine ⟨0, fun _ => ⟨0, 0⟩, fun p q hpq => ?_⟩
  have hg := hpq.2.1 ⟨0, Nat.zero_lt_one⟩
  simp [dummyRankedOrbit, Chain.row_apply] at hg
  exact absurd hg (by norm_num)

/-- **Corollary 64 (Reverse Polynomial-Time Reduction)**:
`co positivityLang` reduces in polynomial time to `singleOrbitRankedIntLang`,
`singleOrbitRankedRatLang`, and `singleOrbitRankedRealLang`. -/
theorem corollary64_reverse_polyReducible (M : CostModel)
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ (n : ℕ) (Q : SingleOrbit.Query n),
      g (encodePositivityQuery ⟨n, Q⟩) =
        encodeSingleOrbit ⟨n + 1, 1, Q.clockLoop, Q.initial⟩)
    (hg_bad : ∀ x : Word, decodePositivityQuery x = none →
      g x = encodeSingleOrbit ⟨0, 1, dummyRankedOrbit, 0⟩) :
    PolyReducible M (co positivityLang) singleOrbitRankedIntLang ∧
    PolyReducible M (co positivityLang) singleOrbitRankedRatLang ∧
    PolyReducible M (co positivityLang) singleOrbitRankedRealLang := by
  have hint : PolyReducible M (co positivityLang) singleOrbitRankedIntLang := by
    refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
    cases hx : decodePositivityQuery x with
    | none =>
      rw [mem_co, hg_bad x hx]
      have hno : ¬ positivityLang x := by
        rintro ⟨n, Q, hbad, _⟩; simp [hx] at hbad
      exact ⟨fun _ => ⟨0, 1, dummyRankedOrbit, 0,
        decodeSingleOrbit_encodeSingleOrbit dummyRankedOrbit 0, dummyRankedOrbit_hasDepth⟩,
        fun _ => hno⟩
    | some X =>
      rcases X with ⟨n, Q⟩
      have hx_eq := (decodePositivityQuery_eq_some_iff x ⟨n, Q⟩).mp hx
      rw [mem_co, hx_eq, hg_valid n Q]
      have hpos_iff : positivityLang (encodePositivityQuery ⟨n, Q⟩) ↔ Q.Positive := by
        constructor
        · rintro ⟨n', Q', hdec, hpos⟩
          rw [decodePositivityQuery_encodePositivityQuery] at hdec
          cases Option.some.inj hdec
          exact hpos
        · intro hpos
          exact ⟨n, Q, decodePositivityQuery_encodePositivityQuery Q, hpos⟩
      rw [hpos_iff, ← Q.reverse64.1]
      constructor
      · intro hd
        exact ⟨n + 1, 1, Q.clockLoop, Q.initial,
          decodeSingleOrbit_encodeSingleOrbit Q.clockLoop Q.initial, hd⟩
      · rintro ⟨n', m', P', x', hdec, hd⟩
        rw [decodeSingleOrbit_encodeSingleOrbit] at hdec
        cases Option.some.inj hdec
        exact hd
  refine ⟨hint, ?_, ?_⟩
  · simpa only [corollary64_domain_equiv.1] using hint
  · simpa only [corollary64_domain_equiv.2] using hint

/-- Construct a `SingleOrbit.Oracle n` from any boolean decider for `positivityLang`. -/
def oracleOfPositivityDecider (ask : Word → Bool)
    (hok : ∀ w, ask w = true ↔ positivityLang w) (n : ℕ) : SingleOrbit.Oracle n where
  ask Q := ask (encodePositivityQuery ⟨n, Q⟩)
  correct Q := by
    rw [hok]
    constructor
    · rintro ⟨n', Q', hdec, hpos⟩
      rw [decodePositivityQuery_encodePositivityQuery] at hdec
      cases Option.some.inj hdec
      exact hpos
    · intro hpos
      exact ⟨n, Q, decodePositivityQuery_encodePositivityQuery Q, hpos⟩

/-- Explicit `Polynomial ℕ` bit-length bound for the forward Positivity query
`SingleOrbit.query P.loop (liftZ x)` generated from `(P, x)` in Corollary 64. -/
noncomputable def corollary64ForwardSizePoly : Polynomial ℕ :=
  let dimPoly : Polynomial ℕ := (Polynomial.X + Polynomial.C 1) ^ 2
  let bitsPoly : Polynomial ℕ := Polynomial.X * dimPoly + Polynomial.X
  positivityQuerySizePoly.comp (dimPoly + bitsPoly)

/-- **Corollary 64 (Forward Query Polynomial Bounds & Oracle Equivalence)**:
For any `P : Integral n m` and `x : Vec n`, the forward Positivity query
`Q_fwd := SingleOrbit.query P.loop (liftZ x)` satisfies:
1. Only `1 ≤ (m + 1) * (n + 1)` Positivity query is generated, of dimension
   `(m + 1) * (n + 1) ≤ (w.length + 1) ^ 2`.
2. Its serialized bit-length is bounded by `corollary64ForwardSizePoly.eval w.length`.
3. Any decider `ask` for `positivityLang` solves `singleOrbitRankedIntLang w`,
   `singleOrbitRankedRatLang w`, and `singleOrbitRankedRealLang w` via `SingleOrbit.solve`. -/
theorem corollary64_forward_query_polyBounded {n m : ℕ}
    (P : SingleOrbit.Integral n m) (x : Vec n) :
    let w := encodeSingleOrbit ⟨n, m, P, x⟩
    let Q_fwd := SingleOrbit.query P.loop (liftZ x)
    (1 ≤ (m + 1) * (n + 1)) ∧
    ((m + 1) * (n + 1) ≤ (w.length + 1) ^ 2) ∧
    (encodePositivityQuery ⟨(m + 1) * (n + 1), Q_fwd⟩).length ≤
      corollary64ForwardSizePoly.eval w.length ∧
    (∀ (ask : Word → Bool) (hok : ∀ u, ask u = true ↔ positivityLang u),
      let O := oracleOfPositivityDecider ask hok ((m + 1) * (n + 1))
      (SingleOrbit.solve P.loop (liftZ x) O = true ↔ singleOrbitRankedIntLang w) ∧
      (SingleOrbit.solve P.loop (liftZ x) O = true ↔ singleOrbitRankedRatLang w) ∧
      (SingleOrbit.solve P.loop (liftZ x) O = true ↔ singleOrbitRankedRealLang w)) := by
  intro w Q_fwd
  obtain ⟨hn, hm, hA, hu, hG, hb, hx⟩ := encodeSingleOrbit_converse_bounds P x
  change n ≤ w.length at hn
  change m ≤ w.length at hm
  have h1_dim : 1 ≤ (m + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos m) (Nat.succ_pos n)
  have hdim_le : (m + 1) * (n + 1) ≤ (w.length + 1) ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
  have hM_den1 : ∀ ij : (Fin (m + 1) × Fin (n + 1)) × (Fin (m + 1) × Fin (n + 1)),
      (SingleOrbit.array (SLC.MarkovEmbed.shift (SLC.Markov.M P.loop) m) ij).den = 1 ∧
      (SingleOrbit.array (SLC.MarkovEmbed.shift (SLC.Markov.M P.loop) m) ij).num.natAbs ≤
        2 ^ w.length := by
    rintro ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩
    have h1_pow : (1 : ℕ) ≤ 2 ^ w.length := Nat.one_le_two_pow
    simp only [SingleOrbit.array, SLC.MarkovEmbed.shift, Matrix.of_apply]
    split
    · split
      · refine Fin.lastCases ?_ (fun i' => ?_) p2 <;> refine Fin.lastCases ?_ (fun j' => ?_) q2
        · simp [SLC.Markov.M, h1_pow]
        · simp [SLC.Markov.M]
        · simpa [SLC.Markov.M, Integral.loop, liftZ] using hu i'
        · simp only [SLC.Markov.M, Matrix.of_apply, Fin.snoc_castSucc, Integral.loop,
            LinearMap.coe_mk, AddHom.coe_mk]
          have hsum : (∑ j : Fin n, (P.A i' j : ℚ) * (Pi.single j' (1 : ℚ) : Fin n → ℚ) j) =
              (P.A i' j' : ℚ) := by
            rw [Finset.sum_eq_single j' (fun j _ hj => by simp [hj])
              (fun h => absurd (Finset.mem_univ j') h)]
            simp
          rw [hsum]
          simpa using hA i' j'
      · rw [Matrix.one_apply]
        split <;> simp [h1_pow]
    · simp
  have hv_den1 : ∀ ij : Fin (m + 1) × Fin (n + 1),
      (SLC.MarkovEmbed.active (0 : Fin (m + 1)) (SLC.Markov.aug (liftZ x)) ij).den = 1 ∧
      (SLC.MarkovEmbed.active (0 : Fin (m + 1)) (SLC.Markov.aug (liftZ x)) ij).num.natAbs ≤ 2 ^ w.length := by
    rintro ⟨b₀, i₀⟩
    simp only [SLC.MarkovEmbed.active]
    split
    · refine Fin.lastCases ?_ (fun i' => ?_) i₀
      · simp [SLC.Markov.aug, Nat.one_le_two_pow]
      · simpa [SLC.Markov.aug, liftZ] using hx i'
    · simp
  have hprod_M : SLC.Markov.productDen
      (SingleOrbit.array (SLC.MarkovEmbed.shift (SLC.Markov.M P.loop) m)) = 1 := by
    unfold SLC.Markov.productDen
    exact Finset.prod_eq_one fun ij _ => (hM_den1 ij).1
  have hprod_v : SLC.Markov.productDen (I := Fin (m + 1) × Fin (n + 1))
      (SLC.MarkovEmbed.active (0 : Fin (m + 1)) (SLC.Markov.aug (liftZ x))) = 1 := by
    unfold SLC.Markov.productDen
    exact Finset.prod_eq_one fun ij _ => (hv_den1 ij).1
  set B := w.length * ((w.length + 1) ^ 2) + w.length
  have hwB : w.length ≤ B := Nat.le_add_left _ _
  have hQ_M : ∀ i j, (Q_fwd.M i j).natAbs ≤ 2 ^ B := by
    intro i j
    have heq : Q_fwd.M i j =
        ⌊(SLC.Markov.productDen (SingleOrbit.array (SLC.MarkovEmbed.shift (SLC.Markov.M P.loop) m)) : ℚ) *
          SingleOrbit.array (SLC.MarkovEmbed.shift (SLC.Markov.M P.loop) m)
            (finProdFinEquiv.symm i, finProdFinEquiv.symm j)⌋ := rfl
    rw [heq, hprod_M, Nat.cast_one, one_mul]
    obtain ⟨hden, hnum⟩ := hM_den1 (finProdFinEquiv.symm i, finProdFinEquiv.symm j)
    have hq_int : SingleOrbit.array (SLC.MarkovEmbed.shift (SLC.Markov.M P.loop) m)
        (finProdFinEquiv.symm i, finProdFinEquiv.symm j) =
        ((SingleOrbit.array (SLC.MarkovEmbed.shift (SLC.Markov.M P.loop) m)
          (finProdFinEquiv.symm i, finProdFinEquiv.symm j)).num : ℚ) := by
      have := (Rat.num_div_den (SingleOrbit.array (SLC.MarkovEmbed.shift (SLC.Markov.M P.loop) m)
        (finProdFinEquiv.symm i, finProdFinEquiv.symm j))).symm
      rw [hden, Nat.cast_one, div_one] at this
      exact this
    rw [hq_int, Int.floor_intCast]
    exact hnum.trans (Nat.pow_le_pow_right (by decide) hwB)
  have hQ_v : ∀ i, (Q_fwd.v i).natAbs ≤ 2 ^ B := by
    intro i
    have heq : Q_fwd.v i =
        ⌊(SLC.Markov.productDen (SLC.MarkovEmbed.active 0 (SLC.Markov.aug (liftZ x))) : ℚ) *
          SLC.MarkovEmbed.active 0 (SLC.Markov.aug (liftZ x)) (finProdFinEquiv.symm i)⌋ := rfl
    rw [heq, hprod_v, Nat.cast_one, one_mul]
    obtain ⟨hden, hnum⟩ := hv_den1 (finProdFinEquiv.symm i)
    have hq_int : SLC.MarkovEmbed.active 0 (SLC.Markov.aug (liftZ x)) (finProdFinEquiv.symm i) =
        ((SLC.MarkovEmbed.active 0 (SLC.Markov.aug (liftZ x)) (finProdFinEquiv.symm i)).num : ℚ) := by
      have := (Rat.num_div_den
        (SLC.MarkovEmbed.active 0 (SLC.Markov.aug (liftZ x)) (finProdFinEquiv.symm i))).symm
      rw [hden, Nat.cast_one, div_one] at this
      exact this
    rw [hq_int, Int.floor_intCast]
    exact hnum.trans (Nat.pow_le_pow_right (by decide) hwB)
  have ha_fits : SLC.AffineThreshold.Level.Fits
      (SLC.MarkovEmbed.read (SingleOrbit.observe P.loop) 0) w.length := by
    rintro ⟨b₀, i₀⟩
    simp only [SLC.MarkovEmbed.read, SingleOrbit.observe, Matrix.of_apply]
    refine Fin.lastCases ?_ (fun b' => ?_) b₀
    · simp [Nat.one_le_two_pow]
    · simp only [Fin.lastCases_castSucc, SLC.Markov.W]
      refine Fin.lastCases ?_ (fun i' => ?_) i₀
      · simp only [Fin.snoc_last, Integral.loop, Rat.den_neg_eq_den, Rat.num_neg_eq_neg_num,
          Int.natAbs_neg]
        exact ⟨(hb b').2, (hb b').1⟩
      · simp only [Fin.snoc_castSucc, Integral.loop, Chain.row_apply]
        have hsum : (∑ j : Fin n, P.G b' j * (Pi.single i' (1 : ℚ) : Fin n → ℚ) j) = P.G b' i' := by
          rw [Finset.sum_eq_single i' (fun j _ hj => by simp [hj])
            (fun h => absurd (Finset.mem_univ i') h)]
          simp
        rw [hsum]
        exact ⟨(hG b' i').2, (hG b' i').1⟩
  have ha_prod_bits := SLC.AffineThreshold.Level.product_bits ha_fits
  have ha_card : Fintype.card (Fin (m + 1) × Fin (n + 1)) = (m + 1) * (n + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hQ_a : ∀ i, (Q_fwd.a i).natAbs ≤ 2 ^ B := by
    intro i
    let z := SLC.MarkovEmbed.read (SingleOrbit.observe P.loop) 0
    have heq : (Q_fwd.a i : ℚ) = (SLC.Markov.productDen z : ℚ) * z (finProdFinEquiv.symm i) :=
      SingleOrbit.cast_clear z (finProdFinEquiv.symm i)
    have habs := SLC.Markov.productDen_abs z (finProdFinEquiv.symm i)
    rw [← heq] at habs
    have hnat : ((Q_fwd.a i).natAbs : ℚ) ≤
        ((SLC.Markov.productDen z * SLC.Markov.heightOf z : ℕ) : ℚ) := by
      simpa [← Int.cast_abs, ← Nat.cast_natAbs] using habs
    have hle1 : (Q_fwd.a i).natAbs ≤ SLC.Markov.productDen z * SLC.Markov.heightOf z :=
      Nat.cast_le.mp hnat
    have hle2 : w.length * Fintype.card (Fin (m + 1) × Fin (n + 1)) + w.length ≤ B := by
      rw [ha_card]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left w.length hdim_le) w.length
    exact hle1.trans (ha_prod_bits.trans (Nat.pow_le_pow_right (by decide) hle2))
  have hlen := length_encodePositivityQuery_le Q_fwd hdim_le hQ_M hQ_a hQ_v
  have hpoly : (encodePositivityQuery ⟨(m + 1) * (n + 1), Q_fwd⟩).length ≤
      corollary64ForwardSizePoly.eval w.length := by
    refine hlen.trans ?_
    rw [corollary64ForwardSizePoly, Polynomial.eval_comp]
    apply monotone_eval_nat positivityQuerySizePoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, B]
    rfl
  refine ⟨h1_dim, hdim_le, hpoly, fun ask hok => ?_⟩
  let O := oracleOfPositivityDecider ask hok ((m + 1) * (n + 1))
  have hfwd_rat : SingleOrbit.solve P.loop (liftZ x) O = true ↔
      singleOrbitRankedRatLang w := by
    rw [SingleOrbit.solve_iff]
    constructor
    · intro h
      exact ⟨n, m, P, x, decodeSingleOrbit_encodeSingleOrbit P x, h⟩
    · rintro ⟨n', m', P', x', hdec, h⟩
      rw [decodeSingleOrbit_encodeSingleOrbit] at hdec
      cases Option.some.inj hdec
      exact h
  have hfwd_int : SingleOrbit.solve P.loop (liftZ x) O = true ↔
      singleOrbitRankedIntLang w := by
    rw [corollary64_domain_equiv.1]
    exact hfwd_rat
  have hfwd_real : SingleOrbit.solve P.loop (liftZ x) O = true ↔
      singleOrbitRankedRealLang w := by
    rw [← corollary64_domain_equiv.2]
    exact hfwd_int
  exact ⟨hfwd_int, hfwd_rat, hfwd_real⟩

end Corollary64

end SLC.Complexity.AlgebraicOrbits
