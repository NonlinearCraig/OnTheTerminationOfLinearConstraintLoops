import SLC.Paper.DecisionComplexity
import SLC.Paper.ComplexityClasses
import SLC.Paper.Theorem45Complete
import SLC.Paper.StackCodeSize
import SLC.Paper.Tiling
import SLC.Paper.BoundedGraphWidth
import SLC.Paper.Lemma30Complete
import SLC.Paper.Transfer

/-!
# Binary Threshold Serialization, Polynomial Bit Bounds, and Complexity Classifications

This module formalizes the serialized binary-threshold complexity theory for
Theorems 45 & 48, Lemma 46, and Corollary 49 on canonical self-delimiting
binary words (`Word = List Bool`):

1. **Serialized binary-threshold inputs & languages**:
   - `ThresholdInput := (Σ n r : ℕ, Rows n r) × ℕ`, `encodeThresholdInput`,
     and `decodeThresholdInput`, with round-trip, characterization, injectivity,
     and forward/converse bit-width bounds (`k < 2 ^ w.length`, `n, r ≤ w.length`,
     and entry bounds).
   - The binary-threshold languages `fieldRuntimeThresholdRatLang`,
     `fieldRuntimeThresholdRealLang`, `fieldDepthThresholdRatLang`,
     `fieldDepthThresholdRealLang`, `integerDepthThresholdLang`,
     `integerRuntimeThresholdLang`, `integerExactRuntimeLang`,
     `boundedIntegerRuntimeThresholdLang`, and `boundedDetRuntimeThresholdLang d r`,
     with domain equivalences `fieldRuntimeThresholdRatLang = fieldRuntimeThresholdRealLang`
     and `fieldDepthThresholdRatLang = fieldDepthThresholdRealLang`.
2. **Lemma 46 & Theorem 45 (`EXPTIME`-Hardness & `EXPTIME`-Completeness)**:
   - `lemma46_tape_payload_bits` wrapping `StackCode.tape_payload` in linear bit-length.
   - Explicit `Polynomial ℕ` bit-size bounds for `Theorem45.compileTime` and
     `Theorem45.compileDepth`, plus `theorem45_exptimeHard` and `theorem45_exptimeComplete`
     for all 5 `EXPTIME` threshold languages and the 9-variable runtime / 10-variable
     depth `{k, k + 1}` promise sublanguages.
3. **Theorem 48 (`Tiling` → `CoNEXPTIME`-Hardness & `CoNEXPTIME`-Completeness)**:
   - Canonical binary serializer `encodeTilingInstance` / `decodeTilingInstance`,
     explicit `Polynomial ℕ` bound `tiling48SizePoly`, `theorem48_coNEXPTIMEHard`,
     and `theorem48_coNEXPTIMEComplete` on `integerRuntimeThresholdLang`,
     `integerExactRuntimeLang`, and the 1-component `{k, k + 1}` promise sublanguage.
4. **Corollary 49 (`PSPACE`-Completeness of Bounded Integer Runtime & Thresholds)**:
   - Explicit `Polynomial ℕ` bounds `coordinateBitsPoly`, `cutoffBitsPoly`, and
     `corollary49SizePoly`, plus `corollary49_pspaceHard` and `corollary49_pspaceComplete`.
-/

namespace SLC.Complexity.Thresholds

open SLC.Complexity SLC.Complexity.Decision

/-! ## 1. Serialized Binary-Threshold Inputs & Languages -/

/-- A linear constraint loop paired with a natural binary threshold `(P, k)`. -/
abbrev ThresholdInput := (Σ n r : ℕ, Rows n r) × ℕ

/-- Canonical self-delimiting binary encoding of `(P, k)` with `k` in binary. -/
def encodeThresholdInput (X : ThresholdInput) : Word :=
  pair (encodePackedRows X.1) (encodeNat X.2)

/-- Total inverse decoder for `encodeThresholdInput`. -/
def decodeThresholdInput (w : Word) : Option ThresholdInput :=
  match unpair w with
  | some (wp, wk) =>
    match decodePackedRows wp, decodeNat wk with
    | some P, some k => some (P, k)
    | _, _ => none
  | none => none

@[simp] theorem decodeThresholdInput_encodeThresholdInput (X : ThresholdInput) :
    decodeThresholdInput (encodeThresholdInput X) = some X := by
  rcases X with ⟨⟨n, r, P⟩, k⟩
  unfold decodeThresholdInput encodeThresholdInput
  simp only [unpair_pair, decodePackedRows_encodePackedRows, decodeNat_encodeNat]

theorem decodeThresholdInput_eq_some_iff (w : Word) (X : ThresholdInput) :
    decodeThresholdInput w = some X ↔ w = encodeThresholdInput X := by
  constructor
  · intro hw
    unfold decodeThresholdInput at hw
    cases hu : unpair w with
    | none => simp [hu] at hw
    | some p =>
      rcases p with ⟨wp, wk⟩
      simp only [hu] at hw
      cases hdp : decodePackedRows wp with
      | none => simp [hdp] at hw
      | some P =>
        cases hdk : decodeNat wk with
        | none => simp [hdp, hdk] at hw
        | some k =>
          simp only [hdp, hdk, Option.some.injEq] at hw
          subst hw
          rw [pair_of_unpair hu, (decodePackedRows_eq_some_iff wp P).mp hdp,
            (decodeNat_eq_some_iff wk k).mp hdk]
          rfl
  · rintro rfl
    exact decodeThresholdInput_encodeThresholdInput X

theorem encodeThresholdInput_injective : Function.Injective encodeThresholdInput := by
  intro X Y h
  have hd := congrArg decodeThresholdInput h
  simpa using hd

theorem length_encodeThresholdInput_le {n r N b bk : ℕ} (P : Rows n r) (k : ℕ)
    (hn : n ≤ N) (hr : r ≤ N)
    (hA : ∀ i j, (P.A i j).natAbs < 2 ^ b)
    (hB : ∀ i j, (P.B i j).natAbs < 2 ^ b)
    (hc : ∀ i, (P.rhs i).natAbs < 2 ^ b)
    (hk : k < 2 ^ bk) :
    (encodeThresholdInput (⟨n, r, P⟩, k)).length ≤
      2 * packedRowsSizePoly.eval (N + b) + 2 + (bk + 1) := by
  have hp := length_encodePackedRows_le_poly P hn hr hA hB hc
  have hkl := length_encodeNat_le_of_lt hk
  unfold encodeThresholdInput
  simp only [length_pair]
  omega

private theorem box_height_mono {n r H₁ H₂ : ℕ} {P : Rows n r}
    (h : SLC.IntegerHull.Box.Height P H₁) (hle : H₁ ≤ H₂) :
    SLC.IntegerHull.Box.Height P H₂ :=
  fun i => ⟨(h i).1.trans hle, fun j => ((h i).2.1 j).trans hle,
    fun j => ((h i).2.2 j).trans hle⟩

/-- Converse bit-width bounds for `encodeThresholdInput`: all dimensions, the threshold `k`,
the entry magnitudes, and `IntegerLift.inputWidth` are bounded by `w.length`. -/
theorem encodeThresholdInput_converse_bounds {n r : ℕ} (P : Rows n r) (k : ℕ) :
    let w := encodeThresholdInput (⟨n, r, P⟩, k)
    k < 2 ^ w.length ∧
    (encodeNat k).length ≤ w.length ∧
    (encodePackedRows ⟨n, r, P⟩).length ≤ w.length ∧
    n ≤ w.length ∧ r ≤ w.length ∧ r < 2 ^ w.length ∧
    SLC.IntegerHull.Box.Height P (2 ^ w.length) ∧
    SLC.IntegerLift.inputWidth P ≤ 3 * w.length + 4 := by
  intro w
  have hlen : w.length =
      2 * (encodePackedRows ⟨n, r, P⟩).length + 2 + (encodeNat k).length := by
    simp [w, encodeThresholdInput, length_pair]
  have hkp : (encodeNat k).length ≤ w.length := by omega
  have hpp : (encodePackedRows ⟨n, r, P⟩).length ≤ w.length := by omega
  have hk2 : k < 2 ^ w.length :=
    (lt_two_pow_length_encodeNat k).trans_le (Nat.pow_le_pow_right (by decide) hkp)
  have hconv := encodePackedRows_converse_bounds P
  refine ⟨hk2, hkp, hpp, hconv.1.trans hpp, hconv.2.1.trans hpp,
    hconv.2.2.1.trans_le (Nat.pow_le_pow_right (by decide) hpp), ?_, ?_⟩
  · exact box_height_mono hconv.2.2.2.1 (Nat.pow_le_pow_right (by decide) hpp)
  · exact hconv.2.2.2.2.trans (by omega)

/-! ### Serialized Binary-Threshold Decision Languages -/

/-- Binary-threshold rational uniform runtime language (`T_ℚ(P) ≤ k`). -/
def fieldRuntimeThresholdRatLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    decodeThresholdInput w = some (⟨n, r, P⟩, k) ∧
    ∀ z t, PathFrom (SLC.Separations.Over ℚ P) z t → t ≤ k

/-- Binary-threshold real uniform runtime language (`T_ℝ(P) ≤ k`). -/
def fieldRuntimeThresholdRealLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    decodeThresholdInput w = some (⟨n, r, P⟩, k) ∧
    ∀ z t, PathFrom (SLC.Separations.Over ℝ P) z t → t ≤ k

/-- Binary-threshold rational ranking depth language (`Depth_ℚ(P) ≤ k`). -/
def fieldDepthThresholdRatLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    decodeThresholdInput w = some (⟨n, r, P⟩, k) ∧
    SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) k

/-- Binary-threshold real ranking depth language (`Depth_ℝ(P) ≤ k`). -/
def fieldDepthThresholdRealLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    decodeThresholdInput w = some (⟨n, r, P⟩, k) ∧
    SLC.IntegerHull.RealDepth P k

/-- Binary-threshold integer multiphase ranking depth language (`IntegerDepth(P) ≤ k`). -/
def integerDepthThresholdLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    decodeThresholdInput w = some (⟨n, r, P⟩, k) ∧
    SLC.IntegerHull.IntegerDepth P.Step k

/-- Binary-threshold integer uniform runtime language (`T_ℤ(P) ≤ k`). -/
def integerRuntimeThresholdLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    decodeThresholdInput w = some (⟨n, r, P⟩, k) ∧
    ∀ z t, PathFrom P.Step z t → t ≤ k

/-- Binary-threshold exact integer runtime language (`TimedRows.Runtime P.Step k`). -/
def integerExactRuntimeLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    decodeThresholdInput w = some (⟨n, r, P⟩, k) ∧
    SLC.TimedRows.Runtime P.Step k

/-- Binary-threshold bounded integer uniform runtime language (`Bounded ℚ P ∧ T_ℤ(P) ≤ k`). -/
def boundedIntegerRuntimeThresholdLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    decodeThresholdInput w = some (⟨n, r, P⟩, k) ∧
    SLC.Isolation.Bounded ℚ P ∧
    ∀ z t, PathFrom P.Step z t → t ≤ k

/-- Fixed-dimension deterministic bounded integer runtime threshold language. -/
def boundedDetRuntimeThresholdLang (d r : ℕ) : Lang :=
  fun w => ∃ (P : Rows d r) (k : ℕ),
    w = encodeThresholdInput (⟨d, r, P⟩, k) ∧
    SLC.Isolation.Bounded ℚ P ∧
    SLC.Isolation.Deterministic P ∧
    ∀ z t, PathFrom P.Step z t → t ≤ k

theorem runtime_over_rat_iff_real {n r : ℕ} (P : Rows n r) (k : ℕ) :
    (∀ z t, PathFrom (SLC.Separations.Over ℚ P) z t → t ≤ k) ↔
    (∀ z t, PathFrom (SLC.Separations.Over ℝ P) z t → t ≤ k) := by
  have hcapQ : (∀ z t, PathFrom (SLC.Separations.Over ℚ P) z t → t ≤ k) ↔
      ∀ z, ¬ PathFrom (SLC.Separations.Over ℚ P) z (k + 1) :=
    SLC.BoundedGraph.cap_iff
  have hcapR : (∀ z t, PathFrom (SLC.Separations.Over ℝ P) z t → t ≤ k) ↔
      ∀ z, ¬ PathFrom (SLC.Separations.Over ℝ P) z (k + 1) :=
    SLC.BoundedGraph.cap_iff
  rw [hcapQ, hcapR]
  have htr := SLC.Transfer.runtime_iff (ratA P) (ratB P) (ratC P) k
  have hEdgeQ : SLC.Chain.Edge (SLC.Transfer.ratRows (ratA P))
      (SLC.Transfer.ratRows (ratB P)) (ratC P) = SLC.Separations.Over ℚ P :=
    SLC.IntegerHull.relation_eq_over P
  have hEdgeR : SLC.Chain.Edge (SLC.Transfer.realRows (ratA P))
      (SLC.Transfer.realRows (ratB P)) (SLC.Transfer.realRhs (ratC P)) =
      SLC.Separations.Over ℝ P := by
    funext x y
    simp [SLC.Chain.Edge, SLC.Chain.row_apply, SLC.Transfer.realRows, SLC.Transfer.realRhs,
      SLC.Transfer.up, ratA, ratB, ratC, SLC.IntegerHull.ratA, SLC.IntegerHull.ratB,
      SLC.IntegerHull.ratC, SLC.Separations.Over]
  rw [hEdgeQ, hEdgeR] at htr
  exact htr

/-- Rational and real binary-threshold runtime languages are identical (`Transfer.runtime_iff`). -/
theorem fieldRuntimeThresholdRatLang_eq_real :
    fieldRuntimeThresholdRatLang = fieldRuntimeThresholdRealLang := by
  funext w
  apply propext
  constructor <;> rintro ⟨n, r, P, k, hw, h⟩
  · exact ⟨n, r, P, k, hw, (runtime_over_rat_iff_real P k).mp h⟩
  · exact ⟨n, r, P, k, hw, (runtime_over_rat_iff_real P k).mpr h⟩

/-- Rational and real binary-threshold depth languages are identical (`depth_rat_iff_real`). -/
theorem fieldDepthThresholdRatLang_eq_real :
    fieldDepthThresholdRatLang = fieldDepthThresholdRealLang := by
  funext w
  apply propext
  constructor <;> rintro ⟨n, r, P, k, hw, h⟩
  · exact ⟨n, r, P, k, hw, (SLC.IntegerHull.depth_rat_iff_real P k).mp h⟩
  · exact ⟨n, r, P, k, hw, (SLC.IntegerHull.depth_rat_iff_real P k).mpr h⟩

/-! ## 2. Lemma 46 & Theorem 45 (`EXPTIME`-Hardness & `EXPTIME`-Completeness) -/

/-- Canonical self-delimiting binary encoding of two stack rationals `(a/b, c/d)`. -/
def encodeTapePayload (a b c d : ℕ) : Word :=
  pair (pair (encodeNat a) (encodeNat b)) (pair (encodeNat c) (encodeNat d))

/-- **Lemma 46 (Serialized Bit-Bound)**: encoding the two initial stack rationals `(a/b, c/d)`
of `StackCode.Codec.point` via `encodeTapePayload` (or `encodeRat`) has bit-length linear in
`t.left.length + t.right.length + 1` for fixed base `B`. -/
theorem lemma46_tape_payload_bits {m B : ℕ} {α σ : Type}
    (e : SLC.StackCode.Codec m α σ) (hb : m + 1 < B) (t : SLC.StackCode.Tape α σ) :
    ∃ a b c d : ℕ, 0 < b ∧ 0 < d ∧
      e.point B t = ((a : ℚ) / b, (c : ℚ) / d) ∧
      (encodeTapePayload a b c d).length ≤
        8 * SLC.StackCode.bits B * (t.left.length + t.right.length + 1) + 24 ∧
      (pair (encodeRat ((a : ℚ) / b)) (encodeRat ((c : ℚ) / d))).length ≤
        18 * SLC.StackCode.bits B * (t.left.length + t.right.length + 1) + 60 := by
  obtain ⟨a, b, c, d, bp, dp, hpt, hbits⟩ := SLC.StackCode.tape_payload e hb t
  have ha : (encodeNat a).length = SLC.StackCode.bits a := length_encodeNat a
  have hb' : (encodeNat b).length = SLC.StackCode.bits b := length_encodeNat b
  have hc : (encodeNat c).length = SLC.StackCode.bits c := length_encodeNat c
  have hd : (encodeNat d).length = SLC.StackCode.bits d := length_encodeNat d
  have hlen1 : (encodeTapePayload a b c d).length ≤
      8 * SLC.StackCode.bits B * (t.left.length + t.right.length + 1) + 24 := by
    unfold encodeTapePayload
    simp only [length_pair, ha, hb', hc, hd]
    linarith only [hbits]
  have h2pow : ∀ x : ℕ, x ≤ 2 ^ SLC.StackCode.bits x := by
    intro x
    have hlt := lt_two_pow_log2_succ x
    change x < 2 ^ SLC.StackCode.bits x at hlt
    exact hlt.le
  let W := 2 * SLC.StackCode.bits B * (t.left.length + t.right.length + 1) + 4
  have haW : a ≤ 2 ^ W := (h2pow a).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hbW : b ≤ 2 ^ W := (h2pow b).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hcW : c ≤ 2 ^ W := (h2pow c).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hdW : d ≤ 2 ^ W := (h2pow d).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hrat1 : (encodeRat ((a : ℚ) / b)).length ≤ 3 * W + 7 := by
    refine length_encodeRat_le_of_le (z := (a : ℤ)) (d := (b : ℤ))
      (Int.ofNat_ne_zero.mpr bp.ne') rfl ?_ ?_
    · simpa using haW
    · simpa using hbW
  have hrat2 : (encodeRat ((c : ℚ) / d)).length ≤ 3 * W + 7 := by
    refine length_encodeRat_le_of_le (z := (c : ℤ)) (d := (d : ℤ))
      (Int.ofNat_ne_zero.mpr dp.ne') rfl ?_ ?_
    · simpa using hcW
    · simpa using hdW
  have hlen2 : (pair (encodeRat ((a : ℚ) / b)) (encodeRat ((c : ℚ) / d))).length ≤
      18 * SLC.StackCode.bits B * (t.left.length + t.right.length + 1) + 60 := by
    simp only [length_pair]
    dsimp only [W] at hrat1 hrat2
    linarith only [hrat1, hrat2]
  exact ⟨a, b, c, d, bp, dp, hpt, hlen1, hlen2⟩

/-! ### Bit-size bounds for `Theorem45.compileTime` and `Theorem45.compileDepth` -/

private theorem rat_den_dvd_of_eq_div {q : ℚ} {z d : ℤ} (hd : d ≠ 0)
    (hq : q = (z : ℚ) / (d : ℚ)) : q.den ∣ d.natAbs := by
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
  exact q.reduced.symm.dvd_of_dvd_mul_left ⟨z.natAbs, by nlinarith⟩

private theorem rat_sub_den_dvd (x y : ℚ) : (x - y).den ∣ x.den * y.den := by
  have hxd : (x.den : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr x.den_nz
  have hyd : (y.den : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr y.den_nz
  have hmul : (x.den : ℤ) * (y.den : ℤ) ≠ 0 := mul_ne_zero hxd hyd
  have hq : x - y = ((x.num * y.den - y.num * x.den : ℤ) : ℚ) /
      (((x.den : ℤ) * (y.den : ℤ) : ℤ) : ℚ) := by
    have hx := Rat.num_div_den x
    have hy := Rat.num_div_den y
    conv_lhs => rw [← hx, ← hy]
    push_cast
    field_simp [Nat.cast_ne_zero.mpr x.den_nz, Nat.cast_ne_zero.mpr y.den_nz]
  simpa [Int.natAbs_mul] using rat_den_dvd_of_eq_div hmul hq

private theorem clearRatRows_entry_bounds {d r : ℕ}
    (A B : Fin r → Fin d → ℚ) (c : Fin r → ℚ) {D H : ℕ} (hD : 0 < D)
    (hden : ∀ i, (c i).den ∣ D ∧ ∀ j, (A i j).den ∣ D ∧ (B i j).den ∣ D)
    (habs : ∀ i, |(c i)| ≤ (H : ℚ) ∧ ∀ j, |(A i j)| ≤ (H : ℚ) ∧ |(B i j)| ≤ (H : ℚ)) :
    let P := SLC.Theorem45.clearRatRows A B c
    (∀ i j, (P.A i j).natAbs ≤ H * D) ∧
    (∀ i j, (P.B i j).natAbs ≤ H * D) ∧
    (∀ i, (P.rhs i).natAbs ≤ H * D) := by
  intro P
  let M : Matrix (Fin r) (Option (Fin d ⊕ Fin d)) ℚ :=
    Matrix.of fun i col => match col with
      | none => c i
      | some (.inl j) => A i j
      | some (.inr j) => B i j
  have hMdvd : M.den ∣ D := by
    rw [Matrix.den_dvd_iff]
    rintro i (_ | (j | j))
    · exact (hden i).1
    · exact ((hden i).2 j).1
    · exact ((hden i).2 j).2
  have hMden_le : M.den ≤ D := Nat.le_of_dvd hD hMdvd
  have hcell_bound : ∀ i col, |M i col| ≤ (H : ℚ) → (M.num i col).natAbs ≤ H * D := by
    intro i col hcol
    have hq : (M.num i col : ℚ) = M i col * (M.den : ℚ) :=
      (div_eq_iff (Nat.cast_ne_zero.mpr M.den_ne_zero)).mp (M.num_div_den i col)
    have hden_pos_q : (0 : ℚ) ≤ (M.den : ℚ) := Nat.cast_nonneg _
    have h1 : |(M.num i col : ℚ)| ≤ (H : ℚ) * (D : ℚ) := by
      rw [hq, abs_mul, abs_of_nonneg hden_pos_q]
      exact mul_le_mul hcol (Nat.cast_le.mpr hMden_le) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h2 : ((M.num i col).natAbs : ℚ) ≤ ((H * D : ℕ) : ℚ) := by
      simpa [← Int.cast_abs, ← Nat.cast_natAbs, Nat.cast_mul] using h1
    exact_mod_cast h2
  dsimp only [P, SLC.Theorem45.clearRatRows]
  simp only [SLC.Separations.Sync.rows_A, SLC.Separations.Sync.rows_B,
    SLC.Separations.Sync.rows_rhs]
  refine ⟨fun i j => hcell_bound i (some (.inl j)) ((habs i).2 j).1,
    fun i j => hcell_bound i (some (.inr j)) ((habs i).2 j).2,
    fun i => hcell_bound i none (habs i).1⟩

private theorem lcm_fin_rat_den_pos {α : Type} [Fintype α] (f : α → ℚ) :
    0 < Finset.univ.lcm (fun x => (f x).den) := by
  rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
  intro x _
  exact (f x).den_nz

private theorem rat_abs_le_num {q : ℚ} {K : ℕ} (hK : q.num.natAbs ≤ K) : |q| ≤ (K : ℚ) := by
  have hden1 : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
  calc |q| ≤ (q.den : ℚ) * |q| := le_mul_of_one_le_left (abs_nonneg _) hden1
    _ = |(q.num : ℚ)| := by
        have e := congrArg abs (Rat.den_mul_eq_num q)
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)] at e
        exact e
    _ ≤ (K : ℚ) := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact Nat.cast_le.mpr hK

private theorem sysA9_entry_cases (N : SLC.Bellman.Model ℚ 4)
    (T : Finset (SLC.FlowRows.Row N → ℚ)) (v : SLC.Bellman.V ℚ 4) (i : Fin 4)
    (r : SLC.Theorem45.RowIdx9 N T) (k : Fin 9) :
    let q := SLC.Theorem45.sysA9 N T v i r k
    q = 0 ∨ q = 1 ∨ q = -1 ∨ (∃ j, q = v j) ∨
    (∃ j a l, q = -N.row j a l) ∨
    (∃ w : { r : SLC.FlowRows.Row N → ℚ // r ∈ T }, ∃ l,
      q = w.1 (.out l false) - w.1 (.out l true)) := by
  have h01 : ∀ {q : ℚ} {p : Prop} [Decidable p],
      (q = if p then (1 : ℚ) else 0) →
      q = 0 ∨ q = 1 ∨ q = -1 ∨ (∃ j, q = v j) ∨
      (∃ j a l, q = -N.row j a l) ∨
      (∃ w : { r : SLC.FlowRows.Row N → ℚ // r ∈ T }, ∃ l,
        q = w.1 (.out l false) - w.1 (.out l true)) := by
    intro q p _ hq; rw [hq]; split_ifs <;> simp
  have h0n1 : ∀ {q : ℚ} {p : Prop} [Decidable p],
      (q = -(if p then (1 : ℚ) else 0)) →
      q = 0 ∨ q = 1 ∨ q = -1 ∨ (∃ j, q = v j) ∨
      (∃ j a l, q = -N.row j a l) ∨
      (∃ w : { r : SLC.FlowRows.Row N → ℚ // r ∈ T }, ∃ l,
        q = w.1 (.out l false) - w.1 (.out l true)) := by
    intro q p _ hq; rw [hq]; split_ifs <;> simp
  have h_az : ∀ {a b : ℚ}, a = b + 0 → a = b := fun h => h.trans (add_zero _)
  have h_za : ∀ {a b : ℚ}, a = 0 + b → a = b := fun h => h.trans (zero_add _)
  have h_azz : ∀ {a b : ℚ}, a = b + 0 + 0 → a = b := fun h => h.trans (by ring)
  have h_zaz : ∀ {a b : ℚ}, a = 0 + b + 0 → a = b := fun h => h.trans (by ring)
  have h_zza : ∀ {a b : ℚ}, a = 0 + 0 + b → a = b := fun h => h.trans (by ring)
  intro q
  dsimp only [q]
  cases r with
  | dstXLo _ | dstXHi _ | dstMLo _ | dstMSum | dstTLo | dstTHi
  | dstGuardX _ | dstGuardM _ | dstGuardAccept =>
    exact Or.inl rfl
  | srcXLo j =>
    fin_cases k
    · exact h01 (p := (⟨0, by decide⟩ : Fin 4) = j) rfl
    · exact h01 (p := (⟨1, by decide⟩ : Fin 4) = j) rfl
    · exact h01 (p := (⟨2, by decide⟩ : Fin 4) = j) rfl
    · exact h01 (p := (⟨3, by decide⟩ : Fin 4) = j) rfl
    all_goals exact Or.inl rfl
  | srcXHi j =>
    fin_cases k
    · exact h0n1 (p := (⟨0, by decide⟩ : Fin 4) = j) rfl
    · exact h0n1 (p := (⟨1, by decide⟩ : Fin 4) = j) rfl
    · exact h0n1 (p := (⟨2, by decide⟩ : Fin 4) = j) rfl
    · exact h0n1 (p := (⟨3, by decide⟩ : Fin 4) = j) rfl
    all_goals exact Or.inl rfl
  | srcMLo j =>
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact h01 (p := (⟨0, by decide⟩ : Fin 4) = j) rfl
    · exact h01 (p := (⟨1, by decide⟩ : Fin 4) = j) rfl
    · exact h01 (p := (⟨2, by decide⟩ : Fin 4) = j) rfl
    · exact h01 (p := (⟨3, by decide⟩ : Fin 4) = j) rfl
    · exact Or.inl rfl
  | srcMSum =>
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
  | bellman j a =>
    fin_cases k
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, a, 0, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, a, 1, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, a, 2, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, a, 3, rfl⟩))))
    all_goals exact Or.inl rfl
  | flow w =>
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w, 0, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w, 1, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w, 2, rfl⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w, 3, rfl⟩))))
    · exact Or.inl rfl
  | clockLe | srcTHi =>
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  | clockGe | srcTLo =>
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | srcGuardX j =>
    fin_cases k
    · exact h01 (p := (⟨0, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact h01 (p := (⟨1, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact h01 (p := (⟨2, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact h01 (p := (⟨3, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact Or.inl (h_az rfl)
    · exact Or.inl (h_az rfl)
    · exact Or.inl (h_az rfl)
    · exact Or.inl (h_az rfl)
    · exact Or.inr (Or.inl (h_za rfl))
  | srcGuardM j =>
    fin_cases k
    · exact Or.inl (h_az rfl)
    · exact Or.inl (h_az rfl)
    · exact Or.inl (h_az rfl)
    · exact Or.inl (h_az rfl)
    · exact h01 (p := (⟨0, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact h01 (p := (⟨1, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact h01 (p := (⟨2, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact h01 (p := (⟨3, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact Or.inr (Or.inl (h_za rfl))
  | srcGuardAccept =>
    fin_cases k
    · exact h0n1 (p := (⟨0, by decide⟩ : Fin 4) = i) (h_azz rfl)
    · exact h0n1 (p := (⟨1, by decide⟩ : Fin 4) = i) (h_azz rfl)
    · exact h0n1 (p := (⟨2, by decide⟩ : Fin 4) = i) (h_azz rfl)
    · exact h0n1 (p := (⟨3, by decide⟩ : Fin 4) = i) (h_azz rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, h_zaz rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, h_zaz rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, h_zaz rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨3, h_zaz rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl (h_zza rfl)))

private theorem sysB9_entry_cases (N : SLC.Bellman.Model ℚ 4)
    (T : Finset (SLC.FlowRows.Row N → ℚ)) (v : SLC.Bellman.V ℚ 4) (i : Fin 4)
    (r : SLC.Theorem45.RowIdx9 N T) (k : Fin 9) :
    let q := SLC.Theorem45.sysB9 N T v i r k
    q = 0 ∨ q = 1 ∨ q = -1 ∨ (∃ j, q = v j) ∨
    (∃ w : { r : SLC.FlowRows.Row N → ℚ // r ∈ T }, ∃ l,
      q = w.1 (.into l false) - w.1 (.into l true)) := by
  have h01 : ∀ {q : ℚ} {p : Prop} [Decidable p],
      (q = if p then (1 : ℚ) else 0) →
      q = 0 ∨ q = 1 ∨ q = -1 ∨ (∃ j, q = v j) ∨
      (∃ w : { r : SLC.FlowRows.Row N → ℚ // r ∈ T }, ∃ l,
        q = w.1 (.into l false) - w.1 (.into l true)) := by
    intro q p _ hq; rw [hq]; split_ifs <;> simp
  have h0n1 : ∀ {q : ℚ} {p : Prop} [Decidable p],
      (q = -(if p then (1 : ℚ) else 0)) →
      q = 0 ∨ q = 1 ∨ q = -1 ∨ (∃ j, q = v j) ∨
      (∃ w : { r : SLC.FlowRows.Row N → ℚ // r ∈ T }, ∃ l,
        q = w.1 (.into l false) - w.1 (.into l true)) := by
    intro q p _ hq; rw [hq]; split_ifs <;> simp
  have h_az : ∀ {a b : ℚ}, a = b + 0 → a = b := fun h => h.trans (add_zero _)
  have h_za : ∀ {a b : ℚ}, a = 0 + b → a = b := fun h => h.trans (zero_add _)
  have h_azz : ∀ {a b : ℚ}, a = b + 0 + 0 → a = b := fun h => h.trans (by ring)
  have h_zaz : ∀ {a b : ℚ}, a = 0 + b + 0 → a = b := fun h => h.trans (by ring)
  have h_zza : ∀ {a b : ℚ}, a = 0 + 0 + b → a = b := fun h => h.trans (by ring)
  intro q
  dsimp only [q]
  cases r with
  | srcXLo _ | srcXHi _ | srcMLo _ | srcMSum | srcTLo | srcTHi
  | srcGuardX _ | srcGuardM _ | srcGuardAccept =>
    exact Or.inl rfl
  | dstXLo j | bellman j _ =>
    fin_cases k
    · exact h01 (p := (⟨0, by decide⟩ : Fin 4) = j) rfl
    · exact h01 (p := (⟨1, by decide⟩ : Fin 4) = j) rfl
    · exact h01 (p := (⟨2, by decide⟩ : Fin 4) = j) rfl
    · exact h01 (p := (⟨3, by decide⟩ : Fin 4) = j) rfl
    all_goals exact Or.inl rfl
  | dstXHi j =>
    fin_cases k
    · exact h0n1 (p := (⟨0, by decide⟩ : Fin 4) = j) rfl
    · exact h0n1 (p := (⟨1, by decide⟩ : Fin 4) = j) rfl
    · exact h0n1 (p := (⟨2, by decide⟩ : Fin 4) = j) rfl
    · exact h0n1 (p := (⟨3, by decide⟩ : Fin 4) = j) rfl
    all_goals exact Or.inl rfl
  | dstMLo j =>
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact h01 (p := (⟨0, by decide⟩ : Fin 4) = j) rfl
    · exact h01 (p := (⟨1, by decide⟩ : Fin 4) = j) rfl
    · exact h01 (p := (⟨2, by decide⟩ : Fin 4) = j) rfl
    · exact h01 (p := (⟨3, by decide⟩ : Fin 4) = j) rfl
    · exact Or.inl rfl
  | dstMSum =>
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inl rfl
  | flow w =>
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, 0, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, 1, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, 2, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w, 3, rfl⟩)))
    · exact Or.inl rfl
  | clockLe | dstTLo =>
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  | clockGe | dstTHi =>
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
  | dstGuardX j =>
    fin_cases k
    · exact h01 (p := (⟨0, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact h01 (p := (⟨1, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact h01 (p := (⟨2, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact h01 (p := (⟨3, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact Or.inl (h_az rfl)
    · exact Or.inl (h_az rfl)
    · exact Or.inl (h_az rfl)
    · exact Or.inl (h_az rfl)
    · exact Or.inr (Or.inl (h_za rfl))
  | dstGuardM j =>
    fin_cases k
    · exact Or.inl (h_az rfl)
    · exact Or.inl (h_az rfl)
    · exact Or.inl (h_az rfl)
    · exact Or.inl (h_az rfl)
    · exact h01 (p := (⟨0, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact h01 (p := (⟨1, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact h01 (p := (⟨2, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact h01 (p := (⟨3, by decide⟩ : Fin 4) = j) (h_az rfl)
    · exact Or.inr (Or.inl (h_za rfl))
  | dstGuardAccept =>
    fin_cases k
    · exact h0n1 (p := (⟨0, by decide⟩ : Fin 4) = i) (h_azz rfl)
    · exact h0n1 (p := (⟨1, by decide⟩ : Fin 4) = i) (h_azz rfl)
    · exact h0n1 (p := (⟨2, by decide⟩ : Fin 4) = i) (h_azz rfl)
    · exact h0n1 (p := (⟨3, by decide⟩ : Fin 4) = i) (h_azz rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨0, h_zaz rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨1, h_zaz rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨2, h_zaz rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨3, h_zaz rfl⟩)))
    · exact Or.inr (Or.inr (Or.inl (h_zza rfl)))

/-- Explicit entry-height bit bound for `Theorem45.compileTime` and `Theorem45.compileDepth`
when the initial vector `v` has entries with denominators dividing `Dv` and magnitude `≤ 1`. -/
theorem theorem45_compile_bit_bounds (N : SLC.Bellman.Model ℚ 4)
    (T : Finset (SLC.FlowRows.Row N → ℚ)) (a : SLC.Bellman.V ℚ 4) :
    ∃ (C₀ : ℕ),
      ∀ (v : SLC.Bellman.V ℚ 4) (H Dv bv bk : ℕ),
        0 < Dv →
        (∀ j, (v j).den ∣ Dv) →
        (∀ j, |v j| ≤ 1) →
        Dv < 2 ^ bv →
        H < 2 ^ bk →
        let P_time := SLC.Theorem45.compileTime N T v a 2 H
        let P_depth := SLC.Theorem45.compileDepth N T v a 2 H
        let bitCap := C₀ + 2 * bv + bk
        (∀ i j, (P_time.A i j).natAbs < 2 ^ bitCap) ∧
        (∀ i j, (P_time.B i j).natAbs < 2 ^ bitCap) ∧
        (∀ i, (P_time.rhs i).natAbs < 2 ^ bitCap) ∧
        (∀ i j, (P_depth.A i j).natAbs < 2 ^ bitCap) ∧
        (∀ i j, (P_depth.B i j).natAbs < 2 ^ bitCap) ∧
        (∀ i, (P_depth.rhs i).natAbs < 2 ^ bitCap) := by
  let DN : ℕ := Finset.univ.lcm (fun p : (j : Fin 4) × Fin (N.count j + 1) × Fin 4 =>
    (N.row p.1 p.2.1 p.2.2).den)
  let DT : ℕ := Finset.univ.lcm (fun p : { r : SLC.FlowRows.Row N → ℚ // r ∈ T } ×
    (Fin 4 × Bool × Bool) =>
    if p.2.2.1 then (p.1.1 (.into p.2.1 p.2.2.2)).den
    else (p.1.1 (.out p.2.1 p.2.2.2)).den)
  let Da : ℕ := Finset.univ.lcm (fun j : Fin 4 => (a j).den)
  let D₀ : ℕ := DN * (DT * DT) * Da
  have hDN_pos : 0 < DN := by
    rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
    intro p _; exact (N.row p.1 p.2.1 p.2.2).den_nz
  have hDT_pos : 0 < DT := by
    rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
    intro p _; split <;> exact Rat.den_nz _
  have hDa_pos : 0 < Da := lcm_fin_rat_den_pos a
  have hD₀_pos : 0 < D₀ := Nat.mul_pos (Nat.mul_pos hDN_pos (Nat.mul_pos hDT_pos hDT_pos)) hDa_pos
  let H_N : ℕ := Finset.univ.sup (fun p : (j : Fin 4) × Fin (N.count j + 1) × Fin 4 =>
    (N.row p.1 p.2.1 p.2.2).num.natAbs)
  let H_T : ℕ := Finset.univ.sup (fun p : { r : SLC.FlowRows.Row N → ℚ // r ∈ T } ×
    (Fin 4 × Bool × Bool) =>
    if p.2.2.1 then (p.1.1 (.into p.2.1 p.2.2.2)).num.natAbs
    else (p.1.1 (.out p.2.1 p.2.2.2)).num.natAbs)
  let H_a : ℕ := Finset.univ.sup (fun j : Fin 4 => (a j).num.natAbs)
  let H₀ : ℕ := H_N + 2 * H_T + H_a + 1
  let C₀ : ℕ := 2 * (D₀.log2 + 1) + (H₀.log2 + 1) + 4
  refine ⟨C₀, fun v H Dv bv bk hDv_pos hDv hv_abs hDv_lt hH_lt => ?_⟩
  let D₁ : ℕ := D₀ * Dv
  let D₂ : ℕ := D₁ * D₁
  have hD₁_pos : 0 < D₁ := Nat.mul_pos hD₀_pos hDv_pos
  have hD₂_pos : 0 < D₂ := Nat.mul_pos hD₁_pos hD₁_pos
  have hN_dvd : ∀ j a₀ l, (N.row j a₀ l).den ∣ DN := fun j a₀ l =>
    Finset.dvd_lcm (f := fun p : (j : Fin 4) × Fin (N.count j + 1) × Fin 4 =>
      (N.row p.1 p.2.1 p.2.2).den) (Finset.mem_univ ⟨j, a₀, l⟩)
  have hN_abs : ∀ j a₀ l, |N.row j a₀ l| ≤ (H_N : ℚ) := fun j a₀ l =>
    rat_abs_le_num (Finset.le_sup (f := fun p : (j : Fin 4) × Fin (N.count j + 1) × Fin 4 =>
      (N.row p.1 p.2.1 p.2.2).num.natAbs) (Finset.mem_univ ⟨j, a₀, l⟩))
  have hT_out_dvd : ∀ (w : { r : SLC.FlowRows.Row N → ℚ // r ∈ T }) l b,
      (w.1 (.out l b)).den ∣ DT := fun w l b => by
    simpa using Finset.dvd_lcm (f := fun p : { r : SLC.FlowRows.Row N → ℚ // r ∈ T } ×
      (Fin 4 × Bool × Bool) => if p.2.2.1 then (p.1.1 (.into p.2.1 p.2.2.2)).den
      else (p.1.1 (.out p.2.1 p.2.2.2)).den) (Finset.mem_univ (w, l, false, b))
  have hT_into_dvd : ∀ (w : { r : SLC.FlowRows.Row N → ℚ // r ∈ T }) l b,
      (w.1 (.into l b)).den ∣ DT := fun w l b => by
    simpa using Finset.dvd_lcm (f := fun p : { r : SLC.FlowRows.Row N → ℚ // r ∈ T } ×
      (Fin 4 × Bool × Bool) => if p.2.2.1 then (p.1.1 (.into p.2.1 p.2.2.2)).den
      else (p.1.1 (.out p.2.1 p.2.2.2)).den) (Finset.mem_univ (w, l, true, b))
  have hT_out_abs : ∀ (w : { r : SLC.FlowRows.Row N → ℚ // r ∈ T }) l b,
      |w.1 (.out l b)| ≤ (H_T : ℚ) := fun w l b =>
    rat_abs_le_num (by
      simpa using Finset.le_sup (f := fun p : { r : SLC.FlowRows.Row N → ℚ // r ∈ T } ×
        (Fin 4 × Bool × Bool) => if p.2.2.1 then (p.1.1 (.into p.2.1 p.2.2.2)).num.natAbs
        else (p.1.1 (.out p.2.1 p.2.2.2)).num.natAbs) (Finset.mem_univ (w, l, false, b)))
  have hT_into_abs : ∀ (w : { r : SLC.FlowRows.Row N → ℚ // r ∈ T }) l b,
      |w.1 (.into l b)| ≤ (H_T : ℚ) := fun w l b =>
    rat_abs_le_num (by
      simpa using Finset.le_sup (f := fun p : { r : SLC.FlowRows.Row N → ℚ // r ∈ T } ×
        (Fin 4 × Bool × Bool) => if p.2.2.1 then (p.1.1 (.into p.2.1 p.2.2.2)).num.natAbs
        else (p.1.1 (.out p.2.1 p.2.2.2)).num.natAbs) (Finset.mem_univ (w, l, true, b)))
  have ha_dvd : ∀ j, (a j).den ∣ Da := fun j =>
    Finset.dvd_lcm (f := fun j : Fin 4 => (a j).den) (Finset.mem_univ j)
  have ha_abs : ∀ j, |a j| ≤ (H_a : ℚ) := fun j =>
    rat_abs_le_num (Finset.le_sup (f := fun j : Fin 4 => (a j).num.natAbs) (Finset.mem_univ j))
  have hD_N : DN ∣ D₁ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have hD_T2 : DT * DT ∣ D₁ := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  have hD_a : Da ∣ D₁ := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hD_v : ∀ j, (v j).den ∣ D₁ := fun j => dvd_mul_of_dvd_right (hDv j) _
  have hden_neg : ∀ q : ℚ, (-q).den = q.den := by intro q; simp
  have hdvd_abs_zero : (0 : ℚ).den ∣ D₁ ∧ |(0 : ℚ)| ≤ ((H₀ + H : ℕ) : ℚ) :=
    ⟨one_dvd _, by simp; positivity⟩
  have hdvd_abs_one : (1 : ℚ).den ∣ D₁ ∧ |(1 : ℚ)| ≤ ((H₀ + H : ℕ) : ℚ) :=
    ⟨one_dvd _, by simp; exact_mod_cast (show 1 ≤ H₀ + H by omega)⟩
  have hdvd_abs_neg_one : (-1 : ℚ).den ∣ D₁ ∧ |(-1 : ℚ)| ≤ ((H₀ + H : ℕ) : ℚ) :=
    ⟨by simp, by simp; exact_mod_cast (show 1 ≤ H₀ + H by omega)⟩
  have hdvd_abs_v : ∀ l, (v l).den ∣ D₁ ∧ |v l| ≤ ((H₀ + H : ℕ) : ℚ) := fun l =>
    ⟨hD_v l, (hv_abs l).trans (by exact_mod_cast (show 1 ≤ H₀ + H by omega))⟩
  have hdvd_abs_a : ∀ l, (a l).den ∣ D₁ ∧ |a l| ≤ ((H₀ + H : ℕ) : ℚ) := fun l =>
    ⟨(ha_dvd l).trans hD_a, (ha_abs l).trans (by exact_mod_cast (show H_a ≤ H₀ + H by omega))⟩
  have hdvd_abs_N : ∀ j a₀ l, (-N.row j a₀ l).den ∣ D₁ ∧ |-N.row j a₀ l| ≤ ((H₀ + H : ℕ) : ℚ) :=
    fun j a₀ l =>
      ⟨by rw [hden_neg]; exact (hN_dvd j a₀ l).trans hD_N,
       by rw [abs_neg]; exact (hN_abs j a₀ l).trans (by exact_mod_cast (show H_N ≤ H₀ + H by omega))⟩
  have hdvd_abs_Tout : ∀ (w : { r : SLC.FlowRows.Row N → ℚ // r ∈ T }) l,
      (w.1 (.out l false) - w.1 (.out l true)).den ∣ D₁ ∧
      |w.1 (.out l false) - w.1 (.out l true)| ≤ ((H₀ + H : ℕ) : ℚ) := fun w l => by
    refine ⟨(rat_sub_den_dvd _ _).trans
      ((Nat.mul_dvd_mul (hT_out_dvd w l false) (hT_out_dvd w l true)).trans hD_T2), ?_⟩
    refine (abs_sub _ _).trans ?_
    have h1 := hT_out_abs w l false
    have h2 := hT_out_abs w l true
    have hHT : (H_T : ℚ) + (H_T : ℚ) ≤ ((H₀ + H : ℕ) : ℚ) := by
      exact_mod_cast (show H_T + H_T ≤ H₀ + H by omega)
    linarith
  have hdvd_abs_Tinto : ∀ (w : { r : SLC.FlowRows.Row N → ℚ // r ∈ T }) l,
      (w.1 (.into l false) - w.1 (.into l true)).den ∣ D₁ ∧
      |w.1 (.into l false) - w.1 (.into l true)| ≤ ((H₀ + H : ℕ) : ℚ) := fun w l => by
    refine ⟨(rat_sub_den_dvd _ _).trans
      ((Nat.mul_dvd_mul (hT_into_dvd w l false) (hT_into_dvd w l true)).trans hD_T2), ?_⟩
    refine (abs_sub _ _).trans ?_
    have h1 := hT_into_abs w l false
    have h2 := hT_into_abs w l true
    have hHT : (H_T : ℚ) + (H_T : ℚ) ≤ ((H₀ + H : ℕ) : ℚ) := by
      exact_mod_cast (show H_T + H_T ≤ H₀ + H by omega)
    linarith
  have hsysC : ∀ (r : SLC.Theorem45.RowIdx9 N T),
      (SLC.Theorem45.sysC9 N T v a H r).den ∣ D₁ ∧
      |SLC.Theorem45.sysC9 N T v a H r| ≤ ((H₀ + H : ℕ) : ℚ) := by
    intro r
    cases r <;> dsimp [SLC.Theorem45.sysC9]
    all_goals first
      | exact hdvd_abs_zero
      | exact hdvd_abs_one
      | exact hdvd_abs_neg_one
      | exact hdvd_abs_v _
      | exact hdvd_abs_a _
      | exact ⟨by simp, by simp⟩
  have hsysA : ∀ (r : SLC.Theorem45.RowIdx9 N T) (k : Fin 9),
      (SLC.Theorem45.sysA9 N T v 2 r k).den ∣ D₁ ∧
      |SLC.Theorem45.sysA9 N T v 2 r k| ≤ ((H₀ + H : ℕ) : ℚ) := by
    intro r k
    rcases sysA9_entry_cases N T v 2 r k with hq | hq | hq | ⟨j, hq⟩ | ⟨j, a₀, l, hq⟩ | ⟨w, l, hq⟩ <;>
      rw [hq]
    · exact hdvd_abs_zero
    · exact hdvd_abs_one
    · exact hdvd_abs_neg_one
    · exact hdvd_abs_v j
    · exact hdvd_abs_N j a₀ l
    · exact hdvd_abs_Tout w l
  have hsysB : ∀ (r : SLC.Theorem45.RowIdx9 N T) (k : Fin 9),
      (SLC.Theorem45.sysB9 N T v 2 r k).den ∣ D₁ ∧
      |SLC.Theorem45.sysB9 N T v 2 r k| ≤ ((H₀ + H : ℕ) : ℚ) := by
    intro r k
    rcases sysB9_entry_cases N T v 2 r k with hq | hq | hq | ⟨j, hq⟩ | ⟨w, l, hq⟩ <;>
      rw [hq]
    · exact hdvd_abs_zero
    · exact hdvd_abs_one
    · exact hdvd_abs_neg_one
    · exact hdvd_abs_v j
    · exact hdvd_abs_Tinto w l
  let e := SLC.Theorem45.rowEquiv9 N T
  let A9 := fun r => SLC.Theorem45.sysA9 N T v 2 (e.symm r)
  let B9 := fun r => SLC.Theorem45.sysB9 N T v 2 (e.symm r)
  let c9 := fun r => SLC.Theorem45.sysC9 N T v a H (e.symm r)
  have htime := clearRatRows_entry_bounds A9 B9 c9 hD₁_pos
    (fun r => ⟨(hsysC (e.symm r)).1, fun k => ⟨(hsysA (e.symm r) k).1, (hsysB (e.symm r) k).1⟩⟩)
    (fun r => ⟨(hsysC (e.symm r)).2, fun k => ⟨(hsysA (e.symm r) k).2, (hsysB (e.symm r) k).2⟩⟩)
  let A' := SLC.Theorem45.homA A9 c9
  let B' := SLC.Theorem45.homB B9
  let h := SLC.Theorem45.homCoord 9
  let eD := SLC.Theorem45.depthIdxEquiv (SLC.Theorem45.rowCount9 N T)
  let AD := fun i => SLC.Chain.Cone.left A' B' h (eD.symm i)
  let BD := fun i => SLC.Chain.Cone.right B' (eD.symm i)
  let cD := fun i => SLC.Chain.Cone.rhs (eD.symm i)
  have hden_homA : ∀ (r : SLC.Theorem45.HomIdx (Fin (SLC.Theorem45.rowCount9 N T))) k,
      (A' r k).den ∣ D₁ := by
    rintro (r | j) k
    · dsimp [A', SLC.Theorem45.homA]
      refine Fin.lastCases ?_ (fun l => ?_) k
      · simp only [Fin.snoc_last, hden_neg]
        exact (hsysC (e.symm r)).1
      · simp only [Fin.snoc_castSucc]
        exact (hsysA (e.symm r) l).1
    · fin_cases j <;> dsimp [A', SLC.Theorem45.homA] <;>
        refine Fin.lastCases ?_ (fun l => ?_) k <;>
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.zero_apply] <;>
        simp
  have hden_homB : ∀ (r : SLC.Theorem45.HomIdx (Fin (SLC.Theorem45.rowCount9 N T))) k,
      (B' r k).den ∣ D₁ := by
    rintro (r | j) k
    · dsimp [B', SLC.Theorem45.homB]
      refine Fin.lastCases ?_ (fun l => ?_) k
      · simp only [Fin.snoc_last]
        simp
      · simp only [Fin.snoc_castSucc]
        exact (hsysB (e.symm r) l).1
    · fin_cases j <;> dsimp [B', SLC.Theorem45.homB]
      · refine Fin.lastCases ?_ (fun l => ?_) k <;>
          simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.zero_apply] <;> simp
      · refine Fin.lastCases ?_ (fun l => ?_) k <;>
          simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.zero_apply] <;> simp
      · simp
  have habs_homA : ∀ (r : SLC.Theorem45.HomIdx (Fin (SLC.Theorem45.rowCount9 N T))) k,
      |A' r k| ≤ ((H₀ + H : ℕ) : ℚ) := by
    rintro (r | j) k
    · dsimp [A', SLC.Theorem45.homA]
      refine Fin.lastCases ?_ (fun l => ?_) k
      · simp only [Fin.snoc_last, abs_neg]
        exact (hsysC (e.symm r)).2
      · simp only [Fin.snoc_castSucc]
        exact (hsysA (e.symm r) l).2
    · fin_cases j <;> dsimp [A', SLC.Theorem45.homA] <;>
        refine Fin.lastCases ?_ (fun l => ?_) k <;>
        simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.zero_apply, abs_zero, abs_one, abs_neg] <;>
        · push_cast; norm_cast; omega
  have habs_homB : ∀ (r : SLC.Theorem45.HomIdx (Fin (SLC.Theorem45.rowCount9 N T))) k,
      |B' r k| ≤ ((H₀ + H : ℕ) : ℚ) := by
    rintro (r | j) k
    · dsimp [B', SLC.Theorem45.homB]
      refine Fin.lastCases ?_ (fun l => ?_) k
      · simp only [Fin.snoc_last, abs_zero]
        positivity
      · simp only [Fin.snoc_castSucc]
        exact (hsysB (e.symm r) l).2
    · fin_cases j <;> dsimp [B', SLC.Theorem45.homB]
      · refine Fin.lastCases ?_ (fun l => ?_) k <;>
          simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.zero_apply, abs_zero, abs_one] <;>
          · norm_cast; omega
      · refine Fin.lastCases ?_ (fun l => ?_) k <;>
          simp only [Fin.snoc_last, Fin.snoc_castSucc, Pi.zero_apply, abs_zero, abs_one, abs_neg] <;>
          · norm_cast; omega
      · simp only [abs_zero]
        positivity
  have hden_depth : ∀ i, (cD i).den ∣ D₂ ∧ ∀ k, (AD i k).den ∣ D₂ ∧ (BD i k).den ∣ D₂ := by
    intro i
    constructor
    · dsimp [cD]
      cases eD.symm i <;> simp [SLC.Chain.Cone.rhs]
    · intro k
      dsimp [AD, BD]
      cases eD.symm i with
      | none =>
        simp only [SLC.Chain.Cone.left, SLC.Chain.Cone.right, h, SLC.Theorem45.homCoord]
        constructor
        · split_ifs <;> simp
        · simp
      | some idx =>
        simp only [SLC.Chain.Cone.left, SLC.Chain.Cone.right]
        exact ⟨(rat_sub_den_dvd _ _).trans (Nat.mul_dvd_mul (hden_homA idx k) (hden_homB idx k)),
          (hden_homB idx k).trans (dvd_mul_left D₁ D₁)⟩
  have habs_depth : ∀ i, |cD i| ≤ ((2 * (H₀ + H) : ℕ) : ℚ) ∧
      ∀ k, |AD i k| ≤ ((2 * (H₀ + H) : ℕ) : ℚ) ∧ |BD i k| ≤ ((2 * (H₀ + H) : ℕ) : ℚ) := by
    intro i
    constructor
    · dsimp [cD]
      cases eD.symm i <;> simp only [SLC.Chain.Cone.rhs, abs_zero, abs_one] <;>
        · norm_cast; omega
    · intro k
      dsimp [AD, BD]
      cases eD.symm i with
      | none =>
        simp only [SLC.Chain.Cone.left, SLC.Chain.Cone.right, h, SLC.Theorem45.homCoord]
        constructor
        · split_ifs <;> simp only [abs_one, abs_zero] <;> · norm_cast; omega
        · simp only [Pi.zero_apply, abs_zero]
          positivity
      | some idx =>
        simp only [SLC.Chain.Cone.left, SLC.Chain.Cone.right]
        have hA := habs_homA idx k
        have hB := habs_homB idx k
        push_cast at hA hB ⊢
        have hsub : |A' idx k - B' idx k| ≤ 2 * ((H₀ : ℚ) + (H : ℚ)) :=
          (abs_sub _ _).trans (by linarith)
        have hB' : |B' idx k| ≤ 2 * ((H₀ : ℚ) + (H : ℚ)) := by
          have hnn : (0 : ℚ) ≤ (H₀ : ℚ) + (H : ℚ) := by positivity
          linarith
        exact ⟨hsub, hB'⟩
  have hdepth := clearRatRows_entry_bounds AD BD cD hD₂_pos hden_depth habs_depth
  have hD₁_lt : D₁ < 2 ^ ((D₀.log2 + 1) + bv) := by
    dsimp only [D₁]
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (lt_two_pow_log2_succ D₀) hDv_lt
  have hD₂_lt : D₂ < 2 ^ (2 * (D₀.log2 + 1) + 2 * bv) := by
    dsimp only [D₂]
    rw [show 2 * (D₀.log2 + 1) + 2 * bv = ((D₀.log2 + 1) + bv) + ((D₀.log2 + 1) + bv) by omega,
      pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hD₁_lt hD₁_lt
  have hH_sum_lt : 2 * (H₀ + H) < 2 ^ ((H₀.log2 + 1) + bk + 3) := by
    have h1 := lt_two_pow_log2_succ H₀
    have hpow : H₀ + H < 2 ^ ((H₀.log2 + 1) + bk + 1) := by
      have ha : 2 ^ (H₀.log2 + 1) ≤ 2 ^ ((H₀.log2 + 1) + bk) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
      have hb : 2 ^ bk ≤ 2 ^ ((H₀.log2 + 1) + bk) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
      rw [pow_succ]
      omega
    rw [show (H₀.log2 + 1) + bk + 3 = ((H₀.log2 + 1) + bk + 1) + 2 by omega, pow_add]
    omega
  have hcap_depth : 2 * (H₀ + H) * D₂ < 2 ^ (C₀ + 2 * bv + bk) := by
    have hmul := Nat.mul_lt_mul_of_lt_of_lt hH_sum_lt hD₂_lt
    rw [← pow_add] at hmul
    refine hmul.trans_le (Nat.pow_le_pow_right (by decide) ?_)
    dsimp only [C₀]
    omega
  have hcap_time : (H₀ + H) * D₁ ≤ 2 * (H₀ + H) * D₂ := by
    have hD_le : D₁ ≤ D₂ := by
      dsimp only [D₂]
      exact Nat.le_mul_of_pos_right D₁ hD₁_pos
    exact Nat.mul_le_mul (by omega) hD_le
  have hcap_time_lt : (H₀ + H) * D₁ < 2 ^ (C₀ + 2 * bv + bk) :=
    lt_of_le_of_lt hcap_time hcap_depth
  refine ⟨fun i j => lt_of_le_of_lt (htime.1 i j) hcap_time_lt,
    fun i j => lt_of_le_of_lt (htime.2.1 i j) hcap_time_lt,
    fun i => lt_of_le_of_lt (htime.2.2 i) hcap_time_lt,
    fun i j => lt_of_le_of_lt (hdepth.1 i j) hcap_depth,
    fun i j => lt_of_le_of_lt (hdepth.2.1 i j) hcap_depth,
    fun i => lt_of_le_of_lt (hdepth.2.2 i) hcap_depth⟩

/-! ### Serialized Theorem 45 Compiler, Bit-Length Bounds, and `EXPTIME` Completeness -/

theorem maxRuntime_le_iff_of_bdd {α : Type} [Nonempty α] {R : α → α → Prop} {k B : ℕ}
    (hbdd : ∀ z t, PathFrom R z t → t ≤ B) :
    SLC.Theorem45.maxRuntime R ≤ k ↔ ∀ z t, PathFrom R z t → t ≤ k := by
  let S : Set ℕ := { l : ℕ | ∃ z, PathFrom R z l }
  have hne : S.Nonempty :=
    ⟨0, Classical.arbitrary α, fun _ => Classical.arbitrary α, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  have hBdd : BddAbove S := ⟨B, fun l ⟨z, hz⟩ => hbdd z l hz⟩
  constructor
  · intro hle z t hpath
    exact (le_csSup hBdd ⟨z, hpath⟩).trans hle
  · intro hall
    exact csSup_le hne fun l ⟨z, hz⟩ => hall z l hz

private theorem theorem45_compiled_exists {α σ : Type} [Fintype α] [Fintype σ] [Nonempty σ]
    (blank : α) (p : SLC.StackCode.Program α σ) (out : σ → Prop) :
    ∃ (r_time r_depth : ℕ)
      (compile : SLC.StackCode.Tape α σ → ℕ → Rows 9 r_time × Rows 10 r_depth)
      (poly45 : Polynomial ℕ),
      ∀ (t : SLC.StackCode.Tape α σ) (k : ℕ), 1 ≤ k →
        let P_time := (compile t k).1
        let P_depth := (compile t k).2
        SLC.Isolation.Bounded ℚ P_time ∧
        SLC.Isolation.Bounded ℝ P_time ∧
        SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_time) 1 ∧
        SLC.IntegerHull.RealDepth P_time 1 ∧
        (SLC.Theorem45.maxRuntime_ℚ P_time = k ∨ SLC.Theorem45.maxRuntime_ℚ P_time = k + 1) ∧
        (SLC.Theorem45.maxRuntime_ℝ P_time = k ∨ SLC.Theorem45.maxRuntime_ℝ P_time = k + 1) ∧
        (SLC.Iteration.emitted blank p out t (k + 1) ↔
          ∀ z s, PathFrom (SLC.Separations.Over ℚ P_time) z s → s ≤ k) ∧
        (SLC.Iteration.emitted blank p out t (k + 1) ↔
          ∀ z s, PathFrom (SLC.Separations.Over ℝ P_time) z s → s ≤ k) ∧
        (SLC.Iteration.emitted blank p out t (k + 1) ↔
          SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) k) ∧
        (SLC.Iteration.emitted blank p out t (k + 1) ↔
          SLC.IntegerHull.RealDepth P_depth k) ∧
        (SLC.Iteration.emitted blank p out t (k + 1) ↔
          SLC.IntegerHull.IntegerDepth P_depth.Step k) ∧
        (SLC.Iteration.emitted blank p out t (k + 1) →
          (SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) k ∧
            ¬ SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) (k - 1)) ∧
          (SLC.IntegerHull.RealDepth P_depth k ∧
            ¬ SLC.IntegerHull.RealDepth P_depth (k - 1)) ∧
          (SLC.IntegerHull.IntegerDepth P_depth.Step k ∧
            ¬ SLC.IntegerHull.IntegerDepth P_depth.Step (k - 1))) ∧
        (¬ SLC.Iteration.emitted blank p out t (k + 1) →
          (SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) (k + 1) ∧
            ¬ SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) k) ∧
          (SLC.IntegerHull.RealDepth P_depth (k + 1) ∧
            ¬ SLC.IntegerHull.RealDepth P_depth k) ∧
          (SLC.IntegerHull.IntegerDepth P_depth.Step (k + 1) ∧
            ¬ SLC.IntegerHull.IntegerDepth P_depth.Step k)) ∧
        (encodeThresholdInput (⟨9, r_time, P_time⟩, k)).length ≤
          poly45.eval (t.left.length + t.right.length + (encodeNat k).length) ∧
        (encodeThresholdInput (⟨10, r_depth, P_depth⟩, k)).length ≤
          poly45.eval (t.left.length + t.right.length + (encodeNat k).length) := by
  obtain ⟨m, k₀, e, hb_blank, hk₀, km₀, marks⟩ := SLC.StackCode.exists_codec blank out
  have hmB : m + 1 < m + 2 := by omega
  obtain ⟨N, a, C, hc, hp, hd, enc⟩ :=
    SLC.Iteration.tape_iteration e p hmB hk₀ km₀ out marks
  obtain ⟨T, U, hcomb⟩ := SLC.StackConsequences.combine N a hp C hc _ (Rat.cast_pos.mpr hd)
  obtain ⟨C₀, hC₀⟩ := theorem45_compile_bit_bounds N T a
  let B_const := SLC.StackCode.bits (m + 2)
  let bitPoly : Polynomial ℕ :=
    Polynomial.C (C₀ + 8 * B_const + 17) +
    Polynomial.C (8 * B_const + 1) * Polynomial.X
  let dimPoly : Polynomial ℕ := Polynomial.C (max 10 (SLC.Theorem45.rowCount9 N T + 4))
  let poly45 : Polynomial ℕ :=
    Polynomial.C 2 * packedRowsSizePoly.comp (dimPoly + bitPoly) + Polynomial.C 2 +
      (Polynomial.X + Polynomial.C 1)
  refine ⟨SLC.Theorem45.rowCount9 N T, SLC.Theorem45.rowCount9 N T + 4,
    fun t k => (SLC.Theorem45.compileTime N T (SLC.Iteration.tapePoint e (m + 2) t) a 2 (k + 1),
      SLC.Theorem45.compileDepth N T (SLC.Iteration.tapePoint e (m + 2) t) a 2 (k + 1)),
    poly45, fun t k hk => ?_⟩
  let vt := SLC.Iteration.tapePoint e (m + 2) t
  let P_time := SLC.Theorem45.compileTime N T vt a 2 (k + 1)
  let P_depth := SLC.Theorem45.compileDepth N T vt a 2 (k + 1)
  have hprops : SLC.StackConsequences.Properties N a T U (C + 2) vt
      (SLC.Iteration.emitted blank p out t) := by
    have hprop_e := hcomb vt (enc t).1 (SLC.Iteration.emitted e.blank p out t) (enc t).2.2
    simpa [hb_blank] using hprop_e
  have hH : 2 ≤ k + 1 := by omega
  obtain ⟨hdur_q, hdur_r⟩ := hprops.2.1 (k + 1) hH
  have hchar_sys (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (hd_sys : SLC.StackConsequences.Duration N a T vt
        (SLC.Iteration.emitted blank p out t) (k + 1) K) :
      ∀ l, (∃ z, PathFrom (SLC.PrescribedPath.System N T vt a 2 (k + 1) K) z l) ↔
        l ≤ k + 1 ∧ (SLC.Iteration.emitted blank p out t (k + 1) → l ≤ k) := by
    intro l
    rw [hd_sys l]
    exact and_congr_right fun _ =>
      ⟨fun h h_em => Nat.lt_succ_iff.mp (h h_em), fun h h_em => Nat.lt_succ_of_le (h h_em)⟩
  have hchar_q : ∀ l, (∃ x, PathFrom (SLC.Separations.Over ℚ P_time) x l) ↔
      l ≤ k + 1 ∧ (SLC.Iteration.emitted blank p out t (k + 1) → l ≤ k) := by
    intro l
    rw [SLC.Theorem45.compileTime_path_iff]
    exact hchar_sys ℚ hdur_q l
  have hchar_r : ∀ l, (∃ x, PathFrom (SLC.Separations.Over ℝ P_time) x l) ↔
      l ≤ k + 1 ∧ (SLC.Iteration.emitted blank p out t (k + 1) → l ≤ k) := by
    intro l
    rw [SLC.Theorem45.compileTime_path_iff]
    exact hchar_sys ℝ hdur_r l
  have hbase_q : ∃ x, PathFrom (SLC.Separations.Over ℚ P_time) x k :=
    (hchar_q k).mpr ⟨by omega, fun _ => le_rfl⟩
  have hbase_r : ∃ x, PathFrom (SLC.Separations.Over ℝ P_time) x k :=
    (hchar_r k).mpr ⟨by omega, fun _ => le_rfl⟩
  have hrt_q := SLC.Theorem45.maxRuntime_promise hbase_q hchar_q
  have hrt_r := SLC.Theorem45.maxRuntime_promise hbase_r hchar_r
  have hbdd_q : ∀ z s, PathFrom (SLC.Separations.Over ℚ P_time) z s → s ≤ k + 1 :=
    fun z s hs => ((hchar_q s).mp ⟨z, hs⟩).1
  have hbdd_r : ∀ z s, PathFrom (SLC.Separations.Over ℝ P_time) z s → s ≤ k + 1 :=
    fun z s hs => ((hchar_r s).mp ⟨z, hs⟩).1
  have hrt_q_iff : SLC.Iteration.emitted blank p out t (k + 1) ↔
      ∀ z s, PathFrom (SLC.Separations.Over ℚ P_time) z s → s ≤ k :=
    hrt_q.2.2.2.trans (maxRuntime_le_iff_of_bdd hbdd_q)
  have hrt_r_iff : SLC.Iteration.emitted blank p out t (k + 1) ↔
      ∀ z s, PathFrom (SLC.Separations.Over ℝ P_time) z s → s ≤ k :=
    hrt_r.2.2.2.trans (maxRuntime_le_iff_of_bdd hbdd_r)
  have hbnd_q := SLC.Theorem45.compileTime_bounded N T vt a 2 (show 1 ≤ k + 1 by omega) ℚ
  have hbnd_r := SLC.Theorem45.compileTime_bounded N T vt a 2 (show 1 ≤ k + 1 by omega) ℝ
  have hrank1 := SLC.Theorem45.compileTime_rank1 N T vt a 2 (k + 1)
  let A' := fun r => SLC.Theorem45.sysA9 N T vt 2 ((SLC.Theorem45.rowEquiv9 N T).symm r)
  let B' := fun r => SLC.Theorem45.sysB9 N T vt 2 ((SLC.Theorem45.rowEquiv9 N T).symm r)
  let c' := fun r => SLC.Theorem45.sysC9 N T vt a (k + 1) ((SLC.Theorem45.rowEquiv9 N T).symm r)
  have hchar_edge : ∀ l,
      (∃ x, PathFrom (SLC.Chain.Edge (SLC.Transfer.ratRows A') (SLC.Transfer.ratRows B') c') x l) ↔
        l ≤ k + 1 ∧ (SLC.Iteration.emitted blank p out t (k + 1) → l ≤ k) := by
    intro l
    rw [← SLC.Theorem45.clearRatRows_over_rat A' B' c']
    exact hchar_q l
  have hbase_edge : ∃ x,
      PathFrom (SLC.Chain.Edge (SLC.Transfer.ratRows A') (SLC.Transfer.ratRows B') c') x k :=
    (hchar_edge k).mpr ⟨by omega, fun _ => le_rfl⟩
  have hdepth := SLC.Theorem45.compileConeRows_promise A' B' c' hk hbase_edge hchar_edge
  have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hPd_eq : P_depth = SLC.Theorem45.compileConeRows A' B' c' := rfl
  have hint_iff : SLC.Iteration.emitted blank p out t (k + 1) ↔
      SLC.IntegerHull.IntegerDepth P_depth.Step k := by
    change SLC.Iteration.emitted blank p out t (k + 1) ↔
      SLC.IntegerHull.IntegerDepth (SLC.Theorem45.compileConeRows A' B' c').Step k
    conv_rhs => rw [← hk_eq, SLC.IntegerHull.integerDepth_succ]
    exact hdepth.2.2.1
  have hdepth_yes : SLC.Iteration.emitted blank p out t (k + 1) →
      (SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) k ∧
        ¬ SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) (k - 1)) ∧
      (SLC.IntegerHull.RealDepth P_depth k ∧
        ¬ SLC.IntegerHull.RealDepth P_depth (k - 1)) ∧
      (SLC.IntegerHull.IntegerDepth P_depth.Step k ∧
        ¬ SLC.IntegerHull.IntegerDepth P_depth.Step (k - 1)) := by
    intro h_em
    obtain ⟨hq_y, hr_y, hz_k, hz_prev, hex⟩ := hdepth.2.2.2.1 h_em
    have hz_yes : SLC.IntegerHull.IntegerDepth (SLC.Theorem45.compileConeRows A' B' c').Step k := by
      rw [← hk_eq, SLC.IntegerHull.integerDepth_succ]; exact hz_k
    have hz_no : ¬ SLC.IntegerHull.IntegerDepth (SLC.Theorem45.compileConeRows A' B' c').Step (k - 1) := by
      by_cases hk2 : 2 ≤ k
      · rw [show k - 1 = k - 2 + 1 by omega, SLC.IntegerHull.integerDepth_succ]
        exact hz_prev hk2
      · have hk1 : k = 1 := by omega
        rw [hk1, Nat.sub_self, SLC.IntegerHull.integerDepth_zero]
        intro hno
        obtain ⟨x₀, y₀, hxy⟩ := hex
        exact hno x₀ y₀ hxy
    exact ⟨hq_y, hr_y, hz_yes, hz_no⟩
  have hdepth_no : ¬ SLC.Iteration.emitted blank p out t (k + 1) →
      (SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) (k + 1) ∧
        ¬ SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) k) ∧
      (SLC.IntegerHull.RealDepth P_depth (k + 1) ∧
        ¬ SLC.IntegerHull.RealDepth P_depth k) ∧
      (SLC.IntegerHull.IntegerDepth P_depth.Step (k + 1) ∧
        ¬ SLC.IntegerHull.IntegerDepth P_depth.Step k) := by
    intro h_no
    obtain ⟨hq_n, hr_n, hz_k1, hz_prev⟩ := hdepth.2.2.2.2 h_no
    have hz_yes : SLC.IntegerHull.IntegerDepth (SLC.Theorem45.compileConeRows A' B' c').Step (k + 1) := by
      rw [SLC.IntegerHull.integerDepth_succ]; exact hz_k1
    have hz_no : ¬ SLC.IntegerHull.IntegerDepth (SLC.Theorem45.compileConeRows A' B' c').Step k := by
      rw [← hk_eq, SLC.IntegerHull.integerDepth_succ]; exact hz_prev
    exact ⟨hq_n, hr_n, hz_yes, hz_no⟩
  -- Bit-length bounds via Lemma 46 (`tape_payload`)
  obtain ⟨a₀, b₀, c₀, d₀, hb₀, hd₀, hpt, hbits⟩ := SLC.StackCode.tape_payload e hmB t
  let bv : ℕ := 2 * B_const * (t.left.length + t.right.length + 1) + 4
  let Dv : ℕ := b₀ * d₀
  have hDv_pos : 0 < Dv := Nat.mul_pos hb₀ hd₀
  have h2pow_bits : ∀ x : ℕ, x < 2 ^ SLC.StackCode.bits x := fun x => lt_two_pow_log2_succ x
  have hb₀_lt : b₀ < 2 ^ (SLC.StackCode.bits a₀ + SLC.StackCode.bits b₀ +
      SLC.StackCode.bits c₀ + SLC.StackCode.bits d₀) :=
    (h2pow_bits b₀).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hd₀_lt : d₀ < 2 ^ (SLC.StackCode.bits a₀ + SLC.StackCode.bits b₀ +
      SLC.StackCode.bits c₀ + SLC.StackCode.bits d₀) :=
    (h2pow_bits d₀).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hDv_lt : Dv < 2 ^ (2 * bv) := by
    have hb_bv : b₀ < 2 ^ bv :=
      hb₀_lt.trans_le (Nat.pow_le_pow_right (by decide) hbits)
    have hd_bv : d₀ < 2 ^ bv :=
      hd₀_lt.trans_le (Nat.pow_le_pow_right (by decide) hbits)
    rw [show 2 * bv = bv + bv by omega, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hb_bv hd_bv
  have hv_dvd : ∀ j : Fin 4, (vt j).den ∣ Dv := by
    have hpt1 : (e.point (m + 2) t).1 = (a₀ : ℚ) / b₀ := congrArg Prod.fst hpt
    have hpt2 : (e.point (m + 2) t).2 = (c₀ : ℚ) / d₀ := congrArg Prod.snd hpt
    have hdvd1 : ((a₀ : ℚ) / b₀).den ∣ b₀ := by
      simpa only [Int.cast_natCast, Int.natAbs_natCast] using
        rat_den_dvd_of_eq_div (z := (a₀ : ℤ)) (d := b₀) (Int.ofNat_ne_zero.mpr hb₀.ne') rfl
    have hdvd2 : ((c₀ : ℚ) / d₀).den ∣ d₀ := by
      simpa only [Int.cast_natCast, Int.natAbs_natCast] using
        rat_den_dvd_of_eq_div (z := (c₀ : ℤ)) (d := d₀) (Int.ofNat_ne_zero.mpr hd₀.ne') rfl
    intro j
    fin_cases j
    · change (0 : ℚ).den ∣ Dv; simp
    · change (SLC.StackCode.code (m + 2) (e.encodeTape t).1).den ∣ Dv
      have heq : SLC.StackCode.code (m + 2) (e.encodeTape t).1 = (a₀ : ℚ) / b₀ := hpt1
      rw [heq]
      exact hdvd1.trans (dvd_mul_right b₀ d₀)
    · change (SLC.StackCode.code (m + 2) (e.encodeTape t).2).den ∣ Dv
      have heq : SLC.StackCode.code (m + 2) (e.encodeTape t).2 = (c₀ : ℚ) / d₀ := hpt2
      rw [heq]
      exact hdvd2.trans (dvd_mul_left d₀ b₀)
    · change (1 : ℚ).den ∣ Dv; simp
  have hv_abs : ∀ j : Fin 4, |vt j| ≤ 1 := by
    intro j
    have hcube := (enc t).1 j
    exact abs_le.mpr ⟨by linarith [hcube.1], hcube.2⟩
  let bk : ℕ := (encodeNat k).length + 1
  have hk_lt : k < 2 ^ (encodeNat k).length := lt_two_pow_length_encodeNat k
  have hk1_lt : k + 1 < 2 ^ bk := by
    dsimp only [bk]
    rw [pow_succ]
    have hpos : 0 < 2 ^ (encodeNat k).length := Nat.pow_pos (by decide)
    omega
  have hentry := hC₀ vt (k + 1) Dv (2 * bv) bk hDv_pos hv_dvd hv_abs hDv_lt hk1_lt
  set L : ℕ := t.left.length + t.right.length + (encodeNat k).length
  have hbit_le : C₀ + 2 * (2 * bv) + bk ≤ bitPoly.eval L := by
    simp only [bitPoly, bv, bk, L, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    have h1 : 8 * B_const * (t.left.length + t.right.length) ≤ 8 * B_const * L :=
      Nat.mul_le_mul_left (8 * B_const) (by omega)
    have h2 : (encodeNat k).length ≤ L := by omega
    nlinarith only [h1, h2]
  have hpow_bit : 2 ^ (C₀ + 2 * (2 * bv) + bk) ≤ 2 ^ bitPoly.eval L :=
    Nat.pow_le_pow_right (by decide) hbit_le
  have hdim_time : 9 ≤ dimPoly.eval L ∧ SLC.Theorem45.rowCount9 N T ≤ dimPoly.eval L := by
    simp only [dimPoly, Polynomial.eval_C]
    exact ⟨by omega, by omega⟩
  have hdim_depth : 10 ≤ dimPoly.eval L ∧ SLC.Theorem45.rowCount9 N T + 4 ≤ dimPoly.eval L := by
    simp only [dimPoly, Polynomial.eval_C]
    exact ⟨by omega, by omega⟩
  have hlen_time : (encodeThresholdInput (⟨9, SLC.Theorem45.rowCount9 N T, P_time⟩, k)).length ≤
      poly45.eval L := by
    have hle := length_encodeThresholdInput_le P_time k hdim_time.1 hdim_time.2
      (fun i j => (hentry.1 i j).trans_le hpow_bit)
      (fun i j => (hentry.2.1 i j).trans_le hpow_bit)
      (fun i => (hentry.2.2.1 i).trans_le hpow_bit)
      hk_lt
    refine hle.trans ?_
    simp only [poly45, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp]
    omega
  have hlen_depth : (encodeThresholdInput (⟨10, SLC.Theorem45.rowCount9 N T + 4, P_depth⟩, k)).length ≤
      poly45.eval L := by
    have hle := length_encodeThresholdInput_le P_depth k hdim_depth.1 hdim_depth.2
      (fun i j => (hentry.2.2.2.1 i j).trans_le hpow_bit)
      (fun i j => (hentry.2.2.2.2.1 i j).trans_le hpow_bit)
      (fun i => (hentry.2.2.2.2.2 i).trans_le hpow_bit)
      hk_lt
    refine hle.trans ?_
    simp only [poly45, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_comp]
    omega
  exact ⟨hbnd_q, hbnd_r, hrank1.1, hrank1.2, hrt_q.1, hrt_r.1, hrt_q_iff, hrt_r_iff,
    hdepth.1, hdepth.2.1, hint_iff, hdepth_yes, hdepth_no, hlen_time, hlen_depth⟩

/-- Fixed 9-variable runtime row count for a finite one-tape machine `(blank, p, out)`. -/
noncomputable def theorem45TimeRowCount {α σ : Type} [Fintype α] [Fintype σ] [Nonempty σ]
    (blank : α) (p : SLC.StackCode.Program α σ) (out : σ → Prop) : ℕ :=
  Classical.choose (theorem45_compiled_exists blank p out)

/-- Fixed 10-variable depth row count for a finite one-tape machine `(blank, p, out)`. -/
noncomputable def theorem45DepthRowCount {α σ : Type} [Fintype α] [Fintype σ] [Nonempty σ]
    (blank : α) (p : SLC.StackCode.Program α σ) (out : σ → Prop) : ℕ :=
  Classical.choose (Classical.choose_spec (theorem45_compiled_exists blank p out))

/-- Canonical Theorem 45 compiler `(t, k) ↦ (P_time, P_depth)` with polynomial bit-size bounds. -/
noncomputable def theorem45Compile {α σ : Type} [Fintype α] [Fintype σ] [Nonempty σ]
    (blank : α) (p : SLC.StackCode.Program α σ) (out : σ → Prop) :
    SLC.StackCode.Tape α σ → ℕ →
      Rows 9 (theorem45TimeRowCount blank p out) × Rows 10 (theorem45DepthRowCount blank p out) :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (theorem45_compiled_exists blank p out)))

/-- Polynomial bit-size bound polynomial for `theorem45Compile`. -/
noncomputable def theorem45SizePoly {α σ : Type} [Fintype α] [Fintype σ] [Nonempty σ]
    (blank : α) (p : SLC.StackCode.Program α σ) (out : σ → Prop) : Polynomial ℕ :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (theorem45_compiled_exists blank p out))))

/-- Complete specification of `theorem45Compile` including Lemma 46 / Theorem 45 promises
and polynomial serialized bit-length bounds in `t.left.length + t.right.length + (encodeNat k).length`. -/
theorem theorem45Compile_spec {α σ : Type} [Fintype α] [Fintype σ] [Nonempty σ]
    (blank : α) (p : SLC.StackCode.Program α σ) (out : σ → Prop)
    (t : SLC.StackCode.Tape α σ) (k : ℕ) (hk : 1 ≤ k) :
    let P_time := (theorem45Compile blank p out t k).1
    let P_depth := (theorem45Compile blank p out t k).2
    let L := t.left.length + t.right.length + (encodeNat k).length
    SLC.Isolation.Bounded ℚ P_time ∧
    SLC.Isolation.Bounded ℝ P_time ∧
    SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_time) 1 ∧
    SLC.IntegerHull.RealDepth P_time 1 ∧
    (SLC.Theorem45.maxRuntime_ℚ P_time = k ∨ SLC.Theorem45.maxRuntime_ℚ P_time = k + 1) ∧
    (SLC.Theorem45.maxRuntime_ℝ P_time = k ∨ SLC.Theorem45.maxRuntime_ℝ P_time = k + 1) ∧
    (SLC.Iteration.emitted blank p out t (k + 1) ↔
      ∀ z s, PathFrom (SLC.Separations.Over ℚ P_time) z s → s ≤ k) ∧
    (SLC.Iteration.emitted blank p out t (k + 1) ↔
      ∀ z s, PathFrom (SLC.Separations.Over ℝ P_time) z s → s ≤ k) ∧
    (SLC.Iteration.emitted blank p out t (k + 1) ↔
      SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) k) ∧
    (SLC.Iteration.emitted blank p out t (k + 1) ↔
      SLC.IntegerHull.RealDepth P_depth k) ∧
    (SLC.Iteration.emitted blank p out t (k + 1) ↔
      SLC.IntegerHull.IntegerDepth P_depth.Step k) ∧
    (SLC.Iteration.emitted blank p out t (k + 1) →
      (SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) k ∧
        ¬ SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) (k - 1)) ∧
      (SLC.IntegerHull.RealDepth P_depth k ∧
        ¬ SLC.IntegerHull.RealDepth P_depth (k - 1)) ∧
      (SLC.IntegerHull.IntegerDepth P_depth.Step k ∧
        ¬ SLC.IntegerHull.IntegerDepth P_depth.Step (k - 1))) ∧
    (¬ SLC.Iteration.emitted blank p out t (k + 1) →
      (SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) (k + 1) ∧
        ¬ SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P_depth) k) ∧
      (SLC.IntegerHull.RealDepth P_depth (k + 1) ∧
        ¬ SLC.IntegerHull.RealDepth P_depth k) ∧
      (SLC.IntegerHull.IntegerDepth P_depth.Step (k + 1) ∧
        ¬ SLC.IntegerHull.IntegerDepth P_depth.Step k)) ∧
    (encodeThresholdInput (⟨9, theorem45TimeRowCount blank p out, P_time⟩, k)).length ≤
      (theorem45SizePoly blank p out).eval L ∧
    (encodeThresholdInput (⟨10, theorem45DepthRowCount blank p out, P_depth⟩, k)).length ≤
      (theorem45SizePoly blank p out).eval L :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (theorem45_compiled_exists blank p out)))) t k hk

/-! ### Serialization of One-Tape Machine Instances `(t, k)` and Promise Sublanguages -/

/-- Canonical self-delimiting binary serializer for a finite one-tape configuration `Tape α σ`. -/
noncomputable def encodeFinTape {α σ : Type} [Fintype α] [Fintype σ]
    (t : SLC.StackCode.Tape α σ) : Word :=
  let eα := Fintype.equivFin α
  let eσ := Fintype.equivFin σ
  pair (encodeList (fun a => encodeNat (eα a).val) t.left)
    (pair (encodeNat (eσ t.state).val)
      (pair (encodeNat (eα t.head).val)
        (encodeList (fun a => encodeNat (eα a).val) t.right)))

private noncomputable def decodeFinA (α : Type) [Fintype α] (u : Word) : Option α :=
  match decodeNat u with
  | some k => if hk : k < Fintype.card α then some ((Fintype.equivFin α).symm ⟨k, hk⟩) else none
  | none => none

/-- Total inverse decoder for `encodeFinTape`. -/
noncomputable def decodeFinTape (α σ : Type) [Fintype α] [Fintype σ] (w : Word) :
    Option (SLC.StackCode.Tape α σ) :=
  let eσ := Fintype.equivFin σ
  match unpair w with
  | some (wl, r1) =>
    match decodeList (decodeFinA α) wl, unpair r1 with
    | some left, some (ws, r2) =>
      match decodeNat ws, unpair r2 with
      | some s, some (wh, wr) =>
        if hs : s < Fintype.card σ then
          match decodeFinA α wh, decodeList (decodeFinA α) wr with
          | some head, some right => some ⟨left, eσ.symm ⟨s, hs⟩, head, right⟩
          | _, _ => none
        else none
      | _, _ => none
    | _, _ => none
  | none => none

private theorem decodeFinA_encode {α : Type} [Fintype α] (a : α) :
    decodeFinA α (encodeNat ((Fintype.equivFin α) a).val) = some a := by
  unfold decodeFinA
  simp only [decodeNat_encodeNat, ((Fintype.equivFin α) a).isLt, ↓reduceDIte,
    Fin.eta, Equiv.symm_apply_apply]

private theorem decodeFinA_eq_some_iff {α : Type} [Fintype α] (u : Word) (a : α) :
    decodeFinA α u = some a ↔ u = encodeNat ((Fintype.equivFin α) a).val := by
  constructor
  · intro h
    unfold decodeFinA at h
    cases hd : decodeNat u with
    | none => simp [hd] at h
    | some k =>
      simp only [hd] at h
      split_ifs at h with hk
      · obtain rfl := Option.some.inj h
        have hku : u = encodeNat k := (decodeNat_eq_some_iff u k).mp hd
        simp [hku]
  · rintro rfl
    exact decodeFinA_encode a

@[simp] theorem decodeFinTape_encodeFinTape {α σ : Type} [Fintype α] [Fintype σ]
    (t : SLC.StackCode.Tape α σ) :
    decodeFinTape α σ (encodeFinTape t) = some t := by
  cases t with
  | mk left state head right =>
    unfold decodeFinTape encodeFinTape
    simp only [unpair_pair, decodeList_encodeList (decodeFinA_encode (α := α)),
      decodeNat_encodeNat, ((Fintype.equivFin σ) state).isLt, ↓reduceDIte,
      decodeFinA_encode, Fin.eta, Equiv.symm_apply_apply]

theorem decodeFinTape_eq_some_iff {α σ : Type} [Fintype α] [Fintype σ]
    (w : Word) (t : SLC.StackCode.Tape α σ) :
    decodeFinTape α σ w = some t ↔ w = encodeFinTape t := by
  constructor
  · intro hw
    unfold decodeFinTape at hw
    cases hu0 : unpair w with
    | none => simp [hu0] at hw
    | some p0 =>
      rcases p0 with ⟨wl, r1⟩
      simp only [hu0] at hw
      cases hdl : decodeList (decodeFinA α) wl with
      | none => simp [hdl] at hw
      | some left =>
        cases hu1 : unpair r1 with
        | none => simp [hdl, hu1] at hw
        | some p1 =>
          rcases p1 with ⟨ws, r2⟩
          simp only [hdl, hu1] at hw
          cases hds : decodeNat ws with
          | none => simp [hds] at hw
          | some s =>
            cases hu2 : unpair r2 with
            | none => simp [hds, hu2] at hw
            | some p2 =>
              rcases p2 with ⟨wh, wr⟩
              simp only [hds, hu2] at hw
              split at hw
              · rename_i hs
                cases hdh : decodeFinA α wh with
                | none => simp [hdh] at hw
                | some head =>
                  cases hdr : decodeList (decodeFinA α) wr with
                  | none => simp [hdh, hdr] at hw
                  | some right =>
                    simp only [hdh, hdr, Option.some.injEq] at hw
                    subst hw
                    have hwl := (decodeList_eq_some_iff (decodeFinA_eq_some_iff (α := α)) wl left).mp hdl
                    have hwr := (decodeList_eq_some_iff (decodeFinA_eq_some_iff (α := α)) wr right).mp hdr
                    have hws := (decodeNat_eq_some_iff ws s).mp hds
                    have hwh := (decodeFinA_eq_some_iff wh head).mp hdh
                    rw [pair_of_unpair hu0, pair_of_unpair hu1, pair_of_unpair hu2,
                      hwl, hws, hwh, hwr]
                    simp [encodeFinTape]
              · simp at hw
  · rintro rfl
    exact decodeFinTape_encodeFinTape t

/-- Canonical serializer for a one-tape machine instance `(t, k)` with binary horizon `k`. -/
noncomputable def encodeTapeHorizon {α σ : Type} [Fintype α] [Fintype σ]
    (t : SLC.StackCode.Tape α σ) (k : ℕ) : Word :=
  pair (encodeFinTape t) (encodeNat k)

/-- Total inverse decoder for `encodeTapeHorizon`. -/
noncomputable def decodeTapeHorizon (α σ : Type) [Fintype α] [Fintype σ] (w : Word) :
    Option (SLC.StackCode.Tape α σ × ℕ) :=
  match unpair w with
  | some (wt, wk) =>
    match decodeFinTape α σ wt, decodeNat wk with
    | some t, some k => some (t, k)
    | _, _ => none
  | none => none

@[simp] theorem decodeTapeHorizon_encodeTapeHorizon {α σ : Type} [Fintype α] [Fintype σ]
    (t : SLC.StackCode.Tape α σ) (k : ℕ) :
    decodeTapeHorizon α σ (encodeTapeHorizon t k) = some (t, k) := by
  unfold decodeTapeHorizon encodeTapeHorizon
  simp only [unpair_pair, decodeFinTape_encodeFinTape, decodeNat_encodeNat]

theorem decodeTapeHorizon_eq_some_iff {α σ : Type} [Fintype α] [Fintype σ]
    (w : Word) (tk : SLC.StackCode.Tape α σ × ℕ) :
    decodeTapeHorizon α σ w = some tk ↔ w = encodeTapeHorizon tk.1 tk.2 := by
  constructor
  · intro hw
    unfold decodeTapeHorizon at hw
    cases hu : unpair w with
    | none => simp [hu] at hw
    | some p =>
      rcases p with ⟨wt, wk⟩
      simp only [hu] at hw
      cases hdt : decodeFinTape α σ wt with
      | none => simp [hdt] at hw
      | some t =>
        cases hdk : decodeNat wk with
        | none => simp [hdt, hdk] at hw
        | some k =>
          simp only [hdt, hdk, Option.some.injEq] at hw
          subst hw
          rw [pair_of_unpair hu, (decodeFinTape_eq_some_iff wt t).mp hdt,
            (decodeNat_eq_some_iff wk k).mp hdk]
          rfl
  · rintro rfl
    exact decodeTapeHorizon_encodeTapeHorizon tk.1 tk.2

theorem tapeHorizon_converse_bounds {α σ : Type} [Fintype α] [Fintype σ]
    (t : SLC.StackCode.Tape α σ) (k : ℕ) :
    t.left.length + t.right.length + (encodeNat k).length ≤
      (encodeTapeHorizon t k).length := by
  have hl : 2 * t.left.length ≤
      (encodeList (fun a => encodeNat ((Fintype.equivFin α) a).val) t.left).length :=
    length_le_encodeList _ t.left
  have hr : 2 * t.right.length ≤
      (encodeList (fun a => encodeNat ((Fintype.equivFin α) a).val) t.right).length :=
    length_le_encodeList _ t.right
  have ht : t.left.length + t.right.length ≤ (encodeFinTape t).length := by
    unfold encodeFinTape
    simp only [length_pair]
    omega
  unfold encodeTapeHorizon
  simp only [length_pair]
  omega

/-- Bounded-horizon one-tape machine acceptance language (`1 ≤ k ∧ emitted blank p out t (k + 1)`). -/
def emittedHorizonLang {α σ : Type} [Fintype α] [Fintype σ]
    (blank : α) (p : SLC.StackCode.Program α σ) (out : σ → Prop) : Lang :=
  fun w => ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ),
    decodeTapeHorizon α σ w = some (t, k) ∧
    1 ≤ k ∧
    SLC.Iteration.emitted blank p out t (k + 1)

/-- 9-variable bounded 1-component `{k, k + 1}` rational runtime promise sublanguage. -/
def fieldRuntimePromise9RatLang : Lang :=
  fun w => ∃ (r : ℕ) (P : Rows 9 r) (k : ℕ),
    w = encodeThresholdInput (⟨9, r, P⟩, k) ∧
    1 ≤ k ∧
    SLC.Isolation.Bounded ℚ P ∧
    SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) 1 ∧
    (SLC.Theorem45.maxRuntime_ℚ P = k ∨ SLC.Theorem45.maxRuntime_ℚ P = k + 1) ∧
    ∀ z t, PathFrom (SLC.Separations.Over ℚ P) z t → t ≤ k

/-- 9-variable bounded 1-component `{k, k + 1}` real runtime promise sublanguage. -/
def fieldRuntimePromise9RealLang : Lang :=
  fun w => ∃ (r : ℕ) (P : Rows 9 r) (k : ℕ),
    w = encodeThresholdInput (⟨9, r, P⟩, k) ∧
    1 ≤ k ∧
    SLC.Isolation.Bounded ℝ P ∧
    SLC.IntegerHull.RealDepth P 1 ∧
    (SLC.Theorem45.maxRuntime_ℝ P = k ∨ SLC.Theorem45.maxRuntime_ℝ P = k + 1) ∧
    ∀ z t, PathFrom (SLC.Separations.Over ℝ P) z t → t ≤ k

/-- 10-variable `{k, k + 1}` exact rational depth promise sublanguage. -/
def fieldDepthPromise10RatLang : Lang :=
  fun w => ∃ (r : ℕ) (P : Rows 10 r) (k : ℕ),
    w = encodeThresholdInput (⟨10, r, P⟩, k) ∧
    1 ≤ k ∧
    ((SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) k ∧
      ¬ SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) (k - 1)) ∨
     (SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) (k + 1) ∧
      ¬ SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) k)) ∧
    SLC.IntegerHull.Depth (SLC.Separations.Over ℚ P) k

/-- 10-variable `{k, k + 1}` exact real depth promise sublanguage. -/
def fieldDepthPromise10RealLang : Lang :=
  fun w => ∃ (r : ℕ) (P : Rows 10 r) (k : ℕ),
    w = encodeThresholdInput (⟨10, r, P⟩, k) ∧
    1 ≤ k ∧
    ((SLC.IntegerHull.RealDepth P k ∧ ¬ SLC.IntegerHull.RealDepth P (k - 1)) ∨
     (SLC.IntegerHull.RealDepth P (k + 1) ∧ ¬ SLC.IntegerHull.RealDepth P k)) ∧
    SLC.IntegerHull.RealDepth P k

/-- 10-variable `{k, k + 1}` exact integer depth promise sublanguage. -/
def integerDepthPromise10Lang : Lang :=
  fun w => ∃ (r : ℕ) (P : Rows 10 r) (k : ℕ),
    w = encodeThresholdInput (⟨10, r, P⟩, k) ∧
    1 ≤ k ∧
    ((SLC.IntegerHull.IntegerDepth P.Step k ∧
      ¬ SLC.IntegerHull.IntegerDepth P.Step (k - 1)) ∨
     (SLC.IntegerHull.IntegerDepth P.Step (k + 1) ∧
      ¬ SLC.IntegerHull.IntegerDepth P.Step k)) ∧
    SLC.IntegerHull.IntegerDepth P.Step k

private theorem decodeThresholdInput_nil : decodeThresholdInput [] = none := by
  simp [decodeThresholdInput, unpair]

private theorem encodeThresholdInput_ne_nil (X : ThresholdInput) :
    encodeThresholdInput X ≠ [] :=
  pair_ne_nil _ _

private theorem sigma_rows_eq_of_encodeThresholdInput_eq {n₁ r₁ n₂ r₂ : ℕ}
    {P₁ : Rows n₁ r₁} {P₂ : Rows n₂ r₂} {k₁ k₂ : ℕ}
    (h : encodeThresholdInput (⟨n₁, r₁, P₁⟩, k₁) = encodeThresholdInput (⟨n₂, r₂, P₂⟩, k₂)) :
    n₁ = n₂ ∧ r₁ = r₂ ∧ k₁ = k₂ := by
  have hi := encodeThresholdInput_injective h
  have h1 := congrArg Prod.fst hi
  have h2 := congrArg Prod.snd hi
  simp only [Sigma.mk.inj_iff] at h1
  obtain ⟨rfl, h1'⟩ := h1
  simp only [heq_eq_eq, Sigma.mk.inj_iff] at h1'
  exact ⟨rfl, h1'.1, h2⟩

/-- **Theorem 45 (`EXPTIME`-Hardness)**:
Given an `EXPTIMEHard M` bounded-horizon one-tape machine acceptance language
`emittedHorizonLang blank p out` and polynomial-time compilers in `M` realizing
`theorem45Compile blank p out`, all 5 `EXPTIME` binary-threshold languages AND the
9-variable bounded 1-component `{k, k + 1}` runtime and 10-variable `{k, k + 1}`
exact-depth promise sublanguages over `ℚ`, `ℝ`, and `ℤ` are `EXPTIME`-hard. -/
theorem theorem45_exptimeHard (M : CostModel) {α σ : Type} [Fintype α] [Fintype σ] [Nonempty σ]
    (blank : α) (p : SLC.StackCode.Program α σ) (out : σ → Prop)
    (hExpHard : EXPTIMEHard M (emittedHorizonLang blank p out))
    (g_time : Word → Word) (p_time : M.Program) (t_time : ℕ → ℕ)
    (ht_time : PolyTime t_time) (hcomp_time : Computes M p_time g_time t_time)
    (hg_time_valid : ∀ (t : SLC.StackCode.Tape α σ) (k : ℕ), 1 ≤ k →
      g_time (encodeTapeHorizon t k) =
        encodeThresholdInput (⟨9, theorem45TimeRowCount blank p out,
          (theorem45Compile blank p out t k).1⟩, k))
    (hg_time_bad : ∀ x : Word,
      (¬ ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ),
        x = encodeTapeHorizon t k ∧ 1 ≤ k) → g_time x = [])
    (g_depth : Word → Word) (p_depth : M.Program) (t_depth : ℕ → ℕ)
    (ht_depth : PolyTime t_depth) (hcomp_depth : Computes M p_depth g_depth t_depth)
    (hg_depth_valid : ∀ (t : SLC.StackCode.Tape α σ) (k : ℕ), 1 ≤ k →
      g_depth (encodeTapeHorizon t k) =
        encodeThresholdInput (⟨10, theorem45DepthRowCount blank p out,
          (theorem45Compile blank p out t k).2⟩, k))
    (hg_depth_bad : ∀ x : Word,
      (¬ ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ),
        x = encodeTapeHorizon t k ∧ 1 ≤ k) → g_depth x = []) :
    EXPTIMEHard M fieldRuntimePromise9RatLang ∧
    EXPTIMEHard M fieldRuntimePromise9RealLang ∧
    EXPTIMEHard M fieldRuntimeThresholdRatLang ∧
    EXPTIMEHard M fieldRuntimeThresholdRealLang ∧
    EXPTIMEHard M fieldDepthPromise10RatLang ∧
    EXPTIMEHard M fieldDepthPromise10RealLang ∧
    EXPTIMEHard M integerDepthPromise10Lang ∧
    EXPTIMEHard M fieldDepthThresholdRatLang ∧
    EXPTIMEHard M fieldDepthThresholdRealLang ∧
    EXPTIMEHard M integerDepthThresholdLang := by
  have hred_time_prom9_rat :
      PolyReducible M (emittedHorizonLang blank p out) fieldRuntimePromise9RatLang := by
    refine ⟨g_time, p_time, t_time, ht_time, hcomp_time, fun x => ?_⟩
    by_cases hx : ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ), x = encodeTapeHorizon t k ∧ 1 ≤ k
    · obtain ⟨t, k, rfl, hk⟩ := hx
      have hspec := theorem45Compile_spec blank p out t k hk
      rw [hg_time_valid t k hk]
      constructor
      · rintro ⟨t', k', hdec, _, hem⟩
        rw [decodeTapeHorizon_encodeTapeHorizon] at hdec
        cases Option.some.inj hdec
        exact ⟨_, _, k, rfl, hk, hspec.1, hspec.2.2.1, hspec.2.2.2.2.1,
          hspec.2.2.2.2.2.2.1.mp hem⟩
      · rintro ⟨r', P', k', heq, _, _, _, _, hrt⟩
        have hidx := encodeThresholdInput_injective heq
        have h1 := congrArg Prod.fst hidx
        have h2 := congrArg Prod.snd hidx
        simp only [Sigma.mk.inj_iff] at h1
        obtain ⟨_, h1'⟩ := h1
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at h1'
        obtain ⟨rfl, hP'⟩ := h1'
        have hPeq : (theorem45Compile blank p out t k).1 = P' := eq_of_heq hP'
        subst hPeq; subst h2
        exact ⟨t, k, decodeTapeHorizon_encodeTapeHorizon t k, hk,
          hspec.2.2.2.2.2.2.1.mpr hrt⟩
    · rw [hg_time_bad x hx]
      constructor
      · rintro ⟨t, k, hdec, hk, _⟩
        exact absurd ⟨t, k, (decodeTapeHorizon_eq_some_iff x (t, k)).mp hdec, hk⟩ hx
      · rintro ⟨r', P', k', heq, _⟩
        exact absurd heq.symm (encodeThresholdInput_ne_nil _)
  have hred_time_prom9_real :
      PolyReducible M (emittedHorizonLang blank p out) fieldRuntimePromise9RealLang := by
    refine ⟨g_time, p_time, t_time, ht_time, hcomp_time, fun x => ?_⟩
    by_cases hx : ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ), x = encodeTapeHorizon t k ∧ 1 ≤ k
    · obtain ⟨t, k, rfl, hk⟩ := hx
      have hspec := theorem45Compile_spec blank p out t k hk
      rw [hg_time_valid t k hk]
      constructor
      · rintro ⟨t', k', hdec, _, hem⟩
        rw [decodeTapeHorizon_encodeTapeHorizon] at hdec
        cases Option.some.inj hdec
        exact ⟨_, _, k, rfl, hk, hspec.2.1, hspec.2.2.2.1, hspec.2.2.2.2.2.1,
          hspec.2.2.2.2.2.2.2.1.mp hem⟩
      · rintro ⟨r', P', k', heq, _, _, _, _, hrt⟩
        have hidx := encodeThresholdInput_injective heq
        have h1 := congrArg Prod.fst hidx
        have h2 := congrArg Prod.snd hidx
        simp only [Sigma.mk.inj_iff] at h1
        obtain ⟨_, h1'⟩ := h1
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at h1'
        obtain ⟨rfl, hP'⟩ := h1'
        have hPeq : (theorem45Compile blank p out t k).1 = P' := eq_of_heq hP'
        subst hPeq; subst h2
        exact ⟨t, k, decodeTapeHorizon_encodeTapeHorizon t k, hk,
          hspec.2.2.2.2.2.2.2.1.mpr hrt⟩
    · rw [hg_time_bad x hx]
      constructor
      · rintro ⟨t, k, hdec, hk, _⟩
        exact absurd ⟨t, k, (decodeTapeHorizon_eq_some_iff x (t, k)).mp hdec, hk⟩ hx
      · rintro ⟨r', P', k', heq, _⟩
        exact absurd heq.symm (encodeThresholdInput_ne_nil _)
  have hred_time_full_rat :
      PolyReducible M (emittedHorizonLang blank p out) fieldRuntimeThresholdRatLang := by
    refine ⟨g_time, p_time, t_time, ht_time, hcomp_time, fun x => ?_⟩
    by_cases hx : ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ), x = encodeTapeHorizon t k ∧ 1 ≤ k
    · obtain ⟨t, k, rfl, hk⟩ := hx
      have hspec := theorem45Compile_spec blank p out t k hk
      rw [hg_time_valid t k hk]
      constructor
      · rintro ⟨t', k', hdec, _, hem⟩
        rw [decodeTapeHorizon_encodeTapeHorizon] at hdec
        cases Option.some.inj hdec
        exact ⟨9, _, _, k, decodeThresholdInput_encodeThresholdInput _,
          hspec.2.2.2.2.2.2.1.mp hem⟩
      · rintro ⟨n', r', P', k', hdec, hrt⟩
        rw [decodeThresholdInput_encodeThresholdInput] at hdec
        cases Option.some.inj hdec
        exact ⟨t, k, decodeTapeHorizon_encodeTapeHorizon t k, hk,
          hspec.2.2.2.2.2.2.1.mpr hrt⟩
    · rw [hg_time_bad x hx]
      constructor
      · rintro ⟨t, k, hdec, hk, _⟩
        exact absurd ⟨t, k, (decodeTapeHorizon_eq_some_iff x (t, k)).mp hdec, hk⟩ hx
      · rintro ⟨n', r', P', k', hdec, _⟩
        rw [decodeThresholdInput_nil] at hdec
        simp at hdec
  have hred_depth_prom10_rat :
      PolyReducible M (emittedHorizonLang blank p out) fieldDepthPromise10RatLang := by
    refine ⟨g_depth, p_depth, t_depth, ht_depth, hcomp_depth, fun x => ?_⟩
    by_cases hx : ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ), x = encodeTapeHorizon t k ∧ 1 ≤ k
    · obtain ⟨t, k, rfl, hk⟩ := hx
      have hspec := theorem45Compile_spec blank p out t k hk
      rw [hg_depth_valid t k hk]
      constructor
      · rintro ⟨t', k', hdec, _, hem⟩
        rw [decodeTapeHorizon_encodeTapeHorizon] at hdec
        cases Option.some.inj hdec
        exact ⟨_, _, k, rfl, hk, Or.inl (hspec.2.2.2.2.2.2.2.2.2.2.2.1 hem).1,
          hspec.2.2.2.2.2.2.2.2.1.mp hem⟩
      · rintro ⟨r', P', k', heq, _, _, hdep⟩
        have hidx := encodeThresholdInput_injective heq
        have h1 := congrArg Prod.fst hidx
        have h2 := congrArg Prod.snd hidx
        simp only [Sigma.mk.inj_iff] at h1
        obtain ⟨_, h1'⟩ := h1
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at h1'
        obtain ⟨rfl, hP'⟩ := h1'
        have hPeq : (theorem45Compile blank p out t k).2 = P' := eq_of_heq hP'
        subst hPeq; subst h2
        exact ⟨t, k, decodeTapeHorizon_encodeTapeHorizon t k, hk,
          hspec.2.2.2.2.2.2.2.2.1.mpr hdep⟩
    · rw [hg_depth_bad x hx]
      constructor
      · rintro ⟨t, k, hdec, hk, _⟩
        exact absurd ⟨t, k, (decodeTapeHorizon_eq_some_iff x (t, k)).mp hdec, hk⟩ hx
      · rintro ⟨r', P', k', heq, _⟩
        exact absurd heq.symm (encodeThresholdInput_ne_nil _)
  have hred_depth_prom10_real :
      PolyReducible M (emittedHorizonLang blank p out) fieldDepthPromise10RealLang := by
    refine ⟨g_depth, p_depth, t_depth, ht_depth, hcomp_depth, fun x => ?_⟩
    by_cases hx : ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ), x = encodeTapeHorizon t k ∧ 1 ≤ k
    · obtain ⟨t, k, rfl, hk⟩ := hx
      have hspec := theorem45Compile_spec blank p out t k hk
      rw [hg_depth_valid t k hk]
      constructor
      · rintro ⟨t', k', hdec, _, hem⟩
        rw [decodeTapeHorizon_encodeTapeHorizon] at hdec
        cases Option.some.inj hdec
        exact ⟨_, _, k, rfl, hk, Or.inl (hspec.2.2.2.2.2.2.2.2.2.2.2.1 hem).2.1,
          hspec.2.2.2.2.2.2.2.2.2.1.mp hem⟩
      · rintro ⟨r', P', k', heq, _, _, hdep⟩
        have hidx := encodeThresholdInput_injective heq
        have h1 := congrArg Prod.fst hidx
        have h2 := congrArg Prod.snd hidx
        simp only [Sigma.mk.inj_iff] at h1
        obtain ⟨_, h1'⟩ := h1
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at h1'
        obtain ⟨rfl, hP'⟩ := h1'
        have hPeq : (theorem45Compile blank p out t k).2 = P' := eq_of_heq hP'
        subst hPeq; subst h2
        exact ⟨t, k, decodeTapeHorizon_encodeTapeHorizon t k, hk,
          hspec.2.2.2.2.2.2.2.2.2.1.mpr hdep⟩
    · rw [hg_depth_bad x hx]
      constructor
      · rintro ⟨t, k, hdec, hk, _⟩
        exact absurd ⟨t, k, (decodeTapeHorizon_eq_some_iff x (t, k)).mp hdec, hk⟩ hx
      · rintro ⟨r', P', k', heq, _⟩
        exact absurd heq.symm (encodeThresholdInput_ne_nil _)
  have hred_depth_prom10_int :
      PolyReducible M (emittedHorizonLang blank p out) integerDepthPromise10Lang := by
    refine ⟨g_depth, p_depth, t_depth, ht_depth, hcomp_depth, fun x => ?_⟩
    by_cases hx : ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ), x = encodeTapeHorizon t k ∧ 1 ≤ k
    · obtain ⟨t, k, rfl, hk⟩ := hx
      have hspec := theorem45Compile_spec blank p out t k hk
      rw [hg_depth_valid t k hk]
      constructor
      · rintro ⟨t', k', hdec, _, hem⟩
        rw [decodeTapeHorizon_encodeTapeHorizon] at hdec
        cases Option.some.inj hdec
        exact ⟨_, _, k, rfl, hk, Or.inl (hspec.2.2.2.2.2.2.2.2.2.2.2.1 hem).2.2,
          hspec.2.2.2.2.2.2.2.2.2.2.1.mp hem⟩
      · rintro ⟨r', P', k', heq, _, _, hdep⟩
        have hidx := encodeThresholdInput_injective heq
        have h1 := congrArg Prod.fst hidx
        have h2 := congrArg Prod.snd hidx
        simp only [Sigma.mk.inj_iff] at h1
        obtain ⟨_, h1'⟩ := h1
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at h1'
        obtain ⟨rfl, hP'⟩ := h1'
        have hPeq : (theorem45Compile blank p out t k).2 = P' := eq_of_heq hP'
        subst hPeq; subst h2
        exact ⟨t, k, decodeTapeHorizon_encodeTapeHorizon t k, hk,
          hspec.2.2.2.2.2.2.2.2.2.2.1.mpr hdep⟩
    · rw [hg_depth_bad x hx]
      constructor
      · rintro ⟨t, k, hdec, hk, _⟩
        exact absurd ⟨t, k, (decodeTapeHorizon_eq_some_iff x (t, k)).mp hdec, hk⟩ hx
      · rintro ⟨r', P', k', heq, _⟩
        exact absurd heq.symm (encodeThresholdInput_ne_nil _)
  have hred_depth_full_rat :
      PolyReducible M (emittedHorizonLang blank p out) fieldDepthThresholdRatLang := by
    refine ⟨g_depth, p_depth, t_depth, ht_depth, hcomp_depth, fun x => ?_⟩
    by_cases hx : ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ), x = encodeTapeHorizon t k ∧ 1 ≤ k
    · obtain ⟨t, k, rfl, hk⟩ := hx
      have hspec := theorem45Compile_spec blank p out t k hk
      rw [hg_depth_valid t k hk]
      constructor
      · rintro ⟨t', k', hdec, _, hem⟩
        rw [decodeTapeHorizon_encodeTapeHorizon] at hdec
        cases Option.some.inj hdec
        exact ⟨10, _, _, k, decodeThresholdInput_encodeThresholdInput _,
          hspec.2.2.2.2.2.2.2.2.1.mp hem⟩
      · rintro ⟨n', r', P', k', hdec, hdep⟩
        rw [decodeThresholdInput_encodeThresholdInput] at hdec
        cases Option.some.inj hdec
        exact ⟨t, k, decodeTapeHorizon_encodeTapeHorizon t k, hk,
          hspec.2.2.2.2.2.2.2.2.1.mpr hdep⟩
    · rw [hg_depth_bad x hx]
      constructor
      · rintro ⟨t, k, hdec, hk, _⟩
        exact absurd ⟨t, k, (decodeTapeHorizon_eq_some_iff x (t, k)).mp hdec, hk⟩ hx
      · rintro ⟨n', r', P', k', hdec, _⟩
        rw [decodeThresholdInput_nil] at hdec
        simp at hdec
  have hred_depth_full_int :
      PolyReducible M (emittedHorizonLang blank p out) integerDepthThresholdLang := by
    refine ⟨g_depth, p_depth, t_depth, ht_depth, hcomp_depth, fun x => ?_⟩
    by_cases hx : ∃ (t : SLC.StackCode.Tape α σ) (k : ℕ), x = encodeTapeHorizon t k ∧ 1 ≤ k
    · obtain ⟨t, k, rfl, hk⟩ := hx
      have hspec := theorem45Compile_spec blank p out t k hk
      rw [hg_depth_valid t k hk]
      constructor
      · rintro ⟨t', k', hdec, _, hem⟩
        rw [decodeTapeHorizon_encodeTapeHorizon] at hdec
        cases Option.some.inj hdec
        exact ⟨10, _, _, k, decodeThresholdInput_encodeThresholdInput _,
          hspec.2.2.2.2.2.2.2.2.2.2.1.mp hem⟩
      · rintro ⟨n', r', P', k', hdec, hdep⟩
        rw [decodeThresholdInput_encodeThresholdInput] at hdec
        cases Option.some.inj hdec
        exact ⟨t, k, decodeTapeHorizon_encodeTapeHorizon t k, hk,
          hspec.2.2.2.2.2.2.2.2.2.2.1.mpr hdep⟩
    · rw [hg_depth_bad x hx]
      constructor
      · rintro ⟨t, k, hdec, hk, _⟩
        exact absurd ⟨t, k, (decodeTapeHorizon_eq_some_iff x (t, k)).mp hdec, hk⟩ hx
      · rintro ⟨n', r', P', k', hdec, _⟩
        rw [decodeThresholdInput_nil] at hdec
        simp at hdec
  have hTimeRat := EXPTIMEHard.of_reducible M hExpHard hred_time_full_rat
  have hTimeReal : EXPTIMEHard M fieldRuntimeThresholdRealLang := by
    simpa only [fieldRuntimeThresholdRatLang_eq_real] using hTimeRat
  have hDepthRat := EXPTIMEHard.of_reducible M hExpHard hred_depth_full_rat
  have hDepthReal : EXPTIMEHard M fieldDepthThresholdRealLang := by
    simpa only [fieldDepthThresholdRatLang_eq_real] using hDepthRat
  exact ⟨EXPTIMEHard.of_reducible M hExpHard hred_time_prom9_rat,
    EXPTIMEHard.of_reducible M hExpHard hred_time_prom9_real,
    hTimeRat,
    hTimeReal,
    EXPTIMEHard.of_reducible M hExpHard hred_depth_prom10_rat,
    EXPTIMEHard.of_reducible M hExpHard hred_depth_prom10_real,
    EXPTIMEHard.of_reducible M hExpHard hred_depth_prom10_int,
    hDepthRat,
    hDepthReal,
    EXPTIMEHard.of_reducible M hExpHard hred_depth_full_int⟩

/-- **Theorem 45 (`EXPTIME`-Completeness)**:
Combines `EXPTIME`-hardness with `InEXPTIME` membership for all 5 binary-threshold
`EXPTIME` languages (`fieldRuntimeThresholdRatLang`, `fieldRuntimeThresholdRealLang`,
`fieldDepthThresholdRatLang`, `fieldDepthThresholdRealLang`, `integerDepthThresholdLang`). -/
theorem theorem45_exptimeComplete (M : CostModel)
    (hMemTime : InEXPTIME M fieldRuntimeThresholdRatLang)
    (hMemDepth : InEXPTIME M fieldDepthThresholdRatLang)
    (hMemIntDepth : InEXPTIME M integerDepthThresholdLang)
    (hHardTime : EXPTIMEHard M fieldRuntimeThresholdRatLang)
    (hHardDepth : EXPTIMEHard M fieldDepthThresholdRatLang)
    (hHardIntDepth : EXPTIMEHard M integerDepthThresholdLang) :
    EXPTIMEComplete M fieldRuntimeThresholdRatLang ∧
    EXPTIMEComplete M fieldRuntimeThresholdRealLang ∧
    EXPTIMEComplete M fieldDepthThresholdRatLang ∧
    EXPTIMEComplete M fieldDepthThresholdRealLang ∧
    EXPTIMEComplete M integerDepthThresholdLang := by
  have hC_time : EXPTIMEComplete M fieldRuntimeThresholdRatLang := ⟨hMemTime, hHardTime⟩
  have hC_depth : EXPTIMEComplete M fieldDepthThresholdRatLang := ⟨hMemDepth, hHardDepth⟩
  refine ⟨hC_time, ?_, hC_depth, ?_, ⟨hMemIntDepth, hHardIntDepth⟩⟩
  · simpa only [fieldRuntimeThresholdRatLang_eq_real] using hC_time
  · simpa only [fieldDepthThresholdRatLang_eq_real] using hC_depth

/-! ## 3. Theorem 48 (`Tiling` → `CoNEXPTIME`-Hardness & `CoNEXPTIME`-Completeness) -/

/-- Canonical serializer for booleans (`[b]`). -/
def encodeBool (c : Bool) : Word := [c]

/-- Total inverse decoder for `encodeBool`. -/
def decodeBool : Word → Option Bool
  | [c] => some c
  | _ => none

@[simp] theorem decodeBool_encodeBool (c : Bool) : decodeBool (encodeBool c) = some c := rfl

theorem decodeBool_eq_some_iff (w : Word) (c : Bool) :
    decodeBool w = some c ↔ w = encodeBool c := by
  constructor
  · intro hw
    cases w with
    | nil => simp [decodeBool] at hw
    | cons b bs =>
      cases bs with
      | nil =>
        simp only [decodeBool, Option.some.injEq] at hw
        subst hw; rfl
      | cons _ _ => simp [decodeBool] at hw
  · rintro rfl; rfl

/-- Canonical serializer for a `b × b` boolean matrix. -/
def encodeBoolMatrix {b : ℕ} (M : Fin b → Fin b → Bool) : Word :=
  encodeList (fun row : List Bool => encodeList encodeBool row)
    (List.ofFn fun i : Fin b => List.ofFn fun j : Fin b => M i j)

/-- Total inverse decoder for `encodeBoolMatrix`. -/
def decodeBoolMatrix (b : ℕ) (w : Word) : Option (Fin b → Fin b → Bool) :=
  match decodeList (decodeList decodeBool) w with
  | some rows =>
    if hlen : rows.length = b then
      if hrows : ∀ i : Fin b, (rows[i.val]'(by omega)).length = b then
        some (fun i j => (rows[i.val]'(by omega))[j.val]'(by have := hrows i; omega))
      else none
    else none
  | none => none

private theorem list_ofFn_getElem_local {α : Type} {n : ℕ} (l : List α) (hl : l.length = n) :
    List.ofFn (fun j : Fin n => l[j.val]'(hl ▸ j.isLt)) = l := by
  apply List.ext_getElem
  · simp [hl]
  · intro i hi1 hi2
    simp

@[simp] theorem decodeBoolMatrix_encodeBoolMatrix {b : ℕ} (M : Fin b → Fin b → Bool) :
    decodeBoolMatrix b (encodeBoolMatrix M) = some M := by
  unfold decodeBoolMatrix encodeBoolMatrix
  have hdec1 : ∀ row : List Bool,
      decodeList decodeBool (encodeList encodeBool row) = some row :=
    decodeList_encodeList decodeBool_encodeBool
  rw [decodeList_encodeList hdec1]
  dsimp only
  have hlen : (List.ofFn fun i : Fin b => List.ofFn fun j : Fin b => M i j).length = b :=
    List.length_ofFn
  have hrows : ∀ i : Fin b,
      ((List.ofFn fun i : Fin b => List.ofFn fun j : Fin b => M i j)[i.val]'(by
        rw [hlen]; exact i.isLt)).length = b := by
    intro i; simp
  rw [dif_pos hlen, dif_pos hrows]
  congr 1
  funext i j
  simp

theorem decodeBoolMatrix_eq_some_iff {b : ℕ} (w : Word) (M : Fin b → Fin b → Bool) :
    decodeBoolMatrix b w = some M ↔ w = encodeBoolMatrix M := by
  constructor
  · intro hw
    unfold decodeBoolMatrix at hw
    cases hdl : decodeList (decodeList decodeBool) w with
    | none => simp [hdl] at hw
    | some rows =>
      simp only [hdl] at hw
      split at hw
      · rename_i hlen
        split at hw
        · rename_i hrows
          obtain rfl := Option.some.inj hw
          have hdec1 : ∀ u (xs : List Bool),
              decodeList decodeBool u = some xs ↔ u = encodeList encodeBool xs :=
            fun u xs => decodeList_eq_some_iff decodeBool_eq_some_iff u xs
          have hw_eq := (decodeList_eq_some_iff hdec1 w rows).mp hdl
          have hrows_eq : List.ofFn (fun i : Fin b => List.ofFn fun j : Fin b =>
              (rows[i.val]'(by omega))[j.val]'(by have := hrows i; omega)) = rows := by
            apply List.ext_getElem
            · simp [hlen]
            · intro i hi1 hi2
              simp only [List.getElem_ofFn]
              exact list_ofFn_getElem_local _ (hrows ⟨i, hlen ▸ hi2⟩)
          unfold encodeBoolMatrix
          rw [hrows_eq, hw_eq]
        · simp at hw
      · simp at hw
  · rintro rfl
    exact decodeBoolMatrix_encodeBoolMatrix M

/-- Canonical binary serializer for `Tiling.Table b`. -/
def encodeTable {b : ℕ} (T : SLC.Tiling.Table b) : Word :=
  pair (encodeNat T.corner.val) (pair (encodeBoolMatrix T.H) (encodeBoolMatrix T.V))

/-- Total inverse decoder for `encodeTable`. -/
def decodeTable (b : ℕ) (w : Word) : Option (SLC.Tiling.Table b) :=
  match unpair w with
  | some (wc, rest) =>
    match decodeNat wc, unpair rest with
    | some c, some (wh, wv) =>
      if hc : c < b then
        match decodeBoolMatrix b wh, decodeBoolMatrix b wv with
        | some H, some V => some ⟨H, V, ⟨c, hc⟩⟩
        | _, _ => none
      else none
    | _, _ => none
  | none => none

@[simp] theorem decodeTable_encodeTable {b : ℕ} (T : SLC.Tiling.Table b) :
    decodeTable b (encodeTable T) = some T := by
  unfold decodeTable encodeTable
  simp only [unpair_pair, decodeNat_encodeNat, T.corner.isLt, ↓reduceDIte,
    decodeBoolMatrix_encodeBoolMatrix]

theorem decodeTable_eq_some_iff {b : ℕ} (w : Word) (T : SLC.Tiling.Table b) :
    decodeTable b w = some T ↔ w = encodeTable T := by
  constructor
  · intro hw
    unfold decodeTable at hw
    cases hu0 : unpair w with
    | none => simp [hu0] at hw
    | some p0 =>
      rcases p0 with ⟨wc, rest⟩
      simp only [hu0] at hw
      cases hdc : decodeNat wc with
      | none => simp [hdc] at hw
      | some c =>
        cases hu1 : unpair rest with
        | none => simp [hdc, hu1] at hw
        | some p1 =>
          rcases p1 with ⟨wh, wv⟩
          simp only [hdc, hu1] at hw
          split at hw
          · rename_i hc
            cases hdh : decodeBoolMatrix b wh with
            | none => simp [hdh] at hw
            | some H =>
              cases hdv : decodeBoolMatrix b wv with
              | none => simp [hdh, hdv] at hw
              | some V =>
                simp only [hdh, hdv, Option.some.injEq] at hw
                subst hw
                rw [pair_of_unpair hu0, pair_of_unpair hu1,
                  (decodeNat_eq_some_iff wc c).mp hdc,
                  (decodeBoolMatrix_eq_some_iff wh H).mp hdh,
                  (decodeBoolMatrix_eq_some_iff wv V).mp hdv]
                rfl
          · simp at hw
  · rintro rfl
    exact decodeTable_encodeTable T

/-- Canonical binary serializer for Theorem 48 tiling instances `(b, T, W)` with `b` in unary,
`T : Tiling.Table b` as boolean matrices, and `W : ℕ` in binary via `encodeNat W`. -/
def encodeTilingInstance (X : Σ b : ℕ, SLC.Tiling.Table b × ℕ) : Word :=
  pair (unary X.1) (pair (encodeTable X.2.1) (encodeNat X.2.2))

/-- Total inverse decoder for `encodeTilingInstance`. -/
def decodeTilingInstance (w : Word) : Option (Σ b : ℕ, SLC.Tiling.Table b × ℕ) :=
  match unpair w with
  | some (wb, rest) =>
    match decodeUnary wb, unpair rest with
    | some b, some (wt, ww) =>
      match decodeTable b wt, decodeNat ww with
      | some T, some W => some ⟨b, T, W⟩
      | _, _ => none
    | _, _ => none
  | none => none

@[simp] theorem decodeTilingInstance_encodeTilingInstance
    {b : ℕ} (T : SLC.Tiling.Table b) (W : ℕ) :
    decodeTilingInstance (encodeTilingInstance ⟨b, T, W⟩) = some ⟨b, T, W⟩ := by
  unfold decodeTilingInstance encodeTilingInstance
  simp only [unpair_pair, decodeUnary_unary, decodeTable_encodeTable, decodeNat_encodeNat]

theorem decodeTilingInstance_eq_some_iff (w : Word)
    (X : Σ b : ℕ, SLC.Tiling.Table b × ℕ) :
    decodeTilingInstance w = some X ↔ w = encodeTilingInstance X := by
  constructor
  · intro hw
    unfold decodeTilingInstance at hw
    cases hu0 : unpair w with
    | none => simp [hu0] at hw
    | some p0 =>
      rcases p0 with ⟨wb, rest⟩
      simp only [hu0] at hw
      cases hdb : decodeUnary wb with
      | none => simp [hdb] at hw
      | some b =>
        cases hu1 : unpair rest with
        | none => simp [hdb, hu1] at hw
        | some p1 =>
          rcases p1 with ⟨wt, ww⟩
          simp only [hdb, hu1] at hw
          cases hdt : decodeTable b wt with
          | none => simp [hdt] at hw
          | some T =>
            cases hdw : decodeNat ww with
            | none => simp [hdt, hdw] at hw
            | some W =>
              simp only [hdt, hdw, Option.some.injEq] at hw
              subst hw
              rw [pair_of_unpair hu0, pair_of_unpair hu1,
                (decodeUnary_eq_some_iff wb b).mp hdb,
                (decodeTable_eq_some_iff wt T).mp hdt,
                (decodeNat_eq_some_iff ww W).mp hdw]
              rfl
  · rintro rfl
    exact decodeTilingInstance_encodeTilingInstance X.2.1 X.2.2

theorem encodeTilingInstance_injective : Function.Injective encodeTilingInstance := by
  rintro ⟨b, T, W⟩ ⟨b', T', W'⟩ h
  have hd := congrArg decodeTilingInstance h
  simpa using hd

theorem encodeTilingInstance_converse_bounds {b : ℕ} (T : SLC.Tiling.Table b) (W : ℕ) :
    let w := encodeTilingInstance ⟨b, T, W⟩
    b ≤ w.length ∧ b < 2 ^ w.length ∧ W < 2 ^ w.length := by
  intro w
  have hb : b ≤ w.length := by
    simp only [w, encodeTilingInstance, length_pair, length_unary]
    omega
  have hw_le : (encodeNat W).length ≤ w.length := by
    simp only [w, encodeTilingInstance, length_pair]
    omega
  exact ⟨hb, hb.trans_lt Nat.lt_two_pow_self,
    (lt_two_pow_length_encodeNat W).trans_le (Nat.pow_le_pow_right (by decide) hw_le)⟩

/-- Entries of `Coding.system (Coding.encode A B h)` coincide identically with `A`, `B`, and `h`. -/
theorem coding_system_encode_entries {d r : ℕ} (A B : Fin r → Vec d) (h : Vec r) :
    let P := SLC.Coding.system (SLC.Coding.encode A B h)
    (∀ i j, P.A i j = A i j) ∧ (∀ i j, P.B i j = B i j) ∧ (∀ i, P.rhs i = h i) := by
  intro P
  have hrhs : ∀ i, P.rhs i = h i := fun i => congrFun (SLC.Coding.vec_code h) i
  have hA : ∀ i j, P.A i j = A i j := by
    intro i j
    change SLC.Coding.dot (d := d) (SLC.Coding.pick (SLC.Coding.matrixCode A) i.val) (Rows.unitVec j) +
      SLC.Coding.dot (d := d) (SLC.Coding.pick (SLC.Coding.matrixCode B) i.val) 0 = A i j
    have hdotB : SLC.Coding.dot (d := d) (SLC.Coding.pick (SLC.Coding.matrixCode B) i.val) 0 = 0 := by
      simp [SLC.Coding.dot]
    have hdotA : SLC.Coding.dot (d := d) (SLC.Coding.pick (SLC.Coding.matrixCode A) i.val)
        (Rows.unitVec j) = A i j := by
      unfold SLC.Coding.dot
      simp only [Rows.unitVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      have hvec := congrFun (SLC.Coding.matrix_code A i) j
      simpa [SLC.Coding.vec] using hvec
    rw [hdotA, hdotB, add_zero]
  have hB : ∀ i j, P.B i j = B i j := by
    intro i j
    change SLC.Coding.dot (d := d) (SLC.Coding.pick (SLC.Coding.matrixCode A) i.val) 0 +
      SLC.Coding.dot (d := d) (SLC.Coding.pick (SLC.Coding.matrixCode B) i.val) (Rows.unitVec j) = B i j
    have hdotA : SLC.Coding.dot (d := d) (SLC.Coding.pick (SLC.Coding.matrixCode A) i.val) 0 = 0 := by
      simp [SLC.Coding.dot]
    have hdotB : SLC.Coding.dot (d := d) (SLC.Coding.pick (SLC.Coding.matrixCode B) i.val)
        (Rows.unitVec j) = B i j := by
      unfold SLC.Coding.dot
      simp only [Rows.unitVec, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      have hvec := congrFun (SLC.Coding.matrix_code B i) j
      simpa [SLC.Coding.vec] using hvec
    rw [hdotA, hdotB, zero_add]
  exact ⟨hA, hB, hrhs⟩

/-- Explicit `Polynomial ℕ` bound on the serialized Theorem 48 output `(Coding.system (Tiling.code T W), threshold W)`. -/
noncomputable def tiling48SizePoly : Polynomial ℕ :=
  Polynomial.C 2 * packedRowsSizePoly.comp
    ((Polynomial.C 75 + Polynomial.C 6 * Polynomial.X + Polynomial.C 2 * Polynomial.X ^ 2) +
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 5)) +
  Polynomial.C 2 +
  (Polynomial.C 2 * Polynomial.X + Polynomial.C 2)

/-- **Theorem 48 Polynomial Bit-Size Bound**: the serialized threshold pair
`(Coding.system (Tiling.code T W), Tiling.threshold W)` has bit-length bounded by
`tiling48SizePoly.eval (encodeTilingInstance ⟨b, T, W⟩).length`. -/
theorem length_encodeThresholdInput_tiling48_le {b : ℕ} (T : SLC.Tiling.Table b) (W : ℕ) :
    (encodeThresholdInput
      (⟨14 + 2 * b, 75 + 6 * b + 2 * b ^ 2, SLC.Coding.system (SLC.Tiling.code T W)⟩,
        SLC.Tiling.threshold W)).length ≤
      tiling48SizePoly.eval (encodeTilingInstance ⟨b, T, W⟩).length := by
  set w := encodeTilingInstance ⟨b, T, W⟩
  have hconv := encodeTilingInstance_converse_bounds T W
  have hb_le : b ≤ w.length := hconv.1
  have hb_lt : b < 2 ^ w.length := hconv.2.1
  have hW_lt : W < 2 ^ w.length := hconv.2.2
  have hentry := SLC.Tiling.entry_bits T hW_lt hb_lt
  have hthresh := SLC.Tiling.threshold_bits hW_lt
  have hsys := coding_system_encode_entries
    (SLC.Tiling.M T W false) (SLC.Tiling.M T W true) (SLC.Tiling.rhs T W)
  let P : Rows (14 + 2 * b) (75 + 6 * b + 2 * b ^ 2) := SLC.Coding.system (SLC.Tiling.code T W)
  have hA : ∀ i j, (P.A i j).natAbs < 2 ^ (2 * w.length + 5) := fun i j => by
    have h1 := hsys.1 i j
    simpa [P, SLC.Tiling.code] using h1 ▸ hentry i (some (false, j))
  have hB : ∀ i j, (P.B i j).natAbs < 2 ^ (2 * w.length + 5) := fun i j => by
    have h1 := hsys.2.1 i j
    simpa [P, SLC.Tiling.code] using h1 ▸ hentry i (some (true, j))
  have hc : ∀ i, (P.rhs i).natAbs < 2 ^ (2 * w.length + 5) := fun i => by
    have h1 := hsys.2.2 i
    simpa [P, SLC.Tiling.code] using h1 ▸ hentry i none
  have hdim1 : 14 + 2 * b ≤ 75 + 6 * w.length + 2 * w.length ^ 2 := by
    have : b ^ 2 ≤ w.length ^ 2 := Nat.pow_le_pow_left hb_le 2
    omega
  have hdim2 : 75 + 6 * b + 2 * b ^ 2 ≤ 75 + 6 * w.length + 2 * w.length ^ 2 := by
    have : b ^ 2 ≤ w.length ^ 2 := Nat.pow_le_pow_left hb_le 2
    omega
  have hle := length_encodeThresholdInput_le P (SLC.Tiling.threshold W) hdim1 hdim2 hA hB hc hthresh
  refine hle.trans ?_
  simp only [tiling48SizePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_comp]
  omega

/-- Serialized square tiling problem (`2 ≤ W ∧ Tiling.Tiled T W`). -/
def squareTilingLang : Lang :=
  fun w => ∃ (b : ℕ) (T : SLC.Tiling.Table b) (W : ℕ),
    decodeTilingInstance w = some ⟨b, T, W⟩ ∧ 2 ≤ W ∧ SLC.Tiling.Tiled T W

/-- Serialized complement square tiling problem (`2 ≤ W ∧ ¬ Tiling.Tiled T W`). -/
def nonTilingLang : Lang :=
  fun w => ∃ (b : ℕ) (T : SLC.Tiling.Table b) (W : ℕ),
    decodeTilingInstance w = some ⟨b, T, W⟩ ∧ 2 ≤ W ∧ ¬ SLC.Tiling.Tiled T W

/-- 1-component affine ranking `{k, k + 1}` integer runtime promise sublanguage (Theorem 48). -/
def integerRuntimePromise1Lang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r) (k : ℕ),
    w = encodeThresholdInput (⟨n, r, P⟩, k) ∧
    1 ≤ k ∧
    (∃ f : SLC.Ranking.Affine n, SLC.Ranking.Multiphase P.Step (fun _ : Fin 1 => f.eval)) ∧
    (SLC.TimedRows.Runtime P.Step k ∨ SLC.TimedRows.Runtime P.Step (k + 1)) ∧
    ∀ z t, PathFrom P.Step z t → t ≤ k

/-- A trivial 1-variable 3-row integer loop with exact runtime `1` and 1-component affine ranking. -/
def trivialOneStepRows : Rows 1 3 :=
  SLC.Separations.Sync.rows
    (fun i _ => match i with | 0 => 1 | 1 => -1 | 2 => 0)
    (fun i _ => match i with | 0 => 0 | 1 => 0 | 2 => 1)
    (fun i => match i with | 0 => 0 | 1 => 0 | 2 => 1)

theorem trivialOneStepRows_step_iff (x y : Vec 1) :
    trivialOneStepRows.Step x y ↔ x 0 = 0 ∧ 1 ≤ y 0 := by
  unfold Rows.Step
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    rw [trivialOneStepRows.lhs_eq 0 x y] at h0
    rw [trivialOneStepRows.lhs_eq 1 x y] at h1
    rw [trivialOneStepRows.lhs_eq 2 x y] at h2
    simp only [trivialOneStepRows, SLC.Separations.Sync.rows_rhs, SLC.Separations.Sync.rows_A,
      SLC.Separations.Sync.rows_B, Fin.sum_univ_one] at h0 h1 h2
    omega
  · rintro ⟨hx, hy⟩ i
    rw [trivialOneStepRows.lhs_eq i x y]
    fin_cases i <;>
      simp only [trivialOneStepRows, SLC.Separations.Sync.rows_rhs, SLC.Separations.Sync.rows_A,
        SLC.Separations.Sync.rows_B, Fin.sum_univ_one] <;>
      omega

theorem trivialOneStepRows_spec :
    (∃ f : SLC.Ranking.Affine 1,
      SLC.Ranking.Multiphase trivialOneStepRows.Step (fun _ : Fin 1 => f.eval)) ∧
    SLC.TimedRows.Runtime trivialOneStepRows.Step 1 ∧
    (∀ z t, PathFrom trivialOneStepRows.Step z t → t ≤ 1) := by
  have hrank : ∃ f : SLC.Ranking.Affine 1,
      SLC.Ranking.Multiphase trivialOneStepRows.Step (fun _ : Fin 1 => f.eval) := by
    refine ⟨⟨fun _ => -1, 0⟩, fun x y hxy => ?_⟩
    obtain ⟨hx, hy⟩ := (trivialOneStepRows_step_iff x y).mp hxy
    refine ⟨0, ?_, fun j hj => (Fin.not_lt_zero j hj).elim, fun _ _ => ?_⟩
    · simp [SLC.Ranking.Affine.eval, hx]
    · simp only [SLC.Ranking.Affine.eval, Fin.sum_univ_one, Fin.isValue, neg_mul, one_mul,
        hx, Int.cast_zero, zero_add]
      have hyq : (1 : ℚ) ≤ (y 0 : ℚ) := by exact_mod_cast hy
      linarith
  have hpath1 : SLC.TimedRows.Path trivialOneStepRows.Step 1 := by
    refine ⟨fun t => match t with | 0 => 0 | _ => fun _ => 1, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rw [trivialOneStepRows_step_iff]
    exact ⟨rfl, le_rfl⟩
  have hcap1 : ∀ z t, PathFrom trivialOneStepRows.Step z t → t ≤ 1 := by
    intro z t ⟨x, _, hx⟩
    by_contra! hgt
    have h0 := (trivialOneStepRows_step_iff (x 0) (x 1)).mp (hx 0 (by omega))
    have h1 := (trivialOneStepRows_step_iff (x 1) (x 2)).mp (hx 1 (by omega))
    omega
  have hrt : SLC.TimedRows.Runtime trivialOneStepRows.Step 1 := by
    refine ⟨hpath1, fun m ⟨w, hw⟩ => hcap1 (w 0) m ⟨w, rfl, hw⟩⟩
  exact ⟨hrank, hrt, hcap1⟩

private theorem tiling_cap_iff_not_tiled {b W : ℕ} (T : SLC.Tiling.Table b) (hw : 2 ≤ W) :
    (∀ z t, PathFrom (SLC.Coding.system (SLC.Tiling.code T W)).Step z t → t ≤ SLC.Tiling.threshold W) ↔
    ¬ SLC.Tiling.Tiled T W := by
  have h48 := SLC.Tiling.theorem48 T hw
  have hlen := SLC.Tiling.lengths T hw
  constructor
  · intro hcap htiled
    obtain ⟨w, hpath⟩ := (hlen (SLC.Tiling.threshold W + 1)).mpr (Or.inr ⟨rfl, htiled⟩)
    have hle := hcap (w 0) (SLC.Tiling.threshold W + 1) ⟨w, rfl, hpath⟩
    omega
  · intro hnot z t ⟨w, _, hpath⟩
    rcases (hlen t).mp ⟨w, hpath⟩ with hle | ⟨_, htiled⟩
    · exact hle
    · exact absurd htiled hnot

/-- **Theorem 48 (`CoNEXPTIME`-Hardness)**:
Given `NEXPTIMEHard M squareTilingLang` and a polynomial-time compiler in `M` mapping
`(b, T, W)` (for `2 ≤ W`) to `(Coding.system (Tiling.code T W), Tiling.threshold W)`
and invalid / `W < 2` instances to `(trivialOneStepRows, 1)`, `integerRuntimePromise1Lang`,
`integerRuntimeThresholdLang`, and `integerExactRuntimeLang` are `CoNEXPTIMEHard M`. -/
theorem theorem48_coNEXPTIMEHard (M : CostModel)
    (hTileHard : NEXPTIMEHard M squareTilingLang)
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ (b : ℕ) (T : SLC.Tiling.Table b) (W : ℕ), 2 ≤ W →
      g (encodeTilingInstance ⟨b, T, W⟩) =
        encodeThresholdInput
          (⟨14 + 2 * b, 75 + 6 * b + 2 * b ^ 2, SLC.Coding.system (SLC.Tiling.code T W)⟩,
            SLC.Tiling.threshold W))
    (hg_bad : ∀ x : Word,
      (¬ ∃ (b : ℕ) (T : SLC.Tiling.Table b) (W : ℕ), x = encodeTilingInstance ⟨b, T, W⟩ ∧ 2 ≤ W) →
      g x = encodeThresholdInput (⟨1, 3, trivialOneStepRows⟩, 1)) :
    CoNEXPTIMEHard M integerRuntimePromise1Lang ∧
    CoNEXPTIMEHard M integerRuntimeThresholdLang ∧
    CoNEXPTIMEHard M integerExactRuntimeLang := by
  have hCoTile : CoNEXPTIMEHard M (co squareTilingLang) :=
    (coNEXPTIMEHard_co_iff_nexptimeHard M).mpr hTileHard
  have htriv := trivialOneStepRows_spec
  have hred_prom : PolyReducible M (co squareTilingLang) integerRuntimePromise1Lang := by
    refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
    rw [mem_co]
    by_cases hx : ∃ (b : ℕ) (T : SLC.Tiling.Table b) (W : ℕ),
        x = encodeTilingInstance ⟨b, T, W⟩ ∧ 2 ≤ W
    · obtain ⟨b, T, W, rfl, hw⟩ := hx
      have h48 := SLC.Tiling.theorem48 T hw
      have hcap := tiling_cap_iff_not_tiled T hw
      rw [hg_valid b T W hw]
      constructor
      · intro hnot
        have hnt : ¬ SLC.Tiling.Tiled T W := fun ht_yes =>
          hnot ⟨b, T, W, decodeTilingInstance_encodeTilingInstance T W, hw, ht_yes⟩
        refine ⟨14 + 2 * b, 75 + 6 * b + 2 * b ^ 2, SLC.Coding.system (SLC.Tiling.code T W),
          SLC.Tiling.threshold W, rfl, h48.1, ⟨_, h48.2.2.2.1⟩, ?_, hcap.mpr hnt⟩
        exact Or.inl (h48.2.2.2.2.2.1.mpr hnt)
      · rintro ⟨n', r', P', k', heq, _, _, _, hrt⟩
        have hidx := encodeThresholdInput_injective heq
        have h1 := congrArg Prod.fst hidx
        have h2 := congrArg Prod.snd hidx
        simp only [Sigma.mk.inj_iff] at h1
        obtain ⟨rfl, h1'⟩ := h1
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at h1'
        obtain ⟨rfl, hP'⟩ := h1'
        have hPeq : SLC.Coding.system (SLC.Tiling.code T W) = P' := eq_of_heq hP'
        subst hPeq; subst h2
        rintro ⟨b', T', W', hdec', _, ht_yes⟩
        rw [decodeTilingInstance_encodeTilingInstance] at hdec'
        cases Option.some.inj hdec'
        exact hcap.mp hrt ht_yes
    · rw [hg_bad x hx]
      constructor
      · intro _
        exact ⟨1, 3, trivialOneStepRows, 1, rfl, le_rfl, htriv.1, Or.inl htriv.2.1, htriv.2.2⟩
      · rintro _ ⟨b, T, W, hdec, hw, _⟩
        exact absurd ⟨b, T, W, (decodeTilingInstance_eq_some_iff x ⟨b, T, W⟩).mp hdec, hw⟩ hx
  have hred_full : PolyReducible M (co squareTilingLang) integerRuntimeThresholdLang := by
    refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
    rw [mem_co]
    by_cases hx : ∃ (b : ℕ) (T : SLC.Tiling.Table b) (W : ℕ),
        x = encodeTilingInstance ⟨b, T, W⟩ ∧ 2 ≤ W
    · obtain ⟨b, T, W, rfl, hw⟩ := hx
      have hcap := tiling_cap_iff_not_tiled T hw
      rw [hg_valid b T W hw]
      constructor
      · intro hnot
        have hnt : ¬ SLC.Tiling.Tiled T W := fun ht_yes =>
          hnot ⟨b, T, W, decodeTilingInstance_encodeTilingInstance T W, hw, ht_yes⟩
        exact ⟨_, _, SLC.Coding.system (SLC.Tiling.code T W), SLC.Tiling.threshold W,
          decodeThresholdInput_encodeThresholdInput _, hcap.mpr hnt⟩
      · rintro ⟨n', r', P', k', hdec, hrt⟩
        rw [decodeThresholdInput_encodeThresholdInput] at hdec
        cases Option.some.inj hdec
        rintro ⟨b', T', W', hdec', _, ht_yes⟩
        rw [decodeTilingInstance_encodeTilingInstance] at hdec'
        cases Option.some.inj hdec'
        exact hcap.mp hrt ht_yes
    · rw [hg_bad x hx]
      constructor
      · intro _
        exact ⟨1, 3, trivialOneStepRows, 1, decodeThresholdInput_encodeThresholdInput _, htriv.2.2⟩
      · rintro _ ⟨b, T, W, hdec, hw, _⟩
        exact absurd ⟨b, T, W, (decodeTilingInstance_eq_some_iff x ⟨b, T, W⟩).mp hdec, hw⟩ hx
  have hred_exact : PolyReducible M (co squareTilingLang) integerExactRuntimeLang := by
    refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
    rw [mem_co]
    by_cases hx : ∃ (b : ℕ) (T : SLC.Tiling.Table b) (W : ℕ),
        x = encodeTilingInstance ⟨b, T, W⟩ ∧ 2 ≤ W
    · obtain ⟨b, T, W, rfl, hw⟩ := hx
      have h48 := SLC.Tiling.theorem48 T hw
      rw [hg_valid b T W hw]
      constructor
      · intro hnot
        have hnt : ¬ SLC.Tiling.Tiled T W := fun ht_yes =>
          hnot ⟨b, T, W, decodeTilingInstance_encodeTilingInstance T W, hw, ht_yes⟩
        exact ⟨_, _, SLC.Coding.system (SLC.Tiling.code T W), SLC.Tiling.threshold W,
          decodeThresholdInput_encodeThresholdInput _, h48.2.2.2.2.2.1.mpr hnt⟩
      · rintro ⟨n', r', P', k', hdec, hrt⟩
        rw [decodeThresholdInput_encodeThresholdInput] at hdec
        cases Option.some.inj hdec
        rintro ⟨b', T', W', hdec', _, ht_yes⟩
        rw [decodeTilingInstance_encodeTilingInstance] at hdec'
        cases Option.some.inj hdec'
        exact h48.2.2.2.2.2.1.mp hrt ht_yes
    · rw [hg_bad x hx]
      constructor
      · intro _
        exact ⟨1, 3, trivialOneStepRows, 1, decodeThresholdInput_encodeThresholdInput _, htriv.2.1⟩
      · rintro _ ⟨b, T, W, hdec, hw, _⟩
        exact absurd ⟨b, T, W, (decodeTilingInstance_eq_some_iff x ⟨b, T, W⟩).mp hdec, hw⟩ hx
  exact ⟨CoNEXPTIMEHard.of_reducible M hCoTile hred_prom,
    CoNEXPTIMEHard.of_reducible M hCoTile hred_full,
    CoNEXPTIMEHard.of_reducible M hCoTile hred_exact⟩

/-- **Theorem 48 (`CoNEXPTIME`-Completeness)**:
Combines `CoNEXPTIME`-hardness with `InCoNEXPTIME` membership for `integerRuntimeThresholdLang`
(and `integerExactRuntimeLang`). -/
theorem theorem48_coNEXPTIMEComplete (M : CostModel)
    (hMem : InCoNEXPTIME M integerRuntimeThresholdLang)
    (hHard : CoNEXPTIMEHard M integerRuntimeThresholdLang) :
    CoNEXPTIMEComplete M integerRuntimeThresholdLang :=
  ⟨hMem, hHard⟩

/-! ## 4. Corollary 49 (`PSPACE`-Completeness of Bounded Integer Runtime & Thresholds) -/

/-- Explicit `Polynomial ℕ` bounding `BoundedGraph.coordinateBits d b` in `b` when `d ≤ b`. -/
noncomputable def coordinateBitsPoly : Polynomial ℕ :=
  (Polynomial.C 5 * Polynomial.X + Polynomial.C 2) *
    (Polynomial.C 4 * Polynomial.X + Polynomial.C 1) + Polynomial.C 1

/-- Explicit `Polynomial ℕ` bounding `BoundedGraph.cutoffBits d b` in `b` when `d ≤ b`. -/
noncomputable def cutoffBitsPoly : Polynomial ℕ :=
  (coordinateBitsPoly + Polynomial.C 1) * Polynomial.X + Polynomial.C 1

/-- Explicit `Polynomial ℕ` bounding the serialized Corollary 49 threshold input `(P, S d B)`. -/
noncomputable def corollary49SizePoly : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + Polynomial.C 3 + cutoffBitsPoly

/-- **Corollary 49 Polynomial Bit-Bounds**: for any `P : Rows d r`, letting
`b := (encodePackedRows ⟨d, r, P⟩).length`, `Box.Height P (2 ^ b)` holds,
`coordinateBits d b ≤ coordinateBitsPoly.eval b`, `cutoffBits d b ≤ cutoffBitsPoly.eval b`,
and the binary threshold `S d (inputRadius d b)` has `encodeNat` bit-length
`≤ cutoffBits d b + 1 ≤ cutoffBitsPoly.eval b + 1 ≤ 2 * cutoffBits d b + 2`. -/
theorem boundedGraph_bits_polyBounded {d r : ℕ} (P : Rows d r) :
    let b := (encodePackedRows ⟨d, r, P⟩).length
    let S_cut := SLC.BoundedGraph.S d (SLC.BoundedGraph.inputRadius d b)
    SLC.IntegerHull.Box.Height P (2 ^ b) ∧
    SLC.BoundedGraph.coordinateBits d b ≤ coordinateBitsPoly.eval b ∧
    SLC.BoundedGraph.cutoffBits d b ≤ cutoffBitsPoly.eval b ∧
    (encodeNat S_cut).length ≤ SLC.BoundedGraph.cutoffBits d b + 1 ∧
    (encodeNat S_cut).length ≤ cutoffBitsPoly.eval b + 1 ∧
    (encodeNat S_cut).length ≤ 2 * SLC.BoundedGraph.cutoffBits d b + 2 ∧
    (encodeThresholdInput (⟨d, r, P⟩, S_cut)).length ≤ corollary49SizePoly.eval b := by
  intro b S_cut
  have hconv := encodePackedRows_converse_bounds P
  have hd : d ≤ b := hconv.1
  have hcoord : SLC.BoundedGraph.coordinateBits d b ≤ coordinateBitsPoly.eval b := by
    unfold SLC.BoundedGraph.coordinateBits SLC.IntegerHull.Box.rayExponent coordinateBitsPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    nlinarith
  have hcutoff : SLC.BoundedGraph.cutoffBits d b ≤ cutoffBitsPoly.eval b := by
    unfold SLC.BoundedGraph.cutoffBits cutoffBitsPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.succ_le_succ (Nat.mul_le_mul (Nat.add_le_add_right hcoord 1) hd)
  have hS_lt : S_cut < 2 ^ SLC.BoundedGraph.cutoffBits d b :=
    SLC.BoundedGraph.cutoff_bits d b
  have hS_len : (encodeNat S_cut).length ≤ SLC.BoundedGraph.cutoffBits d b + 1 :=
    length_encodeNat_le_of_lt hS_lt
  have hS_poly : (encodeNat S_cut).length ≤ cutoffBitsPoly.eval b + 1 :=
    hS_len.trans (Nat.add_le_add_right hcutoff 1)
  have hS_2 : (encodeNat S_cut).length ≤ 2 * SLC.BoundedGraph.cutoffBits d b + 2 := by omega
  have htot : (encodeThresholdInput (⟨d, r, P⟩, S_cut)).length ≤ corollary49SizePoly.eval b := by
    unfold encodeThresholdInput corollary49SizePoly
    simp only [length_pair, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    omega
  exact ⟨hconv.2.2.2.1, hcoord, hcutoff, hS_len, hS_poly, hS_2, htot⟩

/-- **Corollary 49 (`PSPACE`-Hardness, fixed-dimension deterministic bounded loops)**:
Reduces `Decision.boundedDetFiniteRuntimeLang d r` to `boundedDetRuntimeThresholdLang d r`
by pairing `P` with the polynomial-bit binary threshold `S d (inputRadius d w.length)`. -/
theorem corollary49_pspaceHard (M : CostModel) (d r : ℕ)
    (hDetHard : PSPACEHard M (boundedDetFiniteRuntimeLang d r))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ P : Rows d r,
      g (encodePackedRows ⟨d, r, P⟩) =
        encodeThresholdInput
          (⟨d, r, P⟩, SLC.BoundedGraph.S d (SLC.BoundedGraph.inputRadius d
            (encodePackedRows ⟨d, r, P⟩).length)))
    (hg_bad : ∀ x : Word, (¬ ∃ P : Rows d r, x = encodePackedRows ⟨d, r, P⟩) → g x = []) :
    PSPACEHard M (boundedDetRuntimeThresholdLang d r) := by
  have hred : PolyReducible M (boundedDetFiniteRuntimeLang d r)
      (boundedDetRuntimeThresholdLang d r) := by
    refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
    by_cases hx : ∃ P : Rows d r, x = encodePackedRows ⟨d, r, P⟩
    · obtain ⟨P, rfl⟩ := hx
      have hconv := encodePackedRows_converse_bounds P
      rw [hg_valid P]
      constructor
      · rintro ⟨P', heq, hB, hdet, hfin⟩
        have hs := encodePackedRows_injective heq
        simp only [Sigma.mk.inj_iff] at hs
        obtain ⟨_, hs2⟩ := hs
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at hs2
        have hPeq : P = P' := hs2.2
        subst hPeq
        have h49 := SLC.BoundedGraph.corollary49_bits (K := ℚ) hB hconv.2.2.2.1
        have hft := (finiteRuntime_iff_finiteTime P).mp hfin
        exact ⟨P, _, rfl, hB, hdet, h49.2.2.2.2.1.mp hft⟩
      · rintro ⟨P', k', heq, hB, hdet, hcap⟩
        have hidx := encodeThresholdInput_injective heq
        have h1 := congrArg Prod.fst hidx
        have h2 := congrArg Prod.snd hidx
        simp only [Sigma.mk.inj_iff] at h1
        obtain ⟨_, h1'⟩ := h1
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at h1'
        have hPeq : P = P' := h1'.2
        subst hPeq; subst h2
        have h49 := SLC.BoundedGraph.corollary49_bits (K := ℚ) hB hconv.2.2.2.1
        have hft : SLC.BoundedGraph.FiniteTime P.Step := h49.2.2.2.2.1.mpr hcap
        exact ⟨P, rfl, hB, hdet, (finiteRuntime_iff_finiteTime P).mpr hft⟩
    · rw [hg_bad x hx]
      constructor
      · rintro ⟨P, heq, _⟩
        exact absurd ⟨P, heq⟩ hx
      · rintro ⟨P, k, heq, _⟩
        exact absurd heq.symm (encodeThresholdInput_ne_nil _)
  exact PSPACEHard.of_reducible M hDetHard hred

/-- **Corollary 49 (`PSPACE`-Hardness for bounded & general integer runtime thresholds)**:
Given a `PSPACEHard M (boundedTapeRejectsLang Q b)` instance and a polynomial-time compiler
producing `(tapeCompiledLoop TM init, S d (inputRadius d len))` (with `[]` on invalid words),
`boundedDetRuntimeThresholdLang d r`, `boundedIntegerRuntimeThresholdLang`, and
`integerRuntimeThresholdLang` are `PSPACEHard M`. -/
theorem corollary49_bounded_pspaceHard (M : CostModel) (Q b : ℕ)
    (hTapeHard : PSPACEHard M (boundedTapeRejectsLang Q b))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ (s : ℕ) (TM : SLC.BoundedGraph.Tape.Machine Q b)
      (init : SLC.BoundedGraph.Tape.Config Q b s),
      let d := Fintype.card (SLC.BoundedGraph.Tape.Col Q b)
      let r := Fintype.card (SLC.BoundedGraph.Tape.Row Q b)
      let P := tapeCompiledLoop TM init
      g (encodeTapeInstance ⟨s, TM, init⟩) =
        encodeThresholdInput
          (⟨d, r, P⟩, SLC.BoundedGraph.S d (SLC.BoundedGraph.inputRadius d
            (encodePackedRows ⟨d, r, P⟩).length)))
    (hg_bad : ∀ x : Word, decodeTapeInstance Q b x = none → g x = []) :
    PSPACEHard M (boundedDetRuntimeThresholdLang
      (Fintype.card (SLC.BoundedGraph.Tape.Col Q b))
      (Fintype.card (SLC.BoundedGraph.Tape.Row Q b))) ∧
    PSPACEHard M boundedIntegerRuntimeThresholdLang ∧
    PSPACEHard M integerRuntimeThresholdLang := by
  set d := Fintype.card (SLC.BoundedGraph.Tape.Col Q b)
  set r := Fintype.card (SLC.BoundedGraph.Tape.Row Q b)
  have hiff : ∀ (s : ℕ) (TM : SLC.BoundedGraph.Tape.Machine Q b)
      (init : SLC.BoundedGraph.Tape.Config Q b s),
      (¬ SLC.BoundedGraph.Reset.Accepts (SLC.BoundedGraph.Tape.Next TM)
          (SLC.BoundedGraph.Tape.End TM) init) ↔
        ∀ z t, PathFrom (tapeCompiledLoop TM init).Step z t →
          t ≤ SLC.BoundedGraph.S d (SLC.BoundedGraph.inputRadius d
            (encodePackedRows ⟨d, r, tapeCompiledLoop TM init⟩).length) := by
    intro s TM init
    have hspec := tapeCompiledLoop_spec TM init
    have hconv := encodePackedRows_converse_bounds (tapeCompiledLoop TM init)
    have h49 := SLC.BoundedGraph.corollary49_bits (K := ℚ) hspec.1 hconv.2.2.2.1
    rw [hspec.2.2.2.1, finiteRuntime_iff_finiteTime]
    exact h49.2.2.2.2.1
  have hred_det : PolyReducible M (boundedTapeRejectsLang Q b)
      (boundedDetRuntimeThresholdLang d r) := by
    refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
    cases hx : decodeTapeInstance Q b x with
    | none =>
      rw [hg_bad x hx]
      constructor
      · rintro ⟨s, TM, init, hbad, _⟩
        rw [hx] at hbad; simp at hbad
      · rintro ⟨P, k, heq, _⟩
        exact absurd heq.symm (encodeThresholdInput_ne_nil _)
    | some X =>
      rcases X with ⟨s, TM, init⟩
      have hx_eq := (decodeTapeInstance_eq_some_iff x ⟨s, TM, init⟩).mp hx
      have hspec := tapeCompiledLoop_spec TM init
      rw [hx_eq, hg_valid s TM init]
      constructor
      · rintro ⟨s', TM', init', hdec, hrej⟩
        rw [decodeTapeInstance_encodeTapeInstance] at hdec
        cases Option.some.inj hdec
        exact ⟨tapeCompiledLoop TM init, _, rfl, hspec.1, hspec.2.2.1, (hiff s TM init).mp hrej⟩
      · rintro ⟨P', k', heq, _, _, hcap⟩
        have hidx := encodeThresholdInput_injective heq
        have h1 := congrArg Prod.fst hidx
        have h2 := congrArg Prod.snd hidx
        simp only [Sigma.mk.inj_iff] at h1
        obtain ⟨_, h1'⟩ := h1
        simp only [heq_eq_eq, Sigma.mk.inj_iff] at h1'
        have hPeq : tapeCompiledLoop TM init = P' := h1'.2
        subst hPeq; subst h2
        exact ⟨s, TM, init, decodeTapeInstance_encodeTapeInstance TM init,
          (hiff s TM init).mpr hcap⟩
  have hred_bnd : PolyReducible M (boundedTapeRejectsLang Q b)
      boundedIntegerRuntimeThresholdLang := by
    refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
    cases hx : decodeTapeInstance Q b x with
    | none =>
      rw [hg_bad x hx]
      constructor
      · rintro ⟨s, TM, init, hbad, _⟩
        rw [hx] at hbad; simp at hbad
      · rintro ⟨n', r', P', k', hbad, _⟩
        rw [decodeThresholdInput_nil] at hbad; simp at hbad
    | some X =>
      rcases X with ⟨s, TM, init⟩
      have hx_eq := (decodeTapeInstance_eq_some_iff x ⟨s, TM, init⟩).mp hx
      have hspec := tapeCompiledLoop_spec TM init
      rw [hx_eq, hg_valid s TM init]
      constructor
      · rintro ⟨s', TM', init', hdec, hrej⟩
        rw [decodeTapeInstance_encodeTapeInstance] at hdec
        cases Option.some.inj hdec
        exact ⟨d, r, tapeCompiledLoop TM init, _, decodeThresholdInput_encodeThresholdInput _,
          hspec.1, (hiff s TM init).mp hrej⟩
      · rintro ⟨n', r', P', k', hdec, _, hcap⟩
        rw [decodeThresholdInput_encodeThresholdInput] at hdec
        cases Option.some.inj hdec
        exact ⟨s, TM, init, decodeTapeInstance_encodeTapeInstance TM init,
          (hiff s TM init).mpr hcap⟩
  have hred_gen : PolyReducible M (boundedTapeRejectsLang Q b)
      integerRuntimeThresholdLang := by
    refine ⟨g, p, t, ht, hcomp, fun x => ?_⟩
    cases hx : decodeTapeInstance Q b x with
    | none =>
      rw [hg_bad x hx]
      constructor
      · rintro ⟨s, TM, init, hbad, _⟩
        rw [hx] at hbad; simp at hbad
      · rintro ⟨n', r', P', k', hbad, _⟩
        rw [decodeThresholdInput_nil] at hbad; simp at hbad
    | some X =>
      rcases X with ⟨s, TM, init⟩
      have hx_eq := (decodeTapeInstance_eq_some_iff x ⟨s, TM, init⟩).mp hx
      rw [hx_eq, hg_valid s TM init]
      constructor
      · rintro ⟨s', TM', init', hdec, hrej⟩
        rw [decodeTapeInstance_encodeTapeInstance] at hdec
        cases Option.some.inj hdec
        exact ⟨d, r, tapeCompiledLoop TM init, _, decodeThresholdInput_encodeThresholdInput _,
          (hiff s TM init).mp hrej⟩
      · rintro ⟨n', r', P', k', hdec, hcap⟩
        rw [decodeThresholdInput_encodeThresholdInput] at hdec
        cases Option.some.inj hdec
        exact ⟨s, TM, init, decodeTapeInstance_encodeTapeInstance TM init,
          (hiff s TM init).mpr hcap⟩
  exact ⟨PSPACEHard.of_reducible M hTapeHard hred_det,
    PSPACEHard.of_reducible M hTapeHard hred_bnd,
    PSPACEHard.of_reducible M hTapeHard hred_gen⟩

/-- **Corollary 49 (`PSPACE`-Completeness)**:
Combines `corollary49_pspaceHard` with `InPSPACE` membership to yield
`PSPACEComplete M (boundedDetRuntimeThresholdLang d r)` (and similarly for
`boundedIntegerRuntimeThresholdLang`). -/
theorem corollary49_pspaceComplete (M : CostModel) (d r : ℕ)
    (hMem : InPSPACE M (boundedDetRuntimeThresholdLang d r))
    (hHard : PSPACEHard M (boundedDetRuntimeThresholdLang d r)) :
    PSPACEComplete M (boundedDetRuntimeThresholdLang d r) :=
  ⟨hMem, hHard⟩

end SLC.Complexity.Thresholds
