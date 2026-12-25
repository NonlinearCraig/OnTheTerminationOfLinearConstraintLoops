import SLC.Routes.RationalRecurrence
import SLC.Paper.RecurrenceProjectionRational
import SLC.Paper.DecisionComplexity
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Appendix A.2 Conjugate-Trace Certificates, Lemma 70 Bit Bounds, Rational Corollary 14, and Theorem 13 Completeness

This module formalizes the Appendix A.2 rational and common-grid conjugate-trace
certificates (`field-certificates.tex`), serialized polynomial bit-size bounds for
Lemma 70 (`lemma66_rational_bits`), rational Corollary 14, and Theorem 1(ii) / Theorem 13
complexity completeness bridges:

1. **Lemma 70 serialized `PolyBounded` bit-size bounds (`lemma70_polyBounded_bits`)**:
   Canonical binary serializer `encodeEncodedPolyMat` for integer-cleared polynomial
   matrices `(k, N)` representing `M = C (k⁻¹ : ℚ) • N.map liftQ`, together with an
   explicit `Polynomial ℕ` (`lemma70TotalPoly`) bounding the combined bit-length of
   `(k_R, N_R)` and `(k_Z, N_Z)` from `RecurrenceProjection.lemma66_rational_bits` in
   `m + n + s`.
2. **Dominant-conjugate trace modes and Appendix A.2 soundness**:
   `DominantTraceMode` packages a rational active-face homogeneous solution whose
   test evaluations satisfy `RationalRecurrence.trace_dominance_rat` (or vanish),
   proving `trace_mode_eventually_sign`. Combining ordered `DominantTraceMode`s with
   a free component `R(S) f = 0` gives `AppendixA2Certificate P`, with rational
   soundness (`rational_run_and_signs_of_a2_cert`) and common-grid soundness
   (`common_grid_of_a2_cert`).
3. **Rational Corollary 14 and unconditional `RatCertComplete` classes**:
   `RatCertComplete P` yields `Covers.Stabilizes (Separations.Over ℚ P)` and
   rational Corollary 14 (`rational_terminating_cover_of_ratCertComplete`), and holds
   unconditionally for interior runs, strict systems, pure-free systems, and bounded
   systems (with `Over ℝ P ↔ Over ℚ P` under `RealCertComplete P`).
4. **Serialized languages and Theorem 1(ii) / Theorem 13 completeness**:
   Defines `fieldNontermRatLang`, `fieldNontermRealLang`, `fieldTermRatLang`, and
   `fieldTermRealLang` on `Decision.encodePackedRows`, transfers `NP`- and
   `coNP`-hardness from `Complexity.theorem1_13_loop_npHard`, defines
   `ShortFieldCertVerifier` with explicit witness polynomial `q13Poly`, and proves
   `theorem1_13_npComplete` and `theorem1_13_coNPComplete`.
-/

namespace SLC.Routes.ConjugateCertificate

open Finset Matrix Polynomial
open SLC.Covers SLC.RegularSigns SLC.RecurrenceProjection SLC.PencilBasis
open SLC.RationalStabilization SLC.Routes.RationalRecurrence
open SLC.Complexity SLC.Complexity.Decision

/-! ## 1. Lemma 70 Serialized `PolyBounded` Bit-Size Bounds -/

section Lemma70Serialized

/-- Canonical self-delimiting binary serializer for an integer-cleared polynomial matrix
`(k, N)` of entry degree at most `deg`, representing `C (k⁻¹ : ℚ) • N.map liftQ`. -/
def encodeEncodedPolyMat {a b : ℕ} (deg : ℕ) (k : ℤ)
    (N : Matrix (Fin a) (Fin b) (Polynomial ℤ)) : Word :=
  pair (encodeInt k) (encodeIntPolyMatrix deg N)

theorem length_encodeEncodedPolyMat_le {a b deg den num : ℕ} {k : ℤ}
    {N : Matrix (Fin a) (Fin b) (Polynomial ℤ)}
    (hk : k.natAbs ≤ 2 ^ den) (hN : SLC.RecurrenceProjection.Table N deg num) :
    (encodeEncodedPolyMat deg k N).length ≤
      2 * (den + 2) + 2 + a * (2 * (b * (2 * ((deg + 1) * (2 * num + 6)) + 2)) + 2) := by
  have hk_len : (encodeInt k).length ≤ den + 2 := length_encodeInt_le_of_le hk
  have hN_coeff : ∀ i j l, ((N i j).coeff l).natAbs ≤ 2 ^ num := by
    intro i j l
    have h1 : |((N i j).coeff l)| ≤ (2 : ℤ) ^ num := (hN i j).2 l
    rw [← Int.natCast_natAbs] at h1
    exact_mod_cast h1
  have hN_len := length_encodeIntPolyMatrix_le (deg := deg) N hN_coeff
  unfold encodeEncodedPolyMat
  rw [length_pair]
  omega

/-- Polynomial bounding `inputBits m n s` in `m + n + s`. -/
noncomputable def lemma70InputBitsPoly : Polynomial ℕ :=
  Polynomial.X * (Polynomial.C 2 * Polynomial.X * Polynomial.X + Polynomial.C 1) + Polynomial.X

/-- Polynomial bounding `multWidth m (inputBits m n s)` in `m + n + s`. -/
noncomputable def lemma70MultWidthPoly : Polynomial ℕ :=
  lemma34MultWidthPoly.comp (Polynomial.X + lemma70InputBitsPoly)

/-- Polynomial bounding `rowWidth m (inputBits m n s)` in `m + n + s`. -/
noncomputable def lemma70RowWidthPoly : Polynomial ℕ :=
  lemma34RowWidthPoly.comp (Polynomial.X + lemma70InputBitsPoly)

/-- Polynomial bounding `reverseWidth m (inputBits m n s)` in `m + n + s`. -/
noncomputable def lemma70RevWidthPoly : Polynomial ℕ :=
  lemma34RevWidthPoly.comp (Polynomial.X + lemma70InputBitsPoly)

/-- Polynomial bounding `denBits m n (inputBits m n s)` in `m + n + s`. -/
noncomputable def lemma70DenRPoly : Polynomial ℕ :=
  lemma70RevWidthPoly * Polynomial.X

/-- Polynomial bounding `reverseBits m n (inputBits m n s)` in `m + n + s`. -/
noncomputable def lemma70RevBitsPoly : Polynomial ℕ :=
  lemma70DenRPoly + lemma70RevWidthPoly

/-- Polynomial bounding `numRBits m n r (inputBits m n s)` in `m + n + s`. -/
noncomputable def lemma70NumRPoly : Polynomial ℕ :=
  lemma70MultWidthPoly + lemma70RevBitsPoly + (Polynomial.X + Polynomial.C 1) + Polynomial.X

/-- Polynomial bounding `detBits r a` given a polynomial `p_a` for `a` in `m + n + s`. -/
noncomputable def lemma70DetBitsPoly (p_a : Polynomial ℕ) : Polynomial ℕ :=
  (Polynomial.X + (p_a + Polynomial.C 1)) * Polynomial.X

/-- Polynomial bounding `numZBits m n r (inputBits m n s)` in `m + n + s`. -/
noncomputable def lemma70NumZBitsPoly : Polynomial ℕ :=
  let detA := lemma70DetBitsPoly lemma70RowWidthPoly
  let detB := lemma70DetBitsPoly lemma70RevBitsPoly
  let u := lemma70MultWidthPoly + detA + Polynomial.C 2 * Polynomial.X + Polynomial.X
  let t := u + Polynomial.C 2 * Polynomial.X + Polynomial.X
  detB + t + (Polynomial.X + Polynomial.C 2 * Polynomial.X)

/-- Polynomial bounding `denBits m n L * r + L * r` in `m + n + s`. -/
noncomputable def lemma70DenZPoly : Polynomial ℕ :=
  lemma70DenRPoly * Polynomial.X + lemma70InputBitsPoly * Polynomial.X

/-- Polynomial bounding `L + numZBits m n r L` in `m + n + s`. -/
noncomputable def lemma70NumZPoly : Polynomial ℕ :=
  lemma70InputBitsPoly + lemma70NumZBitsPoly

/-- Polynomial bounding `(encodeEncodedPolyMat (m + 1) k_R N_R).length` in `m + n + s`. -/
noncomputable def lemma70RPoly : Polynomial ℕ :=
  Polynomial.C 2 * (lemma70DenRPoly + Polynomial.C 2) + Polynomial.C 2 +
    Polynomial.X * (Polynomial.C 2 * (Polynomial.X *
      (Polynomial.C 2 * ((Polynomial.X + Polynomial.C 2) *
        (Polynomial.C 2 * lemma70NumRPoly + Polynomial.C 6)) + Polynomial.C 2)) + Polynomial.C 2)

/-- Polynomial bounding `(encodeEncodedPolyMat (m + 2 * r) k_Z N_Z).length` in `m + n + s`. -/
noncomputable def lemma70ZPoly : Polynomial ℕ :=
  Polynomial.C 2 * (lemma70DenZPoly + Polynomial.C 2) + Polynomial.C 2 +
    Polynomial.X * (Polynomial.C 2 * (Polynomial.X *
      (Polynomial.C 2 * ((Polynomial.C 3 * Polynomial.X + Polynomial.C 1) *
        (Polynomial.C 2 * lemma70NumZPoly + Polynomial.C 6)) + Polynomial.C 2)) + Polynomial.C 2)

/-- Explicit `Polynomial ℕ` bounding the combined serialized bit-length of `(k_R, N_R)`
and `(k_Z, N_Z)` in `m + n + s` for Lemma 70 (`lemma66_rational_bits`). -/
noncomputable def lemma70TotalPoly : Polynomial ℕ :=
  lemma70RPoly + lemma70ZPoly

private theorem inputBits_le_poly (m n s : ℕ) :
    SLC.RecurrenceProjection.inputBits m n s ≤ lemma70InputBitsPoly.eval (m + n + s) := by
  unfold SLC.RecurrenceProjection.inputBits lemma70InputBitsPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hm : m ≤ m + n + s := by omega
  have hn : n ≤ m + n + s := by omega
  have hs : s ≤ m + n + s := by omega
  have hmn : m * n ≤ (m + n + s) * (m + n + s) := Nat.mul_le_mul hm hn
  have h2 : 2 * (m * n) + 1 ≤ 2 * (m + n + s) * (m + n + s) + 1 := by
    calc 2 * (m * n) + 1 ≤ 2 * ((m + n + s) * (m + n + s)) + 1 := by omega
      _ = 2 * (m + n + s) * (m + n + s) + 1 := by ring
  have hmul : s * (2 * (m * n) + 1) ≤
      (m + n + s) * (2 * (m + n + s) * (m + n + s) + 1) :=
    Nat.mul_le_mul hs h2
  omega

private theorem widths_le_lemma70Polys (m n s : ℕ) :
    SLC.PencilBasis.multWidth m (SLC.RecurrenceProjection.inputBits m n s) ≤
      lemma70MultWidthPoly.eval (m + n + s) ∧
    SLC.PencilBasis.rowWidth m (SLC.RecurrenceProjection.inputBits m n s) ≤
      lemma70RowWidthPoly.eval (m + n + s) ∧
    SLC.IntegerLift.reverseWidth m (SLC.RecurrenceProjection.inputBits m n s) ≤
      lemma70RevWidthPoly.eval (m + n + s) := by
  obtain ⟨hm, hr, hrev, _⟩ := widths_le_polys m 0 (SLC.RecurrenceProjection.inputBits m n s)
  have hL := inputBits_le_poly m n s
  have harg : m + 0 + SLC.RecurrenceProjection.inputBits m n s ≤
      (Polynomial.X + lemma70InputBitsPoly).eval (m + n + s) := by
    simp only [Polynomial.eval_add, Polynomial.eval_X]
    omega
  refine ⟨?_, ?_, ?_⟩
  · exact hm.trans (by
      rw [lemma70MultWidthPoly, Polynomial.eval_comp]
      exact monotone_eval_nat lemma34MultWidthPoly harg)
  · exact hr.trans (by
      rw [lemma70RowWidthPoly, Polynomial.eval_comp]
      exact monotone_eval_nat lemma34RowWidthPoly harg)
  · exact hrev.trans (by
      rw [lemma70RevWidthPoly, Polynomial.eval_comp]
      exact monotone_eval_nat lemma34RevWidthPoly harg)

theorem order_le_height_width {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℚ[X]) :
    order P ≤ m ∧ order P ≤ n := by
  unfold order
  exact ⟨by simpa using (P.map toField).rank_le_card_height,
    by simpa using (P.map toField).rank_le_card_width⟩

/-- **Lemma 70 (`PolyBounded` Serialized Bit-Size Bounds)**:
For any `m × n` rational matrices `A, B` whose entries satisfy `Markov.Fits s`,
there exist `R` and (for every minor `(J, I)`) `Z` satisfying
`Projects (PencilBasis.pencil A B) R Z ((PencilBasis.pencil A B).submatrix J I).det`
with integer-cleared representations `(k_R, N_R)` and `(k_Z, N_Z)` whose combined
serialized bit-length is bounded by `lemma70TotalPoly.eval (m + n + s)`. -/
theorem lemma70_polyBounded_bits {m n s : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℚ)
    (ha : ∀ i j, SLC.Markov.Fits s (A i j))
    (hb : ∀ i j, SLC.Markov.Fits s (B i j)) :
    let P := PencilBasis.pencil A B
    let r := order P
    ∃ (R : Matrix (Fin n) (Fin n) ℚ[X]) (k_R : ℤ)
      (N_R : Matrix (Fin n) (Fin n) (Polynomial ℤ)),
      k_R ≠ 0 ∧
      SLC.IntegerLift.rational N_R = C (k_R : ℚ) • R ∧
      (∀ i j, (R i j).natDegree ≤ m + 1) ∧
      (∀ i j, (N_R i j).natDegree ≤ m + 1) ∧
      ∀ (J : Fin r → Fin m) (I : Fin r → Fin n),
        ∃ (Z : Matrix (Fin n) (Fin m) ℚ[X]) (k_Z : ℤ)
          (N_Z : Matrix (Fin n) (Fin m) (Polynomial ℤ)),
          Projects P R Z (P.submatrix J I).det ∧
          k_Z ≠ 0 ∧
          SLC.IntegerLift.rational N_Z = C (k_Z : ℚ) • Z ∧
          (∀ i j, (Z i j).natDegree ≤ m + 2 * r) ∧
          (∀ i j, (N_Z i j).natDegree ≤ m + 2 * r) ∧
          (encodeEncodedPolyMat (m + 1) k_R N_R).length +
            (encodeEncodedPolyMat (m + 2 * r) k_Z N_Z).length ≤
              lemma70TotalPoly.eval (m + n + s) := by
  dsimp only
  set P := PencilBasis.pencil A B
  set r := order P
  set L := SLC.RecurrenceProjection.inputBits m n s
  set N := m + n + s
  have h66 := SLC.RecurrenceProjection.lemma66_rational_bits A B ha hb
  obtain ⟨R, hR_deg, ⟨k_R, N_R, hkR_nz, hkR_abs, hNR_eq, hNR_tab⟩, hZ_all⟩ := h66
  have hord := order_le_height_width P
  have hr_le : r ≤ N := hord.1.trans (by omega)
  have hm_le : m ≤ N := by omega
  have hn_le : n ≤ N := by omega
  obtain ⟨hmW, hrW, hrevW⟩ := widths_le_lemma70Polys m n s
  have hL_le : L ≤ lemma70InputBitsPoly.eval N := inputBits_le_poly m n s
  have hdenR_le : SLC.RecurrenceProjection.denBits m n L ≤ lemma70DenRPoly.eval N := by
    unfold SLC.RecurrenceProjection.denBits lemma70DenRPoly
    rw [Polynomial.eval_mul, Polynomial.eval_X]
    exact Nat.mul_le_mul hrevW hn_le
  have hrevB_le : SLC.RecurrenceProjection.reverseBits m n L ≤ lemma70RevBitsPoly.eval N := by
    unfold SLC.RecurrenceProjection.reverseBits lemma70RevBitsPoly
    rw [Polynomial.eval_add]
    exact Nat.add_le_add hdenR_le hrevW
  have hnumR_le : SLC.RecurrenceProjection.numRBits m n r L ≤ lemma70NumRPoly.eval N := by
    unfold SLC.RecurrenceProjection.numRBits lemma70NumRPoly
    simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    have h1 : m + 1 ≤ N + 1 := Nat.add_le_add_right hm_le 1
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hmW hrevB_le) h1) hr_le
  have hkR_nat : k_R.natAbs ≤ 2 ^ SLC.RecurrenceProjection.denBits m n L := by
    rw [← Int.natCast_natAbs] at hkR_abs
    exact_mod_cast hkR_abs
  have hR_len_raw := length_encodeEncodedPolyMat_le hkR_nat hNR_tab
  have hR_len : (encodeEncodedPolyMat (m + 1) k_R N_R).length ≤ lemma70RPoly.eval N := by
    have h1 : m + 1 + 1 ≤ N + 2 := by omega
    have h2 : (m + 1 + 1) * (2 * SLC.RecurrenceProjection.numRBits m n r L + 6) ≤
        (N + 2) * (2 * lemma70NumRPoly.eval N + 6) :=
      Nat.mul_le_mul h1 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hnumR_le) 6)
    have h3 : n * (2 * (n * (2 * ((m + 1 + 1) *
        (2 * SLC.RecurrenceProjection.numRBits m n r L + 6)) + 2)) + 2) ≤
        N * (2 * (N * (2 * ((N + 2) * (2 * lemma70NumRPoly.eval N + 6)) + 2)) + 2) :=
      Nat.mul_le_mul hn_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul hn_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h2) 2))) 2)
    have h4 : 2 * (SLC.RecurrenceProjection.denBits m n L + 2) + 2 ≤
        2 * (lemma70DenRPoly.eval N + 2) + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hdenR_le 2)) 2
    refine hR_len_raw.trans ((Nat.add_le_add h4 h3).trans_eq ?_)
    simp only [lemma70RPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  refine ⟨R, k_R, N_R, hkR_nz, hNR_eq, hR_deg, fun i j => (hNR_tab i j).1, fun J I => ?_⟩
  obtain ⟨Z, hproj, hZ_deg, ⟨k_Z, N_Z, hkZ_nz, hkZ_abs, hNZ_eq, hNZ_tab⟩⟩ := hZ_all J I
  have hdetA_le : SLC.RecurrenceProjection.detBits r (SLC.PencilBasis.rowWidth m L) ≤
      (lemma70DetBitsPoly lemma70RowWidthPoly).eval N := by
    unfold SLC.RecurrenceProjection.detBits lemma70DetBitsPoly
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact Nat.mul_le_mul (Nat.add_le_add hr_le (Nat.add_le_add_right hrW 1)) hr_le
  have hdetB_le : SLC.RecurrenceProjection.detBits r (SLC.RecurrenceProjection.reverseBits m n L) ≤
      (lemma70DetBitsPoly lemma70RevBitsPoly).eval N := by
    unfold SLC.RecurrenceProjection.detBits lemma70DetBitsPoly
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact Nat.mul_le_mul (Nat.add_le_add hr_le (Nat.add_le_add_right hrevB_le 1)) hr_le
  have hnumZB_le : SLC.RecurrenceProjection.numZBits m n r L ≤ lemma70NumZBitsPoly.eval N := by
    unfold SLC.RecurrenceProjection.numZBits SLC.RecurrenceProjection.multiplierBits
      lemma70NumZBitsPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hmr : m + r ≤ 2 * N := by omega
    have hu : SLC.PencilBasis.multWidth m L +
        SLC.RecurrenceProjection.detBits r (SLC.PencilBasis.rowWidth m L) + (m + r) + r ≤
        lemma70MultWidthPoly.eval N +
          (lemma70DetBitsPoly lemma70RowWidthPoly).eval N + 2 * N + N :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hmW hdetA_le) hmr) hr_le
    have ht : SLC.PencilBasis.multWidth m L +
        SLC.RecurrenceProjection.detBits r (SLC.PencilBasis.rowWidth m L) + (m + r) + r + 0 +
        (m + r + 0) + r ≤
        lemma70MultWidthPoly.eval N +
          (lemma70DetBitsPoly lemma70RowWidthPoly).eval N + 2 * N + N + 2 * N + N := by
      omega
    have hrm : r + (m + r + 0) ≤ N + 2 * N := by omega
    omega
  have hdenZ_le : SLC.RecurrenceProjection.denBits m n L * r + L * r ≤ lemma70DenZPoly.eval N := by
    unfold lemma70DenZPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
    exact Nat.add_le_add (Nat.mul_le_mul hdenR_le hr_le) (Nat.mul_le_mul hL_le hr_le)
  have hnumZ_le : L + SLC.RecurrenceProjection.numZBits m n r L ≤ lemma70NumZPoly.eval N := by
    unfold lemma70NumZPoly
    rw [Polynomial.eval_add]
    exact Nat.add_le_add hL_le hnumZB_le
  have hkZ_nat : k_Z.natAbs ≤ 2 ^ (SLC.RecurrenceProjection.denBits m n L * r + L * r) := by
    rw [← Int.natCast_natAbs] at hkZ_abs
    exact_mod_cast hkZ_abs
  have hZ_len_raw := length_encodeEncodedPolyMat_le hkZ_nat hNZ_tab
  have hZ_len : (encodeEncodedPolyMat (m + 2 * r) k_Z N_Z).length ≤ lemma70ZPoly.eval N := by
    have h1 : m + 2 * r + 1 ≤ 3 * N + 1 := by omega
    have h2 : (m + 2 * r + 1) *
        (2 * (L + SLC.RecurrenceProjection.numZBits m n r L) + 6) ≤
        (3 * N + 1) * (2 * lemma70NumZPoly.eval N + 6) :=
      Nat.mul_le_mul h1 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hnumZ_le) 6)
    have h3 : n * (2 * (m * (2 * ((m + 2 * r + 1) *
        (2 * (L + SLC.RecurrenceProjection.numZBits m n r L) + 6)) + 2)) + 2) ≤
        N * (2 * (N * (2 * ((3 * N + 1) * (2 * lemma70NumZPoly.eval N + 6)) + 2)) + 2) :=
      Nat.mul_le_mul hn_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2
        (Nat.mul_le_mul hm_le (Nat.add_le_add_right (Nat.mul_le_mul_left 2 h2) 2))) 2)
    have h4 : 2 * (SLC.RecurrenceProjection.denBits m n L * r + L * r + 2) + 2 ≤
        2 * (lemma70DenZPoly.eval N + 2) + 2 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.add_le_add_right hdenZ_le 2)) 2
    refine hZ_len_raw.trans ((Nat.add_le_add h4 h3).trans_eq ?_)
    simp only [lemma70ZPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  refine ⟨Z, k_Z, N_Z, hproj, hkZ_nz, hNZ_eq, hZ_deg, fun i j => (hNZ_tab i j).1, ?_⟩
  rw [lemma70TotalPoly, Polynomial.eval_add]
  exact Nat.add_le_add hR_len hZ_len

/-- Specialization of `lemma70_polyBounded_bits` selecting a nonzero maximal minor
`(J, I)` via `RationalRecurrence.exists_nonzero_minor` so `δ ≠ 0`. -/
theorem lemma70_nonzero_minor_polyBounded_bits {m n s : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℚ)
    (ha : ∀ i j, SLC.Markov.Fits s (A i j))
    (hb : ∀ i j, SLC.Markov.Fits s (B i j)) :
    let P := PencilBasis.pencil A B
    let r := order P
    ∃ (J : Fin r → Fin m) (I : Fin r → Fin n)
      (R : Matrix (Fin n) (Fin n) ℚ[X]) (k_R : ℤ)
      (N_R : Matrix (Fin n) (Fin n) (Polynomial ℤ))
      (Z : Matrix (Fin n) (Fin m) ℚ[X]) (k_Z : ℤ)
      (N_Z : Matrix (Fin n) (Fin m) (Polynomial ℤ)),
      (P.submatrix J I).det ≠ 0 ∧
      Projects P R Z (P.submatrix J I).det ∧
      k_R ≠ 0 ∧ k_Z ≠ 0 ∧
      SLC.IntegerLift.rational N_R = C (k_R : ℚ) • R ∧
      SLC.IntegerLift.rational N_Z = C (k_Z : ℚ) • Z ∧
      (∀ i j, (R i j).natDegree ≤ m + 1) ∧
      (∀ i j, (Z i j).natDegree ≤ m + 2 * r) ∧
      (encodeEncodedPolyMat (m + 1) k_R N_R).length +
        (encodeEncodedPolyMat (m + 2 * r) k_Z N_Z).length ≤
          lemma70TotalPoly.eval (m + n + s) := by
  obtain ⟨J, I, hnz⟩ := RationalRecurrence.exists_nonzero_minor A B
  obtain ⟨R, k_R, N_R, hkR, hNR_eq, hR_deg, _, hZ_all⟩ := lemma70_polyBounded_bits A B ha hb
  obtain ⟨Z, k_Z, N_Z, hproj, hkZ, hNZ_eq, hZ_deg, _, hlen⟩ := hZ_all J I
  exact ⟨J, I, R, k_R, N_R, Z, k_Z, N_Z, hnz, hproj, hkR, hkZ, hNR_eq, hNZ_eq,
    hR_deg, hZ_deg, hlen⟩

end Lemma70Serialized

/-! ## 2. Dominant-Conjugate Trace Modes and Appendix A.2 Certificate Soundness -/

section DominantTraceModes

variable {d r m k : ℕ}

/-- Linear (constant-free) evaluation of a transition test `T` on `(u n, u (n + 1))`. -/
def testLinearResp {K : Type} [CommRing K] [Algebra ℚ K]
    (T : Covers.Test d) (u : ℕ → Covers.Point K d) (n : ℕ) : K :=
  (∑ j, algebraMap ℚ K (T.source j) * u n j) +
    ∑ j, algebraMap ℚ K (T.target j) * u (n + 1) j

/-- Affine evaluation of a transition test `T` on a step `(x, y)`. -/
def evalTest {K : Type} [CommRing K] [Algebra ℚ K]
    (T : Covers.Test d) (x y : Covers.Point K d) : K :=
  algebraMap ℚ K T.constant +
    ∑ j, (algebraMap ℚ K (T.source j) * x j + algebraMap ℚ K (T.target j) * y j)

theorem evalTest_rat_eq (T : Covers.Test d) (x y : Covers.Point ℚ d) :
    evalTest T x y = T.constant + ∑ j, (T.source j * x j + T.target j * y j) := by
  simp [evalTest]

theorem evalTest_eq_response (T : Covers.Test d) (x : ℕ → Covers.Point ℝ d) (n : ℕ) :
    evalTest T (x n) (x (n + 1)) = RegularSigns.response T x n := by
  simp [evalTest, RegularSigns.response]

theorem evalTest_rat_eq_response (T : Covers.Test d) (x : ℕ → Covers.Point ℚ d) (n : ℕ) :
    evalTest T (x n) (x (n + 1)) = RegularSigns.response (K := ℚ) T x n := by
  simp [evalTest, RegularSigns.response]

theorem response_add_split (T : Covers.Test d) (u : ℕ → Covers.Point ℚ d)
    (v : ℕ → Covers.Point ℝ d) (n : ℕ) :
    RegularSigns.response T (fun t j => (u t j : ℝ) + v t j) n =
      (testLinearResp (K := ℚ) T u n : ℝ) + RegularSigns.response T v n := by
  simp only [RegularSigns.response, testLinearResp, Algebra.algebraMap_self,
    RingHom.id_apply, Rat.cast_add, Rat.cast_sum, Rat.cast_mul, mul_add, sum_add_distrib]
  ring

/-- Concrete dominant-conjugate field-trace decomposition matching
`RationalRecurrence.trace_dominance_rat` at `(ρ, deg, a)` with `a ≠ 0`. -/
def TraceDominanceSpec (ρ : ℝ) (deg : ℕ) (a : ℝ) (g : ℕ → ℚ) : Prop :=
  0 < ρ ∧ a ≠ 0 ∧
  ∃ (k : ℕ) (err_id : ℝ) (ι : Fin k → ℂ) (c : Fin k → ℕ → ℂ) (rem : ℕ → ℂ),
    (∀ s, ‖ι s‖ ≤ ρ) ∧
    err_id + ∑ s : Fin k, ‖c s deg‖ < |a| / 2 ∧
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ‖rem n‖ ≤ (err_id + ε) * ρ ^ n * (n : ℝ) ^ deg) ∧
    ∀ n : ℕ, ((g n : ℝ) : ℂ) =
      (a : ℂ) * (ρ : ℂ) ^ n * (n : ℂ) ^ deg + rem n +
        ∑ s : Fin k, (ι s) ^ n * ∑ j ∈ Finset.range (deg + 1), c s j * (n : ℂ) ^ j

theorem trace_dominance_spec_bounds {ρ : ℝ} {deg : ℕ} {a : ℝ} {g : ℕ → ℚ}
    (h : TraceDominanceSpec ρ deg a g) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      (0 < g n ↔ 0 < a) ∧
      (g n < 0 ↔ a < 0) ∧
      (|a| / 4) * ρ ^ n * (n : ℝ) ^ deg ≤ |(g n : ℝ)| ∧
      |(g n : ℝ)| ≤ (2 * |a|) * ρ ^ n * (n : ℝ) ^ deg := by
  rcases h with ⟨hρ, ha, k, err_id, ι, c, rem, conj_le, err_lt, rem_bound, decomp⟩
  exact trace_dominance_rat hρ ha ι conj_le c rem err_lt rem_bound g decomp

theorem trace_dominance_spec_stable {ρ : ℝ} {deg : ℕ} {a : ℝ} {g : ℕ → ℚ}
    (h : TraceDominanceSpec ρ deg a g) :
    RegularSigns.Stable (fun n => (g n : ℝ)) ∧
      (0 < a → RegularSigns.Margin ρ deg (fun n => (g n : ℝ))) ∧
      (a < 0 → RegularSigns.Margin ρ deg (fun n => -(g n : ℝ))) ∧
      ∃ N, ∀ n ≥ N, RegularSigns.sign (g n : ℝ) = RegularSigns.sign a := by
  rcases h with ⟨hρ, ha, k, err_id, ι, c, rem, conj_le, err_lt, rem_bound, decomp⟩
  exact trace_dominance_stable hρ ha ι conj_le c rem err_lt rem_bound
    (fun n => (g n : ℝ)) decomp

theorem trace_dominance_spec_minor {ρ R' : ℝ} {deg d' : ℕ} {a : ℝ} {g : ℕ → ℚ}
    (h : TraceDominanceSpec ρ deg a g) (h_ear : Earlier ρ deg R' d') :
    Minor R' d' (fun n => (g n : ℝ)) := by
  obtain ⟨N, _, hN⟩ := trace_dominance_spec_bounds h
  refine Minor.of_bound h.1 h_ear (2 * |a|) N fun n hn => ?_
  simpa only [RegularSigns.monomial, mul_assoc] using (hN n hn).2.2.2

/-- Dichotomy for the evaluation of a rational test on a `DominantTraceMode` at rate `ρ`:
either identically `0`, or trace-dominant at `(ρ, deg, a)` with `a ≠ 0` (and pure rational
polynomial when `ρ = 1`, since `ℚ(1) = ℚ` has no nontrivial embeddings). -/
inductive TraceOutcome (ρ : ℝ) (g : ℕ → ℚ) : Prop where
  | zero : (∀ n, g n = 0) → TraceOutcome ρ g
  | dom (deg : ℕ) (a : ℝ) (ha : a ≠ 0) :
      TraceDominanceSpec ρ deg a g →
      (ρ = 1 → ∃ p : Polynomial ℚ, ∀ n, g n = p.eval (n : ℚ)) →
      TraceOutcome ρ g

/-- A rational recurrence trace mode on `(P, zeroFace)` at positive rate `rate`
satisfying the active-face homogeneous recurrence `evalPolyMat (facePencil P zeroFace) u = 0`
and decomposing on every rational test row as `TraceOutcome rate`. -/
structure DominantTraceMode {d r : ℕ} (P : Rows d r) (zeroFace : Fin r → Bool) where
  u : ℕ → Covers.Point ℚ d
  hom_face : evalPolyMat (facePencil P zeroFace) u = 0
  rate : ℝ
  rate_pos : 0 < rate
  outcome : ∀ T : Covers.Test d, TraceOutcome rate (testLinearResp T u)

private theorem eval_poly_rat_split (p : Polynomial ℚ) :
    RegularSigns.Split (fun n : ℕ => ((Polynomial.eval (n : ℚ) p : ℚ) : ℝ)) := by
  have heq : (fun n : ℕ => ((Polynomial.eval (n : ℚ) p : ℚ) : ℝ)) =
      fun n : ℕ => ∑ k ∈ Finset.range (p.natDegree + 1),
        (p.coeff k : ℝ) * ((n : ℝ) ^ k * (1 : ℝ) ^ n) := by
    funext n
    rw [Polynomial.eval_eq_sum_range]
    push_cast
    refine sum_congr rfl fun k _ => ?_
    simp only [one_pow, mul_one]
  rw [heq]
  exact Split.sum (Finset.range (p.natDegree + 1))
    (fun k (n : ℕ) => (p.coeff k : ℝ) * ((n : ℝ) ^ k * (1 : ℝ) ^ n))
    fun k _ => ((Split.exponential zero_lt_one).time_pow k).scale _

/-- Every rational affine test on a `DominantTraceMode` eventually stabilizes in sign
(`< 0`, `= 0`, or `> 0`), both for its homogeneous linear part and with its affine constant. -/
theorem trace_mode_eventually_sign {d r : ℕ} {P : Rows d r} {zeroFace : Fin r → Bool}
    (M : DominantTraceMode P zeroFace) (T : Covers.Test d) :
    ∃ N : ℕ,
      (∀ n ≥ N, evalTest T (M.u n) (M.u (n + 1)) < 0) ∨
      (∀ n ≥ N, evalTest T (M.u n) (M.u (n + 1)) = 0) ∨
      (∀ n ≥ N, 0 < evalTest T (M.u n) (M.u (n + 1))) := by
  have hcast : ∀ n : ℕ, evalTest T (M.u n) (M.u (n + 1)) =
      T.constant + testLinearResp T M.u n := by
    intro n
    simp only [evalTest, testLinearResp, Algebra.algebraMap_self, RingHom.id_apply,
      sum_add_distrib]
  have hst : RegularSigns.Stable (fun n => ((evalTest T (M.u n) (M.u (n + 1)) : ℚ) : ℝ)) := by
    have heq : (fun n => ((evalTest T (M.u n) (M.u (n + 1)) : ℚ) : ℝ)) =
        fun n => (T.constant : ℝ) + (testLinearResp (K := ℚ) T M.u n : ℝ) := by
      funext n
      rw [hcast, Rat.cast_add]
    rw [heq]
    rcases M.outcome T with hz | ⟨deg, a, ha, hspec, hpoly1⟩
    · refine ⟨0, ?_⟩
      rcases lt_trichotomy (T.constant : ℝ) 0 with hc | hc | hc
      · exact .inr (.inr fun n _ => by simp only [hz n, Rat.cast_zero, add_zero]; exact hc)
      · exact .inr (.inl fun n _ => by simp only [hz n, Rat.cast_zero, add_zero]; exact hc)
      · exact .inl fun n _ => by simp only [hz n, Rat.cast_zero, add_zero]; exact hc
    · by_cases hr1 : M.rate = 1
      · obtain ⟨p, hp⟩ := hpoly1 hr1
        have heq2 : (fun n : ℕ => (T.constant : ℝ) + (testLinearResp (K := ℚ) T M.u n : ℝ)) =
            fun n : ℕ => ((Polynomial.eval (n : ℚ) (p + Polynomial.C T.constant) : ℚ) : ℝ) := by
          funext n
          rw [hp n, Polynomial.eval_add, Polynomial.eval_C, Rat.cast_add, add_comm]
        rw [heq2]
        exact (eval_poly_rat_split (p + Polynomial.C T.constant)).stable
      · rcases lt_or_gt_of_ne hr1 with hlt | hgt
        · rcases lt_trichotomy (T.constant : ℝ) 0 with hc | hc | hc
          · have herr : Minor 1 0 (fun n => -(testLinearResp (K := ℚ) T M.u n : ℝ)) :=
              (trace_dominance_spec_minor hspec (.inl hlt)).neg
            have hlead : Leading 1 0 (-(T.constant : ℝ)) (fun _ => -(T.constant : ℝ)) := by
              intro ε he
              exact ⟨0, fun n _ => by simp [RegularSigns.monomial, abs_zero, he.le]⟩
            obtain ⟨N, hN⟩ :=
              ((hlead.positive (neg_pos.mpr hc)).add_minor herr).positive zero_lt_one
            exact ⟨N, .inr (.inr fun n hn => by linarith only [hN n hn])⟩
          · rw [show (fun n => (T.constant : ℝ) + (testLinearResp (K := ℚ) T M.u n : ℝ)) =
                fun n => (testLinearResp (K := ℚ) T M.u n : ℝ) from by funext n; simp [hc]]
            exact (trace_dominance_spec_stable hspec).1
          · have herr : Minor 1 0 (fun n => (testLinearResp (K := ℚ) T M.u n : ℝ)) :=
              trace_dominance_spec_minor hspec (.inl hlt)
            have hlead : Leading 1 0 (T.constant : ℝ) (fun _ => (T.constant : ℝ)) := by
              intro ε he
              exact ⟨0, fun n _ => by simp [RegularSigns.monomial, abs_zero, he.le]⟩
            obtain ⟨N, hN⟩ := ((hlead.positive hc).add_minor herr).positive zero_lt_one
            exact ⟨N, .inl fun n hn => by linarith only [hN n hn]⟩
        · have h_ear : Earlier 1 0 M.rate deg := .inl hgt
          have herr : Minor M.rate deg (fun _ => (T.constant : ℝ)) :=
            Minor.of_bound zero_lt_one h_ear |(T.constant : ℝ)| 0
              fun n _ => by simp [RegularSigns.monomial]
          have hstb := trace_dominance_spec_stable hspec
          rcases ha.lt_or_gt with haneg | hapos
          · obtain ⟨N, hN⟩ := ((hstb.2.2.1 haneg).add_minor herr.neg).positive hspec.1
            exact ⟨N, .inr (.inr fun n hn => by linarith only [hN n hn])⟩
          · obtain ⟨N, hN⟩ := ((hstb.2.1 hapos).add_minor herr).positive hspec.1
            exact ⟨N, .inl fun n hn => by linarith only [hN n hn]⟩
  obtain ⟨N, hp | hz | hn⟩ := hst
  · refine ⟨N, .inr (.inr fun n h => Rat.cast_pos.mp (hp n h))⟩
  · refine ⟨N, .inr (.inl fun n h => Rat.cast_eq_zero.mp (hz n h))⟩
  · refine ⟨N, .inl fun n h => Rat.cast_lt_zero.mp (hn n h)⟩

/-! ### Exponential-Polynomial Free Terms and Rate-Dominance Combination -/

/-- A finite real exponential-polynomial trajectory `ℕ → Point ℝ d`. -/
structure ExpPolyData (d : ℕ) where
  l : ℕ
  rates : Fin l → ℝ
  rates_pos : ∀ a, 0 < rates a
  coeffs : Fin d → Fin l → ℕ → ℝ
  degs : Fin d → Fin l → ℕ
  traj : ℕ → Covers.Point ℝ d
  traj_eq : ∀ n j, traj n j = RegularSigns.series univ rates (coeffs j) (degs j) n

/-- Shifted polynomial coefficients for expanding `(n + 1)^j`. -/
noncomputable def shiftPolyCoeffs (r : ℝ) (c : ℕ → ℝ) (d : ℕ) (k : ℕ) : ℝ :=
  r * ∑ j ∈ Finset.range (d + 1), if k ≤ j then c j * (Nat.choose j k : ℝ) else 0

theorem term_shift (r : ℝ) (c : ℕ → ℝ) (d n : ℕ) :
    RegularSigns.term r c d (n + 1) =
      RegularSigns.term r (shiftPolyCoeffs r c d) d n := by
  unfold RegularSigns.term shiftPolyCoeffs
  rw [pow_succ, mul_assoc]
  congr 1
  have h1 : ∀ j ∈ Finset.range (d + 1),
      c j * ((n : ℝ) + 1) ^ j =
        ∑ k ∈ Finset.range (d + 1),
          (if k ≤ j then c j * (Nat.choose j k : ℝ) else 0) * (n : ℝ) ^ k := by
    intro j hj
    have hj_le : j < d + 1 := Finset.mem_range.mp hj
    rw [add_pow]
    have hsub : ∑ k ∈ Finset.range (j + 1),
        (n : ℝ) ^ k * 1 ^ (j - k) * (Nat.choose j k : ℝ) =
        ∑ k ∈ Finset.range (d + 1),
          (if k ≤ j then (Nat.choose j k : ℝ) * (n : ℝ) ^ k else 0) := by
      symm
      rw [← Finset.sum_filter]
      have hf : Finset.filter (fun k => k ≤ j) (Finset.range (d + 1)) =
          Finset.range (j + 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hf]
      refine sum_congr rfl fun k _ => ?_
      simp only [one_pow, mul_one]
      ring
    rw [hsub, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    split <;> ring
  calc
    r * ∑ j ∈ Finset.range (d + 1), c j * ((n + 1 : ℕ) : ℝ) ^ j
        = r * ∑ j ∈ Finset.range (d + 1),
            ∑ k ∈ Finset.range (d + 1),
              (if k ≤ j then c j * (Nat.choose j k : ℝ) else 0) * (n : ℝ) ^ k := by
          congr 1
          refine sum_congr rfl fun j hj => ?_
          simpa [Nat.cast_add, Nat.cast_one] using h1 j hj
    _ = r * ∑ k ∈ Finset.range (d + 1),
            (∑ j ∈ Finset.range (d + 1),
              if k ≤ j then c j * (Nat.choose j k : ℝ) else 0) * (n : ℝ) ^ k := by
          congr 1
          rw [Finset.sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [← sum_mul]
    _ = ∑ k ∈ Finset.range (d + 1),
          (r * ∑ j ∈ Finset.range (d + 1),
            if k ≤ j then c j * (Nat.choose j k : ℝ) else 0) * (n : ℝ) ^ k := by
          rw [mul_sum]
          refine sum_congr rfl fun k _ => by ring

theorem evalTest_expPoly_eq_series {d : ℕ} (T : Covers.Test d) (E : ExpPolyData d) :
    ∃ (c_resp : Fin E.l → ℕ → ℝ) (D_resp : Fin E.l → ℕ),
      (∀ n, RegularSigns.response T E.traj n =
        (T.constant : ℝ) + RegularSigns.series univ E.rates c_resp D_resp n) := by
  let D_resp : Fin E.l → ℕ := fun a => Finset.univ.sup (fun j => E.degs j a)
  let c_resp : Fin E.l → ℕ → ℝ := fun a k =>
    ∑ j : Fin d,
      ((if k ≤ E.degs j a then (T.source j : ℝ) * E.coeffs j a k else 0) +
       (if k ≤ E.degs j a then (T.target j : ℝ) *
         shiftPolyCoeffs (E.rates a) (E.coeffs j a) (E.degs j a) k else 0))
  refine ⟨c_resp, D_resp, fun n => ?_⟩
  unfold RegularSigns.response
  congr 1
  have hterm_eq : ∀ j : Fin d,
      (T.source j : ℝ) * E.traj n j + (T.target j : ℝ) * E.traj (n + 1) j =
        ∑ a : Fin E.l, (E.rates a) ^ n * ∑ k ∈ Finset.range (D_resp a + 1),
          ((if k ≤ E.degs j a then (T.source j : ℝ) * E.coeffs j a k else 0) +
           (if k ≤ E.degs j a then (T.target j : ℝ) *
             shiftPolyCoeffs (E.rates a) (E.coeffs j a) (E.degs j a) k else 0)) * (n : ℝ) ^ k := by
    intro j
    rw [E.traj_eq n j, E.traj_eq (n + 1) j]
    unfold RegularSigns.series
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [term_shift (E.rates a) (E.coeffs j a) (E.degs j a) n]
    unfold RegularSigns.term
    have hle : E.degs j a ≤ D_resp a := Finset.le_sup (f := fun j => E.degs j a) (Finset.mem_univ j)
    have hsub1 : (T.source j : ℝ) *
        ((E.rates a) ^ n * ∑ k ∈ Finset.range (E.degs j a + 1),
          E.coeffs j a k * (n : ℝ) ^ k) =
        (E.rates a) ^ n * ∑ k ∈ Finset.range (D_resp a + 1),
          (if k ≤ E.degs j a then (T.source j : ℝ) * E.coeffs j a k else 0) * (n : ℝ) ^ k := by
      rw [mul_left_comm, mul_sum]
      congr 1
      symm
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hf : Finset.filter (fun k => k ≤ E.degs j a) (Finset.range (D_resp a + 1)) =
          Finset.range (E.degs j a + 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hf]
      refine sum_congr rfl fun k _ => by ring
    have hsub2 : (T.target j : ℝ) *
        ((E.rates a) ^ n * ∑ k ∈ Finset.range (E.degs j a + 1),
          shiftPolyCoeffs (E.rates a) (E.coeffs j a) (E.degs j a) k * (n : ℝ) ^ k) =
        (E.rates a) ^ n * ∑ k ∈ Finset.range (D_resp a + 1),
          (if k ≤ E.degs j a then (T.target j : ℝ) *
            shiftPolyCoeffs (E.rates a) (E.coeffs j a) (E.degs j a) k else 0) * (n : ℝ) ^ k := by
      rw [mul_left_comm, mul_sum]
      congr 1
      symm
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hf : Finset.filter (fun k => k ≤ E.degs j a) (Finset.range (D_resp a + 1)) =
          Finset.range (E.degs j a + 1) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hf]
      refine sum_congr rfl fun k _ => by ring
    rw [hsub1, hsub2, ← mul_add, ← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun k _ => by ring
  simp_rw [hterm_eq]
  rw [Finset.sum_comm]
  unfold RegularSigns.series RegularSigns.term
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl fun k _ => ?_
  simp only [c_resp, sum_mul]

private theorem series_eq_grouped {I : Type} (s : Finset I) (ρ : I → ℝ) (a : I → ℕ → ℝ)
    (D : I → ℕ) [DecidableEq ℝ] (n : ℕ) :
    RegularSigns.series s ρ a D n =
      ∑ R ∈ s.image ρ, ∑ d ∈ Finset.range (s.sup D + 1),
        RegularSigns.combined s ρ a D R d * RegularSigns.monomial R d n := by
  classical
  unfold RegularSigns.series RegularSigns.term RegularSigns.combined RegularSigns.monomial
  have h1 : ∀ i ∈ s,
      (ρ i) ^ n * ∑ j ∈ Finset.range (D i + 1), a i j * (n : ℝ) ^ j =
        ∑ R ∈ s.image ρ, ∑ d ∈ Finset.range (s.sup D + 1),
          (if ρ i = R ∧ d ≤ D i then a i d else 0) * ((R) ^ n * (n : ℝ) ^ d) := by
    intro i hi
    have hRi : ρ i ∈ s.image ρ := Finset.mem_image_of_mem ρ hi
    have hsumR : (∑ R ∈ s.image ρ, ∑ d ∈ Finset.range (s.sup D + 1),
        (if ρ i = R ∧ d ≤ D i then a i d else 0) * (R ^ n * (n : ℝ) ^ d)) =
        ∑ d ∈ Finset.range (s.sup D + 1),
          (if d ≤ D i then a i d else 0) * ((ρ i) ^ n * (n : ℝ) ^ d) := by
      have hinner : ∀ R : ℝ,
          (∑ d ∈ Finset.range (s.sup D + 1),
            (if ρ i = R ∧ d ≤ D i then a i d else 0) * (R ^ n * (n : ℝ) ^ d)) =
          if R = ρ i then ∑ d ∈ Finset.range (s.sup D + 1),
            (if d ≤ D i then a i d else 0) * ((ρ i) ^ n * (n : ℝ) ^ d) else 0 := by
        intro R
        by_cases hR : R = ρ i
        · subst hR
          simp
        · have hne : ρ i ≠ R := Ne.symm hR
          simp [hne, hR]
      simp_rw [hinner]
      rw [Finset.sum_ite_eq']
      simp [hRi]
    rw [hsumR]
    symm
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hf : Finset.filter (fun d => d ≤ D i) (Finset.range (s.sup D + 1)) =
        Finset.range (D i + 1) := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_range]
      have hDi : D i ≤ s.sup D := Finset.le_sup hi
      omega
    rw [hf, mul_sum]
    refine sum_congr rfl fun d _ => by ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine sum_congr rfl fun R _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun i hi => ?_
  congr 1
  have hDi : D i ≤ s.sup D := Finset.le_sup hi
  by_cases hR : ρ i = R
  · by_cases hd : d ≤ D i
    · rw [if_pos ⟨hR, hd⟩]
      symm
      refine (Finset.sum_eq_single d ?_ ?_).trans ?_
      · intro j _ hj
        exact if_neg (fun h => hj h.2)
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) hnot
      · simp [hR]
    · rw [if_neg (fun ⟨_, h⟩ => hd h)]
      symm
      refine sum_eq_zero fun j hj => ?_
      rw [if_neg]
      intro ⟨_, hjeq⟩
      exact hd (hjeq ▸ Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  · rw [if_neg (fun ⟨h, _⟩ => hR h)]
    symm
    refine sum_eq_zero fun j _ => if_neg (fun ⟨h, _⟩ => hR h)

theorem series_leading_or_zero {I : Type} (s : Finset I) (ρ : I → ℝ) (a : I → ℕ → ℝ)
    (D : I → ℕ) (hρ : ∀ i ∈ s, 0 < ρ i) :
    (∀ n, RegularSigns.series s ρ a D n = 0) ∨
      ∃ (R : ℝ) (d : ℕ) (c : ℝ), 0 < R ∧ c ≠ 0 ∧ R ∈ s.image ρ ∧
        Leading R d c (RegularSigns.series s ρ a D) := by
  classical
  let P : Finset (ℝ × ℕ) :=
    (s.image ρ ×ˢ Finset.range (s.sup D + 1)).filter
      (fun p => RegularSigns.combined s ρ a D p.1 p.2 ≠ 0)
  by_cases hP : P.Nonempty
  · have hex : ∃ m ∈ P, ∀ p ∈ P, p.1 < m.1 ∨ (p.1 = m.1 ∧ p.2 ≤ m.2) := by
      let Rs : Finset ℝ := P.image Prod.fst
      have hRs : Rs.Nonempty := hP.image Prod.fst
      let Rmax := Rs.max' hRs
      let Ds : Finset ℕ := (P.filter (fun p => p.1 = Rmax)).image Prod.snd
      have hRmax_mem : Rmax ∈ Rs := Finset.max'_mem Rs hRs
      obtain ⟨p0, hp0, hp0_eq⟩ := Finset.mem_image.mp hRmax_mem
      have hDs : Ds.Nonempty := ⟨p0.2, Finset.mem_image.mpr ⟨p0, Finset.mem_filter.mpr ⟨hp0, hp0_eq⟩, rfl⟩⟩
      let Dmax := Ds.max' hDs
      have hDmax_mem : Dmax ∈ Ds := Finset.max'_mem Ds hDs
      obtain ⟨m, hm_filt, hm_eq⟩ := Finset.mem_image.mp hDmax_mem
      obtain ⟨hmP, hmR⟩ := Finset.mem_filter.mp hm_filt
      refine ⟨m, hmP, fun p hp => ?_⟩
      have hp_le : p.1 ≤ Rmax := Finset.le_max' Rs p.1 (Finset.mem_image_of_mem _ hp)
      rcases lt_or_eq_of_le hp_le with hlt | heq
      · exact .inl (hmR.symm ▸ hlt)
      · refine .inr ⟨heq.trans hmR.symm, ?_⟩
        have hp_ds : p.2 ≤ Dmax :=
          Finset.le_max' Ds p.2 (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, heq⟩, rfl⟩)
        exact hm_eq.symm ▸ hp_ds
    obtain ⟨⟨R, d⟩, hmP, hmax⟩ := hex
    obtain ⟨hm_prod, hm_nz⟩ := Finset.mem_filter.mp hmP
    obtain ⟨hR_img, hd_mem⟩ := Finset.mem_product.mp hm_prod
    obtain ⟨i0, hi0, rfl⟩ := Finset.mem_image.mp hR_img
    have hR_pos : 0 < ρ i0 := hρ i0 hi0
    refine .inr ⟨ρ i0, d, RegularSigns.combined s ρ a D (ρ i0) d, hR_pos, hm_nz, hR_img, ?_⟩
    unfold Leading
    have heq : (fun n => RegularSigns.series s ρ a D n -
        RegularSigns.combined s ρ a D (ρ i0) d * RegularSigns.monomial (ρ i0) d n) =
        fun n => ∑ R ∈ s.image ρ, ∑ d' ∈ Finset.range (s.sup D + 1),
          if R = ρ i0 ∧ d' = d then 0
          else RegularSigns.combined s ρ a D R d' * RegularSigns.monomial R d' n := by
      funext n
      rw [series_eq_grouped s ρ a D n]
      have hsplit : ∀ R ∈ s.image ρ, ∀ d' ∈ Finset.range (s.sup D + 1),
          RegularSigns.combined s ρ a D R d' * RegularSigns.monomial R d' n =
            (if R = ρ i0 ∧ d' = d
              then RegularSigns.combined s ρ a D R d' * RegularSigns.monomial R d' n else 0) +
            (if R = ρ i0 ∧ d' = d
              then 0 else RegularSigns.combined s ρ a D R d' * RegularSigns.monomial R d' n) := by
        intro R _ d' _
        split <;> ring
      rw [Finset.sum_congr rfl fun R hR => Finset.sum_congr rfl fun d' hd' => hsplit R hR d' hd']
      simp only [Finset.sum_add_distrib]
      have hsingle : (∑ R ∈ s.image ρ, ∑ d' ∈ Finset.range (s.sup D + 1),
          if R = ρ i0 ∧ d' = d
          then RegularSigns.combined s ρ a D R d' * RegularSigns.monomial R d' n else 0) =
          RegularSigns.combined s ρ a D (ρ i0) d * RegularSigns.monomial (ρ i0) d n := by
        have hinner : ∀ R : ℝ,
            (∑ d' ∈ Finset.range (s.sup D + 1),
              if R = ρ i0 ∧ d' = d
              then RegularSigns.combined s ρ a D R d' * RegularSigns.monomial R d' n else 0) =
            if R = ρ i0 then RegularSigns.combined s ρ a D (ρ i0) d *
              RegularSigns.monomial (ρ i0) d n else 0 := by
          intro R
          by_cases hR : R = ρ i0
          · subst hR
            simp only [true_and, ↓reduceIte]
            rw [Finset.sum_ite_eq']
            simp [hd_mem]
          · simp [hR]
        simp_rw [hinner]
        rw [Finset.sum_ite_eq']
        simp [hR_img]
      rw [hsingle]
      ring
    rw [heq]
    refine Minor.sum hR_pos (s.image ρ) _ fun R hR =>
      Minor.sum hR_pos (Finset.range (s.sup D + 1)) _ fun d' hd' => ?_
    by_cases hpair : R = ρ i0 ∧ d' = d
    · simp only [if_pos hpair]
      exact Minor.zero hR_pos d
    · simp only [if_neg hpair]
      by_cases hcomb : RegularSigns.combined s ρ a D R d' = 0
      · simpa only [hcomb, zero_mul] using Minor.zero hR_pos d
      · have hp_mem : (R, d') ∈ P :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hR, hd'⟩, hcomb⟩
        have hle := hmax (R, d') hp_mem
        have hear : Earlier R d' (ρ i0) d := by
          rcases hle with hlt | ⟨heqR, hled⟩
          · exact .inl hlt
          · exact .inr ⟨heqR, lt_of_le_of_ne hled (fun hdeq => hpair ⟨heqR, hdeq⟩)⟩
        obtain ⟨i1, hi1, rfl⟩ := Finset.mem_image.mp hR
        exact Minor.coeff (hρ i1 hi1) hear _
  · left
    intro n
    rw [series_eq_grouped s ρ a D n]
    refine sum_eq_zero fun R hR => sum_eq_zero fun d hd => ?_
    have h0 : RegularSigns.combined s ρ a D R d = 0 := by
      by_contra hnz
      exact hP ⟨(R, d), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hR, hd⟩, hnz⟩⟩
    rw [h0, zero_mul]

private theorem leading_minor_of_lt {R R' : ℝ} {d d' : ℕ} {c : ℝ} {f : ℕ → ℝ}
    (hR : 0 < R) (hlt : R < R') (hlead : Leading R d c f) : Minor R' d' f := by
  obtain ⟨N, hN⟩ := hlead 1 zero_lt_one
  refine Minor.of_bound hR (show Earlier R d R' d' from .inl hlt) (|c| + 1) N fun n hn => ?_
  have h1 := hN n hn
  have h2 : |f n| ≤ |f n - c * RegularSigns.monomial R d n| + |c * RegularSigns.monomial R d n| := by
    simpa [sub_add_cancel] using abs_add_le (f n - c * RegularSigns.monomial R d n)
      (c * RegularSigns.monomial R d n)
  have h3 : |c * RegularSigns.monomial R d n| = |c| * RegularSigns.monomial R d n := by
    rw [abs_mul, abs_of_nonneg (monomial_nonneg hR d n)]
  dsimp only at h1
  linarith only [h1, h2, h3]

private theorem leading_add_minor {R : ℝ} {d : ℕ} {c : ℝ} {f g : ℕ → ℝ}
    (hf : Leading R d c f) (hg : Minor R d g) : Leading R d c (fun n => f n + g n) := by
  unfold Leading
  have heq : (fun n => (f n + g n) - c * RegularSigns.monomial R d n) =
      fun n => (f n - c * RegularSigns.monomial R d n) + g n := by
    funext n; ring
  rw [heq]
  exact hf.add hg

/-- Any sum of pairwise-distinct-rate `TraceOutcome` modes and a finite
exponential-polynomial series whose non-unit rates are disjoint from the mode rates
is `RegularSigns.Controlled` at some positive rate and degree. -/
theorem controlled_of_modes_and_expPoly
    {k l : ℕ} (ρ_m : Fin k → ℝ) (hρ_pos : ∀ i, 0 < ρ_m i)
    (hρ_inj : Function.Injective ρ_m)
    (g_m : Fin k → ℕ → ℚ) (h_out : ∀ i, TraceOutcome (ρ_m i) (g_m i))
    (c₀ : ℝ) (ρ_f : Fin l → ℝ) (hρ_f_pos : ∀ a, 0 < ρ_f a)
    (c_f : Fin l → ℕ → ℝ) (D_f : Fin l → ℕ)
    (h_disj : ∀ a i, ρ_f a ≠ ρ_m i ∨ ρ_f a = 1) :
    ∃ (R : ℝ) (d : ℕ), 0 < R ∧
      Controlled R d (fun n => (∑ i : Fin k, (g_m i n : ℝ)) +
        (c₀ + RegularSigns.series univ ρ_f c_f D_f n)) := by
  classical
  let M_set : Finset (Fin k) := Finset.univ.filter (fun i => ρ_m i ≠ 1)
  let S_1 : Finset (Fin k) := Finset.univ.filter (fun i => ρ_m i = 1)
  have hS1_poly : ∀ i ∈ S_1, ∃ (c1 : ℕ → ℝ) (d1 : ℕ),
      ∀ n, (g_m i n : ℝ) = RegularSigns.term 1 c1 d1 n := by
    intro i hi
    have hi1 : ρ_m i = 1 := (Finset.mem_filter.mp hi).2
    rcases h_out i with hz | ⟨_, _, _, _, hpoly1⟩
    · exact ⟨fun _ => 0, 0, fun n => by simp [hz n, RegularSigns.term]⟩
    · obtain ⟨p, hp⟩ := hpoly1 hi1
      refine ⟨fun j => (p.coeff j : ℝ), p.natDegree, fun n => ?_⟩
      unfold RegularSigns.term
      rw [hp n, Polynomial.eval_eq_sum_range, one_pow, one_mul]
      push_cast
      rfl
  choose c1 D1 hc1 using fun i : {i : Fin k // i ∈ S_1} => hS1_poly i.val i.property
  let Idx := Unit ⊕ {i : Fin k // i ∈ S_1} ⊕ Fin l
  let rate_all : Idx → ℝ := fun x => match x with
    | .inl () => 1
    | .inr (.inl _) => 1
    | .inr (.inr a) => ρ_f a
  let c_all : Idx → ℕ → ℝ := fun x => match x with
    | .inl () => fun _ => c₀
    | .inr (.inl i) => c1 i
    | .inr (.inr a) => c_f a
  let D_all : Idx → ℕ := fun x => match x with
    | .inl () => 0
    | .inr (.inl i) => D1 i
    | .inr (.inr a) => D_f a
  have hrate_all_pos : ∀ x ∈ (Finset.univ : Finset Idx), 0 < rate_all x := by
    rintro (⟨⟩ | ⟨i, _⟩ | a) _
    · exact zero_lt_one
    · exact zero_lt_one
    · exact hρ_f_pos a
  have hrate_all_disj : ∀ x ∈ (Finset.univ : Finset Idx), ∀ i ∈ M_set, rate_all x ≠ ρ_m i := by
    rintro (⟨⟩ | ⟨i', _⟩ | a) _ i hi
    · exact (Finset.mem_filter.mp hi).2.symm
    · exact (Finset.mem_filter.mp hi).2.symm
    · rcases h_disj a i with hne | h1
      · exact hne
      · change ρ_f a ≠ ρ_m i
        rw [h1]
        exact (Finset.mem_filter.mp hi).2.symm
  have hsum_split : ∀ n,
      (∑ i : Fin k, (g_m i n : ℝ)) + (c₀ + RegularSigns.series univ ρ_f c_f D_f n) =
        (∑ i ∈ M_set, (g_m i n : ℝ)) + RegularSigns.series univ rate_all c_all D_all n := by
    intro n
    have hsplit_k : (∑ i : Fin k, (g_m i n : ℝ)) =
        (∑ i ∈ M_set, (g_m i n : ℝ)) + (∑ i ∈ S_1, (g_m i n : ℝ)) := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin k))
        (fun i => ρ_m i ≠ 1) (fun i => (g_m i n : ℝ))
      simpa only [M_set, S_1, not_not] using this.symm
    have hS1_eq : (∑ i ∈ S_1, (g_m i n : ℝ)) =
        ∑ i : {i : Fin k // i ∈ S_1}, RegularSigns.term 1 (c1 i) (D1 i) n := by
      rw [← Finset.sum_coe_sort S_1]
      refine sum_congr rfl fun i _ => hc1 i n
    have hser : RegularSigns.series (univ : Finset Idx) rate_all c_all D_all n =
        c₀ + (∑ i : {i : Fin k // i ∈ S_1}, RegularSigns.term 1 (c1 i) (D1 i) n) +
          RegularSigns.series univ ρ_f c_f D_f n := by
      unfold RegularSigns.series
      rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_sum_type]
      simp only [rate_all, c_all, D_all]
      have hconst : RegularSigns.term 1 (fun _ => c₀) 0 n = c₀ := by
        simp [RegularSigns.term]
      rw [hconst]
      ring
    rw [hsplit_k, hS1_eq, hser]
    ring
  simp_rw [hsum_split]
  let ser (n : ℕ) := RegularSigns.series (univ : Finset Idx) rate_all c_all D_all n
  have hser_or := series_leading_or_zero univ rate_all c_all D_all hrate_all_pos
  have hmode_spec : ∀ i ∈ M_set, (∀ n, g_m i n = 0) ∨
      ∃ deg a, a ≠ 0 ∧ TraceDominanceSpec (ρ_m i) deg a (g_m i) := by
    intro i _
    rcases h_out i with hz | ⟨deg, a, ha, hspec, _⟩
    · exact .inl hz
    · exact .inr ⟨deg, a, ha, hspec⟩
  let Act_m : Finset (Fin k) := M_set.filter (fun i => ¬ (∀ n, g_m i n = 0))
  have hm_dom : ∀ i ∈ Act_m, ∃ deg a, a ≠ 0 ∧ TraceDominanceSpec (ρ_m i) deg a (g_m i) := by
    intro i hi
    obtain ⟨hiM, hnz⟩ := Finset.mem_filter.mp hi
    exact (hmode_spec i hiM).resolve_left hnz
  choose deg_m a_m ha_m hspec_m using hm_dom
  rcases hser_or with hser0 | ⟨R_s, d_s, c_s, hRs_pos, hcs_nz, hRs_img, hRs_lead⟩
  · by_cases hAct : Act_m.Nonempty
    · obtain ⟨i_star, hi_star, himax⟩ := Act_m.exists_max_image ρ_m hAct
      refine ⟨ρ_m i_star, deg_m i_star hi_star, hρ_pos i_star, ?_⟩
      have herr : Minor (ρ_m i_star) (deg_m i_star hi_star)
          (fun n => (∑ i ∈ M_set.erase i_star, (g_m i n : ℝ)) + ser n) := by
        refine (Minor.sum (hρ_pos i_star) (M_set.erase i_star) _ fun i hi => ?_).add ?_
        · by_cases hzi : ∀ n, g_m i n = 0
          · simpa only [hzi, Rat.cast_zero] using Minor.zero (hρ_pos i_star) _
          · have hiAct : i ∈ Act_m := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hi).2, hzi⟩
            have hne : i ≠ i_star := (Finset.mem_erase.mp hi).1
            have hle := himax i hiAct
            have hlt : ρ_m i < ρ_m i_star :=
              lt_of_le_of_ne hle (fun heq => hne (hρ_inj heq))
            exact trace_dominance_spec_minor (hspec_m i hiAct) (.inl hlt)
        · simpa only [ser, hser0] using Minor.zero (hρ_pos i_star) _
      have hsplit_sum : (fun n => (∑ i ∈ M_set, (g_m i n : ℝ)) + ser n) =
          fun n => (g_m i_star n : ℝ) + ((∑ i ∈ M_set.erase i_star, (g_m i n : ℝ)) + ser n) := by
        funext n
        have hiM : i_star ∈ M_set := (Finset.mem_filter.mp hi_star).1
        rw [← Finset.add_sum_erase M_set (fun i => (g_m i n : ℝ)) hiM, add_assoc]
      rw [hsplit_sum]
      have hstb := trace_dominance_spec_stable (hspec_m i_star hi_star)
      rcases (ha_m i_star hi_star).lt_or_gt with haneg | hapos
      · refine .inr (.inl ?_)
        have hneg_eq : (fun n => -((g_m i_star n : ℝ) +
            ((∑ i ∈ M_set.erase i_star, (g_m i n : ℝ)) + ser n))) =
            fun n => -(g_m i_star n : ℝ) + -((∑ i ∈ M_set.erase i_star, (g_m i n : ℝ)) + ser n) := by
          funext n; ring
        rw [hneg_eq]
        exact (hstb.2.2.1 haneg).add_minor herr.neg
      · exact .inl ((hstb.2.1 hapos).add_minor herr)
    · refine ⟨1, 0, zero_lt_one, .inr (.inr fun n => ?_)⟩
      dsimp only
      have hM0 : ∑ i ∈ M_set, (g_m i n : ℝ) = 0 := by
        refine sum_eq_zero fun i hi => ?_
        have hzi : ∀ t, g_m i t = 0 := by
          by_contra hnz
          exact hAct ⟨i, Finset.mem_filter.mpr ⟨hi, hnz⟩⟩
        simp [hzi n]
      rw [hM0, zero_add]
      exact hser0 n
  · have hRs_ne : ∀ i ∈ M_set, R_s ≠ ρ_m i := by
      intro i hi
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hRs_img
      exact hrate_all_disj x hx i hi
    by_cases hAct : Act_m.Nonempty
    · obtain ⟨i_star, hi_star, himax⟩ := Act_m.exists_max_image ρ_m hAct
      rcases lt_or_gt_of_ne (hRs_ne i_star (Finset.mem_filter.mp hi_star).1) with hlt | hgt
      · refine ⟨ρ_m i_star, deg_m i_star hi_star, hρ_pos i_star, ?_⟩
        have herr : Minor (ρ_m i_star) (deg_m i_star hi_star)
            (fun n => (∑ i ∈ M_set.erase i_star, (g_m i n : ℝ)) + ser n) := by
          refine (Minor.sum (hρ_pos i_star) (M_set.erase i_star) _ fun i hi => ?_).add ?_
          · by_cases hzi : ∀ n, g_m i n = 0
            · simpa only [hzi, Rat.cast_zero] using Minor.zero (hρ_pos i_star) _
            · have hiAct : i ∈ Act_m := Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hi).2, hzi⟩
              have hne : i ≠ i_star := (Finset.mem_erase.mp hi).1
              have hle := himax i hiAct
              have hlti : ρ_m i < ρ_m i_star :=
                lt_of_le_of_ne hle (fun heq => hne (hρ_inj heq))
              exact trace_dominance_spec_minor (hspec_m i hiAct) (.inl hlti)
          · exact leading_minor_of_lt hRs_pos hlt hRs_lead
        have hsplit_sum : (fun n => (∑ i ∈ M_set, (g_m i n : ℝ)) + ser n) =
            fun n => (g_m i_star n : ℝ) + ((∑ i ∈ M_set.erase i_star, (g_m i n : ℝ)) + ser n) := by
          funext n
          have hiM : i_star ∈ M_set := (Finset.mem_filter.mp hi_star).1
          rw [← Finset.add_sum_erase M_set (fun i => (g_m i n : ℝ)) hiM, add_assoc]
        rw [hsplit_sum]
        have hstb := trace_dominance_spec_stable (hspec_m i_star hi_star)
        rcases (ha_m i_star hi_star).lt_or_gt with haneg | hapos
        · refine .inr (.inl ?_)
          have hneg_eq : (fun n => -((g_m i_star n : ℝ) +
              ((∑ i ∈ M_set.erase i_star, (g_m i n : ℝ)) + ser n))) =
              fun n => -(g_m i_star n : ℝ) + -((∑ i ∈ M_set.erase i_star, (g_m i n : ℝ)) + ser n) := by
            funext n; ring
          rw [hneg_eq]
          exact (hstb.2.2.1 haneg).add_minor herr.neg
        · exact .inl ((hstb.2.1 hapos).add_minor herr)
      · refine ⟨R_s, d_s, hRs_pos, ?_⟩
        have herr : Minor R_s d_s (fun n => ∑ i ∈ M_set, (g_m i n : ℝ)) := by
          refine Minor.sum hRs_pos M_set _ fun i hi => ?_
          by_cases hzi : ∀ n, g_m i n = 0
          · simpa only [hzi, Rat.cast_zero] using Minor.zero hRs_pos d_s
          · have hiAct : i ∈ Act_m := Finset.mem_filter.mpr ⟨hi, hzi⟩
            have hlti : ρ_m i < R_s := (himax i hiAct).trans_lt hgt
            exact trace_dominance_spec_minor (hspec_m i hiAct) (.inl hlti)
        have hlead : Leading R_s d_s c_s (fun n => (∑ i ∈ M_set, (g_m i n : ℝ)) + ser n) := by
          rw [show (fun n => (∑ i ∈ M_set, (g_m i n : ℝ)) + ser n) =
              fun n => ser n + ∑ i ∈ M_set, (g_m i n : ℝ) from by funext n; ring]
          exact leading_add_minor hRs_lead herr
        rcases hcs_nz.lt_or_gt with hcneg | hcpos
        · exact .inr (.inl (hlead.neg.positive (neg_pos.mpr hcneg)))
        · exact .inl (hlead.positive hcpos)
    · refine ⟨R_s, d_s, hRs_pos, ?_⟩
      have hM0 : (fun n => (∑ i ∈ M_set, (g_m i n : ℝ)) + ser n) = ser := by
        funext n
        have h0 : ∑ i ∈ M_set, (g_m i n : ℝ) = 0 := by
          refine sum_eq_zero fun i hi => ?_
          have hzi : ∀ t, g_m i t = 0 := by
            by_contra hnz
            exact hAct ⟨i, Finset.mem_filter.mpr ⟨hi, hnz⟩⟩
          simp [hzi n]
        rw [h0, zero_add]
      rw [hM0]
      rcases hcs_nz.lt_or_gt with hcneg | hcpos
      · exact .inr (.inl (hRs_lead.neg.positive (neg_pos.mpr hcneg)))
      · exact .inl (hRs_lead.positive hcpos)

/-! ### Appendix A.2 Certificate Structure and Soundness -/

/-- A rational particular solution of the `zeroFace` equalities, equipped with both
`RegularSigns.Split` and an exponential-polynomial decomposition. -/
structure ParticularFaceSol {d r : ℕ} (P : Rows d r) (zeroFace : Fin r → Bool) where
  traj : ℕ → Covers.Point ℚ d
  face_eq : ∀ n, FaceEqualities P zeroFace (traj n) (traj (n + 1))
  split : ∀ j, RegularSigns.Split (fun n => (traj n j : ℝ))
  exp_poly : ExpPolyData d
  traj_cast : ∀ n j, (traj n j : ℝ) = exp_poly.traj n j

/-- Zero particular solution when `P.rhs = 0` on `zeroFace`. -/
noncomputable def zeroParticularFaceSol {d r : ℕ} (P : Rows d r) (zeroFace : Fin r → Bool)
    (rhsZero : ∀ i, zeroFace i = true → P.rhs i = 0) :
    ParticularFaceSol P zeroFace where
  traj := fun _ _ => 0
  face_eq := fun _ i hi => by simp [rhsZero i hi]
  split := fun _ => by simpa only [Rat.cast_zero] using (Split.zero (K := ℝ))
  exp_poly :=
    { l := 0
      rates := Fin.elim0
      rates_pos := fun a => a.elim0
      coeffs := fun _ a => a.elim0
      degs := fun _ a => a.elim0
      traj := fun _ _ => 0
      traj_eq := fun _ _ => by simp [RegularSigns.series] }
  traj_cast := fun _ _ => by simp

/-- Constant rational particular solution at a fixed point `q₀` satisfying `FaceEqualities`. -/
noncomputable def constParticularFaceSol {d r : ℕ} (P : Rows d r) (zeroFace : Fin r → Bool)
    (q₀ : Covers.Point ℚ d) (hq₀ : FaceEqualities P zeroFace q₀ q₀) :
    ParticularFaceSol P zeroFace where
  traj := fun _ => q₀
  face_eq := fun _ => hq₀
  split := fun j => Split.const (q₀ j : ℝ)
  exp_poly :=
    { l := 1
      rates := fun _ => 1
      rates_pos := fun _ => zero_lt_one
      coeffs := fun j _ _ => (q₀ j : ℝ)
      degs := fun _ _ => 0
      traj := fun _ j => (q₀ j : ℝ)
      traj_eq := fun _ j => by simp [RegularSigns.series, RegularSigns.term] }
  traj_cast := fun _ _ => rfl

/-- Real free component `f` on `zeroFace` annihilating both `R(S)` and `facePencil P zeroFace`. -/
structure FreeComponent {d r : ℕ} (P : Rows d r) (zeroFace : Fin r → Bool)
    (R : Matrix (Fin d) (Fin d) ℚ[X]) where
  traj : ℕ → Covers.Point ℝ d
  split : ∀ j, RegularSigns.Split (fun n => traj n j)
  free_eq : evalPolyMat R traj = 0
  face_hom : evalPolyMat (facePencil P zeroFace) traj = 0

/-- Appendix A.2 Certificate (`field-certificates.tex`, §A.2):
combines an active face `zeroFace`, recurrence projection `(R, Z, δ)`, rational
particular face solution `particular`, ordered `DominantTraceMode`s at strictly
descending positive rates (`(b)`), and a real free component `free` with `R(S) f = 0` (`(a)`). -/
structure AppendixA2Certificate {d r : ℕ} (P : Rows d r) where
  zeroFace : Fin r → Bool
  degBound : ℕ
  R : Matrix (Fin d) (Fin d) ℚ[X]
  Z : Matrix (Fin d) (Fin (Fintype.card (FaceIdx zeroFace))) ℚ[X]
  δ : ℚ[X]
  hproj : Projects (facePencil P zeroFace) R Z δ
  hδ_nz : δ ≠ 0
  hR_deg : ∀ i j, (R i j).natDegree ≤ degBound
  particular : ParticularFaceSol P zeroFace
  numModes : ℕ
  modes : Fin numModes → DominantTraceMode P zeroFace
  modes_descending : StrictAnti (fun i => (modes i).rate)
  free : FreeComponent P zeroFace R
  free_series : numModes = 0 ∨
    ∃ E : ExpPolyData d, E.traj = free.traj ∧
      (∀ a i, E.rates a ≠ (modes i).rate) ∧
      (∀ a i, particular.exp_poly.rates a ≠ (modes i).rate ∨ particular.exp_poly.rates a = 1)
  strict_pos : ∀ i, zeroFace i = false → ∃ N : ℕ, ∀ n ≥ N,
    (P.rhs i : ℝ) <
      (∑ j, (P.A i j : ℝ) *
        ((particular.traj n j : ℝ) + (∑ l, (modes l).u n j : ℝ) + free.traj n j)) +
      ∑ j, (P.B i j : ℝ) *
        ((particular.traj (n + 1) j : ℝ) + (∑ l, (modes l).u (n + 1) j : ℝ) + free.traj (n + 1) j)

private theorem controlled_of_a2_test {d r : ℕ} {P : Rows d r}
    (cert : AppendixA2Certificate P) (T : Covers.Test d) :
    ∃ (R_t : ℝ) (d_t : ℕ), 0 < R_t ∧
      Controlled R_t d_t (fun n => RegularSigns.response T
        (fun t j => ((cert.particular.traj t j + ∑ l, (cert.modes l).u t j : ℚ) : ℝ) +
          cert.free.traj t j) n) := by
  rcases cert.free_series with h0 | ⟨E, hE_traj, hE_disj, hp_disj⟩
  · have hsplit : ∀ j, RegularSigns.Split (fun t =>
        ((cert.particular.traj t j + ∑ l, (cert.modes l).u t j : ℚ) : ℝ) +
          cert.free.traj t j) := by
      intro j
      have hm0 : (fun t => (∑ l : Fin cert.numModes, (cert.modes l).u t j : ℝ)) = 0 := by
        funext t
        have : IsEmpty (Fin cert.numModes) := h0 ▸ Fin.isEmpty
        simp
      have hcast_eq : (fun t => ((cert.particular.traj t j +
            ∑ l, (cert.modes l).u t j : ℚ) : ℝ) + cert.free.traj t j) =
          fun t => (cert.particular.traj t j : ℝ) + cert.free.traj t j := by
        funext t
        have hsum0 : (∑ l : Fin cert.numModes, (cert.modes l).u t j) = 0 := by
          have : IsEmpty (Fin cert.numModes) := h0 ▸ Fin.isEmpty
          exact Finset.sum_eq_zero fun l _ => (IsEmpty.false l).elim
        simp [hsum0]
      rw [hcast_eq]
      exact (cert.particular.split j).add (cert.free.split j)
    obtain ⟨r_t, hr_pos, hctrl⟩ := (RegularSigns.response_split T hsplit).controlled
    exact ⟨r_t, 0, hr_pos, hctrl⟩
  · have heq_resp : ∀ n, RegularSigns.response T
        (fun t j => ((cert.particular.traj t j + ∑ l, (cert.modes l).u t j : ℚ) : ℝ) +
          cert.free.traj t j) n =
        (∑ l : Fin cert.numModes, (testLinearResp (K := ℚ) T (cert.modes l).u n : ℝ)) +
          RegularSigns.response T (fun t j => cert.particular.exp_poly.traj t j + E.traj t j) n := by
      intro n
      have hlin : (fun t j => ((cert.particular.traj t j +
          ∑ l, (cert.modes l).u t j : ℚ) : ℝ) + cert.free.traj t j) =
          fun t j => ((∑ l, (cert.modes l).u t j : ℚ) : ℝ) +
            (cert.particular.exp_poly.traj t j + E.traj t j) := by
        funext t j
        rw [← cert.particular.traj_cast t j, hE_traj]
        push_cast
        ring
      rw [hlin, response_add_split]
      congr 1
      unfold testLinearResp
      push_cast
      simp only [Algebra.algebraMap_self, RingHom.id_apply, mul_sum, sum_add_distrib]
      have h1 : (∑ x : Fin d, ∑ l : Fin cert.numModes, (T.source x : ℝ) * ((cert.modes l).u n x : ℝ)) =
          ∑ l : Fin cert.numModes, ∑ x : Fin d, (T.source x : ℝ) * ((cert.modes l).u n x : ℝ) :=
        Finset.sum_comm
      have h2 : (∑ x : Fin d, ∑ l : Fin cert.numModes,
            (T.target x : ℝ) * ((cert.modes l).u (n + 1) x : ℝ)) =
          ∑ l : Fin cert.numModes, ∑ x : Fin d,
            (T.target x : ℝ) * ((cert.modes l).u (n + 1) x : ℝ) :=
        Finset.sum_comm
      rw [h1, h2, ← sum_add_distrib]
    obtain ⟨coeff_p, deg_p, hresp_p⟩ := evalTest_expPoly_eq_series T cert.particular.exp_poly
    obtain ⟨coeff_E, deg_E, hresp_E⟩ := evalTest_expPoly_eq_series T E
    have hresp_pf : ∀ n, RegularSigns.response T
        (fun t j => cert.particular.exp_poly.traj t j + E.traj t j) n =
        (T.constant : ℝ) +
          (RegularSigns.series univ cert.particular.exp_poly.rates coeff_p deg_p n +
           RegularSigns.series univ E.rates coeff_E deg_E n) := by
      intro n
      have h1 := hresp_p n
      have h2 := hresp_E n
      simp only [RegularSigns.response, mul_add, sum_add_distrib] at h1 h2 ⊢
      linarith only [h1, h2]
    let l_comb := cert.particular.exp_poly.l + E.l
    let ρ_comb : Fin l_comb → ℝ := Fin.append cert.particular.exp_poly.rates E.rates
    let c_comb : Fin l_comb → ℕ → ℝ := Fin.append coeff_p coeff_E
    let D_comb : Fin l_comb → ℕ := Fin.append deg_p deg_E
    have hρ_comb_pos : ∀ a, 0 < ρ_comb a := by
      intro a
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a
      · simpa [ρ_comb] using cert.particular.exp_poly.rates_pos i
      · simpa [ρ_comb] using E.rates_pos i
    have h_comb_disj : ∀ a i, ρ_comb a ≠ (cert.modes i).rate ∨ ρ_comb a = 1 := by
      intro a i
      refine Fin.addCases (fun x => ?_) (fun x => ?_) a
      · simpa [ρ_comb] using hp_disj x i
      · exact .inl (by simpa [ρ_comb] using hE_disj x i)
    have hser_comb : ∀ n,
        RegularSigns.series univ cert.particular.exp_poly.rates coeff_p deg_p n +
          RegularSigns.series univ E.rates coeff_E deg_E n =
        RegularSigns.series univ ρ_comb c_comb D_comb n := by
      intro n
      unfold RegularSigns.series
      rw [Fin.sum_univ_add]
      simp [ρ_comb, c_comb, D_comb]
    have heq2 : (fun n => RegularSigns.response T
        (fun t j => ((cert.particular.traj t j + ∑ l, (cert.modes l).u t j : ℚ) : ℝ) +
          cert.free.traj t j) n) =
        fun n => (∑ l : Fin cert.numModes, (testLinearResp (K := ℚ) T (cert.modes l).u n : ℝ)) +
          ((T.constant : ℝ) + RegularSigns.series univ ρ_comb c_comb D_comb n) := by
      funext n
      rw [heq_resp n, hresp_pf n, hser_comb n]
    rw [heq2]
    exact controlled_of_modes_and_expPoly (fun i => (cert.modes i).rate)
      (fun i => (cert.modes i).rate_pos) cert.modes_descending.injective
      (fun i => testLinearResp (K := ℚ) T (cert.modes i).u)
      (fun i => (cert.modes i).outcome T) (T.constant : ℝ) ρ_comb hρ_comb_pos
      c_comb D_comb h_comb_disj

/-- **Appendix A.2 Certificate Soundness**:
Given `cert : AppendixA2Certificate P` and any finite family of rational affine edge
tests `F : Fin m → Covers.Test d`, produces an infinite rational execution
`x : ℕ → Covers.Point ℚ d` of `Separations.Over ℚ P` preserving `FaceEqualities`
and strict positivity outside `zeroFace`, on which every test stabilizes in sign
(`< 0`, `= 0`, or `> 0`) for all `n ≥ N`. -/
theorem rational_run_and_signs_of_a2_cert {d r m : ℕ} {P : Rows d r}
    (cert : AppendixA2Certificate P) (F : Fin m → Covers.Test d) :
    ∃ x : ℕ → Covers.Point ℚ d,
      (∀ n, Separations.Over ℚ P (x n) (x (n + 1))) ∧
      (∀ n, FaceEqualities P cert.zeroFace (x n) (x (n + 1))) ∧
      (∀ n i, cert.zeroFace i = false →
        (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * x n j) + ∑ j, (P.B i j : ℚ) * x (n + 1) j) ∧
      ∃ N : ℕ,
        (∀ l : Fin m, ∀ n ≥ N, (F l).sign (x n) (x (n + 1)) = (F l).sign (x N) (x (N + 1))) ∧
        (∀ l : Fin m,
          (∀ n ≥ N, evalTest (F l) (x n) (x (n + 1)) < 0) ∨
          (∀ n ≥ N, evalTest (F l) (x n) (x (n + 1)) = 0) ∨
          (∀ n ≥ N, 0 < evalTest (F l) (x n) (x (n + 1)))) := by
  let L := cert.degBound + 1
  let F_mat : Matrix (Fin d) (Fin d) ℚ[X] := 1 - cert.R
  have hFdeg : ∀ i j, (F_mat i j).natDegree < L := by
    intro i j
    have hle : (F_mat i j).natDegree ≤ cert.degBound := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (cert.hR_deg i j))
      rw [Matrix.one_apply]
      split <;> simp
    omega
  let F_op := matToOp (L := L) F_mat
  let u_rec (n : ℕ) (j : Fin d) : ℚ := cert.particular.traj n j + ∑ l, (cert.modes l).u n j
  have hu_rec_face : ∀ n, FaceEqualities P cert.zeroFace (u_rec n) (u_rec (n + 1)) := by
    intro n i hi
    have hp := cert.particular.face_eq n i hi
    have hm : ∀ l : Fin cert.numModes,
        (∑ j, (P.A i j : ℚ) * (cert.modes l).u n j) +
          ∑ j, (P.B i j : ℚ) * (cert.modes l).u (n + 1) j = 0 := fun l =>
      (evalPolyMat_facePencil_eq_zero_iff P cert.zeroFace (cert.modes l).u).mp
        (cert.modes l).hom_face n i hi
    simp only [u_rec, mul_add, sum_add_distrib, mul_sum]
    have hsumA : ∑ l : Fin cert.numModes, ∑ j : Fin d, (P.A i j : ℚ) * (cert.modes l).u n j =
        ∑ j : Fin d, ∑ l : Fin cert.numModes, (P.A i j : ℚ) * (cert.modes l).u n j :=
      Finset.sum_comm
    have hsumB : ∑ l : Fin cert.numModes, ∑ j : Fin d, (P.B i j : ℚ) * (cert.modes l).u (n + 1) j =
        ∑ j : Fin d, ∑ l : Fin cert.numModes, (P.B i j : ℚ) * (cert.modes l).u (n + 1) j :=
      Finset.sum_comm
    have hmodes_sum : (∑ j : Fin d, ∑ l : Fin cert.numModes, (P.A i j : ℚ) * (cert.modes l).u n j) +
        ∑ j : Fin d, ∑ l : Fin cert.numModes, (P.B i j : ℚ) * (cert.modes l).u (n + 1) j = 0 := by
      rw [← hsumA, ← hsumB, ← sum_add_distrib]
      exact sum_eq_zero fun l _ => hm l
    linarith only [hp, hmodes_sum]
  have hom : ∀ (b : ℕ → Covers.Point ℚ d) (n : ℕ) (i : Fin r), cert.zeroFace i = true →
      (∑ j, (P.A i j : ℚ) * applyOp F_op b n j) +
        ∑ j, (P.B i j : ℚ) * applyOp F_op b (n + 1) j = 0 := by
    intro b n i hi
    rw [applyOp_matToOp F_mat hFdeg b]
    refine (evalPolyMat_facePencil_eq_zero_iff P cert.zeroFace (evalPolyMat F_mat b)).mp ?_ n i hi
    rw [← evalPolyMat_mul, cert.hproj.free.1, evalPolyMat_zero]
  have hf_eq : applyOp F_op cert.free.traj = cert.free.traj := by
    rw [applyOp_matToOp F_mat hFdeg cert.free.traj]
    have hsplit : evalPolyMat cert.R cert.free.traj + evalPolyMat F_mat cert.free.traj =
        cert.free.traj := by
      rw [← evalPolyMat_add]
      have hsum : cert.R + F_mat = 1 := by simp [F_mat]
      rw [hsum, evalPolyMat_one]
    rw [cert.free.free_eq, zero_add] at hsplit
    exact hsplit
  let H : {i : Fin r // cert.zeroFace i = false} ⊕ Fin m → Covers.Test d :=
    Sum.elim (fun i => interiorTests P i.val) F
  have resp_eq (idx) (u : ℕ → Covers.Point ℝ d) (n : ℕ) :
      RegularSigns.response (H idx) (fun t j => (u_rec t j : ℝ) + applyOp F_op u t j) n =
        RegularSigns.response (H idx) (RegularSigns.lift u_rec) n +
          RegularSigns.window (composeTest F_op (H idx)) u n :=
    response_add_applyOp F_op (H idx) (RegularSigns.lift u_rec) u n
  choose rate deg pos good_z using fun idx => controlled_of_a2_test cert (H idx)
  have forms (idx) : Controlled (rate idx) (deg idx)
      (fun n => RegularSigns.response (H idx) (RegularSigns.lift u_rec) n +
        RegularSigns.window (composeTest F_op (H idx)) cert.free.traj n) := by
    have e : (fun n => RegularSigns.response (H idx) (RegularSigns.lift u_rec) n +
        RegularSigns.window (composeTest F_op (H idx)) cert.free.traj n) =
        fun n => RegularSigns.response (H idx)
          (fun t j => ((cert.particular.traj t j + ∑ l, (cert.modes l).u t j : ℚ) : ℝ) +
            cert.free.traj t j) n := by
      funext n
      rw [← resp_eq idx cert.free.traj n, hf_eq]
    rw [e]
    exact good_z idx
  obtain ⟨b, hb⟩ := RegularSigns.round_family
    (fun idx => composeTest F_op (H idx))
    (fun idx n => RegularSigns.response (H idx) (RegularSigns.lift u_rec) n)
    rate deg cert.free.traj pos forms
  let y₀ (n : ℕ) : Covers.Point ℚ d := fun j => u_rec n j + applyOp F_op b n j
  have lift_y₀ (n : ℕ) (j : Fin d) :
      RegularSigns.lift y₀ n j = (u_rec n j : ℝ) + applyOp F_op (RegularSigns.lift b) n j := by
    simp [RegularSigns.lift, y₀, applyOp]
  have resp_y₀ (idx) (n : ℕ) :
      RegularSigns.response (H idx) (RegularSigns.lift y₀) n =
        RegularSigns.response (H idx) (RegularSigns.lift u_rec) n +
          RegularSigns.window (composeTest F_op (H idx)) (RegularSigns.lift b) n := by
    rw [← resp_eq idx (RegularSigns.lift b) n]
    refine congrArg (fun g => RegularSigns.response (H idx) g n) ?_
    funext t j
    exact lift_y₀ t j
  have active_pos (i : {i : Fin r // cert.zeroFace i = false}) :
      ∃ N, ∀ n ≥ N, 0 < RegularSigns.response (interiorTests P i.val) y₀ n := by
    obtain ⟨N_sp, hN_sp⟩ := cert.strict_pos i.val i.property
    have margin : Margin (rate (.inl i)) (deg (.inl i))
        (fun n => RegularSigns.response (H (.inl i)) (RegularSigns.lift u_rec) n +
          RegularSigns.window (composeTest F_op (H (.inl i))) cert.free.traj n) := by
      rcases forms (.inl i) with hm | hneg | hz
      · exact hm
      · obtain ⟨M, hM⟩ := hneg.positive (pos (.inl i))
        have hpos_val := hN_sp (max N_sp M) (le_max_left _ _)
        have hresp_pos : 0 < RegularSigns.response (H (.inl i)) (RegularSigns.lift u_rec) (max N_sp M) +
            RegularSigns.window (composeTest F_op (H (.inl i))) cert.free.traj (max N_sp M) := by
          rw [← resp_eq (.inl i) cert.free.traj (max N_sp M), hf_eq]
          simp only [H, Sum.elim_inl, RegularSigns.response, interiorTests,
            sum_add_distrib, Rat.cast_neg, Rat.cast_intCast, u_rec, Rat.cast_add, Rat.cast_sum]
          linarith only [hpos_val]
        have hneg_val := hM (max N_sp M) (le_max_right _ _)
        linarith only [hresp_pos, hneg_val]
      · have hpos_val := hN_sp N_sp le_rfl
        have hresp_pos : 0 < RegularSigns.response (H (.inl i)) (RegularSigns.lift u_rec) N_sp +
            RegularSigns.window (composeTest F_op (H (.inl i))) cert.free.traj N_sp := by
          rw [← resp_eq (.inl i) cert.free.traj N_sp, hf_eq]
          simp only [H, Sum.elim_inl, RegularSigns.response, interiorTests,
            sum_add_distrib, Rat.cast_neg, Rat.cast_intCast, u_rec, Rat.cast_add, Rat.cast_sum]
          linarith only [hpos_val]
        linarith only [hresp_pos, hz N_sp]
    obtain ⟨N, hN⟩ := ((hb (.inl i)).2.1 margin).positive (pos (.inl i))
    refine ⟨N, fun n hn => ?_⟩
    have hreal : 0 < RegularSigns.response (interiorTests P i.val) (RegularSigns.lift y₀) n := by
      rw [show interiorTests P i.val = H (.inl i) from rfl, resp_y₀ (.inl i) n]
      exact hN n hn
    rw [RegularSigns.lift_response] at hreal
    exact Rat.cast_pos.mp hreal
  choose cut ok using active_pos
  let N₀ := ∑ i : {i : Fin r // cert.zeroFace i = false}, cut i
  let y (n : ℕ) : Covers.Point ℚ d := y₀ (n + N₀)
  have y_face (n : ℕ) : FaceEqualities P cert.zeroFace (y n) (y (n + 1)) := by
    intro i hi
    dsimp only [y, y₀]
    rw [show n + 1 + N₀ = n + N₀ + 1 by omega]
    simp only [mul_add, sum_add_distrib]
    have ep := hu_rec_face (n + N₀) i hi
    have eh := hom b (n + N₀) i hi
    linarith only [ep, eh]
  have y_strict (n : ℕ) (i : Fin r) (hi : cert.zeroFace i = false) :
      (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * y n j) + ∑ j, (P.B i j : ℚ) * y (n + 1) j := by
    let idx : {i : Fin r // cert.zeroFace i = false} := ⟨i, hi⟩
    have bd : cut idx ≤ N₀ :=
      single_le_sum (fun j _ => Nat.zero_le (cut j)) (mem_univ idx)
    have hok := ok idx (n + N₀) (bd.trans (Nat.le_add_left _ _))
    dsimp only [y]
    rw [show n + 1 + N₀ = n + N₀ + 1 by omega]
    simp only [RegularSigns.response, interiorTests, sum_add_distrib, Rat.cast_neg,
      Rat.cast_intCast] at hok
    linarith only [hok]
  have y_over (n : ℕ) : Separations.Over ℚ P (y n) (y (n + 1)) := by
    intro i
    cases hi : cert.zeroFace i with
    | true => exact (y_face n i hi).ge
    | false => exact (y_strict n i hi).le
  have hcut := RegularSigns.common_cutoff (x := y) F fun l => by
    have hst : RegularSigns.Stable (RegularSigns.response (F l) (RegularSigns.lift y₀)) := by
      have e : RegularSigns.response (F l) (RegularSigns.lift y₀) =
          fun n => RegularSigns.response (H (.inr l)) (RegularSigns.lift u_rec) n +
            RegularSigns.window (composeTest F_op (H (.inr l))) (RegularSigns.lift b) n := by
        funext n
        exact resp_y₀ (.inr l) n
      rw [e]
      exact (hb (.inr l)).1
    obtain ⟨M, hM⟩ := hst.sign_constant
    have signs (n : ℕ) (hn : M ≤ n) :
        (F l).sign (y₀ n) (y₀ (n + 1)) = (F l).sign (y₀ M) (y₀ (M + 1)) := by
      rw [← RegularSigns.lift_sign, ← RegularSigns.lift_sign (F l) y₀ M]
      exact hM n hn
    refine ⟨M, fun n hn => ?_⟩
    dsimp only [y]
    rw [show n + 1 + N₀ = n + N₀ + 1 by omega, show M + 1 + N₀ = M + N₀ + 1 by omega]
    exact (signs (n + N₀) (by omega)).trans (signs (M + N₀) (by omega)).symm
  obtain ⟨N, hN⟩ := hcut
  refine ⟨y, y_over, y_face, y_strict, N, hN, fun l => ?_⟩
  have hN' := hN l
  cases hsign : (F l).sign (y N) (y (N + 1)) with
  | negative =>
    refine .inl fun n hn => ?_
    have hn_sign := (hN' n hn).trans hsign
    rw [evalTest_rat_eq_response]
    change RegularSigns.sign (RegularSigns.response (F l) y n) = .negative at hn_sign
    unfold RegularSigns.sign at hn_sign
    split_ifs at hn_sign with hlt
    exact hlt
  | zero =>
    refine .inr (.inl fun n hn => ?_)
    have hn_sign := (hN' n hn).trans hsign
    rw [evalTest_rat_eq_response]
    change RegularSigns.sign (RegularSigns.response (F l) y n) = .zero at hn_sign
    unfold RegularSigns.sign at hn_sign
    split_ifs at hn_sign with hlt heq
    exact heq
  | positive =>
    refine .inr (.inr fun n hn => ?_)
    have hn_sign := (hN' n hn).trans hsign
    rw [evalTest_rat_eq_response]
    change RegularSigns.sign (RegularSigns.response (F l) y n) = .positive at hn_sign
    unfold RegularSigns.sign at hn_sign
    split_ifs at hn_sign with hlt heq
    exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)

/-! ### Common-Grid Certificate Soundness (`common_grid_of_a2_cert`) -/

/-- Any `Margin R d f` with `1 ≤ R` yields a uniform positive lower bound `δ > 0` on a tail. -/
theorem uniform_margin_of_rates_ge_one {R : ℝ} {d : ℕ} {f : ℕ → ℝ}
    (hm : RegularSigns.Margin R d f) (hR : 1 ≤ R) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N, ∀ n ≥ N, δ ≤ f n :=
  hm.uniform hR

/-- **Common-Grid Certificate Soundness**:
When the rational recurrence part `u_rec` lies on a fixed rational grid `q₁⁻¹ ℤ^d`
and all strict rows (`zeroFace i = false`) on `u_rec + F_mat(S) f` have a uniform
positive lower margin `δ > 0` on a tail (as follows from `rates ≥ 1`), rounding `f`
on a fine rational grid `q₂⁻¹ ℤ^d` and applying `F_mat(S) = (1 - R)(S)` yields a
joint common denominator `q ≥ 1` and an infinite grid execution
`∀ n, Grid.OnGrid P q (z n) (z (n + 1))`. -/
theorem common_grid_of_a2_cert {d r D : ℕ} (P : Rows d r) (zeroFace : Fin r → Bool)
    {R : Matrix (Fin d) (Fin d) ℚ[X]}
    {Z : Matrix (Fin d) (Fin (Fintype.card (FaceIdx zeroFace))) ℚ[X]} {δ_poly : ℚ[X]}
    (hproj : Projects (facePencil P zeroFace) R Z δ_poly)
    (hdeg : ∀ i j, (R i j).natDegree ≤ D)
    (u_rec : ℕ → Covers.Point ℚ d)
    (hu_face : ∀ n, FaceEqualities P zeroFace (u_rec n) (u_rec (n + 1)))
    (q₁ : ℕ) (hq₁ : 0 < q₁) (z_rec : ℕ → Vec d)
    (hu_grid : ∀ n j, u_rec n j = (z_rec n j : ℚ) / q₁)
    (f : ℕ → Covers.Point ℝ d)
    (δ : ℝ) (hδ : 0 < δ) (N₀ : ℕ)
    (hmargin : ∀ n ≥ N₀, ∀ i, zeroFace i = false →
      (P.rhs i : ℝ) + δ ≤
        (∑ j, (P.A i j : ℝ) *
          ((u_rec n j : ℝ) + evalPolyMat (1 - R) f n j)) +
        ∑ j, (P.B i j : ℝ) *
          ((u_rec (n + 1) j : ℝ) + evalPolyMat (1 - R) f (n + 1) j)) :
    ∃ (q : ℕ) (z : ℕ → Vec d), 0 < q ∧
      (∀ n, Grid.OnGrid P q (z n) (z (n + 1))) ∧
      Nontermination (Separations.Over ℚ P) := by
  let L := D + 1
  let F_mat : Matrix (Fin d) (Fin d) ℚ[X] := 1 - R
  have hFdeg : ∀ i j, (F_mat i j).natDegree < L := by
    intro i j
    have hle : (F_mat i j).natDegree ≤ D := by
      refine (natDegree_sub_le _ _).trans (max_le ?_ (hdeg i j))
      rw [Matrix.one_apply]
      split <;> simp
    omega
  let F_op := matToOp (L := L) F_mat
  have hf_eval : ∀ u : ℕ → Covers.Point ℝ d, applyOp F_op u = evalPolyMat F_mat u :=
    fun u => applyOp_matToOp F_mat hFdeg u
  let M_tot : ℝ := ∑ i : Fin r, RegularSigns.mass (composeTest F_op (interiorTests P i))
  have hM_nn : 0 ≤ M_tot := sum_nonneg fun i _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨q₂_raw, hq₂_raw⟩ := exists_nat_gt (M_tot / δ)
  let q₂ := max 1 q₂_raw
  have hq₂ : 0 < q₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hq₂_real : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂
  have hq₂_gt : M_tot / δ < (q₂ : ℝ) :=
    hq₂_raw.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  have hM_lt : M_tot / (q₂ : ℝ) < δ := (div_lt_iff₀ hq₂_real).mpr
    (by
      have h1 := (div_lt_iff₀ hδ).mp hq₂_gt
      linarith only [h1])
  let z_b : ℕ → Vec d := fun n j => ⌊(q₂ : ℝ) * f n j⌋
  let b : ℕ → Covers.Point ℚ d := fun n j => (z_b n j : ℚ) / q₂
  have hb_err : ∀ n j, |RegularSigns.lift b n j - f n j| ≤ 1 / (q₂ : ℝ) := by
    intro n j
    have hlo : (z_b n j : ℝ) ≤ (q₂ : ℝ) * f n j := Int.floor_le _
    have hhi : (q₂ : ℝ) * f n j < (z_b n j : ℝ) + 1 := Int.lt_floor_add_one _
    have hcast_b : RegularSigns.lift b n j = (z_b n j : ℝ) / (q₂ : ℝ) := by
      simp [RegularSigns.lift, b]
    rw [hcast_b, abs_le]
    constructor
    have h1 : -1 < (z_b n j : ℝ) - (q₂ : ℝ) * f n j := by linarith only [hhi]
    have h2 : (-1 : ℝ) / (q₂ : ℝ) < ((z_b n j : ℝ) - (q₂ : ℝ) * f n j) / (q₂ : ℝ) :=
      (div_lt_div_iff_of_pos_right hq₂_real).mpr h1
    have h_eq : (z_b n j : ℝ) / (q₂ : ℝ) - f n j =
        ((z_b n j : ℝ) - (q₂ : ℝ) * f n j) / (q₂ : ℝ) := by field_simp
    have hneg : (-1 : ℝ) / (q₂ : ℝ) = -(1 / (q₂ : ℝ)) := neg_div _ _
    linarith only [h2, h_eq, hneg]
    · have h1 : (z_b n j : ℝ) - (q₂ : ℝ) * f n j ≤ 0 := by linarith only [hlo]
      have h2 : ((z_b n j : ℝ) - (q₂ : ℝ) * f n j) / (q₂ : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg h1 hq₂_real.le
      have h3 : 0 ≤ 1 / (q₂ : ℝ) := by positivity
      have h_eq : (z_b n j : ℝ) / (q₂ : ℝ) - f n j =
          ((z_b n j : ℝ) - (q₂ : ℝ) * f n j) / (q₂ : ℝ) := by field_simp
      linarith only [h2, h3, h_eq]
  let y (n : ℕ) : Covers.Point ℚ d := fun j => u_rec n j + applyOp F_op b n j
  have hy_face : ∀ n, FaceEqualities P zeroFace (y n) (y (n + 1)) := by
    intro n i hi
    have hom_b : (∑ j, (P.A i j : ℚ) * applyOp F_op b n j) +
        ∑ j, (P.B i j : ℚ) * applyOp F_op b (n + 1) j = 0 := by
      rw [applyOp_matToOp F_mat hFdeg b]
      refine (evalPolyMat_facePencil_eq_zero_iff P zeroFace (evalPolyMat F_mat b)).mp ?_ n i hi
      rw [← evalPolyMat_mul, hproj.free.1, evalPolyMat_zero]
    simp only [y, mul_add, sum_add_distrib]
    linarith only [hu_face n i hi, hom_b]
  have hy_strict : ∀ n ≥ N₀, ∀ i, zeroFace i = false →
      (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * y n j) + ∑ j, (P.B i j : ℚ) * y (n + 1) j := by
    intro n hn i hi
    apply (Rat.cast_lt (K := ℝ)).mp
    have herr_win :
        |RegularSigns.response (interiorTests P i) (RegularSigns.lift y) n -
          RegularSigns.response (interiorTests P i)
            (fun t j => (u_rec t j : ℝ) + applyOp F_op f t j) n| ≤
          RegularSigns.mass (composeTest F_op (interiorTests P i)) * (1 / (q₂ : ℝ)) := by
      have h1 : RegularSigns.response (interiorTests P i) (RegularSigns.lift y) n =
          RegularSigns.response (interiorTests P i) (RegularSigns.lift u_rec) n +
            RegularSigns.window (composeTest F_op (interiorTests P i)) (RegularSigns.lift b) n := by
        rw [← response_add_applyOp F_op (interiorTests P i) (RegularSigns.lift u_rec)
          (RegularSigns.lift b) n]
        refine congrArg (fun g => RegularSigns.response (interiorTests P i) g n) ?_
        funext t j
        simp [RegularSigns.lift, y, applyOp]
      have h2 := response_add_applyOp F_op (interiorTests P i) (RegularSigns.lift u_rec) f n
      simp only [RegularSigns.lift] at h2
      rw [h1, h2]
      have hsub : (RegularSigns.response (interiorTests P i) (RegularSigns.lift u_rec) n +
          RegularSigns.window (composeTest F_op (interiorTests P i)) (RegularSigns.lift b) n) -
          (RegularSigns.response (interiorTests P i) (RegularSigns.lift u_rec) n +
          RegularSigns.window (composeTest F_op (interiorTests P i)) f n) =
          RegularSigns.window (composeTest F_op (interiorTests P i))
            (fun t j => RegularSigns.lift b t j - f t j) n := by
        dsimp only [RegularSigns.window]
        simp only [mul_sub, sum_sub_distrib]
        ring
      rw [hsub]
      exact RegularSigns.window_abs _ _ _ _ fun t _ j => hb_err t j
    have hmass_le : RegularSigns.mass (composeTest F_op (interiorTests P i)) ≤ M_tot :=
      single_le_sum (f := fun l : Fin r => RegularSigns.mass (composeTest F_op (interiorTests P l)))
        (fun l _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
        (mem_univ i)
    have herr_lt :
        |RegularSigns.response (interiorTests P i) (RegularSigns.lift y) n -
          RegularSigns.response (interiorTests P i)
            (fun t j => (u_rec t j : ℝ) + applyOp F_op f t j) n| < δ := by
      refine herr_win.trans_lt ?_
      have hmul : RegularSigns.mass (composeTest F_op (interiorTests P i)) * (1 / (q₂ : ℝ)) ≤
          M_tot / (q₂ : ℝ) :=
        (mul_le_mul_of_nonneg_right hmass_le (by positivity)).trans_eq (mul_one_div M_tot _)
      exact hmul.trans_lt hM_lt
    have hm := hmargin n hn i hi
    have hf_f := hf_eval f
    have hresp_f : δ ≤ RegularSigns.response (interiorTests P i)
        (fun t j => (u_rec t j : ℝ) + applyOp F_op f t j) n := by
      simp only [RegularSigns.response, interiorTests, sum_add_distrib, Rat.cast_neg,
        Rat.cast_intCast, hf_f]
      linarith only [hm]
    have hresp_y : 0 < RegularSigns.response (interiorTests P i) (RegularSigns.lift y) n := by
      linarith only [(abs_lt.mp herr_lt).1, hresp_f]
    simp only [RegularSigns.response, RegularSigns.lift, interiorTests, sum_add_distrib,
      Rat.cast_neg, Rat.cast_intCast] at hresp_y
    push_cast
    linarith only [hresp_y]
  have hy_over : ∀ n ≥ N₀, Separations.Over ℚ P (y n) (y (n + 1)) := by
    intro n hn i
    cases hi : zeroFace i with
    | true => exact (hy_face n i hi).ge
    | false => exact (hy_strict n hn i hi).le
  let D_op : ℕ := ∏ l : Fin L, ∏ j : Fin d, ∏ k : Fin d, (F_op l j k).den
  have hD_op_pos : 0 < D_op :=
    Finset.prod_pos fun l _ => Finset.prod_pos fun j _ => Finset.prod_pos fun k _ => (F_op l j k).den_pos
  let q : ℕ := q₁ * q₂ * D_op
  have hq_pos : 0 < q := mul_pos (mul_pos hq₁ hq₂) hD_op_pos
  have hF_dvd : ∀ (l : Fin L) (j k : Fin d), (F_op l j k).den ∣ D_op := by
    intro l j k
    have h1 : (F_op l j k).den ∣ ∏ k' : Fin d, (F_op l j k').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    have h2 : (∏ k' : Fin d, (F_op l j k').den) ∣ ∏ j' : Fin d, ∏ k' : Fin d, (F_op l j' k').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have h3 : (∏ j' : Fin d, ∏ k' : Fin d, (F_op l j' k').den) ∣ D_op :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
    exact h1.trans (h2.trans h3)
  let z_full (n : ℕ) (j : Fin d) : ℤ :=
    z_rec n j * (q₂ : ℤ) * (D_op : ℤ) +
      ∑ l : Fin L, ∑ k : Fin d,
        ((F_op l j k).num * ((D_op / (F_op l j k).den : ℕ) : ℤ) * z_b (n + l.val) k) * (q₁ : ℤ)
  have hz_full_eq : ∀ n j, y n j = (z_full n j : ℚ) / (q : ℚ) := by
    intro n j
    have hq₁_ne : (q₁ : ℚ) ≠ 0 := (Nat.cast_pos.mpr hq₁).ne'
    have hq₂_ne : (q₂ : ℚ) ≠ 0 := (Nat.cast_pos.mpr hq₂).ne'
    have hD_ne : (D_op : ℚ) ≠ 0 := (Nat.cast_pos.mpr hD_op_pos).ne'
    have hterm : ∀ l : Fin L, ∀ k : Fin d,
        F_op l j k * b (n + l.val) k =
          (((F_op l j k).num * ((D_op / (F_op l j k).den : ℕ) : ℤ) *
            z_b (n + l.val) k * (q₁ : ℤ) : ℤ) : ℚ) / (q : ℚ) := by
      intro l k
      have hdvd := hF_dvd l j k
      have hden_ne : ((F_op l j k).den : ℚ) ≠ 0 := (Nat.cast_pos.mpr (F_op l j k).den_pos).ne'
      have hD_eq : ((D_op / (F_op l j k).den : ℕ) : ℚ) * ((F_op l j k).den : ℚ) = (D_op : ℚ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      have hdiv_pos : 0 < D_op / (F_op l j k).den :=
        Nat.div_pos (Nat.le_of_dvd hD_op_pos hdvd) (F_op l j k).den_pos
      have hdiv_ne : ((D_op / (F_op l j k).den : ℕ) : ℚ) ≠ 0 :=
        (Nat.cast_pos.mpr hdiv_pos).ne'
      have hq_rat : F_op l j k = ((F_op l j k).num : ℚ) / ((F_op l j k).den : ℚ) :=
        (Rat.num_div_den _).symm
      dsimp only [b]
      conv_lhs => rw [hq_rat]
      rw [show (((F_op l j k).num * ((D_op / (F_op l j k).den : ℕ) : ℤ) *
          z_b (n + l.val) k * (q₁ : ℤ) : ℤ) : ℚ) =
        ((F_op l j k).num : ℚ) * ((D_op / (F_op l j k).den : ℕ) : ℚ) *
          (z_b (n + l.val) k : ℚ) * (q₁ : ℚ) by push_cast; rfl]
      rw [show (q : ℚ) = (q₁ : ℚ) * (q₂ : ℚ) * (D_op : ℚ) by simp [q]]
      rw [← hD_eq]
      field_simp [hq₁_ne, hq₂_ne, hden_ne, hdiv_ne]
    dsimp only [y, applyOp, z_full]
    rw [hu_grid n j]
    simp_rw [Rat.cast_id, hterm]
    rw [show ((z_rec n j * (q₂ : ℤ) * (D_op : ℤ) +
        ∑ l : Fin L, ∑ k : Fin d,
          (F_op l j k).num * ((D_op / (F_op l j k).den : ℕ) : ℤ) *
            z_b (n + l.val) k * (q₁ : ℤ) : ℤ) : ℚ) =
      (z_rec n j : ℚ) * (q₂ : ℚ) * (D_op : ℚ) +
        ∑ l : Fin L, ∑ k : Fin d,
          (((F_op l j k).num * ((D_op / (F_op l j k).den : ℕ) : ℤ) *
            z_b (n + l.val) k * (q₁ : ℤ) : ℤ) : ℚ) by push_cast; rfl]
    simp only [div_eq_mul_inv, ← sum_mul]
    rw [show (q : ℚ) = (q₁ : ℚ) * (q₂ : ℚ) * (D_op : ℚ) by simp [q]]
    field_simp [hq₁_ne, hq₂_ne, hD_ne]
  let z (n : ℕ) : Vec d := z_full (n + N₀)
  refine ⟨q, z, hq_pos, fun n => ?_, ?_⟩
  · refine (Grid.grid_iff P hq_pos (z n) (z (n + 1))).mpr ?_
    have h1 : ∀ j, (z n j : ℚ) / q = y (n + N₀) j := fun j => (hz_full_eq (n + N₀) j).symm
    have h2 : ∀ j, (z (n + 1) j : ℚ) / q = y (n + N₀ + 1) j := fun j => by
      dsimp only [z]
      rw [show n + 1 + N₀ = n + N₀ + 1 by omega]
      exact (hz_full_eq (n + N₀ + 1) j).symm
    simp only [h1, h2]
    exact hy_over (n + N₀) (Nat.le_add_left _ _)
  · refine ⟨_, fun n => y (n + N₀), rfl, fun n => ?_⟩
    dsimp only
    rw [show n + 1 + N₀ = n + N₀ + 1 by omega]
    exact hy_over (n + N₀) (Nat.le_add_left _ _)

end DominantTraceModes

/-! ## 3. Rational Corollary 14, `Over ℚ ↔ Over ℝ` Bridges, and Unconditional Classes -/

section RationalCorollary14

variable {d r m k : ℕ}

/-- Completeness of Appendix A.2 certificates over `ℚ`: every infinite rational
execution of `P` admits an `AppendixA2Certificate P`. -/
def RatCertComplete (P : Rows d r) : Prop :=
  Nontermination (Separations.Over ℚ P) → Nonempty (AppendixA2Certificate P)

/-- Completeness of Appendix A.2 certificates over `ℝ`: every infinite real
execution of `P` admits an `AppendixA2Certificate P`. -/
def RealCertComplete (P : Rows d r) : Prop :=
  Nontermination (Separations.Over ℝ P) → Nonempty (AppendixA2Certificate P)

/-- Soundness direction: any `AppendixA2Certificate P` witnesses `Nontermination (Over ℚ P)`. -/
theorem rational_nontermination_of_a2_cert {P : Rows d r}
    (cert : AppendixA2Certificate P) :
    Nontermination (Separations.Over ℚ P) := by
  obtain ⟨x, hx, _⟩ := rational_run_and_signs_of_a2_cert cert (Fin.elim0 : Fin 0 → Covers.Test d)
  exact ⟨x 0, x, rfl, hx⟩

/-- Under `RealCertComplete P`, real and rational nontermination coincide (`Over ℝ P ↔ Over ℚ P`). -/
theorem real_iff_rat_of_realCertComplete {P : Rows d r}
    (hcomp : RealCertComplete P) :
    Nontermination (Separations.Over ℝ P) ↔ Nontermination (Separations.Over ℚ P) := by
  constructor
  · intro nt
    obtain ⟨cert⟩ := hcomp nt
    exact rational_nontermination_of_a2_cert cert
  · rintro ⟨_, x, _, hx⟩
    refine ⟨_, RegularSigns.lift x, rfl, fun n i => ?_⟩
    have h := (Rat.cast_le (K := ℝ)).mpr (hx n i)
    simpa only [RegularSigns.lift, Rat.cast_intCast, Rat.cast_add, Rat.cast_sum,
      Rat.cast_mul] using h

/-- Under `RatCertComplete P`, `Nontermination (Over ℚ P)` is equivalent to
the existence of an `AppendixA2Certificate P`. -/
theorem rat_nontermination_iff_a2_cert {P : Rows d r} (hcomp : RatCertComplete P) :
    Nontermination (Separations.Over ℚ P) ↔ Nonempty (AppendixA2Certificate P) :=
  ⟨hcomp, fun ⟨cert⟩ => rational_nontermination_of_a2_cert cert⟩

/-- Under `RatCertComplete P`, `Separations.Over ℚ P` satisfies `Covers.Stabilizes`
for every finite family of rational affine tests `F`. -/
theorem rational_stabilizes_of_ratCertComplete (P : Rows d r)
    (hcomp : RatCertComplete P) (F : Fin m → Covers.Test d) :
    Covers.Stabilizes (Separations.Over ℚ P) F := by
  intro nt
  obtain ⟨cert⟩ := hcomp nt
  obtain ⟨x, hx, _, _, N, hN, _⟩ := rational_run_and_signs_of_a2_cert cert F
  exact ⟨x, hx, fun l => ⟨N, hN l⟩⟩

/-- **Rational Corollary 14**: Under `RatCertComplete P`, any finite cover of
`Separations.Over ℚ P` by rational-terminating Boolean-test polyhedra implies
termination `¬ Nontermination (Separations.Over ℚ P)`. -/
theorem rational_terminating_cover_of_ratCertComplete (P : Rows d r)
    (hcomp : RatCertComplete P)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y : Covers.Point ℚ d, Separations.Over ℚ P x y →
      ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℚ) F (U a))) :
    ¬ Nontermination (Separations.Over ℚ P) :=
  Covers.terminating_cover _ F U
    (rational_stabilizes_of_ratCertComplete P hcomp F) cover terminates

/-! ### Unconditional `RatCertComplete` Classes: Interior, Strict, Pure-Free, Bounded -/

/-- Helper constructing an `AppendixA2Certificate P` from any regular real trajectory
on `zeroFace` when `order (facePencil P zeroFace) = 0` and `P.rhs = 0` on `zeroFace`. -/
private theorem a2CertOfPureFreeRun (P : Rows d r) (zeroFace : Fin r → Bool)
    (hord : order (facePencil P zeroFace) = 0)
    (rhsZero : ∀ i, zeroFace i = true → P.rhs i = 0)
    (z : ℕ → Covers.Point ℝ d)
    (faceEq : ∀ n, FaceEqualities P zeroFace (z n) (z (n + 1)))
    (strict_pos : ∀ n i, zeroFace i = false →
      (P.rhs i : ℝ) < (∑ j, (P.A i j : ℝ) * z n j) + ∑ j, (P.B i j : ℝ) * z (n + 1) j)
    (reg : ∀ j, RegularSigns.Split (fun n => z n j)) :
    Nonempty (AppendixA2Certificate P) := by
  obtain ⟨R, Z, δ, hproj, hδ, hRdeg, _⟩ := face_operator_decomposition P zeroFace
  have hR0 : R = 0 := (face_proj_zero_of_order_zero P zeroFace hord hδ hproj).1
  refine ⟨{
    zeroFace := zeroFace
    degBound := Fintype.card (FaceIdx zeroFace) + 1
    R := R
    Z := Z
    δ := δ
    hproj := hproj
    hδ_nz := hδ
    hR_deg := hRdeg
    particular := zeroParticularFaceSol P zeroFace rhsZero
    numModes := 0
    modes := Fin.elim0
    modes_descending := fun {i} => i.elim0
    free :=
      { traj := z
        split := reg
        free_eq := by rw [hR0, evalPolyMat_zero]
        face_hom := (evalPolyMat_facePencil_eq_zero_iff P zeroFace z).mpr fun n i hi => by
          have hz := faceEq n i hi
          rw [rhsZero i hi, Int.cast_zero] at hz
          exact hz }
    free_series := .inl rfl
    strict_pos := fun i hi => ⟨0, fun n _ => by
      simpa only [zeroParticularFaceSol, Rat.cast_zero, zero_add, Fin.sum_univ_zero] using
        strict_pos n i hi⟩ }⟩

/-- Every real (or rational) interior infinite run produces an `AppendixA2Certificate P`
on the empty active face `zeroFace := fun _ => false`. -/
theorem interior_a2_cert_of_nt_real (P : Rows d r)
    (nt : Nontermination (InteriorEdge (K := ℝ) P)) :
    Nonempty (AppendixA2Certificate P) := by
  have hmixed : Nontermination (OrbitCover.realMixed P (fun _ => true)) := by
    rwa [← interiorEdge_real_eq_realMixed]
  obtain ⟨z, hrun, hreg⟩ := RegularSigns.real_mixed_run hmixed
  let zeroFace : Fin r → Bool := fun _ => false
  have hord : order (facePencil P zeroFace) = 0 := by
    unfold order
    have hemp : IsEmpty (FaceIdx zeroFace) := ⟨fun ⟨_, h⟩ => by simp [zeroFace] at h⟩
    have hcard : Fintype.card (FaceIdx zeroFace) = 0 := Fintype.card_eq_zero
    have hle : ((facePencil P zeroFace).map toField).rank ≤ Fintype.card (FaceIdx zeroFace) := by
      simpa using ((facePencil P zeroFace).map toField).rank_le_card_height
    exact Nat.le_zero.mp (hle.trans_eq hcard)
  have rhsZero : ∀ i, zeroFace i = true → P.rhs i = 0 := fun i h => by simp [zeroFace] at h
  have faceEq : ∀ n, FaceEqualities P zeroFace (z n) (z (n + 1)) := fun _ i h => by
    simp [zeroFace] at h
  have strict_pos : ∀ n i, zeroFace i = false →
      (P.rhs i : ℝ) < (∑ j, (P.A i j : ℝ) * z n j) + ∑ j, (P.B i j : ℝ) * z (n + 1) j :=
    fun n i _ => (hrun n).2 ⟨i, rfl⟩
  exact a2CertOfPureFreeRun P zeroFace hord rhsZero z faceEq strict_pos hreg

theorem interior_a2_cert_of_nt_rat (P : Rows d r)
    (nt : Nontermination (InteriorEdge (K := ℚ) P)) :
    Nonempty (AppendixA2Certificate P) :=
  interior_a2_cert_of_nt_real P ((interior_real_iff_rational P).mpr nt)

/-- Unconditional `RatCertComplete` for strict systems (where every rational edge
is an `InteriorEdge`). -/
theorem strict_ratCertComplete (P : Rows d r)
    (hstrict : ∀ x y : Covers.Point ℚ d, Separations.Over ℚ P x y → InteriorEdge P x y) :
    RatCertComplete P := by
  rintro ⟨x₀, x, rfl, hx⟩
  exact interior_a2_cert_of_nt_rat P ⟨x 0, x, rfl, fun n => hstrict _ _ (hx n)⟩

/-- Unconditional `RealCertComplete` and `RatCertComplete` for pure-free systems
(every active face has pencil order `0` and homogeneous rhs `0`). -/
theorem pure_free_realCertComplete (P : Rows d r)
    (hpure : ∀ zeroFace : Fin r → Bool,
      order (facePencil P zeroFace) = 0 ∧ ∀ i, zeroFace i = true → P.rhs i = 0) :
    RealCertComplete P := by
  intro nt
  obtain ⟨zeroFace, z, _, faceEq, strict_pos, reg⟩ := real_face_regular_run P nt
  exact a2CertOfPureFreeRun P zeroFace (hpure zeroFace).1 (hpure zeroFace).2
    z faceEq strict_pos reg

theorem pure_free_ratCertComplete (P : Rows d r)
    (hpure : ∀ zeroFace : Fin r → Bool,
      order (facePencil P zeroFace) = 0 ∧ ∀ i, zeroFace i = true → P.rhs i = 0) :
    RatCertComplete P := by
  rintro ⟨_, x, _, hx⟩
  refine pure_free_realCertComplete P hpure ⟨_, RegularSigns.lift x, rfl, fun n i => ?_⟩
  have h := (Rat.cast_le (K := ℝ)).mpr (hx n i)
  simpa only [RegularSigns.lift, Rat.cast_intCast, Rat.cast_add, Rat.cast_sum,
    Rat.cast_mul] using h

private theorem a2CertOfFixedWord (P : Rows d r) {b : ℕ} (w : FixedCert.Word d b)
    (hw : FixedCert.verify P (fun _ => false) w = true) :
    Nonempty (AppendixA2Certificate P) := by
  have hacc := (FixedCert.accept_iff P (fun _ => false) _ _).mp hw
  let q₀ : Covers.Point ℚ d := fun j => (FixedCert.num w j : ℚ) / FixedCert.den w
  have hstep_rat : Separations.Over ℚ P q₀ q₀ :=
    ((FixedCert.grid_iff P (fun _ => false) hacc.1 _ _).mp hacc.2).1
  let zeroFace : Fin r → Bool := fun i =>
    decide ((∑ j, (P.A i j : ℚ) * q₀ j) + ∑ j, (P.B i j : ℚ) * q₀ j = (P.rhs i : ℚ))
  have hq₀_face : FaceEqualities P zeroFace q₀ q₀ := fun i hi => of_decide_eq_true hi
  have hq₀_strict : ∀ i, zeroFace i = false →
      (P.rhs i : ℝ) < (∑ j, (P.A i j : ℝ) * (q₀ j : ℝ)) +
        ∑ j, (P.B i j : ℝ) * (q₀ j : ℝ) := by
    intro i hi
    have hne : (∑ j, (P.A i j : ℚ) * q₀ j) + ∑ j, (P.B i j : ℚ) * q₀ j ≠ (P.rhs i : ℚ) := by
      intro heq
      have ht : zeroFace i = true := decide_eq_true heq
      rw [ht] at hi
      exact absurd hi (by decide)
    have hlt : (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * q₀ j) + ∑ j, (P.B i j : ℚ) * q₀ j :=
      lt_of_le_of_ne (hstep_rat i) hne.symm
    have hr := (Rat.cast_lt (K := ℝ)).mpr hlt
    simpa only [Rat.cast_intCast, Rat.cast_add, Rat.cast_sum, Rat.cast_mul] using hr
  obtain ⟨R, Z, δ, hproj, hδ, hRdeg, _⟩ := face_operator_decomposition P zeroFace
  refine ⟨{
    zeroFace := zeroFace
    degBound := Fintype.card (FaceIdx zeroFace) + 1
    R := R
    Z := Z
    δ := δ
    hproj := hproj
    hδ_nz := hδ
    hR_deg := hRdeg
    particular := constParticularFaceSol P zeroFace q₀ hq₀_face
    numModes := 0
    modes := Fin.elim0
    modes_descending := fun {i} => i.elim0
    free :=
      { traj := fun _ _ => 0
        split := fun _ => by simpa only [Rat.cast_zero] using (Split.zero (K := ℝ))
        free_eq := evalPolyMat_fun_zero R
        face_hom := evalPolyMat_fun_zero (facePencil P zeroFace) }
    free_series := .inl rfl
    strict_pos := fun i hi => ⟨0, fun n _ => by
      simpa only [constParticularFaceSol, Fin.sum_univ_zero, add_zero] using
        hq₀_strict i hi⟩ }⟩

/-- Unconditional `RatCertComplete` and `RealCertComplete` for bounded systems
(`Isolation.Bounded ℚ P` / `Isolation.Bounded ℝ P`) via `FixedCert.bounded_fields`. -/
theorem bounded_realCertComplete (P : Rows d r) (hb : Isolation.Bounded ℝ P) :
    RealCertComplete P := by
  intro nt
  obtain ⟨b, size⟩ := exists_box_height P
  obtain ⟨w, hw⟩ := (FixedCert.bounded_fields P size hb).mp nt
  exact a2CertOfFixedWord P w hw

theorem bounded_ratCertComplete (P : Rows d r) (hb : Isolation.Bounded ℚ P) :
    RatCertComplete P := by
  intro nt
  obtain ⟨b, size⟩ := exists_box_height P
  obtain ⟨w, hw⟩ := (FixedCert.bounded_fields P size hb).mp nt
  exact a2CertOfFixedWord P w hw

end RationalCorollary14

/-! ## 4. Serialized Languages & `NPComplete` / `CoNPComplete` for Theorem 13 & Theorem 1(ii) -/

section Theorem13Complexity

/-- Raw serialized language of rational nontermination (`Over ℚ P`) on `encodePackedRows`. -/
def fieldNontermRatLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧ Nontermination (Separations.Over ℚ P)

/-- Raw serialized language of real nontermination (`Over ℝ P`) on `encodePackedRows`. -/
def fieldNontermRealLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧ Nontermination (Separations.Over ℝ P)

/-- Raw serialized language of common-grid nontermination on `encodePackedRows`. -/
def fieldNontermGridLang : Lang :=
  fun w => ∃ (n r : ℕ) (P : Rows n r),
    decodePackedRows w = some ⟨n, r, P⟩ ∧
    ∃ q : ℕ, 0 < q ∧ Nontermination (Grid.OnGrid P q)

/-- Raw serialized language of rational termination (`co fieldNontermRatLang`) on `encodePackedRows`. -/
def fieldTermRatLang : Lang :=
  co fieldNontermRatLang

/-- Raw serialized language of real termination (`co fieldNontermRealLang`) on `encodePackedRows`. -/
def fieldTermRealLang : Lang :=
  co fieldNontermRealLang

private theorem packedRows_exists_loop_iff' (w : Word) (Q : SLC.Separations.Loop → Prop) :
    (∃ (n r : ℕ) (P : Rows n r), decodePackedRows w = some ⟨n, r, P⟩ ∧ Q ⟨n, r, P⟩) ↔
    (∃ L : SLC.Separations.Loop, w = encLoopPacked L ∧ Q L) := by
  constructor
  · rintro ⟨n, r, P, hw, hQ⟩
    exact ⟨⟨n, r, P⟩, (decodePackedRows_eq_some_iff w ⟨n, r, P⟩).mp hw, hQ⟩
  · rintro ⟨L, rfl, hQ⟩
    exact ⟨L.dim, L.rows, L.data, decodePackedRows_encodePackedRows L.dim L.rows L.data, hQ⟩

theorem fieldNontermRatLang_eq_loop :
    fieldNontermRatLang = LoopNT_Rat encLoopPacked := by
  funext w
  exact propext (packedRows_exists_loop_iff' w (fun L => Nontermination (Separations.Over ℚ L.data)))

theorem fieldNontermRealLang_eq_loop :
    fieldNontermRealLang = LoopNT_Real encLoopPacked := by
  funext w
  exact propext (packedRows_exists_loop_iff' w (fun L => Nontermination (Separations.Over ℝ L.data)))

theorem fieldNontermGridLang_eq_loop :
    fieldNontermGridLang = LoopNT_Grid encLoopPacked := by
  funext w
  exact propext (packedRows_exists_loop_iff' w
    (fun L => ∃ q : ℕ, 0 < q ∧ Nontermination (Grid.OnGrid L.data q)))

theorem fieldTermRatLang_eq_loop :
    fieldTermRatLang = LoopTerm_Rat encLoopPacked := by
  rw [fieldTermRatLang, LoopTerm_Rat, fieldNontermRatLang_eq_loop]

theorem fieldTermRealLang_eq_loop :
    fieldTermRealLang = LoopTerm_Real encLoopPacked := by
  rw [fieldTermRealLang, LoopTerm_Real, fieldNontermRealLang_eq_loop]

theorem fieldTermRatLang_valid_iff {n r : ℕ} (P : Rows n r) :
    fieldTermRatLang (encodePackedRows ⟨n, r, P⟩) ↔ ¬ Nontermination (Separations.Over ℚ P) := by
  simp only [fieldTermRatLang, mem_co, fieldNontermRatLang, decodePackedRows_encodePackedRows]
  constructor
  · intro h hnt
    exact h ⟨n, r, P, rfl, hnt⟩
  · rintro h ⟨n', r', P', heq, hnt⟩
    cases Option.some.inj heq
    exact h hnt

theorem fieldTermRealLang_valid_iff {n r : ℕ} (P : Rows n r) :
    fieldTermRealLang (encodePackedRows ⟨n, r, P⟩) ↔ ¬ Nontermination (Separations.Over ℝ P) := by
  simp only [fieldTermRealLang, mem_co, fieldNontermRealLang, decodePackedRows_encodePackedRows]
  constructor
  · intro h hnt
    exact h ⟨n, r, P, rfl, hnt⟩
  · rintro h ⟨n', r', P', heq, hnt⟩
    cases Option.some.inj heq
    exact h hnt

/-- **Theorem 1(ii) & Theorem 13 (`NP`-hardness on `encodePackedRows`)**:
transfers `Complexity.theorem1_13_loop_npHard` via `Decision.encLoopPacked_injective`. -/
theorem theorem1_13_npHard_packed (M : CostModel)
    (encSS : SSInstance → Word) (hinjSS : Function.Injective encSS)
    (hNP : NPHard M (SubsetSumLang encSS))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance, g (encSS I) = encLoopPacked I.toLoop)
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encSS I) →
      g x = encLoopPacked trivialC1Loop) :
    NPHard M fieldNontermRatLang ∧
    NPHard M fieldNontermRealLang ∧
    NPHard M fieldNontermGridLang := by
  have h := theorem1_13_loop_npHard M encSS encLoopPacked hinjSS encLoopPacked_injective
    hNP g p t ht hcomp hg_valid hg_bad
  rw [← fieldNontermRatLang_eq_loop, ← fieldNontermRealLang_eq_loop,
    ← fieldNontermGridLang_eq_loop] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- **Theorem 1(ii) & Theorem 13 (`coNP`-hardness on `encodePackedRows`)**:
transfers `Complexity.theorem1_13_loop_npHard` via `Decision.encLoopPacked_injective`. -/
theorem theorem1_13_coNPHard_packed (M : CostModel)
    (encSS : SSInstance → Word) (hinjSS : Function.Injective encSS)
    (hNP : NPHard M (SubsetSumLang encSS))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance, g (encSS I) = encLoopPacked I.toLoop)
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encSS I) →
      g x = encLoopPacked trivialC1Loop) :
    CoNPHard M fieldTermRatLang ∧ CoNPHard M fieldTermRealLang := by
  have h := theorem1_13_loop_npHard M encSS encLoopPacked hinjSS encLoopPacked_injective
    hNP g p t ht hcomp hg_valid hg_bad
  rw [← fieldTermRatLang_eq_loop, ← fieldTermRealLang_eq_loop] at h
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-- Explicit polynomial `q13FixedPoly` bounding the `FixedCert` witness bit-length
in `w.length` for any packed `P : Rows n r`. -/
noncomputable def q13FixedPoly : Polynomial ℕ :=
  ((Polynomial.C 4 * (Polynomial.X + 1) + 1) +
    ((Polynomial.X + 3) * (Polynomial.X + 2) + 1) +
    (1 + (Polynomial.C 4 * (Polynomial.X + 1) + 1) + (Polynomial.X + 1)) *
      (Polynomial.C 4 * (Polynomial.X + 1) + 1) + 1) * (Polynomial.X + 1)

/-- Explicit witness-length polynomial `q13Poly : Polynomial ℕ` for Theorem 13 / Theorem 1(ii),
bounding both the Lemma 70 serialized face-projection bit-lengths on any active face
`zeroFace` of `P` and the `FixedCert` witness bit-length in `(encodePackedRows ⟨n, r, P⟩).length`. -/
noncomputable def q13Poly : Polynomial ℕ :=
  lemma70TotalPoly.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 1) +
    q13FixedPoly.comp (Polynomial.C 2 * Polynomial.X)

/-- Any packed `P : Rows n r` has active-face Lemma 70 projection matrices `(k_R, N_R)`
and `(k_Z, N_Z)` of total serialized bit-length at most `q13Poly.eval (encodePackedRows ⟨n, r, P⟩).length`. -/
theorem lemma70_face_polyBounded_of_packed {n r : ℕ} (P : Rows n r)
    (zeroFace : Fin r → Bool) :
    let w := encodePackedRows ⟨n, r, P⟩
    let P_face := facePencil P zeroFace
    let rk := order P_face
    ∃ (J : Fin rk → Fin (Fintype.card (FaceIdx zeroFace))) (I : Fin rk → Fin n)
      (R : Matrix (Fin n) (Fin n) ℚ[X]) (k_R : ℤ)
      (N_R : Matrix (Fin n) (Fin n) (Polynomial ℤ))
      (Z : Matrix (Fin n) (Fin (Fintype.card (FaceIdx zeroFace))) ℚ[X]) (k_Z : ℤ)
      (N_Z : Matrix (Fin n) (Fin (Fintype.card (FaceIdx zeroFace))) (Polynomial ℤ)),
      (P_face.submatrix J I).det ≠ 0 ∧
      Projects P_face R Z (P_face.submatrix J I).det ∧
      k_R ≠ 0 ∧ k_Z ≠ 0 ∧
      SLC.IntegerLift.rational N_R = C (k_R : ℚ) • R ∧
      SLC.IntegerLift.rational N_Z = C (k_Z : ℚ) • Z ∧
      (encodeEncodedPolyMat (Fintype.card (FaceIdx zeroFace) + 1) k_R N_R).length +
        (encodeEncodedPolyMat (Fintype.card (FaceIdx zeroFace) + 2 * rk) k_Z N_Z).length ≤
          q13Poly.eval w.length := by
  intro w P_face rk
  have hconv := encodePackedRows_converse_bounds P
  have hn : n ≤ w.length := hconv.1
  have hr : r ≤ w.length := hconv.2.1
  have hht : SLC.IntegerHull.Box.Height P (2 ^ w.length) := hconv.2.2.2.1
  have hcard : Fintype.card (FaceIdx zeroFace) ≤ r := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin r => zeroFace i = true)
  have hfits_int : ∀ z : ℤ, z.natAbs ≤ 2 ^ w.length →
      SLC.Markov.Fits (w.length + 1) (z : ℚ) := by
    intro z hz
    refine ⟨?_, ?_⟩
    · simp only [Rat.num_intCast]
      exact hz.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    · simp only [Rat.den_intCast]
      exact Nat.one_lt_two_pow (Nat.succ_ne_zero _)
  have hA : ∀ i j, SLC.Markov.Fits (w.length + 1) (faceA P zeroFace i j) := by
    intro i j
    exact hfits_int _ ((hht (faceEquiv zeroFace i).val).2.1 j)
  have hB : ∀ i j, SLC.Markov.Fits (w.length + 1) (faceB P zeroFace i j) := by
    intro i j
    exact hfits_int _ ((hht (faceEquiv zeroFace i).val).2.2 j)
  obtain ⟨J, I, R, k_R, N_R, Z, k_Z, N_Z, hnz, hproj, hkR, hkZ, hNR, hNZ, _, _, hlen⟩ :=
    lemma70_nonzero_minor_polyBounded_bits (faceA P zeroFace) (faceB P zeroFace) hA hB
  refine ⟨J, I, R, k_R, N_R, Z, k_Z, N_Z, hnz, hproj, hkR, hkZ, hNR, hNZ, ?_⟩
  have harg : Fintype.card (FaceIdx zeroFace) + n + (w.length + 1) ≤
      (Polynomial.C 3 * Polynomial.X + Polynomial.C 1).eval w.length := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hle1 : lemma70TotalPoly.eval (Fintype.card (FaceIdx zeroFace) + n + (w.length + 1)) ≤
      (lemma70TotalPoly.comp (Polynomial.C 3 * Polynomial.X + Polynomial.C 1)).eval w.length := by
    rw [Polynomial.eval_comp]
    exact monotone_eval_nat lemma70TotalPoly harg
  refine hlen.trans (hle1.trans ?_)
  simp only [q13Poly, Polynomial.eval_add]
  exact Nat.le_add_right _ _

/-- Polynomial-bounded certificate verifier predicate for `ShortFieldCertVerifier`
on packed integer linear loops `encodePackedRows ⟨n, r, P⟩`. -/
def ShortFieldCertVerifier (CertPred : {n r : ℕ} → Rows n r → Word → Prop)
    (x w : Word) : Prop :=
  match decodePackedRows x with
  | none => False
  | some ⟨_, _, P⟩ => w.length ≤ q13Poly.eval x.length ∧ CertPred P w

/-- **`InNP` transfer for Theorem 1(ii) & Theorem 13**:
Given a short-certificate predicate `CertPred` with witness length bounded by `q13Poly`
and a polynomial-time decider `v` in `M` for `ShortFieldCertVerifier CertPred`,
`fieldNontermRatLang ∈ NP` (and similarly for `fieldNontermRealLang`). -/
theorem theorem1_13_inNP_of_shortCert (M : CostModel)
    (CertPred : {n r : ℕ} → Rows n r → Word → Prop)
    (L_target : Lang)
    (hL_valid : ∀ w, L_target w ↔ ∃ (n r : ℕ) (P : Rows n r),
      decodePackedRows w = some ⟨n, r, P⟩ ∧
      ∃ c : Word, c.length ≤ q13Poly.eval w.length ∧ CertPred P c)
    (v : M.Program) (t : ℕ → ℕ) (ht : PolyTime t)
    (hV_dec : Decides M v (fun z => match unpair z with
      | some (x, w) => ShortFieldCertVerifier CertPred x w
      | none => False) t) :
    InNP M L_target := by
  let V' : Lang := fun z => match unpair z with
    | some (x, w) => ShortFieldCertVerifier CertPred x w
    | none => False
  refine ⟨V', v, t, q13Poly, ht, hV_dec, fun x => ?_⟩
  rw [hL_valid x]
  cases hx : decodePackedRows x with
  | none =>
    constructor
    · rintro ⟨n, r, P, hbad, _⟩
      simp at hbad
    · rintro ⟨w, _, hw⟩
      simp [V', unpair_pair, ShortFieldCertVerifier, hx] at hw
  | some X =>
    rcases X with ⟨n, r, P⟩
    constructor
    · rintro ⟨n', r', P', heq, c, hc_len, hc⟩
      cases heq
      exact ⟨c, hc_len, by simp [V', unpair_pair, ShortFieldCertVerifier, hx, hc_len, hc]⟩
    · rintro ⟨c, hc_len, hc⟩
      simp only [V', unpair_pair, ShortFieldCertVerifier, hx] at hc
      exact ⟨n, r, P, rfl, c, hc.1, hc.2⟩

/-- **`NP`-Completeness for Theorem 1(ii) & Theorem 13 (`fieldNontermRatLang` and
`fieldNontermRealLang`)** over `CostModel` `M`. -/
theorem theorem1_13_npComplete (M : CostModel)
    (hRatMem : InNP M fieldNontermRatLang)
    (hRealMem : InNP M fieldNontermRealLang)
    (encSS : SSInstance → Word) (hinjSS : Function.Injective encSS)
    (hNP : NPHard M (SubsetSumLang encSS))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance, g (encSS I) = encLoopPacked I.toLoop)
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encSS I) →
      g x = encLoopPacked trivialC1Loop) :
    NPComplete M fieldNontermRatLang ∧ NPComplete M fieldNontermRealLang := by
  have hHard := theorem1_13_npHard_packed M encSS hinjSS hNP g p t ht hcomp hg_valid hg_bad
  exact ⟨⟨hRatMem, hHard.1⟩, ⟨hRealMem, hHard.2.1⟩⟩

/-- **`coNP`-Completeness for Theorem 1(ii) & Theorem 13 (`fieldTermRatLang` and
`fieldTermRealLang`)** over `CostModel` `M`. -/
theorem theorem1_13_coNPComplete (M : CostModel)
    (hRatMem : InNP M fieldNontermRatLang)
    (hRealMem : InNP M fieldNontermRealLang)
    (encSS : SSInstance → Word) (hinjSS : Function.Injective encSS)
    (hNP : NPHard M (SubsetSumLang encSS))
    (g : Word → Word) (p : M.Program) (t : ℕ → ℕ)
    (ht : PolyTime t) (hcomp : Computes M p g t)
    (hg_valid : ∀ I : SSInstance, g (encSS I) = encLoopPacked I.toLoop)
    (hg_bad : ∀ x : Word, (¬ ∃ I : SSInstance, x = encSS I) →
      g x = encLoopPacked trivialC1Loop) :
    CoNPComplete M fieldTermRatLang ∧ CoNPComplete M fieldTermRealLang := by
  have hNPComp := theorem1_13_npComplete M hRatMem hRealMem encSS hinjSS hNP g p t ht hcomp
    hg_valid hg_bad
  exact ⟨(coNPComplete_co_iff_npComplete M).mpr hNPComp.1,
    (coNPComplete_co_iff_npComplete M).mpr hNPComp.2⟩

end Theorem13Complexity

end SLC.Routes.ConjugateCertificate
