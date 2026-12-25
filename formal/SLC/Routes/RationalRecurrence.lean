import SLC.Routes.RationalStabilization
import SLC.Paper.RecurrenceProjection
import Mathlib.Analysis.Complex.Basic

/-!
# Polynomial Matrix Shift Operators, Active-Face Recurrence Decomposition, and Trace Dominance

This module develops the operator-algebraic machinery for rational stabilization on
active equality faces (Appendix A.2–A.4):

1. **Polynomial matrix shift-operator action** (`evalScalarPoly`, `evalPolyMat`):
   For any `[CommRing K]` with `[Algebra ℚ K]`, rational polynomial matrices act on
   trajectories `ℕ → Covers.Point K d₂` via the forward shift `S`. We prove linearity,
   composition compatibility `evalPolyMat (M * N) u = evalPolyMat M (evalPolyMat N u)`,
   scalar polynomial action `evalPolyMat (δ • M) u`, exact equivalence to
   `RationalStabilization.applyOp` under degree bounds (`applyOp_matToOp`), and
   `RegularSigns.Split` preservation (`evalPolyMat_split`).
2. **Active-face recurrence-free decomposition** (`facePencil`, `face_operator_decomposition`):
   For `P : Rows d r` and an active equality face `zeroFace : Fin r → Bool`, we apply
   `RecurrenceProjection.for_minor` at a nonzero maximal minor of `facePencil P zeroFace`
   to obtain `R, Z, δ` with `F_mat := 1 - R`, degree bounds `≤ card I_face + 1`,
   idempotence, `P_face * F_mat = 0`, and `δ • R = Z * P_face`. Every sequence mapped
   by `F_mat` annihilates the homogeneous face rows, and any homogeneous face solution
   splits as `u = R(S)u + F_mat(S)u` where `R(S)u` satisfies the scalar recurrence `δ(S)`.
3. **Pure-free active-face rational stabilization and Corollary 14 over `ℚ`**:
   Via `RationalStabilization.affine_face_rational_run`, we deduce unconditional rational
   sign-stabilizing runs in the pure-free case (`pure_free_face_rational_run`), rational
   rounding whenever the recurrence part `R(S)z` is rational (`rational_run_of_rational_recurrence_part`),
   and the conditional Corollary 14 bridge (`rational_stabilizes_of_recurrence_realizable`,
   `rational_terminating_cover_of_recurrence_realizable`).
4. **Dominant-conjugate algebraic trace sign dominance** (`trace_dominance`,
   `trace_dominance_stable`):
   Formalizes the Appendix A.4 asymptotic sign and magnitude sandwich
   `(|a| / 4) * ρ^n * n^deg ≤ |u n| ≤ (2 * |a|) * ρ^n * n^deg` when the leading-order
   residual plus conjugate leading coefficients is strictly below `|a| / 2`.
-/

namespace SLC.Routes.RationalRecurrence

open Finset Matrix Polynomial
open SLC.Covers SLC.RegularSigns SLC.RecurrenceProjection SLC.PencilBasis SLC.RationalStabilization

noncomputable section

section PolynomialShiftOperators

variable {K : Type} [CommRing K] [Algebra ℚ K] {d d₁ d₂ d₃ : ℕ}

/-- Action of a rational scalar polynomial `p : ℚ[X]` on a sequence `u : ℕ → K`
via the forward shift operator `(S^k u)_n = u_{n + k}`. -/
def evalScalarPoly (p : ℚ[X]) (u : ℕ → K) (n : ℕ) : K :=
  p.sum fun k c => algebraMap ℚ K c * u (n + k)

@[simp]
theorem evalScalarPoly_zero (u : ℕ → K) (n : ℕ) :
    evalScalarPoly (0 : ℚ[X]) u n = 0 := by
  simp [evalScalarPoly]

theorem evalScalarPoly_monomial (k : ℕ) (a : ℚ) (u : ℕ → K) (n : ℕ) :
    evalScalarPoly (monomial k a) u n = algebraMap ℚ K a * u (n + k) := by
  rw [evalScalarPoly, Polynomial.sum_monomial_index]
  simp

@[simp]
theorem evalScalarPoly_C (a : ℚ) (u : ℕ → K) (n : ℕ) :
    evalScalarPoly (C a) u n = algebraMap ℚ K a * u n := by
  rw [← monomial_zero_left, evalScalarPoly_monomial, add_zero]

@[simp]
theorem evalScalarPoly_one (u : ℕ → K) (n : ℕ) :
    evalScalarPoly (1 : ℚ[X]) u n = u n := by
  rw [← C_1, evalScalarPoly_C, map_one, one_mul]

@[simp]
theorem evalScalarPoly_X (u : ℕ → K) (n : ℕ) :
    evalScalarPoly (X : ℚ[X]) u n = u (n + 1) := by
  rw [← monomial_one_one_eq_X, evalScalarPoly_monomial, map_one, one_mul]

theorem evalScalarPoly_add (p q : ℚ[X]) (u : ℕ → K) (n : ℕ) :
    evalScalarPoly (p + q) u n = evalScalarPoly p u n + evalScalarPoly q u n := by
  unfold evalScalarPoly
  rw [Polynomial.sum_add_index]
  · simp
  · simp [map_add, add_mul]

theorem evalScalarPoly_neg (p : ℚ[X]) (u : ℕ → K) (n : ℕ) :
    evalScalarPoly (-p) u n = -evalScalarPoly p u n := by
  apply eq_neg_of_add_eq_zero_left
  rw [← evalScalarPoly_add, neg_add_cancel, evalScalarPoly_zero]

theorem evalScalarPoly_sub (p q : ℚ[X]) (u : ℕ → K) (n : ℕ) :
    evalScalarPoly (p - q) u n = evalScalarPoly p u n - evalScalarPoly q u n := by
  rw [sub_eq_add_neg, evalScalarPoly_add, evalScalarPoly_neg, sub_eq_add_neg]

theorem evalScalarPoly_sum {ι : Type} (s : Finset ι) (f : ι → ℚ[X]) (u : ℕ → K) (n : ℕ) :
    evalScalarPoly (∑ i ∈ s, f i) u n = ∑ i ∈ s, evalScalarPoly (f i) u n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, evalScalarPoly_add, ih, sum_insert hi]

theorem evalScalarPoly_fun_zero (p : ℚ[X]) (n : ℕ) :
    evalScalarPoly p (fun _ => (0 : K)) n = 0 := by
  unfold evalScalarPoly
  exact sum_eq_zero fun _ _ => mul_zero _

theorem evalScalarPoly_fun_add (p : ℚ[X]) (u v : ℕ → K) (n : ℕ) :
    evalScalarPoly p (fun t => u t + v t) n =
      evalScalarPoly p u n + evalScalarPoly p v n := by
  unfold evalScalarPoly Polynomial.sum
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

theorem evalScalarPoly_fun_neg (p : ℚ[X]) (u : ℕ → K) (n : ℕ) :
    evalScalarPoly p (fun t => -u t) n = -evalScalarPoly p u n := by
  apply eq_neg_of_add_eq_zero_left
  rw [← evalScalarPoly_fun_add]
  simpa only [neg_add_cancel] using evalScalarPoly_fun_zero p n

theorem evalScalarPoly_fun_sub (p : ℚ[X]) (u v : ℕ → K) (n : ℕ) :
    evalScalarPoly p (fun t => u t - v t) n =
      evalScalarPoly p u n - evalScalarPoly p v n := by
  simpa only [sub_eq_add_neg] using
    (evalScalarPoly_fun_add p u (fun t => -v t) n).trans
      (congrArg (evalScalarPoly p u n + ·) (evalScalarPoly_fun_neg p v n))

theorem evalScalarPoly_fun_smul (p : ℚ[X]) (c : K) (u : ℕ → K) (n : ℕ) :
    evalScalarPoly p (fun t => c * u t) n = c * evalScalarPoly p u n := by
  unfold evalScalarPoly Polynomial.sum
  rw [mul_sum]
  refine sum_congr rfl fun k _ => ?_
  ring

theorem evalScalarPoly_fun_sum {ι : Type} (s : Finset ι) (p : ℚ[X])
    (f : ι → ℕ → K) (n : ℕ) :
    evalScalarPoly p (fun t => ∑ i ∈ s, f i t) n =
      ∑ i ∈ s, evalScalarPoly p (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [evalScalarPoly_fun_zero]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    rw [evalScalarPoly_fun_add, ih]

theorem evalScalarPoly_mul (p q : ℚ[X]) (u : ℕ → K) (n : ℕ) :
    evalScalarPoly (p * q) u n = evalScalarPoly p (evalScalarPoly q u) n := by
  induction p using Polynomial.induction_on' generalizing n with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, evalScalarPoly_add, ih₁, ih₂, evalScalarPoly_add]
  | monomial k a =>
    induction q using Polynomial.induction_on' generalizing n with
    | add q₁ q₂ ih₁ ih₂ =>
      rw [mul_add, evalScalarPoly_add, ih₁, ih₂, evalScalarPoly_monomial,
        evalScalarPoly_monomial, evalScalarPoly_monomial, evalScalarPoly_add, mul_add]
    | monomial l b =>
      rw [monomial_mul_monomial, evalScalarPoly_monomial, evalScalarPoly_monomial,
        evalScalarPoly_monomial, map_mul, mul_assoc, add_assoc]

theorem evalScalarPoly_eq_sum_range (p : ℚ[X]) {L : ℕ} (hL : p.natDegree < L)
    (u : ℕ → K) (n : ℕ) :
    evalScalarPoly p u n =
      ∑ k ∈ Finset.range L, algebraMap ℚ K (p.coeff k) * u (n + k) := by
  unfold evalScalarPoly Polynomial.sum
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    exact Finset.mem_range.mpr ((Polynomial.le_natDegree_of_mem_supp k hk).trans_lt hL)
  · intro k _ hk
    dsimp only
    rw [Polynomial.notMem_support_iff.mp hk, map_zero, zero_mul]

/-- Action of a rational polynomial matrix `M : Matrix (Fin d₁) (Fin d₂) ℚ[X]`
on trajectories `u : ℕ → Covers.Point K d₂` via the shift operator `S`. -/
def evalPolyMat (M : Matrix (Fin d₁) (Fin d₂) ℚ[X])
    (u : ℕ → Covers.Point K d₂) (n : ℕ) (i : Fin d₁) : K :=
  ∑ j : Fin d₂, evalScalarPoly (M i j) (fun t => u t j) n

@[simp]
theorem evalPolyMat_zero (u : ℕ → Covers.Point K d₂) :
    evalPolyMat (0 : Matrix (Fin d₁) (Fin d₂) ℚ[X]) u = 0 := by
  funext n i
  simp [evalPolyMat]

@[simp]
theorem evalPolyMat_one (u : ℕ → Covers.Point K d) :
    evalPolyMat (1 : Matrix (Fin d) (Fin d) ℚ[X]) u = u := by
  funext n i
  unfold evalPolyMat
  have h1 : ∀ j : Fin d,
      evalScalarPoly ((1 : Matrix (Fin d) (Fin d) ℚ[X]) i j) (fun t => u t j) n =
        if i = j then u n j else 0 := by
    intro j
    rw [Matrix.one_apply]
    split <;> simp
  simp only [h1, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem evalPolyMat_add (M N : Matrix (Fin d₁) (Fin d₂) ℚ[X])
    (u : ℕ → Covers.Point K d₂) :
    evalPolyMat (M + N) u = evalPolyMat M u + evalPolyMat N u := by
  funext n i
  simp only [evalPolyMat, Matrix.add_apply, evalScalarPoly_add, sum_add_distrib, Pi.add_apply]

theorem evalPolyMat_neg (M : Matrix (Fin d₁) (Fin d₂) ℚ[X])
    (u : ℕ → Covers.Point K d₂) :
    evalPolyMat (-M) u = -evalPolyMat M u := by
  funext n i
  simp only [evalPolyMat, Matrix.neg_apply, evalScalarPoly_neg, sum_neg_distrib, Pi.neg_apply]

theorem evalPolyMat_sub (M N : Matrix (Fin d₁) (Fin d₂) ℚ[X])
    (u : ℕ → Covers.Point K d₂) :
    evalPolyMat (M - N) u = evalPolyMat M u - evalPolyMat N u := by
  funext n i
  simp only [evalPolyMat, Matrix.sub_apply, evalScalarPoly_sub, sum_sub_distrib, Pi.sub_apply]

@[simp]
theorem evalPolyMat_fun_zero (M : Matrix (Fin d₁) (Fin d₂) ℚ[X]) :
    evalPolyMat M (0 : ℕ → Covers.Point K d₂) = 0 := by
  funext n i
  simp [evalPolyMat, evalScalarPoly_fun_zero]

theorem evalPolyMat_fun_add (M : Matrix (Fin d₁) (Fin d₂) ℚ[X])
    (u v : ℕ → Covers.Point K d₂) :
    evalPolyMat M (fun t j => u t j + v t j) = evalPolyMat M u + evalPolyMat M v := by
  funext n i
  simp only [evalPolyMat, evalScalarPoly_fun_add, sum_add_distrib, Pi.add_apply]

theorem evalPolyMat_fun_sub (M : Matrix (Fin d₁) (Fin d₂) ℚ[X])
    (u v : ℕ → Covers.Point K d₂) :
    evalPolyMat M (fun t j => u t j - v t j) = evalPolyMat M u - evalPolyMat M v := by
  funext n i
  simp only [evalPolyMat, evalScalarPoly_fun_sub, sum_sub_distrib, Pi.sub_apply]

theorem evalPolyMat_mul (M : Matrix (Fin d₁) (Fin d₂) ℚ[X])
    (N : Matrix (Fin d₂) (Fin d₃) ℚ[X]) (u : ℕ → Covers.Point K d₃) :
    evalPolyMat (M * N) u = evalPolyMat M (evalPolyMat N u) := by
  funext n i
  unfold evalPolyMat
  simp only [Matrix.mul_apply, evalScalarPoly_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [evalScalarPoly_fun_sum]
  refine sum_congr rfl fun k _ => ?_
  exact evalScalarPoly_mul (M i j) (N j k) (fun t => u t k) n

/-- Scalar polynomial matrix `δ • 1`. -/
def scalarMat (d : ℕ) (δ : ℚ[X]) : Matrix (Fin d) (Fin d) ℚ[X] :=
  δ • (1 : Matrix (Fin d) (Fin d) ℚ[X])

theorem scalarMat_mul (δ : ℚ[X]) (M : Matrix (Fin d₁) (Fin d₂) ℚ[X]) :
    scalarMat d₁ δ * M = δ • M := by
  rw [scalarMat, Matrix.smul_mul, Matrix.one_mul]

theorem evalPolyMat_smul (δ : ℚ[X]) (M : Matrix (Fin d₁) (Fin d₂) ℚ[X])
    (u : ℕ → Covers.Point K d₂) (n : ℕ) (i : Fin d₁) :
    evalPolyMat (δ • M) u n i = evalScalarPoly δ (fun t => evalPolyMat M u t i) n := by
  unfold evalPolyMat
  rw [evalScalarPoly_fun_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, evalScalarPoly_mul]

theorem evalPolyMat_scalarMat_mul (δ : ℚ[X]) (M : Matrix (Fin d₁) (Fin d₂) ℚ[X])
    (u : ℕ → Covers.Point K d₂) (n : ℕ) (i : Fin d₁) :
    evalPolyMat (scalarMat d₁ δ * M) u n i =
      evalScalarPoly δ (fun t => evalPolyMat M u t i) n := by
  rw [scalarMat_mul, evalPolyMat_smul]

private theorem algebraMap_rat_eq_cast {F : Type} [Field F] [Algebra ℚ F] (q : ℚ) :
    algebraMap ℚ F q = (q : F) :=
  map_ratCast (algebraMap ℚ F) q

theorem evalScalarPoly_lift (p : ℚ[X]) (u : ℕ → ℚ) (n : ℕ) :
    evalScalarPoly p (fun t => (u t : ℝ)) n = (evalScalarPoly (K := ℚ) p u n : ℝ) := by
  unfold evalScalarPoly Polynomial.sum
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rw [algebraMap_rat_eq_cast, Algebra.algebraMap_self, RingHom.id_apply]

theorem evalPolyMat_lift (M : Matrix (Fin d₁) (Fin d₂) ℚ[X])
    (u : ℕ → Covers.Point ℚ d₂) (n : ℕ) (i : Fin d₁) :
    evalPolyMat M (RegularSigns.lift u) n i = (evalPolyMat (K := ℚ) M u n i : ℝ) := by
  unfold evalPolyMat
  push_cast
  refine sum_congr rfl fun j _ => ?_
  exact evalScalarPoly_lift (M i j) (fun t => u t j) n

/-- Convert a degree-bounded polynomial matrix into the coefficient tensor
used by `RationalStabilization.applyOp`. -/
def matToOp {L : ℕ} (M : Matrix (Fin d₁) (Fin d₂) ℚ[X]) :
    Fin L → Fin d₁ → Fin d₂ → ℚ :=
  fun l i j => (M i j).coeff l.val

theorem applyOp_matToOp {F : Type} [Field F] [Algebra ℚ F] {L : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℚ[X]) (hdeg : ∀ i j, (M i j).natDegree < L)
    (u : ℕ → Covers.Point F d₂) :
    RationalStabilization.applyOp (matToOp (L := L) M) u = evalPolyMat M u := by
  funext n i
  unfold RationalStabilization.applyOp evalPolyMat matToOp
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [evalScalarPoly_eq_sum_range (M i j) (hdeg i j), ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun l _ => ?_
  rw [algebraMap_rat_eq_cast]

/-- Shift-polynomial action preserves `RegularSigns.Split`. -/
theorem evalScalarPoly_split (p : ℚ[X]) {u : ℕ → ℝ} (hu : RegularSigns.Split u) :
    RegularSigns.Split (evalScalarPoly p u) := by
  have heq : evalScalarPoly p u =
      fun n => ∑ k ∈ p.support, (p.coeff k : ℝ) * u (n + k) := by
    funext n
    unfold evalScalarPoly Polynomial.sum
    refine sum_congr rfl fun k _ => ?_
    dsimp only
    rw [algebraMap_rat_eq_cast]
  rw [heq]
  exact RegularSigns.Split.sum p.support (fun k n => (p.coeff k : ℝ) * u (n + k))
    fun k _ => (hu.shift k).scale (p.coeff k : ℝ)

/-- Rational polynomial matrix action preserves coordinatewise `RegularSigns.Split`. -/
theorem evalPolyMat_split (M : Matrix (Fin d₁) (Fin d₂) ℚ[X])
    {f : ℕ → Covers.Point ℝ d₂} (hf : ∀ j, RegularSigns.Split (fun n => f n j)) :
    ∀ i, RegularSigns.Split (fun n => evalPolyMat M f n i) := by
  intro i
  exact RegularSigns.Split.sum univ
    (fun j n => evalScalarPoly (M i j) (fun t => f t j) n)
    fun j _ => evalScalarPoly_split (M i j) (hf j)

end PolynomialShiftOperators

section ActiveFaceDecomposition

variable {d r : ℕ}

/-- Indices of the active equality rows selected by `zeroFace`. -/
abbrev FaceIdx (zeroFace : Fin r → Bool) := {i : Fin r // zeroFace i = true}

/-- Canonical equivalence between `Fin (card (FaceIdx zeroFace))` and `FaceIdx zeroFace`. -/
def faceEquiv (zeroFace : Fin r → Bool) :
    Fin (Fintype.card (FaceIdx zeroFace)) ≃ FaceIdx zeroFace :=
  (Fintype.equivFin (FaceIdx zeroFace)).symm

/-- Rational `A`-matrix restricted to the rows of `zeroFace`. -/
def faceA (P : Rows d r) (zeroFace : Fin r → Bool) :
    Matrix (Fin (Fintype.card (FaceIdx zeroFace))) (Fin d) ℚ :=
  Matrix.of fun k j => (P.A (faceEquiv zeroFace k).val j : ℚ)

/-- Rational `B`-matrix restricted to the rows of `zeroFace`. -/
def faceB (P : Rows d r) (zeroFace : Fin r → Bool) :
    Matrix (Fin (Fintype.card (FaceIdx zeroFace))) (Fin d) ℚ :=
  Matrix.of fun k j => (P.B (faceEquiv zeroFace k).val j : ℚ)

/-- Linear polynomial pencil `A_face + B_face * X` on the active equality face `zeroFace`. -/
def facePencil (P : Rows d r) (zeroFace : Fin r → Bool) :
    Matrix (Fin (Fintype.card (FaceIdx zeroFace))) (Fin d) ℚ[X] :=
  PencilBasis.pencil (faceA P zeroFace) (faceB P zeroFace)

theorem evalPolyMat_facePencil {K : Type} [Field K] [Algebra ℚ K]
    (P : Rows d r) (zeroFace : Fin r → Bool) (u : ℕ → Covers.Point K d)
    (n : ℕ) (k : Fin (Fintype.card (FaceIdx zeroFace))) :
    evalPolyMat (facePencil P zeroFace) u n k =
      (∑ j, (P.A (faceEquiv zeroFace k).val j : K) * u n j) +
        ∑ j, (P.B (faceEquiv zeroFace k).val j : K) * u (n + 1) j := by
  unfold evalPolyMat facePencil PencilBasis.pencil faceA faceB
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [Matrix.of_apply, evalScalarPoly_add, evalScalarPoly_C,
    evalScalarPoly_mul, evalScalarPoly_X, algebraMap_rat_eq_cast, Rat.cast_intCast]

theorem evalPolyMat_facePencil_eq_zero_iff {K : Type} [Field K] [Algebra ℚ K]
    (P : Rows d r) (zeroFace : Fin r → Bool) (u : ℕ → Covers.Point K d) :
    evalPolyMat (facePencil P zeroFace) u = 0 ↔
      ∀ n i, zeroFace i = true →
        (∑ j, (P.A i j : K) * u n j) + ∑ j, (P.B i j : K) * u (n + 1) j = 0 := by
  constructor
  · intro h n i hi
    let k : Fin (Fintype.card (FaceIdx zeroFace)) :=
      (faceEquiv zeroFace).symm ⟨i, hi⟩
    have hk : (faceEquiv zeroFace k).val = i := by
      simp [k]
    have e := congrFun (congrFun h n) k
    rw [evalPolyMat_facePencil, hk] at e
    exact e
  · intro h
    funext n k
    rw [evalPolyMat_facePencil]
    exact h n (faceEquiv zeroFace k).val (faceEquiv zeroFace k).property

private theorem minor_of_independent_field {F : Type} [Field F]
    {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (L : Matrix ι (Fin n) F) (hL : LinearIndependent F L.row) :
    ∃ I : ι → Fin n, (L.submatrix id I).det ≠ 0 := by
  classical
  obtain ⟨κ, g, hg, hs, hi⟩ := exists_linearIndependent' F L.col
  letI : Fintype κ := Fintype.ofInjective g hg
  have card : Fintype.card ι = Fintype.card κ := by
    rw [← hL.rank_matrix, ← rank_eq_finrank_span_cols, ← hs]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hi).symm
  let e := Fintype.equivOfCardEq card
  refine ⟨g ∘ e, ?_⟩
  have h : LinearIndependent F (L.submatrix id (g ∘ e)).col := hi.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_cols_iff_isUnit.mp h)).ne_zero

/-- Every rational linear pencil has a maximal minor of order `order (pencil A B)`
with nonzero determinant in `ℚ[X]`. -/
theorem exists_nonzero_minor {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℚ) :
    ∃ (J : Fin (order (pencil A B)) → Fin m) (I : Fin (order (pencil A B)) → Fin n),
      ((pencil A B).submatrix J I).det ≠ 0 := by
  classical
  let M : Matrix (Fin m) (Fin n) Qz := (pencil A B).map toField
  obtain ⟨κ, f, hf, hs, hi⟩ := exists_linearIndependent' Qz M.row
  letI : Fintype κ := Fintype.ofInjective f hf
  have card : Fintype.card (Fin (order (pencil A B))) = Fintype.card κ := by
    rw [Fintype.card_fin]
    have hr : order (pencil A B) = Mᵀ.rank := (Matrix.rank_transpose M).symm
    rw [hr, ← rank_eq_finrank_span_cols]
    have range_eq : Set.range Mᵀ.col = Set.range M.row := by
      ext v
      simp [Matrix.col_transpose]
    rw [range_eq, ← hs]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hi).symm
  let e := Fintype.equivOfCardEq card
  let J : Fin (order (pencil A B)) → Fin m := f ∘ e
  have hJ : LinearIndependent Qz (M.submatrix J id).row :=
    hi.comp e e.injective
  obtain ⟨I, hI⟩ := minor_of_independent_field (M.submatrix J id) hJ
  refine ⟨J, I, fun hz => hI ?_⟩
  have hdet : toField (((pencil A B).submatrix J I).det) =
      ((M.submatrix J id).submatrix id I).det := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.submatrix_map]
    rfl
  rw [← hdet, hz, map_zero]

/-- Active-face recurrence-free decomposition via `RecurrenceProjection.for_minor`:
extracts `R, Z, δ` and `F_mat := 1 - R` on `facePencil P zeroFace` with degree bounds,
idempotence, face-annihilation for arbitrary sequences, and recurrence splitting
of homogeneous face solutions. -/
theorem face_operator_decomposition (P : Rows d r) (zeroFace : Fin r → Bool) :
    let P_face := facePencil P zeroFace
    ∃ (R : Matrix (Fin d) (Fin d) ℚ[X])
      (Z : Matrix (Fin d) (Fin (Fintype.card (FaceIdx zeroFace))) ℚ[X])
      (δ : ℚ[X]),
      let F_mat := 1 - R
      Projects P_face R Z δ ∧
      δ ≠ 0 ∧
      (∀ i j, (R i j).natDegree ≤ Fintype.card (FaceIdx zeroFace) + 1) ∧
      (∀ i j, (F_mat i j).natDegree ≤ Fintype.card (FaceIdx zeroFace) + 1) ∧
      (∀ i j, (Z i j).natDegree ≤ Fintype.card (FaceIdx zeroFace) + 2 * order P_face) ∧
      δ.natDegree ≤ order P_face ∧
      P_face * F_mat = 0 ∧
      R * R = R ∧
      F_mat * F_mat = F_mat ∧
      R * F_mat = 0 ∧
      F_mat * R = 0 ∧
      δ • R = Z * P_face ∧
      (∀ {K : Type} [Field K] [Algebra ℚ K] (b : ℕ → Covers.Point K d) (n : ℕ) (i : Fin r),
        zeroFace i = true →
          (∑ j, (P.A i j : K) * evalPolyMat F_mat b n j) +
            ∑ j, (P.B i j : K) * evalPolyMat F_mat b (n + 1) j = 0) ∧
      (∀ {K : Type} [Field K] [Algebra ℚ K] (u : ℕ → Covers.Point K d),
        (∀ n i, zeroFace i = true →
          (∑ j, (P.A i j : K) * u n j) + ∑ j, (P.B i j : K) * u (n + 1) j = 0) →
        (∀ n j, u n j = evalPolyMat R u n j + evalPolyMat F_mat u n j) ∧
        (∀ j n, evalScalarPoly δ (fun t => evalPolyMat R u t j) n = 0)) := by
  dsimp only
  obtain ⟨J, I, nz⟩ := exists_nonzero_minor (faceA P zeroFace) (faceB P zeroFace)
  obtain ⟨R, Z, hproj, hR, hZ, hδ⟩ := for_minor (faceA P zeroFace) (faceB P zeroFace) J I
  let δ := ((facePencil P zeroFace).submatrix J I).det
  let F_mat : Matrix (Fin d) (Fin d) ℚ[X] := 1 - R
  have hfree := hproj.free
  have hRR : R * R = R := by
    have hp := hproj.idempotent
    rwa [pow_two] at hp
  have hFF : F_mat * F_mat = F_mat := by
    have hp := hfree.2.2.2
    rwa [pow_two] at hp
  have hFdeg : ∀ i j, (F_mat i j).natDegree ≤ Fintype.card (FaceIdx zeroFace) + 1 := by
    intro i j
    refine (natDegree_sub_le _ _).trans (max_le ?_ (hR i j))
    rw [Matrix.one_apply]
    split <;> simp
  have hPF : facePencil P zeroFace * F_mat = 0 := hfree.1
  have hfact : ((facePencil P zeroFace).submatrix J I).det • R = Z * facePencil P zeroFace :=
    hproj.factor
  have h_hom : ∀ {K : Type} [Field K] [Algebra ℚ K]
      (b : ℕ → Covers.Point K d) (n : ℕ) (i : Fin r),
      zeroFace i = true →
        (∑ j, (P.A i j : K) * evalPolyMat F_mat b n j) +
          ∑ j, (P.B i j : K) * evalPolyMat F_mat b (n + 1) j = 0 := by
    intro K _ _ b n i hi
    refine (evalPolyMat_facePencil_eq_zero_iff P zeroFace (evalPolyMat F_mat b)).mp ?_ n i hi
    rw [← evalPolyMat_mul, hPF, evalPolyMat_zero]
  have h_split : ∀ {K : Type} [Field K] [Algebra ℚ K] (u : ℕ → Covers.Point K d),
      (∀ n i, zeroFace i = true →
        (∑ j, (P.A i j : K) * u n j) + ∑ j, (P.B i j : K) * u (n + 1) j = 0) →
      (∀ n j, u n j = evalPolyMat R u n j + evalPolyMat F_mat u n j) ∧
      (∀ j n, evalScalarPoly δ (fun t => evalPolyMat R u t j) n = 0) := by
    intro K _ _ u hu
    constructor
    · intro n j
      have e1 : (1 : Matrix (Fin d) (Fin d) ℚ[X]) = R + F_mat := by
        simp [F_mat]
      have e2 : u = evalPolyMat (R + F_mat) u := by
        rw [← e1, evalPolyMat_one]
      have e3 := congrFun (congrFun e2 n) j
      rw [evalPolyMat_add, Pi.add_apply] at e3
      exact e3
    · intro j n
      have hPu : evalPolyMat (facePencil P zeroFace) u = 0 :=
        (evalPolyMat_facePencil_eq_zero_iff P zeroFace u).mpr hu
      rw [← evalPolyMat_smul]
      change evalPolyMat (((facePencil P zeroFace).submatrix J I).det • R) u n j = 0
      rw [hfact, evalPolyMat_mul, hPu, evalPolyMat_fun_zero]
      rfl
  exact ⟨R, Z, δ, hproj, nz, hR, hFdeg, hZ, hδ, hfree.1, hRR, hFF, hfree.2.1, hfree.2.2.1,
    hproj.factor, h_hom, h_split⟩

/-- Whenever `order (facePencil P zeroFace) = 0`, any nonzero-multiplier
`Projects (facePencil P zeroFace) R Z δ` has `R = 0` and `1 - R = 1`. -/
theorem face_proj_zero_of_order_zero (P : Rows d r) (zeroFace : Fin r → Bool)
    (hord : order (facePencil P zeroFace) = 0)
    {R : Matrix (Fin d) (Fin d) ℚ[X]}
    {Z : Matrix (Fin d) (Fin (Fintype.card (FaceIdx zeroFace))) ℚ[X]}
    {δ : ℚ[X]} (hδ : δ ≠ 0) (hproj : Projects (facePencil P zeroFace) R Z δ) :
    R = 0 ∧ (1 : Matrix (Fin d) (Fin d) ℚ[X]) - R = 1 := by
  let M : Matrix (Fin (Fintype.card (FaceIdx zeroFace))) (Fin d) Qz :=
    (facePencil P zeroFace).map toField
  have hrank : M.rank = 0 := hord
  rw [← rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at hrank
  have hM : M = 0 := by
    ext i j
    have hcol : M.col j ∈ (⊥ : Submodule Qz (Fin (Fintype.card (FaceIdx zeroFace)) → Qz)) := by
      rw [← hrank]
      exact Submodule.subset_span (Set.mem_range_self j)
    rw [Submodule.mem_bot] at hcol
    exact congrFun hcol i
  have hP : facePencil P zeroFace = 0 := by
    ext i j : 1
    apply IsFractionRing.injective ℚ[X] Qz
    change M i j = toField 0
    rw [hM, Matrix.zero_apply, map_zero]
  have hsmul : δ • R = 0 := by
    rw [hproj.factor, hP, Matrix.mul_zero]
  have hR : R = 0 := by
    ext i j : 1
    have e : δ * R i j = 0 := congrFun (congrFun hsmul i) j
    exact (mul_eq_zero.mp e).resolve_left hδ
  exact ⟨hR, by simp [hR]⟩

end ActiveFaceDecomposition

section RationalStabilizationFromRecurrence

variable {d r m k : ℕ}

private theorem over_rat_to_real (P : Rows d r) {x : ℕ → Covers.Point ℚ d}
    (hx : ∀ n, Separations.Over ℚ P (x n) (x (n + 1))) :
    Nontermination (Separations.Over ℝ P) := by
  refine ⟨_, RegularSigns.lift x, rfl, fun n i => ?_⟩
  have h := (Rat.cast_le (K := ℝ)).mpr (hx n i)
  simpa only [RegularSigns.lift, Rat.cast_intCast, Rat.cast_add, Rat.cast_sum, Rat.cast_mul] using h

/-- Regularizes a given real run on a fixed active face `zeroFace` without
changing `zeroFace`. -/
theorem regularize_on_face (P : Rows d r) (zeroFace : Fin r → Bool)
    (y : ℕ → Covers.Point ℝ d)
    (run : ∀ n, Separations.Over ℝ P (y n) (y (n + 1)))
    (faceEq : ∀ n, FaceEqualities P zeroFace (y n) (y (n + 1)))
    (often : ∀ i, zeroFace i = false → ∀ N, ∃ n ≥ N,
      (P.rhs i : ℝ) < (∑ j, (P.A i j : ℝ) * y n j) + ∑ j, (P.B i j : ℝ) * y (n + 1) j) :
    ∃ z : ℕ → Covers.Point ℝ d,
      (∀ n, Separations.Over ℝ P (z n) (z (n + 1))) ∧
      (∀ n, FaceEqualities P zeroFace (z n) (z (n + 1))) ∧
      (∀ n i, zeroFace i = false →
        (P.rhs i : ℝ) < (∑ j, (P.A i j : ℝ) * z n j) + ∑ j, (P.B i j : ℝ) * z (n + 1) j) ∧
      (∀ j, RegularSigns.Split (fun n => z n j)) := by
  let A := OrbitCover.leftForm P
  let B := OrbitCover.rightForm P
  let c := OrbitCover.threshold P
  let u := RegularSigns.Homogenize.initial A B c y
  have eq (n : ℕ) : ∀ i,
      RegularSigns.Homogenize.left A c i (u n) +
        RegularSigns.Homogenize.right B i (u (n + 1)) = 0 := by
    apply (RegularSigns.Homogenize.equation _ _).mpr
    refine ⟨rfl, fun i => ?_⟩
    unfold u
    rw [RegularSigns.Homogenize.initial_read, RegularSigns.Homogenize.initial_read]
    change A i (y n) + B i (y (n + 1)) = c i * 1 + RegularSigns.slack A B c (y n) (y (n + 1)) i
    rw [RegularSigns.slack, mul_one, add_sub_cancel]
  have nn (n : ℕ) : ∀ j, 0 ≤ u n j := by
    rintro (j | ⟨b, j⟩ | i)
    · exact zero_le_one
    · cases b <;> exact add_nonneg (le_max_right _ _) zero_le_one
    · exact sub_nonneg.mpr (run n i)
  obtain ⟨z, system, nonneg, split, supp⟩ :=
    RegularSigns.regularize_equalities _ _ u eq nn
  have scale_pos : ∀ n, 0 < RegularSigns.Homogenize.scale (z n) :=
    fun n => (supp (.inl ())).1 (fun N => ⟨N, le_rfl, zero_lt_one⟩) n
  let a := RegularSigns.Homogenize.scale (z 0)
  have ap : 0 < a := scale_pos 0
  have fixed (n : ℕ) : RegularSigns.Homogenize.scale (z n) = a := by
    induction n with
    | zero => rfl
    | succ n ih => exact ((RegularSigns.Homogenize.equation _ _).mp (system n)).1.trans ih
  let w (n : ℕ) : Covers.Point ℝ d := a⁻¹ • RegularSigns.Homogenize.difference (z n)
  have eval (n : ℕ) (i : Fin r) :
      A i (w n) + B i (w (n + 1)) = c i + a⁻¹ * RegularSigns.Homogenize.gap i (z n) := by
    have e := ((RegularSigns.Homogenize.equation _ _).mp (system n)).2 i
    rw [fixed n] at e
    simp only [w, map_smul, smul_eq_mul, ← mul_add, e]
    rw [mul_add, mul_left_comm a⁻¹ (c i) a, inv_mul_cancel₀ ap.ne', mul_one]
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro n i
    change c i ≤ A i (w n) + B i (w (n + 1))
    rw [eval]
    exact le_add_of_nonneg_right
      (mul_nonneg (inv_pos.mpr ap).le (nonneg n (.inr (.inr i))))
  · intro n i hi
    change A i (w n) + B i (w (n + 1)) = c i
    rw [eval]
    have no_pos : ¬ ∀ N, ∃ t ≥ N, 0 < u t (.inr (.inr i)) := by
      intro yes
      obtain ⟨N, _, hN⟩ := yes 0
      have hface := faceEq N i hi
      change A i (y N) + B i (y (N + 1)) = c i at hface
      have hz : u N (.inr (.inr i)) = 0 := by
        change A i (y N) + B i (y (N + 1)) - c i = 0
        linarith only [hface]
      exact hN.ne' hz
    have gap_zero : RegularSigns.Homogenize.gap i (z n) = 0 :=
      (supp (.inr (.inr i))).2 no_pos n
    rw [gap_zero, mul_zero, add_zero]
  · intro n i hi
    change c i < A i (w n) + B i (w (n + 1))
    rw [eval]
    have has_pos : ∀ N, ∃ t ≥ N, 0 < u t (.inr (.inr i)) := by
      intro N
      obtain ⟨t, ht, hlt⟩ := often i hi N
      refine ⟨t, ht, ?_⟩
      change 0 < A i (y t) + B i (y (t + 1)) - c i
      exact sub_pos.mpr hlt
    have gap_pos : 0 < RegularSigns.Homogenize.gap i (z n) :=
      (supp (.inr (.inr i))).1 has_pos n
    exact lt_add_of_pos_right _ (mul_pos (inv_pos.mpr ap) gap_pos)
  · intro j
    have s := ((split (.inr (.inl (true, j)))).add
      ((split (.inr (.inl (false, j)))).scale (-1))).scale a⁻¹
    simpa only [w, RegularSigns.Homogenize.difference, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.smul_apply, smul_eq_mul, neg_one_mul, sub_eq_add_neg] using s

/-- Given a regular real run `z` on `zeroFace`, a projection `(R, Z, δ)` of `facePencil P zeroFace`,
and a rational particular face solution `p` such that `R(S)(z - p) = 0`, rounding the
free component `(1 - R)(S)(z - p)` via `affine_face_rational_run` yields a rational run `y`
of `Separations.Over ℚ P` stabilizing all tests `F`. -/
theorem face_rational_run_of_zero_recurrence (P : Rows d r) (zeroFace : Fin r → Bool)
    {D : ℕ} {R : Matrix (Fin d) (Fin d) ℚ[X]}
    {Z : Matrix (Fin d) (Fin (Fintype.card (FaceIdx zeroFace))) ℚ[X]} {δ : ℚ[X]}
    (hproj : Projects (facePencil P zeroFace) R Z δ)
    (hdeg : ∀ i j, (R i j).natDegree ≤ D)
    (z : ℕ → Covers.Point ℝ d)
    (strict_pos : ∀ n i, zeroFace i = false →
      (P.rhs i : ℝ) < (∑ j, (P.A i j : ℝ) * z n j) + ∑ j, (P.B i j : ℝ) * z (n + 1) j)
    (reg : ∀ j, RegularSigns.Split (fun n => z n j))
    (p : ℕ → Covers.Point ℚ d)
    (hp : ∀ n, FaceEqualities P zeroFace (p n) (p (n + 1)))
    (hrec : evalPolyMat R (fun n j => z n j - (p n j : ℝ)) = 0)
    (F : Fin m → Covers.Test d) :
    ∃ y : ℕ → Covers.Point ℚ d,
      (∀ n, Separations.Over ℚ P (y n) (y (n + 1))) ∧
      (∀ n, FaceEqualities P zeroFace (y n) (y (n + 1))) ∧
      (∀ n i, zeroFace i = false →
        (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * y n j) + ∑ j, (P.B i j : ℚ) * y (n + 1) j) ∧
      ∃ N, ∀ i, ∀ n ≥ N, (F i).sign (y n) (y (n + 1)) = (F i).sign (y N) (y (N + 1)) := by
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
  let f : ℕ → Covers.Point ℝ d := fun n j => z n j - (p n j : ℝ)
  have hom : ∀ (b : ℕ → Covers.Point ℚ d) (n : ℕ) (i : Fin r), zeroFace i = true →
      (∑ j, (P.A i j : ℚ) * applyOp F_op b n j) +
        ∑ j, (P.B i j : ℚ) * applyOp F_op b (n + 1) j = 0 := by
    intro b n i hi
    rw [applyOp_matToOp F_mat hFdeg b]
    refine (evalPolyMat_facePencil_eq_zero_iff P zeroFace (evalPolyMat F_mat b)).mp ?_ n i hi
    rw [← evalPolyMat_mul, hproj.free.1, evalPolyMat_zero]
  have f_eq : ∀ n j, (p n j : ℝ) + applyOp F_op f n j = z n j := by
    intro n j
    rw [applyOp_matToOp F_mat hFdeg f]
    have hsplit : evalPolyMat R f + evalPolyMat F_mat f = f := by
      rw [← evalPolyMat_add]
      have hsum : R + F_mat = 1 := by simp [F_mat]
      rw [hsum, evalPolyMat_one]
    have hrec_nj : evalPolyMat R f n j = 0 := congrFun (congrFun hrec n) j
    have he := congrFun (congrFun hsplit n) j
    change evalPolyMat R f n j + evalPolyMat F_mat f n j = f n j at he
    rw [hrec_nj, zero_add] at he
    rw [he]
    dsimp only [f]
    ring
  refine affine_face_rational_run P zeroFace p hp F_op hom f ?_ ?_ F
  · intro n i hi
    simpa only [f_eq] using strict_pos n i hi
  · intro j
    simpa only [f_eq] using reg j

/-- Generalization of `face_rational_run_of_zero_recurrence`: whenever `R(S)(z - p)` is
rational-valued (for any rational particular face solution `p`), adding it to `p` gives
a rational face solution with zero recurrence residual, producing a sign-stabilizing
rational run of `P`. -/
theorem face_rational_run_of_rational_diff_recurrence (P : Rows d r) (zeroFace : Fin r → Bool)
    {D : ℕ} {R : Matrix (Fin d) (Fin d) ℚ[X]}
    {Z : Matrix (Fin d) (Fin (Fintype.card (FaceIdx zeroFace))) ℚ[X]} {δ : ℚ[X]}
    (hproj : Projects (facePencil P zeroFace) R Z δ)
    (hdeg : ∀ i j, (R i j).natDegree ≤ D)
    (z : ℕ → Covers.Point ℝ d)
    (faceEq_z : ∀ n, FaceEqualities P zeroFace (z n) (z (n + 1)))
    (strict_pos : ∀ n i, zeroFace i = false →
      (P.rhs i : ℝ) < (∑ j, (P.A i j : ℝ) * z n j) + ∑ j, (P.B i j : ℝ) * z (n + 1) j)
    (reg : ∀ j, RegularSigns.Split (fun n => z n j))
    (p q_rec : ℕ → Covers.Point ℚ d)
    (hp : ∀ n, FaceEqualities P zeroFace (p n) (p (n + 1)))
    (hq : ∀ n j, (q_rec n j : ℝ) = evalPolyMat R (fun t k => z t k - (p t k : ℝ)) n j)
    (F : Fin m → Covers.Test d) :
    ∃ y : ℕ → Covers.Point ℚ d,
      (∀ n, Separations.Over ℚ P (y n) (y (n + 1))) ∧
      (∀ n, FaceEqualities P zeroFace (y n) (y (n + 1))) ∧
      (∀ n i, zeroFace i = false →
        (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * y n j) + ∑ j, (P.B i j : ℚ) * y (n + 1) j) ∧
      ∃ N, ∀ i, ∀ n ≥ N, (F i).sign (y n) (y (n + 1)) = (F i).sign (y N) (y (N + 1)) := by
  let f : ℕ → Covers.Point ℝ d := fun n j => z n j - (p n j : ℝ)
  have hom_f : ∀ n i, zeroFace i = true →
      (∑ j, (P.A i j : ℝ) * f n j) + ∑ j, (P.B i j : ℝ) * f (n + 1) j = 0 := by
    intro n i hi
    have ez := faceEq_z n i hi
    have ep := (Rat.cast_inj (α := ℝ)).mpr (hp n i hi)
    simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast] at ep
    simp only [f, mul_sub, sum_sub_distrib]
    linarith only [ez, ep]
  have hom_q : ∀ n i, zeroFace i = true →
      (∑ j, (P.A i j : ℚ) * q_rec n j) + ∑ j, (P.B i j : ℚ) * q_rec (n + 1) j = 0 := by
    intro n i hi
    apply (Rat.cast_inj (α := ℝ)).mp
    simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero, hq]
    refine (evalPolyMat_facePencil_eq_zero_iff P zeroFace (evalPolyMat R f)).mp ?_ n i hi
    rw [← evalPolyMat_mul, hproj.preserves]
    exact (evalPolyMat_facePencil_eq_zero_iff P zeroFace f).mpr hom_f
  let p' : ℕ → Covers.Point ℚ d := fun n j => p n j + q_rec n j
  have hp' : ∀ n, FaceEqualities P zeroFace (p' n) (p' (n + 1)) := by
    intro n i hi
    simp only [p', mul_add, sum_add_distrib]
    linarith only [hp n i hi, hom_q n i hi]
  have hrec' : evalPolyMat R (fun n j => z n j - (p' n j : ℝ)) = 0 := by
    have e1 : (fun n j => z n j - (p' n j : ℝ)) =
        fun n j => f n j - (q_rec n j : ℝ) := by
      funext n j
      simp only [p', f, Rat.cast_add]
      ring
    rw [e1, evalPolyMat_fun_sub]
    funext n j
    have hq_fun : (fun t k => (q_rec t k : ℝ)) = evalPolyMat R f := by
      funext t k
      exact hq t k
    rw [hq_fun, ← evalPolyMat_mul, show R * R = R from by simpa [pow_two] using hproj.idempotent,
      sub_self, Pi.zero_apply]
  exact face_rational_run_of_zero_recurrence P zeroFace hproj hdeg z strict_pos reg p' hp' hrec' F

/-- Whenever a regular real face run `z` has `p_rec := evalPolyMat R z` rational-valued
and satisfying `FaceEqualities P zeroFace`, `z = p_rec + evalPolyMat (1 - R) z`
immediately rounds via `affine_face_rational_run` to a sign-stabilizing rational run `y`
of `Separations.Over ℚ P`. -/
theorem rational_run_of_rational_recurrence_part (P : Rows d r) (zeroFace : Fin r → Bool)
    {D : ℕ} {R : Matrix (Fin d) (Fin d) ℚ[X]}
    {Z : Matrix (Fin d) (Fin (Fintype.card (FaceIdx zeroFace))) ℚ[X]} {δ : ℚ[X]}
    (hproj : Projects (facePencil P zeroFace) R Z δ)
    (hdeg : ∀ i j, (R i j).natDegree ≤ D)
    (z : ℕ → Covers.Point ℝ d)
    (strict_pos : ∀ n i, zeroFace i = false →
      (P.rhs i : ℝ) < (∑ j, (P.A i j : ℝ) * z n j) + ∑ j, (P.B i j : ℝ) * z (n + 1) j)
    (reg : ∀ j, RegularSigns.Split (fun n => z n j))
    (p_rec : ℕ → Covers.Point ℚ d)
    (hp_eq : ∀ n j, (p_rec n j : ℝ) = evalPolyMat R z n j)
    (hp_face : ∀ n, FaceEqualities P zeroFace (p_rec n) (p_rec (n + 1)))
    (F : Fin m → Covers.Test d) :
    ∃ y : ℕ → Covers.Point ℚ d,
      (∀ n, Separations.Over ℚ P (y n) (y (n + 1))) ∧
      (∀ n, FaceEqualities P zeroFace (y n) (y (n + 1))) ∧
      (∀ n i, zeroFace i = false →
        (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * y n j) + ∑ j, (P.B i j : ℚ) * y (n + 1) j) ∧
      ∃ N, ∀ i, ∀ n ≥ N, (F i).sign (y n) (y (n + 1)) = (F i).sign (y N) (y (N + 1)) := by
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
  have hom : ∀ (b : ℕ → Covers.Point ℚ d) (n : ℕ) (i : Fin r), zeroFace i = true →
      (∑ j, (P.A i j : ℚ) * applyOp F_op b n j) +
        ∑ j, (P.B i j : ℚ) * applyOp F_op b (n + 1) j = 0 := by
    intro b n i hi
    rw [applyOp_matToOp F_mat hFdeg b]
    refine (evalPolyMat_facePencil_eq_zero_iff P zeroFace (evalPolyMat F_mat b)).mp ?_ n i hi
    rw [← evalPolyMat_mul, hproj.free.1, evalPolyMat_zero]
  have z_eq : ∀ n j, (p_rec n j : ℝ) + applyOp F_op z n j = z n j := by
    intro n j
    rw [applyOp_matToOp F_mat hFdeg z, hp_eq n j]
    have hsplit : evalPolyMat R z + evalPolyMat F_mat z = z := by
      rw [← evalPolyMat_add]
      have hsum : R + F_mat = 1 := by simp [F_mat]
      rw [hsum, evalPolyMat_one]
    exact congrFun (congrFun hsplit n) j
  refine affine_face_rational_run P zeroFace p_rec hp_face F_op hom z ?_ ?_ F
  · intro n i hi
    simpa only [z_eq] using strict_pos n i hi
  · intro j
    simpa only [z_eq] using reg j

/-- Homogeneous specialization of `rational_run_of_rational_recurrence_part`: when `P.rhs`
vanishes on `zeroFace`, `FaceEqualities` for `p_rec = R(S)z` follows automatically from
`P_face * R = P_face`. -/
theorem rational_run_of_rational_recurrence_part_hom (P : Rows d r) (zeroFace : Fin r → Bool)
    (rhsZero : ∀ i, zeroFace i = true → P.rhs i = 0)
    {D : ℕ} {R : Matrix (Fin d) (Fin d) ℚ[X]}
    {Z : Matrix (Fin d) (Fin (Fintype.card (FaceIdx zeroFace))) ℚ[X]} {δ : ℚ[X]}
    (hproj : Projects (facePencil P zeroFace) R Z δ)
    (hdeg : ∀ i j, (R i j).natDegree ≤ D)
    (z : ℕ → Covers.Point ℝ d)
    (faceEq_z : ∀ n, FaceEqualities P zeroFace (z n) (z (n + 1)))
    (strict_pos : ∀ n i, zeroFace i = false →
      (P.rhs i : ℝ) < (∑ j, (P.A i j : ℝ) * z n j) + ∑ j, (P.B i j : ℝ) * z (n + 1) j)
    (reg : ∀ j, RegularSigns.Split (fun n => z n j))
    (p_rec : ℕ → Covers.Point ℚ d)
    (hp_eq : ∀ n j, (p_rec n j : ℝ) = evalPolyMat R z n j)
    (F : Fin m → Covers.Test d) :
    ∃ y : ℕ → Covers.Point ℚ d,
      (∀ n, Separations.Over ℚ P (y n) (y (n + 1))) ∧
      (∀ n, FaceEqualities P zeroFace (y n) (y (n + 1))) ∧
      (∀ n i, zeroFace i = false →
        (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * y n j) + ∑ j, (P.B i j : ℚ) * y (n + 1) j) ∧
      ∃ N, ∀ i, ∀ n ≥ N, (F i).sign (y n) (y (n + 1)) = (F i).sign (y N) (y (N + 1)) := by
  have hp_face : ∀ n, FaceEqualities P zeroFace (p_rec n) (p_rec (n + 1)) := by
    intro n i hi
    rw [rhsZero i hi, Int.cast_zero]
    apply (Rat.cast_inj (α := ℝ)).mp
    simp only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, Rat.cast_zero, hp_eq]
    refine (evalPolyMat_facePencil_eq_zero_iff P zeroFace (evalPolyMat R z)).mp ?_ n i hi
    rw [← evalPolyMat_mul, hproj.preserves]
    refine (evalPolyMat_facePencil_eq_zero_iff P zeroFace z).mpr fun t l hl => ?_
    have hz := faceEq_z t l hl
    rw [rhsZero l hl, Int.cast_zero] at hz
    exact hz
  exact rational_run_of_rational_recurrence_part P zeroFace hproj hdeg z strict_pos reg
    p_rec hp_eq hp_face F

/-- Pure-free active-face unconditional rational stabilization: whenever `order (facePencil P zeroFace) = 0`
and `P.rhs = 0` on `zeroFace`, every real run on `zeroFace` yields a sign-stabilizing rational
run of `Separations.Over ℚ P`. -/
theorem pure_free_face_rational_run (P : Rows d r) (zeroFace : Fin r → Bool)
    (hord : order (facePencil P zeroFace) = 0)
    (rhsZero : ∀ i, zeroFace i = true → P.rhs i = 0)
    (x : ℕ → Covers.Point ℝ d)
    (run : ∀ n, Separations.Over ℝ P (x n) (x (n + 1)))
    (faceEq : ∀ n, FaceEqualities P zeroFace (x n) (x (n + 1)))
    (often : ∀ i, zeroFace i = false → ∀ N, ∃ n ≥ N,
      (P.rhs i : ℝ) < (∑ j, (P.A i j : ℝ) * x n j) + ∑ j, (P.B i j : ℝ) * x (n + 1) j)
    (F : Fin m → Covers.Test d) :
    ∃ y : ℕ → Covers.Point ℚ d,
      (∀ n, Separations.Over ℚ P (y n) (y (n + 1))) ∧
      (∀ n, FaceEqualities P zeroFace (y n) (y (n + 1))) ∧
      (∀ n i, zeroFace i = false →
        (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * y n j) + ∑ j, (P.B i j : ℚ) * y (n + 1) j) ∧
      ∃ N, ∀ i, ∀ n ≥ N, (F i).sign (y n) (y (n + 1)) = (F i).sign (y N) (y (N + 1)) := by
  obtain ⟨z, _, _, strict_pos, reg⟩ := regularize_on_face P zeroFace x run faceEq often
  obtain ⟨R, Z, δ, hproj, hδ, hRdeg, _⟩ := face_operator_decomposition P zeroFace
  obtain ⟨hR0, _⟩ := face_proj_zero_of_order_zero P zeroFace hord hδ hproj
  have hp0 : ∀ _ : ℕ, FaceEqualities (K := ℚ) P zeroFace 0 0 := by
    intro _ i hi
    simp [rhsZero i hi]
  have hrec0 : evalPolyMat R (fun n j => z n j - ((0 : ℕ → Covers.Point ℚ d) n j : ℝ)) = 0 := by
    rw [hR0, evalPolyMat_zero]
  exact face_rational_run_of_zero_recurrence P zeroFace hproj hRdeg z strict_pos reg
    (fun _ => 0) hp0 hrec0 F

/-- Hypothesis that every regular real active-face trajectory of `P` admits a rational
particular face solution canceling its recurrence projection `R(S)(z - p)`. -/
def RecurrenceRealizable (P : Rows d r) : Prop :=
  ∀ (zeroFace : Fin r → Bool) (z : ℕ → Covers.Point ℝ d),
    (∀ n, Separations.Over ℝ P (z n) (z (n + 1))) →
    (∀ n, FaceEqualities P zeroFace (z n) (z (n + 1))) →
    (∀ n i, zeroFace i = false →
      (P.rhs i : ℝ) < (∑ j, (P.A i j : ℝ) * z n j) + ∑ j, (P.B i j : ℝ) * z (n + 1) j) →
    (∀ j, RegularSigns.Split (fun n => z n j)) →
    ∃ (D : ℕ) (R : Matrix (Fin d) (Fin d) ℚ[X])
      (Z : Matrix (Fin d) (Fin (Fintype.card (FaceIdx zeroFace))) ℚ[X])
      (δ : ℚ[X]),
      (∀ i j, (R i j).natDegree ≤ D) ∧
      Projects (facePencil P zeroFace) R Z δ ∧
      ∃ p : ℕ → Covers.Point ℚ d,
        (∀ n, FaceEqualities P zeroFace (p n) (p (n + 1))) ∧
        evalPolyMat R (fun n j => z n j - (p n j : ℝ)) = 0

/-- Every pure-free system (all faces have pencil order `0` and homogeneous rhs `0`)
satisfies `RecurrenceRealizable` unconditionally. -/
theorem pure_free_recurrenceRealizable (P : Rows d r)
    (hpure : ∀ zeroFace : Fin r → Bool,
      order (facePencil P zeroFace) = 0 ∧ ∀ i, zeroFace i = true → P.rhs i = 0) :
    RecurrenceRealizable P := by
  intro zeroFace z _ _ _ _
  obtain ⟨R, Z, δ, hproj, hδ, hRdeg, _⟩ := face_operator_decomposition P zeroFace
  obtain ⟨hR0, _⟩ := face_proj_zero_of_order_zero P zeroFace (hpure zeroFace).1 hδ hproj
  refine ⟨Fintype.card (FaceIdx zeroFace) + 1, R, Z, δ, hRdeg, hproj, fun _ => 0, ?_, ?_⟩
  · intro _ i hi
    simp [(hpure zeroFace).2 i hi]
  · rw [hR0, evalPolyMat_zero]

/-- Under `RecurrenceRealizable P`, any real infinite run of `P` yields a rational
infinite run of `Separations.Over ℚ P` stabilizing all tests in `F`. -/
theorem real_to_rational_of_recurrence_realizable (P : Rows d r)
    (hreal : RecurrenceRealizable P) (F : Fin m → Covers.Test d)
    (nt : Nontermination (Separations.Over ℝ P)) :
    ∃ y : ℕ → Covers.Point ℚ d,
      (∀ n, Separations.Over ℚ P (y n) (y (n + 1))) ∧
      ∃ N, ∀ i, ∀ n ≥ N, (F i).sign (y n) (y (n + 1)) = (F i).sign (y N) (y (N + 1)) := by
  obtain ⟨zeroFace, z, run, faceEq, strict_pos, reg⟩ := real_face_regular_run P nt
  obtain ⟨D, R, Z, δ, hdeg, hproj, p, hp, hrec⟩ :=
    hreal zeroFace z run faceEq strict_pos reg
  obtain ⟨y, hy, _, _, N, hN⟩ :=
    face_rational_run_of_zero_recurrence P zeroFace hproj hdeg z strict_pos reg p hp hrec F
  exact ⟨y, hy, N, hN⟩

/-- Under `RecurrenceRealizable P`, rational runs of `Separations.Over ℚ P`
stabilize every finite test family `F`. -/
theorem rational_stabilizes_of_recurrence_realizable (P : Rows d r)
    (hreal : RecurrenceRealizable P) (F : Fin m → Covers.Test d) :
    Covers.Stabilizes (Separations.Over ℚ P) F := by
  rintro ⟨_, x, _, hx⟩
  obtain ⟨y, hy, N, hN⟩ :=
    real_to_rational_of_recurrence_realizable P hreal F (over_rat_to_real P hx)
  exact ⟨y, hy, fun i => ⟨N, hN i⟩⟩

/-- Corollary 14 over `ℚ` under `RecurrenceRealizable P`. -/
theorem rational_terminating_cover_of_recurrence_realizable (P : Rows d r)
    (hreal : RecurrenceRealizable P)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y : Covers.Point ℚ d, Separations.Over ℚ P x y →
      ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℚ) F (U a))) :
    ¬ Nontermination (Separations.Over ℚ P) :=
  Covers.terminating_cover _ F U
    (rational_stabilizes_of_recurrence_realizable P hreal F) cover terminates

/-- Under `RecurrenceRealizable P`, a rational terminating cover also rules out
infinite real executions of `Separations.Over ℝ P`. -/
theorem real_terminating_cover_of_rational_and_recurrence_realizable (P : Rows d r)
    (hreal : RecurrenceRealizable P)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y : Covers.Point ℚ d, Separations.Over ℚ P x y →
      ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℚ) F (U a))) :
    ¬ Nontermination (Separations.Over ℝ P) := by
  intro nt
  obtain ⟨y, hy, _⟩ := real_to_rational_of_recurrence_realizable P hreal F nt
  exact rational_terminating_cover_of_recurrence_realizable P hreal F U cover terminates
    ⟨y 0, y, rfl, hy⟩

end RationalStabilizationFromRecurrence

section TraceDominance

/-- Dominant-conjugate algebraic trace sign dominance (Appendix A.4 Eq. `tracechoice`):
if `u : ℕ → ℝ` equals `a * ρ^n * n^deg` plus a residual bounded asymptotically at scale
`err_id * ρ^n * n^deg` and `k` conjugate polynomial responses of degree `≤ deg` with bases
`‖ι s‖ ≤ ρ` whose total leading-coefficient error satisfies `err_id + ∑ s, ‖c s deg‖ < |a| / 2`,
then for all sufficiently large `n ≥ 1`, `u n` has the exact strict sign of `a` and satisfies
the asymptotic sandwich `(|a| / 4) * ρ^n * n^deg ≤ |u n| ≤ (2 * |a|) * ρ^n * n^deg`. -/
theorem trace_dominance {k deg : ℕ} {ρ a err_id : ℝ}
    (hρ : 0 < ρ) (ha : a ≠ 0)
    (ι : Fin k → ℂ) (hι : ∀ s, ‖ι s‖ ≤ ρ)
    (c : Fin k → ℕ → ℂ) (rem : ℕ → ℂ)
    (h_err : err_id + ∑ s : Fin k, ‖c s deg‖ < |a| / 2)
    (h_rem : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ‖rem n‖ ≤ (err_id + ε) * ρ ^ n * (n : ℝ) ^ deg)
    (u : ℕ → ℝ)
    (hu : ∀ n : ℕ, (u n : ℂ) =
      (a : ℂ) * (ρ : ℂ) ^ n * (n : ℂ) ^ deg + rem n +
        ∑ s : Fin k, (ι s) ^ n * ∑ j ∈ Finset.range (deg + 1), c s j * (n : ℂ) ^ j) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      (0 < u n ↔ 0 < a) ∧
      (u n < 0 ↔ a < 0) ∧
      (|a| / 4) * ρ ^ n * (n : ℝ) ^ deg ≤ |u n| ∧
      |u n| ≤ (2 * |a|) * ρ ^ n * (n : ℝ) ^ deg := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have h_eps : 0 < |a| / 8 := by linarith
  obtain ⟨N₁, hN₁⟩ := h_rem (|a| / 8) h_eps
  let C_low : ℝ := ∑ s : Fin k, ∑ j ∈ Finset.range deg, ‖c s j‖
  have hC_low_nn : 0 ≤ C_low :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (C_low / (|a| / 8))
  let N := max N₁ (max N₂ 1)
  refine ⟨N, le_trans (le_max_right _ _) (le_max_right _ _), fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hC_bound : C_low ≤ (|a| / 8) * (n : ℝ) := by
    have hlt : C_low / (|a| / 8) < (n : ℝ) := hN₂.trans_le (Nat.cast_le.mpr hnN₂)
    exact ((div_lt_iff₀ h_eps).mp hlt).le.trans_eq (mul_comm _ _)
  have hdiff_eq : (u n : ℂ) - (a : ℂ) * (ρ : ℂ) ^ n * (n : ℂ) ^ deg =
      rem n +
        (∑ s : Fin k, (ι s) ^ n * (c s deg * (n : ℂ) ^ deg)) +
        ∑ s : Fin k, (ι s) ^ n * ∑ j ∈ Finset.range deg, c s j * (n : ℂ) ^ j := by
    rw [hu n]
    have hsplit : ∀ s : Fin k,
        ∑ j ∈ Finset.range (deg + 1), c s j * (n : ℂ) ^ j =
          c s deg * (n : ℂ) ^ deg + ∑ j ∈ Finset.range deg, c s j * (n : ℂ) ^ j := by
      intro s
      rw [Finset.sum_range_succ, add_comm]
    simp_rw [hsplit, mul_add, sum_add_distrib]
    ring
  have hcast : (u n : ℂ) - (a : ℂ) * (ρ : ℂ) ^ n * (n : ℂ) ^ deg =
      ((u n - a * ρ ^ n * (n : ℝ) ^ deg : ℝ) : ℂ) := by
    push_cast
    rfl
  have hnorm_diff : |u n - a * ρ ^ n * (n : ℝ) ^ deg| =
      ‖(u n : ℂ) - (a : ℂ) * (ρ : ℂ) ^ n * (n : ℂ) ^ deg‖ := by
    rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hterm1 : ‖rem n‖ ≤ (err_id + |a| / 8) * ρ ^ n * (n : ℝ) ^ deg := hN₁ n hnN₁
  have hterm2 : ‖∑ s : Fin k, (ι s) ^ n * (c s deg * (n : ℂ) ^ deg)‖ ≤
      (∑ s : Fin k, ‖c s deg‖) * ρ ^ n * (n : ℝ) ^ deg := by
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul, sum_mul]
    refine sum_le_sum fun s _ => ?_
    rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast]
    have hpow : ‖ι s‖ ^ n ≤ ρ ^ n := pow_le_pow_left₀ (norm_nonneg _) (hι s) n
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hpow (norm_nonneg (c s deg)))
      (pow_nonneg (Nat.cast_nonneg n) deg)
    linarith only [hmul]
  have hterm3 : ‖∑ s : Fin k, (ι s) ^ n * ∑ j ∈ Finset.range deg, c s j * (n : ℂ) ^ j‖ ≤
      (|a| / 8) * ρ ^ n * (n : ℝ) ^ deg := by
    refine (norm_sum_le _ _).trans ?_
    have h_each : ∀ s : Fin k,
        ‖(ι s) ^ n * ∑ j ∈ Finset.range deg, c s j * (n : ℂ) ^ j‖ ≤
          ρ ^ n * ∑ j ∈ Finset.range deg, ‖c s j‖ * (n : ℝ) ^ j := by
      intro s
      rw [norm_mul, norm_pow]
      refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hι s) n) ?_
        (norm_nonneg _) (pow_nonneg hρ.le n)
      refine (norm_sum_le _ _).trans ?_
      refine sum_le_sum fun j _ => ?_
      rw [norm_mul, norm_pow, Complex.norm_natCast]
    refine (sum_le_sum fun s _ => h_each s).trans ?_
    rw [← mul_sum]
    have h_poly : (∑ s : Fin k, ∑ j ∈ Finset.range deg, ‖c s j‖ * (n : ℝ) ^ j) ≤
        (|a| / 8) * (n : ℝ) ^ deg := by
      have h_pow_le : ∀ j ∈ Finset.range deg, (n : ℝ) ^ j * (n : ℝ) ≤ (n : ℝ) ^ deg := by
        intro j hj
        have hlt : j + 1 ≤ deg := Finset.mem_range.mp hj
        rw [← pow_succ]
        exact pow_le_pow_right₀ h1n hlt
      have h1 : (∑ s : Fin k, ∑ j ∈ Finset.range deg, ‖c s j‖ * (n : ℝ) ^ j) * (n : ℝ) ≤
          C_low * (n : ℝ) ^ deg := by
        calc
          (∑ s : Fin k, ∑ j ∈ Finset.range deg, ‖c s j‖ * (n : ℝ) ^ j) * (n : ℝ)
              = ∑ s : Fin k, ∑ j ∈ Finset.range deg, ‖c s j‖ * ((n : ℝ) ^ j * (n : ℝ)) := by
            rw [sum_mul]
            refine sum_congr rfl fun s _ => ?_
            rw [sum_mul]
            exact sum_congr rfl fun j _ => mul_assoc _ _ _
          _ ≤ ∑ s : Fin k, ∑ j ∈ Finset.range deg, ‖c s j‖ * (n : ℝ) ^ deg :=
            sum_le_sum fun s _ => sum_le_sum fun j hj =>
              mul_le_mul_of_nonneg_left (h_pow_le j hj) (norm_nonneg _)
          _ = C_low * (n : ℝ) ^ deg := by
            simp only [C_low, sum_mul]
      have h2 : C_low * (n : ℝ) ^ deg ≤ ((|a| / 8) * (n : ℝ)) * (n : ℝ) ^ deg :=
        mul_le_mul_of_nonneg_right hC_bound (pow_nonneg (Nat.cast_nonneg n) deg)
      have h3 : (∑ s : Fin k, ∑ j ∈ Finset.range deg, ‖c s j‖ * (n : ℝ) ^ j) * (n : ℝ) ≤
          ((|a| / 8) * (n : ℝ) ^ deg) * (n : ℝ) := by
        linarith only [h1, h2]
      exact le_of_mul_le_mul_right h3 hn_pos
    calc
      ρ ^ n * ∑ s : Fin k, ∑ j ∈ Finset.range deg, ‖c s j‖ * (n : ℝ) ^ j
          ≤ ρ ^ n * ((|a| / 8) * (n : ℝ) ^ deg) :=
        mul_le_mul_of_nonneg_left h_poly (pow_nonneg hρ.le n)
      _ = (|a| / 8) * ρ ^ n * (n : ℝ) ^ deg := by ring
  have hM_pos : 0 < ρ ^ n * (n : ℝ) ^ deg :=
    mul_pos (pow_pos hρ n) (pow_pos hn_pos deg)
  have h_err_bound : |u n - a * ρ ^ n * (n : ℝ) ^ deg| ≤
      (3 / 4 * |a|) * (ρ ^ n * (n : ℝ) ^ deg) := by
    rw [hnorm_diff, hdiff_eq]
    have htri : ‖rem n + (∑ s : Fin k, (ι s) ^ n * (c s deg * (n : ℂ) ^ deg)) +
          ∑ s : Fin k, (ι s) ^ n * ∑ j ∈ Finset.range deg, c s j * (n : ℂ) ^ j‖ ≤
        ‖rem n‖ + ‖∑ s : Fin k, (ι s) ^ n * (c s deg * (n : ℂ) ^ deg)‖ +
          ‖∑ s : Fin k, (ι s) ^ n * ∑ j ∈ Finset.range deg, c s j * (n : ℂ) ^ j‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    have hsum_le : (err_id + |a| / 8) * ρ ^ n * (n : ℝ) ^ deg +
        (∑ s : Fin k, ‖c s deg‖) * ρ ^ n * (n : ℝ) ^ deg +
        (|a| / 8) * ρ ^ n * (n : ℝ) ^ deg ≤
        (3 / 4 * |a|) * (ρ ^ n * (n : ℝ) ^ deg) := by
      have hcoef : err_id + |a| / 8 + (∑ s : Fin k, ‖c s deg‖) + |a| / 8 ≤ 3 / 4 * |a| := by
        linarith only [h_err]
      calc
        (err_id + |a| / 8) * ρ ^ n * (n : ℝ) ^ deg +
            (∑ s : Fin k, ‖c s deg‖) * ρ ^ n * (n : ℝ) ^ deg +
            (|a| / 8) * ρ ^ n * (n : ℝ) ^ deg
            = (err_id + |a| / 8 + (∑ s : Fin k, ‖c s deg‖) + |a| / 8) *
                (ρ ^ n * (n : ℝ) ^ deg) := by ring
        _ ≤ (3 / 4 * |a|) * (ρ ^ n * (n : ℝ) ^ deg) :=
          mul_le_mul_of_nonneg_right hcoef hM_pos.le
    linarith only [htri, hterm1, hterm2, hterm3, hsum_le]
  rw [abs_le] at h_err_bound
  rcases ha.lt_or_gt with ha_neg | ha_pos_a
  · have h_abs_a : |a| = -a := abs_of_neg ha_neg
    have h_upper_u : u n ≤ (1 / 4 * a) * (ρ ^ n * (n : ℝ) ^ deg) := by
      linarith only [h_err_bound.2, show a * ρ ^ n * (n : ℝ) ^ deg +
        (3 / 4 * |a|) * (ρ ^ n * (n : ℝ) ^ deg) =
        (1 / 4 * a) * (ρ ^ n * (n : ℝ) ^ deg) by rw [h_abs_a]; ring]
    have h_lower_u : (7 / 4 * a) * (ρ ^ n * (n : ℝ) ^ deg) ≤ u n := by
      linarith only [h_err_bound.1, show a * ρ ^ n * (n : ℝ) ^ deg -
        (3 / 4 * |a|) * (ρ ^ n * (n : ℝ) ^ deg) =
        (7 / 4 * a) * (ρ ^ n * (n : ℝ) ^ deg) by rw [h_abs_a]; ring]
    have hu_neg : u n < 0 :=
      lt_of_le_of_lt h_upper_u (mul_neg_of_neg_of_pos (by linarith) hM_pos)
    have h_abs_u : |u n| = -u n := abs_of_neg hu_neg
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [not_lt.mpr hu_neg.le, not_lt.mpr ha_neg.le]
    · simp [ha_neg, hu_neg]
    · rw [h_abs_u, h_abs_a]
      linarith only [h_upper_u]
    · rw [h_abs_u, h_abs_a]
      have h_nonneg : 0 ≤ (-a) * (ρ ^ n * (n : ℝ) ^ deg) :=
        mul_nonneg (by linarith) hM_pos.le
      linarith only [h_lower_u, h_nonneg]
  · have h_abs_a : |a| = a := abs_of_pos ha_pos_a
    have h_lower_u : (1 / 4 * a) * (ρ ^ n * (n : ℝ) ^ deg) ≤ u n := by
      linarith only [h_err_bound.1, show a * ρ ^ n * (n : ℝ) ^ deg -
        (3 / 4 * |a|) * (ρ ^ n * (n : ℝ) ^ deg) =
        (1 / 4 * a) * (ρ ^ n * (n : ℝ) ^ deg) by rw [h_abs_a]; ring]
    have h_upper_u : u n ≤ (7 / 4 * a) * (ρ ^ n * (n : ℝ) ^ deg) := by
      linarith only [h_err_bound.2, show a * ρ ^ n * (n : ℝ) ^ deg +
        (3 / 4 * |a|) * (ρ ^ n * (n : ℝ) ^ deg) =
        (7 / 4 * a) * (ρ ^ n * (n : ℝ) ^ deg) by rw [h_abs_a]; ring]
    have hu_pos : 0 < u n :=
      lt_of_lt_of_le (mul_pos (by linarith) hM_pos) h_lower_u
    have h_abs_u : |u n| = u n := abs_of_pos hu_pos
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [hu_pos, ha_pos_a]
    · simp [not_lt.mpr hu_pos.le, not_lt.mpr ha_pos_a.le]
    · rw [h_abs_u, h_abs_a]
      linarith only [h_lower_u]
    · rw [h_abs_u, h_abs_a]
      have h_nonneg : 0 ≤ a * (ρ ^ n * (n : ℝ) ^ deg) :=
        mul_nonneg ha_pos_a.le hM_pos.le
      linarith only [h_upper_u, h_nonneg]

/-- Under the hypotheses of `trace_dominance`, `u` is `RegularSigns.Stable`
with constant eventual sign equal to `RegularSigns.sign a`. -/
theorem trace_dominance_stable {k deg : ℕ} {ρ a err_id : ℝ}
    (hρ : 0 < ρ) (ha : a ≠ 0)
    (ι : Fin k → ℂ) (hι : ∀ s, ‖ι s‖ ≤ ρ)
    (c : Fin k → ℕ → ℂ) (rem : ℕ → ℂ)
    (h_err : err_id + ∑ s : Fin k, ‖c s deg‖ < |a| / 2)
    (h_rem : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ‖rem n‖ ≤ (err_id + ε) * ρ ^ n * (n : ℝ) ^ deg)
    (u : ℕ → ℝ)
    (hu : ∀ n : ℕ, (u n : ℂ) =
      (a : ℂ) * (ρ : ℂ) ^ n * (n : ℂ) ^ deg + rem n +
        ∑ s : Fin k, (ι s) ^ n * ∑ j ∈ Finset.range (deg + 1), c s j * (n : ℂ) ^ j) :
    RegularSigns.Stable u ∧
      (0 < a → RegularSigns.Margin ρ deg u) ∧
      (a < 0 → RegularSigns.Margin ρ deg (fun n => -u n)) ∧
      ∃ N, ∀ n ≥ N, RegularSigns.sign (u n) = RegularSigns.sign a := by
  obtain ⟨N, _, hN⟩ := trace_dominance hρ ha ι hι c rem h_err h_rem u hu
  have hst : RegularSigns.Stable u := by
    rcases ha.lt_or_gt with ha_neg | ha_pos
    · exact ⟨N, .inr (.inr fun n hn => (hN n hn).2.1.mpr ha_neg)⟩
    · exact ⟨N, .inl fun n hn => (hN n hn).1.mpr ha_pos⟩
  refine ⟨hst, ?_, ?_, ?_⟩
  · intro ha_pos
    refine ⟨|a| / 4, by positivity, N, fun n hn => ?_⟩
    have hpos := (hN n hn).1.mpr ha_pos
    have hlo := (hN n hn).2.2.1
    rw [abs_of_pos hpos] at hlo
    simpa only [RegularSigns.monomial, mul_assoc] using hlo
  · intro ha_neg
    refine ⟨|a| / 4, by positivity, N, fun n hn => ?_⟩
    have hneg := (hN n hn).2.1.mpr ha_neg
    have hlo := (hN n hn).2.2.1
    rw [abs_of_neg hneg] at hlo
    simpa only [RegularSigns.monomial, mul_assoc] using hlo
  · refine ⟨N, fun n hn => ?_⟩
    rcases ha.lt_or_gt with ha_neg | ha_pos
    · have hneg := (hN n hn).2.1.mpr ha_neg
      simp [RegularSigns.sign, hneg, ha_neg]
    · have hpos := (hN n hn).1.mpr ha_pos
      simp [RegularSigns.sign, not_lt.mpr hpos.le, hpos.ne',
        not_lt.mpr ha_pos.le, ha_pos.ne']

/-- Rational-valued specialization of `trace_dominance` (for trace sequences `u : ℕ → ℚ`). -/
theorem trace_dominance_rat {k deg : ℕ} {ρ a err_id : ℝ}
    (hρ : 0 < ρ) (ha : a ≠ 0)
    (ι : Fin k → ℂ) (hι : ∀ s, ‖ι s‖ ≤ ρ)
    (c : Fin k → ℕ → ℂ) (rem : ℕ → ℂ)
    (h_err : err_id + ∑ s : Fin k, ‖c s deg‖ < |a| / 2)
    (h_rem : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ‖rem n‖ ≤ (err_id + ε) * ρ ^ n * (n : ℝ) ^ deg)
    (u : ℕ → ℚ)
    (hu : ∀ n : ℕ, ((u n : ℝ) : ℂ) =
      (a : ℂ) * (ρ : ℂ) ^ n * (n : ℂ) ^ deg + rem n +
        ∑ s : Fin k, (ι s) ^ n * ∑ j ∈ Finset.range (deg + 1), c s j * (n : ℂ) ^ j) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N,
      (0 < u n ↔ 0 < a) ∧
      (u n < 0 ↔ a < 0) ∧
      (|a| / 4) * ρ ^ n * (n : ℝ) ^ deg ≤ |(u n : ℝ)| ∧
      |(u n : ℝ)| ≤ (2 * |a|) * ρ ^ n * (n : ℝ) ^ deg := by
  obtain ⟨N, hN1, hN⟩ :=
    trace_dominance hρ ha ι hι c rem h_err h_rem (fun n => (u n : ℝ)) hu
  refine ⟨N, hN1, fun n hn => ?_⟩
  obtain ⟨hpos, hneg, hlo, hhi⟩ := hN n hn
  exact ⟨by simpa only [Rat.cast_pos] using hpos,
    by simpa only [Rat.cast_lt_zero] using hneg, hlo, hhi⟩

end TraceDominance

end

end SLC.Routes.RationalRecurrence
