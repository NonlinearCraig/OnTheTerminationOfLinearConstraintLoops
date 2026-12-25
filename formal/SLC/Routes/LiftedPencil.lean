import SLC.Routes.RationalRecurrence
import SLC.Routes.CertRational

/-!
# Homogenized Lifted Nonnegative Pencil and Rational Denominator Clearing

This module formalizes the Appendix A.2 homogenized nonnegative equation pencil
$P_{\mathrm{eq}}(z)$ (`field-certificates.tex`, eq. (243)):
$$(A + B S)(x^+ - x^-) - s - c \tau = 0, \qquad (S - 1)\tau = 0$$
with zero slacks deleted on `zeroFace : Fin r → Bool`, together with:

1. Retained coordinate indexing `kRetained`, `retainedEquiv`, `liftedA`, `liftedB`,
   `liftedPencil`, and `liftedTestMat`.
2. Forward lifting (`lift_mixed_run`, `lift_grid_run`, plus `Separations.Over ℚ` and
   `Grid.OnGrid` specializations) from rational/grid infinite executions into positive
   solutions of `liftedPencil P zeroFace` with divergent partial sums.
3. Backward recovery (`recover_mixed_run`, `recover_grid_run`) from an eventually
   strictly positive solution of `liftedPencil P zeroFace` with stable test signs
   back to a rational/common-grid execution stabilizing all tests in `F`.
4. General rational denominator clearing (`clear_rat_mixed`, `clear_rat_edge`) from
   arbitrary rational linear maps `A, B` and thresholds `c` to integer `Rows d r`.
-/

namespace SLC.Routes.LiftedPencil

open Finset Matrix Polynomial
open SLC.Covers SLC.RegularSigns SLC.RationalStabilization SLC.Routes.RationalRecurrence

noncomputable section

section RetainedIndexing

variable {d r : ℕ}

/-- Indices of retained positive slack coordinates (`zeroFace i = false`). -/
abbrev PosSlackIdx (zeroFace : Fin r → Bool) := {i : Fin r // zeroFace i = false}

/-- Total number of retained nonnegative coordinates: `τ`, `x^+`, `x^-`, and retained slacks. -/
def kRetained (d : ℕ) {r : ℕ} (zeroFace : Fin r → Bool) : ℕ :=
  1 + 2 * d + Fintype.card (PosSlackIdx zeroFace)

theorem kRetained_pos (d : ℕ) {r : ℕ} (zeroFace : Fin r → Bool) :
    0 < kRetained d zeroFace := by
  unfold kRetained
  omega

/-- Bijection between `Unit ⊕ (Bool × Fin d) ⊕ PosSlackIdx zeroFace` and
`Fin (kRetained d zeroFace)`, placing `τ` (`.inl ()`) at index `0`. -/
def retainedEquiv (d : ℕ) {r : ℕ} (zeroFace : Fin r → Bool) :
    Unit ⊕ (Bool × Fin d) ⊕ PosSlackIdx zeroFace ≃ Fin (kRetained d zeroFace) where
  toFun
    | .inl () => ⟨0, kRetained_pos d zeroFace⟩
    | .inr (.inl (true, j)) => ⟨1 + j.val, by unfold kRetained; omega⟩
    | .inr (.inl (false, j)) => ⟨1 + d + j.val, by unfold kRetained; omega⟩
    | .inr (.inr i) =>
        ⟨1 + 2 * d + (Fintype.equivFin (PosSlackIdx zeroFace) i).val, by
          unfold kRetained
          have hi := (Fintype.equivFin (PosSlackIdx zeroFace) i).isLt
          omega⟩
  invFun k :=
    if h0 : k.val = 0 then .inl ()
    else if h1 : k.val < 1 + d then .inr (.inl (true, ⟨k.val - 1, by omega⟩))
    else if h2 : k.val < 1 + 2 * d then .inr (.inl (false, ⟨k.val - (1 + d), by omega⟩))
    else
      .inr (.inr ((Fintype.equivFin (PosSlackIdx zeroFace)).symm
        ⟨k.val - (1 + 2 * d), by
          have hk := k.isLt
          unfold kRetained at hk
          omega⟩))
  left_inv p := by
    rcases p with ⟨⟩ | ⟨⟨b, j⟩ | i⟩
    · simp
    · cases b
      · dsimp
        rw [dif_neg (by omega), dif_neg (by omega), dif_pos (by omega)]
        simp only [Nat.add_sub_cancel_left, Fin.eta]
      · dsimp
        rw [dif_neg (by omega), dif_pos (by omega)]
        simp only [Nat.add_sub_cancel_left, Fin.eta]
    · dsimp
      have hi := (Fintype.equivFin (PosSlackIdx zeroFace) i).isLt
      rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)]
      simp only [Nat.add_sub_cancel_left, Fin.eta, Equiv.symm_apply_apply]
  right_inv k := by
    dsimp
    split_ifs with h0 h1 h2
    · ext; exact h0.symm
    · ext; dsimp; omega
    · ext; dsimp; omega
    · ext; dsimp
      have hk := k.isLt
      unfold kRetained at hk
      rw [Equiv.apply_symm_apply]
      dsimp
      omega

/-- Scale coordinate index `0 : Fin (kRetained d zeroFace)`. -/
def scaleIdx (d : ℕ) {r : ℕ} (zeroFace : Fin r → Bool) : Fin (kRetained d zeroFace) :=
  ⟨0, kRetained_pos d zeroFace⟩

/-- Positive split variable coordinate index for `j : Fin d`. -/
def posVarIdx {r : ℕ} (zeroFace : Fin r → Bool) (j : Fin d) :
    Fin (kRetained d zeroFace) :=
  retainedEquiv d zeroFace (.inr (.inl (true, j)))

/-- Negative split variable coordinate index for `j : Fin d`. -/
def negVarIdx {r : ℕ} (zeroFace : Fin r → Bool) (j : Fin d) :
    Fin (kRetained d zeroFace) :=
  retainedEquiv d zeroFace (.inr (.inl (false, j)))

/-- Retained slack coordinate index for `i : PosSlackIdx zeroFace`. -/
def slackIdx {d r : ℕ} {zeroFace : Fin r → Bool} (i : PosSlackIdx zeroFace) :
    Fin (kRetained d zeroFace) :=
  retainedEquiv d zeroFace (.inr (.inr i))

@[simp]
theorem retainedEquiv_inl (d : ℕ) {r : ℕ} (zeroFace : Fin r → Bool) :
    retainedEquiv d zeroFace (.inl ()) = ⟨0, kRetained_pos d zeroFace⟩ := rfl

@[simp]
theorem retainedEquiv_symm_zero (d : ℕ) {r : ℕ} (zeroFace : Fin r → Bool) :
    (retainedEquiv d zeroFace).symm ⟨0, kRetained_pos d zeroFace⟩ = .inl () := rfl

theorem scaleIdx_eq_zero (d : ℕ) {r : ℕ} (zeroFace : Fin r → Bool) :
    scaleIdx d zeroFace = ⟨0, kRetained_pos d zeroFace⟩ := rfl

end RetainedIndexing

section LiftedMatrices

variable {d r : ℕ}

private def liftedRowA (P : Rows d r) (zeroFace : Fin r → Bool) (i : Fin r) :
    Unit ⊕ (Bool × Fin d) ⊕ PosSlackIdx zeroFace → ℚ
  | .inl () => -(P.rhs i : ℚ)
  | .inr (.inl (true, j)) => (P.A i j : ℚ)
  | .inr (.inl (false, j)) => -(P.A i j : ℚ)
  | .inr (.inr s) => if s.val = i then -1 else 0

private def liftedRowB (P : Rows d r) (zeroFace : Fin r → Bool) (i : Fin r) :
    Unit ⊕ (Bool × Fin d) ⊕ PosSlackIdx zeroFace → ℚ
  | .inl () => 0
  | .inr (.inl (true, j)) => (P.B i j : ℚ)
  | .inr (.inl (false, j)) => -(P.B i j : ℚ)
  | .inr (.inr _) => 0

/-- Constant-degree matrix `A_eq` of the homogenized lifted nonnegative pencil. -/
def liftedA (P : Rows d r) (zeroFace : Fin r → Bool) :
    Matrix (Fin (1 + r)) (Fin (kRetained d zeroFace)) ℚ :=
  Matrix.of fun k ν =>
    if h0 : k.val = 0 then
      if ν = ⟨0, kRetained_pos d zeroFace⟩ then -1 else 0
    else
      liftedRowA P zeroFace ⟨k.val - 1, by omega⟩ ((retainedEquiv d zeroFace).symm ν)

/-- Shift-degree matrix `B_eq` of the homogenized lifted nonnegative pencil. -/
def liftedB (P : Rows d r) (zeroFace : Fin r → Bool) :
    Matrix (Fin (1 + r)) (Fin (kRetained d zeroFace)) ℚ :=
  Matrix.of fun k ν =>
    if h0 : k.val = 0 then
      if ν = ⟨0, kRetained_pos d zeroFace⟩ then 1 else 0
    else
      liftedRowB P zeroFace ⟨k.val - 1, by omega⟩ ((retainedEquiv d zeroFace).symm ν)

/-- Homogenized nonnegative equation pencil `P_eq(X) = liftedA + liftedB * X`. -/
def liftedPencil (P : Rows d r) (zeroFace : Fin r → Bool) :
    Matrix (Fin (1 + r)) (Fin (kRetained d zeroFace)) ℚ[X] :=
  PencilBasis.pencil (liftedA P zeroFace) (liftedB P zeroFace)

/-- Row `0` of `liftedPencil` is the scale equation `(X - 1) * τ = 0`. -/
theorem liftedPencil_scale_row (P : Rows d r) (zeroFace : Fin r → Bool) :
    ∀ ν : Fin (kRetained d zeroFace),
      liftedPencil P zeroFace 0 ν =
        if ν = ⟨0, kRetained_pos d zeroFace⟩ then Polynomial.X - 1 else 0 := by
  intro ν
  unfold liftedPencil PencilBasis.pencil liftedA liftedB
  simp only [Matrix.of_apply, Fin.val_zero, ↓reduceDIte]
  split_ifs with hν
  · simp only [map_neg, map_one]
    ring
  · simp

private def liftedTestEntry (T : Covers.Test d) {r : ℕ} (zeroFace : Fin r → Bool) :
    Unit ⊕ (Bool × Fin d) ⊕ PosSlackIdx zeroFace → ℚ[X]
  | .inl () => C T.constant
  | .inr (.inl (true, j)) => C (T.source j) + C (T.target j) * X
  | .inr (.inl (false, j)) => -(C (T.source j) + C (T.target j) * X)
  | .inr (.inr _) => 0

/-- Homogenized linear transition test matrix encoding
`T.constant * τ + ∑ j, (C (T.source j) + C (T.target j) * X) * (x^+_j - x^-_j)`. -/
def liftedTestMat (zeroFace : Fin r → Bool) (T : Covers.Test d) :
    Matrix (Fin 1) (Fin (kRetained d zeroFace)) ℚ[X] :=
  Matrix.of fun _ ν => liftedTestEntry T zeroFace ((retainedEquiv d zeroFace).symm ν)

private theorem algebraMap_rat_eq_cast {K : Type} [Field K] [Algebra ℚ K] (q : ℚ) :
    algebraMap ℚ K q = (q : K) :=
  map_ratCast (algebraMap ℚ K) q

/-- Sum decomposition across the retained coordinates `Unit ⊕ (Bool × Fin d) ⊕ PosSlackIdx`. -/
theorem sum_retained {M : Type} [AddCommMonoid M] (d : ℕ) {r : ℕ} (zeroFace : Fin r → Bool)
    (f : Fin (kRetained d zeroFace) → M) :
    (∑ ν : Fin (kRetained d zeroFace), f ν) =
      f ⟨0, kRetained_pos d zeroFace⟩ +
        ((∑ j : Fin d, f (posVarIdx zeroFace j)) +
         (∑ j : Fin d, f (negVarIdx zeroFace j))) +
        ∑ s : PosSlackIdx zeroFace, f (slackIdx s) := by
  rw [← (retainedEquiv d zeroFace).sum_comp]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_unique, Fintype.sum_bool, posVarIdx, negVarIdx, slackIdx]
  rw [show (default : Unit) = () from rfl, retainedEquiv_inl]
  abel

theorem evalPolyMat_pencil {K : Type} [Field K] [Algebra ℚ K] {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℚ) (u : ℕ → Covers.Point K n) (t : ℕ) (k : Fin m) :
    evalPolyMat (PencilBasis.pencil A B) u t k =
      (∑ ν : Fin n, (A k ν : K) * u t ν) + ∑ ν : Fin n, (B k ν : K) * u (t + 1) ν := by
  unfold evalPolyMat PencilBasis.pencil
  rw [← sum_add_distrib]
  refine sum_congr rfl fun ν _ => ?_
  simp only [Matrix.of_apply, evalScalarPoly_add, evalScalarPoly_C, evalScalarPoly_mul,
    evalScalarPoly_X, algebraMap_rat_eq_cast]

theorem evalPolyMat_liftedPencil_scale {K : Type} [Field K] [Algebra ℚ K]
    (P : Rows d r) (zeroFace : Fin r → Bool)
    (u : ℕ → Covers.Point K (kRetained d zeroFace)) (n : ℕ) :
    evalPolyMat (liftedPencil P zeroFace) u n 0 =
      u (n + 1) ⟨0, kRetained_pos d zeroFace⟩ - u n ⟨0, kRetained_pos d zeroFace⟩ := by
  unfold evalPolyMat
  have h0 : ∀ ν : Fin (kRetained d zeroFace),
      evalScalarPoly (liftedPencil P zeroFace 0 ν) (fun t => u t ν) n =
        if ν = ⟨0, kRetained_pos d zeroFace⟩ then
          u (n + 1) ⟨0, kRetained_pos d zeroFace⟩ - u n ⟨0, kRetained_pos d zeroFace⟩
        else 0 := by
    intro ν
    rw [liftedPencil_scale_row]
    split_ifs with hν
    · subst hν
      simp [evalScalarPoly_sub]
    · simp
  simp only [h0, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem evalPolyMat_liftedPencil_row {K : Type} [Field K] [Algebra ℚ K]
    (P : Rows d r) (zeroFace : Fin r → Bool)
    (u : ℕ → Covers.Point K (kRetained d zeroFace)) (n : ℕ) (i : Fin r) :
    evalPolyMat (liftedPencil P zeroFace) u n ⟨1 + i.val, by omega⟩ =
      ((∑ j : Fin d, (P.A i j : K) * (u n (posVarIdx zeroFace j) - u n (negVarIdx zeroFace j))) +
       ∑ j : Fin d, (P.B i j : K) *
         (u (n + 1) (posVarIdx zeroFace j) - u (n + 1) (negVarIdx zeroFace j))) -
      (if hi : zeroFace i = false then u n (slackIdx ⟨i, hi⟩) else 0) -
      (P.rhs i : K) * u n ⟨0, kRetained_pos d zeroFace⟩ := by
  unfold liftedPencil
  rw [evalPolyMat_pencil]
  rw [sum_retained (M := K) d zeroFace, sum_retained (M := K) d zeroFace]
  have hne : (⟨1 + i.val, by omega⟩ : Fin (1 + r)).val ≠ 0 := by dsimp; omega
  have hrow : (⟨(⟨1 + i.val, by omega⟩ : Fin (1 + r)).val - 1, by omega⟩ : Fin r) = i := by
    ext; dsimp; omega
  simp only [liftedA, liftedB, Matrix.of_apply, hne, ↓reduceDIte, hrow,
    ← retainedEquiv_inl d zeroFace, Equiv.symm_apply_apply]
  simp only [posVarIdx, negVarIdx, slackIdx, Equiv.symm_apply_apply, liftedRowA, liftedRowB]
  have hslack :
      (∑ s : PosSlackIdx zeroFace,
        ((if s.val = i then (-1 : ℚ) else 0 : ℚ) : K) *
          u n (retainedEquiv d zeroFace (.inr (.inr s)))) =
        -(if hi : zeroFace i = false then
            u n (retainedEquiv d zeroFace (.inr (.inr ⟨i, hi⟩))) else 0) := by
    by_cases hi : zeroFace i = false
    · rw [dif_pos hi]
      have hite : ∀ s : PosSlackIdx zeroFace,
          ((if s.val = i then (-1 : ℚ) else 0 : ℚ) : K) *
            u n (retainedEquiv d zeroFace (.inr (.inr s))) =
            if s = ⟨i, hi⟩ then
              -u n (retainedEquiv d zeroFace (.inr (.inr ⟨i, hi⟩))) else 0 := by
        intro s
        by_cases hs : s = ⟨i, hi⟩
        · subst hs; simp
        · have hsv : s.val ≠ i := fun h => hs (Subtype.ext h)
          simp [hs, hsv]
      simp only [hite, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [dif_neg hi, neg_zero]
      refine Finset.sum_eq_zero fun s _ => ?_
      have hsv : s.val ≠ i := fun h => hi (h ▸ s.property)
      simp [hsv]
  have hzeroB :
      (∑ s : PosSlackIdx zeroFace,
        ((0 : ℚ) : K) * u (n + 1) (retainedEquiv d zeroFace (.inr (.inr s)))) = 0 := by
    simp
  rw [hslack, hzeroB]
  simp only [Rat.cast_zero, zero_mul, add_zero, Rat.cast_neg, Rat.cast_intCast,
    neg_mul, mul_sub, sum_sub_distrib, Finset.sum_neg_distrib]
  ring

theorem evalPolyMat_liftedPencil_eq_zero_iff {K : Type} [Field K] [Algebra ℚ K]
    (P : Rows d r) (zeroFace : Fin r → Bool)
    (u : ℕ → Covers.Point K (kRetained d zeroFace)) :
    evalPolyMat (liftedPencil P zeroFace) u = 0 ↔
      (∀ n, u (n + 1) ⟨0, kRetained_pos d zeroFace⟩ = u n ⟨0, kRetained_pos d zeroFace⟩) ∧
      (∀ n i,
        ((∑ j : Fin d, (P.A i j : K) * (u n (posVarIdx zeroFace j) - u n (negVarIdx zeroFace j))) +
         ∑ j : Fin d, (P.B i j : K) *
           (u (n + 1) (posVarIdx zeroFace j) - u (n + 1) (negVarIdx zeroFace j))) =
        (P.rhs i : K) * u n ⟨0, kRetained_pos d zeroFace⟩ +
          if hi : zeroFace i = false then u n (slackIdx ⟨i, hi⟩) else 0) := by
  constructor
  · intro h
    constructor
    · intro n
      have h0 := congrFun (congrFun h n) 0
      rw [evalPolyMat_liftedPencil_scale] at h0
      exact sub_eq_zero.mp h0
    · intro n i
      have hi := congrFun (congrFun h n) ⟨1 + i.val, by omega⟩
      rw [evalPolyMat_liftedPencil_row] at hi
      simp only [Pi.zero_apply] at hi
      linear_combination hi
  · rintro ⟨hscale, hrows⟩
    funext n k
    by_cases hk : k.val = 0
    · have hk0 : k = 0 := Fin.ext hk
      rw [hk0, evalPolyMat_liftedPencil_scale, hscale n, sub_self, Pi.zero_apply, Pi.zero_apply]
    · let i : Fin r := ⟨k.val - 1, by omega⟩
      have hki : k = ⟨1 + i.val, by omega⟩ := by ext; dsimp [i]; omega
      rw [hki, evalPolyMat_liftedPencil_row, hrows n i]
      simp [sub_self]

theorem liftedPencil_scale_const {K : Type} [Field K] [Algebra ℚ K]
    (P : Rows d r) (zeroFace : Fin r → Bool)
    {u : ℕ → Covers.Point K (kRetained d zeroFace)}
    (heq : evalPolyMat (liftedPencil P zeroFace) u = 0) (n : ℕ) :
    u n ⟨0, kRetained_pos d zeroFace⟩ = u 0 ⟨0, kRetained_pos d zeroFace⟩ := by
  have hscale := (evalPolyMat_liftedPencil_eq_zero_iff P zeroFace u).mp heq |>.1
  induction n with
  | zero => rfl
  | succ n ih => exact (hscale n).trans ih

theorem evalPolyMat_liftedTestMat {K : Type} [Field K] [Algebra ℚ K]
    (zeroFace : Fin r → Bool) (T : Covers.Test d)
    (u : ℕ → Covers.Point K (kRetained d zeroFace)) (n : ℕ) :
    evalPolyMat (liftedTestMat zeroFace T) u n 0 =
      (T.constant : K) * u n ⟨0, kRetained_pos d zeroFace⟩ +
        ∑ j : Fin d,
          ((T.source j : K) * (u n (posVarIdx zeroFace j) - u n (negVarIdx zeroFace j)) +
           (T.target j : K) * (u (n + 1) (posVarIdx zeroFace j) - u (n + 1) (negVarIdx zeroFace j))) := by
  unfold evalPolyMat
  rw [sum_retained d zeroFace]
  simp only [liftedTestMat, Matrix.of_apply, posVarIdx, negVarIdx, slackIdx,
    ← retainedEquiv_inl d zeroFace, Equiv.symm_apply_apply, liftedTestEntry,
    evalScalarPoly_C, evalScalarPoly_neg, evalScalarPoly_add, evalScalarPoly_mul,
    evalScalarPoly_X, evalScalarPoly_zero, algebraMap_rat_eq_cast, sum_const_zero, add_zero]
  rw [← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  ring

end LiftedMatrices

section ForwardLifting

variable {d r : ℕ}

theorem mixed_false_iff_over (P : Rows d r) (x y : Covers.Point ℚ d) :
    FixedCert.mixed P (fun _ => false) x y ↔ Separations.Over ℚ P x y := by
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, fun i hi => ?_⟩
    simp at hi

theorem grid_false_iff_onGrid (P : Rows d r) (q : ℕ) (x y : Vec d) :
    FixedCert.grid P (fun _ => false) q x y ↔ Grid.OnGrid P q x y := by
  simp [FixedCert.grid, Grid.OnGrid, FixedCert.margin]

private theorem mixed_tail_decomposition (P : Rows d r) (strict : Fin r → Bool)
    {x : ℕ → Covers.Point ℚ d} (run : ∀ n, FixedCert.mixed P strict (x n) (x (n + 1))) :
    ∃ (zeroFace : Fin r → Bool) (N₀ : ℕ),
      let y : ℕ → Covers.Point ℚ d := fun n => x (n + N₀)
      (∀ i, strict i = true → zeroFace i = false) ∧
      (∀ n, FixedCert.mixed P strict (y n) (y (n + 1))) ∧
      (∀ n, FaceEqualities P zeroFace (y n) (y (n + 1))) ∧
      (∀ i, zeroFace i = false → ∀ N, ∃ n ≥ N, 0 < rowSlack P (y n) (y (n + 1)) i) := by
  classical
  let Q (i : Fin r) : Prop := ∀ N, ∃ n ≥ N, 0 < rowSlack P (x n) (x (n + 1)) i
  let zeroFace : Fin r → Bool := fun i => decide (¬ Q i)
  have hstrict : ∀ i, strict i = true → zeroFace i = false := by
    intro i hi
    have hq : Q i := fun N => ⟨N, le_rfl, sub_pos.mpr ((run N).2 i hi)⟩
    exact decide_eq_false (not_not.mpr hq)
  have silent (i : Fin r) : ∃ N, zeroFace i = true →
      ∀ n ≥ N, rowSlack P (x n) (x (n + 1)) i = 0 := by
    by_cases h : Q i
    · exact ⟨0, fun ht => absurd h (of_decide_eq_true ht)⟩
    · have h' : ¬ Q i := h
      unfold Q at h'
      push Not at h'
      obtain ⟨N, hN⟩ := h'
      exact ⟨N, fun _ n hn => le_antisymm (hN n hn) (sub_nonneg.mpr ((run n).1 i))⟩
  choose cut ok using silent
  let N₀ := ∑ i, cut i
  let y (n : ℕ) : Covers.Point ℚ d := x (n + N₀)
  refine ⟨zeroFace, N₀, hstrict, ?_, ?_, ?_⟩
  · intro n
    simpa only [y, show n + 1 + N₀ = n + N₀ + 1 by omega] using run (n + N₀)
  · intro n i hi
    have bd : cut i ≤ N₀ := single_le_sum (fun j _ => Nat.zero_le (cut j)) (mem_univ i)
    have hz := ok i hi (n + N₀) (bd.trans (Nat.le_add_left _ _))
    simpa only [y, rowSlack, sub_eq_zero, show n + 1 + N₀ = n + N₀ + 1 by omega] using hz
  · intro i hi N
    have hq : Q i := by
      by_contra nq
      have ht : zeroFace i = true := decide_eq_true nq
      rw [ht] at hi
      exact absurd hi (by decide)
    obtain ⟨t, ht, pos⟩ := hq (N + N₀)
    refine ⟨t - N₀, by omega, ?_⟩
    have e : t - N₀ + N₀ = t := by omega
    have e1 : t - N₀ + 1 + N₀ = t + 1 := by omega
    dsimp only [y, rowSlack]
    rw [e, e1]
    exact pos

private def liftPoint (P : Rows d r) (zeroFace : Fin r → Bool)
    (y : ℕ → Covers.Point ℚ d) (n : ℕ) : Covers.Point ℚ (kRetained d zeroFace) :=
  fun ν => match (retainedEquiv d zeroFace).symm ν with
    | .inl () => 1
    | .inr (.inl (true, j)) => max (y n j) 0 + 1
    | .inr (.inl (false, j)) => max (-y n j) 0 + 1
    | .inr (.inr i) => rowSlack P (y n) (y (n + 1)) i.val

private theorem liftPoint_diff (P : Rows d r) (zeroFace : Fin r → Bool)
    (y : ℕ → Covers.Point ℚ d) (n : ℕ) (j : Fin d) :
    liftPoint P zeroFace y n (posVarIdx zeroFace j) -
      liftPoint P zeroFace y n (negVarIdx zeroFace j) = y n j := by
  simp only [liftPoint, posVarIdx, negVarIdx, Equiv.symm_apply_apply]
  rcases le_total 0 (y n j) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring

private theorem liftPoint_eq_zero (P : Rows d r) (zeroFace : Fin r → Bool)
    (y : ℕ → Covers.Point ℚ d)
    (hface : ∀ n, FaceEqualities P zeroFace (y n) (y (n + 1))) :
    evalPolyMat (liftedPencil P zeroFace) (liftPoint P zeroFace y) = 0 := by
  rw [evalPolyMat_liftedPencil_eq_zero_iff]
  constructor
  · intro n
    simp [liftPoint]
  · intro n i
    simp only [liftPoint_diff]
    simp only [liftPoint, slackIdx, ← retainedEquiv_inl d zeroFace,
      Equiv.symm_apply_apply, mul_one]
    by_cases hi : zeroFace i = false
    · rw [dif_pos hi]
      unfold rowSlack
      ring
    · rw [dif_neg hi, add_zero]
      have htrue : zeroFace i = true := Bool.eq_true_of_not_eq_false hi
      exact hface n i htrue

private theorem not_boundedSum_of_often_ge {f : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hnn : ∀ n, 0 ≤ f n) (hoften : ∀ N, ∃ n ≥ N, c ≤ f n) :
    ¬ RegularSigns.Polynomial.BoundedSum f := by
  rintro ⟨C, hC⟩
  have step : ∀ k : ℕ, ∃ N : ℕ, (k : ℝ) * c ≤ ∑ t ∈ range N, f t := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      obtain ⟨N₀, hN₀⟩ := ih
      obtain ⟨n, hn, hfn⟩ := hoften N₀
      refine ⟨n + 1, ?_⟩
      have hle : ∑ t ∈ range N₀, f t ≤ ∑ t ∈ range n, f t :=
        sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun t _ _ => hnn t
      rw [sum_range_succ, Nat.cast_succ, add_mul, one_mul]
      exact add_le_add (hN₀.trans hle) hfn
  obtain ⟨k, hk⟩ := exists_nat_gt (C / c)
  obtain ⟨N, hN⟩ := step k
  have hlt : C < (k : ℝ) * c := (div_lt_iff₀ hc).mp hk
  exact hlt.not_ge (hN.trans (hC N))

/-- Forward lifting of a rational mixed run `FixedCert.mixed P strict` into a
nonnegative infinitely-often-positive solution of `liftedPencil P zeroFace`. -/
theorem lift_mixed_run (P : Rows d r) (strict : Fin r → Bool)
    (nt : Nontermination (FixedCert.mixed P strict)) :
    ∃ (zeroFace : Fin r → Bool) (u : ℕ → Covers.Point ℚ (kRetained d zeroFace)),
      (∀ i : Fin r, strict i = true → zeroFace i = false) ∧
      evalPolyMat (liftedPencil P zeroFace) u = 0 ∧
      (∀ n, u n ⟨0, kRetained_pos d zeroFace⟩ = 1) ∧
      (∀ n ν, 0 ≤ u n ν) ∧
      (∀ ν N, ∃ n ≥ N, 0 < u n ν) ∧
      ¬ RegularSigns.Polynomial.BoundedSum (fun n => (u n ⟨0, kRetained_pos d zeroFace⟩ : ℝ)) ∧
      (∀ (b : Bool) (j : Fin d),
        ¬ RegularSigns.Polynomial.BoundedSum
          (fun n => (u n (retainedEquiv d zeroFace (.inr (.inl (b, j)))) : ℝ))) := by
  obtain ⟨_, x, _, hx⟩ := nt
  obtain ⟨zeroFace, N₀, hstrict, hmixed, hface, hoften⟩ := mixed_tail_decomposition P strict hx
  let y : ℕ → Covers.Point ℚ d := fun n => x (n + N₀)
  let u := liftPoint P zeroFace y
  have hnn : ∀ n ν, 0 ≤ u n ν := by
    intro n ν
    dsimp only [u, liftPoint]
    rcases (retainedEquiv d zeroFace).symm ν with ⟨⟩ | ⟨⟨b, j⟩ | i⟩
    · exact zero_le_one
    · cases b <;> exact add_nonneg (le_max_right _ _) zero_le_one
    · exact sub_nonneg.mpr ((hmixed n).1 i.val)
  have hpos : ∀ ν N, ∃ n ≥ N, 0 < u n ν := by
    intro ν N
    dsimp only [u, liftPoint]
    rcases h : (retainedEquiv d zeroFace).symm ν with ⟨⟩ | ⟨⟨b, j⟩ | i⟩
    · exact ⟨N, le_rfl, by simp⟩
    · refine ⟨N, le_rfl, ?_⟩
      cases b <;> exact add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
    · obtain ⟨n, hn, hlt⟩ := hoften i.val i.property N
      exact ⟨n, hn, hlt⟩
  have hdiv_scale :
      ¬ RegularSigns.Polynomial.BoundedSum
        (fun n => (u n ⟨0, kRetained_pos d zeroFace⟩ : ℝ)) := by
    refine not_boundedSum_of_often_ge zero_lt_one (fun n => by exact_mod_cast hnn n _) ?_
    intro N
    refine ⟨N, le_rfl, ?_⟩
    have h1 : u N ⟨0, kRetained_pos d zeroFace⟩ = 1 := by simp [u, liftPoint]
    rw [h1, Rat.cast_one]
  have hdiv_var : ∀ (b : Bool) (j : Fin d),
      ¬ RegularSigns.Polynomial.BoundedSum
        (fun n => (u n (retainedEquiv d zeroFace (.inr (.inl (b, j)))) : ℝ)) := by
    intro b j
    refine not_boundedSum_of_often_ge zero_lt_one (fun n => by exact_mod_cast hnn n _) ?_
    intro N
    refine ⟨N, le_rfl, ?_⟩
    have hge : (1 : ℚ) ≤ u N (retainedEquiv d zeroFace (.inr (.inl (b, j)))) := by
      dsimp only [u, liftPoint]
      rw [Equiv.symm_apply_apply]
      cases b <;> exact le_add_of_nonneg_of_le (le_max_right _ _) le_rfl
    exact_mod_cast hge
  refine ⟨zeroFace, u, hstrict, ?_, ?_, hnn, hpos, hdiv_scale, hdiv_var⟩
  · exact liftPoint_eq_zero P zeroFace y hface
  · intro n
    simp [u, liftPoint]

/-- Forward lifting specialized to weak `Separations.Over ℚ P` runs. -/
theorem lift_over_run (P : Rows d r) (nt : Nontermination (Separations.Over ℚ P)) :
    ∃ (zeroFace : Fin r → Bool) (u : ℕ → Covers.Point ℚ (kRetained d zeroFace)),
      evalPolyMat (liftedPencil P zeroFace) u = 0 ∧
      (∀ n, u n ⟨0, kRetained_pos d zeroFace⟩ = 1) ∧
      (∀ n ν, 0 ≤ u n ν) ∧
      (∀ ν N, ∃ n ≥ N, 0 < u n ν) ∧
      ¬ RegularSigns.Polynomial.BoundedSum (fun n => (u n ⟨0, kRetained_pos d zeroFace⟩ : ℝ)) ∧
      (∀ (b : Bool) (j : Fin d),
        ¬ RegularSigns.Polynomial.BoundedSum
          (fun n => (u n (retainedEquiv d zeroFace (.inr (.inl (b, j)))) : ℝ))) := by
  obtain ⟨z, x, hx0, hx⟩ := nt
  have nt_mixed : Nontermination (FixedCert.mixed P (fun _ => false)) :=
    ⟨z, x, hx0, fun n => (mixed_false_iff_over P (x n) (x (n + 1))).mpr (hx n)⟩
  obtain ⟨zeroFace, u, _, heq, htau, hnn, hpos, hds, hdv⟩ := lift_mixed_run P _ nt_mixed
  exact ⟨zeroFace, u, heq, htau, hnn, hpos, hds, hdv⟩

private def liftGridNum (P : Rows d r) (zeroFace : Fin r → Bool) (q : ℕ)
    (w : ℕ → Vec d) (n : ℕ) : Fin (kRetained d zeroFace) → ℤ :=
  fun ν => match (retainedEquiv d zeroFace).symm ν with
    | .inl () => (q : ℤ)
    | .inr (.inl (true, j)) => max (w n j) 0 + (q : ℤ)
    | .inr (.inl (false, j)) => max (-w n j) 0 + (q : ℤ)
    | .inr (.inr i) => P.lhs i.val (w n, w (n + 1)) - (q : ℤ) * P.rhs i.val

private theorem liftGridNum_correct (P : Rows d r) (zeroFace : Fin r → Bool) {q : ℕ} (hq : 0 < q)
    (w : ℕ → Vec d) (n : ℕ) (ν : Fin (kRetained d zeroFace)) :
    liftPoint P zeroFace (fun t j => (w t j : ℚ) / q) n ν =
      (liftGridNum P zeroFace q w n ν : ℚ) / q := by
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  have hq0 : (q : ℚ) ≠ 0 := hq'.ne'
  dsimp only [liftPoint, liftGridNum]
  rcases (retainedEquiv d zeroFace).symm ν with ⟨⟩ | ⟨⟨b, j⟩ | i⟩
  · simp [hq0]
  · cases b
    · rcases le_total 0 (-w n j) with h | h
      · have hqle : (0 : ℚ) ≤ -(w n j : ℚ) / q :=
          div_nonneg (by exact_mod_cast h) hq'.le
        dsimp only
        rw [← neg_div, max_eq_left hqle, max_eq_left h]
        push_cast
        field_simp
      · have hqle : -(w n j : ℚ) / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hq'.le
        dsimp only
        rw [← neg_div, max_eq_right hqle, max_eq_right h, zero_add, zero_add]
        push_cast
        simp [hq0]
    · rcases le_total 0 (w n j) with h | h
      · have hqle : (0 : ℚ) ≤ (w n j : ℚ) / q := div_nonneg (by exact_mod_cast h) hq'.le
        dsimp only
        rw [max_eq_left hqle, max_eq_left h]
        push_cast
        field_simp
      · have hqle : (w n j : ℚ) / q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by exact_mod_cast h) hq'.le
        dsimp only
        rw [max_eq_right hqle, max_eq_right h, zero_add, zero_add]
        push_cast
        simp [hq0]
  · unfold rowSlack
    dsimp only
    rw [P.lhs_eq]
    push_cast
    rw [eq_div_iff hq0, sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    have hmul : ∀ (a : ℤ) (b : ℤ), ((a : ℚ) * ((b : ℚ) / q)) * q = (a : ℚ) * (b : ℚ) := by
      intro a b
      rw [mul_assoc, div_mul_cancel₀ _ hq0]
    simp only [hmul]
    ring

/-- Forward lifting of a common-grid run `FixedCert.grid P strict q` into a
rational solution `u n ν = z n ν / q` of `liftedPencil P zeroFace` where every
retained coordinate (including all retained slacks) has divergent partial sums. -/
theorem lift_grid_run (P : Rows d r) (strict : Fin r → Bool) {q : ℕ} (hq : 0 < q)
    (nt : Nontermination (FixedCert.grid P strict q)) :
    ∃ (zeroFace : Fin r → Bool) (u : ℕ → Covers.Point ℚ (kRetained d zeroFace))
      (z : ℕ → Fin (kRetained d zeroFace) → ℤ),
      (∀ i : Fin r, strict i = true → zeroFace i = false) ∧
      evalPolyMat (liftedPencil P zeroFace) u = 0 ∧
      (∀ n, u n ⟨0, kRetained_pos d zeroFace⟩ = 1) ∧
      (∀ n ν, 0 ≤ u n ν) ∧
      (∀ ν N, ∃ n ≥ N, 0 < u n ν) ∧
      (∀ n ν, u n ν = (z n ν : ℚ) / q) ∧
      (∀ ν : Fin (kRetained d zeroFace),
        ¬ RegularSigns.Polynomial.BoundedSum (fun n => (u n ν : ℝ))) := by
  obtain ⟨_, w, _, hw⟩ := nt
  let x : ℕ → Covers.Point ℚ d := fun n j => (w n j : ℚ) / q
  have hx : ∀ n, FixedCert.mixed P strict (x n) (x (n + 1)) :=
    fun n => (FixedCert.grid_iff P strict hq (w n) (w (n + 1))).mp (hw n)
  obtain ⟨zeroFace, N₀, hstrict, hmixed, hface, hoften⟩ := mixed_tail_decomposition P strict hx
  let w' : ℕ → Vec d := fun n => w (n + N₀)
  let y : ℕ → Covers.Point ℚ d := fun n j => (w' n j : ℚ) / q
  let u := liftPoint P zeroFace y
  let z := liftGridNum P zeroFace q w'
  have hy_eq : ∀ n, y n = x (n + N₀) := fun _ => rfl
  have hmixed' : ∀ n, FixedCert.mixed P strict (y n) (y (n + 1)) := fun n => by
    simpa only [hy_eq] using hmixed n
  have hface' : ∀ n, FaceEqualities P zeroFace (y n) (y (n + 1)) := fun n => by
    simpa only [hy_eq] using hface n
  have hnn : ∀ n ν, 0 ≤ u n ν := by
    intro n ν
    dsimp only [u, liftPoint]
    rcases (retainedEquiv d zeroFace).symm ν with ⟨⟩ | ⟨⟨b, j⟩ | i⟩
    · exact zero_le_one
    · cases b <;> exact add_nonneg (le_max_right _ _) zero_le_one
    · exact sub_nonneg.mpr ((hmixed' n).1 i.val)
  have hpos : ∀ ν N, ∃ n ≥ N, 0 < u n ν := by
    intro ν N
    dsimp only [u, liftPoint]
    rcases h : (retainedEquiv d zeroFace).symm ν with ⟨⟩ | ⟨⟨b, j⟩ | i⟩
    · exact ⟨N, le_rfl, by simp⟩
    · refine ⟨N, le_rfl, ?_⟩
      cases b <;> exact add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
    · obtain ⟨n, hn, hlt⟩ := hoften i.val i.property N
      exact ⟨n, hn, by simpa [hy_eq] using hlt⟩
  have huz : ∀ n ν, u n ν = (z n ν : ℚ) / q := by
    intro n ν
    exact liftGridNum_correct P zeroFace hq w' n ν
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hdiv : ∀ ν : Fin (kRetained d zeroFace),
      ¬ RegularSigns.Polynomial.BoundedSum (fun n => (u n ν : ℝ)) := by
    intro ν
    refine not_boundedSum_of_often_ge (one_div_pos.mpr hqR)
      (fun n => by exact_mod_cast hnn n ν) ?_
    intro N
    obtain ⟨n, hn, hlt⟩ := hpos ν N
    refine ⟨n, hn, ?_⟩
    rw [huz n ν] at hlt
    have hz_pos : (0 : ℤ) < z n ν := by
      have hq' : (0 : ℚ) < q := by exact_mod_cast hq
      exact_mod_cast (div_pos_iff_of_pos_right hq').mp hlt
    have hz_ge : (1 : ℚ) ≤ (z n ν : ℚ) := by exact_mod_cast hz_pos
    have hq_ge : (1 : ℚ) / q ≤ u n ν := by
      rw [huz n ν]
      exact div_le_div_of_nonneg_right hz_ge (by exact_mod_cast hq.le)
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using
      (Rat.cast_le (K := ℝ)).mpr hq_ge
  refine ⟨zeroFace, u, z, hstrict, ?_, ?_, hnn, hpos, huz, hdiv⟩
  · exact liftPoint_eq_zero P zeroFace y hface'
  · intro n
    simp [u, liftPoint]

/-- Forward lifting specialized to `Grid.OnGrid P q`. -/
theorem lift_onGrid_run (P : Rows d r) {q : ℕ} (hq : 0 < q)
    (nt : Nontermination (Grid.OnGrid P q)) :
    ∃ (zeroFace : Fin r → Bool) (u : ℕ → Covers.Point ℚ (kRetained d zeroFace))
      (z : ℕ → Fin (kRetained d zeroFace) → ℤ),
      evalPolyMat (liftedPencil P zeroFace) u = 0 ∧
      (∀ n, u n ⟨0, kRetained_pos d zeroFace⟩ = 1) ∧
      (∀ n ν, 0 ≤ u n ν) ∧
      (∀ ν N, ∃ n ≥ N, 0 < u n ν) ∧
      (∀ n ν, u n ν = (z n ν : ℚ) / q) ∧
      (∀ ν : Fin (kRetained d zeroFace),
        ¬ RegularSigns.Polynomial.BoundedSum (fun n => (u n ν : ℝ))) := by
  obtain ⟨w0, w, hw0, hw⟩ := nt
  have nt_grid : Nontermination (FixedCert.grid P (fun _ => false) q) :=
    ⟨w0, w, hw0, fun n => (grid_false_iff_onGrid P q (w n) (w (n + 1))).mpr (hw n)⟩
  obtain ⟨zeroFace, u, z, _, heq, htau, hnn, hpos, huz, hdiv⟩ := lift_grid_run P _ hq nt_grid
  exact ⟨zeroFace, u, z, heq, htau, hnn, hpos, huz, hdiv⟩

end ForwardLifting

section BackwardRecovery

variable {d r m : ℕ}

private theorem sign_mul_pos {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {a b : K} (ha : 0 < a) : RegularSigns.sign (a * b) = RegularSigns.sign b := by
  unfold RegularSigns.sign
  rcases lt_trichotomy b 0 with hb | rfl | hb
  · have hab : a * b < 0 := mul_neg_of_pos_of_neg ha hb
    simp [hb, hab]
  · simp
  · have hab : 0 < a * b := mul_pos ha hb
    simp [hb.not_gt, hb.ne', hab.not_gt, hab.ne']

/-- Canonical recovered rational trajectory `(x^+_{n + N₀} - x^-_{n + N₀}) / τ₀`. -/
def recoveredPoint (zeroFace : Fin r → Bool)
    (u : ℕ → Covers.Point ℚ (kRetained d zeroFace)) (N₀ : ℕ) (n : ℕ) : Covers.Point ℚ d :=
  fun j =>
    (u (n + N₀) (posVarIdx zeroFace j) - u (n + N₀) (negVarIdx zeroFace j)) /
      u N₀ ⟨0, kRetained_pos d zeroFace⟩

private theorem recover_mixed_run_at (P : Rows d r) (strict : Fin r → Bool)
    (zeroFace : Fin r → Bool) (hstrict : ∀ i, strict i = true → zeroFace i = false)
    (u : ℕ → Covers.Point ℚ (kRetained d zeroFace)) (N₀ : ℕ)
    (heq : evalPolyMat (liftedPencil P zeroFace) u = 0)
    (hpos : ∀ n ≥ N₀, ∀ ν, 0 < u n ν)
    (F : Fin m → Covers.Test d)
    (hst : ∀ l : Fin m, RegularSigns.Stable
      (fun n => (evalPolyMat (K := ℚ) (liftedTestMat zeroFace (F l)) u n 0 : ℝ))) :
    let τ₀ : ℚ := u N₀ ⟨0, kRetained_pos d zeroFace⟩
    let x := recoveredPoint zeroFace u N₀
    0 < τ₀ ∧
    (∀ n, u n ⟨0, kRetained_pos d zeroFace⟩ = τ₀) ∧
    (∀ n, FixedCert.mixed P strict (x n) (x (n + 1))) ∧
    (∀ n, Separations.Over ℚ P (x n) (x (n + 1))) ∧
    (∀ n, FaceEqualities P zeroFace (x n) (x (n + 1))) ∧
    (∀ n i, zeroFace i = false →
      (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * x n j) + ∑ j, (P.B i j : ℚ) * x (n + 1) j) ∧
    ∃ N_s : ℕ, ∀ l : Fin m, ∀ n ≥ N_s,
      (F l).sign (x n) (x (n + 1)) = (F l).sign (x N_s) (x (N_s + 1)) := by
  let τ₀ : ℚ := u N₀ ⟨0, kRetained_pos d zeroFace⟩
  have hτ_pos : 0 < τ₀ := hpos N₀ le_rfl ⟨0, kRetained_pos d zeroFace⟩
  have hτ_const : ∀ n, u n ⟨0, kRetained_pos d zeroFace⟩ = τ₀ := fun n =>
    (liftedPencil_scale_const P zeroFace heq n).trans
      (liftedPencil_scale_const P zeroFace heq N₀).symm
  let x : ℕ → Covers.Point ℚ d := recoveredPoint zeroFace u N₀
  have hrow_sys := (evalPolyMat_liftedPencil_eq_zero_iff P zeroFace u).mp heq |>.2
  have hrow_eval : ∀ n i,
      (∑ j, (P.A i j : ℚ) * x n j) + ∑ j, (P.B i j : ℚ) * x (n + 1) j =
        (P.rhs i : ℚ) +
          (if hi : zeroFace i = false then u (n + N₀) (slackIdx ⟨i, hi⟩) else 0) / τ₀ := by
    intro n i
    have hi := hrow_sys (n + N₀) i
    rw [hτ_const (n + N₀), show n + N₀ + 1 = n + 1 + N₀ by omega] at hi
    have hmul :
        τ₀ * ((∑ j, (P.A i j : ℚ) * x n j) + ∑ j, (P.B i j : ℚ) * x (n + 1) j) =
          τ₀ * (P.rhs i : ℚ) +
            (if hi : zeroFace i = false then u (n + N₀) (slackIdx ⟨i, hi⟩) else 0) := by
      have hx_mul : ∀ t j, τ₀ * x t j =
          u (t + N₀) (posVarIdx zeroFace j) - u (t + N₀) (negVarIdx zeroFace j) := by
        intro t j
        dsimp only [x, recoveredPoint]
        exact mul_div_cancel₀ _ hτ_pos.ne'
      simp only [mul_add, Finset.mul_sum]
      conv_lhs =>
        arg 1
        arg 2
        ext j
        rw [mul_left_comm, hx_mul]
      conv_lhs =>
        arg 2
        arg 2
        ext j
        rw [mul_left_comm, hx_mul]
      rw [hi, mul_comm (P.rhs i : ℚ) τ₀]
    have hdiv := congrArg (· / τ₀) hmul
    rw [mul_div_cancel_left₀ _ hτ_pos.ne', add_div, mul_div_cancel_left₀ _ hτ_pos.ne'] at hdiv
    exact hdiv
  have hface : ∀ n, FaceEqualities P zeroFace (x n) (x (n + 1)) := by
    intro n i hi
    rw [hrow_eval n i, dif_neg (by simp [hi]), zero_div, add_zero]
  have hstrict_pos : ∀ n i, zeroFace i = false →
      (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * x n j) + ∑ j, (P.B i j : ℚ) * x (n + 1) j := by
    intro n i hi
    rw [hrow_eval n i, dif_pos hi]
    exact lt_add_of_pos_right _ (div_pos (hpos (n + N₀) (Nat.le_add_left _ _) _) hτ_pos)
  have hover : ∀ n, Separations.Over ℚ P (x n) (x (n + 1)) := by
    intro n i
    cases hi : zeroFace i with
    | true => exact (hface n i hi).ge
    | false => exact (hstrict_pos n i hi).le
  have hmixed : ∀ n, FixedCert.mixed P strict (x n) (x (n + 1)) :=
    fun n => ⟨hover n, fun i hi => hstrict_pos n i (hstrict i hi)⟩
  have hsigns : ∃ N_s : ℕ, ∀ l : Fin m, ∀ n ≥ N_s,
      (F l).sign (x n) (x (n + 1)) = (F l).sign (x N_s) (x (N_s + 1)) := by
    refine RegularSigns.common_cutoff F fun l => ?_
    obtain ⟨M, hM⟩ := (hst l).sign_constant
    have hsign_eq : ∀ n,
        (F l).sign (x n) (x (n + 1)) =
          RegularSigns.sign
            ((evalPolyMat (K := ℚ) (liftedTestMat zeroFace (F l)) u (n + N₀) 0 : ℚ) : ℝ) := by
      intro n
      have hev :
          τ₀ * RegularSigns.response (K := ℚ) (F l) x n =
            evalPolyMat (K := ℚ) (liftedTestMat zeroFace (F l)) u (n + N₀) 0 := by
        rw [evalPolyMat_liftedTestMat, hτ_const (n + N₀),
          show n + N₀ + 1 = n + 1 + N₀ by omega]
        unfold RegularSigns.response
        simp only [mul_add, Finset.mul_sum]
        have hx_mul : ∀ t j, τ₀ * x t j =
            u (t + N₀) (posVarIdx zeroFace j) - u (t + N₀) (negVarIdx zeroFace j) := by
          intro t j
          dsimp only [x, recoveredPoint]
          exact mul_div_cancel₀ _ hτ_pos.ne'
        congr 1
        · ring
        · refine sum_congr rfl fun j _ => ?_
          calc
            τ₀ * (Rat.cast ((F l).source j) * x n j) +
                τ₀ * (Rat.cast ((F l).target j) * x (n + 1) j)
              = Rat.cast ((F l).source j) * (τ₀ * x n j) +
                  Rat.cast ((F l).target j) * (τ₀ * x (n + 1) j) := by ring
            _ = Rat.cast ((F l).source j) *
                    (u (n + N₀) (posVarIdx zeroFace j) - u (n + N₀) (negVarIdx zeroFace j)) +
                  Rat.cast ((F l).target j) *
                    (u (n + 1 + N₀) (posVarIdx zeroFace j) -
                      u (n + 1 + N₀) (negVarIdx zeroFace j)) := by
                rw [hx_mul n j, hx_mul (n + 1) j]
      have hs1 : (F l).sign (x n) (x (n + 1)) =
          RegularSigns.sign (RegularSigns.response (K := ℚ) (F l) x n) := by
        simp [Covers.Test.sign, RegularSigns.sign, RegularSigns.response]
      have hs2 : RegularSigns.sign (RegularSigns.response (K := ℚ) (F l) x n) =
          RegularSigns.sign (evalPolyMat (K := ℚ) (liftedTestMat zeroFace (F l)) u (n + N₀) 0) := by
        rw [← hev, sign_mul_pos hτ_pos]
      have hs3 : RegularSigns.sign (evalPolyMat (K := ℚ) (liftedTestMat zeroFace (F l)) u (n + N₀) 0) =
          RegularSigns.sign
            ((evalPolyMat (K := ℚ) (liftedTestMat zeroFace (F l)) u (n + N₀) 0 : ℚ) : ℝ) := by
        simp [RegularSigns.sign]
      exact hs1.trans (hs2.trans hs3)
    refine ⟨M, fun n hn => ?_⟩
    rw [hsign_eq n, hsign_eq M]
    exact (hM (n + N₀) (by omega)).trans (hM (M + N₀) (by omega)).symm
  exact ⟨hτ_pos, hτ_const, hmixed, hover, hface, hstrict_pos, hsigns⟩

/-- Backward recovery from a positive solution of `liftedPencil P zeroFace`
with stable test evaluations back to a rational mixed execution `x` stabilizing `F`. -/
theorem recover_mixed_run (P : Rows d r) (strict : Fin r → Bool) (zeroFace : Fin r → Bool)
    (hstrict : ∀ i, strict i = true → zeroFace i = false)
    (u : ℕ → Covers.Point ℚ (kRetained d zeroFace)) (N₀ : ℕ)
    (heq : evalPolyMat (liftedPencil P zeroFace) u = 0)
    (hpos : ∀ n ≥ N₀, ∀ ν, 0 < u n ν)
    (F : Fin m → Covers.Test d)
    (hst : ∀ l : Fin m, RegularSigns.Stable
      (fun n => (evalPolyMat (K := ℚ) (liftedTestMat zeroFace (F l)) u n 0 : ℝ))) :
    (∃ τ₀ : ℚ, 0 < τ₀ ∧ ∀ n, u n ⟨0, kRetained_pos d zeroFace⟩ = τ₀) ∧
    ∃ x : ℕ → Covers.Point ℚ d,
      (∀ n, FixedCert.mixed P strict (x n) (x (n + 1))) ∧
      (∀ n, Separations.Over ℚ P (x n) (x (n + 1))) ∧
      (∀ n, FaceEqualities P zeroFace (x n) (x (n + 1))) ∧
      (∀ n i, zeroFace i = false →
        (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * x n j) + ∑ j, (P.B i j : ℚ) * x (n + 1) j) ∧
      ∃ N_s : ℕ, ∀ l : Fin m, ∀ n ≥ N_s,
        (F l).sign (x n) (x (n + 1)) = (F l).sign (x N_s) (x (N_s + 1)) := by
  obtain ⟨hτ_pos, hτ_const, hmixed, hover, hface, hstrict_pos, hsigns⟩ :=
    recover_mixed_run_at P strict zeroFace hstrict u N₀ heq hpos F hst
  exact ⟨⟨_, hτ_pos, hτ_const⟩, recoveredPoint zeroFace u N₀,
    hmixed, hover, hface, hstrict_pos, hsigns⟩

/-- Backward recovery on a common grid: if `u n ν = z n ν / q`, dividing by the constant
positive scale `z N₀ 0 / q` yields a fixed positive denominator `q' := (z N₀ 0).natAbs`
and an integer trajectory `w : ℕ → Vec d` satisfying `FixedCert.grid P strict q'` and
`Grid.OnGrid P q'` while stabilizing all tests in `F`. -/
theorem recover_grid_run (P : Rows d r) (strict : Fin r → Bool) (zeroFace : Fin r → Bool)
    (hstrict : ∀ i, strict i = true → zeroFace i = false)
    (u : ℕ → Covers.Point ℚ (kRetained d zeroFace)) (N₀ : ℕ)
    (heq : evalPolyMat (liftedPencil P zeroFace) u = 0)
    (hpos : ∀ n ≥ N₀, ∀ ν, 0 < u n ν)
    (hgrid : ∃ (q : ℕ) (z : ℕ → Fin (kRetained d zeroFace) → ℤ),
      0 < q ∧ ∀ n ν, u n ν = (z n ν : ℚ) / q)
    (F : Fin m → Covers.Test d)
    (hst : ∀ l : Fin m, RegularSigns.Stable
      (fun n => (evalPolyMat (K := ℚ) (liftedTestMat zeroFace (F l)) u n 0 : ℝ))) :
    ∃ (q' : ℕ) (w : ℕ → Vec d), 0 < q' ∧
      (∀ n, FixedCert.grid P strict q' (w n) (w (n + 1))) ∧
      (∀ n, Grid.OnGrid P q' (w n) (w (n + 1))) ∧
      let x : ℕ → Covers.Point ℚ d := fun n j => (w n j : ℚ) / q'
      (∀ n, FixedCert.mixed P strict (x n) (x (n + 1))) ∧
      (∀ n, Separations.Over ℚ P (x n) (x (n + 1))) ∧
      (∀ n, FaceEqualities P zeroFace (x n) (x (n + 1))) ∧
      (∀ n i, zeroFace i = false →
        (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * x n j) + ∑ j, (P.B i j : ℚ) * x (n + 1) j) ∧
      ∃ N_s : ℕ, ∀ l : Fin m, ∀ n ≥ N_s,
        (F l).sign (x n) (x (n + 1)) = (F l).sign (x N_s) (x (N_s + 1)) := by
  obtain ⟨q, z, hq, huz⟩ := hgrid
  obtain ⟨hτ_pos, _, hmixed, hover, hface, hstrict_pos, hsigns⟩ :=
    recover_mixed_run_at P strict zeroFace hstrict u N₀ heq hpos F hst
  have hτ_val : u N₀ ⟨0, kRetained_pos d zeroFace⟩ =
      (z N₀ ⟨0, kRetained_pos d zeroFace⟩ : ℚ) / q :=
    huz N₀ ⟨0, kRetained_pos d zeroFace⟩
  have hq_pos : (0 : ℚ) < q := by exact_mod_cast hq
  have hz0_pos : (0 : ℤ) < z N₀ ⟨0, kRetained_pos d zeroFace⟩ := by
    have hdiv_pos : 0 < (z N₀ ⟨0, kRetained_pos d zeroFace⟩ : ℚ) / q := hτ_val ▸ hτ_pos
    exact_mod_cast (div_pos_iff_of_pos_right hq_pos).mp hdiv_pos
  let q' : ℕ := (z N₀ ⟨0, kRetained_pos d zeroFace⟩).natAbs
  have hq'_pos : 0 < q' := Int.natAbs_pos.mpr hz0_pos.ne'
  have hq'_cast : (q' : ℤ) = z N₀ ⟨0, kRetained_pos d zeroFace⟩ :=
    Int.natAbs_of_nonneg hz0_pos.le
  let w : ℕ → Vec d := fun n j =>
    z (n + N₀) (posVarIdx zeroFace j) - z (n + N₀) (negVarIdx zeroFace j)
  have hx_eq : (fun n j => (w n j : ℚ) / q') = recoveredPoint zeroFace u N₀ := by
    funext n j
    dsimp only [w, recoveredPoint]
    rw [huz (n + N₀) (posVarIdx zeroFace j), huz (n + N₀) (negVarIdx zeroFace j), hτ_val]
    have hq'_q : (q' : ℚ) = (z N₀ ⟨0, kRetained_pos d zeroFace⟩ : ℚ) := by
      exact_mod_cast hq'_cast
    rw [hq'_q]
    push_cast
    have hq0 : (q : ℚ) ≠ 0 := hq_pos.ne'
    have hz0 : (z N₀ ⟨0, kRetained_pos d zeroFace⟩ : ℚ) ≠ 0 := by exact_mod_cast hz0_pos.ne'
    field_simp
  have hx_eq_n : ∀ n, (fun j => (w n j : ℚ) / q') = recoveredPoint zeroFace u N₀ n :=
    fun n => congrFun hx_eq n
  have hx_eq_nj : ∀ n j, (w n j : ℚ) / q' = recoveredPoint zeroFace u N₀ n j :=
    fun n j => congrFun (hx_eq_n n) j
  have hmixed' : ∀ n, FixedCert.mixed P strict
      (fun j => (w n j : ℚ) / q') (fun j => (w (n + 1) j : ℚ) / q') := by
    intro n
    rw [hx_eq_n n, hx_eq_n (n + 1)]
    exact hmixed n
  have hw_grid : ∀ n, FixedCert.grid P strict q' (w n) (w (n + 1)) :=
    fun n => (FixedCert.grid_iff P strict hq'_pos (w n) (w (n + 1))).mpr (hmixed' n)
  have hw_onGrid : ∀ n, Grid.OnGrid P q' (w n) (w (n + 1)) := by
    intro n i
    have hi := hw_grid n i
    unfold FixedCert.margin at hi
    cases hst_i : strict i <;> simp only [hst_i] at hi <;> omega
  refine ⟨q', w, hq'_pos, hw_grid, hw_onGrid, ?_⟩
  dsimp only
  simp only [hx_eq_nj]
  exact ⟨hmixed, hover, hface, hstrict_pos, hsigns⟩

end BackwardRecovery

section RationalDenominatorClearing

private def rowDen {d r : ℕ} (A B : Fin r → Covers.Point ℚ d →ₗ[ℚ] ℚ)
    (c : Fin r → ℚ) (i : Fin r) : ℕ :=
  (c i).den *
    (∏ j : Fin d, (A i (Pi.single j 1)).den) *
    (∏ j : Fin d, (B i (Pi.single j 1)).den)

private theorem rowDen_pos {d r : ℕ} (A B : Fin r → Covers.Point ℚ d →ₗ[ℚ] ℚ)
    (c : Fin r → ℚ) (i : Fin r) : 0 < rowDen A B c i := by
  unfold rowDen
  refine Nat.mul_pos (Nat.mul_pos (c i).den_pos ?_) ?_
  · exact Finset.prod_pos fun j _ => (A i (Pi.single j 1)).den_pos
  · exact Finset.prod_pos fun j _ => (B i (Pi.single j 1)).den_pos

private def clearEntry (D : ℕ) (q : ℚ) : ℤ :=
  ((D / q.den : ℕ) : ℤ) * q.num

private theorem clearEntry_cast {D : ℕ} {q : ℚ} (hdvd : q.den ∣ D) :
    (clearEntry D q : ℚ) = (D : ℚ) * q := by
  calc
    (clearEntry D q : ℚ)
      = ((D / q.den : ℕ) : ℚ) * (q.num : ℚ) := by unfold clearEntry; push_cast; rfl
    _ = ((D / q.den : ℕ) : ℚ) * ((q.den : ℚ) * q) := by
        rw [← Rat.mul_den_eq_num, mul_comm q (q.den : ℚ)]
    _ = ((D / q.den * q.den : ℕ) : ℚ) * q := by push_cast; ring
    _ = (D : ℚ) * q := by rw [Nat.div_mul_cancel hdvd]

private theorem linear_expand {d : ℕ} (f : Covers.Point ℚ d →ₗ[ℚ] ℚ) (x : Covers.Point ℚ d) :
    f x = ∑ j : Fin d, f (Pi.single j 1) * x j := by
  have hx : x = ∑ j : Fin d, x j • Pi.single j (1 : ℚ) := by
    funext k
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  conv_lhs => rw [hx, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Integer `Rows d r` obtained by clearing row denominators of rational linear maps
`A, B` and thresholds `c`. -/
def clearRatRows {d r : ℕ} (A B : Fin r → Covers.Point ℚ d →ₗ[ℚ] ℚ)
    (c : Fin r → ℚ) : Rows d r where
  rhs i := clearEntry (rowDen A B c i) (c i)
  lhs i :=
    { toFun := fun p =>
        (∑ j : Fin d, clearEntry (rowDen A B c i) (A i (Pi.single j 1)) * p.1 j) +
        ∑ j : Fin d, clearEntry (rowDen A B c i) (B i (Pi.single j 1)) * p.2 j
      map_zero' := by simp
      map_add' := by
        intro p q
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        omega }

/-- Strictness indicator vector for `sel : J → Fin r`. -/
def clearStrict {J : Type} [Fintype J] {r : ℕ} (sel : J → Fin r) : Fin r → Bool :=
  fun i => decide (∃ j : J, sel j = i)

private theorem clearRatRows_eval {d r : ℕ} (A B : Fin r → Covers.Point ℚ d →ₗ[ℚ] ℚ)
    (c : Fin r → ℚ) (i : Fin r) (x y : Covers.Point ℚ d) :
    (clearRatRows A B c).rhs i = (rowDen A B c i : ℚ) * c i ∧
      (∑ j : Fin d, ((clearRatRows A B c).A i j : ℚ) * x j) +
        ∑ j : Fin d, ((clearRatRows A B c).B i j : ℚ) * y j =
          (rowDen A B c i : ℚ) * (A i x + B i y) := by
  have hc : (c i).den ∣ rowDen A B c i := by
    unfold rowDen
    exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have hA : ∀ j : Fin d, (A i (Pi.single j 1)).den ∣ rowDen A B c i := by
    intro j
    unfold rowDen
    exact dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _) _
  have hB : ∀ j : Fin d, (B i (Pi.single j 1)).den ∣ rowDen A B c i := by
    intro j
    unfold rowDen
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ j)) _
  have hPA : ∀ j : Fin d,
      (clearRatRows A B c).A i j = clearEntry (rowDen A B c i) (A i (Pi.single j 1)) := by
    intro j
    change (∑ k : Fin d, clearEntry (rowDen A B c i) (A i (Pi.single k 1)) * Rows.unitVec j k) +
      ∑ k : Fin d, clearEntry (rowDen A B c i) (B i (Pi.single k 1)) * (0 : Vec d) k = _
    simp [Rows.unitVec]
  have hPB : ∀ j : Fin d,
      (clearRatRows A B c).B i j = clearEntry (rowDen A B c i) (B i (Pi.single j 1)) := by
    intro j
    change (∑ k : Fin d, clearEntry (rowDen A B c i) (A i (Pi.single k 1)) * (0 : Vec d) k) +
      ∑ k : Fin d, clearEntry (rowDen A B c i) (B i (Pi.single k 1)) * Rows.unitVec j k = _
    simp [Rows.unitVec]
  constructor
  · exact clearEntry_cast hc
  · simp only [hPA, hPB, clearEntry_cast (hA _), clearEntry_cast (hB _)]
    rw [linear_expand (A i) x, linear_expand (B i) y]
    simp only [mul_assoc, ← Finset.mul_sum, mul_add]

/-- Clearing row denominators reduces arbitrary rational mixed systems `RegularSigns.Mixed`
to integer `FixedCert.mixed`. -/
theorem clear_rat_mixed {J : Type} [Fintype J] {d r : ℕ}
    (A B : Fin r → Covers.Point ℚ d →ₗ[ℚ] ℚ) (c : Fin r → ℚ) (sel : J → Fin r) :
    ∃ (P : Rows d r) (strict : Fin r → Bool),
      ∀ x y : Covers.Point ℚ d,
        RegularSigns.Mixed A B c sel x y ↔ FixedCert.mixed P strict x y := by
  refine ⟨clearRatRows A B c, clearStrict sel, fun x y => ?_⟩
  have hden : ∀ i : Fin r, (0 : ℚ) < rowDen A B c i :=
    fun i => by exact_mod_cast rowDen_pos A B c i
  have hle : ∀ i : Fin r,
      c i ≤ A i x + B i y ↔
        ((clearRatRows A B c).rhs i : ℚ) ≤
          (∑ j, ((clearRatRows A B c).A i j : ℚ) * x j) +
            ∑ j, ((clearRatRows A B c).B i j : ℚ) * y j := by
    intro i
    obtain ⟨hrhs, hlhs⟩ := clearRatRows_eval A B c i x y
    rw [hrhs, hlhs]
    exact (mul_le_mul_iff_right₀ (hden i)).symm
  have hlt : ∀ i : Fin r,
      c i < A i x + B i y ↔
        ((clearRatRows A B c).rhs i : ℚ) <
          (∑ j, ((clearRatRows A B c).A i j : ℚ) * x j) +
            ∑ j, ((clearRatRows A B c).B i j : ℚ) * y j := by
    intro i
    obtain ⟨hrhs, hlhs⟩ := clearRatRows_eval A B c i x y
    rw [hrhs, hlhs]
    exact (mul_lt_mul_iff_right₀ (hden i)).symm
  constructor
  · rintro ⟨hedge, hstrict⟩
    refine ⟨fun i => (hle i).mp (hedge i), fun i hi => ?_⟩
    have hex : ∃ j : J, sel j = i := of_decide_eq_true hi
    obtain ⟨j, rfl⟩ := hex
    exact (hlt (sel j)).mp (hstrict j)
  · rintro ⟨hfe, hstrict⟩
    refine ⟨fun i => (hle i).mpr (hfe i), fun j => ?_⟩
    have hdec : clearStrict sel (sel j) = true := decide_eq_true ⟨j, rfl⟩
    exact (hlt (sel j)).mpr (hstrict (sel j) hdec)

/-- Clearing row denominators reduces arbitrary rational weak systems `Chain.Edge`
to `Separations.Over ℚ`. -/
theorem clear_rat_edge {d r : ℕ}
    (A B : Fin r → Covers.Point ℚ d →ₗ[ℚ] ℚ) (c : Fin r → ℚ) :
    ∃ P : Rows d r,
      ∀ x y : Covers.Point ℚ d,
        Chain.Edge A B c x y ↔ Separations.Over ℚ P x y := by
  refine ⟨clearRatRows A B c, fun x y => ?_⟩
  have hden : ∀ i : Fin r, (0 : ℚ) < rowDen A B c i :=
    fun i => by exact_mod_cast rowDen_pos A B c i
  apply forall_congr'
  intro i
  obtain ⟨hrhs, hlhs⟩ := clearRatRows_eval A B c i x y
  rw [hrhs, hlhs]
  exact (mul_le_mul_iff_right₀ (hden i)).symm

end RationalDenominatorClearing

end

end SLC.Routes.LiftedPencil

