import SLC.Covers
import SLC.Paper.RegularSignsReal
import SLC.Paper.RegularSignsStrict
import SLC.Paper.RegularSignsRounding
import SLC.Paper.Separations
import SLC.Routes.Cover
import SLC.Routes.CoverTransfer
import SLC.Routes.CertBounded

/-!
# Unified `Rows` sign stabilization and terminating covers

This module unifies sign stabilization (`Covers.Stabilizes`) and terminating
covers (`Covers.terminating_cover`) directly on `Rows d r` across real,
rational, and common-grid runs:

1. Unconditional real stabilization and terminating covers for `Separations.Over ℝ P`,
   `Isolation.FE (K := ℝ) P`, and `OrbitCover.realMixed P strict`, with no
   boundedness or rank hypotheses.
2. Strict-slack (`InteriorEdge`) real-to-rational transfer, rational sign
   stabilization, and terminating covers.
3. Active-face tail decomposition over arbitrary ordered fields (`active_tail_decomposition`),
   real face regularization (`real_face_regular_run`), and rational affine-subspace
   free rounding (`affine_face_rational_run` and `face_rational_run`).
4. Common-grid sign stabilization and terminating covers on bounded weak and
   mixed systems (`bounded_common_grid_stabilizes`, `bounded_mixed_stabilizes_all`).
-/

namespace SLC.RationalStabilization

open Finset SLC.RegularSigns SLC.Isolation SLC.OrbitCover SLC.FixedCert SLC.Covers

variable {d r m k : ℕ}

section RealUnconditional

/-- `Isolation.FE` and `Separations.Over` are definitionally the same relation. -/
theorem fe_eq_over {K : Type} [Field K] [LinearOrder K] (P : Rows d r) :
    Isolation.FE (K := K) P = Separations.Over K P := rfl

theorem over_real_eq_edge (P : Rows d r) :
    Separations.Over ℝ P =
      Chain.Edge (OrbitCover.leftForm P) (OrbitCover.rightForm P) (OrbitCover.threshold P) := by
  funext x y
  rfl

theorem fe_real_eq_edge (P : Rows d r) :
    Isolation.FE (K := ℝ) P =
      Chain.Edge (OrbitCover.leftForm P) (OrbitCover.rightForm P) (OrbitCover.threshold P) := by
  funext x y
  rfl

theorem realMixed_eq_mixed (P : Rows d r) (strict : Fin r → Bool) :
    OrbitCover.realMixed P strict =
      RegularSigns.Mixed (OrbitCover.leftForm P) (OrbitCover.rightForm P)
        (OrbitCover.threshold P) (OrbitCover.strictIndex strict) := rfl

theorem realMixed_false_eq_over (P : Rows d r) :
    OrbitCover.realMixed P (fun _ => false) = Separations.Over ℝ P := by
  funext x y
  apply propext
  constructor
  · intro h
    exact h.1
  · intro h
    refine ⟨h, fun j => ?_⟩
    have hj := j.property
    simp at hj

/-- Unconditional sign stabilization for mixed `Rows` systems over `ℝ`. -/
theorem rows_real_mixed_stabilizes (P : Rows d r) (strict : Fin r → Bool)
    (F : Fin m → Covers.Test d) :
    Covers.Stabilizes (OrbitCover.realMixed P strict) F := by
  rw [realMixed_eq_mixed]
  exact RegularSigns.real_mixed_stabilizes
    (OrbitCover.leftForm P) (OrbitCover.rightForm P) (OrbitCover.threshold P)
    (OrbitCover.strictIndex strict) F

/-- Unconditional sign stabilization for weak `Rows` systems over `ℝ`. -/
theorem rows_real_stabilizes (P : Rows d r) (F : Fin m → Covers.Test d) :
    Covers.Stabilizes (Separations.Over ℝ P) F := by
  rw [over_real_eq_edge]
  exact RegularSigns.real_stabilizes
    (OrbitCover.leftForm P) (OrbitCover.rightForm P) (OrbitCover.threshold P) F

theorem fe_real_stabilizes (P : Rows d r) (F : Fin m → Covers.Test d) :
    Covers.Stabilizes (Isolation.FE (K := ℝ) P) F := by
  rw [fe_eq_over]
  exact rows_real_stabilizes P F

/-- Unconditional terminating Boolean-test cover for mixed `Rows` systems over `ℝ`. -/
theorem rows_real_mixed_terminating_cover (P : Rows d r) (strict : Fin r → Bool)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y, OrbitCover.realMixed P strict x y → ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℝ) F (U a))) :
    ¬ Nontermination (OrbitCover.realMixed P strict) :=
  Covers.terminating_cover _ F U (rows_real_mixed_stabilizes P strict F) cover terminates

/-- Unconditional terminating Boolean-test cover for weak `Rows` systems over `ℝ`. -/
theorem rows_real_terminating_cover (P : Rows d r)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y, Separations.Over ℝ P x y → ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℝ) F (U a))) :
    ¬ Nontermination (Separations.Over ℝ P) :=
  Covers.terminating_cover _ F U (rows_real_stabilizes P F) cover terminates

theorem fe_real_terminating_cover (P : Rows d r)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y, Isolation.FE (K := ℝ) P x y → ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℝ) F (U a))) :
    ¬ Nontermination (Isolation.FE (K := ℝ) P) := by
  rw [fe_eq_over]
  exact rows_real_terminating_cover P F U cover terminates

end RealUnconditional

section InteriorStrict

/-- Every row of `P` holds with strict inequality. -/
def InteriorEdge {K : Type} [Field K] [LinearOrder K] (P : Rows d r)
    (x y : Covers.Point K d) : Prop :=
  ∀ i, (P.rhs i : K) < (∑ j, (P.A i j : K) * x j) + ∑ j, (P.B i j : K) * y j

theorem interiorEdge_imp_over {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : Rows d r) {x y : Covers.Point K d} (h : InteriorEdge P x y) :
    Separations.Over K P x y :=
  fun i => (h i).le

theorem interiorEdge_rat_iff (P : Rows d r) (x y : Covers.Point ℚ d) :
    InteriorEdge P x y ↔ FixedCert.mixed P (fun _ => true) x y := by
  constructor
  · intro h
    refine ⟨(Isolation.matrix_iff (K := ℚ) P x y).mpr (fun i => (h i).le), fun i _ => ?_⟩
    exact h i
  · intro h i
    exact h.2 i rfl

theorem interiorEdge_real_eq_realMixed (P : Rows d r) :
    InteriorEdge (K := ℝ) P = OrbitCover.realMixed P (fun _ => true) := by
  funext x y
  apply propext
  constructor
  · intro h
    exact ⟨fun i => (h i).le, fun j => h j.val⟩
  · intro h i
    exact h.2 ⟨i, rfl⟩

/-- Transition test family encoding strict rows of `P`. -/
def interiorTests (P : Rows d r) : Fin r → Covers.Test d :=
  fun i => ⟨fun j => (P.A i j : ℚ), fun j => (P.B i j : ℚ), -(P.rhs i : ℚ)⟩

theorem interiorEdge_eq_strict {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : Rows d r) :
    InteriorEdge (K := K) P = RegularSigns.Strict (interiorTests P) := by
  funext x y
  apply propext
  apply forall_congr'
  intro i
  simp only [interiorTests, sum_add_distrib, Rat.cast_neg, Rat.cast_intCast]
  constructor <;> intro h <;> linarith only [h]

/-- A real interior infinite run yields a rational interior infinite run
(hence also a rational run of `Separations.Over ℚ P`) with a single common
cutoff stabilizing the signs of all tests in `F`. -/
theorem interior_real_to_rational (P : Rows d r) (F : Fin m → Covers.Test d)
    (nt : Nontermination (InteriorEdge (K := ℝ) P)) :
    ∃ y : ℕ → Covers.Point ℚ d,
      (∀ n, InteriorEdge P (y n) (y (n+1))) ∧
      (∀ n, Separations.Over ℚ P (y n) (y (n+1))) ∧
      ∃ N, ∀ i, ∀ n ≥ N, (F i).sign (y n) (y (n+1)) = (F i).sign (y N) (y (N+1)) := by
  rw [interiorEdge_eq_strict] at nt
  obtain ⟨y, hy, N, hN⟩ := RegularSigns.strict_rational_run (interiorTests P) F nt
  have hy' : ∀ n, InteriorEdge P (y n) (y (n+1)) := by
    rw [interiorEdge_eq_strict]
    exact hy
  exact ⟨y, hy', fun n => interiorEdge_imp_over P (hy' n), N, hN⟩

theorem interior_real_iff_rational (P : Rows d r) :
    Nontermination (InteriorEdge (K := ℝ) P) ↔ Nontermination (InteriorEdge (K := ℚ) P) := by
  constructor
  · intro nt
    obtain ⟨y, hy, _⟩ := interior_real_to_rational P (Fin.elim0 : Fin 0 → Covers.Test d) nt
    exact ⟨y 0, y, rfl, hy⟩
  · rintro ⟨_, x, _, hx⟩
    refine ⟨_, fun n j => (x n j : ℝ), rfl, fun n i => ?_⟩
    have h := (Rat.cast_lt (K := ℝ)).mpr (hx n i)
    simpa only [Rat.cast_intCast, Rat.cast_add, Rat.cast_sum, Rat.cast_mul] using h

/-- Sign stabilization for rational strict-slack (interior) runs of `Rows d r`. -/
theorem interior_rational_stabilizes (P : Rows d r) (F : Fin m → Covers.Test d) :
    Covers.Stabilizes (InteriorEdge (K := ℚ) P) F := by
  rw [interiorEdge_eq_strict]
  exact RegularSigns.strict_rational_stabilizes (interiorTests P) F

/-- Terminating Boolean-test cover for rational interior runs of `Rows d r`. -/
theorem interior_rational_terminating_cover (P : Rows d r)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y : Covers.Point ℚ d, InteriorEdge P x y → ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℚ) F (U a))) :
    ¬ Nontermination (InteriorEdge (K := ℚ) P) :=
  Covers.terminating_cover _ F U (interior_rational_stabilizes P F) cover terminates

/-- Rational terminating covers for `InteriorEdge` rule out real interior runs too. -/
theorem interior_real_terminating_cover_of_rational (P : Rows d r)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y : Covers.Point ℚ d, InteriorEdge P x y → ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℚ) F (U a))) :
    ¬ Nontermination (InteriorEdge (K := ℝ) P) :=
  mt (interior_real_iff_rational P).mp
    (interior_rational_terminating_cover P F U cover terminates)

end InteriorStrict

section ActiveFace

/-- Row slack of `P` on transition `(x, y)` over an ordered field `K`. -/
def rowSlack {K : Type} [Field K] [LinearOrder K] (P : Rows d r)
    (x y : Covers.Point K d) (i : Fin r) : K :=
  ((∑ j, (P.A i j : K) * x j) + ∑ j, (P.B i j : K) * y j) - (P.rhs i : K)

/-- Exact equality on all rows selected by `zeroFace`. -/
def FaceEqualities {K : Type} [Field K] [LinearOrder K] (P : Rows d r)
    (zeroFace : Fin r → Bool) (x y : Covers.Point K d) : Prop :=
  ∀ i, zeroFace i = true →
    (∑ j, (P.A i j : K) * x j) + ∑ j, (P.B i j : K) * y j = (P.rhs i : K)

/-- Every infinite run of `Separations.Over K P` (over any ordered field `K`)
yields a tail `y` and a face partition `zeroFace : Fin r → Bool` such that rows
in `zeroFace` hold with exact equality at every step while remaining rows have
strictly positive slack infinitely often. -/
theorem active_tail_decomposition {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (P : Rows d r) (nt : Nontermination (Separations.Over K P)) :
    ∃ (zeroFace : Fin r → Bool) (y : ℕ → Covers.Point K d),
      (∀ n, Separations.Over K P (y n) (y (n+1))) ∧
      (∀ n, FaceEqualities P zeroFace (y n) (y (n+1))) ∧
      (∀ i, zeroFace i = false → ∀ N, ∃ n ≥ N,
        (P.rhs i : K) < (∑ j, (P.A i j : K) * y n j) + ∑ j, (P.B i j : K) * y (n+1) j) := by
  classical
  obtain ⟨_, x, _, run⟩ := nt
  let Q (i : Fin r) : Prop := ∀ N, ∃ n ≥ N, 0 < rowSlack P (x n) (x (n+1)) i
  let zeroFace : Fin r → Bool := fun i => decide (¬ Q i)
  have silent (i : Fin r) : ∃ N, zeroFace i = true →
      ∀ n ≥ N, rowSlack P (x n) (x (n+1)) i = 0 := by
    by_cases h : Q i
    · refine ⟨0, fun ht => ?_⟩
      have hn : ¬ Q i := of_decide_eq_true ht
      exact (hn h).elim
    · have h' : ¬ Q i := h
      unfold Q at h'
      push Not at h'
      obtain ⟨N, hN⟩ := h'
      refine ⟨N, fun _ n hn => ?_⟩
      exact le_antisymm (hN n hn) (sub_nonneg.mpr (run n i))
  choose cut ok using silent
  let N₀ := ∑ i, cut i
  let y (n : ℕ) : Covers.Point K d := x (n + N₀)
  refine ⟨zeroFace, y, ?_, ?_, ?_⟩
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
    dsimp only [y]
    rw [e, e1]
    exact sub_pos.mp pos

/-- Over `ℝ`, an arbitrary infinite run produces a regular (`Split` in every
coordinate) infinite real run preserving exact equalities on `zeroFace` and having
strictly positive slack at every step on every row outside `zeroFace`. -/
theorem real_face_regular_run (P : Rows d r) (nt : Nontermination (Separations.Over ℝ P)) :
    ∃ (zeroFace : Fin r → Bool) (z : ℕ → Covers.Point ℝ d),
      (∀ n, Separations.Over ℝ P (z n) (z (n+1))) ∧
      (∀ n, FaceEqualities P zeroFace (z n) (z (n+1))) ∧
      (∀ n i, zeroFace i = false →
        (P.rhs i : ℝ) < (∑ j, (P.A i j : ℝ) * z n j) + ∑ j, (P.B i j : ℝ) * z (n+1) j) ∧
      (∀ j, RegularSigns.Split (fun n => z n j)) := by
  obtain ⟨zeroFace, y, run, faceEq, often⟩ := active_tail_decomposition P nt
  let A := OrbitCover.leftForm P
  let B := OrbitCover.rightForm P
  let c := OrbitCover.threshold P
  let u := RegularSigns.Homogenize.initial A B c y
  have eq (n : ℕ) : ∀ i,
      RegularSigns.Homogenize.left A c i (u n) +
        RegularSigns.Homogenize.right B i (u (n+1)) = 0 := by
    apply (RegularSigns.Homogenize.equation _ _).mpr
    refine ⟨rfl, fun i => ?_⟩
    unfold u
    rw [RegularSigns.Homogenize.initial_read, RegularSigns.Homogenize.initial_read]
    change A i (y n) + B i (y (n+1)) = c i * 1 + RegularSigns.slack A B c (y n) (y (n+1)) i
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
      A i (w n) + B i (w (n+1)) = c i + a⁻¹ * RegularSigns.Homogenize.gap i (z n) := by
    have e := ((RegularSigns.Homogenize.equation _ _).mp (system n)).2 i
    rw [fixed n] at e
    simp only [w, map_smul, smul_eq_mul, ← mul_add, e]
    rw [mul_add, mul_left_comm a⁻¹ (c i) a, inv_mul_cancel₀ ap.ne', mul_one]
  refine ⟨zeroFace, w, ?_, ?_, ?_, ?_⟩
  · intro n i
    change c i ≤ A i (w n) + B i (w (n+1))
    rw [eval]
    exact le_add_of_nonneg_right
      (mul_nonneg (inv_pos.mpr ap).le (nonneg n (.inr (.inr i))))
  · intro n i hi
    change A i (w n) + B i (w (n+1)) = c i
    rw [eval]
    have no_pos : ¬ ∀ N, ∃ t ≥ N, 0 < u t (.inr (.inr i)) := by
      intro yes
      obtain ⟨N, _, hN⟩ := yes 0
      have hface := faceEq N i hi
      change A i (y N) + B i (y (N+1)) = c i at hface
      have hz : u N (.inr (.inr i)) = 0 := by
        change A i (y N) + B i (y (N+1)) - c i = 0
        linarith only [hface]
      exact hN.ne' hz
    have gap_zero : RegularSigns.Homogenize.gap i (z n) = 0 :=
      (supp (.inr (.inr i))).2 no_pos n
    rw [gap_zero, mul_zero, add_zero]
  · intro n i hi
    change c i < A i (w n) + B i (w (n+1))
    rw [eval]
    have has_pos : ∀ N, ∃ t ≥ N, 0 < u t (.inr (.inr i)) := by
      intro N
      obtain ⟨t, ht, hlt⟩ := often i hi N
      refine ⟨t, ht, ?_⟩
      change 0 < A i (y t) + B i (y (t+1)) - c i
      exact sub_pos.mpr hlt
    have gap_pos : 0 < RegularSigns.Homogenize.gap i (z n) :=
      (supp (.inr (.inr i))).1 has_pos n
    exact lt_add_of_pos_right _ (mul_pos (inv_pos.mpr ap) gap_pos)
  · intro j
    have s := ((split (.inr (.inl (true, j)))).add
      ((split (.inr (.inl (false, j)))).scale (-1))).scale a⁻¹
    simpa only [w, RegularSigns.Homogenize.difference, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.smul_apply, smul_eq_mul, neg_one_mul, sub_eq_add_neg] using s

/-- Apply a rational polynomial shift operator `F_op : Fin L → Fin d → Fin d' → ℚ`
to a trajectory `u : ℕ → Covers.Point K d'`. -/
def applyOp {K : Type} [Field K] {L d' : ℕ}
    (F_op : Fin L → Fin d → Fin d' → ℚ) (u : ℕ → Covers.Point K d')
    (n : ℕ) (j : Fin d) : K :=
  ∑ l : Fin L, ∑ k : Fin d', (F_op l j k : K) * u (n + l.val) k

/-- Compose a transition test `T : Covers.Test d` with a polynomial shift operator
`F_op : Fin L → Fin d → Fin d' → ℚ` into a real window matrix of length `L + 1`. -/
noncomputable def composeTest {L d' : ℕ}
    (F_op : Fin L → Fin d → Fin d' → ℚ) (T : Covers.Test d)
    (t : Fin (L + 1)) (k : Fin d') : ℝ :=
  (if h : t.val < L then ∑ j : Fin d, (T.source j : ℝ) * (F_op ⟨t.val, h⟩ j k : ℝ) else 0) +
  (if h : 0 < t.val then
    ∑ j : Fin d, (T.target j : ℝ) * (F_op ⟨t.val - 1, by omega⟩ j k : ℝ) else 0)

theorem response_add_applyOp {L d' : ℕ}
    (F_op : Fin L → Fin d → Fin d' → ℚ) (T : Covers.Test d)
    (q : ℕ → Covers.Point ℝ d) (u : ℕ → Covers.Point ℝ d') (n : ℕ) :
    RegularSigns.response T (fun m j => q m j + applyOp F_op u m j) n =
      RegularSigns.response T q n + RegularSigns.window (composeTest F_op T) u n := by
  have split_resp :
      RegularSigns.response T (fun m j => q m j + applyOp F_op u m j) n =
        RegularSigns.response T q n +
          ((∑ j : Fin d, (T.source j : ℝ) * applyOp F_op u n j) +
           ∑ j : Fin d, (T.target j : ℝ) * applyOp F_op u (n + 1) j) := by
    simp only [RegularSigns.response, mul_add, sum_add_distrib]
    ring
  have h1 :
      (∑ j : Fin d, (T.source j : ℝ) * applyOp F_op u n j) =
        ∑ t : Fin (L + 1), ∑ k : Fin d',
          (if h : t.val < L then
            ∑ j : Fin d, (T.source j : ℝ) * (F_op ⟨t.val, h⟩ j k : ℝ) else 0) *
            u (n + t.val) k := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte, zero_mul, sum_const_zero, add_zero,
      Fin.val_castSucc, Fin.is_lt, Fin.eta]
    simp only [applyOp, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    ring
  have h2 :
      (∑ j : Fin d, (T.target j : ℝ) * applyOp F_op u (n + 1) j) =
        ∑ t : Fin (L + 1), ∑ k : Fin d',
          (if h : 0 < t.val then
            ∑ j : Fin d, (T.target j : ℝ) * (F_op ⟨t.val - 1, by omega⟩ j k : ℝ) else 0) *
            u (n + t.val) k := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_mul, sum_const_zero, zero_add,
      Fin.val_succ, Nat.zero_lt_succ, ↓reduceDIte, Nat.add_one_sub_one, Fin.eta]
    simp only [applyOp, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [show n + 1 + l.val = n + (l.val + 1) by omega]
    ring
  rw [split_resp, h1, h2]
  congr 1
  unfold RegularSigns.window composeTest
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  ring

/-- Affine-subspace free rounding on an active face: given a particular rational
solution `p` of the `zeroFace` equalities, a rational polynomial operator `F_op`
mapping arbitrary sequences into homogeneous solutions of the `zeroFace` equalities,
and a real sequence `f` lifting to a regular trajectory `z = p + F_op(f)` that is
strictly positive on every row outside `zeroFace`, simultaneous rounding via
`RegularSigns.round_family` produces a rational infinite run of `Separations.Over ℚ P`
preserving `FaceEqualities` and strict slack outside `zeroFace`, while stabilizing
the signs of all tests `F` after a single common cutoff `N`. -/
theorem affine_face_rational_run {L d' : ℕ} (P : Rows d r) (zeroFace : Fin r → Bool)
    (p : ℕ → Covers.Point ℚ d)
    (hp : ∀ n, FaceEqualities P zeroFace (p n) (p (n+1)))
    (F_op : Fin L → Fin d → Fin d' → ℚ)
    (hom : ∀ (b : ℕ → Covers.Point ℚ d') (n : ℕ) (i : Fin r), zeroFace i = true →
      (∑ j, (P.A i j : ℚ) * applyOp F_op b n j) +
        ∑ j, (P.B i j : ℚ) * applyOp F_op b (n+1) j = 0)
    (f : ℕ → Covers.Point ℝ d')
    (strict_pos : ∀ n i, zeroFace i = false →
      (P.rhs i : ℝ) <
        (∑ j, (P.A i j : ℝ) * ((p n j : ℝ) + applyOp F_op f n j)) +
          ∑ j, (P.B i j : ℝ) * ((p (n+1) j : ℝ) + applyOp F_op f (n+1) j))
    (reg : ∀ j, RegularSigns.Split (fun n => (p n j : ℝ) + applyOp F_op f n j))
    (F : Fin m → Covers.Test d) :
    ∃ y : ℕ → Covers.Point ℚ d,
      (∀ n, Separations.Over ℚ P (y n) (y (n+1))) ∧
      (∀ n, FaceEqualities P zeroFace (y n) (y (n+1))) ∧
      (∀ n i, zeroFace i = false →
        (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * y n j) + ∑ j, (P.B i j : ℚ) * y (n+1) j) ∧
      ∃ N, ∀ i, ∀ n ≥ N, (F i).sign (y n) (y (n+1)) = (F i).sign (y N) (y (N+1)) := by
  let z (n : ℕ) (j : Fin d) : ℝ := (p n j : ℝ) + applyOp F_op f n j
  let H : {i : Fin r // zeroFace i = false} ⊕ Fin m → Covers.Test d :=
    Sum.elim (fun i => interiorTests P i.val) F
  have resp_eq (idx) (u : ℕ → Covers.Point ℝ d') (n : ℕ) :
      RegularSigns.response (H idx) (fun t j => (p t j : ℝ) + applyOp F_op u t j) n =
        RegularSigns.response (H idx) (RegularSigns.lift p) n +
          RegularSigns.window (composeTest F_op (H idx)) u n :=
    response_add_applyOp F_op (H idx) (RegularSigns.lift p) u n
  choose rate pos good using fun idx => (RegularSigns.response_split (H idx) reg).controlled
  have forms (idx) : RegularSigns.Controlled (rate idx) 0
      (fun n => RegularSigns.response (H idx) (RegularSigns.lift p) n +
        RegularSigns.window (composeTest F_op (H idx)) f n) := by
    have e : (fun n => RegularSigns.response (H idx) (RegularSigns.lift p) n +
        RegularSigns.window (composeTest F_op (H idx)) f n) =
        RegularSigns.response (H idx) z := by
      funext n
      exact (resp_eq idx f n).symm
    rw [e]
    exact good idx
  obtain ⟨b, hb⟩ := RegularSigns.round_family
    (fun idx => composeTest F_op (H idx))
    (fun idx n => RegularSigns.response (H idx) (RegularSigns.lift p) n)
    rate (fun _ => 0) f pos forms
  let y₀ (n : ℕ) : Covers.Point ℚ d := fun j => p n j + applyOp F_op b n j
  have lift_y₀ (n : ℕ) (j : Fin d) :
      RegularSigns.lift y₀ n j = (p n j : ℝ) + applyOp F_op (RegularSigns.lift b) n j := by
    simp [RegularSigns.lift, y₀, applyOp]
  have resp_y₀ (idx) (n : ℕ) :
      RegularSigns.response (H idx) (RegularSigns.lift y₀) n =
        RegularSigns.response (H idx) (RegularSigns.lift p) n +
          RegularSigns.window (composeTest F_op (H idx)) (RegularSigns.lift b) n := by
    rw [← resp_eq idx (RegularSigns.lift b) n]
    refine congrArg (fun g => RegularSigns.response (H idx) g n) ?_
    funext t j
    exact lift_y₀ t j
  have active_pos (i : {i : Fin r // zeroFace i = false}) :
      ∃ N, ∀ n ≥ N, 0 < RegularSigns.response (interiorTests P i.val) y₀ n := by
    have z_pos : ∀ n, 0 < RegularSigns.response (H (.inl i)) z n := by
      intro n
      have h := strict_pos n i.val i.property
      change (P.rhs i.val : ℝ) <
        (∑ j, (P.A i.val j : ℝ) * z n j) + ∑ j, (P.B i.val j : ℝ) * z (n+1) j at h
      simp only [H, Sum.elim_inl, RegularSigns.response, interiorTests,
        sum_add_distrib, Rat.cast_neg, Rat.cast_intCast]
      linarith only [h]
    have margin := (good (.inl i)).of_positive (pos (.inl i)) z_pos
    have margin' : RegularSigns.Margin (rate (.inl i)) 0
        (fun n => RegularSigns.response (H (.inl i)) (RegularSigns.lift p) n +
          RegularSigns.window (composeTest F_op (H (.inl i))) f n) := by
      have e : (fun n => RegularSigns.response (H (.inl i)) (RegularSigns.lift p) n +
          RegularSigns.window (composeTest F_op (H (.inl i))) f n) =
          RegularSigns.response (H (.inl i)) z := by
        funext n
        exact (resp_eq (.inl i) f n).symm
      rw [e]
      exact margin
    obtain ⟨N, hN⟩ := ((hb (.inl i)).2.1 margin').positive (pos (.inl i))
    refine ⟨N, fun n hn => ?_⟩
    have hreal : 0 < RegularSigns.response (interiorTests P i.val) (RegularSigns.lift y₀) n := by
      rw [show interiorTests P i.val = H (.inl i) from rfl, resp_y₀ (.inl i) n]
      exact hN n hn
    rw [RegularSigns.lift_response] at hreal
    exact Rat.cast_pos.mp hreal
  choose cut ok using active_pos
  let N₀ := ∑ i : {i : Fin r // zeroFace i = false}, cut i
  let y (n : ℕ) : Covers.Point ℚ d := y₀ (n + N₀)
  have y_face (n : ℕ) : FaceEqualities P zeroFace (y n) (y (n+1)) := by
    intro i hi
    dsimp only [y, y₀]
    rw [show n + 1 + N₀ = n + N₀ + 1 by omega]
    simp only [mul_add, sum_add_distrib]
    have ep := hp (n + N₀) i hi
    have eh := hom b (n + N₀) i hi
    linarith only [ep, eh]
  have y_strict (n : ℕ) (i : Fin r) (hi : zeroFace i = false) :
      (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * y n j) + ∑ j, (P.B i j : ℚ) * y (n+1) j := by
    let idx : {i : Fin r // zeroFace i = false} := ⟨i, hi⟩
    have bd : cut idx ≤ N₀ :=
      single_le_sum (fun j _ => Nat.zero_le (cut j)) (mem_univ idx)
    have hok := ok idx (n + N₀) (bd.trans (Nat.le_add_left _ _))
    dsimp only [y]
    rw [show n + 1 + N₀ = n + N₀ + 1 by omega]
    simp only [RegularSigns.response, interiorTests, sum_add_distrib, Rat.cast_neg,
      Rat.cast_intCast] at hok
    linarith only [hok]
  have y_over (n : ℕ) : Separations.Over ℚ P (y n) (y (n+1)) := by
    intro i
    cases hi : zeroFace i with
    | true => exact (y_face n i hi).ge
    | false => exact (y_strict n i hi).le
  refine ⟨y, y_over, y_face, y_strict, RegularSigns.common_cutoff F fun i => ?_⟩
  have hst : RegularSigns.Stable (RegularSigns.response (F i) (RegularSigns.lift y₀)) := by
    have e : RegularSigns.response (F i) (RegularSigns.lift y₀) =
        fun n => RegularSigns.response (H (.inr i)) (RegularSigns.lift p) n +
          RegularSigns.window (composeTest F_op (H (.inr i))) (RegularSigns.lift b) n := by
      funext n
      exact resp_y₀ (.inr i) n
    rw [e]
    exact (hb (.inr i)).1
  obtain ⟨M, hM⟩ := hst.sign_constant
  have signs (n : ℕ) (hn : M ≤ n) :
      (F i).sign (y₀ n) (y₀ (n+1)) = (F i).sign (y₀ M) (y₀ (M+1)) := by
    rw [← RegularSigns.lift_sign, ← RegularSigns.lift_sign (F i) y₀ M]
    exact hM n hn
  refine ⟨M, fun n hn => ?_⟩
  dsimp only [y]
  rw [show n + 1 + N₀ = n + N₀ + 1 by omega, show M + 1 + N₀ = M + N₀ + 1 by omega]
  exact (signs (n + N₀) (by omega)).trans (signs (M + N₀) (by omega)).symm

/-- Homogeneous specialization of `affine_face_rational_run` (`z = applyOp F_op f`)
when `P.rhs` vanishes on `zeroFace`. -/
theorem face_rational_run {L d' : ℕ} (P : Rows d r) (zeroFace : Fin r → Bool)
    (F_op : Fin L → Fin d → Fin d' → ℚ)
    (hom : ∀ (b : ℕ → Covers.Point ℚ d') (n : ℕ) (i : Fin r), zeroFace i = true →
      (∑ j, (P.A i j : ℚ) * applyOp F_op b n j) +
        ∑ j, (P.B i j : ℚ) * applyOp F_op b (n+1) j = 0)
    (rhsZero : ∀ i, zeroFace i = true → P.rhs i = 0)
    (f : ℕ → Covers.Point ℝ d')
    (strict_pos : ∀ n i, zeroFace i = false →
      (P.rhs i : ℝ) < (∑ j, (P.A i j : ℝ) * applyOp F_op f n j) +
        ∑ j, (P.B i j : ℝ) * applyOp F_op f (n+1) j)
    (reg : ∀ j, RegularSigns.Split (fun n => applyOp F_op f n j))
    (F : Fin m → Covers.Test d) :
    ∃ y : ℕ → Covers.Point ℚ d,
      (∀ n, Separations.Over ℚ P (y n) (y (n+1))) ∧
      (∀ n, FaceEqualities P zeroFace (y n) (y (n+1))) ∧
      (∀ n i, zeroFace i = false →
        (P.rhs i : ℚ) < (∑ j, (P.A i j : ℚ) * y n j) + ∑ j, (P.B i j : ℚ) * y (n+1) j) ∧
      ∃ N, ∀ i, ∀ n ≥ N, (F i).sign (y n) (y (n+1)) = (F i).sign (y N) (y (N+1)) := by
  have hp : ∀ _ : ℕ, FaceEqualities (K := ℚ) P zeroFace 0 0 := by
    intro _ i hi
    simp [rhsZero i hi]
  refine affine_face_rational_run P zeroFace (fun _ => 0) hp F_op hom f ?_ ?_ F
  · intro n i hi
    simpa only [Pi.zero_apply, Rat.cast_zero, zero_add] using strict_pos n i hi
  · intro j
    simpa only [Pi.zero_apply, Rat.cast_zero, zero_add] using reg j

end ActiveFace

section CommonGrid

/-- Rational edge realized on a common denominator `q` with strictness flags `strict`. -/
def GridEdge (P : Rows d r) (strict : Fin r → Bool) (q : ℕ)
    (x y : Covers.Point ℚ d) : Prop :=
  ∃ u v : Vec d,
    x = (fun j => (u j : ℚ) / q) ∧
    y = (fun j => (v j : ℚ) / q) ∧
    FixedCert.grid P strict q u v

theorem gridEdge_imp_mixed (P : Rows d r) (strict : Fin r → Bool) {q : ℕ} (hq : 0 < q)
    {x y : Covers.Point ℚ d} (h : GridEdge P strict q x y) :
    FixedCert.mixed P strict x y := by
  obtain ⟨u, v, rfl, rfl, huv⟩ := h
  exact (FixedCert.grid_iff P strict hq u v).mp huv

theorem mixed_imp_over (P : Rows d r) (strict : Fin r → Bool)
    {x y : Covers.Point ℚ d} (h : FixedCert.mixed P strict x y) :
    Separations.Over ℚ P x y :=
  h.1

/-- Every `Rows d r` has an explicit power-of-two height bound. -/
theorem exists_box_height (P : Rows d r) :
    ∃ b : ℕ, IntegerHull.Box.Height P (2^b) := by
  let M := (∑ i : Fin r, (P.rhs i).natAbs) +
    ∑ i : Fin r, ∑ j : Fin d, ((P.A i j).natAbs + (P.B i j).natAbs)
  have hM : M ≤ 2^M := Nat.lt_two_pow_self.le
  refine ⟨M, fun i => ⟨?_, fun j => ?_, fun j => ?_⟩⟩
  · exact (single_le_sum (f := fun k : Fin r => (P.rhs k).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans ((Nat.le_add_right _ _).trans hM)
  · have h1 : (P.A i j).natAbs ≤ (P.A i j).natAbs + (P.B i j).natAbs := Nat.le_add_right _ _
    have h2 : (P.A i j).natAbs + (P.B i j).natAbs ≤
        ∑ k : Fin d, ((P.A i k).natAbs + (P.B i k).natAbs) :=
      single_le_sum (f := fun k : Fin d => (P.A i k).natAbs + (P.B i k).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
    have h3 : (∑ k : Fin d, ((P.A i k).natAbs + (P.B i k).natAbs)) ≤
        ∑ l : Fin r, ∑ k : Fin d, ((P.A l k).natAbs + (P.B l k).natAbs) :=
      single_le_sum (f := fun l : Fin r => ∑ k : Fin d, ((P.A l k).natAbs + (P.B l k).natAbs))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact ((h1.trans h2).trans h3).trans ((Nat.le_add_left _ _).trans hM)
  · have h1 : (P.B i j).natAbs ≤ (P.A i j).natAbs + (P.B i j).natAbs := Nat.le_add_left _ _
    have h2 : (P.A i j).natAbs + (P.B i j).natAbs ≤
        ∑ k : Fin d, ((P.A i k).natAbs + (P.B i k).natAbs) :=
      single_le_sum (f := fun k : Fin d => (P.A i k).natAbs + (P.B i k).natAbs)
        (fun _ _ => Nat.zero_le _) (mem_univ j)
    have h3 : (∑ k : Fin d, ((P.A i k).natAbs + (P.B i k).natAbs)) ≤
        ∑ l : Fin r, ∑ k : Fin d, ((P.A l k).natAbs + (P.B l k).natAbs) :=
      single_le_sum (f := fun l : Fin r => ∑ k : Fin d, ((P.A l k).natAbs + (P.B l k).natAbs))
        (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact ((h1.trans h2).trans h3).trans ((Nat.le_add_left _ _).trans hM)

/-- Sign stabilization for bounded weak `Rows` systems over any Archimedean field. -/
theorem bounded_weak_stabilizes {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] (P : Rows d r) (hb : Isolation.Bounded K P) (F : Fin m → Covers.Test d) :
    Covers.Stabilizes (Separations.Over K P) F := by
  rw [← fe_eq_over]
  exact OrbitCover.signs P hb F

/-- Common-grid sign stabilization for bounded weak `Rows` systems via `FixedCert.weak_grid`.
An infinite execution on any positive grid `q` yields a fixed point on a verified common grid `q'`
whose constant rational trajectory stabilizes all tests `F` from step `0`. -/
theorem bounded_common_grid_stabilizes (P : Rows d r) (hb : Isolation.Bounded ℚ P)
    (F : Fin m → Covers.Test d)
    (nt : ∃ q : ℕ, 0 < q ∧ Nontermination (Grid.OnGrid P q)) :
    ∃ (q' : ℕ) (u : Vec d), 0 < q' ∧ Grid.OnGrid P q' u u ∧
      ∃ y : ℕ → Covers.Point ℚ d,
        (∀ n, y n = fun j => (u j : ℚ) / q') ∧
        (∀ n, GridEdge P (fun _ => false) q' (y n) (y (n+1))) ∧
        (∀ n, Separations.Over ℚ P (y n) (y (n+1))) ∧
        ∀ i, ∀ n, (F i).sign (y n) (y (n+1)) = (F i).sign (y 0) (y 1) := by
  obtain ⟨b, size⟩ := exists_box_height P
  obtain ⟨w, hw⟩ := (FixedCert.weak_grid P size hb).mp nt
  obtain ⟨pos, step⟩ := (FixedCert.accept_iff P (fun _ => false) _ _).mp hw
  have grid_eq : FixedCert.grid P (fun _ => false) = Grid.OnGrid P := by
    funext q x y
    simp [FixedCert.grid, Grid.OnGrid, FixedCert.margin]
  have on_grid : Grid.OnGrid P (FixedCert.den w) (FixedCert.num w) (FixedCert.num w) := by
    rw [← grid_eq]
    exact step
  let y : ℕ → Covers.Point ℚ d := fun _ j => (FixedCert.num w j : ℚ) / FixedCert.den w
  refine ⟨FixedCert.den w, FixedCert.num w, pos, on_grid, y, fun _ => rfl,
    fun _ => ⟨_, _, rfl, rfl, step⟩,
    fun _ => mixed_imp_over P _ (gridEdge_imp_mixed P _ pos ⟨_, _, rfl, rfl, step⟩),
    fun _ _ => rfl⟩

/-- Terminating Boolean-test cover for common-grid runs of bounded weak systems. -/
theorem bounded_common_grid_terminating_cover (P : Rows d r) (hb : Isolation.Bounded ℚ P)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y : Covers.Point ℚ d, Separations.Over ℚ P x y → ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℚ) F (U a))) :
    ∀ q : ℕ, 0 < q → ¬ Nontermination (Grid.OnGrid P q) := by
  intro q hq nt
  obtain ⟨_, _, _, _, y, hy, _, hover, _⟩ := bounded_common_grid_stabilizes P hb F ⟨q, hq, nt⟩
  obtain ⟨a, ha⟩ := cover _ _ (hover 0)
  have h01 : y 0 = y 1 := (hy 0).trans (hy 1).symm
  rw [← h01] at ha
  exact terminates a ⟨y 0, fun _ => y 0, rfl, fun _ => ha⟩

/-- Unified common-grid stabilization for mixed strict/weak systems under a source bound
on `FixedCert.mixed P strict` (using `FixedCert.mixed_grid`). -/
theorem bounded_mixed_stabilizes_all (P : Rows d r) (strict : Fin r → Bool)
    (bound : ∃ B : ℚ, ∀ x y, FixedCert.mixed P strict x y → ∀ j, |x j| ≤ B)
    (F : Fin m → Covers.Test d)
    (nt : ∃ q : ℕ, 0 < q ∧ Nontermination (FixedCert.grid P strict q)) :
    ∃ (q' : ℕ) (u : Vec d), 0 < q' ∧ FixedCert.grid P strict q' u u ∧
      ∃ y : ℕ → Covers.Point ℚ d,
        (∀ n, y n = fun j => (u j : ℚ) / q') ∧
        (∀ n, GridEdge P strict q' (y n) (y (n+1))) ∧
        (∀ n, FixedCert.mixed P strict (y n) (y (n+1))) ∧
        (∀ n, Separations.Over ℚ P (y n) (y (n+1))) ∧
        ∀ i, ∀ n, (F i).sign (y n) (y (n+1)) = (F i).sign (y 0) (y 1) := by
  obtain ⟨b, size⟩ := exists_box_height P
  obtain ⟨w, hw⟩ := (FixedCert.mixed_grid P strict size bound).mp nt
  obtain ⟨pos, step⟩ := (FixedCert.accept_iff P strict _ _).mp hw
  let y : ℕ → Covers.Point ℚ d := fun _ j => (FixedCert.num w j : ℚ) / FixedCert.den w
  have hm : FixedCert.mixed P strict (y 0) (y 1) :=
    gridEdge_imp_mixed P strict pos ⟨_, _, rfl, rfl, step⟩
  exact ⟨FixedCert.den w, FixedCert.num w, pos, step, y, fun _ => rfl,
    fun _ => ⟨_, _, rfl, rfl, step⟩, fun _ => hm,
    fun _ => mixed_imp_over P strict hm, fun _ _ => rfl⟩

/-- `Bounded ℚ P` implies the source bound needed by `bounded_mixed_stabilizes_all`. -/
theorem mixed_bound_of_bounded (P : Rows d r) (strict : Fin r → Bool)
    (hb : Isolation.Bounded ℚ P) :
    ∃ B : ℚ, ∀ x y, FixedCert.mixed P strict x y → ∀ j, |x j| ≤ B := by
  obtain ⟨B, _, box⟩ := hb
  exact ⟨B, fun x y h j => (box x y h.1 j).1⟩

/-- Common-grid stabilization on bounded mixed systems (`Isolation.Bounded ℚ P`)
using `FixedCert.bounded_grid`. -/
theorem bounded_mixed_grid_stabilizes (P : Rows d r) (strict : Fin r → Bool)
    (hb : Isolation.Bounded ℚ P) (F : Fin m → Covers.Test d)
    (nt : ∃ q : ℕ, 0 < q ∧ Nontermination (FixedCert.grid P strict q)) :
    ∃ (q' : ℕ) (u : Vec d), 0 < q' ∧ FixedCert.grid P strict q' u u ∧
      ∃ y : ℕ → Covers.Point ℚ d,
        (∀ n, y n = fun j => (u j : ℚ) / q') ∧
        (∀ n, GridEdge P strict q' (y n) (y (n+1))) ∧
        (∀ n, FixedCert.mixed P strict (y n) (y (n+1))) ∧
        (∀ n, Separations.Over ℚ P (y n) (y (n+1))) ∧
        ∀ i, ∀ n, (F i).sign (y n) (y (n+1)) = (F i).sign (y 0) (y 1) :=
  bounded_mixed_stabilizes_all P strict (mixed_bound_of_bounded P strict hb) F nt

/-- Terminating Boolean-test cover for common-grid runs of bounded mixed systems. -/
theorem bounded_mixed_grid_terminating_cover (P : Rows d r) (strict : Fin r → Bool)
    (bound : ∃ B : ℚ, ∀ x y, FixedCert.mixed P strict x y → ∀ j, |x j| ≤ B)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y : Covers.Point ℚ d, FixedCert.mixed P strict x y →
      ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℚ) F (U a))) :
    ∀ q : ℕ, 0 < q → ¬ Nontermination (FixedCert.grid P strict q) := by
  intro q hq nt
  obtain ⟨_, _, _, _, y, hy, _, hmixed, _⟩ :=
    bounded_mixed_stabilizes_all P strict bound F ⟨q, hq, nt⟩
  obtain ⟨a, ha⟩ := cover _ _ (hmixed 0)
  have h01 : y 0 = y 1 := (hy 0).trans (hy 1).symm
  rw [← h01] at ha
  exact terminates a ⟨y 0, fun _ => y 0, rfl, fun _ => ha⟩

end CommonGrid

end SLC.RationalStabilization
