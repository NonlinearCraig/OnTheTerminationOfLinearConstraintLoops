import SLC.Paper.MachineConsequences
import SLC.Paper.ChainCone
import SLC.Paper.IntegerHullComplete
import SLC.Paper.Isolation
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.EquivFin

/-!
# Theorem 45: Complete 9-variable runtime and 10-variable depth thresholds

This file completes Theorem 45 from the paper:
1. A general homogenization bridge (`homA`, `homB`, `homCoord`) from `n` state
   variables to `n + 1` state variables, proving exact path correspondence on the
   positive slice and applying `Chain.Cone.lemma28` to obtain `{k, k + 1}` depth
   promises across `ℚ`, `ℝ`, and `ℤ`.
2. An explicit 9-variable rational matrix realization of `PrescribedPath.System`
   for a fixed finite one-tape machine (independent of the initial tape and the
   horizon `k ≥ 1`), clearing denominators into `Rows 9 r_time` (bounded polyhedron
   with a 1-component ranking and `{k, k + 1}` runtime promise over `ℚ` and `ℝ`)
   and homogenizing + clearing denominators into `Rows 10 r_depth` (`{k, k + 1}`
   depth promise across `ℚ`, `ℝ`, and `ℤ`).
-/

namespace SLC.Theorem45

open Bellman FlowRows StackCode

section Helpers

open scoped Classical

private noncomputable def clearRatMatrix {d r : ℕ}
    (A B : Fin r → Fin d → ℚ) (c : Fin r → ℚ) :
    Matrix (Fin r) (Option (Fin d ⊕ Fin d)) ℚ :=
  Matrix.of fun i col => match col with
    | none => c i
    | some (.inl j) => A i j
    | some (.inr j) => B i j

/-- Clear denominators across a finite rational linear system into an integer `Rows d r`. -/
noncomputable def clearRatRows {d r : ℕ} (A B : Fin r → Fin d → ℚ) (c : Fin r → ℚ) : Rows d r :=
  let M := clearRatMatrix A B c
  Separations.Sync.rows
    (fun i j => M.num i (some (.inl j)))
    (fun i j => M.num i (some (.inr j)))
    (fun i => M.num i none)

theorem clearRatRows_over_iff {d r : ℕ} (A B : Fin r → Fin d → ℚ) (c : Fin r → ℚ)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y : Fin d → K) :
    Separations.Over K (clearRatRows A B c) x y ↔
      ∀ i, (c i : K) ≤ (∑ j, (A i j : K) * x j) + ∑ j, (B i j : K) * y j := by
  have hden_pos_q : (0 : ℚ) < (clearRatMatrix A B c).den :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (clearRatMatrix A B c).den_ne_zero)
  have hden_pos : (0 : K) < ((clearRatMatrix A B c).den : K) := by exact_mod_cast hden_pos_q
  have hcell (i : Fin r) (col : Option (Fin d ⊕ Fin d)) :
      (((clearRatMatrix A B c).num i col : ℤ) : K) =
        (clearRatMatrix A B c i col : K) * ((clearRatMatrix A B c).den : K) := by
    have hq : ((clearRatMatrix A B c).num i col : ℚ) =
        clearRatMatrix A B c i col * ((clearRatMatrix A B c).den : ℚ) :=
      (div_eq_iff hden_pos_q.ne').mp ((clearRatMatrix A B c).num_div_den i col)
    exact_mod_cast hq
  unfold Separations.Over clearRatRows
  simp only [Separations.Sync.rows_rhs, Separations.Sync.rows_A, Separations.Sync.rows_B]
  apply forall_congr'
  intro i
  have hA (j : Fin d) : clearRatMatrix A B c i (some (.inl j)) = A i j := rfl
  have hB (j : Fin d) : clearRatMatrix A B c i (some (.inr j)) = B i j := rfl
  have hc : clearRatMatrix A B c i none = c i := rfl
  simp_rw [hcell, hA, hB, hc]
  have hsumA : (∑ j, (A i j : K) * ((clearRatMatrix A B c).den : K) * x j) =
      (∑ j, (A i j : K) * x j) * ((clearRatMatrix A B c).den : K) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsumB : (∑ j, (B i j : K) * ((clearRatMatrix A B c).den : K) * y j) =
      (∑ j, (B i j : K) * y j) * ((clearRatMatrix A B c).den : K) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hsumA, hsumB, ← add_mul]
  exact mul_le_mul_iff_left₀ hden_pos

theorem clearRatRows_over_rat {d r : ℕ} (A B : Fin r → Fin d → ℚ) (c : Fin r → ℚ) :
    Separations.Over ℚ (clearRatRows A B c) =
      Chain.Edge (Transfer.ratRows A) (Transfer.ratRows B) c := by
  funext x y
  apply propext
  rw [clearRatRows_over_iff]
  simp only [Rat.cast_id, Chain.Edge, Transfer.ratRows, Chain.row_apply]

theorem clearRatRows_over_real {d r : ℕ} (A B : Fin r → Fin d → ℚ) (c : Fin r → ℚ) :
    Separations.Over ℝ (clearRatRows A B c) =
      Chain.Edge (Transfer.realRows A) (Transfer.realRows B) (Transfer.realRhs c) := by
  funext x y
  apply propext
  rw [clearRatRows_over_iff]
  simp only [Chain.Edge, Transfer.realRows, Transfer.realRhs, Transfer.up, Chain.row_apply]

theorem rows_step_iff_over_rat {d r : ℕ} (P : Rows d r) (u v : Vec d) :
    P.Step u v ↔ Separations.Over ℚ P (IntegerHull.castVec u) (IntegerHull.castVec v) := by
  unfold Rows.Step Separations.Over
  apply forall_congr'
  intro i
  rw [P.lhs_eq i u v]
  simp only [IntegerHull.castVec]
  exact_mod_cast Iff.rfl

/-- Maximum finite path length of a transition relation (`0` if empty, `sSup` of
all attainable path lengths). -/
noncomputable def maxRuntime {α : Type} (R : α → α → Prop) : ℕ :=
  sSup { l : ℕ | ∃ z, PathFrom R z l }

noncomputable def maxRuntime_ℚ {d r : ℕ} (P : Rows d r) : ℕ :=
  maxRuntime (Separations.Over ℚ P)

noncomputable def maxRuntime_ℝ {d r : ℕ} (P : Rows d r) : ℕ :=
  maxRuntime (Separations.Over ℝ P)

theorem maxRuntime_promise {α : Type} {R : α → α → Prop} {k : ℕ} {P_prop : Prop}
    (hbase : ∃ z, PathFrom R z k)
    (hchar : ∀ l, (∃ z, PathFrom R z l) ↔ l ≤ k + 1 ∧ (P_prop → l ≤ k)) :
    (maxRuntime R = k ∨ maxRuntime R = k + 1) ∧
    (P_prop → maxRuntime R = k) ∧
    (¬ P_prop → maxRuntime R = k + 1) ∧
    (P_prop ↔ maxRuntime R ≤ k) := by
  let S : Set ℕ := { l : ℕ | ∃ z, PathFrom R z l }
  have hne : S.Nonempty := ⟨k, hbase⟩
  have hbdd : BddAbove S := ⟨k + 1, fun l hl => ((hchar l).mp hl).1⟩
  have hk_le : k ≤ maxRuntime R := le_csSup hbdd hbase
  have hyes : P_prop → maxRuntime R = k := by
    intro hp
    apply le_antisymm _ hk_le
    apply csSup_le hne
    intro l hl
    exact ((hchar l).mp hl).2 hp
  have hno : ¬ P_prop → maxRuntime R = k + 1 := by
    intro hnp
    have hmem_k1 : k + 1 ∈ S := (hchar (k + 1)).mpr ⟨le_rfl, fun hp => absurd hp hnp⟩
    exact le_antisymm (csSup_le hne fun l hl => ((hchar l).mp hl).1) (le_csSup hbdd hmem_k1)
  have hpromise : maxRuntime R = k ∨ maxRuntime R = k + 1 := by
    by_cases hp : P_prop
    · exact Or.inl (hyes hp)
    · exact Or.inr (hno hp)
  have hiff : P_prop ↔ maxRuntime R ≤ k := by
    constructor
    · intro hp
      rw [hyes hp]
    · intro hle
      by_contra hnp
      have heq := hno hnp
      omega
  exact ⟨hpromise, hyes, hno, hiff⟩

end Helpers

section Homogenization

open Chain.Cone

/-- Coordinate vector selecting the `(n + 1)`-th scale coordinate `Fin.last n`. -/
def homCoord (n : ℕ) : Fin (n + 1) → ℚ := fun j => if j = Fin.last n then 1 else 0

/-- Row index set for the homogenized cone (`card I + 3` fixed inequalities). -/
abbrev HomIdx (I : Type) := I ⊕ Fin 3

/-- Left matrix of the `(n + 1)`-variable homogenized cone. -/
def homA {n : ℕ} {I : Type} (A : I → Fin n → ℚ) (c : I → ℚ) : HomIdx I → Fin (n + 1) → ℚ
  | .inl i => Fin.snoc (A i) (-(c i))
  | .inr 0 => Fin.snoc 0 (-1)
  | .inr 1 => Fin.snoc 0 1
  | .inr 2 => Fin.snoc 0 1

/-- Right matrix of the `(n + 1)`-variable homogenized cone. -/
def homB {n : ℕ} {I : Type} (B : I → Fin n → ℚ) : HomIdx I → Fin (n + 1) → ℚ
  | .inl i => Fin.snoc (B i) 0
  | .inr 0 => Fin.snoc 0 1
  | .inr 1 => Fin.snoc 0 (-1)
  | .inr 2 => 0

theorem row_homCoord {n : ℕ} (x : Fin (n + 1) → ℚ) :
    Chain.row (homCoord n) x = x (Fin.last n) := by
  rw [Chain.row_apply, Fin.sum_univ_castSucc]
  simp [homCoord, Fin.ne_of_lt (Fin.castSucc_lt_last _)]

private theorem sum_snoc {n : ℕ} (u : Fin n → ℚ) (s : ℚ) (x : Fin (n + 1) → ℚ) :
    (∑ k : Fin (n + 1), (Fin.snoc u s : Fin (n + 1) → ℚ) k * x k) =
      (∑ j : Fin n, u j * x j.castSucc) + s * x (Fin.last n) := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

theorem hom_slice_iff {n : ℕ} {I : Type} (A B : I → Fin n → ℚ) (c : I → ℚ)
    (x y : Fin (n + 1) → ℚ) :
    Slice (homA A c) (homB B) (homCoord n) x y ↔
      1 ≤ x (Fin.last n) ∧ y (Fin.last n) = x (Fin.last n) ∧
      ∀ i : I, c i * x (Fin.last n) ≤
        Chain.row (A i) (Fin.init x) + Chain.row (B i) (Fin.init y) := by
  constructor
  · rintro ⟨hh, hc⟩
    rw [row_homCoord] at hh
    have h0 := hc (.inr 0)
    have h1 := hc (.inr 1)
    simp only [Transfer.ratRows, Chain.row_apply, homA, homB, sum_snoc, Pi.zero_apply,
      zero_mul, Finset.sum_const_zero, zero_add] at h0 h1
    have hy : y (Fin.last n) = x (Fin.last n) := by linarith
    refine ⟨hh, hy, fun i => ?_⟩
    have hi := hc (.inl i)
    simp only [Transfer.ratRows, Chain.row_apply, homA, homB, sum_snoc, zero_mul, add_zero] at hi
    change _ ≤ (∑ j, A i j * x j.castSucc) + ∑ j, B i j * y j.castSucc
    linarith
  · rintro ⟨hh, hy, hi⟩
    refine ⟨by rw [row_homCoord]; exact hh, ?_⟩
    rintro (i | j)
    · simp only [Transfer.ratRows, Chain.row_apply, homA, homB, sum_snoc, zero_mul, add_zero]
      have hii := hi i
      simp only [Chain.row_apply, Fin.init] at hii
      linarith
    · fin_cases j <;>
        simp only [Transfer.ratRows, Chain.row_apply, homA, homB, sum_snoc, Pi.zero_apply,
          zero_mul, Finset.sum_const_zero, zero_add, add_zero] <;>
        linarith

theorem hom_increases {n : ℕ} {I : Type} (A B : I → Fin n → ℚ) (c : I → ℚ) :
    Increases (homA A c) (homB B) (homCoord n) := by
  intro x y h
  obtain ⟨_, hy, _⟩ := (hom_slice_iff A B c x y).mp h
  rw [row_homCoord, row_homCoord, hy]

theorem slice_path_iff {n : ℕ} {I : Type} (A B : I → Fin n → ℚ) (c : I → ℚ) (l : ℕ) :
    (∃ X, PathFrom (Slice (homA A c) (homB B) (homCoord n)) X l) ↔
      (∃ x, PathFrom (Chain.Edge (Transfer.ratRows A) (Transfer.ratRows B) c) x l) := by
  constructor
  · rintro ⟨_, U, _, hpath⟩
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · exact ⟨0, fun _ => 0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
    · let h0 : ℚ := U 0 (Fin.last n)
      have hh0 : 1 ≤ h0 := ((hom_slice_iff A B c (U 0) (U 1)).mp (hpath 0 hl)).1
      have hpos : 0 < h0 := zero_lt_one.trans_le hh0
      have hconst (t : ℕ) (ht : t ≤ l) : U t (Fin.last n) = h0 := by
        induction t with
        | zero => rfl
        | succ t ih =>
          have ht' : t < l := Nat.lt_of_succ_le ht
          have hstep := ((hom_slice_iff A B c (U t) (U (t + 1))).mp (hpath t ht')).2.1
          rw [hstep, ih ht'.le]
      let u (t : ℕ) : Fin n → ℚ := fun j => U t j.castSucc / h0
      refine ⟨u 0, u, rfl, fun t ht i => ?_⟩
      have hi := ((hom_slice_iff A B c (U t) (U (t + 1))).mp (hpath t ht)).2.2 i
      rw [hconst t ht.le] at hi
      have hrowA : Chain.row (A i) (u t) = Chain.row (A i) (Fin.init (U t)) / h0 := by
        simp only [u, Chain.row_apply, Fin.init, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hrowB : Chain.row (B i) (u (t + 1)) =
          Chain.row (B i) (Fin.init (U (t + 1))) / h0 := by
        simp only [u, Chain.row_apply, Fin.init, div_eq_mul_inv, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
      change c i ≤ Chain.row (A i) (u t) + Chain.row (B i) (u (t + 1))
      rw [hrowA, hrowB, ← add_div, le_div_iff₀ hpos]
      exact hi
  · rintro ⟨_, u, _, hpath⟩
    let U (t : ℕ) : Fin (n + 1) → ℚ := Fin.snoc (u t) 1
    refine ⟨U 0, U, rfl, fun t ht => (hom_slice_iff A B c (U t) (U (t + 1))).mpr ?_⟩
    refine ⟨?_, ?_, fun i => ?_⟩
    · simp [U]
    · simp [U]
    · simp only [U, Fin.snoc_last, Fin.init_snoc, mul_one]
      have h := hpath t ht i
      simp only [Transfer.ratRows, Chain.row_apply] at h ⊢
      linarith

theorem homogenize_promise {n : ℕ} {I : Type} [Fintype I]
    (A B : I → Fin n → ℚ) (c : I → ℚ) {k : ℕ} (hk : 1 ≤ k) {P_prop : Prop}
    (hbase : ∃ x, PathFrom (Chain.Edge (Transfer.ratRows A) (Transfer.ratRows B) c) x k)
    (hchar : ∀ l, (∃ x, PathFrom (Chain.Edge (Transfer.ratRows A) (Transfer.ratRows B) c) x l) ↔
      l ≤ k + 1 ∧ (P_prop → l ≤ k)) :
    let A' := homA A c
    let B' := homB B
    let h := homCoord n
    (P_prop ↔ RationalDepth A' B' h (k - 1)) ∧
    (P_prop ↔ RealDepth A' B' h (k - 1)) ∧
    (P_prop ↔ IntegerDepth A' B' h (k - 1)) ∧
    (P_prop →
      RationalDepth A' B' h (k - 1) ∧ RealDepth A' B' h (k - 1) ∧ IntegerDepth A' B' h (k - 1) ∧
      (2 ≤ k → ¬ RationalDepth A' B' h (k - 2) ∧ ¬ RealDepth A' B' h (k - 2) ∧
        ¬ IntegerDepth A' B' h (k - 2))) ∧
    (¬ P_prop →
      ¬ RationalDepth A' B' h (k - 1) ∧ ¬ RealDepth A' B' h (k - 1) ∧
        ¬ IntegerDepth A' B' h (k - 1) ∧
      RationalDepth A' B' h k ∧ RealDepth A' B' h k ∧ IntegerDepth A' B' h k) := by
  intro A' B' h
  have mon := hom_increases A B c
  have hbnd (m : ℕ) :
      BoundedBy A' B' h m ↔
        ¬ (m + 2 ≤ k + 1 ∧ (P_prop → m + 2 ≤ k)) := by
    unfold BoundedBy
    rw [← not_exists, slice_path_iff, hchar]
  have hb_km1 : BoundedBy A' B' h (k - 1) ↔ P_prop := by
    rw [hbnd (k - 1), show k - 1 + 2 = k + 1 by omega]
    constructor
    · intro hno
      by_contra hnp
      exact hno ⟨le_rfl, fun hp => absurd hp hnp⟩
    · intro hp ⟨_, hle⟩
      have := hle hp
      omega
  have hb_k : BoundedBy A' B' h k := by
    rw [hbnd k]
    intro ⟨hle, _⟩
    omega
  have hb_km2 : 2 ≤ k → ¬ BoundedBy A' B' h (k - 2) := by
    intro hk2 hb
    obtain ⟨X, hX⟩ := (slice_path_iff A B c k).mpr hbase
    have hX' : PathFrom (Slice A' B' h) X (k - 2 + 1 + 1) := by
      rwa [show k - 2 + 1 + 1 = k by omega]
    exact hb X hX'
  have eq_km1 := lemma28 A' B' h mon (k - 1)
  have eq_k := lemma28 A' B' h mon k
  have eq_km2 := lemma28 A' B' h mon (k - 2)
  refine ⟨hb_km1.symm.trans eq_km1.1.symm,
    hb_km1.symm.trans eq_km1.2.1.symm,
    hb_km1.symm.trans eq_km1.2.2.symm, ?_, ?_⟩
  · intro hp
    refine ⟨eq_km1.1.mpr (hb_km1.mpr hp), eq_km1.2.1.mpr (hb_km1.mpr hp),
      eq_km1.2.2.mpr (hb_km1.mpr hp), fun hk2 => ?_⟩
    have hnb := hb_km2 hk2
    exact ⟨mt eq_km2.1.mp hnb, mt eq_km2.2.1.mp hnb, mt eq_km2.2.2.mp hnb⟩
  · intro hnp
    have hnb : ¬ BoundedBy A' B' h (k - 1) := mt hb_km1.mp hnp
    exact ⟨mt eq_km1.1.mp hnb, mt eq_km1.2.1.mp hnb, mt eq_km1.2.2.mp hnb,
      eq_k.1.mpr hb_k, eq_k.2.1.mpr hb_k, eq_k.2.2.mpr hb_k⟩

/-- Equivalence `Option (Fin r ⊕ Fin 3) ≃ Fin (r + 4)` for indexing the cone rows. -/
def depthIdxEquiv (r : ℕ) : Option (HomIdx (Fin r)) ≃ Fin (r + 4) where
  toFun
    | none => ⟨r + 3, by omega⟩
    | some (.inl j) => ⟨j.val, by omega⟩
    | some (.inr j) => ⟨r + j.val, by omega⟩
  invFun k :=
    if h1 : k.val < r then some (.inl ⟨k.val, h1⟩)
    else if h2 : k.val < r + 3 then some (.inr ⟨k.val - r, by omega⟩)
    else none
  left_inv := by
    rintro (_ | (j | j))
    · simp
    · simp [j.isLt]
    · simp [show ¬ (r + j.val < r) by omega, show r + j.val < r + 3 by omega]
  right_inv := by
    intro k
    ext
    dsimp only
    split_ifs <;> dsimp <;> omega

/-- Compile an `n`-variable rational linear loop `(A, B, c)` with `r` rows into an
`(n + 1)`-variable integer depth loop `Rows (n + 1) (r + 4)`. -/
noncomputable def compileConeRows {n r : ℕ}
    (A B : Fin r → Fin n → ℚ) (c : Fin r → ℚ) : Rows (n + 1) (r + 4) :=
  let A' := homA A c
  let B' := homB B
  let h := homCoord n
  let e := depthIdxEquiv r
  clearRatRows
    (fun i => left A' B' h (e.symm i))
    (fun i => right B' (e.symm i))
    (fun i => rhs (e.symm i))

private theorem compileConeRows_over_rat {n r : ℕ}
    (A B : Fin r → Fin n → ℚ) (c : Fin r → ℚ) :
    Separations.Over ℚ (compileConeRows A B c) =
      Chain.Edge (Transfer.ratRows (left (homA A c) (homB B) (homCoord n)))
        (Transfer.ratRows (right (homB B))) rhs := by
  let A' := homA A c
  let B' := homB B
  let h := homCoord n
  let e := depthIdxEquiv r
  funext x y
  apply propext
  unfold compileConeRows
  rw [clearRatRows_over_rat]
  constructor
  · intro h_edge j
    have hj := h_edge (e j)
    simpa only [e, Transfer.ratRows, Equiv.symm_apply_apply] using hj
  · intro h_edge i
    exact h_edge (e.symm i)

private theorem compileConeRows_over_real {n r : ℕ}
    (A B : Fin r → Fin n → ℚ) (c : Fin r → ℚ) :
    Separations.Over ℝ (compileConeRows A B c) =
      Chain.Edge (Transfer.realRows (left (homA A c) (homB B) (homCoord n)))
        (Transfer.realRows (right (homB B))) (Transfer.realRhs rhs) := by
  let A' := homA A c
  let B' := homB B
  let h := homCoord n
  let e := depthIdxEquiv r
  funext x y
  apply propext
  unfold compileConeRows
  rw [clearRatRows_over_real]
  constructor
  · intro h_edge j
    have hj := h_edge (e j)
    simpa only [e, Transfer.realRows, Transfer.realRhs, Equiv.symm_apply_apply] using hj
  · intro h_edge i
    exact h_edge (e.symm i)

theorem compileConeRows_step_iff {n r : ℕ}
    (A B : Fin r → Fin n → ℚ) (c : Fin r → ℚ) (x z : Vec (n + 1)) :
    (compileConeRows A B c).Step x z ↔
      IntegerSlice (homA A c) (homB B) (homCoord n) x (z - x) := by
  rw [rows_step_iff_over_rat, compileConeRows_over_rat, edge_iff]
  change Slice (homA A c) (homB B) (homCoord n) (Chain.castVec x) (Chain.castVec z - Chain.castVec x) ↔ _
  rw [← Chain.castVec_sub]
  rfl

theorem compileConeRows_depth_rat {n r : ℕ}
    (A B : Fin r → Fin n → ℚ) (c : Fin r → ℚ) (m : ℕ) :
    IntegerHull.Depth (Separations.Over ℚ (compileConeRows A B c)) (m + 1) ↔
      RationalDepth (homA A c) (homB B) (homCoord n) m := by
  unfold IntegerHull.Depth RationalDepth
  rw [compileConeRows_over_rat]

theorem compileConeRows_depth_real {n r : ℕ}
    (A B : Fin r → Fin n → ℚ) (c : Fin r → ℚ) (m : ℕ) :
    IntegerHull.RealDepth (compileConeRows A B c) (m + 1) ↔
      RealDepth (homA A c) (homB B) (homCoord n) m := by
  unfold IntegerHull.RealDepth RealDepth
  rw [compileConeRows_over_real]

theorem compileConeRows_depth_int {n r : ℕ}
    (A B : Fin r → Fin n → ℚ) (c : Fin r → ℚ) (m : ℕ) :
    IntegerHull.IntegerRank (compileConeRows A B c).Step m ↔
      IntegerDepth (homA A c) (homB B) (homCoord n) m := by
  unfold IntegerHull.IntegerRank IntegerDepth
  have hstep : (compileConeRows A B c).Step =
      (fun x z => IntegerSlice (homA A c) (homB B) (homCoord n) x (z - x)) := by
    funext x z
    exact propext (compileConeRows_step_iff A B c x z)
  rw [hstep]

theorem compileConeRows_nonempty {n r : ℕ}
    (A B : Fin r → Fin n → ℚ) (c : Fin r → ℚ)
    (h1 : ∃ x, PathFrom (Chain.Edge (Transfer.ratRows A) (Transfer.ratRows B) c) x 1) :
    (∃ x z, Separations.Over ℚ (compileConeRows A B c) x z) ∧
    (∃ x z, Separations.Over ℝ (compileConeRows A B c) x z) ∧
    (∃ x z, (compileConeRows A B c).Step x z) := by
  obtain ⟨X, hX⟩ := (slice_path_iff A B c 1).mpr h1
  obtain ⟨z, U, _, hU⟩ := integer_path _ _ _ hX
  have hstep : IntegerSlice (homA A c) (homB B) (homCoord n) (U 0) (U 1) := hU 0 Nat.zero_lt_one
  have hzq : (compileConeRows A B c).Step (U 0) (U 0 + U 1) := by
    rw [compileConeRows_step_iff, add_sub_cancel_left]
    exact hstep
  have hq : Separations.Over ℚ (compileConeRows A B c)
      (IntegerHull.castVec (U 0)) (IntegerHull.castVec (U 0 + U 1)) :=
    (rows_step_iff_over_rat _ _ _).mp hzq
  have hr : Separations.Over ℝ (compileConeRows A B c)
      (Transfer.up (IntegerHull.castVec (U 0)))
      (Transfer.up (IntegerHull.castVec (U 0 + U 1))) := by
    rw [compileConeRows_over_real]
    rw [compileConeRows_over_rat] at hq
    exact Transfer.edge_up _ _ _ hq
  exact ⟨⟨_, _, hq⟩, ⟨_, _, hr⟩, ⟨_, _, hzq⟩⟩

theorem compileConeRows_promise {n r : ℕ}
    (A B : Fin r → Fin n → ℚ) (c : Fin r → ℚ) {k : ℕ} (hk : 1 ≤ k) {P_prop : Prop}
    (hbase : ∃ x, PathFrom (Chain.Edge (Transfer.ratRows A) (Transfer.ratRows B) c) x k)
    (hchar : ∀ l, (∃ x, PathFrom (Chain.Edge (Transfer.ratRows A) (Transfer.ratRows B) c) x l) ↔
      l ≤ k + 1 ∧ (P_prop → l ≤ k)) :
    let P_depth := compileConeRows A B c
    (P_prop ↔ IntegerHull.Depth (Separations.Over ℚ P_depth) k) ∧
    (P_prop ↔ IntegerHull.RealDepth P_depth k) ∧
    (P_prop ↔ IntegerHull.IntegerRank P_depth.Step (k - 1)) ∧
    (P_prop →
      (IntegerHull.Depth (Separations.Over ℚ P_depth) k ∧
        ¬ IntegerHull.Depth (Separations.Over ℚ P_depth) (k - 1)) ∧
      (IntegerHull.RealDepth P_depth k ∧
        ¬ IntegerHull.RealDepth P_depth (k - 1)) ∧
      (IntegerHull.IntegerRank P_depth.Step (k - 1) ∧
        (2 ≤ k → ¬ IntegerHull.IntegerRank P_depth.Step (k - 2)) ∧
        (∃ x y, P_depth.Step x y))) ∧
    (¬ P_prop →
      (IntegerHull.Depth (Separations.Over ℚ P_depth) (k + 1) ∧
        ¬ IntegerHull.Depth (Separations.Over ℚ P_depth) k) ∧
      (IntegerHull.RealDepth P_depth (k + 1) ∧
        ¬ IntegerHull.RealDepth P_depth k) ∧
      (IntegerHull.IntegerRank P_depth.Step k ∧
        ¬ IntegerHull.IntegerRank P_depth.Step (k - 1))) := by
  intro P_depth
  obtain ⟨h1_q, h1_r, h1_z⟩ := compileConeRows_nonempty A B c (by
    obtain ⟨x, U, hx, hU⟩ := hbase
    exact ⟨x, U, hx, fun t ht => hU t (ht.trans_le hk)⟩)
  have hhom := homogenize_promise A B c hk hbase hchar
  have hkm1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hrat_iff : P_prop ↔ IntegerHull.Depth (Separations.Over ℚ P_depth) k := by
    rw [← hkm1, compileConeRows_depth_rat]
    exact hhom.1
  have hreal_iff : P_prop ↔ IntegerHull.RealDepth P_depth k := by
    rw [← hkm1, compileConeRows_depth_real]
    exact hhom.2.1
  have hint_iff : P_prop ↔ IntegerHull.IntegerRank P_depth.Step (k - 1) := by
    rw [compileConeRows_depth_int]
    exact hhom.2.2.1
  refine ⟨hrat_iff, hreal_iff, hint_iff, ?_, ?_⟩
  · intro hp
    obtain ⟨hq, hr, hz, hdrop⟩ := hhom.2.2.2.1 hp
    have hq_k : IntegerHull.Depth (Separations.Over ℚ P_depth) k := by
      rw [← hkm1, compileConeRows_depth_rat]; exact hq
    have hr_k : IntegerHull.RealDepth P_depth k := by
      rw [← hkm1, compileConeRows_depth_real]; exact hr
    have hz_k : IntegerHull.IntegerRank P_depth.Step (k - 1) := by
      rw [compileConeRows_depth_int]; exact hz
    have hq_prev : ¬ IntegerHull.Depth (Separations.Over ℚ P_depth) (k - 1) := by
      by_cases hk2 : 2 ≤ k
      · rw [show k - 1 = k - 2 + 1 by omega, compileConeRows_depth_rat]
        exact (hdrop hk2).1
      · have hk1 : k = 1 := by omega
        rw [hk1]
        rintro ⟨a, b, hrank⟩
        obtain ⟨x, z, hxz⟩ := h1_q
        obtain ⟨i, hi, _⟩ := hrank x z hxz
        exact Nat.not_lt_zero _ hi
    have hr_prev : ¬ IntegerHull.RealDepth P_depth (k - 1) := by
      by_cases hk2 : 2 ≤ k
      · rw [show k - 1 = k - 2 + 1 by omega, compileConeRows_depth_real]
        exact (hdrop hk2).2.1
      · have hk1 : k = 1 := by omega
        rw [hk1]
        rintro ⟨a, b, hrank⟩
        obtain ⟨x, z, hxz⟩ := h1_r
        obtain ⟨i, hi, _⟩ := hrank x z hxz
        exact Nat.not_lt_zero _ hi
    have hz_prev : 2 ≤ k → ¬ IntegerHull.IntegerRank P_depth.Step (k - 2) := by
      intro hk2
      rw [compileConeRows_depth_int]
      exact (hdrop hk2).2.2
    exact ⟨⟨hq_k, hq_prev⟩, ⟨hr_k, hr_prev⟩, ⟨hz_k, hz_prev, h1_z⟩⟩
  · intro hnp
    obtain ⟨hnq, hnr, hnz, hq_k1, hr_k1, hz_k1⟩ := hhom.2.2.2.2 hnp
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [compileConeRows_depth_rat]; exact hq_k1
    · rw [← hkm1, compileConeRows_depth_rat]; exact hnq
    · rw [compileConeRows_depth_real]; exact hr_k1
    · rw [← hkm1, compileConeRows_depth_real]; exact hnr
    · rw [compileConeRows_depth_int]; exact hz_k1
    · rw [compileConeRows_depth_int]; exact hnz

end Homogenization

section NineVariableSystem

/-- Embedding `x : Fin 4` into `Fin 9` at indices `0..3`. -/
def xIdx (j : Fin 4) : Fin 9 := ⟨j.val, by omega⟩

/-- Embedding `m : Fin 4` into `Fin 9` at indices `4..7`. -/
def mIdx (j : Fin 4) : Fin 9 := ⟨j.val + 4, by omega⟩

/-- Index of the clock variable `time` in `Fin 9`. -/
def tIdx : Fin 9 := ⟨8, by omega⟩

def unpackState {K : Type} (y : Fin 9 → K) : PrescribedPath.State K 4 where
  x j := y (xIdx j)
  m j := y (mIdx j)
  time := y tIdx

def packState {K : Type} (s : PrescribedPath.State K 4) : Fin 9 → K := fun k =>
  if h0 : k.val < 4 then s.x ⟨k.val, h0⟩
  else if h1 : k.val < 8 then s.m ⟨k.val - 4, by omega⟩
  else s.time

@[simp] theorem unpack_pack {K : Type} (s : PrescribedPath.State K 4) :
    unpackState (packState s) = s := by
  cases s with
  | mk x m time =>
    simp only [unpackState, packState, xIdx, mIdx, tIdx]
    congr 1
    · funext j
      simp [j.isLt]
    · funext j
      simp [show ¬ (j.val + 4 < 4) by omega, show j.val + 4 < 8 by omega]

@[simp] theorem pack_unpack {K : Type} (y : Fin 9 → K) :
    packState (unpackState y) = y := by
  funext k
  fin_cases k <;> rfl

theorem sum_fin9 {K : Type} [AddCommMonoid K] (f : Fin 9 → K) :
    (∑ k : Fin 9, f k) =
      (∑ j : Fin 4, f (xIdx j)) + (∑ j : Fin 4, f (mIdx j)) + f tIdx := by
  let E : (Fin 4 ⊕ Fin 4) ⊕ Unit ≃ Fin 9 :=
    { toFun := fun s => match s with
        | .inl (.inl j) => xIdx j
        | .inl (.inr j) => mIdx j
        | .inr () => tIdx
      invFun := fun k =>
        if h0 : k.val < 4 then .inl (.inl ⟨k.val, h0⟩)
        else if h1 : k.val < 8 then .inl (.inr ⟨k.val - 4, by omega⟩)
        else .inr ()
      left_inv := by
        rintro ((j | j) | ⟨⟩)
        · simp [xIdx, j.isLt]
        · simp [mIdx, show ¬ (j.val + 4 < 4) by omega, show j.val + 4 < 8 by omega]
        · simp [tIdx]
      right_inv := by
        intro k
        ext
        dsimp only
        split_ifs <;> simp [xIdx, mIdx, tIdx] <;> omega }
  rw [← Equiv.sum_comp E]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, E, Equiv.coe_fn_mk]

/-- Fixed row index type for the 9-variable `PrescribedPath.System`, depending
only on `A` and `T` (independent of `v`, `μ`, `i`, and `H`). -/
inductive RowIdx9 (A : Model ℚ 4) (T : Finset (Row A → ℚ)) : Type
  | srcXLo (j : Fin 4)
  | srcXHi (j : Fin 4)
  | srcMLo (j : Fin 4)
  | srcMSum
  | dstXLo (j : Fin 4)
  | dstXHi (j : Fin 4)
  | dstMLo (j : Fin 4)
  | dstMSum
  | bellman (j : Fin 4) (a : Fin (A.count j + 1))
  | flow (w : { r : Row A → ℚ // r ∈ T })
  | clockLe
  | clockGe
  | srcTLo
  | srcTHi
  | srcGuardX (j : Fin 4)
  | srcGuardM (j : Fin 4)
  | srcGuardAccept
  | dstTLo
  | dstTHi
  | dstGuardX (j : Fin 4)
  | dstGuardM (j : Fin 4)
  | dstGuardAccept

noncomputable instance instFintypeRowIdx9 (A : Model ℚ 4) (T : Finset (Row A → ℚ)) :
    Fintype (RowIdx9 A T) := by
  let S :=
    (Fin 10 × Fin 4) ⊕
    Fin 10 ⊕
    ((j : Fin 4) × Fin (A.count j + 1)) ⊕
    { r : Row A → ℚ // r ∈ T }
  refine Fintype.ofEquiv S ?_
  let fromVec4 : Fin 10 → Fin 4 → RowIdx9 A T
    | 0, j => .srcXLo j
    | 1, j => .srcXHi j
    | 2, j => .srcMLo j
    | 3, j => .dstXLo j
    | 4, j => .dstXHi j
    | 5, j => .dstMLo j
    | 6, j => .srcGuardX j
    | 7, j => .srcGuardM j
    | 8, j => .dstGuardX j
    | 9, j => .dstGuardM j
  let fromScalar : Fin 10 → RowIdx9 A T
    | 0 => .srcMSum
    | 1 => .dstMSum
    | 2 => .clockLe
    | 3 => .clockGe
    | 4 => .srcTLo
    | 5 => .srcTHi
    | 6 => .srcGuardAccept
    | 7 => .dstTLo
    | 8 => .dstTHi
    | 9 => .dstGuardAccept
  refine
    { toFun := fun s => match s with
        | .inl (t, j) => fromVec4 t j
        | .inr (.inl t) => fromScalar t
        | .inr (.inr (.inl ⟨j, a⟩)) => .bellman j a
        | .inr (.inr (.inr w)) => .flow w
      invFun := fun r => match r with
        | .srcXLo j => .inl (0, j)
        | .srcXHi j => .inl (1, j)
        | .srcMLo j => .inl (2, j)
        | .dstXLo j => .inl (3, j)
        | .dstXHi j => .inl (4, j)
        | .dstMLo j => .inl (5, j)
        | .srcGuardX j => .inl (6, j)
        | .srcGuardM j => .inl (7, j)
        | .dstGuardX j => .inl (8, j)
        | .dstGuardM j => .inl (9, j)
        | .srcMSum => .inr (.inl 0)
        | .dstMSum => .inr (.inl 1)
        | .clockLe => .inr (.inl 2)
        | .clockGe => .inr (.inl 3)
        | .srcTLo => .inr (.inl 4)
        | .srcTHi => .inr (.inl 5)
        | .srcGuardAccept => .inr (.inl 6)
        | .dstTLo => .inr (.inl 7)
        | .dstTHi => .inr (.inl 8)
        | .dstGuardAccept => .inr (.inl 9)
        | .bellman j a => .inr (.inr (.inl ⟨j, a⟩))
        | .flow w => .inr (.inr (.inr w))
      left_inv := by
        rintro (⟨t, j⟩ | t | ⟨j, a⟩ | w)
        · fin_cases t <;> rfl
        · fin_cases t <;> rfl
        · rfl
        · rfl
      right_inv := fun r => by cases r <;> rfl }

private def xVec {K : Type} [Zero K] (f : Fin 4 → K) : Fin 9 → K := fun k =>
  if h : k.val < 4 then f ⟨k.val, h⟩ else 0

private def mVec {K : Type} [Zero K] (f : Fin 4 → K) : Fin 9 → K := fun k =>
  if h : 4 ≤ k.val ∧ k.val < 8 then f ⟨k.val - 4, by omega⟩ else 0

private def tVec {K : Type} [Zero K] (s : K) : Fin 9 → K := fun k =>
  if k.val = 8 then s else 0

private theorem xVec_xIdx {K : Type} [Zero K] (f : Fin 4 → K) (j : Fin 4) :
    xVec f (xIdx j) = f j := by
  simp [xVec, xIdx, j.isLt]

private theorem xVec_mIdx {K : Type} [Zero K] (f : Fin 4 → K) (j : Fin 4) :
    xVec f (mIdx j) = 0 := by
  simp [xVec, mIdx, show ¬ (j.val + 4 < 4) by omega]

private theorem xVec_tIdx {K : Type} [Zero K] (f : Fin 4 → K) :
    xVec f tIdx = 0 := by
  simp [xVec, tIdx]

private theorem mVec_xIdx {K : Type} [Zero K] (f : Fin 4 → K) (j : Fin 4) :
    mVec f (xIdx j) = 0 := by
  simp [mVec, xIdx, show ¬ (4 ≤ j.val ∧ j.val < 8) by omega]

private theorem mVec_mIdx {K : Type} [Zero K] (f : Fin 4 → K) (j : Fin 4) :
    mVec f (mIdx j) = f j := by
  simp [mVec, mIdx, show 4 ≤ j.val + 4 ∧ j.val + 4 < 8 by omega]

private theorem mVec_tIdx {K : Type} [Zero K] (f : Fin 4 → K) :
    mVec f tIdx = 0 := by
  simp [mVec, tIdx]

private theorem tVec_xIdx {K : Type} [Zero K] (s : K) (j : Fin 4) :
    tVec s (xIdx j) = 0 := by
  simp [tVec, xIdx, show j.val ≠ 8 by omega]

private theorem tVec_mIdx {K : Type} [Zero K] (s : K) (j : Fin 4) :
    tVec s (mIdx j) = 0 := by
  simp [tVec, mIdx, show j.val + 4 ≠ 8 by omega]

private theorem tVec_tIdx {K : Type} [Zero K] (s : K) :
    tVec s tIdx = s := by
  simp [tVec, tIdx]

private theorem sum_xVec {K : Type} [Field K] (f : Fin 4 → K) (y : Fin 9 → K) :
    (∑ k : Fin 9, xVec f k * y k) = ∑ j : Fin 4, f j * (unpackState y).x j := by
  rw [sum_fin9]
  simp [xVec_xIdx, xVec_mIdx, xVec_tIdx, unpackState]

private theorem sum_mVec {K : Type} [Field K] (f : Fin 4 → K) (y : Fin 9 → K) :
    (∑ k : Fin 9, mVec f k * y k) = ∑ j : Fin 4, f j * (unpackState y).m j := by
  rw [sum_fin9]
  simp [mVec_xIdx, mVec_mIdx, mVec_tIdx, unpackState]

private theorem sum_tVec {K : Type} [Field K] (s : K) (y : Fin 9 → K) :
    (∑ k : Fin 9, tVec s k * y k) = s * (unpackState y).time := by
  rw [sum_fin9]
  simp [tVec_xIdx, tVec_mIdx, tVec_tIdx, unpackState]

private def unit4 (j : Fin 4) : Fin 4 → ℚ := fun l => if l = j then 1 else 0

/-- Left rational matrix for `PrescribedPath.System` in 9 variables. -/
def sysA9 (A : Model ℚ 4) (T : Finset (Row A → ℚ)) (v : V ℚ 4) (i : Fin 4) :
    RowIdx9 A T → Fin 9 → ℚ
  | .srcXLo j => xVec (unit4 j)
  | .srcXHi j => xVec (-unit4 j)
  | .srcMLo j => mVec (unit4 j)
  | .srcMSum => mVec (fun _ => -1)
  | .dstXLo _ => 0
  | .dstXHi _ => 0
  | .dstMLo _ => 0
  | .dstMSum => 0
  | .bellman j a => xVec (fun l => -(A.row j a l))
  | .flow w => mVec (fun l => w.1 (.out l false) - w.1 (.out l true))
  | .clockLe => tVec (-1)
  | .clockGe => tVec 1
  | .srcTLo => tVec 1
  | .srcTHi => tVec (-1)
  | .srcGuardX j => xVec (unit4 j) + tVec 1
  | .srcGuardM j => mVec (unit4 j) + tVec 1
  | .srcGuardAccept => xVec (-unit4 i) + mVec v + tVec (-1)
  | .dstTLo => 0
  | .dstTHi => 0
  | .dstGuardX _ => 0
  | .dstGuardM _ => 0
  | .dstGuardAccept => 0

/-- Right rational matrix for `PrescribedPath.System` in 9 variables. -/
def sysB9 (A : Model ℚ 4) (T : Finset (Row A → ℚ)) (v : V ℚ 4) (i : Fin 4) :
    RowIdx9 A T → Fin 9 → ℚ
  | .srcXLo _ => 0
  | .srcXHi _ => 0
  | .srcMLo _ => 0
  | .srcMSum => 0
  | .dstXLo j => xVec (unit4 j)
  | .dstXHi j => xVec (-unit4 j)
  | .dstMLo j => mVec (unit4 j)
  | .dstMSum => mVec (fun _ => -1)
  | .bellman j _ => xVec (unit4 j)
  | .flow w => mVec (fun l => w.1 (.into l false) - w.1 (.into l true))
  | .clockLe => tVec 1
  | .clockGe => tVec (-1)
  | .srcTLo => 0
  | .srcTHi => 0
  | .srcGuardX _ => 0
  | .srcGuardM _ => 0
  | .srcGuardAccept => 0
  | .dstTLo => tVec 1
  | .dstTHi => tVec (-1)
  | .dstGuardX j => xVec (unit4 j) + tVec 1
  | .dstGuardM j => mVec (unit4 j) + tVec 1
  | .dstGuardAccept => xVec (-unit4 i) + mVec v + tVec (-1)

/-- Right-hand side vector for `PrescribedPath.System` in 9 variables. -/
def sysC9 (A : Model ℚ 4) (T : Finset (Row A → ℚ)) (v μ : V ℚ 4) (H : ℕ) :
    RowIdx9 A T → ℚ
  | .srcXLo _ => 0
  | .srcXHi _ => -1
  | .srcMLo _ => 0
  | .srcMSum => -1
  | .dstXLo _ => 0
  | .dstXHi _ => -1
  | .dstMLo _ => 0
  | .dstMSum => -1
  | .bellman _ _ => 0
  | .flow _ => 0
  | .clockLe => 1
  | .clockGe => -1
  | .srcTLo => 0
  | .srcTHi => -(H : ℚ)
  | .srcGuardX j => v j
  | .srcGuardM j => μ j
  | .srcGuardAccept => -(H : ℚ)
  | .dstTLo => 0
  | .dstTHi => -(H : ℚ)
  | .dstGuardX j => v j
  | .dstGuardM j => μ j
  | .dstGuardAccept => -(H : ℚ)

private theorem tests_sum_eq {A : Model ℚ 4} {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (w : Row A → ℚ) (m n : V K 4) :
    (∑ r : Row A, (w r : K) * (before (liftModel K A) r m + after (liftModel K A) r n)) =
      (∑ l : Fin 4, ((w (.out l true) - w (.out l false) : ℚ) : K) * m l) +
        ∑ l : Fin 4, ((w (.into l true) - w (.into l false) : ℚ) : K) * n l := by
  let f : Row A → K := fun r =>
    (w r : K) * (before (liftModel K A) r m + after (liftModel K A) r n)
  let E : Row A ≃
      ((i : Fin 4) × Fin (A.count i + 1)) ⊕ (Fin 4 × Bool) ⊕ (Fin 4 × Bool) :=
    { toFun := fun r => match r with
        | .weight i a => .inl ⟨i, a⟩
        | .out i b => .inr (.inl (i, b))
        | .into j b => .inr (.inr (j, b))
      invFun := fun s => match s with
        | .inl ⟨i, a⟩ => .weight i a
        | .inr (.inl (i, b)) => .out i b
        | .inr (.inr (j, b)) => .into j b
      left_inv := fun r => by cases r <;> rfl
      right_inv := fun s => by rcases s with ⟨i, a⟩ | ⟨i, b⟩ | ⟨j, b⟩ <;> rfl }
  have hsum : (∑ r : Row A, f r) =
      (∑ i : Fin 4, ∑ a : Fin (A.count i + 1), f (.weight i a)) +
      (∑ i : Fin 4, (f (.out i true) + f (.out i false))) +
      (∑ j : Fin 4, (f (.into j true) + f (.into j false))) := by
    rw [← Equiv.sum_comp E.symm]
    simp only [Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type,
      Fintype.sum_bool, E, Equiv.coe_fn_symm_mk]
    rw [add_assoc]
  rw [hsum]
  have hw : ∀ i a, f (.weight i a) = 0 := fun i a => by
    simp [f, before, after]
  have ho : ∀ i, f (.out i true) + f (.out i false) =
      ((w (.out i true) - w (.out i false) : ℚ) : K) * m i := fun i => by
    simp only [f, before, after, coord, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, add_zero, LinearMap.neg_apply, Rat.cast_sub]
    ring
  have hi : ∀ j, f (.into j true) + f (.into j false) =
      ((w (.into j true) - w (.into j false) : ℚ) : K) * n j := fun j => by
    simp only [f, before, after, coord, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.zero_apply, zero_add, LinearMap.neg_apply, Rat.cast_sub]
    ring
  simp [hw, ho, hi]

private theorem sum_cast_vec_add {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (u v : Fin 9 → ℚ) (y : Fin 9 → K) :
    (∑ k : Fin 9, (((u + v) k : ℚ) : K) * y k) =
      (∑ k : Fin 9, (u k : K) * y k) + ∑ k : Fin 9, (v k : K) * y k := by
  simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]

private theorem sum_cast_xVec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : Fin 4 → ℚ) (y : Fin 9 → K) :
    (∑ k : Fin 9, (xVec (K := ℚ) f k : K) * y k) = ∑ j : Fin 4, (f j : K) * (unpackState y).x j := by
  have hx (k : Fin 9) : ((xVec (K := ℚ) f k : ℚ) : K) = xVec (fun j => (f j : K)) k := by
    unfold xVec
    split_ifs
    · rfl
    · exact Rat.cast_zero
  simp_rw [hx]
  exact sum_xVec (fun j => (f j : K)) y

private theorem sum_cast_mVec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : Fin 4 → ℚ) (y : Fin 9 → K) :
    (∑ k : Fin 9, (mVec (K := ℚ) f k : K) * y k) = ∑ j : Fin 4, (f j : K) * (unpackState y).m j := by
  have hm (k : Fin 9) : ((mVec (K := ℚ) f k : ℚ) : K) = mVec (fun j => (f j : K)) k := by
    unfold mVec
    split_ifs
    · rfl
    · exact Rat.cast_zero
  simp_rw [hm]
  exact sum_mVec (fun j => (f j : K)) y

private theorem sum_cast_tVec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : ℚ) (y : Fin 9 → K) :
    (∑ k : Fin 9, (tVec (K := ℚ) s k : K) * y k) = (s : K) * (unpackState y).time := by
  have ht (k : Fin 9) : ((tVec (K := ℚ) s k : ℚ) : K) = tVec (s : K) k := by
    unfold tVec
    split_ifs
    · rfl
    · exact Rat.cast_zero
  simp_rw [ht]
  exact sum_tVec (s : K) y

private theorem sum_cast_unit4 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (j : Fin 4) (v : Fin 4 → K) :
    (∑ l : Fin 4, (unit4 j l : K) * v l) = v j := by
  simp [unit4, apply_ite (Rat.cast : ℚ → K)]

private theorem sum_cast_neg_unit4 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (j : Fin 4) (v : Fin 4 → K) :
    (∑ l : Fin 4, ((-unit4 j) l : K) * v l) = -(v j) := by
  simp [unit4, apply_ite (Rat.cast : ℚ → K)]

theorem sys9_iff (A : Model ℚ 4) (T : Finset (Row A → ℚ)) (v μ : V ℚ 4) (i : Fin 4) (H : ℕ)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y : Fin 9 → K) :
    (∀ r : RowIdx9 A T,
      (sysC9 A T v μ H r : K) ≤
        (∑ k : Fin 9, (sysA9 A T v i r k : K) * x k) +
          ∑ k : Fin 9, (sysB9 A T v i r k : K) * y k) ↔
      PrescribedPath.System A T v μ i H K (unpackState x) (unpackState y) := by
  let sx := unpackState x
  let sy := unpackState y
  have lhs_eval (r : RowIdx9 A T) :
      ((sysC9 A T v μ H r : K) ≤
        (∑ k : Fin 9, (sysA9 A T v i r k : K) * x k) +
          ∑ k : Fin 9, (sysB9 A T v i r k : K) * y k) ↔
      match r with
      | .srcXLo j => 0 ≤ sx.x j
      | .srcXHi j => sx.x j ≤ 1
      | .srcMLo j => 0 ≤ sx.m j
      | .srcMSum => ∑ j, sx.m j ≤ 1
      | .dstXLo j => 0 ≤ sy.x j
      | .dstXHi j => sy.x j ≤ 1
      | .dstMLo j => 0 ≤ sy.m j
      | .dstMSum => ∑ j, sy.m j ≤ 1
      | .bellman j a => dot (liftVec K (A.row j a)) sx.x ≤ sy.x j
      | .flow w => (∑ l : Row A, (w.1 l : K) *
          (before (liftModel K A) l sx.m + after (liftModel K A) l sy.m)) ≤ 0
      | .clockLe => sx.time + 1 ≤ sy.time
      | .clockGe => sy.time ≤ sx.time + 1
      | .srcTLo => 0 ≤ sx.time
      | .srcTHi => sx.time ≤ (H : K)
      | .srcGuardX j => (v j : K) - sx.time ≤ sx.x j
      | .srcGuardM j => (μ j : K) - sx.time ≤ sx.m j
      | .srcGuardAccept => sx.x i ≤ dot sx.m (liftVec K v) + (H : K) - sx.time
      | .dstTLo => 0 ≤ sy.time
      | .dstTHi => sy.time ≤ (H : K)
      | .dstGuardX j => (v j : K) - sy.time ≤ sy.x j
      | .dstGuardM j => (μ j : K) - sy.time ≤ sy.m j
      | .dstGuardAccept => sy.x i ≤ dot sy.m (liftVec K v) + (H : K) - sy.time := by
    cases r with
    | srcXLo j =>
      simp [sysC9, sysA9, sysB9, sum_cast_xVec, sum_cast_unit4, sx]
    | srcXHi j =>
      simp [sysC9, sysA9, sysB9, sum_cast_xVec, sum_cast_unit4, sx]
    | srcMLo j =>
      simp [sysC9, sysA9, sysB9, sum_cast_mVec, sum_cast_unit4, sx]
    | srcMSum =>
      simp [sysC9, sysA9, sysB9, sum_cast_mVec, sx]
    | dstXLo j =>
      simp [sysC9, sysA9, sysB9, sum_cast_xVec, sum_cast_unit4, sy]
    | dstXHi j =>
      simp [sysC9, sysA9, sysB9, sum_cast_xVec, sum_cast_unit4, sy]
    | dstMLo j =>
      simp [sysC9, sysA9, sysB9, sum_cast_mVec, sum_cast_unit4, sy]
    | dstMSum =>
      simp [sysC9, sysA9, sysB9, sum_cast_mVec, sy]
    | bellman j a =>
      simp only [sysC9, sysA9, sysB9, Rat.cast_zero, sum_cast_xVec, sum_cast_unit4,
        Rat.cast_neg, neg_mul, Finset.sum_neg_distrib, dot, liftVec, sx, sy]
      constructor <;> intro h <;> linarith
    | flow w =>
      dsimp only
      rw [tests_sum_eq w.1 sx.m sy.m]
      simp only [sysC9, sysA9, sysB9, Rat.cast_zero, sum_cast_mVec, Rat.cast_sub, sx, sy]
      have h1 : (∑ l : Fin 4, ((w.1 (.out l false) : K) - (w.1 (.out l true) : K)) *
          (unpackState x).m l) =
          -(∑ l : Fin 4, ((w.1 (.out l true) : K) - (w.1 (.out l false) : K)) *
          (unpackState x).m l) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      have h2 : (∑ l : Fin 4, ((w.1 (.into l false) : K) - (w.1 (.into l true) : K)) *
          (unpackState y).m l) =
          -(∑ l : Fin 4, ((w.1 (.into l true) : K) - (w.1 (.into l false) : K)) *
          (unpackState y).m l) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [h1, h2]
      constructor <;> intro h <;> linarith
    | clockLe =>
      simp only [sysC9, sysA9, sysB9, Rat.cast_one, sum_cast_tVec, Rat.cast_neg, neg_mul,
        one_mul, sx, sy]
      constructor <;> intro h <;> linarith
    | clockGe =>
      simp only [sysC9, sysA9, sysB9, Rat.cast_neg, Rat.cast_one, sum_cast_tVec, one_mul,
        neg_mul, sx, sy]
      constructor <;> intro h <;> linarith
    | srcTLo =>
      simp [sysC9, sysA9, sysB9, sum_cast_tVec, sx]
    | srcTHi =>
      simp [sysC9, sysA9, sysB9, sum_cast_tVec, sx]
    | srcGuardX j =>
      simp only [sysC9, sysA9, sysB9, sum_cast_vec_add, sum_cast_xVec, sum_cast_tVec,
        sum_cast_unit4, Rat.cast_one, one_mul, Pi.zero_apply, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero, sx]
      constructor <;> intro h <;> linarith
    | srcGuardM j =>
      simp only [sysC9, sysA9, sysB9, sum_cast_vec_add, sum_cast_mVec, sum_cast_tVec,
        sum_cast_unit4, Rat.cast_one, one_mul, Pi.zero_apply, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero, add_zero, sx]
      constructor <;> intro h <;> linarith
    | srcGuardAccept =>
      simp only [sysC9, sysA9, sysB9, sum_cast_vec_add, sum_cast_xVec, sum_cast_mVec,
        sum_cast_tVec, sum_cast_neg_unit4, Rat.cast_neg, Rat.cast_natCast, Rat.cast_one,
        neg_mul, one_mul, Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero,
        add_zero, dot, liftVec, sx]
      have hcomm : (∑ j : Fin 4, (v j : K) * (unpackState x).m j) =
          ∑ j : Fin 4, (unpackState x).m j * (v j : K) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm]
      constructor <;> intro h <;> linarith
    | dstTLo =>
      simp [sysC9, sysA9, sysB9, sum_cast_tVec, sy]
    | dstTHi =>
      simp [sysC9, sysA9, sysB9, sum_cast_tVec, sy]
    | dstGuardX j =>
      simp only [sysC9, sysA9, sysB9, sum_cast_vec_add, sum_cast_xVec, sum_cast_tVec,
        sum_cast_unit4, Rat.cast_one, one_mul, Pi.zero_apply, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add, sy]
      constructor <;> intro h <;> linarith
    | dstGuardM j =>
      simp only [sysC9, sysA9, sysB9, sum_cast_vec_add, sum_cast_mVec, sum_cast_tVec,
        sum_cast_unit4, Rat.cast_one, one_mul, Pi.zero_apply, Rat.cast_zero, zero_mul,
        Finset.sum_const_zero, zero_add, sy]
      constructor <;> intro h <;> linarith
    | dstGuardAccept =>
      simp only [sysC9, sysA9, sysB9, sum_cast_vec_add, sum_cast_xVec, sum_cast_mVec,
        sum_cast_tVec, sum_cast_neg_unit4, Rat.cast_neg, Rat.cast_natCast, Rat.cast_one,
        neg_mul, one_mul, Pi.zero_apply, Rat.cast_zero, zero_mul, Finset.sum_const_zero,
        zero_add, dot, liftVec, sy]
      have hcomm : (∑ j : Fin 4, (v j : K) * (unpackState y).m j) =
          ∑ j : Fin 4, (unpackState y).m j * (v j : K) :=
        Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hcomm]
      constructor <;> intro h <;> linarith
  constructor
  · intro h
    have h' := fun r => (lhs_eval r).mp (h r)
    refine ⟨⟨⟨fun j => ⟨h' (.srcXLo j), h' (.srcXHi j)⟩,
        ⟨fun j => h' (.srcMLo j), h' (.srcMSum)⟩⟩,
      ⟨fun j => ⟨h' (.dstXLo j), h' (.dstXHi j)⟩,
        ⟨fun j => h' (.dstMLo j), h' (.dstMSum)⟩⟩,
      fun j a => h' (.bellman j a),
      fun w hw => h' (.flow ⟨w, hw⟩)⟩,
      le_antisymm (h' .clockGe) (h' .clockLe),
      ⟨h' .srcTLo, h' .srcTHi, fun j => h' (.srcGuardX j),
        fun j => h' (.srcGuardM j), h' .srcGuardAccept⟩,
      ⟨h' .dstTLo, h' .dstTHi, fun j => h' (.dstGuardX j),
        fun j => h' (.dstGuardM j), h' .dstGuardAccept⟩⟩
  · rintro ⟨⟨⟨hsx, hsm⟩, ⟨hdx, hdm⟩, hbell, hflow⟩, hclk, hg1, hg2⟩ r
    refine (lhs_eval r).mpr ?_
    cases r with
    | srcXLo j => exact (hsx j).1
    | srcXHi j => exact (hsx j).2
    | srcMLo j => exact hsm.1 j
    | srcMSum => exact hsm.2
    | dstXLo j => exact (hdx j).1
    | dstXHi j => exact (hdx j).2
    | dstMLo j => exact hdm.1 j
    | dstMSum => exact hdm.2
    | bellman j a => exact hbell j a
    | flow w => exact hflow w.1 w.2
    | clockLe => exact hclk.ge
    | clockGe => exact hclk.le
    | srcTLo => exact hg1.1
    | srcTHi => exact hg1.2.1
    | srcGuardX j => exact hg1.2.2.1 j
    | srcGuardM j => exact hg1.2.2.2.1 j
    | srcGuardAccept => exact hg1.2.2.2.2
    | dstTLo => exact hg2.1
    | dstTHi => exact hg2.2.1
    | dstGuardX j => exact hg2.2.2.1 j
    | dstGuardM j => exact hg2.2.2.2.1 j
    | dstGuardAccept => exact hg2.2.2.2.2

/-- Fixed row count for the 9-variable runtime system, depending only on `A` and `T`. -/
noncomputable def rowCount9 (A : Model ℚ 4) (T : Finset (Row A → ℚ)) : ℕ :=
  Fintype.card (RowIdx9 A T)

/-- Fixed enumeration of `RowIdx9 A T`, independent of `v`, `μ`, `i`, and `H`. -/
noncomputable def rowEquiv9 (A : Model ℚ 4) (T : Finset (Row A → ℚ)) :
    RowIdx9 A T ≃ Fin (rowCount9 A T) :=
  Fintype.equivFin (RowIdx9 A T)

/-- Compiled 9-variable integer matrix system for runtime. -/
noncomputable def compileTime (A : Model ℚ 4) (T : Finset (Row A → ℚ))
    (v μ : V ℚ 4) (i : Fin 4) (H : ℕ) : Rows 9 (rowCount9 A T) :=
  let e := rowEquiv9 A T
  clearRatRows
    (fun r => sysA9 A T v i (e.symm r))
    (fun r => sysB9 A T v i (e.symm r))
    (fun r => sysC9 A T v μ H (e.symm r))

/-- Compiled 10-variable integer matrix system for depth. -/
noncomputable def compileDepth (A : Model ℚ 4) (T : Finset (Row A → ℚ))
    (v μ : V ℚ 4) (i : Fin 4) (H : ℕ) : Rows 10 (rowCount9 A T + 4) :=
  let e := rowEquiv9 A T
  compileConeRows
    (fun r => sysA9 A T v i (e.symm r))
    (fun r => sysB9 A T v i (e.symm r))
    (fun r => sysC9 A T v μ H (e.symm r))

theorem compileTime_over_iff (A : Model ℚ 4) (T : Finset (Row A → ℚ))
    (v μ : V ℚ 4) (i : Fin 4) (H : ℕ)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y : Fin 9 → K) :
    Separations.Over K (compileTime A T v μ i H) x y ↔
      PrescribedPath.System A T v μ i H K (unpackState x) (unpackState y) := by
  unfold compileTime
  rw [clearRatRows_over_iff, ← sys9_iff A T v μ i H K x y]
  let e := rowEquiv9 A T
  constructor
  · intro h r
    simpa only [e, Equiv.symm_apply_apply] using h (e r)
  · intro h r
    exact h (e.symm r)

theorem compileTime_path_iff (A : Model ℚ 4) (T : Finset (Row A → ℚ))
    (v μ : V ℚ 4) (i : Fin 4) (H : ℕ)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (l : ℕ) :
    (∃ x, PathFrom (Separations.Over K (compileTime A T v μ i H)) x l) ↔
      (∃ s, PathFrom (PrescribedPath.System A T v μ i H K) s l) := by
  constructor
  · rintro ⟨_, u, _, hu⟩
    refine ⟨unpackState (u 0), fun t => unpackState (u t), rfl, fun t ht => ?_⟩
    exact (compileTime_over_iff A T v μ i H K (u t) (u (t + 1))).mp (hu t ht)
  · rintro ⟨_, u, _, hu⟩
    refine ⟨packState (u 0), fun t => packState (u t), rfl, fun t ht => ?_⟩
    rw [compileTime_over_iff, unpack_pack, unpack_pack]
    exact hu t ht

theorem compileTime_bounded (A : Model ℚ 4) (T : Finset (Row A → ℚ))
    (v μ : V ℚ 4) (i : Fin 4) {H : ℕ} (hH : 1 ≤ H)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
    Isolation.Bounded K (compileTime A T v μ i H) := by
  refine ⟨(H : K), Nat.cast_nonneg H, fun x y hxy => ?_⟩
  change Separations.Over K (compileTime A T v μ i H) x y at hxy
  rw [compileTime_over_iff] at hxy
  obtain ⟨⟨⟨hsx, hsm⟩, ⟨hdx, hdm⟩, _, _⟩, _, hg1, hg2⟩ := hxy
  have h1H : (1 : K) ≤ (H : K) := by exact_mod_cast hH
  have bound_state (s : PrescribedPath.State K 4)
      (hc : Cube s.x) (hm : Mass s.m) (hg : PrescribedPath.guard (liftVec K v) (liftVec K μ) i H s)
      (k : Fin 9) : |packState s k| ≤ (H : K) := by
    fin_cases k
    · exact (abs_of_nonneg (hc 0).1).symm ▸ (hc 0).2.trans h1H
    · exact (abs_of_nonneg (hc 1).1).symm ▸ (hc 1).2.trans h1H
    · exact (abs_of_nonneg (hc 2).1).symm ▸ (hc 2).2.trans h1H
    · exact (abs_of_nonneg (hc 3).1).symm ▸ (hc 3).2.trans h1H
    · exact (abs_of_nonneg (hm.1 0)).symm ▸ (hm.le 0).trans h1H
    · exact (abs_of_nonneg (hm.1 1)).symm ▸ (hm.le 1).trans h1H
    · exact (abs_of_nonneg (hm.1 2)).symm ▸ (hm.le 2).trans h1H
    · exact (abs_of_nonneg (hm.1 3)).symm ▸ (hm.le 3).trans h1H
    · exact (abs_of_nonneg hg.1).symm ▸ hg.2.1
  intro k
  have bx := bound_state (unpackState x) hsx hsm hg1 k
  have by' := bound_state (unpackState y) hdx hdm hg2 k
  rw [pack_unpack] at bx by'
  exact ⟨bx, by'⟩

theorem compileTime_rank1 (A : Model ℚ 4) (T : Finset (Row A → ℚ))
    (v μ : V ℚ 4) (i : Fin 4) (H : ℕ) :
    IntegerHull.Depth (Separations.Over ℚ (compileTime A T v μ i H)) 1 ∧
    IntegerHull.RealDepth (compileTime A T v μ i H) 1 := by
  have makeRank (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] :
      ∃ a b, Chain.Rank (K := K) (Separations.Over K (compileTime A T v μ i H)) 1 a b := by
    let a0 : (Fin 9 → K) →ₗ[K] K := Chain.row (fun k => if k = tIdx then (-1 : K) else 0)
    refine ⟨fun _ => a0, fun _ => (H : K), fun x y hxy => ?_⟩
    rw [compileTime_over_iff] at hxy
    obtain ⟨_, hclk, hg1, _⟩ := hxy
    have ha (z : Fin 9 → K) : a0 z = -(z tIdx) := by
      simp [a0, Chain.row_apply]
    refine ⟨0, Nat.zero_lt_one, ?_, fun j hj => absurd hj (Nat.not_lt_zero _), fun j hj => ?_⟩
    · rw [ha]
      have htime : x tIdx ≤ (H : K) := hg1.2.1
      dsimp only
      linarith only [htime]
    · have hj0 : j = 0 := Nat.le_zero.mp hj
      subst j
      rw [ha, ha]
      change 1 ≤ -((unpackState x).time) - -((unpackState y).time)
      linarith only [hclk]
  exact ⟨makeRank ℚ, makeRank ℝ⟩

end NineVariableSystem

section MainTheorem

/-- **Theorem 45 (Complete 9-Variable Runtime & 10-Variable Depth Thresholds)**.

For any finite one-tape machine `(blank, p, out)`, there exist fixed inequality counts
`r_time` and `r_depth` (depending only on the machine, independent of the initial tape `t`
and the binary threshold `k ≥ 1`) and a compiler sending `(t, k)` to integer matrix loops
`P_time : Rows 9 r_time` and `P_depth : Rows 10 r_depth` such that:
1. `P_time` is bounded over `ℚ` and `ℝ`, has a 1-component ranking over `ℚ` and `ℝ`,
   has maximum runtime promised in `{k, k + 1}` over both `ℚ` and `ℝ`, and satisfies
   `Iteration.emitted blank p out t (k + 1) ↔ maxRuntime_ℚ P_time ≤ k ↔ maxRuntime_ℝ P_time ≤ k`.
2. `P_depth` has exact depth promised in `{k, k + 1}` across `ℚ`, `ℝ`, and `ℤ`, and
   satisfies `Iteration.emitted blank p out t (k + 1) ↔ Depth (Over ℚ P_depth) k ↔ RealDepth P_depth k ↔ IntegerRank P_depth.Step (k - 1)`. -/
theorem theorem45_complete {α σ : Type} [Fintype α] [Fintype σ] [Nonempty σ]
    (blank : α) (p : Program α σ) (out : σ → Prop) :
    ∃ (r_time r_depth : ℕ) (compile : Tape α σ → ℕ → Rows 9 r_time × Rows 10 r_depth),
      ∀ (t : Tape α σ) (k : ℕ), 1 ≤ k →
        let P_time := (compile t k).1
        let P_depth := (compile t k).2
        -- 1. Nine-variable bounded runtime with 1-component ranking and {k, k + 1} promise over ℚ and ℝ
        Isolation.Bounded ℚ P_time ∧
        Isolation.Bounded ℝ P_time ∧
        IntegerHull.Depth (Separations.Over ℚ P_time) 1 ∧
        IntegerHull.RealDepth P_time 1 ∧
        (maxRuntime_ℚ P_time = k ∨ maxRuntime_ℚ P_time = k + 1) ∧
        (maxRuntime_ℝ P_time = k ∨ maxRuntime_ℝ P_time = k + 1) ∧
        (Iteration.emitted blank p out t (k + 1) ↔ maxRuntime_ℚ P_time ≤ k) ∧
        (Iteration.emitted blank p out t (k + 1) ↔ maxRuntime_ℝ P_time ≤ k) ∧
        -- 2. Ten-variable exact depth promise {k, k + 1} across ℚ, ℝ, and ℤ
        (Iteration.emitted blank p out t (k + 1) ↔
          IntegerHull.Depth (Separations.Over ℚ P_depth) k) ∧
        (Iteration.emitted blank p out t (k + 1) ↔
          IntegerHull.RealDepth P_depth k) ∧
        (Iteration.emitted blank p out t (k + 1) ↔
          IntegerHull.IntegerRank P_depth.Step (k - 1)) ∧
        (Iteration.emitted blank p out t (k + 1) →
          (IntegerHull.Depth (Separations.Over ℚ P_depth) k ∧
            ¬ IntegerHull.Depth (Separations.Over ℚ P_depth) (k - 1)) ∧
          (IntegerHull.RealDepth P_depth k ∧
            ¬ IntegerHull.RealDepth P_depth (k - 1)) ∧
          (IntegerHull.IntegerRank P_depth.Step (k - 1) ∧
            (2 ≤ k → ¬ IntegerHull.IntegerRank P_depth.Step (k - 2)) ∧
            (∃ x y, P_depth.Step x y))) ∧
        (¬ Iteration.emitted blank p out t (k + 1) →
          (IntegerHull.Depth (Separations.Over ℚ P_depth) (k + 1) ∧
            ¬ IntegerHull.Depth (Separations.Over ℚ P_depth) k) ∧
          (IntegerHull.RealDepth P_depth (k + 1) ∧
            ¬ IntegerHull.RealDepth P_depth k) ∧
          (IntegerHull.IntegerRank P_depth.Step k ∧
            ¬ IntegerHull.IntegerRank P_depth.Step (k - 1))) := by
  obtain ⟨N, a, L, T, U, v, _, _, hprops⟩ :=
    StackConsequences.finite_machine blank p out
  let r_time := rowCount9 N T
  let r_depth := r_time + 4
  let compile : Tape α σ → ℕ → Rows 9 r_time × Rows 10 r_depth :=
    fun t k => (compileTime N T (v t) a 2 (k + 1), compileDepth N T (v t) a 2 (k + 1))
  refine ⟨r_time, r_depth, compile, fun t k hk => ?_⟩
  have hH : 2 ≤ k + 1 := by omega
  obtain ⟨_, hdur, _, _, _⟩ := (hprops t).2
  obtain ⟨hdur_q, hdur_r⟩ := hdur (k + 1) hH
  have hchar_sys (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
      (hd : StackConsequences.Duration N a T (v t) (Iteration.emitted blank p out t) (k + 1) K) :
      ∀ l, (∃ z, PathFrom (PrescribedPath.System N T (v t) a 2 (k + 1) K) z l) ↔
        l ≤ k + 1 ∧ (Iteration.emitted blank p out t (k + 1) → l ≤ k) := by
    intro l
    rw [hd l]
    exact and_congr_right fun _ =>
      ⟨fun h hp => Nat.lt_succ_iff.mp (h hp), fun h hp => Nat.lt_succ_of_le (h hp)⟩
  have hchar_q : ∀ l, (∃ x, PathFrom (Separations.Over ℚ (compileTime N T (v t) a 2 (k + 1))) x l) ↔
      l ≤ k + 1 ∧ (Iteration.emitted blank p out t (k + 1) → l ≤ k) := by
    intro l
    rw [compileTime_path_iff]
    exact hchar_sys ℚ hdur_q l
  have hchar_r : ∀ l, (∃ x, PathFrom (Separations.Over ℝ (compileTime N T (v t) a 2 (k + 1))) x l) ↔
      l ≤ k + 1 ∧ (Iteration.emitted blank p out t (k + 1) → l ≤ k) := by
    intro l
    rw [compileTime_path_iff]
    exact hchar_sys ℝ hdur_r l
  have hbase_q : ∃ x, PathFrom (Separations.Over ℚ (compileTime N T (v t) a 2 (k + 1))) x k :=
    (hchar_q k).mpr ⟨by omega, fun _ => le_rfl⟩
  have hbase_r : ∃ x, PathFrom (Separations.Over ℝ (compileTime N T (v t) a 2 (k + 1))) x k :=
    (hchar_r k).mpr ⟨by omega, fun _ => le_rfl⟩
  have hrt_q := maxRuntime_promise hbase_q hchar_q
  have hrt_r := maxRuntime_promise hbase_r hchar_r
  have hbnd_q := compileTime_bounded N T (v t) a 2 (show 1 ≤ k + 1 by omega) ℚ
  have hbnd_r := compileTime_bounded N T (v t) a 2 (show 1 ≤ k + 1 by omega) ℝ
  have hrank1 := compileTime_rank1 N T (v t) a 2 (k + 1)
  let e := rowEquiv9 N T
  let A' := fun r => sysA9 N T (v t) 2 (e.symm r)
  let B' := fun r => sysB9 N T (v t) 2 (e.symm r)
  let c' := fun r => sysC9 N T (v t) a (k + 1) (e.symm r)
  have hchar_edge : ∀ l, (∃ x, PathFrom (Chain.Edge (Transfer.ratRows A') (Transfer.ratRows B') c') x l) ↔
      l ≤ k + 1 ∧ (Iteration.emitted blank p out t (k + 1) → l ≤ k) := by
    intro l
    rw [← clearRatRows_over_rat A' B' c']
    exact hchar_q l
  have hbase_edge : ∃ x, PathFrom (Chain.Edge (Transfer.ratRows A') (Transfer.ratRows B') c') x k :=
    (hchar_edge k).mpr ⟨by omega, fun _ => le_rfl⟩
  have hdepth := compileConeRows_promise A' B' c' hk hbase_edge hchar_edge
  exact ⟨hbnd_q, hbnd_r, hrank1.1, hrank1.2,
    hrt_q.1, hrt_r.1, hrt_q.2.2.2, hrt_r.2.2.2,
    hdepth.1, hdepth.2.1, hdepth.2.2.1, hdepth.2.2.2.1, hdepth.2.2.2.2⟩

end MainTheorem

end SLC.Theorem45
