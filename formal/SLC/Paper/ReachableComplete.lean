import SLC.Paper.FieldBoundsData
import SLC.Paper.PolySearch
import SLC.Paper.IntegerSearch
import SLC.Routes.OutputComplete
import SLC.Paper.GatedRows
import SLC.Paper.SignalTuple
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Unified Proposition 63 and raw-code Theorem 56 completeness

Part 1 (`SLC.Reachable`) unifies Proposition 63 across integer, rational, and
real domains on raw encoded instances `ReachableBounds.Instance` under the
common real local-boundedness promise.

Part 2 (`SLC.ReachableComplete`) constructs an explicit primitive recursive
compiler from the fixed 14-variable `OutputRows.Template` and scalar
`OutputMachine.Fraction` to `ReachableBounds.Instance`, establishing exact
`Sigma0_2`-completeness and `Pi0_1`-completeness across all three domains,
even restricted to terminating instances.
-/

namespace SLC.Reachable

open Chain Transfer Reachable Coding
open ReachableBounds (Instance Candidate)

/-- Embed an integer state vector into real coordinates. -/
def liftR {n : ℕ} (x : Vec n) : State n ℝ := fun j => (x j : ℝ)

/-- A coordinate-wise bounded set in `ℝ^n` contains only finitely many
integer vectors. -/
theorem box_int_finite {n : ℕ} {T : Set (State n ℝ)} (h : Box T) :
    {x : Vec n | liftR x ∈ T}.Finite := by
  classical
  choose B hB using h
  choose M hM using fun i => exists_nat_gt (B i)
  let box : Finset (Vec n) :=
    Fintype.piFinset fun i => Finset.Icc (-(M i : ℤ)) (M i : ℤ)
  refine box.finite_toSet.subset fun x hx => ?_
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have hb : |(x i : ℝ)| ≤ B i := hB i (liftR x) hx
  have hlt : |(x i : ℝ)| < (M i : ℝ) := hb.trans_lt (hM i)
  have hle : (-(M i : ℝ) ≤ (x i : ℝ)) ∧ ((x i : ℝ) ≤ (M i : ℝ)) :=
    abs_le.mp hlt.le
  rw [Finset.mem_Icc]
  exact ⟨by exact_mod_cast hle.1, by exact_mod_cast hle.2⟩

private theorem pick_zero (k : ℕ) : Coding.pick 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold Coding.pick at ih ⊢
    rw [Function.iterate_succ_apply]
    exact ih

private theorem dot_zero {n : ℕ} (y : Vec n) : Coding.dot 0 y = 0 := by
  simp [Coding.dot, Coding.entry, Coding.signed, pick_zero]

theorem initial_step_iff (z : Instance) (x y : Vec z.1.1) :
    (Coding.system (ReachableBounds.initial z)).Step x y ↔
    (Coding.system (ReachableBounds.initial z)).Step x 0 := by
  apply forall_congr'
  intro i
  change Coding.vec z.2.1 z.2.2.2 i ≤
      Coding.dot (Coding.pick z.2.2.1 i.val) x + Coding.dot (Coding.pick 0 i.val) y ↔
    Coding.vec z.2.1 z.2.2.2 i ≤
      Coding.dot (Coding.pick z.2.2.1 i.val) x + Coding.dot (Coding.pick 0 i.val) 0
  rw [pick_zero, dot_zero, dot_zero]

theorem edge_eq_integral_reach (z : Instance) :
    ReachableBounds.Edge z =
      Integral.reach (Coding.system z.1) (Coding.system (ReachableBounds.initial z)) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨j, s, init, steps, rfl, rfl⟩
    refine ⟨⟨j, (layer_iff _ _ _ _).mpr ⟨s, ?_, fun i hi => steps i (by omega), rfl⟩⟩,
      steps j (by omega)⟩
    exact (initial_step_iff z (s 0) (s 0)).mpr init
  · rintro ⟨⟨t, hx⟩, edge⟩
    obtain ⟨u, init, run, rfl⟩ := (layer_iff _ _ _ _).mp hx
    let s : ℕ → Vec z.1.1 := fun i => if i ≤ t then u i else y
    refine ⟨t, s, ?_, ?_, by simp [s], by simp [s]⟩
    · have init' : (Coding.system (ReachableBounds.initial z)).Step (u 0) (u 0) := init
      exact (initial_step_iff z (s 0) (u 0)).mp (by simpa [s] using init')
    · intro i hi
      by_cases lt : i < t
      · simp only [s, if_pos lt.le, if_pos (Nat.succ_le_of_lt lt)]
        exact run i lt
      · have eq : i = t := by omega
        subst i
        simpa [s] using edge

theorem start_liftR_iff (z : Instance) (x : Vec z.1.1) :
    x ∈ Integral.start (Coding.system (ReachableBounds.initial z)) ↔
    liftR x ∈ (FieldBounds.data z).real.start := by
  change (Coding.system (ReachableBounds.initial z)).Step x x ↔
    liftR x ∈ (FieldBounds.data z).real.start
  rw [initial_step_iff]
  change (∀ i : Fin z.2.1, Coding.vec z.2.1 z.2.2.2 i ≤
      Coding.dot (Coding.pick z.2.2.1 i.val) x + Coding.dot (Coding.pick 0 i.val) 0) ↔
    ∀ i : Fin z.2.1, ((FieldBounds.data z).h i : ℝ) ≤
      row (Transfer.up ((FieldBounds.data z).G i)) (liftR x)
  rw [forall_congr']
  intro i
  rw [pick_zero, dot_zero, add_zero]
  have hrow : row (Transfer.up ((FieldBounds.data z).G i)) (liftR x) =
      (Coding.dot (Coding.pick z.2.2.1 i.val) x : ℝ) := by
    simp only [FieldBounds.data, row_apply, Transfer.up, liftR, Coding.dot, Coding.vec,
      Rat.cast_intCast, Int.cast_sum, Int.cast_mul]
  have hrhs : ((FieldBounds.data z).h i : ℝ) = (Coding.vec z.2.1 z.2.2.2 i : ℝ) := by
    simp only [FieldBounds.data, Coding.vec, Rat.cast_intCast]
  rw [hrow, hrhs, Int.cast_le]

theorem step_liftR_iff (z : Instance) (x y : Vec z.1.1) :
    (Coding.system z.1).Step x y ↔
    (FieldBounds.data z).real.step (liftR x) (liftR y) := by
  change (∀ i : Fin z.1.2.1, Coding.vec z.1.2.1 z.1.2.2.2.2 i ≤
      Coding.dot (Coding.pick z.1.2.2.1 i.val) x +
      Coding.dot (Coding.pick z.1.2.2.2.1 i.val) y) ↔
    ∀ i : Fin z.1.2.1, ((FieldBounds.data z).c i : ℝ) ≤
      row (Transfer.up ((FieldBounds.data z).A i)) (liftR x) +
      row (Transfer.up ((FieldBounds.data z).B i)) (liftR y)
  apply forall_congr'
  intro i
  have hA : row (Transfer.up ((FieldBounds.data z).A i)) (liftR x) =
      (Coding.dot (Coding.pick z.1.2.2.1 i.val) x : ℝ) := by
    simp only [FieldBounds.data, row_apply, Transfer.up, liftR, Coding.dot, Coding.vec,
      Rat.cast_intCast, Int.cast_sum, Int.cast_mul]
  have hB : row (Transfer.up ((FieldBounds.data z).B i)) (liftR y) =
      (Coding.dot (Coding.pick z.1.2.2.2.1 i.val) y : ℝ) := by
    simp only [FieldBounds.data, row_apply, Transfer.up, liftR, Coding.dot, Coding.vec,
      Rat.cast_intCast, Int.cast_sum, Int.cast_mul]
  have hc : ((FieldBounds.data z).c i : ℝ) = (Coding.vec z.1.2.1 z.1.2.2.2.2 i : ℝ) := by
    simp only [FieldBounds.data, Coding.vec, Rat.cast_intCast]
  rw [hA, hB, hc, ← Int.cast_add, Int.cast_le]

/-- Under real local boundedness, both the decoded integer initial set and every
integer successor set are automatically finite. -/
theorem integer_local_of_real_local (z : Instance)
    (h : (FieldBounds.data z).real.LocalBounds) :
    (Integral.start (Coding.system (ReachableBounds.initial z))).Finite ∧
    ∀ x, {y | (Coding.system z.1).Step x y}.Finite := by
  constructor
  · have fin := box_int_finite h.1
    refine fin.subset fun x hx => ?_
    exact (start_liftR_iff z x).mp hx
  · intro x
    have singleton_box : Box ({liftR x} : Set (State z.1.1 ℝ)) := fun i =>
      ⟨|liftR x i|, fun w hw => by rw [Set.mem_singleton_iff.mp hw]⟩
    have fin := box_int_finite (h.2 _ singleton_box)
    refine fin.subset fun y hy => ?_
    exact ⟨liftR x, Set.mem_singleton _, (step_liftR_iff z x y).mp hy⟩

theorem ranked_iff_atDepth0 (z : Instance)
    (h : (FieldBounds.data z).real.LocalBounds) :
    Ranked (FieldBounds.data z).reach ↔ FieldBounds.AtDepth z 0 := by
  have prop := (FieldBounds.data z).proposition63_fields h
  constructor
  · intro r
    obtain ⟨a, b, hq, _⟩ := prop.1.mp r
    exact ⟨fun _ => a, fun _ => b, hq⟩
  · rintro ⟨a, b, hr⟩
    exact ⟨1, le_rfl, _, _, hr⟩

theorem ranked_real_iff_atDepth0 (z : Instance)
    (h : (FieldBounds.data z).real.LocalBounds) :
    Ranked (FieldBounds.data z).real.reach ↔ FieldBounds.AtDepth z 0 := by
  have prop := (FieldBounds.data z).proposition63_fields h
  exact (prop.2.1.trans prop.1.symm).trans (ranked_iff_atDepth0 z h)

/-- Proposition 63 over `ℚ` and `ℝ` on raw encoded inputs under real local
boundedness: arbitrary-depth rational or real-coefficient rankings collapse to
depth 1 with common rational coefficients, and coincide with Boolean search. -/
theorem proposition63_encoded_fields (z : Instance)
    (h : (FieldBounds.data z).real.LocalBounds) :
    ((∃ k, FieldBounds.AtDepth z k) ↔ FieldBounds.AtDepth z 0) ∧
    ((∃ k, FieldBounds.AtDepthReal z k) ↔ FieldBounds.AtDepth z 0) ∧
    (FieldBounds.AtDepth z 0 ↔ ∃ u : ℕ, (FieldBounds.data z).search u = true) := by
  refine ⟨⟨?_, fun h0 => ⟨0, h0⟩⟩, ⟨?_, fun h0 => ⟨0, (FieldBounds.depth_fields z 0).mp h0⟩⟩, ?_⟩
  · rintro ⟨k, a, b, hk⟩
    exact (ranked_iff_atDepth0 z h).mp ⟨k + 1, Nat.succ_pos k, _, _, hk⟩
  · rintro ⟨k, hk⟩
    obtain ⟨a, b, hq⟩ := (FieldBounds.depth_fields z k).mpr hk
    exact (ranked_iff_atDepth0 z h).mp ⟨k + 1, Nat.succ_pos k, _, _, hq⟩
  · exact (ranked_iff_atDepth0 z h).symm.trans ((FieldBounds.data z).search_iff ((FieldBounds.data z).local_down h))

/-- Proposition 63 over `ℤ` on raw encoded inputs under the integer finiteness
promise: finite-depth multiphase rankings collapse to depth 1 and coincide with
the integer Boolean search. -/
theorem proposition63_encoded_integer (z : Instance)
    (init : (Integral.start (Coding.system (ReachableBounds.initial z))).Finite)
    (next : ∀ x, {y | (Coding.system z.1).Step x y}.Finite) :
    (Ranking.HasDepth (ReachableBounds.Edge z) ↔ ReachableBounds.AtDepth z 0) ∧
    (Ranking.HasDepth (ReachableBounds.Edge z) ↔
      ∃ u : ℕ, Integral.search (Coding.system z.1) (Coding.system (ReachableBounds.initial z)) u = true) := by
  have eq : Integral.reach (Coding.system z.1) (Coding.system (ReachableBounds.initial z)) =
      ReachableBounds.Edge z := (edge_eq_integral_reach z).symm
  have eq' : edges (Coding.system z.1).Step
      (Integral.start (Coding.system (ReachableBounds.initial z))) =
      ReachableBounds.Edge z := eq
  have p63 := proposition63_integer (Coding.system z.1).Step
    (Integral.start (Coding.system (ReachableBounds.initial z))) init next
  have s_iff := Integral.search_iff (Coding.system z.1)
    (Coding.system (ReachableBounds.initial z)) init next
  rw [eq'] at p63
  rw [eq] at s_iff
  constructor
  · refine p63.2.trans ⟨?_, ?_⟩
    · rintro ⟨f, hf⟩
      exact ⟨fun _ => f, hf⟩
    · rintro ⟨f, hf⟩
      refine ⟨f 0, fun x y e => ?_⟩
      simpa only [Fin.eq_zero] using hf x y e
  · exact s_iff

/-- Unified Proposition 63 across all three domains (`ℤ`, `ℚ`, `ℝ`) on the same
raw encoded input `z : ReachableBounds.Instance` under the single common promise
`(FieldBounds.data z).real.LocalBounds`. -/
theorem proposition63_all_domains (z : Instance)
    (h : (FieldBounds.data z).real.LocalBounds) :
    ((Ranking.HasDepth (ReachableBounds.Edge z) ↔ ReachableBounds.AtDepth z 0) ∧
     (Ranking.HasDepth (ReachableBounds.Edge z) ↔
       ∃ u : ℕ, Integral.search (Coding.system z.1) (Coding.system (ReachableBounds.initial z)) u = true)) ∧
    (((∃ k, FieldBounds.AtDepth z k) ↔ FieldBounds.AtDepth z 0) ∧
     ((∃ k, FieldBounds.AtDepthReal z k) ↔ FieldBounds.AtDepth z 0) ∧
     (FieldBounds.AtDepth z 0 ↔ ∃ u : ℕ, (FieldBounds.data z).search u = true)) := by
  obtain ⟨init, next⟩ := integer_local_of_real_local z h
  exact ⟨proposition63_encoded_integer z init next, proposition63_encoded_fields z h⟩

end SLC.Reachable


namespace SLC.ReachableComplete

open Chain Reachable Coding OutputRows OutputMachine OutputRank
open SingleStart GatedRows StackConsequences Bellman SignalBridge
open ReachableBounds (Instance Candidate Query)

/-! ## Coordinate identification and terminating promise -/

noncomputable def uncoord (u : Fin 14 → ℝ) : Point 4 :=
  (⟨u 0, u 1, u 2, u 3, u 4,
    (![u 5, u 6, u 7, u 8], ![u 9, u 10, u 11, u 12])⟩, u 13)

theorem coord_uncoord (u : Fin 14 → ℝ) : coord (uncoord u) = u := by
  funext i
  fin_cases i <;> rfl

theorem uncoord_coord (x : Point 4) : uncoord (coord x) = x := by
  rcases x with ⟨⟨h, s, p, q, c, ⟨y1, y2⟩⟩, b⟩
  apply Prod.ext
  · dsimp only [uncoord, coord]
    congr 1
    apply Prod.ext <;> (funext i; fin_cases i <;> rfl)
  · rfl

def liftInt (u : Vec 14) : Fin 14 → ℝ := fun i => (u i : ℝ)

def TerminatesZ (z : Instance) : Prop :=
  ∀ w : ℕ → Vec z.1.1,
    (Coding.system (ReachableBounds.initial z)).Step (w 0) 0 →
    ¬ ∀ t, (Coding.system z.1).Step (w t) (w (t + 1))

def TerminatesQ (z : Instance) : Prop :=
  ∀ w : ℕ → Reachable.State z.1.1 ℚ,
    w 0 ∈ (FieldBounds.data z).start →
    ¬ ∀ t, (FieldBounds.data z).step (w t) (w (t + 1))

def TerminatesR (z : Instance) : Prop :=
  ∀ w : ℕ → Reachable.State z.1.1 ℝ,
    w 0 ∈ (FieldBounds.data z).real.start →
    ¬ ∀ t, (FieldBounds.data z).real.step (w t) (w (t + 1))

def TerminatesRaw (z : Instance) : Prop :=
  TerminatesZ z ∧ TerminatesQ z ∧ TerminatesR z

theorem terminatesRaw_of_terminatesR {z : Instance} (h : TerminatesR z) : TerminatesRaw z := by
  refine ⟨?_, ?_, h⟩
  · intro w hw run
    exact h (fun t => Reachable.liftR (w t))
      ((Reachable.start_liftR_iff z (w 0)).mp ((Reachable.initial_step_iff z (w 0) (w 0)).mpr hw))
      (fun t => (Reachable.step_liftR_iff z (w t) (w (t + 1))).mp (run t))
  · intro w hw run
    exact h (fun t => Transfer.up (w t)) ((FieldBounds.data z).start_up hw)
      (fun t => (FieldBounds.data z).step_up (run t))

/-! ## Explicit 14-variable rational inequalities and denominator clearing -/

structure Ineq where
  a : Fin 14 → ℚ
  b : Fin 14 → ℚ
  c : ℚ

noncomputable def lin14 (f : Fin 14 → ℚ) (u : Fin 14 → ℝ) : ℝ :=
  ∑ j : Fin 14, (f j : ℝ) * u j

noncomputable def Ineq.holds (r : Ineq) (u v : Fin 14 → ℝ) : Prop :=
  (r.c : ℝ) ≤ lin14 r.a u + lin14 r.b v

theorem lin14_zero (u : Fin 14 → ℝ) : lin14 0 u = 0 := by
  simp [lin14]

theorem lin14_add (f g : Fin 14 → ℚ) (u : Fin 14 → ℝ) :
    lin14 (f + g) u = lin14 f u + lin14 g u := by
  simp [lin14, add_mul, Finset.sum_add_distrib]

theorem lin14_neg (f : Fin 14 → ℚ) (u : Fin 14 → ℝ) :
    lin14 (-f) u = -lin14 f u := by
  simp [lin14, Finset.sum_neg_distrib]

theorem lin14_sub (f g : Fin 14 → ℚ) (u : Fin 14 → ℝ) :
    lin14 (f - g) u = lin14 f u - lin14 g u := by
  rw [sub_eq_add_neg, lin14_add, lin14_neg, ← sub_eq_add_neg]

theorem lin14_smul (k : ℚ) (f : Fin 14 → ℚ) (u : Fin 14 → ℝ) :
    lin14 (k • f) u = (k : ℝ) * lin14 f u := by
  simp [lin14, Finset.mul_sum, mul_assoc]

def e14 (k : Fin 14) : Fin 14 → ℚ := fun j => if j = k then 1 else 0

theorem lin14_e14 (k : Fin 14) (u : Fin 14 → ℝ) : lin14 (e14 k) u = u k := by
  simp [lin14, e14, apply_ite (fun q : ℚ => (q : ℝ))]

def y1Idx (k : Fin 4) : Fin 14 := ⟨5 + k.val, by omega⟩
def y2Idx (k : Fin 4) : Fin 14 := ⟨9 + k.val, by omega⟩

theorem coord_y1 (x : Point 4) (k : Fin 4) : coord x (y1Idx k) = x.1.y.1 k := by
  fin_cases k <;> rfl

theorem coord_y2 (x : Point 4) (k : Fin 4) : coord x (y2Idx k) = x.1.y.2 k := by
  fin_cases k <;> rfl

def nonnegL (f : Fin 14 → ℚ) : Ineq := ⟨f, 0, 0⟩
def eqLR (f g : Fin 14 → ℚ) : List Ineq := [⟨-f, g, 0⟩, ⟨f, -g, 0⟩]
def absLeL (f b : Fin 14 → ℚ) : List Ineq := [⟨b - f, 0, 0⟩, ⟨b + f, 0, 0⟩]

def Ineq.swap (r : Ineq) : Ineq := ⟨r.b, r.a, r.c⟩

theorem Ineq.swap_holds (r : Ineq) (u v : Fin 14 → ℝ) :
    r.swap.holds u v ↔ r.holds v u := by
  simp [Ineq.holds, Ineq.swap, add_comm]

theorem nonnegL_holds (f : Fin 14 → ℚ) (u v : Fin 14 → ℝ) :
    (nonnegL f).holds u v ↔ 0 ≤ lin14 f u := by
  simp [Ineq.holds, nonnegL, lin14_zero]

theorem eqLR_holds (f g : Fin 14 → ℚ) (u v : Fin 14 → ℝ) :
    (∀ r ∈ eqLR f g, r.holds u v) ↔ lin14 g v = lin14 f u := by
  simp only [eqLR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Ineq.holds, lin14_neg, Rat.cast_zero]
  constructor
  · rintro ⟨h1, h2⟩
    linarith
  · intro h
    constructor <;> linarith

theorem absLeL_holds (f b : Fin 14 → ℚ) (u v : Fin 14 → ℝ) :
    (∀ r ∈ absLeL f b, r.holds u v) ↔ |lin14 f u| ≤ lin14 b u := by
  simp only [absLeL, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    Ineq.holds, lin14_sub, lin14_add, lin14_zero, Rat.cast_zero, add_zero]
  rw [abs_le]
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

def boxIneqsL : List Ineq :=
  [ nonnegL (e14 0),
    nonnegL (e14 1 - (2 : ℚ) • e14 0),
    nonnegL (e14 2),
    nonnegL (e14 1 - e14 2),
    nonnegL (e14 3),
    nonnegL (e14 4),
    nonnegL (e14 13) ] ++
  absLeL (e14 2) (e14 13) ++
  absLeL (e14 3 - e14 0) (e14 13) ++
  absLeL (e14 5) (e14 13) ++
  absLeL (e14 6) (e14 13) ++
  absLeL (e14 8 - e14 0) (e14 13) ++
  absLeL (e14 9) (e14 13) ++
  absLeL (e14 10) (e14 13) ++
  absLeL (e14 11 - e14 0) (e14 13) ++
  absLeL (e14 12) (e14 13)

def ctrlIneqs (L : ℕ) : List Ineq :=
  eqLR (e14 0) (e14 0) ++
  eqLR (e14 1) (e14 1) ++
  eqLR (e14 1 - e14 2) (e14 2) ++
  eqLR (e14 3) ((L : ℚ) • e14 3) ++
  [⟨e14 4 - e14 0 + e14 1 - e14 2, -e14 4, 1⟩]

def withinIneqs : List Ineq :=
  (List.finRange 4).flatMap (fun k =>
    [ nonnegL (e14 (y1Idx k)),
      nonnegL (e14 0 - e14 (y1Idx k)),
      nonnegL (e14 (y2Idx k)),
      ⟨0, e14 (y1Idx k), 0⟩,
      ⟨e14 0, -e14 (y1Idx k), 0⟩,
      ⟨0, e14 (y2Idx k), 0⟩,
      ⟨e14 2 + e14 (y1Idx k), -e14 (y1Idx k), 0⟩,
      ⟨e14 2 - e14 (y1Idx k), e14 (y1Idx k), 0⟩,
      ⟨e14 2 + e14 (y2Idx k), -e14 (y2Idx k), 0⟩,
      ⟨e14 2 - e14 (y2Idx k), e14 (y2Idx k), 0⟩ ]) ++
  [ nonnegL (e14 0 - ∑ k : Fin 4, e14 (y2Idx k)),
    ⟨e14 0, -(∑ k : Fin 4, e14 (y2Idx k)), 0⟩ ]

def lowerIneqs (M : Model ℚ 4) : List Ineq :=
  (List.finRange 4).flatMap fun i =>
    (List.finRange (M.count i + 1)).map fun a =>
      ⟨(e14 1 - e14 2) - ∑ j : Fin 4, (M.row i a j) • e14 (y1Idx j), e14 (y1Idx i), 0⟩

noncomputable def testIneqs (M : Model ℚ 4) (T : Finset (FlowRows.Row M → ℚ)) : List Ineq :=
  T.toList.map fun w =>
    ⟨(GatedRows.cost M w) • (e14 1 - e14 2) -
        ∑ i : Fin 4, (w (.out i true) - w (.out i false)) • e14 (y2Idx i),
      -(∑ i : Fin 4, (w (.into i true) - w (.into i false)) • e14 (y2Idx i)),
      0⟩

noncomputable def fixedIneqs (S : Template) : List Ineq :=
  boxIneqsL ++
  boxIneqsL.map Ineq.swap ++
  ctrlIneqs S.base ++
  withinIneqs ++
  lowerIneqs S.model ++
  testIneqs S.model S.rows

private theorem lin14_sum {ι : Type} (s : Finset ι) (f : ι → Fin 14 → ℚ) (u : Fin 14 → ℝ) :
    lin14 (∑ i ∈ s, f i) u = ∑ i ∈ s, lin14 (f i) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lin14_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, lin14_add, ih]

private theorem forall_mem_nil_iff {α : Type*} (p : α → Prop) :
    (∀ x ∈ ([] : List α), p x) ↔ True := by simp

private theorem boxIneqsL_holds (x : Point 4) (v : Fin 14 → ℝ) :
    (∀ r ∈ boxIneqsL, r.holds (coord x) v) ↔
    (0 ≤ x.1.h ∧ 2 * x.1.h ≤ x.1.s ∧ 0 ≤ x.1.p ∧ x.1.p ≤ x.1.s ∧ 0 ≤ x.1.q ∧ 0 ≤ x.1.c) ∧
    (0 ≤ x.2 ∧
      |x.1.p| ≤ x.2 ∧ |x.1.q - x.1.h| ≤ x.2 ∧
      |x.1.y.1 0| ≤ x.2 ∧ |x.1.y.1 1| ≤ x.2 ∧ |x.1.y.1 3 - x.1.h| ≤ x.2 ∧
      |x.1.y.2 0| ≤ x.2 ∧ |x.1.y.2 1| ≤ x.2 ∧ |x.1.y.2 2 - x.1.h| ≤ x.2 ∧ |x.1.y.2 3| ≤ x.2) := by
  simp only [boxIneqsL, List.forall_mem_append, List.forall_mem_cons, forall_mem_nil_iff,
    and_true, absLeL_holds, nonnegL_holds]
  simp only [lin14_sub, lin14_smul, lin14_e14, Rat.cast_ofNat, sub_nonneg]
  have e0 : coord x 0 = x.1.h := rfl
  have e1 : coord x 1 = x.1.s := rfl
  have e2 : coord x 2 = x.1.p := rfl
  have e3 : coord x 3 = x.1.q := rfl
  have e4 : coord x 4 = x.1.c := rfl
  have e5 : coord x 5 = x.1.y.1 0 := rfl
  have e6 : coord x 6 = x.1.y.1 1 := rfl
  have e8 : coord x 8 = x.1.y.1 3 := rfl
  have e9 : coord x 9 = x.1.y.2 0 := rfl
  have e10 : coord x 10 = x.1.y.2 1 := rfl
  have e11 : coord x 11 = x.1.y.2 2 := rfl
  have e12 : coord x 12 = x.1.y.2 3 := rfl
  have e13 : coord x 13 = x.2 := rfl
  rw [e0, e1, e2, e3, e4, e5, e6, e8, e9, e10, e11, e12, e13]
  tauto

private theorem ctrlIneqs_holds (L : ℕ) (x z : Point 4) :
    (∀ r ∈ ctrlIneqs L, r.holds (coord x) (coord z)) ↔
    (z.1.h = x.1.h ∧ z.1.s = x.1.s ∧ z.1.p = x.1.s - x.1.p ∧
      (L : ℝ) * z.1.q = x.1.q ∧ 1 + x.1.h - (x.1.s - x.1.p) ≤ x.1.c - z.1.c) := by
  simp only [ctrlIneqs, List.forall_mem_append, List.forall_mem_cons, forall_mem_nil_iff,
    and_true, eqLR_holds]
  simp only [Ineq.holds, lin14_add, lin14_sub, lin14_neg, lin14_smul, lin14_e14,
    Rat.cast_natCast, Rat.cast_one]
  have x0 : coord x 0 = x.1.h := rfl
  have x1 : coord x 1 = x.1.s := rfl
  have x2 : coord x 2 = x.1.p := rfl
  have x3 : coord x 3 = x.1.q := rfl
  have x4 : coord x 4 = x.1.c := rfl
  have z0 : coord z 0 = z.1.h := rfl
  have z1 : coord z 1 = z.1.s := rfl
  have z2 : coord z 2 = z.1.p := rfl
  have z3 : coord z 3 = z.1.q := rfl
  have z4 : coord z 4 = z.1.c := rfl
  rw [x0, x1, x2, x3, x4, z0, z1, z2, z3, z4]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    exact ⟨h1, h2, h3, h4, by linarith⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, by linarith⟩

private theorem withinIneqs_holds (x z : Point 4) :
    (∀ r ∈ withinIneqs, r.holds (coord x) (coord z)) ↔
    (Within x.1.h x.1.y ∧ Within x.1.h z.1.y ∧
      Change x.1.p x.1.y.1 z.1.y.1 ∧ Change x.1.p x.1.y.2 z.1.y.2) := by
  simp only [withinIneqs, List.forall_mem_append, List.forall_mem_flatMap,
    List.mem_finRange, true_implies, List.forall_mem_cons, forall_mem_nil_iff,
    and_true, nonnegL_holds]
  simp only [Ineq.holds, lin14_zero, lin14_add, lin14_sub, lin14_neg, lin14_sum, lin14_e14,
    coord_y1, coord_y2, Rat.cast_zero, zero_add]
  have x0 : coord x 0 = x.1.h := rfl
  have x2 : coord x 2 = x.1.p := rfl
  rw [x0, x2]
  constructor
  · rintro ⟨hk, hsum1, hsum2⟩
    refine ⟨⟨fun k => ⟨(hk k).1, by linarith [(hk k).2.1]⟩,
      fun k => (hk k).2.2.1, by linarith [hsum1]⟩,
      ⟨fun k => ⟨(hk k).2.2.2.1, by linarith [(hk k).2.2.2.2.1]⟩,
      fun k => (hk k).2.2.2.2.2.1, by linarith [hsum2]⟩,
      fun k => ⟨by linarith [(hk k).2.2.2.2.2.2.2.1], by linarith [(hk k).2.2.2.2.2.2.1]⟩,
      fun k => ⟨by linarith [(hk k).2.2.2.2.2.2.2.2.2], by linarith [(hk k).2.2.2.2.2.2.2.2.1]⟩⟩
  · rintro ⟨⟨cx, mx1, mx2⟩, ⟨cz, mz1, mz2⟩, cd, cm⟩
    refine ⟨fun k => ⟨(cx k).1, by linarith [(cx k).2], mx1 k, (cz k).1,
      by linarith [(cz k).2], mz1 k, by linarith [(cd k).2], by linarith [(cd k).1],
      by linarith [(cm k).2], by linarith [(cm k).1]⟩, by linarith [mx2], by linarith [mz2]⟩

private theorem lowerIneqs_holds (M : Model ℚ 4) (x z : Point 4) :
    (∀ r ∈ lowerIneqs M, r.holds (coord x) (coord z)) ↔
    ∀ i a, dot (liftVec ℝ (M.row i a)) x.1.y.1 ≤ z.1.y.1 i + (x.1.s - x.1.p) := by
  simp only [lowerIneqs, List.forall_mem_flatMap, List.forall_mem_map,
    List.mem_finRange, true_implies]
  constructor
  · intro h i a
    have hr := h i a
    simp only [Ineq.holds, lin14_sub, lin14_sum, lin14_smul, lin14_e14,
      coord_y1, Rat.cast_zero] at hr
    have x1 : coord x 1 = x.1.s := rfl
    have x2 : coord x 2 = x.1.p := rfl
    rw [x1, x2] at hr
    change ∑ j : Fin 4, (M.row i a j : ℝ) * x.1.y.1 j ≤ z.1.y.1 i + (x.1.s - x.1.p)
    linarith only [hr]
  · intro h i a
    have ha := h i a
    change ∑ j : Fin 4, (M.row i a j : ℝ) * x.1.y.1 j ≤ z.1.y.1 i + (x.1.s - x.1.p) at ha
    simp only [Ineq.holds, lin14_sub, lin14_sum, lin14_smul, lin14_e14,
      coord_y1, Rat.cast_zero]
    have x1 : coord x 1 = x.1.s := rfl
    have x2 : coord x 2 = x.1.p := rfl
    rw [x1, x2]
    linarith only [ha]

private theorem test_sum_eq (M : Model ℚ 4) (w : FlowRows.Row M → ℚ) (m1 m2 : V ℝ 4) :
    (∑ j : FlowRows.Row M, (w j : ℝ) *
      (FlowRows.before (liftModel ℝ M) j m1 + FlowRows.after (liftModel ℝ M) j m2)) =
    (∑ i : Fin 4, ((w (.out i true) - w (.out i false) : ℚ) : ℝ) * m1 i) +
    (∑ i : Fin 4, ((w (.into i true) - w (.into i false) : ℚ) : ℝ) * m2 i) := by
  classical
  let f : FlowRows.Row M → ℝ := fun j =>
    (w j : ℝ) * (FlowRows.before (liftModel ℝ M) j m1 + FlowRows.after (liftModel ℝ M) j m2)
  change ∑ j : FlowRows.Row M, f j = _
  let S_w : Finset (FlowRows.Row M) :=
    Finset.univ.image (fun p : (i : Fin 4) × Fin (M.count i + 1) =>
      (FlowRows.Index.weight p.1 p.2 : FlowRows.Row M))
  let S_o : Finset (FlowRows.Row M) :=
    Finset.univ.image (fun p : Fin 4 × Bool => (FlowRows.Index.out p.1 p.2 : FlowRows.Row M))
  let S_i : Finset (FlowRows.Row M) :=
    Finset.univ.image (fun p : Fin 4 × Bool => (FlowRows.Index.into p.1 p.2 : FlowRows.Row M))
  have e : (Finset.univ : Finset (FlowRows.Row M)) = S_w ∪ (S_o ∪ S_i) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_and, true_iff, S_w, S_o, S_i]
    rcases j with ⟨i, a⟩ | ⟨i, b⟩ | ⟨i, b⟩
    · exact .inl ⟨⟨i, a⟩, rfl⟩
    · exact .inr (.inl ⟨(i, b), rfl⟩)
    · exact .inr (.inr ⟨(i, b), rfl⟩)
  have d1 : Disjoint S_w (S_o ∪ S_i) := by
    rw [Finset.disjoint_left]
    rintro x hx hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, S_w, S_o, S_i] at hx hy
    rcases hx with ⟨⟨i, a⟩, rfl⟩
    rcases hy with ⟨⟨j, b⟩, hb⟩ | ⟨⟨j, b⟩, hb⟩ <;> cases hb
  have d2 : Disjoint S_o S_i := by
    rw [Finset.disjoint_left]
    rintro x hx hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and, S_o, S_i] at hx hy
    rcases hx with ⟨⟨i, b⟩, rfl⟩
    rcases hy with ⟨⟨j, c⟩, hc⟩
    cases hc
  rw [e, Finset.sum_union d1, Finset.sum_union d2]
  have s0 : (∑ j ∈ S_w, f j) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and, S_w] at hx
    rcases hx with ⟨⟨i, a⟩, rfl⟩
    simp [f, FlowRows.before, FlowRows.after]
  have s1 : (∑ j ∈ S_o, f j) =
      ∑ i : Fin 4, ((w (.out i true) - w (.out i false) : ℚ) : ℝ) * m1 i := by
    rw [Finset.sum_image]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [f, FlowRows.before, FlowRows.after, FlowRows.coord, sub_mul]
      ring
    · rintro ⟨i, b⟩ _ ⟨j, c⟩ _ h
      cases h
      rfl
  have s2 : (∑ j ∈ S_i, f j) =
      ∑ i : Fin 4, ((w (.into i true) - w (.into i false) : ℚ) : ℝ) * m2 i := by
    rw [Finset.sum_image]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [f, FlowRows.before, FlowRows.after, FlowRows.coord, sub_mul]
      ring
    · rintro ⟨i, b⟩ _ ⟨j, c⟩ _ h
      cases h
      rfl
  rw [s0, s1, s2, zero_add]

private theorem testIneqs_holds (M : Model ℚ 4) (T : Finset (FlowRows.Row M → ℚ)) (x z : Point 4) :
    (∀ r ∈ testIneqs M T, r.holds (coord x) (coord z)) ↔
    ∀ w ∈ T, (∑ j : FlowRows.Row M, (w j : ℝ) *
      (FlowRows.before (liftModel ℝ M) j x.1.y.2 + FlowRows.after (liftModel ℝ M) j z.1.y.2)) ≤
      (cost M w : ℝ) * (x.1.s - x.1.p) := by
  simp only [testIneqs, List.forall_mem_map, Finset.mem_toList]
  constructor
  · intro h w hw
    have hr := h w hw
    simp only [Ineq.holds, lin14_sub, lin14_neg, lin14_smul, lin14_sum, lin14_e14,
      coord_y2, Rat.cast_zero] at hr
    have x1 : coord x 1 = x.1.s := rfl
    have x2 : coord x 2 = x.1.p := rfl
    rw [x1, x2] at hr
    rw [test_sum_eq]
    linarith only [hr]
  · intro h w hw
    have hw' := h w hw
    rw [test_sum_eq] at hw'
    simp only [Ineq.holds, lin14_sub, lin14_neg, lin14_smul, lin14_sum, lin14_e14,
      coord_y2, Rat.cast_zero]
    have x1 : coord x 1 = x.1.s := rfl
    have x2 : coord x 2 = x.1.p := rfl
    rw [x1, x2]
    linarith only [hw']

theorem fixedIneqs_holds (S : Template) (x z : Point 4) :
    (∀ r ∈ fixedIneqs S, r.holds (coord x) (coord z)) ↔
    ((0 ≤ x.1.h ∧ 2 * x.1.h ≤ x.1.s ∧ 0 ≤ x.1.p ∧ x.1.p ≤ x.1.s ∧ 0 ≤ x.1.q ∧ 0 ≤ x.1.c) ∧
     (0 ≤ x.2 ∧ |x.1.p| ≤ x.2 ∧ |x.1.q - x.1.h| ≤ x.2 ∧
      |x.1.y.1 0| ≤ x.2 ∧ |x.1.y.1 1| ≤ x.2 ∧ |x.1.y.1 3 - x.1.h| ≤ x.2 ∧
      |x.1.y.2 0| ≤ x.2 ∧ |x.1.y.2 1| ≤ x.2 ∧ |x.1.y.2 2 - x.1.h| ≤ x.2 ∧ |x.1.y.2 3| ≤ x.2)) ∧
    ((0 ≤ z.1.h ∧ 2 * z.1.h ≤ z.1.s ∧ 0 ≤ z.1.p ∧ z.1.p ≤ z.1.s ∧ 0 ≤ z.1.q ∧ 0 ≤ z.1.c) ∧
     (0 ≤ z.2 ∧ |z.1.p| ≤ z.2 ∧ |z.1.q - z.1.h| ≤ z.2 ∧
      |z.1.y.1 0| ≤ z.2 ∧ |z.1.y.1 1| ≤ z.2 ∧ |z.1.y.1 3 - z.1.h| ≤ z.2 ∧
      |z.1.y.2 0| ≤ z.2 ∧ |z.1.y.2 1| ≤ z.2 ∧ |z.1.y.2 2 - z.1.h| ≤ z.2 ∧ |z.1.y.2 3| ≤ z.2)) ∧
    (z.1.h = x.1.h ∧ z.1.s = x.1.s ∧ z.1.p = x.1.s - x.1.p ∧
      (S.base : ℝ) * z.1.q = x.1.q ∧ 1 + x.1.h - (x.1.s - x.1.p) ≤ x.1.c - z.1.c) ∧
    (Within x.1.h x.1.y ∧ Within x.1.h z.1.y ∧
      Change x.1.p x.1.y.1 z.1.y.1 ∧ Change x.1.p x.1.y.2 z.1.y.2) ∧
    (∀ i a, dot (liftVec ℝ (S.model.row i a)) x.1.y.1 ≤ z.1.y.1 i + (x.1.s - x.1.p)) ∧
    (∀ w ∈ S.rows, (∑ j : FlowRows.Row S.model, (w j : ℝ) *
      (FlowRows.before (liftModel ℝ S.model) j x.1.y.2 +
        FlowRows.after (liftModel ℝ S.model) j z.1.y.2)) ≤
      (cost S.model w : ℝ) * (x.1.s - x.1.p)) := by
  simp only [fixedIneqs, List.forall_mem_append, List.forall_mem_map]
  simp_rw [Ineq.swap_holds]
  rw [boxIneqsL_holds, boxIneqsL_holds, ctrlIneqs_holds, withinIneqs_holds,
    lowerIneqs_holds, testIneqs_holds]
  simp only [and_assoc]

/-! ## Clearing denominators and compiling raw instances -/

def Ineq.den (r : Ineq) : ℕ :=
  r.c.den * ∏ j : Fin 14, (r.a j).den * (r.b j).den

theorem Ineq.den_pos (r : Ineq) : 0 < r.den := by
  unfold Ineq.den
  refine Nat.mul_pos r.c.pos (Finset.prod_pos fun j _ => Nat.mul_pos (r.a j).pos (r.b j).pos)

def ratMulDen (q : ℚ) (d : ℕ) : ℤ := q.num * ((d / q.den : ℕ) : ℤ)

theorem ratMulDen_eq {q : ℚ} {d : ℕ} (hd : q.den ∣ d) :
    ((ratMulDen q d : ℤ) : ℝ) = (q : ℝ) * (d : ℝ) := by
  unfold ratMulDen
  have qnz : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmul : (d : ℝ) = (q.den : ℝ) * ((d / q.den : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hd).symm
  have hdiv : ((d / q.den : ℕ) : ℝ) = (d : ℝ) / (q.den : ℝ) :=
    (eq_div_iff qnz).mpr (by rw [mul_comm, ← hmul])
  rw [Int.cast_mul, Int.cast_natCast, hdiv]
  have hq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den q).symm
  rw [hq]
  ring

theorem Ineq.den_dvd_c (r : Ineq) : r.c.den ∣ r.den :=
  dvd_mul_right _ _

theorem Ineq.den_dvd_a (r : Ineq) (j : Fin 14) : (r.a j).den ∣ r.den := by
  refine dvd_mul_of_dvd_right ?_ _
  refine dvd_trans (dvd_mul_right (r.a j).den (r.b j).den) ?_
  exact Finset.dvd_prod_of_mem (fun k => (r.a k).den * (r.b k).den) (Finset.mem_univ j)

theorem Ineq.den_dvd_b (r : Ineq) (j : Fin 14) : (r.b j).den ∣ r.den := by
  refine dvd_mul_of_dvd_right ?_ _
  refine dvd_trans (dvd_mul_left (r.b j).den (r.a j).den) ?_
  exact Finset.dvd_prod_of_mem (fun k => (r.a k).den * (r.b k).den) (Finset.mem_univ j)

def Ineq.toInt (r : Ineq) : Vec 14 × Vec 14 × ℤ :=
  (fun j => ratMulDen (r.a j) r.den,
   fun j => ratMulDen (r.b j) r.den,
   ratMulDen r.c r.den)

theorem Ineq.toInt_holds (r : Ineq) (u v : Fin 14 → ℝ) :
    (r.toInt.2.2 : ℝ) ≤ (∑ j : Fin 14, (r.toInt.1 j : ℝ) * u j) +
      (∑ j : Fin 14, (r.toInt.2.1 j : ℝ) * v j) ↔ r.holds u v := by
  have hd : (0 : ℝ) < (r.den : ℝ) := Nat.cast_pos.mpr r.den_pos
  have hc : ((r.toInt.2.2 : ℤ) : ℝ) = (r.den : ℝ) * (r.c : ℝ) := by
    change ((ratMulDen r.c r.den : ℤ) : ℝ) = _
    rw [ratMulDen_eq r.den_dvd_c, mul_comm]
  have hsum : (∑ j : Fin 14, (r.toInt.1 j : ℝ) * u j) +
      (∑ j : Fin 14, (r.toInt.2.1 j : ℝ) * v j) =
      (r.den : ℝ) * ((∑ j : Fin 14, (r.a j : ℝ) * u j) + (∑ j : Fin 14, (r.b j : ℝ) * v j)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun j _ => ?_
    · change ((ratMulDen (r.a j) r.den : ℤ) : ℝ) * u j = _
      rw [ratMulDen_eq (r.den_dvd_a j)]; ring
    · change ((ratMulDen (r.b j) r.den : ℤ) : ℝ) * v j = _
      rw [ratMulDen_eq (r.den_dvd_b j)]; ring
  rw [hc, hsum, mul_le_mul_iff_right₀ hd]
  rfl

noncomputable def fixedInt (S : Template) : List (Vec 14 × Vec 14 × ℤ) :=
  (fixedIneqs S).map Ineq.toInt

def readoutDen (S : Template) : ℕ :=
  ∏ k : Fin 4, (S.readout k).den

theorem readoutDen_pos (S : Template) : 0 < readoutDen S :=
  Finset.prod_pos fun k _ => (S.readout k).pos

def readoutInt (S : Template) (k : Fin 4) : ℤ :=
  ratMulDen (S.readout k) (readoutDen S)

theorem readoutInt_eq (S : Template) (k : Fin 4) :
    ((readoutInt S k : ℤ) : ℝ) = (S.readout k : ℝ) * (readoutDen S : ℝ) :=
  ratMulDen_eq (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))

def paramA (S : Template) (z : Fraction) (i : Fin 5) : Vec 14 :=
  match i with
  | 0 => fun j => if j = 0 then (z.1 : ℤ) else if j = 7 then -(z.2 : ℤ) else if j = 13 then (z.2 : ℤ) else 0
  | 1 => fun j => if j = 0 then -(z.1 : ℤ) else if j = 7 then (z.2 : ℤ) else if j = 13 then (z.2 : ℤ) else 0
  | 2 => 0
  | 3 => 0
  | 4 => fun j =>
      if j = 4 then (readoutDen S : ℤ) * (z.2 : ℤ)
      else if j = 5 then -(readoutInt S 0 * (z.2 : ℤ))
      else if j = 6 then -(readoutInt S 1 * (z.2 : ℤ))
      else if j = 7 then -(readoutInt S 2 * (z.2 : ℤ))
      else if j = 8 then -(readoutInt S 3 * (z.2 : ℤ))
      else if j = 11 then (readoutDen S : ℤ) * (z.1 : ℤ)
      else if j = 12 then (readoutDen S : ℤ) * (z.2 : ℤ)
      else 0

def paramB (S : Template) (z : Fraction) (i : Fin 5) : Vec 14 :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => fun j => if j = 0 then (z.1 : ℤ) else if j = 7 then -(z.2 : ℤ) else if j = 13 then (z.2 : ℤ) else 0
  | 3 => fun j => if j = 0 then -(z.1 : ℤ) else if j = 7 then (z.2 : ℤ) else if j = 13 then (z.2 : ℤ) else 0
  | 4 => fun j => if j = 4 then -((readoutDen S : ℤ) * (z.2 : ℤ)) else 0

def paramC (S : Template) (z : Fraction) (i : Fin 5) : ℤ :=
  match i with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => (readoutDen S : ℤ) * (z.2 : ℤ)

private theorem vector_val (z : Fraction) :
    vector z 0 = 0 ∧ vector z 1 = 0 ∧ vector z 2 = (z.1 : ℚ) / (z.2 : ℚ) ∧ vector z 3 = 1 :=
  ⟨rfl, rfl, rfl, rfl⟩

private theorem sum14_ite_step (k : Fin 14) (v : ℝ) (f : Fin 14 → ℝ) (hf : f k = 0) (u : Fin 14 → ℝ) :
    (∑ j : Fin 14, (if j = k then v else f j) * u j) = v * u k + ∑ j : Fin 14, f j * u j := by
  have e : (fun j : Fin 14 => (if j = k then v else f j) * u j) =
      fun j => (if j = k then v * u k else 0) + f j * u j := by
    funext j
    by_cases h : j = k
    · subst h; simp [hf]
    · simp [h]
  rw [e, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ k)]

private theorem forall_fin_5 (P : Fin 5 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩ i; fin_cases i <;> assumption

private theorem param_sumA0 (S : Template) (z : Fraction) (u : Point 4) :
    (∑ j : Fin 14, (paramA S z 0 j : ℝ) * coord u j) =
      (z.1 : ℝ) * u.1.h - (z.2 : ℝ) * u.1.y.1 2 + (z.2 : ℝ) * u.2 := by
  simp only [paramA, Int.cast_ite, Int.cast_zero, Int.cast_neg, Int.cast_natCast]
  rw [sum14_ite_step 0 _ _ (by simp [Fin.ext_iff]), sum14_ite_step 7 _ _ (by simp [Fin.ext_iff]),
    sum14_ite_step 13 _ _ rfl]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  have u0 : coord u 0 = u.1.h := rfl
  have u7 : coord u 7 = u.1.y.1 2 := rfl
  have u13 : coord u 13 = u.2 := rfl
  rw [u0, u7, u13]; ring

private theorem param_sumA1 (S : Template) (z : Fraction) (u : Point 4) :
    (∑ j : Fin 14, (paramA S z 1 j : ℝ) * coord u j) =
      -(z.1 : ℝ) * u.1.h + (z.2 : ℝ) * u.1.y.1 2 + (z.2 : ℝ) * u.2 := by
  simp only [paramA, Int.cast_ite, Int.cast_zero, Int.cast_neg, Int.cast_natCast]
  rw [sum14_ite_step 0 _ _ (by simp [Fin.ext_iff]), sum14_ite_step 7 _ _ (by simp [Fin.ext_iff]),
    sum14_ite_step 13 _ _ rfl]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  have u0 : coord u 0 = u.1.h := rfl
  have u7 : coord u 7 = u.1.y.1 2 := rfl
  have u13 : coord u 13 = u.2 := rfl
  rw [u0, u7, u13]; ring

private theorem param_sumB2 (S : Template) (z : Fraction) (y : Point 4) :
    (∑ j : Fin 14, (paramB S z 2 j : ℝ) * coord y j) =
      (z.1 : ℝ) * y.1.h - (z.2 : ℝ) * y.1.y.1 2 + (z.2 : ℝ) * y.2 := by
  simp only [paramB, Int.cast_ite, Int.cast_zero, Int.cast_neg, Int.cast_natCast]
  rw [sum14_ite_step 0 _ _ (by simp [Fin.ext_iff]), sum14_ite_step 7 _ _ (by simp [Fin.ext_iff]),
    sum14_ite_step 13 _ _ rfl]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  have y0 : coord y 0 = y.1.h := rfl
  have y7 : coord y 7 = y.1.y.1 2 := rfl
  have y13 : coord y 13 = y.2 := rfl
  rw [y0, y7, y13]; ring

private theorem param_sumB3 (S : Template) (z : Fraction) (y : Point 4) :
    (∑ j : Fin 14, (paramB S z 3 j : ℝ) * coord y j) =
      -(z.1 : ℝ) * y.1.h + (z.2 : ℝ) * y.1.y.1 2 + (z.2 : ℝ) * y.2 := by
  simp only [paramB, Int.cast_ite, Int.cast_zero, Int.cast_neg, Int.cast_natCast]
  rw [sum14_ite_step 0 _ _ (by simp [Fin.ext_iff]), sum14_ite_step 7 _ _ (by simp [Fin.ext_iff]),
    sum14_ite_step 13 _ _ rfl]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  have y0 : coord y 0 = y.1.h := rfl
  have y7 : coord y 7 = y.1.y.1 2 := rfl
  have y13 : coord y 13 = y.2 := rfl
  rw [y0, y7, y13]; ring

private theorem param_sumA4 (S : Template) (z : Fraction) (x : Point 4) :
    (∑ j : Fin 14, (paramA S z 4 j : ℝ) * coord x j) =
      (readoutDen S : ℝ) * (z.2 : ℝ) * x.1.c -
      ((S.readout 0 : ℝ) * (readoutDen S : ℝ) * (z.2 : ℝ) * x.1.y.1 0 +
       (S.readout 1 : ℝ) * (readoutDen S : ℝ) * (z.2 : ℝ) * x.1.y.1 1 +
       (S.readout 2 : ℝ) * (readoutDen S : ℝ) * (z.2 : ℝ) * x.1.y.1 2 +
       (S.readout 3 : ℝ) * (readoutDen S : ℝ) * (z.2 : ℝ) * x.1.y.1 3) +
      (readoutDen S : ℝ) * (z.1 : ℝ) * x.1.y.2 2 +
      (readoutDen S : ℝ) * (z.2 : ℝ) * x.1.y.2 3 := by
  simp only [paramA, Int.cast_ite, Int.cast_zero, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  rw [sum14_ite_step 4 _ _ (by simp [Fin.ext_iff]), sum14_ite_step 5 _ _ (by simp [Fin.ext_iff]),
    sum14_ite_step 6 _ _ (by simp [Fin.ext_iff]), sum14_ite_step 7 _ _ (by simp [Fin.ext_iff]),
    sum14_ite_step 8 _ _ (by simp [Fin.ext_iff]), sum14_ite_step 11 _ _ (by simp [Fin.ext_iff]),
    sum14_ite_step 12 _ _ rfl]
  simp only [zero_mul, Finset.sum_const_zero, add_zero,
    readoutInt_eq S 0, readoutInt_eq S 1, readoutInt_eq S 2, readoutInt_eq S 3]
  have x4 : coord x 4 = x.1.c := rfl
  have x5 : coord x 5 = x.1.y.1 0 := rfl
  have x6 : coord x 6 = x.1.y.1 1 := rfl
  have x7 : coord x 7 = x.1.y.1 2 := rfl
  have x8 : coord x 8 = x.1.y.1 3 := rfl
  have x11 : coord x 11 = x.1.y.2 2 := rfl
  have x12 : coord x 12 = x.1.y.2 3 := rfl
  rw [x4, x5, x6, x7, x8, x11, x12]; ring

private theorem param_sumB4 (S : Template) (z : Fraction) (y : Point 4) :
    (∑ j : Fin 14, (paramB S z 4 j : ℝ) * coord y j) =
      -((readoutDen S : ℝ) * (z.2 : ℝ) * y.1.c) := by
  simp only [paramB, Int.cast_ite, Int.cast_zero, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  rw [sum14_ite_step 4 _ _ rfl]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  have y4 : coord y 4 = y.1.c := rfl
  rw [y4]; ring

private theorem param_row0 (S : Template) {z : Fraction} (hz : 0 < z.2) (x y : Point 4) :
    ((paramC S z 0 : ℝ) ≤
      (∑ j : Fin 14, (paramA S z 0 j : ℝ) * coord x j) +
      (∑ j : Fin 14, (paramB S z 0 j : ℝ) * coord y j)) ↔
      x.1.y.1 2 - x.1.h * ((vector z 2 : ℚ) : ℝ) ≤ x.2 := by
  have hzR : (0 : ℝ) < (z.2 : ℝ) := Nat.cast_pos.mpr hz
  have hv2 : ((vector z 2 : ℚ) : ℝ) = (z.1 : ℝ) / (z.2 : ℝ) := by
    rw [(vector_val z).2.2.1]; push_cast; rfl
  rw [param_sumA0]
  simp only [paramC, paramB, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [hv2]
  have e : (x.2 - (x.1.y.1 2 - x.1.h * ((z.1 : ℝ) / (z.2 : ℝ)))) * (z.2 : ℝ) =
      (z.1 : ℝ) * x.1.h - (z.2 : ℝ) * x.1.y.1 2 + (z.2 : ℝ) * x.2 := by
    field_simp; ring
  have e0 : (0 : ℝ) = (0 : ℝ) * (z.2 : ℝ) := (zero_mul _).symm
  rw [e0, ← e, mul_le_mul_iff_left₀ hzR]
  constructor <;> intro h <;> linarith

private theorem param_row1 (S : Template) {z : Fraction} (hz : 0 < z.2) (x y : Point 4) :
    ((paramC S z 1 : ℝ) ≤
      (∑ j : Fin 14, (paramA S z 1 j : ℝ) * coord x j) +
      (∑ j : Fin 14, (paramB S z 1 j : ℝ) * coord y j)) ↔
      -x.2 ≤ x.1.y.1 2 - x.1.h * ((vector z 2 : ℚ) : ℝ) := by
  have hzR : (0 : ℝ) < (z.2 : ℝ) := Nat.cast_pos.mpr hz
  have hv2 : ((vector z 2 : ℚ) : ℝ) = (z.1 : ℝ) / (z.2 : ℝ) := by
    rw [(vector_val z).2.2.1]; push_cast; rfl
  rw [param_sumA1]
  simp only [paramC, paramB, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
  rw [hv2]
  have e : (x.1.y.1 2 - x.1.h * ((z.1 : ℝ) / (z.2 : ℝ)) - (-x.2)) * (z.2 : ℝ) =
      -(z.1 : ℝ) * x.1.h + (z.2 : ℝ) * x.1.y.1 2 + (z.2 : ℝ) * x.2 := by
    field_simp; ring
  have e0 : (0 : ℝ) = (0 : ℝ) * (z.2 : ℝ) := (zero_mul _).symm
  rw [e0, ← e, mul_le_mul_iff_left₀ hzR]
  constructor <;> intro h <;> linarith

private theorem param_row2 (S : Template) {z : Fraction} (hz : 0 < z.2) (x y : Point 4) :
    ((paramC S z 2 : ℝ) ≤
      (∑ j : Fin 14, (paramA S z 2 j : ℝ) * coord x j) +
      (∑ j : Fin 14, (paramB S z 2 j : ℝ) * coord y j)) ↔
      y.1.y.1 2 - y.1.h * ((vector z 2 : ℚ) : ℝ) ≤ y.2 := by
  have hzR : (0 : ℝ) < (z.2 : ℝ) := Nat.cast_pos.mpr hz
  have hv2 : ((vector z 2 : ℚ) : ℝ) = (z.1 : ℝ) / (z.2 : ℝ) := by
    rw [(vector_val z).2.2.1]; push_cast; rfl
  rw [param_sumB2]
  simp only [paramC, paramA, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [hv2]
  have e : (y.2 - (y.1.y.1 2 - y.1.h * ((z.1 : ℝ) / (z.2 : ℝ)))) * (z.2 : ℝ) =
      (z.1 : ℝ) * y.1.h - (z.2 : ℝ) * y.1.y.1 2 + (z.2 : ℝ) * y.2 := by
    field_simp; ring
  have e0 : (0 : ℝ) = (0 : ℝ) * (z.2 : ℝ) := (zero_mul _).symm
  rw [e0, ← e, mul_le_mul_iff_left₀ hzR]
  constructor <;> intro h <;> linarith

private theorem param_row3 (S : Template) {z : Fraction} (hz : 0 < z.2) (x y : Point 4) :
    ((paramC S z 3 : ℝ) ≤
      (∑ j : Fin 14, (paramA S z 3 j : ℝ) * coord x j) +
      (∑ j : Fin 14, (paramB S z 3 j : ℝ) * coord y j)) ↔
      -y.2 ≤ y.1.y.1 2 - y.1.h * ((vector z 2 : ℚ) : ℝ) := by
  have hzR : (0 : ℝ) < (z.2 : ℝ) := Nat.cast_pos.mpr hz
  have hv2 : ((vector z 2 : ℚ) : ℝ) = (z.1 : ℝ) / (z.2 : ℝ) := by
    rw [(vector_val z).2.2.1]; push_cast; rfl
  rw [param_sumB3]
  simp only [paramC, paramA, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add]
  rw [hv2]
  have e : (y.1.y.1 2 - y.1.h * ((z.1 : ℝ) / (z.2 : ℝ)) - (-y.2)) * (z.2 : ℝ) =
      -(z.1 : ℝ) * y.1.h + (z.2 : ℝ) * y.1.y.1 2 + (z.2 : ℝ) * y.2 := by
    field_simp; ring
  have e0 : (0 : ℝ) = (0 : ℝ) * (z.2 : ℝ) := (zero_mul _).symm
  rw [e0, ← e, mul_le_mul_iff_left₀ hzR]
  constructor <;> intro h <;> linarith

private theorem param_row4 (S : Template) {z : Fraction} (hz : 0 < z.2) (x y : Point 4) :
    ((paramC S z 4 : ℝ) ≤
      (∑ j : Fin 14, (paramA S z 4 j : ℝ) * coord x j) +
      (∑ j : Fin 14, (paramB S z 4 j : ℝ) * coord y j)) ↔
      1 - Signal.ell (liftVec ℝ (vector z)) (liftVec ℝ S.readout) x.1.y.1 x.1.y.2 ≤
        x.1.c - y.1.c := by
  have hzR : (0 : ℝ) < (z.2 : ℝ) := Nat.cast_pos.mpr hz
  have hdR : (0 : ℝ) < (readoutDen S : ℝ) := Nat.cast_pos.mpr (readoutDen_pos S)
  have hdz : (0 : ℝ) < (readoutDen S : ℝ) * (z.2 : ℝ) := mul_pos hdR hzR
  have vz := vector_val z
  have hell : Signal.ell (liftVec ℝ (vector z)) (liftVec ℝ S.readout) x.1.y.1 x.1.y.2 =
      ((z.1 : ℝ) / (z.2 : ℝ)) * x.1.y.2 2 + x.1.y.2 3 -
      ∑ k : Fin 4, (S.readout k : ℝ) * x.1.y.1 k := by
    simp only [Signal.ell, Bellman.dot, liftVec, Fin.sum_univ_four]
    rw [vz.1, vz.2.1, vz.2.2.1, vz.2.2.2]
    push_cast
    ring
  rw [hell, param_sumA4, param_sumB4]
  simp only [paramC, Int.cast_mul, Int.cast_natCast]
  have rhs_eq : (readoutDen S : ℝ) * (z.2 : ℝ) * x.1.c -
      ((S.readout 0 : ℝ) * (readoutDen S : ℝ) * (z.2 : ℝ) * x.1.y.1 0 +
       (S.readout 1 : ℝ) * (readoutDen S : ℝ) * (z.2 : ℝ) * x.1.y.1 1 +
       (S.readout 2 : ℝ) * (readoutDen S : ℝ) * (z.2 : ℝ) * x.1.y.1 2 +
       (S.readout 3 : ℝ) * (readoutDen S : ℝ) * (z.2 : ℝ) * x.1.y.1 3) +
      (readoutDen S : ℝ) * (z.1 : ℝ) * x.1.y.2 2 +
      (readoutDen S : ℝ) * (z.2 : ℝ) * x.1.y.2 3 +
      -((readoutDen S : ℝ) * (z.2 : ℝ) * y.1.c) =
      (x.1.c - y.1.c + ((z.1 : ℝ) / (z.2 : ℝ) * x.1.y.2 2 + x.1.y.2 3 -
        ∑ k : Fin 4, (S.readout k : ℝ) * x.1.y.1 k)) * ((readoutDen S : ℝ) * (z.2 : ℝ)) := by
    simp only [Fin.sum_univ_four]
    field_simp
    ring
  rw [rhs_eq]
  nth_rw 1 [← one_mul ((readoutDen S : ℝ) * (z.2 : ℝ))]
  rw [mul_le_mul_iff_left₀ hdz]
  constructor <;> intro h <;> linarith

private theorem param_holds (S : Template) {z : Fraction} (hz : 0 < z.2) (x y : Point 4) :
    (∀ i : Fin 5, (paramC S z i : ℝ) ≤
      (∑ j : Fin 14, (paramA S z i j : ℝ) * coord x j) +
      (∑ j : Fin 14, (paramB S z i j : ℝ) * coord y j)) ↔
    (|x.1.y.1 2 - x.1.h * ((vector z 2 : ℚ) : ℝ)| ≤ x.2 ∧
     |y.1.y.1 2 - y.1.h * ((vector z 2 : ℚ) : ℝ)| ≤ y.2 ∧
     1 - Signal.ell (liftVec ℝ (vector z)) (liftVec ℝ S.readout) x.1.y.1 x.1.y.2 ≤ x.1.c - y.1.c) := by
  rw [forall_fin_5, param_row0 S hz x y, param_row1 S hz x y, param_row2 S hz x y,
    param_row3 S hz x y, param_row4 S hz x y, abs_le, abs_le]
  tauto

noncomputable def A_fn (S : Template) (z : Fraction) (i : Fin ((fixedInt S).length + 5)) : Vec 14 :=
  if hi : i.val < (fixedInt S).length then (fixedInt S)[i.val].1
  else paramA S z ⟨i.val - (fixedInt S).length, by omega⟩

noncomputable def B_fn (S : Template) (z : Fraction) (i : Fin ((fixedInt S).length + 5)) : Vec 14 :=
  if hi : i.val < (fixedInt S).length then (fixedInt S)[i.val].2.1
  else paramB S z ⟨i.val - (fixedInt S).length, by omega⟩

noncomputable def c_fn (S : Template) (z : Fraction) (i : Fin ((fixedInt S).length + 5)) : ℤ :=
  if hi : i.val < (fixedInt S).length then (fixedInt S)[i.val].2.2
  else paramC S z ⟨i.val - (fixedInt S).length, by omega⟩

def G_init : Fin 2 → Vec 14 :=
  ![fun j => if j = 13 then 1 else 0, fun j => if j = 13 then -1 else 0]

def h_init : Vec 2 := 0

noncomputable def compileTemplate (S : Template) (z : Fraction) : Instance :=
  (Coding.encode (A_fn S z) (B_fn S z) (c_fn S z),
   2,
   Coding.matrixCode G_init,
   Coding.vecCode h_init)

theorem compileTemplate_dim (S : Template) (z : Fraction) :
    (compileTemplate S z).1.1 = 14 := rfl

/-! ## Primitive recursiveness of `compileTemplate` -/

section PrimrecCompiler

open Primrec

private theorem pack_pr {α : Type} [Primcodable α] (n : ℕ) (f : α → ℕ → ℕ)
    (hf : ∀ i < n, Primrec fun a => f a i) :
    Primrec fun a => Coding.pack n (f a) := by
  induction n generalizing f with
  | zero => exact const _
  | succ n ih =>
    exact Primrec₂.natPair.comp (hf 0 (by omega))
      (ih (fun a j => f a (j + 1)) fun i hi => hf (i + 1) (by omega))

private theorem vecCode_pr_of {α : Type} [Primcodable α] {d : ℕ} (v : α → Vec d)
    (hv : ∀ j : Fin d, Primrec fun a => Nat.pair (v a j).toNat (-(v a j)).toNat) :
    Primrec fun a => Coding.vecCode (v a) := by
  unfold Coding.vecCode
  apply pack_pr
  intro i hi
  simp only [dif_pos hi]
  exact hv ⟨i, hi⟩

private theorem matrixCode_pr_of {α : Type} [Primcodable α] {d r : ℕ} (M : α → Fin r → Vec d)
    (hm : ∀ i : Fin r, Primrec fun a => Coding.vecCode (M a i)) :
    Primrec fun a => Coding.matrixCode (M a) := by
  unfold Coding.matrixCode
  apply pack_pr
  intro i hi
  simp only [dif_pos hi]
  exact hm ⟨i, hi⟩

private theorem pair_mul_int_nat (m : ℤ) (n : ℕ) :
    Nat.pair (m * (n : ℤ)).toNat (-(m * (n : ℤ))).toNat =
    Nat.pair (m.toNat * n) ((-m).toNat * n) := by
  congr 1
  · cases m with
    | ofNat k =>
      rw [Int.ofNat_eq_natCast, Int.toNat_natCast, ← Nat.cast_mul, Int.toNat_natCast]
    | negSucc k =>
      have : Int.negSucc k * (n : ℤ) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt (Int.negSucc_lt_zero k)) (Nat.cast_nonneg n)
      simp [Int.toNat_of_nonpos this]
  · cases m with
    | ofNat k =>
      have : -(↑k * (n : ℤ)) ≤ 0 := by
        have h : 0 ≤ (↑k : ℤ) * (n : ℤ) := mul_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg n)
        omega
      simp [Int.toNat_of_nonpos this]
    | negSucc k =>
      have h1 : -(Int.negSucc k * (n : ℤ)) = ((k + 1 : ℕ) : ℤ) * (n : ℤ) := by
        simp [Int.negSucc_eq]
        ring
      have h2 : (-Int.negSucc k).toNat = k + 1 := by
        simp [Int.negSucc_eq]
      rw [h1, h2, ← Nat.cast_mul, Int.toNat_natCast]

private theorem pr_mul_nat {α : Type} [Primcodable α] (m : ℤ) {g : α → ℕ} (hg : Primrec g) :
    Primrec fun a => Nat.pair (m * (g a : ℤ)).toNat (-(m * (g a : ℤ))).toNat := by
  have h : (fun a => Nat.pair (m * (g a : ℤ)).toNat (-(m * (g a : ℤ))).toNat) =
      fun a => Nat.pair (m.toNat * g a) ((-m).toNat * g a) :=
    funext fun a => pair_mul_int_nat m (g a)
  rw [h]
  exact Primrec₂.natPair.comp (nat_mul.comp (const _) hg) (nat_mul.comp (const _) hg)

private theorem pr_mul_neg {α : Type} [Primcodable α] (m : ℤ) {g : α → ℕ} (hg : Primrec g) :
    Primrec fun a => Nat.pair (-(m * (g a : ℤ))).toNat (m * (g a : ℤ)).toNat := by
  simpa [neg_mul] using pr_mul_nat (-m) hg

private theorem pr_pair_pos {α : Type} [Primcodable α] {g : α → ℕ} (hg : Primrec g) :
    Primrec fun a => Nat.pair (g a) 0 :=
  Primrec₂.natPair.comp hg (const 0)

private theorem pr_pair_neg {α : Type} [Primcodable α] {g : α → ℕ} (hg : Primrec g) :
    Primrec fun a => Nat.pair 0 (g a) :=
  Primrec₂.natPair.comp (const 0) hg

private theorem pr_paramA (S : Template) {f : ℕ → Fraction} (hf : Primrec f)
    (k : Fin 5) (j : Fin 14) :
    Primrec fun p => Nat.pair (paramA S (f p) k j).toNat (-(paramA S (f p) k j)).toNat := by
  have hf1 : Primrec fun p => (f p).1 := fst.comp hf
  have hf2 : Primrec fun p => (f p).2 := snd.comp hf
  fin_cases k
  · fin_cases j <;> simp [paramA]
    all_goals first | exact const _ | exact pr_pair_pos hf1 | exact pr_pair_pos hf2 | exact pr_pair_neg hf2
  · fin_cases j <;> simp [paramA]
    all_goals first | exact const _ | exact pr_pair_neg hf1 | exact pr_pair_pos hf2
  · simp only [paramA, Pi.zero_apply]; exact const _
  · simp only [paramA, Pi.zero_apply]; exact const _
  · fin_cases j <;> simp [paramA]
    all_goals first | exact const _ | exact pr_mul_nat _ hf1 | exact pr_mul_nat _ hf2 | exact pr_mul_neg _ hf2

private theorem pr_paramB (S : Template) {f : ℕ → Fraction} (hf : Primrec f)
    (k : Fin 5) (j : Fin 14) :
    Primrec fun p => Nat.pair (paramB S (f p) k j).toNat (-(paramB S (f p) k j)).toNat := by
  have hf1 : Primrec fun p => (f p).1 := fst.comp hf
  have hf2 : Primrec fun p => (f p).2 := snd.comp hf
  fin_cases k
  · simp only [paramB, Pi.zero_apply]; exact const _
  · simp only [paramB, Pi.zero_apply]; exact const _
  · fin_cases j <;> simp [paramB]
    all_goals first | exact const _ | exact pr_pair_pos hf1 | exact pr_pair_pos hf2 | exact pr_pair_neg hf2
  · fin_cases j <;> simp [paramB]
    all_goals first | exact const _ | exact pr_pair_neg hf1 | exact pr_pair_pos hf2
  · fin_cases j <;> simp [paramB]
    all_goals first | exact const _ | exact pr_mul_neg _ hf2

private theorem pr_paramC (S : Template) {f : ℕ → Fraction} (hf : Primrec f) (k : Fin 5) :
    Primrec fun p => Nat.pair (paramC S (f p) k).toNat (-(paramC S (f p) k)).toNat := by
  have hf2 : Primrec fun p => (f p).2 := snd.comp hf
  fin_cases k
  · simp only [paramC]; exact const _
  · simp only [paramC]; exact const _
  · simp only [paramC]; exact const _
  · simp only [paramC]; exact const _
  · simp only [paramC]; exact pr_mul_nat _ hf2

theorem compileTemplate_pr (S : Template) {f : ℕ → Fraction} (hf : Primrec f) :
    Primrec fun p => compileTemplate S (f p) := by
  have hA : Primrec fun p => Coding.matrixCode (A_fn S (f p)) := by
    apply matrixCode_pr_of
    intro i
    by_cases hi : i.val < (fixedInt S).length
    · have hc : (fun p => Coding.vecCode (A_fn S (f p) i)) =
          fun _ => Coding.vecCode (fixedInt S)[i.val].1 := by
        funext p; simp [A_fn, hi]
      rw [hc]
      exact const _
    · apply vecCode_pr_of
      intro j
      have hsub : i.val - (fixedInt S).length < 5 := by omega
      have eqA : ∀ p, A_fn S (f p) i j = paramA S (f p) ⟨i.val - (fixedInt S).length, hsub⟩ j :=
        fun p => by simp [A_fn, hi]
      simp_rw [eqA]
      exact pr_paramA S hf ⟨i.val - (fixedInt S).length, hsub⟩ j
  have hB : Primrec fun p => Coding.matrixCode (B_fn S (f p)) := by
    apply matrixCode_pr_of
    intro i
    by_cases hi : i.val < (fixedInt S).length
    · have hc : (fun p => Coding.vecCode (B_fn S (f p) i)) =
          fun _ => Coding.vecCode (fixedInt S)[i.val].2.1 := by
        funext p; simp [B_fn, hi]
      rw [hc]
      exact const _
    · apply vecCode_pr_of
      intro j
      have hsub : i.val - (fixedInt S).length < 5 := by omega
      have eqB : ∀ p, B_fn S (f p) i j = paramB S (f p) ⟨i.val - (fixedInt S).length, hsub⟩ j :=
        fun p => by simp [B_fn, hi]
      simp_rw [eqB]
      exact pr_paramB S hf ⟨i.val - (fixedInt S).length, hsub⟩ j
  have hc : Primrec fun p => Coding.vecCode (c_fn S (f p)) := by
    apply vecCode_pr_of
    intro i
    by_cases hi : i.val < (fixedInt S).length
    · have hc' : ∀ p, c_fn S (f p) i = (fixedInt S)[i.val].2.2 := fun p => by
        simp [c_fn, hi]
      simp_rw [hc']
      exact const _
    · have hsub : i.val - (fixedInt S).length < 5 := by omega
      have eqc : ∀ p, c_fn S (f p) i = paramC S (f p) ⟨i.val - (fixedInt S).length, hsub⟩ :=
        fun p => by simp [c_fn, hi]
      simp_rw [eqc]
      exact pr_paramC S hf ⟨i.val - (fixedInt S).length, hsub⟩
  unfold compileTemplate Coding.encode
  exact ((const 14).pair ((const _).pair (hA.pair (hB.pair hc)))).pair (const _)

end PrimrecCompiler

/-! ## Exact step and reachable-edge correspondence across ℤ, ℚ, ℝ -/

theorem data_compile_start_iff (S : Template) (z : Fraction) (u : Reachable.State 14 ℝ) :
    u ∈ (FieldBounds.data (compileTemplate S z)).real.start ↔ u 13 = 0 := by
  change (∀ i : Fin 2, ((FieldBounds.data (compileTemplate S z)).h i : ℝ) ≤
    row (Transfer.up ((FieldBounds.data (compileTemplate S z)).G i)) u) ↔ u 13 = 0
  have h0 (i : Fin 2) : ((FieldBounds.data (compileTemplate S z)).h i : ℝ) = 0 := by
    change ((Coding.entry (Coding.vecCode h_init) i.val : ℤ) : ℝ) = 0
    have e : Coding.entry (Coding.vecCode h_init) i.val = Coding.vec 2 (Coding.vecCode h_init) i := rfl
    rw [e, Coding.vec_code]
    simp [h_init]
  have g0 (i : Fin 2) :
      Transfer.up ((FieldBounds.data (compileTemplate S z)).G i) = fun j => (G_init i j : ℝ) := by
    funext j
    change ((Coding.vec 14 (Coding.pick (Coding.matrixCode G_init) i.val) j : ℤ) : ℝ) = _
    rw [Coding.matrix_code]
  rw [Fin.forall_fin_two]
  simp only [h0, row_apply, g0]
  have sum1 : (∑ j : Fin 14, (G_init 0 j : ℝ) * u j) = u 13 := by
    simp [G_init, apply_ite (fun x : ℤ => (x : ℝ)), ite_mul]
  have sum2 : (∑ j : Fin 14, (G_init 1 j : ℝ) * u j) = -u 13 := by
    simp [G_init, apply_ite (fun x : ℤ => (x : ℝ)), ite_mul]
  change 0 ≤ (∑ j : Fin 14, (G_init 0 j : ℝ) * u j) ∧
    0 ≤ (∑ j : Fin 14, (G_init 1 j : ℝ) * u j) ↔ u 13 = 0
  rw [sum1, sum2]
  constructor
  · rintro ⟨a, b⟩
    linarith
  · intro h
    rw [h]
    norm_num

private theorem data_encode_A {n r s : ℕ} (A : Fin r → Vec n) (B : Fin r → Vec n) (c : Fin r → ℤ)
    (G : Fin s → Vec n) (h : Vec s) (i : Fin r) (j : Fin n) :
    (FieldBounds.data (Coding.encode A B c, s, Coding.matrixCode G, Coding.vecCode h)).A i j =
    (A i j : ℚ) := by
  change (Coding.vec n (Coding.pick (Coding.matrixCode A) i.val) j : ℚ) = _
  rw [Coding.matrix_code]

private theorem data_encode_B {n r s : ℕ} (A : Fin r → Vec n) (B : Fin r → Vec n) (c : Fin r → ℤ)
    (G : Fin s → Vec n) (h : Vec s) (i : Fin r) (j : Fin n) :
    (FieldBounds.data (Coding.encode A B c, s, Coding.matrixCode G, Coding.vecCode h)).B i j =
    (B i j : ℚ) := by
  change (Coding.vec n (Coding.pick (Coding.matrixCode B) i.val) j : ℚ) = _
  rw [Coding.matrix_code]

private theorem data_encode_c {n r s : ℕ} (A : Fin r → Vec n) (B : Fin r → Vec n) (c : Fin r → ℤ)
    (G : Fin s → Vec n) (h : Vec s) (i : Fin r) :
    (FieldBounds.data (Coding.encode A B c, s, Coding.matrixCode G, Coding.vecCode h)).c i =
    (c i : ℚ) := by
  change (Coding.vec r (Coding.vecCode c) i : ℚ) = _
  rw [Coding.vec_code]

theorem data_compile_step_iff (S : Template) {z : Fraction} (hz : 0 < z.2)
    (x y : Point 4) :
    (FieldBounds.data (compileTemplate S z)).real.step (coord x) (coord y) ↔
    SingleStart.Step S.model S.rows (vector z) S.readout 2 onR S.base x y := by
  let inst := compileTemplate S z
  have hA (i : Fin ((fixedInt S).length + 5)) :
      Transfer.up ((FieldBounds.data inst).A i) = fun j => (A_fn S z i j : ℝ) := by
    funext j
    simp only [Transfer.up, inst, compileTemplate,
      data_encode_A (A_fn S z) (B_fn S z) (c_fn S z) G_init h_init i j, Rat.cast_intCast]
  have hB (i : Fin ((fixedInt S).length + 5)) :
      Transfer.up ((FieldBounds.data inst).B i) = fun j => (B_fn S z i j : ℝ) := by
    funext j
    simp only [Transfer.up, inst, compileTemplate,
      data_encode_B (A_fn S z) (B_fn S z) (c_fn S z) G_init h_init i j, Rat.cast_intCast]
  have hc (i : Fin ((fixedInt S).length + 5)) :
      ((FieldBounds.data inst).c i : ℝ) = (c_fn S z i : ℝ) := by
    simp only [inst, compileTemplate,
      data_encode_c (A_fn S z) (B_fn S z) (c_fn S z) G_init h_init i, Rat.cast_intCast]
  have step_eq : (FieldBounds.data inst).real.step (coord x) (coord y) ↔
      (∀ r ∈ fixedIneqs S, r.holds (coord x) (coord y)) ∧
      (∀ i : Fin 5, (paramC S z i : ℝ) ≤
        (∑ j : Fin 14, (paramA S z i j : ℝ) * coord x j) +
        (∑ j : Fin 14, (paramB S z i j : ℝ) * coord y j)) := by
    change (∀ i : Fin ((fixedInt S).length + 5), ((FieldBounds.data inst).c i : ℝ) ≤
        row (Transfer.up ((FieldBounds.data inst).A i)) (coord x) +
        row (Transfer.up ((FieldBounds.data inst).B i)) (coord y)) ↔ _
    simp only [row_apply, hA, hB, hc]
    constructor
    · intro h
      constructor
      · intro r hr
        obtain ⟨idx, hidx, hr_eq⟩ := List.mem_iff_getElem.mp hr
        have hlen : idx < (fixedInt S).length := by simpa [fixedInt] using hidx
        have hi := h ⟨idx, by omega⟩
        simp only [A_fn, B_fn, c_fn, dif_pos hlen] at hi
        have hget : (fixedInt S)[idx] = r.toInt := by
          rw [← hr_eq]
          exact List.getElem_map _
        rw [hget] at hi
        exact (r.toInt_holds (coord x) (coord y)).mp hi
      · intro k
        have hi := h ⟨(fixedInt S).length + k.val, by omega⟩
        have hn : ¬ ((fixedInt S).length + k.val < (fixedInt S).length) := by omega
        simp only [A_fn, B_fn, c_fn, dif_neg hn] at hi
        have hk : (⟨(fixedInt S).length + k.val - (fixedInt S).length, by omega⟩ : Fin 5) = k := by
          ext; dsimp only; omega
        rwa [hk] at hi
    · rintro ⟨hfix, hpar⟩ ⟨i, hi⟩
      by_cases hlt : i < (fixedInt S).length
      · simp only [A_fn, B_fn, c_fn, dif_pos hlt]
        have hlt' : i < (fixedIneqs S).length := by simpa [fixedInt] using hlt
        let r := (fixedIneqs S)[i]'hlt'
        have hr : r.holds (coord x) (coord y) := hfix r (List.getElem_mem hlt')
        have hget : (fixedInt S)[i]'hlt = r.toInt := List.getElem_map _
        rw [hget]
        exact (Ineq.toInt_holds r (coord x) (coord y)).mpr hr
      · simp only [A_fn, B_fn, c_fn, dif_neg hlt]
        exact hpar ⟨i - (fixedInt S).length, by omega⟩
  rw [step_eq, fixedIneqs_holds, param_holds S hz]
  have vz := vector_val z
  constructor
  · rintro ⟨⟨⟨⟨hx1, hx2, hx3, hx4, hx5, hx6⟩, ⟨bx0, bp, bq, by0, by1, by3, bm0, bm1, bm2, bm3⟩⟩,
        ⟨⟨hy1, hy2, hy3, hy4, hy5, hy6⟩, ⟨cy0, cp, cq, cy0', cy1', cy3', cm0, cm1, cm2, cm3⟩⟩,
        ⟨sh, ss, sp, sq, saf⟩, ⟨wsrc, wdst, cd, cm⟩, low, tst⟩,
        ⟨by2, cy2, chg⟩⟩
    refine ⟨{
        source := ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, hx1, hx2, ⟨hx3, hx4⟩, hx5, hx6⟩
        target := ⟨⟨trivial, trivial, trivial, trivial, trivial⟩, hy1, hy2, ⟨hy3, hy4⟩, hy5, hy6⟩
        scale := sh
        reserve := ss
        flip := sp
        shrink := sq
        src := ⟨fun _ => trivial, fun _ => trivial⟩
        dst := ⟨fun _ => trivial, fun _ => trivial⟩
        data := ⟨wsrc, wdst, cd, cm, low, tst⟩
        charge := chg
        safety := saf },
      ⟨trivial, bx0, ?_⟩, ⟨trivial, cy0, ?_⟩⟩
    · intro j
      rcases j with b | ⟨b, k⟩
      · cases b <;> simp [residuals, bp, bq]
      · cases b
        · fin_cases k
          · simpa [residuals, vz.1] using by0
          · simpa [residuals, vz.2.1] using by1
          · exact by2
          · simpa [residuals, vz.2.2.2] using by3
        · fin_cases k
          · simpa [residuals, Signal.basis] using bm0
          · simpa [residuals, Signal.basis] using bm1
          · simpa [residuals, Signal.basis] using bm2
          · simpa [residuals, Signal.basis] using bm3
    · intro j
      rcases j with b | ⟨b, k⟩
      · cases b <;> simp [residuals, cp, cq]
      · cases b
        · fin_cases k
          · simpa [residuals, vz.1] using cy0'
          · simpa [residuals, vz.2.1] using cy1'
          · exact cy2
          · simpa [residuals, vz.2.2.2] using cy3'
        · fin_cases k
          · simpa [residuals, Signal.basis] using cm0
          · simpa [residuals, Signal.basis] using cm1
          · simpa [residuals, Signal.basis] using cm2
          · simpa [residuals, Signal.basis] using cm3
  · rintro ⟨⟨src, dst, sh, ss, sp, sq, _, _, dt, chg, saf⟩, ⟨_, bx0, bxr⟩, ⟨_, cy0, cyr⟩⟩
    exact ⟨⟨⟨⟨src.scale, src.reserve, src.phase.1, src.phase.2, src.budget, src.clock⟩,
          ⟨bx0, by simpa [residuals] using bxr (.inl false), by simpa [residuals] using bxr (.inl true),
          by simpa [residuals, vz.1] using bxr (.inr (false, 0)),
          by simpa [residuals, vz.2.1] using bxr (.inr (false, 1)),
          by simpa [residuals, vz.2.2.2] using bxr (.inr (false, 3)),
          by simpa [residuals, Signal.basis] using bxr (.inr (true, 0)),
          by simpa [residuals, Signal.basis] using bxr (.inr (true, 1)),
          by simpa [residuals, Signal.basis] using bxr (.inr (true, 2)),
          by simpa [residuals, Signal.basis] using bxr (.inr (true, 3))⟩⟩,
        ⟨⟨dst.scale, dst.reserve, dst.phase.1, dst.phase.2, dst.budget, dst.clock⟩,
          ⟨cy0, by simpa [residuals] using cyr (.inl false), by simpa [residuals] using cyr (.inl true),
          by simpa [residuals, vz.1] using cyr (.inr (false, 0)),
          by simpa [residuals, vz.2.1] using cyr (.inr (false, 1)),
          by simpa [residuals, vz.2.2.2] using cyr (.inr (false, 3)),
          by simpa [residuals, Signal.basis] using cyr (.inr (true, 0)),
          by simpa [residuals, Signal.basis] using cyr (.inr (true, 1)),
          by simpa [residuals, Signal.basis] using cyr (.inr (true, 2)),
          by simpa [residuals, Signal.basis] using cyr (.inr (true, 3))⟩⟩,
        ⟨sh, ss, sp, sq, saf⟩, ⟨dt.src, dt.dst, dt.data, dt.mass⟩, dt.lower, dt.tests⟩,
      ⟨by simpa [residuals] using bxr (.inr (false, 2)),
       by simpa [residuals] using cyr (.inr (false, 2)), chg⟩⟩

theorem domain_coords_iff (D : ℝ → Prop) (x : Point 4) :
    (D x.1.h ∧ D x.1.s ∧ D x.1.p ∧ D x.1.q ∧ D x.1.c) ∧ Allowed D x.1.y ∧ D x.2 ↔
    ∀ i : Fin 14, D (coord x i) := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, ⟨a1, a2⟩, b⟩ i
    fin_cases i <;> simp only [coord]
    all_goals first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact b | exact a1 _ | exact a2 _
  · intro h
    refine ⟨⟨h 0, h 1, h 2, h 3, h 4⟩, ⟨fun k => ?_, fun k => ?_⟩, h 13⟩
    · rw [← coord_y1]; exact h _
    · rw [← coord_y2]; exact h _

theorem step_domain_iff (S : Template) (z : Fraction) (D : ℝ → Prop) (x y : Point 4) :
    SingleStart.Step S.model S.rows (vector z) S.readout 2 D S.base x y ↔
    (∀ i, D (coord x i)) ∧ (∀ i, D (coord y i)) ∧
    SingleStart.Step S.model S.rows (vector z) S.readout 2 onR S.base x y := by
  constructor
  · rintro ⟨hlin, hx, hy⟩
    have dx := (domain_coords_iff D x).mp ⟨hlin.source.domain, hlin.src, hx.1⟩
    have dy := (domain_coords_iff D y).mp ⟨hlin.target.domain, hlin.dst, hy.1⟩
    refine ⟨dx, dy, ⟨⟨⟨⟨trivial, trivial, trivial, trivial, trivial⟩,
        hlin.source.scale, hlin.source.reserve, hlin.source.phase, hlin.source.budget, hlin.source.clock⟩,
      ⟨⟨trivial, trivial, trivial, trivial, trivial⟩,
        hlin.target.scale, hlin.target.reserve, hlin.target.phase, hlin.target.budget, hlin.target.clock⟩,
      hlin.scale, hlin.reserve, hlin.flip, hlin.shrink,
      ⟨fun _ => trivial, fun _ => trivial⟩, ⟨fun _ => trivial, fun _ => trivial⟩,
      hlin.data, hlin.charge, hlin.safety⟩, ⟨trivial, hx.2⟩, ⟨trivial, hy.2⟩⟩⟩
  · rintro ⟨dx, dy, hlin, hx, hy⟩
    have ddx := (domain_coords_iff D x).mpr dx
    have ddy := (domain_coords_iff D y).mpr dy
    refine ⟨⟨⟨ddx.1, hlin.source.scale, hlin.source.reserve, hlin.source.phase,
        hlin.source.budget, hlin.source.clock⟩,
      ⟨ddy.1, hlin.target.scale, hlin.target.reserve, hlin.target.phase,
        hlin.target.budget, hlin.target.clock⟩,
      hlin.scale, hlin.reserve, hlin.flip, hlin.shrink, ddx.2.1, ddy.2.1,
      hlin.data, hlin.charge, hlin.safety⟩, ⟨ddx.2.2, hx.2⟩, ⟨ddy.2.2, hy.2⟩⟩

private theorem seen_iff_layer_R (S : Template) {z : Fraction} (hz : 0 < z.2) (x : Point 4) :
    Seen S.model S.rows (vector z) S.readout 2 onR S.base x ↔
    ∃ t, coord x ∈ Reachable.layer (FieldBounds.data (compileTemplate S z)).real.step
      (FieldBounds.data (compileTemplate S z)).real.start t := by
  constructor
  · intro hs
    induction hs with
    | @start w hw =>
      refine ⟨0, ?_⟩
      exact (data_compile_start_iff S z (coord w)).mpr hw
    | @next w u _ hstep ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t + 1, coord w, ht, ?_⟩
      exact (data_compile_step_iff S hz w u).mpr hstep
  · rintro ⟨t, ht⟩
    induction t generalizing x with
    | zero =>
      exact .start ((data_compile_start_iff S z (coord x)).mp ht)
    | succ t ih =>
      obtain ⟨u, hu, e⟩ := ht
      have he : u = coord (uncoord u) := (coord_uncoord u).symm
      rw [he] at hu e
      exact (ih (uncoord u) hu).next ((data_compile_step_iff S hz (uncoord u) x).mp e)

theorem compileTemplate_reachR (S : Template) {z : Fraction} (hz : 0 < z.2) (x y : Point 4) :
    (FieldBounds.data (compileTemplate S z)).real.reach (coord x) (coord y) ↔
    S.edge onR z x y := by
  change ((∃ t, coord x ∈ Reachable.layer (FieldBounds.data (compileTemplate S z)).real.step
      (FieldBounds.data (compileTemplate S z)).real.start t) ∧
    (FieldBounds.data (compileTemplate S z)).real.step (coord x) (coord y)) ↔
    (Seen S.model S.rows (vector z) S.readout 2 onR S.base x ∧
     SingleStart.Step S.model S.rows (vector z) S.readout 2 onR S.base x y)
  rw [seen_iff_layer_R S hz x, data_compile_step_iff S hz x y]

private theorem data_compile_startQ_iff (S : Template) (z : Fraction)
    (u : Reachable.State 14 ℚ) :
    u ∈ (FieldBounds.data (compileTemplate S z)).start ↔ u 13 = 0 := by
  have h : u ∈ (FieldBounds.data (compileTemplate S z)).start ↔
      Transfer.up u ∈ (FieldBounds.data (compileTemplate S z)).real.start := by
    constructor
    · exact fun hu => (FieldBounds.data (compileTemplate S z)).start_up hu
    · intro hu i
      have h' := hu i
      change ((FieldBounds.data (compileTemplate S z)).h i : ℝ) ≤
        row (Transfer.up ((FieldBounds.data (compileTemplate S z)).G i)) (Transfer.up u) at h'
      rw [Transfer.row_up] at h'
      exact_mod_cast h'
  rw [h, data_compile_start_iff]
  exact ⟨fun hu => Rat.cast_eq_zero.mp hu, fun hu => by simp [Transfer.up, hu]⟩

private theorem data_compile_stepQ_iff (S : Template) {z : Fraction} (hz : 0 < z.2)
    (u v : Reachable.State 14 ℚ) :
    (FieldBounds.data (compileTemplate S z)).step u v ↔
    SingleStart.Step S.model S.rows (vector z) S.readout 2 onQ S.base
      (uncoord (Transfer.up u)) (uncoord (Transfer.up v)) := by
  have hs : (FieldBounds.data (compileTemplate S z)).step u v ↔
      (FieldBounds.data (compileTemplate S z)).real.step (Transfer.up u) (Transfer.up v) := by
    constructor
    · exact fun h => (FieldBounds.data (compileTemplate S z)).step_up h
    · intro h i
      have h' := h i
      change ((FieldBounds.data (compileTemplate S z)).c i : ℝ) ≤
        row (Transfer.up ((FieldBounds.data (compileTemplate S z)).A i)) (Transfer.up u) +
        row (Transfer.up ((FieldBounds.data (compileTemplate S z)).B i)) (Transfer.up v) at h'
      rw [Transfer.row_up, Transfer.row_up, ← Rat.cast_add] at h'
      exact_mod_cast h'
  rw [hs]
  have e1 : Transfer.up u = coord (uncoord (Transfer.up u)) := (coord_uncoord (Transfer.up u)).symm
  have e2 : Transfer.up v = coord (uncoord (Transfer.up v)) := (coord_uncoord (Transfer.up v)).symm
  conv_lhs => rw [e1, e2]
  rw [data_compile_step_iff S hz, step_domain_iff S z onQ]
  have du : ∀ i : Fin 14, onQ (coord (uncoord (Transfer.up u)) i) := fun i => by
    rw [coord_uncoord]; exact ⟨u i, rfl⟩
  have dv : ∀ i : Fin 14, onQ (coord (uncoord (Transfer.up v)) i) := fun i => by
    rw [coord_uncoord]; exact ⟨v i, rfl⟩
  exact ⟨fun h => ⟨du, dv, h⟩, fun h => h.2.2⟩

private theorem seenQ_to_layer (S : Template) {z : Fraction} (hz : 0 < z.2)
    {x : Point 4} (hx : Seen S.model S.rows (vector z) S.readout 2 onQ S.base x)
    (dx : ∀ i, onQ (coord x i)) :
    ∃ u : Reachable.State 14 ℚ, coord x = Transfer.up u ∧
      ∃ t, u ∈ Reachable.layer (FieldBounds.data (compileTemplate S z)).step
        (FieldBounds.data (compileTemplate S z)).start t := by
  induction hx with
  | @start w hw =>
    choose u hu using dx
    refine ⟨u, funext hu, 0, ?_⟩
    change u ∈ (FieldBounds.data (compileTemplate S z)).start
    rw [data_compile_startQ_iff]
    have h13 : (u 13 : ℝ) = 0 := by rw [← hu 13]; exact hw
    exact Rat.cast_eq_zero.mp h13
  | @next w y _ hstep ih =>
    have dw := ((step_domain_iff S z onQ w y).mp hstep).1
    obtain ⟨uw, hw, t, hlayer⟩ := ih dw
    choose uy hy using dx
    refine ⟨uy, funext hy, t + 1, uw, hlayer, ?_⟩
    rw [data_compile_stepQ_iff S hz]
    have e1 : uncoord (Transfer.up uw) = w := by rw [← hw, uncoord_coord]
    have e2 : uncoord (Transfer.up uy) = y := by
      have hhy : coord y = Transfer.up uy := funext hy
      rw [← hhy, uncoord_coord]
    rwa [e1, e2]

private theorem layerQ_to_seen (S : Template) {z : Fraction} (hz : 0 < z.2)
    {t : ℕ} {u : Reachable.State 14 ℚ}
    (hu : u ∈ Reachable.layer (FieldBounds.data (compileTemplate S z)).step
      (FieldBounds.data (compileTemplate S z)).start t) :
    Seen S.model S.rows (vector z) S.readout 2 onQ S.base (uncoord (Transfer.up u)) := by
  induction t generalizing u with
  | zero =>
    apply Seen.start
    dsimp only [uncoord, Transfer.up]
    rw [(data_compile_startQ_iff S z u).mp hu, Rat.cast_zero]
  | succ t ih =>
    obtain ⟨w, hw, e⟩ := hu
    exact (ih hw).next ((data_compile_stepQ_iff S hz w u).mp e)

theorem compileTemplate_reachQ (S : Template) {z : Fraction} (hz : 0 < z.2)
    (u v : Reachable.State 14 ℚ) :
    (FieldBounds.data (compileTemplate S z)).reach u v ↔
    S.edge onQ z (uncoord (Transfer.up u)) (uncoord (Transfer.up v)) := by
  constructor
  · rintro ⟨⟨t, ht⟩, e⟩
    exact ⟨layerQ_to_seen S hz ht, (data_compile_stepQ_iff S hz u v).mp e⟩
  · rintro ⟨hs, hstep⟩
    have du := ((step_domain_iff S z onQ _ _).mp hstep).1
    obtain ⟨u', hu', t, hl⟩ := seenQ_to_layer S hz hs du
    have eq_u : u' = u := by
      funext i
      have h := congrFun hu' i
      rw [coord_uncoord] at h
      exact Rat.cast_inj.mp h.symm
    rw [← eq_u]
    exact ⟨⟨t, hl⟩, (data_compile_stepQ_iff S hz u' v).mpr (by rwa [eq_u])⟩

theorem edgeQ_coord_iff (S : Template) {z : Fraction} (hz : 0 < z.2) (x y : Point 4) :
    S.edge onQ z x y ↔
    ∃ u v : Reachable.State 14 ℚ,
      coord x = Transfer.up u ∧ coord y = Transfer.up v ∧
      (FieldBounds.data (compileTemplate S z)).reach u v := by
  constructor
  · rintro ⟨hs, hstep⟩
    obtain ⟨dx, dy, _⟩ := (step_domain_iff S z onQ x y).mp hstep
    choose u hu using dx
    choose v hv using dy
    refine ⟨u, v, funext hu, funext hv, ?_⟩
    rw [compileTemplate_reachQ S hz]
    have e1 : uncoord (Transfer.up u) = x := by
      have hh : coord x = Transfer.up u := funext hu
      rw [← hh, uncoord_coord]
    have e2 : uncoord (Transfer.up v) = y := by
      have hh : coord y = Transfer.up v := funext hv
      rw [← hh, uncoord_coord]
    rw [e1, e2]
    exact ⟨hs, hstep⟩
  · rintro ⟨u, v, hx, hy, r⟩
    have e1 : x = uncoord (Transfer.up u) := by rw [← hx, uncoord_coord]
    have e2 : y = uncoord (Transfer.up v) := by rw [← hy, uncoord_coord]
    rw [e1, e2]
    exact (compileTemplate_reachQ S hz u v).mp r

private theorem initialZ_iff (S : Template) (z : Fraction) (u : Vec 14) :
    u ∈ Integral.start (Coding.system (ReachableBounds.initial (compileTemplate S z))) ↔
    u 13 = 0 := by
  rw [Reachable.start_liftR_iff, data_compile_start_iff]
  exact ⟨fun h => Int.cast_eq_zero.mp h, fun h => by simp [Reachable.liftR, h]⟩

private theorem stepZ_iff (S : Template) {z : Fraction} (hz : 0 < z.2) (u v : Vec 14) :
    (Coding.system (compileTemplate S z).1).Step u v ↔
    SingleStart.Step S.model S.rows (vector z) S.readout 2 onZ S.base
      (uncoord (liftInt u)) (uncoord (liftInt v)) := by
  rw [Reachable.step_liftR_iff]
  have e1 : Reachable.liftR u = coord (uncoord (liftInt u)) := (coord_uncoord (liftInt u)).symm
  have e2 : Reachable.liftR v = coord (uncoord (liftInt v)) := (coord_uncoord (liftInt v)).symm
  change (FieldBounds.data (compileTemplate S z)).real.step (Reachable.liftR u) (Reachable.liftR v) ↔ _
  rw [e1, e2, data_compile_step_iff S hz, step_domain_iff S z onZ]
  have du : ∀ i : Fin 14, onZ (coord (uncoord (liftInt u)) i) := fun i => by
    rw [coord_uncoord]; exact ⟨u i, rfl⟩
  have dv : ∀ i : Fin 14, onZ (coord (uncoord (liftInt v)) i) := fun i => by
    rw [coord_uncoord]; exact ⟨v i, rfl⟩
  exact ⟨fun h => ⟨du, dv, h⟩, fun h => h.2.2⟩

private theorem seenZ_to_layer (S : Template) {z : Fraction} (hz : 0 < z.2)
    {x : Point 4} (hx : Seen S.model S.rows (vector z) S.readout 2 onZ S.base x)
    (dx : ∀ i, onZ (coord x i)) :
    ∃ u : Vec 14, coord x = liftInt u ∧
      ∃ t, u ∈ Reachable.layer (Coding.system (compileTemplate S z).1).Step
        (Integral.start (Coding.system (ReachableBounds.initial (compileTemplate S z)))) t := by
  induction hx with
  | @start w hw =>
    choose u hu using dx
    refine ⟨u, funext hu, 0, ?_⟩
    change u ∈ Integral.start (Coding.system (ReachableBounds.initial (compileTemplate S z)))
    rw [initialZ_iff]
    have h13 : (u 13 : ℝ) = 0 := by rw [← hu 13]; exact hw
    exact Int.cast_eq_zero.mp h13
  | @next w y _ hstep ih =>
    have dw := ((step_domain_iff S z onZ w y).mp hstep).1
    obtain ⟨uw, hw, t, hlayer⟩ := ih dw
    choose uy hy using dx
    refine ⟨uy, funext hy, t + 1, uw, hlayer, ?_⟩
    rw [stepZ_iff S hz]
    have e1 : uncoord (liftInt uw) = w := by rw [← hw, uncoord_coord]
    have e2 : uncoord (liftInt uy) = y := by
      have hhy : coord y = liftInt uy := funext hy
      rw [← hhy, uncoord_coord]
    rwa [e1, e2]

private theorem layerZ_to_seen (S : Template) {z : Fraction} (hz : 0 < z.2)
    {t : ℕ} {u : Vec 14}
    (hu : u ∈ Reachable.layer (Coding.system (compileTemplate S z).1).Step
      (Integral.start (Coding.system (ReachableBounds.initial (compileTemplate S z)))) t) :
    Seen S.model S.rows (vector z) S.readout 2 onZ S.base (uncoord (liftInt u)) := by
  induction t generalizing u with
  | zero =>
    apply Seen.start
    dsimp only [uncoord, liftInt]
    rw [(initialZ_iff S z u).mp hu, Int.cast_zero]
  | succ t ih =>
    obtain ⟨w, hw, e⟩ := hu
    exact (ih hw).next ((stepZ_iff S hz w u).mp e)

theorem compileTemplate_reachZ (S : Template) {z : Fraction} (hz : 0 < z.2) (u v : Vec 14) :
    ReachableBounds.Edge (compileTemplate S z) u v ↔
    S.edge onZ z (uncoord (liftInt u)) (uncoord (liftInt v)) := by
  rw [Reachable.edge_eq_integral_reach]
  constructor
  · rintro ⟨⟨t, ht⟩, e⟩
    exact ⟨layerZ_to_seen S hz ht, (stepZ_iff S hz u v).mp e⟩
  · rintro ⟨hs, hstep⟩
    have du := ((step_domain_iff S z onZ _ _).mp hstep).1
    obtain ⟨u', hu', t, hl⟩ := seenZ_to_layer S hz hs du
    have eq_u : u' = u := by
      funext i
      have h := congrFun hu' i
      rw [coord_uncoord] at h
      exact Int.cast_inj.mp h.symm
    rw [← eq_u]
    exact ⟨⟨t, hl⟩, (stepZ_iff S hz u' v).mpr (by rwa [eq_u])⟩

theorem edgeZ_coord_iff (S : Template) {z : Fraction} (hz : 0 < z.2) (x y : Point 4) :
    S.edge onZ z x y ↔
    ∃ u v : Vec 14,
      coord x = liftInt u ∧ coord y = liftInt v ∧ ReachableBounds.Edge (compileTemplate S z) u v := by
  constructor
  · rintro ⟨hs, hstep⟩
    obtain ⟨dx, dy, _⟩ := (step_domain_iff S z onZ x y).mp hstep
    choose u hu using dx
    choose v hv using dy
    refine ⟨u, v, funext hu, funext hv, ?_⟩
    rw [compileTemplate_reachZ S hz]
    have e1 : uncoord (liftInt u) = x := by
      have hh : coord x = liftInt u := funext hu
      rw [← hh, uncoord_coord]
    have e2 : uncoord (liftInt v) = y := by
      have hh : coord y = liftInt v := funext hv
      rw [← hh, uncoord_coord]
    rw [e1, e2]
    exact ⟨hs, hstep⟩
  · rintro ⟨u, v, hx, hy, r⟩
    have e1 : x = uncoord (liftInt u) := by rw [← hx, uncoord_coord]
    have e2 : y = uncoord (liftInt v) := by rw [← hy, uncoord_coord]
    rw [e1, e2]
    exact (compileTemplate_reachZ S hz u v).mp r

theorem compileTemplate_terminates (S : Template) (p : ℕ) (z : Fraction)
    (h : OutputRows.Instance S p z) : TerminatesRaw (compileTemplate S z) := by
  apply terminatesRaw_of_terminatesR
  intro w hw run
  have hz := h.positive
  have term := (h.correct onR (.inr (.inr rfl))).terminates
  let u : ℕ → Point 4 := fun t => uncoord (w t)
  have hu0 : (u 0).2 = 0 := (data_compile_start_iff S z (w 0)).mp hw
  have hsteps : ∀ t, S.edge onR z (u t) (u (t + 1)) := by
    intro t
    induction t with
    | zero =>
      rw [← compileTemplate_reachR S hz, coord_uncoord, coord_uncoord]
      exact ⟨⟨0, hw⟩, run 0⟩
    | succ t ih =>
      rw [← compileTemplate_reachR S hz, coord_uncoord, coord_uncoord]
      refine ⟨?_, run (t + 1)⟩
      have hs : Seen S.model S.rows (vector z) S.readout 2 onR S.base (u (t + 1)) :=
        ih.1.next ih.2
      exact (seen_iff_layer_R S hz (u (t + 1))).mp hs |> fun ⟨k, hk⟩ => ⟨k, by rwa [coord_uncoord] at hk⟩
  exact term u hu0 hsteps

/-! ## Bridging `Verify`, `AtDepth`, and `SomeDepth` across all three domains -/

def clockCandidate : Candidate :=
  (Coding.matrixCode (fun (_ : Fin 1) (j : Fin 14) => if j = 4 then 1 else 0),
   Coding.vecCode (0 : Vec 1), 0)

theorem clockCandidate_evalZ (u : Vec 14) :
    (ReachableBounds.tuple 14 0 clockCandidate 0).eval u = (u 4 : ℚ) := by
  simp only [ReachableBounds.tuple, ReachableBounds.denom, Nat.cast_zero, zero_add, div_one,
    Ranking.Affine.eval, DepthUpper.decode, clockCandidate]
  have hcoeff : ∀ j : Fin 14,
      Coding.vec 14 (Coding.pick (Coding.matrixCode
        (fun (_ : Fin 1) (j : Fin 14) => if j = 4 then (1 : ℤ) else 0)) 0) j =
      if j = 4 then 1 else 0 := by
    intro j
    have hm := Coding.matrix_code
      (fun (_ : Fin 1) (j : Fin 14) => if j = 4 then (1 : ℤ) else 0) 0
    exact congrFun hm j
  have hconst : Coding.entry (Coding.vecCode (0 : Vec 1)) 0 = 0 := by
    have e : Coding.entry (Coding.vecCode (0 : Vec 1)) 0 =
        Coding.vec 1 (Coding.vecCode (0 : Vec 1)) 0 := rfl
    rw [e, Coding.vec_code]
    rfl
  change ((0 : ℤ) : ℚ) + ∑ j : Fin 14,
    ((Coding.vec 14 (Coding.pick (Coding.matrixCode
      (fun (_ : Fin 1) (j : Fin 14) => if j = 4 then (1 : ℤ) else 0)) 0) j : ℤ) : ℚ) * (u j : ℚ) =
    (u 4 : ℚ)
  simp only [hcoeff, Int.cast_zero, zero_add, apply_ite (fun x : ℤ => (x : ℚ)), Int.cast_one,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem clockCandidate_evalQ :
    FieldBounds.slope 14 clockCandidate 0 = (fun j : Fin 14 => if j = 4 then 1 else 0) ∧
    FieldBounds.intercept clockCandidate 0 = 0 := by
  constructor
  · funext j
    simp only [FieldBounds.slope, FieldBounds.point, ReachableBounds.denom, clockCandidate,
      Nat.cast_zero, zero_add, div_one]
    have hm := Coding.matrix_code
      (fun (_ : Fin 1) (j : Fin 14) => if j = 4 then (1 : ℤ) else 0) (0 : Fin 1)
    simp only [Fin.val_zero] at hm
    have hmj := congrFun hm j
    change (Coding.vec 14 (Coding.pick (Coding.matrixCode
      (fun (_ : Fin 1) (j : Fin 14) => if j = 4 then (1 : ℤ) else 0)) 0) j : ℚ) = _
    rw [hmj]
    split <;> simp
  · simp only [FieldBounds.intercept, ReachableBounds.denom, clockCandidate,
      Nat.cast_zero, zero_add, div_one]
    have e : Coding.entry (Coding.vecCode (0 : Vec 1)) 0 =
        Coding.vec 1 (Coding.vecCode (0 : Vec 1)) 0 := rfl
    rw [e, Coding.vec_code]
    simp

theorem verify_bridge (S : Template) {z : Fraction} (hz : 0 < z.2) :
    (OutputRank.Verify (S.edge onZ z) ↔
      ReachableBounds.Verified (compileTemplate S z) 0 clockCandidate) ∧
    (OutputRank.Verify (S.edge onQ z) ↔
      FieldBounds.Verified (compileTemplate S z) 0 clockCandidate) ∧
    (OutputRank.Verify (S.edge onR z) ↔
      FieldBounds.VerifiedReal (compileTemplate S z) 0 clockCandidate) := by
  obtain ⟨hs, hi⟩ := clockCandidate_evalQ
  have hQ_row (u : Reachable.State 14 ℚ) :
      Transfer.ratRows (FieldBounds.slope 14 clockCandidate) 0 u +
        FieldBounds.intercept clockCandidate 0 = u 4 := by
    simp [Transfer.ratRows, row_apply, hs, hi, ite_mul]
  have hR_row (u : Reachable.State 14 ℝ) :
      Transfer.realRows (FieldBounds.slope 14 clockCandidate) 0 u +
        Transfer.realRhs (FieldBounds.intercept clockCandidate) 0 = u 4 := by
    simp [Transfer.realRows, Transfer.realRhs, Transfer.up, row_apply, hs, hi,
      apply_ite (fun q : ℚ => (q : ℝ)), ite_mul]
  refine ⟨?_, ?_, ?_⟩
  · rw [OutputRank.verify_iff]
    constructor
    · intro h u v e
      let u14 : Vec 14 := u
      let v14 : Vec 14 := v
      have e' := (compileTemplate_reachZ S hz u14 v14).mp e
      obtain ⟨h0, h1⟩ := h _ _ e'
      have cu : (uncoord (liftInt u14)).1.c = (u14 4 : ℝ) := rfl
      have cv : (uncoord (liftInt v14)).1.c = (v14 4 : ℝ) := rfl
      rw [cu] at h0
      rw [cu, cv] at h1
      refine ⟨0, ?_, fun j hj => (Fin.not_lt_zero j hj).elim, fun j _ => ?_⟩
      · change 0 ≤ (ReachableBounds.tuple 14 0 clockCandidate 0).eval u14
        rw [clockCandidate_evalZ u14]; exact_mod_cast h0
      · rw [Fin.eq_zero j]
        change 1 ≤ (ReachableBounds.tuple 14 0 clockCandidate 0).eval u14 -
            (ReachableBounds.tuple 14 0 clockCandidate 0).eval v14
        rw [clockCandidate_evalZ u14, clockCandidate_evalZ v14]; exact_mod_cast h1
    · intro h x y e
      obtain ⟨u, v, hx, hy, e'⟩ := (edgeZ_coord_iff S hz x y).mp e
      obtain ⟨i, h0, _, h1⟩ := h u v e'
      rw [Fin.eq_zero i] at h0 h1
      have hd := h1 0 le_rfl
      change 0 ≤ (ReachableBounds.tuple 14 0 clockCandidate 0).eval u at h0
      change 1 ≤ (ReachableBounds.tuple 14 0 clockCandidate 0).eval u -
          (ReachableBounds.tuple 14 0 clockCandidate 0).eval v at hd
      rw [clockCandidate_evalZ u] at h0
      rw [clockCandidate_evalZ u, clockCandidate_evalZ v] at hd
      have cx : x.1.c = (u 4 : ℝ) := congrFun hx 4
      have cy : y.1.c = (v 4 : ℝ) := congrFun hy 4
      rw [cx, cy]
      exact ⟨by exact_mod_cast h0, by exact_mod_cast hd⟩
  · rw [OutputRank.verify_iff]
    constructor
    · intro h u v e
      let u14 : Reachable.State 14 ℚ := u
      let v14 : Reachable.State 14 ℚ := v
      have e' := (compileTemplate_reachQ S hz u14 v14).mp e
      obtain ⟨h0, h1⟩ := h _ _ e'
      have cu : (uncoord (Transfer.up u14)).1.c = (u14 4 : ℝ) := rfl
      have cv : (uncoord (Transfer.up v14)).1.c = (v14 4 : ℝ) := rfl
      rw [cu] at h0
      rw [cu, cv] at h1
      refine ⟨0, by decide, ?_, fun j hj => (Nat.not_lt_zero j hj).elim, fun j hj => ?_⟩
      · change 0 ≤ Transfer.ratRows (FieldBounds.slope 14 clockCandidate) 0 u14 +
            FieldBounds.intercept clockCandidate 0
        rw [hQ_row u14]; exact_mod_cast h0
      · have jz : j = 0 := by omega
        subst jz
        have h0' := hQ_row u14
        have h1' := hQ_row v14
        simp only [hi, add_zero] at h0' h1'
        change 1 ≤ Transfer.ratRows (FieldBounds.slope 14 clockCandidate) 0 u14 -
            Transfer.ratRows (FieldBounds.slope 14 clockCandidate) 0 v14
        rw [h0', h1']
        exact_mod_cast h1
    · intro h x y e
      obtain ⟨u, v, hx, hy, e'⟩ := (edgeQ_coord_iff S hz x y).mp e
      obtain ⟨i, hi', h0, _, h1⟩ := h u v e'
      have iz : i = 0 := by omega
      subst iz
      have hd := h1 0 le_rfl
      have h0' := hQ_row u
      have h1' := hQ_row v
      simp only [hi, add_zero] at h0' h1'
      change 0 ≤ Transfer.ratRows (FieldBounds.slope 14 clockCandidate) 0 u +
          FieldBounds.intercept clockCandidate 0 at h0
      change 1 ≤ Transfer.ratRows (FieldBounds.slope 14 clockCandidate) 0 u -
          Transfer.ratRows (FieldBounds.slope 14 clockCandidate) 0 v at hd
      rw [hQ_row] at h0
      rw [h0', h1'] at hd
      have cx : x.1.c = (u 4 : ℝ) := congrFun hx 4
      have cy : y.1.c = (v 4 : ℝ) := congrFun hy 4
      rw [cx, cy]
      exact ⟨by exact_mod_cast h0, by exact_mod_cast hd⟩
  · rw [OutputRank.verify_iff]
    constructor
    · intro h x y e
      let x14 : Reachable.State 14 ℝ := x
      let y14 : Reachable.State 14 ℝ := y
      have e' := (compileTemplate_reachR S hz (uncoord x14) (uncoord y14)).mp
        (by rwa [coord_uncoord, coord_uncoord])
      obtain ⟨h0, h1⟩ := h _ _ e'
      have cx : (uncoord x14).1.c = x14 4 := rfl
      have cy : (uncoord y14).1.c = y14 4 := rfl
      rw [cx] at h0
      rw [cx, cy] at h1
      refine ⟨0, by decide, ?_, fun j hj => (Nat.not_lt_zero j hj).elim, fun j hj => ?_⟩
      · change 0 ≤ Transfer.realRows (FieldBounds.slope 14 clockCandidate) 0 x14 +
            Transfer.realRhs (FieldBounds.intercept clockCandidate) 0
        rw [hR_row x14]; exact h0
      · have jz : j = 0 := by omega
        subst jz
        have hx := hR_row x14
        have hy := hR_row y14
        simp only [Transfer.realRhs, hi, Rat.cast_zero, add_zero] at hx hy
        change 1 ≤ Transfer.realRows (FieldBounds.slope 14 clockCandidate) 0 x14 -
            Transfer.realRows (FieldBounds.slope 14 clockCandidate) 0 y14
        rw [hx, hy]
        exact h1
    · intro h x y e
      have e' := (compileTemplate_reachR S hz x y).mpr e
      obtain ⟨i, hi', h0, _, h1⟩ := h _ _ e'
      have iz : i = 0 := by omega
      subst iz
      have hd := h1 0 le_rfl
      have hx := hR_row (coord x)
      have hy := hR_row (coord y)
      simp only [Transfer.realRhs, hi, Rat.cast_zero, add_zero] at hx hy
      change 0 ≤ Transfer.realRows (FieldBounds.slope 14 clockCandidate) 0 (coord x) +
          Transfer.realRhs (FieldBounds.intercept clockCandidate) 0 at h0
      change 1 ≤ Transfer.realRows (FieldBounds.slope 14 clockCandidate) 0 (coord x) -
          Transfer.realRows (FieldBounds.slope 14 clockCandidate) 0 (coord y) at hd
      rw [hR_row] at h0
      rw [hx, hy] at hd
      exact ⟨h0, hd⟩

def coeffOfForm (f : Form) : Fin 14 → ℚ :=
  ![f.h, f.s, f.p, f.q, f.c,
    f.left 0, f.left 1, f.left 2, f.left 3,
    f.right 0, f.right 1, f.right 2, f.right 3, f.b]

def formOfAffine (c : Fin 14 → ℚ) (b : ℚ) : Form where
  h := c 0
  s := c 1
  left := ![c 5, c 6, c 7, c 8]
  right := ![c 9, c 10, c 11, c 12]
  p := c 2
  q := c 3
  c := c 4
  b := c 13
  constant := b

private theorem sum_14 (f : Fin 14 → ℝ) :
    ∑ j : Fin 14, f j =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11 + f 12 + f 13 := by
  simp [Fin.sum_univ_succ]
  ring

private theorem sum_4 (f : Fin 4 → ℝ) :
    ∑ j : Fin 4, f j = f 0 + f 1 + f 2 + f 3 := by
  simp [Fin.sum_univ_succ]
  ring

private theorem form_eval_coord (f : Form) (x : Point 4) :
    f.eval x = (f.constant : ℝ) + ∑ j : Fin 14, (coeffOfForm f j : ℝ) * coord x j := by
  rw [sum_14]
  simp only [Form.eval, Form.fixed, sum_4]
  have f0 : coeffOfForm f 0 = f.h := rfl
  have f1 : coeffOfForm f 1 = f.s := rfl
  have f2 : coeffOfForm f 2 = f.p := rfl
  have f3 : coeffOfForm f 3 = f.q := rfl
  have f4 : coeffOfForm f 4 = f.c := rfl
  have f5 : coeffOfForm f 5 = f.left 0 := rfl
  have f6 : coeffOfForm f 6 = f.left 1 := rfl
  have f7 : coeffOfForm f 7 = f.left 2 := rfl
  have f8 : coeffOfForm f 8 = f.left 3 := rfl
  have f9 : coeffOfForm f 9 = f.right 0 := rfl
  have f10 : coeffOfForm f 10 = f.right 1 := rfl
  have f11 : coeffOfForm f 11 = f.right 2 := rfl
  have f12 : coeffOfForm f 12 = f.right 3 := rfl
  have f13 : coeffOfForm f 13 = f.b := rfl
  have c0 : coord x 0 = x.1.h := rfl
  have c1 : coord x 1 = x.1.s := rfl
  have c2 : coord x 2 = x.1.p := rfl
  have c3 : coord x 3 = x.1.q := rfl
  have c4 : coord x 4 = x.1.c := rfl
  have c5 : coord x 5 = x.1.y.1 0 := rfl
  have c6 : coord x 6 = x.1.y.1 1 := rfl
  have c7 : coord x 7 = x.1.y.1 2 := rfl
  have c8 : coord x 8 = x.1.y.1 3 := rfl
  have c9 : coord x 9 = x.1.y.2 0 := rfl
  have c10 : coord x 10 = x.1.y.2 1 := rfl
  have c11 : coord x 11 = x.1.y.2 2 := rfl
  have c12 : coord x 12 = x.1.y.2 3 := rfl
  have c13 : coord x 13 = x.2 := rfl
  rw [f0, f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13,
    c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]
  ring

private theorem formOfAffine_eval (c : Fin 14 → ℚ) (b : ℚ) (x : Point 4) :
    (formOfAffine c b).eval x = (b : ℝ) + ∑ j : Fin 14, (c j : ℝ) * coord x j := by
  rw [sum_14]
  simp only [formOfAffine, Form.eval, Form.fixed, sum_4]
  have l0 : (![c 5, c 6, c 7, c 8] : Fin 4 → ℚ) 0 = c 5 := rfl
  have l1 : (![c 5, c 6, c 7, c 8] : Fin 4 → ℚ) 1 = c 6 := rfl
  have l2 : (![c 5, c 6, c 7, c 8] : Fin 4 → ℚ) 2 = c 7 := rfl
  have l3 : (![c 5, c 6, c 7, c 8] : Fin 4 → ℚ) 3 = c 8 := rfl
  have r0 : (![c 9, c 10, c 11, c 12] : Fin 4 → ℚ) 0 = c 9 := rfl
  have r1 : (![c 9, c 10, c 11, c 12] : Fin 4 → ℚ) 1 = c 10 := rfl
  have r2 : (![c 9, c 10, c 11, c 12] : Fin 4 → ℚ) 2 = c 11 := rfl
  have r3 : (![c 9, c 10, c 11, c 12] : Fin 4 → ℚ) 3 = c 12 := rfl
  have c0 : coord x 0 = x.1.h := rfl
  have c1 : coord x 1 = x.1.s := rfl
  have c2 : coord x 2 = x.1.p := rfl
  have c3 : coord x 3 = x.1.q := rfl
  have c4 : coord x 4 = x.1.c := rfl
  have c5 : coord x 5 = x.1.y.1 0 := rfl
  have c6 : coord x 6 = x.1.y.1 1 := rfl
  have c7 : coord x 7 = x.1.y.1 2 := rfl
  have c8 : coord x 8 = x.1.y.1 3 := rfl
  have c9 : coord x 9 = x.1.y.2 0 := rfl
  have c10 : coord x 10 = x.1.y.2 1 := rfl
  have c11 : coord x 11 = x.1.y.2 2 := rfl
  have c12 : coord x 12 = x.1.y.2 3 := rfl
  have c13 : coord x 13 = x.2 := rfl
  rw [l0, l1, l2, l3, r0, r1, r2, r3,
    c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13]
  ring

theorem depth_bridge (S : Template) {z : Fraction} (hz : 0 < z.2) (k : ℕ) :
    (OutputRank.AtDepth (S.edge onZ z) (k + 1) ↔
      ReachableBounds.AtDepth (compileTemplate S z) k) ∧
    (OutputRank.AtDepth (S.edge onQ z) (k + 1) ↔
      FieldBounds.AtDepth (compileTemplate S z) k) ∧
    (OutputRank.AtDepth (S.edge onR z) (k + 1) ↔
      FieldBounds.AtDepthReal (compileTemplate S z) k) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨_, f, hf⟩
      refine ⟨fun i => ⟨coeffOfForm (f i), (f i).constant⟩, fun u v e => ?_⟩
      have e' := (compileTemplate_reachZ S hz u v).mp e
      obtain ⟨i, h0, hlt, hdrop⟩ := hf _ _ e'
      refine ⟨i, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have ev := form_eval_coord (f i) (uncoord (liftInt u))
        rw [coord_uncoord] at ev
        simp only [liftInt] at ev
        have h0' := ev ▸ h0
        change 0 ≤ (f i).constant + ∑ j : Fin 14, coeffOfForm (f i) j * (u j : ℚ)
        exact_mod_cast h0'
      · have ev := form_eval_coord (f j) (uncoord (liftInt u))
        rw [coord_uncoord] at ev
        simp only [liftInt] at ev
        have hlt' := ev ▸ hlt j hj
        change (f j).constant + ∑ l : Fin 14, coeffOfForm (f j) l * (u l : ℚ) ≤ 0
        exact_mod_cast hlt'
      · have ev1 := form_eval_coord (f j) (uncoord (liftInt u))
        have ev2 := form_eval_coord (f j) (uncoord (liftInt v))
        rw [coord_uncoord] at ev1 ev2
        simp only [liftInt] at ev1 ev2
        have hd := hdrop j hj
        rw [ev1, ev2] at hd
        change 1 ≤ ((f j).constant + ∑ l : Fin 14, coeffOfForm (f j) l * (u l : ℚ)) -
            ((f j).constant + ∑ l : Fin 14, coeffOfForm (f j) l * (v l : ℚ))
        exact_mod_cast hd
    · rintro ⟨g, hg⟩
      refine ⟨Nat.succ_pos k, fun i => formOfAffine (g i).coeff (g i).constant, fun x y e => ?_⟩
      obtain ⟨u, v, hx, hy, e'⟩ := (edgeZ_coord_iff S hz x y).mp e
      obtain ⟨i, h0, hlt, hdrop⟩ := hg u v e'
      refine ⟨i, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [formOfAffine_eval, hx]
        simp only [liftInt]
        change 0 ≤ ((g i).constant : ℚ) + ∑ j : Fin 14, (g i).coeff j * (u j : ℚ) at h0
        exact_mod_cast h0
      · rw [formOfAffine_eval, hx]
        simp only [liftInt]
        have hh := hlt j hj
        change ((g j).constant : ℚ) + ∑ l : Fin 14, (g j).coeff l * (u l : ℚ) ≤ 0 at hh
        exact_mod_cast hh
      · rw [formOfAffine_eval, formOfAffine_eval, hx, hy]
        simp only [liftInt]
        have hd := hdrop j hj
        change 1 ≤ (((g j).constant : ℚ) + ∑ l : Fin 14, (g j).coeff l * (u l : ℚ)) -
            (((g j).constant : ℚ) + ∑ l : Fin 14, (g j).coeff l * (v l : ℚ)) at hd
        exact_mod_cast hd
  · constructor
    · rintro ⟨_, f, hf⟩
      refine ⟨fun i => if hi : i < k + 1 then coeffOfForm (f ⟨i, hi⟩) else 0,
        fun i => if hi : i < k + 1 then (f ⟨i, hi⟩).constant else 0, fun u v e => ?_⟩
      have e' := (compileTemplate_reachQ S hz u v).mp e
      obtain ⟨i, h0, hlt, hdrop⟩ := hf _ _ e'
      refine ⟨i.val, i.isLt, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have ev := form_eval_coord (f i) (uncoord (Transfer.up u))
        rw [coord_uncoord] at ev
        simp only [Transfer.up] at ev
        have h0' := ev ▸ h0
        simp only [Transfer.ratRows, row_apply, dif_pos i.isLt, Fin.eta]
        rw [add_comm]
        exact_mod_cast h0'
      · have jlt : j < k + 1 := hj.trans i.isLt
        have ev := form_eval_coord (f ⟨j, jlt⟩) (uncoord (Transfer.up u))
        rw [coord_uncoord] at ev
        simp only [Transfer.up] at ev
        have hlt' := ev ▸ hlt ⟨j, jlt⟩ hj
        simp only [Transfer.ratRows, row_apply, dif_pos jlt]
        rw [add_comm]
        exact_mod_cast hlt'
      · have jlt : j < k + 1 := hj.trans_lt i.isLt
        have ev1 := form_eval_coord (f ⟨j, jlt⟩) (uncoord (Transfer.up u))
        have ev2 := form_eval_coord (f ⟨j, jlt⟩) (uncoord (Transfer.up v))
        rw [coord_uncoord] at ev1 ev2
        simp only [Transfer.up] at ev1 ev2
        have hd := hdrop ⟨j, jlt⟩ hj
        rw [ev1, ev2] at hd
        simp only [Transfer.ratRows, row_apply, dif_pos jlt]
        have hd' : (1 : ℝ) ≤ (∑ l : Fin 14, (coeffOfForm (f ⟨j, jlt⟩) l : ℝ) * (u l : ℝ)) -
            (∑ l : Fin 14, (coeffOfForm (f ⟨j, jlt⟩) l : ℝ) * (v l : ℝ)) := by
          linarith only [hd]
        exact_mod_cast hd'
    · rintro ⟨a, b, hab⟩
      refine ⟨Nat.succ_pos k, fun i => formOfAffine (a i.val) (b i.val), fun x y e => ?_⟩
      obtain ⟨u, v, hx, hy, e'⟩ := (edgeQ_coord_iff S hz x y).mp e
      obtain ⟨i, hi, h0, hlt, hdrop⟩ := hab u v e'
      refine ⟨⟨i, hi⟩, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [formOfAffine_eval, hx]
        simp only [Transfer.up]
        simp only [Transfer.ratRows, row_apply] at h0
        rw [add_comm] at h0
        exact_mod_cast h0
      · rw [formOfAffine_eval, hx]
        simp only [Transfer.up]
        have hh := hlt j.val hj
        simp only [Transfer.ratRows, row_apply] at hh
        rw [add_comm] at hh
        exact_mod_cast hh
      · rw [formOfAffine_eval, formOfAffine_eval, hx, hy]
        simp only [Transfer.up]
        have hd := hdrop j.val hj
        simp only [Transfer.ratRows, row_apply] at hd
        have hd' : (1 : ℝ) ≤ (∑ l : Fin 14, (a j.val l : ℝ) * (u l : ℝ)) -
            (∑ l : Fin 14, (a j.val l : ℝ) * (v l : ℝ)) := by
          exact_mod_cast hd
        change 1 ≤ ((b j.val : ℝ) + ∑ l : Fin 14, (a j.val l : ℝ) * (u l : ℝ)) -
            ((b j.val : ℝ) + ∑ l : Fin 14, (a j.val l : ℝ) * (v l : ℝ))
        linarith only [hd']
  · constructor
    · rintro ⟨_, f, hf⟩
      refine ⟨fun i => if hi : i < k + 1 then coeffOfForm (f ⟨i, hi⟩) else 0,
        fun i => if hi : i < k + 1 then (f ⟨i, hi⟩).constant else 0, fun u v e => ?_⟩
      have e' := (compileTemplate_reachR S hz (uncoord u) (uncoord v)).mp
        (by rwa [coord_uncoord, coord_uncoord])
      obtain ⟨i, h0, hlt, hdrop⟩ := hf _ _ e'
      refine ⟨i.val, i.isLt, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · have ev := form_eval_coord (f i) (uncoord u)
        rw [coord_uncoord] at ev
        have h0' : 0 ≤ ((f i).constant : ℝ) + ∑ l : Fin 14, (coeffOfForm (f i) l : ℝ) * u l :=
          ev ▸ h0
        simp only [Transfer.realRows, Transfer.realRhs, Transfer.up, row_apply,
          dif_pos i.isLt, Fin.eta]
        rw [add_comm]
        exact h0'
      · have jlt : j < k + 1 := hj.trans i.isLt
        have ev := form_eval_coord (f ⟨j, jlt⟩) (uncoord u)
        rw [coord_uncoord] at ev
        have hlt' : ((f ⟨j, jlt⟩).constant : ℝ) +
            ∑ l : Fin 14, (coeffOfForm (f ⟨j, jlt⟩) l : ℝ) * u l ≤ 0 := ev ▸ hlt ⟨j, jlt⟩ hj
        simp only [Transfer.realRows, Transfer.realRhs, Transfer.up, row_apply, dif_pos jlt]
        rw [add_comm]
        exact hlt'
      · have jlt : j < k + 1 := hj.trans_lt i.isLt
        have ev1 := form_eval_coord (f ⟨j, jlt⟩) (uncoord u)
        have ev2 := form_eval_coord (f ⟨j, jlt⟩) (uncoord v)
        rw [coord_uncoord] at ev1 ev2
        have hd := hdrop ⟨j, jlt⟩ hj
        rw [ev1, ev2] at hd
        have hd' : 1 ≤ (∑ l : Fin 14, (coeffOfForm (f ⟨j, jlt⟩) l : ℝ) * u l) -
            (∑ l : Fin 14, (coeffOfForm (f ⟨j, jlt⟩) l : ℝ) * v l) := by
          linarith only [hd]
        simp only [Transfer.realRows, Transfer.up, row_apply, dif_pos jlt]
        exact hd'
    · rintro ⟨a, b, hab⟩
      refine ⟨Nat.succ_pos k, fun i => formOfAffine (a i.val) (b i.val), fun x y e => ?_⟩
      have e' := (compileTemplate_reachR S hz x y).mpr e
      obtain ⟨i, hi, h0, hlt, hdrop⟩ := hab _ _ e'
      refine ⟨⟨i, hi⟩, ?_, fun j hj => ?_, fun j hj => ?_⟩
      · rw [formOfAffine_eval]
        simp only [Transfer.realRows, Transfer.realRhs, Transfer.up, row_apply] at h0
        dsimp only
        rw [add_comm]
        exact h0
      · rw [formOfAffine_eval]
        have hh := hlt j.val hj
        simp only [Transfer.realRows, Transfer.realRhs, Transfer.up, row_apply] at hh
        rw [add_comm]
        exact hh
      · rw [formOfAffine_eval, formOfAffine_eval]
        have hd := hdrop j.val hj
        simp only [Transfer.realRows, row_apply] at hd
        have hd' : 1 ≤ (∑ l : Fin 14, (a j.val l : ℝ) * coord x l) -
            (∑ l : Fin 14, (a j.val l : ℝ) * coord y l) := hd
        change 1 ≤ ((b j.val : ℝ) + ∑ l : Fin 14, (a j.val l : ℝ) * coord x l) -
            ((b j.val : ℝ) + ∑ l : Fin 14, (a j.val l : ℝ) * coord y l)
        linarith only [hd']

theorem someDepth_bridge (S : Template) {z : Fraction} (hz : 0 < z.2) :
    (OutputRank.SomeDepth (S.edge onZ z) ↔
      Ranking.HasDepth (ReachableBounds.Edge (compileTemplate S z))) ∧
    (OutputRank.SomeDepth (S.edge onQ z) ↔
      ∃ k, FieldBounds.AtDepth (compileTemplate S z) k) ∧
    (OutputRank.SomeDepth (S.edge onR z) ↔
      ∃ k, FieldBounds.AtDepthReal (compileTemplate S z) k) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨d, hd, f, hf⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      exact ⟨k, (depth_bridge S hz k).1.mp ⟨Nat.succ_pos k, f, hf⟩⟩
    · rintro ⟨k, f, hf⟩
      exact ⟨k + 1, (depth_bridge S hz k).1.mpr ⟨f, hf⟩⟩
  · constructor
    · rintro ⟨d, hd, f, hf⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      exact ⟨k, (depth_bridge S hz k).2.1.mp ⟨Nat.succ_pos k, f, hf⟩⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, (depth_bridge S hz k).2.1.mpr hk⟩
  · constructor
    · rintro ⟨d, hd, f, hf⟩
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
      exact ⟨k, (depth_bridge S hz k).2.2.mp ⟨Nat.succ_pos k, f, hf⟩⟩
    · rintro ⟨k, hk⟩
      exact ⟨k + 1, (depth_bridge S hz k).2.2.mpr hk⟩

/-! ## Raw-code completeness for Theorem 56 across ℤ, ℚ, ℝ -/

theorem theorem56_raw_complete :
    ∃ compileRaw : ℕ → Instance,
      Primrec compileRaw ∧
      (∀ p, (compileRaw p).1.1 = 14 ∧ TerminatesRaw (compileRaw p)) ∧
      -- Exact Σ⁰₂-completeness over ℤ
      ((∀ k, Family.SigmaComplete fun z => ReachableBounds.AtDepth z k) ∧
       (∀ k, Family.SigmaComplete fun z => ReachableBounds.AtMost z k) ∧
       Family.SigmaComplete (fun q : Instance × ℕ => ReachableBounds.AtDepth q.1 q.2) ∧
       Family.SigmaComplete (fun q : Instance × ℕ => ReachableBounds.AtMost q.1 q.2) ∧
       Family.SigmaComplete (fun z => Ranking.HasDepth (ReachableBounds.Edge z))) ∧
      -- Exact Σ⁰₂-completeness over ℚ
      ((∀ k, Family.SigmaComplete fun z => FieldBounds.AtDepth z k) ∧
       (∀ k, Family.SigmaComplete fun z => FieldBounds.AtMost z k) ∧
       Family.SigmaComplete (fun q : Instance × ℕ => FieldBounds.AtDepth q.1 q.2) ∧
       Family.SigmaComplete (fun q : Instance × ℕ => FieldBounds.AtMost q.1 q.2) ∧
       Family.SigmaComplete (fun z => ∃ k, FieldBounds.AtDepth z k)) ∧
      -- Exact Σ⁰₂-completeness over ℝ
      ((∀ k, Family.SigmaComplete fun z => FieldBounds.AtDepthReal z k) ∧
       (∀ k, Family.SigmaComplete fun z => ∃ j ≤ k, FieldBounds.AtDepthReal z j) ∧
       Family.SigmaComplete (fun q : Instance × ℕ => FieldBounds.AtDepthReal q.1 q.2) ∧
       Family.SigmaComplete (fun q : Instance × ℕ => ∃ j ≤ q.2, FieldBounds.AtDepthReal q.1 j) ∧
       Family.SigmaComplete (fun z => ∃ k, FieldBounds.AtDepthReal z k)) ∧
      -- Simultaneous promise-preserving Σ⁰₂-hardness across all three domains
      (∀ {β : Type} [Primcodable β] {Q : β → Prop}, Source.Sigma2 Q →
        ∃ g : β → Instance, Computable g ∧
          (∀ x, (g x).1.1 = 14 ∧ TerminatesRaw (g x)) ∧
          ∀ x,
            (∀ k, Q x ↔ ReachableBounds.AtDepth (g x) k) ∧
            (∀ k, Q x ↔ ReachableBounds.AtMost (g x) k) ∧
            (Q x ↔ Ranking.HasDepth (ReachableBounds.Edge (g x))) ∧
            (∀ k, Q x ↔ FieldBounds.AtDepth (g x) k) ∧
            (∀ k, Q x ↔ FieldBounds.AtMost (g x) k) ∧
            (Q x ↔ ∃ k, FieldBounds.AtDepth (g x) k) ∧
            (∀ k, Q x ↔ FieldBounds.AtDepthReal (g x) k) ∧
            (∀ k, Q x ↔ ∃ j ≤ k, FieldBounds.AtDepthReal (g x) j) ∧
            (Q x ↔ ∃ k, FieldBounds.AtDepthReal (g x) k)) ∧
      -- Exact Π⁰₁-completeness of verification over ℤ, ℚ, ℝ
      ((∃ R : ReachableBounds.Query × ℕ → Prop, PrimrecPred R ∧
          ∀ q, ReachableBounds.Verified q.1.1 q.1.2 q.2 ↔ ∀ n, R (q, n)) ∧
       (∃ R : FieldBounds.Query × ℕ → Prop, PrimrecPred R ∧
          ∀ q, FieldBounds.Verified q.1.1 q.1.2 q.2 ↔ ∀ n, R (q, n)) ∧
       (∃ R : FieldBounds.Query × ℕ → Prop, PrimrecPred R ∧
          ∀ q, FieldBounds.VerifiedReal q.1.1 q.1.2 q.2 ↔ ∀ n, R (q, n)) ∧
       (REPred (fun q : ReachableBounds.Query => ¬ ReachableBounds.Verified q.1.1 q.1.2 q.2) ∧
        ∀ {β : Type} [Primcodable β] {Q : β → Prop}, REPred Q →
          Q ≤₀ (fun q : ReachableBounds.Query => ¬ ReachableBounds.Verified q.1.1 q.1.2 q.2)) ∧
       (REPred (fun q : FieldBounds.Query => ¬ FieldBounds.Verified q.1.1 q.1.2 q.2) ∧
        ∀ {β : Type} [Primcodable β] {Q : β → Prop}, REPred Q →
          Q ≤₀ (fun q : FieldBounds.Query => ¬ FieldBounds.Verified q.1.1 q.1.2 q.2)) ∧
       (REPred (fun q : FieldBounds.Query => ¬ FieldBounds.VerifiedReal q.1.1 q.1.2 q.2) ∧
        ∀ {β : Type} [Primcodable β] {Q : β → Prop}, REPred Q →
          Q ≤₀ (fun q : FieldBounds.Query => ¬ FieldBounds.VerifiedReal q.1.1 q.1.2 q.2)) ∧
       Conditional.REComplete (fun p => ¬ ReachableBounds.Verified (compileRaw p) 0 clockCandidate) ∧
       Conditional.REComplete (fun p => ¬ FieldBounds.Verified (compileRaw p) 0 clockCandidate) ∧
       Conditional.REComplete (fun p => ¬ FieldBounds.VerifiedReal (compileRaw p) 0 clockCandidate) ∧
       ∀ {β : Type} [Primcodable β] {P : β → Prop}, (REPred fun x => ¬ P x) →
         ∃ g : β → ReachableBounds.Query, Computable g ∧
           (∀ x, (g x).1.1.1.1 = 14 ∧ TerminatesRaw (g x).1.1 ∧ (g x).1.2 = 0) ∧
           ∀ x,
             (P x ↔ ReachableBounds.Verified (g x).1.1 (g x).1.2 (g x).2) ∧
             (P x ↔ FieldBounds.Verified (g x).1.1 (g x).1.2 (g x).2) ∧
             (P x ↔ FieldBounds.VerifiedReal (g x).1.1 (g x).1.2 (g x).2)) := by
  obtain ⟨S, f, _, _, hf_pr, h_inst, _, _⟩ := OutputRows.theorem56_family
  let compileRaw : ℕ → Instance := fun p => compileTemplate S (f p)
  refine ⟨compileRaw, compileTemplate_pr S hf_pr, fun p => ⟨rfl, compileTemplate_terminates S p (f p) (h_inst p)⟩, ?_⟩
  have hZ (p : ℕ) := (h_inst p).correct onZ (.inl rfl)
  have hQ (p : ℕ) := (h_inst p).correct onQ (.inr (.inl rfl))
  have hR (p : ℕ) := (h_inst p).correct onR (.inr (.inr rfl))
  have pos (p : ℕ) : 0 < (f p).2 := (h_inst p).positive
  have eqZ_depth (p k : ℕ) :
      ReachableBounds.AtDepth (compileRaw p) k ↔ Source.SomeDivergence p :=
    (depth_bridge S (pos p) k).1.symm.trans ((hZ p).fixed (k + 1) (Nat.succ_pos k))
  have eqZ_most (p k : ℕ) :
      ReachableBounds.AtMost (compileRaw p) k ↔ Source.SomeDivergence p := by
    constructor
    · rintro ⟨j, _, hj⟩
      exact (eqZ_depth p j).mp hj
    · intro hs
      exact ⟨0, Nat.zero_le k, (eqZ_depth p 0).mpr hs⟩
  have eqZ_fin (p : ℕ) :
      Ranking.HasDepth (ReachableBounds.Edge (compileRaw p)) ↔ Source.SomeDivergence p :=
    (someDepth_bridge S (pos p)).1.symm.trans (hZ p).unbounded
  have eqQ_depth (p k : ℕ) :
      FieldBounds.AtDepth (compileRaw p) k ↔ Source.SomeDivergence p :=
    (depth_bridge S (pos p) k).2.1.symm.trans ((hQ p).fixed (k + 1) (Nat.succ_pos k))
  have eqQ_most (p k : ℕ) :
      FieldBounds.AtMost (compileRaw p) k ↔ Source.SomeDivergence p := by
    constructor
    · rintro ⟨j, _, hj⟩
      exact (eqQ_depth p j).mp hj
    · intro hs
      exact ⟨0, Nat.zero_le k, (eqQ_depth p 0).mpr hs⟩
  have eqQ_fin (p : ℕ) :
      (∃ k, FieldBounds.AtDepth (compileRaw p) k) ↔ Source.SomeDivergence p :=
    (someDepth_bridge S (pos p)).2.1.symm.trans (hQ p).unbounded
  have eqR_depth (p k : ℕ) :
      FieldBounds.AtDepthReal (compileRaw p) k ↔ Source.SomeDivergence p :=
    (depth_bridge S (pos p) k).2.2.symm.trans ((hR p).fixed (k + 1) (Nat.succ_pos k))
  have eqR_most (p k : ℕ) :
      (∃ j ≤ k, FieldBounds.AtDepthReal (compileRaw p) j) ↔ Source.SomeDivergence p := by
    constructor
    · rintro ⟨j, _, hj⟩
      exact (eqR_depth p j).mp hj
    · intro hs
      exact ⟨0, Nat.zero_le k, (eqR_depth p 0).mpr hs⟩
  have eqR_fin (p : ℕ) :
      (∃ k, FieldBounds.AtDepthReal (compileRaw p) k) ↔ Source.SomeDivergence p :=
    (someDepth_bridge S (pos p)).2.2.symm.trans (hR p).unbounded
  have sigma_promise :
      ∀ {β : Type} [Primcodable β] {Q : β → Prop}, Source.Sigma2 Q →
        ∃ g : β → Instance, Computable g ∧
          (∀ x, (g x).1.1 = 14 ∧ TerminatesRaw (g x)) ∧
          ∀ x,
            (∀ k, Q x ↔ ReachableBounds.AtDepth (g x) k) ∧
            (∀ k, Q x ↔ ReachableBounds.AtMost (g x) k) ∧
            (Q x ↔ Ranking.HasDepth (ReachableBounds.Edge (g x))) ∧
            (∀ k, Q x ↔ FieldBounds.AtDepth (g x) k) ∧
            (∀ k, Q x ↔ FieldBounds.AtMost (g x) k) ∧
            (Q x ↔ ∃ k, FieldBounds.AtDepth (g x) k) ∧
            (∀ k, Q x ↔ FieldBounds.AtDepthReal (g x) k) ∧
            (∀ k, Q x ↔ ∃ j ≤ k, FieldBounds.AtDepthReal (g x) j) ∧
            (Q x ↔ ∃ k, FieldBounds.AtDepthReal (g x) k) := by
    intro β _ Q hQ'
    obtain ⟨h, hh, spec⟩ := Source.hardness hQ'
    refine ⟨compileRaw ∘ h, (compileTemplate_pr S hf_pr).to_comp.comp hh,
      fun x => ⟨rfl, compileTemplate_terminates S (h x) (f (h x)) (h_inst (h x))⟩,
      fun x => ?_⟩
    refine ⟨fun k => (spec x).trans (eqZ_depth (h x) k).symm,
      fun k => (spec x).trans (eqZ_most (h x) k).symm,
      (spec x).trans (eqZ_fin (h x)).symm,
      fun k => (spec x).trans (eqQ_depth (h x) k).symm,
      fun k => (spec x).trans (eqQ_most (h x) k).symm,
      (spec x).trans (eqQ_fin (h x)).symm,
      fun k => (spec x).trans (eqR_depth (h x) k).symm,
      fun k => (spec x).trans (eqR_most (h x) k).symm,
      (spec x).trans (eqR_fin (h x)).symm⟩
  have scZ :
      (∀ k, Family.SigmaComplete fun z => ReachableBounds.AtDepth z k) ∧
      (∀ k, Family.SigmaComplete fun z => ReachableBounds.AtMost z k) ∧
      Family.SigmaComplete (fun q : Instance × ℕ => ReachableBounds.AtDepth q.1 q.2) ∧
      Family.SigmaComplete (fun q : Instance × ℕ => ReachableBounds.AtMost q.1 q.2) ∧
      Family.SigmaComplete (fun z => Ranking.HasDepth (ReachableBounds.Edge z)) := by
    refine ⟨fun k => ⟨Source.Sigma2.preimage ReachableBounds.depth_upper
        ⟨fun z => (z, k), Computable.id.pair (Computable.const k), fun _ => Iff.rfl⟩,
        fun hq => ?_⟩,
      fun k => ⟨ReachableBounds.fixed_upper k, fun hq => ?_⟩,
      ⟨ReachableBounds.depth_upper, fun hq => ?_⟩,
      ⟨ReachableBounds.bounded_upper, fun hq => ?_⟩,
      ⟨ReachableBounds.finite_upper, fun hq => ?_⟩⟩
    · obtain ⟨g, hg, _, eq⟩ := sigma_promise hq
      exact ⟨g, hg, fun x => (eq x).1 k⟩
    · obtain ⟨g, hg, _, eq⟩ := sigma_promise hq
      exact ⟨g, hg, fun x => (eq x).2.1 k⟩
    · obtain ⟨g, hg, _, eq⟩ := sigma_promise hq
      exact ⟨fun x => (g x, 0), hg.pair (Computable.const 0), fun x => (eq x).1 0⟩
    · obtain ⟨g, hg, _, eq⟩ := sigma_promise hq
      exact ⟨fun x => (g x, 0), hg.pair (Computable.const 0), fun x => (eq x).2.1 0⟩
    · obtain ⟨g, hg, _, eq⟩ := sigma_promise hq
      exact ⟨g, hg, fun x => (eq x).2.2.1⟩
  have scQ :
      (∀ k, Family.SigmaComplete fun z => FieldBounds.AtDepth z k) ∧
      (∀ k, Family.SigmaComplete fun z => FieldBounds.AtMost z k) ∧
      Family.SigmaComplete (fun q : Instance × ℕ => FieldBounds.AtDepth q.1 q.2) ∧
      Family.SigmaComplete (fun q : Instance × ℕ => FieldBounds.AtMost q.1 q.2) ∧
      Family.SigmaComplete (fun z => ∃ k, FieldBounds.AtDepth z k) := by
    refine ⟨fun k => ⟨Source.Sigma2.preimage FieldBounds.depth_upper
        ⟨fun z => (z, k), Computable.id.pair (Computable.const k), fun _ => Iff.rfl⟩,
        fun hq => ?_⟩,
      fun k => ⟨FieldBounds.fixed_upper k, fun hq => ?_⟩,
      ⟨FieldBounds.depth_upper, fun hq => ?_⟩,
      ⟨FieldBounds.bounded_upper, fun hq => ?_⟩,
      ⟨FieldBounds.finite_upper, fun hq => ?_⟩⟩
    · obtain ⟨g, hg, _, eq⟩ := sigma_promise hq
      exact ⟨g, hg, fun x => (eq x).2.2.2.1 k⟩
    · obtain ⟨g, hg, _, eq⟩ := sigma_promise hq
      exact ⟨g, hg, fun x => (eq x).2.2.2.2.1 k⟩
    · obtain ⟨g, hg, _, eq⟩ := sigma_promise hq
      exact ⟨fun x => (g x, 0), hg.pair (Computable.const 0), fun x => (eq x).2.2.2.1 0⟩
    · obtain ⟨g, hg, _, eq⟩ := sigma_promise hq
      exact ⟨fun x => (g x, 0), hg.pair (Computable.const 0), fun x => (eq x).2.2.2.2.1 0⟩
    · obtain ⟨g, hg, _, eq⟩ := sigma_promise hq
      exact ⟨g, hg, fun x => (eq x).2.2.2.2.2.1⟩
  have scR :
      (∀ k, Family.SigmaComplete fun z => FieldBounds.AtDepthReal z k) ∧
      (∀ k, Family.SigmaComplete fun z => ∃ j ≤ k, FieldBounds.AtDepthReal z j) ∧
      Family.SigmaComplete (fun q : Instance × ℕ => FieldBounds.AtDepthReal q.1 q.2) ∧
      Family.SigmaComplete (fun q : Instance × ℕ => ∃ j ≤ q.2, FieldBounds.AtDepthReal q.1 j) ∧
      Family.SigmaComplete (fun z => ∃ k, FieldBounds.AtDepthReal z k) := by
    refine ⟨fun k => ⟨Source.Sigma2.preimage FieldBounds.real_depth_upper
        ⟨fun z => (z, k), Computable.id.pair (Computable.const k), fun _ => Iff.rfl⟩,
        fun hq => ?_⟩,
      fun k => ⟨FieldBounds.real_fixed_upper k, fun hq => ?_⟩,
      ⟨FieldBounds.real_depth_upper, fun hq => ?_⟩,
      ⟨FieldBounds.real_bounded_upper, fun hq => ?_⟩,
      ⟨FieldBounds.real_finite_upper, fun hq => ?_⟩⟩
    · obtain ⟨g, hg, _, eq⟩ := sigma_promise hq
      exact ⟨g, hg, fun x => (eq x).2.2.2.2.2.2.1 k⟩
    · obtain ⟨g, hg, _, eq⟩ := sigma_promise hq
      exact ⟨g, hg, fun x => (eq x).2.2.2.2.2.2.2.1 k⟩
    · obtain ⟨g, hg, _, eq⟩ := sigma_promise hq
      exact ⟨fun x => (g x, 0), hg.pair (Computable.const 0), fun x => (eq x).2.2.2.2.2.2.1 0⟩
    · obtain ⟨g, hg, _, eq⟩ := sigma_promise hq
      exact ⟨fun x => (g x, 0), hg.pair (Computable.const 0), fun x => (eq x).2.2.2.2.2.2.2.1 0⟩
    · obtain ⟨g, hg, _, eq⟩ := sigma_promise hq
      exact ⟨g, hg, fun x => (eq x).2.2.2.2.2.2.2.2⟩
  have verZ (p : ℕ) :
      ReachableBounds.Verified (compileRaw p) 0 clockCandidate ↔ Source.Diverges p 0 :=
    (verify_bridge S (pos p)).1.symm.trans (hZ p).check
  have verQ (p : ℕ) :
      FieldBounds.Verified (compileRaw p) 0 clockCandidate ↔ Source.Diverges p 0 :=
    (verify_bridge S (pos p)).2.1.symm.trans (hQ p).check
  have verR (p : ℕ) :
      FieldBounds.VerifiedReal (compileRaw p) 0 clockCandidate ↔ Source.Diverges p 0 :=
    (verify_bridge S (pos p)).2.2.symm.trans (hR p).check
  have ver_promise :
      ∀ {β : Type} [Primcodable β] {P : β → Prop}, (REPred fun x => ¬ P x) →
        ∃ g : β → ReachableBounds.Query, Computable g ∧
          (∀ x, (g x).1.1.1.1 = 14 ∧ TerminatesRaw (g x).1.1 ∧ (g x).1.2 = 0) ∧
          ∀ x,
            (P x ↔ ReachableBounds.Verified (g x).1.1 (g x).1.2 (g x).2) ∧
            (P x ↔ FieldBounds.Verified (g x).1.1 (g x).1.2 (g x).2) ∧
            (P x ↔ FieldBounds.VerifiedReal (g x).1.1 (g x).1.2 (g x).2) := by
    intro β _ P hP
    obtain ⟨h, hh, spec⟩ := OutputSource.verification hP
    refine ⟨fun x => ((compileRaw (h x), 0), clockCandidate),
      (((compileTemplate_pr S hf_pr).to_comp.comp hh).pair (Computable.const 0)).pair
        (Computable.const clockCandidate),
      fun x => ⟨rfl, compileTemplate_terminates S (h x) (f (h x)) (h_inst (h x)), rfl⟩,
      fun x => ⟨(spec x).trans (verZ (h x)).symm, (spec x).trans (verQ (h x)).symm,
        (spec x).trans (verR (h x)).symm⟩⟩
  have re_famZ : Conditional.REComplete
      (fun p => ¬ ReachableBounds.Verified (compileRaw p) 0 clockCandidate) := by
    refine ⟨Consequences.re_preimage
      ⟨fun p => ((compileRaw p, 0), clockCandidate),
       (((compileTemplate_pr S hf_pr).to_comp).pair (Computable.const 0)).pair
         (Computable.const clockCandidate),
       fun _ => Iff.rfl⟩ ReachableBounds.bad_prefix_re,
      fun {β} _ {Q'} hQ' => ?_⟩
    obtain ⟨h, hh, spec⟩ := OutputSource.convergence.2 hQ'
    exact ⟨h, hh, fun x => (spec x).trans (not_congr (verZ (h x)).symm)⟩
  have re_famQ : Conditional.REComplete
      (fun p => ¬ FieldBounds.Verified (compileRaw p) 0 clockCandidate) := by
    refine ⟨Consequences.re_preimage
      ⟨fun p => ((compileRaw p, 0), clockCandidate),
       (((compileTemplate_pr S hf_pr).to_comp).pair (Computable.const 0)).pair
         (Computable.const clockCandidate),
       fun _ => Iff.rfl⟩ FieldBounds.bad_prefix_re,
      fun {β} _ {Q'} hQ' => ?_⟩
    obtain ⟨h, hh, spec⟩ := OutputSource.convergence.2 hQ'
    exact ⟨h, hh, fun x => (spec x).trans (not_congr (verQ (h x)).symm)⟩
  have re_famR : Conditional.REComplete
      (fun p => ¬ FieldBounds.VerifiedReal (compileRaw p) 0 clockCandidate) := by
    refine ⟨?_, fun {β} _ {Q'} hQ' => ?_⟩
    · refine Consequences.re_preimage
        ⟨fun p => ((compileRaw p, 0), clockCandidate),
         (((compileTemplate_pr S hf_pr).to_comp).pair (Computable.const 0)).pair
           (Computable.const clockCandidate),
         fun p => not_congr (FieldBounds.fields _ _ _).symm⟩ FieldBounds.bad_prefix_re
    · obtain ⟨h, hh, spec⟩ := OutputSource.convergence.2 hQ'
      exact ⟨h, hh, fun x => (spec x).trans (not_congr (verR (h x)).symm)⟩
  have re_rawZ :
      REPred (fun q : ReachableBounds.Query => ¬ ReachableBounds.Verified q.1.1 q.1.2 q.2) ∧
      ∀ {β : Type} [Primcodable β] {Q : β → Prop}, REPred Q →
        Q ≤₀ (fun q : ReachableBounds.Query => ¬ ReachableBounds.Verified q.1.1 q.1.2 q.2) := by
    refine ⟨ReachableBounds.bad_prefix_re, fun {β} _ {Q'} hQ' => ?_⟩
    obtain ⟨h, hh, spec⟩ := re_famZ.2 hQ'
    exact ⟨fun x => ((compileRaw (h x), 0), clockCandidate),
      (((compileTemplate_pr S hf_pr).to_comp.comp hh).pair (Computable.const 0)).pair
        (Computable.const clockCandidate),
      spec⟩
  have re_rawQ :
      REPred (fun q : FieldBounds.Query => ¬ FieldBounds.Verified q.1.1 q.1.2 q.2) ∧
      ∀ {β : Type} [Primcodable β] {Q : β → Prop}, REPred Q →
        Q ≤₀ (fun q : FieldBounds.Query => ¬ FieldBounds.Verified q.1.1 q.1.2 q.2) := by
    refine ⟨FieldBounds.bad_prefix_re, fun {β} _ {Q'} hQ' => ?_⟩
    obtain ⟨h, hh, spec⟩ := re_famQ.2 hQ'
    exact ⟨fun x => ((compileRaw (h x), 0), clockCandidate),
      (((compileTemplate_pr S hf_pr).to_comp.comp hh).pair (Computable.const 0)).pair
        (Computable.const clockCandidate),
      spec⟩
  have re_rawR :
      REPred (fun q : FieldBounds.Query => ¬ FieldBounds.VerifiedReal q.1.1 q.1.2 q.2) ∧
      ∀ {β : Type} [Primcodable β] {Q : β → Prop}, REPred Q →
        Q ≤₀ (fun q : FieldBounds.Query => ¬ FieldBounds.VerifiedReal q.1.1 q.1.2 q.2) := by
    refine ⟨?_, fun {β} _ {Q'} hQ' => ?_⟩
    · exact FieldBounds.bad_prefix_re.of_eq fun q => not_congr (FieldBounds.fields _ _ _)
    · obtain ⟨h, hh, spec⟩ := re_famR.2 hQ'
      exact ⟨fun x => ((compileRaw (h x), 0), clockCandidate),
        (((compileTemplate_pr S hf_pr).to_comp.comp hh).pair (Computable.const 0)).pair
          (Computable.const clockCandidate),
        spec⟩
  exact ⟨scZ, scQ, scR, sigma_promise,
    ⟨ReachableBounds.verification_pi1, FieldBounds.verification_pi1,
     FieldBounds.real_verification_pi1, re_rawZ, re_rawQ, re_rawR,
     re_famZ, re_famQ, re_famR, ver_promise⟩⟩

end SLC.ReachableComplete
