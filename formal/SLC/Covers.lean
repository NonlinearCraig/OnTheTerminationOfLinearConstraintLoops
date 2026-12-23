import SLC.GridRows
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
Corollaries 14 and 16. The stabilization premise of Theorem 13 is
explicit in the cover result. The obstruction to a finite-depth ranking
uses only the two concrete opposite displacements of Theorem 9.
-/

namespace SLC.Covers

open Finset
variable {d m k : ℕ} {K : Type} [Field K] [LinearOrder K]

inductive Sign where
  | negative | zero | positive

structure Test (d : ℕ) where
  source : Fin d → ℚ
  target : Fin d → ℚ
  constant : ℚ

abbrev Point (K : Type) (d : ℕ) := Fin d → K

def Test.sign (f : Test d) (x y : Point K d) : Sign :=
  let z := (f.constant : K) + ∑ i, ((f.source i : K) * x i + (f.target i : K) * y i)
  if z < 0 then .negative else if z = 0 then .zero else .positive

/-- The same execution is chosen for all tests. Each individual test
may stabilize at its own time. -/
def Stabilizes (R : Point K d → Point K d → Prop) (F : Fin m → Test d) : Prop :=
  Nontermination R → ∃ x : ℕ → Point K d, (∀ t, R (x t) (x (t+1))) ∧
    ∀ i, ∃ N, ∀ t, N ≤ t → (F i).sign (x t) (x (t+1)) = (F i).sign (x N) (x (N+1))

/-- A Boolean combination is represented by its truth table on sign
vectors. The tests in F are the union of all tests used by the cover. -/
def member (F : Fin m → Test d) (U : (Fin m → Sign) → Prop) (x y : Point K d) : Prop :=
  U (fun i => (F i).sign x y)

/-- Corollary 14, conditional on the sign-stabilization part of Theorem 13. -/
theorem common_tail (R : Point K d → Point K d → Prop) (F : Fin m → Test d)
    (U : Fin k → (Fin m → Sign) → Prop)
    (stable : Stabilizes R F) (cover : ∀ x y, R x y → ∃ a, member F (U a) x y)
    (run : Nontermination R) :
    ∃ a, Nontermination (fun x y => R x y ∧ member F (U a) x y) := by
  obtain ⟨x, hx, ht⟩ := stable run
  let N (i : Fin m) := Classical.choose (ht i)
  let T := ∑ i, N i
  have bound (i : Fin m) : N i ≤ T :=
    single_le_sum (fun j _ => Nat.zero_le (N j)) (mem_univ i)
  obtain ⟨a, ha⟩ := cover _ _ (hx T)
  refine ⟨a, x T, fun t => x (T+t), rfl, fun t => ⟨hx _, ?_⟩⟩
  have eq : (fun i => (F i).sign (x (T+t)) (x (T+t+1))) =
      (fun i => (F i).sign (x T) (x (T+1))) := by
    funext i
    have e := Classical.choose_spec (ht i)
    exact (e _ ((bound i).trans (Nat.le_add_right T t))).trans (e _ (bound i)).symm
  change U a (fun i => (F i).sign (x (T+t)) (x (T+t+1)))
  rw [eq]
  exact ha

theorem terminating_cover (R : Point K d → Point K d → Prop) (F : Fin m → Test d)
    (U : Fin k → (Fin m → Sign) → Prop)
    (stable : Stabilizes R F) (cover : ∀ x y, R x y → ∃ a, member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (member (K := K) F (U a))) :
    ¬ Nontermination R := by
  intro run
  obtain ⟨a, z, x, h₀, hx⟩ := common_tail R F U stable cover run
  exact terminates a ⟨z, x, h₀, fun i => (hx i).2⟩

end SLC.Covers

namespace SLC.Ranking

open SLC.Budgets (Walk)
variable {d k : ℕ} {X : Type} {R : X → X → Prop}

/-- Definition 15. A tuple indexed by Fin (k+1) has positive depth.
All components through the chosen phase must drop by at least one. -/
def Multiphase (R : X → X → Prop) (f : Fin (k+1) → X → ℚ) : Prop :=
  ∀ x y, R x y → ∃ i, 0 ≤ f i x ∧ (∀ j, j < i → f j x ≤ 0) ∧
    ∀ j, j ≤ i → 1 ≤ f j x - f j y

theorem first_drops {f : Fin (k+1) → X → ℚ} (h : Multiphase R f) {x y : X} (e : R x y) :
    1 ≤ f 0 x - f 0 y := by
  obtain ⟨i, _, _, hd⟩ := h x y e
  exact hd 0 (Fin.zero_le i)

private def Measure (f : Fin (k+1) → X → ℚ) (x y : X) : Prop :=
  ∃ i, 0 ≤ f i x ∧ ∀ j, j ≤ i → 1 ≤ f j x - f j y

private lemma measure_step {f : Fin (k+1) → X → ℚ} (h : Multiphase R f)
    {x y : X} (e : R x y) : Measure f x y := by
  obtain ⟨i, hi, _, hd⟩ := h x y e
  exact ⟨i, hi, hd⟩

private lemma Measure.append {f : Fin (k+1) → X → ℚ} {x y z : X}
    (a : Measure f x y) (b : Measure f y z) : Measure f x z := by
  obtain ⟨i, hi, ha⟩ := a
  obtain ⟨j, hj, hb⟩ := b
  rcases le_total i j with h | h
  · refine ⟨i, hi, fun l hl => ?_⟩
    linarith only [ha l hl, hb l (hl.trans h)]
  · refine ⟨j, ?_, fun l hl => ?_⟩
    · linarith only [hj, ha j h]
    · linarith only [ha l (hl.trans h), hb l hl]

/-- The implication (ii) to (iii) of Theorem 19. The same tuple covers
the endpoint pairs of all nonempty finite paths, in any state space. -/
theorem covers_paths {f : Fin (k+1) → X → ℚ} (h : Multiphase R f)
    {x y z : X} (e : R x y) (w : Walk R y z) :
    ∃ i, 0 ≤ f i x ∧ 1 ≤ f i x - f i z := by
  have path {u v : X} (m : Measure f x u) (p : Walk R u v) : Measure f x v := by
    induction p with
    | nil => exact m
    | cons step _ ih => exact ih (m.append (measure_step h step))
  obtain ⟨i, hi, hd⟩ := path (measure_step h e) w
  exact ⟨i, hi, hd i le_rfl⟩

structure Affine (d : ℕ) where
  coeff : Fin d → ℚ
  constant : ℚ

def Affine.eval (f : Affine d) (x : Vec d) : ℚ :=
  f.constant + ∑ i, f.coeff i * (x i : ℚ)

lemma Affine.delta (f : Affine d) (x y : Vec d) :
    f.eval x - f.eval y = ∑ i, f.coeff i * ((x-y) i : ℚ) := by
  simp only [eval, Pi.sub_apply, Int.cast_sub, mul_sub, Finset.sum_sub_distrib,
    add_sub_add_left_eq_sub]

def HasDepth (R : Vec d → Vec d → Prop) : Prop :=
  ∃ k : ℕ, ∃ f : Fin (k+1) → Affine d, Multiphase R fun i => (f i).eval

theorem opposite {R : Vec d → Vec d → Prop} {x y z w : Vec d}
    (a : R x y) (b : R z w) (eq : y - x = -(w - z)) : ¬ HasDepth R := by
  rintro ⟨k,f,h⟩
  have h₁ := first_drops h a
  have h₂ := first_drops h b
  rw [neg_sub] at eq
  have hh : (f 0).eval y - (f 0).eval x = (f 0).eval z - (f 0).eval w := by
    rw [Affine.delta, Affine.delta, eq]
  linarith only [h₁, h₂, hh]

end SLC.Ranking

namespace SLC.Grid

variable {v m d k : ℕ} {S : System v m d k} {b : Ports m d}

/-- The geometric obstruction in Corollary 16, for all finite depths. -/
theorem Loops.no_depth (h : Loops S b) : ¬ Ranking.HasDepth S.compile.Step := by
  obtain ⟨_, _, _, _, x, y, eq, _⟩ := h.rows_opposite
  exact Ranking.opposite x y eq

/-- The joint decision question on this family reduces to termination of
the original component. Complexity of that component is a separate claim. -/
theorem Isolated.termination_gap (hi : Isolated S b) (h : Loops S b) :
    (¬ Nontermination S.compile.Step ∧ ¬ Ranking.HasDepth S.compile.Step) ↔
      ¬ Nontermination (main S b) :=
  ⟨fun e => mt (hi.rows_nontermination h).mpr e.1,
   fun e => ⟨mt (hi.rows_nontermination h).mp e, h.no_depth⟩⟩

end SLC.Grid
