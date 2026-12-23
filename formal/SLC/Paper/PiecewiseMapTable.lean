import SLC.Paper.PiecewiseMap
import SLC.Paper.StackCode

/-!
# Realization of a finite stack transition table (Lemma 46)

The whole table determines one map. Prefix tests and clipped affine
branches are compiled as expressions, with no decision on the current
stack built into the resulting maxima.
-/

namespace SLC.PiecewiseMap
open StackCode Iteration Bellman

variable {m B : ℕ} {f : Plane}

theorem Form.indicator (hf : Form f) (θ : ℚ) :
    Form (fun l r => StackCode.indicator θ (f l r)) :=
  (((constant 1).add (hf.div (1-θ))).minimum
    (((constant 1).sub hf).div (1-θ))).clip

theorem Form.test (hf : Form f) (m B j a : ℕ) :
    Form (fun l r => StackCode.test m B j a (f l r)) :=
  ((hf.mul ((B : ℚ)^j)).sub (constant a)).indicator (theta m B)

theorem Form.push (hf : Form f) (B : ℕ) (d : Digit m) :
    Form (fun l r => StackCode.push B d (f l r)) :=
  ((constant d.val).add hf).div B

theorem select_form (m B j k : ℕ) (u : Fin (B^j) → Fin (B^k) → Plane)
    (hu : ∀ a b, Form (u a b)) : Form (select m B j k u) := by
  unfold select
  apply PiecewiseMap.sum
  intro a _
  apply PiecewiseMap.sum
  intro b _
  exact (left.test m B j a.val).minimum ((right.test m B k b.val).minimum (hu a b).clip)

theorem move_form (B a b : ℕ) (d : Move m) :
    Form (fun l r => (StackCode.affine B a b l r d).1) ∧
    Form (fun l r => (StackCode.affine B a b l r d).2) := by
  have tail := (right.mul B).sub (constant (b/B : ℕ))
  cases d with
  | left w z => exact ⟨(left.mul B).sub (constant a),(tail.push B w).push B z⟩
  | right w z => exact ⟨left.push B w,((right.mul ((B : ℚ)^2)).sub (constant b)).push B z⟩
  | stay z => exact ⟨left,tail.push B z⟩

theorem step_form (T : Table m B) :
    Form (fun l r => (step m B T l r).1) ∧ Form (fun l r => (step m B T l r).2) := by
  unfold step
  constructor
  · exact select_form m B 1 2 _ (fun a b => (move_form B a.val b.val (T a b)).1)
  · exact select_form m B 1 2 _ (fun a b => (move_form B a.val b.val (T a b)).2)

def state (B : ℕ) (s : Stack m × Stack m) : X := point (code B s.1) (code B s.2)

/-- All starting stacks and horizons share the same three-coordinate map. -/
theorem table (hb : m+1 < B) (T : Table m B) :
    ∃ G : X → X, Represented G ∧ ∀ (s : Stack m × Stack m) (j : ℕ),
      G^[j] (state B s) = state B ((fun p => next hb T p.1 p.2)^[j] s) := by
  obtain ⟨u,v⟩ := step_form T
  obtain ⟨G,ok,eq⟩ := lift u v
  have one (s : Stack m × Stack m) :
      G (state B s) = state B (next hb T s.1 s.2) := by
    have h := eq (code B s.1) (code B s.2) 1 zero_le_one
    simp only [scale_one,step_code hb] at h
    exact h
  refine ⟨G,ok,fun s j => ?_⟩
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih,one,Function.iterate_succ_apply']

end SLC.PiecewiseMap
