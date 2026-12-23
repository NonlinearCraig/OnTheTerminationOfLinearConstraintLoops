import SLC.Paper.PiecewiseMapTable
import SLC.Paper.IterationGap

/-!
# Fixed two-stack tables as four-coordinate iterations

A table and a cutoff in its digit alphabet determine one map, one
probability vector, and fixed gap and scaling constants. Only the two
initial stack codes vary. This establishes the simulation of these
tables, without claiming a complexity-theoretic hardness result.
-/

namespace SLC.Iteration

open Bellman StackCode PiecewiseMap

variable {m B k : ℕ}

def output (hb : m+1 < B) (T : Table m B) (k : ℕ)
    (s : Stack m × Stack m) (j : ℕ) : Prop :=
  k ≤ (top ((fun p => next hb T p.1 p.2)^[j] s).2).val

theorem state_cube (hb : m+1 < B) (s : Stack m × Stack m) : Cube (state B s) := by
  have b (u : Stack m) : 0 ≤ code B u ∧ code B u ≤ 1 :=
    ⟨(code_bounds hb u).1,(code_bounds hb u).2.trans (theta_lt hb).le⟩
  intro i
  fin_cases i
  · exact b _
  · exact b _
  · exact ⟨zero_le_one,le_rfl⟩

theorem stack_separation (hb : m+1 < B) (T : Table m B)
    {G : X → X} (e : ∀ (s : Stack m × Stack m) (j : ℕ),
      G^[j] (state B s) = state B ((fun p => next hb T p.1 p.2)^[j] s))
    (k : ℕ) (s : Stack m × Stack m) :
    Separated G (state B s) (tau m B k) (margin m B k) (output hb T k s) := by
  intro j
  rw [e]
  let v := ((fun p : Stack m × Stack m => next hb T p.1 p.2)^[j] s)
  obtain ⟨yes,no⟩ := threshold hb k v.2
  refine ⟨rfl,fun y => ?_,fun n => ?_⟩
  · change tau m B k + margin m B k ≤ code B v.2
    linarith only [yes y]
  · change code B v.2 ≤ tau m B k - margin m B k
    linarith only [no (Nat.lt_of_not_ge n)]

/-- The exact answer to the strict power question and the output
signal use the same model and the same initial vector. -/
theorem stack_iteration (hb : m+1 < B) (T : Table m B) (hk : 1 ≤ k) (km : k ≤ m) :
    ∃ (M : Model ℚ 4) (μ : Z) (C : ℕ), 0 < C ∧ Prob μ ∧ 0 < margin m B k ∧
      ∀ s : Stack m × Stack m, Cube (start (state B s)) ∧
      (∀ j : ℕ, dot μ ((F M)^[j] (start (state B s))) < (F M)^[j] (start (state B s)) 2 ↔
        output hb T k s j) ∧
      SignalBridge.Encodes M (start (state B s)) μ 2 (output hb T k s)
        (C : ℝ) (margin m B k : ℝ) := by
  obtain ⟨G,hG,e⟩ := PiecewiseMap.table hb T
  obtain ⟨l,u⟩ := StackCode.probability hb hk km
  obtain ⟨M,μ,C,h,p,all⟩ := fixed_signal hG l.le u.le
  have d := (separation hb k).1
  refine ⟨M,μ,C,h.positive,p,d,fun s => ?_⟩
  obtain ⟨cube,power,enc⟩ := all _ (state_cube hb s)
  have hs := stack_separation hb T e k s
  refine ⟨cube,fun j => ?_,enc _ _ d hs⟩
  rw [power j (hs j).1,e]
  exact accept_iff hb k _

theorem stack_signal (hb : m+1 < B) (T : Table m B) (hk : 1 ≤ k) (km : k ≤ m) :
    ∃ (M : Model ℚ 4) (μ : Z) (C : ℕ), 0 < C ∧ Prob μ ∧ 0 < margin m B k ∧
      ∀ s : Stack m × Stack m, Cube (start (state B s)) ∧
      SignalBridge.Encodes M (start (state B s)) μ 2 (output hb T k s)
        (C : ℝ) (margin m B k : ℝ) := by
  obtain ⟨M,μ,C,h,p,d,e⟩ := stack_iteration hb T hk km
  exact ⟨M,μ,C,h,p,d,fun s => ⟨(e s).1,(e s).2.2⟩⟩

end SLC.Iteration
