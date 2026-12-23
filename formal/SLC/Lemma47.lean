import SLC.FlowProjection
import SLC.PrescribedPath
import Mathlib.Tactic.Tauto

/-!
# The same rational constraints give the prescribed length over both fields

The state consists of two r-vectors and one scalar. All tests below
have finite index sets and contain only linear inequalities and an
affine clock equality. The flow weights are eliminated once per model.
-/
namespace SLC.PrescribedPath
open Bellman FlowRows

variable {r : ℕ} (A : Model ℚ r) (T : Finset (Row A → ℚ))
    (v μ : V ℚ r) (i : Fin r) (H : ℕ)

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def System (s z : State K r) : Prop :=
  ((Cube s.x ∧ Mass s.m) ∧ (Cube z.x ∧ Mass z.m) ∧
    (∀ j a, dot (liftVec K (A.row j a)) s.x ≤ z.x j) ∧ Tests A T s.m z.m) ∧
  z.time = s.time + 1 ∧ guard (liftVec K v) (liftVec K μ) i H s ∧
    guard (liftVec K v) (liftVec K μ) i H z

theorem system_eq (proj : ∀ m n, Flow (liftModel K A) m n ↔ Tests A T m n) :
    System A T v μ i H K =
      Edge (liftModel K A) (liftVec K v) (liftVec K μ) i H := by
  funext s z
  apply propext
  unfold System Edge
  rw [← proj]
  exact and_congr_left' ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,
    fun h => ⟨h.src,h.dst,h.lower,h.flow⟩⟩

def power := ((F A)^[H] v) i > dot μ ((F A)^[H] v)

open scoped Classical in
def Length : Prop :=
  ∀ n : ℕ, (∃ z, PathFrom (System A T v μ i H K) z n) ↔
    n ≤ if power A v μ i H then H-1 else H

theorem length_of_projection (proj : ∀ m n, Flow (liftModel K A) m n ↔ Tests A T m n)
    (hv : Cube v) (hμ : Prob μ) (hH : 2 ≤ H) : Length A T v μ i H K := by
  intro n
  rw [system_eq A T v μ i H K proj,lemma47 _ _ _ _ _ (cube_cast K hv) (prob_cast K hμ) hH]
  have h : ¬accept (liftModel K A) (liftVec K v) (liftVec K μ) i H ↔ power A v μ i H := by
    rw [accept,not_le]
    exact power_cast K A μ v H i
  split <;> split <;> first | rfl | tauto

theorem both_fields :
    ∃ T : Finset (Row A → ℚ), ∀ (v μ : V ℚ r) (i : Fin r) (H : ℕ),
      Cube v → Prob μ → 2 ≤ H → Length A T v μ i H ℚ ∧ Length A T v μ i H ℝ := by
  obtain ⟨T,hq,hr⟩ := project A
  have lift : liftModel ℚ A = A := by
    cases A
    simp [liftModel]
    funext j a l
    simp [liftVec]
  refine ⟨T,fun v μ i H hv hμ hh => ⟨?_,length_of_projection A T v μ i H ℝ hr hv hμ hh⟩⟩
  exact length_of_projection A T v μ i H ℚ (by rw [lift]; exact hq) hv hμ hh

end SLC.PrescribedPath
