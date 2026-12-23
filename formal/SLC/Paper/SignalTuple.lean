import SLC.Paper.MachineConsequences
import SLC.Paper.ChainDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# The fourteen coordinates and the rational tuples of Theorem 56

The coordinates are h, s, p, q, c, the two four-vectors and the
initial-residual coordinate. Thus the multiplier of q has index 3.
Every positive-depth multiphase tuple decreases in its first component.
-/

namespace SLC.StackConsequences
open SingleStart
noncomputable section

def coord (x : Point 4) : Fin 14 → ℝ :=
  ![x.1.h,x.1.s,x.1.p,x.1.q,x.1.c,x.1.y.1 0,x.1.y.1 1,x.1.y.1 2,x.1.y.1 3,
    x.1.y.2 0,x.1.y.2 1,x.1.y.2 2,x.1.y.2 3,x.2]

def coordEdge (E : Point 4 → Point 4 → Prop) (u v : Fin 14 → ℝ) :=
  ∃ x z, E x z ∧ coord x = u ∧ coord z = v

def slope (a : Fin 14 → ℚ) : (Fin 14 → ℝ) →ₗ[ℝ] ℝ :=
  Chain.row (fun i => (a i : ℝ))

/-- Only coefficients with index less than the chosen depth are used. -/
def Has (E : Point 4 → Point 4 → Prop) (d : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m ≤ d ∧ ∃ (a : ℕ → Fin 14 → ℚ) (b : ℕ → ℚ),
    Chain.Rank (coordEdge E) m (fun j => slope (a j)) (fun j => (b j : ℝ))

def Ranks (E : Point 4 → Point 4 → Prop) (a : Fin 14 → ℚ) (b : ℚ) : Prop :=
  ∀ x z, E x z → 0 ≤ slope a (coord x) + b ∧
    1 ≤ slope a (coord x) - slope a (coord z)

variable {E : Point 4 → Point 4 → Prop} {a : Fin 14 → ℚ} {b : ℚ} {d : ℕ}

theorem ranks_iff :
    Ranks E a b ↔ Chain.Rank (coordEdge E) 1 (fun _ => slope a) (fun _ => (b : ℝ)) := by
  constructor
  · rintro h _ _ ⟨x,z,e,rfl,rfl⟩
    exact ⟨0,by decide,(h x z e).1,fun j hj => (Nat.not_lt_zero j hj).elim,
      fun _ _ => (h x z e).2⟩
  · intro h x z e
    obtain ⟨_,_,pos,_,drop⟩ := h _ _ ⟨x,z,e,rfl,rfl⟩
    exact ⟨pos,drop 0 (Nat.zero_le _)⟩

private def fixed (a : Fin 14 → ℚ) (h s : ℝ) (y : GatedRows.Pair 4) : ℝ :=
  (a 0 : ℝ)*h + (a 1 : ℝ)*s +
  (a 5 : ℝ)*y.1 0 + (a 6 : ℝ)*y.1 1 + (a 7 : ℝ)*y.1 2 + (a 8 : ℝ)*y.1 3 +
  (a 9 : ℝ)*y.2 0 + (a 10 : ℝ)*y.2 1 + (a 11 : ℝ)*y.2 2 + (a 12 : ℝ)*y.2 3

private theorem decompose (a : Fin 14 → ℚ) (x : Point 4) :
    slope a (coord x) = fixed a x.1.h x.1.s x.1.y +
      (a 2 : ℝ)*x.1.p + (a 3 : ℝ)*x.1.q + (a 4 : ℝ)*x.1.c + (a 13 : ℝ)*x.2 := by
  simp [slope,Chain.row_apply,coord,Fin.sum_univ_succ,fixed]
  ring

private theorem first_drop
    (h : ∀ x z, E x z → 1 ≤ slope a (coord x) - slope a (coord z)) :
    ∃ f : ℝ → ℝ → GatedRows.Pair 4 → ℝ,
      let F := fun x : X 4 => f x.h x.s x.y + (a 2:ℝ)*x.p + (a 3:ℝ)*x.q + (a 4:ℝ)*x.c
      ∀ x z, E x z → 1 ≤ F x.1 + (a 13:ℝ)*x.2 - (F z.1 + (a 13:ℝ)*z.2) := by
  refine ⟨fixed a,?_⟩
  intro F x z e
  have le := h x z e
  rw [decompose,decompose] at le
  exact le

/-- Keep the multiplier of q explicit for the coefficient-size estimate. -/
theorem split (h : Ranks E a b) :
    ∃ f : ℝ → ℝ → GatedRows.Pair 4 → ℝ,
      let F := fun x : X 4 => f x.h x.s x.y + (a 2:ℝ)*x.p + (a 3:ℝ)*x.q + (a 4:ℝ)*x.c
      ∀ x z, E x z → 1 ≤ F x.1 + (a 13:ℝ)*x.2 - (F z.1 + (a 13:ℝ)*z.2) :=
  first_drop fun x z e => (h x z e).2

theorem has_first (h : Has E d) : First E := by
  obtain ⟨m,_,_,a,b,rank⟩ := h
  have dec (x z) (e : E x z) : 1 ≤ slope (a 0) (coord x) - slope (a 0) (coord z) := by
    obtain ⟨_,_,_,_,drop⟩ := rank _ _ ⟨x,z,e,rfl,rfl⟩
    exact drop 0 (Nat.zero_le _)
  obtain ⟨f,hf⟩ := first_drop dec
  exact ⟨f,a 0 2,a 0 3,a 0 4,a 0 13,hf⟩

private def clock (B : ℕ) (j : Fin 14) : ℚ :=
  (if j = 3 then B else 0) + (if j = 4 then 1 else 0)

private theorem clock_eval (B : ℕ) (x : Point 4) :
    slope (clock B) (coord x) = x.1.c + B*x.1.q := by
  simp [slope,Chain.row_apply,clock,apply_ite (fun q : ℚ => (q : ℝ)),
    add_mul,Finset.sum_add_distrib,ite_mul,add_comm]
  exact add_comm ((B:ℝ)*x.1.q) x.1.c

private theorem clock_ranks (h : One E) : ∃ B, Ranks E (clock B) 0 := by
  obtain ⟨B,hB⟩ := h
  refine ⟨B,fun x z e => ?_⟩
  simpa only [clock_eval,Rat.cast_zero,add_zero] using hB x z e

theorem one_has (h : One E) (d : ℕ) (hd : 0 < d) : Has E d := by
  obtain ⟨B,hB⟩ := clock_ranks h
  exact ⟨1,by decide,hd,fun _ => clock B,fun _ => 0,ranks_iff.mp hB⟩

theorem one_ranks (h : One E) : ∃ a b, Ranks E a b := by
  obtain ⟨B,hB⟩ := clock_ranks h
  exact ⟨clock B,0,hB⟩

end
end SLC.StackConsequences
