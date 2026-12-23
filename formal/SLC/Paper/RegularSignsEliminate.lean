import SLC.Paper.RegularSignsShift
import Mathlib.Algebra.BigOperators.Fin

/-!
# Projection of hidden columns without introducing new rates

A scalar gcd d and a Bezout row h replace a full Smith computation.
For a column a = d b with h a = d, the remaining equations are
(I - b h) applied to the original residuals. This operation also treats
the zero column. Iteration eliminates any prescribed finite block.
-/

open Polynomial

namespace SLC.RegularSigns.Shift
open Finset
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r : ℝ}

def rows (A : I → J → ℝ[X]) (x : J → Seq) (i : I) : Seq := ∑ j, act (A i j) (x j)

omit [Fintype I] in
theorem rows_block (A : I → J → ℝ[X]) (x : J → Seq)
    (hx : ∀ j, Block r (x j)) (i : I) : Block r (rows A x i) :=
  Block.sum univ _ fun j _ => (hx j).image _

structure Pivot (a : I → ℝ[X]) where
  d : ℝ[X]
  b : I → ℝ[X]
  h : I → ℝ[X]
  factor : ∀ i, a i = b i * d
  bezout : ∑ i, h i * a i = d
  zero : d = 0 → ∀ i, h i = 0

theorem pivot_exists (a : I → ℝ[X]) : Nonempty (Pivot a) := by
  let S := Ideal.span (Set.range a)
  let d := Submodule.IsPrincipal.generator S
  have divides (i : I) : d ∣ a i := by
    rw [← Ideal.mem_span_singleton]
    unfold d
    rw [Ideal.span_singleton_generator]
    exact Ideal.subset_span (Set.mem_range_self i)
  choose b hb using divides
  by_cases hz : d = 0
  · exact ⟨⟨d,b,fun _ => 0,fun i => (hb i).trans (mul_comm _ _),
      by simp [hz],fun _ _ => rfl⟩⟩
  obtain ⟨h,eq⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (show d ∈ Ideal.span (Set.range a) from Submodule.IsPrincipal.generator_mem S)
  exact ⟨⟨d,b,h,fun i => (hb i).trans (mul_comm _ _),eq,fun h => (hz h).elim⟩⟩

namespace Pivot
variable {a : I → ℝ[X]} (p : Pivot a)

def combine (u : I → Seq) : Seq := ∑ i, act (p.h i) (u i)

def residual (u : I → Seq) (i : I) : Seq := u i - act (p.b i) (p.combine u)

def reduce (A : I → J → ℝ[X]) (i : I) (j : J) : ℝ[X] :=
  A i j - p.b i * ∑ t, p.h t * A t j

theorem rows_reduce (A : I → J → ℝ[X]) (x : J → Seq) (i : I) :
    rows (p.reduce A) x i = p.residual (rows A x) i := by
  simp only [rows,reduce,residual,combine,act_sub,act_mul,act_sum,sum_sub_distrib,map_sum]
  exact congrArg (_ - ·) sum_comm

theorem residual_add (u v : I → Seq) (i : I) :
    p.residual (fun t => u t + v t) i = p.residual u i + p.residual v i := by
  simp only [residual,combine,map_add,sum_add_distrib]
  exact add_sub_add_comm _ _ _ _

theorem project (u : I → Seq) (x : Seq) (eq : ∀ i, act (a i) x + u i = 0) (i : I) :
    p.residual u i = 0 := by
  have cancel : act p.d x + p.combine u = 0 := by
    rw [← p.bezout,act_sum,combine,← sum_add_distrib]
    refine sum_eq_zero fun j _ => ?_
    rw [act_mul,← map_add,eq,map_zero]
  rw [residual,eq_neg_of_add_eq_zero_right cancel,map_neg,← act_mul,← p.factor,
    sub_neg_eq_add,add_comm]
  exact eq i

theorem lift (u : I → Seq) (hu : ∀ i, Block r (u i))
    (eq : ∀ i, p.residual u i = 0) :
    ∃ x, Block r x ∧ ∀ i, act (a i) x + u i = 0 := by
  have solve : ∃ x, Block r x ∧ act p.d x = -p.combine u := by
    by_cases hz : p.d = 0
    · have z : p.combine u = 0 := by simp [combine,p.zero hz,act]
      exact ⟨0,Block.zero _,by rw [map_zero,z,neg_zero]⟩
    have h : Block r (p.combine u) := Block.sum univ _ fun i _ => (hu i).image _
    exact h.neg.preimage hz
  obtain ⟨x,hx,h⟩ := solve
  refine ⟨x,hx,fun i => ?_⟩
  rw [p.factor,act_mul,h,map_neg,add_comm,← sub_eq_add_neg]
  exact eq i

end Pivot

def Joint (A : I → J → ℝ[X]) {L : Type} [Fintype L] (B : I → L → ℝ[X])
    (y : J → Seq) (z : L → Seq) : Prop := ∀ i, rows A y i + rows B z i = 0

/-- Project arbitrary solutions. Lift one rate at a time, preserving the
base and without requiring a square or full-rank hidden submatrix. -/
theorem eliminate {n : ℕ} (A : I → Fin n → ℝ[X]) (B : I → J → ℝ[X]) :
    ∃ Q : I → J → ℝ[X],
      (∀ y z, Joint A B y z → ∀ i, rows Q z i = 0) ∧
      ∀ (r : ℝ) (z : J → Seq), (∀ j, Block r (z j)) →
        (∀ i, rows Q z i = 0) → ∃ y, (∀ j, Block r (y j)) ∧ Joint A B y z := by
  induction n generalizing B with
  | zero =>
    refine ⟨B,fun y z eq i => ?_,fun _ z _ eq => ⟨0,fun _ => Block.zero _,fun i => ?_⟩⟩
    · simpa [rows] using eq i
    simpa [rows] using eq i
  | succ n ih =>
    let a (i : I) := A i 0
    let R (i : I) (j : Fin n) := A i j.succ
    obtain ⟨p⟩ := pivot_exists a
    obtain ⟨Q,down,up⟩ := ih (p.reduce R) (p.reduce B)
    refine ⟨Q,fun y z eq => ?_,fun r z hz eq => ?_⟩
    · let v (j : Fin n) := y j.succ
      let u (i : I) := rows R v i + rows B z i
      have e (i : I) : act (a i) (y 0) + u i = 0 := by
        rw [show u i = rows R v i + rows B z i from rfl,← add_assoc]
        have hi := eq i
        rw [rows,Fin.sum_univ_succ] at hi
        exact hi
      apply down v z
      intro i
      rw [p.rows_reduce,p.rows_reduce,← p.residual_add]
      exact p.project u (y 0) e i
    obtain ⟨v,hv,ve⟩ := up r z hz eq
    let u (i : I) := rows R v i + rows B z i
    have hu (i : I) : Block r (u i) := (rows_block R v hv i).add (rows_block B z hz i)
    have pe (i : I) : p.residual u i = 0 := by
      have hi := ve i
      rw [p.rows_reduce,p.rows_reduce,← p.residual_add] at hi
      exact hi
    obtain ⟨x,hx,e⟩ := p.lift u hu pe
    refine ⟨Fin.cons x v,fun j => ?_,fun i => ?_⟩
    · cases j using Fin.cases with
      | zero => exact hx
      | succ j => simpa only [Fin.cons_succ] using hv j
    rw [rows,Fin.sum_univ_succ,add_assoc]
    simpa only [a,u,R,rows,Fin.cons_zero,Fin.cons_succ] using e i

end
end SLC.RegularSigns.Shift
