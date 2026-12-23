import SLC.Paper.IntegerHullTimeSlacks
import SLC.Paper.Denominator

/-!
# Theorem 42, one denominator for depth and runtime finiteness

Use the product of the scale for the ranking witnesses and the
scale for arbitrary finite paths. The latter is needed only when
rational path lengths are unbounded. Every positive multiple works.
Preserving a finite maximum is a different requirement, addressed
by the two-variable family in SLC.Paper.Denominator.
-/

namespace SLC.IntegerHull

open Separations
variable {n r q m b : ℕ} {P : Rows n r}

namespace Runtime

def FiniteTime {X : Type} (R : X → X → Prop) :=
  ∃ T : ℕ, ∀ l x, PathFrom R x l → l ≤ T

theorem finite_iff {X : Type} (R : X → X → Prop) : FiniteTime R ↔ ¬ Unbounded R := by
  constructor
  · rintro ⟨T,cap⟩ long
    obtain ⟨x,p⟩ := long (T+1)
    exact Nat.not_succ_le_self _ (cap _ x p)
  · intro no
    unfold Unbounded at no
    push Not at no
    obtain ⟨T,bound⟩ := no
    refine ⟨T,fun l x p => le_of_not_gt fun gt => ?_⟩
    obtain ⟨u,start,steps⟩ := p
    exact bound x ⟨u,start,fun t ht => steps t (ht.trans gt)⟩

theorem Unbounded.grid_multiple (long : Unbounded (Grid.OnGrid P q)) (div : q ∣ m) :
    Unbounded (Grid.OnGrid P m) := by
  obtain ⟨a,rfl⟩ := div
  intro l
  obtain ⟨_,x,_,steps⟩ := long l
  refine ⟨_,fun t => a • x t,rfl,fun t ht i => ?_⟩
  have e := mul_le_mul_of_nonneg_left (steps t ht i) (Int.natCast_nonneg a)
  rw [Nat.cast_mul,mul_comm (q:ℤ),mul_assoc]
  rw [show (a • x t,a • x (t+1)) = a • (x t,x (t+1)) from rfl,map_nsmul,nsmul_eq_mul]
  exact e

theorem Unbounded.actual_grid (hq : 0 < q) (long : Unbounded (Grid.OnGrid P q)) :
    Unbounded (GridEdge P q) := by
  intro l
  obtain ⟨_,x,_,steps⟩ := long l
  exact ⟨_,fun t j => (x t j:ℚ) / q,rfl,fun t ht =>
    ⟨(Grid.grid_iff P hq _ _).mp (steps t ht),⟨x t,rfl⟩,⟨x (t+1),rfl⟩⟩⟩

theorem Unbounded.rational (long : Unbounded (GridEdge P q)) : Unbounded (Over ℚ P) := by
  intro l
  obtain ⟨_,x,_,steps⟩ := long l
  exact ⟨_,x,rfl,fun t ht => (steps t ht).1⟩

theorem short_runtime (P : Rows n r) (h : Box.Height P (2^b)) :
    ∃ q : ℕ, 0 < q ∧ q ≤ 2 ^ timeExponent n r b ∧
      ∀ m : ℕ, 0 < m → q ∣ m →
        (FiniteTime (GridEdge P m) ↔ FiniteTime (Over ℚ P)) ∧
        (FiniteTime (Grid.OnGrid P m) ↔ FiniteTime (Over ℚ P)) := by
  have scale : ∃ q : ℕ, 0 < q ∧ q ≤ 2 ^ timeExponent n r b ∧
      (Unbounded (Over ℚ P) → Unbounded (Grid.OnGrid P q)) := by
    by_cases long : Unbounded (Over ℚ P)
    · obtain ⟨q,pq,bq,g⟩ := time_scale P h long
      exact ⟨q,pq,bq,fun _ => g⟩
    exact ⟨1,Nat.one_pos,Nat.pow_pos (by decide),fun g => (long g).elim⟩
  obtain ⟨q,ok,small,keep⟩ := scale
  refine ⟨q,ok,small,fun m hm div => ?_⟩
  have more (long : Unbounded (Over ℚ P)) := (keep long).grid_multiple div
  rw [finite_iff,finite_iff,finite_iff]
  exact ⟨not_congr ⟨Unbounded.rational,fun x => (more x).actual_grid hm⟩,
    not_congr ⟨fun x => (x.actual_grid hm).rational,more⟩⟩

end Runtime

open Runtime

def gridBits (n r b : ℕ) := Box.denominatorBits n b + timeExponent n r b

/-- One positive denominator of polynomial bit length. Every positive
multiple preserves all ranking thresholds and runtime finiteness on
both the actual grid and the integer representation by numerators. -/
theorem theorem42 (P : Rows n r) (h : Box.Height P (2^b)) :
    ∃ q : ℕ, 0 < q ∧ q < 2 ^ gridBits n r b ∧
      ∀ m : ℕ, 0 < m → q ∣ m →
        (∀ k : ℕ, (Depth (GridEdge P m) (k+1) ↔ Depth (Over ℚ P) (k+1)) ∧
          (IntegerRank (Grid.OnGrid P m) k ↔ RealDepth P (k+1))) ∧
        (FiniteTime (GridEdge P m) ↔ FiniteTime (Over ℚ P)) ∧
        (FiniteTime (Grid.OnGrid P m) ↔ FiniteTime (Over ℚ P)) := by
  obtain ⟨p,hp,small,keep⟩ := theorem42_depth P h
  obtain ⟨q,hq,bound,paths⟩ := short_runtime P h
  refine ⟨p*q,Nat.mul_pos hp hq,?_,fun m hm div =>
    ⟨keep m hm ((dvd_mul_right p q).trans div),paths m hm ((dvd_mul_left q p).trans div)⟩⟩
  rw [gridBits,pow_add]
  exact (Nat.mul_lt_mul_of_pos_right small hq).trans_le (Nat.mul_le_mul_left _ bound)

/-- The last assertion of Theorem 42. The same family has a linear
description and requires exponentially many bits for the exact finite
maximum. The least possible bit length is attained. -/
theorem theorem42_exact (k : ℕ) :
    let N := 2 ^ k
    let P := Denominator.matrix N
    Denominator.coefficientBits P ≤ 9 * (k+14) ∧
      Denominator.Maximum (Over ℚ P) N ∧
      (∀ q : ℕ, 0 < q → Denominator.Maximum (Grid.OnGrid P q) N → 2^k+1 ≤ q.log2+1) ∧
      ∃ q : ℕ, 0 < q ∧ Denominator.Maximum (Grid.OnGrid P q) N ∧ q.log2+1 = 2^k+1 :=
  Denominator.exponential_bits k

end SLC.IntegerHull
