import SLC.Paper.IntegerHullGenerators
import SLC.Paper.IntegerHullRank

/-!
# The ranking part of Theorem 42

A grid of denominator q is represented by integer numerators. Scaling
the generators by q embeds their convex hull and every recession
direction into the integer hull of the numerator loop. Thus any common
denominator for a depth-preserving list suffices, as do all its multiples.
-/

namespace SLC.IntegerHull

open Finset Separations

variable {n r d k q m : ℕ} {P : Rows n r} {I : Type} {v : I → QEdge n}

def scaledRows (P : Rows n r) (q : ℕ) : Rows n r :=
  ⟨P.lhs,fun i => (q:ℤ) * P.rhs i⟩

theorem scaled_step (P : Rows n r) (q : ℕ) :
    (scaledRows P q).Step = Grid.OnGrid P q := rfl

theorem Clears.multiple (h : Clears q v) (dvd : q ∣ m) : Clears m v := by
  obtain ⟨b,rfl⟩ := dvd
  intro i
  obtain ⟨z,hz⟩ := h i
  refine ⟨b • z,?_⟩
  rw [map_nsmul,hz,← Nat.cast_smul_eq_nsmul ℚ,smul_smul,Nat.cast_mul,mul_comm]

theorem Depth.scaled {R : QVec n → QVec n → Prop} (h : Depth R d) (t : ℚ) :
    Depth (fun x y => R (t • x) (t • y)) d := by
  obtain ⟨a,b,ha⟩ := h
  refine ⟨fun i => t • a i,b,fun x y e => ?_⟩
  simpa only [map_smul,LinearMap.smul_apply] using ha _ _ e

/-- Any rational tuple restricts to integer numerators at every scale. -/
theorem grid_of_rational (hq : 0 < q) (h : Depth (Over ℚ P) (k+1)) :
    IntegerRank (Grid.OnGrid P q) k := by
  apply (h.scaled (q:ℚ)⁻¹).restrict
  intro x y e
  have eq (u : Vec n) : (q:ℚ)⁻¹ • castVec u = fun j => (u j:ℚ) / q := by
    ext j
    simp [castVec,div_eq_inv_mul]
  rw [eq,eq]
  exact (Grid.grid_iff P hq _ _).mp e

/-- Only the points have to be cleared. For each recession direction,
interpolation can use a different integer multiple. -/
theorem Clears.in_hull (h : Clears q v) (ok : ∀ i, Over ℚ P (v i).1 (v i).2)
    {z : QEdge n} (hz : Generated P v z) :
    Conv (valid (scaledRows P q)) liftPair ((q:ℚ) • z) := by
  have pt (i : I) : Conv (valid (scaledRows P q)) liftPair ((q:ℚ) • v i) := by
    obtain ⟨u,hu⟩ := h i
    rw [← hu]
    apply Conv.single
    intro j
    change (q:ℤ) * P.rhs j ≤ P.lhs j u
    rw [← Int.cast_le (R := ℚ),Int.cast_mul,Int.cast_natCast,← form_lift,hu,map_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ok i j) (Nat.cast_nonneg _)
  obtain ⟨y,⟨J,inst,u,w,_,hw,mass,sum⟩,ray⟩ := hz
  have base : Conv (valid (scaledRows P q)) liftPair ((q:ℚ) • y) := by
    rw [← sum,Finset.smul_sum]
    simp_rw [smul_comm (q:ℚ)]
    exact Conv.combine _ w (fun j => pt (u j)) hw mass
  have dir : Ray (scaledRows P q) ((q:ℚ) • (z-y)) := by
    intro i
    change 0 ≤ form P i ((q:ℚ) • (z-y))
    rw [map_smul,smul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (ray i)
  simpa only [← smul_add,add_sub_cancel] using add_ray base dir

/-- A ranking on the grid ranks the selected points plus the entire cone. -/
theorem grid_to_generators (h : Clears q v) (ok : ∀ i, Over ℚ P (v i).1 (v i).2)
    (rank : IntegerRank (Grid.OnGrid P q) k) :
    Depth (fun x y => Generated P v (x,y)) (k+1) := by
  rw [← scaled_step,rank_iff_hull] at rank
  exact (rank.scaled q).mono (fun _ _ e => h.in_hull ok e)

theorem grid_depth_of_generators (hq : 0 < q) (h : Clears q v)
    (ok : ∀ i, Over ℚ P (v i).1 (v i).2)
    (keep : Depth (fun x y => Generated P v (x,y)) (k+1) → Depth (Over ℚ P) (k+1)) :
    IntegerRank (Grid.OnGrid P q) k ↔ Depth (Over ℚ P) (k+1) :=
  ⟨fun rank => keep (grid_to_generators h ok rank),grid_of_rational hq⟩

/-- One denominator preserves all positive-depth thresholds, hence also
infinite depth. Every positive multiple of it has the same property. -/
theorem denominator_depth (P : Rows n r) :
    ∃ q : ℕ, 0 < q ∧ ∀ m : ℕ, 0 < m → q ∣ m → ∀ k : ℕ,
      IntegerRank (Grid.OnGrid P m) k ↔ Depth (Over ℚ P) (k+1) := by
  obtain ⟨I,inst,v,ok,gen⟩ := rational_generators P
  obtain ⟨q,pos,h⟩ := clear_points v
  refine ⟨q,pos,fun m hm dvd k => grid_depth_of_generators hm (h.multiple dvd) ok ?_⟩
  exact fun rank => rank.mono fun x y e => (gen (x,y)).mp e

theorem denominator_finiteDepth (P : Rows n r) :
    ∃ q : ℕ, 0 < q ∧ ∀ m : ℕ, 0 < m → q ∣ m →
      (Ranking.HasDepth (Grid.OnGrid P m) ↔ ∃ d : ℕ, 1 ≤ d ∧ Depth (Over ℚ P) d) := by
  obtain ⟨q,hq,keep⟩ := denominator_depth P
  refine ⟨q,hq,fun m hm dvd => ⟨?_,?_⟩⟩
  · rintro ⟨k,h⟩
    exact ⟨k+1,Nat.succ_pos _,(keep m hm dvd k).mp h⟩
  · rintro ⟨d,hd,h⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    exact ⟨k,(keep m hm dvd k).mpr h⟩

end SLC.IntegerHull
