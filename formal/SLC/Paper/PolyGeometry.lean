import SLC.Paper.PolyReach

/-!
# Geometric criterion of Proposition 63 over a field

A finite runtime bounds the number of path polyhedra. On each one the
displacement objectives are bounded below. A single finite family of
realized edges suffices for all of them simultaneously.
-/

namespace SLC.Reachable
open Chain Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {n : ℕ} {I J : Type}

def zeroIn (R : State n K → State n K → Prop) : Prop :=
  ∃ (F : Type) (_ : Fintype F) (x y : F → State n K),
    (∀ i, R (x i) (y i)) ∧ InHull (fun i => y i - x i) 0

theorem Ranked.excludes {R : State n K → State n K → Prop}
    (rank : Ranked R) : ¬ zeroIn R := by
  rintro ⟨F,inst,x,y,e,h⟩
  obtain ⟨d,_,a,b,r⟩ := rank
  have u := h.decreases (a 0) (fun i => by
    obtain ⟨j,_,_,_,drop⟩ := r _ _ (e i)
    rw [map_sub]
    linarith only [drop 0 (Nat.zero_le j)])
  rw [map_zero] at u
  exact (neg_lt_zero.mpr zero_lt_one).not_ge u

namespace System
variable (P : System n I J K)

/-- A finite realization of the test on reachable displacements. -/
theorem finite_displacements [Fintype I] [Fintype J] (h : P.LocalBounds)
    (time : boundedTime P.step P.start) :
    ∃ E : Set (State n K × State n K), E.Finite ∧
      (∀ z ∈ E, P.reach z.1 z.2) ∧
      ∀ a : State n K, ∀ p q, P.reach p q →
        ∃ z ∈ E, row a z.1 - row a z.2 ≤ row a p - row a q := by
  classical
  obtain ⟨N,hN⟩ := time
  choose T fin good extreme using fun t => Faces.finite_tests (P.rows t) (P.rhs t)
  let U : Set ℕ := ↑(range (N+1))
  let pair (t : ℕ) (u : ℕ → State n K) := (u t,u (t+1))
  let E := ⋃ t ∈ U, pair t '' T t
  have finite : U.Finite := (range (N+1)).finite_toSet
  refine ⟨E,finite.biUnion (fun i _ => (fin i).image (pair i)),?_,?_⟩
  · intro z hz
    obtain ⟨t,ht⟩ := Set.mem_iUnion.mp hz
    obtain ⟨_,u,hu,rfl⟩ := Set.mem_iUnion.mp ht
    exact (P.reach_iff _ _).mpr ⟨t,u,good t u hu,rfl,rfl⟩
  · intro a p q e
    obtain ⟨t,u,ok,rfl,rfl⟩ := (P.reach_iff _ _).mp e
    have ht : t ∈ U := mem_range.mpr
      (Nat.lt_succ_of_le (hN _ _ (P.at_layer ok (show t ≤ t+1 by omega))))
    obtain ⟨b,first⟩ := (P.layers h t).bound (-row a)
    obtain ⟨c,last⟩ := (P.layers h (t+1)).bound (row a)
    let L := read t a - read (t+1) a
    have lo : ∀ v, P.prefixAt t v → -b - c ≤ L v := by
      intro v hv
      have m := first (v t) (P.at_layer hv (by omega))
      have r := last (v (t+1)) (P.at_layer hv le_rfl)
      rw [LinearMap.neg_apply] at m
      change -b-c ≤ row a (v t) - row a (v (t+1))
      linarith only [m,r]
    obtain ⟨v,hv,le⟩ := extreme t L ⟨_,lo⟩ u ok
    exact ⟨pair t v,Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨ht,v,hv,rfl⟩⟩,le⟩

theorem shift (h : P.LocalBounds) (time : boundedTime P.step P.start) (a : State n K) :
    ∃ b : K, ∀ p q, P.reach p q → 0 ≤ row a p + b := by
  obtain ⟨N,hN⟩ := time
  choose B up using fun t => (P.layers h t).bound (-row a)
  refine ⟨∑ t ∈ range (N+1), |B t|,?_⟩
  rintro p q ⟨⟨t,ht⟩,_⟩
  have m := up t p ht
  rw [LinearMap.neg_apply] at m
  have u : B t ≤ ∑ j ∈ range (N+1), |B j| :=
    (le_abs_self _).trans (single_le_sum (fun j _ => abs_nonneg (B j))
      (mem_range.mpr (Nat.lt_succ_of_le (hN t p ht))))
  linarith only [m,u]

variable [Fintype I] [Fintype J]

theorem single_of_hull (h : P.LocalBounds) (time : boundedTime P.step P.start)
    (no : ¬ zeroIn P.reach) :
    ∃ a b, Rank (K := K) P.reach 1 (fun _ => row a) (fun _ => b) := by
  classical
  obtain ⟨E,fin,good,extreme⟩ := P.finite_displacements h time
  letI : Fintype E := fin.fintype
  have notIn : ¬ InHull (fun z : E => z.val.2 - z.val.1) 0 := fun bad =>
    no ⟨E,inferInstance,fun z => z.val.1,fun z => z.val.2,fun z => good _ z.property,bad⟩
  obtain ⟨a,ha⟩ := (separate _).mp notIn
  obtain ⟨b,hb⟩ := P.shift h time a
  refine ⟨a,b,fun p q e => ⟨0,by decide,hb p q e,fun j hj => by omega,fun _ _ => ?_⟩⟩
  obtain ⟨z,hz,le⟩ := extreme a p q e
  have m : row a (z.2 - z.1) ≤ -1 := ha ⟨z,hz⟩
  rw [map_sub] at m
  linarith only [m,le]

theorem geometric [Archimedean K] (h : P.LocalBounds) :
    (Ranked P.reach ↔ boundedTime P.step P.start ∧ ¬ zeroIn P.reach) ∧
    (Ranked P.reach ↔ ∃ a b, Rank (K := K) P.reach 1 (fun _ => row a) (fun _ => b)) := by
  have left (r : Ranked P.reach) := And.intro (P.bounded_of_rank h r) r.excludes
  have right := P.single_of_hull h
  have one : (∃ a b, Rank (K := K) P.reach 1 (fun _ => row a) (fun _ => b)) → Ranked P.reach := by
    rintro ⟨a,b,r⟩
    exact ⟨1,le_rfl,_,_,r⟩
  exact ⟨⟨left, fun ⟨t,s⟩ => one (right t s)⟩,
    ⟨fun r => right (left r).1 (left r).2,one⟩⟩

end System
end SLC.Reachable
