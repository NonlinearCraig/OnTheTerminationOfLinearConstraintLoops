import SLC.Paper.Hull
import Mathlib.Data.Set.Finite.Range

/-!
# A finite test set for all bounded objectives of a polyhedron

Choose one point on each realized active set. If a lower bound fails but
holds at the corresponding representative, continue the line away from the
representative until a new row is tight. Boundedness of the objective forces
a blocking row. This includes redundant equations, empty systems and ambient
spaces of unbounded dimension, such as total sequences representing prefixes.
-/

namespace SLC.Faces
open Finset
variable {K I X : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X] [Fintype I]

def Feasible (A : I → X →ₗ[K] K) (c : I → K) (x : X) :=
  ∀ i, c i ≤ A i x

variable (A : I → X →ₗ[K] K) (c : I → K)

private theorem advance {x v : X} (hx : Feasible A c x)
    (tight : ∀ i, A i x = c i → A i v = 0)
    (blocked : ∃ i, A i v < 0) :
    ∃ t : K, 0 < t ∧ Feasible A c (x + t • v) ∧
      ∃ i, c i < A i x ∧ A i (x + t • v) = c i := by
  classical
  let bad := univ.filter (fun i => A i v < 0)
  let cut (i : I) := (c i - A i x) / A i v
  obtain ⟨j,hj⟩ := blocked
  obtain ⟨i,hi,hmin⟩ := exists_min_image bad cut ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have neg := (mem_filter.mp hi).2
  have gap := lt_of_le_of_ne (hx i) (fun e => neg.ne (tight i e.symm))
  have pos : 0 < cut i := div_pos_of_neg_of_neg (sub_neg.mpr gap) neg
  refine ⟨cut i,pos,?_,i,gap,?_⟩
  · intro r
    rw [map_add,map_smul,smul_eq_mul]
    rcases lt_or_ge (A r v) 0 with hr|hr
    · have eq := (le_div_iff_of_neg hr).mp (hmin r (mem_filter.mpr ⟨mem_univ _,hr⟩))
      linarith only [eq]
    · exact (hx r).trans (le_add_of_nonneg_right (mul_nonneg pos.le hr))
  · rw [map_add,map_smul,smul_eq_mul,show cut i * A i v = c i - A i x from
      div_mul_cancel₀ _ neg.ne]
    ring

/-- One test set, independent of the linear objective. -/
theorem finite_tests :
    ∃ T : Set X, T.Finite ∧ (∀ x ∈ T, Feasible A c x) ∧
      ∀ L : X →ₗ[K] K, (∃ b, ∀ x, Feasible A c x → b ≤ L x) →
        ∀ x, Feasible A c x → ∃ y ∈ T, L y ≤ L x := by
  classical
  let openRows (x : X) := univ.filter (fun i => c i < A i x)
  let masks := {s : Finset I | ∃ x, Feasible A c x ∧ openRows x = s}
  choose pick good shape using fun i : masks => i.property
  refine ⟨Set.range pick, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact good i
  rintro L ⟨b,hb⟩ x hx
  suffices aux : ∀ n, ∀ z, Feasible A c z → (openRows z).card ≤ n →
      ∃ y ∈ Set.range pick, L y ≤ L z from aux _ x hx le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz count
    let i : masks := ⟨openRows z,z,hz,rfl⟩
    rcases le_or_gt (L (pick i)) (L z) with le|gt
    · exact ⟨pick i,Set.mem_range_self i,le⟩
    let v := z - pick i
    have neg : L v < 0 := by rw [show v = z - pick i from rfl,map_sub]; exact sub_neg.mpr gt
    have flat (r : I) (hr : A r z = c r) : A r v = 0 := by
      have hh : openRows (pick i) = openRows z := shape i
      have eq := le_antisymm (le_of_not_gt fun h => by
        have m : r ∈ openRows (pick i) := mem_filter.mpr ⟨mem_univ r,h⟩
        rw [hh] at m
        exact (mem_filter.mp m).2.ne hr.symm) (good i r)
      simp only [v,map_sub,hr,eq,sub_self]
    have block : ∃ r, A r v < 0 := by
      by_contra none
      let t := (b - L z - 1) / L v
      have pos : 0 < t := div_pos_of_neg_of_neg (by linarith only [hb z hz]) neg
      have feas : Feasible A c (z + t • v) := by
        intro r
        rw [map_add,map_smul,smul_eq_mul]
        exact (hz r).trans (le_add_of_nonneg_right
          (mul_nonneg pos.le (le_of_not_gt fun hr => none ⟨r,hr⟩)))
      have minBound := hb _ feas
      rw [map_add,map_smul,smul_eq_mul,show t * L v = b - L z - 1 from
        div_mul_cancel₀ _ neg.ne] at minBound
      linarith only [minBound]
    obtain ⟨t,pos,ok,r,strict,eq⟩ := advance A c hz flat block
    have smaller : openRows (z + t • v) ⊂ openRows z := by
      refine ⟨?_,fun sub => ?_⟩
      · intro j hj
        have fresh := (mem_filter.mp hj).2
        refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hz j) fun e => ?_⟩
        rw [map_add,map_smul,flat j e.symm,smul_zero,add_zero,e] at fresh
        exact (lt_irrefl _) fresh
      · have m := sub (show r ∈ openRows z from mem_filter.mpr ⟨mem_univ _,strict⟩)
        exact (mem_filter.mp m).2.ne eq.symm
    obtain ⟨y,hy,le⟩ := ih _ (lt_of_lt_of_le (card_lt_card smaller) count) _ ok le_rfl
    refine ⟨y,hy,le.trans ?_⟩
    rw [map_add,map_smul,smul_eq_mul]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos pos.le neg.le)

end SLC.Faces
