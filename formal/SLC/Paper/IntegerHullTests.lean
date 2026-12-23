import SLC.Paper.IntegerHullConvex
import SLC.Paper.Faces
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Finite.Range

/-!
# Generating a polyhedron modulo its recession cone

The finite test set of Faces.finite_tests suffices as a set of point
generators. If no average of the test points has all slacks at most
those of x, a nonnegative combination of the rows strictly separates
x from every test point. Such a bounded objective is impossible.
-/

namespace SLC.IntegerHull

open Finset

variable {I J X : Type} [Fintype I] [Fintype J] [AddCommGroup X] [Module ℚ X]

/-- Weighted domination of a point by finitely many row images. -/
private theorem domination (A : I → X →ₗ[ℚ] ℚ) (x : X) (v : J → X)
    (h : ∀ u : I → ℚ, (∀ i, 0 ≤ u i) →
      ∃ j, (∑ i, u i * A i (v j)) ≤ ∑ i, u i * A i x) :
    ∃ y, Conv (fun _ => True) v y ∧ ∀ i, 0 ≤ A i (x-y) := by
  classical
  let proj (i : I) : (I → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun u => u i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let test (j : J) : (I → ℚ) →ₗ[ℚ] ℚ :=
    { toFun := fun u => ∑ i, u i * (A i (v j) - A i x)
      map_add' := by intro u v; simp only [Pi.add_apply,add_mul,sum_add_distrib]
      map_smul' := by
        intro t u
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,mul_sum] }
  have eval (j : J) (u : I → ℚ) :
      test j u = (∑ i, u i * A i (v j)) - ∑ i, u i * A i x := by
    change ∑ i, u i * (A i (v j) - A i x) = _
    simp only [mul_sub,sum_sub_distrib]
  let M : I ⊕ J → (I → ℚ) →ₗ[ℚ] ℚ := Sum.elim proj test
  let c : I ⊕ J → ℚ := Sum.elim (fun _ => 0) (fun _ => 1)
  have no : ¬ ∃ u, ∀ i, c i ≤ M i u := by
    rintro ⟨u,hu⟩
    obtain ⟨j,hj⟩ := h u (fun i => hu (.inl i))
    have gt : 1 ≤ test j u := hu (.inr j)
    rw [eval] at gt
    linarith only [hj,gt]
  obtain ⟨w,nonneg,cancel,pos⟩ := (SLC.Paper.farkas M c).mp no
  let m := ∑ j, w (.inr j)
  have hp : 0 < m := by simpa [Fintype.sum_sum_type,c,m] using pos
  let a (j : J) := m⁻¹ * w (.inr j)
  have mass : ∑ j, a j = 1 := by
    simp only [a,← mul_sum]
    exact inv_mul_cancel₀ hp.ne'
  refine ⟨∑ j, a j • v j,⟨J,inferInstance,id,a,fun _ => trivial,
    fun j => mul_nonneg (inv_nonneg.mpr hp.le) (nonneg _),mass,rfl⟩,fun i => ?_⟩
  have eq := cancel (fun k => if i = k then 1 else 0)
  simp [M,proj,Fintype.sum_sum_type,eval,ite_mul,mul_ite,mul_sub,sum_sub_distrib] at eq
  rw [map_sub,map_sum,sub_nonneg]
  simp only [map_smul,smul_eq_mul,a,mul_assoc,← mul_sum]
  rw [inv_mul_le_iff₀ hp]
  rw [show m = ∑ j, w (.inr j) from rfl,sum_mul]
  linarith only [eq,nonneg (.inl i)]

/-- Finite point generators plus all homogeneous directions. No pointedness
or nonemptiness assumption is needed. -/
theorem polyhedron_points (A : I → X →ₗ[ℚ] ℚ) (c : I → ℚ) :
    ∃ (J : Type) (_ : Fintype J) (v : J → X), (∀ j, Faces.Feasible A c (v j)) ∧
      ∀ x, Faces.Feasible A c x → ∃ y, Conv (fun _ => True) v y ∧
        ∀ i, 0 ≤ A i (x-y) := by
  classical
  obtain ⟨T,fin,ok,tests⟩ := Faces.finite_tests A c
  letI := fin.fintype
  refine ⟨T,inferInstance,Subtype.val,fun j => ok _ j.property,fun x hx => ?_⟩
  apply domination
  intro u hu
  let L : X →ₗ[ℚ] ℚ :=
    { toFun := fun z => ∑ i, u i * A i z
      map_add' := by intro y z; simp only [map_add,mul_add,sum_add_distrib]
      map_smul' := by
        intro t z
        simp only [map_smul,smul_eq_mul,RingHom.id_apply,mul_sum]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _ }
  have eq (z : X) : L z = ∑ i, u i * A i z := rfl
  have lb (z : X) (hz : Faces.Feasible A c z) : ∑ i, u i * c i ≤ L z := by
    rw [eq]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hz i) (hu i)
  obtain ⟨y,hy,le⟩ := tests L ⟨_,lb⟩ x hx
  rw [eq,eq] at le
  exact ⟨⟨y,hy⟩,le⟩

end SLC.IntegerHull
