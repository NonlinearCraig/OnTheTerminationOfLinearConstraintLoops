import SLC.Paper.BernsteinRatProject
import SLC.Paper.DualMatrix
import SLC.Paper.Transfer
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Rational polynomial certificates with exactly the same supports

Apply one rational linear functional to all coefficients. It is chosen
positive on the finitely many positive coefficients and on the selected
objective. Rationality of the pencil and right side preserves cancellation
and carries the objective to its image under the same functional.
-/

namespace SLC.Saturated
open Finset Polynomial Dual Transfer

variable {s n d : ℕ} {A B : Fin s → Fin n → ℚ} {c : Fin s → ℚ}

private theorem project_kernel {u : ℕ → Fin s → ℝ}
    (h : Kernel (realRows A) (realRows B) d u) (f : ℝ →ₗ[ℚ] ℚ)
    (nn : ∀ t ≤ d, ∀ i, 0 ≤ f (u t i)) :
    Kernel (ratRows A) (ratRows B) d (fun t i => f (u t i)) := by
  refine ⟨nn,fun x => ?_,fun t ht x => ?_,fun x => ?_⟩
  · simpa only [ratRows,realRows,row_up,map_sum,projection_mul,map_zero] using
      congrArg f (h.2.1 (up x))
  · simpa only [ratRows,realRows,row_up,map_add,map_sum,projection_mul,map_zero] using
      congrArg f (h.2.2.1 t ht (up x))
  · simpa only [ratRows,realRows,row_up,map_sum,projection_mul,map_zero] using
      congrArg f (h.2.2.2 (up x))

private theorem project_objective (k : Bool) (u : ℕ → Fin s → ℝ) (f : ℝ →ₗ[ℚ] ℚ) :
    f (∑ i, (if k then (polynomial d u i).coeff 0 else atOne (polynomial d u i)) * (c i:ℝ)) =
    ∑ i, (if k then (polynomial d (fun t i => f (u t i)) i).coeff 0
      else atOne (polynomial d (fun t i => f (u t i)) i)) * c i := by
  cases k
  · simp only [Bool.false_eq_true,if_false,objective_one,map_sum,projection_mul]
  · simp only [if_true,polynomial_coeff,Nat.zero_le,map_sum,projection_mul]

theorem rat_poly_support {Y : Fin s → ℝ[X]} (k : Bool)
    (cert : PolyKernel (fun i j => (A i j : ℝ)) (fun i j => (B i j : ℝ)) d Y)
    (obj : 0 < ∑ i, (if k then (Y i).coeff 0 else atOne (Y i)) * (c i : ℝ)) :
    ∃ Z, PolyKernel A B d Z ∧ (∀ i, (Z i).support = (Y i).support) ∧
      0 < ∑ i, (if k then (Z i).coeff 0 else atOne (Z i)) * c i := by
  let u := fun t i => (Y i).coeff t
  have repr : polynomial d u = Y := by
    funext i
    apply Polynomial.ext
    intro t
    rw [polynomial_coeff]
    split
    · rfl
    · rename_i high
      exact (Polynomial.notMem_support_iff.mp
        (fun ht => high (Nat.le_of_lt_succ (mem_range.mp (cert.1 i ht))))).symm
  have ker : Kernel (realRows A) (realRows B) d u := by
    apply (matrix_kernel_iff (fun i j => (A i j:ℝ)) (fun i j => (B i j:ℝ)) d u).mpr
    rw [MatrixKernel,repr]
    exact cert.2
  let values : Option (Fin (d+1) × Fin s) → ℝ := fun p => Option.elim p
    (∑ i, (if k then (Y i).coeff 0 else atOne (Y i)) * (c i:ℝ))
    (fun a => u a.1.val a.2)
  obtain ⟨f,hf⟩ := positive_projection values
  have pos (t : ℕ) (ht : t ≤ d) (i : Fin s) : 0 < u t i → 0 < f (u t i) :=
    hf (some (⟨t,Nat.lt_succ_of_le ht⟩,i))
  have nn (t : ℕ) (ht : t ≤ d) (i : Fin s) : 0 ≤ f (u t i) := by
    rcases (ker.1 t ht i).eq_or_lt with e|p
    · rw [← e,map_zero]
    exact (pos t ht i p).le
  let v := fun t i => f (u t i)
  have mat := (matrix_kernel_iff A B d v).mp (project_kernel ker f nn)
  refine ⟨polynomial d v,⟨polynomial_support v,mat⟩,?_,?_⟩
  · intro i
    ext t
    rw [Polynomial.mem_support_iff,Polynomial.mem_support_iff,polynomial_coeff]
    change (if t ≤ d then f (u t i) else 0) ≠ 0 ↔ u t i ≠ 0
    constructor
    · intro ne e
      simp [e] at ne
    intro ne
    have ht := Nat.le_of_lt_succ (mem_range.mp (cert.1 i (Polynomial.mem_support_iff.mpr ne)))
    rw [if_pos ht]
    exact (pos t ht i (lt_of_le_of_ne' (ker.1 _ ht i) ne)).ne'
  · rw [show polynomial d v = polynomial d (fun t i => f (u t i)) from rfl,
        ← project_objective,repr]
    exact hf none obj

theorem rat_poly {Y : Fin s → ℝ[X]} (k : Bool)
    (cert : PolyKernel (fun i j => (A i j : ℝ)) (fun i j => (B i j : ℝ)) d Y)
    (supp : ∀ i, Y i ≠ 0)
    (obj : 0 < ∑ i, (if k then (Y i).coeff 0 else atOne (Y i)) * (c i : ℝ)) :
    ∃ Z, PolyKernel A B d Z ∧ (∀ i, Z i ≠ 0) ∧
      0 < ∑ i, (if k then (Z i).coeff 0 else atOne (Z i)) * c i := by
  obtain ⟨Z,ker,eq,pos⟩ := rat_poly_support k cert obj
  refine ⟨Z,ker,fun i e => supp i ?_,pos⟩
  apply Polynomial.ext
  intro t
  apply Polynomial.notMem_support_iff.mp
  rw [← eq,e]
  simp

end SLC.Saturated
