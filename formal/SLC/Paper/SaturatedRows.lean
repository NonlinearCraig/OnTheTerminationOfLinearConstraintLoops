import SLC.Paper.SaturatedGram
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Selecting the generic row space without adjoining fractions

A new row is needed only when a polynomial column annihilates all current
rows but fails the new row. Such a column proves independence of the
enlarged family. At most s additions are possible. Evaluating a sum of
squares then proves the Gram determinant is a nonzero polynomial.
-/

namespace SLC.Saturated
open Matrix Polynomial
noncomputable section

variable {l r s : ℕ} {A : Type} [CommRing A] [IsDomain A]
  {D : Matrix (Fin r) (Fin s) A}

def Independent (D : Matrix (Fin r) (Fin s) A) : Prop :=
  ∀ u, u ᵥ* D = 0 → u = 0

omit [IsDomain A] in
theorem Independent.add_row {v x : Fin s → A}
    (ind : Independent D) (zero : D *ᵥ x = 0) (nz : v ⬝ᵥ x ≠ 0)
    [NoZeroDivisors A] :
    Independent (Matrix.of (Fin.cons v D) : Matrix (Fin (r+1)) (Fin s) A) := by
  intro u eq
  have head (i : Fin s) : u 0 * v i + ((fun j : Fin r => u j.succ) ᵥ* D) i = 0 := by
    have e := congrFun eq i
    simp only [vecMul, dotProduct, Fin.sum_univ_succ, of_apply, Fin.cons_zero,
      Fin.cons_succ, Pi.zero_apply] at e
    exact e
  have killed : u 0 * (v ⬝ᵥ x) = 0 := by
    have e := congrArg (fun w => w ⬝ᵥ x) eq
    change (u ᵥ* Matrix.of (Fin.cons v D)) ⬝ᵥ x = 0 ⬝ᵥ x at e
    rw [← dotProduct_mulVec, zero_dotProduct] at e
    rw [dotProduct, Fin.sum_univ_succ] at e
    have tail : ∀ j : Fin r, (Matrix.of (Fin.cons v D) *ᵥ x) j.succ = 0 := by
      intro j
      simpa only [mulVec, of_apply, Fin.cons_succ, Pi.zero_apply] using congrFun zero j
    simp only [tail, mul_zero, Finset.sum_const_zero, add_zero] at e
    simpa only [mulVec, of_apply, Fin.cons_zero] using e
  have u0 := (mul_eq_zero.mp killed).resolve_right nz
  have tail : (fun j : Fin r => u j.succ) = 0 := ind _ (by
    funext i
    simpa only [u0, zero_mul, zero_add, Pi.zero_apply] using head i)
  funext j
  exact Fin.cases u0 (fun i => congrFun tail i) j

theorem Independent.full {D : Matrix (Fin s) (Fin s) A}
    (ind : Independent D) {x} (hx : D *ᵥ x = 0) : x = 0 := by
  by_contra bad
  have sing := Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, bad, hx⟩
  obtain ⟨u, ne, e⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr sing
  exact ne (ind u e)

theorem select_rows (L : Matrix (Fin l) (Fin s) A) :
    ∃ r ≤ s, ∃ D : Matrix (Fin r) (Fin s) A, Independent D ∧
      (∀ i, ∃ j, D i = L j) ∧ ∀ v, D *ᵥ v = 0 ↔ L *ᵥ v = 0 := by
  suffices step : ∀ n : ℕ, ∀ k, k+n = s → ∀ E : Matrix (Fin k) (Fin s) A,
      Independent E → (∀ i, ∃ j, E i = L j) →
      ∃ r ≤ s, ∃ D : Matrix (Fin r) (Fin s) A, Independent D ∧
        (∀ i, ∃ j, D i = L j) ∧ ∀ v, D *ᵥ v = 0 ↔ L *ᵥ v = 0 by
    exact step s 0 (by omega) 0 (fun u _ => Subsingleton.elim _ _) (fun i => Fin.elim0 i)
  intro n
  induction n with
  | zero =>
    intro k ke E ind sel
    simp only [Nat.add_zero] at ke
    subst k
    refine ⟨s, le_rfl, E, ind, sel, fun v => ⟨fun e => ?_, fun e => ?_⟩⟩
    · rw [ind.full e, mulVec_zero]
    · funext i
      obtain ⟨j, ij⟩ := sel i
      change E i ⬝ᵥ v = 0
      rw [ij]
      exact congrFun e j
  | succ n ih =>
    intro k ke E ind sel
    by_cases ok : ∀ v, E *ᵥ v = 0 → ∀ i, L i ⬝ᵥ v = 0
    · refine ⟨k, by omega, E, ind, sel, fun v => ⟨fun e => funext (ok v e), fun e => ?_⟩⟩
      funext i
      obtain ⟨j, ij⟩ := sel i
      change E i ⬝ᵥ v = 0
      rw [ij]
      exact congrFun e j
    push Not at ok
    obtain ⟨x, zero, i, nz⟩ := ok
    refine ih (k+1) (by omega) _ (ind.add_row zero nz) ?_
    intro j
    cases j using Fin.cases with
    | zero => exact ⟨i, rfl⟩
    | succ j => exact sel j

variable {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

private theorem zero_squares {w : Fin s → F[X]} (e : w ⬝ᵥ w = 0) : w = 0 := by
  funext i
  apply Polynomial.funext
  intro x
  have ev := congrArg (Polynomial.evalRingHom x) e
  simp only [dotProduct, map_sum, map_mul, map_zero] at ev
  change (Polynomial.evalRingHom x) (w i) = _
  rw [Pi.zero_apply, eval_zero]
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg _)).mp ev i (Finset.mem_univ _))

theorem Independent.gram_ne {D : Matrix (Fin r) (Fin s) F[X]}
    (ind : Independent D) : (gram D).det ≠ 0 := by
  intro e
  obtain ⟨x, ne, z⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr e
  apply ne
  apply ind
  apply zero_squares
  rw [← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec]
  exact (congrArg (fun y => x ⬝ᵥ y) z).trans (dotProduct_zero x)

end
end SLC.Saturated
