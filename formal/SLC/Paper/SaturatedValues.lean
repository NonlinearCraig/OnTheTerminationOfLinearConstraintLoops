import SLC.Paper.SaturatedCore
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Fibers of a polynomial projector

Evaluation is treated as a surjective ring homomorphism. The no-root
argument only needs a homomorphism to an ordered field, so it also works
at irrational arguments for polynomials over the rationals.
-/

namespace SLC.Saturated
open Matrix
noncomputable section

variable {l s : ℕ} {A B : Type} [CommRing A] [Field B]
  {L : Matrix (Fin l) (Fin s) A} {K : Matrix (Fin s) (Fin s) A} {h : A}
  (p : Acts L K h) (f : A →+* B)

def Q (K : Matrix (Fin s) (Fin s) A) (h : A) := h • (1 : Matrix (Fin s) (Fin s) A) - K

/-- The kernel condition in terms of the scaled fixed points. -/
theorem kernel_iff (v : Fin s → B) :
    (Q K h).map f *ᵥ v = 0 ↔ K.map f *ᵥ v = f h • v := by
  have e : (Q K h).map f = f h • (1 : Matrix (Fin s) (Fin s) B) - K.map f := by
    ext i j
    simp [Q, Matrix.one_apply, apply_ite f]
  rw [e, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, eq_comm]

include p

theorem Acts.square_map : K.map f * K.map f = f h • K.map f := by
  ext i j
  rw [← RingHom.map_matrix_mul, p.square]
  simp

theorem Acts.kill_map : L.map f * K.map f = 0 := by
  ext i j
  rw [← RingHom.map_matrix_mul, p.kill]
  simp

/-- A symmetric square-zero matrix over an ordered field vanishes.
A Bézout identity for the entries rules out this case at every point. -/
theorem Acts.den_ne [LinearOrder B] [IsStrictOrderedRing B] (prim : Primitive K) :
    f h ≠ 0 := by
  intro hz
  have square := p.square_map f
  rw [hz, zero_smul] at square
  have zero (i j) : f (K i j) = 0 := by
    have eq : ∑ u, f (K i u) * f (K i u) = 0 := by
      have e : (K.map f * K.map f) i i = 0 := congrArg (fun M => M i i) square
      have sym (u) : K u i = K i u := congrArg (fun M => M i u) p.symm
      simpa only [Matrix.mul_apply, Matrix.map_apply, sym] using e
    have nn (u) : 0 ≤ f (K i u) * f (K i u) := mul_self_nonneg _
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun u _ => nn u)).mp
      eq j (Finset.mem_univ _))
  obtain ⟨w, bez⟩ := prim
  have e := congrArg f bez
  simp only [map_sum, map_mul, zero, mul_zero, Finset.sum_const_zero, map_one] at e
  exact zero_ne_one e

theorem Acts.image_iff (ne : f h ≠ 0) (v : Fin s → B) :
    (∃ x, K.map f *ᵥ x = v) ↔ (Q K h).map f *ᵥ v = 0 := by
  rw [kernel_iff]
  constructor
  · rintro ⟨x, rfl⟩
    rw [mulVec_mulVec, p.square_map f, smul_mulVec]
  · intro fixed
    exact ⟨(f h)⁻¹ • v, by rw [mulVec_smul, fixed, inv_smul_smul₀ ne]⟩

theorem Acts.kernel_of_solution (y : Fin s → A) (e : L *ᵥ y = 0) :
    (Q K h).map f *ᵥ (f ∘ y) = 0 := by
  rw [kernel_iff]
  funext i
  rw [← RingHom.map_mulVec, p.fixes y e]
  simp

/-- Every vector in the fiber is realized by a polynomial solution.
The reverse implication also holds at an original rank drop. -/
theorem Acts.values (ne : f h ≠ 0) (onto : Function.Surjective f) (v : Fin s → B) :
    (∃ y, L *ᵥ y = 0 ∧ f ∘ y = v) ↔ ∃ x, K.map f *ᵥ x = v := by
  constructor
  · rintro ⟨y, e, rfl⟩
    exact (p.image_iff f ne _).mpr (p.kernel_of_solution f y e)
  · rintro ⟨x, rfl⟩
    choose z hz using fun i => onto (x i)
    refine ⟨K *ᵥ z, by rw [mulVec_mulVec, p.kill, zero_mulVec], ?_⟩
    have eq : f ∘ z = x := funext hz
    funext i
    rw [Function.comp_apply, RingHom.map_mulVec, eq]

end
end SLC.Saturated
