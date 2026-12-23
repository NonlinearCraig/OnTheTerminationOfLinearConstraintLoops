import SLC.Paper.AffineThresholdExact
import Mathlib.Data.Rat.Cast.Order

/-!
# Transport of affine data under scalar extension

A chart identifies rational and field-valued states coordinatewise.
Preservation of the guard and update on rational points is stable under
the clock and the difference update, and therefore under the reduction
from depth to runtime.
-/

namespace SLC.AffineThreshold
noncomputable section
variable {K X Y I J : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module ℚ X] [AddCommGroup Y] [Module K Y]
variable {m n k : ℕ} (e : Chart ℚ X J) (f : Chart K Y J)

namespace Chart

def point (x : X) : Y := f.symm (fun j => (e x j : K))

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem point_coord (x : X) (j : J) : f (point e f x) j = (e x j : K) :=
  congrFun (f.apply_symm_apply _) j

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem point_extend (z : X × ℚ) :
    point e.extend f.extend z = (point e f z.1,(z.2 : K)) := rfl

theorem point_add (x y : X) :
    point e f (x+y) = point e f x + point e f y := by
  apply f.injective
  funext j
  simp only [map_add,Pi.add_apply,point_coord,Rat.cast_add]

theorem point_sub (x y : X) :
    point e f (x-y) = point e f x - point e f y := by
  apply f.injective
  funext j
  simp only [map_sub,Pi.sub_apply,point_coord,Rat.cast_sub]

theorem point_smul (a : ℚ) (x : X) :
    point e f (a • x) = (a : K) • point e f x := by
  apply f.injective
  funext j
  simp only [map_smul,Pi.smul_apply,smul_eq_mul,point_coord,Rat.cast_mul]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem point_zero : point e f 0 = 0 := by
  apply f.injective
  funext j
  simp only [point_coord,map_zero,Pi.zero_apply,Rat.cast_zero]

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem point_number (q : Fin n ≃ J) (x : X) :
    point (e.number q) (f.number q) x = point e f x := by
  apply (f.number q).injective
  funext j
  rw [point_coord]
  exact (point_coord e f x (q j)).symm

end Chart

open Chart

structure Compatible (P : Loop ℚ X I) (Q : Loop K Y I) : Prop where
  guard : ∀ i x, Q.G i (point e f x) = (P.G i x : K)
  rhs : ∀ i, Q.b i = (P.b i : K)
  update : ∀ x, Q.F (point e f x) = point e f (P.F x)
  offset : Q.u = point e f P.u

namespace Compatible

variable {e f} {P : Loop ℚ X I} {Q : Loop K Y I} (h : Compatible e f P Q)

include h

theorem edge (x y : X) : Q.Edge (point e f x) (point e f y) ↔ P.Edge x y := by
  rw [Loop.edge_iff,Loop.edge_iff,h.update,h.offset,← point_add]
  simp only [h.guard,h.rhs,Rat.cast_le]
  apply and_congr_right
  intro _
  constructor
  · intro same
    apply e.injective
    funext i
    apply Rat.cast_injective (α := K)
    rw [← point_coord e f,← point_coord e f,same]
  · exact fun hy => congrArg (point e f) hy

theorem diff : Compatible e f P.diff Q.diff := by
  refine ⟨h.guard,h.rhs,fun x => ?_,h.offset⟩
  change Q.F (point e f x) - point e f x = point e f (P.F x - x)
  rw [h.update,point_sub]

theorem clock (k : ℕ) (a : ℚ) :
    Compatible e.extend.extend f.extend.extend (P.clock k a) (Q.clock k (a : K)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro (i|⟨_|_,_|_⟩) z
    · change Q.G i (point e f z.1.1) - Q.b i * (z.1.2 : K) =
        ((P.G i z.1.1 - P.b i * z.1.2 : ℚ) : K)
      rw [h.guard,h.rhs,Rat.cast_sub,Rat.cast_mul]
    · rfl
    · exact (Rat.cast_neg _).symm
    · exact (Rat.cast_add _ _).symm
    · exact (Rat.cast_sub _ _).symm
  · rintro (i|⟨_|_,_|_⟩)
    · exact Rat.cast_zero.symm
    · exact Rat.cast_zero.symm
    · change -(k : K) = ((-(k : ℚ) : ℚ) : K)
      rw [Rat.cast_neg,Rat.cast_natCast]
    · exact Rat.cast_one.symm
    · change -(1 : K) = ((-1 : ℚ) : K)
      rw [Rat.cast_neg,Rat.cast_one]
  · intro z
    change ((Q.F (point e f z.1.1) + (z.1.2 : K) • Q.u,(a : K) * z.1.2),(z.2 : K)) =
      ((point e f (P.F z.1.1 + z.1.2 • P.u),((a*z.1.2 : ℚ) : K)),(z.2 : K))
    rw [h.update,h.offset,point_add,point_smul,Rat.cast_mul]
  · change (((0 : Y),(0 : K)),(1 : K)) =
      ((point e f 0,((0 : ℚ) : K)),((1 : ℚ) : K))
    rw [point_zero,Rat.cast_zero,Rat.cast_one]

theorem toTime (k : ℕ) :
    Compatible e.extend.extend f.extend.extend (P.toTime k) (Q.toTime k) := by
  simpa only [Loop.toTime,Rat.cast_zero] using h.diff.clock k 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem numbered (q : Fin n ≃ J) (r : Fin m ≃ I) :
    Compatible (vector ℚ _) (vector K _)
      (P.numbered (e.number q) r) (Q.numbered (f.number q) r) := by
  have same (x : Fin n → ℚ) :
      (f.number q).symm (fun i => (x i : K)) = point e f ((e.number q).symm x) := by
    rw [← point_number e f q]
    simp only [point,LinearEquiv.apply_symm_apply]
  refine ⟨?_,fun i => h.rhs (r i),?_,?_⟩
  · intro i x
    change Q.G (r i) ((f.number q).symm (fun i => (x i : K))) = _
    rw [same,h.guard]
    rfl
  · intro x
    change f.number q (Q.F ((f.number q).symm (fun i => (x i : K)))) = _
    rw [same,h.update]
    funext i
    exact point_coord e f _ (q i)
  · change f.number q Q.u = _
    rw [h.offset]
    funext i
    exact point_coord e f _ (q i)

theorem small {L : ℕ} (s : P.SmallPath e k L) : Q.SmallPath f k L := by
  obtain ⟨x,run,small⟩ := s
  refine ⟨fun j => point e f (x j),fun j hj => (h.edge _ _).mpr (run j hj),?_⟩
  intro i
  rw [point_coord]
  exact_mod_cast small i

end Compatible
end
end SLC.AffineThreshold
