import SLC.Paper.IntegerHullCoordinates

/-!
# Bounded rational point generators

Normalize the positive-scale integer rays. The normalized points have
bounded numerators and bounded common denominator per point. Directions
at scale zero remain in the recession cone.
-/

namespace SLC.IntegerHull.Box
open Finset Separations

variable {n r H B : ℕ} {P : Rows n r}

def Point (P : Rows n r) (B : ℕ) :=
  {p : ZEdge n × ℕ // Bounded B p.1 ∧ 0 < p.2 ∧ p.2 ≤ B ∧
    ∀ i, (p.2:ℚ) * P.rhs i ≤ form P i (liftPair p.1)}

namespace Point

def num (p : Point P B) := p.val.1
def den (p : Point P B) := p.val.2

def normalized (p : Point P B) : QEdge n := (p.den:ℚ)⁻¹ • liftPair p.num

theorem pos (p : Point P B) : 0 < p.den := p.property.2.1

theorem cleared (p : Point P B) : liftPair p.num = (p.den:ℚ) • p.normalized := by
  rw [normalized,smul_inv_smul₀ (Nat.cast_ne_zero.mpr p.pos.ne')]

theorem feasible (p : Point P B) : Over ℚ P p.normalized.1 p.normalized.2 := by
  intro i
  have e : (p.den:ℚ) * P.rhs i ≤ form P i (liftPair p.num) := p.property.2.2.2 i
  rw [p.cleared,map_smul,smul_eq_mul] at e
  exact (mul_le_mul_iff_right₀ (Nat.cast_pos.mpr p.pos)).mp e

private def digit (z : ℤ) (hz : z.natAbs ≤ B) : Fin (2*B+1) :=
  ⟨(z + B).toNat,by omega⟩

private theorem digit_inj {x y : ℤ} {hx : x.natAbs ≤ B} {hy : y.natAbs ≤ B}
    (h : digit x hx = digit y hy) : x = y := by
  have eq : (x + B).toNat = (y + B).toNat := congrArg Fin.val h
  omega

private def encode (p : Point P B) :
    (Fin n → Fin (2*B+1)) × (Fin n → Fin (2*B+1)) × Fin (B+1) :=
  (fun j => digit _ (p.property.1.1 j),fun j => digit _ (p.property.1.2 j),
    ⟨p.den,Nat.lt_succ_of_le p.property.2.2.1⟩)

instance : Finite (Point P B) := by
  apply Finite.of_injective encode
  intro p q eq
  have src := congrArg Prod.fst eq
  have tgt := congrArg Prod.fst (congrArg Prod.snd eq)
  have den := congrArg Fin.val (congrArg Prod.snd (congrArg Prod.snd eq))
  apply Subtype.ext
  exact Prod.ext (Prod.ext (funext fun j => digit_inj (hx := p.property.1.1 j) (hy := q.property.1.1 j) (congrFun src j))
    (funext fun j => digit_inj (hx := p.property.1.2 j) (hy := q.property.1.2 j) (congrFun tgt j))) den

end Point

theorem rational_bounded_generators (P : Rows n r) (pos : 1 ≤ H) (h : Height P H)
    (z : QEdge n) :
    Over ℚ P z.1 z.2 ↔ Generated P (Point.normalized (P := P) (B := bound n H)) z := by
  refine ⟨fun e => ?_,Generated.feasible Point.feasible⟩
  obtain ⟨J,inst,v,s,w,_,ok,nn,mass,sum⟩ := decompose P pos h e
  have some : ∃ j, s j ≠ 0 := by
    by_contra! none
    simp [none] at mass
  obtain ⟨i,hi⟩ := some
  let pt (j : J) (hj : s j ≠ 0) : Point P (bound n H) :=
    ⟨(v j,s j),(ok j).2.1,Nat.pos_of_ne_zero hj,(ok j).1,(ok j).2.2⟩
  let u (j : J) := if hj : s j = 0 then pt i hi else pt j hj
  let a (j : J) := w j * (s j:ℚ)
  refine ⟨_,⟨J,inst,u,a,fun _ => trivial,fun j => mul_nonneg (nn j) (Nat.cast_nonneg _),
    mass,rfl⟩,fun k => ?_⟩
  rw [map_sub,← sum,map_sum,map_sum,sub_nonneg]
  apply sum_le_sum
  intro j _
  by_cases hj : s j = 0
  · have ray : 0 ≤ form P k (liftPair (v j)) := by simpa [hj] using (ok j).2.2 k
    simp only [a,hj,Nat.cast_zero,mul_zero,zero_smul,map_zero,map_smul,smul_eq_mul]
    exact mul_nonneg (nn j) ray
  · have eq : liftPair (v j) = (s j:ℚ) • (u j).normalized := by
      simp only [u,dif_neg hj]
      exact (pt j hj).cleared
    rw [eq,← mul_smul]

end SLC.IntegerHull.Box
