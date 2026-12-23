import SLC.Paper.IntegerHullConvex

/-!
# Depth-preserving transfer to the rational integer hull

Balance the integer representatives of each hull edge. Each original
component is then bounded above at each representative by its value
at the average plus a fixed offset. Raise the constants by these
offsets. At the first nonnegative component of the new tuple, all
earlier components of the original tuple are negative at every
representative. All required decreases therefore survive averaging.
-/

namespace SLC.IntegerHull

open Ranking Finset

variable {n r k d : ℕ} {P : Rows n r}

def Depth (R : QVec n → QVec n → Prop) (d : ℕ) : Prop :=
  ∃ a b, Chain.Rank (K := ℚ) R d a b

/-- Index k means positive depth k+1, as in Ranking.Multiphase. -/
def IntegerRank (R : Vec n → Vec n → Prop) (k : ℕ) : Prop :=
  ∃ f : Fin (k+1) → Affine n, Multiphase R fun i => (f i).eval

theorem Depth.mono {R S : QVec n → QVec n → Prop} (h : Depth S d)
    (sub : ∀ x y, R x y → S x y) : Depth R d := by
  obtain ⟨a,b,t⟩ := h
  exact ⟨a,b,fun x y e => t x y (sub x y e)⟩

private def shift (M : Fin n → ℕ) (f : Affine n) : ℚ :=
  ∑ j, |f.coeff j| * M j

private theorem compare (M : Fin n → ℕ) (f : Affine n) (u v : Vec n)
    (diff : ∀ j, |u j - v j| ≤ (M j:ℤ)) :
    Chain.row f.coeff (castVec u) ≤ Chain.row f.coeff (castVec v) + shift M f := by
  rw [← sub_le_iff_le_add',← map_sub,Chain.row_apply]
  apply sum_le_sum
  intro j _
  have p : |(u j:ℚ) - v j| ≤ (M j:ℚ) := by exact_mod_cast diff j
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left p (abs_nonneg _)

private theorem average_upper {I : Type} [Fintype I] (z : I → ZEdge n)
    (M : Fin n → ℕ) (diff : ∀ i l j, (z i).1 j - (z l).1 j ≤ M j)
    (pos : 0 < (Fintype.card I : ℚ)) {x : QVec n}
    (avg : ∑ i, castVec (z i).1 = (Fintype.card I : ℚ) • x) (f : Affine n) (i : I) :
    f.eval (z i).1 ≤ Chain.row f.coeff x + (f.constant + shift M f) := by
  let a := Chain.row f.coeff
  have h (l : I) : a (castVec (z i).1) ≤ a (castVec (z l).1) + shift M f := by
    apply compare
    intro j
    exact abs_sub_le_iff.mpr ⟨diff i l j,diff l i j⟩
  have bound := sum_le_sum (s := univ) (fun l _ => h l)
  rw [sum_const,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,
    ← map_sum,avg,map_smul,smul_eq_mul,← mul_add] at bound
  have le := (mul_le_mul_iff_right₀ pos).mp bound
  change f.constant + a (castVec (z i).1) ≤ a x + _
  linarith only [le]

private theorem average_lower {I : Type} [Fintype I] (z : I → ZEdge n)
    (pos : 0 < (Fintype.card I : ℚ)) {x y : QVec n}
    (src : ∑ i, castVec (z i).1 = (Fintype.card I : ℚ) • x)
    (tgt : ∑ i, castVec (z i).2 = (Fintype.card I : ℚ) • y)
    (f : Affine n) (dec : ∀ i, 1 ≤ f.eval (z i).1 - f.eval (z i).2) :
    1 ≤ Chain.row f.coeff x - Chain.row f.coeff y := by
  let a := Chain.row f.coeff
  have h (i : I) : 1 ≤ a (castVec (z i).1) - a (castVec (z i).2) := by
    have drop := dec i
    change 1 ≤ f.constant + a (castVec (z i).1) - (f.constant + a (castVec (z i).2)) at drop
    rwa [add_sub_add_left_eq_sub] at drop
  have bound := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_const,card_univ,nsmul_eq_mul,sum_sub_distrib,
    ← map_sum,← map_sum,src,tgt,map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub] at bound
  exact (mul_le_mul_iff_right₀ pos).mp bound

/-- The gradients are unchanged. A separate upward shift at each phase
makes one tuple work simultaneously on all edges of the convex hull. -/
theorem IntegerRank.to_hull (h : IntegerRank P.Step k) : Depth (hull P) (k+1) := by
  classical
  obtain ⟨f,rank⟩ := h
  obtain ⟨M,bal⟩ := balancedAverage P
  let g (j : ℕ) := if hj : j < k+1 then f ⟨j,hj⟩ else f 0
  have gf (j : Fin (k+1)) : g j.val = f j := dif_pos j.isLt
  let a (j : ℕ) := Chain.row (g j).coeff
  let b (j : ℕ) := (g j).constant + shift M (g j)
  refine ⟨a,b,fun x y e => ?_⟩
  obtain ⟨I,inst,z,hz,diff,pos,src,tgt⟩ := bal x y e
  have upper (i : I) (j : Fin (k+1)) : (f j).eval (z i).1 ≤ a j.val x + b j.val := by
    rw [← gf j]
    exact average_upper z M diff pos src _ i
  have occurs : ∃ j : ℕ, j < k+1 ∧ 0 ≤ a j x + b j := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.cast_pos.mp pos)
    obtain ⟨j,on,_⟩ := rank _ _ (hz i)
    exact ⟨j.val,j.isLt,on.trans (upper i j)⟩
  let j := Nat.find occurs
  have hj : j < k+1 ∧ 0 ≤ a j x + b j := Nat.find_spec occurs
  have first (l : ℕ) (lt : l < j) : a l x + b l < 0 :=
    lt_of_not_ge fun on => Nat.find_min occurs lt ⟨lt.trans hj.1,on⟩
  refine ⟨j,hj.1,hj.2,fun l hl => (first l hl).le,fun l hl => ?_⟩
  apply average_lower z pos src tgt (g l)
  intro i
  obtain ⟨u,on,_,drop⟩ := rank _ _ (hz i)
  have le : j ≤ u.val := le_of_not_gt fun lt => (first u.val lt).not_ge (on.trans (upper i u))
  let v : Fin (k+1) := ⟨l,hl.trans_lt hj.1⟩
  rw [show g l = f v from gf v]
  exact drop v (hl.trans le)

private def unit (j : Fin n) : QVec n := fun i => if j = i then 1 else 0

theorem as_row (a : QVec n →ₗ[ℚ] ℚ) :
    ∃ w, Chain.row w = a := by
  refine ⟨fun j => a (unit j),?_⟩
  ext x
  have e : ∑ j, x j • unit j = x := by
    funext i
    simp [sum_apply,unit,mul_ite]
  rw [Chain.row_apply]
  conv => rhs; rw [← e,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_smul,smul_eq_mul,mul_comm]

theorem Depth.restrict {R : QVec n → QVec n → Prop} {S : Vec n → Vec n → Prop}
    (h : Depth R (k+1)) (sub : ∀ x y, S x y → R (castVec x) (castVec y)) :
    IntegerRank S k := by
  obtain ⟨a,b,rank⟩ := h
  choose w hw using fun j => as_row (a j)
  let f (i : Fin (k+1)) : Affine n := ⟨w i.val,b i.val⟩
  have eq (i : Fin (k+1)) (x : Vec n) :
      (f i).eval x = a i.val (castVec x) + b i.val := by
    change b i.val + Chain.row (w i.val) (castVec x) = _
    rw [hw,add_comm]
  refine ⟨f,fun x y e => ?_⟩
  simpa only [eq] using Chain.rank_iff_multiphase.mp rank _ _ (sub x y e)

/-- Integer-hull transfer at every positive depth, including empty loops. -/
theorem rank_iff_hull (P : Rows n r) (k : ℕ) :
    IntegerRank P.Step k ↔ Depth (hull P) (k+1) :=
  ⟨IntegerRank.to_hull,fun h => h.restrict fun _ _ => hull_single⟩

theorem hasDepth_iff_hull (P : Rows n r) :
    HasDepth P.Step ↔ ∃ d, 1 ≤ d ∧ Depth (hull P) d := by
  constructor
  · rintro ⟨k,h⟩
    exact ⟨k+1,Nat.succ_pos _,(rank_iff_hull P k).mp h⟩
  · rintro ⟨d,hd,h⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
    exact ⟨k,(rank_iff_hull P k).mpr h⟩

end SLC.IntegerHull
