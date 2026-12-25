import SLC.Paper.Chain
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Integer

/-!
# Integer obstruction for Lemma 28

An additive transition relation on the lattice suffices. Starting with
any path, add a large natural multiple of each edge's successor to that
edge. This keeps the path integral and makes the first component negative
at every new source. The additional strict bound on the linear part
respects addition, so induction removes all phases. This argument avoids a
separate transfer theorem for the integer hull.
-/

namespace SLC.Chain

open Finset Ranking

variable {n d : ℕ}

def ClosedAdd (R : Vec n → Vec n → Prop) : Prop :=
  ∀ x y u v, R x y → R u v → R (x+u) (y+v)

private theorem ClosedAdd.accumulate {R : Vec n → Vec n → Prop} (h : ClosedAdd R)
    {x y u v : Vec n} (p : R x y) (q : R u v) (m : ℕ) :
    R (x + m • u) (y + m • v) := by
  induction m with
  | zero => simpa only [zero_smul,add_zero] using p
  | succ m ih =>
    rw [succ_nsmul, succ_nsmul, ← add_assoc, ← add_assoc]
    exact h _ _ _ _ ih q

private def linear (f : Affine n) : Vec n →+ ℚ where
  toFun x := ∑ j, f.coeff j * (x j : ℚ)
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, Int.cast_add, mul_add, sum_add_distrib]

private theorem eval_eq (f : Affine n) (x : Vec n) :
    f.eval x = f.constant + linear f x := rfl

private def Measure (R : Vec n → Vec n → Prop) (d : ℕ) (f : ℕ → Affine n) : Prop :=
  ∀ x y, R x y → ∃ i < d, 0 ≤ (f i).eval x ∧ ∀ j ≤ i, linear (f j) y ≤ -1

private theorem Measure.excludes {R : Vec n → Vec n → Prop} {f : ℕ → Affine n}
    (h : Measure R d f) (closed : ClosedAdd R) (x : ℕ → Vec n)
    (walk : ∀ j < d+1, R (x j) (x (j+1))) : False := by
  induction d generalizing R f x with
  | zero =>
    obtain ⟨i,hi,_⟩ := h _ _ (walk 0 (by decide))
    exact Nat.not_lt_zero _ hi
  | succ d ih =>
    let L := linear (f 0)
    let b := min 0 (-(f 0).constant)
    have bn : b ≤ 0 := min_le_left _ _
    let S := fun u v => R u v ∧ L u < b
    have add : ClosedAdd S := by
      intro u v s t p q
      refine ⟨closed _ _ _ _ p.1 q.1,?_⟩
      rw [map_add]
      linarith only [p.2,q.2,bn]
    have tail : Measure S d (fun j => f (j+1)) := by
      intro u v e
      obtain ⟨i,hi,on,drop⟩ := h u v e.1
      cases i with
      | zero =>
        rw [eval_eq] at on
        have neg : linear (f 0) u < -(f 0).constant := e.2.trans_le (min_le_right _ _)
        linarith only [on,neg]
      | succ i =>
        exact ⟨i,Nat.lt_of_succ_lt_succ hi,on,fun j hj => drop _ (Nat.succ_le_succ hj)⟩
    let weight (j : ℕ) := max 0 (L (x j) - b)
    obtain ⟨m,hm⟩ := exists_nat_gt (∑ j ∈ range (d+1), weight j)
    apply ih tail add (fun j => x j + m • x (j+1))
    intro j hj
    have first := walk j (by omega)
    refine ⟨closed.accumulate first (walk _ (by omega)) m,?_⟩
    have large : L (x j) - b < (m : ℚ) :=
      lt_of_le_of_lt ((le_max_right _ _).trans
        (single_le_sum (f := weight) (fun _ _ => le_max_left _ _) (mem_range.mpr hj))) hm
    obtain ⟨i,_,_,drop⟩ := h _ _ first
    have dec : L (x (j+1)) ≤ -1 := drop 0 (Nat.zero_le i)
    rw [map_add,map_nsmul,nsmul_eq_mul]
    linarith only [large,mul_le_mul_of_nonneg_left dec (Nat.cast_nonneg m)]

/-- An integer tuple ranking the displacement loop bounds every path in
the original additive relation, without requiring the relation to have
a matrix presentation. -/
theorem integer_bound {R : Vec n → Vec n → Prop} (closed : ClosedAdd R)
    {k : ℕ} {f : Fin (k+1) → Affine n}
    (h : Multiphase (fun x z => R x (z-x)) (fun i => (f i).eval)) :
    ∀ x, ¬ PathFrom R x (k+1+1) := by
  let g (j : ℕ) := if hj : j < k+1 then f ⟨j,hj⟩ else f 0
  have h' : Measure R (k+1) g := by
    intro x y e
    have ok : R x (x+y-x) := by rwa [add_sub_cancel_left]
    obtain ⟨i,on,_,drop⟩ := h x (x+y) ok
    refine ⟨i.val,i.isLt,?_,?_⟩
    · simpa only [g,dif_pos i.isLt] using on
    · intro j hj
      have lt := hj.trans_lt i.isLt
      have dec := drop ⟨j,lt⟩ hj
      simp only [eval_eq,map_add] at dec
      simp only [g,dif_pos lt]
      linarith only [dec]
  rintro _ ⟨x,_,walk⟩
  exact h'.excludes closed x walk

def castVec (x : Vec n) : Fin n → ℚ := fun j => x j

theorem castVec_add (x y : Vec n) : castVec (x+y) = castVec x + castVec y := by
  ext
  simp [castVec]

theorem castVec_sub (x y : Vec n) : castVec (x-y) = castVec x - castVec y := by
  ext
  simp [castVec]

/-- A common positive integer scale works simultaneously at each point
of any finite list of rational vectors. -/
theorem clear_path (x : ℕ → Fin n → ℚ) (d : ℕ) :
    ∃ (m : ℕ) (z : ℕ → Vec n), 0 < m ∧
      ∀ j ≤ d, castVec (z j) = (m : ℚ) • x j := by
  let M : Matrix (Fin (d+1)) (Fin n) ℚ := Matrix.of fun j => x j.val
  have pos : 0 < M.den := Nat.pos_of_ne_zero M.den_ne_zero
  have p : (0 : ℚ) < M.den := Nat.cast_pos.mpr pos
  let z (j : ℕ) := if h : j < d+1 then fun i => M.num ⟨j,h⟩ i else (0 : Vec n)
  refine ⟨M.den,z,pos,?_⟩
  intro j hj
  funext i
  have lt := Nat.lt_succ_of_le hj
  have eq := (div_eq_iff p.ne').mp (M.num_div_den ⟨j,lt⟩ i)
  rw [mul_comm] at eq
  simp only [castVec,z,dif_pos lt,Pi.smul_apply,smul_eq_mul]
  exact eq

end SLC.Chain
