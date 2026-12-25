import SLC.Paper.IntegerHullCone
import SLC.Paper.IntegerHullGrid

/-!
# Homogeneous coordinates for the size bounds

Use a nonnegative scale and separate positive and negative parts of
both endpoints. The resulting cone is pointed and has m = 4n+1
coordinates. Project the integral rays back to integer pairs with a
nonnegative integer scale.
-/

namespace SLC.IntegerHull.Box
open Finset Separations

variable {n r : ℕ}

abbrev Col (n : ℕ) := Unit ⊕ Fin n ⊕ Fin n ⊕ Fin n ⊕ Fin n
abbrev Row (n r : ℕ) := Col n ⊕ Fin r

def head : Col n := .inl ()
def src (j : Fin n) : Col n := .inr (.inl j)
def negSrc (j : Fin n) : Col n := .inr (.inr (.inl j))
def tgt (j : Fin n) : Col n := .inr (.inr (.inr (.inl j)))
def negTgt (j : Fin n) : Col n := .inr (.inr (.inr (.inr j)))

theorem col_count (n : ℕ) : Fintype.card (Col n) = 4*n+1 := by
  simp [Col]
  omega

theorem row_count (n r : ℕ) : Fintype.card (Row n r) = 4*n+1+r := by
  rw [Fintype.card_sum,col_count,Fintype.card_fin]

def entries (P : Rows n r) (i : Fin r) : Col n → ℤ :=
  Sum.elim (fun _ => -P.rhs i)
    (Sum.elim (P.A i) (Sum.elim (-P.A i) (Sum.elim (P.B i) (-P.B i))))

def matrix (P : Rows n r) : Row n r → Col n → ℤ :=
  Sum.elim (fun i j => if i = j then 1 else 0) (entries P)

def Height (P : Rows n r) (H : ℕ) :=
  ∀ i, (P.rhs i).natAbs ≤ H ∧ (∀ j, (P.A i j).natAbs ≤ H) ∧ ∀ j, (P.B i j).natAbs ≤ H

theorem matrix_height (P : Rows n r) {H : ℕ} (pos : 1 ≤ H) (h : Height P H) :
    ∀ i j, (matrix P i j).natAbs ≤ H := by
  rintro (i|i) j
  · simp only [matrix,Sum.elim_inl]
    split <;> simp [pos]
  · rcases j with _|j|j|j|j
    · simpa [matrix,entries] using (h i).1
    · exact (h i).2.1 j
    · simpa [matrix,entries] using (h i).2.1 j
    · exact (h i).2.2 j
    · simpa [matrix,entries] using (h i).2.2 j

def proj : (Col n → ℚ) →ₗ[ℚ] QEdge n where
  toFun x := (fun j => x (src j) - x (negSrc j),fun j => x (tgt j) - x (negTgt j))
  map_add' x y := by ext <;> simp <;> ring
  map_smul' t x := by ext <;> simp [mul_sub]

def projZ (x : Col n → ℤ) : ZEdge n :=
  (fun j => x (src j) - x (negSrc j),fun j => x (tgt j) - x (negTgt j))

theorem lift_proj (x : Col n → ℤ) : liftPair (projZ x) = proj (up x) := by
  rw [show projZ x = ((projZ x).1,(projZ x).2) from rfl,liftPair_apply]
  ext <;> simp [castVec,projZ,proj,up]

private theorem unit_value (P : Rows n r) (i : Col n) (x : Col n → ℚ) :
    value (matrix P (.inl i)) x = x i := by
  simp [matrix,value_eq,ite_mul,apply_ite (fun q : ℤ => (q:ℚ))]

theorem pointed (P : Rows n r) : Pointed (matrix P) := by
  intro x h
  funext j
  exact (unit_value P j x).symm.trans (h (.inl j))

theorem feasible_iff (P : Rows n r) (x : Col n → ℚ) :
    Feasible (matrix P) x ↔ (∀ j, 0 ≤ x j) ∧
      ∀ i, x head * P.rhs i ≤ form P i (proj x) := by
  have eq (i : Fin r) :
      value (matrix P (.inr i)) x = form P i (proj x) - x head * P.rhs i := by
    simp only [value_eq,matrix,entries,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
      Fintype.sum_unique,Pi.neg_apply,Int.cast_neg,neg_mul,sum_neg_distrib,
      form,proj,Chain.row_apply,LinearMap.coe_mk,AddHom.coe_mk,
      src,negSrc,tgt,negTgt,head,mul_sub,sum_sub_distrib]
    ring
  simp only [Feasible,Sum.forall,unit_value,eq,sub_nonneg]

def encode (z : QEdge n) : Col n → ℚ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun j => max (z.1 j) 0)
    (Sum.elim (fun j => max (-z.1 j) 0) (Sum.elim (fun j => max (z.2 j) 0)
      (fun j => max (-z.2 j) 0))))

theorem proj_encode (z : QEdge n) : proj (encode z) = z := by
  have aux (t : ℚ) : max t 0 - max (-t) 0 = t := by
    rcases le_total t 0 with le|le
    · rw [max_eq_right le,max_eq_left (neg_nonneg.mpr le),zero_sub,neg_neg]
    rw [max_eq_left le,max_eq_right (neg_nonpos.mpr le),sub_zero]
  ext <;> simp [proj,encode,src,negSrc,tgt,negTgt,aux]

theorem feasible_encode (P : Rows n r) {z : QEdge n} (e : Over ℚ P z.1 z.2) :
    Feasible (matrix P) (encode z) := by
  rw [feasible_iff,proj_encode]
  constructor
  · rintro (_|_|_|_|_)
    · exact zero_le_one
    all_goals exact le_max_right _ _
  · intro i
    rw [show encode z head = 1 from rfl,one_mul]
    exact e i

def Bounded (B : ℕ) (z : ZEdge n) :=
  (∀ j, (z.1 j).natAbs ≤ B) ∧ ∀ j, (z.2 j).natAbs ≤ B

theorem small_proj (P : Rows n r) (u : Col n → ℤ) (ok : Feasible (matrix P) (up u))
    {B : ℕ} (small : ∀ i, (u i).natAbs ≤ B) :
    (u head).toNat ≤ B ∧ Bounded B (projZ u) ∧
      ∀ i, ((u head).toNat:ℚ) * P.rhs i ≤ form P i (liftPair (projZ u)) := by
  obtain ⟨nn,h⟩ := (feasible_iff _ _).mp ok
  have pos (i) : 0 ≤ u i := by
    have v : (0:ℚ) ≤ u i := nn i
    exact_mod_cast v
  have height (i j) : (u i - u j).natAbs ≤ B := by
    have := pos i
    have := pos j
    have := small i
    have := small j
    omega
  have hh := small head
  refine ⟨by omega,⟨fun j => height _ _,fun j => height _ _⟩,fun i => ?_⟩
  rw [lift_proj,← Int.cast_natCast,Int.toNat_of_nonneg (pos _)]
  exact h i

def bound (n H : ℕ) := radius (4*n+1) H

/-- Each projected summand has integral endpoints and integral scale.
Scale zero gives a recession direction. -/
theorem decompose (P : Rows n r) {H : ℕ} (pos : 1 ≤ H) (h : Height P H)
    {z : QEdge n} (e : Over ℚ P z.1 z.2) :
    ∃ (J : Type) (_ : Fintype J) (v : J → ZEdge n) (s : J → ℕ) (w : J → ℚ),
      Fintype.card J ≤ 4*n+1+r ∧
      (∀ j, s j ≤ bound n H ∧ Bounded (bound n H) (v j) ∧
        ∀ i, (s j:ℚ) * P.rhs i ≤ form P i (liftPair (v j))) ∧
      (∀ j, 0 ≤ w j) ∧ ∑ j, w j * s j = 1 ∧ ∑ j, w j • liftPair (v j) = z := by
  obtain ⟨J,inst,u,w,size,ok,small,nn,eq⟩ :=
    expansion (matrix_height P pos h) (pointed P) (feasible_encode P e)
  rw [row_count] at size
  rw [col_count] at small
  let s (j : J) := (u j head).toNat
  refine ⟨J,inst,fun j => projZ (u j),s,w,size,fun j => small_proj _ _ (ok j) (small j),
    nn,?_,?_⟩
  · have cast (j : J) : (s j:ℚ) = up (u j) head := by
      have nz : (0:ℚ) ≤ u j head := ((feasible_iff _ _).mp (ok j)).1 _
      have nonneg : 0 ≤ u j head := by exact_mod_cast nz
      unfold s
      rw [← Int.cast_natCast,Int.toNat_of_nonneg nonneg]
      rfl
    simp only [cast]
    have eqh := congrFun eq head
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at eqh
    exact eqh
  · simp only [lift_proj,← map_smul,← map_sum,eq,proj_encode]

end SLC.IntegerHull.Box
