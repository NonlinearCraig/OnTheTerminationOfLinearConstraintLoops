import SLC.Covers
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Integer displacement witnesses for the joint spectrum

Two integer edges suffice to force the sign of the first gradient on
a chosen displacement, even when no single edge realizes it. By moving
both sources far enough along a common integral direction we remove one
component while retaining the two-edge property.
-/
namespace SLC.Spectrum

open Ranking Finset
variable {n d : ℕ} {E : Vec n → Vec n → Prop}

abbrev Slope (n : ℕ) := Vec n →+ ℚ

structure Rays (E : Vec n → Vec n → Prop) (d : ℕ) where
  x : Bool → Vec n
  w : Bool → Vec n
  v : ℕ → Vec n
  base : ∀ b, E (x b) (w b)
  mean : ∀ (L : Slope n) (c : ℚ), (∀ b, L (w b) ≤ c) → L (v 0) ≤ c
  shift : ∀ y u, E y u → ∀ j < d, ∀ m : ℕ, E (y+m • v j) (u+m • v (j+1))

private def descent (E : Vec n → Vec n → Prop) (d : ℕ) (L : ℕ → Slope n) (b : ℕ → ℚ) : Prop :=
  ∀ x w, E x w → ∃ i < d, 0 ≤ b i + L i x ∧ ∀ j ≤ i, L j w ≤ -1

private theorem negative (f : Rays E (d+1)) (L : Slope n)
    (dec : ∀ x w, E x w → L w ≤ -1) :
    L (f.v 0) ≤ -1 ∧ ∀ j ≤ d+1, L (f.v j) ≤ 0 := by
  have low := f.mean L (-1) fun b => dec _ _ (f.base b)
  refine ⟨low,?_⟩
  rintro (_|j) hj
  · linarith only [low]
  by_contra! pos
  obtain ⟨m,hm⟩ := exists_nat_gt ((-1-L (f.w false)) / L (f.v (j+1)))
  have bound := dec _ _ (f.shift _ _ (f.base false) j (by omega) m)
  rw [map_add,map_nsmul,nsmul_eq_mul] at bound
  linarith only [bound,(div_lt_iff₀ pos).mp hm]

private theorem exclude (f : Rays E d) {L : ℕ → Slope n} {b : ℕ → ℚ}
    (h : descent E d L b) : False := by
  induction d generalizing E L b with
  | zero =>
    obtain ⟨i,hi,_⟩ := h _ _ (f.base false)
    exact Nat.not_lt_zero _ hi
  | succ d ih =>
    have dec (x w) (e : E x w) : L 0 w ≤ -1 := by
      obtain ⟨i,_,_,drop⟩ := h x w e
      exact drop 0 (Nat.zero_le _)
    obtain ⟨low,nn⟩ := negative f _ dec
    let S := fun x w => E x w ∧ b 0 + L 0 x < 0
    have rest : descent S d (fun i => L (i+1)) (fun i => b (i+1)) := by
      intro x w e
      obtain ⟨i,hi,on,drop⟩ := h x w e.1
      cases i with
      | zero => exact (e.2.not_ge on).elim
      | succ i => exact ⟨i,by omega,on,fun j hj => drop _ (Nat.succ_le_succ hj)⟩
    obtain ⟨m,hm⟩ := exists_nat_gt (b 0 + max (L 0 (f.x true)) (L 0 (f.x false)))
    apply ih _ rest
    refine ⟨fun i => f.x i + m • f.v 0,fun i => f.w i + m • f.v 1,
      fun j => f.v j + m • f.v (j+1),?_,?_,?_⟩
    · intro i
      refine ⟨f.shift _ _ (f.base i) 0 (by omega) m,?_⟩
      rw [map_add,map_nsmul,nsmul_eq_mul]
      have upper : L 0 (f.x i) ≤ max (L 0 (f.x true)) (L 0 (f.x false)) := by
        cases i
        · exact le_max_right _ _
        · exact le_max_left _ _
      linarith only [upper,hm,mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α := ℚ) m)]
    · intro l c hc
      rw [map_add,← le_sub_iff_add_le]
      apply f.mean
      intro i
      rw [le_sub_iff_add_le,← map_add]
      exact hc i
    · intro y u e j hj k
      simp only [smul_add,smul_smul,← add_assoc]
      refine ⟨f.shift _ _ (f.shift _ _ e.1 j (by omega) k) (j+1) (by omega) (k*m),?_⟩
      simp only [map_add,map_nsmul]
      simp only [nsmul_eq_mul]
      have a := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℚ) k) (nn j (by omega))
      have z := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℚ) (k*m)) (nn (j+1) (by omega))
      linarith only [a,z,e.2]

private def slope (f : Affine n) : Slope n where
  toFun x := ∑ i, f.coeff i * (x i : ℚ)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply,Int.cast_add,mul_add,sum_add_distrib]

theorem Rays.lower {k : ℕ} (f : Rays E d) (bound : k+1 ≤ d)
    {R : Vec n → Vec n → Prop} (link : ∀ x w, E x w → R x (x+w))
    {g : Fin (k+1) → Affine n} (rank : Multiphase R fun i => (g i).eval) : False := by
  let F := fun i => if h : i < k+1 then g ⟨i,h⟩ else g 0
  apply exclude f (L := fun i => slope (F i)) (b := fun i => (F i).constant)
  intro x w e
  obtain ⟨i,on,_,drop⟩ := rank _ _ (link x w e)
  refine ⟨i,i.isLt.trans_le bound,?_,?_⟩
  · simp only [F,dif_pos i.isLt]
    exact on
  · intro j hj
    have lt := hj.trans_lt i.isLt
    have h := drop ⟨j,lt⟩ hj
    have eq (a : Affine n) (z : Vec n) : a.eval z = a.constant + slope a z := rfl
    simp only [eq,map_add] at h
    simp only [F,dif_pos lt]
    linarith only [h]

end SLC.Spectrum
