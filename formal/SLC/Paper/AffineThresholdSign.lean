import SLC.Paper.AffineThresholdScale
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Prod

/-!
# Nonnegative simulation of a linear map

The doubled matrix acts on a pair of positive coordinates per row.
Its row sums are the absolute row sums of the original matrix divided by
the chosen scaling factor. The difference of the two halves follows the
original map with this same contraction.
-/

namespace SLC.AffineThreshold

variable {K X I J : Type} [Field K] [AddCommGroup X] [Module K X]

abbrev Chart (K X J : Type) [Field K] [AddCommGroup X] [Module K X] :=
  X ≃ₗ[K] (J → K)

namespace Chart

def vector (K J : Type) [Field K] : Chart K (J → K) J := LinearEquiv.refl _ _

def extend (e : Chart K X J) : Chart K (X × K) (Option J) where
  toFun z i := Option.casesOn i z.2 (e z.1)
  invFun z := (e.symm (fun j => z (some j)),z none)
  left_inv z := Prod.ext (e.symm_apply_apply z.1) rfl
  right_inv z := by
    funext i
    cases i with
    | none => rfl
    | some j => exact congrFun (e.apply_symm_apply (fun j => z (some j))) j
  map_add' z w := by
    funext i
    cases i with
    | none => rfl
    | some j => exact congrFun (map_add e z.1 w.1) j
  map_smul' a z := by
    funext i
    cases i with
    | none => rfl
    | some j => exact congrFun (map_smul e a z.1) j

end Chart

namespace Sign

abbrev Doubled (K J : Type) := (Bool × J) → K

def read : Doubled K J →ₗ[K] (J → K) where
  toFun z i := z (false,i) - z (true,i)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,add_sub_add_comm]
  map_smul' a x := by
    funext i
    simp only [Pi.smul_apply,RingHom.id_apply,smul_sub]

variable [Fintype J] [DecidableEq J]

def base (K : Type) [Field K] (i : J) : J → K := fun j => if i = j then 1 else 0

def coeff (M : (J → K) →ₗ[K] (J → K)) (i j : J) : K :=
  M (base K j) i

theorem by_column (M : (J → K) →ₗ[K] (J → K)) (x : J → K) (i : J) :
    M x i = ∑ j, coeff M i j * x j := by
  have split : x = ∑ j, x j • base K j := by
    funext i
    simp [Finset.sum_apply,base]
  conv => lhs; rw [split]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coeff]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

variable [LinearOrder K] [IsStrictOrderedRing K]

def put (x : J → K) : Doubled K J
  | (false,j) => max (x j) 0
  | (true,j) => max (-x j) 0

omit [Fintype J] [DecidableEq J] in
theorem read_put (x : J → K) : read (put x) = x := by
  funext j
  change max (x j) 0 - max (-x j) 0 = x j
  rcases le_total (x j) 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

omit [Fintype J] [DecidableEq J] in
theorem put_box {x : J → K} (small : ∀ j, |x j| ≤ 1) :
    ∀ i, 0 ≤ put x i ∧ put x i ≤ 1 := by
  rintro ⟨_|_,j⟩
  · exact ⟨le_max_right _ _,max_le (abs_le.mp (small j)).2 zero_le_one⟩
  · exact ⟨le_max_right _ _,max_le (neg_le.mp (abs_le.mp (small j)).1) zero_le_one⟩

variable (M : (J → K) →ₗ[K] (J → K)) (B : K)

def weight (i j : Bool × J) : K :=
  B⁻¹ * max (if i.1 = j.1 then coeff M i.2 j.2 else -coeff M i.2 j.2) 0

def act : Doubled K J →ₗ[K] Doubled K J where
  toFun z i := ∑ j, weight M B i j * z j
  map_add' x y := by
    funext i
    simp only [Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

omit [Fintype J] in
theorem weight_nonneg (hB : 1 ≤ B) (i j : Bool × J) :
    0 ≤ weight M B i j :=
  mul_nonneg (inv_nonneg.mpr (zero_le_one.trans hB)) (le_max_right _ _)

def ScaleOK : Prop := 1 ≤ B ∧ ∀ i, (∑ j, |coeff M i j|) ≤ B

def scale : K := 1 + ∑ i, ∑ j, |coeff M i j|

theorem scale_ok : ScaleOK M (scale M) := by
  have nn (i : J) : 0 ≤ ∑ j, |coeff M i j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => nn i),fun i => ?_⟩
  exact (Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left zero_le_one)

theorem abs_parts (x : K) : max x 0 + max (-x) 0 = |x| := by
  rcases le_total x 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_add,abs_of_nonpos h]
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),add_zero,abs_of_nonneg h]

theorem row_sum (h : ScaleOK M B) (i : Bool × J) :
    (∑ j, weight M B i j) ≤ 1 := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,← Finset.sum_add_distrib]
  have eq : (∑ j, (weight M B i (true,j) + weight M B i (false,j))) =
      B⁻¹ * ∑ j, |coeff M i.2 j| := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rcases i with ⟨_|_,i⟩
    · simp only [weight,Bool.false_eq_true,↓reduceIte,← mul_add]
      rw [add_comm,abs_parts]
    · simp only [weight,Bool.true_eq_false,↓reduceIte,← mul_add,abs_parts]
  rw [eq,inv_mul_le_iff₀ (zero_lt_one.trans_le h.1),mul_one]
  exact h.2 _

theorem act_box (h : ScaleOK M B) {z : Doubled K J}
    (box : ∀ i, 0 ≤ z i ∧ z i ≤ 1) : ∀ i, 0 ≤ act M B z i ∧ act M B z i ≤ 1 := by
  intro i
  change 0 ≤ ∑ j, weight M B i j * z j ∧ (∑ j, weight M B i j * z j) ≤ 1
  refine ⟨Finset.sum_nonneg fun j _ =>
    mul_nonneg (weight_nonneg M B h.1 i j) (box j).1,?_⟩
  exact (Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right (weight_nonneg M B h.1 i j) (box j).2).trans (row_sum M B h i)

theorem act_read (z : Doubled K J) :
    read (act M B z) = B⁻¹ • M (read z) := by
  funext i
  change (∑ j, weight M B (false,i) j * z j) - (∑ j, weight M B (true,i) j * z j) =
    B⁻¹ * M (read z) i
  rw [by_column M,Fintype.sum_prod_type,Fintype.sum_prod_type,Fintype.sum_bool,
    Fintype.sum_bool,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [weight,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
  change _ = B⁻¹ * (coeff M i j * (z (false,j) - z (true,j)))
  rcases le_total (coeff M i j) 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h)]
    ring

end Sign
end SLC.AffineThreshold
