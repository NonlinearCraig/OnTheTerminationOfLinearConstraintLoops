import SLC.Paper.RegularSignsPolynomial
import SLC.Paper.Farkas
import Mathlib.Algebra.BigOperators.Fin

/-!
# Failure of the polynomial test

Setting the last window to zero leaves only D+1 varying blocks. The
normalizing row has the only nonzero right side. Evaluating the Farkas
identity on a one-block vector yields the successive difference bounds.
-/

namespace SLC.RegularSigns.Polynomial
open Finset

variable {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X] [Fintype I] {D : ℕ}
  {U V : I → X →ₗ[K] K} {e : X →ₗ[K] K}

private def cut (D : ℕ) (z : ℕ → X) (i : ℕ) := if i = D+1 then 0 else z i

private def block (G V : I → X →ₗ[K] K) (D : ℕ)
    (p : Fin (D+1) × I) : (ℕ → X) →ₗ[K] K where
  toFun z := G p.2 (cut D z p.1.val) + V p.2 (cut D z (p.1.val + 1))
  map_add' z w := by
    have h (t : ℕ) : cut D (z+w) t = cut D z t + cut D w t := by
      by_cases ht : t = D+1 <;> simp [cut,ht]
    simp only [h,map_add]
    exact add_add_add_comm _ _ _ _
  map_smul' a z := by
    have h (t : ℕ) : cut D (a • z) t = a • cut D z t := by
      by_cases ht : t = D+1 <;> simp [cut,ht]
    simp only [h,map_smul,RingHom.id_apply,smul_add]

private def extend (w : Fin (D+1) × I → K) (t : ℕ) (i : I) : K :=
  if ht : t < D+1 then w (⟨t,ht⟩,i) else 0

private theorem certificate (no : ¬ ∃ b, Test U V e D b) :
    ∃ w : ℕ → I → K, (∀ t ≤ D, ∀ i, 0 ≤ w t i) ∧ ∀ z : ℕ → X, z (D+1) = 0 →
      e (z 0) + (∑ t ∈ range (D+1), ∑ i, w t i *
        ((U i + V i) (z t) + V i (z (t+1)))) = 0 := by
  let first : (ℕ → X) →ₗ[K] K :=
    { toFun := fun z => e (z 0)
      map_add' := fun z w => map_add e (z 0) (w 0)
      map_smul' := fun a z => map_smul e a (z 0) }
  let G (i : I) := U i + V i
  let A : Unit ⊕ Fin (D+1) × I → (ℕ → X) →ₗ[K] K :=
    Sum.elim (fun _ => first) (block G V D)
  let c : Unit ⊕ Fin (D+1) × I → K := Sum.elim (fun _ => 1) (fun _ => 0)
  have bad : ¬ ∃ z, ∀ i, c i ≤ A i z := by
    rintro ⟨z,hz⟩
    refine no ⟨cut D z,by simp [cut],?_,fun t ht i => ?_⟩
    · have h : 1 ≤ e (z 0) := hz (.inl ())
      simpa [cut] using h
    exact hz (.inr (⟨t,Nat.lt_succ_of_le ht⟩,i))
  obtain ⟨w,nn,eq,pos⟩ := (SLC.Paper.farkas A c).mp bad
  let u := w (.inl ())
  have hu : 0 < u := by simpa [Fintype.sum_sum_type,c,u] using pos
  let v (p : Fin (D+1) × I) := w (.inr p)
  refine ⟨fun t i => u⁻¹ * extend v t i, fun t ht i => ?_,fun z hz => ?_⟩
  · change 0 ≤ u⁻¹ * extend v t i
    rw [extend,dif_pos (Nat.lt_succ_of_le ht)]
    exact mul_nonneg (inv_pos.mpr hu).le (nn _)
  have ec : cut D z = z := by
    funext i
    by_cases hi : i = D+1 <;> simp [cut,hi,hz]
  have h : u * e (z 0) + (∑ t ∈ range (D+1), ∑ i, extend v t i *
      ((U i + V i) (z t) + V i (z (t+1)))) = 0 := by
    rw [sum_range]
    simpa [Fintype.sum_sum_type,Fintype.sum_prod_type,A,first,block,ec,u,v,extend,G] using eq z
  have hh := congrArg (fun a => u⁻¹ * a) h
  simp only [mul_add,← mul_assoc,inv_mul_cancel₀ hu.ne',one_mul,mul_zero] at hh
  simpa only [mul_sum,mul_add,← mul_assoc] using hh

private def aggregate (V : I → X →ₗ[K] K) (w : I → K) : X →ₗ[K] K where
  toFun x := ∑ i, w i * V i x
  map_add' x y := by simp only [map_add,mul_add,sum_add_distrib]
  map_smul' a x := by
    simp only [map_smul,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Dual difference chain on every trajectory, with the original
functional e in the first inequality. -/
theorem failed_chain (no : ¬ ∃ b, Test U V e D b) :
    ∃ f : ℕ → X →ₗ[K] K, ∀ x y : X, (∀ i, 0 ≤ U i x + V i y) →
      e x ≤ f 0 y - f 0 x ∧ ∀ t < D, f t x ≤ f (t+1) y - f (t+1) x := by
  obtain ⟨w,nn,cancel⟩ := certificate no
  let f (t : ℕ) := aggregate V (w t)
  let G (i : I) := U i + V i
  let g (t : ℕ) := aggregate G (w t)
  refine ⟨f,fun x y edge => ?_⟩
  have step (t : ℕ) (ht : t ≤ D) : 0 ≤ g t x + (f t y - f t x) := by
    change 0 ≤ (∑ i, w t i * (U i x + V i x)) +
      ((∑ i, w t i * V i y) - (∑ i, w t i * V i x))
    simp only [mul_add,sum_add_distrib,add_assoc,add_sub_cancel]
    rw [← sum_add_distrib]
    exact sum_nonneg fun i _ => by rw [← mul_add]; exact mul_nonneg (nn _ ht _) (edge i)
  constructor
  · have h := cancel (fun t => if t = 0 then x else 0) (by simp)
    have eq : e x + g 0 x = 0 := by
      simpa [g,G,aggregate,apply_ite,mul_ite,sum_ite_irrel] using h
    linarith only [eq,step 0 (Nat.zero_le _)]
  intro j hj
  have h := cancel (fun t => if t = j+1 then x else 0) (by simp [show D ≠ j by omega])
  have eq : g (j+1) x + f j x = 0 := by
    change e (if 0 = j+1 then x else 0) + (∑ t ∈ range (D+1), ∑ i, w t i *
      (G i (if t = j+1 then x else 0) + V i (if t+1 = j+1 then x else 0))) = 0 at h
    simp only [mul_add,sum_add_distrib,Nat.add_right_cancel_iff,apply_ite (G _),
      apply_ite (V _),map_zero,mul_ite,mul_zero,sum_ite_irrel,sum_const_zero,
      sum_ite_eq',mem_range] at h
    simpa [g,f,aggregate,hj,show j < D+1 by omega] using h
  linarith only [eq,step (j+1) hj]

end SLC.RegularSigns.Polynomial
