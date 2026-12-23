import SLC.Paper.ChainDefs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
A finite Farkas alternative over any linearly ordered field.
Eliminate one direction at a time. Each new inequality is stored as a
nonnegative combination of the original rows. The induction counts
the original linear forms still needed to detect the common kernel.
This works even when the ambient vector space has no given finite basis.
-/

namespace SLC.Paper
open Finset
variable {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Eliminate

/-- Feasibility in one variable, including the cases of no lower or upper bounds. -/
private theorem interval (s : Finset I) (f g : I → K)
    (flat : ∀ i ∈ s, f i = 0 → g i ≤ 0)
    (pairs : ∀ i ∈ s, ∀ j ∈ s, 0 < f i → f j < 0 →
      (-f j) * g i + f i * g j ≤ 0) :
    ∃ t : K, ∀ i ∈ s, g i ≤ t * f i := by
  classical
  let l := s.filter fun i => 0 < f i
  let u := s.filter fun i => f i < 0
  let cut (i : I) := g i / f i
  have fit : ∃ t, (∀ i ∈ l, cut i ≤ t) ∧ ∀ j ∈ u, t ≤ cut j := by
    by_cases hl : l.Nonempty
    · obtain ⟨i,hi,hm⟩ := exists_max_image l cut hl
      refine ⟨cut i,hm,fun j hj => ?_⟩
      obtain ⟨ai,bi⟩ := mem_filter.mp hi
      obtain ⟨aj,bj⟩ := mem_filter.mp hj
      apply (le_div_iff_of_neg bj).mpr
      apply (mul_le_mul_iff_of_pos_right bi).mp
      rw [mul_right_comm (cut i) (f j) (f i), show cut i * f i = g i from div_mul_cancel₀ _ bi.ne']
      linarith only [pairs i ai j aj bi bj]
    · have vac (i : I) (hi : i ∈ l) : False := hl ⟨i,hi⟩
      by_cases hu : u.Nonempty
      · obtain ⟨j,_,hm⟩ := exists_min_image u cut hu
        exact ⟨cut j,fun i h => (vac i h).elim,hm⟩
      · exact ⟨0,fun i h => (vac i h).elim,fun j h => (hu ⟨j,h⟩).elim⟩
  obtain ⟨t,lt,ut⟩ := fit
  refine ⟨t,fun i hi => ?_⟩
  rcases lt_trichotomy (f i) 0 with h|h|h
  · exact (le_div_iff_of_neg h).mp (ut i (mem_filter.mpr ⟨hi,h⟩))
  · rw [h,mul_zero]
    exact flat i hi h
  · exact (div_le_iff₀ h).mp (lt i (mem_filter.mpr ⟨hi,h⟩))

variable [AddCommGroup X] [Module K X] [Fintype I]

private def lhsValue (A : I → X →ₗ[K] K) (w : I → K) (x : X) := ∑ i, w i * A i x
private def rhs (c w : I → K) := ∑ i, w i * c i

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem along (A : I → X →ₗ[K] K) (w : I → K) (x v : X) (t : K) :
    lhsValue A w (x + t • v) = lhsValue A w x + t * lhsValue A w v := by
  simp only [lhsValue, map_add, map_smul, smul_eq_mul, mul_add, sum_add_distrib, mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

private def mix (a b : K) (w z : I → K) := fun i => a * w i + b * z i

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem mix_rhs (c : I → K) (a b : K) (w z : I → K) :
    rhs c (mix a b w z) = a * rhs c w + b * rhs c z := by
  simp only [rhs,mix,add_mul,mul_assoc,sum_add_distrib,mul_sum]

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem mix_val (A : I → X →ₗ[K] K) (a b : K) (w z : I → K) (x : X) :
    lhsValue A (mix a b w z) x = a * lhsValue A w x + b * lhsValue A z x :=
  mix_rhs (fun i => A i x) a b w z

private theorem feasible (A : I → X →ₗ[K] K) (c : I → K)
    (dual : ∀ w : I → K, (∀ i, 0 ≤ w i) → (∀ x, lhsValue A w x = 0) → rhs c w ≤ 0)
    (s : Finset I) (T : Finset (I → K))
    (nonneg : ∀ w ∈ T, ∀ i, 0 ≤ w i)
    (ker : ∀ x, (∀ i ∈ s, A i x = 0) → ∀ w ∈ T, lhsValue A w x = 0) :
    ∃ x, ∀ w ∈ T, rhs c w ≤ lhsValue A w x := by
  classical
  induction s using Finset.induction_on generalizing T with
  | empty =>
    have vanish (w) (hw : w ∈ T) (x) := ker x (by simp) w hw
    exact ⟨0,fun w hw => (dual w (nonneg w hw) (vanish w hw)).trans_eq (vanish w hw 0).symm⟩
  | @insert i s _ ih =>
    by_cases hv : ∃ v, (∀ j ∈ s, A j v = 0) ∧ A i v ≠ 0
    · obtain ⟨v,vs,vi⟩ := hv
      let f (w : I → K) := lhsValue A w v
      let U := T.filter fun w => f w = 0
      let P := (T ×ˢ T).filter fun p => 0 < f p.1 ∧ f p.2 < 0
      let comb (p : (I → K) × (I → K)) := mix (-f p.2) (f p.1) p.1 p.2
      let T' := U ∪ P.image comb
      have good : ∀ w ∈ T', ∀ j, 0 ≤ w j := by
        intro w hw j
        rcases mem_union.mp hw with h|h
        · exact nonneg w (mem_filter.mp h).1 j
        obtain ⟨⟨y,z⟩,hp',rfl⟩ := mem_image.mp h
        obtain ⟨hp'',hy,hz⟩ := mem_filter.mp hp'
        obtain ⟨ay,az⟩ := mem_product.mp hp''
        exact add_nonneg (mul_nonneg (neg_nonneg.mpr hz.le) (nonneg _ ay _))
          (mul_nonneg hy.le (nonneg _ az _))
      have vanish : ∀ x, (∀ j ∈ s, A j x = 0) → ∀ w ∈ T', lhsValue A w x = 0 := by
        intro x hx w hw
        let t := -(A i x / A i v)
        have h : ∀ j ∈ insert i s, A j (x + t • v) = 0 := by
          intro j hj
          rw [map_add,map_smul,smul_eq_mul]
          rcases mem_insert.mp hj with rfl|hj
          · simp only [t,neg_mul,div_mul_cancel₀ _ vi,add_neg_cancel]
          · rw [hx j hj,vs j hj,mul_zero,add_zero]
        have old := ker _ h
        have pair : lhsValue A w (x + t • v) = 0 ∧ f w = 0 := by
          rcases mem_union.mp hw with h|h
          · obtain ⟨hw,eq⟩ := mem_filter.mp h
            exact ⟨old w hw,eq⟩
          obtain ⟨⟨y,z⟩,hp',rfl⟩ := mem_image.mp h
          obtain ⟨ay,az⟩ := mem_product.mp (mem_filter.mp hp').1
          constructor
          · simp only [comb,mix_val,old _ ay,old _ az,mul_zero,add_zero]
          · simp only [f,comb,mix_val]
            ring
        rw [along,show lhsValue A w v = 0 from pair.2,mul_zero,add_zero] at pair
        exact pair.1
      obtain ⟨x,hx⟩ := ih T' good vanish
      obtain ⟨t,ht⟩ := interval T f (fun w => rhs c w - lhsValue A w x)
        (fun w hw e => sub_nonpos.mpr (hx w (mem_union.mpr (.inl (mem_filter.mpr ⟨hw,e⟩)))))
        (by
          intro y hy z hz py nz
          have h : (y,z) ∈ P := mem_filter.mpr ⟨mem_product.mpr ⟨hy,hz⟩,py,nz⟩
          have a := hx _ (mem_union.mpr (.inr (mem_image_of_mem comb h)))
          simp only [comb,mix_rhs,mix_val] at a
          linarith only [a])
      refine ⟨x + t • v,fun w hw => ?_⟩
      rw [along,add_comm]
      exact sub_le_iff_le_add.mp (ht w hw)
    · refine ih T nonneg ?_
      intro x hx
      apply ker
      intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact Classical.byContradiction fun ne => hv ⟨x,hx,ne⟩
      · exact hx j hj
end Eliminate

open Eliminate
variable [AddCommGroup X] [Module K X] [Fintype I]

/-- Infeasibility of a finite system is exactly the existence of a nonnegative
combination cancelling every variable with strictly positive right side. -/
theorem farkas (A : I → X →ₗ[K] K) (c : I → K) :
    (¬ ∃ x, ∀ i, c i ≤ A i x) ↔
      ∃ w : I → K, (∀ i, 0 ≤ w i) ∧ (∀ x, ∑ i, w i * A i x = 0) ∧ 0 < ∑ i, w i * c i := by
  classical
  constructor
  · intro no
    by_contra none
    have dual : ∀ w : I → K, (∀ i, 0 ≤ w i) → (∀ x, lhsValue A w x = 0) → rhs c w ≤ 0 :=
      fun w h e => le_of_not_gt fun gt => none ⟨w,h,e,gt⟩
    let unit (i : I) : I → K := fun j => if i = j then 1 else 0
    have ht : ∀ w ∈ univ.image unit, ∀ j, 0 ≤ w j := by
      intro w hw j
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      simp only [unit]
      split <;> simp
    obtain ⟨x,hx⟩ := feasible A c dual univ _ ht (by
      intro x h w _
      simp [lhsValue,fun j => h j (mem_univ _)])
    refine no ⟨x,fun i => ?_⟩
    simpa [unit,rhs,lhsValue,ite_mul] using hx (unit i) (mem_image_of_mem unit (mem_univ _))
  · rintro ⟨w,hw,zero,pos⟩ ⟨x,hx⟩
    exact pos.not_ge <| (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hw i)).trans_eq
      (zero x)

end SLC.Paper
