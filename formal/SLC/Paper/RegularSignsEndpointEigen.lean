import SLC.Paper.RegularSignsEndpoint

/-!
# At the endpoints all sufficiently extreme rates are admissible

Use a dependence among the D+1 successors of zero. The coefficients in
the positive combination are obtained by a backwards recurrence. They
are at least one for every sufficiently large positive rate, so the
support of the resulting eigenvector is fixed across those rates.
-/

namespace SLC.RegularSigns.Rate
open Finset Polynomial

variable {I : Type} {D a : ℕ} {U V : I → (Fin D → ℝ) →ₗ[ℝ] ℝ}

private theorem coefficients (c : ℕ → ℝ) (a : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r ≥ C, ∃ α : ℕ → ℝ, α a = 1 ∧
      (∀ i ≤ a, 1 ≤ α i) ∧ ∀ i < a, α i + c i = r * α (i+1) := by
  let M := ∑ i ∈ range a, |c i|
  have nn : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1+M,le_add_of_nonneg_right nn,fun r hr => ?_⟩
  let f (n : ℕ) : ℝ := Nat.rec 1 (fun j x => r*x - c (a-(j+1))) n
  let α (i : ℕ) := f (a-i)
  have last : α a = 1 := by unfold α; rw [Nat.sub_self]; rfl
  have eq (i : ℕ) (hi : i < a) : α i + c i = r * α (i+1) := by
    have recStep (n : ℕ) : f (n+1) = r * f n - c (a-(n+1)) := rfl
    unfold α
    rw [show a-i = (a-(i+1))+1 by omega,recStep,
      show a-(a-(i+1)+1) = i by omega,sub_add_cancel]
  refine ⟨α,last,fun i hi => ?_,eq⟩
  have bound (n : ℕ) (hn : n ≤ a) : 1 ≤ α (a-n) := by
    induction n with
    | zero => simp [last]
    | succ n ih =>
      have top : c (a-(n+1)) ≤ M := (le_abs_self _).trans
        (single_le_sum (fun i _ => abs_nonneg (c i)) (mem_range.mpr (by omega)))
      have h := eq (a-(n+1)) (by omega)
      rw [show a-(n+1)+1 = a-n by omega] at h
      have rp : 0 ≤ r := by linarith only [hr,nn]
      have grow := le_mul_of_one_le_right rp (ih (by omega))
      linarith only [h,grow,hr,top]
  simpa only [Nat.sub_sub_self hi] using bound (a-i) (Nat.sub_le _ _)

/-- For all large rates one can use the very same support. -/
theorem large_eigen (h : FromZero U V) :
    ∃ (C : ℝ) (J : Fin D → Prop), 1 ≤ C ∧ ∀ r ≥ C,
      ∃ v : Fin D → ℝ, (∀ j, 0 ≤ v j) ∧ (∀ j, 0 < v j ↔ J j) ∧
        1 ≤ mass D v ∧ Feasible U V v (r • v) := by
  obtain ⟨z,w,hz,one⟩ := h
  let e (i : ℕ) := z (i+1)
  obtain ⟨a,ha,c,dep⟩ := dependent (D := D) univ (by simp) e
  have relation : e a = ∑ i ∈ range a, c i • e i := by
    funext j
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using dep j (mem_univ j)
  have ap : 0 < a := by
    by_contra! ha'
    have a0 := Nat.eq_zero_of_le_zero ha'
    rw [a0,sum_range_zero] at relation
    change 1 ≤ mass D (e 0) at one
    rw [relation,map_zero] at one
    exact one.not_gt zero_lt_one
  have nn (i : ℕ) (hi : i < a) : ∀ j, 0 ≤ e i j := w.2 (i+1) (by omega)
  have edge (i : ℕ) (hi : i < a) : Feasible U V (e i) (e (i+1)) := w.1 _ (by omega)
  have initial : Feasible U V 0 (e 0) := by simpa only [hz,e] using w.1 0 (Nat.zero_le _)
  obtain ⟨C,hC,choose⟩ := coefficients c a
  let J (j : Fin D) := ∃ i < a, 0 < e i j
  refine ⟨C,J,hC,fun r hr => ?_⟩
  obtain ⟨α,last,big,eq⟩ := choose r hr
  let v := ∑ i ∈ range a, α (i+1) • e i
  have pa (i : ℕ) (hi : i ∈ range a) : 0 < α (i+1) :=
    zero_lt_one.trans_le (big _ (mem_range.mp hi))
  have terms (j : Fin D) (i : ℕ) (hi : i ∈ range a) : 0 ≤ α (i+1) * e i j :=
    mul_nonneg (pa _ hi).le (nn i (mem_range.mp hi) j)
  have coord (j : Fin D) : v j = ∑ i ∈ range a, α (i+1) * e i j := by
    simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  have target : r • v = α 0 • e 0 + ∑ i ∈ range a, α (i+1) • e (i+1) := by
    have rhs : α 0 • e 0 + ∑ i ∈ range a, α (i+1) • e (i+1) =
        ∑ i ∈ range (a+1), α i • e i := by rw [sum_range_succ',add_comm]
    rw [rhs,sum_range_succ,last,one_smul,relation,← sum_add_distrib]
    unfold v
    funext j
    simp only [Pi.smul_apply,Finset.sum_apply,Pi.add_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun i hi => by rw [← mul_assoc,← add_mul,eq _ (mem_range.mp hi)]
  refine ⟨v,fun j => by rw [coord]; exact sum_nonneg (terms j),fun j => ?_,?_,fun k => ?_⟩
  · rw [coord]
    constructor
    · intro p
      by_contra no
      apply p.not_ge
      apply sum_nonpos
      intro i hi
      exact mul_nonpos_of_nonneg_of_nonpos (pa _ hi).le
        (le_of_not_gt fun h => no ⟨i,mem_range.mp hi,h⟩)
    rintro ⟨i,hi,pos⟩
    have mem := mem_range.mpr hi
    exact (mul_pos (pa i mem) pos).trans_le (single_le_sum (terms j) mem)
  · unfold v
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    have greater (i : ℕ) (hi : i ∈ range a) :=
      mul_nonneg (pa _ hi).le (mass_nonneg (nn _ (mem_range.mp hi)))
    exact (one_le_mul_of_one_le_of_one_le (big 1 ap) one).trans
      (single_le_sum greater (mem_range.mpr ap))
  rw [target,map_add,map_smul,smul_eq_mul]
  unfold v
  rw [map_sum,map_sum,add_left_comm,← sum_add_distrib]
  have start := initial k
  rw [map_zero,zero_add] at start
  refine add_nonneg (mul_nonneg (zero_le_one.trans (big _ (Nat.zero_le _))) start)
    (sum_nonneg fun i hi => ?_)
  simp only [map_smul,smul_eq_mul,← mul_add]
  exact mul_nonneg (pa i hi).le (edge i (mem_range.mp hi) k)

theorem small_eigen (h : FromZero V U) :
    ∃ (C : ℝ) (J : Fin D → Prop), 0 < C ∧ ∀ r, 0 < r → r ≤ C →
      ∃ v : Fin D → ℝ, (∀ j, 0 ≤ v j) ∧ (∀ j, 0 < v j ↔ J j) ∧
        1 ≤ mass D v ∧ Feasible U V v (r • v) := by
  obtain ⟨C,J,hC,choose⟩ := large_eigen h
  have cp := zero_lt_one.trans_le hC
  refine ⟨C⁻¹,J,inv_pos.mpr cp,fun r hr le => ?_⟩
  have bound : C ≤ r⁻¹ := (le_inv_comm₀ cp hr).mpr le
  obtain ⟨v,nn,supp,big,e⟩ := choose _ bound
  refine ⟨v,nn,supp,big,fun i => ?_⟩
  have g := mul_nonneg hr.le (e i)
  rw [map_smul,smul_eq_mul,mul_add,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul,add_comm] at g
  rw [map_smul,smul_eq_mul]
  exact g

end SLC.RegularSigns.Rate
