import SLC.Paper.RegularSignsEndpointEigen
import SLC.Paper.RegularSignsField

/-!
# The first support reduction in Lemma 65

No growth hypothesis is imposed. At finite growth one obtains a
polynomial-exponential layer with nonempty support and a finite weighted
sum on every omitted coordinate. At infinite growth the same support can
be achieved at all sufficiently large rates.
-/

namespace SLC.RegularSigns.Rate
open Finset Polynomial

variable {I : Type} {D : ℕ} {r : ℝ}
  {U V : I → (Fin D → ℝ) →ₗ[ℝ] ℝ} {x : ℕ → Fin D → ℝ}

/-- The polynomial is written separately to keep the degree bound explicit. -/
def Layer (U V : I → (Fin D → ℝ) →ₗ[ℝ] ℝ) (r : ℝ) (J : Fin D → Prop) : Prop :=
  ∃ p : ℕ → Fin D → ℝ,
    (∀ n, Feasible U V (r^n • p n) (r^(n+1) • p (n+1))) ∧
    (∀ a : (Fin D → ℝ) →ₗ[ℝ] ℝ, Degree D (fun n => a (p n))) ∧
    ∀ j, (J j → ∀ n, 1 ≤ p n j) ∧ (¬ J j → ∀ n, p n j = 0)

private theorem restore (hr : 0 < r) {p : ℕ → Fin D → ℝ}
    (run : ∀ n, Feasible U (fun i => r • V i) (p n) (p (n+1))) (n : ℕ) :
    Feasible U V (r^n • p n) (r^(n+1) • p (n+1)) := by
  intro i
  simp only [map_smul,smul_eq_mul,pow_succ,mul_assoc,← mul_add]
  exact mul_nonneg (pow_pos hr n).le (run n i)

private def constant (v : Fin D → ℝ) (i : ℕ) := if i = 0 then v else 0

private theorem constant_ok {v : Fin D → ℝ} (h : Feasible U V v (r • v)) :
    Admissible U (fun i => r • V i) D (constant v) := by
  refine ⟨by simp [constant],fun t _ i => ?_⟩
  by_cases ht : t = 0
  · simpa [ht,constant] using h i
  simp [constant,ht]

private theorem some_positive {v : Fin D → ℝ} (big : 1 ≤ mass D v) :
    ∃ j, 0 < v j := by
  by_contra no
  have small : mass D v ≤ 0 := by
    rw [mass_apply]
    exact sum_nonpos fun j _ => le_of_not_gt fun p => no ⟨j,p⟩
  exact zero_lt_one.not_ge (big.trans small)

private theorem constant_degree (v : Fin D → ℝ) (a : (Fin D → ℝ) →ₗ[ℝ] ℝ) :
    Degree D (fun _ => a v) := by
  have newton_eq (n : ℕ) : newton D (constant v) n = v := by
    rw [newton,sum_range_succ']
    simp [constant,binom_zero]
  simpa only [newton_eq] using degree_newton (D := D) a (constant v) (by simp [constant])

theorem large_layer (h : FromZero U V) :
    ∃ J : Fin D → Prop, (∃ j, J j) ∧ ∃ C : ℝ, 1 ≤ C ∧ ∀ r ≥ C, Layer U V r J := by
  classical
  obtain ⟨C,J,hC,f⟩ := large_eigen h
  obtain ⟨v,_,support,big,_⟩ := f C le_rfl
  obtain ⟨j,pos⟩ := some_positive big
  have on := (support j).mp pos
  refine ⟨J,⟨j,on⟩,C,hC,fun r hr => ?_⟩
  have rp := zero_lt_one.trans_le (hC.trans hr)
  obtain ⟨w,nn,good,_,edge⟩ := f r hr
  obtain ⟨m,hm,least⟩ := exists_min_image (univ.filter J) w
    ⟨j,mem_filter.mpr ⟨mem_univ _,on⟩⟩
  have mp := (good m).mpr (mem_filter.mp hm).2
  let u := (w m)⁻¹ • w
  have run (n : ℕ) : Feasible U (fun i => r • V i) u u := by
    intro i
    simp only [u,map_smul,smul_eq_mul,← mul_add]
    have ok : 0 ≤ U i w + (r • V i) w := by simpa only [map_smul,LinearMap.smul_apply] using edge i
    exact mul_nonneg (inv_pos.mpr mp).le ok
  refine ⟨fun _ => u,restore (p := fun _ => u) rp run,constant_degree u,fun i => ⟨?_,?_⟩⟩
  · intro hi _
    change 1 ≤ (w m)⁻¹ * w i
    rw [le_inv_mul_iff₀ mp,mul_one]
    exact least i (mem_filter.mpr ⟨mem_univ _,hi⟩)
  intro hi _
  have z := le_antisymm (le_of_not_gt fun p => hi ((good i).mp p)) (nn i)
  change (w m)⁻¹ * w i = 0
  rw [z,mul_zero]

private theorem normalized_slow (hr : 0 < r)
    (upper : ∀ s, r < s → Bound (fun n => mass D (x n)) s) (nn : ∀ n j, 0 ≤ x n j) :
    Subexponential (normalize r x) := by
  intro a R hR
  obtain ⟨s,hs,lt⟩ := exists_between hR
  obtain ⟨C,_,b⟩ := upper (r*s) (lt_mul_of_one_lt_right hr hs)
  obtain ⟨B,hB,g⟩ := functional_bound a
  apply Minor.of_bound (zero_lt_one.trans hs) (.inl lt : Earlier s 0 R 0) (B*C) 0
  intro n _
  rw [monomial,pow_zero,mul_one,mul_assoc]
  refine (g _ (normalized_nonneg hr nn n)).trans
    (mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hB.le))
  rw [normalize,map_smul,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (b n) (pow_pos (inv_pos.mpr hr) _).le).trans_eq ?_
  rw [mul_pow,mul_left_comm,← mul_assoc (r⁻¹ ^ n),← mul_pow,inv_mul_cancel₀ hr.ne',
    one_pow,one_mul]

theorem Bound.partial {u : ℕ → ℝ} (h : Bound u r) (hr : 0 < r) (lt : r < 1) :
    BoundedSum u := by
  obtain ⟨C,hC,b⟩ := h
  have pos := sub_pos.mpr lt
  refine ⟨C/(1-r),fun n => ?_⟩
  apply (le_div_iff₀ pos).mpr
  have weight : (∑ i ∈ range n, u i) * (1-r) ≤ C - C*r^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,add_mul,pow_succ]
      linarith only [ih,mul_le_mul_of_nonneg_right (b n) pos.le]
  exact weight.trans (sub_le_self _ (mul_nonneg hC (pow_pos hr _).le))

variable [Fintype I]

theorem finite_layer (run : ∀ n, Feasible U V (x n) (x (n+1)))
    (rows : NonnegativeRows U V) (hr : 0 < r) (eigen : Eigen U V r)
    (upper : ∀ s, r < s → Bound (fun n => mass D (x n)) s) :
    ∃ J : Fin D → Prop, (∃ j, J j) ∧ Layer U V r J ∧
      (∀ j, ¬ J j → BoundedSum (fun n => r⁻¹ ^ n * x n j)) ∧
      (∀ j, ¬ BoundedSum (fun n => x n j) → 1 ≤ r) := by
  have nn (n : ℕ) := (run n).nonnegative rows
  let W (i : I) := r • V i
  let E (j : Fin D) := coordinate (K := ℝ) j
  have selected (j : Fin D) : ∃ i, U i = E j ∧ W i = 0 := by
    obtain ⟨i,hu,hv⟩ := rows j
    exact ⟨i,LinearMap.ext hu,by simp [W,hv]⟩
  let J (j : Fin D) := ∃ z, Test U W (E j) D z
  obtain ⟨v,big,hv⟩ := eigen
  obtain ⟨j,pos⟩ := some_positive big
  have p : J j := (constant_ok hv).pass 0 (Nat.zero_le D)
    (show 0 < E j (constant v 0) from pos)
  obtain ⟨y,hy,deg,good⟩ := common_witness U W E selected D
  refine ⟨J,⟨j,p⟩,⟨y,restore hr hy,deg,good⟩,fun i no => ?_,fun i div => ?_⟩
  · exact failed_bound no (normalize r x) (normalized_run hr run)
      (fun n => normalized_nonneg hr nn n i) (normalized_slow hr upper nn)
  by_contra! lt
  obtain ⟨s,hs,h1⟩ := exists_between lt
  obtain ⟨C,bc⟩ := (upper s hs).partial (hr.trans hs) h1
  exact div ⟨C,fun n => (sum_le_sum (fun t _ => component_le (nn t) i)).trans (bc n)⟩

/-- First reduction of arbitrary nonnegative solutions, including both
endpoints. The first disjunct is the infinite-rate case. -/
theorem first_layer (run : ∀ n, Feasible U V (x n) (x (n+1)))
    (rows : NonnegativeRows U V) (often : ∀ N, ∃ n ≥ N, 0 < mass D (x n)) :
    ∃ J : Fin D → Prop, (∃ j, J j) ∧
      ((∃ C : ℝ, 1 ≤ C ∧ ∀ r ≥ C, Layer U V r J) ∨
        ∃ r : ℝ, 0 < r ∧ Layer U V r J ∧
          (∀ j, ¬ J j → BoundedSum (fun n => r⁻¹ ^ n * x n j)) ∧
          (∀ j, ¬ BoundedSum (fun n => x n j) → 1 ≤ r)) := by
  have nn (n : ℕ) := (run n).nonnegative rows
  rcases trichotomy (fun n => mass D (x n)) with low|⟨r,crit⟩|high
  · obtain ⟨C,_,hC,f⟩ := small_eigen (low_from_zero run nn often low)
    obtain ⟨v,_,_,big,h⟩ := f C hC le_rfl
    obtain ⟨J,ne,good⟩ := finite_layer run rows hC ⟨v,big,h⟩
      (fun s hs => low _ (hC.trans hs))
    exact ⟨J,ne,.inr ⟨C,hC,good⟩⟩
  · obtain ⟨J,ne,good⟩ := finite_layer run rows crit.1 (critical_eigen run nn crit) crit.2.1
    exact ⟨J,ne,.inr ⟨r,crit.1,good⟩⟩
  obtain ⟨J,ne,good⟩ := large_layer (high_from_zero run nn high)
  exact ⟨J,ne,.inl good⟩

end SLC.RegularSigns.Rate
