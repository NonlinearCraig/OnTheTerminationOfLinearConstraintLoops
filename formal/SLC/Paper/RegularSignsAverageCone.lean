import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Finite exact representation of a convergent sum

Choose a basis among the summands and express the tail in that basis.
The coefficients tend to zero. Once the basis vectors have appeared in
the partial sum, the tail can be absorbed into their positive coefficients.
-/

namespace SLC.RegularSigns.Shift.Average
open Finset Filter Topology
noncomputable section
variable {D E : Type} [Fintype D]

private theorem linear_limit (L : (D → ℝ) →ₗ[ℝ] (E → ℝ)) (x : ℕ → D → ℝ) (y : D → ℝ)
    (lim : ∀ d, Tendsto (fun n => x n d) atTop (𝓝 (y d))) (e : E) :
    Tendsto (fun n => L (x n) e) atTop (𝓝 (L y e)) := by
  classical
  rw [LinearMap.pi_apply_eq_sum_univ L y]
  conv => arg 1; ext n; rw [LinearMap.pi_apply_eq_sum_univ L (x n)]
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact tendsto_finsetSum _ (fun d _ => (lim d).mul_const _)

private theorem basis (x : ℕ → D → ℝ) :
    ∃ (B : Type) (_ : Fintype B) (a : B → ℕ) (P : (D → ℝ) →ₗ[ℝ] (B → ℝ)),
      Function.Injective a ∧ ∀ n, Fintype.linearCombination ℝ (x ∘ a) (P (x n)) = x n := by
  classical
  obtain ⟨B,a,inj,span,free⟩ := exists_linearIndependent' ℝ x
  haveI : Finite B := free.finite
  letI : Fintype B := Fintype.ofFinite B
  let L := Fintype.linearCombination ℝ (x ∘ a)
  obtain ⟨P,left⟩ := L.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr free.fintypeLinearCombination_injective)
  refine ⟨B,inferInstance,a,P,inj,fun n => ?_⟩
  have mem : x n ∈ Submodule.span ℝ (Set.range (x ∘ a)) := by
    rw [span]
    exact Submodule.subset_span (Set.mem_range_self _)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  have lc : L c = x n := hc
  have id : P (L c) = c := by
    change (P.comp L) c = c
    rw [left]
    rfl
  rw [← lc,id]

theorem finite_positive (x : ℕ → D → ℝ) (y : D → ℝ)
    (lim : ∀ d, Tendsto (fun n => ∑ i ∈ range n, x i d) atTop (𝓝 (y d))) :
    ∃ n : ℕ, 0 < n ∧ ∃ w : ℕ → ℝ, (∀ i < n, 0 < w i) ∧
      ∀ d, ∑ i ∈ range n, w i * x i d = y d := by
  classical
  obtain ⟨B,inst,a,P,inj,span⟩ := basis x
  let L := Fintype.linearCombination ℝ (x ∘ a)
  let s (n : ℕ) := ∑ i ∈ range n, x i
  have tend (d : D) : Tendsto (fun n => s n d) atTop (𝓝 (y d)) := by
    simpa only [s,Finset.sum_apply] using lim d
  have repr (n) : L (P (s n)) = s n := by simp only [s,map_sum,L,span]
  have all : L (P y) = y := by
    funext d
    have h := linear_limit (L.comp P) s y tend d
    simp only [LinearMap.comp_apply,repr] at h
    exact tendsto_nhds_unique h (tend d)
  have enough : ∀ᶠ n in atTop, ∀ i, a i < n ∧ P (s n) i < P y i + 1 := by
    apply eventually_all.mpr
    intro i
    exact (eventually_gt_atTop (a i)).and
      ((linear_limit P s y tend i).eventually (gt_mem_nhds (lt_add_one _)))
  obtain ⟨n,hn,good⟩ := ((eventually_gt_atTop 0).and enough).exists
  let c := P y - P (s n)
  let w (k : ℕ) := 1 + ∑ i, if a i = k then c i else 0
  refine ⟨n,hn,w,fun k _ => ?_,fun d => ?_⟩
  · by_cases h : ∃ i, a i = k
    · obtain ⟨i,rfl⟩ := h
      simp only [w,inj.eq_iff,Fintype.sum_ite_eq',c,Pi.sub_apply]
      linarith only [(good i).2]
    have no (i : B) : a i ≠ k := fun e => h ⟨i,e⟩
    simp [w,no]
  · have rem : L c = y - s n := by unfold c; rw [map_sub,all,repr]
    have each (i : B) :
        ∑ k ∈ range n, (if a i = k then c i else 0) * x k d = c i * x (a i) d := by
      simp [ite_mul,(good i).1]
    simp only [w,add_mul,one_mul,sum_add_distrib,sum_mul]
    rw [sum_comm (s := range n) (t := univ),sum_congr rfl (fun i _ => each i)]
    have p := congrFun rem d
    simp only [L,Fintype.linearCombination_apply,Function.comp_apply,Finset.sum_apply,
      Pi.smul_apply,smul_eq_mul,Pi.sub_apply,s] at p
    rw [p,add_sub_cancel]

end
end SLC.RegularSigns.Shift.Average
