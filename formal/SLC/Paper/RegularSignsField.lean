import SLC.Paper.RegularSignsGrowth
import SLC.Paper.RegularSignsCovers
import Mathlib.Algebra.BigOperators.Pi

/-!
# The polynomial alternative over subfields of the reals

Only the growth contradiction uses real numbers. Farkas, the dependence
and the resulting polynomial run are all over the original field, in
particular over the rationals for a rational run.
-/

namespace SLC.RegularSigns
open Finset Covers

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {D : ℕ} {I : Type}

theorem Minor.scale {r : ℝ} {k : ℕ} {f : ℕ → ℝ} (hr : 0 < r) (h : Minor r k f) (c : ℝ) :
    Minor r k (fun n => c * f n) := by
  by_cases hz : c = 0
  · simpa [hz] using Minor.zero hr k
  intro ε he
  have hc := abs_pos.mpr hz
  obtain ⟨N,hN⟩ := h _ (div_pos he hc)
  refine ⟨N,fun n hn => ?_⟩
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hN _ hn) hc.le).trans_eq
    (by rw [← mul_assoc,mul_div_cancel₀ ε hc.ne'])

/-- Coordinatewise growth smaller than every exponential of rate > 1. -/
def Slow (φ : K →+* ℝ) (x : ℕ → Point K D) : Prop :=
  ∀ j, ∀ r : ℝ, 1 < r → Minor r 0 (fun n => φ (x n j))

def coordinate (j : Fin D) : Point K D →ₗ[K] K where
  toFun x := x j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem Slow.apply {φ : K →+* ℝ} {x : ℕ → Point K D} (h : Slow φ x)
    (a : Point K D →ₗ[K] K) (r : ℝ) (hr : 1 < r) :
    Minor r 0 (fun n => φ (a (x n))) := by
  let e (i j : Fin D) : K := if i = j then 1 else 0
  have eval (y : Point K D) : φ (a y) = ∑ i, φ (a (e i)) * φ (y i) := by
    have basis : y = ∑ i, y i • e i := by funext j; simp [e,sum_apply,mul_ite]
    conv => lhs; rw [basis]
    simp only [map_sum,map_smul,smul_eq_mul,map_mul]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [show (fun n => φ (a (x n))) = fun n => ∑ i, φ (a (e i)) * φ (x n i)
    from funext fun n => eval (x n)]
  exact Minor.sum (zero_lt_one.trans hr) univ (fun i n => φ (a (e i)) * φ (x n i))
    fun i _ => (h i r hr).scale (zero_lt_one.trans hr) _

namespace Polynomial
variable [Fintype I]

theorem failed_bound_field {U V : I → Point K D →ₗ[K] K} {e : Point K D →ₗ[K] K}
    {φ : K →+* ℝ} (ord : Monotone φ)
    (no : ¬ ∃ b, Test U V e D b) (x : ℕ → Point K D)
    (edges : ∀ n i, 0 ≤ U i (x n) + V i (x (n+1))) (nn : ∀ n, 0 ≤ e (x n))
    (growth : Slow φ x) : BoundedSum (fun n => φ (e (x n))) := by
  by_contra div
  obtain ⟨f,chain⟩ := failed_chain no
  obtain ⟨a,ha,c,hc⟩ := dependence f
  have dep (n : ℕ) : φ (f a (x n)) = ∑ i ∈ range a, φ (c i) * φ (f i (x n)) := by
    rw [hc (x n),map_sum]
    exact sum_congr rfl fun _ _ => map_mul _ _ _
  obtain ⟨r,hr,k,_,δ,hδ,N,hN⟩ := chain_forces_growth (D := D) (fun n => φ (e (x n)))
    (fun i n => φ (f i (x n)))
    (fun n => by rw [← map_zero φ]; exact ord (nn n))
    (fun n => by rw [← map_sub]; exact ord (chain _ _ (edges n)).1)
    (fun i hi n => by rw [← map_sub]; exact ord ((chain _ _ (edges n)).2 i hi))
    ⟨a,ha,fun i => φ (c i),dep⟩ div
  have small := Minor.sum (d := 0) (zero_lt_one.trans hr) (range (k+1))
    (fun i n => φ (f i (x n))) (fun i _ => growth.apply (f i) r hr)
  obtain ⟨M,hM⟩ := small _ (half_pos hδ)
  let n := max (max N M) 1
  have eq := (hN n (by unfold n; omega)).trans
    ((le_abs_self _).trans (hM n (by unfold n; omega)))
  exact (mul_lt_mul_of_pos_right (half_lt_self hδ)
    (monomial_pos (zero_lt_one.trans hr) 0 (by unfold n; omega : 0 < n))).not_ge eq

/-- A slow run with a fixed unit coordinate admits a polynomial witness
over the very same field. -/
theorem scale_witness {U V : I → Point K D →ₗ[K] K} {e : Point K D →ₗ[K] K}
    {φ : K →+* ℝ} (ord : Monotone φ) (row : ∃ i, U i = e ∧ V i = 0)
    (x : ℕ → Point K D) (edges : ∀ n i, 0 ≤ U i (x n) + V i (x (n+1)))
    (unit : ∀ n, e (x n) = 1) (growth : Slow φ x) :
    ∃ y : ℕ → Point K D, (∀ n i, 0 ≤ U i (y n) + V i (y (n+1))) ∧
      (∀ n, 1 ≤ e (y n)) ∧ ∀ a : Point K D →ₗ[K] K, Degree D (fun n => a (y n)) := by
  apply successful _ row
  by_contra no
  obtain ⟨C,hC⟩ := failed_bound_field ord no x edges (fun n => by rw [unit]; exact zero_le_one) growth
  obtain ⟨n,hn⟩ := exists_nat_gt C
  exact hn.not_ge (by simpa [unit] using hC n)

end Polynomial

end SLC.RegularSigns
