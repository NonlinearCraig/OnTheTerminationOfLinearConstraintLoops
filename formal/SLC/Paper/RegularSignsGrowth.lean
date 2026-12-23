import SLC.Paper.RegularSignsLeading
import SLC.Paper.RegularSignsDependence
import SLC.Paper.RegularSignsDual

/-!
# Growth obstruction for the polynomial test in Lemma 65

The subexponential hypothesis is expressed by comparison with every
geometric sequence of rate greater than one. For a nonnegative
coordinate convergence is expressed by boundedness of its partial sums.
-/

namespace SLC.RegularSigns.Polynomial
open Finset

def BoundedSum (u : ℕ → ℝ) : Prop := ∃ C, ∀ n, ∑ j ∈ range n, u j ≤ C

private theorem first_positive {u v : ℕ → ℝ} (nn : ∀ n, 0 ≤ u n)
    (diff : ∀ n, u n ≤ v (n+1) - v n) (div : ¬ BoundedSum u) :
    ∃ N, ∀ n ≥ N, 1 ≤ v n := by
  have large : ∃ N, 1 ≤ v N := by
    by_contra no
    apply div
    refine ⟨1 - v 0,fun n => ?_⟩
    have small : v n ≤ 1 := le_of_not_ge fun h => no ⟨n,h⟩
    calc
      ∑ j ∈ range n, u j ≤ ∑ j ∈ range n, (v (j+1) - v j) :=
        sum_le_sum fun j _ => diff j
      _ = v n - v 0 := sum_range_sub v n
      _ ≤ 1 - v 0 := by linarith only [small]
  obtain ⟨N,hN⟩ := large
  refine ⟨N,fun n hn => ?_⟩
  induction n,hn using Nat.le_induction with
  | base => exact hN
  | succ n _ ih => exact ih.trans (sub_nonneg.mp ((nn n).trans (diff n)))

private theorem next_positive {u v : ℕ → ℝ} (pos : ∃ N, ∀ n ≥ N, 1 ≤ u n)
    (step : ∀ n, u n ≤ v (n+1) - v n) : ∃ N, ∀ n ≥ N, 1 ≤ v n := by
  obtain ⟨N,hN⟩ := pos
  have grow (n : ℕ) (hn : N ≤ n) : v N + (n : ℝ) - N ≤ v n := by
    induction n,hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Nat.cast_succ]
      linarith only [ih,hN n hn,step n]
  obtain ⟨M,hM⟩ := exists_nat_gt (1 - v N + (N : ℝ))
  refine ⟨max N M,fun n hn => ?_⟩
  have big : 1 - v N + (N : ℝ) ≤ n := hM.le.trans (Nat.cast_le.mpr (by omega))
  linarith only [big,grow n (by omega)]

theorem ratio_margin {r : ℝ} {H : ℕ → ℝ} (hr : 0 < r) (N : ℕ)
    (hp : 0 < H N) (step : ∀ n ≥ N, r * H n ≤ H (n+1)) : Margin r 0 H := by
  refine ⟨H N / r^N, div_pos hp (pow_pos hr N), N, fun n hn => ?_⟩
  simp only [monomial,pow_zero,mul_one]
  induction n,hn using Nat.le_induction with
  | base => rw [div_mul_cancel₀ _ (pow_pos hr N).ne']
  | succ n hn ih =>
    rw [pow_succ',mul_left_comm]
    exact (mul_le_mul_of_nonneg_left ih hr.le).trans (step _ hn)

theorem chain_forces_growth {D : ℕ} (u : ℕ → ℝ) (h : ℕ → ℕ → ℝ)
    (nn : ∀ n, 0 ≤ u n)
    (base : ∀ n, u n ≤ h 0 (n+1) - h 0 n)
    (step : ∀ i < D, ∀ n, h i n ≤ h (i+1) (n+1) - h (i+1) n)
    (dep : ∃ a ≤ D, ∃ c : ℕ → ℝ, ∀ n, h a n = ∑ i ∈ range a, c i * h i n)
    (div : ¬ BoundedSum u) :
    ∃ r : ℝ, 1 < r ∧ ∃ a ≤ D, Margin r 0 (fun n => ∑ i ∈ range (a+1), h i n) := by
  obtain ⟨a,ha,c,hc⟩ := dep
  have pos (i : ℕ) (hi : i ≤ D) : ∃ N, ∀ n ≥ N, 1 ≤ h i n := by
    induction i with
    | zero => exact first_positive nn base div
    | succ i ih => exact next_positive (ih (by omega)) (step i hi)
  choose cut ok using fun i : Fin (a+1) => pos i.val (by omega)
  let N := ∑ i, cut i
  have good (i : ℕ) (hi : i ≤ a) (n : ℕ) (hn : N ≤ n) : 1 ≤ h i n := by
    let j : Fin (a+1) := ⟨i,by omega⟩
    have bd : cut j ≤ N := single_le_sum (fun i _ => Nat.zero_le (cut i)) (mem_univ j)
    exact ok j n (bd.trans hn)
  let A (n : ℕ) := ∑ i ∈ range a, h i n
  let H (n : ℕ) := ∑ i ∈ range (a+1), h i n
  let C := 1 + ∑ i ∈ range a, |c i|
  have cp : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  have lower (n : ℕ) (hn : N ≤ n) : 0 < H n := by
    rw [show H n = A n + h a n from sum_range_succ _ _]
    have nonneg : 0 ≤ A n := sum_nonneg fun i hi =>
      zero_le_one.trans (good i (Nat.le_of_lt (mem_range.mp hi)) n hn)
    exact add_pos_of_nonneg_of_pos nonneg (zero_lt_one.trans_le (good a le_rfl n hn))
  have upper (n : ℕ) (hn : N ≤ n) : H n ≤ C * A n := by
    rw [show H n = A n + h a n from sum_range_succ _ _,hc]
    unfold C
    rw [add_mul,one_mul,sum_mul]
    apply add_le_add_right
    refine sum_le_sum fun i hi => ?_
    have nonneg (j : ℕ) (hj : j ∈ range a) :=
      zero_le_one.trans (good j (Nat.le_of_lt (mem_range.mp hj)) n hn)
    exact (mul_le_mul_of_nonneg_right (le_abs_self (c i)) (nonneg i hi)).trans
      (mul_le_mul_of_nonneg_left (single_le_sum nonneg hi) (abs_nonneg _))
  have inc (n : ℕ) : A n ≤ H (n+1) - H n := by
    unfold H
    rw [← sum_sub_distrib,sum_range_succ']
    exact le_add_of_le_of_nonneg (sum_le_sum fun i hi =>
      step i (lt_of_lt_of_le (mem_range.mp hi) ha) n) ((nn n).trans (base n))
  have rate : 1 < 1 + C⁻¹ := lt_add_of_pos_right _ (inv_pos.mpr cp)
  refine ⟨_,rate,a,ha,ratio_margin (H := H) (zero_lt_one.trans rate) N (lower N le_rfl)
    (fun n hn => ?_)⟩
  rw [add_mul,one_mul]
  have bd : C⁻¹ * H n ≤ A n := by
    exact (inv_mul_le_iff₀ cp).mpr (upper n hn)
  linarith only [bd,inc n]

variable {D : ℕ} {I : Type} [Fintype I]

/-- Unit upper growth, tested by each linear observable. -/
def Subexponential (x : ℕ → Fin D → ℝ) : Prop :=
  ∀ g : (Fin D → ℝ) →ₗ[ℝ] ℝ, ∀ r : ℝ, 1 < r → Minor r 0 (fun n => g (x n))

/-- The polynomial alternative, failure direction. -/
theorem failed_bound {U V : I → (Fin D → ℝ) →ₗ[ℝ] ℝ} {e : (Fin D → ℝ) →ₗ[ℝ] ℝ}
    (no : ¬ ∃ b, Test U V e D b) (x : ℕ → Fin D → ℝ)
    (edges : ∀ n i, 0 ≤ U i (x n) + V i (x (n+1))) (nn : ∀ n, 0 ≤ e (x n))
    (growth : Subexponential x) : BoundedSum (fun n => e (x n)) := by
  by_contra div
  obtain ⟨f,chain⟩ := failed_chain no
  obtain ⟨a,ha,c,hc⟩ := dependence f
  obtain ⟨r,hr,k,_,δ,hδ,N,hN⟩ := chain_forces_growth (D := D) (fun n => e (x n))
    (fun i n => f i (x n)) nn (fun n => (chain _ _ (edges n)).1)
    (fun i hi n => (chain _ _ (edges n)).2 i hi)
    ⟨a,ha,c,fun n => hc (x n)⟩ div
  have small := Minor.sum (d := 0) (zero_lt_one.trans hr) (range (k+1))
    (fun i n => f i (x n)) (fun i _ => growth (f i) r hr)
  obtain ⟨M,hM⟩ := small _ (half_pos hδ)
  let n := max (max N M) 1
  have eq := (hN n (by unfold n; omega)).trans
    ((le_abs_self _).trans (hM n (by unfold n; omega)))
  exact (mul_lt_mul_of_pos_right (half_lt_self hδ)
    (monomial_pos (zero_lt_one.trans hr) 0 (by unfold n; omega : 0 < n))).not_ge eq

end SLC.RegularSigns.Polynomial
