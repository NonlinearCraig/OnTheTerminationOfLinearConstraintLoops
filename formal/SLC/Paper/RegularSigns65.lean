import SLC.Paper.RegularSignsLeader

/-!
# Lemma 65. Regularization with prescribed support

The input matrix has k columns and degree at most l+1. The realization
uses at most k distinct positive rates. Every coordinate of every
polynomial factor has vanishing forward difference of order (l+1)k+1.
For each coordinate the actual greatest responding rate is exhibited,
and that rate is at least one when the input partial sums are unbounded.
The entire trajectory is strictly positive from a common cutoff.
-/

open Polynomial

namespace SLC.RegularSigns.Windows
open Finset
open RegularSigns.Polynomial (Degree BoundedSum)
open Shift (Seq Block)
noncomputable section

variable {I : Type} {l k : ℕ} {T : Matrix I l k}

def polynomial (T : Matrix I l k) (i : I) (j : Fin k) : ℝ[X] :=
  ∑ t, C (T i t j) * X^t.val

theorem polynomial_iff (T : Matrix I l k) (x : Fin k → Seq) :
    Shift.Kernel (polynomial T) x ↔ Solves T (fun n j => x j n) := by
  have eval (i : I) (n : ℕ) : Shift.rows (polynomial T) x i n =
      ∑ t, ∑ j, T i t j * x j (n+t.val) := by
    simp only [Shift.rows,polynomial,Shift.act_sum,Shift.act_mul,Shift.act_const,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Shift.act_shift]
    exact sum_comm
  exact ⟨fun h n i => (eval i n).symm.trans (congrFun (h i) n),
    fun h i => funext fun n => (eval i n).trans (h n i)⟩

def realize (t : Finset ℝ) (p : ℝ → ℕ → Fin k → ℝ) (n : ℕ) (j : Fin k) :=
  ∑ a ∈ t, a^n * p a n j

variable [Fintype I]

/-- Regularization of the original equations, including both quantitative
bounds and the divergence clause. No assumption is made on growth. -/
theorem lemma65 {u : ℕ → Fin k → ℝ} (sol : Solves T u) (nn : ∀ n j, 0 ≤ u n j)
    (often : ∀ j N, ∃ n ≥ N, 0 < u n j) :
    ∃ (t : Finset ℝ) (p : ℝ → ℕ → Fin k → ℝ), t.card ≤ k ∧ (∀ a ∈ t, 0 < a) ∧
      (∀ a ∈ t, Solves T (fun n => a^n • p a n)) ∧
      (∀ a ∈ t, ∀ j, Degree ((l+1)*k) (fun n => p a n j)) ∧
      Solves T (realize t p) ∧ (∃ N, ∀ n ≥ N, ∀ j, 0 < realize t p n j) ∧
      ∀ j, ∃ a ∈ t, (∀ n, 1 ≤ p a n j) ∧ (∀ b ∈ t, a < b → ∀ n, p b n j = 0) ∧
        Margin a 0 (fun n => realize t p n j) ∧ (¬ BoundedSum (fun n => u n j) → 1 ≤ a) := by
  classical
  let x (j : Fin k) (n : ℕ) := u n j
  have input : Shift.Input (polynomial T) x :=
    ⟨(polynomial_iff T x).mpr sol,fun j n => nn n j,often⟩
  obtain ⟨t,card,pos,y,⟨z,hz,rfl⟩,eq,good⟩ := Shift.ordinary I (Fin k) _ x input
  have best (j : Fin k) : ∃ a ∈ t, Margin a 0 (z a j) ∧
      (∀ b ∈ t, a < b → z b j = 0) ∧ (¬ BoundedSum (fun n => u n j) → 1 ≤ a) := by
    obtain ⟨μ,hμ,h,need⟩ := good j
    rw [Finset.sum_apply] at h
    obtain ⟨a,ha,le,large,top⟩ := Shift.leader (fun s => z s j) pos (fun s hs => hz s hs j)
      hμ h
    exact ⟨a,ha,large,top,fun div => (need div).trans le⟩
  choose lead mem margin top required using best
  have equations (a : ℝ) (ha : a ∈ t) : Solves T (fun n j => z a j n) :=
    (polynomial_iff T (z a)).mp (Shift.separate_rows _ t z hz eq a ha)
  have selected (a : ℝ) (ha : a ∈ t) (j : Fin k) (hj : lead j = a) :
      Margin a 0 (fun n => z a j n) := by
    subst a
    exact margin j
  have vanish (a : ℝ) (ha : a ∈ t) (j : Fin k) (hj : lead j < a) (n : ℕ) :
      z a j n = 0 := congrFun (top j a ha hj) n
  choose! p kernel degree large silent using fun a ha =>
    degree_at_rate (pos a ha) (equations a ha) (hz a ha)
      (fun j => lead j = a) (fun j => lead j < a) (selected a ha) (vanish a ha)
  let v (a : ℝ) (j : Fin k) (n : ℕ) := a^n * p a n j
  have blocks (a : ℝ) (ha : a ∈ t) (j : Fin k) : Block a (v a j) :=
    Shift.of_degree (degree a ha j) _
  have valid : Shift.Kernel (polynomial T) (∑ a ∈ t, v a) := by
    intro i
    rw [Shift.rows_sum]
    exact sum_eq_zero fun a ha => (polynomial_iff _ _).mpr (kernel a ha) i
  have all (j : Fin k) : Margin (lead j) 0 (fun n => realize t p n j) := by
    have selected (n : ℕ) : lead j ^ n ≤ v (lead j) j n :=
      le_mul_of_one_le_right (pow_pos (pos _ (mem j)) n).le (large _ (mem j) j rfl n)
    have zero (a : ℝ) (ha : a ∈ t) (lt : lead j < a) : v a j = 0 := by
      funext n
      simp only [v,silent _ ha j lt,mul_zero,Pi.zero_apply]
    have dom := Shift.dominant (fun a => v a j) pos (fun a ha => blocks a ha j)
      (mem j) selected zero
    rw [show (fun n => realize t p n j) = ∑ a ∈ t, v a j by
      funext n; simp only [realize,v,Finset.sum_apply]]
    exact dom
  refine ⟨t,p,by simpa only [Fintype.card_fin] using card,pos,kernel,degree,?_,?_,fun j =>
    ⟨lead j,mem j,large _ (mem j) j rfl,fun b hb lt => silent _ hb j lt,all j,required j⟩⟩
  · convert (polynomial_iff _ _).mp valid using 1
    ext n j
    simp [Finset.sum_apply, realize, v]
  choose cut stable using fun j => (all j).positive (pos _ (mem j))
  refine ⟨∑ j, cut j,fun n hn j => stable j n ?_⟩
  exact (single_le_sum (fun i _ => Nat.zero_le (cut i)) (mem_univ j)).trans hn

end
end SLC.RegularSigns.Windows
