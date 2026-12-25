import SLC.Paper.RegularSigns
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Quantitative comparison of the rates in Appendix A

The elementary estimate uses Bernoulli's inequality at a rate strictly
between two given rates. It handles arbitrary fixed polynomial degrees.
-/

namespace SLC.RegularSigns
open Finset

def monomial (r : ℝ) (d n : ℕ) := r^n * (n : ℝ)^d

variable {r s R : ℝ} {k d : ℕ} {f g : ℕ → ℝ}

theorem monomial_nonneg (hr : 0 < r) (d n : ℕ) : 0 ≤ monomial r d n :=
  mul_nonneg (pow_nonneg hr.le n) (pow_nonneg (Nat.cast_nonneg n) d)

theorem monomial_pos (hr : 0 < r) (d : ℕ) {n : ℕ} (hn : 0 < n) : 0 < monomial r d n :=
  mul_pos (pow_pos hr n) (pow_pos (Nat.cast_pos.mpr hn) d)

private theorem bernoulli (hs : 0 < s) (h : s < R) (n : ℕ) :
    s^n * ((n : ℝ) * (R/s - 1)) ≤ R^n := by
  have hr : 1 < R / s := (one_lt_div hs).mpr h
  have h1 := one_add_mul_le_pow (a := R/s - 1) (by linarith only [hr]) n
  rw [add_sub_cancel, div_pow] at h1
  rw [mul_comm]
  apply (le_div_iff₀ (pow_pos hs n)).mp
  exact (le_add_of_nonneg_left zero_le_one).trans h1

private theorem exponential_comparison (hr : 0 < r) (h : r < R)
    (k : ℕ) {C : ℝ} (hc : 0 < C) :
    ∃ N, ∀ n ≥ N, C * monomial r k n ≤ R^n := by
  induction k generalizing R C with
  | zero =>
    have hd := sub_pos.mpr ((one_lt_div hr).mpr h)
    obtain ⟨N,hN⟩ := exists_nat_gt (C / (R/r - 1))
    refine ⟨N, fun n hn => ?_⟩
    have big := (div_lt_iff₀ hd).mp (hN.trans_le (Nat.cast_le.mpr hn))
    rw [monomial,pow_zero,mul_one,mul_comm]
    exact (mul_le_mul_of_nonneg_left big.le (pow_nonneg hr.le n)).trans (bernoulli hr h n)
  | succ k ih =>
    obtain ⟨s,hs,hR⟩ := exists_between h
    have sp := hr.trans hs
    have hd := sub_pos.mpr ((one_lt_div sp).mpr hR)
    obtain ⟨N,hN⟩ := ih hs (div_pos hc hd)
    refine ⟨N, fun n hn => ?_⟩
    calc
      C * monomial r (k+1) n =
          (C / (R/s - 1) * monomial r k n) * ((n : ℝ) * (R/s - 1)) := by
        rw [monomial,monomial,pow_succ]
        conv_lhs => rw [← div_mul_cancel₀ C hd.ne']
        ring
      _ ≤ s^n * ((n : ℝ) * (R/s - 1)) :=
        mul_le_mul_of_nonneg_right (hN _ hn) (mul_nonneg (Nat.cast_nonneg n) hd.le)
      _ ≤ R^n := bernoulli sp hR n

def Earlier (r : ℝ) (k : ℕ) (R : ℝ) (d : ℕ) := r < R ∨ (r = R ∧ k < d)

/-- Any multiple of a lower rate or lower degree is eventually dominated. -/
theorem monomial_comparison (hr : 0 < r) (h : Earlier r k R d) {C : ℝ} (hc : 0 < C) :
    ∃ N, ∀ n ≥ N, C * monomial r k n ≤ monomial R d n := by
  rcases h with lt|⟨rfl,lt⟩
  · obtain ⟨N,hN⟩ := exponential_comparison hr lt k hc
    refine ⟨max N 1,fun n hn => ?_⟩
    have one : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact (hN _ (by omega)).trans
      (le_mul_of_one_le_right (pow_nonneg (hr.trans lt).le n) (one_le_pow₀ one))
  obtain ⟨N,hN⟩ := exists_nat_gt C
  refine ⟨max N 1,fun n hn => ?_⟩
  have one : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have big : C ≤ (n : ℝ) := hN.le.trans (Nat.cast_le.mpr (by omega))
  calc
    C * monomial r k n ≤ (n : ℝ) * monomial r k n :=
      mul_le_mul_of_nonneg_right big (monomial_nonneg hr _ _)
    _ = r^n * (n : ℝ)^(k+1) := by rw [monomial,pow_succ]; ring
    _ ≤ monomial r d n :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ one lt) (pow_nonneg hr.le n)

/-- Small relative to the indicated exponential monomial on a tail. -/
def Minor (r : ℝ) (d : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, |f n| ≤ ε * monomial r d n

namespace Minor

theorem zero (hr : 0 < r) (d : ℕ) : Minor r d (fun _ => 0) := by
  intro ε he
  exact ⟨0,fun n _ => by rw [abs_zero]; exact mul_nonneg he.le (monomial_nonneg hr _ _)⟩

theorem add (hf : Minor r d f) (hg : Minor r d g) : Minor r d (fun n => f n + g n) := by
  intro ε he
  obtain ⟨N,hN⟩ := hf _ (half_pos he)
  obtain ⟨M,hM⟩ := hg _ (half_pos he)
  refine ⟨max N M,fun n hn => ?_⟩
  apply (abs_add_le _ _).trans
  linarith only [hN n (by omega),hM n (by omega)]

theorem sum {I : Type} (hr : 0 < r) (s : Finset I) (u : I → ℕ → ℝ)
    (h : ∀ i ∈ s, Minor r d (u i)) : Minor r d (fun n => ∑ i ∈ s, u i n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero hr d
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem of_bound (hr : 0 < r) (h : Earlier r k R d)
    (C : ℝ) (N : ℕ) (hb : ∀ n ≥ N, |f n| ≤ C * monomial r k n) : Minor R d f := by
  intro ε he
  let B := |C| + 1
  have bp : 0 < B := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  obtain ⟨M,hM⟩ := monomial_comparison hr h (div_pos bp he)
  refine ⟨max M N,fun n hn => ?_⟩
  calc
    |f n| ≤ C * monomial r k n := hb _ (by omega)
    _ ≤ B * monomial r k n :=
      mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
        (monomial_nonneg hr _ _)
    _ = ε * (B / ε * monomial r k n) := by rw [← mul_assoc,mul_div_cancel₀ B he.ne']
    _ ≤ ε * monomial R d n := mul_le_mul_of_nonneg_left (hM _ (by omega)) he.le

theorem coeff (hr : 0 < r) (h : Earlier r k R d) (a : ℝ) :
    Minor R d (fun n => a * monomial r k n) :=
  of_bound hr h |a| 0 fun n _ => by rw [abs_mul,abs_of_nonneg (monomial_nonneg hr k n)]

end Minor

end SLC.RegularSigns
