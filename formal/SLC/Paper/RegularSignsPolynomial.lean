import SLC.Paper.RegularSigns
import SLC.Paper.ChainDefs

/-!
# The polynomial test in Lemma 65

Write the test over a window space X, using Pascal coefficients for the
forward-difference polynomials. Every linear image of the resulting
trajectory has vanishing (D+1)-st difference.
-/

namespace SLC.RegularSigns.Polynomial
open Finset

/-- Binomial coefficients, by Pascal's recurrence. -/
def binom : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | n + 1, i + 1 => binom n (i+1) + binom n i

theorem binom_zero (n : ℕ) : binom n 0 = 1 := by cases n <;> rfl

variable {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X] {D : ℕ}

def newton (D : ℕ) (b : ℕ → X) (n : ℕ) : X :=
  ∑ i ∈ range (D+1), binom n i • b i

theorem newton_zero (D : ℕ) (b : ℕ → X) : newton D b 0 = b 0 := by
  rw [newton,sum_range_succ']
  simp [binom]

theorem newton_succ (b : ℕ → X) (hz : b (D+1) = 0) (n : ℕ) :
    newton D b (n+1) = newton D b n + newton D (fun i => b (i+1)) n := by
  rw [newton,sum_range_succ',newton,sum_range_succ',newton,sum_range_succ]
  simp only [binom_zero,binom,add_smul,sum_add_distrib,hz,smul_zero,add_zero]
  exact add_right_comm _ _ _

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem newton_eval (e : X →ₗ[K] K) (D : ℕ) (b : ℕ → X) (n : ℕ) :
    e (newton D b n) = ∑ i ∈ range (D+1), (binom n i : K) * e (b i) := by
  simp only [newton,map_sum,map_nsmul,nsmul_eq_mul]

/-- Degree at most D in the finite-difference characterization. -/
def Degree (D : ℕ) (f : ℕ → K) : Prop :=
  (diff 1)^[D+1] f = fun _ => 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem degree_newton (e : X →ₗ[K] K) (b : ℕ → X) (hz : b (D+1) = 0) :
    Degree D (fun n => e (newton D b n)) := by
  induction D generalizing b with
  | zero =>
    funext n
    change diff 1 (fun n => e (newton 0 b n)) n = 0
    simp only [diff,newton_succ b hz,map_add,one_mul,
      add_sub_cancel_left]
    simp [newton,hz]
  | succ D ih =>
    have step : diff 1 (fun n => e (newton (D+1) b n)) =
        fun n => e (newton D (fun i => b (i+1)) n) := by
      funext n
      simp only [diff,newton_succ b hz,map_add,one_mul,add_sub_cancel_left]
      rw [newton,sum_range_succ,hz,smul_zero,add_zero]
      rfl
    rw [Degree,Function.iterate_succ_apply,step]
    exact ih _ hz

theorem Degree.split {f : ℕ → K} (h : Degree D f) : Split f := by
  induction D generalizing f with
  | zero =>
    apply Split.step (r := 1) zero_lt_one
    rw [show diff 1 f = fun _ => 0 from h]
    exact .zero
  | succ D ih =>
    apply Split.step (r := 1) zero_lt_one
    apply ih
    rwa [Degree, Function.iterate_succ_apply] at h

def Test (U V : I → X →ₗ[K] K) (e : X →ₗ[K] K) (D : ℕ) (b : ℕ → X) : Prop :=
  b (D+1) = 0 ∧ 1 ≤ e (b 0) ∧
    ∀ i ≤ D, ∀ j, 0 ≤ U j (b i) + V j (b i) + V j (b (i+1))

variable {U V : I → X →ₗ[K] K} {e : X →ₗ[K] K} {b : ℕ → X}

/-- Every window constraint holds at every time, starting at time zero. -/
theorem Test.valid (h : Test U V e D b) (n : ℕ) (j : I) :
    0 ≤ U j (newton D b n) + V j (newton D b (n+1)) := by
  rw [newton_succ b h.1,map_add,newton_eval,newton_eval,newton_eval,← add_assoc,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_nonneg
  intro i hi
  rw [← mul_add,← mul_add]
  exact mul_nonneg (Nat.cast_nonneg _) (h.2.2 i (Nat.le_of_lt_succ (mem_range.mp hi)) j)

/-- If the nonnegativity row is included in the test then the selected
coordinate has a uniform positive lower bound. -/
theorem Test.margin (h : Test U V e D b) (row : ∃ j, U j = e ∧ V j = 0) (n : ℕ) :
    1 ≤ e (newton D b n) := by
  obtain ⟨j,hu,hv⟩ := row
  have nn (i : ℕ) (hi : i ≤ D) : 0 ≤ e (b i) := by
    simpa only [hu,hv,LinearMap.zero_apply,add_zero] using h.2.2 i hi j
  rw [newton_eval]
  apply le_trans _ (single_le_sum (f := fun i => (binom n i : K) * e (b i))
    (fun i hi => mul_nonneg (Nat.cast_nonneg _) (nn i (Nat.le_of_lt_succ (mem_range.mp hi))))
    (mem_range.mpr (Nat.zero_lt_succ D)))
  simpa only [binom_zero,Nat.cast_one,one_mul] using h.2.1

theorem successful (h : ∃ b, Test U V e D b) (row : ∃ j, U j = e ∧ V j = 0) :
    ∃ x : ℕ → X, (∀ n j, 0 ≤ U j (x n) + V j (x (n+1))) ∧
      (∀ n, 1 ≤ e (x n)) ∧ ∀ a : X →ₗ[K] K, Degree D (fun n => a (x n)) := by
  obtain ⟨b,h⟩ := h
  exact ⟨newton D b,h.valid,h.margin row,fun a => degree_newton a b h.1⟩

end SLC.RegularSigns.Polynomial
