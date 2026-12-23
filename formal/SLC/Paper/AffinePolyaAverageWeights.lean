import SLC.Paper.AffinePolyaCoeff
import Mathlib.Tactic.FieldSimp

/-!
# Degree elevation as a pair of probability weights

Multiplying hypergeometric weights by the probability of no repeated
draw leaves termwise lower bounds on the ordinary binomial weights.
The mass difference admits the elementary pair-collision bound.
-/

namespace SLC.Saturated.Averaging
open Finset Polynomial
noncomputable section

def urn (N D l i : ℕ) : ℝ :=
  (if i ≤ l then (N.choose (l-i) : ℝ) else 0) * D.choose i / (N+D).choose l

def bern (D i : ℕ) (t : ℝ) := t^i * (1-t)^(D-i) * D.choose i

def survival (M D : ℕ) : ℝ := (M.descFactorial D : ℝ) / (M : ℝ)^D

def atNode (N D l : ℕ) : ℝ := (l : ℝ) / ((N+D : ℕ) : ℝ)

theorem urn_nn (N D l i : ℕ) : 0 ≤ urn N D l i := by
  unfold urn
  split <;> positivity

theorem urn_sum {N D l : ℕ} (hl : l ≤ N+D) :
    ∑ i ∈ range (D+1), urn N D l i = 1 := by
  have deg : ((1+X : ℝ[X])^D).natDegree = D := by
    rw [natDegree_pow,add_comm 1,← C_1,natDegree_X_add_C,mul_one]
  have eq := Elevation.binomial ((1+X : ℝ[X])^D) N l
  rw [deg,← pow_add,coeff_one_add_X_pow] at eq
  simp only [coeff_one_add_X_pow] at eq
  unfold urn
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← eq,mul_inv_cancel₀]
  exact (Nat.cast_pos.mpr (Nat.choose_pos hl)).ne'

theorem bern_sum (D : ℕ) (t : ℝ) : ∑ i ∈ range (D+1), bern D i t = 1 := by
  unfold bern
  rw [← add_pow]
  simp

theorem mesh_interval {N D l : ℕ} (hN : 0 < N) (hl : l ≤ N+D) :
    atNode N D l ∈ Set.Icc (0 : ℝ) 1 := by
  unfold atNode
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (Nat.cast_le.mpr hl)⟩

theorem survival_nn (M D : ℕ) : 0 ≤ survival M D := by unfold survival; positivity

theorem survival_one {M : ℕ} (p : 0 < M) (D : ℕ) : survival M D ≤ 1 := by
  rw [survival,div_le_one (by positivity)]
  exact_mod_cast M.descFactorial_le_pow D

theorem collision {M : ℕ} (p : 0 < M) {D : ℕ} (le : D ≤ M) :
    2*(M : ℝ)*(1-survival M D) ≤ (D : ℝ)*(D-1) := by
  have mp : 0 < (M : ℝ) := Nat.cast_pos.mpr p
  induction D with
  | zero => simp [survival]
  | succ d ih =>
    have step : (M : ℝ) * survival M (d+1) = (M-d : ℝ) * survival M d := by
      rw [survival,survival,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub (by omega),pow_succ]
      field_simp
    rw [Nat.cast_succ]
    linarith only [step,ih (by omega),
      mul_le_mul_of_nonneg_left (survival_one p d) (Nat.cast_nonneg (α := ℝ) d)]

theorem falling_weight {N D l i : ℕ} (hl : l ≤ N+D) (hi : i ≤ D) :
    (urn N D l i * ((N+D).descFactorial D : ℝ)) =
      (l.descFactorial i : ℝ) * ((N+D-l).descFactorial (D-i) : ℝ) * D.choose i := by
  have eq := Elevation.weight hi hl
  have a := Nat.choose_mul_factorial_mul_factorial hl
  have b := Nat.factorial_mul_descFactorial (n := N+D) (k := D) (by omega)
  rw [Nat.add_sub_cancel] at b
  have aux :
      (if i ≤ l then N.choose (l-i) else 0) * (N+D).descFactorial D =
      l.descFactorial i * (N+D-l).descFactorial (D-i) * (N+D).choose l := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos N)
    calc
      _ = (if i ≤ l then N.choose (l-i) else 0) * (N.factorial * (N+D).descFactorial D) := by ring
      _ = (if i ≤ l then N.choose (l-i) else 0) * ((N+D).choose l * l.factorial * (N+D-l).factorial) := by rw [b,a]
      _ = ((if i ≤ l then N.choose (l-i) else 0) * l.factorial * (N+D-l).factorial) * (N+D).choose l := by ring
      _ = _ := by rw [← eq]; ring
  have pos : (0 : ℝ) < (N+D).choose l := Nat.cast_pos.mpr (Nat.choose_pos hl)
  have v := congrArg (Nat.cast : ℕ → ℝ) aux
  simp only [Nat.cast_mul,Nat.cast_ite,Nat.cast_zero] at v
  rw [urn,div_mul_eq_mul_div,div_eq_iff pos.ne',mul_right_comm, v]
  ring

theorem domination {N D l i : ℕ} (hN : 0 < N) (hl : l ≤ N+D) (hi : i ≤ D) :
    survival (N+D) D * urn N D l i ≤ bern D i (atNode N D l) := by
  let M := N+D
  have mp : 0 < (M : ℝ) := by unfold M; positivity
  have rest : 1 - atNode N D l = ((M-l : ℕ) : ℝ) / M := by
    rw [atNode,Nat.cast_sub hl,sub_div,div_self mp.ne']
  have first : (l.descFactorial i : ℝ) ≤ (l : ℝ)^i := by exact_mod_cast l.descFactorial_le_pow i
  have second : ((M-l).descFactorial (D-i) : ℝ) ≤ ((M-l : ℕ) : ℝ)^(D-i) := by
    exact_mod_cast (M-l).descFactorial_le_pow (D-i)
  rw [survival,mul_comm _ (urn _ _ _ _),← mul_div_assoc,falling_weight hl hi,bern,rest]
  change _ ≤ ((l : ℝ)/M)^i * (((M-l : ℕ) : ℝ)/M)^(D-i) * D.choose i
  rw [div_pow,div_pow,div_mul_div_comm,← pow_add,Nat.add_sub_of_le hi,
    div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul first second (by positivity) (by positivity))
      (Nat.cast_nonneg _)) (by positivity)

end
end SLC.Saturated.Averaging
