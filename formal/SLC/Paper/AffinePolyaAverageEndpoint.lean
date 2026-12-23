import SLC.Paper.AffinePolyaAverageTail

/-!
# Both endpoint bands of the sampled polynomial

A coefficient only sees sample j when j ≤ l ≤ j+D. If the active
samples agree, ordinary degree elevation suffices for this coefficient.
The same computation works in the left and reflected power bases.
-/

namespace SLC.Saturated.Averaging
open Finset Polynomial
noncomputable section

variable {M N D l j a : ℕ} {b : ℕ → ℝ → ℝ} {c : ℕ → ℝ} {x u : ℝ}

theorem localize (same : ∀ j ≤ N, j ≤ l → l ≤ j+D →
    sample D b (node N j) = sample D b u) :
    (average N D b).coeff l = ((1+X)^N * sample D b u).coeff l := by
  let fixed := fun i (_ : ℝ) => b i u
  have f : average N D fixed = (1+X)^N * sample D b u :=
    constant N D u fixed (fun _ _ => rfl)
  rw [← f,average,average,finset_sum_coeff,finset_sum_coeff]
  apply sum_congr rfl
  intro i hi
  by_cases hi' : i ≤ l ∧ l ≤ i+D
  · rw [same i (Nat.le_of_lt_succ (mem_range.mp hi)) hi'.1 hi'.2]
    rfl
  · rw [mul_assoc,mul_assoc,coeff_C_mul,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow_mul']
    split
    · rw [sample,sample,encode_coeff,encode_coeff,Nat.choose_eq_zero_of_lt
        (show D < l-i by omega)]
      simp
    · rfl

def mirror (right : Bool) (M l : ℕ) := if right then M-l else l
def shift (right : Bool) (j : ℕ) := if right then 0 else j

def endpointPoly (right : Bool) (D : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (D+1), C (c j) * (X^(shift right j)*(1+X)^(D-j))

theorem choose_ratio (hj : j ≤ M) (_hl : l ≤ M) :
    (if j ≤ l then ((M-j).choose (l-j) : ℝ) else 0) =
      M.choose l * ratio M l j := by
  by_cases low : j ≤ l
  · have pos : (0 : ℝ) < M.choose j := Nat.cast_pos.mpr (Nat.choose_pos hj)
    have fac : (0 : ℝ) < j.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have eq := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul (n := M) low)
    simp only [Nat.cast_mul] at eq
    rw [if_pos low,ratio,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,Nat.cast_mul]
    field_simp
    linarith
  · rw [if_neg low,ratio,Nat.descFactorial_of_lt (by omega)]
    simp

theorem reflected (right : Bool) (hj : j ≤ M) (hl : l ≤ M) :
    (if shift right j ≤ l then ((M-j).choose (l-shift right j) : ℝ) else 0) =
      M.choose l * ratio M (mirror right M l) j := by
  cases right
  · exact choose_ratio hj hl
  · have e := choose_ratio hj (Nat.sub_le M l)
    rw [Nat.choose_symm hl] at e
    simp only [shift,mirror,↓reduceIte,Nat.zero_le,Nat.sub_zero]
    rw [← e]
    split
    · exact congrArg Nat.cast (Nat.choose_symm_of_eq_add (by omega))
    · rw [Nat.choose_eq_zero_of_lt (by omega),Nat.cast_zero]

theorem endpoint_coeff (right : Bool) (c : ℕ → ℝ) (hl : l ≤ N+D) :
    ((1+X)^N * endpointPoly right D c).coeff l =
      (N+D).choose l * ∑ j ∈ range (D+1), c j * ratio (N+D) (mirror right (N+D) l) j := by
  rw [endpointPoly,mul_sum,finset_sum_coeff,mul_sum]
  apply sum_congr rfl
  intro j hj
  have le := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [mul_left_comm,mul_left_comm ((1+X : ℝ[X])^N),← pow_add,coeff_C_mul,
    coeff_X_pow_mul',coeff_one_add_X_pow,show N+(D-j) = N+D-j by omega,
    reflected right (by omega) hl]
  ring

theorem endpoint_nonneg (right : Bool) (hl : l ≤ N+D)
    (localSample : ∀ j ≤ N, j ≤ l → l ≤ j+D →
      sample D b (node N j) = sample D b u)
    (power : sample D b u = endpointPoly right D c) (h : Endpoint D a c x)
    (near : (mirror right (N+D) l : ℝ)/((N+D : ℕ) : ℝ) ≤ x) :
    0 ≤ (average N D b).coeff l := by
  have dist : mirror right (N+D) l ≤ N+D := by
    unfold mirror
    split <;> omega
  rw [localize localSample,power,endpoint_coeff _ _ hl]
  exact mul_nonneg (Nat.cast_nonneg _) (h.nonneg (by omega) dist near)

end
end SLC.Saturated.Averaging
