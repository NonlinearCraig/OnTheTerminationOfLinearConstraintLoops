import SLC.Paper.AffinePolyaAverageEstimate

/-!
# The sampled polynomial and its normalized coefficients

The variable X is the odds t/(1-t). The sample at j/N is a degree-D
polynomial with ordinary coefficient i equal to choose(D,i) bᵢ(j/N).
Averaging these samples with the degree-N Bernstein weights gives
exactly choose(N+D,l) βₗ as coefficient l in odds coordinates.
-/

namespace SLC.Saturated.Averaging
open Polynomial Finset
noncomputable section

def encode (d : ℕ) (f : ℕ → ℝ) : ℝ[X] :=
  ∑ i ∈ range (d+1), C ((d.choose i : ℝ) * f i) * X^i

def sample (D : ℕ) (b : ℕ → ℝ → ℝ) (u : ℝ) : ℝ[X] := encode D (fun i => b i u)

def average (N D : ℕ) (b : ℕ → ℝ → ℝ) : ℝ[X] :=
  ∑ j ∈ range (N+1), C (N.choose j : ℝ) * X^j * sample D b (node N j)

theorem encode_coeff (d : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    (encode d f).coeff i = d.choose i * f i := by
  rw [encode,finset_sum_coeff]
  simp only [coeff_C_mul,coeff_X_pow]
  by_cases le : i ≤ d
  · rw [sum_eq_single i]
    · simp
    · intro j _ ne
      simp [Ne.symm ne]
    · simp [le]
  · rw [sum_eq_zero,Nat.choose_eq_zero_of_lt (not_le.mp le)]
    · simp
    · intro j hj
      have h := mem_range.mp hj
      split
      · omega
      · rw [mul_zero]

theorem transpose (N D : ℕ) (b : ℕ → ℝ → ℝ) :
    average N D b = ∑ i ∈ range (D+1),
      C (D.choose i : ℝ) * (encode N (fun j => b i (node N j)) * X^i) := by
  simp only [average,sample,encode,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  simp only [map_mul]
  ring

theorem product (N D l : ℕ) (b : ℕ → ℝ → ℝ) :
    (average N D b).coeff l = (N+D).choose l * beta N D l b := by
  rw [transpose,finset_sum_coeff,beta,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [coeff_C_mul,coeff_mul_X_pow',encode_coeff,urn]
  by_cases large : l ≤ N+D
  · have pos : (0 : ℝ) < (N+D).choose l := Nat.cast_pos.mpr (Nat.choose_pos large)
    split
    · field_simp
    · simp
  · have le := mem_range.mp hi
    rw [Nat.choose_eq_zero_of_lt (show N < l-i by omega)]
    simp

theorem initial (N D : ℕ) (b : ℕ → ℝ → ℝ) :
    (average N D b).coeff 0 = b 0 0 := by
  rw [product,beta,sum_eq_single 0]
  · simp [urn,node]
  · intro i _ ne
    have bad : ¬ i ≤ 0 := by omega
    simp [urn,bad]
  · simp

theorem degree_support (N D : ℕ) (b : ℕ → ℝ → ℝ) :
    (average N D b).support ⊆ range (N+D+1) := by
  intro l hl
  by_contra no
  have high : N+D < l := by rw [mem_range] at no; omega
  apply Polynomial.mem_support_iff.mp hl
  rw [product,Nat.choose_eq_zero_of_lt high,Nat.cast_zero,zero_mul]

theorem interior_coeff {N D l : ℕ} {b : ℕ → ℝ → ℝ} {H : ℝ}
    (hN : 0 < N) (hl : l ≤ N+D) (h : Control D b H)
    (margin : H*D/N + H*D*(D-1)/((N+D : ℕ) : ℝ) < diagonal D b (atNode N D l)) :
    0 < (average N D b).coeff l := by
  rw [product]
  exact mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hl)) (positive hN hl h margin)

theorem constant (N D : ℕ) (u : ℝ) (b : ℕ → ℝ → ℝ)
    (same : ∀ j ≤ N, sample D b (node N j) = sample D b u) :
    average N D b = (1+X)^N * sample D b u := by
  have eq : ∑ j ∈ range (N+1), C (N.choose j : ℝ) * X^j = (1+X : ℝ[X])^N := by
    have rep : encode N (fun _ => 1) = (1+X : ℝ[X])^N := by
      ext l
      rw [encode_coeff,coeff_one_add_X_pow,mul_one]
    simpa only [encode,mul_one] using rep
  rw [average,← eq,sum_mul]
  exact sum_congr rfl fun j hj => by rw [same j (Nat.le_of_lt_succ (mem_range.mp hj))]

end
end SLC.Saturated.Averaging
