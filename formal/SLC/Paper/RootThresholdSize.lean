import SLC.Paper.RootThresholdSpectrum

/-!
# Binary size of the signed-root construction

If each radicand has magnitude at most 2^d, the iteration count and
the coefficient b²k both have a linear bit bound in d+m. The column
update is encoded by the two integer rows (b,a) and (1,b) with a
common denominator b+a.
-/

namespace SLC.RootThreshold.Input
open Finset
noncomputable section

variable {m d : ℕ} (P : Input m)

def clockBits (m d : ℕ) : ℕ :=
  (d+2) + ((3 + (m + (d+2))) + (m+2))

def coeffBits (m d : ℕ) : ℕ := (d+2)*2 + clockBits m d

private theorem two (i : ℕ) : i+1 ≤ 2^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ]; omega

theorem size_b (small : ∀ i, P.a i ≤ 2^d) : P.b ≤ 2^(d+2) := by
  have le : univ.sup P.a ≤ 2^d := Finset.sup_le fun i _ => small i
  have p : 0 < 2^d := by positivity
  rw [pow_add]
  unfold b
  omega

theorem size_log (small : ∀ i, P.a i ≤ 2^d) : P.bits ≤ 3 + (m + (d+2)) := by
  unfold bits
  apply Nat.find_min'
  rw [pow_add,pow_add 2 m]
  exact Nat.mul_le_mul_left 8 (Nat.mul_le_mul ((Nat.le_succ _).trans (two m)) (P.size_b small))

theorem size_k (small : ∀ i, P.a i ≤ 2^d) : P.k ≤ 2^clockBits m d := by
  let e := 3 + (m + (d+2))
  have log : P.bits ≤ 2^e := (P.size_log small).trans ((Nat.le_succ _).trans (two _))
  have large : 2^m+2 ≤ 2^(m+2) := by
    have pos : 0 < 2^m := by positivity
    rw [pow_add]
    omega
  unfold clockBits
  rw [pow_add 2 (d+2),pow_add 2 (3+_)]
  exact Nat.mul_le_mul (P.size_b small) (Nat.mul_le_mul log large)

theorem size_coefficient (small : ∀ i, P.a i ≤ 2^d) :
    P.b^2 * P.k ≤ 2^coeffBits m d := by
  unfold coeffBits
  rw [pow_add,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (P.size_b small) _) (P.size_k small)

theorem size_denominator (small : ∀ i, P.a i ≤ 2^d) (i : Fin m) :
    P.b + P.a i ≤ 2^(d+3) := by
  have b := P.size_b small
  have a := P.a_lt i
  rw [pow_succ]
  omega

theorem size_rhs (small : ∀ i, P.a i ≤ 2^d) (strict : Bool) (r : Row m) :
    |P.rhs ℚ strict r| ≤ 2^coeffBits m d := by
  have top : (P.b : ℚ)^2 * P.k ≤ 2^coeffBits m d := by exact_mod_cast P.size_coefficient small
  have b1 : (1 : ℚ) ≤ P.b := by exact_mod_cast P.b_pos
  have k1 : (1 : ℚ) ≤ P.k := by exact_mod_cast P.k_pos
  have ble : (P.b : ℚ) ≤ 2^coeffBits m d := by
    exact (le_self_pow₀ b1 (by decide : 2 ≠ 0)).trans
      ((le_mul_of_one_le_right (sq_nonneg _) k1).trans top)
  have kle : (P.k : ℚ) ≤ 2^coeffBits m d :=
    (le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_pow₀ b1)).trans top
  have one := b1.trans ble
  have zero := zero_le_one.trans one
  have bp := zero_le_one.trans b1
  have kp := zero_le_one.trans k1
  rcases r with j|⟨i,⟨l,t⟩|⟨l,t⟩|t⟩
  · fin_cases j
    · exact abs_zero.le.trans zero
    · change |-(P.k : ℚ)| ≤ _
      rwa [abs_neg,abs_of_nonneg kp]
    · exact abs_zero.le.trans zero
    · change |-(1 : ℚ)| ≤ _
      rwa [abs_neg,abs_one]
    · exact abs_one.le.trans one
    · cases strict
      · exact abs_zero.le.trans zero
      · change |-(P.k : ℚ)| ≤ _
        rwa [abs_neg,abs_of_nonneg kp]
  · cases t
    · exact abs_zero.le.trans zero
    · change |-(P.b : ℚ)| ≤ _
      rwa [abs_neg,abs_of_nonneg bp]
  · cases t <;> fin_cases l <;> simp [rhs,init,one]
  · change |-((P.b : ℚ)^2*P.k)| ≤ _
    rwa [abs_neg,abs_of_nonneg (mul_nonneg (sq_nonneg _) kp)]

end
end SLC.RootThreshold.Input
