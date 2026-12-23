import SLC.Paper.MarkovTestClear

/-!
# Polynomial bit bounds for the orbit scaling factor

All bounds use the numerator and denominator of reduced rational entries.
The two budgets are explicit polynomials and do not depend on the horizon.
-/

namespace SLC.Markov
open AffineThreshold Finset

def Fits (s : ℕ) (x : ℚ) : Prop := x.num.natAbs < 2^s ∧ x.den < 2^s

def heightBudget (m n s : ℕ) : ℕ := s * ((n+1)*(n+1) + m*(n+1) + 1) + 1

def baseBudget (m r s : ℕ) : ℕ := (3 + (1 + m + (r+s+1)*2)) * (r+1) + 1

theorem table_bound {I : Type} [Fintype I] (z : I → ℚ) (s : ℕ) (h : ∀ i, Fits s (z i)) :
    productDen z * heightOf z ≤ 2 ^ (s * (Fintype.card I + 1)) := by
  have den : productDen z ≤ (2^s)^Fintype.card I := by
    calc
      _ ≤ ∏ _i : I, (2^s : ℕ) := Finset.prod_le_prod'
        (fun i _ => (h i).2.le)
      _ = _ := by simp
  have num : heightOf z ≤ 2^s := Finset.sup_le fun i _ => (h i).1.le
  rw [pow_mul, pow_succ]
  exact Nat.mul_le_mul den num

theorem height_bits {m n : ℕ} (P : Loop ℚ (Fin n → ℚ) (Fin m)) (s : ℕ)
    (hM : ∀ i, Fits s (tableM P i)) (hW : ∀ i, Fits s (tableW P i)) :
    height P < 2^heightBudget m n s := by
  have h₁ := table_bound (tableM P) s hM
  have h₂ := table_bound (tableW P) s hW
  simp only [Fintype.card_prod, Fintype.card_fin] at h₁ h₂
  unfold height heightBudget
  refine max_lt (h₁.trans_lt ?_) (h₂.trans_lt ?_)
  all_goals
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    apply Nat.lt_succ_of_le
    exact Nat.mul_le_mul_left s (by omega)

theorem base_bits (m r B s : ℕ) (h : B < 2^s) :
    base m r B < 2^baseBudget m r s := by
  have two (j : ℕ) : j + 1 ≤ 2 ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; omega
  have rb : r * B + 1 ≤ 2 ^ (r+s+1) := by
    have u := Nat.mul_le_mul ((Nat.le_succ r).trans (two r)) h.le
    have v : 0 < 2 ^ (r+s) := by positivity
    rw [← pow_add] at u
    rw [pow_succ]
    omega
  have le : 5 * (2 * (m+1) * (r*B + 1)^2) ≤ 2 ^ (3 + (1 + m + (r+s+1)*2)) := by
    rw [pow_add, pow_add, pow_add 2 1 m, pow_mul]
    exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul
      (Nat.mul_le_mul (by decide) (two m)) (Nat.pow_le_pow_left rb _))
  unfold base baseBudget
  exact (Nat.pow_le_pow_left le (r+1)).trans_lt (by
    rw [← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem scaling_bits {m n : ℕ} (P : Loop ℚ (Fin n → ℚ) (Fin m)) (s : ℕ)
    (hM : ∀ i, Fits s (tableM P i)) (hW : ∀ i, Fits s (tableW P i)) :
    base m (n+1) (height P) < 2^baseBudget m (n+1) (heightBudget m n s) :=
  base_bits _ _ _ _ (height_bits P s hM hW)

end SLC.Markov
