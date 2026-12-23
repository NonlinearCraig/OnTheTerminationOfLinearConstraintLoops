import SLC.Paper.AffineThresholdField

/-!
# Polynomial bit bound for the normalization base

The inputs to the estimate are the two rational arrays M and W of the
loop being normalized. No iterate or path variable occurs in the bound.
-/

namespace SLC.AffineThreshold.Level
open Finset Markov

variable {m n b : ℕ} {I : Type} [Fintype I]

def Fits (z : I → ℚ) (b : ℕ) : Prop :=
  ∀ i, (z i).den ≤ 2^b ∧ (z i).num.natAbs ≤ 2^b

theorem product_bits {z : I → ℚ} (h : Fits z b) :
    productDen z * heightOf z ≤ 2^(b * (Fintype.card I) + b) := by
  have pro : productDen z ≤ (2^b)^Fintype.card I := by
    calc
      _ ≤ ∏ _i : I, 2^b := prod_le_prod' fun i _ => (h i).1
      _ = _ := by simp
  have top : heightOf z ≤ 2^b := Finset.sup_le fun i _ => (h i).2
  rw [pow_add,pow_mul]
  exact Nat.mul_le_mul pro top

def heightBits (m n b : ℕ) := b * ((n+1)*(n+1)+m*(n+1)) + b

theorem height_bits (P : Loop ℚ (Fin n → ℚ) (Fin m))
    (hm : Fits (tableM P) b) (hw : Fits (tableW P) b) :
    Markov.height P ≤ 2^(heightBits m n b) := by
  have hm' := product_bits hm
  have hw' := product_bits hw
  simp only [Fintype.card_prod,Fintype.card_fin] at hm' hw'
  refine max_le (hm'.trans ?_) (hw'.trans ?_)
  all_goals
    apply pow_le_pow_right₀ (by decide)
    unfold heightBits
    rw [Nat.mul_add b]
    omega

def baseBits (m n b : ℕ) :=
  let row := (n + heightBits m n b + 1) * 2
  (3 + (1 + (m + n*2) + row)) * ((n+1) + 1) + row

private theorem two (j : ℕ) : j + 1 ≤ 2^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ]; omega

theorem sizeBase_bits (P : Loop ℚ (Fin n → ℚ) (Fin m))
    (hm : Fits (tableM P) b) (hw : Fits (tableW P) b) :
    sizeBase m n (Markov.height P) ≤ 2^(baseBits m n b) := by
  have part := Nat.mul_le_mul (two n) (height_bits P hm hw)
  rw [← pow_add] at part
  have row : ((n+1) * Markov.height P + 1)^2 ≤ 2^((n+heightBits m n b+1)*2) := by
    rw [pow_mul 2,pow_succ 2]
    have pos : 0 < 2^(n + heightBits m n b) := by positivity
    exact Nat.pow_le_pow_left (by omega) _
  unfold sizeBase Markov.base baseBits
  dsimp only
  rw [pow_add 2,pow_mul 2]
  refine Nat.mul_le_mul (Nat.pow_le_pow_left ?_ _) row
  rw [pow_add 2,pow_add 2 (1 + _),pow_add 2 1]
  exact Nat.mul_le_mul (by decide)
    (Nat.mul_le_mul (Nat.mul_le_mul (by decide) (two _)) row)

theorem sizeBase_length (P : Loop ℚ (Fin n → ℚ) (Fin m))
    (hm : Fits (tableM P) b) (hw : Fits (tableW P) b) :
    sizeBase m n (Markov.height P) < 2^(baseBits m n b + 1) := by
  have le := sizeBase_bits P hm hw
  rw [pow_succ]
  have pos := sizeBase_pos m n (Markov.height P)
  omega

end SLC.AffineThreshold.Level
