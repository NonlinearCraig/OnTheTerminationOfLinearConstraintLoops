import SLC.Concise.HeightFactors
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Size of periodic solutions (Lemma 74, conditional on arithmetic data)

Work over the complex numbers in the original coordinates. The norm on
a finite product is the maximum norm. The proof factors the characteristic
polynomial instead of choosing a Schur basis.

The only spectral inputs to the last theorem are a bounded integral
polynomial for each non-unit squared modulus minus one and a quantitative
unit-circle separation for the prescribed period. This file does not
supply the determinant height calculation or the theorem on linear forms
in logarithms. The exponent is polynomial in the displayed parameters
and uses the width l of the period, never the period itself.
-/

namespace SLC.PeriodHeight

open Matrix Polynomial

variable {n s d b h k l u w : ℕ} {A E K : ℝ}
    {D : Matrix (Fin n) (Fin n) ℂ} {x e : ℕ → Fin n → ℂ}

/-- The exact matrix bound in terms of a common scalar multiplier. -/
theorem matrix_bound (hs : 0 < s) (hA : 0 ≤ A) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hd : ∀ i j, ‖D i j‖ ≤ A) (he : ∀ t i, ‖e t i‖ ≤ E)
    (gap : ∀ z ∈ D.charpoly.roots, Gap s K z)
    (per : ∀ t, x (t+s) = x t) (rec : ∀ t, x (t+1) = D *ᵥ x t + e t)
    (t : ℕ) (i : Fin n) :
    ‖x t i‖ ≤ E * (1 + K * (n * A + n * A + 1))^n := by
  have split := IsAlgClosed.splits D.charpoly
  have kill (j : ℕ) : (aeval D (factors D.charpoly.roots)) *ᵥ x j = 0 := by
    have eq : D.charpoly = factors D.charpoly.roots :=
      split.eq_prod_roots_of_monic D.charpoly_monic
    rw [← eq, aeval_self_charpoly, zero_mulVec]
  have hm := annihilator hs hA hK hd D.charpoly.roots gap
    (fun _ hz => eigen_bound hA hd hz) hE he per rec kill t i
  rw [← split.natDegree_eq_card_roots, charpoly_natDegree_eq_dim, Fintype.card_fin] at hm
  exact hm

theorem matrix_dyadic (hs : 0 < s) (hn : n ≤ 2^d)
    (hd : ∀ i j, ‖D i j‖ ≤ 2^b) (he : ∀ t i, ‖e t i‖ ≤ 2^u)
    (gap : ∀ z ∈ D.charpoly.roots, Gap s (2^w) z)
    (per : ∀ t, x (t+s) = x t) (rec : ∀ t, x (t+1) = D *ᵥ x t + e t)
    (t : ℕ) : ‖x t‖ ≤ 2^(u + (w+(d+1)+b+2)*n) := by
  have hn' : n+n ≤ 2^(d+1) := by rw [pow_succ]; omega
  have hb := growth (b := b) (w := w) hn'
  rw [Nat.cast_add, add_mul] at hb
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  apply (matrix_bound hs (by positivity) (by positivity) (by positivity) hd he gap per rec t i).trans
  rw [pow_add, pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb n) (by positivity)

/-- Explicit exponent in the bound on two plus the maximum norm. -/
def width (n d b h k l u : ℕ) :=
  u + ((h + (d+b) + 1 + l*(k+1)) + (d+1) + b + 2) * n + 2

theorem lemma74_of_data (hs : 0 < s) (hl : s ≤ 2^l) (hn : n ≤ 2^d)
    (hd : ∀ i j, ‖D i j‖ ≤ 2^b) (he : ∀ t i, ‖e t i‖ ≤ 2^u)
    (off : ∀ z ∈ D.charpoly.roots, ‖z‖ ≠ 1 → RootData h (‖z‖^2 - 1))
    (on : ∀ z ∈ D.charpoly.roots, ‖z‖ = 1 → UnitData s h k z)
    (per : ∀ t, x (t+s) = x t) (rec : ∀ t, x (t+1) = D *ᵥ x t + e t)
    (t : ℕ) : 2 + ‖x t‖ ≤ 2^(width n d b h k l u) := by
  have size (z : ℂ) (hz : z ∈ D.charpoly.roots) : ‖z‖ ≤ 2^(d+b) := by
    rw [pow_add]
    exact (eigen_bound (by positivity) hd hz).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity))
  have hm := matrix_dyadic hs hn hd he
    (fun z hz => diagonal hs hl (size z hz) (off z hz) (on z hz)) per rec t
  unfold width
  rw [pow_add]
  have ho : (1:ℝ) ≤ 2^(u + (h + (d+b) + 1 + l*(k+1) + (d+1) + b + 2) * n) :=
    one_le_pow₀ (by norm_num)
  linarith

end SLC.PeriodHeight
