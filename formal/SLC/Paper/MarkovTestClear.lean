import SLC.Paper.MarkovTestBound

/-!
# Explicit clearing factors for the update and guard in Theorem 51

The factors and the entry bound only inspect the two input arrays.
Both products are positive even for an empty family of guard rows.
-/

namespace SLC.Markov
open AffineThreshold Finset

variable {I : Type} [Fintype I] (z : I → ℚ)

def productDen : ℕ := ∏ i, (z i).den
def heightOf : ℕ := univ.sup fun i => (z i).num.natAbs

theorem productDen_pos : 0 < productDen z := prod_pos fun _ _ => Rat.den_pos _

theorem productDen_cast (i : I) : ∃ a : ℤ, (a : ℚ) = productDen z * z i := by
  have h : (z i).den ∣ productDen z := dvd_prod_of_mem _ (mem_univ i)
  obtain ⟨n, hn⟩ := h
  refine ⟨(n : ℤ) * (z i).num, ?_⟩
  rw [hn, Nat.cast_mul, mul_comm _ (n : ℚ), mul_assoc, Rat.den_mul_eq_num,
    Int.cast_mul, Int.cast_natCast]

theorem productDen_abs (i : I) :
    |(productDen z : ℚ) * z i| ≤ ((productDen z * heightOf z : ℕ) : ℚ) := by
  have one : (1 : ℚ) ≤ (z i).den := by exact_mod_cast Rat.den_pos _
  have le : |z i| ≤ (heightOf z : ℚ) := by
    calc
      _ ≤ ((z i).den : ℚ) * |z i| := le_mul_of_one_le_left (abs_nonneg _) one
      _ = |((z i).num : ℚ)| := by
        have e := congrArg abs (Rat.den_mul_eq_num (z i))
        rw [abs_mul, abs_of_nonneg (show 0 ≤ ((z i).den : ℚ) from Nat.cast_nonneg _)] at e
        exact e
      _ ≤ _ := by
        have h : (z i).num.natAbs ≤ heightOf z :=
          Finset.le_sup (f := fun j => (z j).num.natAbs) (mem_univ i)
        rw [← Int.cast_abs, ← Nat.cast_natAbs]
        exact Nat.cast_le.mpr h
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left le (Nat.cast_nonneg _)

variable {m n k : ℕ} (P : Loop ℚ (Fin n → ℚ) (Fin m))

def tableM (ij : Fin (n+1) × Fin (n+1)) : ℚ := M P ij.1 ij.2
def tableW (ij : Fin m × Fin (n+1)) : ℚ := W P ij.1 ij.2

def factorM : ℚ := productDen (tableM P)
def factorW : ℚ := productDen (tableW P)
def height : ℕ :=
  max (productDen (tableM P) * heightOf (tableM P))
      (productDen (tableW P) * heightOf (tableW P))

theorem cleared : IntegralData P (factorM P) (factorW P) (height P) where
  ha := Nat.cast_pos.mpr (productDen_pos _)
  hd := Nat.cast_pos.mpr (productDen_pos _)
  intM i j := productDen_cast (tableM P) (i, j)
  intW i j := productDen_cast (tableW P) (i, j)
  smallM i j := (productDen_abs (tableM P) (i, j)).trans (Nat.cast_le.mpr (le_max_left _ _))
  smallW i j := (productDen_abs (tableW P) (i, j)).trans (Nat.cast_le.mpr (le_max_right _ _))

theorem time_cleared (hk : 1 ≤ k) :
    P.Time k ↔ BoundedWeights (trows P (factorM P) (factorW P)) (target n)
      (base m (n+1) (height P) : ℚ) k :=
  time_bounded P _ _ _ (cleared P) hk

end SLC.Markov
