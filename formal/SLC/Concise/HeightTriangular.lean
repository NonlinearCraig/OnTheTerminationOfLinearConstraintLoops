import SLC.Concise.Height

/-!
# Periodic solutions in triangular coordinates

The scalar estimate passes to a uniform bound in every dimension.
The separation hypothesis is only on the diagonal entries. The matrix
equation and periodicity are required of the original orbit in these
coordinates, with no a priori bound on the orbit.
-/

namespace SLC.PeriodHeight

open Finset

variable {s n : ℕ} {a c : ℕ → ℂ} {z : ℂ} {C K : ℝ}

/-- The two scalar separation conditions at a prescribed period. -/
def Gap (s : ℕ) (K : ℝ) (z : ℂ) : Prop :=
  (‖z‖ ≠ 1 → 1 ≤ K * |‖z‖ - 1|) ∧ (‖z‖ = 1 → s ≤ K * ‖z^s - 1‖)

theorem scalar (hs : 0 < s) (per : ∀ i, a (i+s) = a i)
    (rec : ∀ i, a (i+1) = z * a i + c i) (hc : ∀ i, ‖c i‖ ≤ C)
    (h : Gap s K z) (i : ℕ) : ‖a i‖ ≤ K * C := by
  have hp := (norm_nonneg _).trans (hc i)
  by_cases hz : ‖z‖ = 1
  · have hh := h.2 hz
    have hn : z^s ≠ 1 := by
      intro he
      rw [he, sub_self, norm_zero, mul_zero] at hh
      exact (not_le.mpr (by exact_mod_cast hs)) hh
    apply (unit_circle per rec hc hz hn i).trans
    rw [div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hn)), mul_right_comm]
    exact mul_le_mul_of_nonneg_right hh hp
  · apply (off_circle hs per rec hc hz i).trans
    rw [div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hz)), mul_right_comm K]
    simpa using mul_le_mul_of_nonneg_right (h.1 hz) hp

variable {D : Fin n → Fin n → ℂ} {y e : ℕ → Fin n → ℂ} {A E : ℝ}

/-- The off-diagonal part of a triangular row with the external input. -/
noncomputable def forcing (D : Fin n → Fin n → ℂ) (y e : ℕ → Fin n → ℂ)
    (i : Fin n) (t : ℕ) : ℂ :=
  (∑ j ∈ univ.erase i, D i j * y t j) + e t i

theorem row (rec : ∀ t i, y (t+1) i = (∑ j, D i j * y t j) + e t i)
    (i : Fin n) (t : ℕ) :
    y (t+1) i = D i i * y t i + forcing D y e i t := by
  rw [rec, forcing, ← sum_erase_add univ (fun j => D i j * y t j) (mem_univ i)]
  ring

theorem forcing_bound {U : ℝ} (hU : 0 ≤ U) (hA : 0 ≤ A)
    (tri : ∀ i j, j < i → D i j = 0)
    (hd : ∀ i j, ‖D i j‖ ≤ A) (he : ∀ t i, ‖e t i‖ ≤ E)
    (i : Fin n) (t : ℕ) (bound : ∀ j, i < j → ‖y t j‖ ≤ U) :
    ‖forcing D y e i t‖ ≤ n * A * U + E := by
  unfold forcing
  apply (norm_add_le _ _).trans
  refine add_le_add ((norm_sum_le _ _).trans ?_) (he t i)
  calc
    _ ≤ ∑ _j ∈ univ.erase i, A * U := by
      apply sum_le_sum
      intro j hj
      rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h | h
      · rw [tri i j h, zero_mul, norm_zero]
        exact mul_nonneg hA hU
      · rw [norm_mul]
        exact mul_le_mul (hd _ _) (bound j h) (norm_nonneg _) hA
    _ = ((univ.erase i).card : ℝ) * (A * U) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ n * A * U := by
      rw [mul_assoc]
      have hn : (univ.erase i).card ≤ n := by simp
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (mul_nonneg hA hU)

/-- A uniform norm bound, including non-diagonal matrices.
No diagonalizability or distinctness assumption is used. -/
theorem triangular (hs : 0 < s) (hA : 0 ≤ A) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (tri : ∀ i j, j < i → D i j = 0)
    (hd : ∀ i j, ‖D i j‖ ≤ A) (he : ∀ t i, ‖e t i‖ ≤ E)
    (gap : ∀ i, Gap s K (D i i)) (per : ∀ t, y (t+s) = y t)
    (rec : ∀ t i, y (t+1) i = (∑ j, D i j * y t j) + e t i)
    (t : ℕ) (i : Fin n) :
    ‖y t i‖ ≤ E * (1 + K * (n * A + 1))^n := by
  let B := 1 + K * (n * A + 1)
  have hB : 1 ≤ B := le_add_of_nonneg_right
    (mul_nonneg hK (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hA) zero_le_one))
  suffices ∀ k : ℕ, ∀ i : Fin n, n ≤ i.val + k → ∀ t, ‖y t i‖ ≤ E * B^k from
    this n i (by omega) t
  intro k
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi t
    have hU : E ≤ E * B^k := le_mul_of_one_le_right hE (one_le_pow₀ hB)
    have hu := hE.trans hU
    have hc (l : ℕ) : ‖forcing D y e i l‖ ≤ n * A * (E * B^k) + E :=
      forcing_bound hu hA tri hd he i l fun j hj => ih j (by omega) l
    calc
      _ ≤ K * (n * A * (E * B^k) + E) :=
        scalar (a := fun l => y l i) hs (fun l => congrFun (per l) i)
          (row rec i) hc (gap i) t
      _ ≤ K * (n * A * (E * B^k) + E * B^k) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl hU) hK
      _ ≤ E * B^k + K * (n * A * (E * B^k) + E * B^k) := le_add_of_nonneg_left hu
      _ = E * B^(k+1) := by rw [pow_succ]; unfold B; ring

end SLC.PeriodHeight
