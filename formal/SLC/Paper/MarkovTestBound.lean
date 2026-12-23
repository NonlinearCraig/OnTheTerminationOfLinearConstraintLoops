import SLC.Paper.MarkovTestBox

/-!
# A common exponential bound for the transposed guard orbit

The integer-box argument permits a different base from the manuscript.
Its definition involves only dimensions and an entry bound for the two
cleared arrays. Neither the number of steps nor an unrolled list enters it.
-/

namespace SLC.Markov
open Matrix AffineThreshold

variable {n m k : ℕ} (P : Loop ℚ (Fin n → ℚ) (Fin m)) (a d : ℚ) (B : ℕ)

structure IntegralData : Prop where
  ha : 0 < a
  hd : 0 < d
  intM : ∀ i j, ∃ z : ℤ, (z : ℚ) = (a • M P) i j
  intW : ∀ i j, ∃ z : ℤ, (z : ℚ) = d * W P i j
  smallM : ∀ i j, |(a • M P) i j| ≤ B
  smallW : ∀ i j, |d * W P i j| ≤ B

def base (m r B : ℕ) : ℕ := (5 * (2 * (m+1) * (r*B + 1)^2)) ^ (r+1)

theorem base_pos (m r B : ℕ) : 1 ≤ base m r B := by
  unfold base
  exact Nat.one_le_of_lt (by positivity)

theorem size (m r : ℕ) (hk : 1 ≤ k) :
    let D := (k+1)*m
    let R := (r*B + 1)^(k+1)
    D * (2 * (D*R + 1) + 1)^r ≤ base m r B ^ k := by
  intro D R
  let U := 2 * (m+1) * (r*B + 1)^2
  have two (j : ℕ) : j + 1 ≤ 2 ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ]; omega
  have increase (x : ℕ) (hx : 1 ≤ x) : x ≤ x ^ k :=
    (pow_one x).symm.le.trans (pow_le_pow_right₀ hx hk)
  have d : D ≤ (2 * (m+1)) ^ k := by
    rw [mul_pow]
    exact Nat.mul_le_mul (two k) ((Nat.le_succ _).trans (increase _ (Nat.succ_pos _)))
  have dr : D * R ≤ U ^ k := by
    unfold U
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul d (pow_le_pow_right₀ (Nat.succ_pos _) (by omega))
  have h : 2 * (D*R + 1) + 1 ≤ (5 * U) ^ k := by
    have pos : 0 < U ^ k := by unfold U; positivity
    rw [mul_pow]
    exact (show 2 * (D*R + 1) + 1 ≤ 5 * U ^ k by omega).trans
      (Nat.mul_le_mul_right _ (increase 5 (by decide)))
  have le : D ≤ (5 * U) ^ k := by
    have one : 1 ≤ R := by unfold R; exact Nat.one_le_of_lt (by positivity)
    exact (Nat.le_mul_of_pos_right D one).trans (by omega)
  change _ ≤ ((5 * U) ^ (r+1)) ^ k
  rw [← pow_mul, Nat.mul_comm (r+1), pow_mul, pow_succ']
  exact Nat.mul_le_mul le (Nat.pow_le_pow_left h _)

theorem trows_integer (h : IntegralData P a d B) (j : ℕ) (i : Fin m) :
    ∀ l, ∃ z : ℤ, (z : ℚ) = trows P a d j i l := by
  induction j with
  | zero =>
    intro l
    simp only [trows, pow_zero, one_mulVec, Pi.smul_apply, smul_eq_mul]
    exact h.intW i l
  | succ j ih =>
    choose u hu using h.intM
    choose y hy using ih
    intro l
    refine ⟨∑ s, u s l * y s, ?_⟩
    simp only [Int.cast_sum, Int.cast_mul, hu, hy, trows_succ, mulVec, dotProduct, transpose_apply]

theorem trows_bound (h : IntegralData P a d B) (j : ℕ) (i : Fin m) :
    ∀ l, |trows P a d j i l| ≤ ((((n+1)*B+1)^(j+1) : ℕ) : ℚ) := by
  induction j with
  | zero =>
    intro l
    simp only [trows, pow_zero, one_mulVec, Pi.smul_apply, smul_eq_mul, zero_add, pow_one]
    exact (h.smallW i l).trans (Nat.cast_le.mpr
      ((Nat.le_mul_of_pos_left _ (Nat.succ_pos n)).trans (Nat.le_succ _)))
  | succ j ih =>
    intro l
    rw [trows_succ, mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let R := ((n+1)*B+1)^(j+1)
    calc
      _ ≤ ∑ _s : Fin (n+1), (B : ℚ) * R := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [abs_mul, transpose_apply]
        exact mul_le_mul (h.smallM s l) (ih s) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (((n+1)*B*R : ℕ) : ℚ) := by simp [mul_assoc]
      _ ≤ _ := by rw [pow_succ']; exact Nat.cast_le.mpr (Nat.mul_le_mul_right R (Nat.le_succ _))

theorem time_bounded (h : IntegralData P a d B) (hk : 1 ≤ k) :
    P.Time k ↔ BoundedWeights (trows P a d) (target n) (base m (n+1) B : ℚ) k := by
  rw [time_weights P a d h.ha h.hd]
  constructor
  · intro rep
    let V (i : GuardIndex k m) := trows P a d i.1.val i.2
    let R := ((n+1)*B+1)^(k+1)
    have small (i : GuardIndex k m) (l) : |V i l| ≤ (R : ℚ) :=
      (trows_bound P a d B h i.1.val i.2 l).trans (Nat.cast_le.mpr
        (pow_le_pow_right₀ (Nat.succ_pos _) (Nat.succ_le_succ (Nat.le_of_lt_succ i.1.isLt))))
    have unit (j) : |(target (K := ℚ) n) j| ≤ 1 := by
      cases j using Fin.lastCases <;> simp [target]
    obtain ⟨w, nn, eq, le⟩ := Box.bounded V (target n)
      (fun i => trows_integer P a d B h i.1.val i.2) small unit rep
    refine ⟨w, nn, le.trans ?_, eq⟩
    rw [← Nat.cast_pow]
    apply Nat.cast_le.mpr
    simp only [GuardIndex, Fintype.card_prod, Fintype.card_fin]
    exact size B m (n+1) hk
  · rintro ⟨w, nn, _, eq⟩
    exact ⟨w, nn, eq⟩

end SLC.Markov
