import SLC.Paper.MarkovEmbedBits

/-!
# Compiling a rational affine runtime test into a Markov instance

The base J uses the integer-box bound. It need not be minimal. The
executable construction depends only on the input loop. The horizon is
the sole extra datum determined by the requested time bound k.
-/

namespace SLC.MarkovEmbed

open Matrix Markov AffineThreshold

variable {n m k : ℕ} (P : Loop ℚ (Fin n → ℚ) (Fin m))

/-- A rational, positive, doubly stochastic instance with n+2 pairs. -/
def toOrbit : Instance (order m (n+1)) (n+2) :=
  compileList ((factorM P • M P)ᵀ) (fun i => factorW P • W P i) (target n)
    (base m (n+1) (height P))

theorem toOrbit_valid : (toOrbit P).valid := compileList_valid _ _ _ _

theorem time_iff_hit (hk : 1 ≤ k) : P.Time k ↔ (toOrbit P).hit (horizon m k) := by
  rw [time_cleared P hk]
  have hJ : (1 : ℚ) ≤ base m (n+1) (height P) := by exact_mod_cast base_pos m (n+1) (height P)
  have h := compileList_iff _ (target n) _ _ (trows_succ P (factorM P) (factorW P)) hJ k
  rw [show trows P (factorM P) (factorW P) 0 = fun i => factorW P • W P i by
        funext i; simp [trows]] at h
  exact h

theorem Scaled.of_integer {x : ℚ} {B : ℕ} (D : ℕ) (hx : ∃ z : ℤ, (z : ℚ) = x)
    (hb : |x| ≤ (B : ℚ)) : Scaled D (D*(B+1)) x := by
  obtain ⟨z,rfl⟩ := hx
  refine ⟨(D : ℤ)*z,by push_cast; rfl,?_⟩
  have le : |z| ≤ (B : ℤ) := by exact_mod_cast hb
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _),Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (le.trans (by omega)) (Int.natCast_nonneg _)

theorem Scaled.reciprocal {D B : ℕ} (hD : 0 < D) (db : D ≤ B) :
    Scaled D B (D : ℚ)⁻¹ := by
  exact ⟨1,by rw [Int.cast_one,mul_inv_cancel₀ (Nat.cast_pos.mpr hD).ne'],
    by rw [abs_one]; omega⟩

theorem Scaled.target_entry {D B : ℕ} (db : D ≤ B) (i : Fin (n+1)) :
    Scaled D B (target n i) := by
  cases i using Fin.lastCases
  · rw [target,Fin.snoc_last]
    exact (Scaled.one db).neg
  · rw [target,Fin.snoc_castSucc]
    exact Scaled.zero _ _

/-- A coarse polynomial in the dimensions and the maximal bit width s of
the homogenized input entries. It also covers the m = 0 and n = 0 cases. -/
def entryBudget (m n s : ℕ) :=
  let t := order m (n+1)
  let u := baseBudget m (n+1) (heightBudget m n s) + heightBudget m n s
  2 + t + t + u + u

theorem toOrbit_bits (s : ℕ) (hM : ∀ i, Fits s (tableM P i))
    (hW : ∀ i, Fits s (tableW P i)) : (toOrbit P).fitsBits (entryBudget m n s) := by
  let D := base m (n+1) (height P)
  have hd : 0 < D := base_pos m (n+1) (height P)
  have db : D ≤ D*(height P + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have data := cleared P
  unfold toOrbit entryBudget
  apply compileList_bits hd db
  · intro i j
    exact Scaled.of_integer D (data.intM j i) (data.smallM j i)
  · intro i j
    exact Scaled.of_integer D (data.intW i j) (data.smallW i j)
  · exact Scaled.target_entry db
  · exact Scaled.reciprocal hd db
  · rw [pow_add]
    exact Nat.mul_le_mul (scaling_bits P s hM hW).le (height_bits P s hM hW)
  · exact (Nat.lt_two_pow_self).le

theorem horizon_bits (m : ℕ) {u : ℕ} (hu : k < 2^u) : horizon m k < 2^(u+(m+1)) := by
  have b : m+2 ≤ 2^(m+1) := Nat.lt_two_pow_self
  rw [pow_add]
  apply Nat.lt_of_succ_le
  rw [Nat.succ_eq_add_one,horizon_length]
  exact Nat.mul_le_mul hu b

theorem pair_bits (i : Fin (n+2)) :
    ((toOrbit P).a i).val < 2 ^ order m (n+1) ∧ ((toOrbit P).c i).val < 2 ^ order m (n+1) :=
  ⟨(Fin.isLt _).trans Nat.lt_two_pow_self,(Fin.isLt _).trans Nat.lt_two_pow_self⟩

end SLC.MarkovEmbed
