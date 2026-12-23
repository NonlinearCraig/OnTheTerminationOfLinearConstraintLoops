import SLC.Paper.IntegerLiftPositive
import SLC.Paper.IntegerLiftObjective

/-! Positive kernel vectors at the midpoint for the degree-one
rational factor V. The row denominators from the bit estimate
can be cleared one row at a time. -/

namespace SLC.IntegerLift
open Polynomial Finset PencilBasis

noncomputable def mid : ℚ[X] →+* ℚ := evalRingHom (1/2)

variable {s r n H L : ℕ} {V : Matrix (Fin s) (Fin r) ℚ[X]}

private theorem mid_linear {q : ℚ[X]} (h : q.natDegree ≤ 1) :
    mid q = q.coeff 0 + q.coeff 1 * (1/2) := by
  have e : q = C (q.coeff 0) + C (q.coeff 1)*X := by
    ext k
    match k with
    | 0 => simp
    | 1 => rw [coeff_add,coeff_mul_X,coeff_C,coeff_C]; simp
    | k+2 =>
      rw [coeff_add,coeff_mul_X,coeff_C,coeff_C,coeff_eq_zero_of_natDegree_lt (by omega)]
      simp
  conv_lhs => rw [e]
  simp [mid]

private theorem clear_mid (hv : RowHeight V H) (dv : ∀ i j, (V i j).natDegree ≤ 1) :
    ∃ (m : Fin s → ℕ) (M : Fin s → Fin r → ℤ), (∀ i, 0 < m i) ∧
      (∀ i, m i ≤ 2*H^2) ∧ (∀ i j, (M i j).natAbs ≤ 3*H^2) ∧
      ∀ i j, (M i j : ℚ) = (m i : ℚ) * mid (V i j) := by
  choose d nd hd z hz eq using hv
  refine ⟨fun i => 2*(d i).natAbs^2,fun i j => d i*(2*z i j 0 + z i j 1),?_,?_,?_,?_⟩
  · exact fun i => Nat.mul_pos (by decide) (Nat.pow_pos (Int.natAbs_pos.mpr (nd i)))
  · exact fun i => Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (hd i) 2)
  · intro i j
    rw [Int.natAbs_mul]
    have e : (2*z i j 0 + z i j 1).natAbs ≤ 3*H := by
      have := hz i j 0
      have := hz i j 1
      omega
    exact (Nat.mul_le_mul (hd i) e).trans (by rw [show H*(3*H) = 3*H^2 by ring])
  · intro i j
    have h : (d i : ℚ) ≠ 0 := by exact_mod_cast nd i
    have a : ((d i).natAbs : ℚ)^2 = (d i : ℚ)^2 := by
      have g : ((d i).natAbs : ℤ)^2 = (d i)^2 := by rw [Int.natCast_natAbs,sq_abs]
      simpa only [Int.cast_pow,Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) g
    rw [mid_linear (dv i j),eq,eq,Nat.cast_mul,Nat.cast_pow,a]
    push_cast
    field_simp

def midCap (s r H : ℕ) := 2*H^2 * (smallBound r (s*(3*H^2)) + 1)

theorem small_mid [Nonempty (Fin s)] (hv : RowHeight V H)
    (dv : ∀ i j, (V i j).natDegree ≤ 1) (x : Fin s → ℚ)
    (px : ∀ i, 0 < x i) (hx : ∀ j, ∑ i, x i * mid (V i j) = 0) :
    ∃ y : Fin s → ℚ, (∀ i, 1 ≤ y i) ∧ (∀ i, y i ≤ (midCap s r H : ℚ)) ∧
      ∀ j, ∑ i, y i * mid (V i j) = 0 := by
  obtain ⟨m,M,mp,mh,mM,eq⟩ := clear_mid hv dv
  have p (i) : 0 < (m i : ℚ) := by exact_mod_cast mp i
  have z (j) : ∑ i, x i / (m i : ℚ) * (M i j : ℚ) = 0 := by
    rw [← hx j]
    apply sum_congr rfl
    intro i _
    rw [eq,← mul_assoc,div_mul_cancel₀ _ (p i).ne']
  obtain ⟨w,pw,hw,ew⟩ := bounded_positive M mM _ (fun i => div_pos (px i) (p i)) z
  simp only [Fintype.card_fin] at hw
  refine ⟨fun i => w i * (m i : ℚ),?_,?_,?_⟩
  · intro i
    exact one_le_mul_of_one_le_of_one_le (pw i) (by exact_mod_cast mp i)
  · intro i
    change w i * (m i : ℚ) ≤ _
    rw [midCap,Nat.cast_mul,mul_comm (w i),Nat.cast_add,Nat.cast_one]
    exact mul_le_mul (by exact_mod_cast mh i) (hw i) (zero_le_one.trans (pw i)) (Nat.cast_nonneg _)
  · intro j
    simpa only [eq,← mul_assoc] using ew j

def sumWidth (n L W : ℕ) := L + (1+2*W) + ((n + (L+(2+2*W)) + 3)*(n+1)+1)

theorem sum_bound {W : ℕ} (hs : s ≤ 2^L) (hr : r ≤ n) :
    s * midCap s r (2^W) ≤ 2^(sumWidth n L W) := by
  have a : s*(3*(2^W)^2) ≤ (2:ℕ)^(L+(2+2*W)) := by
    rw [pow_add,pow_add 2 2,mul_comm 2 W,pow_mul]
    exact Nat.mul_le_mul hs (Nat.mul_le_mul_right _ (by decide))
  let b := (n + (L+(2+2*W)) + 3)*(n+1)
  have z : smallBound r (s*(3*(2^W)^2)) ≤ 2^b :=
    (smallBound_bits a).trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul (by omega) (by omega)))
  have h : smallBound r (s*(3*(2^W)^2))+1 ≤ 2^(b+1) := by
    have := Nat.pow_pos (n := b) (by decide : 0 < 2)
    rw [pow_succ 2 b]
    omega
  have c : 2*(2^W)^2 = (2:ℕ)^(1+2*W) := by
    rw [pow_add,pow_one,mul_comm 2 W,pow_mul]
  unfold midCap sumWidth
  rw [c,← mul_assoc,pow_add 2 (L+(1+2*W)),pow_add 2 L]
  exact Nat.mul_le_mul (Nat.mul_le_mul hs le_rfl) h

end SLC.IntegerLift
