import SLC.Paper.RegularSignsMobiusAction

/-! # Recovering the original matrix equations under the rate change -/

open Polynomial

namespace SLC.RegularSigns.Shift.Mobius
open Finset
noncomputable section

variable {η β μ : ℝ} {g : ℝ[X]} {m b : ℕ} {x : Seq}

theorem Inverse.pow (inv : Inverse η β μ m g) (h : Killed μ m x) (k : ℕ) :
    act ((den η β*g)^k) x = x := by
  induction k with
  | zero => rw [pow_zero,act_one]
  | succ k ih => rw [pow_succ',act_mul,ih,inv x h]

private theorem monomial_warp (inv : Inverse η β μ m g) (h : Killed μ m x)
    {k : ℕ} (hk : k ≤ b) (c : ℝ) :
    act (C c * X^k * (den η β)^(b-k)) (act (g^b) x) =
      c • act ((X*g)^k) x := by
  have id : C c * X^k * (den η β)^(b-k) * g^b =
      C c * (X*g)^k * (den η β * g)^(b-k) := by
    rw [mul_pow,mul_pow]
    conv => lhs; rhs; rw [← Nat.add_sub_of_le hk,pow_add]
    ring
  rw [← act_mul,id,act_mul,inv.pow h,act_mul,act_const]

theorem recover_operator (inv : Inverse η β μ m g) (h : Killed μ m x)
    (p : ℝ[X]) (deg : p.natDegree ≤ b) :
    act p (psi g x) = psi g (act (g^b) (act (warp η β b p) x)) := by
  conv => lhs; rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le deg)]
  rw [commute (g^b),warp,act_sum,act_sum,map_sum]
  apply sum_congr rfl
  intro k hk
  rw [act_mul (C _),act_const,psi_shift]
  rw [← show den η β = C η + C β * X from rfl,monomial_warp inv h (Nat.le_of_lt_succ (mem_range.mp hk)),map_smul]

theorem recover_kernel {I J : Type} [Fintype J] {Q : I → J → ℝ[X]} {u : J → Seq}
    (deg : ∀ i j, (Q i j).natDegree ≤ b) (inv : Inverse η β μ m g)
    (h : ∀ j, Killed μ m (u j))
    (eq : Kernel (fun i j => warp η β b (Q i j)) u) :
    Kernel Q (fun j => psi g (u j)) := by
  intro i
  calc
    _ = ∑ j, psi g (act (g^b) (act (warp η β b (Q i j)) (u j))) :=
      sum_congr rfl fun j _ => recover_operator inv (h j) _ (deg i j)
    _ = psi g (act (g^b) (rows (fun i j => warp η β b (Q i j)) u i)) := by
      simp only [rows,map_sum]
    _ = 0 := by rw [eq i,map_zero,map_zero]

end
end SLC.RegularSigns.Shift.Mobius
