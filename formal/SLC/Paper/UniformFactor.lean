import SLC.Paper.UniformHeight
import SLC.Paper.PencilBasisSmall

/-! Uniform height after division by an integer polynomial.
Use 2d+1 integer samples and drop the equations at zeros of the divisor.
A bounded solution from the linear-system lemma agrees with the true
quotient after multiplication by the divisor, hence coefficientwise. -/

namespace SLC.Uniform
open Matrix Polynomial Finset PencilBasis
noncomputable section

variable {d H : ℕ}

def sampleHeight (d H : ℕ) := (d+1)*(H+1)*(2*d+1)^d
def factorHeight (d H : ℕ) := smallBound (2*d+1) (sampleHeight d H)

private theorem power_le (i : Fin (2*d+1)) (c : Fin (d+1)) :
    i.val ^ c.val ≤ (2*d+1)^d :=
  (Nat.pow_le_pow_left i.isLt.le _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem eval_fin {p : ℤ[X]} (dp : p.natDegree ≤ d) (x : ℤ) :
    p.eval x = ∑ c : Fin (d+1), p.coeff c.val * x^c.val := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le dp),← Fin.sum_univ_eq_sum_range]

theorem eval_sample_le {f : ℤ[X]} (df : f.natDegree ≤ d) (hf : Height f H)
    (i : Fin (2*d+1)) : (f.eval (i.val : ℤ)).natAbs ≤ sampleHeight d H := by
  rw [← Int.ofNat_le,Int.natCast_natAbs,eval_fin df]
  apply (abs_sum_le_sum_abs _ _).trans
  have h (c : Fin (d+1)) (_ : c ∈ univ) :
      |f.coeff c.val * (i.val : ℤ)^c.val| ≤ ((H+1 : ℕ) : ℤ) * (((2*d+1)^d : ℕ) : ℤ) := by
    rw [abs_mul,abs_pow,abs_of_nonneg (Int.natCast_nonneg i.val)]
    apply mul_le_mul (hf.mono (Nat.le_succ _) _) _ (by positivity) (by positivity)
    exact_mod_cast power_le i c
  apply (sum_le_sum h).trans
  simp [sampleHeight,mul_assoc]

private theorem le_factor (a b : ℤ) (ha : a ≠ 0) : b.natAbs ≤ (a*b).natAbs := by
  rw [Int.natAbs_mul]
  exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr ha)

private def build (z : Fin (d+1) → ℤ) := ∑ c : Fin (d+1), C (z c)*X^c.val

private theorem build_degree (z : Fin (d+1) → ℤ) : (build z).natDegree ≤ d := by
  apply natDegree_sum_le_of_forall_le
  intro c _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

private theorem build_coeff (z : Fin (d+1) → ℤ) (c : Fin (d+1)) :
    (build z).coeff c.val = z c := by
  rw [build,finset_sum_coeff,sum_eq_single c]
  · simp
  · intro a _ ha
    rw [coeff_C_mul_X_pow,if_neg (fun e => ha (Fin.ext e.symm))]
  · simp

theorem factor_height {f g p : ℤ[X]} (hg : g ≠ 0) (eq : f = g*p)
    (df : f.natDegree ≤ d) (hf : Height f H) : Height p (factorHeight d H) := by
  by_cases hp : p = 0
  · intro k; simp [hp]
  have dp := degree_quotient hg eq df
  have dg := degree_quotient hp (eq.trans (mul_comm _ _)) df
  let x (i : Fin (2*d+1)) := (i.val : ℤ)
  let a (c : Fin (d+1)) (i : Fin (2*d+1)) := if g.eval (x i) = 0 then 0 else x i ^ c.val
  let v (i : Fin (2*d+1)) := if g.eval (x i) = 0 then 0 else p.eval (x i)
  have ha (c i) : (a c i).natAbs ≤ sampleHeight d H := by
    unfold a
    split
    · simp
    · simp only [x,Int.natAbs_pow,Int.natAbs_natCast]
      exact (power_le i c).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hv (i) : (v i).natAbs ≤ sampleHeight d H := by
    unfold v
    split
    · simp
    · rename_i hi
      apply (le_factor _ _ hi).trans
      rw [← eval_mul,← eq]
      exact eval_sample_le df hf i
  have solve (i) : ∑ c, p.coeff c.val * a c i = v i := by
    by_cases hi : g.eval (x i) = 0
    · simp [a,v,hi]
    · simpa [a,v,hi] using (eval_fin dp (x i)).symm
  obtain ⟨m,z,hm,_,hz,law⟩ := small_solution a v ha hv
    ⟨fun c => (p.coeff c.val : ℚ), fun i => by
      simpa only [Int.cast_sum,Int.cast_mul] using congrArg (fun v : ℤ => (v : ℚ)) (solve i)⟩
  have same : build z = C m * p := by
    apply mul_left_cancel₀ hg
    apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := x)
    · intro i j h
      exact Fin.ext (Int.ofNat_injective h)
    · intro i
      by_cases hi : g.eval (x i) = 0
      · simp [hi]
      · simp only [eval_mul,eval_C,build,eval_finset_sum,eval_pow,eval_X]
        exact congrArg (g.eval (x i) * ·) (by simpa [a,v,hi] using law i)
    · have u := natDegree_mul_le.trans (Nat.add_le_add dg (build_degree z))
      have w := natDegree_mul_le.trans (Nat.add_le_add dg ((natDegree_C_mul_le m _).trans dp))
      rw [Fintype.card_fin]
      omega
  intro k
  by_cases hk : k < d+1
  · let c : Fin (d+1) := ⟨k,hk⟩
    have e := build_coeff z c
    rw [same,coeff_C_mul] at e
    have b := le_factor m (p.coeff c.val) hm
    rw [e] at b
    have h := b.trans (hz c)
    rw [Fintype.card_fin] at h
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr h
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

end
end SLC.Uniform
