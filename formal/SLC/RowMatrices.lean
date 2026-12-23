import SLC.Upper

/-! Extract ordinary matrices from the additive maps used in the proofs.
The equality of relations preserves starts, finite paths and cycles. -/

namespace SLC.Rows

variable {d r : ℕ} (P : Rows d r)

def unitVec (i : Fin d) : Vec d := fun j => if i = j then 1 else 0

def A (i : Fin r) (j : Fin d) := P.lhs i (unitVec j, 0)
def B (i : Fin r) (j : Fin d) := P.lhs i (0, unitVec j)

private theorem expand (x : Vec d) : ∑ j, x j • unitVec j = x := by
  funext i
  simp [Finset.sum_apply, unitVec, mul_ite]

theorem lhs_eq (i : Fin r) (x y : Vec d) :
    P.lhs i (x,y) = (∑ j, P.A i j * x j) + ∑ j, P.B i j * y j := by
  have split : (x,y) = (∑ j, x j • (unitVec j, (0 : Vec d))) +
      ∑ j, y j • ((0 : Vec d), unitVec j) := by
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero, expand]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add, expand]
  rw [split, map_add, map_sum, map_sum]
  simp only [map_zsmul]
  simp only [zsmul_eq_mul, Int.cast_id, A, B, mul_comm]

def toInput : Coding.Input := Coding.encode P.A P.B P.rhs

theorem decode_step : (Coding.system P.toInput).Step = P.Step := by
  funext x y
  apply propext
  change (Coding.system (Coding.encode P.A P.B P.rhs)).Step x y ↔ P.Step x y
  rw [Coding.encode_iff]
  simp only [Step, lhs_eq]

theorem decode_nt : Coding.NT P.toInput ↔ Nontermination P.Step := by
  unfold Coding.NT
  rw [decode_step]

end SLC.Rows

namespace SLC

variable {d r : ℕ} (A B : Matrix (Fin r) (Fin d) ℚ) (h : Fin r → ℚ)

/-- The rational data of Lemma 7 and the integer code used for the
hierarchy classification specify exactly the same relation. -/
theorem rational_code :
    (Coding.system (clearRows A B h).toInput).Step = rationalStep A B h :=
  (clearRows A B h).decode_step.trans (clearRows_correct A B h)

theorem rational_nontermination :
    Coding.NT (clearRows A B h).toInput ↔ Nontermination (rationalStep A B h) := by
  unfold Coding.NT
  rw [rational_code]

end SLC
