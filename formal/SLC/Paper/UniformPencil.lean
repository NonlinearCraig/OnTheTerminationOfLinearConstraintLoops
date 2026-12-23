import SLC.Paper.UniformBits
import SLC.Paper.Saturated

/-! The first assertion of Lemma 25 starting at the integral input
pencil, with row selection and the positive orientation from Lemma 22. -/

namespace SLC.Uniform
open Matrix Polynomial Saturated
open PencilBasis (liftQ)
noncomputable section

variable {n r s b : ℕ}

theorem normalizedBits_affine (r b ℓ : ℕ) :
    normalizedBits r b ℓ = normalizedBits r 0 0 +
      ((2*r+2)*b + r*ℓ)*(4*r+2) := by
  unfold normalizedBits factorBits sampleBits rawBits detBits gramBits
  ring

theorem selected_bits {L : Matrix (Fin n) (Fin s) ℤ[X]}
    {D : Matrix (Fin r) (Fin s) ℚ[X]} {g h : ℚ[X]} {K : Matrix (Fin s) (Fin s) ℚ[X]}
    (dl : Degrees L 1) (hl : Heights L (2^b)) (lt : r < s)
    (sel : Selected (L.map liftQ) D) (q : Reduction D g K h) :
    ∃ c A a, Normalization K h c A a (2*r) (2^normalizedBits r b (s.log2+1)) := by
  choose f hf using sel.rows
  let D₀ := L.submatrix f id
  have eq : D = D₀.map liftQ := Matrix.ext fun i j => congrFun (hf i) j
  have hs : s ≤ 2^(s.log2+1) :=
    ((Nat.log2_lt (Nat.zero_le r |>.trans_lt lt).ne').mp (Nat.lt_succ_self _)).le
  rw [eq] at q
  exact uniform_bits (fun i j => dl (f i) j) (fun i j => hl (f i) j) hs q

def intPencil (A B : Fin s → Fin n → ℤ) : Matrix (Fin n) (Fin s) ℤ[X] :=
  Matrix.of fun i j => C (A j i) + C (B j i - A j i)*X

def ratRows (A : Fin s → Fin n → ℤ) := fun j i => (A j i : ℚ)

theorem lift_intPencil (A B : Fin s → Fin n → ℤ) :
    (intPencil A B).map liftQ = pencil (ratRows A) (ratRows B) := by
  ext i j : 1
  simp only [intPencil,pencil,ratRows,Matrix.map_apply,Matrix.of_apply,map_add,map_mul,
    lift_C,map_sub]
  rw [show liftQ X = X from Polynomial.map_X _]
  ring

theorem intPencil_degrees (A B : Fin s → Fin n → ℤ) : Degrees (intPencil A B) 1 := by
  intro i j
  apply (natDegree_add_le _ _).trans
  exact max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp))

theorem intPencil_heights {A B : Fin s → Fin n → ℤ}
    (ha : ∀ j i, |A j i| ≤ (2 : ℤ)^b) (hb : ∀ j i, |B j i| ≤ (2 : ℤ)^b) :
    Heights (intPencil A B) (2^(b+1)) := by
  intro i j k
  rw [intPencil,Matrix.of_apply,coeff_add,Nat.cast_pow,Nat.cast_ofNat,pow_succ,mul_two]
  cases k with
  | zero =>
    rw [coeff_mul_X_zero,add_zero,coeff_C_zero]
    exact (ha j i).trans (le_add_of_nonneg_right (by positivity))
  | succ k =>
    rw [coeff_mul_X,coeff_C,coeff_C,if_neg (Nat.succ_ne_zero _),zero_add]
    split
    · exact (abs_sub _ _).trans (add_le_add (hb j i) (ha j i))
    · simp

def SizedProjector (L : Matrix (Fin n) (Fin s) ℚ[X]) (b : ℕ) : Prop :=
  let r := genericRank L
  r ≤ n ∧ ∃ D : Matrix (Fin r) (Fin s) ℚ[X], ∃ g K h c U a,
    Selected L D ∧ Reduction D g K h ∧ Acts L K h ∧
    (∀ t, Fiber L r K h (Rat.castHom ℝ) t) ∧
    Normalization K h c U a (2*r) (2^normalizedBits r b (s.log2+1))

theorem uniform_input {L : Matrix (Fin n) (Fin s) ℤ[X]} (dl : Degrees L 1)
    (hl : Heights L (2^b)) (lt : genericRank (L.map liftQ) < s) :
    SizedProjector (L.map liftQ) b := by
  obtain ⟨D,g,K,h,sel,q,p,fib⟩ := lemma22_generic (L.map liftQ) lt (Rat.castHom ℝ)
  obtain ⟨c,U,a,norm⟩ := selected_bits dl hl lt sel q
  exact ⟨rank_le_height _,D,g,K,h,c,U,a,sel,q,p,fib,norm⟩

theorem uniform_pencil {A B : Fin s → Fin n → ℤ}
    (ha : ∀ j i, |A j i| ≤ (2 : ℤ)^b) (hb : ∀ j i, |B j i| ≤ (2 : ℤ)^b)
    (lt : genericRank (pencil (ratRows A) (ratRows B)) < s) :
    SizedProjector (pencil (ratRows A) (ratRows B)) (b+1) := by
  rw [← lift_intPencil] at lt ⊢
  exact uniform_input (intPencil_degrees A B) (intPencil_heights ha hb) lt

end
end SLC.Uniform
