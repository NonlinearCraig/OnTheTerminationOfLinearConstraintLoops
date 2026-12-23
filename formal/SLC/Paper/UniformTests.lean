import SLC.Paper.UniformRational

/-! A single polynomial bound for the determinants, basic coordinates,
objectives, unused equations, coordinate signs, pairwise comparisons
and formal derivative numerators associated with LP bases. -/

namespace SLC.Uniform
open Matrix Polynomial
noncomputable section

variable {r s d e b w : ℕ} {p q l m : ℤ[X]}

def productBits (d b w : ℕ) := d+1+b+w
def testBits (d b : ℕ) :=
  productBits (d+d) (productBits d (b+d) b + 1) (productBits d b b)

theorem Size.grow (hp : Size p d (2^b)) (hd : d ≤ e) (hb : b ≤ w) :
    Size p e (2^w) := hp.mono hd (Nat.pow_le_pow_right (by decide) hb)

theorem Size.product (hp : Size p d (2^b)) (hq : Size q e (2^w)) :
    Size (p*q) (d+e) (2^productBits d b w) := by
  apply (hp.mul hq).mono le_rfl
  rw [productBits,pow_add,pow_add _ (d+1)]
  exact Nat.mul_le_mul (Nat.mul_le_mul Nat.lt_two_pow_self.le le_rfl) le_rfl

theorem Size.difference (hp : Size p d (2^b)) (hq : Size q d (2^b)) :
    Size (p-q) d (2^(b+1)) := by
  apply (hp.sub hq).mono le_rfl
  rw [pow_succ,mul_two]

theorem Size.derivative_bits (hp : Size p d (2^b)) :
    Size p.derivative d (2^(b+d)) := by
  apply hp.derivative.mono le_rfl
  rw [pow_add]
  exact Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le

theorem Size.as_test (hp : Size p d (2^b)) : Size p (4*d) (2^testBits d b) := by
  apply hp.grow (by omega)
  unfold testBits productBits
  omega

theorem size_sign (hp : Size p d (2^b)) (hq : Size q d (2^b)) :
    Size (signPoly p q) (4*d) (2^testBits d b) := by
  apply (hp.product hq).grow (by omega)
  unfold testBits productBits
  omega

theorem size_compare (hp : Size p d (2^b)) (hq : Size q d (2^b))
    (hl : Size l d (2^b)) (hm : Size m d (2^b)) :
    Size (signPoly (comparePoly p q l m) (q*m)) (4*d) (2^testBits d b) := by
  apply (((hp.product hm).difference (hl.product hq)).product (hq.product hm)).grow (by omega)
  unfold testBits productBits
  omega

theorem size_critical (hp : Size p d (2^b)) (hq : Size q d (2^b)) :
    Size (critical p q) (4*d) (2^testBits d b) := by
  apply ((hp.derivative_bits.product hq).difference
    (hq.derivative_bits.product hp)).grow (by omega)
  unfold testBits productBits
  omega

variable {A : Matrix (Fin r) (Fin r) ℤ[X]} {v : Fin r → ℤ[X]}

theorem size_det_bits (ha : ∀ i j, Size (A i j) d (2^b)) :
    Size A.det (d+r*d) (2^rowBits r d b) := by
  apply (size_det ha).mono (Nat.le_add_left _ _)
  apply (det_bits r d le_rfl).trans
  apply Nat.pow_le_pow_right (by decide)
  unfold rowBits
  omega

theorem size_coord_bits (ha : ∀ i j, Size (A i j) d (2^b))
    (hv : ∀ i, Size (v i) d (2^b)) (j : Fin r) :
    Size (A.cramer v j) (d+r*d) (2^rowBits r d b) := by
  apply (size_cramer ha hv j).mono (Nat.le_add_left _ _)
  apply (det_bits r d le_rfl).trans
  apply Nat.pow_le_pow_right (by decide)
  unfold rowBits
  omega

theorem size_row_bits (ha : ∀ i j, Size (A i j) d (2^b)) (hv : ∀ i, Size (v i) d (2^b))
    {u : Fin r → ℤ[X]} {z : ℤ[X]} (hu : ∀ i, Size (u i) d (2^b)) (hz : Size z d (2^b)) :
    Size (residual A v u z) (d+r*d) (2^rowBits r d b) :=
  (size_residual ha hv hu hz).mono le_rfl (row_bits r d le_rfl)

end
end SLC.Uniform
