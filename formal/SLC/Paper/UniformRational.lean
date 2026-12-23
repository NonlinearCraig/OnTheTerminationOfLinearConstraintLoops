import SLC.Paper.UniformBasis

/-! Rational functions for basic coordinates, objective and test rows.
The solution statement is an equivalence and includes existence and
uniqueness for each nonsingular evaluation. -/

namespace SLC.Uniform
open Matrix Polynomial
noncomputable section

variable {r : ℕ} {F : Type} [Field F]
  (A : Matrix (Fin r) (Fin r) ℤ[X]) (b u : Fin r → ℤ[X]) (z : ℤ[X])
  (f : ℤ[X] →+* F)

theorem map_cramer :
    (A.map f).cramer (f ∘ b) = f ∘ A.cramer b := by
  have adj : A.adjugate.map f = (A.map f).adjugate := RingHom.map_adjugate f _
  rw [Matrix.cramer_eq_adjugate_mulVec, ← adj, Matrix.cramer_eq_adjugate_mulVec]
  exact funext fun i => (f.map_mulVec A.adjugate b i).symm

theorem basic_iff (ne : f A.det ≠ 0) (x : Fin r → F) :
    A.map f *ᵥ x = f ∘ b ↔ x = fun i => f (A.cramer b i) / f A.det := by
  have det : (A.map f).det = f A.det := (RingHom.map_det f A).symm
  have eq : (fun i => f (A.cramer b i) / f A.det) = (f A.det)⁻¹ • (A.map f).cramer (f ∘ b) := by
    rw [map_cramer]
    exact funext fun i => div_eq_inv_mul _ _
  rw [eq]
  constructor
  · intro h
    rw [← h,Matrix.cramer_eq_adjugate_mulVec,mulVec_mulVec,Matrix.adjugate_mul,
      smul_mulVec,one_mulVec,det,inv_smul_smul₀ ne]
  · rintro rfl
    rw [mulVec_smul,Matrix.mulVec_cramer,det,inv_smul_smul₀ ne]

theorem eval_residual (ne : f A.det ≠ 0) (x : Fin r → F) (sol : A.map f *ᵥ x = f ∘ b) :
    (f ∘ u) ⬝ᵥ x - f z = f (residual A b u z) / f A.det := by
  have eq : x = (f A.det)⁻¹ • (f ∘ A.cramer b) := by
    rw [(basic_iff A b f ne x).mp sol]
    exact funext fun i => div_eq_inv_mul _ _
  rw [eq,dotProduct_smul,smul_eq_mul,residual,map_sub,map_mul,f.map_dotProduct,
    sub_div,mul_div_cancel_right₀ _ ne,div_eq_inv_mul]

theorem eval_objective (ne : f A.det ≠ 0) (x : Fin r → F) (sol : A.map f *ᵥ x = f ∘ b) :
    (f ∘ u) ⬝ᵥ x = f (residual A b u 0) / f A.det := by
  simpa only [map_zero,sub_zero] using eval_residual A b u 0 f ne x sol

theorem test_equation (ne : f A.det ≠ 0) (x : Fin r → F) (sol : A.map f *ᵥ x = f ∘ b) :
    (f ∘ u) ⬝ᵥ x = f z ↔ f (residual A b u z) = 0 := by
  rw [← sub_eq_zero,eval_residual A b u z f ne x sol,div_eq_zero_iff]
  simp [ne]

def comparePoly (p q l m : ℤ[X]) := p*m - l*q
def signPoly (p q : ℤ[X]) := p*q
def critical (p q : ℤ[X]) := comparePoly p.derivative p q.derivative q

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem nonnegative_iff (p q : ℤ[X]) (nq : f q ≠ 0) :
    0 ≤ f p / f q ↔ 0 ≤ f (signPoly p q) := by
  rw [signPoly,map_mul,← mul_le_mul_iff_left₀ (sq_pos_of_ne_zero nq),zero_mul,sq,
    ← mul_assoc,div_mul_cancel₀ _ nq]

theorem compare_iff (p q l m : ℤ[X]) (nq : f q ≠ 0) (nm : f m ≠ 0) :
    f l / f m ≤ f p / f q ↔
      0 ≤ f (signPoly (comparePoly p q l m) (q*m)) := by
  have ne : f (q*m) ≠ 0 := by rw [map_mul]; exact mul_ne_zero nq nm
  rw [← nonnegative_iff _ _ _ ne,comparePoly,map_sub,map_mul,map_mul,map_mul,
    mul_comm (f l) (f q),← div_sub_div _ _ nq nm,sub_nonneg]

theorem test_coordinate (ne : f A.det ≠ 0) (x : Fin r → F)
    (sol : A.map f *ᵥ x = f ∘ b) (i : Fin r) :
    0 ≤ x i ↔ 0 ≤ f (signPoly (A.cramer b i) A.det) := by
  rw [(basic_iff _ _ _ ne x).mp sol]
  exact nonnegative_iff _ _ _ ne

end
end SLC.Uniform
