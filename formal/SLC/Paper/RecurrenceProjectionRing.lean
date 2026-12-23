import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Lemma 66, the projection identities over a commutative ring

Write P = L W and W Y = I. In the notation of the manuscript,
L = Eᵀ, W = Vᵀ and Y = Uᵀ. The same projection works for every
row and column selection, and the identities include rank zero.
-/

namespace SLC.RecurrenceProjection

open Matrix

variable {D : Type} [CommRing D] {m n r : ℕ}

def select (D : Type) [CommRing D] (J : Fin r → Fin m) :
    Matrix (Fin r) (Fin m) D := (1 : Matrix (Fin m) (Fin m) D).submatrix J id

theorem select_mul (J : Fin r → Fin m) (P : Matrix (Fin m) (Fin n) D) :
    select D J * P = P.submatrix J id := by
  have h := submatrix_mul (1 : Matrix (Fin m) (Fin m) D) P J id id Function.bijective_id
  rw [Matrix.one_mul,submatrix_id_id] at h
  exact h.symm

variable (L : Matrix (Fin m) (Fin r) D) (W : Matrix (Fin r) (Fin n) D)
  (Y : Matrix (Fin n) (Fin r) D)

def projection : Matrix (Fin n) (Fin n) D := Y * W

def multiplier (J : Fin r → Fin m) (I : Fin r → Fin n) : Matrix (Fin n) (Fin m) D :=
  (W.submatrix id I).det • (Y * (L.submatrix J id).adjugate * select D J)

theorem minor_product (J : Fin r → Fin m) (I : Fin r → Fin n) :
    ((L*W).submatrix J I).det = (L.submatrix J id).det * (W.submatrix id I).det := by
  rw [submatrix_mul L W J id I Function.bijective_id,det_mul]

theorem factor (J : Fin r → Fin m) (I : Fin r → Fin n) :
    ((L*W).submatrix J I).det • projection W Y = multiplier L W Y J I * (L*W) := by
  rw [minor_product,projection,multiplier,Matrix.smul_mul,Matrix.mul_assoc,select_mul,
    submatrix_mul L W J id id Function.bijective_id,submatrix_id_id,
    ← Matrix.mul_assoc (Y * _) _ W,Matrix.mul_assoc Y,adjugate_mul,Matrix.mul_smul,
    Matrix.mul_one,Matrix.smul_mul,smul_smul,mul_comm]

theorem idempotent (inverse : W * Y = 1) : (projection W Y)^2 = projection W Y := by
  rw [projection,pow_two,Matrix.mul_assoc,← Matrix.mul_assoc W Y W,inverse,Matrix.one_mul]

theorem preserves (inverse : W * Y = 1) :
    (L*W) * projection W Y = L*W := by
  rw [projection,Matrix.mul_assoc,← Matrix.mul_assoc W Y W,inverse,Matrix.one_mul]

/-- Projection conditions, with a separate multiplier for each maximal minor. -/
structure Projects (P : Matrix (Fin m) (Fin n) D) (R : Matrix (Fin n) (Fin n) D)
    (Z : Matrix (Fin n) (Fin m) D) (δ : D) : Prop where
  preserves : P * R = P
  factor : δ • R = Z * P
  idempotent : R^2 = R

theorem projects {P : Matrix (Fin m) (Fin n) D} (decomp : P = L * W) (inverse : W * Y = 1)
    (J : Fin r → Fin m) (I : Fin r → Fin n) :
    Projects P (projection W Y) (multiplier L W Y J I) (P.submatrix J I).det := by
  subst P
  exact ⟨preserves L W Y inverse,factor L W Y J I,idempotent W Y inverse⟩

theorem empty (L : Matrix (Fin m) (Fin 0) D) (W : Matrix (Fin 0) (Fin n) D)
    (Y : Matrix (Fin n) (Fin 0) D) (J : Fin 0 → Fin m) (I : Fin 0 → Fin n) :
    projection W Y = 0 ∧ multiplier L W Y J I = 0 ∧ ((L*W).submatrix J I).det = 1 := by
  have z : Y * (L.submatrix J id).adjugate = 0 := by
    ext i j
    exact Fin.elim0 j
  refine ⟨?_,?_,Matrix.det_isEmpty⟩
  · ext i j
    simp [projection,Matrix.mul_apply]
  · rw [multiplier,z,Matrix.zero_mul,smul_zero]

variable {P : Matrix (Fin m) (Fin n) D} {R : Matrix (Fin n) (Fin n) D}
  {Z : Matrix (Fin n) (Fin m) D} {δ : D}

theorem Projects.free (h : Projects P R Z δ) :
    P * (1-R) = 0 ∧ R * (1-R) = 0 ∧ (1-R)*R = 0 ∧ (1-R)^2 = 1-R := by
  have eq := h.idempotent
  rw [pow_two] at eq
  simp [pow_two,Matrix.mul_sub,Matrix.sub_mul,h.preserves,eq]

/-- The operator identities hold before substitution into any recurrence. -/
theorem Projects.kernel (h : Projects P R Z δ) {l : ℕ} (X : Matrix (Fin n) (Fin l) D)
    (hX : P * X = 0) :
    P * (R*X) = 0 ∧ R * (R*X) = R*X ∧ δ • (R*X) = 0 := by
  have eq := h.idempotent
  rw [pow_two] at eq
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,h.preserves,eq,hX,← Matrix.smul_mul,h.factor,
    Matrix.mul_assoc,hX,Matrix.mul_zero]
  exact ⟨rfl,rfl,rfl⟩

end SLC.RecurrenceProjection
