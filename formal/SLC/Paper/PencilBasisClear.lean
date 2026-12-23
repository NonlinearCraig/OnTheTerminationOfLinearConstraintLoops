import SLC.Paper.PencilBasisRational

/-! Integer multipliers and integer rows for Lemma 34. A single common
denominator suffices for the algebraic statement. The upper bound on
multiplier degree lets us clear a finite array of rational coefficients. -/

namespace SLC.PencilBasis

open Polynomial Matrix Module

noncomputable section

def liftQ : ℤ[X] →+* ℚ[X] := Polynomial.mapRingHom (Int.castRingHom ℚ)

theorem liftQ_injective : Function.Injective liftQ :=
  Polynomial.map_injective (Int.castRingHom ℚ) (fun _ _ h => Int.cast_injective h)

theorem liftQ_degree (p : ℤ[X]) : (liftQ p).natDegree = p.natDegree :=
  natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) (fun _ _ h => Int.cast_injective h) p

theorem clear_array {ι : Type} [Fintype ι] (q : ι → ℚ) :
    ∃ (D : ℚ) (z : ι → ℤ), D ≠ 0 ∧ ∀ i, (z i : ℚ) = D*q i := by
  classical
  let d := ∏ i, (q i).den
  have pos : 0 < d := Finset.prod_pos fun i _ => (q i).den_pos
  have dvd (i : ι) : (q i).den ∣ d := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  choose c hc using dvd
  refine ⟨d,fun i => (q i).num * c i,by exact_mod_cast pos.ne',fun i => ?_⟩
  rw [hc i,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,← Rat.mul_den_eq_num]
  ring

variable {r s n : ℕ}

theorem clear_matrix (U : Matrix (Fin r) (Fin s) ℚ[X]) (du : ∀ i j, (U i j).natDegree ≤ n) :
    ∃ (D : ℚ) (Z : Matrix (Fin r) (Fin s) ℤ[X]), D ≠ 0 ∧ Z.map liftQ = C D • U := by
  let q (t : Fin r × Fin s × Fin (n+1)) := (U t.1 t.2.1).coeff t.2.2.val
  obtain ⟨D,z,hd,hz⟩ := clear_array q
  let a (i : Fin r) (j : Fin s) (k : ℕ) :=
    if h : k < n+1 then z (i,j,⟨k,h⟩) else 0
  let Z := Matrix.of fun i j => ∑ k ∈ Finset.range (n+1), C (a i j k)*X^k
  refine ⟨D,Z,hd,?_⟩
  ext i j : 1
  change Polynomial.map (Int.castRingHom ℚ) (∑ k ∈ Finset.range (n+1), C (a i j k)*X^k) =
    C D * U i j
  rw [Polynomial.map_sum,as_sum_range_C_mul_X_pow' (U i j) (Nat.lt_succ_of_le (du i j)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have le := Finset.mem_range.mp hk
  have e : (a i j k : ℚ) = D*(U i j).coeff k := by
    rw [show a i j k = z (i,j,⟨k,le⟩) from dif_pos le]
    exact hz (i,j,⟨k,le⟩)
  rw [Polynomial.map_mul,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,← mul_assoc,← map_mul]
  exact congrArg (fun t : ℚ => C t * X^k) e

theorem scale_degree (X : Matrix (Fin r) (Fin s) ℚ[X]) (D : ℚ)
    (h : ∀ i j, (X i j).natDegree ≤ n) : ∀ i j, ((C D • X) i j).natDegree ≤ n :=
  fun i j => (natDegree_C_mul_le D (X i j)).trans (h i j)

theorem cast_degree (M : Matrix (Fin r) (Fin s) ℤ[X])
    (h : ∀ i j, (M.map liftQ i j).natDegree ≤ n) : ∀ i j, (M i j).natDegree ≤ n :=
  fun i j => (liftQ_degree (M i j)) ▸ h i j

theorem cast_pencil (A B : Matrix (Fin s) (Fin n) ℤ) :
    (pencil A B).map liftQ = pencil (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ)) := by
  ext i j : 1
  change Polynomial.map (Int.castRingHom ℚ) (C (A i j)+C (B i j)*X) =
    C (A i j : ℚ) + C (B i j : ℚ) * X
  simp

theorem cast_minor {E : Matrix (Fin r) (Fin n) ℤ[X]} {F : Matrix (Fin r) (Fin n) ℚ[X]}
    {D : ℚ} (hd : D ≠ 0) (he : E.map liftQ = C D • F) (J : Fin r → Fin n)
    (h : (F.submatrix id J).det ≠ 0) : (E.submatrix id J).det ≠ 0 := by
  intro eq
  have e := congrArg liftQ eq
  rw [RingHom.map_det,map_zero] at e
  change ((E.submatrix id J).map liftQ).det = 0 at e
  rw [← submatrix_map,he] at e
  change (C D • (F.submatrix id J)).det = 0 at e
  rw [det_smul] at e
  exact (mul_ne_zero (pow_ne_zero _ (C_ne_zero.mpr hd)) h) e

theorem integral_factorization (A B : Matrix (Fin s) (Fin n) ℤ) :
    ∃ (r : ℕ) (E : Matrix (Fin r) (Fin n) ℤ[X])
      (U : Matrix (Fin r) (Fin s) ℤ[X]) (V : Matrix (Fin s) (Fin r) ℚ[X]),
      E = U * pencil A B ∧ (pencil A B).map liftQ = V * E.map liftQ ∧
      (∀ i j, (E i j).natDegree ≤ 1) ∧
      (∀ i j, (U i j).natDegree ≤ n) ∧
      (∀ i j, (V i j).natDegree ≤ 1) ∧
      ∃ J : Fin r → Fin n, (E.submatrix id J).det ≠ 0 := by
  obtain ⟨r,F,U,V,hu,hv,df,du,dv,J,hJ⟩ :=
    rational_factorization (A.map (Int.castRingHom ℚ)) (B.map (Int.castRingHom ℚ))
  rw [← cast_pencil] at hu hv
  obtain ⟨D,Z,hd,hz⟩ := clear_matrix U du
  let E := Z * pencil A B
  have he : E.map liftQ = C D • F := by
    rw [show E = Z * pencil A B from rfl,Matrix.map_mul,hz,Matrix.smul_mul,← hu]
  refine ⟨r,E,Z,C D⁻¹ • V,rfl,?_,cast_degree E ?_,cast_degree Z ?_,
    scale_degree V D⁻¹ dv,J,cast_minor hd he J hJ⟩
  · rw [he,Matrix.smul_mul,Matrix.mul_smul,← hv,smul_smul,← map_mul,inv_mul_cancel₀ hd,
      map_one,one_smul]
  · rw [he]
    exact scale_degree F D df
  · rw [hz]
    exact scale_degree U D du

end
end SLC.PencilBasis
