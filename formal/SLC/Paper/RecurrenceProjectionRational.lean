import SLC.Paper.RecurrenceProjectionBits
import SLC.Paper.MarkovTestBits

/-!
# Lemma 66 with polynomial bit widths for rational input

Clear both coefficient arrays by the same positive integer D. Undo the
scaling of the determinant by multiplying Z by D / D^r. This also
covers rank zero and does not require the selected minor to be nonzero.
-/

namespace SLC.RecurrenceProjection

open Matrix Polynomial IntegerLift PencilBasis Markov

noncomputable section

variable {m n r a b d s t D : ℕ}

private theorem scaled_order (P : Matrix (Fin m) (Fin n) ℚ[X]) (nz : (D:ℚ) ≠ 0) :
    order (C (D:ℚ) • P) = order P := by
  have le (x : ℚ[X]) (M : Matrix (Fin m) (Fin n) ℚ[X]) : order (x • M) ≤ order M := by
    have e : x • M = (x • (1:Matrix (Fin m) (Fin m) ℚ[X])) * M := by
      rw [Matrix.smul_mul,Matrix.one_mul]
    rw [order,e,Matrix.map_mul]
    exact Matrix.rank_mul_le_right _ _
  have h := le (C ((D:ℚ)⁻¹)) (C (D:ℚ) • P)
  rw [smul_smul,← map_mul,inv_mul_cancel₀ nz,map_one,one_smul] at h
  exact le_antisymm (le _ _) h

private theorem scaled_projects (P : Matrix (Fin m) (Fin n) ℚ[X]) (nz : (D:ℚ) ≠ 0)
    {R : Matrix (Fin n) (Fin n) ℚ[X]} {Z : Matrix (Fin n) (Fin m) ℚ[X]}
    {J : Fin r → Fin m} {I : Fin r → Fin n}
    (h : Projects (C (D:ℚ) • P) R Z ((C (D:ℚ) • P).submatrix J I).det) :
    Projects P R (C ((D:ℚ) / (D:ℚ)^r) • Z) (P.submatrix J I).det := by
  refine ⟨?_,?_,h.idempotent⟩
  · have e := h.preserves
    rw [Matrix.smul_mul] at e
    have eq := congrArg (fun M => C ((D:ℚ)⁻¹) • M) e
    simpa only [smul_smul,← map_mul,inv_mul_cancel₀ nz,map_one,one_smul] using eq
  · have sub : (C (D:ℚ) • P).submatrix J I = C (D:ℚ) • P.submatrix J I := rfl
    have f := h.factor
    rw [sub,Matrix.det_smul,Fintype.card_fin,Matrix.mul_smul,← map_pow] at f
    have eq := congrArg (fun M => C (((D:ℚ)^r)⁻¹) • M) f
    simp only [smul_smul] at eq
    rw [← mul_assoc,← map_mul,inv_mul_cancel₀ (pow_ne_zero _ nz),map_one,one_mul,← map_mul] at eq
    rw [Matrix.smul_mul,div_eq_mul_inv,mul_comm (D:ℚ)]
    exact eq

private theorem encoded_scale {M : Matrix (Fin m) (Fin n) ℚ[X]} (h : Encoded M d a b)
    {u v : ℕ} (nz : 0 < v) (hu : u ≤ 2^s) (hv : v ≤ 2^t) :
    Encoded (C ((u:ℚ) / (v:ℚ)) • M) d (a+t) (s+b) := by
  obtain ⟨k,N,hk,hb,eq,hN⟩ := h
  refine ⟨k*v,C (u:ℤ) • N,mul_ne_zero hk (Nat.cast_pos.mpr nz).ne',?_,?_,?_⟩
  · rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg v),pow_add]
    exact mul_le_mul hb (by exact_mod_cast hv) (Int.natCast_nonneg v) (by positivity)
  · have e : liftQ (C (u:ℤ)) = C (u:ℚ) := by simp [liftQ]
    rw [rational_scale,e,eq,smul_smul,smul_smul,← map_mul,← map_mul,Int.cast_mul,Int.cast_natCast]
    have nz' : (v:ℚ) ≠ 0 := (Nat.cast_pos.mpr nz).ne'
    congr 2
    field_simp
  · intro i j
    rw [Matrix.smul_apply,smul_eq_mul]
    refine ⟨natDegree_C_mul_le _ _ |>.trans (hN i j).1,fun k => ?_⟩
    rw [coeff_C_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg u),pow_add]
    exact mul_le_mul (by exact_mod_cast hu) ((hN i j).2 k) (abs_nonneg _) (by positivity)

def inputBits (m n s : ℕ) := s * (2*(m*n)+1) + n

private theorem clear_coefficients (A B : Matrix (Fin m) (Fin n) ℚ)
    (ha : ∀ i j, Fits s (A i j)) (hb : ∀ i j, Fits s (B i j)) :
    ∃ (D : ℕ) (A' B' : Matrix (Fin m) (Fin n) ℤ), 0 < D ∧ D ≤ 2^inputBits m n s ∧
      Bounded A' B' (2^inputBits m n s) ∧
      rational (PencilBasis.pencil A' B') = C (D:ℚ) • PencilBasis.pencil A B := by
  let z : Bool × Fin m × Fin n → ℚ := fun i => if i.1 then A i.2.1 i.2.2 else B i.2.1 i.2.2
  have h (i) : Fits s (z i) := by
    rcases i with ⟨b,i,j⟩
    cases b
    · exact hb i j
    · exact ha i j
  have bound : productDen z * heightOf z ≤ 2^inputBits m n s := by
    have e := table_bound z s h
    simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at e
    exact e.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))
  have den : productDen z ≤ 2^inputBits m n s := by
    calc
      _ ≤ ∏ _i : Bool × Fin m × Fin n, (2^s : ℕ) :=
        Finset.prod_le_prod' (fun i _ => (h i).2.le)
      _ = 2^(s * (2*(m*n))) := by simp [pow_mul]
      _ ≤ _ := by apply Nat.pow_le_pow_right (by decide); unfold inputBits; rw [Nat.mul_add]; omega
  choose Z hz using productDen_cast z
  have zi i : (Z i).natAbs ≤ 2^inputBits m n s := by
    have he : |(Z i:ℚ)| ≤ ((productDen z * heightOf z : ℕ):ℚ) := by
      rw [hz]
      exact productDen_abs z i
    have hi : |Z i| ≤ ((productDen z * heightOf z : ℕ):ℤ) := by exact_mod_cast he
    rw [← Int.natCast_natAbs] at hi
    exact (Int.ofNat_le.mp hi).trans bound
  let A' := Matrix.of fun (i:Fin m) (j:Fin n) => Z (true,i,j)
  let B' := Matrix.of fun (i:Fin m) (j:Fin n) => Z (false,i,j)
  refine ⟨productDen z,A',B',productDen_pos z,den,
    ⟨fun i j => zi (true,i,j),fun i j => zi (false,i,j)⟩,?_⟩
  change (PencilBasis.pencil A' B').map liftQ = _
  rw [cast_pencil]
  ext i j : 1
  change C (Z (true,i,j):ℚ) + C (Z (false,i,j):ℚ)*X =
    C (productDen z:ℚ) * (C (A i j) + C (B i j)*X)
  rw [hz,hz,map_mul,map_mul,mul_add,← mul_assoc]
  rfl

theorem lemma66_rational_bits (A B : Matrix (Fin m) (Fin n) ℚ)
    (ha : ∀ i j, Fits s (A i j)) (hb : ∀ i j, Fits s (B i j)) :
    let P := PencilBasis.pencil A B
    let r := order P
    let L := inputBits m n s
    Sized P r (denBits m n L) (numRBits m n r L)
      (denBits m n L * r + L*r) (L + numZBits m n r L) := by
  obtain ⟨D,A',B',hd,bd,h,e⟩ := clear_coefficients A B ha hb
  have nz : (D:ℚ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  let L := inputBits m n s
  have hn : n ≤ 2^L :=
    (Nat.lt_two_pow_self (n := n)).le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left n _))
  have result := lemma66_bits h hn le_rfl
  let Q := rational (PencilBasis.pencil A' B')
  change Sized Q (order Q) (denBits m n L) (numRBits m n (order Q) L)
    (denBits m n L * order Q) (numZBits m n (order Q) L) at result
  unfold Q at result
  rw [e,scaled_order _ nz] at result
  obtain ⟨R,dr,er,w⟩ := result
  dsimp only
  refine ⟨R,dr,er,fun J I => ?_⟩
  obtain ⟨Z,hz,dz,ez⟩ := w J I
  refine ⟨_,scaled_projects _ nz hz,scale_degree _ _ dz,?_⟩
  have hv : D ^ order (PencilBasis.pencil A B) ≤ 2^(L * order (PencilBasis.pencil A B)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left bd _
  simpa only [Nat.cast_pow] using encoded_scale ez (pow_pos hd _) bd hv

end
end SLC.RecurrenceProjection
