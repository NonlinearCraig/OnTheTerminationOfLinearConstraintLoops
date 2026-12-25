import SLC.Paper.RecurrenceProjectionHeight

/-!
# A controlled common denominator for the reverse matrix

The row-denominator statement for V becomes a column-denominator statement
after transposition. Their product works for the whole matrix. The same
denominator then works for R and its r-th power works for every Z.
-/

namespace SLC.RecurrenceProjection

open Matrix Polynomial Finset IntegerLift PencilBasis

noncomputable section

variable {m n r a b : ℕ}

private def line (z : ℕ → ℤ) := C (z 0) + C (z 1)*X

private theorem line_coeff (z : ℕ → ℤ) (k : ℕ) :
    (line z).coeff k = if k ≤ 1 then z k else 0 := by
  cases k with
  | zero => simp [line]
  | succ k =>
    rw [line,coeff_add,coeff_mul_X,coeff_C,coeff_C]
    cases k <;> simp

private theorem common_bound (d : Fin n → ℤ) (h : ∀ i, (d i).natAbs ≤ 2^a) (s : Finset (Fin n)) :
    |∏ i ∈ s, d i| ≤ (2 : ℤ)^(a*n) := by
  rw [abs_prod]
  calc
    _ ≤ ∏ _i ∈ s, (2 : ℤ)^a := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [prod_insert hi, prod_insert hi]
        refine mul_le_mul ?_ ih (Finset.prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
        rw [← Int.natCast_natAbs]
        exact_mod_cast h i
    _ ≤ _ := by
      rw [prod_const,pow_mul]
      apply pow_le_pow_right₀ (one_le_pow₀ (by decide))
      exact (card_le_univ s).trans_eq (Fintype.card_fin _)

/-- The numerator and denominator are integer polynomials and an integer,
respectively. Coefficients are bounded without requiring lowest terms. -/
def Encoded (M : Matrix (Fin m) (Fin n) ℚ[X]) (d den num : ℕ) : Prop :=
  ∃ (D : ℤ) (N : Matrix (Fin m) (Fin n) ℤ[X]), D ≠ 0 ∧ |D| ≤ (2 : ℤ)^den ∧
    rational N = C (D : ℚ) • M ∧ Table N d num

theorem clear_reverse {V : Matrix (Fin n) (Fin r) ℚ[X]}
    (h : RowHeight V (2^a)) (deg : ∀ i j, (V i j).natDegree ≤ 1) :
    Encoded Vᵀ 1 (a*n) (a*n+a) := by
  choose d nonzero small h using h
  choose z hz eq using h
  let D := ∏ i, d i
  let f (i : Fin n) := ∏ j ∈ univ.erase i, d j
  have e (i : Fin n) : D = f i * d i := (prod_erase_mul _ d (mem_univ i)).symm
  let N := Matrix.of fun (j : Fin r) (i : Fin n) => line (fun k => f i * z i j k)
  refine ⟨D,N,prod_ne_zero_iff.mpr (fun i _ => nonzero i),common_bound d small univ,?_,?_⟩
  · ext j i k
    change (liftQ (line (fun k => f i * z i j k))).coeff k = (C (D : ℚ) * V i j).coeff k
    dsimp only [liftQ, Polynomial.mapRingHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [coeff_map,line_coeff,coeff_C_mul]
    by_cases ht : k ≤ 1
    · rw [if_pos ht,eq,e]
      have nz : (d i : ℚ) ≠ 0 := by exact_mod_cast nonzero i
      simp only [Int.coe_castRingHom,Int.cast_mul]
      field_simp
    · rw [if_neg ht,coeff_eq_zero_of_natDegree_lt ((deg i j).trans_lt (lt_of_not_ge ht)),
        map_zero,mul_zero]
  · intro j i
    refine ⟨degree_linear _ _,fun k => ?_⟩
    rw [show N j i = line (fun k => f i * z i j k) from rfl,line_coeff]
    split
    · rw [abs_mul,pow_add]
      refine mul_le_mul (common_bound d small _) ?_ (abs_nonneg _) (by positivity)
      rw [← Int.natCast_natAbs]
      exact_mod_cast hz i j k
    · rw [abs_zero]
      positivity

theorem rational_mul (L : Matrix (Fin m) (Fin r) ℤ[X]) (W : Matrix (Fin r) (Fin n) ℤ[X]) :
    rational (L*W) = rational L * rational W := by
  rw [rational,rational,rational,Matrix.map_mul]

theorem rational_scale (p : ℤ[X]) (M : Matrix (Fin m) (Fin n) ℤ[X]) :
    rational (p • M) = liftQ p • rational M := by
  ext i j : 1
  exact map_mul liftQ p (M i j)

theorem rational_multiplier (L : Matrix (Fin m) (Fin r) ℤ[X])
    (W : Matrix (Fin r) (Fin n) ℤ[X]) (Y : Matrix (Fin n) (Fin r) ℤ[X])
    (J : Fin r → Fin m) (I : Fin r → Fin n) :
    rational (multiplier L W Y J I) = multiplier (rational L) (rational W) (rational Y) J I := by
  have adj : rational (L.submatrix J id).adjugate =
      ((rational L).submatrix J id).adjugate := RingHom.map_adjugate liftQ _
  have sel : rational (select ℤ[X] J) = select ℚ[X] J := by
    ext i j : 1
    change liftQ ((1 : Matrix (Fin m) (Fin m) ℤ[X]) (J i) j) =
      (1 : Matrix (Fin m) (Fin m) ℚ[X]) (J i) j
    rw [Matrix.one_apply,Matrix.one_apply]
    split <;> simp
  rw [multiplier,rational_scale,RingHom.map_det,rational_mul,rational_mul,adj,sel]
  rfl

end
end SLC.RecurrenceProjection
