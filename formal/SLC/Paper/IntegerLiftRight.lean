import SLC.Paper.IntegerLiftPencils
import SLC.Paper.PencilBasisSmall

/-! Bound the rational reverse multiplier by solving three scalar
coefficient equations per column and row. -/

namespace SLC.IntegerLift
open Polynomial Finset PencilBasis

variable {n r s : ℕ}

private noncomputable def block (E : Matrix (Fin r) (Fin n) ℤ[X])
    (c : Bool × Fin r) (i : Fin n × Fin 3) : ℤ :=
  (if c.1 then E c.2 i.1 * X else E c.2 i.1).coeff i.2.val

private noncomputable def lin (x : Bool × Fin r → ℚ) (j : Fin r) : ℚ[X] :=
  C (x (false,j)) + C (x (true,j)) * X

private theorem rational_line {q : ℚ[X]} (h : q.natDegree ≤ 1) :
    q = C (q.coeff 0) + C (q.coeff 1)*X := by
  ext k
  match k with
  | 0 => simp
  | 1 => rw [coeff_add,coeff_mul_X,coeff_C,coeff_C]; simp
  | k+2 =>
    rw [coeff_add,coeff_mul_X,coeff_C,coeff_C,coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private theorem block_eq (E : Matrix (Fin r) (Fin n) ℤ[X])
    (x : Bool × Fin r → ℚ) (i : Fin n × Fin 3) :
    (∑ c, x c * (block E c i : ℚ)) =
    (∑ j, lin x j * rational E j i.1).coeff i.2.val := by
  rw [Fintype.sum_prod_type,Fintype.sum_bool,finset_sum_coeff,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have e : lin x j * rational E j i.1 =
      C (x (true,j)) * liftQ (E j i.1 * X) + C (x (false,j)) * liftQ (E j i.1) := by
    change _ * liftQ _ = _
    rw [lin,map_mul,show liftQ X = X from Polynomial.map_X _]
    ring
  rw [e,coeff_add,coeff_C_mul,coeff_C_mul]
  have eq (p : ℤ[X]) : (liftQ p).coeff i.2.val = (p.coeff i.2.val : ℚ) := coeff_map rat _
  rw [eq,eq]
  rfl

private theorem block_bound (E : Matrix (Fin r) (Fin n) ℤ[X]) {H : ℕ}
    (h : ∀ i j k, ((E i j).coeff k).natAbs ≤ H)
    (c : Bool × Fin r) (i : Fin n × Fin 3) : (block E c i).natAbs ≤ H := by
  unfold block
  split
  · cases i.2.val with
    | zero => simp
    | succ k => rw [coeff_mul_X]; exact h _ _ _
  · exact h _ _ _

private theorem block_solve (M : Matrix (Fin s) (Fin n) ℤ[X])
    (E : Matrix (Fin r) (Fin n) ℤ[X]) (V : Matrix (Fin s) (Fin r) ℚ[X])
    (hV : rational M = V * rational E) (dV : ∀ i j, (V i j).natDegree ≤ 1) (u : Fin s) :
    ∃ x : Bool × Fin r → ℚ, ∀ i : Fin n × Fin 3,
      ∑ c, x c * (block E c i : ℚ) = ((M u i.1).coeff i.2.val : ℚ) := by
  let x := fun c : Bool × Fin r => (V u c.2).coeff (if c.1 then 1 else 0)
  have e : lin x = V u := funext fun j => (rational_line (dV u j)).symm
  refine ⟨x,fun i => ?_⟩
  rw [block_eq,e,← Matrix.mul_apply,← hV]
  exact coeff_map rat _

private theorem block_sound (M : Matrix (Fin s) (Fin n) ℤ[X])
    (E : Matrix (Fin r) (Fin n) ℤ[X]) (dM : ∀ i j, (M i j).natDegree ≤ 1)
    (dE : ∀ i j, (E i j).natDegree ≤ 1) (u : Fin s) (x : Bool × Fin r → ℚ)
    (h : ∀ i : Fin n × Fin 3, ∑ c, x c * (block E c i : ℚ) =
      ((M u i.1).coeff i.2.val : ℚ)) (v : Fin n) :
    rational M u v = ∑ j, lin x j * rational E j v := by
  ext k
  by_cases hk : k < 3
  · have e := h (v,⟨k,hk⟩)
    rw [block_eq] at e
    exact (coeff_map rat k).trans e.symm
  · have e : (rational M u v).natDegree ≤ 1 := natDegree_map_le.trans (dM u v)
    have a : (∑ j, lin x j * rational E j v).natDegree ≤ 2 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      have d : (rational E i v).natDegree ≤ 1 := natDegree_map_le.trans (dE i v)
      exact natDegree_mul_le.trans (Nat.add_le_add (degree_linear _ _) d)
    rw [coeff_eq_zero_of_natDegree_lt (by omega),coeff_eq_zero_of_natDegree_lt (by omega)]

/-- One denominator for every entry and degree of each row. -/
def RowHeight (V : Matrix (Fin s) (Fin r) ℚ[X]) (H : ℕ) : Prop :=
  ∀ i, ∃ d : ℤ, d ≠ 0 ∧ d.natAbs ≤ H ∧ ∀ j k,
    ∃ z : ℤ, z.natAbs ≤ H ∧ (V i j).coeff k = (z : ℚ) / (d : ℚ)

theorem bounded_right (M : Matrix (Fin s) (Fin n) ℤ[X])
    (E : Matrix (Fin r) (Fin n) ℤ[X]) (V : Matrix (Fin s) (Fin r) ℚ[X])
    {H : ℕ} (hM : ∀ i j k, ((M i j).coeff k).natAbs ≤ H)
    (hE : ∀ i j k, ((E i j).coeff k).natAbs ≤ H)
    (dM : ∀ i j, (M i j).natDegree ≤ 1) (dE : ∀ i j, (E i j).natDegree ≤ 1)
    (hV : rational M = V * rational E) (dV : ∀ i j, (V i j).natDegree ≤ 1) :
    ∃ W : Matrix (Fin s) (Fin r) ℚ[X], rational M = W * rational E ∧
      (∀ i j, (W i j).natDegree ≤ 1) ∧ RowHeight W (smallBound (n*3) H) := by
  choose d z dn dh zh eq using fun i =>
    small_solution (block E) (fun u => (M i u.1).coeff u.2.val)
      (block_bound E hE) (fun u => hM i u.1 u.2.val) (block_solve M E V hV dV i)
  simp only [Fintype.card_prod,Fintype.card_fin] at dh zh
  let x := fun i c => (z i c : ℚ) / (d i : ℚ)
  let W := Matrix.of fun i => lin (x i)
  have dw : ∀ i j, (W i j).natDegree ≤ 1 := fun _ _ => degree_linear _ _
  refine ⟨W,?_,dw,?_⟩
  · ext i j : 1
    apply block_sound M E dM dE i (x i) _ j
    intro u
    have de : (d i : ℚ) ≠ 0 := by exact_mod_cast dn i
    have e : ∑ c, (z i c : ℚ) * (block E c u : ℚ) =
        (d i : ℚ) * ((M i u.1).coeff u.2.val : ℚ) := by exact_mod_cast eq i u
    apply mul_left_cancel₀ de
    rw [Finset.mul_sum,← e]
    apply sum_congr rfl
    intro c _
    rw [← mul_assoc,mul_comm _ (x i c)]
    simp only [x,div_mul_cancel₀ _ de]
  · intro i
    refine ⟨d i,dn i,dh i,fun j k => ?_⟩
    match k with
    | 0 =>
      refine ⟨_,zh i (false,j),?_⟩
      change (C _ + C _ * X : ℚ[X]).coeff 0 = _
      rw [coeff_add,coeff_C,coeff_mul_X_zero,if_pos rfl,add_zero]
    | 1 =>
      refine ⟨_,zh i (true,j),?_⟩
      change (C _ + C _ * X : ℚ[X]).coeff 1 = _
      rw [coeff_add,coeff_C,coeff_mul_X,coeff_C,if_pos rfl,if_neg (by decide),zero_add]
    | k+2 =>
      refine ⟨0,by simp,?_⟩
      have := dw i j
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]
      simp

end SLC.IntegerLift
