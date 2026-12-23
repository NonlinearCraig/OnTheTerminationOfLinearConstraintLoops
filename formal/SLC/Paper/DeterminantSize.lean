import SLC.Paper.DeterminantThreshold
import SLC.Paper.TimedRowsSize

/-!
# Dimensions, binary horizon and coefficient bounds for Theorem 52

The number of declared product registers is quartic in the determinant
order. Their dimensions sum to r² times the input block dimensions.
The only new row multipliers before applying Lemma 53 are small integers.
-/

namespace SLC.Determinant

open TimedRows Finset

variable {r s : ℕ} (A : Input r) (side : Bool)

def horizon := max 1 (univ.sup fun p : Fin r × Fin r => (A p.1 p.2).e)

theorem k_eq : (system A side).k = horizon A := by
  apply le_antisymm
  · refine max_le (le_max_left _ _) (Finset.sup_le fun i _ => ?_)
    change (term A ((colIndex r).symm i)).e ≤ horizon A
    rcases (colIndex r).symm i with v | ⟨t,y,l,j⟩
    · exact Nat.zero_le _
    · exact (Finset.le_sup (f := fun p : Fin r × Fin r => (A p.1 p.2).e)
        (mem_univ (l,j))).trans (le_max_right _ _)
  · refine max_le (System.k_pos _) (Finset.sup_le fun p _ => ?_)
    have h := (system A side).le_k (colIndex r (.inr (p.1,p.2,p.1,p.2)))
    simpa only [system,Equiv.symm_apply_apply,term,times] using h

def registerTotal : ℕ := varCount r + r*(r*(∑ l, ∑ j, (A l j).dim))

theorem total_eq : (system A side).total = registerTotal A := by
  change (∑ i : Fin (terms r), (term A ((colIndex r).symm i)).dim) = _
  rw [← Equiv.sum_comp (colIndex r)]
  simp only [Equiv.symm_apply_apply,Fintype.sum_sum_type,term,copy,sum_const,card_univ,
    nsmul_eq_mul,mul_one]
  have eq : Fintype.card (Var r) = varCount r :=
    (Fintype.card_congr (varIndex r)).trans (Fintype.card_fin _)
  rw [eq]
  simp [ProductIndex,Fintype.sum_prod_type,times,registerTotal]

theorem dimensions :
    Fintype.card (system A side).Col = 3 + varCount r + terms r + registerTotal A ∧
    Fintype.card (system A side).Row = 5 + 2*(registerTotal A + terms r + equations r) := by
  rw [(system A side).dimensions.1,(system A side).dimensions.2,System.cols,System.guardsCount,
    total_eq]
  exact ⟨rfl,rfl⟩

private theorem trace_inj (t : Fin r) : Function.Injective (traceIndex t) := by
  rintro ⟨i,j⟩ ⟨l,k⟩ h
  simp [traceIndex] at h
  exact Prod.ext h.1 h.2.1

private theorem line_inj (t i j : Fin r) : Function.Injective (lineIndex t i j) := by
  intro a b h
  simpa [lineIndex] using h

theorem row_small (e : Row r) : (rowForm side e).Small (r+3) := by
  have v (x : Var r) : (read x).Small 1 := Form.small_var _
  rcases e with (slot | ⟨t,_ | ⟨i,j⟩⟩) | _
  · exact (v _).mono (by omega)
  · have w := Form.small_weighted (w := fun _ => (1 : ℤ)) (a := 1)
      (fun _ => le_rfl) (trace_inj t)
    apply (((v _).scale ((t.val : ℤ)+1)).sub w).mono
    omega
  · have w := Form.small_weighted (w := fun _ => (1 : ℤ)) (a := 1)
      (fun _ => le_rfl) (line_inj t i j)
    have one : (if i = j then read (scalar t.succ) else Form.num 0).Small 1 := by
      split
      · exact v _
      · exact (Form.small_num _).mono (by decide)
    exact (((v _).add w).sub one).mono (by omega)
  · apply ((v _).scale (if side then 1 else -1)).mono
    cases side <;> simp

theorem rhs_small (e : Row r) : (rhs side e).natAbs ≤ 1 := by
  rcases e with ((_ | ⟨i,j⟩) | step) | _
  · exact le_rfl
  · rw [rhs]
    split <;> decide
  · exact Nat.zero_le _
  · cases side <;> simp [rhs]

/-- Magnitude widths for all fields of a matrix-power entry. -/
structure FitsBlock {n : ℕ} (s : ℕ) (u : Block n) : Prop where
  exp : u.e < 2^s
  left : ∀ i, (u.a i).natAbs < 2^s
  right : ∀ i, (u.b i).natAbs < 2^s
  mat : ∀ i j, (u.M i j).natAbs < 2^s

def bits (r s : ℕ) := max s ((r+3).log2+1)

theorem bits_large (r s : ℕ) : r+3 < 2^(bits r s) :=
  (Nat.log2_lt (by omega : r+3 ≠ 0)).mp (Nat.lt_of_succ_le (le_max_right _ _))

theorem term_fits (h : ∀ i j, FitsBlock s (A i j)) (c : Column r) :
    FitsBlock (bits r s) (term A c) := by
  have big := bits_large r s
  have le : 2^s ≤ 2^(bits r s) := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  rcases c with v | ⟨t,i,l,j⟩
  · have z : 0 < 2^(bits r s) := by omega
    have o : 1 < 2^(bits r s) := by omega
    exact ⟨z,fun _ => o,fun _ => o,fun _ _ => z⟩
  · have f := h l j
    exact ⟨f.exp.trans_le le,fun i => (f.left i).trans_le le,
      fun i => (f.right i).trans_le le,fun i j => (f.mat i j).trans_le le⟩

theorem system_fits (h : ∀ i j, FitsBlock s (A i j)) :
    (system A side).Fits (bits r s) where
  exp i := (term_fits A h ((colIndex r).symm i)).exp
  left i := (term_fits A h ((colIndex r).symm i)).left
  right i := (term_fits A h ((colIndex r).symm i)).right
  mat i := (term_fits A h ((colIndex r).symm i)).mat
  weight e j := ((row_small side ((rowIndex r).symm e)).1 ((colIndex r).symm j)).trans_lt
    (bits_large r s)
  rhs e := (rhs_small side ((rowIndex r).symm e)).trans_lt (by have := bits_large r s; omega)

/-- Bounds for the actual compiled integer affine loop, including its
clock rows and every register in the matrix powers. -/
theorem output_bits (h : ∀ i j, FitsBlock s (A i j)) :
    let S := system A side
    let u := bits r s
    S.k < 2^(u+1) ∧ (∀ i, (S.guards i).Small (System.bound u)) ∧
      (∀ i, (S.updates i).Small (System.bound u)) ∧ System.bound u < 2^(2*u+3) := by
  have hs := system_fits A side h
  exact ⟨hs.k_le.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)),
    System.small_guard hs,System.small_update hs,System.bit_bound _⟩

end SLC.Determinant
