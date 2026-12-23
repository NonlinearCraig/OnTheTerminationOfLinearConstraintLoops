import SLC.Paper.PencilBasisUnits

/-!
# Replacing the abstract basis with small integral rows

The projected basis is diagonal with nonzero diagonal entries. It spans
the same constant space. The change of basis only needs constants.
-/

namespace SLC.PencilBasis

open Polynomial Matrix Module

noncomputable section

variable {s n H : ℕ} {A B : Matrix (Fin s) (Fin n) ℤ}

structure SmallConstants (A B : Matrix (Fin s) (Fin n) ℤ) (H : ℕ)
    (u : K A B → Fin s → ℤ[X]) : Prop where
  du : ∀ i j, (u i j).natDegree ≤ n
  hu : ∀ i j t, ((u i j).coeff t).natAbs ≤ multBound n H
  de : ∀ i j, (output A B (u i) j).natDegree ≤ 0
  spans : Submodule.span ℚ (Set.range (vector A B ∘ u)) = Stable A B

theorem small_constants (h : Bounded A B H) : ∃ u, SmallConstants A B H u := by
  obtain ⟨J,d,u,hd,du,hu,de,diag⟩ := bounded_units h
  refine ⟨u,du,hu,de,?_⟩
  have ind : LinearIndependent ℚ (vector A B ∘ u) := by
    refine Fintype.linearIndependent_iff.mpr (fun f eq i => ?_)
    have e := congrFun eq (J i)
    simp only [Finset.sum_apply,Pi.smul_apply,Function.comp_apply,smul_eq_mul,diag,
      Pi.zero_apply,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true] at e
    exact (mul_eq_zero.mp e).resolve_right (by exact_mod_cast hd i)
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact vector_mem A B (du i) (de i)
  · have eq := linearIndependent_iff_card_eq_finrank_span.mp ind
    change Fintype.card (Fin (finrank ℚ (Stable A B))) = _ at eq
    rw [Fintype.card_fin] at eq
    exact eq.symm

variable {κ : Type} (pick : κ → Fin s) {u : K A B → Fin s → ℤ[X]}

abbrev Both (A B : Matrix (Fin s) (Fin n) ℤ) (κ : Type) := K A B ⊕ κ

def smallU (A B : Matrix (Fin s) (Fin n) ℤ) (pick : κ → Fin s) (u : K A B → Fin s → ℤ[X]) :
    Matrix (Both A B κ) (Fin s) ℤ[X] :=
  Matrix.of (Sum.elim u (fun l => Pi.single (pick l) 1))

def smallE (A B : Matrix (Fin s) (Fin n) ℤ) (pick : κ → Fin s) (u : K A B → Fin s → ℤ[X]) :
    Matrix (Both A B κ) (Fin n) ℤ[X] := smallU A B pick u * pencil A B

theorem smallE_left (i : K A B) (j : Fin n) :
    smallE A B pick u (.inl i) j = output A B (u i) j := rfl

theorem smallE_right (l : κ) (j : Fin n) :
    smallE A B pick u (.inr l) j = pencil A B (pick l) j := by
  change (vecMul (Pi.single (pick l) 1) (pencil A B)) j = _
  rw [single_vecMul,one_smul]
  rfl

theorem smallU_degree (h : SmallConstants A B H u) (i : Both A B κ) (j : Fin s) :
    (smallU A B pick u i j).natDegree ≤ n := by
  cases i with
  | inl i => exact h.du i j
  | inr i => simp [smallU,Pi.single_apply]; split <;> simp

theorem smallU_height (h : SmallConstants A B H u) (i : Both A B κ) (j : Fin s) (t : ℕ) :
    ((smallU A B pick u i j).coeff t).natAbs ≤ multBound n H := by
  cases i with
  | inl i => exact h.hu i j t
  | inr i =>
    have pos := multBound_pos n H
    simp only [smallU,Matrix.of_apply,Sum.elim_inr,Pi.single_apply]
    split
    · rw [coeff_one]
      split <;> simp
      omega
    · simp

theorem smallE_degree (h : SmallConstants A B H u) (i : Both A B κ) (j : Fin n) :
    (smallE A B pick u i j).natDegree ≤ 1 := by
  cases i with
  | inl i => exact (h.de i j).trans (by decide)
  | inr i => rw [smallE_right]; exact degree_linear _ _

theorem pencil_height (h : Bounded A B H) (i : Fin s) (j : Fin n) (t : ℕ) :
    ((pencil A B i j).coeff t).natAbs ≤ H := by
  have e := h.entry (i,0) j t
  simpa [entry] using e

theorem smallE_height (h : SmallConstants A B H u) (height : Bounded A B H)
    (i : Both A B κ) (j : Fin n) (t : ℕ) :
    ((smallE A B pick u i j).coeff t).natAbs ≤ rowBound s n H := by
  cases i with
  | inr i =>
    rw [smallE_right]
    exact (pencil_height height _ _ _).trans (Nat.le_add_right _ _)
  | inl i =>
    rw [smallE_left]
    by_cases ht : t = 0
    · subst t
      have bound : |(output A B (u i) j).coeff 0| ≤ (↑(s*(2*H*multBound n H)) : ℤ) := by
        rw [output,finset_sum_coeff]
        apply (Finset.abs_sum_le_sum_abs _ _).trans
        have le (k : Fin s) : |(u i k * pencil A B k j).coeff 0| ≤ ↑(2*H*multBound n H) := by
          rw [mul_coeff_zero,abs_mul,mul_comm]
          have p := pencil_height height k j 0
          have v := h.hu i k 0
          rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
          exact_mod_cast Nat.mul_le_mul (p.trans (show H ≤ 2*H by omega)) v
        exact (Finset.sum_le_sum (fun k _ => le k)).trans (by simp)
      rw [← Int.natCast_natAbs] at bound
      unfold rowBound
      omega
    · rw [coeff_eq_zero_of_natDegree_lt ((h.de i j).trans_lt (by omega))]
      exact Nat.zero_le _

variable [Fintype κ]

theorem constant_change (h : SmallConstants A B H u) :
    ∃ D : Matrix (Both A B κ) (Both A B κ) ℚ[X],
      rows (overQ A) (overQ B) pick = D * (smallE A B pick u).map liftQ ∧
      ∀ i j, (D i j).natDegree ≤ 0 := by
  classical
  have each (i : K A B) :
      ∃ c : K A B → ℚ, ∑ j, c j • vector A B (u j) = constant (overQ A) (overQ B) i := by
    have mem := constant_mem (overQ A) (overQ B) i
    change _ ∈ Stable A B at mem
    rw [← h.spans,Submodule.mem_span_range_iff_exists_fun] at mem
    exact mem
  choose c hc using each
  let D : Matrix (Both A B κ) (Both A B κ) ℚ[X] := Matrix.of
    (Sum.elim (fun i => Sum.elim (fun j => C (c i j)) (fun _ => 0))
      (fun i => Pi.single (.inr i) 1))
  refine ⟨D,?_,?_⟩
  · have ce (i : K A B) (j : Fin n) :
        liftQ (smallE A B pick u (.inl i) j) = C (vector A B (u i) j) := by
      rw [smallE_left]
      conv_lhs => rw [eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (h.de i j))]
      change Polynomial.map (Int.castRingHom ℚ) (C _) = _
      rw [Polynomial.map_C]
      rfl
    ext i j : 1
    cases i with
    | inl i =>
      have e := congrFun (hc i) j
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at e
      rw [Matrix.mul_apply,Fintype.sum_sum_type]
      simp only [D,rows,Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,Matrix.map_apply,ce,
        zero_mul,Finset.sum_const_zero,add_zero,← e,map_sum,map_mul]
    | inr i =>
      change pencil (overQ A) (overQ B) (pick i) j =
        (vecMul (Pi.single (.inr i) 1) ((smallE A B pick u).map liftQ)) j
      rw [single_vecMul,one_smul,row_apply,Matrix.map_apply,smallE_right,← cast_pencil A B]
      rfl
  · rintro (i|i) j
    · cases j <;> simp [D]
    · simp only [D,Matrix.of_apply,Sum.elim_inr,Pi.single_apply]
      split <;> simp

end
end SLC.PencilBasis
