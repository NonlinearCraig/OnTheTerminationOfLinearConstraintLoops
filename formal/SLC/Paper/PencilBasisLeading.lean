import SLC.Paper.PencilBasisSpace

/-!
# Lemma 34. Selecting the constant rows and the original slope rows

The slope indices are selected from the original rows, by taking an
independent generating subfamily modulo the stationary constant space.
-/

namespace SLC.PencilBasis

open Polynomial Matrix Module

noncomputable section

variable {s n : ℕ} (A B : Matrix (Fin s) (Fin n) ℚ)

abbrev ConstIdx := Fin (finrank ℚ (W A B n))

def constant (i : ConstIdx A B) : Fin n → ℚ := finBasis ℚ (W A B n) i

theorem constant_mem (i : ConstIdx A B) : constant A B i ∈ W A B n :=
  (finBasis ℚ (W A B n) i).property

theorem constant_independent : LinearIndependent ℚ (constant A B) :=
  (finBasis ℚ (W A B n)).linearIndependent.map' (W A B n).subtype
    (LinearMap.ker_eq_bot.mpr (W A B n).subtype_injective)

theorem constant_span {x : Fin n → ℚ} (h : x ∈ W A B n) :
    ∃ a : ConstIdx A B → ℚ, ∑ i, a i • constant A B i = x := by
  let b := finBasis ℚ (W A B n)
  let y : W A B n := ⟨x,h⟩
  refine ⟨fun i => b.repr y i,?_⟩
  have e := congrArg (W A B n).subtype (b.sum_repr y)
  rw [map_sum] at e
  simp only [map_smul] at e
  exact e

def modSlope (i : Fin s) := (W A B n).mkQ (B.row i)

variable {κ : Type} [Fintype κ] (pick : κ → Fin s)

abbrev Idx := ConstIdx A B ⊕ κ

def lead : Matrix (Idx A B (κ := κ)) (Fin n) ℚ :=
  Matrix.of (Sum.elim (constant A B) (B.row ∘ pick))

def rows : Matrix (Idx A B (κ := κ)) (Fin n) ℚ[X] :=
  Matrix.of (Sum.elim (fun i j => C (constant A B i j)) (fun i => pencil A B (pick i)))

omit [Fintype κ] in
theorem degree_rows (i : Idx A B (κ := κ)) (j : Fin n) : (rows A B pick i j).natDegree ≤ 1 := by
  cases i with
  | inl i => simp [rows]
  | inr i => exact degree_linear _ _

theorem leading_independent (hi : LinearIndependent ℚ (modSlope A B ∘ pick)) :
    LinearIndependent ℚ (lead A B pick).row := by
  apply Fintype.linearIndependent_iff.mpr
  intro f h
  change ∑ i, f i • Sum.elim (constant A B) (B.row ∘ pick) i = 0 at h
  rw [Fintype.sum_sum_type] at h
  simp only [Sum.elim_inl,Sum.elim_inr,Function.comp_apply] at h
  have m (i : ConstIdx A B) : (W A B n).mkQ (constant A B i) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (constant_mem A B i)
  have q := congrArg (W A B n).mkQ h
  simp only [map_add,map_sum,map_smul,m,smul_zero,Finset.sum_const_zero,zero_add,map_zero] at q
  have right : ∀ i, f (.inr i) = 0 :=
    (Fintype.linearIndependent_iff.mp hi) (fun i => f (.inr i)) q
  simp only [right,zero_smul,Finset.sum_const_zero,add_zero] at h
  have left := Fintype.linearIndependent_iff.mp (constant_independent A B) (fun i => f (.inl i)) h
  rintro (i|i)
  · exact left i
  · exact right i

/-- For each input row, one combination of the selected rows leaves both
its constant part and its slope in the stable constant subspace. -/
theorem residuals
    (hs : Submodule.span ℚ (Set.range (modSlope A B ∘ pick)) =
      Submodule.span ℚ (Set.range (modSlope A B))) (i : Fin s) :
    ∃ c : κ → ℚ, (A.row i - ∑ l, c l • A.row (pick l)) ∈ W A B n ∧
      (B.row i - ∑ l, c l • B.row (pick l)) ∈ W A B n := by
  have mem : modSlope A B i ∈ Submodule.span ℚ (Set.range (modSlope A B ∘ pick)) := by
    rw [hs]
    exact Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp mem
  have hb : (B.row i - ∑ l, c l • B.row (pick l)) ∈ W A B n := by
    apply (Submodule.Quotient.mk_eq_zero _).mp
    rw [← Submodule.mkQ_apply,map_sub,map_sum]
    simp only [map_smul]
    exact sub_eq_zero.mpr hc.symm
  let a : Fin s → ℚ := Pi.single i 1 - ∑ l, c l • (Pi.single (pick l) 1 : Fin s → ℚ)
  have eq (D : Matrix (Fin s) (Fin n) ℚ) :
      D.vecMulLinear a = D.row i - ∑ l, c l • D.row (pick l) := by
    unfold a
    rw [map_sub,map_sum]
    simp only [map_smul,vecMulLinear_apply,single_vecMul,one_smul]
  refine ⟨c,?_,hb⟩
  rw [← eq A]
  exact closed A B a ((eq B).symm ▸ hb)

omit [Fintype κ] in
theorem left_factor :
    ∃ U : Matrix (Idx A B (κ := κ)) (Fin s) ℚ[X],
      rows A B pick = U * pencil A B ∧ ∀ i j, (U i j).natDegree ≤ n := by
  have h (i : ConstIdx A B) := W_attains A B n _ (constant_mem A B i)
  unfold Attains at h
  choose f hf hg using h
  refine ⟨Matrix.of (Sum.elim f (fun l => Pi.single (pick l) 1)),?_,?_⟩
  · ext i j : 1
    cases i with
    | inl i => exact (hg i j).symm
    | inr i =>
      change pencil A B (pick i) j =
        (vecMul (Pi.single (pick i) 1) (pencil A B)) j
      rw [single_vecMul,one_smul]
      rfl
  · rintro (i|i) j
    · exact hf i j
    · simp [Pi.single_apply]
      split <;> simp

end
end SLC.PencilBasis
