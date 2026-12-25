import SLC.Paper.PencilBasisLeading

/-!
# A nonzero minor of the polynomial rows

Multiply only the constant rows by X. Every row then has degree at
most one and the coefficient of degree r in a square minor is the
corresponding determinant of the leading vectors.
-/

namespace SLC.PencilBasis

open Polynomial Matrix Module

noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}

theorem minor_of_independent (L : Matrix ι (Fin n) ℚ) (hL : LinearIndependent ℚ L.row) :
    ∃ J : ι → Fin n, (L.submatrix id J).det ≠ 0 := by
  classical
  obtain ⟨κ,f,hf,hs,hi⟩ := exists_linearIndependent' ℚ L.col
  letI : Fintype κ := Fintype.ofInjective f hf
  have card : Fintype.card ι = Fintype.card κ := by
    rw [← hL.rank_matrix,← Matrix.finrank_span_range_col,← hs]
    exact (linearIndependent_iff_card_eq_finrank_span.mp hi).symm
  let e := Fintype.equivOfCardEq card
  refine ⟨f ∘ e,?_⟩
  have h : LinearIndependent ℚ (L.submatrix id (f ∘ e)).col := hi.comp e e.injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_col_iff_isUnit.mp h)).ne_zero

theorem det_top (M : Matrix ι ι ℚ[X]) (hM : ∀ i j, (M i j).natDegree ≤ 1) :
    M.det.coeff (Fintype.card ι) = (M.map (fun p => p.coeff 1)).det := by
  rw [det_apply',finsetSum_coeff,det_apply']
  apply Finset.sum_congr rfl
  intro σ _
  have h := coeff_prod_of_natDegree_le Finset.univ (fun i => M (σ i) i) 1
    (fun _ _ => hM _ _)
  rw [Finset.card_univ,mul_one] at h
  rw [← map_intCast (C : ℚ →+* ℚ[X]),coeff_C_mul,h]
  rfl

theorem minor_by_top (E L : Matrix ι (Fin n) ℚ[X]) (c : ι → ℚ[X])
    (hprod : ∀ i j, L i j = c i*E i j) (hl : ∀ i j, (L i j).natDegree ≤ 1)
    (hi : LinearIndependent ℚ (L.map (fun p => p.coeff 1)).row) :
    ∃ J : ι → Fin n, (E.submatrix id J).det ≠ 0 := by
  obtain ⟨J,hJ⟩ := minor_of_independent _ hi
  refine ⟨J,fun he => hJ ?_⟩
  change ((L.submatrix id J).map (fun p => p.coeff 1)).det = 0
  rw [← det_top (L.submatrix id J) (fun i j => hl i (J j))]
  have eq : L.submatrix id J = Matrix.of fun i j => c i * (E.submatrix id J) i j := by
    ext i j : 1
    exact hprod i (J j)
  rw [eq,det_mul_column,he,mul_zero,coeff_zero]

variable {s : ℕ} (A B : Matrix (Fin s) (Fin n) ℚ) {κ : Type}
  [Fintype κ] [DecidableEq κ] (pick : κ → Fin s)

theorem basis_minor (hi : LinearIndependent ℚ (modSlope A B ∘ pick)) :
    ∃ J : Idx A B (κ := κ) → Fin n, ((rows A B pick).submatrix id J).det ≠ 0 := by
  let c : Idx A B (κ := κ) → ℚ[X] := Sum.elim (fun _ => X) (fun _ => 1)
  let L := Matrix.of fun i j => c i * rows A B pick i j
  apply minor_by_top _ L c (fun _ _ => rfl)
  · rintro (i|i) j
    · apply natDegree_mul_le.trans
      simp [c, rows]
    · change (1* pencil A B (pick i) j).natDegree ≤ 1
      rw [one_mul]
      exact degree_linear _ _
  · have top : L.map (fun p => p.coeff 1) = lead A B pick := by
      ext i j
      cases i <;> simp [L,c,rows,lead,pencil]
    rw [top]
    exact leading_independent A B pick hi

end
end SLC.PencilBasis
