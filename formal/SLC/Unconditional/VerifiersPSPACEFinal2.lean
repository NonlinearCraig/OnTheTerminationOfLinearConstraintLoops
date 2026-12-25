import SLC.Unconditional.VerifiersPSPACEFinal

/-!
# Proposition 68 Certificate Completeness (`VerifiersPSPACEFinal2`)

This module extends `SLC.Unconditional.VerifiersPSPACEFinal` (`namespace SLC.Unconditional.VerifiersB`)
with `cert_adapted_basis`, `cert_isolate_roots_and_system`, `cert_small_x_init`,
`prop68Cert_complete`, and `nontermination_iff_exists_prop68Cert`.
-/

noncomputable section

namespace SLC.Unconditional.VerifiersB

open Matrix Polynomial Finset Filter Topology
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Labels SLC.Bit SLC.Isolation
open SLC.Concise.GuardOrbit SLC.Concise.Differences SLC.Concise.PeriodicComplete
open SLC.Concise.BranchingComplete
open SLC.PeriodShift SLC.PeriodShift.Matrices SLC.PeriodHeight
open SLC.Unconditional.MatveevBounds
open Arith

section Prop68Completeness2

lemma encodePackedRows_length_pos {n r : ℕ} (P : Rows n r) :
    1 ≤ (Decision.encodePackedRows ⟨n, r, P⟩).length := by
  refine List.length_pos_iff.mpr fun h => ?_
  have hdec := Decision.decodePackedRows_encodePackedRows n r P
  rw [h] at hdec
  simp [Decision.decodePackedRows, SLC.Complexity.unpair] at hdec

lemma cert_width_le_rootSep' {L : ℕ} (hL : 1 ≤ L) :
    let K_sz := 3 * L + 2
    let B_chain := chainCoeffWidthPoly.eval L + 3 * L
    let B_tight := SLC.Uniform.rowBits K_sz L B_chain + K_sz + 1
    let D_in := L + (L + K_sz * L)
    let B_in := L + B_chain + B_tight + L + 4
    D_in ≤ 3 * L ^ 2 + 4 * L ∧
    B_in ≤ kronCharpolyWidthPoly.eval (L + cycFactorWidthPoly.eval L) ∧
    (3 * L ^ 2 + 4 * L) + kronCharpolyWidthPoly.eval (L + cycFactorWidthPoly.eval L) ≤
      rootSepMaxDegPoly.eval L + rootSepMaxCoeffPoly.eval L := by
  intro K_sz B_chain B_tight D_in B_in
  have hD_le : D_in ≤ 3 * L ^ 2 + 4 * L := by
    dsimp only [D_in, K_sz]
    nlinarith
  set M_W := matrixWidthPoly.eval L
  set C_W := cycFactorWidthPoly.eval L
  have h_in_pos : 6 ≤ inputBitsPoly.eval L := by
    unfold inputBitsPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL
    nlinarith
  have h_M_ge : L ^ 2 + 400 ≤ M_W := by
    dsimp only [M_W]
    unfold matrixWidthPoly edgeBitsPoly rayExponentPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    nlinarith
  have h_CW_ge : 2 * L ^ 5 + 10000 ≤ C_W := by
    dsimp only [C_W]
    unfold cycFactorWidthPoly charpolyWidthPoly
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    change 2 * L ^ 5 + 10000 ≤ L * (((L + M_W + 1) ^ 2 + (L + M_W) * (L + M_W + 2)) + 2) + L
    have hL2 : L ≤ L ^ 2 := by nlinarith
    have h_sq1 : (L ^ 2 + 400) ^ 2 ≤ (L + M_W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h_sq2 : L * (L ^ 2 + 400) ^ 2 ≤ L * (L + M_W) ^ 2 := Nat.mul_le_mul_left L h_sq1
    nlinarith
  have h_MW_le_CW : M_W ≤ C_W := by
    dsimp only [C_W]
    unfold cycFactorWidthPoly charpolyWidthPoly
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    change M_W ≤ L * (((L + M_W + 1) ^ 2 + (L + M_W) * (L + M_W + 2)) + 2) + L
    nlinarith
  have hL_le_CW : L ≤ C_W := by
    have hL5 : L ≤ L ^ 5 := Nat.le_self_pow (by decide) L
    omega
  have hC1 : 10000 ≤ C_W := by omega
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL
  have hL5 : 1 ≤ L ^ 5 := one_le_pow₀ hL
  have hCW2 : 1 ≤ C_W ^ 2 := by nlinarith
  have h_KW_le : kerSubspaceWidthPoly.eval L ≤ 200 * L ^ 4 * C_W ^ 2 := by
    unfold kerSubspaceWidthPoly kerBasisWidthPoly
    simp only [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    set y := L * (2 * L + 1) + L + (L + 1) * (C_W + L * (L + M_W) + L + 2)
    have h1 : y ≤ 8 * L ^ 2 * C_W := by
      dsimp only [y]
      have hLM : L * (L + M_W) ≤ 2 * L * C_W := by nlinarith
      have hL2C : (L + 1) * (L * (L + M_W)) ≤ 4 * L ^ 2 * C_W := by
        have : L + 1 ≤ 2 * L := by omega
        nlinarith
      have hL_C : (L + 1) * C_W ≤ 2 * L * C_W := by nlinarith
      have hLC2 : 2 * L * C_W ≤ 2 * L ^ 2 * C_W := by nlinarith
      have hL_2 : (L + 1) * (L + 2) ≤ L ^ 2 * C_W := by nlinarith
      have hL_sq : L * (2 * L + 1) + L ≤ L ^ 2 * C_W := by nlinarith
      linarith
    have h2 : (y + 1) * y + y * y + 1 ≤ 2 * (y + 1) ^ 2 := by nlinarith
    have h3 : y + 1 ≤ 9 * L ^ 2 * C_W := by nlinarith
    have h4 : (y + 1) ^ 2 ≤ (9 * L ^ 2 * C_W) ^ 2 := Nat.pow_le_pow_left h3 2
    have h5 : (9 * L ^ 2 * C_W) ^ 2 = 81 * L ^ 4 * C_W ^ 2 := by ring
    nlinarith
  have h_Bc_le : B_chain ≤ 213 * L ^ 4 * C_W ^ 2 := by
    dsimp only [B_chain, chainCoeffWidthPoly, guardMatWidthPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change L + L * (L + M_W) + kerSubspaceWidthPoly.eval L + (L + L * (L + M_W) + 2) + 2 + 3 * L ≤
      213 * L ^ 4 * C_W ^ 2
    have hLM : L * (L + M_W) ≤ 2 * L * C_W := by nlinarith
    have hLC_bd : L * C_W ≤ L ^ 4 * C_W ^ 2 := by
      have hL_L4 : L ≤ L ^ 4 := Nat.le_self_pow (by decide) L
      have hC_C2 : C_W ≤ C_W ^ 2 := by nlinarith
      exact Nat.mul_le_mul hL_L4 hC_C2
    have hL_bd : L ≤ L ^ 4 * C_W ^ 2 := by nlinarith
    nlinarith
  have h_Bt_le : B_tight ≤ 1400 * L ^ 5 * C_W ^ 2 := by
    dsimp only [B_tight, K_sz]
    unfold SLC.Uniform.rowBits SLC.Uniform.detBits
    have hK_bd : 3 * L + 2 ≤ 5 * L := by omega
    have hBc_mul : B_chain * (3 * L + 2) ≤ 5 * L * B_chain := by
      rw [mul_comm B_chain]
      exact Nat.mul_le_mul_right B_chain hK_bd
    have hLBc : L * B_chain ≤ 213 * L ^ 5 * C_W ^ 2 := by
      calc L * B_chain ≤ L * (213 * L ^ 4 * C_W ^ 2) := Nat.mul_le_mul_left L h_Bc_le
        _ = 213 * L ^ 5 * C_W ^ 2 := by ring
    have hL2_5 : L ^ 2 ≤ L ^ 5 * C_W ^ 2 := by
      have hL25 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right hL (by decide)
      calc L ^ 2 ≤ L ^ 5 * 1 := by omega
        _ ≤ L ^ 5 * C_W ^ 2 := Nat.mul_le_mul_left _ hCW2
    have hL_5 : L ≤ L ^ 5 * C_W ^ 2 := by
      have hL15 : L ≤ L ^ 5 := Nat.le_self_pow (by decide) L
      calc L ≤ L ^ 5 * 1 := by omega
        _ ≤ L ^ 5 * C_W ^ 2 := Nat.mul_le_mul_left _ hCW2
    have h1_5 : 1 ≤ L ^ 5 * C_W ^ 2 := by nlinarith
    have hquad : (3 * L + 2 + (L + 1 + B_chain)) * (3 * L + 2) ≤
        5 * L * B_chain + 40 * L ^ 2 := by nlinarith
    have hBc5 : B_chain ≤ 213 * L ^ 5 * C_W ^ 2 := by
      have h45 : L ^ 4 ≤ L ^ 5 := Nat.pow_le_pow_right hL (by decide)
      calc B_chain ≤ 213 * L ^ 4 * C_W ^ 2 := h_Bc_le
        _ ≤ 213 * L ^ 5 * C_W ^ 2 := by
          have := Nat.mul_le_mul_left 213 (Nat.mul_le_mul_right (C_W ^ 2) h45)
          simpa [mul_assoc] using this
    linarith
  have h_Bin_le : B_in ≤ 1650 * L ^ 5 * C_W ^ 2 := by
    dsimp only [B_in]
    have hBc5 : B_chain ≤ 213 * L ^ 5 * C_W ^ 2 := by
      have h45 : L ^ 4 ≤ L ^ 5 := Nat.pow_le_pow_right hL (by decide)
      calc B_chain ≤ 213 * L ^ 4 * C_W ^ 2 := h_Bc_le
        _ ≤ 213 * L ^ 5 * C_W ^ 2 := by
          have := Nat.mul_le_mul_left 213 (Nat.mul_le_mul_right (C_W ^ 2) h45)
          simpa [mul_assoc] using this
    have hL_5 : L ≤ L ^ 5 * C_W ^ 2 := by
      have hL15 : L ≤ L ^ 5 := Nat.le_self_pow (by decide) L
      calc L ≤ L ^ 5 * 1 := by omega
        _ ≤ L ^ 5 * C_W ^ 2 := Nat.mul_le_mul_left _ hCW2
    have h1_5 : 1 ≤ L ^ 5 * C_W ^ 2 := by nlinarith
    linarith
  have h_kron_ge : 2 * C_W ^ 4 ≤ kronCharpolyWidthPoly.eval (L + C_W) := by
    unfold kronCharpolyWidthPoly charpolyWidthPoly
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    set X0 := L + C_W
    have hX0 : C_W ≤ X0 := Nat.le_add_left _ _
    have hsq : C_W ^ 2 ≤ X0 * X0 := by rw [sq]; exact Nat.mul_le_mul hX0 hX0
    have h1 : C_W ^ 4 ≤ (X0 * X0 + 2 * X0 + 1) ^ 2 := by
      calc C_W ^ 4 = (C_W ^ 2) ^ 2 := by ring
        _ ≤ (X0 * X0 + 2 * X0 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : C_W ^ 4 ≤ (X0 * X0 + 2 * X0) * (X0 * X0 + 2 * X0 + 2) := by
      calc C_W ^ 4 = C_W ^ 2 * C_W ^ 2 := by ring
        _ ≤ (X0 * X0 + 2 * X0) * (X0 * X0 + 2 * X0 + 2) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h_CW2_ge : L ^ 5 ≤ C_W := by omega
  have h_CW_sq_ge : 10000 * L ^ 5 ≤ C_W ^ 2 := by
    calc 10000 * L ^ 5 ≤ 10000 * C_W := Nat.mul_le_mul_left 10000 h_CW2_ge
      _ ≤ C_W * C_W := Nat.mul_le_mul_right C_W hC1
      _ = C_W ^ 2 := (sq C_W).symm
  have h_gap : 1650 * L ^ 5 * C_W ^ 2 ≤ 2 * C_W ^ 4 := by
    calc 1650 * L ^ 5 * C_W ^ 2 ≤ 10000 * L ^ 5 * C_W ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ ≤ C_W ^ 2 * C_W ^ 2 := Nat.mul_le_mul_right _ h_CW_sq_ge
      _ = C_W ^ 4 := by ring
      _ ≤ 2 * C_W ^ 4 := Nat.le_mul_of_pos_left _ (by decide)
  have hB_le_kron : B_in ≤ kronCharpolyWidthPoly.eval (L + C_W) := h_Bin_le.trans (h_gap.trans h_kron_ge)
  refine ⟨hD_le, hB_le_kron, ?_⟩
  unfold rootSepMaxDegPoly rootSepMaxCoeffPoly
  simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  change 3 * L ^ 2 + 4 * L + kronCharpolyWidthPoly.eval (L + C_W) ≤
    2 * (L * L + L) + (kronCharpolyWidthPoly.eval (L + C_W) + 2 * C_W + 2 * L + 4)
  have h2L2_CW : 2 * L ^ 2 ≤ C_W := by
    have hL25 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right hL (by decide : 2 ≤ 5)
    omega
  omega

lemma real_primaryPart_conj {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (v : QVec n) {r : ℝ} :
    let fℂ := SLC.Spectral.realMatEnd (T.map Int.cast)
    let vℂ := SLC.Spectral.realVec (fun i => (v i : ℝ))
    ∀ i : Fin n, (SLC.Spectral.primaryPart fℂ (r : ℂ) vℂ i).im = 0 := by
  intro fℂ vℂ i
  let s := SLC.Spectral.primarySupport fℂ vℂ
  let s' : Finset ℂ := s ∪ s.image star
  let q : ℂ → (Fin n → ℂ) := fun z j => star (SLC.Spectral.primaryPart fℂ (star z) vℂ j)
  have hshift_conj : ∀ (k : ℕ) (z : ℂ) (w : Fin n → ℂ) (j : Fin n),
      ((SLC.Spectral.shift fℂ z ^ k) (fun a => star (w a))) j =
        star (((SLC.Spectral.shift fℂ (star z) ^ k) w) j) := by
    intro k z w
    induction k with
    | zero => intro j; simp
    | succ k ih =>
      intro j
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      change (∑ a, (T j a : ℂ) * ((SLC.Spectral.shift fℂ z ^ k) (fun b => star (w b)) a)) -
          z * ((SLC.Spectral.shift fℂ z ^ k) (fun b => star (w b)) j) =
        star ((∑ a, (T j a : ℂ) * ((SLC.Spectral.shift fℂ (star z) ^ k) w a)) -
          star z * ((SLC.Spectral.shift fℂ (star z) ^ k) w j))
      simp_rw [ih]
      simp only [star_sub, star_sum, star_mul, Complex.star_def, map_intCast, starRingEnd_self_apply]
      refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun a _ => mul_comm _ _) (mul_comm _ _)
  have hq_mem : ∀ z ∈ s', q z ∈ fℂ.maxGenEigenspace z := by
    intro z _
    rw [SLC.Spectral.mem_maxGenEigenspace_iff_shift_pow]
    ext j
    change ((SLC.Spectral.shift fℂ z ^ Module.finrank ℂ (Fin n → ℂ)) (q z)) j = 0
    dsimp only [q]
    rw [hshift_conj, SLC.Spectral.primaryPart_shift_pow, Pi.zero_apply, star_zero]
  have hv_s' : vℂ = ∑ z ∈ s', SLC.Spectral.primaryPart fℂ z vℂ := by
    rw [← Finset.sum_subset Finset.subset_union_left]
    · exact (SLC.Spectral.sum_primaryPart fℂ vℂ).symm
    · intro z _ hzs
      exact SLC.Spectral.primaryPart_eq_zero_of_notMem fℂ hzs
  have hsum_q : vℂ = ∑ z ∈ s', q z := by
    ext j
    have hv : vℂ j = star (vℂ j) := by simp [vℂ, SLC.Spectral.realVec]
    have hs := congrFun hv_s' j
    rw [hv, hs, Finset.sum_apply, star_sum, Finset.sum_apply]
    refine Finset.sum_bij (fun z _ => star z) ?_ ?_ ?_ ?_
    · intro z hz
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz1)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz2
        rw [star_star]
        exact Finset.mem_union_left _ hw
    · intro z₁ _ z₂ _ h; exact star_injective h
    · intro z hz
      refine ⟨star z, ?_, star_star z⟩
      rcases Finset.mem_union.mp hz with hz1 | hz2
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz1)
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz2
        rw [star_star]
        exact Finset.mem_union_left _ hw
    · intro z _; dsimp only [q]; rw [star_star]
  have huniq := (SLC.Spectral.primaryPart_unique fℂ (s := s') (q := q) hsum_q hq_mem).1
  have hr_eq : q (r : ℂ) = SLC.Spectral.primaryPart fℂ (r : ℂ) vℂ := by
    by_cases hr_mem : (r : ℂ) ∈ s'
    · exact huniq (r : ℂ) hr_mem
    · have hsr : star (r : ℂ) = (r : ℂ) := by simp
      have hnot_s : (r : ℂ) ∉ s := fun h => hr_mem (Finset.mem_union_left _ h)
      have h0 : SLC.Spectral.primaryPart fℂ (r : ℂ) vℂ = 0 :=
        SLC.Spectral.primaryPart_eq_zero_of_notMem fℂ hnot_s
      ext j; simp [q, hsr, h0]
  have hstar_i := congrFun hr_eq i
  dsimp only [q] at hstar_i
  have hsr : star (r : ℂ) = (r : ℂ) := by simp
  rw [hsr] at hstar_i
  have him := congrArg Complex.im hstar_i
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma primaryPart_real_poly_repr {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    (v : QVec n) (r : ℝ) :
    let fℂ := SLC.Spectral.realMatEnd (T.map Int.cast)
    let vℂ := SLC.Spectral.realVec (fun i => (v i : ℝ))
    ∃ Q_poly : ℝ[X],
      (fun i => (SLC.Spectral.primaryPart fℂ (r : ℂ) vℂ i).re) =
        Polynomial.aeval (realUpdate fun i => T i) Q_poly (SLC.Transfer.up v) := by
  intro fℂ vℂ
  classical
  let TQℂ : Matrix (Fin n) (Fin n) ℂ := (T.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ)
  let χ : ℂ[X] := TQℂ.charpoly
  have hχ_ne : χ ≠ 0 := TQℂ.charpoly_monic.ne_zero
  let m : ℕ := χ.rootMultiplicity (r : ℂ)
  obtain ⟨qC, hχ_eq, hnotdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd χ hχ_ne (r : ℂ)
  have hcopC : IsCoprime ((Polynomial.X - Polynomial.C (r : ℂ)) ^ m) qC :=
    ((Polynomial.irreducible_X_sub_C (r : ℂ)).coprime_iff_not_dvd.mpr hnotdvd).pow_left
  obtain ⟨uC, vC, hbezC⟩ := hcopC
  let pℂ := Polynomial.aeval fℂ (vC * qC) vℂ
  have hfℂ_eq : fℂ = Matrix.toLin' TQℂ := by
    ext w i; simp [fℂ, SLC.Spectral.realMatEnd, TQℂ, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
  have hpow_lin : ∀ k : ℕ, Matrix.toLin' TQℂ ^ k = Matrix.toLin' (TQℂ ^ k) := by
    intro k
    induction k with
    | zero => simp only [pow_zero, Matrix.toLin'_one]; rfl
    | succ k ihk => rw [pow_succ', pow_succ', Matrix.toLin'_mul, ← Module.End.mul_eq_comp, ihk]
  have hcharC_aeval : Polynomial.aeval fℂ χ = 0 := by
    have hch0 := Matrix.aeval_self_charpoly TQℂ
    rw [hfℂ_eq]
    have h_lin : Polynomial.aeval (Matrix.toLin' TQℂ) χ =
        Matrix.toLin' (Polynomial.aeval TQℂ χ) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
        Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _), map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, map_smul, hpow_lin k]
    rw [h_lin, hch0, map_zero]
  have hshift_eq_aeval : ∀ z : ℂ, SLC.Spectral.shift fℂ z = Polynomial.aeval fℂ (Polynomial.X - Polynomial.C z) := by
    intro z; ext w i; simp [SLC.Spectral.shift]
  have hpℂ_mem : pℂ ∈ fℂ.maxGenEigenspace (r : ℂ) := by
    rw [SLC.Spectral.mem_maxGenEigenspace_iff_shift_pow]
    have hnil_m : (SLC.Spectral.shift fℂ (r : ℂ) ^ m) pℂ = 0 := by
      dsimp only [pℂ]
      rw [hshift_eq_aeval (r : ℂ), ← map_pow, ← Module.End.mul_apply, ← map_mul,
        show (Polynomial.X - Polynomial.C (r : ℂ)) ^ m * (vC * qC) =
          vC * ((Polynomial.X - Polynomial.C (r : ℂ)) ^ m * qC) by ring,
        ← hχ_eq, map_mul, hcharC_aeval, mul_zero, LinearMap.zero_apply]
    have hm_le : m ≤ Module.finrank ℂ (Fin n → ℂ) := by
      have h1 : (Polynomial.X - Polynomial.C (r : ℂ)) ^ m ∣ χ := ⟨qC, hχ_eq⟩
      have h2 := Polynomial.natDegree_le_of_dvd h1 hχ_ne
      rw [(Polynomial.monic_X_sub_C (r : ℂ)).natDegree_pow m, Polynomial.natDegree_X_sub_C, mul_one] at h2
      have h3 : χ.natDegree = n := by simp [χ, Matrix.charpoly_natDegree_eq_dim]
      rw [Module.finrank_fin_fun ℂ]; omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hm_le
    rw [hk, add_comm, pow_add, Module.End.mul_apply, hnil_m, map_zero]
  let w_rest : Fin n → ℂ := Polynomial.aeval fℂ (uC * (Polynomial.X - Polynomial.C (r : ℂ)) ^ m) vℂ
  have hsplit : pℂ + w_rest = vℂ := by
    dsimp only [pℂ, w_rest]
    rw [add_comm, ← LinearMap.add_apply, ← map_add, hbezC, map_one, Module.End.one_apply]
  have hqC_w : Polynomial.aeval fℂ qC w_rest = 0 := by
    dsimp only [w_rest]
    rw [← Module.End.mul_apply, ← map_mul,
      show qC * (uC * (Polynomial.X - Polynomial.C (r : ℂ)) ^ m) =
        uC * ((Polynomial.X - Polynomial.C (r : ℂ)) ^ m * qC) by ring,
      ← hχ_eq, map_mul, hcharC_aeval, mul_zero, LinearMap.zero_apply]
  have hqC_eval : qC.eval (r : ℂ) ≠ 0 := fun h0 => hnotdvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hw_prim : SLC.Spectral.primaryPart fℂ (r : ℂ) w_rest = 0 := by
    have hcop_n : IsCoprime ((Polynomial.X - Polynomial.C (r : ℂ)) ^ Module.finrank ℂ (Fin n → ℂ)) qC :=
      ((Polynomial.irreducible_X_sub_C (r : ℂ)).coprime_iff_not_dvd.mpr
        (fun hdvd => hqC_eval (Polynomial.dvd_iff_isRoot.mp hdvd))).pow_left
    obtain ⟨A_p, B_p, hAB⟩ := hcop_n
    have h1 := congrArg (fun g : Module.End ℂ _ => g (SLC.Spectral.primaryPart fℂ (r : ℂ) w_rest))
      (congrArg (Polynomial.aeval fℂ) hAB)
    rw [map_add, map_mul, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
      Module.End.mul_apply, Module.End.one_apply] at h1
    have hshift_prim : Polynomial.aeval fℂ
        ((Polynomial.X - Polynomial.C (r : ℂ)) ^ Module.finrank ℂ (Fin n → ℂ))
        (SLC.Spectral.primaryPart fℂ (r : ℂ) w_rest) = 0 := by
      rw [map_pow, ← hshift_eq_aeval (r : ℂ)]
      exact SLC.Spectral.primaryPart_shift_pow fℂ (r : ℂ) w_rest
    have hqC_prim : Polynomial.aeval fℂ qC (SLC.Spectral.primaryPart fℂ (r : ℂ) w_rest) = 0 := by
      have hmem_sp : ∀ ν ∈ SLC.Spectral.primarySupport fℂ w_rest,
          Polynomial.aeval fℂ qC (SLC.Spectral.primaryPart fℂ ν w_rest) ∈ fℂ.maxGenEigenspace ν := by
        intro ν _
        rw [SLC.Spectral.mem_maxGenEigenspace_iff_shift_pow]
        have hcomm : Commute (SLC.Spectral.shift fℂ ν ^ Module.finrank ℂ (Fin n → ℂ))
            (Polynomial.aeval fℂ qC) := by
          rw [hshift_eq_aeval ν, ← map_pow,
            Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
        rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply,
          SLC.Spectral.primaryPart_shift_pow, map_zero]
      have hsum_q : ∑ ν ∈ SLC.Spectral.primarySupport fℂ w_rest,
          Polynomial.aeval fℂ qC (SLC.Spectral.primaryPart fℂ ν w_rest) = 0 := by
        rw [← map_sum, SLC.Spectral.sum_primaryPart fℂ w_rest, hqC_w]
      have hind := (iSupIndep_iff_finsetSum_eq_imp_eq fℂ.maxGenEigenspace).mp
        fℂ.independent_maxGenEigenspace (SLC.Spectral.primarySupport fℂ w_rest)
        (fun ν => Polynomial.aeval fℂ qC (SLC.Spectral.primaryPart fℂ ν w_rest))
        (fun _ => 0) (fun ν hν => ⟨hmem_sp ν hν, Submodule.zero_mem _⟩) (by simpa using hsum_q)
      by_cases hrs : (r : ℂ) ∈ SLC.Spectral.primarySupport fℂ w_rest
      · exact hind (r : ℂ) hrs
      · rw [SLC.Spectral.primaryPart_eq_zero_of_notMem fℂ hrs, map_zero]
    rw [hshift_prim, map_zero, zero_add, hqC_prim, map_zero] at h1
    exact h1.symm
  have hpℂ_prim : SLC.Spectral.primaryPart fℂ (r : ℂ) vℂ = pℂ := by
    rw [← hsplit, map_add, hw_prim, add_zero]
    have hsum_p : pℂ = ∑ ν ∈ ({(r : ℂ)} : Finset ℂ), if ν = (r : ℂ) then pℂ else 0 := by simp
    have huniq := (SLC.Spectral.primaryPart_unique fℂ (s := {(r : ℂ)})
      (q := fun ν => if ν = (r : ℂ) then pℂ else 0) hsum_p
      (fun ν hν => by simp only [Finset.mem_singleton.mp hν, ↓reduceIte]; exact hpℂ_mem)).1
    simpa using (huniq (r : ℂ) (Finset.mem_singleton_self _)).symm
  let Q_C := vC * qC
  let Q_poly : ℝ[X] := ∑ k ∈ Finset.range (Q_C.natDegree + 1),
    Polynomial.C (Q_C.coeff k).re * Polynomial.X ^ k
  have him_k : ∀ k (j : Fin n), ((fℂ ^ k) vℂ j).im = 0 := by
    intro k
    induction k with
    | zero => intro j; simp [vℂ, SLC.Spectral.realVec]
    | succ k ihk =>
      intro j
      rw [pow_succ', Module.End.mul_apply]
      change (∑ b, (T j b : ℂ) * (fℂ ^ k) vℂ b).im = 0
      rw [Complex.im_sum]
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [ihk b]
  have hpow_re : ∀ k (j : Fin n), ((fℂ ^ k) vℂ j).re =
      (((realUpdate fun i => T i) ^ k) (SLC.Transfer.up v) j) := by
    intro k
    induction k with
    | zero => intro j; simp [vℂ, SLC.Spectral.realVec, SLC.Transfer.up]
    | succ k ihk =>
      intro j
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply]
      change (∑ b, (T j b : ℂ) * (fℂ ^ k) vℂ b).re =
        ∑ b, (T j b : ℝ) * (((realUpdate fun i => T i) ^ k) (SLC.Transfer.up v) b)
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← ihk b]
      simp [Complex.mul_re, Complex.intCast_im]
  refine ⟨Q_poly, ?_⟩
  ext i
  rw [hpℂ_prim]
  dsimp only [pℂ, Q_C]
  have haeval_C : Polynomial.aeval fℂ Q_C vℂ i =
      ∑ k ∈ Finset.range (Q_C.natDegree + 1), Q_C.coeff k * ((fℂ ^ k) vℂ i) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _)]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Module.End.one_apply, smul_eq_mul, Finset.sum_apply, Pi.smul_apply]
  have haeval_R : Polynomial.aeval (realUpdate fun i => T i) Q_poly (SLC.Transfer.up v) i =
      ∑ k ∈ Finset.range (Q_C.natDegree + 1),
        (Q_C.coeff k).re * (((realUpdate fun i => T i) ^ k) (SLC.Transfer.up v) i) := by
    dsimp only [Q_poly]
    rw [map_sum, LinearMap.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.algebraMap_eq_smul_one,
      Module.End.mul_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul]
  rw [haeval_C, haeval_R, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.mul_re, him_k k i, mul_zero, sub_zero, hpow_re k i]

lemma cert_adapted_basis {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    {Φ_A Φ_F U_AF V_AF : ℤ[X]} {c_AF : ℕ}
    (hM_bd : ∀ i j, (M_mat i j).natAbs ≤ 2 ^ matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hΦA_m : Φ_A.Monic) (hΦF_m : Φ_F.Monic)
    (hprod : Φ_A * Φ_F = M_mat.charpoly)
    (hcAF_pos : 0 < c_AF) (hbezAF : Φ_A * U_AF + Φ_F * V_AF = Polynomial.C (c_AF : ℤ))
    (hA_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_A = 0 → μ = 0 ∨ μ ^ universalPeriod n = 1)
    (hF_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_F = 0 → μ ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ ^ m ≠ 1)
    (hΦA_deg : Φ_A.natDegree ≤ n) (hΦF_deg : Φ_F.natDegree ≤ n)
    (hΦA_coeff : ∀ k, (Φ_A.coeff k).natAbs ≤ 2 ^ cycFactorWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hΦF_coeff : ∀ k, (Φ_F.coeff k).natAbs ≤ 2 ^ cycFactorWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (σ_isE : Fin r → Bool) (ψ : Fin r → ℤ[X])
    (hψ_deg : ∀ j, (ψ j).natDegree ≤ n)
    (hψ_coeff : ∀ j k, ((ψ j).coeff k).natAbs ≤ 2 ^ cycFactorWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (v₀ : QVec n) (hv₀_F : v₀ ∈ subspaceF M_mat)
    (hv₀_Z : ∀ j : Fin r, σ_isE j = false → ∀ t : ℕ,
      (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ (T_Q M_mat ^ t) v₀ = 0)
    (hv₀_E : ∀ j : Fin r, σ_isE j = true → ∀ t : ℕ,
      (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ (T_Q M_mat ^ t)
        (Polynomial.aeval (T_Q M_mat) ((ψ j).map (algebraMap ℤ ℚ)) v₀) = 0) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    ∃ (d_A d_V k_F : ℕ) (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ),
      d_A + d_V + k_F = n ∧
      0 < c_C ∧
      C_bas * C_inv = (c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) ∧
      (∀ i j, (C_bas i j).natAbs ≤ 2 ^ kerSubspaceWidthPoly.eval L) ∧
      c_C ≤ 2 ^ basisInvWidthPoly.eval L ∧
      (∀ i j, (C_inv i j).natAbs ≤ 2 ^ basisInvWidthPoly.eval L) ∧
      (∀ k : Fin n, k.val < d_A → intPolyEvalMatVec M_mat Φ_A (fun i => C_bas i k) = 0) ∧
      (∀ k : Fin n, d_A ≤ k.val → intPolyEvalMatVec M_mat Φ_F (fun i => C_bas i k) = 0) ∧
      (∀ i j : Fin n, d_A ≤ j.val → j.val < d_A + d_V → (i.val < d_A ∨ d_A + d_V ≤ i.val) →
        (C_inv * M_mat * C_bas) i j = 0) ∧
      (∀ j : Fin r, σ_isE j = false → ∀ k : Fin n, d_A ≤ k.val → k.val < d_A + d_V →
        (∑ i : Fin n, certGuardRow P M_mat j i * C_bas i k) = 0) ∧
      (∀ j : Fin r, σ_isE j = true → ∀ k : Fin n, d_A ≤ k.val → k.val < d_A + d_V → ∀ t : Fin n,
        (∑ i : Fin n, certGuardRow P M_mat j i * ((M_mat ^ t.val) *ᵥ
          intPolyEvalMatVec M_mat (ψ j) (fun i0 => C_bas i0 k)) i) = 0) ∧
      (let V_sub : Submodule ℚ (QVec n) := Submodule.span ℚ (Set.range fun k : Fin d_V => fun i =>
        (if hk : d_A + k.val < n then (C_bas i ⟨d_A + k.val, hk⟩ : ℚ) else 0))
       v₀ ∈ V_sub ∧ V_sub ≤ subspaceF M_mat ∧ (∀ v ∈ V_sub, T_Q M_mat v ∈ V_sub)) := by
  classical
  intro L
  have hL_pos : 1 ≤ L := encodePackedRows_length_pos P
  have hconv := Decision.encodePackedRows_converse_bounds P
  have hn_L : n ≤ L := hconv.1
  have hr_L : r ≤ L := hconv.2.1
  have hP_ht : IntegerHull.Box.Height P (2 ^ L) := hconv.2.2.2.1
  set M_W := matrixWidthPoly.eval L
  set C_W := cycFactorWidthPoly.eval L
  have h_CW_ge : 2 * L ^ 5 + 10000 ≤ C_W := by
    have h_in_pos : 6 ≤ inputBitsPoly.eval L := by
      unfold inputBitsPoly
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL_pos
      have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL_pos
      nlinarith
    have h_M_ge : L ^ 2 + 400 ≤ M_W := by
      dsimp only [M_W]
      unfold matrixWidthPoly edgeBitsPoly rayExponentPoly
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one]
      nlinarith
    dsimp only [C_W]
    unfold cycFactorWidthPoly charpolyWidthPoly
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    change 2 * L ^ 5 + 10000 ≤ L * (((L + M_W + 1) ^ 2 + (L + M_W) * (L + M_W + 2)) + 2) + L
    have hL2 : L ≤ L ^ 2 := by nlinarith
    have h_sq1 : (L ^ 2 + 400) ^ 2 ≤ (L + M_W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h_sq2 : L * (L ^ 2 + 400) ^ 2 ≤ L * (L + M_W) ^ 2 := Nat.mul_le_mul_left L h_sq1
    nlinarith
  have hpow_M : ∀ (k : ℕ) (a b : Fin n), ((M_mat ^ k) a b).natAbs ≤ 2 ^ (k * (L + M_W)) := by
    intro k
    induction k with
    | zero =>
      intro a b
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> simp
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      refine (Int.natAbs_sum_le _ _).trans ?_
      calc ∑ c : Fin n, ((M_mat ^ k) a c * M_mat c b).natAbs
          ≤ ∑ _c : Fin n, 2 ^ (k * (L + M_W)) * 2 ^ M_W := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [Int.natAbs_mul]
            exact Nat.mul_le_mul (ih a c) (hM_bd c b)
        _ = n * (2 ^ (k * (L + M_W)) * 2 ^ M_W) := by simp
        _ ≤ 2 ^ L * (2 ^ (k * (L + M_W)) * 2 ^ M_W) :=
            Nat.mul_le_mul_right _ (hn_L.trans Nat.lt_two_pow_self.le)
        _ = 2 ^ ((k + 1) * (L + M_W)) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hG_bd : ∀ j i, (certGuardRow P M_mat j i).natAbs ≤ 2 ^ (L + L * (L + M_W) + 2) := by
    intro j i
    dsimp only [certGuardRow]
    refine (Int.natAbs_add_le _ _).trans ?_
    have hA : (P.A j i).natAbs ≤ 2 ^ L := (hP_ht j).2.1 i
    have hsum : (∑ k : Fin n, P.B j k * M_mat k i).natAbs ≤ 2 ^ (2 * L + M_W) := by
      refine (Int.natAbs_sum_le _ _).trans ?_
      calc ∑ k : Fin n, (P.B j k * M_mat k i).natAbs
          ≤ ∑ _k : Fin n, 2 ^ L * 2 ^ M_W := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Int.natAbs_mul]
            exact Nat.mul_le_mul ((hP_ht j).2.2 k) (hM_bd k i)
        _ = n * (2 ^ L * 2 ^ M_W) := by simp
        _ ≤ 2 ^ L * (2 ^ L * 2 ^ M_W) := Nat.mul_le_mul_right _ (hn_L.trans Nat.lt_two_pow_self.le)
        _ = 2 ^ (2 * L + M_W) := by rw [← pow_add, ← pow_add]; congr 1; ring
    have hL_pow : 2 ^ L ≤ 2 ^ (L + L * (L + M_W) + 1) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hS_pow : 2 ^ (2 * L + M_W) ≤ 2 ^ (L + L * (L + M_W) + 1) := by
      refine Nat.pow_le_pow_right (by decide) ?_
      have : L + M_W ≤ L * (L + M_W) := Nat.le_mul_of_pos_left _ hL_pos
      omega
    calc (P.A j i).natAbs + (∑ k : Fin n, P.B j k * M_mat k i).natAbs
        ≤ 2 ^ (L + L * (L + M_W) + 1) + 2 ^ (L + L * (L + M_W) + 1) :=
          Nat.add_le_add (hA.trans hL_pow) (hsum.trans hS_pow)
      _ = 2 ^ (L + L * (L + M_W) + 2) := by rw [← two_mul, ← pow_succ']
  let intPolyMat (f : ℤ[X]) : Matrix (Fin n) (Fin n) ℤ :=
    ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k • (M_mat ^ k)
  have hintPolyMat_apply : ∀ (f : ℤ[X]) (i j : Fin n),
      intPolyMat f i j = ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * (M_mat ^ k) i j := by
    intro f i j
    dsimp only [intPolyMat]
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => rfl
  have hintPolyMat_mulVec : ∀ (f : ℤ[X]) (v : Fin n → ℤ),
      (intPolyMat f) *ᵥ v = intPolyEvalMatVec M_mat f v := by
    intro f v
    ext i
    simp only [intPolyEvalMatVec, Matrix.mulVec, dotProduct, hintPolyMat_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have hintPolyMat_eq : ∀ (f : ℤ[X]) (v : QVec n),
      ((intPolyMat f).map (Int.castRingHom ℚ)) *ᵥ v =
        Polynomial.aeval (T_Q M_mat) (f.map (algebraMap ℤ ℚ)) v := by
    intro f v
    have hpow_Q : ∀ (k : ℕ) (a : Fin n),
        ((M_mat ^ k).map (Int.castRingHom ℚ) *ᵥ v) a = (T_Q M_mat ^ k) v a := by
      intro k
      induction k with
      | zero => intro a; simp [Matrix.mulVec_one]
      | succ k ihk =>
        intro a
        rw [pow_succ', pow_succ', Module.End.mul_apply, Matrix.map_mul, ← Matrix.mulVec_mulVec]
        change ∑ b, (M_mat a b : ℚ) * ((M_mat ^ k).map (Int.castRingHom ℚ) *ᵥ v) b =
          ∑ b, (M_mat a b : ℚ) * ((T_Q M_mat ^ k) v b)
        refine Finset.sum_congr rfl fun b _ => by rw [ihk b]
    ext i
    have hdeg : (f.map (algebraMap ℤ ℚ)).natDegree ≤ f.natDegree := Polynomial.natDegree_map_le
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hdeg)]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, hintPolyMat_apply,
      Int.cast_sum, Int.cast_mul, Finset.sum_mul, LinearMap.sum_apply, LinearMap.smul_apply,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_map, eq_intCast, ← hpow_Q k i]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  let B_sub := (L + 1) * (C_W + L * (L + M_W) + L + 2)
  have hintPolyMat_bd : ∀ {f : ℤ[X]}, f.natDegree ≤ n → (∀ k, (f.coeff k).natAbs ≤ 2 ^ C_W) →
      ∀ i j, (intPolyMat f i j).natAbs ≤ 2 ^ (C_W + L * (L + M_W) + L + 1) := by
    intro f hf_deg hf_coeff i j
    rw [hintPolyMat_apply]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (f.natDegree + 1), (f.coeff k * (M_mat ^ k) i j).natAbs
        ≤ ∑ _k ∈ Finset.range (f.natDegree + 1), 2 ^ C_W * 2 ^ (L * (L + M_W)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_le : k ≤ L := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (hf_deg.trans hn_L)
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hf_coeff k)
            ((hpow_M k i j).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hk_le)))
      _ = (f.natDegree + 1) * (2 ^ C_W * 2 ^ (L * (L + M_W))) := by simp
      _ ≤ 2 ^ (L + 1) * (2 ^ C_W * 2 ^ (L * (L + M_W))) :=
          Nat.mul_le_mul_right _ ((Nat.add_le_add_right (hf_deg.trans hn_L) 1).trans Nat.lt_two_pow_self.le)
      _ = 2 ^ (C_W + L * (L + M_W) + L + 1) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hΦA_bd : ∀ i j, (intPolyMat Φ_A i j).natAbs ≤ 2 ^ B_sub := fun i j =>
    (hintPolyMat_bd hΦA_deg hΦA_coeff i j).trans (Nat.pow_le_pow_right (by decide) (by
      calc C_W + L * (L + M_W) + L + 1
          ≤ C_W + L * (L + M_W) + L + 2 := by omega
        _ ≤ (L + 1) * (C_W + L * (L + M_W) + L + 2) := Nat.le_mul_of_pos_left _ (Nat.succ_pos L)))
  have hΦF_bd : ∀ i j, (intPolyMat Φ_F i j).natAbs ≤ 2 ^ B_sub := fun i j =>
    (hintPolyMat_bd hΦF_deg hΦF_coeff i j).trans (Nat.pow_le_pow_right (by decide) (by
      calc C_W + L * (L + M_W) + L + 1
          ≤ C_W + L * (L + M_W) + L + 2 := by omega
        _ ≤ (L + 1) * (C_W + L * (L + M_W) + L + 2) := Nat.le_mul_of_pos_left _ (Nat.succ_pos L)))
  let M_V : Matrix (Fin n ⊕ (Fin r × Fin n)) (Fin n) ℤ := fun row col =>
    match row with
    | .inl i => intPolyMat Φ_F i col
    | .inr (j, t) =>
      if σ_isE j = false then
        ∑ i : Fin n, certGuardRow P M_mat j i * (M_mat ^ t.val) i col
      else
        ∑ i : Fin n, certGuardRow P M_mat j i *
          ∑ i0 : Fin n, (M_mat ^ t.val) i i0 * intPolyMat (ψ j) i0 col
  have hMV_bd : ∀ row col, (M_V row col).natAbs ≤ 2 ^ B_sub := by
    intro row col
    rcases row with i | ⟨j, t⟩
    · exact hΦF_bd i col
    · dsimp only [M_V]
      have hLM : L + M_W ≤ C_W := by
        dsimp only [C_W]
        unfold cycFactorWidthPoly charpolyWidthPoly
        simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_C, Polynomial.eval_X]
        change L + M_W ≤ L * (((L + M_W + 1) ^ 2 + (L + M_W) * (L + M_W + 2)) + 2) + L
        nlinarith
      have hLM_prod : 3 * L * (L + M_W) + 4 * L + 5 ≤ L * C_W := by
        have h1 : (L + M_W) ^ 2 ≤ C_W := by
          dsimp only [C_W]
          unfold cycFactorWidthPoly charpolyWidthPoly
          simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_C, Polynomial.eval_X]
          change (L + M_W) ^ 2 ≤ L * (((L + M_W + 1) ^ 2 + (L + M_W) * (L + M_W + 2)) + 2) + L
          nlinarith
        have hL_CW : L ≤ L * C_W := Nat.le_mul_of_pos_right L (by omega)
        have hL_sq : L * (L + M_W) ≤ L * C_W := Nat.mul_le_mul_left L (by nlinarith)
        have h4L : 4 * L + 5 ≤ 4 * L ^ 5 + 5 := by
          have : L ≤ L ^ 5 := Nat.le_self_pow (by decide) L; omega
        nlinarith
      have hLM_prod' : 3 * (L * (L + M_W)) + 4 * L + 5 ≤ L * C_W := by
        simpa only [mul_assoc] using hLM_prod
      have hBsub_ge : L * C_W + C_W ≤ B_sub := by
        dsimp only [B_sub]
        have hLC : L * C_W + C_W = (L + 1) * C_W := by ring
        rw [hLC]
        exact Nat.mul_le_mul_left (L + 1) (by omega)
      split_ifs
      · refine (Int.natAbs_sum_le _ _).trans ?_
        calc ∑ i : Fin n, (certGuardRow P M_mat j i * (M_mat ^ t.val) i col).natAbs
            ≤ ∑ _i : Fin n, 2 ^ (L + L * (L + M_W) + 2) * 2 ^ (L * (L + M_W)) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [Int.natAbs_mul]
              exact Nat.mul_le_mul (hG_bd j i)
                ((hpow_M t.val i col).trans (Nat.pow_le_pow_right (by decide)
                  (Nat.mul_le_mul_right _ (t.isLt.le.trans hn_L))))
          _ = n * (2 ^ (L + L * (L + M_W) + 2) * 2 ^ (L * (L + M_W))) := by simp
          _ ≤ 2 ^ L * (2 ^ (L + L * (L + M_W) + 2) * 2 ^ (L * (L + M_W))) :=
              Nat.mul_le_mul_right _ (hn_L.trans Nat.lt_two_pow_self.le)
          _ ≤ 2 ^ B_sub := by
              rw [← pow_add, ← pow_add]
              refine Nat.pow_le_pow_right (by decide) ?_
              omega
      · refine (Int.natAbs_sum_le _ _).trans ?_
        calc ∑ i : Fin n, (certGuardRow P M_mat j i *
                ∑ i0 : Fin n, (M_mat ^ t.val) i i0 * intPolyMat (ψ j) i0 col).natAbs
            ≤ ∑ _i : Fin n, 2 ^ (L + L * (L + M_W) + 2) *
                (2 ^ L * (2 ^ (L * (L + M_W)) * 2 ^ (C_W + L * (L + M_W) + L + 1))) := by
              refine Finset.sum_le_sum fun i _ => ?_
              rw [Int.natAbs_mul]
              refine Nat.mul_le_mul (hG_bd j i) ?_
              refine (Int.natAbs_sum_le _ _).trans ?_
              calc ∑ i0 : Fin n, ((M_mat ^ t.val) i i0 * intPolyMat (ψ j) i0 col).natAbs
                  ≤ ∑ _i0 : Fin n, 2 ^ (L * (L + M_W)) * 2 ^ (C_W + L * (L + M_W) + L + 1) := by
                    refine Finset.sum_le_sum fun i0 _ => ?_
                    rw [Int.natAbs_mul]
                    exact Nat.mul_le_mul
                      ((hpow_M t.val i i0).trans (Nat.pow_le_pow_right (by decide)
                        (Nat.mul_le_mul_right _ (t.isLt.le.trans hn_L))))
                      (hintPolyMat_bd (hψ_deg j) (hψ_coeff j) i0 col)
                _ = n * (2 ^ (L * (L + M_W)) * 2 ^ (C_W + L * (L + M_W) + L + 1)) := by simp
                _ ≤ 2 ^ L * (2 ^ (L * (L + M_W)) * 2 ^ (C_W + L * (L + M_W) + L + 1)) :=
                    Nat.mul_le_mul_right _ (hn_L.trans Nat.lt_two_pow_self.le)
          _ = n * (2 ^ (L + L * (L + M_W) + 2) *
                (2 ^ L * (2 ^ (L * (L + M_W)) * 2 ^ (C_W + L * (L + M_W) + L + 1)))) := by simp
          _ ≤ 2 ^ L * (2 ^ (L + L * (L + M_W) + 2) *
                (2 ^ L * (2 ^ (L * (L + M_W)) * 2 ^ (C_W + L * (L + M_W) + L + 1)))) :=
              Nat.mul_le_mul_right _ (hn_L.trans Nat.lt_two_pow_self.le)
          _ ≤ 2 ^ B_sub := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
              refine Nat.pow_le_pow_right (by decide) ?_
              omega
  let e_row : (Fin n ⊕ (Fin r × Fin n)) ≃ Fin (n + r * n) :=
    (Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finSumFinEquiv
  let M_V' : Matrix (Fin (n + r * n)) (Fin n) ℤ := fun a b => M_V (e_row.symm a) b
  have hMV'_bd : ∀ a b, (M_V' a b).natAbs ≤ 2 ^ B_sub := fun a b => hMV_bd _ _
  obtain ⟨v_A, hvA_ker, hvA_li, hvA_bd⟩ := int_ker_basis_bound (intPolyMat Φ_A) hΦA_bd
  obtain ⟨v_F, hvF_ker, hvF_li, hvF_bd⟩ := int_ker_basis_bound (intPolyMat Φ_F) hΦF_bd
  obtain ⟨v_V, hvV_ker, hvV_li, hvV_bd⟩ := int_ker_basis_bound M_V' hMV'_bd
  obtain ⟨hkerA, hkerF⟩ := ker_phi_eq_subspaceA_F M_mat hcAF_pos hΦA_m hΦF_m hprod hbezAF hA_roots hF_roots
  have hspan_ker : ∀ {k : ℕ} (M : Matrix (Fin k) (Fin n) ℤ) (v : Fin (Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin (M.map (Int.castRingHom ℚ))))) → Fin n → ℤ),
      (∀ l, (fun j => (v l j : ℚ)) ∈ LinearMap.ker (Matrix.mulVecLin (M.map (Int.castRingHom ℚ)))) →
      LinearIndependent ℚ (fun l j => (v l j : ℚ)) →
      Submodule.span ℚ (Set.range fun l j => (v l j : ℚ)) =
        LinearMap.ker (Matrix.mulVecLin (M.map (Int.castRingHom ℚ))) := by
    intro k M v hv_ker hv_li
    let K := LinearMap.ker (Matrix.mulVecLin (M.map (Int.castRingHom ℚ)))
    let S := Submodule.span ℚ (Set.range fun l j => (v l j : ℚ))
    have hS_le : S ≤ K := Submodule.span_le.mpr (by rintro _ ⟨l, rfl⟩; exact hv_ker l)
    have hrank_S : Module.finrank ℚ S = Module.finrank ℚ K := by
      rw [finrank_span_eq_card hv_li, Fintype.card_fin]
    exact Submodule.eq_of_le_of_finrank_eq hS_le hrank_S
  have hker_mat_eq : ∀ f : ℤ[X],
      LinearMap.ker (Matrix.mulVecLin ((intPolyMat f).map (Int.castRingHom ℚ))) =
        LinearMap.ker (Polynomial.aeval (T_Q M_mat) (f.map (algebraMap ℤ ℚ))) := fun f => by
    ext v; rw [LinearMap.mem_ker, LinearMap.mem_ker, Matrix.mulVecLin_apply, hintPolyMat_eq]
  have hvA_mem : ∀ l, (fun j => (v_A l j : ℚ)) ∈ subspaceA M_mat := by
    intro l
    rw [← hkerA, LinearMap.mem_ker, ← hintPolyMat_eq]
    exact hvA_ker l
  have hvA_span : Submodule.span ℚ (Set.range fun l j => (v_A l j : ℚ)) = subspaceA M_mat := by
    rw [← hkerA, ← hker_mat_eq]
    exact hspan_ker (intPolyMat Φ_A) v_A hvA_ker hvA_li
  have hvF_mem : ∀ l, (fun j => (v_F l j : ℚ)) ∈ subspaceF M_mat := by
    intro l
    rw [← hkerF, LinearMap.mem_ker, ← hintPolyMat_eq]
    exact hvF_ker l
  have hvF_span : Submodule.span ℚ (Set.range fun l j => (v_F l j : ℚ)) = subspaceF M_mat := by
    rw [← hkerF, ← hker_mat_eq]
    exact hspan_ker (intPolyMat Φ_F) v_F hvF_ker hvF_li
  let V_sub := LinearMap.ker (Matrix.mulVecLin (M_V'.map (Int.castRingHom ℚ)))
  have hVF : V_sub ≤ subspaceF M_mat := by
    intro w hw
    rw [← hkerF, LinearMap.mem_ker, ← hintPolyMat_eq]
    rw [LinearMap.mem_ker] at hw
    ext i
    have hrow := congrFun hw (e_row (.inl i))
    simpa [M_V', M_V, Matrix.mulVec, dotProduct] using hrow
  have hvV_span : Submodule.span ℚ (Set.range fun l j => (v_V l j : ℚ)) = V_sub :=
    hspan_ker M_V' v_V hvV_ker hvV_li
  let B_kb := kerSubspaceWidthPoly.eval L
  have hk_le_A : n + n + B_sub ≤ L * (2 * L + 1) + L + B_sub := by nlinarith
  have hk_le_V : (n + r * n) + n + B_sub ≤ L * (2 * L + 1) + L + B_sub := by nlinarith
  have h_eq_KB : kerBasisWidthPoly.eval (L * (2 * L + 1) + L + B_sub) = B_kb := by
    dsimp only [B_kb, kerSubspaceWidthPoly, B_sub, C_W, M_W]
    rw [Polynomial.eval_comp]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hbdA' : ∀ l j, (v_A l j).natAbs ≤ 2 ^ B_kb := fun l j =>
    (hvA_bd l j).trans (Nat.pow_le_pow_right (by decide) ((kerBasisWidthPoly_mono hk_le_A).trans h_eq_KB.le))
  have hbdF' : ∀ l j, (v_F l j).natAbs ≤ 2 ^ B_kb := fun l j =>
    (hvF_bd l j).trans (Nat.pow_le_pow_right (by decide) ((kerBasisWidthPoly_mono hk_le_A).trans h_eq_KB.le))
  have hbdV' : ∀ l j, (v_V l j).natAbs ≤ 2 ^ B_kb := fun l j =>
    (hvV_bd l j).trans (Nat.pow_le_pow_right (by decide) ((kerBasisWidthPoly_mono hk_le_V).trans h_eq_KB.le))
  obtain ⟨hd_le, C_bas, C_inv, c_C, hcC_pos, hC_mul, hbasA_col, hbasV_col, hbasF_all,
    hCbas_bd, hcC_bd, hCinv_bd⟩ :=
    basis_complement_from_gens M_mat V_sub hVF v_A hvA_mem hvA_li hvA_span
      v_V hvV_ker hvV_li hvV_span v_F hvF_mem hvF_span hbdA' hbdV' hbdF'
  let d_A := Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin ((intPolyMat Φ_A).map (Int.castRingHom ℚ))))
  let d_V := Module.finrank ℚ V_sub
  let k_F := n - d_A - d_V
  have hVinv : ∀ v ∈ V_sub, T_Q M_mat v ∈ V_sub := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    ext a
    let row := e_row.symm a
    change (M_V'.map (Int.castRingHom ℚ) *ᵥ T_Q M_mat v) a = 0
    have heq_row : (M_V'.map (Int.castRingHom ℚ) *ᵥ T_Q M_mat v) a =
        (fun c => (M_V row c : ℚ)) ⬝ᵥ T_Q M_mat v := rfl
    rw [heq_row]
    rcases row with i | ⟨j, t⟩
    · have hvF : Polynomial.aeval (T_Q M_mat) (Φ_F.map (algebraMap ℤ ℚ)) v = 0 := by
        rw [← hintPolyMat_eq]
        ext i0
        have hr0 := congrFun hv (e_row (.inl i0))
        simpa [M_V', M_V, Matrix.mulVec, dotProduct] using hr0
      have hcomm : Polynomial.aeval (T_Q M_mat) (Φ_F.map (algebraMap ℤ ℚ)) (T_Q M_mat v) = 0 := by
        have h1 : Commute (Polynomial.aeval (T_Q M_mat) (Φ_F.map (algebraMap ℤ ℚ))) (T_Q M_mat) := by
          rw [Commute, SemiconjBy]
          conv_lhs => arg 2; rw [← Polynomial.aeval_X (R := ℚ) (T_Q M_mat)]
          conv_rhs => arg 1; rw [← Polynomial.aeval_X (R := ℚ) (T_Q M_mat)]
          rw [← map_mul, ← map_mul, mul_comm]
        rw [← Module.End.mul_apply, h1.eq, Module.End.mul_apply, hvF, map_zero]
      rw [← hintPolyMat_eq] at hcomm
      have := congrFun hcomm i
      simpa [M_V, Matrix.mulVec, dotProduct] using this
    · dsimp only [M_V]
      have hrow_all : ∀ s0 : Fin n, (fun c => (M_V (Sum.inr (j, s0)) c : ℚ)) ⬝ᵥ v = 0 := fun s0 => by
        have hr0 := congrFun hv (e_row (Sum.inr (j, s0)))
        simpa [M_V', Matrix.mulVec, dotProduct] using hr0
      have hpow_Q : ∀ (s0 : ℕ) (w : QVec n),
          ((M_mat ^ s0).map (Int.castRingHom ℚ) *ᵥ w) = (T_Q M_mat ^ s0) w := by
        intro s0 w
        induction s0 with
        | zero => simp [Matrix.mulVec_one]
        | succ s0 ihs =>
          ext a0
          rw [pow_succ', pow_succ', Module.End.mul_apply, Matrix.map_mul, ← Matrix.mulVec_mulVec]
          change ∑ b, (M_mat a0 b : ℚ) * ((M_mat ^ s0).map (Int.castRingHom ℚ) *ᵥ w) b =
            ∑ b, (M_mat a0 b : ℚ) * ((T_Q M_mat ^ s0) w b)
          refine Finset.sum_congr rfl fun b _ => by rw [ihs]
      split_ifs with hE
      · have hinit : ∀ s0 : Fin n, (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ (T_Q M_mat ^ s0.val) v = 0 := by
          intro s0
          have h0 := hrow_all s0
          dsimp only [M_V] at h0
          simp only [hE, ↓reduceIte, dotProduct, Int.cast_sum, Int.cast_mul, Finset.sum_mul] at h0
          rw [← hpow_Q s0.val v]
          simp only [dotProduct, Matrix.map_apply, eq_intCast, Matrix.mulVec, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring).trans h0
        have hall := cayley_hamilton_ann_all M_mat (fun i => (certGuardRow P M_mat j i : ℚ)) v hinit (t.val + 1)
        rw [pow_succ, Module.End.mul_apply, ← hpow_Q t.val (T_Q M_mat v)] at hall
        simp only [dotProduct, Matrix.map_apply, eq_intCast, Matrix.mulVec, Int.cast_sum, Int.cast_mul,
          Finset.sum_mul, Finset.mul_sum] at hall ⊢
        rw [Finset.sum_comm]
        exact (Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring).trans hall
      · have hj_true : σ_isE j = true := Bool.eq_true_of_not_eq_false hE
        have hinit : ∀ s0 : Fin n,
            (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ
              (T_Q M_mat ^ s0.val) (Polynomial.aeval (T_Q M_mat) ((ψ j).map (algebraMap ℤ ℚ)) v) = 0 := by
          intro s0
          have h0 := hrow_all s0
          dsimp only [M_V] at h0
          simp only [hj_true, Bool.true_eq_false, ↓reduceIte, dotProduct, Int.cast_sum, Int.cast_mul,
            Finset.sum_mul, Finset.mul_sum] at h0
          rw [← hintPolyMat_eq (ψ j) v, ← hpow_Q s0.val]
          simp only [dotProduct, Matrix.map_apply, eq_intCast, Matrix.mulVec, Finset.mul_sum]
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine (Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun i0 _ => by ring).trans h0
        have hall := cayley_hamilton_ann_all M_mat (fun i => (certGuardRow P M_mat j i : ℚ))
          (Polynomial.aeval (T_Q M_mat) ((ψ j).map (algebraMap ℤ ℚ)) v) hinit (t.val + 1)
        have hcomm : Polynomial.aeval (T_Q M_mat) ((ψ j).map (algebraMap ℤ ℚ)) (T_Q M_mat v) =
            T_Q M_mat (Polynomial.aeval (T_Q M_mat) ((ψ j).map (algebraMap ℤ ℚ)) v) := by
          have h1 : Commute (Polynomial.aeval (T_Q M_mat) ((ψ j).map (algebraMap ℤ ℚ))) (T_Q M_mat) := by
            rw [Commute, SemiconjBy]
            conv_lhs => arg 2; rw [← Polynomial.aeval_X (R := ℚ) (T_Q M_mat)]
            conv_rhs => arg 1; rw [← Polynomial.aeval_X (R := ℚ) (T_Q M_mat)]
            rw [← map_mul, ← map_mul, mul_comm]
          exact congrFun (congrArg DFunLike.coe h1.eq) v
        rw [pow_succ, Module.End.mul_apply, ← hcomm, ← hintPolyMat_eq (ψ j) (T_Q M_mat v), ← hpow_Q t.val] at hall
        simp only [dotProduct, Matrix.map_apply, eq_intCast, Matrix.mulVec, Int.cast_sum, Int.cast_mul,
          Finset.sum_mul, Finset.mul_sum] at hall ⊢
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i0 _ =>
          Finset.sum_congr rfl fun c _ => by ring).trans hall
  refine ⟨d_A, d_V, k_F, C_bas, C_inv, c_C, by dsimp only [d_A, d_V, k_F, V_sub] at *; omega,
    hcC_pos, hC_mul, hCbas_bd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hcC_bd.trans (Nat.pow_le_pow_right (by decide) (by
      unfold basisInvWidthPoly; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]; have : n ≤ L := hn_L; nlinarith))
  · exact fun i j => (hCinv_bd i j).trans (Nat.pow_le_pow_right (by decide) (by
      unfold basisInvWidthPoly; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]; have : n ≤ L := hn_L; nlinarith))
  · intro k hk
    ext i
    apply Int.cast_injective (α := ℚ)
    have hq : (fun a => (intPolyEvalMatVec M_mat Φ_A (fun i0 => C_bas i0 k) a : ℚ)) = 0 := by
      rw [intPolyEvalMatVec_eq, hbasA_col k hk]
      have hv : (fun i0 => (v_A ⟨k.val, hk⟩ i0 : ℚ)) ∈ subspaceA M_mat := hvA_mem _
      rw [← hkerA, LinearMap.mem_ker] at hv
      exact hv
    simpa using congrFun hq i
  · intro k hk
    ext i
    apply Int.cast_injective (α := ℚ)
    have hq : (fun a => (intPolyEvalMatVec M_mat Φ_F (fun i0 => C_bas i0 k) a : ℚ)) = 0 := by
      rw [intPolyEvalMatVec_eq]
      have hv := hbasF_all k hk
      rw [← hkerF, LinearMap.mem_ker] at hv
      exact hv
    simpa using congrFun hq i
  · intro i j hj1 hj2 hi
    apply Int.cast_injective (α := ℚ)
    have hj_mem : (fun r0 => (C_bas r0 j : ℚ)) ∈ V_sub := by
      rw [hbasV_col j hj1 hj2]
      exact hvV_ker _
    have hTj : T_Q M_mat (fun r0 => (C_bas r0 j : ℚ)) ∈ V_sub := hVinv _ hj_mem
    rw [← hvV_span] at hTj
    have hT_span : T_Q M_mat (fun r0 => (C_bas r0 j : ℚ)) ∈
        Submodule.span ℚ (Set.range fun l : Fin d_V => fun r0 => (C_bas r0 ⟨d_A + l.val, by
          have hl_lt := l.isLt; dsimp only [d_A, d_V, V_sub] at *; omega⟩ : ℚ)) := by
      rw [hvV_span] at hTj
      rw [← hvV_span] at hTj
      rw [Submodule.mem_span_range_iff_exists_fun] at hTj ⊢
      obtain ⟨c, hc⟩ := hTj
      refine ⟨c, ?_⟩
      rw [← hc]
      refine Finset.sum_congr rfl fun l _ => ?_
      congr 1; ext r0
      have hl_lt : l.val < Module.finrank ℚ ↥(M_V'.map (Int.castRingHom ℚ)).mulVecLin.ker := l.isLt
      have hlt : d_A + l.val < n := by dsimp only [d_A] at *; omega
      have hcol := (hbasV_col ⟨d_A + l.val, hlt⟩ (by dsimp only [d_A]; omega)
        (by dsimp only [d_A]; exact Nat.add_lt_add_left hl_lt _)).symm
      have hidx : (⟨(⟨d_A + l.val, hlt⟩ : Fin n).val -
          Module.finrank ℚ ↥((intPolyMat Φ_A).map (Int.castRingHom ℚ)).mulVecLin.ker,
          by dsimp only [d_A]; omega⟩ :
          Fin (Module.finrank ℚ ↥(M_V'.map (Int.castRingHom ℚ)).mulVecLin.ker)) =
          l := Fin.ext (by simp [d_A])
      rw [hidx] at hcol
      exact (congrFun hcol r0).symm
    rw [Submodule.mem_span_range_iff_exists_fun] at hT_span
    obtain ⟨c, hc⟩ := hT_span
    have hMC_eq : (fun r0 => (((C_inv * M_mat * C_bas) i j : ℤ) : ℚ)) i =
        (∑ l : Fin d_V, c l * ((C_inv * C_bas) i ⟨d_A + l.val, by
          have hl_lt := l.isLt; dsimp only [d_A, d_V, V_sub] at *; omega⟩ : ℚ)) := by
      have hmul_c : ((C_inv * M_mat * C_bas) i j : ℚ) =
          ∑ r0 : Fin n, (C_inv i r0 : ℚ) * (T_Q M_mat (fun a => (C_bas a j : ℚ)) r0) := by
        rw [Matrix.mul_assoc, Matrix.mul_apply, Int.cast_sum]
        refine Finset.sum_congr rfl fun r0 _ => ?_
        rw [Int.cast_mul, Matrix.mul_apply, Int.cast_sum]
        congr 1
        simp only [T_Q, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast,
          Int.cast_mul]
      rw [hmul_c, ← hc]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Matrix.mul_apply, Int.cast_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r0 _ => by rw [Int.cast_mul]; ring
    have hCinvC : (C_inv * C_bas) = (c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
      let C_basQ := C_bas.map (Int.castRingHom ℚ)
      let C_invQ := C_inv.map (Int.castRingHom ℚ)
      have h1 : C_basQ * C_invQ = (c_C : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
        ext a b
        have hmul := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hC_mul a) b)
        simpa [C_basQ, C_invQ, Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] using hmul
      have hcne_q : (c_C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcC_pos.ne'
      let C_inv' := (c_C : ℚ)⁻¹ • C_invQ
      have h1_inv : C_basQ * C_inv' = 1 := by
        dsimp only [C_inv']
        rw [Matrix.mul_smul, h1, smul_smul, inv_mul_cancel₀ hcne_q, one_smul]
      have hdet : IsUnit C_basQ.det := by
        have hd := congrArg Matrix.det h1_inv
        rw [Matrix.det_mul, Matrix.det_one] at hd
        exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul (hd.trans_ne one_ne_zero))
      have hC_inv'_eq : C_inv' = C_basQ⁻¹ := by
        calc C_inv' = 1 * C_inv' := (Matrix.one_mul _).symm
          _ = (C_basQ⁻¹ * C_basQ) * C_inv' := by rw [Matrix.nonsing_inv_mul _ hdet]
          _ = C_basQ⁻¹ * (C_basQ * C_inv') := Matrix.mul_assoc _ _ _
          _ = C_basQ⁻¹ := by rw [h1_inv, Matrix.mul_one]
      have h2_inv : C_inv' * C_basQ = 1 := by rw [hC_inv'_eq, Matrix.nonsing_inv_mul _ hdet]
      have h2 : (C_inv * C_bas).map (Int.castRingHom ℚ) =
          (c_C : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
        have hmul := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => (c_C : ℚ) • M) h2_inv
        dsimp only [C_inv', C_invQ, C_basQ] at hmul
        rw [Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hcne_q, one_smul, ← Matrix.map_mul] at hmul
        exact hmul
      ext a b; apply Int.cast_injective (α := ℚ)
      simpa [Matrix.one_apply] using congrFun (congrFun h2 a) b
    rw [hCinvC] at hMC_eq
    have h0 : ∑ l : Fin d_V, c l * (((c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) i
        ⟨d_A + l.val, by
          have hl_lt : l.val < Module.finrank ℚ ↥(M_V'.map (Int.castRingHom ℚ)).mulVecLin.ker := by
            simpa only [d_V, V_sub] using l.isLt
          dsimp only [d_A] at *; omega⟩ : ℚ) = 0 := by
      refine Finset.sum_eq_zero fun l _ => ?_
      have hl_lt : l.val < Module.finrank ℚ ↥(M_V'.map (Int.castRingHom ℚ)).mulVecLin.ker := by
        simpa only [d_V, V_sub] using l.isLt
      have hlt : d_A + l.val < n := by dsimp only [d_A] at *; omega
      have hne : i ≠ ⟨d_A + l.val, hlt⟩ := by
        intro heq; have := congrArg Fin.val heq; simp only at this; omega
      simp [Matrix.one_apply, hne]
    rw [h0] at hMC_eq
    simpa using hMC_eq
  · intro j hj k hk1 hk2
    apply Int.cast_injective (α := ℚ)
    have hker_k : (M_V'.map (Int.castRingHom ℚ)) *ᵥ (fun i => (C_bas i k : ℚ)) = 0 := by
      rw [hbasV_col k hk1 hk2]
      exact hvV_ker _
    have h0 := congrFun hker_k (e_row (Sum.inr (j, ⟨0, by omega⟩)))
    have h0' : (fun c => (M_V (Sum.inr (j, ⟨0, by omega⟩)) c : ℚ)) ⬝ᵥ (fun i => (C_bas i k : ℚ)) = 0 := by
      simpa [M_V', Matrix.mulVec, dotProduct] using h0
    dsimp only [M_V] at h0'
    simp only [hj, ↓reduceIte] at h0'
    simpa [dotProduct, pow_zero, Matrix.one_apply, Int.cast_sum, Int.cast_mul] using h0'
  · intro j hj k hk1 hk2 t
    apply Int.cast_injective (α := ℚ)
    have hker_k : (M_V'.map (Int.castRingHom ℚ)) *ᵥ (fun i => (C_bas i k : ℚ)) = 0 := by
      rw [hbasV_col k hk1 hk2]
      exact hvV_ker _
    have h0 := congrFun hker_k (e_row (Sum.inr (j, t)))
    have h0' : (fun c => (M_V (Sum.inr (j, t)) c : ℚ)) ⬝ᵥ (fun i => (C_bas i k : ℚ)) = 0 := by
      simpa [M_V', Matrix.mulVec, dotProduct] using h0
    dsimp only [M_V] at h0'
    simp only [hj, Bool.true_eq_false, ↓reduceIte, dotProduct, Int.cast_sum, Int.cast_mul] at h0'
    rw [← hintPolyMat_mulVec]
    simp only [Int.cast_sum, Int.cast_mul]
    calc (∑ i : Fin n, (certGuardRow P M_mat j i : ℚ) * (((M_mat ^ t.val) *ᵥ
            (intPolyMat (ψ j) *ᵥ fun i0 => C_bas i0 k)) i : ℚ))
        = ∑ i : Fin n, (certGuardRow P M_mat j i : ℚ) *
            (∑ i0 : Fin n, ((M_mat ^ t.val) i i0 : ℚ) * ∑ col : Fin n, (intPolyMat (ψ j) i0 col : ℚ) * (C_bas col k : ℚ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1
          simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
      _ = 0 := by
          simp_rw [Finset.mul_sum]
          simp only [Finset.sum_mul, Finset.mul_sum] at h0'
          conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine (Finset.sum_congr rfl fun col _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun i0 _ => by ring).trans h0'
  · intro V_sub'
    have hV_eq : V_sub' = V_sub := by
      rw [← hvV_span]
      apply le_antisymm
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨l, rfl⟩
        have hl_lt : l.val < Module.finrank ℚ ↥(M_V'.map (Int.castRingHom ℚ)).mulVecLin.ker := by
          simpa only [d_V, V_sub] using l.isLt
        have hlt : d_A + l.val < n := by dsimp only [d_A] at *; omega
        simp only [hlt, ↓reduceDIte]
        have hcol := hbasV_col ⟨d_A + l.val, hlt⟩ (by dsimp only [d_A]; omega)
          (by dsimp only [d_A]; exact Nat.add_lt_add_left hl_lt _)
        have hidx : (⟨(⟨d_A + l.val, hlt⟩ : Fin n).val -
            Module.finrank ℚ ↥((intPolyMat Φ_A).map (Int.castRingHom ℚ)).mulVecLin.ker,
            by dsimp only [d_A]; omega⟩ :
            Fin (Module.finrank ℚ ↥(M_V'.map (Int.castRingHom ℚ)).mulVecLin.ker)) =
            ⟨l.val, hl_lt⟩ := Fin.ext (by simp [d_A])
        rw [hcol, hidx]
        exact Submodule.subset_span ⟨⟨l.val, hl_lt⟩, rfl⟩
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨l, rfl⟩
        have hlt : d_A + l.val < n := by dsimp only [d_A, d_V, V_sub] at *; omega
        have hcol := hbasV_col ⟨d_A + l.val, hlt⟩ (by dsimp only [d_A]; omega)
          (by dsimp only [d_A]; exact Nat.add_lt_add_left l.isLt _)
        have hidx : (⟨(⟨d_A + l.val, hlt⟩ : Fin n).val -
            Module.finrank ℚ ↥((intPolyMat Φ_A).map (Int.castRingHom ℚ)).mulVecLin.ker,
            by dsimp only [d_A] at *; omega⟩ :
            Fin (Module.finrank ℚ ↥(M_V'.map (Int.castRingHom ℚ)).mulVecLin.ker)) = l :=
          Fin.ext (by simp [d_A])
        rw [hidx] at hcol
        refine Submodule.subset_span ⟨⟨l.val, by dsimp only [d_V, V_sub]; exact l.isLt⟩, ?_⟩
        simp only [hlt, ↓reduceDIte]
        exact hcol
    rw [hV_eq]
    refine ⟨?_, hVF, hVinv⟩
    rw [LinearMap.mem_ker]
    ext a
    let row := e_row.symm a
    change (M_V'.map (Int.castRingHom ℚ) *ᵥ v₀) a = 0
    have heq_row : (M_V'.map (Int.castRingHom ℚ) *ᵥ v₀) a =
        (fun c => (M_V row c : ℚ)) ⬝ᵥ v₀ := rfl
    rw [heq_row]
    rcases row with i | ⟨j, t⟩
    · have hvF := hv₀_F
      rw [← hkerF, LinearMap.mem_ker, ← hintPolyMat_eq] at hvF
      have := congrFun hvF i
      simpa [M_V, Matrix.mulVec, dotProduct] using this
    · dsimp only [M_V]
      have hpow_Q : ∀ (s0 : ℕ) (w : QVec n),
          ((M_mat ^ s0).map (Int.castRingHom ℚ) *ᵥ w) = (T_Q M_mat ^ s0) w := by
        intro s0 w
        induction s0 with
        | zero => simp [Matrix.mulVec_one]
        | succ s0 ihs =>
          ext a0
          rw [pow_succ', pow_succ', Module.End.mul_apply, Matrix.map_mul, ← Matrix.mulVec_mulVec]
          change ∑ b, (M_mat a0 b : ℚ) * ((M_mat ^ s0).map (Int.castRingHom ℚ) *ᵥ w) b =
            ∑ b, (M_mat a0 b : ℚ) * ((T_Q M_mat ^ s0) w b)
          refine Finset.sum_congr rfl fun b _ => by rw [ihs]
      split_ifs with hE
      · have hz := hv₀_Z j hE t.val
        rw [← hpow_Q t.val v₀] at hz
        simp only [dotProduct, Matrix.map_apply, eq_intCast, Int.cast_sum, Int.cast_mul,
          Matrix.mulVec, Finset.sum_mul, Finset.mul_sum] at hz ⊢
        rw [Finset.sum_comm]
        simp_rw [mul_assoc]
        exact hz
      · have hj_true : σ_isE j = true := Bool.eq_true_of_not_eq_false hE
        have he := hv₀_E j hj_true t.val
        rw [← hintPolyMat_eq (ψ j) v₀, ← hpow_Q t.val] at he
        simp only [dotProduct, Matrix.map_apply, eq_intCast, Int.cast_sum, Int.cast_mul,
          Matrix.mulVec, Finset.sum_mul, Finset.mul_sum] at he ⊢
        rw [Finset.sum_comm]
        refine (Finset.sum_congr rfl fun i _ => ?_).trans he
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i0 _ => Finset.sum_congr rfl fun c _ => by ring

end Prop68Completeness2

end SLC.Unconditional.VerifiersB

end

