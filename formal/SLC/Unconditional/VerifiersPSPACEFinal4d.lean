import SLC.Unconditional.VerifiersPSPACEFinal4c

/-! # Unconditional Proposition 68 Certificate Completeness (`VerifiersPSPACEFinal4d`) -/

noncomputable section

namespace SLC.Unconditional.VerifiersB

open Matrix Polynomial Finset Filter Topology Arith
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Labels SLC.Bit SLC.Isolation SLC.Unconditional.MatveevBounds
open SLC.Concise.GuardOrbit SLC.Concise.Differences SLC.Concise.PeriodicComplete SLC.Concise.BranchingComplete
open SLC.PeriodShift SLC.PeriodShift.Matrices SLC.PeriodHeight

section Prop68Completeness4d

lemma matHom_guardOrbit_mat {n : ℕ} (M : Vec n →+ Vec n) :
    matHom (SLC.Concise.GuardOrbit.mat M) = M := by
  apply AddMonoidHom.ext
  intro x
  ext i
  rw [Labels.entry M x i]
  change ∑ j : Fin n, SLC.Concise.GuardOrbit.mat M i j * x j = _
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [SLC.Concise.GuardOrbit.mat, mul_comm]

lemma certMainWidthPoly_bounds {n r : ℕ} (P : Rows n r) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    let W := certMainWidthPoly.eval L
    let D_max := certDegMaxPoly.eval L
    let C_W := cycFactorWidthPoly.eval L
    cycFactorWidthPoly.eval L ≤ W ∧
    bezoutAFWidthPoly.eval L ≤ W ∧
    bezoutCycWidthPoly.eval L ≤ W ∧
    kerSubspaceWidthPoly.eval L ≤ W ∧
    basisInvWidthPoly.eval L ≤ W ∧
    psiWidthPoly.eval L ≤ W ∧
    sysSolBitsPoly.eval L ≤ W ∧
    xInitWidthPoly.eval L ≤ W ∧
    sysSolDegPoly.eval L ≤ D_max ∧
    max 1 (2 * n ^ 2) * (n + 1 + C_W) ≤ W := by
  intro L W D_max C_W
  have hn_L : n ≤ L := (Decision.encodePackedRows_converse_bounds P).1
  have hL_pos : 1 ≤ L := encodePackedRows_length_pos P
  have hW_eq : W = certSturmWidthPoly.eval L + xInitWidthPoly.eval L + matrixWidthPoly.eval L +
      boxWidthPoly.eval L + labelGuessPoly.eval L + periodBitsPoly.eval L + tightWidthPoly.eval L +
      basisInvWidthPoly.eval L + kerSubspaceWidthPoly.eval L + cycFactorWidthPoly.eval L +
      bezoutAFWidthPoly.eval L + bezoutCycWidthPoly.eval L + cycQuotWidthPoly.eval L +
      psiWidthPoly.eval L + kronPsiWidthPoly.eval L + sysSolBitsPoly.eval L +
      rootIntervalWidthPoly.eval L + 16 := by
    dsimp only [W, certMainWidthPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_C]
  have h_sysDeg : sysSolDegPoly.eval L ≤ D_max := by
    dsimp only [D_max, certDegMaxPoly]; simp only [Polynomial.eval_add]; omega
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, h_sysDeg, ?_⟩
  have h_sturm_ge : certSturmCoeffPoly.eval L ≤ certSturmWidthPoly.eval L := by
    have hsw : ∀ m : ℕ, m ≤ sturmWidthPoly.eval m := fun m => by
      dsimp only [sturmWidthPoly]
      simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega
    have h1 := hsw (D_max + certSturmCoeffPoly.eval L)
    have h2 : certSturmWidthPoly.eval L = sturmWidthPoly.eval (D_max + certSturmCoeffPoly.eval L) := by
      dsimp only [certSturmWidthPoly, D_max]; simp only [Polynomial.eval_comp, Polynomial.eval_add]
    omega
  have h_coeff_eq : certSturmCoeffPoly.eval L =
      D_max * (4 * rootIntervalWidthPoly.eval L + 4) + 4 * (C_W + bezoutAFWidthPoly.eval L +
        bezoutCycWidthPoly.eval L + cycQuotWidthPoly.eval L + psiWidthPoly.eval L +
        kronPsiWidthPoly.eval L + sysSolBitsPoly.eval L + rootIntervalWidthPoly.eval L + 4) + 4 := by
    dsimp only [certSturmCoeffPoly, D_max, C_W]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  have h_D_ge : max 1 (2 * n ^ 2) ≤ D_max := by
    have hn2 : n ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hn_L 2
    have hD : D_max = 2 * (L * L + L + 1) + (2 * L ^ 2 + 1) + sysSolDegPoly.eval L := by
      dsimp only [D_max, certDegMaxPoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have h_rInt_ge : n + 1 + C_W ≤ 4 * rootIntervalWidthPoly.eval L + 4 := by
    have hr_eq : rootIntervalWidthPoly.eval L =
        3 * (C_W + 1 + rootSepExpCertPoly.eval L + L) + 16 := by
      dsimp only [rootIntervalWidthPoly, SLC.Routes.ShortA5Bounds.dyadicWitnessPoly, C_W]
      simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have h_mul_le : max 1 (2 * n ^ 2) * (n + 1 + C_W) ≤ D_max * (4 * rootIntervalWidthPoly.eval L + 4) :=
    Nat.mul_le_mul h_D_ge h_rInt_ge
  omega

private structure CycBezData (n : ℕ) where
  Φ_A : ℤ[X]
  Φ_F : ℤ[X]
  cycDegs : Fin n → ℕ
  cycFacs : Fin n → ℤ[X]
  cycQuots : Fin n → ℤ[X]
  U_AF : ℤ[X]
  V_AF : ℤ[X]
  c_AF : ℕ
  U_cyc : Fin (max 1 (2 * n ^ 2)) → ℤ[X]
  V_cyc : Fin (max 1 (2 * n ^ 2)) → ℤ[X]
  c_cyc : Fin (max 1 (2 * n ^ 2)) → ℕ

private structure CycBezSpec {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (D : CycBezData n) : Prop where
  hΦA_m : D.Φ_A.Monic
  hΦF_m : D.Φ_F.Monic
  hΦA_deg : D.Φ_A.natDegree ≤ n
  hΦF_deg : D.Φ_F.natDegree ≤ n
  hΦA_coeff : ∀ k, (D.Φ_A.coeff k).natAbs ≤ 2 ^ cycFactorWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
  hΦF_coeff : ∀ k, (D.Φ_F.coeff k).natAbs ≤ 2 ^ cycFactorWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
  hdeg_sum : D.Φ_A.natDegree + D.Φ_F.natDegree = n
  hprod_χ : D.Φ_A * D.Φ_F = M_mat.charpoly
  hΦF_c0 : D.Φ_F.coeff 0 ≠ 0
  hA_roots : ∀ μ : ℂ, Polynomial.aeval μ D.Φ_A = 0 → μ = 0 ∨ μ ^ universalPeriod n = 1
  hF_roots : ∀ μ : ℂ, Polynomial.aeval μ D.Φ_F = 0 → μ ≠ 0 ∧ ∀ m ≥ 1, μ ^ m ≠ 1
  hcyc_prod : (∏ i : Fin n, D.cycFacs i) = D.Φ_A
  hcycQuots_spec : ∀ i : Fin n,
    (D.cycFacs i).Monic ∧
    (if D.cycDegs i = 0 then D.cycFacs i * D.cycQuots i = Polynomial.X
     else 1 ≤ D.cycDegs i ∧ D.cycDegs i ≤ max 1 (2 * n ^ 2) ∧
       D.cycFacs i * D.cycQuots i = Polynomial.X ^ (D.cycDegs i) - 1) ∧
    D.cycDegs i ≤ max 1 (2 * n ^ 2) ∧
    (D.cycFacs i).natDegree ≤ n ∧
    (∀ k, ((D.cycFacs i).coeff k).natAbs ≤ 2 ^ cycFactorWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (D.cycQuots i).natDegree ≤ max 1 (2 * n ^ 2) ∧
    (∀ k, ((D.cycQuots i).coeff k).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
  hcAF_pos : 0 < D.c_AF
  hcAF_bd : D.c_AF ≤ 2 ^ bezoutAFWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
  hUAF_deg : D.U_AF.natDegree ≤ n
  hVAF_deg : D.V_AF.natDegree ≤ n
  hUAF_bd : ∀ k, (D.U_AF.coeff k).natAbs ≤ 2 ^ bezoutAFWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
  hVAF_bd : ∀ k, (D.V_AF.coeff k).natAbs ≤ 2 ^ bezoutAFWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
  hbezAF : D.Φ_A * D.U_AF + D.Φ_F * D.V_AF = Polynomial.C (D.c_AF : ℤ)
  hcyc_bez_spec : ∀ m_i : Fin (max 1 (2 * n ^ 2)),
    0 < D.c_cyc m_i ∧ D.c_cyc m_i ≤ 2 ^ bezoutCycWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length ∧
    (D.U_cyc m_i).natDegree ≤ max 1 (2 * n ^ 2) ∧ (D.V_cyc m_i).natDegree ≤ max 1 (2 * n ^ 2) ∧
    (∀ k, ((D.U_cyc m_i).coeff k).natAbs ≤ 2 ^ bezoutCycWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (∀ k, ((D.V_cyc m_i).coeff k).natAbs ≤ 2 ^ bezoutCycWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    D.U_cyc m_i * D.Φ_F + D.V_cyc m_i * (Polynomial.X ^ (m_i.val + 1) - 1) = Polynomial.C (D.c_cyc m_i : ℤ)

private lemma prop68Cert_cycBez_witness {n r : ℕ} (P : Rows n r)
    (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (hM_bd : ∀ i j : Fin n, (M_mat i j).natAbs ≤ 2 ^ matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) :
    ∃ D : CycBezData n, CycBezSpec P M_mat D := by
  classical
  let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
  let W := certMainWidthPoly.eval L
  let M_W := matrixWidthPoly.eval L
  let C_W := cycFactorWidthPoly.eval L
  have hn_L : n ≤ L := (Decision.encodePackedRows_converse_bounds P).1
  obtain ⟨_, _, _, _, _, _, _, _, _, hQuots_le_W⟩ := certMainWidthPoly_bounds P
  obtain ⟨hχ_m, hχ_deg, hχ_bd⟩ := charpoly_Z_bound M_mat hM_bd
  have hBchi_le : charpolyWidthPoly.eval (n + M_W) ≤ charpolyWidthPoly.eval (L + M_W) :=
    poly_nat_mono charpolyWidthPoly (by omega)
  have hCW_ge_vieta : n * (charpolyWidthPoly.eval (n + M_W) + 2) + n ≤ C_W := by
    have hCW_eq : C_W = L * (charpolyWidthPoly.eval (L + M_W) + 2) + L := by
      dsimp only [C_W, M_W, cycFactorWidthPoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X]
    rw [hCW_eq]
    exact Nat.add_le_add (Nat.mul_le_mul hn_L (by omega)) hn_L
  obtain ⟨Φ_A, Φ_F, cycDegs, cycFacs, hΦA_m, hΦF_m, hdeg_sum, hprod_χ, hΦF_c0, hΦF_no_cyc,
    hcyc_spec, hcyc_prod⟩ := exists_cyclotomic_decomposition M_mat hχ_bd
  have hΦA_deg : Φ_A.natDegree ≤ n :=
    hχ_deg ▸ Polynomial.natDegree_le_of_dvd ⟨Φ_F, hprod_χ.symm⟩ hχ_m.ne_zero
  have hΦF_deg : Φ_F.natDegree ≤ n :=
    hχ_deg ▸ Polynomial.natDegree_le_of_dvd ⟨Φ_A, by rw [mul_comm, hprod_χ]⟩ hχ_m.ne_zero
  have hΦA_coeff : ∀ k, (Φ_A.coeff k).natAbs ≤ 2 ^ C_W := fun k => by
    have hv := vieta_monic_factor_bound hχ_m.ne_zero hχ_deg.le hχ_bd hΦA_m
      (Polynomial.map_dvd (algebraMap ℤ ℚ) ⟨Φ_F, hprod_χ.symm⟩)
    exact (hv.2 k).trans (Nat.pow_le_pow_right (by decide) hCW_ge_vieta)
  have hΦF_coeff : ∀ k, (Φ_F.coeff k).natAbs ≤ 2 ^ C_W := fun k => by
    have hv := vieta_monic_factor_bound hχ_m.ne_zero hχ_deg.le hχ_bd hΦF_m
      (Polynomial.map_dvd (algebraMap ℤ ℚ) ⟨Φ_A, by rw [mul_comm, hprod_χ]⟩)
    exact (hv.2 k).trans (Nat.pow_le_pow_right (by decide) hCW_ge_vieta)
  have hA_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_A = 0 → μ = 0 ∨ μ ^ universalPeriod n = 1 := fun μ hμ => by
    refine roots_of_cycFacs_witness hΦA_m cycDegs cycFacs ?_ ?_ hμ
    · rw [← Polynomial.map_prod, hcyc_prod]
    · intro i
      have hi := hcyc_spec i
      split_ifs with h0
      · exact (hi.2.2.2.2.1 h0)
      · have hne := hi.2.2.2.2.2 h0
        exact ⟨hne.1, hne.2.1, hne.2.2⟩
  let cycQuots : Fin n → ℤ[X] := fun i =>
    if h0 : cycDegs i = 0 then
      Classical.choose (int_dvd_of_monic_rat_dvd (g := Polynomial.X) (hcyc_spec i).1
        (by simpa only [Polynomial.map_X] using (hcyc_spec i).2.2.2.2.1 h0))
    else
      Classical.choose (int_dvd_of_monic_rat_dvd (g := Polynomial.X ^ cycDegs i - 1) (hcyc_spec i).1
        (by simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] using
          ((hcyc_spec i).2.2.2.2.2 h0).2.2))
  have hcycQuots_spec : ∀ i : Fin n,
      (cycFacs i).Monic ∧
      (if cycDegs i = 0 then cycFacs i * cycQuots i = Polynomial.X
       else 1 ≤ cycDegs i ∧ cycDegs i ≤ max 1 (2 * n ^ 2) ∧
         cycFacs i * cycQuots i = Polynomial.X ^ (cycDegs i) - 1) ∧
      cycDegs i ≤ max 1 (2 * n ^ 2) ∧
      (cycFacs i).natDegree ≤ n ∧
      (∀ k, ((cycFacs i).coeff k).natAbs ≤ 2 ^ C_W) ∧
      (cycQuots i).natDegree ≤ max 1 (2 * n ^ 2) ∧
      (∀ k, ((cycQuots i).coeff k).natAbs ≤ 2 ^ W) := by
    intro i
    have hi := hcyc_spec i
    have hfac_bd : ∀ k, ((cycFacs i).coeff k).natAbs ≤ 2 ^ C_W := fun k =>
      (hi.2.2.2.1 k).trans (Nat.pow_le_pow_right (by decide) hCW_ge_vieta)
    by_cases h0 : cycDegs i = 0
    · have hq_mul : cycFacs i * cycQuots i = Polynomial.X := by
        dsimp only [cycQuots]; rw [dif_pos h0]
        exact Classical.choose_spec (int_dvd_of_monic_rat_dvd (g := Polynomial.X) hi.1
          (by simpa only [Polynomial.map_X] using hi.2.2.2.2.1 h0))
      have hdiv := divByMonic_coeff_bound hi.1 hi.2.1 hfac_bd (R := Polynomial.X)
        (D_R := 1) (B_R := 0) (by simp)
        (fun k => by rw [Polynomial.coeff_X]; split_ifs <;> simp) hq_mul
      have h1_le : 1 ≤ max 1 (2 * n ^ 2) := le_max_left _ _
      refine ⟨hi.1, by simp only [h0, ↓reduceIte, hq_mul], by omega, hi.2.1, hfac_bd,
        hdiv.1.trans h1_le, fun k => (hdiv.2 k).trans (Nat.pow_le_pow_right (by decide) ?_)⟩
      have : 0 + 1 * (n + 1 + C_W) ≤ max 1 (2 * n ^ 2) * (n + 1 + C_W) :=
        Nat.le_trans (by omega) (Nat.mul_le_mul_right _ h1_le)
      exact this.trans hQuots_le_W
    · have hne := hi.2.2.2.2.2 h0
      have hq_mul : cycFacs i * cycQuots i = Polynomial.X ^ cycDegs i - 1 := by
        dsimp only [cycQuots]; rw [dif_neg h0]
        exact Classical.choose_spec (int_dvd_of_monic_rat_dvd (g := Polynomial.X ^ cycDegs i - 1) hi.1
          (by simpa only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one] using hne.2.2))
      have hdegR : (Polynomial.X ^ cycDegs i - (1 : ℤ[X])).natDegree ≤ max 1 (2 * n ^ 2) := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        rw [Polynomial.natDegree_X_pow]; exact hne.2.1
      have hcoeffR : ∀ k, ((Polynomial.X ^ cycDegs i - (1 : ℤ[X])).coeff k).natAbs ≤ 2 ^ 0 := fun k => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        split_ifs <;> simp
      have hdiv := divByMonic_coeff_bound hi.1 hi.2.1 hfac_bd hdegR hcoeffR hq_mul
      refine ⟨hi.1, by simp only [h0, ↓reduceIte]; exact ⟨hne.1, hne.2.1, hq_mul⟩,
        hne.2.1, hi.2.1, hfac_bd, hdiv.1, fun k => (hdiv.2 k).trans (Nat.pow_le_pow_right (by decide) ?_)⟩
      simpa using hQuots_le_W
  have hcop_AF : IsCoprime (Φ_A.map (algebraMap ℤ ℚ)) (Φ_F.map (algebraMap ℤ ℚ)) := by
    refine coprime_of_no_common_complex_root hΦA_m.ne_zero fun μ hμA hμF => ?_
    have hF := hΦF_no_cyc μ hμF
    rcases hA_roots μ hμA with h0 | hpow
    · exact hF.1 h0
    · exact hF.2 (universalPeriod n) (universalPeriod_pos n) hpow
  obtain ⟨U_AF, V_AF, c_AF, hcAF_pos, hcAF_bd_raw, hUAF_deg, hVAF_deg, hUAF_bd_raw, hVAF_bd_raw, hbezAF⟩ :=
    sylvester_bezout_bound hΦA_m hΦF_m hΦA_deg hΦF_deg hΦA_coeff hΦF_coeff hcop_AF
  have hBAF_eq : sylvesterPoly.eval (n + C_W) ≤ bezoutAFWidthPoly.eval L := by
    dsimp only [bezoutAFWidthPoly, C_W]
    rw [Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
    exact poly_nat_mono sylvesterPoly (by omega)
  have hcAF_bd : c_AF ≤ 2 ^ bezoutAFWidthPoly.eval L :=
    hcAF_bd_raw.trans (Nat.pow_le_pow_right (by decide) hBAF_eq)
  have hUAF_bd : ∀ k, (U_AF.coeff k).natAbs ≤ 2 ^ bezoutAFWidthPoly.eval L := fun k =>
    (hUAF_bd_raw k).trans (Nat.pow_le_pow_right (by decide) hBAF_eq)
  have hVAF_bd : ∀ k, (V_AF.coeff k).natAbs ≤ 2 ^ bezoutAFWidthPoly.eval L := fun k =>
    (hVAF_bd_raw k).trans (Nat.pow_le_pow_right (by decide) hBAF_eq)
  have hcyc_bez : ∀ m_i : Fin (max 1 (2 * n ^ 2)),
      ∃ (U V : ℤ[X]) (c : ℕ), 0 < c ∧ c ≤ 2 ^ bezoutCycWidthPoly.eval L ∧
        U.natDegree ≤ max 1 (2 * n ^ 2) ∧ V.natDegree ≤ max 1 (2 * n ^ 2) ∧
        (∀ k, (U.coeff k).natAbs ≤ 2 ^ bezoutCycWidthPoly.eval L) ∧
        (∀ k, (V.coeff k).natAbs ≤ 2 ^ bezoutCycWidthPoly.eval L) ∧
        U * Φ_F + V * (Polynomial.X ^ (m_i.val + 1) - 1) = Polynomial.C (c : ℤ) := by
    intro m_i
    let Qm : ℤ[X] := Polynomial.X ^ (m_i.val + 1) - 1
    have hQm_m : Qm.Monic := Polynomial.monic_X_pow_sub_C _ (Nat.succ_ne_zero m_i.val)
    have hQm_deg : Qm.natDegree ≤ max 1 (2 * n ^ 2) := by
      dsimp only [Qm]
      refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
      rw [Polynomial.natDegree_X_pow]; exact m_i.isLt
    have hQm_coeff : ∀ k, (Qm.coeff k).natAbs ≤ 2 ^ C_W := fun k => by
      have h1 : (Qm.coeff k).natAbs ≤ 1 := by
        dsimp only [Qm]
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_one]
        split_ifs <;> simp
      exact h1.trans (Nat.one_le_pow _ _ (by decide))
    have hcop_m : IsCoprime (Φ_F.map (algebraMap ℤ ℚ)) (Qm.map (algebraMap ℤ ℚ)) := by
      refine coprime_of_no_common_complex_root hΦF_m.ne_zero fun μ hμF hμQ => ?_
      have hpow1 : μ ^ (m_i.val + 1) = 1 := by
        have hq1 : Polynomial.aeval μ (Polynomial.X ^ (m_i.val + 1) - (1 : ℤ[X])) = 0 := hμQ
        rw [map_sub, map_pow, Polynomial.aeval_X, map_one, sub_eq_zero] at hq1
        exact hq1
      exact (hΦF_no_cyc μ hμF).2 (m_i.val + 1) (Nat.succ_pos _) hpow1
    obtain ⟨U, V, c, hc_pos, hc_bd, hU_deg, hV_deg, hU_bd, hV_bd, hbez⟩ :=
      sylvester_bezout_bound hΦF_m hQm_m (hΦF_deg.trans ((by nlinarith : n ≤ 2 * n ^ 2).trans
        (le_max_right 1 _))) hQm_deg hΦF_coeff hQm_coeff hcop_m
    have hBCyc_eq : sylvesterPoly.eval (max 1 (2 * n ^ 2) + C_W) ≤ bezoutCycWidthPoly.eval L := by
      dsimp only [bezoutCycWidthPoly]
      rw [Polynomial.eval_comp]
      refine poly_nat_mono sylvesterPoly ?_
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
      have hn2 : n ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hn_L 2
      change max 1 (2 * n ^ 2) + C_W ≤ 2 * L ^ 2 + 1 + C_W
      omega
    exact ⟨U, V, c, hc_pos, hc_bd.trans (Nat.pow_le_pow_right (by decide) hBCyc_eq),
      hU_deg, hV_deg,
      fun k => (hU_bd k).trans (Nat.pow_le_pow_right (by decide) hBCyc_eq),
      fun k => (hV_bd k).trans (Nat.pow_le_pow_right (by decide) hBCyc_eq), hbez⟩
  let U_cyc : Fin (max 1 (2 * n ^ 2)) → ℤ[X] := fun m_i => Classical.choose (hcyc_bez m_i)
  let V_cyc : Fin (max 1 (2 * n ^ 2)) → ℤ[X] := fun m_i => Classical.choose (Classical.choose_spec (hcyc_bez m_i))
  let c_cyc : Fin (max 1 (2 * n ^ 2)) → ℕ :=
    fun m_i => Classical.choose (Classical.choose_spec (Classical.choose_spec (hcyc_bez m_i)))
  have hcyc_bez_spec : ∀ m_i : Fin (max 1 (2 * n ^ 2)),
      0 < c_cyc m_i ∧ c_cyc m_i ≤ 2 ^ bezoutCycWidthPoly.eval L ∧
      (U_cyc m_i).natDegree ≤ max 1 (2 * n ^ 2) ∧ (V_cyc m_i).natDegree ≤ max 1 (2 * n ^ 2) ∧
      (∀ k, ((U_cyc m_i).coeff k).natAbs ≤ 2 ^ bezoutCycWidthPoly.eval L) ∧
      (∀ k, ((V_cyc m_i).coeff k).natAbs ≤ 2 ^ bezoutCycWidthPoly.eval L) ∧
      U_cyc m_i * Φ_F + V_cyc m_i * (Polynomial.X ^ (m_i.val + 1) - 1) = Polynomial.C (c_cyc m_i : ℤ) :=
    fun m_i => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hcyc_bez m_i)))
  exact ⟨⟨Φ_A, Φ_F, cycDegs, cycFacs, cycQuots, U_AF, V_AF, c_AF, U_cyc, V_cyc, c_cyc⟩,
    ⟨hΦA_m, hΦF_m, hΦA_deg, hΦF_deg, hΦA_coeff, hΦF_coeff, hdeg_sum,
      by simpa [Matrix.map_id] using hprod_χ, hΦF_c0,
      hA_roots, hΦF_no_cyc, hcyc_prod, hcycQuots_spec, hcAF_pos, hcAF_bd,
      hUAF_deg, hVAF_deg, hUAF_bd, hVAF_bd,
      by rw [mul_comm Φ_A, mul_comm Φ_F]; exact hbezAF, hcyc_bez_spec⟩⟩

private structure SpecSturmData (n r : ℕ) where
  d_A : ℕ
  d_V : ℕ
  k_F : ℕ
  C_bas : Matrix (Fin n) (Fin n) ℤ
  C_inv : Matrix (Fin n) (Fin n) ℤ
  c_C : ℕ
  m_roots : ℕ
  roots_p : Fin n → ℤ[X]
  roots_q : Fin n → ℤ[X]
  roots_a : Fin n → ℚ
  roots_b : Fin n → ℚ
  roots_W : Fin n → SturmData
  roots_w_poly : Fin n → Fin n → ℤ[X]
  roots_d_poly : Fin n → ℤ[X]
  roots_d_W : Fin n → SturmData
  roots_eq_quots : Fin n → Fin n → ℤ[X]
  σ_isE : Fin r → Bool
  σ_rootIdx : Fin r → Fin n
  σ_order : Fin r → Fin n
  ψ : Fin r → ℤ[X]
  ψ_rest : Fin r → ℤ[X]
  ψ_eq : Fin r → ℤ[X]
  ψ_div_quot : Fin r → ℤ[X]
  U_sq : Fin r → ℤ[X]
  V_sq : Fin r → ℤ[X]
  c_sq : Fin r → ℕ
  K_rest : Fin r → ℤ[X]
  K_eq : Fin r → ℤ[X]
  W_Krest_int : Fin r → SturmData
  W_Krest_ray : Fin r → SturmData
  W_Keq_int : Fin r → SturmData
  W_Keq_ray : Fin r → SturmData
  W_in_pos : Fin r → SturmData
  x_init : Fin n → ℤ

private structure SpecSturmSpec {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (cb : CycBezData n) (s_per : ℕ) (d_per : ℕ → Vec n) (S : SpecSturmData n r) : Prop where
  hd_sum : S.d_A + S.d_V + S.k_F = n
  hCbas_bd : ∀ i j, (S.C_bas i j).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
  hCinv_bd : ∀ i j, (S.C_inv i j).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
  hcC_pos : 0 < S.c_C
  hcC_bd : S.c_C ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
  hC_mul : S.C_bas * S.C_inv = (S.c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
  hbas_A : ∀ k : Fin n, k.val < S.d_A →
    intPolyEvalMatVec M_mat cb.Φ_A (fun i => S.C_bas i k) = 0
  hbas_F : ∀ k : Fin n, S.d_A ≤ k.val →
    intPolyEvalMatVec M_mat cb.Φ_F (fun i => S.C_bas i k) = 0
  hV_inv_mat : ∀ i j : Fin n, S.d_A ≤ j.val → j.val < S.d_A + S.d_V →
    (i.val < S.d_A ∨ S.d_A + S.d_V ≤ i.val) →
    (S.C_inv * M_mat * S.C_bas) i j = 0
  hm_le : S.m_roots ≤ n
  hroots_bd : ∀ idx : Fin n, idx.val < S.m_roots →
    (∀ hnxt : idx.val + 1 < n, idx.val + 1 < S.m_roots → S.roots_b idx < S.roots_a ⟨idx.val + 1, hnxt⟩) ∧
    (S.roots_p idx).natDegree ≤ n ∧ (∀ k, ((S.roots_p idx).coeff k).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (S.roots_q idx).natDegree ≤ n ∧ (∀ k, ((S.roots_q idx).coeff k).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    1 ≤ S.roots_a idx ∧ S.roots_a idx < S.roots_b idx ∧
    (Decision.encodeRat (S.roots_a idx)).length ≤ rootIntervalWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length ∧
    (Decision.encodeRat (S.roots_b idx)).length ≤ rootIntervalWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length ∧
    (S.roots_W idx).BoundedBy (certDegMaxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
      (certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (∀ l, (S.roots_w_poly idx l).natDegree ≤ certDegMaxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length ∧
      (∀ k, ((S.roots_w_poly idx l).coeff k).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)) ∧
    (S.roots_d_poly idx).natDegree ≤ certDegMaxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length ∧
    (∀ k, ((S.roots_d_poly idx).coeff k).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (S.roots_d_W idx).BoundedBy (certDegMaxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
      (certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (∀ i, (S.roots_eq_quots idx i).natDegree ≤ certDegMaxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length ∧
      (∀ k, ((S.roots_eq_quots idx i).coeff k).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length))
  hroots_alg : ∀ idx : Fin n, idx.val < S.m_roots →
    (∀ hnxt : idx.val + 1 < n, idx.val + 1 < S.m_roots → S.roots_b idx < S.roots_a ⟨idx.val + 1, hnxt⟩) ∧
    1 ≤ S.roots_a idx ∧ S.roots_a idx < S.roots_b idx ∧
    (S.roots_p idx).Monic ∧
    0 < (S.roots_p idx).natDegree ∧
    S.roots_p idx * S.roots_q idx = cb.Φ_F ∧
    IntervalUniqueRoot (S.roots_p idx) (S.roots_a idx) (S.roots_b idx) (S.roots_W idx) ∧
    IntervalPosOn (S.roots_d_poly idx) (S.roots_a idx) (S.roots_b idx) (S.roots_d_W idx) ∧
    (∀ i : Fin n,
      (S.roots_p idx) * (S.roots_eq_quots idx i) =
        ∑ l : Fin n, if l.val < S.d_V then
          certChainMat M_mat S.C_bas S.d_A n i l * S.roots_w_poly idx l
        else 0)
  hrows_bd : ∀ j : Fin r,
    (S.ψ j).natDegree ≤ n ∧ (∀ k, ((S.ψ j).coeff k).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (S.ψ_rest j).natDegree ≤ n ∧ (∀ k, ((S.ψ_rest j).coeff k).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (S.ψ_eq j).natDegree ≤ n ∧ (∀ k, ((S.ψ_eq j).coeff k).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (S.ψ_div_quot j).natDegree ≤ certDegMaxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length ∧
    (∀ k, ((S.ψ_div_quot j).coeff k).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (S.U_sq j).natDegree ≤ n ∧ (∀ k, ((S.U_sq j).coeff k).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (S.V_sq j).natDegree ≤ n ∧ (∀ k, ((S.V_sq j).coeff k).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    0 < S.c_sq j ∧ S.c_sq j ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length ∧
    (S.K_rest j).natDegree ≤ n * n ∧ (∀ k, ((S.K_rest j).coeff k).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (S.K_eq j).natDegree ≤ n * n ∧ (∀ k, ((S.K_eq j).coeff k).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (S.W_Krest_int j).BoundedBy (certDegMaxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
      (certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (S.W_Krest_ray j).BoundedBy (certDegMaxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
      (certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (S.W_Keq_int j).BoundedBy (certDegMaxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
      (certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (S.W_Keq_ray j).BoundedBy (certDegMaxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
      (certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
    (S.W_in_pos j).BoundedBy (certDegMaxPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
      (certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
  hrows_alg : ∀ j : Fin r,
    if S.σ_isE j = false then
      (∀ k : Fin n, S.d_A ≤ k.val → k.val < S.d_A + S.d_V →
        (∑ i : Fin n, certGuardRow P M_mat j i * S.C_bas i k) = 0)
    else
      0 < n ∧
      (S.σ_rootIdx j).val < S.m_roots ∧
      let idx := S.σ_rootIdx j
      let k_ord := S.σ_order j
      let p_r := S.roots_p idx
      let a_r := S.roots_a idx
      let b_r := S.roots_b idx
      (S.ψ j).Monic ∧ (S.ψ_rest j).Monic ∧ (S.ψ_eq j).Monic ∧
      (∀ k : Fin n, S.d_A ≤ k.val → k.val < S.d_A + S.d_V →
        ∀ t : Fin n,
          (∑ i : Fin n, certGuardRow P M_mat j i * ((M_mat ^ t.val) *ᵥ
            intPolyEvalMatVec M_mat (S.ψ j) (fun i0 => S.C_bas i0 k)) i) = 0) ∧
      S.ψ j * S.ψ_div_quot j = S.ψ_rest j * (S.ψ_eq j) ^ (k_ord.val + 1) ∧
      0 < S.c_sq j ∧
      S.U_sq j * S.ψ_eq j + S.V_sq j * (S.ψ_eq j).derivative = Polynomial.C (S.c_sq j : ℤ) ∧
      ((S.ψ_rest j).natDegree = 0 ∨
        (0 < (S.ψ_rest j).natDegree ∧ S.K_rest j = (monicKronMat (S.ψ_rest j)).charpoly ∧
         IntervalNoRoots (S.K_rest j) (a_r ^ 2) (b_r ^ 2) (S.W_Krest_int j) ∧
         RayNoRootsGe (S.K_rest j) (b_r ^ 2) (S.W_Krest_ray j))) ∧
      ((S.ψ_eq j).natDegree = 0 ∨
        (0 < (S.ψ_eq j).natDegree ∧ S.K_eq j = (monicKronMat (S.ψ_eq j)).charpoly ∧
         IntervalAtMostOneRoot (evenSquarePoly p_r * S.K_eq j) (a_r ^ 2) (b_r ^ 2) (S.W_Keq_int j) ∧
         RayNoRootsGe (S.K_eq j) (b_r ^ 2) (S.W_Keq_ray j))) ∧
      let inPoly : ℤ[X] := ∑ l : Fin n, if l.val < S.d_V then
        (∑ i : Fin n, Polynomial.C (certGuardRow P M_mat j i) * certChainMat M_mat S.C_bas S.d_A k_ord.val i l) *
          S.roots_w_poly idx l
        else 0
      IntervalPosOn (inPoly - S.roots_d_poly idx) a_r b_r (S.W_in_pos j)
  hx_init_bd : ∀ i, (S.x_init i).natAbs ≤ 2 ^ certMainWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
  hx_init_close :
    let V_sub : Submodule ℚ (QVec n) :=
      Submodule.span ℚ (Set.range fun k : Fin S.d_V => fun i =>
        (if hk : S.d_A + k.val < n then (S.C_bas i ⟨S.d_A + k.val, hk⟩ : ℚ) else 0))
    R_proj M_mat V_sub (castOrbit M_mat d_per S.x_init s_per) =
      R_proj M_mat V_sub (castOrbit M_mat d_per S.x_init 0)
  hx_init_res : ∀ j : Fin r, S.σ_isE j = false →
    ∀ b_phase : Fin (s_per * universalPeriod n),
      0 ≤ last n (phase n b_phase
        (SLC.Concise.Differences.residual (castOrbit M_mat d_per S.x_init)
          (dotLin (fun i => (certGuardRow P M_mat j i : ℚ))) (guardThresholds P d_per j)))

private structure AdaptedBasisData (n r : ℕ) where
  d_A : ℕ
  d_V : ℕ
  k_F : ℕ
  C_bas : Matrix (Fin n) (Fin n) ℤ
  C_inv : Matrix (Fin n) (Fin n) ℤ
  c_C : ℕ
  v₀ : QVec n
  σ_isE : Fin r → Bool
  r_raw : Fin r → ℝ
  k_raw : Fin r → ℕ
  p_raw : Fin r → ℤ[X]
  ψ_raw : Fin r → ℤ[X]
  ψ_rest_raw : Fin r → ℤ[X]
  ψ_eq_raw : Fin r → ℤ[X]
  ψ_div_raw : Fin r → ℤ[X]

private structure AdaptedBasisSpec {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (cb : CycBezData n) (d_per : ℕ → Vec n) (u : ℕ → QVec n) (x_orig : Vec n)
    (A : AdaptedBasisData n r) : Prop where
  hd_sum : A.d_A + A.d_V + A.k_F = n
  hcC_pos : 0 < A.c_C
  hC_mul : A.C_bas * A.C_inv = (A.c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)
  hCbas_bd : ∀ i j, (A.C_bas i j).natAbs ≤ 2 ^ kerSubspaceWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
  hcC_bd : A.c_C ≤ 2 ^ basisInvWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
  hCinv_bd : ∀ i j, (A.C_inv i j).natAbs ≤ 2 ^ basisInvWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
  hbas_A : ∀ k : Fin n, k.val < A.d_A →
    intPolyEvalMatVec M_mat cb.Φ_A (fun i => A.C_bas i k) = 0
  hbas_F : ∀ k : Fin n, A.d_A ≤ k.val →
    intPolyEvalMatVec M_mat cb.Φ_F (fun i => A.C_bas i k) = 0
  hV_inv_mat : ∀ i j : Fin n, A.d_A ≤ j.val → j.val < A.d_A + A.d_V →
    (i.val < A.d_A ∨ A.d_A + A.d_V ≤ i.val) →
    (A.C_inv * M_mat * A.C_bas) i j = 0
  hZ_bas : ∀ j : Fin r, A.σ_isE j = false →
    ∀ k : Fin n, A.d_A ≤ k.val → k.val < A.d_A + A.d_V →
      (∑ i : Fin n, certGuardRow P M_mat j i * A.C_bas i k) = 0
  hE_bas : ∀ j : Fin r, A.σ_isE j = true →
    ∀ k : Fin n, A.d_A ≤ k.val → k.val < A.d_A + A.d_V →
      ∀ t : Fin n, (∑ i : Fin n, certGuardRow P M_mat j i * ((M_mat ^ t.val) *ᵥ
        intPolyEvalMatVec M_mat (A.ψ_raw j) (fun i0 => A.C_bas i0 k)) i) = 0
  hv₀_V :
    let V_sub : Submodule ℚ (QVec n) :=
      Submodule.span ℚ (Set.range fun k : Fin A.d_V => fun i =>
        (if hk : A.d_A + k.val < n then (A.C_bas i ⟨A.d_A + k.val, hk⟩ : ℚ) else 0))
    projF M_mat (castOrbit M_mat d_per x_orig 0) - u 0 = A.v₀ ∧
    A.v₀ ∈ V_sub
  hVF :
    let V_sub : Submodule ℚ (QVec n) :=
      Submodule.span ℚ (Set.range fun k : Fin A.d_V => fun i =>
        (if hk : A.d_A + k.val < n then (A.C_bas i ⟨A.d_A + k.val, hk⟩ : ℚ) else 0))
    V_sub ≤ subspaceF M_mat
  hVinv :
    let V_sub : Submodule ℚ (QVec n) :=
      Submodule.span ℚ (Set.range fun k : Fin A.d_V => fun i =>
        (if hk : A.d_A + k.val < n then (A.C_bas i ⟨A.d_A + k.val, hk⟩ : ℚ) else 0))
    ∀ v ∈ V_sub, T_Q M_mat v ∈ V_sub
  hZ_ann_V : ∀ j : Fin r, A.σ_isE j = false →
    let V_sub : Submodule ℚ (QVec n) :=
      Submodule.span ℚ (Set.range fun k : Fin A.d_V => fun i =>
        (if hk : A.d_A + k.val < n then (A.C_bas i ⟨A.d_A + k.val, hk⟩ : ℚ) else 0))
    ∀ v ∈ V_sub, (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ v = 0
  hE_raw_spec : ∀ j : Fin r, A.σ_isE j = true →
    1 < A.r_raw j ∧ A.k_raw j < n ∧
    0 < (SLC.Spectral.rowCoeff (SLC.Spectral.realMatEnd (M_mat.map Int.cast))
      (SLC.Spectral.realRowLinear (fun i => (certGuardRow P M_mat j i : ℝ)))
      (fun z => SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (M_mat.map Int.cast)) z
        (SLC.Spectral.realVec (fun i => (A.v₀ i : ℝ)))) (A.r_raw j) (A.k_raw j)).re ∧
    (A.p_raw j).Monic ∧ 0 < (A.p_raw j).natDegree ∧ A.p_raw j ∣ cb.Φ_F ∧
    Irreducible ((A.p_raw j).map (algebraMap ℤ ℚ)) ∧
    Polynomial.aeval (A.r_raw j) (A.p_raw j) = 0 ∧
    (A.ψ_raw j).Monic ∧ (A.ψ_rest_raw j).Monic ∧ (A.ψ_eq_raw j).Monic ∧
    A.ψ_raw j ∣ cb.Φ_F ∧ A.ψ_rest_raw j ∣ cb.Φ_F ∧ A.ψ_eq_raw j ∣ cb.Φ_F ∧ A.p_raw j ∣ A.ψ_eq_raw j ∧
    A.ψ_raw j * A.ψ_div_raw j = A.ψ_rest_raw j * A.ψ_eq_raw j ^ (A.k_raw j + 1) ∧
    IsCoprime ((A.ψ_eq_raw j).map (algebraMap ℤ ℚ)) ((A.ψ_eq_raw j).derivative.map (algebraMap ℤ ℚ)) ∧
    (∀ μ : ℂ, Polynomial.aeval μ (A.ψ_rest_raw j) = 0 → ‖μ‖ < A.r_raw j) ∧
    (∀ μ : ℂ, Polynomial.aeval μ (A.ψ_eq_raw j) = 0 → ‖μ‖ ≤ A.r_raw j)

private structure RawEData (n r : ℕ) where
  v₀ : QVec n
  σ_isE : Fin r → Bool
  r_raw : Fin r → ℝ
  k_raw : Fin r → ℕ
  p_raw : Fin r → ℤ[X]
  ψ_raw : Fin r → ℤ[X]
  ψ_rest_raw : Fin r → ℤ[X]
  ψ_eq_raw : Fin r → ℤ[X]
  ψ_div_raw : Fin r → ℤ[X]

private structure RawESpec {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (cb : CycBezData n) (d_per : ℕ → Vec n) (u : ℕ → QVec n) (x_orig : Vec n)
    (R : RawEData n r) : Prop where
  hv₀_eq : R.v₀ = projF M_mat (castOrbit M_mat d_per x_orig 0) - u 0
  hv₀_F : R.v₀ ∈ subspaceF M_mat
  hZ_ann_v₀ : ∀ j : Fin r, R.σ_isE j = false → ∀ t : ℕ,
    (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ (T_Q M_mat ^ t) R.v₀ = 0
  hψ_raw_deg : ∀ j, (R.ψ_raw j).natDegree ≤ n
  hψ_raw_coeff : ∀ j k, ((R.ψ_raw j).coeff k).natAbs ≤
    2 ^ cycFactorWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length
  hE_raw_spec : ∀ j : Fin r, R.σ_isE j = true →
    1 < R.r_raw j ∧ R.k_raw j < n ∧
    0 < (SLC.Spectral.rowCoeff (SLC.Spectral.realMatEnd (M_mat.map Int.cast))
      (SLC.Spectral.realRowLinear (fun i => (certGuardRow P M_mat j i : ℝ)))
      (fun z => SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (M_mat.map Int.cast)) z
        (SLC.Spectral.realVec (fun i => (R.v₀ i : ℝ)))) (R.r_raw j) (R.k_raw j)).re ∧
    (R.p_raw j).Monic ∧ 0 < (R.p_raw j).natDegree ∧ R.p_raw j ∣ cb.Φ_F ∧
    Irreducible ((R.p_raw j).map (algebraMap ℤ ℚ)) ∧
    Polynomial.aeval (R.r_raw j) (R.p_raw j) = 0 ∧
    (R.ψ_raw j).Monic ∧ (R.ψ_rest_raw j).Monic ∧ (R.ψ_eq_raw j).Monic ∧
    R.ψ_raw j ∣ cb.Φ_F ∧ R.ψ_rest_raw j ∣ cb.Φ_F ∧ R.ψ_eq_raw j ∣ cb.Φ_F ∧ R.p_raw j ∣ R.ψ_eq_raw j ∧
    R.ψ_raw j * R.ψ_div_raw j = R.ψ_rest_raw j * R.ψ_eq_raw j ^ (R.k_raw j + 1) ∧
    IsCoprime ((R.ψ_eq_raw j).map (algebraMap ℤ ℚ)) ((R.ψ_eq_raw j).derivative.map (algebraMap ℤ ℚ)) ∧
    (∀ μ : ℂ, Polynomial.aeval μ (R.ψ_rest_raw j) = 0 → ‖μ‖ < R.r_raw j) ∧
    (∀ μ : ℂ, Polynomial.aeval μ (R.ψ_eq_raw j) = 0 → ‖μ‖ ≤ R.r_raw j)
  hE_ann : ∀ j : Fin r, R.σ_isE j = true → ∀ t : ℕ,
    (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ
      (T_Q M_mat ^ t) (Polynomial.aeval (T_Q M_mat) ((R.ψ_raw j).map (algebraMap ℤ ℚ)) R.v₀) = 0

set_option maxHeartbeats 600000 in
private lemma prop68Cert_rawE_witness {n r : ℕ} (P : Rows n r)
    (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (hM_bd : ∀ i j : Fin n, (M_mat i j).natAbs ≤ 2 ^ matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (cb : CycBezData n) (hcb : CycBezSpec P M_mat cb)
    (s_per : ℕ) (hs_pos : 0 < s_per)
    (d_per : ℕ → Vec n) (hd_mod : modForcing d_per s_per = d_per)
    (u : ℕ → QVec n) (hu_mem : ∀ t, u t ∈ subspaceF M_mat)
    (hu_orb : Orbit (T_Q M_mat) (fun t => projF M_mat (fun i => (d_per t i : ℚ))) u)
    (hu_per : ∀ t, u (t + s_per) = u t)
    (x_orig : Vec n)
    (hx_orig_guard : ∀ (t : ℕ) (j : Fin r),
      guardThresholds P d_per j t ≤
        (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ castOrbit M_mat d_per x_orig t) :
    ∃ R : RawEData n r, RawESpec P M_mat cb d_per u x_orig R := by
  classical
  let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
  let M_W := matrixWidthPoly.eval L
  let C_W := cycFactorWidthPoly.eval L
  obtain ⟨hχ_m, hχ_deg, hχ_bd⟩ := charpoly_Z_bound M_mat hM_bd
  have hn_L : n ≤ L := (Decision.encodePackedRows_converse_bounds P).1
  have hBchi_le : charpolyWidthPoly.eval (n + M_W) ≤ charpolyWidthPoly.eval (L + M_W) :=
    poly_nat_mono charpolyWidthPoly (by omega)
  have hCW_ge_vieta : n * (charpolyWidthPoly.eval (n + M_W) + 2) + n ≤ C_W := by
    have hCW_eq : C_W = L * (charpolyWidthPoly.eval (L + M_W) + 2) + L := by
      dsimp only [C_W, M_W, cycFactorWidthPoly]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X]
    rw [hCW_eq]
    exact Nat.add_le_add (Nat.mul_le_mul hn_L (by omega)) hn_L
  let v₀ : QVec n := projF M_mat (castOrbit M_mat d_per x_orig 0) - u 0
  have hv₀_F : v₀ ∈ subspaceF M_mat :=
    Submodule.sub_mem _ (projF_mem M_mat _) (hu_mem 0)
  have hkerAF := ker_phi_eq_subspaceA_F M_mat hcb.hcAF_pos hcb.hΦA_m hcb.hΦF_m
    hcb.hprod_χ hcb.hbezAF hcb.hA_roots hcb.hF_roots
  have hv₀_ker : Polynomial.aeval (T_Q M_mat) (cb.Φ_F.map (algebraMap ℤ ℚ)) v₀ = 0 := by
    rw [← LinearMap.mem_ker, hkerAF.2]
    exact hv₀_F
  let σ_isE : Fin r → Bool := fun j =>
    !decide (∀ t : Fin n, (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ (T_Q M_mat ^ t.val) v₀ = 0)
  have hZ_ann_v₀ : ∀ j : Fin r, σ_isE j = false → ∀ t : ℕ,
      (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ (T_Q M_mat ^ t) v₀ = 0 := by
    intro j hj
    have hinit : ∀ t : Fin n, (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ (T_Q M_mat ^ t.val) v₀ = 0 := by
      simpa [σ_isE] using hj
    exact cayley_hamilton_ann_all M_mat _ v₀ hinit
  have hE_wit : ∀ j : Fin r, σ_isE j = true →
      ∃ (r_j : ℝ) (k_ord : ℕ) (p_j ψ_j ψ_rest_j ψ_eq_j ψ_div_quot_j : ℤ[X]),
        1 < r_j ∧ k_ord < n ∧
        0 < (SLC.Spectral.rowCoeff (SLC.Spectral.realMatEnd (M_mat.map Int.cast))
          (SLC.Spectral.realRowLinear (fun i => (certGuardRow P M_mat j i : ℝ)))
          (fun z => SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (M_mat.map Int.cast)) z
            (SLC.Spectral.realVec (fun i => (v₀ i : ℝ)))) r_j k_ord).re ∧
        p_j.Monic ∧ 0 < p_j.natDegree ∧ p_j ∣ cb.Φ_F ∧ Irreducible (p_j.map (algebraMap ℤ ℚ)) ∧
        Polynomial.aeval r_j p_j = 0 ∧
        ψ_j.Monic ∧ ψ_rest_j.Monic ∧ ψ_eq_j.Monic ∧
        ψ_j ∣ cb.Φ_F ∧ ψ_rest_j ∣ cb.Φ_F ∧ ψ_eq_j ∣ cb.Φ_F ∧ p_j ∣ ψ_eq_j ∧
        ψ_j * ψ_div_quot_j = ψ_rest_j * ψ_eq_j ^ (k_ord + 1) ∧
        IsCoprime (ψ_eq_j.map (algebraMap ℤ ℚ)) (ψ_eq_j.derivative.map (algebraMap ℤ ℚ)) ∧
        (∀ μ : ℂ, Polynomial.aeval μ ψ_rest_j = 0 → ‖μ‖ < r_j) ∧
        (∀ μ : ℂ, Polynomial.aeval μ ψ_eq_j = 0 → ‖μ‖ ≤ r_j) ∧
        (∀ t : ℕ, (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ
          (T_Q M_mat ^ t) (Polynomial.aeval (T_Q M_mat) (ψ_j.map (algebraMap ℤ ℚ)) v₀) = 0) := by
    intro j hj
    have hrow_eq : guardRows P (matHom M_mat) j = fun i => (certGuardRow P M_mat j i : ℚ) :=
      funext fun i => guardRows_matHom_eq P M_mat j i
    have hnz : ∃ t : ℕ, guardRows P (matHom M_mat) j ⬝ᵥ (T_Q M_mat ^ t) v₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hfalse : σ_isE j = false := by
        simp only [σ_isE, Bool.not_eq_false', decide_eq_true_eq]
        intro t
        have := hall t.val
        rwa [hrow_eq] at this
      rw [hfalse] at hj
      cases hj
    have hgd : ∀ t : ℕ, guardThresholds P (modForcing d_per s_per) j t ≤
        guardRows P (matHom M_mat) j ⬝ᵥ castOrbit M_mat (modForcing d_per s_per) x_orig t := fun t => by
      rw [hd_mod, hrow_eq]
      exact hx_orig_guard t j
    have hu_orb' : Orbit (T_Q M_mat) (fun t => projF M_mat (fun i => (modForcing d_per s_per t i : ℚ))) u := by
      rw [hd_mod]; exact hu_orb
    have hv₀_ker' : Polynomial.aeval (T_Q M_mat) (cb.Φ_F.map (algebraMap ℤ ℚ))
        (projF M_mat (castOrbit M_mat (modForcing d_per s_per) x_orig 0) - u 0) = 0 := by
      rw [hd_mod]; exact hv₀_ker
    have hnz' : ∃ t : ℕ, guardRows P (matHom M_mat) j ⬝ᵥ
        (T_Q M_mat ^ t) (projF M_mat (castOrbit M_mat (modForcing d_per s_per) x_orig 0) - u 0) ≠ 0 := by
      rw [hd_mod]; exact hnz
    obtain ⟨r_j, k_ord, p_j, ψ_j, ψ_rest_j, ψ_eq_j, ψ_div_quot_j,
      hr1, hklt, _, hre, hpm, hpdeg, hpdvd, hpirr, hpaev, hψm, hψrm, hψem,
      hψd, hψrd, hψed, hpψe, hmul_ψ, hcop_sq, hlt_r, hle_r, hann⟩ :=
      cert_E_row_witness P M_mat hcb.hΦF_m (⟨cb.Φ_A, by rw [mul_comm, hcb.hprod_χ]⟩)
        hs_pos d_per x_orig hu_mem hu_orb' hu_per hcb.hF_roots hv₀_ker' j hgd hnz'
    refine ⟨r_j, k_ord, p_j, ψ_j, ψ_rest_j, ψ_eq_j, ψ_div_quot_j,
      hr1, hklt, ?_, hpm, hpdeg, hpdvd, hpirr, hpaev, hψm, hψrm, hψem,
      hψd, hψrd, hψed, hpψe, hmul_ψ, hcop_sq, hlt_r, hle_r, ?_⟩
    · have hrow_eq_R : (fun i => (guardRows P (matHom M_mat) j i : ℝ)) =
          fun i => (certGuardRow P M_mat j i : ℝ) := by
        funext i; rw [guardRows_matHom_eq]; norm_cast
      have hv₀_eq' : projF M_mat (castOrbit M_mat (modForcing d_per s_per) x_orig 0) - u 0 = v₀ := by
        rw [hd_mod]
      simpa only [hv₀_eq', hrow_eq_R] using hre
    · intro t
      have hv₀_eq' : projF M_mat (castOrbit M_mat (modForcing d_per s_per) x_orig 0) - u 0 = v₀ := by
        rw [hd_mod]
      simpa only [hv₀_eq', hrow_eq] using hann t
  let r_raw : Fin r → ℝ := fun j =>
    if hj : σ_isE j = true then Classical.choose (hE_wit j hj) else 2
  let k_raw : Fin r → ℕ := fun j =>
    if hj : σ_isE j = true then Classical.choose (Classical.choose_spec (hE_wit j hj)) else 0
  let p_raw : Fin r → ℤ[X] := fun j =>
    if hj : σ_isE j = true then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (hE_wit j hj)))
    else Polynomial.X
  let ψ_raw : Fin r → ℤ[X] := fun j =>
    if hj : σ_isE j = true then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hE_wit j hj))))
    else 1
  let ψ_rest_raw : Fin r → ℤ[X] := fun j =>
    if hj : σ_isE j = true then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hE_wit j hj)))))
    else 1
  let ψ_eq_raw : Fin r → ℤ[X] := fun j =>
    if hj : σ_isE j = true then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hE_wit j hj))))))
    else 1
  let ψ_div_raw : Fin r → ℤ[X] := fun j =>
    if hj : σ_isE j = true then
      Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hE_wit j hj)))))))
    else 1
  have hE_raw_spec : ∀ j : Fin r, σ_isE j = true →
      1 < r_raw j ∧ k_raw j < n ∧
      0 < (SLC.Spectral.rowCoeff (SLC.Spectral.realMatEnd (M_mat.map Int.cast))
        (SLC.Spectral.realRowLinear (fun i => (certGuardRow P M_mat j i : ℝ)))
        (fun z => SLC.Spectral.primaryPart (SLC.Spectral.realMatEnd (M_mat.map Int.cast)) z
          (SLC.Spectral.realVec (fun i => (v₀ i : ℝ)))) (r_raw j) (k_raw j)).re ∧
      (p_raw j).Monic ∧ 0 < (p_raw j).natDegree ∧ p_raw j ∣ cb.Φ_F ∧
      Irreducible ((p_raw j).map (algebraMap ℤ ℚ)) ∧
      Polynomial.aeval (r_raw j) (p_raw j) = 0 ∧
      (ψ_raw j).Monic ∧ (ψ_rest_raw j).Monic ∧ (ψ_eq_raw j).Monic ∧
      ψ_raw j ∣ cb.Φ_F ∧ ψ_rest_raw j ∣ cb.Φ_F ∧ ψ_eq_raw j ∣ cb.Φ_F ∧ p_raw j ∣ ψ_eq_raw j ∧
      ψ_raw j * ψ_div_raw j = ψ_rest_raw j * ψ_eq_raw j ^ (k_raw j + 1) ∧
      IsCoprime ((ψ_eq_raw j).map (algebraMap ℤ ℚ)) ((ψ_eq_raw j).derivative.map (algebraMap ℤ ℚ)) ∧
      (∀ μ : ℂ, Polynomial.aeval μ (ψ_rest_raw j) = 0 → ‖μ‖ < r_raw j) ∧
      (∀ μ : ℂ, Polynomial.aeval μ (ψ_eq_raw j) = 0 → ‖μ‖ ≤ r_raw j) ∧
      (∀ t : ℕ, (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ
        (T_Q M_mat ^ t) (Polynomial.aeval (T_Q M_mat) ((ψ_raw j).map (algebraMap ℤ ℚ)) v₀) = 0) := by
    intro j hj
    dsimp only [r_raw, k_raw, p_raw, ψ_raw, ψ_rest_raw, ψ_eq_raw, ψ_div_raw]
    simp only [hj, ↓reduceDIte]
    exact Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hE_wit j hj)))))))
  have hψ_raw_deg : ∀ j, (ψ_raw j).natDegree ≤ n := fun j => by
    by_cases hj : σ_isE j = true
    · exact hcb.hΦF_deg.trans' (Polynomial.natDegree_le_of_dvd (hE_raw_spec j hj).2.2.2.2.2.2.2.2.2.2.2.1 hcb.hΦF_m.ne_zero)
    · dsimp only [ψ_raw]; rw [dif_neg hj]; simp
  have hψ_raw_coeff : ∀ j k, ((ψ_raw j).coeff k).natAbs ≤ 2 ^ C_W := fun j k => by
    by_cases hj : σ_isE j = true
    · have hs := hE_raw_spec j hj
      have hv := vieta_monic_factor_bound hχ_m.ne_zero hχ_deg.le hχ_bd hs.2.2.2.2.2.2.2.2.1
        (Polynomial.map_dvd (algebraMap ℤ ℚ) (hs.2.2.2.2.2.2.2.2.2.2.2.1.trans ⟨cb.Φ_A, by rw [mul_comm, hcb.hprod_χ]⟩))
      exact (hv.2 k).trans (Nat.pow_le_pow_right (by decide) hCW_ge_vieta)
    · dsimp only [ψ_raw]; rw [dif_neg hj, Polynomial.coeff_one]; split_ifs <;> [exact Nat.one_le_two_pow; simp]
  refine ⟨⟨v₀, σ_isE, r_raw, k_raw, p_raw, ψ_raw, ψ_rest_raw, ψ_eq_raw, ψ_div_raw⟩,
    rfl, hv₀_F, hZ_ann_v₀, hψ_raw_deg, hψ_raw_coeff, ?_, fun j hj => (hE_raw_spec j hj).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  intro j hj
  rcases hE_raw_spec j hj with ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, _⟩
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩

set_option maxHeartbeats 600000 in
private lemma prop68Cert_adaptedBasis_witness {n r : ℕ} (P : Rows n r)
    (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (hM_bd : ∀ i j : Fin n, (M_mat i j).natAbs ≤ 2 ^ matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (cb : CycBezData n) (hcb : CycBezSpec P M_mat cb)
    (s_per : ℕ) (hs_pos : 0 < s_per)
    (d_per : ℕ → Vec n) (hd_mod : modForcing d_per s_per = d_per)
    (u : ℕ → QVec n) (hu_mem : ∀ t, u t ∈ subspaceF M_mat)
    (hu_orb : Orbit (T_Q M_mat) (fun t => projF M_mat (fun i => (d_per t i : ℚ))) u)
    (hu_per : ∀ t, u (t + s_per) = u t)
    (x_orig : Vec n)
    (hx_orig_guard : ∀ (t : ℕ) (j : Fin r),
      guardThresholds P d_per j t ≤
        (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ castOrbit M_mat d_per x_orig t) :
    ∃ A : AdaptedBasisData n r,
      AdaptedBasisSpec P M_mat cb d_per u x_orig A := by
  classical
  obtain ⟨rw, hrw⟩ := prop68Cert_rawE_witness P M_mat hM_bd cb hcb
    s_per hs_pos d_per hd_mod u hu_mem hu_orb hu_per x_orig hx_orig_guard
  obtain ⟨d_A, d_V, k_F, C_bas, C_inv, c_C, hd_sum, hcC_pos, hC_mul, hCbas_bd, hcC_bd, hCinv_bd,
    hbas_A, hbas_F, hV_inv_mat, hZ_bas, hE_bas, hv₀_V, hVF, hVinv⟩ :=
    cert_adapted_basis P M_mat hM_bd hcb.hΦA_m hcb.hΦF_m hcb.hprod_χ hcb.hcAF_pos hcb.hbezAF
      hcb.hA_roots hcb.hF_roots hcb.hΦA_deg hcb.hΦF_deg hcb.hΦA_coeff hcb.hΦF_coeff
      rw.σ_isE rw.ψ_raw hrw.hψ_raw_deg hrw.hψ_raw_coeff rw.v₀ hrw.hv₀_F
      hrw.hZ_ann_v₀ hrw.hE_ann
  let V_sub : Submodule ℚ (QVec n) :=
    Submodule.span ℚ (Set.range fun k : Fin d_V => fun i =>
      (if hk : d_A + k.val < n then (C_bas i ⟨d_A + k.val, hk⟩ : ℚ) else 0))
  have hZ_ann_V : ∀ j : Fin r, rw.σ_isE j = false → ∀ v ∈ V_sub,
      (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ v = 0 := by
    intro j hj v hv
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
    rw [Finsupp.sum, dotProduct_sum]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [dotProduct_smul, smul_eq_mul]
    have hlt : d_A + k.val < n := by omega
    have hdot0 : (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ
        (fun i => if hk : d_A + k.val < n then (C_bas i ⟨d_A + k.val, hk⟩ : ℚ) else 0) = 0 := by
      have hz := hZ_bas j hj ⟨d_A + k.val, hlt⟩ (by simp) (by dsimp; omega)
      have hcast := congrArg (Int.cast : ℤ → ℚ) hz
      simpa [dotProduct, hlt, Int.cast_sum, Int.cast_mul] using hcast
    rw [hdot0, mul_zero]
  exact ⟨⟨d_A, d_V, k_F, C_bas, C_inv, c_C, rw.v₀, rw.σ_isE, rw.r_raw, rw.k_raw, rw.p_raw,
      rw.ψ_raw, rw.ψ_rest_raw, rw.ψ_eq_raw, rw.ψ_div_raw⟩,
    ⟨hd_sum, hcC_pos, hC_mul, hCbas_bd, hcC_bd, hCinv_bd, hbas_A, hbas_F, hV_inv_mat,
      hZ_bas, hE_bas, ⟨hrw.hv₀_eq.symm, hv₀_V⟩, hVF, hVinv, hZ_ann_V, hrw.hE_raw_spec⟩⟩

set_option maxHeartbeats 600000 in
private lemma prop68Cert_specSturm_witness {n r : ℕ} (hn_pos : 0 < n) (P : Rows n r)
    (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (hM_bd : ∀ i j : Fin n, (M_mat i j).natAbs ≤ 2 ^ matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (cb : CycBezData n) (hcb : CycBezSpec P M_mat cb)
    (s_per : ℕ) (hs_pos : 0 < s_per)
    (hs_len : (Decision.encodeNat s_per).length ≤ periodBitsPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (d_per : ℕ → Vec n) (hd_per_per : ∀ t, d_per (t + s_per) = d_per t)
    (hd_bd : ∀ t i, (d_per t i).natAbs ≤ 2 ^ offsetWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (u : ℕ → QVec n) (hu_mem : ∀ t, u t ∈ subspaceF M_mat)
    (hu_orb : Orbit (T_Q M_mat) (fun t => projF M_mat (fun i => (d_per t i : ℚ))) u)
    (hu_per : ∀ t, u (t + s_per) = u t)
    (x_orig : Vec n)
    (hx_orig_guard : ∀ (t : ℕ) (j : Fin r),
      guardThresholds P d_per j t ≤
        (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ castOrbit M_mat d_per x_orig t) :
    ∃ S : SpecSturmData n r, SpecSturmSpec P M_mat cb s_per d_per S := by
  classical
  obtain ⟨_, _, _, hBkb_le_W, hBinv_le_W, hPsi_le_W, hSysB_le_W,
    hXInit_le_W, hSysD_le_Dmax, _⟩ := certMainWidthPoly_bounds P
  have hd_mod : modForcing d_per s_per = d_per := by
    funext t
    dsimp only [modForcing]
    clear * - hd_per_per hs_pos
    have hq : t = t % s_per + (t / s_per) * s_per := by
      rw [mul_comm (t / s_per) s_per]
      exact (Nat.add_comm _ _).trans (Nat.div_add_mod t s_per) |>.symm
    have hmul : ∀ k t0 : ℕ, d_per (t0 + k * s_per) = d_per t0 := by
      intro k
      induction k with
      | zero => intro t0; simp
      | succ k ih =>
        intro t0
        rw [show t0 + (k + 1) * s_per = (t0 + k * s_per) + s_per by ring, hd_per_per, ih]
    conv_rhs => rw [hq, hmul]
  obtain ⟨ab, hab⟩ := prop68Cert_adaptedBasis_witness P M_mat hM_bd cb hcb
    s_per hs_pos d_per hd_mod u hu_mem hu_orb hu_per x_orig hx_orig_guard
  obtain ⟨m_roots, r_sort, roots_p, roots_q, roots_a, roots_b, roots_w_poly, roots_d_poly,
    σ_rootIdx, σ_order, hm_le, hroots_spec, hσ_spec⟩ :=
    cert_root_intervals hn_pos P M_mat cb.Φ_A cb.Φ_F hcb.hΦF_m hcb.hΦF_deg hcb.hΦF_coeff
      hM_bd ab.d_A ab.d_V ab.C_bas ab.C_inv ab.c_C (by have := hab.hd_sum; omega) hab.hcC_pos
      hab.hC_mul hab.hCbas_bd hab.hbas_A hab.hbas_F hab.hV_inv_mat
      ab.v₀ hab.hv₀_V.2 ab.σ_isE ab.r_raw ab.k_raw ab.p_raw ab.ψ_raw ab.ψ_rest_raw
      ab.ψ_eq_raw ab.ψ_div_raw hab.hE_raw_spec
  obtain ⟨roots_W, roots_d_W, roots_eq_quots, U_sq, V_sq, c_sq, K_rest, K_eq,
    W_Krest_int, W_Krest_ray, W_Keq_int, W_Keq_ray, W_in_pos, ψ', ψ_rest', ψ_eq', ψ_div_quot',
    hroots_sturm, hrows_sturm⟩ :=
    cert_sturm_and_quots hn_pos P M_mat cb.Φ_F hcb.hΦF_m hcb.hΦF_deg hcb.hΦF_coeff
      hM_bd ab.d_A ab.d_V ab.C_bas (by have := hab.hd_sum; omega) hab.hCbas_bd
      ab.σ_isE ab.r_raw ab.k_raw ab.p_raw ab.ψ_raw ab.ψ_rest_raw ab.ψ_eq_raw ab.ψ_div_raw
      (fun j hj => by
        rcases hab.hE_raw_spec j hj with ⟨a1, a2, _, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩
        exact ⟨a1, a2, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19⟩)
      m_roots r_sort roots_p roots_q roots_a roots_b roots_w_poly roots_d_poly
      σ_rootIdx σ_order hm_le hroots_spec hσ_spec
  let V_sub : Submodule ℚ (QVec n) :=
    Submodule.span ℚ (Set.range fun k : Fin ab.d_V => fun i =>
      (if hk : ab.d_A + k.val < n then (ab.C_bas i ⟨ab.d_A + k.val, hk⟩ : ℚ) else 0))
  have hx_orig_close : R_proj M_mat V_sub (castOrbit M_mat d_per x_orig s_per) =
      R_proj M_mat V_sub (castOrbit M_mat d_per x_orig 0) :=
    (quotient_closes_iff M_mat hab.hVF hab.hVinv hs_pos (castOrbit_is_orbit M_mat d_per x_orig)
      hu_mem hu_orb (by simpa using hu_per 0)).mpr (by rw [hab.hv₀_V.1]; exact hab.hv₀_V.2)
  have hx_orig_res : ∀ j : Fin r, ab.σ_isE j = false → ∀ b_phase : Fin (s_per * universalPeriod n),
      0 ≤ last n (phase n b_phase (SLC.Concise.Differences.residual (castOrbit M_mat d_per x_orig)
        (dotLin (fun i => (certGuardRow P M_mat j i : ℚ))) (guardThresholds P d_per j))) := by
    intro j hj b_phase
    refine (z_residual_test_iff M_mat hab.hVF hab.hVinv hs_pos hd_per_per x_orig _
      (hab.hZ_ann_V j hj) (guardThresholds P d_per j) (fun t => by unfold guardThresholds; rw [hd_per_per t])
      hx_orig_close).mp ⟨0, fun t _ => hx_orig_guard t j⟩ b_phase
  obtain ⟨x_init, hx_init_bd, hx_init_mem, hx_init_res⟩ :=
    cert_small_x_init hn_pos P M_mat cb.Φ_A cb.Φ_F cb.U_AF cb.V_AF cb.c_AF hcb.hcAF_pos
      hcb.hΦA_m hcb.hΦF_m hcb.hΦA_deg hcb.hΦF_deg hcb.hprod_χ hcb.hbezAF
      hcb.hA_roots hcb.hF_roots
      hcb.hΦF_coeff hcb.hcAF_bd hcb.hVAF_deg hcb.hVAF_bd hM_bd ab.d_A ab.d_V ab.k_F ab.C_bas ab.C_inv ab.c_C
      hab.hd_sum hab.hcC_pos hab.hC_mul hab.hCbas_bd hab.hcC_bd hab.hCinv_bd hab.hbas_A hab.hbas_F
      hab.hVinv ab.σ_isE hab.hZ_ann_V hs_pos hs_len
      d_per hd_per_per hd_bd hu_mem hu_orb hu_per x_orig (by rw [hab.hv₀_V.1]; exact hab.hv₀_V.2) hx_orig_res
  have hx_init_close : R_proj M_mat V_sub (castOrbit M_mat d_per x_init s_per) =
      R_proj M_mat V_sub (castOrbit M_mat d_per x_init 0) :=
    (quotient_closes_iff M_mat hab.hVF hab.hVinv hs_pos (castOrbit_is_orbit M_mat d_per x_init)
      hu_mem hu_orb (by simpa using hu_per 0)).mpr hx_init_mem
  refine ⟨⟨ab.d_A, ab.d_V, ab.k_F, ab.C_bas, ab.C_inv, ab.c_C, m_roots, roots_p, roots_q, roots_a, roots_b,
      roots_W, roots_w_poly, roots_d_poly, roots_d_W, roots_eq_quots, ab.σ_isE, σ_rootIdx, σ_order,
      ψ', ψ_rest', ψ_eq', ψ_div_quot', U_sq, V_sq, c_sq, K_rest, K_eq,
      W_Krest_int, W_Krest_ray, W_Keq_int, W_Keq_ray, W_in_pos, x_init⟩, ?_⟩
  refine ⟨hab.hd_sum,
    fun i j => (hab.hCbas_bd i j).trans (Nat.pow_le_pow_right (by decide) hBkb_le_W),
    fun i j => (hab.hCinv_bd i j).trans (Nat.pow_le_pow_right (by decide) hBinv_le_W),
    hab.hcC_pos, hab.hcC_bd.trans (Nat.pow_le_pow_right (by decide) hBinv_le_W),
    hab.hC_mul, hab.hbas_A, hab.hbas_F, hab.hV_inv_mat, hm_le, ?_, ?_, ?_, ?_,
    fun i => (hx_init_bd i).trans (Nat.pow_le_pow_right (by decide) hXInit_le_W),
    hx_init_close, hx_init_res⟩
  · intro idx hidx
    rcases hroots_spec idx hidx with ⟨r1, _, _, r4, r5, r6, r7, _, _, _, _, r12, r13, _, _, r16, r17, _, r19, r20, _, _, r23, _⟩
    rcases hroots_sturm idx hidx with ⟨_, s2, _, s4, _, s6⟩
    refine ⟨r1, r4,
      fun k => (r5 k).trans (Nat.pow_le_pow_right (by decide) hPsi_le_W),
      r6,
      fun k => (r7 k).trans (Nat.pow_le_pow_right (by decide) hPsi_le_W),
      r12, r13, r16, r17, s2,
      fun l => ⟨(r23 l).1.trans hSysD_le_Dmax,
        fun k => ((r23 l).2 k).trans (Nat.pow_le_pow_right (by decide) hSysB_le_W)⟩,
      r19.trans hSysD_le_Dmax,
      fun k => (r20 k).trans (Nat.pow_le_pow_right (by decide) hSysB_le_W),
      s4, s6⟩
  · intro idx hidx
    rcases hroots_spec idx hidx with ⟨r1, r2, r3, _, _, _, _, r8, _, _, _, r12, r13, _, _, _, _, _, _, _, _, _, _, _⟩
    rcases hroots_sturm idx hidx with ⟨s1, _, s3, _, s5, _⟩
    exact ⟨r1, r12, r13, r2, r3, r8, s1, s3, s5⟩
  · intro j
    rcases hrows_sturm j with ⟨_, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14,
      b15, b16, b17, b18, b19, b20, b21, b22, b23, _⟩
    exact ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18,
      b19, b20, b21, b22, b23⟩
  · intro j
    by_cases hj : ab.σ_isE j = true
    · simp only [hj, Bool.true_eq_false, ↓reduceIte]
      rcases hrows_sturm j with ⟨h_eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hE⟩
      rcases hE hj with ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
      have hσ := hσ_spec j hj
      have heq_ψ := h_eq hj
      refine ⟨hn_pos, hσ.2.1, e1, e2, e3, fun k hk1 hk2 t => ?_, e4, e5, e6, e7, e8, e9⟩
      rw [heq_ψ.1]
      exact hab.hE_bas j hj k hk1 hk2 t
    · have hjf : ab.σ_isE j = false := Bool.eq_false_of_not_eq_true hj
      simpa only [hjf, ↓reduceIte] using hab.hZ_bas j hjf

theorem prop68Cert_complete {n r : ℕ} (hn_pos : 0 < n) (P : Rows n r)
    (hfunc : Labels.Functional P) (hdev : ∃ M : Vec n →+ Vec n, Labels.RealDeviation P M)
    (hnt : Nontermination P.Step) :
    ∃ C : Prop68Cert n r,
      C.Bounded P ∧ C.AlgValid P ∧ C.TightValid P ∧ C.OrbitValid P := by
  classical
  let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
  let W := certMainWidthPoly.eval L
  let M_W := matrixWidthPoly.eval L
  obtain ⟨hCW_le_W, hBAF_le_W, hBCyc_le_W, _, _, _, _, _, _, _⟩ := certMainWidthPoly_bounds P
  obtain ⟨a_lbl, s_per, hchk, hpass⟩ := (Labels.periodic_from_input P hfunc hdev).mp hnt
  obtain ⟨ha_in_raw, hs_pos, hs_vol, hall_in_raw, hcyc_data⟩ :=
    (Labels.check_iff (2 ^ Labels.boxWidth P) (Labels.data P) a_lbl s_per).mp hchk
  have hguess := labels_guess_polyBounded P
  have h_mat_W : Labels.matrixWidth P ≤ M_W := hguess.2.1
  have h_box_W : Labels.boxWidth P ≤ boxWidthPoly.eval L := hguess.2.2.1
  have h_off_W : Labels.offsetWidth P ≤ offsetWidthPoly.eval L := hguess.2.2.2.1
  obtain ⟨_, _, _, hs_le_pow_raw, hs_len⟩ := hguess.2.2.2.2 hchk
  have hs_le_pow : s_per ≤ 2 ^ ((boxWidthPoly.eval L + 2) * r * n) :=
    hs_le_pow_raw.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
  have ha_in : Labels.Inside (2 ^ boxWidthPoly.eval L) a_lbl := fun j i =>
    (ha_in_raw j i).trans (Nat.pow_le_pow_right (by decide) h_box_W)
  let M_hom : Vec n →+ Vec n := Labels.chosen P
  let M_mat : Matrix (Fin n) (Fin n) ℤ := SLC.Concise.GuardOrbit.mat M_hom
  have hM_hom_eq : matHom M_mat = M_hom := matHom_guardOrbit_mat M_hom
  have hM_size : Labels.MatrixSize M_hom (Labels.matrixWidth P) :=
    (Labels.choose_matrix P hdev).2
  have hM_bd : ∀ i j : Fin n, (M_mat i j).natAbs ≤ 2 ^ M_W := fun i j => by
    have h1 := hM_size i j
    rw [Labels.small_iff] at h1
    change (M_hom (Rows.unitVec j) i).natAbs ≤ 2 ^ M_W
    exact h1.trans (Nat.pow_le_pow_right (by decide) h_mat_W)
  let tightMask : Fin r → Bool := fun j => decide (Labels.Tight P M_hom j)
  let v_loose : Fin r → Fin n → ℤ := fun j =>
    if hj : Labels.Tight P M_hom j then 0
    else Classical.choose (Labels.loose_small P M_hom (Labels.input_height P) hM_size j hj)
  have hv_loose_bd : ∀ j i, (v_loose j i).natAbs ≤ 2 ^ tightWidthPoly.eval L := fun j i => by
    dsimp only [v_loose]
    split_ifs with hj
    · simp
    · have hsp := Classical.choose_spec (Labels.loose_small P M_hom (Labels.input_height P) hM_size j hj)
      have hf := hsp.1 i
      rw [Labels.small_iff] at hf
      exact hf.trans (Nat.pow_le_pow_right (by decide) (tightWidth_le_tightWidthPoly P))
  have hv_loose_spec : ∀ j : Fin r, tightMask j = false →
      Labels.FitsVec (Labels.tightWidth n (Labels.inputBits P) (Labels.matrixWidth P)) (v_loose j) ∧
      Labels.Cone P (matHom M_mat) (v_loose j) ∧
      Labels.J P (matHom M_mat) j (v_loose j) ≠ 0 := by
    intro j hj
    have hnt_j : ¬ Labels.Tight P M_hom j := by simpa [tightMask] using hj
    have hsp := Classical.choose_spec (Labels.loose_small P M_hom (Labels.input_height P) hM_size j hnt_j)
    dsimp only [v_loose]
    rw [dif_neg hnt_j, hM_hom_eq]
    exact hsp
  have hTightValid : ∀ j : Fin r, tightMask j = true → Labels.Tight P (matHom M_mat) j := by
    intro j hj
    rw [hM_hom_eq]
    simpa [tightMask] using hj
  obtain ⟨cb, hcb⟩ := prop68Cert_cycBez_witness P M_mat hM_bd
  let d := Labels.offset (Labels.data P) a_lbl
  let d_per := modForcing d s_per
  let T_tbl := Labels.lookup P (matHom M_mat)
  have hrep_lkp := replay_data_eq_lookup P hfunc a_lbl hs_pos hcyc_data
  have hT_tbl_eq : T_tbl = Labels.lookup P (Labels.chosen P) := by
    dsimp only [T_tbl]; rw [hM_hom_eq]
  have hd_per_eq : modForcing (Labels.offset T_tbl a_lbl) s_per = d_per := by
    rw [hT_tbl_eq]; exact hrep_lkp.2.2
  have hall_in : ∀ j < s_per, Labels.Inside (2 ^ Labels.boxWidth P) (Labels.replay T_tbl a_lbl j) := by
    intro j hj
    rw [hT_tbl_eq, hrep_lkp.1 j hj.le]
    exact hall_in_raw j hj
  have hcyc_tbl : Labels.Cycle T_tbl a_lbl s_per := by
    rw [hT_tbl_eq]; exact hrep_lkp.2.1
  have hd_per_per : ∀ t, d_per (t + s_per) = d_per t := fun t => by
    dsimp only [d_per, modForcing]; rw [Nat.add_mod_right]
  have hd_per_mul : ∀ k t, d_per (t + k * s_per) = d_per t := fun k t => by
    dsimp only [d_per, modForcing]; rw [Nat.add_mul_mod_self_right]
  have hd_bd : ∀ t i, (d_per t i).natAbs ≤ 2 ^ offsetWidthPoly.eval L := fun t i => by
    have hsm := Labels.data_small P hdev a_lbl (t % s_per) i
    rw [Labels.small_iff] at hsm
    exact hsm.trans (Nat.pow_le_pow_right (by decide) h_off_W)
  obtain ⟨u, ⟨hu_mem_raw, hu_orb_raw, hu_per⟩, _⟩ := (proposition68_unconditional P M_hom hs_pos d).2.1
  obtain ⟨x_pass, N, hN⟩ := (passes_iff_periodic_guard P M_hom s_per d).mp hpass
  let x_orig : Vec n := orbit (update (fun i => M_mat i)) d_per x_pass (N * s_per)
  have horb_shift : ∀ t : ℕ,
      orbit (update (fun i => M_mat i)) d_per x_orig t =
        orbit (update (fun i => M_mat i)) d_per x_pass (t + N * s_per) := by
    intro t
    induction t with
    | zero => rw [Nat.zero_add]; rfl
    | succ t ih =>
      dsimp only [orbit]
      rw [ih, show t + 1 + N * s_per = (t + N * s_per) + 1 by omega]
      dsimp only [orbit, update]
      rw [hd_per_mul N t]
  have hx_orig_guard : ∀ (t : ℕ) (j : Fin r),
      guardThresholds P d_per j t ≤
        (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ castOrbit M_mat d_per x_orig t := by
    intro t j
    have ht_ge : N ≤ t + N * s_per := by
      have hN1 : N ≤ N * s_per := Nat.le_mul_of_pos_right N hs_pos
      omega
    have hgt := hN (t + N * s_per) ht_ge j
    have hg_eq : guardThresholds P d_per j (t + N * s_per) = guardThresholds P d_per j t := by
      unfold guardThresholds; rw [hd_per_mul N t]
    rw [hg_eq] at hgt
    refine hgt.trans_eq ?_
    dsimp only [dotProduct, castOrbit]
    rw [← horb_shift t, ← hM_hom_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [guardRows_matHom_eq P M_mat j i]
  obtain ⟨ss, hss⟩ := prop68Cert_specSturm_witness hn_pos P M_mat hM_bd cb hcb
    s_per hs_pos hs_len d_per hd_per_per hd_bd u hu_mem_raw hu_orb_raw hu_per x_orig hx_orig_guard
  let C : Prop68Cert n r :=
    { M_mat := M_mat
      tightMask := tightMask
      v_loose := v_loose
      a_lbl := a_lbl
      s_per := s_per
      Φ_A := cb.Φ_A
      Φ_F := cb.Φ_F
      cycDegs := cb.cycDegs
      cycFacs := cb.cycFacs
      cycQuots := cb.cycQuots
      U_AF := cb.U_AF
      V_AF := cb.V_AF
      c_AF := cb.c_AF
      U_cyc := cb.U_cyc
      V_cyc := cb.V_cyc
      c_cyc := cb.c_cyc
      d_A := ss.d_A
      d_V := ss.d_V
      k_F := ss.k_F
      C_bas := ss.C_bas
      C_inv := ss.C_inv
      c_C := ss.c_C
      m_roots := ss.m_roots
      roots_p := ss.roots_p
      roots_q := ss.roots_q
      roots_a := ss.roots_a
      roots_b := ss.roots_b
      roots_W := ss.roots_W
      roots_w_poly := ss.roots_w_poly
      roots_d_poly := ss.roots_d_poly
      roots_d_W := ss.roots_d_W
      roots_eq_quots := ss.roots_eq_quots
      σ_isE := ss.σ_isE
      σ_rootIdx := ss.σ_rootIdx
      σ_order := ss.σ_order
      ψ := ss.ψ
      ψ_rest := ss.ψ_rest
      ψ_eq := ss.ψ_eq
      ψ_div_quot := ss.ψ_div_quot
      U_sq := ss.U_sq
      V_sq := ss.V_sq
      c_sq := ss.c_sq
      K_rest := ss.K_rest
      K_eq := ss.K_eq
      W_Krest_int := ss.W_Krest_int
      W_Krest_ray := ss.W_Krest_ray
      W_Keq_int := ss.W_Keq_int
      W_Keq_ray := ss.W_Keq_ray
      W_in_pos := ss.W_in_pos
      x_init := ss.x_init }
  refine ⟨C, ?_, ?_, hTightValid, ?_⟩
  · refine ⟨hM_bd, hv_loose_bd, ha_in, hs_pos, hs_le_pow, hs_len,
      hcb.hΦA_deg, fun k => (hcb.hΦA_coeff k).trans (Nat.pow_le_pow_right (by decide) hCW_le_W),
      hcb.hΦF_deg, fun k => (hcb.hΦF_coeff k).trans (Nat.pow_le_pow_right (by decide) hCW_le_W),
      fun i => ⟨(hcb.hcycQuots_spec i).2.2.1, (hcb.hcycQuots_spec i).2.2.2.1,
        fun k => ((hcb.hcycQuots_spec i).2.2.2.2.1 k).trans (Nat.pow_le_pow_right (by decide) hCW_le_W),
        (hcb.hcycQuots_spec i).2.2.2.2.2.1, (hcb.hcycQuots_spec i).2.2.2.2.2.2⟩,
      hcb.hUAF_deg, fun k => (hcb.hUAF_bd k).trans (Nat.pow_le_pow_right (by decide) hBAF_le_W),
      hcb.hVAF_deg, fun k => (hcb.hVAF_bd k).trans (Nat.pow_le_pow_right (by decide) hBAF_le_W),
      hcb.hcAF_pos, hcb.hcAF_bd.trans (Nat.pow_le_pow_right (by decide) hBAF_le_W),
      fun m_i => ⟨(hcb.hcyc_bez_spec m_i).2.2.1,
        fun k => ((hcb.hcyc_bez_spec m_i).2.2.2.2.1 k).trans (Nat.pow_le_pow_right (by decide) hBCyc_le_W),
        (hcb.hcyc_bez_spec m_i).2.2.2.1,
        fun k => ((hcb.hcyc_bez_spec m_i).2.2.2.2.2.1 k).trans (Nat.pow_le_pow_right (by decide) hBCyc_le_W),
        (hcb.hcyc_bez_spec m_i).1, (hcb.hcyc_bez_spec m_i).2.1.trans (Nat.pow_le_pow_right (by decide) hBCyc_le_W)⟩,
      hss.hd_sum, hss.hCbas_bd, hss.hCinv_bd, hss.hcC_pos, hss.hcC_bd,
      hss.hm_le, hss.hroots_bd, hss.hrows_bd, hss.hx_init_bd⟩
  · refine ⟨hv_loose_spec, hcb.hΦA_m, hcb.hΦF_m, hcb.hdeg_sum, hcb.hprod_χ, hcb.hΦF_c0, hcb.hcyc_prod,
      fun i => ⟨(hcb.hcycQuots_spec i).1, (hcb.hcycQuots_spec i).2.1⟩,
      hcb.hcAF_pos, hcb.hbezAF,
      fun m_i => ⟨(hcb.hcyc_bez_spec m_i).1, (hcb.hcyc_bez_spec m_i).2.2.2.2.2.2⟩,
      hss.hd_sum, hss.hcC_pos, hss.hC_mul, hss.hbas_A, hss.hbas_F, hss.hV_inv_mat, hss.hm_le,
      hss.hroots_alg, hss.hrows_alg⟩
  · refine ⟨ha_in_raw, hs_pos, hs_vol, hall_in, hcyc_tbl, ?_, ?_⟩
    · dsimp only [C]; rw [hd_per_eq]; exact hss.hx_init_close
    · intro j hj b_phase
      dsimp only [C]; rw [hd_per_eq]
      have hres := hss.hx_init_res j hj b_phase
      have hrow_eq : guardRows P (matHom M_mat) j = fun i => (certGuardRow P M_mat j i : ℚ) :=
        funext fun i => guardRows_matHom_eq P M_mat j i
      rw [hrow_eq]
      exact hres

theorem nontermination_iff_exists_prop68Cert {n r : ℕ} (hn_pos : 0 < n) (P : Rows n r)
    (hfunc : Labels.Functional P) (hdev : ∃ M : Vec n →+ Vec n, Labels.RealDeviation P M) :
    Nontermination P.Step ↔
      ∃ C : Prop68Cert n r,
        C.Bounded P ∧ C.AlgValid P ∧ C.TightValid P ∧ C.OrbitValid P :=
  ⟨prop68Cert_complete hn_pos P hfunc hdev, fun ⟨C, _, hAlg, _, hOrb⟩ => prop68Cert_sound P C hAlg hOrb⟩

end Prop68Completeness4d
end SLC.Unconditional.VerifiersB
end
