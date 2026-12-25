import SLC.Unconditional.VerifiersPSPACETop
import SLC.Unconditional.VerifiersPSPACE
import SLC.Unconditional.MatveevUnitData
import SLC.Unconditional.CompilersTapeAndOrbits
import SLC.Unconditional.UniversalHardness
import SLC.Concise.BranchingComplete
import Mathlib.RingTheory.AdjoinRoot

/-!
# Proposition 68 Certificate Completeness & `InPSPACE` for Theorem 65 (`VerifiersPSPACEFinal`)

This module extends `SLC.Unconditional.VerifiersPSPACETop` (`namespace SLC.Unconditional.VerifiersB`)
with `cert_E_row_witness`, `prop68Cert_complete`, `nontermination_iff_exists_prop68Cert`,
the `HasBinaryLoop` verifiers over `Prop68Cert`, **`oneSuccessorTermLang_inPSPACE`** (`#65`),
and **`theorem65_one_successor_unconditional`**.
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

section Prop68Completeness

set_option maxHeartbeats 400000 in
lemma cert_E_row_witness {n r : ℕ} (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    {Φ_F : ℤ[X]} (hΦF_m : Φ_F.Monic) (hΦF_dvd : Φ_F ∣ M_mat.charpoly)
    {s : ℕ} (hs : 0 < s) (d : ℕ → Vec n) (x_shift : Vec n)
    {u : ℕ → QVec n} (_hu_mem : ∀ t, u t ∈ subspaceF M_mat)
    (hu_orb : Orbit (T_Q M_mat) (fun t => projF M_mat (fun i => (modForcing d s t i : ℚ))) u)
    (hu_per : ∀ t, u (t + s) = u t)
    (hΦF_no_cyc : ∀ μ : ℂ, Polynomial.aeval μ Φ_F = 0 → μ ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ ^ m ≠ 1)
    (hv₀_ker : Polynomial.aeval (T_Q M_mat) (Φ_F.map (algebraMap ℤ ℚ))
      (projF M_mat (castOrbit M_mat (modForcing d s) x_shift 0) - u 0) = 0)
    (j : Fin r)
    (hguard : ∀ t : ℕ, guardThresholds P (modForcing d s) j t ≤
      guardRows P (matHom M_mat) j ⬝ᵥ castOrbit M_mat (modForcing d s) x_shift t)
    (hnz : ∃ t : ℕ, guardRows P (matHom M_mat) j ⬝ᵥ
      (T_Q M_mat ^ t) (projF M_mat (castOrbit M_mat (modForcing d s) x_shift 0) - u 0) ≠ 0) :
    let v₀ := projF M_mat (castOrbit M_mat (modForcing d s) x_shift 0) - u 0
    let fℂ := SLC.Spectral.realMatEnd (M_mat.map Int.cast)
    let gℂ := SLC.Spectral.realRowLinear (fun i => (guardRows P (matHom M_mat) j i : ℝ))
    let pℂ := fun z => SLC.Spectral.primaryPart fℂ z (SLC.Spectral.realVec (fun i => (v₀ i : ℝ)))
    ∃ (r_j : ℝ) (k_ord : ℕ) (p_j ψ ψ_rest ψ_eq ψ_div_quot : ℤ[X]),
      1 < r_j ∧ k_ord < n ∧
      SLC.Spectral.MaxOrder (SLC.Spectral.primarySupport fℂ (SLC.Spectral.realVec (fun i => (v₀ i : ℝ))))
        n (SLC.Spectral.rowCoeff fℂ gℂ pℂ) r_j k_ord ∧
      0 < (SLC.Spectral.rowCoeff fℂ gℂ pℂ r_j k_ord).re ∧
      p_j.Monic ∧ 0 < p_j.natDegree ∧ p_j ∣ Φ_F ∧ Irreducible (p_j.map (algebraMap ℤ ℚ)) ∧
      Polynomial.aeval r_j p_j = 0 ∧
      ψ.Monic ∧ ψ_rest.Monic ∧ ψ_eq.Monic ∧
      ψ ∣ Φ_F ∧ ψ_rest ∣ Φ_F ∧ ψ_eq ∣ Φ_F ∧ p_j ∣ ψ_eq ∧
      ψ * ψ_div_quot = ψ_rest * ψ_eq ^ (k_ord + 1) ∧
      IsCoprime (ψ_eq.map (algebraMap ℤ ℚ)) (ψ_eq.derivative.map (algebraMap ℤ ℚ)) ∧
      (∀ μ : ℂ, Polynomial.aeval μ ψ_rest = 0 → ‖μ‖ < r_j) ∧
      (∀ μ : ℂ, Polynomial.aeval μ ψ_eq = 0 → ‖μ‖ ≤ r_j) ∧
      (∀ t : ℕ, guardRows P (matHom M_mat) j ⬝ᵥ
        (T_Q M_mat ^ t) (Polynomial.aeval (T_Q M_mat) (ψ.map (algebraMap ℤ ℚ)) v₀) = 0) := by
  classical
  intro v₀ fℂ gℂ pℂ
  let G := guardRows P (matHom M_mat)
  let d_per := modForcing d s
  let vℂ : Fin n → ℂ := SLC.Spectral.realVec (fun i => (v₀ i : ℝ))
  have hfin : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
  obtain ⟨μ₀, d₀, hμ₀_gt, hrc₀_ne⟩ :=
    growing_mode_of_nonvanishing_F M_mat hΦF_m hΦF_dvd hΦF_no_cyc (G j) v₀ hv₀_ker hnz
  have hμ₀_mem : μ₀ ∈ SLC.Spectral.primarySupport fℂ vℂ := by
    by_contra hnot
    exact hrc₀_ne (SLC.Spectral.rowCoeff_primaryPart_eq_zero_of_notMem fℂ gℂ hnot)
  have hd₀_lt : d₀ < n := by
    by_contra hge
    exact hrc₀_ne (SLC.Spectral.rowCoeff_primaryPart_eq_zero_of_finrank_le fℂ gℂ (by rw [hfin]; omega))
  obtain ⟨e_R, C_e, m_e, N₀, hexp_R, he_R⟩ :=
    slack_eq_e_plus_rowExpansion P M_mat hs d x_shift hu_orb hu_per j
  have hpow_fℂ : ∀ t : ℕ, (fℂ ^ t) vℂ = fun i => (((T_Q M_mat ^ t) v₀ i : ℚ) : ℂ) := by
    intro t
    induction t with
    | zero => ext i; simp [vℂ, SLC.Spectral.realVec]
    | succ t iht =>
      ext i
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, iht]
      change (∑ a, (M_mat i a : ℂ) * (((T_Q M_mat ^ t) v₀ a : ℚ) : ℂ)) = _
      simp [fℂ, SLC.Spectral.realMatEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, T_Q]
  have hslack_C : ∀ᶠ t in atTop,
      (SLC.PeriodShift.slack (SLC.PeriodShift.Matrices.update (fun i => M_mat i)) d_per
        (SLC.PeriodShift.Matrices.guard G j) (fun t => (guardThresholds P d_per j t : ℝ)) x_shift t : ℂ) =
      (e_R t : ℂ) + gℂ ((fℂ ^ t) vℂ) := by
    rw [eventually_atTop]
    refine ⟨N₀, fun t ht => ?_⟩
    have hexp := congrArg (fun x : ℝ => (x : ℂ)) (hexp_R t ht)
    have hre_exp := SLC.Spectral.row_expansion_finite fℂ gℂ vℂ t
    rw [hfin] at hre_exp
    have hg_im : (gℂ ((fℂ ^ t) vℂ)).im = 0 := by
      have hg_val : gℂ ((fℂ ^ t) vℂ) = (((G j ⬝ᵥ (T_Q M_mat ^ t) v₀ : ℚ) : ℝ) : ℂ) := by
        rw [hpow_fℂ t]
        simp only [gℂ, G, SLC.Spectral.realRowLinear, LinearMap.coe_mk, AddHom.coe_mk, dotProduct,
          Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_ratCast]
        push_cast; rfl
      rw [hg_val, Complex.ofReal_im]
    have hre_eq : ((∑ z ∈ SLC.Spectral.primarySupport fℂ vℂ, ∑ l ∈ Finset.range n,
        SLC.Spectral.jordanTerm z l (SLC.Spectral.rowCoeff fℂ gℂ pℂ z l) t).re : ℂ) = gℂ ((fℂ ^ t) vℂ) := by
      rw [← hre_exp]
      exact Complex.ext rfl hg_im.symm
    rw [hexp, Complex.ofReal_add, hre_eq]
  have he_C : ∃ (C : ℝ) (D : ℕ), ∀ᶠ t in atTop, ‖(e_R t : ℂ)‖ ≤ C * (t : ℝ) ^ D := by
    refine ⟨C_e, m_e, ?_⟩
    rw [eventually_atTop]
    refine ⟨N₀, fun t ht => ?_⟩
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact he_R t ht
  have hg_nn : ∀ᶠ t in atTop, 0 ≤ SLC.PeriodShift.slack
      (SLC.PeriodShift.Matrices.update (fun i => M_mat i)) d_per
      (SLC.PeriodShift.Matrices.guard G j) (fun t => (guardThresholds P d_per j t : ℝ)) x_shift t := by
    refine Eventually.of_forall fun t => ?_
    simp only [SLC.PeriodShift.slack, SLC.PeriodShift.Matrices.guard_eq, sub_nonneg]
    have hle := hguard t
    have hcast : ((guardThresholds P d_per j t : ℚ) : ℝ) ≤
        ((∑ i : Fin n, G j i * (castOrbit M_mat d_per x_shift t i : ℚ) : ℚ) : ℝ) := by
      exact_mod_cast hle
    simpa [castOrbit, dotProduct] using hcast
  obtain ⟨r_j, k_ord, hr_gt1, hk_lt, hmax, hr_mem, heig_r, hpos_re, him_re⟩ :=
    SLC.Spectral.lemma72_of_decomposition fℂ gℂ (SLC.Spectral.sum_primaryPart fℂ vℂ).symm
      (fun z _ => by simpa [hfin] using SLC.Spectral.primaryPart_shift_pow fℂ z vℂ)
      ⟨μ₀, hμ₀_mem, d₀, hd₀_lt, hμ₀_gt, hrc₀_ne⟩ hslack_C he_C hg_nn
  have hrc_r_ne : SLC.Spectral.rowCoeff fℂ gℂ pℂ (r_j : ℂ) k_ord ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hpos_re; exact lt_irrefl 0 hpos_re
  have hΦ_vC : Polynomial.aeval fℂ (Φ_F.map (algebraMap ℤ ℂ)) vℂ = 0 := by
    ext i
    rw [cert_aeval_vec M_mat Φ_F v₀ i, hv₀_ker, Pi.zero_apply, Rat.cast_zero, Pi.zero_apply]
  have hΦ_part_zero : ∀ z ∈ SLC.Spectral.primarySupport fℂ vℂ,
      Polynomial.aeval fℂ (Φ_F.map (algebraMap ℤ ℂ)) (SLC.Spectral.primaryPart fℂ z vℂ) = 0 := by
    have hmem_sp : ∀ ν ∈ SLC.Spectral.primarySupport fℂ vℂ,
        Polynomial.aeval fℂ (Φ_F.map (algebraMap ℤ ℂ)) (SLC.Spectral.primaryPart fℂ ν vℂ) ∈
          fℂ.maxGenEigenspace ν := by
      intro ν _
      rw [SLC.Spectral.mem_maxGenEigenspace_iff_shift_pow]
      have hcomm : Commute (SLC.Spectral.shift fℂ ν ^ Module.finrank ℂ (Fin n → ℂ))
          (Polynomial.aeval fℂ (Φ_F.map (algebraMap ℤ ℂ))) := by
        rw [show SLC.Spectral.shift fℂ ν = Polynomial.aeval fℂ (Polynomial.X - Polynomial.C ν) by
          simp [SLC.Spectral.shift, Algebra.algebraMap_eq_smul_one], ← map_pow,
          Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
      rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, SLC.Spectral.primaryPart_shift_pow, map_zero]
    have hsum_0 : ∑ ν ∈ SLC.Spectral.primarySupport fℂ vℂ,
        Polynomial.aeval fℂ (Φ_F.map (algebraMap ℤ ℂ)) (SLC.Spectral.primaryPart fℂ ν vℂ) = 0 := by
      rw [← map_sum, SLC.Spectral.sum_primaryPart fℂ vℂ, hΦ_vC]
    exact (iSupIndep_iff_finsetSum_eq_imp_eq fℂ.maxGenEigenspace).mp
      fℂ.independent_maxGenEigenspace (SLC.Spectral.primarySupport fℂ vℂ)
      (fun ν => Polynomial.aeval fℂ (Φ_F.map (algebraMap ℤ ℂ)) (SLC.Spectral.primaryPart fℂ ν vℂ))
      (fun _ => 0) (fun ν hν => ⟨hmem_sp ν hν, Submodule.zero_mem _⟩) (by simpa using hsum_0)
  have hΦF_supp : ∀ z ∈ SLC.Spectral.primarySupport fℂ vℂ, Polynomial.aeval z Φ_F = 0 := by
    intro z hz
    by_contra hne
    have hΦ_z := hΦ_part_zero z hz
    have hndvd : ¬ (Polynomial.X - Polynomial.C z ∣ Φ_F.map (algebraMap ℤ ℂ)) := fun hdvd =>
      hne (by simpa [Polynomial.aeval_def, Polynomial.eval_map] using Polynomial.dvd_iff_isRoot.mp hdvd)
    obtain ⟨A_p, B_p, hAB⟩ := ((Polynomial.irreducible_X_sub_C z).coprime_iff_not_dvd.mpr hndvd).pow_left
      (m := Module.finrank ℂ (Fin n → ℂ))
    have h1 := congrArg (fun g : Module.End ℂ _ => g (SLC.Spectral.primaryPart fℂ z vℂ))
      (congrArg (Polynomial.aeval fℂ) hAB)
    rw [map_add, map_mul, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
      Module.End.mul_apply, Module.End.one_apply, map_pow,
      show Polynomial.aeval fℂ (Polynomial.X - Polynomial.C z) = SLC.Spectral.shift fℂ z by
        simp [SLC.Spectral.shift, Algebra.algebraMap_eq_smul_one],
      SLC.Spectral.primaryPart_shift_pow, map_zero, zero_add, hΦ_z, map_zero] at h1
    exact ((SLC.Spectral.mem_primarySupport_iff fℂ).mp hz) h1.symm
  have hΦF_Q_char : (M_mat.map (Int.castRingHom ℚ)).charpoly =
      (M_mat.charpoly /ₘ Φ_F).map (algebraMap ℤ ℚ) * Φ_F.map (algebraMap ℤ ℚ) := by
    have hmap : (M_mat.map (Int.castRingHom ℚ)).charpoly = M_mat.charpoly.map (algebraMap ℤ ℚ) := by
      rw [Matrix.charpoly, Matrix.charpoly, ← Polynomial.coe_mapRingHom, RingHom.map_det,
        Matrix.charmatrix_map]; rfl
    rw [hmap, ← Polynomial.map_mul]
    congr 1
    have hdiv := Polynomial.modByMonic_add_div M_mat.charpoly Φ_F
    have hmod : M_mat.charpoly %ₘ Φ_F = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd hΦF_m).mpr hΦF_dvd
    rw [hmod, zero_add] at hdiv
    rw [mul_comm, hdiv]
  obtain ⟨L_F, hLF_norm, hLF_prod⟩ :=
    monic_rat_factor_list_aux (Φ_F.map (algebraMap ℤ ℚ)).natDegree (Φ_F.map (algebraMap ℤ ℚ))
      (hΦF_m.map _) le_rfl
  let L_F_set : Finset ℚ[X] := (L_F : Multiset ℚ[X]).toFinset
  have hq_mem_spec : ∀ q ∈ L_F_set, q.Monic ∧ Irreducible q ∧
      ∃ q_Z : ℤ[X], q_Z.Monic ∧ q = q_Z.map (algebraMap ℤ ℚ) ∧ q_Z ∣ Φ_F := by
    intro q hq
    have hq_L : q ∈ L_F := Multiset.mem_coe.mp (Multiset.mem_toFinset.mp (by simpa [L_F_set] using hq))
    obtain ⟨hq_m, hq_irr⟩ := hLF_norm q hq_L
    have hq_dvd : q ∣ Φ_F.map (algebraMap ℤ ℚ) := by
      rw [← hLF_prod]; exact List.dvd_prod hq_L
    obtain ⟨q_Z, hqZ_m, hqZ_map⟩ := monic_int_of_rat_dvd hΦF_m hq_m hq_dvd
    obtain ⟨rest_Z, hrest⟩ := int_dvd_of_monic_rat_dvd hqZ_m (hqZ_map ▸ hq_dvd)
    exact ⟨hq_m, hq_irr, q_Z, hqZ_m, hqZ_map, ⟨rest_Z, hrest.symm⟩⟩
  let qZ : ℚ[X] → ℤ[X] := fun q =>
    if h : q ∈ L_F_set then Classical.choose (hq_mem_spec q h).2.2 else 1
  have hqZ_spec : ∀ q (hq : q ∈ L_F_set),
      (qZ q).Monic ∧ q = (qZ q).map (algebraMap ℤ ℚ) ∧ qZ q ∣ Φ_F := by
    intro q hq
    dsimp only [qZ]; rw [dif_pos hq]
    exact Classical.choose_spec (hq_mem_spec q hq).2.2
  have hLF_finset_prod : ∏ q ∈ L_F_set, q ^ L_F.count q = Φ_F.map (algebraMap ℤ ℚ) := by
    rw [← hLF_prod]
    have hms : (L_F : Multiset ℚ[X]).prod = L_F.prod := Multiset.prod_coe L_F
    rw [← hms]
    have hcnt : ∀ q : ℚ[X], (L_F : Multiset ℚ[X]).count q = L_F.count q := fun q => Multiset.coe_count q L_F
    simp_rw [← hcnt]
    exact (Finset.prod_multiset_count (L_F : Multiset ℚ[X])).symm
  let appears : ℚ[X] → Prop := fun q =>
    ∃ (μ : ℂ) (d : ℕ), Polynomial.aeval μ q = 0 ∧ d < n ∧ SLC.Spectral.rowCoeff fℂ gℂ pℂ μ d ≠ 0
  let hitsTopNorm : ℚ[X] → Prop := fun q =>
    appears q ∧ ∃ μ : ℂ, Polynomial.aeval μ q = 0 ∧ ‖μ‖ = r_j
  let S_eq : Finset ℚ[X] := L_F_set.filter hitsTopNorm
  let S_rest : Finset ℚ[X] := L_F_set.filter (fun q => appears q ∧ ¬ hitsTopNorm q)
  have hS_disj : Disjoint S_eq S_rest := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    exact (Finset.mem_filter.mp hq2).2.2 (Finset.mem_filter.mp hq1).2
  have hq_in_L_of_root : ∀ z : ℂ, Polynomial.aeval z Φ_F = 0 →
      minpoly ℚ z ∈ L_F_set ∧ 1 ≤ L_F.count (minpoly ℚ z) := by
    intro z hz
    have hzQ : (Φ_F.map (algebraMap ℤ ℚ)).eval₂ (algebraMap ℚ ℂ) z = 0 := by
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := by ext; simp
      simpa [Polynomial.aeval_def, Polynomial.eval₂_map, ← hcomp] using hz
    have hzQ' := hzQ
    rw [← hLF_prod, Polynomial.eval₂_list_prod] at hzQ'
    obtain ⟨q, hqL, hqz⟩ := by simpa using hzQ'
    obtain ⟨hq_m, hq_irr⟩ := hLF_norm q hqL
    have hz_int : IsIntegral ℚ z := ⟨Φ_F.map (algebraMap ℤ ℚ), hΦF_m.map _, hzQ⟩
    have hdvd_min : minpoly ℚ z ∣ q := minpoly.dvd ℚ z (by simpa [Polynomial.aeval_def] using hqz)
    rcases hdvd_min with ⟨r_f, hr_f⟩
    have hnu_min : ¬ IsUnit (minpoly ℚ z) := (minpoly.irreducible hz_int).not_isUnit
    have hru : IsUnit r_f := (hq_irr.isUnit_or_isUnit hr_f).resolve_left hnu_min
    obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hru
    have hlc := congrArg Polynomial.leadingCoeff hr_f
    rw [hq_m.leadingCoeff, Polynomial.leadingCoeff_mul, (minpoly.monic hz_int).leadingCoeff,
      one_mul, ← hc, Polynomial.leadingCoeff_C] at hlc
    have hmin_eq : minpoly ℚ z = q := by
      rw [hr_f, ← hc, ← hlc, Polynomial.C_1, mul_one]
    rw [hmin_eq]
    exact ⟨Multiset.mem_toFinset.mpr (Multiset.mem_coe.mpr hqL), List.count_pos_iff.mpr hqL⟩
  have hΦF_Q_dvd_T : ∀ q ∈ L_F_set, q ∣ (M_mat.map (Int.castRingHom ℚ)).charpoly := by
    intro q hq
    have h1 : q ∣ Φ_F.map (algebraMap ℤ ℚ) := by
      rw [← hLF_prod]; exact List.dvd_prod (Multiset.mem_toFinset.mp hq)
    exact h1.trans (by rw [hΦF_Q_char]; exact dvd_mul_left _ _)
  have hS_eq_prop : ∀ q ∈ S_eq,
      (∀ μ : ℂ, Polynomial.aeval μ q = 0 → ‖μ‖ ≤ r_j) ∧
      (∀ μ : ℂ, Polynomial.aeval μ q = 0 → ∀ d, k_ord < d → d < n →
        SLC.Spectral.rowCoeff fℂ gℂ pℂ μ d = 0) := by
    intro q hq
    have hq_L := (Finset.mem_filter.mp hq).1
    have ⟨hq_m, hq_irr⟩ := hLF_norm q (Multiset.mem_toFinset.mp hq_L)
    obtain ⟨⟨μ₀', d₀', hμ₀'_rt, hd₀'_lt, hrc₀'_ne⟩, ⟨μ_top, hμ_top_rt, hμ_top_norm⟩⟩ :=
      (Finset.mem_filter.mp hq).2
    refine ⟨fun μ hμ => ?_, fun μ hμ d hdk hdn => ?_⟩
    · have hrc_nz : SLC.Spectral.rowCoeff fℂ gℂ pℂ μ d₀' ≠ 0 := fun h0 =>
        hrc₀'_ne ((rowCoeff_eq_zero_invariant_roots M_mat (G j) v₀ hq_irr (hΦF_Q_dvd_T q hq_L)
          d₀' hμ₀'_rt hμ).mpr h0)
      have hμ_supp : μ ∈ SLC.Spectral.primarySupport fℂ vℂ := by
        by_contra hnot
        exact hrc_nz (SLC.Spectral.rowCoeff_primaryPart_eq_zero_of_notMem fℂ gℂ hnot)
      rcases hmax μ hμ_supp d₀' hd₀'_lt hrc_nz with hlt | ⟨heq, _⟩
      · exact hlt.le
      · exact heq.le
    · by_contra hrc_nz
      have hrc_top : SLC.Spectral.rowCoeff fℂ gℂ pℂ μ_top d ≠ 0 := fun h0 =>
        hrc_nz ((rowCoeff_eq_zero_invariant_roots M_mat (G j) v₀ hq_irr (hΦF_Q_dvd_T q hq_L)
          d hμ hμ_top_rt).mpr h0)
      have hμ_top_supp : μ_top ∈ SLC.Spectral.primarySupport fℂ vℂ := by
        by_contra hnot
        exact hrc_top (SLC.Spectral.rowCoeff_primaryPart_eq_zero_of_notMem fℂ gℂ hnot)
      rcases hmax μ_top hμ_top_supp d hdn hrc_top with hlt | ⟨_, hle⟩
      · linarith
      · omega
  have hS_rest_prop : ∀ q ∈ S_rest, ∀ μ : ℂ, Polynomial.aeval μ q = 0 → ‖μ‖ < r_j := by
    intro q hq μ hμ
    have hq_L := (Finset.mem_filter.mp hq).1
    have ⟨hq_m, hq_irr⟩ := hLF_norm q (Multiset.mem_toFinset.mp hq_L)
    obtain ⟨⟨μ₀', d₀', hμ₀'_rt, hd₀'_lt, hrc₀'_ne⟩, hnot_top⟩ := (Finset.mem_filter.mp hq).2
    have hrc_nz : SLC.Spectral.rowCoeff fℂ gℂ pℂ μ d₀' ≠ 0 := fun h0 =>
      hrc₀'_ne ((rowCoeff_eq_zero_invariant_roots M_mat (G j) v₀ hq_irr (hΦF_Q_dvd_T q hq_L)
        d₀' hμ₀'_rt hμ).mpr h0)
    have hμ_supp : μ ∈ SLC.Spectral.primarySupport fℂ vℂ := by
      by_contra hnot
      exact hrc_nz (SLC.Spectral.rowCoeff_primaryPart_eq_zero_of_notMem fℂ gℂ hnot)
    rcases hmax μ hμ_supp d₀' hd₀'_lt hrc_nz with hlt | ⟨heq, _⟩
    · exact hlt
    · exfalso; apply hnot_top; exact ⟨⟨μ₀', d₀', hμ₀'_rt, hd₀'_lt, hrc₀'_ne⟩, μ, hμ, heq⟩
  let p_min := minpoly ℚ (r_j : ℂ)
  have hp_min_mem : p_min ∈ S_eq := by
    obtain ⟨hp_L, _⟩ := hq_in_L_of_root (r_j : ℂ) (hΦF_supp (r_j : ℂ) hr_mem)
    refine Finset.mem_filter.mpr ⟨hp_L, ⟨⟨(r_j : ℂ), k_ord, ?_, hk_lt, hrc_r_ne⟩,
      (r_j : ℂ), ?_, by simp [abs_of_pos (zero_lt_one.trans hr_gt1)]⟩⟩
    · exact minpoly.aeval ℚ (r_j : ℂ)
    · exact minpoly.aeval ℚ (r_j : ℂ)
  let p_j := qZ p_min
  let ψ_eq : ℤ[X] := ∏ q ∈ S_eq, qZ q
  let ψ_rest : ℤ[X] := ∏ q ∈ S_rest, qZ q ^ L_F.count q
  let ψ : ℤ[X] := ψ_rest * ∏ q ∈ S_eq, qZ q ^ min (L_F.count q) (k_ord + 1)
  let ψ_div_quot : ℤ[X] := ∏ q ∈ S_eq, qZ q ^ (k_ord + 1 - min (L_F.count q) (k_ord + 1))
  have hpj_L : p_min ∈ L_F_set := (Finset.mem_filter.mp hp_min_mem).1
  have hpj_spec := hqZ_spec p_min hpj_L
  have hpj_deg : 0 < p_j.natDegree := by
    have h1 := (hq_mem_spec p_min hpj_L).2.1.natDegree_pos
    rw [hpj_spec.2.1, hpj_spec.1.natDegree_map (algebraMap ℤ ℚ)] at h1
    exact h1
  have hpj_irr : Irreducible (p_j.map (algebraMap ℤ ℚ)) := by
    rw [← hpj_spec.2.1]; exact (hq_mem_spec p_min hpj_L).2.1
  have hpj_rt : Polynomial.aeval r_j p_j = 0 := by
    have h1 : Polynomial.aeval (r_j : ℂ) p_j = 0 := by
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := by ext; simp
      have h2 := minpoly.aeval ℚ (r_j : ℂ)
      change Polynomial.aeval (r_j : ℂ) p_min = 0 at h2
      rwa [hpj_spec.2.1, Polynomial.aeval_map_algebraMap] at h2
    have h_cast : ((Polynomial.aeval r_j p_j : ℝ) : ℂ) = Polynomial.aeval (r_j : ℂ) p_j := by
      have hcomp : Complex.ofRealHom.comp (algebraMap ℤ ℝ) = algebraMap ℤ ℂ := by ext; simp
      have hh := Polynomial.hom_eval₂ p_j (algebraMap ℤ ℝ) Complex.ofRealHom r_j
      rw [hcomp] at hh
      change (Complex.ofRealHom (Polynomial.aeval r_j p_j)) =
        Polynomial.eval₂ (algebraMap ℤ ℂ) (Complex.ofRealHom r_j) p_j
      rw [Polynomial.aeval_def]
      exact hh
    apply Complex.ofReal_injective
    rw [h_cast, h1, Complex.ofReal_zero]
  have hψ_eq_m : ψ_eq.Monic := Polynomial.monic_prod_of_monic _ _ fun q hq =>
    (hqZ_spec q (Finset.mem_filter.mp hq).1).1
  have hψ_rest_m : ψ_rest.Monic := Polynomial.monic_prod_of_monic _ _ fun q hq =>
    ((hqZ_spec q (Finset.mem_filter.mp hq).1).1).pow _
  have hψ_m : ψ.Monic := hψ_rest_m.mul (Polynomial.monic_prod_of_monic _ _ fun q hq =>
    ((hqZ_spec q (Finset.mem_filter.mp hq).1).1).pow _)
  have hpj_dvd_eq : p_j ∣ ψ_eq := Finset.dvd_prod_of_mem _ hp_min_mem
  have hmul_eq : ψ * ψ_div_quot = ψ_rest * ψ_eq ^ (k_ord + 1) := by
    dsimp only [ψ, ψ_div_quot, ψ_eq]
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    have h1 : (∏ q ∈ S_eq, qZ q ^ min (L_F.count q) (k_ord + 1) *
          qZ q ^ (k_ord + 1 - min (L_F.count q) (k_ord + 1))) =
        ∏ q ∈ S_eq, qZ q ^ (k_ord + 1) := by
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [← pow_add, show min (L_F.count q) (k_ord + 1) + (k_ord + 1 - min (L_F.count q) (k_ord + 1)) =
        k_ord + 1 by omega]
    rw [h1, ← Finset.prod_pow]
  have h_sub_dvd : ∀ (S : Finset ℚ[X]) (e : ℚ[X] → ℕ),
      S ⊆ L_F_set → (∀ q ∈ S, e q ≤ L_F.count q) →
      (∏ q ∈ S, qZ q ^ e q) ∣ Φ_F := by
    intro S e hS he
    have hm_S : (∏ q ∈ S, qZ q ^ e q).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun q hq => ((hqZ_spec q (hS hq)).1).pow _
    have hdvdQ : (∏ q ∈ S, qZ q ^ e q).map (algebraMap ℤ ℚ) ∣ Φ_F.map (algebraMap ℤ ℚ) := by
      rw [Polynomial.map_prod, ← hLF_finset_prod]
      have hsub1 : (∏ q ∈ S, (qZ q ^ e q).map (algebraMap ℤ ℚ)) ∣ ∏ q ∈ S, q ^ L_F.count q := by
        refine Finset.prod_dvd_prod_of_dvd _ _ fun q hq => ?_
        rw [Polynomial.map_pow, ← (hqZ_spec q (hS hq)).2.1]
        exact pow_dvd_pow q (he q hq)
      have hsub2 : (∏ q ∈ S, q ^ L_F.count q) ∣ ∏ q ∈ L_F_set, q ^ L_F.count q :=
        Finset.prod_dvd_prod_of_subset S L_F_set _ hS
      exact hsub1.trans hsub2
    obtain ⟨q_r, hqr⟩ := int_dvd_of_monic_rat_dvd hm_S hdvdQ
    exact ⟨q_r, hqr.symm⟩
  have hψ_rest_dvd : ψ_rest ∣ Φ_F := h_sub_dvd S_rest (fun q => L_F.count q)
    (Finset.filter_subset _ _) (fun _ _ => le_rfl)
  have hψ_eq_dvd : ψ_eq ∣ Φ_F := by
    have h1 := h_sub_dvd S_eq (fun _ => 1) (Finset.filter_subset _ _) fun q hq =>
      List.count_pos_iff.mpr (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hq).1)
    simpa only [pow_one] using h1
  have hψ_dvd : ψ ∣ Φ_F := by
    have h_union_dvd : (ψ_rest * ∏ q ∈ S_eq, qZ q ^ L_F.count q) ∣ Φ_F := by
      let e_all : ℚ[X] → ℕ := fun q => L_F.count q
      have h_eq_prod : ψ_rest * ∏ q ∈ S_eq, qZ q ^ L_F.count q =
          ∏ q ∈ S_rest ∪ S_eq, qZ q ^ e_all q := by
        rw [Finset.prod_union hS_disj.symm]
      rw [h_eq_prod]
      exact h_sub_dvd (S_rest ∪ S_eq) e_all
        (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (fun _ _ => le_rfl)
    have h_ψ_le : ψ ∣ ψ_rest * ∏ q ∈ S_eq, qZ q ^ L_F.count q :=
      mul_dvd_mul_left _ (Finset.prod_dvd_prod_of_dvd _ _ fun q _ =>
        pow_dvd_pow _ (Nat.min_le_left _ _))
    exact h_ψ_le.trans h_union_dvd
  have hψ_eq_cop : IsCoprime (ψ_eq.map (algebraMap ℤ ℚ)) (ψ_eq.derivative.map (algebraMap ℤ ℚ)) := by
    refine coprime_of_no_common_complex_root hψ_eq_m.ne_zero fun μ hμ_eq hμ_der => ?_
    have hμ_map : (ψ_eq.map (algebraMap ℤ ℂ)).eval μ = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hμ_eq
    have hμ_der_map : (ψ_eq.map (algebraMap ℤ ℂ)).derivative.eval μ = 0 := by
      rw [Polynomial.derivative_map]
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hμ_der
    have hprod_C : ψ_eq.map (algebraMap ℤ ℂ) = ∏ q ∈ S_eq, q.map (algebraMap ℚ ℂ) := by
      dsimp only [ψ_eq]
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq_eq := (hqZ_spec q (Finset.mem_filter.mp hq).1).2.1
      conv_rhs => rw [hq_eq, Polynomial.map_map]
      rfl
    rw [hprod_C, Polynomial.eval_prod] at hμ_map
    obtain ⟨q₀, hq₀_S, hq₀_rt⟩ := Finset.prod_eq_zero_iff.mp hμ_map
    have hq₀_L := (Finset.mem_filter.mp hq₀_S).1
    have ⟨hq₀_m, hq₀_irr⟩ := hLF_norm q₀ (Multiset.mem_toFinset.mp hq₀_L)
    have hμ_q₀ : Polynomial.aeval μ q₀ = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hq₀_rt
    have h_other_ne : ∀ q ∈ S_eq.erase q₀, (q.map (algebraMap ℚ ℂ)).eval μ ≠ 0 := by
      intro q hq hq_rt
      have hne := (Finset.mem_erase.mp hq).1
      have hq_L := (Finset.mem_filter.mp (Finset.mem_erase.mp hq).2).1
      have hq_irr := (hq_mem_spec q hq_L).2.1
      have hq_m := (hq_mem_spec q hq_L).1
      have hz_int : IsIntegral ℚ μ := ⟨q₀, hq₀_m, hμ_q₀⟩
      have hmin1 : minpoly ℚ μ = q₀ := by
        obtain ⟨r, hr⟩ := minpoly.dvd ℚ μ hμ_q₀
        have hru := (hq₀_irr.isUnit_or_isUnit hr).resolve_left (minpoly.irreducible hz_int).not_isUnit
        obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hru
        have hlc := congrArg Polynomial.leadingCoeff hr
        rw [hq₀_m.leadingCoeff, Polynomial.leadingCoeff_mul, (minpoly.monic hz_int).leadingCoeff,
          one_mul, ← hc, Polynomial.leadingCoeff_C] at hlc
        rw [hr, ← hc, ← hlc, Polynomial.C_1, mul_one]
      have hmin2 : minpoly ℚ μ = q := by
        have hμ_q : Polynomial.aeval μ q = 0 := by
          simpa [Polynomial.aeval_def, Polynomial.eval_map] using hq_rt
        obtain ⟨r, hr⟩ := minpoly.dvd ℚ μ hμ_q
        have hru := (hq_irr.isUnit_or_isUnit hr).resolve_left (minpoly.irreducible hz_int).not_isUnit
        obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hru
        have hlc := congrArg Polynomial.leadingCoeff hr
        rw [hq_m.leadingCoeff, Polynomial.leadingCoeff_mul, (minpoly.monic hz_int).leadingCoeff,
          one_mul, ← hc, Polynomial.leadingCoeff_C] at hlc
        rw [hr, ← hc, ← hlc, Polynomial.C_1, mul_one]
      exact hne (hmin2.symm.trans hmin1)
    have hsplit_eq : ψ_eq.map (algebraMap ℤ ℂ) =
        q₀.map (algebraMap ℚ ℂ) * ∏ q ∈ S_eq.erase q₀, q.map (algebraMap ℚ ℂ) := by
      rw [hprod_C, ← Finset.mul_prod_erase S_eq _ hq₀_S]
    rw [hsplit_eq, Polynomial.derivative_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, hq₀_rt, zero_mul, add_zero, mul_eq_zero] at hμ_der_map
    rcases hμ_der_map with hder0 | hprod0
    · have hsep : q₀.Separable := hq₀_irr.separable
      have hsepC : (q₀.map (algebraMap ℚ ℂ)).Separable := hsep.map
      obtain ⟨u_s, v_s, huv_s⟩ := hsepC
      have hX_dvd : Polynomial.X - Polynomial.C μ ∣ q₀.map (algebraMap ℚ ℂ) :=
        Polynomial.dvd_iff_isRoot.mpr hq₀_rt
      have hX_der : Polynomial.X - Polynomial.C μ ∣ (q₀.map (algebraMap ℚ ℂ)).derivative :=
        Polynomial.dvd_iff_isRoot.mpr hder0
      have hX_one : Polynomial.X - Polynomial.C μ ∣ (1 : ℂ[X]) := by
        rw [← huv_s]
        exact dvd_add (dvd_mul_of_dvd_right hX_dvd _) (dvd_mul_of_dvd_right hX_der _)
      exact (Polynomial.irreducible_X_sub_C μ).not_isUnit (isUnit_of_dvd_one hX_one)
    · rw [Polynomial.eval_prod] at hprod0
      obtain ⟨q, hq, hqrt⟩ := Finset.prod_eq_zero_iff.mp hprod0
      exact h_other_ne q hq hqrt
  have hψ_rest_lt : ∀ μ : ℂ, Polynomial.aeval μ ψ_rest = 0 → ‖μ‖ < r_j := by
    intro μ hμ
    have h1 : (ψ_rest.map (algebraMap ℤ ℂ)).eval μ = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hμ
    have hprod_r : ψ_rest.map (algebraMap ℤ ℂ) =
        ∏ q ∈ S_rest, (q.map (algebraMap ℚ ℂ)) ^ L_F.count q := by
      dsimp only [ψ_rest]; rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq_C : (qZ q).map (algebraMap ℤ ℂ) = q.map (algebraMap ℚ ℂ) := by
        have hq_eq := (hqZ_spec q (Finset.mem_filter.mp hq).1).2.1
        conv_rhs => rw [hq_eq, Polynomial.map_map]
        rfl
      rw [Polynomial.map_pow, hq_C]
    rw [hprod_r, Polynomial.eval_prod] at h1
    obtain ⟨q, hqS, hqrt⟩ := Finset.prod_eq_zero_iff.mp h1
    rw [Polynomial.eval_pow] at hqrt
    have hqrt' := eq_zero_of_pow_eq_zero hqrt
    exact hS_rest_prop q hqS μ (by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hqrt')
  have hψ_eq_le : ∀ μ : ℂ, Polynomial.aeval μ ψ_eq = 0 → ‖μ‖ ≤ r_j := by
    intro μ hμ
    have h1 : (ψ_eq.map (algebraMap ℤ ℂ)).eval μ = 0 := by
      simpa [Polynomial.aeval_def, Polynomial.eval_map] using hμ
    have hprod_e : ψ_eq.map (algebraMap ℤ ℂ) = ∏ q ∈ S_eq, q.map (algebraMap ℚ ℂ) := by
      dsimp only [ψ_eq]; rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun q hq => ?_
      have hq_eq := (hqZ_spec q (Finset.mem_filter.mp hq).1).2.1
      conv_rhs => rw [hq_eq, Polynomial.map_map]
      rfl
    rw [hprod_e, Polynomial.eval_prod] at h1
    obtain ⟨q, hqS, hqrt⟩ := Finset.prod_eq_zero_iff.mp h1
    exact (hS_eq_prop q hqS).1 μ (by rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hqrt)
  have hψ_ann_all : ∀ t : ℕ, G j ⬝ᵥ (T_Q M_mat ^ t)
      (Polynomial.aeval (T_Q M_mat) (ψ.map (algebraMap ℤ ℚ)) v₀) = 0 := by
    intro t
    apply Rat.cast_injective (α := ℂ)
    rw [Rat.cast_zero]
    have hg_eq : ((G j ⬝ᵥ (T_Q M_mat ^ t) (Polynomial.aeval (T_Q M_mat) (ψ.map (algebraMap ℤ ℚ)) v₀) : ℚ) : ℂ) =
        gℂ (Polynomial.aeval fℂ (Polynomial.X ^ t * ψ.map (algebraMap ℤ ℂ)) vℂ) := by
      have hvec : Polynomial.aeval fℂ (Polynomial.X ^ t * ψ.map (algebraMap ℤ ℂ)) vℂ =
          fun i0 => (((T_Q M_mat ^ t) (Polynomial.aeval (T_Q M_mat) (ψ.map (algebraMap ℤ ℚ)) v₀) i0 : ℚ) : ℂ) := by
        rw [map_mul, map_pow, Polynomial.aeval_X, Module.End.mul_apply]
        have h1 : Polynomial.aeval fℂ (ψ.map (algebraMap ℤ ℂ)) vℂ =
            SLC.Spectral.realVec fun a => ((Polynomial.aeval (T_Q M_mat) (ψ.map (algebraMap ℤ ℚ)) v₀) a : ℝ) := by
          ext i0; exact cert_aeval_vec M_mat ψ v₀ i0
        rw [h1]
        clear h1
        induction t with
        | zero => ext i0; simp [SLC.Spectral.realVec]
        | succ t iht =>
          ext i0
          rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, iht]
          change (∑ a, (M_mat i0 a : ℂ) * (((T_Q M_mat ^ t) _ a : ℚ) : ℂ)) = _
          simp [T_Q, fℂ, SLC.Spectral.realMatEnd, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      rw [hvec]
      simp [gℂ, G, SLC.Spectral.realRowLinear, dotProduct]
    rw [hg_eq]
    conv_lhs => rw [← SLC.Spectral.sum_primaryPart fℂ vℂ]
    rw [map_sum, map_sum]
    refine Finset.sum_eq_zero fun μ hμ => ?_
    let u_μ := SLC.Spectral.primaryPart fℂ μ vℂ
    have hu_nil : (SLC.Spectral.shift fℂ μ ^ n) u_μ = 0 := by
      simpa [hfin] using SLC.Spectral.primaryPart_shift_pow fℂ μ vℂ
    have hμ_Φ := hΦF_supp μ hμ
    obtain ⟨hq_L, hq_cnt⟩ := hq_in_L_of_root μ hμ_Φ
    let q := minpoly ℚ μ
    have hcnt_nil : (SLC.Spectral.shift fℂ μ ^ L_F.count q) u_μ = 0 := by
      have hsplit_Φ : Φ_F.map (algebraMap ℤ ℚ) = q ^ L_F.count q *
          ∏ q' ∈ L_F_set.erase q, q' ^ L_F.count q' := by
        rw [← hLF_finset_prod, ← Finset.mul_prod_erase L_F_set _ hq_L]
      let R_q := (∏ q' ∈ L_F_set.erase q, q' ^ L_F.count q').map (algebraMap ℚ ℂ)
      have hq_sep : (q.map (algebraMap ℚ ℂ)).Separable :=
        ((hq_mem_spec q hq_L).2.1.separable).map
      obtain ⟨q_C, hq_C_eq⟩ := Polynomial.dvd_iff_isRoot.mpr (by
        simpa [Polynomial.aeval_def, Polynomial.eval_map] using minpoly.aeval ℚ μ :
        (q.map (algebraMap ℚ ℂ)).IsRoot μ)
      have hqC_ndvd : ¬ (Polynomial.X - Polynomial.C μ ∣ q_C) := by
        intro hd
        have hd2 : (Polynomial.X - Polynomial.C μ) ^ 2 ∣ q.map (algebraMap ℚ ℂ) := by
          rw [hq_C_eq, sq]; exact mul_dvd_mul_left _ hd
        have hder : Polynomial.X - Polynomial.C μ ∣ (q.map (algebraMap ℚ ℂ)).derivative := by
          obtain ⟨w, hw⟩ := hd2
          rw [hw, sq, mul_assoc, Polynomial.derivative_mul, Polynomial.derivative_sub,
            Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul]
          exact dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
        obtain ⟨u_s, v_s, huv_s⟩ := hq_sep
        have hX_rt : Polynomial.X - Polynomial.C μ ∣ q.map (algebraMap ℚ ℂ) :=
          Polynomial.dvd_iff_isRoot.mpr (by
            rw [Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
            exact minpoly.aeval ℚ μ)
        have hX_one : Polynomial.X - Polynomial.C μ ∣ (1 : ℂ[X]) := by
          rw [← huv_s]
          exact dvd_add (dvd_mul_of_dvd_right hX_rt u_s) (dvd_mul_of_dvd_right hder v_s)
        exact (Polynomial.irreducible_X_sub_C μ).not_isUnit (isUnit_of_dvd_one hX_one)
      have hRq_ndvd : ¬ (Polynomial.X - Polynomial.C μ ∣ R_q) := by
        intro hd
        have hr0 : R_q.eval μ = 0 := Polynomial.dvd_iff_isRoot.mp hd
        dsimp only [R_q] at hr0
        rw [Polynomial.map_prod, Polynomial.eval_prod] at hr0
        obtain ⟨q', hq', hq'_rt⟩ := Finset.prod_eq_zero_iff.mp hr0
        have hne := (Finset.mem_erase.mp hq').1
        have hq'_L := (Finset.mem_erase.mp hq').2
        rw [Polynomial.map_pow, Polynomial.eval_pow] at hq'_rt
        have hqrt0 := eq_zero_of_pow_eq_zero hq'_rt
        have hμ_q' : Polynomial.aeval μ q' = 0 := by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map]; exact hqrt0
        have hq'_m := (hq_mem_spec q' hq'_L).1
        have hq'_irr := (hq_mem_spec q' hq'_L).2.1
        have hz_int : IsIntegral ℚ μ := ⟨q, (hq_mem_spec q hq_L).1, minpoly.aeval ℚ μ⟩
        obtain ⟨r, hr⟩ := minpoly.dvd ℚ μ hμ_q'
        have hru := (hq'_irr.isUnit_or_isUnit hr).resolve_left (minpoly.irreducible hz_int).not_isUnit
        obtain ⟨c, _, hc⟩ := Polynomial.isUnit_iff.mp hru
        have hlc := congrArg Polynomial.leadingCoeff hr
        rw [hq'_m.leadingCoeff, Polynomial.leadingCoeff_mul, (minpoly.monic hz_int).leadingCoeff,
          one_mul, ← hc, Polynomial.leadingCoeff_C] at hlc
        have hqq' : q' = q := by rw [hr, ← hc, ← hlc, Polynomial.C_1, mul_one]
        exact hne hqq'
      let rest_C := q_C ^ L_F.count q * R_q
      have hΦ_C_eq : Φ_F.map (algebraMap ℤ ℂ) = (Polynomial.X - Polynomial.C μ) ^ L_F.count q * rest_C := by
        have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ := by ext; simp
        rw [← hcomp, ← Polynomial.map_map, hsplit_Φ, Polynomial.map_mul, Polynomial.map_pow,
          hq_C_eq, mul_pow]
        dsimp only [rest_C, R_q]; ring
      have hrest_ndvd : ¬ (Polynomial.X - Polynomial.C μ ∣ rest_C) := by
        intro hd
        rcases (Polynomial.irreducible_X_sub_C μ).prime.dvd_or_dvd hd with h1 | h2
        · exact hqC_ndvd ((Polynomial.irreducible_X_sub_C μ).prime.dvd_of_dvd_pow h1)
        · exact hRq_ndvd h2
      have hcop := ((Polynomial.irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr hrest_ndvd).pow_left (m := n)
      obtain ⟨A_p, B_p, hAB⟩ := hcop
      have hΦ_u0 : Polynomial.aeval fℂ (Φ_F.map (algebraMap ℤ ℂ)) u_μ = 0 :=
        hΦ_part_zero μ hμ
      have h1 := congrArg (fun g : Module.End ℂ _ => g ((SLC.Spectral.shift fℂ μ ^ L_F.count q) u_μ))
        (congrArg (Polynomial.aeval fℂ) hAB)
      rw [map_add, map_mul, map_mul, map_one, LinearMap.add_apply, Module.End.mul_apply,
        Module.End.mul_apply, Module.End.one_apply, map_pow,
        show Polynomial.aeval fℂ (Polynomial.X - Polynomial.C μ) = SLC.Spectral.shift fℂ μ by
          simp [SLC.Spectral.shift, Algebra.algebraMap_eq_smul_one]] at h1
      have hnil_q : (SLC.Spectral.shift fℂ μ ^ n) ((SLC.Spectral.shift fℂ μ ^ L_F.count q) u_μ) = 0 := by
        rw [← Module.End.mul_apply, ← pow_add, show n + L_F.count q = L_F.count q + n by omega,
          pow_add, Module.End.mul_apply, hu_nil, map_zero]
      rw [hnil_q, map_zero, zero_add] at h1
      have hrest_kill : Polynomial.aeval fℂ rest_C ((SLC.Spectral.shift fℂ μ ^ L_F.count q) u_μ) = 0 := by
        rw [show SLC.Spectral.shift fℂ μ = Polynomial.aeval fℂ (Polynomial.X - Polynomial.C μ) by
          simp [SLC.Spectral.shift, Algebra.algebraMap_eq_smul_one], ← map_pow,
          ← Module.End.mul_apply, ← map_mul, mul_comm rest_C _, ← hΦ_C_eq, hΦ_u0]
      rw [hrest_kill, map_zero] at h1
      exact h1.symm
    by_cases happ : appears q
    · have hX_dvd_q : Polynomial.X - Polynomial.C μ ∣ q.map (algebraMap ℚ ℂ) :=
        Polynomial.dvd_iff_isRoot.mpr (by simpa [Polynomial.aeval_def, Polynomial.eval_map] using minpoly.aeval ℚ μ)
      have hq_C_eq : (qZ q).map (algebraMap ℤ ℂ) = q.map (algebraMap ℚ ℂ) := by
        have hq_map := (hqZ_spec q hq_L).2.1
        conv_rhs => rw [hq_map, Polynomial.map_map]
        rfl
      by_cases htop : hitsTopNorm q
      · have hqS : q ∈ S_eq := Finset.mem_filter.mpr ⟨hq_L, htop⟩
        let m_e := min (L_F.count q) (k_ord + 1)
        have hdvd_ψ : (Polynomial.X - Polynomial.C μ) ^ m_e ∣
            Polynomial.X ^ t * ψ.map (algebraMap ℤ ℂ) := by
          have h1 : (qZ q ^ m_e).map (algebraMap ℤ ℂ) ∣ ψ.map (algebraMap ℤ ℂ) := by
            apply Polynomial.map_dvd
            exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hqS) _
          have h2 : (Polynomial.X - Polynomial.C μ) ^ m_e ∣ (qZ q ^ m_e).map (algebraMap ℤ ℂ) := by
            rw [Polynomial.map_pow, hq_C_eq]
            exact pow_dvd_pow_of_dvd hX_dvd_q m_e
          exact dvd_mul_of_dvd_right (h2.trans h1) _
        refine shift_aeval_zero_of_rowCoeff_zero fℂ gℂ u_μ hu_nil m_e ?_ _ hdvd_ψ
        intro d hmd hdn
        by_cases hle : L_F.count q ≤ k_ord + 1
        · have hm_eq : m_e = L_F.count q := Nat.min_eq_left hle
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hm_eq ▸ hmd)
          rw [hk, add_comm, pow_add, Module.End.mul_apply, hcnt_nil, map_zero, map_zero]
        · have hm_eq : m_e = k_ord + 1 := Nat.min_eq_right (by omega)
          exact (hS_eq_prop q hqS).2 μ (minpoly.aeval ℚ μ) d (by omega) hdn
      · have hqS : q ∈ S_rest := Finset.mem_filter.mpr ⟨hq_L, happ, htop⟩
        have hdvd_ψ : (Polynomial.X - Polynomial.C μ) ^ L_F.count q ∣
            Polynomial.X ^ t * ψ.map (algebraMap ℤ ℂ) := by
          have h1 : (qZ q ^ L_F.count q).map (algebraMap ℤ ℂ) ∣ ψ.map (algebraMap ℤ ℂ) := by
            apply Polynomial.map_dvd
            exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hqS) _
          have h2 : (Polynomial.X - Polynomial.C μ) ^ L_F.count q ∣ (qZ q ^ L_F.count q).map (algebraMap ℤ ℂ) := by
            rw [Polynomial.map_pow, hq_C_eq]
            exact pow_dvd_pow_of_dvd hX_dvd_q (L_F.count q)
          exact dvd_mul_of_dvd_right (h2.trans h1) _
        refine shift_aeval_zero_of_rowCoeff_zero fℂ gℂ u_μ hu_nil (L_F.count q) ?_ _ hdvd_ψ
        intro d hmd hdn
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hmd
        rw [hk, add_comm, pow_add, Module.End.mul_apply, hcnt_nil, map_zero, map_zero]
    · refine shift_aeval_zero_of_rowCoeff_zero fℂ gℂ u_μ hu_nil 0 ?_ _ (by simp)
      intro d _ hdn
      by_contra hnz_rc
      exact happ ⟨μ, d, minpoly.aeval ℚ μ, hdn, hnz_rc⟩
  exact ⟨r_j, k_ord, p_j, ψ, ψ_rest, ψ_eq, ψ_div_quot, hr_gt1, hk_lt, hmax, hpos_re,
    hpj_spec.1, hpj_deg, hpj_spec.2.2, hpj_irr, hpj_rt,
    hψ_m, hψ_rest_m, hψ_eq_m, hψ_dvd, hψ_rest_dvd, hψ_eq_dvd, hpj_dvd_eq,
    hmul_eq, hψ_eq_cop, hψ_rest_lt, hψ_eq_le, hψ_ann_all⟩

lemma poly_nat_mono (p : Polynomial ℕ) {a b : ℕ} (hab : a ≤ b) : p.eval a ≤ p.eval b := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range]
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab i)

lemma matHom_mat_eq {n : ℕ} (M : Vec n →+ Vec n) :
    matHom (SLC.Concise.GuardOrbit.mat M) = M := by
  apply AddMonoidHom.ext
  intro x
  ext i
  change (∑ j : Fin n, SLC.Concise.GuardOrbit.mat M i j * x j) = M x i
  rw [Labels.entry M x i]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [SLC.Concise.GuardOrbit.mat, mul_comm]

lemma divByMonic_coeff_bound {p q R : ℤ[X]} (hp : p.Monic)
    {D_p B_p D_R B_R : ℕ} (hdp : p.natDegree ≤ D_p)
    (hbp : ∀ i, (p.coeff i).natAbs ≤ 2 ^ B_p)
    (hdR : R.natDegree ≤ D_R) (hbR : ∀ i, (R.coeff i).natAbs ≤ 2 ^ B_R)
    (hmul : p * q = R) :
    q.natDegree ≤ D_R ∧ ∀ i, (q.coeff i).natAbs ≤ 2 ^ (B_R + D_R * (D_p + 1 + B_p)) := by
  have hq_deg : q.natDegree ≤ D_R := by
    by_cases hq0 : q = 0
    · rw [hq0, Polynomial.natDegree_zero]; exact Nat.zero_le _
    · have heq := congrArg Polynomial.natDegree hmul
      rw [hp.natDegree_mul' hq0] at heq
      omega
  refine ⟨hq_deg, fun i => ?_⟩
  by_cases hi : q.natDegree < i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, Int.natAbs_zero]; exact Nat.zero_le _
  have hi_le : i ≤ q.natDegree := Nat.le_of_not_lt hi
  have hstep : ∀ k : ℕ, k ≤ q.natDegree →
      (q.coeff (q.natDegree - k)).natAbs ≤ (D_p + 1) ^ k * 2 ^ (B_R + k * B_p) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk_le
      let idx := q.natDegree - k
      have hR_c := congrArg (fun f : ℤ[X] => f.coeff (p.natDegree + idx)) hmul
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => p.coeff a * q.coeff b)] at hR_c
      have hsplit : (∑ a ∈ Finset.range (p.natDegree + idx + 1), p.coeff a * q.coeff (p.natDegree + idx - a)) =
          p.coeff p.natDegree * q.coeff idx +
            ∑ a ∈ Finset.range p.natDegree, p.coeff a * q.coeff (p.natDegree + idx - a) := by
        rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p.natDegree + idx + 1)) (fun a => a ≤ p.natDegree)]
        have hgt0 : ∑ a ∈ (Finset.range (p.natDegree + idx + 1)).filter (fun a => ¬ a ≤ p.natDegree),
            p.coeff a * q.coeff (p.natDegree + idx - a) = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          have hnot := (Finset.mem_filter.mp ha).2
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < a), zero_mul]
        rw [hgt0, add_zero]
        have hfilt : (Finset.range (p.natDegree + idx + 1)).filter (fun a => a ≤ p.natDegree) =
            insert p.natDegree (Finset.range p.natDegree) := by
          ext a
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
          omega
        rw [hfilt, Finset.sum_insert (Finset.notMem_range_self), Nat.add_sub_cancel_left]
      rw [hsplit, hp.coeff_natDegree, one_mul] at hR_c
      have hq_eq : q.coeff idx = R.coeff (p.natDegree + idx) -
          ∑ a ∈ Finset.range p.natDegree, p.coeff a * q.coeff (p.natDegree + idx - a) := by linarith
      rw [show q.natDegree - k = idx from rfl, hq_eq]
      refine (Int.natAbs_sub_le _ _).trans ?_
      have hR_bd : (R.coeff (p.natDegree + idx)).natAbs ≤ 2 ^ B_R := hbR _
      cases k with
      | zero =>
        have hsum0 : ∑ a ∈ Finset.range p.natDegree, p.coeff a * q.coeff (p.natDegree + idx - a) = 0 := by
          refine Finset.sum_eq_zero fun a ha => ?_
          have ha' := Finset.mem_range.mp ha
          have hgt : q.natDegree < p.natDegree + idx - a := by dsimp [idx]; omega
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
        simpa [hsum0] using hR_bd
      | succ k' =>
        have hsum_bd : (∑ a ∈ Finset.range p.natDegree, p.coeff a * q.coeff (p.natDegree + idx - a)).natAbs ≤
            D_p * (2 ^ B_p * ((D_p + 1) ^ k' * 2 ^ (B_R + k' * B_p))) := by
          refine (Int.natAbs_sum_le _ _).trans ?_
          calc ∑ a ∈ Finset.range p.natDegree, (p.coeff a * q.coeff (p.natDegree + idx - a)).natAbs
              ≤ ∑ _a ∈ Finset.range p.natDegree, 2 ^ B_p * ((D_p + 1) ^ k' * 2 ^ (B_R + k' * B_p)) := by
                refine Finset.sum_le_sum fun a ha => ?_
                have ha' := Finset.mem_range.mp ha
                rw [Int.natAbs_mul]
                refine Nat.mul_le_mul (hbp a) ?_
                by_cases hgt : q.natDegree < p.natDegree + idx - a
                · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, Int.natAbs_zero]
                  exact Nat.zero_le _
                · let k2 := q.natDegree - (p.natDegree + idx - a)
                  have hk2_lt : k2 < k' + 1 := by dsimp [k2, idx]; omega
                  have hsub : q.natDegree - k2 = p.natDegree + idx - a := by dsimp [k2]; omega
                  rw [← hsub]
                  have ih2 := ih k2 hk2_lt (by omega)
                  refine ih2.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.succ_pos _) (by omega))
                    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_right B_p (by omega)) _)))
            _ = p.natDegree * (2 ^ B_p * ((D_p + 1) ^ k' * 2 ^ (B_R + k' * B_p))) := by simp
            _ ≤ D_p * (2 ^ B_p * ((D_p + 1) ^ k' * 2 ^ (B_R + k' * B_p))) :=
                Nat.mul_le_mul_right _ hdp
        have h1_le : 2 ^ B_R ≤ (D_p + 1) ^ k' * 2 ^ (B_R + (k' + 1) * B_p) := by
          calc 2 ^ B_R ≤ 1 * 2 ^ (B_R + (k' + 1) * B_p) := by
                rw [one_mul]; exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
            _ ≤ (D_p + 1) ^ k' * 2 ^ (B_R + (k' + 1) * B_p) :=
                Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (Nat.succ_pos _))
        have h2_eq : 2 ^ B_p * ((D_p + 1) ^ k' * 2 ^ (B_R + k' * B_p)) =
            (D_p + 1) ^ k' * 2 ^ (B_R + (k' + 1) * B_p) := by
          rw [show B_R + (k' + 1) * B_p = B_p + (B_R + k' * B_p) by ring, pow_add]; ring
        rw [h2_eq] at hsum_bd
        calc (R.coeff (p.natDegree + idx)).natAbs +
              (∑ a ∈ Finset.range p.natDegree, p.coeff a * q.coeff (p.natDegree + idx - a)).natAbs
            ≤ 1 * ((D_p + 1) ^ k' * 2 ^ (B_R + (k' + 1) * B_p)) +
                D_p * ((D_p + 1) ^ k' * 2 ^ (B_R + (k' + 1) * B_p)) := by
              rw [one_mul]; exact Nat.add_le_add (hR_bd.trans h1_le) hsum_bd
          _ = (D_p + 1) ^ (k' + 1) * 2 ^ (B_R + (k' + 1) * B_p) := by
              rw [pow_succ']; ring
  let k := q.natDegree - i
  have hk_le : k ≤ q.natDegree := Nat.sub_le _ _
  have hsub : q.natDegree - k = i := by dsimp [k]; omega
  rw [← hsub]
  refine (hstep k hk_le).trans ?_
  have hk_DR : k ≤ D_R := hk_le.trans hq_deg
  have hdp1 : D_p + 1 ≤ 2 ^ (D_p + 1) := (Nat.lt_two_pow_self (n := D_p + 1)).le
  calc (D_p + 1) ^ k * 2 ^ (B_R + k * B_p)
      ≤ (2 ^ (D_p + 1)) ^ k * 2 ^ (B_R + k * B_p) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hdp1 k)
    _ = 2 ^ (B_R + k * (D_p + 1 + B_p)) := by
        rw [← pow_mul, ← pow_add]; congr 1; ring
    _ ≤ 2 ^ (B_R + D_R * (D_p + 1 + B_p)) :=
        Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk_DR) _)

lemma two_mul_le_two_pow_succ (k : ℕ) : 2 * k ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k _ =>
    rw [pow_succ', show 2 * (k + 1) = 2 * k + 2 by ring]
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hk : k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
    omega

set_option maxHeartbeats 400000 in
lemma system_poly_sol_tight {m_eq m_in d_V D_M B_M C_rhs : ℕ}
    {M_eq : Matrix (Fin m_eq) (Fin d_V) ℤ[X]}
    {M_in : Matrix (Fin m_in) (Fin d_V) ℤ[X]}
    (hMeq_deg : ∀ i j, (M_eq i j).natDegree ≤ D_M)
    (hMeq_coeff : ∀ i j k, ((M_eq i j).coeff k).natAbs ≤ 2 ^ B_M)
    (hMin_deg : ∀ i j, (M_in i j).natDegree ≤ D_M)
    (hMin_coeff : ∀ i j k, ((M_in i j).coeff k).natAbs ≤ 2 ^ B_M)
    {ρ : ℝ} {c : Fin d_V → ℝ}
    (hc_eq : (M_eq.map (fun p => Polynomial.aeval ρ p)) *ᵥ c = 0)
    (hc_in : ∀ i : Fin m_in, 1 ≤ ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ c) i) :
    let K_sz := 2 * d_V + m_in + 2
    let B_tight := SLC.Uniform.rowBits K_sz D_M B_M + K_sz + 1
    let L := m_eq + m_in + d_V + D_M + B_M
    ∃ (w_poly : Fin d_V → ℤ[X]) (d_poly : ℤ[X]),
      0 < Polynomial.aeval ρ d_poly ∧
      (M_eq.map (fun p => Polynomial.aeval ρ p)) *ᵥ (fun l => Polynomial.aeval ρ (w_poly l)) = 0 ∧
      (∀ i : Fin m_in,
        (C_rhs : ℝ) * Polynomial.aeval ρ d_poly ≤
          ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ (fun l => Polynomial.aeval ρ (w_poly l))) i) ∧
      d_poly.natDegree ≤ D_M + K_sz * D_M ∧
      d_poly.natDegree ≤ sysDegPoly.eval L ∧
      (∀ k, (d_poly.coeff k).natAbs ≤ 2 ^ B_tight) ∧
      (∀ k, (d_poly.coeff k).natAbs ≤ 2 ^ (sysBitsPoly.eval L)) ∧
      (∀ l, (w_poly l).natDegree ≤ D_M + K_sz * D_M) ∧
      (∀ l, (w_poly l).natDegree ≤ sysDegPoly.eval L) ∧
      (∀ l k, ((w_poly l).coeff k).natAbs ≤ C_rhs * 2 ^ B_tight) ∧
      (∀ l k, ((w_poly l).coeff k).natAbs ≤ C_rhs * 2 ^ (sysBitsPoly.eval L)) := by
  classical
  intro K_sz B_tight L
  cases m_in with
  | zero =>
    refine ⟨fun _ => 0, 1, by simp, by ext i; simp [Matrix.mulVec, dotProduct],
      fun i => Fin.elim0 i, by simp, by simp, fun k => ?_, fun k => ?_,
      by simp, by simp, fun _ _ => by simp, fun _ _ => by simp⟩ <;>
    · rw [Polynomial.coeff_one]; split_ifs
      · exact Nat.one_le_pow _ _ (by decide)
      · exact Nat.zero_le _
  | succ m_in' =>
    let m_in1 := m_in' + 1
    let I := Fin m_eq ⊕ (Fin m_in1 ⊕ Unit)
    let J := (Fin d_V ⊕ Fin d_V) ⊕ (Unit ⊕ Fin m_in1 ⊕ Unit)
    let mat : Matrix I J ℤ[X] := fun i j =>
      match i, j with
      | .inl r0, .inl (.inl l) => M_eq r0 l
      | .inl r0, .inl (.inr l) => -M_eq r0 l
      | .inl _, .inr _ => 0
      | .inr (.inl i0), .inl (.inl l) => M_in i0 l
      | .inr (.inl i0), .inl (.inr l) => -M_in i0 l
      | .inr (.inl i0), .inr (.inr (.inl s0)) => if i0 = s0 then -1 else 0
      | .inr (.inl _), .inr (.inr (.inr ())) => -1
      | .inr (.inl _), .inr (.inl ()) => 0
      | .inr (.inr ()), .inl (.inl _) => 1
      | .inr (.inr ()), .inl (.inr _) => 1
      | .inr (.inr ()), .inr (.inl ()) => 1
      | .inr (.inr ()), .inr (.inr _) => 0
    let rhs : I → ℤ[X] := fun i => match i with | .inr (.inr ()) => 1 | _ => 0
    let cost : J → ℤ[X] := fun j => match j with | .inr (.inr (.inr ())) => 1 | _ => 0
    let P : SLC.Uniform.Program I J := ⟨mat, rhs, cost⟩
    let φ : ℤ[X] →+* ℝ := (Polynomial.aeval ρ : ℤ[X] →ₐ[ℤ] ℝ).toRingHom
    have hSized : P.Sized D_M B_M := by
      have hneg : ∀ {p : ℤ[X]}, SLC.Uniform.Size p D_M (2 ^ B_M) → SLC.Uniform.Size (-p) D_M (2 ^ B_M) := by
        intro p hp
        refine ⟨by simpa using hp.degree, fun k => ?_⟩
        rw [Polynomial.coeff_neg, abs_neg]; exact hp.height k
      have h1 : SLC.Uniform.Size (1 : ℤ[X]) D_M (2 ^ B_M) :=
        SLC.Uniform.Size.one D_M (Nat.one_le_pow _ _ (by decide))
      have hm1 : SLC.Uniform.Size (-1 : ℤ[X]) D_M (2 ^ B_M) := hneg h1
      have hEqS : ∀ r0 l, SLC.Uniform.Size (M_eq r0 l) D_M (2 ^ B_M) := fun r0 l =>
        ⟨hMeq_deg r0 l, fun k => by rw [← Int.natCast_natAbs]; exact_mod_cast hMeq_coeff r0 l k⟩
      have hInS : ∀ i0 l, SLC.Uniform.Size (M_in i0 l) D_M (2 ^ B_M) := fun i0 l =>
        ⟨hMin_deg i0 l, fun k => by rw [← Int.natCast_natAbs]; exact_mod_cast hMin_coeff i0 l k⟩
      refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
      · rcases i with r0 | i0 | ⟨⟩ <;> rcases j with (l | l) | (⟨⟩ | s0 | ⟨⟩)
        · exact hEqS r0 l
        · exact hneg (hEqS r0 l)
        · exact SLC.Uniform.Size.zero _ _
        · exact SLC.Uniform.Size.zero _ _
        · exact SLC.Uniform.Size.zero _ _
        · exact hInS i0 l
        · exact hneg (hInS i0 l)
        · exact SLC.Uniform.Size.zero _ _
        · dsimp only [P, mat]; split_ifs <;> [exact hm1; exact SLC.Uniform.Size.zero _ _]
        · exact hm1
        · exact h1
        · exact h1
        · exact h1
        · exact SLC.Uniform.Size.zero _ _
        · exact SLC.Uniform.Size.zero _ _
      · rcases i with r0 | i0 | ⟨⟩
        · exact SLC.Uniform.Size.zero _ _
        · exact SLC.Uniform.Size.zero _ _
        · exact h1
      · rcases j with (l | l) | (⟨⟩ | s0 | ⟨⟩)
        · exact SLC.Uniform.Size.zero _ _
        · exact SLC.Uniform.Size.zero _ _
        · exact SLC.Uniform.Size.zero _ _
        · exact SLC.Uniform.Size.zero _ _
        · exact h1
    let i₀ : Fin m_in1 := ⟨0, Nat.succ_pos m_in'⟩
    have hdot_eq : ∀ (r0 : Fin m_eq) (x : J → ℝ),
        (φ ∘ P.mat (.inl r0)) ⬝ᵥ x =
          ∑ l : Fin d_V, φ (M_eq r0 l) * (x (.inl (.inl l)) - x (.inl (.inr l))) := by
      intro r0 x
      dsimp only [P, mat, dotProduct, Function.comp_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Fintype.sum_unique, map_zero, map_neg, zero_mul, Finset.sum_const_zero, add_zero]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => by ring
    have hdot_in : ∀ (i0 : Fin m_in1) (x : J → ℝ),
        (φ ∘ P.mat (.inr (.inl i0))) ⬝ᵥ x =
          (∑ l : Fin d_V, φ (M_in i0 l) * (x (.inl (.inl l)) - x (.inl (.inr l)))) -
            x (.inr (.inr (.inl i0))) - x (.inr (.inr (.inr ()))) := by
      intro i0 x
      dsimp only [P, mat, dotProduct, Function.comp_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Fintype.sum_unique, map_zero, map_neg, map_one, zero_mul, zero_add]
      have hisum : ∑ s0 : Fin m_in1, φ (if i0 = s0 then -1 else 0) * x (.inr (.inr (.inl s0))) =
          -x (.inr (.inr (.inl i0))) := by
        rw [Finset.sum_eq_single i0]
        · simp
        · intro b _ hne; simp [hne.symm]
        · simp
      rw [hisum]
      have hsub : (∑ l : Fin d_V, φ (M_in i0 l) * x (.inl (.inl l))) +
          ∑ l : Fin d_V, -φ (M_in i0 l) * x (.inl (.inr l)) =
          ∑ l : Fin d_V, φ (M_in i0 l) * (x (.inl (.inl l)) - x (.inl (.inr l))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [← hsub]; simp only [neg_mul, one_mul]; ring
    have hdot_sum : ∀ (x : J → ℝ),
        (φ ∘ P.mat (.inr (.inr ()))) ⬝ᵥ x =
          (∑ l : Fin d_V, x (.inl (.inl l))) + (∑ l : Fin d_V, x (.inl (.inr l))) +
            x (.inr (.inl ())) := by
      intro x
      dsimp only [P, mat, dotProduct, Function.comp_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Fintype.sum_unique, map_one, map_zero, one_mul, zero_mul, Finset.sum_const_zero, add_zero]
    have hdot_cost : ∀ (x : J → ℝ), (φ ∘ P.cost) ⬝ᵥ x = x (.inr (.inr (.inr ()))) := by
      intro x
      dsimp only [P, cost, dotProduct, Function.comp_apply]
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      simp only [Fintype.sum_unique, map_zero, map_one, zero_mul, one_mul, Finset.sum_const_zero,
        zero_add, add_zero]
    let M_bnd : ℝ := 1 + ∑ i : Fin m_in1, ∑ l : Fin d_V, |φ (M_in i l)|
    have hM_bnd : ∀ x : J → ℝ, P.Feasible φ x → ∀ j : J, x j ≤ M_bnd := by
      intro x hx j
      have hx_nn : ∀ j', 0 ≤ x j' := hx.1
      have hsum_eq : (∑ l : Fin d_V, x (.inl (.inl l))) + (∑ l : Fin d_V, x (.inl (.inr l))) +
          x (.inr (.inl ())) = 1 := by
        have h := hx.2 (.inr (.inr ()))
        rw [hdot_sum] at h
        simpa [P, rhs, φ] using h
      have hc_le1 : ∀ l : Fin d_V, x (.inl (.inl l)) ≤ 1 ∧ x (.inl (.inr l)) ≤ 1 := fun l => by
        have h1 : x (.inl (.inl l)) ≤ ∑ l', x (.inl (.inl l')) :=
          Finset.single_le_sum (fun l' _ => hx_nn (.inl (.inl l'))) (Finset.mem_univ l)
        have h2 : x (.inl (.inr l)) ≤ ∑ l', x (.inl (.inr l')) :=
          Finset.single_le_sum (fun l' _ => hx_nn (.inl (.inr l'))) (Finset.mem_univ l)
        have hs1 : 0 ≤ ∑ l', x (.inl (.inl l')) := Finset.sum_nonneg fun l' _ => hx_nn (.inl (.inl l'))
        have hs2 : 0 ≤ ∑ l', x (.inl (.inr l')) := Finset.sum_nonneg fun l' _ => hx_nn (.inl (.inr l'))
        exact ⟨by linarith [hx_nn (.inr (.inl ()))], by linarith [hx_nn (.inr (.inl ()))]⟩
      have hsl_le1 : x (.inr (.inl ())) ≤ 1 := by
        have hs1 : 0 ≤ ∑ l', x (.inl (.inl l')) := Finset.sum_nonneg fun l' _ => hx_nn (.inl (.inl l'))
        have hs2 : 0 ≤ ∑ l', x (.inl (.inr l')) := Finset.sum_nonneg fun l' _ => hx_nn (.inl (.inr l'))
        linarith
      have hrow_in : ∀ i : Fin m_in1,
          x (.inr (.inr (.inl i))) + x (.inr (.inr (.inr ()))) ≤
            ∑ l : Fin d_V, |φ (M_in i l)| := by
        intro i
        have h := hx.2 (.inr (.inl i))
        rw [hdot_in] at h
        have h0 : (φ (P.rhs (.inr (.inl i)))) = 0 := by simp [P, rhs, φ]
        rw [h0] at h
        have hle_abs : ∑ l : Fin d_V, φ (M_in i l) * (x (.inl (.inl l)) - x (.inl (.inr l))) ≤
            ∑ l : Fin d_V, |φ (M_in i l)| := by
          refine Finset.sum_le_sum fun l _ => ?_
          calc φ (M_in i l) * (x (.inl (.inl l)) - x (.inl (.inr l)))
              ≤ |φ (M_in i l) * (x (.inl (.inl l)) - x (.inl (.inr l)))| := le_abs_self _
            _ = |φ (M_in i l)| * |x (.inl (.inl l)) - x (.inl (.inr l))| := abs_mul _ _
            _ ≤ |φ (M_in i l)| * 1 := by
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
                rw [abs_le]
                exact ⟨by linarith [(hc_le1 l).2, hx_nn (.inl (.inl l))],
                       by linarith [(hc_le1 l).1, hx_nn (.inl (.inr l))]⟩
            _ = |φ (M_in i l)| := mul_one _
        linarith
      have hs_nn : ∀ i, 0 ≤ ∑ l : Fin d_V, |φ (M_in i l)| := fun i =>
        Finset.sum_nonneg fun _ _ => abs_nonneg _
      have h1_le_M : 1 ≤ M_bnd := by
        have : 0 ≤ ∑ i : Fin m_in1, ∑ l : Fin d_V, |φ (M_in i l)| :=
          Finset.sum_nonneg fun i _ => hs_nn i
        dsimp only [M_bnd]; linarith
      have hsum_abs_le : ∀ i : Fin m_in1, (∑ l : Fin d_V, |φ (M_in i l)|) ≤ M_bnd := fun i => by
        have := Finset.single_le_sum (f := fun k : Fin m_in1 => ∑ l : Fin d_V, |φ (M_in k l)|)
          (fun k _ => hs_nn k) (Finset.mem_univ i)
        dsimp only [M_bnd]; linarith
      rcases j with (l | l) | (⟨⟩ | s0 | ⟨⟩)
      · exact (hc_le1 l).1.trans h1_le_M
      · exact (hc_le1 l).2.trans h1_le_M
      · exact hsl_le1.trans h1_le_M
      · exact (by linarith [hrow_in s0, hx_nn (.inr (.inr (.inr ()))), hsum_abs_le s0])
      · exact (by linarith [hrow_in i₀, hx_nn (.inr (.inr (.inl i₀))), hsum_abs_le i₀])
    let S₀ : ℝ := 1 + ∑ l : Fin d_V, |c l|
    have hS₀_pos : 0 < S₀ := by
      have : 0 ≤ ∑ l : Fin d_V, |c l| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    let x₀ : J → ℝ := fun j =>
      match j with
      | .inl (.inl l) => max (c l) 0 / S₀
      | .inl (.inr l) => max (-c l) 0 / S₀
      | .inr (.inl ()) => 1 / S₀
      | .inr (.inr (.inl i0)) => (((M_in.map φ) *ᵥ c) i0 - 1) / S₀
      | .inr (.inr (.inr ())) => 1 / S₀
    have hdiff_c : ∀ l : Fin d_V, x₀ (.inl (.inl l)) - x₀ (.inl (.inr l)) = c l / S₀ := by
      intro l; dsimp only [x₀]
      rcases le_total (c l) 0 with hc | hc
      · rw [max_eq_right hc, max_eq_left (by linarith), zero_div, zero_sub, neg_div]; ring
      · rw [max_eq_left hc, max_eq_right (by linarith), zero_div, sub_zero]
    have hsum_c : ∀ l : Fin d_V, x₀ (.inl (.inl l)) + x₀ (.inl (.inr l)) = |c l| / S₀ := by
      intro l; dsimp only [x₀]
      rcases le_total (c l) 0 with hc | hc
      · rw [max_eq_right hc, max_eq_left (by linarith), zero_div, zero_add, abs_of_nonpos hc]
      · rw [max_eq_left hc, max_eq_right (by linarith), zero_div, add_zero, abs_of_nonneg hc]
    have hx₀ : P.Feasible φ x₀ := by
      refine ⟨fun j => ?_, fun i => ?_⟩
      · rcases j with (l | l) | (⟨⟩ | s0 | ⟨⟩)
        · exact div_nonneg (le_max_right _ _) hS₀_pos.le
        · exact div_nonneg (le_max_right _ _) hS₀_pos.le
        · exact div_nonneg zero_le_one hS₀_pos.le
        · exact div_nonneg (sub_nonneg.mpr (hc_in s0)) hS₀_pos.le
        · exact div_nonneg zero_le_one hS₀_pos.le
      · rcases i with r0 | i0 | ⟨⟩
        · rw [hdot_eq]; simp only [P, rhs, φ, map_zero]
          have hsum : ∑ l : Fin d_V, φ (M_eq r0 l) * (x₀ (.inl (.inl l)) - x₀ (.inl (.inr l))) =
              ((M_eq.map φ) *ᵥ c) r0 / S₀ := by
            simp_rw [hdiff_c, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_div]
            refine Finset.sum_congr rfl fun l _ => by ring
          have heq0 := congrFun hc_eq r0
          dsimp only [φ] at hsum ⊢
          rw [hsum, show (M_eq.map (Polynomial.aeval ρ).toRingHom *ᵥ c) r0 = 0 from heq0, zero_div]
        · rw [hdot_in]; simp only [P, rhs, φ, map_zero]
          have hsum : ∑ l : Fin d_V, φ (M_in i0 l) * (x₀ (.inl (.inl l)) - x₀ (.inl (.inr l))) =
              ((M_in.map φ) *ᵥ c) i0 / S₀ := by
            simp_rw [hdiff_c, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_div]
            refine Finset.sum_congr rfl fun l _ => by ring
          rw [hsum]; dsimp only [x₀]; ring
        · rw [hdot_sum]; simp only [P, rhs, φ, map_one]
          rw [← Finset.sum_add_distrib]; simp_rw [hsum_c]
          dsimp only [x₀]; rw [← Finset.sum_div, ← add_div, add_comm _ (1 : ℝ), div_self hS₀_pos.ne']
    have hcost_x₀ : (φ ∘ P.cost) ⬝ᵥ x₀ = 1 / S₀ := by rw [hdot_cost]
    obtain ⟨k, hk, B, xB, hbf, hden, hmax, hval⟩ :=
      SLC.Uniform.exists_optimal_basic_feasible P φ ⟨M_bnd, hM_bnd⟩ hx₀
    have hk_le : k ≤ K_sz := by
      have hcard : Fintype.card J = d_V + d_V + (1 + (m_in1 + 1)) := by
        simp [J, Fintype.card_sum, Fintype.card_fin]
      dsimp only [K_sz, m_in1] at *; omega
    have hBounds := P.bounds B hSized le_rfl
    have hpos_val : 0 < φ (P.value B) / φ (P.den B) := by
      have h1 : 0 < (φ ∘ P.cost) ⬝ᵥ x₀ := by rw [hcost_x₀]; exact div_pos zero_lt_one hS₀_pos
      exact h1.trans_le (hmax x₀ hx₀)
    let x_ext := SLC.Uniform.Program.extend B xB
    have hx_ext_feas : P.Feasible φ x_ext := by
      refine ⟨fun j => ?_, fun i => ?_⟩
      · exact Finset.sum_nonneg fun a _ => by split_ifs; exact hbf.1 a; exact le_rfl
      · rw [SLC.Uniform.Program.dot_extend]; exact hbf.2 i
    have hx_ext_t : x_ext (.inr (.inr (.inr ()))) = φ (P.value B) / φ (P.den B) := by
      rw [← hdot_cost x_ext, SLC.Uniform.Program.dot_extend]; exact hval
    have hxB_eq : xB = fun a => φ (P.coord B a) / φ (P.den B) :=
      ((P.feasible_iff B φ hden xB).mp hbf).1
    let sgn : ℤ := if 0 < φ (P.den B) then 1 else -1
    have hlam_pos : 0 < (sgn : ℝ) * φ (P.den B) := by
      rcases lt_or_gt_of_ne hden with hlt | hgt
      · simp only [sgn, if_neg (not_lt.mpr hlt.le), Int.cast_neg, Int.cast_one, neg_one_mul]
        exact neg_pos.mpr hlt
      · simp only [sgn, if_pos hgt, Int.cast_one, one_mul]; exact hgt
    let d_poly : ℤ[X] := sgn • P.value B
    let w_sum (l : Fin d_V) : ℤ[X] :=
      (∑ a : Fin k, if B.col a = .inl (.inl l) then P.coord B a else 0) -
        ∑ a : Fin k, if B.col a = .inl (.inr l) then P.coord B a else 0
    let w_poly : Fin d_V → ℤ[X] := fun l => ((C_rhs : ℤ) * sgn) • w_sum l
    have hd_eval : φ d_poly = ((sgn : ℝ) * φ (P.den B)) * x_ext (.inr (.inr (.inr ()))) := by
      rw [hx_ext_t]; dsimp only [d_poly]
      rw [zsmul_eq_mul, map_mul, map_intCast, mul_assoc, mul_div_cancel₀ _ hden]
    have hd_pos : 0 < φ d_poly := by rw [hd_eval, hx_ext_t]; exact mul_pos hlam_pos hpos_val
    have hw_eval : ∀ l : Fin d_V,
        φ (w_poly l) = ((C_rhs : ℝ) * ((sgn : ℝ) * φ (P.den B))) *
          (x_ext (.inl (.inl l)) - x_ext (.inl (.inr l))) := by
      intro l
      have hext_col : ∀ j : J, φ (P.den B) * x_ext j =
          ∑ a : Fin k, if B.col a = j then φ (P.coord B a) else 0 := by
        intro j; dsimp only [x_ext, SLC.Uniform.Program.extend]; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> [rw [hxB_eq, mul_div_cancel₀ _ hden]; rw [mul_zero]]
      dsimp only [w_poly, w_sum]
      rw [zsmul_eq_mul, map_mul, map_intCast, Int.cast_mul, Int.cast_natCast, map_sub, map_sum, map_sum]
      have hs1 : (∑ a : Fin k, φ (if B.col a = .inl (.inl l) then P.coord B a else 0)) =
          φ (P.den B) * x_ext (.inl (.inl l)) := by
        rw [hext_col]; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      have hs2 : (∑ a : Fin k, φ (if B.col a = .inl (.inr l) then P.coord B a else 0)) =
          φ (P.den B) * x_ext (.inl (.inr l)) := by
        rw [hext_col]; refine Finset.sum_congr rfl fun a _ => by split_ifs <;> simp
      rw [hs1, hs2]; ring
    have hw_eq : (M_eq.map (fun p => Polynomial.aeval ρ p)) *ᵥ (fun l => φ (w_poly l)) = 0 := by
      ext r0
      have hrow := hx_ext_feas.2 (.inl r0)
      rw [hdot_eq] at hrow
      have h0 : φ (P.rhs (.inl r0)) = 0 := by simp [P, rhs, φ]
      rw [h0] at hrow
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      calc ∑ l : Fin d_V, φ (M_eq r0 l) * φ (w_poly l)
          = ((C_rhs : ℝ) * ((sgn : ℝ) * φ (P.den B))) *
              ∑ l : Fin d_V, φ (M_eq r0 l) * (x_ext (.inl (.inl l)) - x_ext (.inl (.inr l))) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun l _ => by
                rw [hw_eval]; simp only [φ, AlgHom.coe_toRingHom]; ring
        _ = 0 := by rw [hrow, mul_zero]
    have hw_in : ∀ i0 : Fin m_in1,
        (C_rhs : ℝ) * φ d_poly ≤
          ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ (fun l => φ (w_poly l))) i0 := by
      intro i0
      have hrow := hx_ext_feas.2 (.inr (.inl i0))
      rw [hdot_in] at hrow
      have h0 : φ (P.rhs (.inr (.inl i0))) = 0 := by simp [P, rhs, φ]
      rw [h0] at hrow
      have hsum : ∑ l : Fin d_V, φ (M_in i0 l) * (x_ext (.inl (.inl l)) - x_ext (.inl (.inr l))) =
          x_ext (.inr (.inr (.inl i0))) + x_ext (.inr (.inr (.inr ()))) := by linarith
      have hmul : ((M_in.map (fun p => Polynomial.aeval ρ p)) *ᵥ (fun l => φ (w_poly l))) i0 =
          ((C_rhs : ℝ) * ((sgn : ℝ) * φ (P.den B))) *
            (x_ext (.inr (.inr (.inl i0))) + x_ext (.inr (.inr (.inr ())))) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        rw [← hsum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by
          rw [hw_eval, show (Polynomial.aeval ρ) (M_in i0 l) = φ (M_in i0 l) from rfl]; ring
      rw [hmul, hd_eval]
      have hnn : 0 ≤ (C_rhs : ℝ) * ((sgn : ℝ) * φ (P.den B)) :=
        mul_nonneg (Nat.cast_nonneg C_rhs) hlam_pos.le
      have hle_t : x_ext (.inr (.inr (.inr ()))) ≤
          x_ext (.inr (.inr (.inl i0))) + x_ext (.inr (.inr (.inr ()))) :=
        le_add_of_nonneg_left (hx_ext_feas.1 (.inr (.inr (.inl i0))))
      calc (C_rhs : ℝ) * (((sgn : ℝ) * φ (P.den B)) * x_ext (.inr (.inr (.inr ()))))
          = ((C_rhs : ℝ) * ((sgn : ℝ) * φ (P.den B))) * x_ext (.inr (.inr (.inr ()))) := by ring
        _ ≤ ((C_rhs : ℝ) * ((sgn : ℝ) * φ (P.den B))) *
              (x_ext (.inr (.inr (.inl i0))) + x_ext (.inr (.inr (.inr ())))) :=
            mul_le_mul_of_nonneg_left hle_t hnn
    have hdeg_tight : SLC.Uniform.Program.boundDegree k D_M ≤ D_M + K_sz * D_M := by
      unfold SLC.Uniform.Program.boundDegree
      exact Nat.add_le_add_left (Nat.mul_le_mul_right D_M hk_le) _
    have hdeg_sys : D_M + K_sz * D_M ≤ sysDegPoly.eval L := by
      unfold sysDegPoly
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      have h1 : D_M ≤ L := by dsimp [L]; omega
      have h2 : K_sz ≤ 2 * L + 2 := by dsimp [K_sz, L]; omega
      nlinarith
    have hrb_le : SLC.Uniform.rowBits k D_M B_M ≤ SLC.Uniform.rowBits K_sz D_M B_M := by
      unfold SLC.Uniform.rowBits SLC.Uniform.detBits
      have hm : (k + (D_M + 1 + B_M)) * k ≤ (K_sz + (D_M + 1 + B_M)) * K_sz :=
        Nat.mul_le_mul (by omega) hk_le
      omega
    have hbits_sys : B_tight ≤ sysBitsPoly.eval L := by
      dsimp only [B_tight]
      unfold SLC.Uniform.rowBits SLC.Uniform.detBits sysBitsPoly
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_C, Polynomial.eval_X]
      have hK_le : K_sz ≤ 2 * L + 2 := by dsimp [K_sz, L]; omega
      have hDL : D_M ≤ L := by dsimp [L]; omega
      have hBL : B_M ≤ L := by dsimp [L]; omega
      nlinarith
    have hsgn_abs : sgn.natAbs = 1 := by dsimp only [sgn]; split_ifs <;> simp
    have h2k_le : 2 * k ≤ 2 ^ (K_sz + 1) :=
      (Nat.mul_le_mul_left 2 hk_le).trans (two_mul_le_two_pow_succ K_sz)
    have hval_bd : ∀ c0, ((P.value B).coeff c0).natAbs ≤ 2 ^ B_tight := fun c0 => by
      have hht := hBounds.value.height c0
      rw [← Int.natCast_natAbs] at hht
      have hnat : ((P.value B).coeff c0).natAbs ≤ 2 ^ SLC.Uniform.rowBits k D_M B_M := by
        exact_mod_cast hht
      exact hnat.trans (Nat.pow_le_pow_right (by decide) (by dsimp [B_tight]; omega))
    have hwsum_bd : ∀ l c0, (w_sum l).natDegree ≤ D_M + K_sz * D_M ∧
        ((w_sum l).coeff c0).natAbs ≤ 2 ^ B_tight := by
      intro l c0
      refine ⟨?_, ?_⟩
      · dsimp only [w_sum]
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_) <;>
        · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ => ?_
          split_ifs <;> [exact (hBounds.coord a).degree.trans hdeg_tight; simp]
      · dsimp only [w_sum]
        rw [Polynomial.coeff_sub]
        change ((Polynomial.lcoeff ℤ c0) _ - (Polynomial.lcoeff ℤ c0) _).natAbs ≤ _
        rw [map_sum, map_sum]
        dsimp only [Polynomial.lcoeff_apply]
        have hsum_bd : ∀ j : J, (∑ a : Fin k, (if B.col a = j then P.coord B a else 0).coeff c0).natAbs ≤
            k * 2 ^ SLC.Uniform.rowBits k D_M B_M := fun j => by
          refine (Int.natAbs_sum_le _ _).trans ?_
          calc ∑ a : Fin k, ((if B.col a = j then P.coord B a else 0).coeff c0).natAbs
              ≤ ∑ _a : Fin k, 2 ^ SLC.Uniform.rowBits k D_M B_M := by
                refine Finset.sum_le_sum fun a _ => ?_
                split_ifs
                · have hht := (hBounds.coord a).height c0
                  rw [← Int.natCast_natAbs] at hht; exact_mod_cast hht
                · simp
            _ = k * 2 ^ SLC.Uniform.rowBits k D_M B_M := by simp
        calc ((∑ a : Fin k, (if B.col a = .inl (.inl l) then P.coord B a else 0).coeff c0) -
              ∑ a : Fin k, (if B.col a = .inl (.inr l) then P.coord B a else 0).coeff c0).natAbs
            ≤ (∑ a : Fin k, (if B.col a = .inl (.inl l) then P.coord B a else 0).coeff c0).natAbs +
                (∑ a : Fin k, (if B.col a = .inl (.inr l) then P.coord B a else 0).coeff c0).natAbs :=
              Int.natAbs_sub_le _ _
          _ ≤ k * 2 ^ SLC.Uniform.rowBits k D_M B_M + k * 2 ^ SLC.Uniform.rowBits k D_M B_M := by
              gcongr <;> exact hsum_bd _
          _ = (2 * k) * 2 ^ SLC.Uniform.rowBits k D_M B_M := by ring
          _ ≤ 2 ^ (K_sz + 1) * 2 ^ SLC.Uniform.rowBits K_sz D_M B_M :=
              Nat.mul_le_mul h2k_le (Nat.pow_le_pow_right (by decide) hrb_le)
          _ = 2 ^ B_tight := by rw [← pow_add, add_comm (K_sz + 1)]; dsimp [B_tight]; ring_nf
    refine ⟨w_poly, d_poly, hd_pos, hw_eq, hw_in,
      (Polynomial.natDegree_smul_le _ _).trans (hBounds.value.degree.trans hdeg_tight),
      (Polynomial.natDegree_smul_le _ _).trans (hBounds.value.degree.trans (hdeg_tight.trans hdeg_sys)),
      fun c0 => ?_, fun c0 => ?_,
      fun l => (Polynomial.natDegree_smul_le _ _).trans (hwsum_bd l 0).1,
      fun l => (Polynomial.natDegree_smul_le _ _).trans ((hwsum_bd l 0).1.trans hdeg_sys),
      fun l c0 => ?_, fun l c0 => ?_⟩
    · dsimp only [d_poly]
      simp only [zsmul_eq_mul, Polynomial.coeff_intCast_mul, Int.cast_id, Int.natAbs_mul,
        hsgn_abs, one_mul]
      exact hval_bd c0
    · dsimp only [d_poly]
      simp only [zsmul_eq_mul, Polynomial.coeff_intCast_mul, Int.cast_id, Int.natAbs_mul,
        hsgn_abs, one_mul]
      exact (hval_bd c0).trans (Nat.pow_le_pow_right (by decide) hbits_sys)
    · dsimp only [w_poly]
      simp only [zsmul_eq_mul, Polynomial.coeff_intCast_mul, Int.cast_id, Int.natAbs_mul,
        Int.natAbs_natCast, hsgn_abs, mul_one]
      exact Nat.mul_le_mul_left C_rhs (hwsum_bd l c0).2
    · dsimp only [w_poly]
      simp only [zsmul_eq_mul, Polynomial.coeff_intCast_mul, Int.cast_id, Int.natAbs_mul,
        Int.natAbs_natCast, hsgn_abs, mul_one]
      exact Nat.mul_le_mul_left C_rhs
        ((hwsum_bd l c0).2.trans (Nat.pow_le_pow_right (by decide) hbits_sys))

lemma cert_width_le_rootSep {L : ℕ} (hL : 1 ≤ L) :
    let K_sz := 3 * L + 2
    let B_chain := chainCoeffWidthPoly.eval L
    let B_tight := SLC.Uniform.rowBits K_sz L B_chain + K_sz + 1
    let D_in := L + (L + K_sz * L)
    let B_in := L + B_chain + B_tight + L + 4
    D_in + B_in ≤ rootSepMaxDegPoly.eval L + rootSepMaxCoeffPoly.eval L := by
  intro K_sz B_chain B_tight D_in B_in
  have h_in_pos : 6 ≤ inputBitsPoly.eval L := by
    unfold inputBitsPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
    have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL
    nlinarith
  have h_ray_ge : L ^ 2 + 12 ≤ (rayExponentPoly Polynomial.X inputBitsPoly).eval L := by
    unfold rayExponentPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    nlinarith
  have h_M_ge : L ^ 2 + 400 ≤ matrixWidthPoly.eval L := by
    unfold matrixWidthPoly edgeBitsPoly rayExponentPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    have hin : 6 ≤ inputBitsPoly.eval L := h_in_pos
    nlinarith
  set M_W := matrixWidthPoly.eval L
  set C_W := cycFactorWidthPoly.eval L
  have h_CW_ge : 2 * L ^ 5 + 10000 ≤ C_W := by
    dsimp only [C_W]
    unfold cycFactorWidthPoly charpolyWidthPoly
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    change 2 * L ^ 5 + 10000 ≤ L * (((L + M_W + 1) ^ 2 + (L + M_W) * (L + M_W + 2)) + 2) + L
    have hM1 : L ^ 2 + 400 ≤ M_W := h_M_ge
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
  have h_Bc_le : B_chain ≤ 210 * L ^ 4 * C_W ^ 2 := by
    dsimp only [B_chain, chainCoeffWidthPoly, guardMatWidthPoly]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    change L + L * (L + M_W) + kerSubspaceWidthPoly.eval L + (L + L * (L + M_W) + 2) + 2 ≤
      210 * L ^ 4 * C_W ^ 2
    have hLM : L * (L + M_W) ≤ 2 * L * C_W := by nlinarith
    have hLC_bd : L * C_W ≤ L ^ 4 * C_W ^ 2 := by
      have hL_L4 : L ≤ L ^ 4 := Nat.le_self_pow (by decide) L
      have hC_C2 : C_W ≤ C_W ^ 2 := by nlinarith
      exact Nat.mul_le_mul hL_L4 hC_C2
    have hL_bd : L ≤ L ^ 4 * C_W ^ 2 := by nlinarith
    nlinarith
  have h_Bt_le : B_tight ≤ 1350 * L ^ 5 * C_W ^ 2 := by
    dsimp only [B_tight, K_sz]
    unfold SLC.Uniform.rowBits SLC.Uniform.detBits
    have hK_bd : 3 * L + 2 ≤ 5 * L := by omega
    have hBc_mul : B_chain * (3 * L + 2) ≤ 5 * L * B_chain := by
      rw [mul_comm B_chain]
      exact Nat.mul_le_mul_right B_chain hK_bd
    have hLBc : L * B_chain ≤ 210 * L ^ 5 * C_W ^ 2 := by
      calc L * B_chain ≤ L * (210 * L ^ 4 * C_W ^ 2) := Nat.mul_le_mul_left L h_Bc_le
        _ = 210 * L ^ 5 * C_W ^ 2 := by ring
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
    have hB_sum : 3 * L + 2 + 1 + (L + 1 + B_chain + (5 * L * B_chain + 40 * L ^ 2)) + (3 * L + 2) + 1 ≤
        1350 * L ^ 5 * C_W ^ 2 := by
      have hBc5 : B_chain ≤ 210 * L ^ 5 * C_W ^ 2 := by
        have h45 : L ^ 4 ≤ L ^ 5 := Nat.pow_le_pow_right hL (by decide)
        calc B_chain ≤ 210 * L ^ 4 * C_W ^ 2 := h_Bc_le
          _ ≤ 210 * L ^ 5 * C_W ^ 2 := by
            have := Nat.mul_le_mul_left 210 (Nat.mul_le_mul_right (C_W ^ 2) h45)
            simpa [mul_assoc] using this
      linarith
    linarith
  have h_LHS_le : D_in + B_in ≤ 1600 * L ^ 5 * C_W ^ 2 := by
    dsimp only [D_in, B_in, K_sz]
    have hBc5 : B_chain ≤ 210 * L ^ 5 * C_W ^ 2 := by
      have h45 : L ^ 4 ≤ L ^ 5 := Nat.pow_le_pow_right hL (by decide)
      calc B_chain ≤ 210 * L ^ 4 * C_W ^ 2 := h_Bc_le
        _ ≤ 210 * L ^ 5 * C_W ^ 2 := by
          have := Nat.mul_le_mul_left 210 (Nat.mul_le_mul_right (C_W ^ 2) h45)
          simpa [mul_assoc] using this
    have hL2_5 : L ^ 2 ≤ L ^ 5 * C_W ^ 2 := by
      have hL25 : L ^ 2 ≤ L ^ 5 := Nat.pow_le_pow_right hL (by decide)
      calc L ^ 2 ≤ L ^ 5 * 1 := by omega
        _ ≤ L ^ 5 * C_W ^ 2 := Nat.mul_le_mul_left _ hCW2
    have hL_5 : L ≤ L ^ 5 * C_W ^ 2 := by
      have hL15 : L ≤ L ^ 5 := Nat.le_self_pow (by decide) L
      calc L ≤ L ^ 5 * 1 := by omega
        _ ≤ L ^ 5 * C_W ^ 2 := Nat.mul_le_mul_left _ hCW2
    have h1_5 : 1 ≤ L ^ 5 * C_W ^ 2 := by nlinarith
    have hD_le : L + (L + (3 * L + 2) * L) ≤ 7 * L ^ 2 := by nlinarith
    linarith
  have h_RHS_ge : 2 * C_W ^ 4 ≤ rootSepMaxDegPoly.eval L + rootSepMaxCoeffPoly.eval L := by
    unfold rootSepMaxCoeffPoly kronCharpolyWidthPoly charpolyWidthPoly
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    set X0 := L + cycFactorWidthPoly.eval L
    have hX0 : C_W ≤ X0 := Nat.le_add_left _ _
    have hsq : C_W ^ 2 ≤ X0 * X0 := by
      rw [sq]; exact Nat.mul_le_mul hX0 hX0
    have h1 : C_W ^ 4 ≤ (X0 * X0 + 2 * X0 + 1) ^ 2 := by
      calc C_W ^ 4 = (C_W ^ 2) ^ 2 := by ring
        _ ≤ (X0 * X0 + 2 * X0 + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : C_W ^ 4 ≤ (X0 * X0 + 2 * X0) * (X0 * X0 + 2 * X0 + 2) := by
      calc C_W ^ 4 = C_W ^ 2 * C_W ^ 2 := by ring
        _ ≤ (X0 * X0 + 2 * X0) * (X0 * X0 + 2 * X0 + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
    omega
  have h_CW2_ge : L ^ 5 ≤ C_W := by omega
  have h_CW_sq_ge : 10000 * L ^ 5 ≤ C_W ^ 2 := by
    calc 10000 * L ^ 5 ≤ 10000 * C_W := Nat.mul_le_mul_left 10000 h_CW2_ge
      _ ≤ C_W * C_W := Nat.mul_le_mul_right C_W hC1
      _ = C_W ^ 2 := (sq C_W).symm
  have h_gap : 1600 * L ^ 5 * C_W ^ 2 ≤ 2 * C_W ^ 4 := by
    calc 1600 * L ^ 5 * C_W ^ 2 ≤ 10000 * L ^ 5 * C_W ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
      _ ≤ C_W ^ 2 * C_W ^ 2 := Nat.mul_le_mul_right _ h_CW_sq_ge
      _ = C_W ^ 4 := by ring
      _ ≤ 2 * C_W ^ 4 := Nat.le_mul_of_pos_left _ (by decide)
  exact h_LHS_le.trans (h_gap.trans h_RHS_ge)

end Prop68Completeness

end SLC.Unconditional.VerifiersB
