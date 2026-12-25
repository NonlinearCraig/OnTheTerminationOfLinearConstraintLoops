import SLC.Unconditional.VerifiersPSPACEFinal4

/-! # Unconditional Proposition 68 Certificate Completeness (`VerifiersPSPACEFinal4b`) -/

noncomputable section

namespace SLC.Unconditional.VerifiersB

open Matrix Polynomial Finset Filter Topology Arith
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Labels SLC.Bit SLC.Isolation SLC.Unconditional.MatveevBounds
open SLC.Concise.GuardOrbit SLC.Concise.Differences SLC.Concise.PeriodicComplete SLC.Concise.BranchingComplete
open SLC.PeriodShift SLC.PeriodShift.Matrices SLC.PeriodHeight

section Prop68Completeness4b

lemma mul_left_cancel_C_bas {n : ℕ} (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ)
    (hc_pos : 0 < c_C) (hC_mul : C_bas * C_inv = (c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)) :
    C_inv * C_bas = (c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ) := by
  let C_basQ := C_bas.map (Int.castRingHom ℚ)
  let C_invQ := C_inv.map (Int.castRingHom ℚ)
  have h1 : C_basQ * C_invQ = (c_C : ℚ) • (1 : Matrix (Fin n) (Fin n) ℚ) := by
    ext a b
    have hmul := congrArg (Int.cast : ℤ → ℚ) (congrFun (congrFun hC_mul a) b)
    simpa [C_basQ, C_invQ, Matrix.mul_apply, Matrix.one_apply, Int.cast_sum, Int.cast_mul] using hmul
  have hcne_q : (c_C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hc_pos.ne'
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

lemma adapted_basis_quotient {n : ℕ} (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (Φ_A Φ_F U_AF V_AF : ℤ[X]) (c_AF : ℕ) (hcAF_pos : 0 < c_AF)
    (hΦA_m : Φ_A.Monic) (hΦF_m : Φ_F.Monic) (hprod : Φ_A * Φ_F = M_mat.charpoly)
    (hbezAF : Φ_A * U_AF + Φ_F * V_AF = Polynomial.C (c_AF : ℤ))
    (hA_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_A = 0 → μ = 0 ∨ μ ^ universalPeriod n = 1)
    (hF_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_F = 0 → μ ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ ^ m ≠ 1)
    (d_A d_V k_F : ℕ) (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ)
    (hd_sum : d_A + d_V + k_F = n) (hcC_pos : 0 < c_C)
    (hC_mul : C_bas * C_inv = (c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hbas_A : ∀ k : Fin n, k.val < d_A → intPolyEvalMatVec M_mat Φ_A (fun i => C_bas i k) = 0)
    (hbas_F : ∀ k : Fin n, d_A ≤ k.val → intPolyEvalMatVec M_mat Φ_F (fun i => C_bas i k) = 0) :
    let V_sub : Submodule ℚ (QVec n) :=
      Submodule.span ℚ (Set.range fun k : Fin d_V => fun i =>
        (if hk : d_A + k.val < n then (C_bas i ⟨d_A + k.val, hk⟩ : ℚ) else 0))
    let e_k : Fin k_F → QVec n := fun l i =>
      (C_bas i ⟨d_A + d_V + l.val, by omega⟩ : ℚ)
    ∃ B : Module.Basis (Fin k_F) ℚ (Q_mod M_mat V_sub),
      (∀ l : Fin k_F, B l = R_proj M_mat V_sub (e_k l)) ∧
      (∀ (w : QVec n) (l : Fin k_F),
        B.repr (R_proj M_mat V_sub w) l =
          (c_C : ℚ)⁻¹ * ∑ r0 : Fin n, (C_inv ⟨d_A + d_V + l.val, by omega⟩ r0 : ℚ) * w r0) ∧
      (∀ (hVinv : ∀ v ∈ V_sub, T_Q M_mat v ∈ V_sub) (i j : Fin k_F),
        LinearMap.toMatrix B B (D_quot M_mat V_sub hVinv) i j =
          (certQuotMat M_mat C_bas C_inv d_A d_V k_F i j : ℚ) / (c_C : ℚ)) := by
  classical
  intro V_sub e_k
  have hC_mul' := mul_left_cancel_C_bas C_bas C_inv c_C hcC_pos hC_mul
  obtain ⟨hkerA, hkerF⟩ := ker_phi_eq_subspaceA_F M_mat hcAF_pos hΦA_m hΦF_m hprod hbezAF hA_roots hF_roots
  have hcne : (c_C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcC_pos.ne'
  have hcol_decomp : ∀ w : QVec n,
      w = ∑ k : Fin n, ((c_C : ℚ)⁻¹ * ∑ r0 : Fin n, (C_inv k r0 : ℚ) * w r0) •
        (fun i => (C_bas i k : ℚ)) := by
    intro w
    ext i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    calc w i = (c_C : ℚ)⁻¹ * ((c_C : ℚ) * w i) := by rw [← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
      _ = (c_C : ℚ)⁻¹ * ∑ r0 : Fin n, ((C_bas * C_inv) i r0 : ℚ) * w r0 := by
          congr 1
          rw [hC_mul]
          simp [Matrix.one_apply]
      _ = (c_C : ℚ)⁻¹ * ∑ r0 : Fin n, (∑ k : Fin n, (C_bas i k : ℚ) * (C_inv k r0 : ℚ)) * w r0 := by
          refine congrArg _ (Finset.sum_congr rfl fun r0 _ => ?_)
          rw [Matrix.mul_apply, Int.cast_sum]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by rw [Int.cast_mul]
      _ = (c_C : ℚ)⁻¹ * ∑ k : Fin n, (∑ r0 : Fin n, (C_inv k r0 : ℚ) * w r0) * (C_bas i k : ℚ) := by
          congr 1
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun r0 _ => by ring
      _ = ∑ k : Fin n, (c_C : ℚ)⁻¹ * (∑ r0 : Fin n, (C_inv k r0 : ℚ) * w r0) * (C_bas i k : ℚ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  have hbasA_mem : ∀ k : Fin n, k.val < d_A → (fun i => (C_bas i k : ℚ)) ∈ subspaceA M_mat := by
    intro k hk
    rw [← hkerA, LinearMap.mem_ker, ← intPolyEvalMatVec_eq, hbas_A k hk]
    ext i; simp
  have hbasV_mem : ∀ k : Fin n, d_A ≤ k.val → k.val < d_A + d_V →
      (fun i => (C_bas i k : ℚ)) ∈ V_sub := by
    intro k hk1 hk2
    refine Submodule.subset_span ⟨⟨k.val - d_A, by omega⟩, ?_⟩
    have hlt : d_A + (k.val - d_A) < n := by omega
    simp only [hlt, ↓reduceDIte]
    ext i; congr 2; ext; dsimp; omega
  have hbasF_mem : ∀ k : Fin n, d_A ≤ k.val → (fun i => (C_bas i k : ℚ)) ∈ subspaceF M_mat := by
    intro k hk
    rw [← hkerF, LinearMap.mem_ker, ← intPolyEvalMatVec_eq, hbas_F k hk]
    ext i; simp
  have hVF : V_sub ≤ subspaceF M_mat := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    have hlt : d_A + l.val < n := by omega
    simp only [hlt, ↓reduceDIte]
    exact hbasF_mem ⟨d_A + l.val, hlt⟩ (by dsimp; omega)
  let b_k : Fin k_F → Q_mod M_mat V_sub := fun l => R_proj M_mat V_sub (e_k l)
  have hli : LinearIndependent ℚ b_k := by
    rw [Fintype.linearIndependent_iff]
    intro c hc l0
    let u : QVec n := ∑ l : Fin k_F, c l • e_k l
    have hu_R : R_proj M_mat V_sub u = 0 := by
      simpa [u, b_k, map_sum, map_smul] using hc
    have hu_sup : u ∈ subspaceA M_mat ⊔ V_sub := by
      rw [← LinearMap.mem_ker] at hu_R
      dsimp only [R_proj] at hu_R
      rwa [Submodule.ker_mkQ] at hu_R
    have hu_F : u ∈ subspaceF M_mat :=
      Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _
        (hbasF_mem ⟨d_A + d_V + l.val, by omega⟩ (by dsimp; omega))
    obtain ⟨a, ha, v, hv, hav⟩ := Submodule.mem_sup.mp hu_sup
    have ha_F : a ∈ subspaceF M_mat := by
      have heq : a = u - v := by rw [← hav]; abel
      rw [heq]
      exact Submodule.sub_mem _ hu_F (hVF hv)
    have ha0 : a = 0 := (Submodule.disjoint_def.mp (isCompl_A_F M_mat).disjoint) a ha ha_F
    have hu_V : u ∈ V_sub := by rw [← hav, ha0, zero_add]; exact hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hu_V
    obtain ⟨b, hb⟩ := hu_V
    let k0 : Fin n := ⟨d_A + d_V + l0.val, by omega⟩
    have hdot : (∑ r0 : Fin n, (C_inv k0 r0 : ℚ) * u r0) =
        ∑ r0 : Fin n, (C_inv k0 r0 : ℚ) *
          (∑ m : Fin d_V, b m • (if hk : d_A + m.val < n then (C_bas r0 ⟨d_A + m.val, hk⟩ : ℚ) else 0)) := by
      refine Finset.sum_congr rfl fun r0 _ => ?_
      rw [← hb]
      simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h_lhs : (∑ r0 : Fin n, (C_inv k0 r0 : ℚ) * u r0) = (c_C : ℚ) * c l0 := by
      dsimp only [u, e_k]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      calc ∑ l : Fin k_F, ∑ r0 : Fin n, (C_inv k0 r0 : ℚ) * (c l * (C_bas r0 ⟨d_A + d_V + l.val, by omega⟩ : ℚ))
          = ∑ l : Fin k_F, c l * ((c_C : ℚ) * if k0 = ⟨d_A + d_V + l.val, by omega⟩ then 1 else 0) := by
              refine Finset.sum_congr rfl fun l _ => ?_
              have hmul_c : ∑ r0 : Fin n, (C_inv k0 r0 : ℚ) * (c l * (C_bas r0 ⟨d_A + d_V + l.val, by omega⟩ : ℚ)) =
                  c l * (((C_inv * C_bas) k0 ⟨d_A + d_V + l.val, by omega⟩ : ℤ) : ℚ) := by
                rw [Matrix.mul_apply, Int.cast_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun r0 _ => by rw [Int.cast_mul]; ring
              rw [hmul_c, hC_mul']
              simp [Matrix.one_apply, smul_eq_mul]
        _ = (c_C : ℚ) * c l0 := by
              have hcond : ∀ l : Fin k_F, (k0 = ⟨d_A + d_V + l.val, by omega⟩) ↔ l = l0 := fun l => by
                constructor
                · intro h; ext; have := congrArg Fin.val h; dsimp [k0] at this; omega
                · intro h; subst h; rfl
              simp_rw [hcond]
              simp [mul_comm]
    have h_rhs : (∑ r0 : Fin n, (C_inv k0 r0 : ℚ) *
          (∑ m : Fin d_V, b m • (if hk : d_A + m.val < n then (C_bas r0 ⟨d_A + m.val, hk⟩ : ℚ) else 0))) = 0 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun m _ => ?_
      have hm_lt : d_A + m.val < n := by omega
      simp only [hm_lt, ↓reduceDIte, smul_eq_mul]
      have hmul_0 : ∑ r0 : Fin n, (C_inv k0 r0 : ℚ) * (b m * (C_bas r0 ⟨d_A + m.val, hm_lt⟩ : ℚ)) =
          b m * (((C_inv * C_bas) k0 ⟨d_A + m.val, hm_lt⟩ : ℤ) : ℚ) := by
        rw [Matrix.mul_apply, Int.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r0 _ => by rw [Int.cast_mul]; ring
      rw [hmul_0, hC_mul']
      have hne : k0 ≠ ⟨d_A + m.val, hm_lt⟩ := by
        intro h; have := congrArg Fin.val h; dsimp [k0] at this; omega
      simp [Matrix.one_apply, hne]
    rw [h_lhs, h_rhs] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left hcne
  have hrepr_w : ∀ w : QVec n,
      R_proj M_mat V_sub w = ∑ l : Fin k_F,
        ((c_C : ℚ)⁻¹ * ∑ r0 : Fin n, (C_inv ⟨d_A + d_V + l.val, by omega⟩ r0 : ℚ) * w r0) • b_k l := by
    intro w
    conv_lhs => rw [hcol_decomp w]
    rw [map_sum]
    have hsplit : ∀ k : Fin n,
        R_proj M_mat V_sub (((c_C : ℚ)⁻¹ * ∑ r0 : Fin n, (C_inv k r0 : ℚ) * w r0) •
          (fun i => (C_bas i k : ℚ))) =
        if hk : d_A + d_V ≤ k.val then
          ((c_C : ℚ)⁻¹ * ∑ r0 : Fin n, (C_inv k r0 : ℚ) * w r0) •
            b_k ⟨k.val - (d_A + d_V), by omega⟩
        else 0 := by
      intro k
      split_ifs with hk
      · rw [map_smul]
        congr 2; dsimp only [b_k, e_k]; congr 1; ext i; congr 2; ext; dsimp; omega
      · rw [map_smul]
        have hzero : R_proj M_mat V_sub (fun i => (C_bas i k : ℚ)) = 0 := by
          rw [← LinearMap.mem_ker]
          dsimp only [R_proj]
          rw [Submodule.ker_mkQ]
          by_cases hkA : k.val < d_A
          · exact Submodule.mem_sup_left (hbasA_mem k hkA)
          · exact Submodule.mem_sup_right (hbasV_mem k (by omega) (by omega))
        rw [hzero, smul_zero]
    simp_rw [hsplit]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => d_A + d_V ≤ k.val)]
    have h0 : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ d_A + d_V ≤ k.val),
        (if hk : d_A + d_V ≤ k.val then
          ((c_C : ℚ)⁻¹ * ∑ r0 : Fin n, (C_inv k r0 : ℚ) * w r0) •
            b_k ⟨k.val - (d_A + d_V), by omega⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [dif_neg (Finset.mem_filter.mp hk).2]
    rw [h0, add_zero]
    refine Finset.sum_bij (fun k hk => ⟨k.val - (d_A + d_V), by have := (Finset.mem_filter.mp hk).2; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun k1 hk1 k2 hk2 h => by
        have h1 := (Finset.mem_filter.mp hk1).2
        have h2 := (Finset.mem_filter.mp hk2).2
        have := congrArg Fin.val h; dsimp at this; ext; omega)
      (fun l _ => ⟨⟨d_A + d_V + l.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩)
      (fun k hk => by
        have h1 := (Finset.mem_filter.mp hk).2
        have hkn := k.isLt
        rw [dif_pos h1]
        have heq_k : (⟨d_A + d_V + (k.val - (d_A + d_V)), by omega⟩ : Fin n) = k :=
          Fin.ext (by dsimp; omega)
        simp only [heq_k])
  have hsp : ⊤ ≤ Submodule.span ℚ (Set.range b_k) := by
    intro q _
    induction q using Submodule.Quotient.induction_on with
    | H w =>
      change R_proj M_mat V_sub w ∈ Submodule.span ℚ (Set.range b_k)
      rw [hrepr_w w]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  let B : Module.Basis (Fin k_F) ℚ (Q_mod M_mat V_sub) := Module.Basis.mk hli hsp
  have hB_eq : ∀ l : Fin k_F, B l = R_proj M_mat V_sub (e_k l) := fun l => by
    simp [B, b_k]
  have hB_repr : ∀ (w : QVec n) (l : Fin k_F),
      B.repr (R_proj M_mat V_sub w) l =
        (c_C : ℚ)⁻¹ * ∑ r0 : Fin n, (C_inv ⟨d_A + d_V + l.val, by omega⟩ r0 : ℚ) * w r0 := by
    intro w l
    have hsum : R_proj M_mat V_sub w = ∑ m : Fin k_F,
        ((c_C : ℚ)⁻¹ * ∑ r0 : Fin n, (C_inv ⟨d_A + d_V + m.val, by omega⟩ r0 : ℚ) * w r0) • B m := by
      simpa only [hB_eq] using hrepr_w w
    let ev : (Fin k_F →₀ ℚ) →+ ℚ :=
      { toFun := fun f => f l, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h_eq := congrArg (fun q => ev (B.repr q)) hsum
    rw [map_sum, map_sum] at h_eq
    simp only [LinearEquiv.map_smul, Module.Basis.repr_self, ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Finsupp.smul_single, smul_eq_mul, Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h_eq
    simpa only [mul_one] using h_eq
  refine ⟨B, hB_eq, hB_repr, fun hVinv i j => ?_⟩
  rw [LinearMap.toMatrix_apply, hB_eq j, D_quot_comm, hB_repr]
  dsimp only [certQuotMat]
  have h1 : d_A + d_V + i.val < n := by omega
  have h2 : d_A + d_V + j.val < n := by omega
  rw [dif_pos h1, dif_pos h2, div_eq_inv_mul]
  congr 1
  conv_rhs => rw [Matrix.mul_apply, Int.cast_sum]
  calc ∑ r0 : Fin n, (C_inv ⟨d_A + d_V + i.val, h1⟩ r0 : ℚ) * T_Q M_mat (e_k j) r0
      = ∑ r0 : Fin n, (C_inv ⟨d_A + d_V + i.val, h1⟩ r0 : ℚ) *
          (∑ c0 : Fin n, (M_mat r0 c0 : ℚ) * (C_bas c0 ⟨d_A + d_V + j.val, h2⟩ : ℚ)) := by
          refine Finset.sum_congr rfl fun r0 _ => ?_
          simp [T_Q, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, e_k]
    _ = ∑ x : Fin n, (((∑ x_1 : Fin n, C_inv ⟨d_A + d_V + i.val, h1⟩ x_1 * M_mat x_1 x) *
          C_bas x ⟨d_A + d_V + j.val, h2⟩ : ℤ) : ℚ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c0 _ => ?_
          rw [Int.cast_mul, Int.cast_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r0 _ => by rw [Int.cast_mul]; ring
    _ = ∑ x : Fin n, (((C_inv * M_mat) ⟨d_A + d_V + i.val, h1⟩ x *
          C_bas x ⟨d_A + d_V + j.val, h2⟩ : ℤ) : ℚ) := by
          refine Finset.sum_congr rfl fun c0 _ => ?_
          rw [Matrix.mul_apply]

lemma cert_quot_basis_and_matveev {n r : ℕ} (P : Rows n r)
    (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (Φ_A Φ_F U_AF V_AF : ℤ[X]) (c_AF : ℕ) (hcAF_pos : 0 < c_AF)
    (hΦA_m : Φ_A.Monic) (hΦF_m : Φ_F.Monic) (hprod : Φ_A * Φ_F = M_mat.charpoly)
    (hbezAF : Φ_A * U_AF + Φ_F * V_AF = Polynomial.C (c_AF : ℤ))
    (hA_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_A = 0 → μ = 0 ∨ μ ^ universalPeriod n = 1)
    (hF_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_F = 0 → μ ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ ^ m ≠ 1)
    (d_A d_V k_F : ℕ) (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ)
    (hd_sum : d_A + d_V + k_F = n) (hcC_pos : 0 < c_C)
    (hC_mul : C_bas * C_inv = (c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hM_bd : ∀ i j, (M_mat i j).natAbs ≤
      2 ^ matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hCbas_bd : ∀ i j, (C_bas i j).natAbs ≤
      2 ^ kerSubspaceWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hcC_bd : c_C ≤ 2 ^ basisInvWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hCinv_bd : ∀ i j, (C_inv i j).natAbs ≤
      2 ^ basisInvWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hbas_A : ∀ k : Fin n, k.val < d_A → intPolyEvalMatVec M_mat Φ_A (fun i => C_bas i k) = 0)
    (hbas_F : ∀ k : Fin n, d_A ≤ k.val → intPolyEvalMatVec M_mat Φ_F (fun i => C_bas i k) = 0)
    (hVinv : ∀ v ∈ Submodule.span ℚ (Set.range fun k : Fin d_V => fun i =>
      (if hk : d_A + k.val < n then (C_bas i ⟨d_A + k.val, hk⟩ : ℚ) else 0)), T_Q M_mat v ∈
      Submodule.span ℚ (Set.range fun k : Fin d_V => fun i =>
        (if hk : d_A + k.val < n then (C_bas i ⟨d_A + k.val, hk⟩ : ℚ) else 0)))
    {s : ℕ} (hs : 0 < s) (hs_len : (Decision.encodeNat s).length ≤
      periodBitsPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (d_per : ℕ → Vec n)
    (hd_bd : ∀ t i, (d_per t i).natAbs ≤
      2 ^ offsetWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    {u : ℕ → QVec n}
    (hu_orb : Orbit (T_Q M_mat) (fun t => projF M_mat (fun i => (d_per t i : ℚ))) u)
    (hu_per : ∀ t, u (t + s) = u t) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    let V_sub : Submodule ℚ (QVec n) :=
      Submodule.span ℚ (Set.range fun k : Fin d_V => fun i =>
        (if hk : d_A + k.val < n then (C_bas i ⟨d_A + k.val, hk⟩ : ℚ) else 0))
    let e_k : Fin k_F → QVec n := fun l i =>
      (C_bas i ⟨d_A + d_V + l.val, by omega⟩ : ℚ)
    let p_M := Classical.choose MatveevBounds.matveevWidth_polyBounded
    ∃ B : Module.Basis (Fin k_F) ℚ (Q_mod M_mat V_sub),
      (∀ l : Fin k_F, B l = R_proj M_mat V_sub (e_k l)) ∧
      (∀ (w : QVec n) (l : Fin k_F),
        B.repr (R_proj M_mat V_sub w) l =
          (c_C : ℚ)⁻¹ * ∑ r0 : Fin n, (C_inv ⟨d_A + d_V + l.val, by omega⟩ r0 : ℚ) * w r0) ∧
      (∀ t (l : Fin k_F),
        ‖((B.repr (R_proj M_mat V_sub (u t)) l : ℚ) : ℂ)‖ ≤
          (2 : ℝ) ^ (matveevQuotWidthPoly p_M).eval L) := by
  classical
  intro L V_sub e_k p_M
  have hconv := Decision.encodePackedRows_converse_bounds P
  have hn_L : n ≤ L := hconv.1
  have hL_pos : 1 ≤ L := encodePackedRows_length_pos P
  obtain ⟨B, hB_eq, hB_repr, hB_mat⟩ := adapted_basis_quotient M_mat Φ_A Φ_F U_AF V_AF c_AF hcAF_pos
    hΦA_m hΦF_m hprod hbezAF hA_roots hF_roots d_A d_V k_F C_bas C_inv c_C hd_sum hcC_pos hC_mul
    hbas_A hbas_F
  obtain ⟨_, hkerF⟩ := ker_phi_eq_subspaceA_F M_mat hcAF_pos hΦA_m hΦF_m hprod hbezAF hA_roots hF_roots
  have hVF : V_sub ≤ subspaceF M_mat := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨l, rfl⟩
    change (fun i => if hk : d_A + l.val < n then (C_bas i ⟨d_A + l.val, hk⟩ : ℚ) else 0) ∈ subspaceF M_mat
    have hlt : d_A + l.val < n := by omega
    simp only [hlt, ↓reduceDIte]
    have hv := hbas_F ⟨d_A + l.val, hlt⟩ (by dsimp; omega)
    rw [← hkerF, LinearMap.mem_ker]
    have heq := intPolyEvalMatVec_eq M_mat Φ_F (fun i => C_bas i ⟨d_A + l.val, hlt⟩)
    rw [← heq, hv]
    ext i; simp
  set M_W := matrixWidthPoly.eval L
  set B_kb := kerSubspaceWidthPoly.eval L
  set B_inv := basisInvWidthPoly.eval L
  set b_Q := quotMatWidthPoly.eval L
  set O_W := offsetWidthPoly.eval L
  set l_s := periodBitsPoly.eval L
  have hQM_bd : ∀ i j : Fin k_F,
      (certQuotMat M_mat C_bas C_inv d_A d_V k_F i j).natAbs ≤ 2 ^ b_Q := by
    intro i j
    dsimp only [certQuotMat]
    have h1 : d_A + d_V + i.val < n := by omega
    have h2 : d_A + d_V + j.val < n := by omega
    rw [dif_pos h1, dif_pos h2, Matrix.mul_apply]
    refine (Int.natAbs_sum_le _ _).trans ?_
    have hsum1 : ∑ c0 : Fin n, ((C_inv * M_mat) ⟨d_A + d_V + i.val, h1⟩ c0 *
          C_bas c0 ⟨d_A + d_V + j.val, h2⟩).natAbs ≤
        n * ((n * (2 ^ B_inv * 2 ^ M_W)) * 2 ^ B_kb) := by
      calc ∑ c0 : Fin n, ((C_inv * M_mat) ⟨d_A + d_V + i.val, h1⟩ c0 *
              C_bas c0 ⟨d_A + d_V + j.val, h2⟩).natAbs
          ≤ ∑ _c0 : Fin n, (n * (2 ^ B_inv * 2 ^ M_W)) * 2 ^ B_kb := by
            refine Finset.sum_le_sum fun c0 _ => ?_
            rw [Int.natAbs_mul]
            refine Nat.mul_le_mul ?_ (hCbas_bd c0 _)
            rw [Matrix.mul_apply]
            refine (Int.natAbs_sum_le _ _).trans ?_
            calc ∑ r0 : Fin n, (C_inv ⟨d_A + d_V + i.val, h1⟩ r0 * M_mat r0 c0).natAbs
                ≤ ∑ _r0 : Fin n, 2 ^ B_inv * 2 ^ M_W := by
                  refine Finset.sum_le_sum fun r0 _ => ?_
                  rw [Int.natAbs_mul]
                  exact Nat.mul_le_mul (hCinv_bd _ r0) (hM_bd r0 c0)
              _ = n * (2 ^ B_inv * 2 ^ M_W) := by simp
        _ = n * ((n * (2 ^ B_inv * 2 ^ M_W)) * 2 ^ B_kb) := by simp
    have hn_2L : n ≤ 2 ^ L := (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) hn_L)
    calc ∑ c0 : Fin n, ((C_inv * M_mat) ⟨d_A + d_V + i.val, h1⟩ c0 *
            C_bas c0 ⟨d_A + d_V + j.val, h2⟩).natAbs
        ≤ 2 ^ L * ((2 ^ L * (2 ^ B_inv * 2 ^ M_W)) * 2 ^ B_kb) :=
          hsum1.trans (Nat.mul_le_mul hn_2L (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hn_2L)))
      _ ≤ 2 ^ b_Q := by
          rw [← pow_add, ← pow_add, ← pow_add, ← pow_add]
          refine Nat.pow_le_pow_right (by decide) ?_
          dsimp only [b_Q, quotMatWidthPoly, B_inv, M_W, B_kb]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
          omega
  let M_Q : Matrix (Fin k_F) (Fin k_F) ℚ := LinearMap.toMatrix B B (D_quot M_mat V_sub hVinv)
  have hMQ_dvd : M_Q.den ∣ c_C := by
    rw [Matrix.den_dvd_iff]
    intro i j
    have hij := hB_mat hVinv i j
    change M_Q i j = (certQuotMat M_mat C_bas C_inv d_A d_V k_F i j : ℚ) / (c_C : ℚ) at hij
    have hmul : M_Q i j * (c_C : ℚ) = (certQuotMat M_mat C_bas C_inv d_A d_V k_F i j : ℤ) := by
      rw [hij, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hcC_pos.ne')]
    have hnum_eq : ((M_Q i j).num : ℚ) * (c_C : ℚ) =
        (certQuotMat M_mat C_bas C_inv d_A d_V k_F i j : ℚ) * ((M_Q i j).den : ℚ) := by
      have hden0 : ((M_Q i j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (M_Q i j).den_nz
      rw [← Rat.num_div_den (M_Q i j)] at hij
      field_simp [Nat.cast_ne_zero.mpr hcC_pos.ne', hden0] at hij
      exact hij.trans (mul_comm _ _)
    have hnum_eqZ : (M_Q i j).num * (c_C : ℤ) =
        certQuotMat M_mat C_bas C_inv d_A d_V k_F i j * ((M_Q i j).den : ℤ) := by
      exact_mod_cast hnum_eq
    have hnum_nat : (M_Q i j).num.natAbs * c_C =
        (certQuotMat M_mat C_bas C_inv d_A d_V k_F i j).natAbs * (M_Q i j).den := by
      have h := congrArg Int.natAbs hnum_eqZ
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using h
    have hdvd_nat : (M_Q i j).den ∣ (M_Q i j).num.natAbs * c_C :=
      ⟨(certQuotMat M_mat C_bas C_inv d_A d_V k_F i j).natAbs, by rw [hnum_nat, mul_comm]⟩
    exact (M_Q i j).reduced.symm.dvd_of_dvd_mul_left hdvd_nat
  have hMQ_den_le_c : M_Q.den ≤ c_C := Nat.le_of_dvd hcC_pos hMQ_dvd
  have hMQ_den_bd : M_Q.den ≤ 2 ^ b_Q := by
    refine hMQ_den_le_c.trans (hcC_bd.trans (Nat.pow_le_pow_right (by decide) ?_))
    dsimp only [b_Q, quotMatWidthPoly, B_inv]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have hMQ_num_bd : ∀ i j : Fin k_F, |M_Q.num i j| ≤ (2 ^ b_Q : ℤ) := by
    intro i j
    have h1 : (M_Q.num i j : ℚ) = M_Q i j * (M_Q.den : ℚ) :=
      (div_eq_iff (Nat.cast_ne_zero.mpr M_Q.den_ne_zero)).mp (M_Q.num_div_den i j)
    have hij := hB_mat hVinv i j
    change M_Q i j = (certQuotMat M_mat C_bas C_inv d_A d_V k_F i j : ℚ) / (c_C : ℚ) at hij
    have h2 : |M_Q i j| ≤ (2 ^ b_Q : ℚ) / (c_C : ℚ) := by
      have hcpos_q : (0 : ℚ) < (c_C : ℚ) := Nat.cast_pos.mpr hcC_pos
      rw [hij, abs_div, abs_of_pos hcpos_q]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have hqm : |(certQuotMat M_mat C_bas C_inv d_A d_V k_F i j : ℤ)| ≤ ((2 ^ b_Q : ℕ) : ℤ) := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast hQM_bd i j
      exact_mod_cast hqm
    have h3 : |(M_Q.num i j : ℚ)| ≤ (2 ^ b_Q : ℚ) := by
      have hden_nn : (0 : ℚ) ≤ (M_Q.den : ℚ) := Nat.cast_nonneg _
      rw [h1, abs_mul, abs_of_nonneg hden_nn]
      calc |M_Q i j| * (M_Q.den : ℚ)
          ≤ ((2 ^ b_Q : ℚ) / (c_C : ℚ)) * (c_C : ℚ) :=
            mul_le_mul h2 (Nat.cast_le.mpr hMQ_den_le_c) (Nat.cast_nonneg _) (by positivity)
        _ = (2 ^ b_Q : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hcC_pos.ne')
    exact_mod_cast h3
  have hs_le : s ≤ 2 ^ l_s := (Decision.lt_two_pow_length_encodeNat s).le.trans (Nat.pow_le_pow_right (by decide) hs_len)
  let u_Q := O_W + B_inv + L + 2
  have hu_bd : ∀ t (i : Fin k_F),
      ‖((B.repr (R_proj M_mat V_sub (projF M_mat (fun j => (d_per t j : ℚ)))) i : ℚ) : ℂ)‖ ≤
        (2 : ℝ) ^ u_Q := by
    intro t i
    have hR_proj : R_proj M_mat V_sub (projF M_mat (fun j => (d_per t j : ℚ))) =
        R_proj M_mat V_sub (fun j => (d_per t j : ℚ)) := by
      have hsub : projF M_mat (fun j => (d_per t j : ℚ)) - (fun j => (d_per t j : ℚ)) =
          - projA M_mat (fun j => (d_per t j : ℚ)) := by
        change (projF M_mat - 1) _ = _; simp [projF]
      rw [← sub_eq_zero, ← map_sub, hsub, map_neg, neg_eq_zero, ← LinearMap.mem_ker]
      dsimp only [R_proj]; rw [Submodule.ker_mkQ]
      exact Submodule.mem_sup_left (projA_mem M_mat _)
    rw [hR_proj, hB_repr, Complex.norm_ratCast]
    push_cast
    rw [abs_mul, abs_inv, abs_of_pos (Nat.cast_pos.mpr hcC_pos)]
    have h_inv_le : (c_C : ℝ)⁻¹ ≤ 1 := by
      have hc1 : (1 : ℝ) ≤ c_C := by exact_mod_cast hcC_pos
      exact inv_le_one_of_one_le₀ hc1
    have h_sum_le : |(∑ r0 : Fin n, (C_inv ⟨d_A + d_V + i.val, by omega⟩ r0 : ℝ) * (d_per t r0 : ℝ))| ≤
        (2 : ℝ) ^ (O_W + B_inv + L) := by
      have hnat : (∑ r0 : Fin n, C_inv ⟨d_A + d_V + i.val, by omega⟩ r0 * d_per t r0).natAbs ≤
          2 ^ (O_W + B_inv + L) := by
        refine (Int.natAbs_sum_le _ _).trans ?_
        calc ∑ r0 : Fin n, (C_inv ⟨d_A + d_V + i.val, by omega⟩ r0 * d_per t r0).natAbs
            ≤ ∑ _r0 : Fin n, 2 ^ B_inv * 2 ^ O_W := by
              refine Finset.sum_le_sum fun r0 _ => ?_
              rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hCinv_bd _ r0) (hd_bd t r0)
          _ = n * (2 ^ B_inv * 2 ^ O_W) := by simp
          _ ≤ 2 ^ L * (2 ^ B_inv * 2 ^ O_W) :=
              Nat.mul_le_mul_right _ (hn_L.trans Nat.lt_two_pow_self.le)
          _ = 2 ^ (O_W + B_inv + L) := by rw [← pow_add, ← pow_add]; congr 1; omega
      have hint : |(∑ r0 : Fin n, C_inv ⟨d_A + d_V + i.val, by omega⟩ r0 * d_per t r0 : ℤ)| ≤
          ((2 ^ (O_W + B_inv + L) : ℕ) : ℤ) := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast hnat
      exact_mod_cast hint
    calc (c_C : ℝ)⁻¹ * |(∑ r0 : Fin n, (C_inv ⟨d_A + d_V + i.val, by omega⟩ r0 : ℝ) *
            (d_per t r0 : ℝ))|
        ≤ 1 * (2 : ℝ) ^ (O_W + B_inv + L) :=
          mul_le_mul h_inv_le h_sum_le (abs_nonneg _) (by positivity)
      _ = (2 : ℝ) ^ (O_W + B_inv + L) := one_mul _
      _ ≤ (2 : ℝ) ^ u_Q := by
          gcongr; norm_num; omega
  refine ⟨B, hB_eq, hB_repr, fun t l => ?_⟩
  have hmat := quotient_periodic_height_log_bound M_mat hVF hVinv B hs hs_le hu_orb
    (fun t => congrArg (R_proj M_mat V_sub) (hu_per t)) hMQ_den_bd hMQ_num_bd hu_bd t
  have hnorm_l : ‖((B.repr (R_proj M_mat V_sub (u t)) l : ℚ) : ℂ)‖ ≤
      ‖fun i : Fin k_F => ((B.repr (R_proj M_mat V_sub (u t)) i : ℚ) : ℂ)‖ :=
    norm_le_pi_norm (fun i : Fin k_F => ((B.repr (R_proj M_mat V_sub (u t)) i : ℚ) : ℂ)) l
  have h1 : ‖((B.repr (R_proj M_mat V_sub (u t)) l : ℚ) : ℂ)‖ ≤
      (2 : ℝ) ^ matveevWidth k_F k_F b_Q l_s u_Q := by
    linarith [hmat]
  have hpM_spec := Classical.choose_spec MatveevBounds.matveevWidth_polyBounded
  have harg : k_F + k_F + b_Q + l_s + u_Q ≤
      2 * L + b_Q + l_s + (O_W + B_inv + L + 2) := by
    dsimp only [u_Q]; omega
  have hmono : matveevWidth k_F k_F b_Q l_s u_Q ≤ (matveevQuotWidthPoly p_M).eval L := by
    refine (hpM_spec k_F k_F b_Q l_s u_Q).trans ?_
    dsimp only [matveevQuotWidthPoly]
    rw [Polynomial.eval_comp]
    refine poly_nat_mono p_M ?_
    dsimp only [b_Q, l_s, O_W, B_inv]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  exact h1.trans (pow_le_pow_right₀ (by norm_num) hmono)

lemma last_nonneg_iff_witness (d : ℕ) : ∀ (f : Seq),
    (0 ≤ last d f ↔
      (∀ k ≤ d, (delta^[k] f) 0 = 0) ∨
      ∃ k ≤ d, 0 < (delta^[k] f) 0 ∧ ∀ m, k < m → m ≤ d → (delta^[m] f) 0 = 0) ∧
    ((∀ k ≤ d, (delta^[k] f) 0 = 0) → last d f = 0) ∧
    (∀ k ≤ d, 0 < (delta^[k] f) 0 → (∀ m, k < m → m ≤ d → (delta^[m] f) 0 = 0) →
      last d f = (delta^[k] f) 0) := by
  induction d with
  | zero =>
    intro f
    refine ⟨?_, fun hz => hz 0 le_rfl, fun k hk _ _ => by obtain rfl : k = 0 := (by omega); rfl⟩
    simp only [last, Nat.le_zero, forall_eq, exists_eq_left, Function.iterate_zero, id_eq]
    exact ⟨fun h => h.eq_or_lt.elim (fun h0 => Or.inl h0.symm)
        (fun hp => Or.inr ⟨hp, fun m hm1 hm2 => by omega⟩),
      fun h => h.elim (fun h0 => h0.symm.le) (fun h => h.1.le)⟩
  | succ d ih =>
    intro f
    obtain ⟨ih_iff, ih_zero, ih_pos⟩ := ih (delta f)
    have h_shift : ∀ m : ℕ, (delta^[m] (delta f)) 0 = (delta^[m + 1] f) 0 := fun m => by
      rw [← Function.iterate_succ_apply]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro hnn
        rw [last] at hnn
        split_ifs at hnn with hlast0
        · rcases hnn.eq_or_lt with h0 | hpos
          · left
            intro k hk
            rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
            · exact h0.symm
            · have hk1 : k - 1 ≤ d := by omega
              have hd_nn : 0 ≤ last d (delta f) := by rw [hlast0]
              rcases ih_iff.mp hd_nn with hdz | ⟨k', hk', hk'_pos, _⟩
              · rw [show k = k - 1 + 1 by omega, ← h_shift (k - 1)]; exact hdz (k - 1) hk1
              · rw [ih_pos k' hk' hk'_pos ‹_›] at hlast0; linarith
          · right
            refine ⟨0, Nat.zero_le _, hpos, fun m hm1 hm2 => ?_⟩
            have hd_nn : 0 ≤ last d (delta f) := by rw [hlast0]
            rcases ih_iff.mp hd_nn with hdz | ⟨k', hk', hk'_pos, _⟩
            · rw [show m = m - 1 + 1 by omega, ← h_shift (m - 1)]; exact hdz (m - 1) (by omega)
            · rw [ih_pos k' hk' hk'_pos ‹_›] at hlast0; linarith
        · right
          have hd_nn : 0 ≤ last d (delta f) := hnn
          rcases ih_iff.mp hd_nn with hdz | ⟨k', hk', hk'_pos, hk'_max⟩
          · exact absurd (ih_zero hdz) hlast0
          · refine ⟨k' + 1, by omega, by rw [← h_shift]; exact hk'_pos, fun m hm1 hm2 => ?_⟩
            rw [show m = m - 1 + 1 by omega, ← h_shift (m - 1)]
            exact hk'_max (m - 1) (by omega) (by omega)
      · rintro (hz | ⟨k, hk, hpos, hmax⟩)
        · have hz_d : ∀ k ≤ d, (delta^[k] (delta f)) 0 = 0 := fun k hk => by
            rw [h_shift]; exact hz (k + 1) (by omega)
          rw [last, if_pos (ih_zero hz_d)]
          exact (hz 0 (Nat.zero_le _)).ge
        · rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
          · have hz_d : ∀ m ≤ d, (delta^[m] (delta f)) 0 = 0 := fun m hm => by
              rw [h_shift]; exact hmax (m + 1) (Nat.succ_pos _) (by omega)
            rw [last, if_pos (ih_zero hz_d)]
            exact hpos.le
          · have hlast_eq : last d (delta f) = (delta^[k - 1] (delta f)) 0 :=
              ih_pos (k - 1) (by omega) (by rw [h_shift, show k - 1 + 1 = k by omega]; exact hpos)
                (fun m hm1 hm2 => by rw [h_shift]; exact hmax (m + 1) (by omega) (by omega))
            have hlast_pos : 0 < last d (delta f) := by
              rw [hlast_eq, h_shift, show k - 1 + 1 = k by omega]; exact hpos
            rw [last, if_neg hlast_pos.ne']
            exact hlast_pos.le
    · intro hz
      have hz_d : ∀ k ≤ d, (delta^[k] (delta f)) 0 = 0 := fun k hk => by
        rw [h_shift]; exact hz (k + 1) (by omega)
      rw [last, if_pos (ih_zero hz_d)]
      exact hz 0 (Nat.zero_le _)
    · intro k hk hpos hmax
      rcases Nat.eq_or_lt_of_le (Nat.zero_le k) with rfl | hk_pos
      · have hz_d : ∀ m ≤ d, (delta^[m] (delta f)) 0 = 0 := fun m hm => by
          rw [h_shift]; exact hmax (m + 1) (Nat.succ_pos _) (by omega)
        rw [last, if_pos (ih_zero hz_d)]; rfl
      · have hlast_eq : last d (delta f) = (delta^[k - 1] (delta f)) 0 :=
          ih_pos (k - 1) (by omega) (by rw [h_shift, show k - 1 + 1 = k by omega]; exact hpos)
            (fun m hm1 hm2 => by rw [h_shift]; exact hmax (m + 1) (by omega) (by omega))
        have hlast_pos : 0 < last d (delta f) := by
          rw [hlast_eq, h_shift, show k - 1 + 1 = k by omega]; exact hpos
        rw [last, if_neg hlast_pos.ne', hlast_eq, h_shift, show k - 1 + 1 = k by omega]

lemma universalPeriod_le {n L : ℕ} (hn_L : n ≤ L) (_hL_pos : 1 ≤ L) :
    universalPeriod n ≤ 2 ^ ((2 * L ^ 2 + 1) ^ 2) := by
  let M := max 1 (2 * n ^ 2)
  let S := Finset.Icc 1 M
  have hS_pos : ∀ x ∈ S, 0 < x := fun x hx => (Finset.mem_Icc.mp hx).1
  have hdvd : universalPeriod n ∣ ∏ x ∈ S, x :=
    Finset.lcm_dvd fun x hx => Finset.dvd_prod_of_mem id hx
  have hprod_pos : 0 < ∏ x ∈ S, x := Finset.prod_pos hS_pos
  have hM_le : M ≤ 2 * L ^ 2 + 1 := by
    dsimp only [M]
    have hn2 : n ^ 2 ≤ L ^ 2 := Nat.pow_le_pow_left hn_L 2
    omega
  have hcard : S.card ≤ M := by
    rw [Nat.card_Icc]; omega
  calc universalPeriod n
      ≤ ∏ x ∈ S, x := Nat.le_of_dvd hprod_pos hdvd
    _ ≤ ∏ _x ∈ S, M := Finset.prod_le_prod' fun x hx => (Finset.mem_Icc.mp hx).2
    _ = M ^ S.card := by simp
    _ ≤ (2 * L ^ 2 + 1) ^ (2 * L ^ 2 + 1) :=
        (Nat.pow_le_pow_left hM_le S.card).trans (Nat.pow_le_pow_right (by omega) (hcard.trans hM_le))
    _ ≤ (2 ^ (2 * L ^ 2 + 1)) ^ (2 * L ^ 2 + 1) :=
        Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ = 2 ^ ((2 * L ^ 2 + 1) ^ 2) := by rw [← pow_mul, ← sq]

lemma delta_pow_eq (k : ℕ) : ∀ (f : Seq) (t : ℕ),
    (delta^[k] f) t = ∑ m ∈ Finset.range (k + 1), ((-1 : ℚ) ^ (k - m) * (k.choose m : ℚ)) * f (t + m) := by
  induction k with
  | zero => intro f t; simp
  | succ k ih =>
    intro f t
    rw [Function.iterate_succ_apply, ih (delta f) t]
    simp only [delta]
    have hsplit : ∑ m ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ (k - m) * (k.choose m : ℚ)) * (f (t + m + 1) - f (t + m)) =
        (∑ m ∈ Finset.range (k + 1), ((-1 : ℚ) ^ (k - m) * (k.choose m : ℚ)) * f (t + (m + 1))) -
        (∑ m ∈ Finset.range (k + 1), ((-1 : ℚ) ^ (k - m) * (k.choose m : ℚ)) * f (t + m)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [mul_sub]; rfl
    rw [hsplit]
    have hA : ∑ m ∈ Finset.range (k + 1), ((-1 : ℚ) ^ (k - m) * (k.choose m : ℚ)) * f (t + (m + 1)) =
        ∑ m ∈ Finset.range (k + 2),
          (if m = 0 then 0 else (-1 : ℚ) ^ (k + 1 - m) * (k.choose (m - 1) : ℚ)) * f (t + m) := by
      rw [Finset.sum_range_succ' _ (k + 1), if_pos rfl, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [if_neg (Nat.succ_ne_zero m), Nat.succ_sub_succ, Nat.add_sub_cancel]
    have hB : ∑ m ∈ Finset.range (k + 1), ((-1 : ℚ) ^ (k - m) * (k.choose m : ℚ)) * f (t + m) =
        ∑ m ∈ Finset.range (k + 2),
          (if m = k + 1 then 0 else (-1 : ℚ) ^ (k - m) * (k.choose m : ℚ)) * f (t + m) := by
      rw [Finset.sum_range_succ _ (k + 1), if_pos rfl, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmk : m ≠ k + 1 := (Finset.mem_range.mp hm).ne
      rw [if_neg hmk]
    rw [hA, hB, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_le : m ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [← sub_mul]
    congr 1
    rcases eq_or_ne m 0 with rfl | hm0
    · simp only [Nat.choose_zero_right, Nat.sub_zero, pow_zero, mul_one, ↓reduceIte,
        Nat.zero_eq, zero_sub, Nat.cast_one]
      rw [if_neg (Nat.succ_ne_zero k).symm, pow_succ]; ring
    · rcases eq_or_ne m (k + 1) with rfl | hmk1
      · simp [Nat.choose_self]
      · rw [if_neg hm0, if_neg hmk1]
        have hm_ge1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hm_lt : m ≤ k := by omega
        obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm_ge1
        rw [Nat.add_sub_cancel, Nat.choose_succ_succ']
        have hexp : k - m' = (k - (m' + 1)) + 1 := by omega
        have hexp2 : k + 1 - (m' + 1) = k - m' := by omega
        rw [hexp2, hexp, pow_succ]
        push_cast; ring

lemma castOrbit_split {n : ℕ} (M_mat : Matrix (Fin n) (Fin n) ℤ) (d_per : ℕ → Vec n)
    (x : Vec n) (t : ℕ) :
    castOrbit M_mat d_per x t =
      (T_Q M_mat ^ t) (fun i => (x i : ℚ)) +
      ∑ m ∈ Finset.range t, (T_Q M_mat ^ (t - 1 - m)) (fun i => (d_per m i : ℚ)) := by
  have horb := castOrbit_is_orbit M_mat d_per x
  induction t with
  | zero =>
    ext i
    simp [castOrbit, orbit]
  | succ t ih =>
    rw [horb t, ih, map_add, map_sum, pow_succ', Module.End.mul_apply, add_assoc]
    congr 1
    rw [Finset.sum_range_succ, show t + 1 - 1 - t = 0 by omega, pow_zero, Module.End.one_apply]
    congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmt : m < t := Finset.mem_range.mp hm
    rw [← Module.End.mul_apply, ← pow_succ', show t - 1 - m + 1 = t + 1 - 1 - m by omega]

lemma projA_PA_eq {n : ℕ} (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (Φ_A Φ_F U_AF V_AF : ℤ[X]) (c_AF : ℕ) (hcAF_pos : 0 < c_AF)
    (hΦA_m : Φ_A.Monic) (hΦF_m : Φ_F.Monic) (hprod : Φ_A * Φ_F = M_mat.charpoly)
    (hbezAF : Φ_A * U_AF + Φ_F * V_AF = Polynomial.C (c_AF : ℤ))
    (hA_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_A = 0 → μ = 0 ∨ μ ^ universalPeriod n = 1)
    (hF_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_F = 0 → μ ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ ^ m ≠ 1) :
    let intPM := fun f : ℤ[X] => ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k • (M_mat ^ k)
    let P_A : Matrix (Fin n) (Fin n) ℤ := intPM Φ_F * intPM V_AF
    Polynomial.aeval M_mat Φ_A * P_A = 0 ∧
    ∀ w : QVec n, (c_AF : ℚ) • projA M_mat w = (P_A.map (Int.castRingHom ℚ)) *ᵥ w := by
  classical
  intro intPM P_A
  obtain ⟨hkerA, hkerF⟩ := ker_phi_eq_subspaceA_F M_mat hcAF_pos hΦA_m hΦF_m hprod hbezAF hA_roots hF_roots
  have hint_eq : ∀ (f : ℤ[X]) (w : QVec n),
      ((intPM f).map (Int.castRingHom ℚ)) *ᵥ w =
        Polynomial.aeval (T_Q M_mat) (f.map (algebraMap ℤ ℚ)) w := by
    intro f w
    have hpow_Q : ∀ (k : ℕ) (a : Fin n),
        ((M_mat ^ k).map (Int.castRingHom ℚ) *ᵥ w) a = (T_Q M_mat ^ k) w a := by
      intro k
      induction k with
      | zero => intro a; simp [Matrix.mulVec_one]
      | succ k ihk =>
        intro a
        rw [pow_succ', pow_succ', Module.End.mul_apply, Matrix.map_mul, ← Matrix.mulVec_mulVec]
        change ∑ b, (M_mat a b : ℚ) * ((M_mat ^ k).map (Int.castRingHom ℚ) *ᵥ w) b =
          ∑ b, (M_mat a b : ℚ) * ((T_Q M_mat ^ k) w b)
        exact Finset.sum_congr rfl fun b _ => by rw [ihk b]
    ext i
    have hdeg : (f.map (algebraMap ℤ ℚ)).natDegree ≤ f.natDegree := Polynomial.natDegree_map_le
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hdeg)]
    simp only [intPM, Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast]
    have h_entry : ∀ j : Fin n,
        ((∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k • (M_mat ^ k)) i j : ℚ) * w j =
        ∑ k ∈ Finset.range (f.natDegree + 1), (f.coeff k : ℚ) * ((M_mat ^ k) i j : ℚ) * w j := by
      intro j
      rw [Finset.sum_apply, Finset.sum_apply, Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      change ((f.coeff k * (M_mat ^ k) i j : ℤ) : ℚ) * w j = _
      rw [Int.cast_mul]
    simp_rw [h_entry]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (f.natDegree + 1))]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_map, eq_intCast, ← hpow_Q k i]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, eq_intCast, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hPA_eq : ∀ w : QVec n, (P_A.map (Int.castRingHom ℚ)) *ᵥ w =
      Polynomial.aeval (T_Q M_mat) (Φ_F.map (algebraMap ℤ ℚ))
        (Polynomial.aeval (T_Q M_mat) (V_AF.map (algebraMap ℤ ℚ)) w) := by
    intro w
    dsimp only [P_A]
    rw [Matrix.map_mul, ← Matrix.mulVec_mulVec, hint_eq, hint_eq]
  have hΦA_M : Polynomial.aeval M_mat Φ_A = intPM Φ_A := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eq_intCast, ← zsmul_eq_mul]
  have hchar_0 : Polynomial.aeval (T_Q M_mat) ((Φ_A * Φ_F).map (algebraMap ℤ ℚ)) = 0 := by
    rw [hprod]
    have hch := Matrix.aeval_self_charpoly (M_mat.map (Int.castRingHom ℚ))
    have hmap : M_mat.charpoly.map (algebraMap ℤ ℚ) = (M_mat.map (Int.castRingHom ℚ)).charpoly := by
      rw [Matrix.charpoly, Matrix.charpoly, ← Polynomial.coe_mapRingHom, RingHom.map_det,
        Matrix.charmatrix_map]; rfl
    rw [hmap]
    have hpow_lin : ∀ k : ℕ, T_Q M_mat ^ k = Matrix.toLin' (M_mat.map (Int.castRingHom ℚ) ^ k) := by
      intro k
      induction k with
      | zero => rw [pow_zero, pow_zero, Matrix.toLin'_one]; rfl
      | succ k ihk => rw [pow_succ', pow_succ', Matrix.toLin'_mul, ← Module.End.mul_eq_comp, ihk]; rfl
    have hlin : Polynomial.aeval (T_Q M_mat) ((M_mat.map (Int.castRingHom ℚ)).charpoly) =
        Matrix.toLin' (Polynomial.aeval (M_mat.map (Int.castRingHom ℚ))
          ((M_mat.map (Int.castRingHom ℚ)).charpoly)) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def,
        Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _),
        Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_self _), map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul, smul_mul_assoc, one_mul, map_smul, hpow_lin k]
    rw [hlin, hch, map_zero]
  refine ⟨?_, fun w => ?_⟩
  · ext i j
    apply Int.cast_injective (α := ℚ)
    let e_j : QVec n := fun c => if c = j then 1 else 0
    have h1 : (((Polynomial.aeval M_mat Φ_A * P_A).map (Int.castRingHom ℚ)) *ᵥ e_j) i =
        ((Polynomial.aeval M_mat Φ_A * P_A) i j : ℚ) := by
      simp [Matrix.mulVec, dotProduct, e_j]
    rw [← h1, hΦA_M, Matrix.map_mul, ← Matrix.mulVec_mulVec, hPA_eq, hint_eq]
    have hcomm : Polynomial.aeval (T_Q M_mat) (Φ_A.map (algebraMap ℤ ℚ))
        (Polynomial.aeval (T_Q M_mat) (Φ_F.map (algebraMap ℤ ℚ))
          (Polynomial.aeval (T_Q M_mat) (V_AF.map (algebraMap ℤ ℚ)) e_j)) = 0 := by
      rw [← Module.End.mul_apply, ← map_mul, ← Polynomial.map_mul, hchar_0, LinearMap.zero_apply]
    rw [hcomm]; simp
  · have hbezQ := congrArg (Polynomial.aeval (T_Q M_mat) ∘ Polynomial.map (algebraMap ℤ ℚ)) hbezAF
    simp only [Function.comp_apply, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_natCast,
      map_add, map_mul, map_natCast] at hbezQ
    have hA_w := congrArg (fun f => f (projA M_mat w)) hbezQ
    simp only [LinearMap.add_apply, Module.End.mul_apply] at hA_w
    have hΦA_0 : Polynomial.aeval (T_Q M_mat) (Φ_A.map (algebraMap ℤ ℚ)) (projA M_mat w) = 0 := by
      have hm := projA_mem M_mat w
      rwa [← hkerA, LinearMap.mem_ker] at hm
    have hcommA : Commute (Polynomial.aeval (T_Q M_mat) (Φ_A.map (algebraMap ℤ ℚ)))
        (Polynomial.aeval (T_Q M_mat) (U_AF.map (algebraMap ℤ ℚ))) := by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
    rw [← Module.End.mul_apply, hcommA.eq, Module.End.mul_apply, hΦA_0, map_zero, zero_add] at hA_w
    have hΦF_0 : Polynomial.aeval (T_Q M_mat) (Φ_F.map (algebraMap ℤ ℚ)) (projF M_mat w) = 0 := by
      have hm := projF_mem M_mat w
      rwa [← hkerF, LinearMap.mem_ker] at hm
    have hw_split : w = projA M_mat w + projF M_mat w := by
      rw [← LinearMap.add_apply, projA_add_projF M_mat, Module.End.one_apply]
    have hcommF : Commute (Polynomial.aeval (T_Q M_mat) (Φ_F.map (algebraMap ℤ ℚ)))
        (Polynomial.aeval (T_Q M_mat) (V_AF.map (algebraMap ℤ ℚ))) := by
      rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]
    have hPA_A : (P_A.map (Int.castRingHom ℚ)) *ᵥ w =
        (P_A.map (Int.castRingHom ℚ)) *ᵥ projA M_mat w := by
      rw [hPA_eq w, hPA_eq (projA M_mat w)]
      conv_lhs =>
        rw [hw_split, map_add, map_add]
        arg 2
        rw [← Module.End.mul_apply, hcommF.eq, Module.End.mul_apply, hΦF_0, map_zero]
      rw [add_zero]
    rw [hPA_A, hPA_eq (projA M_mat w), hA_w]
    rw [Nat.cast_smul_eq_nsmul]
    induction c_AF with
    | zero => simp
    | succ c ih => simp [add_nsmul, add_mul, ih]

lemma cert_width_CW_M_bounds {L : ℕ} (hL : 1 ≤ L) :
    let C_W := cycFactorWidthPoly.eval L
    let M_W := matrixWidthPoly.eval L
    let B_inv := basisInvWidthPoly.eval L
    2 * L ^ 5 + 10000 ≤ C_W ∧
    L * (L + M_W) + L + 2 ≤ C_W ∧
    bezoutAFWidthPoly.eval L + C_W + 2 * L * (L + M_W) + 3 * L + 2 ≤ B_inv := by
  intro C_W M_W B_inv
  let B_kb := kerSubspaceWidthPoly.eval L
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
  have hCW_def : C_W = L * (((L + M_W + 1) ^ 2 + (L + M_W) * (L + M_W + 2)) + 2) + L := by
    dsimp only [C_W]; unfold cycFactorWidthPoly charpolyWidthPoly
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  have hCW_ge1 : 2 * L ^ 5 + 10000 ≤ C_W := by
    rw [hCW_def]
    have hL2 : L ≤ L ^ 2 := by nlinarith
    have h_sq1 : (L ^ 2 + 400) ^ 2 ≤ (L + M_W) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h_sq2 : L * (L ^ 2 + 400) ^ 2 ≤ L * (L + M_W) ^ 2 := Nat.mul_le_mul_left L h_sq1
    nlinarith
  have hCW_ge2 : L * (L + M_W) + L + 2 ≤ C_W := by
    rw [hCW_def]
    have h1 : L + M_W ≤ (L + M_W) ^ 2 := by nlinarith
    have h2 : L * (L + M_W) ≤ L * (L + M_W) ^ 2 := Nat.mul_le_mul_left L h1
    nlinarith
  refine ⟨hCW_ge1, hCW_ge2, ?_⟩
  set S := L * (2 * L + 1) + L + (L + 1) * (C_W + L * (L + M_W) + L + 2)
  have hBkb_eq : B_kb = (S + 1) * S + S * S + 1 := by
    dsimp only [B_kb]; unfold kerSubspaceWidthPoly kerBasisWidthPoly
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    rfl
  have hBinv_eq : B_inv = L * (L + B_kb) + 1 := by
    dsimp only [B_inv]; unfold basisInvWidthPoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rfl
  have hbez_eq : bezoutAFWidthPoly.eval L =
      (2 * (L + C_W) + 1) ^ 2 + 2 * (L + C_W) * (L + C_W + 1) := by
    unfold bezoutAFWidthPoly sylvesterPoly
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    rfl
  have hL_CW : L ≤ L * C_W := Nat.le_mul_of_pos_right L (by omega)
  have hS_ge : 2 * (L + C_W) ≤ S := by
    dsimp only [S]
    have h1 : 2 * C_W ≤ (L + 1) * C_W := Nat.mul_le_mul_right C_W (by omega)
    have h2 : (L + 1) * C_W ≤ (L + 1) * (C_W + L * (L + M_W) + L + 2) :=
      Nat.mul_le_mul_left (L + 1) (by omega)
    have hL_le_2L1 : 2 * L ≤ L * (2 * L + 1) := by nlinarith
    omega
  have hBkb_ge : 2 * (2 * (L + C_W)) ^ 2 ≤ B_kb := by
    rw [hBkb_eq]
    have hS2 : (2 * (L + C_W)) ^ 2 ≤ S * S := by
      have := Nat.pow_le_pow_left hS_ge 2; simpa [sq] using this
    nlinarith
  have h10000 : 10000 ≤ L + C_W := by omega
  have hsq_gap : 6 * (L + C_W) ^ 2 + 12 * (L + C_W) + 5 ≤ 8 * (L + C_W) ^ 2 := by
    have h2 : 10000 * (L + C_W) ≤ (L + C_W) ^ 2 := by nlinarith
    nlinarith
  have hBkb_le : B_kb ≤ B_inv := by
    rw [hBinv_eq]; have : B_kb ≤ L * B_kb := Nat.le_mul_of_pos_left B_kb hL; nlinarith
  rw [hbez_eq]
  have h8 : 8 * (L + C_W) ^ 2 = 2 * (2 * (L + C_W)) ^ 2 := by ring
  nlinarith

end Prop68Completeness4b
end SLC.Unconditional.VerifiersB
end
