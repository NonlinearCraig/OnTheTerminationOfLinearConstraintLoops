import SLC.Unconditional.VerifiersPSPACEFinal4b

/-! # Unconditional Proposition 68 Certificate Completeness (`VerifiersPSPACEFinal4c`) -/

noncomputable section

namespace SLC.Unconditional.VerifiersB

open Matrix Polynomial Finset Filter Topology Arith
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Labels SLC.Bit SLC.Isolation SLC.Unconditional.MatveevBounds
open SLC.Concise.GuardOrbit SLC.Concise.Differences SLC.Concise.PeriodicComplete SLC.Concise.BranchingComplete
open SLC.PeriodShift SLC.PeriodShift.Matrices SLC.PeriodHeight

section Prop68Completeness4c

set_option maxHeartbeats 800000 in
lemma cert_small_x_init {n r : ℕ} (_hn_pos : 0 < n) (P : Rows n r) (M_mat : Matrix (Fin n) (Fin n) ℤ)
    (Φ_A Φ_F U_AF V_AF : ℤ[X]) (c_AF : ℕ) (hcAF_pos : 0 < c_AF)
    (hΦA_m : Φ_A.Monic) (hΦF_m : Φ_F.Monic)
    (hΦA_deg : Φ_A.natDegree ≤ n) (hΦF_deg : Φ_F.natDegree ≤ n)
    (hprod : Φ_A * Φ_F = M_mat.charpoly)
    (hbezAF : Φ_A * U_AF + Φ_F * V_AF = Polynomial.C (c_AF : ℤ))
    (hA_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_A = 0 → μ = 0 ∨ μ ^ universalPeriod n = 1)
    (hF_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_F = 0 → μ ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ ^ m ≠ 1)
    (hΦF_coeff : ∀ k, (Φ_F.coeff k).natAbs ≤
      2 ^ cycFactorWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hcAF_bd : c_AF ≤ 2 ^ bezoutAFWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hVAF_deg : V_AF.natDegree ≤ n)
    (hVAF_coeff : ∀ k, (V_AF.coeff k).natAbs ≤
      2 ^ bezoutAFWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (hM_bd : ∀ i j, (M_mat i j).natAbs ≤
      2 ^ matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (d_A d_V k_F : ℕ) (C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (c_C : ℕ)
    (hd_sum : d_A + d_V + k_F = n) (hcC_pos : 0 < c_C)
    (hC_mul : C_bas * C_inv = (c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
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
    (σ_isE : Fin r → Bool)
    (hZ_ann : ∀ j : Fin r, σ_isE j = false →
      ∀ v ∈ Submodule.span ℚ (Set.range fun k : Fin d_V => fun i =>
        (if hk : d_A + k.val < n then (C_bas i ⟨d_A + k.val, hk⟩ : ℚ) else 0)),
        (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ v = 0)
    {s : ℕ} (hs : 0 < s) (hs_len : (Decision.encodeNat s).length ≤
      periodBitsPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    (d_per : ℕ → Vec n) (_hd_per : ∀ t, d_per (t + s) = d_per t)
    (hd_bd : ∀ t i, (d_per t i).natAbs ≤
      2 ^ offsetWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length)
    {u : ℕ → QVec n} (hu_mem : ∀ t, u t ∈ subspaceF M_mat)
    (hu_orb : Orbit (T_Q M_mat) (fun t => projF M_mat (fun i => (d_per t i : ℚ))) u)
    (hu_per : ∀ t, u (t + s) = u t)
    (x_orig : Vec n)
    (hx_orig_mem : projF M_mat (castOrbit M_mat d_per x_orig 0) - u 0 ∈
      Submodule.span ℚ (Set.range fun k : Fin d_V => fun i =>
        (if hk : d_A + k.val < n then (C_bas i ⟨d_A + k.val, hk⟩ : ℚ) else 0)))
    (hx_orig_res : ∀ j : Fin r, σ_isE j = false →
      ∀ b_phase : Fin (s * universalPeriod n),
        0 ≤ last n (phase n b_phase (residual (castOrbit M_mat d_per x_orig)
          (dotLin (fun i => (certGuardRow P M_mat j i : ℚ))) (guardThresholds P d_per j)))) :
    ∃ x_init : Vec n,
      (∀ i, (x_init i).natAbs ≤ 2 ^ xInitWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) ∧
      projF M_mat (castOrbit M_mat d_per x_init 0) - u 0 ∈
        Submodule.span ℚ (Set.range fun k : Fin d_V => fun i =>
          (if hk : d_A + k.val < n then (C_bas i ⟨d_A + k.val, hk⟩ : ℚ) else 0)) ∧
      ∀ j : Fin r, σ_isE j = false →
        ∀ b_phase : Fin (s * universalPeriod n),
          0 ≤ last n (phase n b_phase (residual (castOrbit M_mat d_per x_init)
            (dotLin (fun i => (certGuardRow P M_mat j i : ℚ))) (guardThresholds P d_per j))) := by
  classical
  let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
  have hconv := Decision.encodePackedRows_converse_bounds P
  have hn_L : n ≤ L := hconv.1
  have hL_pos : 1 ≤ L := encodePackedRows_length_pos P
  have hP_ht : IntegerHull.Box.Height P (2 ^ L) := hconv.2.2.2.1
  let V_sub : Submodule ℚ (QVec n) :=
    Submodule.span ℚ (Set.range fun k : Fin d_V => fun i =>
      (if hk : d_A + k.val < n then (C_bas i ⟨d_A + k.val, hk⟩ : ℚ) else 0))
  let e_k : Fin k_F → QVec n := fun l i => (C_bas i ⟨d_A + d_V + l.val, by omega⟩ : ℚ)
  obtain ⟨B, hB_eq, hB_repr, hMat⟩ := cert_quot_basis_and_matveev P M_mat Φ_A Φ_F U_AF V_AF c_AF
    hcAF_pos hΦA_m hΦF_m hprod hbezAF hA_roots hF_roots d_A d_V k_F C_bas C_inv c_C hd_sum hcC_pos
    hC_mul hM_bd hCbas_bd hcC_bd hCinv_bd hbas_A hbas_F hVinv hs hs_len d_per hd_bd hu_orb hu_per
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
    rw [← heq, hv]; ext i; simp
  have hek_F : ∀ l : Fin k_F, e_k l ∈ subspaceF M_mat := fun l => by
    rw [← hkerF, LinearMap.mem_ker]
    have hv := hbas_F ⟨d_A + d_V + l.val, by omega⟩ (by dsimp; omega)
    have heq := intPolyEvalMatVec_eq M_mat Φ_F (fun i => C_bas i ⟨d_A + d_V + l.val, by omega⟩)
    rw [← heq, hv]; ext i; simp
  let intPM := fun f : ℤ[X] => ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k • (M_mat ^ k)
  let P_A : Matrix (Fin n) (Fin n) ℤ := intPM Φ_F * intPM V_AF
  obtain ⟨hPA_ann, hPA_proj⟩ := projA_PA_eq M_mat Φ_A Φ_F U_AF V_AF c_AF hcAF_pos hΦA_m hΦF_m
    hprod hbezAF hA_roots hF_roots
  set M_W := matrixWidthPoly.eval L
  set C_W := cycFactorWidthPoly.eval L
  set B_kb := kerSubspaceWidthPoly.eval L
  set B_inv := basisInvWidthPoly.eval L
  set O_W := offsetWidthPoly.eval L
  set l_s := periodBitsPoly.eval L
  set G_W := guardMatWidthPoly.eval L
  set matW := (matveevQuotWidthPoly (Classical.choose MatveevBounds.matveevWidth_polyBounded)).eval L
  obtain ⟨hCW1, hCW2, hBinv_gap⟩ := cert_width_CW_M_bounds hL_pos
  have hBinv_gap' : bezoutAFWidthPoly.eval L + C_W + 2 * L * (L + M_W) + 3 * L + 2 ≤ B_inv := hBinv_gap
  have hpow_M : ∀ (k : ℕ) (a b : Fin n), ((M_mat ^ k) a b).natAbs ≤ 2 ^ (k * (L + M_W)) := by
    intro k; induction k with
    | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
    | succ k ih =>
      intro a b; rw [pow_succ, Matrix.mul_apply]
      refine (Int.natAbs_sum_le _ _).trans ?_
      calc ∑ c : Fin n, ((M_mat ^ k) a c * M_mat c b).natAbs
          ≤ ∑ _c : Fin n, 2 ^ (k * (L + M_W)) * 2 ^ M_W := by
            refine Finset.sum_le_sum fun c _ => ?_
            rw [Int.natAbs_mul]; exact Nat.mul_le_mul (ih a c) (hM_bd c b)
        _ = n * (2 ^ (k * (L + M_W)) * 2 ^ M_W) := by simp
        _ ≤ 2 ^ L * (2 ^ (k * (L + M_W)) * 2 ^ M_W) :=
            Nat.mul_le_mul_right _ (hn_L.trans Nat.lt_two_pow_self.le)
        _ = 2 ^ ((k + 1) * (L + M_W)) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hintPM_bd : ∀ {f : ℤ[X]} {B_f : ℕ}, f.natDegree ≤ n → (∀ k, (f.coeff k).natAbs ≤ 2 ^ B_f) →
      ∀ i j, (intPM f i j).natAbs ≤ 2 ^ (B_f + L * (L + M_W) + L + 1) := by
    intro f B_f hf_d hf_c i j
    have h_ent : intPM f i j = ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * (M_mat ^ k) i j := by
      dsimp only [intPM]; rw [Finset.sum_apply, Finset.sum_apply]; rfl
    rw [h_ent]; refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (f.natDegree + 1), (f.coeff k * (M_mat ^ k) i j).natAbs
        ≤ ∑ _k ∈ Finset.range (f.natDegree + 1), 2 ^ B_f * 2 ^ (L * (L + M_W)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk_le : k ≤ L := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (hf_d.trans hn_L)
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hf_c k) ((hpow_M k i j).trans (Nat.pow_le_pow_right (by decide)
            (Nat.mul_le_mul_right _ hk_le)))
      _ = (f.natDegree + 1) * (2 ^ B_f * 2 ^ (L * (L + M_W))) := by simp
      _ ≤ 2 ^ (L + 1) * (2 ^ B_f * 2 ^ (L * (L + M_W))) :=
          Nat.mul_le_mul_right _ ((Nat.add_le_add_right (hf_d.trans hn_L) 1).trans Nat.lt_two_pow_self.le)
      _ = 2 ^ (B_f + L * (L + M_W) + L + 1) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hPA_bd : ∀ i j, (P_A i j).natAbs ≤ 2 ^ B_inv := by
    intro i j; dsimp only [P_A]; rw [Matrix.mul_apply]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ c : Fin n, (intPM Φ_F i c * intPM V_AF c j).natAbs
        ≤ ∑ _c : Fin n, 2 ^ (C_W + L * (L + M_W) + L + 1) *
            2 ^ (bezoutAFWidthPoly.eval L + L * (L + M_W) + L + 1) := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hintPM_bd hΦF_deg hΦF_coeff i c) (hintPM_bd hVAF_deg hVAF_coeff c j)
      _ = n * (2 ^ (C_W + L * (L + M_W) + L + 1) *
            2 ^ (bezoutAFWidthPoly.eval L + L * (L + M_W) + L + 1)) := by simp
      _ ≤ 2 ^ L * (2 ^ (C_W + L * (L + M_W) + L + 1) *
            2 ^ (bezoutAFWidthPoly.eval L + L * (L + M_W) + L + 1)) :=
          Nat.mul_le_mul_right _ (hn_L.trans Nat.lt_two_pow_self.le)
      _ ≤ 2 ^ B_inv := by
          rw [← pow_add, ← pow_add]
          refine Nat.pow_le_pow_right (by decide) ?_
          calc L + (C_W + L * (L + M_W) + L + 1 + (bezoutAFWidthPoly.eval L + L * (L + M_W) + L + 1))
              = bezoutAFWidthPoly.eval L + C_W + 2 * L * (L + M_W) + 3 * L + 2 := by ring
            _ ≤ B_inv := hBinv_gap'
  have hA_norm1 : ∀ μ : ℂ, Polynomial.aeval μ Φ_A = 0 → ‖μ‖ ≤ 1 := by
    intro μ hμ
    rcases hA_roots μ hμ with rfl | hpow
    · simp
    · have h1 := congrArg norm hpow
      rw [norm_pow, norm_one] at h1
      by_contra hgt; push Not at hgt
      have : 1 < ‖μ‖ ^ universalPeriod n := one_lt_pow₀ hgt (universalPeriod_pos n).ne'
      linarith
  let T_exp := l_s + (2 * L ^ 2 + 1) ^ 2 + 4
  let powW := powOnAPoly.eval (L + M_W + C_W + T_exp + B_inv)
  have hMpow_PA_bd : ∀ t i j, ((M_mat ^ t * P_A) i j).natAbs ≤ 2 ^ powW * (t + 1) ^ n := by
    intro t i j
    have hraw := pow_on_A_matrix_bound hΦA_m hΦA_deg hA_norm1 hM_bd hPA_bd hPA_ann t i j
    refine hraw.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_))
    refine poly_nat_mono powOnAPoly ?_
    have : n ≤ T_exp := by dsimp only [T_exp]; nlinarith
    omega
  have hG_bd : ∀ j i, (certGuardRow P M_mat j i).natAbs ≤ 2 ^ G_W := by
    intro j i
    dsimp only [certGuardRow]
    have h0 : (P.A j i + ∑ k : Fin n, P.B j k * M_mat k i).natAbs ≤ 2 ^ L + n * (2 ^ L * 2 ^ M_W) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ((hP_ht j).2.1 i) ((Int.natAbs_sum_le _ _).trans ?_))
      calc ∑ k : Fin n, (P.B j k * M_mat k i).natAbs
          ≤ ∑ _k : Fin n, 2 ^ L * 2 ^ M_W := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Int.natAbs_mul]; exact Nat.mul_le_mul ((hP_ht j).2.2 k) (hM_bd k i)
        _ = n * (2 ^ L * 2 ^ M_W) := by simp
    have h1 : 2 ^ L + n * (2 ^ L * 2 ^ M_W) ≤ (n + 1) * 2 ^ (L + M_W) := by
      rw [pow_add]
      have : 2 ^ L ≤ 2 ^ L * 2 ^ M_W := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      nlinarith
    have h2 : n + 1 ≤ 2 ^ (L + 1) :=
      (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hG_eq : G_W = L + L * (L + M_W) + 2 := by
      dsimp only [G_W]; unfold guardMatWidthPoly
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      rfl
    calc (P.A j i + ∑ k : Fin n, P.B j k * M_mat k i).natAbs
        ≤ (n + 1) * 2 ^ (L + M_W) := h0.trans h1
      _ ≤ 2 ^ (L + 1) * 2 ^ (L + M_W) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (2 * L + M_W + 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ G_W := by
          rw [hG_eq]; refine Nat.pow_le_pow_right (by decide) ?_
          have : L + M_W ≤ L * (L + M_W) := Nat.le_mul_of_pos_left _ hL_pos
          omega
  have hg_bd : ∀ j t, (P.rhs j - P.lhs j (0, d_per t)).natAbs ≤ 2 ^ (2 * L + O_W + 1) := by
    intro j t
    rw [Rows.lhs_eq]
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    have h0 : (P.rhs j - ∑ k : Fin n, P.B j k * d_per t k).natAbs ≤ 2 ^ L + n * (2 ^ L * 2 ^ O_W) := by
      refine (Int.natAbs_sub_le _ _).trans (Nat.add_le_add (hP_ht j).1 ((Int.natAbs_sum_le _ _).trans ?_))
      calc ∑ k : Fin n, (P.B j k * d_per t k).natAbs
          ≤ ∑ _k : Fin n, 2 ^ L * 2 ^ O_W := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [Int.natAbs_mul]; exact Nat.mul_le_mul ((hP_ht j).2.2 k) (hd_bd t k)
        _ = n * (2 ^ L * 2 ^ O_W) := by simp
    have h1 : 2 ^ L + n * (2 ^ L * 2 ^ O_W) ≤ (n + 1) * 2 ^ (L + O_W) := by
      rw [pow_add]
      have : 2 ^ L ≤ 2 ^ L * 2 ^ O_W := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
      nlinarith
    have h2 : n + 1 ≤ 2 ^ (L + 1) :=
      (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n))).trans (Nat.pow_le_pow_right (by decide) (by omega))
    calc (P.rhs j - ∑ k : Fin n, P.B j k * d_per t k).natAbs
        ≤ 2 ^ (L + 1) * 2 ^ (L + O_W) := h0.trans (h1.trans (Nat.mul_le_mul_right _ h2))
      _ = 2 ^ (2 * L + O_W + 1) := by rw [← pow_add]; congr 1; omega
  have hGu_eq_and_bd : ∀ j : Fin r, σ_isE j = false → ∀ t : ℕ,
      (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ u t =
        (∑ l : Fin k_F, B.repr (R_proj M_mat V_sub (u t)) l *
          ((fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ e_k l)) ∧
      |(fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ u t| ≤ (2 ^ (2 * L + matW + G_W + B_kb) : ℚ) := by
    intro j hj t
    have h_in_V : u t - ∑ l : Fin k_F, B.repr (R_proj M_mat V_sub (u t)) l • e_k l ∈ V_sub := by
      have hR : R_proj M_mat V_sub (u t - ∑ l : Fin k_F, B.repr (R_proj M_mat V_sub (u t)) l • e_k l) = 0 := by
        rw [map_sub, map_sum]
        have hsumB : ∑ l : Fin k_F, R_proj M_mat V_sub (B.repr (R_proj M_mat V_sub (u t)) l • e_k l) =
            ∑ l : Fin k_F, B.repr (R_proj M_mat V_sub (u t)) l • B l :=
          Finset.sum_congr rfl fun l _ => by rw [map_smul, hB_eq l]
        rw [hsumB, B.sum_repr, sub_self]
      have hsup : u t - ∑ l : Fin k_F, B.repr (R_proj M_mat V_sub (u t)) l • e_k l ∈ subspaceA M_mat ⊔ V_sub := by
        rw [← LinearMap.mem_ker] at hR; dsimp only [R_proj] at hR; rwa [Submodule.ker_mkQ] at hR
      have hF : u t - ∑ l : Fin k_F, B.repr (R_proj M_mat V_sub (u t)) l • e_k l ∈ subspaceF M_mat :=
        Submodule.sub_mem _ (hu_mem t) (Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (hek_F l))
      obtain ⟨a, ha, v, hv, hav⟩ := Submodule.mem_sup.mp hsup
      have ha_F : a ∈ subspaceF M_mat := by
        have : a = (u t - ∑ l : Fin k_F, B.repr (R_proj M_mat V_sub (u t)) l • e_k l) - v := by
          rw [← hav]; abel
        rw [this]; exact Submodule.sub_mem _ hF (hVF hv)
      have ha0 : a = 0 := (Submodule.disjoint_def.mp (isCompl_A_F M_mat).disjoint) a ha ha_F
      rw [← hav, ha0, zero_add]; exact hv
    have heq : (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ u t =
        ∑ l : Fin k_F, B.repr (R_proj M_mat V_sub (u t)) l *
          ((fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ e_k l) := by
      have h0 := hZ_ann j hj _ h_in_V
      rw [dotProduct_sub, dotProduct_sum, sub_eq_zero] at h0
      rw [h0]
      refine Finset.sum_congr rfl fun l _ => by rw [dotProduct_smul, smul_eq_mul]
    refine ⟨heq, ?_⟩
    rw [heq]
    have hbd_Q : |∑ l : Fin k_F, B.repr (R_proj M_mat V_sub (u t)) l *
          ((fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ e_k l)| ≤
        (2 ^ (2 * L + matW + G_W + B_kb) : ℚ) := by
      have h1 : ∀ l : Fin k_F, |B.repr (R_proj M_mat V_sub (u t)) l| ≤ (2 ^ matW : ℚ) := fun l => by
        have hC := hMat t l
        rw [Complex.norm_ratCast] at hC
        exact_mod_cast hC
      have h2 : ∀ l : Fin k_F, |(fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ e_k l| ≤ (2 ^ (L + G_W + B_kb) : ℚ) := by
        intro l
        have hint : ((∑ i : Fin n, certGuardRow P M_mat j i * C_bas i ⟨d_A + d_V + l.val, by omega⟩ : ℤ) : ℚ) =
            (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ e_k l := by
          simp [dotProduct, e_k]
        rw [← hint]
        have hnat : (∑ i : Fin n, certGuardRow P M_mat j i * C_bas i ⟨d_A + d_V + l.val, by omega⟩).natAbs ≤
            2 ^ (L + G_W + B_kb) := by
          refine (Int.natAbs_sum_le _ _).trans ?_
          calc ∑ i : Fin n, (certGuardRow P M_mat j i * C_bas i ⟨d_A + d_V + l.val, by omega⟩).natAbs
              ≤ ∑ _i : Fin n, 2 ^ G_W * 2 ^ B_kb := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hG_bd j i) (hCbas_bd i _)
            _ = n * (2 ^ G_W * 2 ^ B_kb) := by simp
            _ ≤ 2 ^ L * (2 ^ G_W * 2 ^ B_kb) := Nat.mul_le_mul_right _ (hn_L.trans Nat.lt_two_pow_self.le)
            _ = 2 ^ (L + G_W + B_kb) := by rw [← pow_add, ← pow_add]; congr 1; omega
        have ha : |(∑ i : Fin n, certGuardRow P M_mat j i * C_bas i ⟨d_A + d_V + l.val, by omega⟩ : ℤ)| ≤
            ((2 ^ (L + G_W + B_kb) : ℕ) : ℤ) := by
          rw [Int.abs_eq_natAbs]; exact_mod_cast hnat
        exact_mod_cast ha
      calc |∑ l : Fin k_F, B.repr (R_proj M_mat V_sub (u t)) l *
              ((fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ e_k l)|
          ≤ ∑ l : Fin k_F, |B.repr (R_proj M_mat V_sub (u t)) l *
              ((fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ e_k l)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l : Fin k_F, (2 ^ matW : ℚ) * (2 ^ (L + G_W + B_kb) : ℚ) := by
            refine Finset.sum_le_sum fun l _ => ?_
            rw [abs_mul]
            exact mul_le_mul (h1 l) (h2 l) (abs_nonneg _) (by positivity)
        _ = (k_F : ℚ) * ((2 ^ matW : ℚ) * (2 ^ (L + G_W + B_kb) : ℚ)) := by simp
        _ ≤ (2 ^ L : ℚ) * ((2 ^ matW : ℚ) * (2 ^ (L + G_W + B_kb) : ℚ)) := by
            gcongr
            exact_mod_cast ((show k_F ≤ n by omega).trans hn_L).trans Nat.lt_two_pow_self.le
        _ = (2 ^ (2 * L + matW + G_W + B_kb) : ℚ) := by push_cast; ring
    exact hbd_Q
  let q := s * universalPeriod n
  have hq_pos : 0 < q := Nat.mul_pos hs (universalPeriod_pos n)
  have hq_le : q ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2) := by
    have hs_le : s ≤ 2 ^ l_s := (Decision.lt_two_pow_length_encodeNat s).le.trans
      (Nat.pow_le_pow_right (by decide) hs_len)
    calc s * universalPeriod n
        ≤ 2 ^ l_s * 2 ^ ((2 * L ^ 2 + 1) ^ 2) :=
          Nat.mul_le_mul hs_le (universalPeriod_le hn_L hL_pos)
      _ = 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2) := (pow_add _ _ _).symm
  let b_x := 4 * L * (L + M_W + B_inv + B_kb + G_W + charpolyWidthPoly.eval (L + M_W) +
    T_exp * (L + M_W + 2) + powW + matW + O_W + inputBitsPoly.eval L + 10)
  have hbx_eq : b_x = (Polynomial.C 4 * Polynomial.X * (Polynomial.X + matrixWidthPoly + basisInvWidthPoly +
      kerSubspaceWidthPoly + guardMatWidthPoly + charpolyWidthPoly.comp (Polynomial.X + matrixWidthPoly) +
      (periodBitsPoly + (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 1) ^ 2 + Polynomial.C 4) *
        (Polynomial.X + matrixWidthPoly + Polynomial.C 2) +
      powOnAPoly.comp (Polynomial.X + matrixWidthPoly + cycFactorWidthPoly +
        (periodBitsPoly + (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 1) ^ 2 + Polynomial.C 4) +
        basisInvWidthPoly) +
      matveevQuotWidthPoly (Classical.choose MatveevBounds.matveevWidth_polyBounded) +
      offsetWidthPoly + inputBitsPoly + Polynomial.C 10)).eval L := by
    dsimp only [b_x, M_W, B_inv, B_kb, G_W, T_exp, l_s, powW, C_W, matW, O_W]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X]
  -- Linear form for `c_AF * residual(x, G j, g j)(t)` for any `x` with `projF x - u 0 ∈ V_sub`
  let row_t (j : Fin r) (t : ℕ) (i : Fin n) : ℤ :=
    ∑ a : Fin n, certGuardRow P M_mat j a * (M_mat ^ t * P_A) a i
  let const_t (j : Fin r) (t : ℕ) : ℚ :=
    ((∑ m ∈ Finset.range t, ∑ a : Fin n, certGuardRow P M_mat j a *
      ∑ b : Fin n, (M_mat ^ (t - 1 - m) * P_A) a b * d_per m b : ℤ) : ℚ) +
    (c_AF : ℚ) * ((fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ u t -
      ((P.rhs j - P.lhs j (0, d_per t) : ℤ) : ℚ))
  have hres_decomp : ∀ (j : Fin r), σ_isE j = false → ∀ (x : Vec n),
      (projF M_mat (castOrbit M_mat d_per x 0) - u 0 ∈ V_sub) →
      ∀ t : ℕ, (c_AF : ℚ) * residual (castOrbit M_mat d_per x)
          (dotLin (fun i => (certGuardRow P M_mat j i : ℚ))) (guardThresholds P d_per j) t =
        ((∑ i : Fin n, row_t j t i * x i : ℤ) : ℚ) + const_t j t := by
    intro j hj x hxV t
    have hsplit := castOrbit_split M_mat d_per x t
    have horb_F : projF M_mat (castOrbit M_mat d_per x t) - u t = (T_Q M_mat ^ t) (projF M_mat (castOrbit M_mat d_per x 0) - u 0) := by
      clear hsplit
      induction t with
      | zero => simp
      | succ t ih =>
        have horb := castOrbit_is_orbit M_mat d_per x
        rw [horb t, map_add, hu_orb t, pow_succ', Module.End.mul_apply, ← ih]
        have hcomm : projF M_mat (T_Q M_mat (castOrbit M_mat d_per x t)) = T_Q M_mat (projF M_mat (castOrbit M_mat d_per x t)) := by
          have := congrArg (fun f => f (castOrbit M_mat d_per x t)) (projF_comm M_mat)
          exact this
        rw [hcomm, map_sub]; abel
    have hF_V : projF M_mat (castOrbit M_mat d_per x t) - u t ∈ V_sub := by
      rw [horb_F]
      have hpow_mem : ∀ (k0 : ℕ) {v : QVec n}, v ∈ V_sub → (T_Q M_mat ^ k0) v ∈ V_sub := by
        intro k0 v hv
        induction k0 with
        | zero => exact hv
        | succ k0 ihk => rw [pow_succ', Module.End.mul_apply]; exact hVinv _ ihk
      exact hpow_mem t hxV
    have hF_dot : (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ projF M_mat (castOrbit M_mat d_per x t) =
        (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ u t := by
      have h0 := hZ_ann j hj _ hF_V
      rwa [dotProduct_sub, sub_eq_zero] at h0
    have hz_split : castOrbit M_mat d_per x t =
        projA M_mat (castOrbit M_mat d_per x t) + projF M_mat (castOrbit M_mat d_per x t) := by
      rw [← LinearMap.add_apply, projA_add_projF M_mat, Module.End.one_apply]
    have hA_dot : (c_AF : ℚ) * ((fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ projA M_mat (castOrbit M_mat d_per x t)) =
        ((∑ i : Fin n, row_t j t i * x i : ℤ) : ℚ) +
        ((∑ m ∈ Finset.range t, ∑ a : Fin n, certGuardRow P M_mat j a *
          ∑ b : Fin n, (M_mat ^ (t - 1 - m) * P_A) a b * d_per m b : ℤ) : ℚ) := by
      have hcomm_M : ∀ (f : ℤ[X]), M_mat * intPM f = intPM f * M_mat := fun f => by
        dsimp only [intPM]
        rw [Matrix.mul_sum, Matrix.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_smul, Matrix.smul_mul, ← pow_succ', ← pow_succ]
      have hcomm_PA : ∀ k : ℕ, M_mat ^ k * P_A = P_A * M_mat ^ k := fun k => by
        have h1 : M_mat * P_A = P_A * M_mat := by
          dsimp only [P_A]
          rw [← Matrix.mul_assoc, hcomm_M Φ_F, Matrix.mul_assoc, hcomm_M V_AF, ← Matrix.mul_assoc]
        induction k with
        | zero => simp
        | succ k ih => rw [pow_succ, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
      have hpow_Q : ∀ (k : ℕ) (v : QVec n),
          (T_Q M_mat ^ k) v = ((M_mat ^ k).map (Int.castRingHom ℚ)) *ᵥ v := by
        intro k; induction k with
        | zero => intro v; simp
        | succ k ihk =>
          intro v; rw [pow_succ', Module.End.mul_apply, ihk]
          have hstep : T_Q M_mat (((M_mat ^ k).map (Int.castRingHom ℚ)) *ᵥ v) =
              ((M_mat ^ (k + 1)).map (Int.castRingHom ℚ)) *ᵥ v := by
            rw [pow_succ', Matrix.map_mul, ← Matrix.mulVec_mulVec]; rfl
          exact hstep
      have h_mul_PA : ∀ (k : ℕ) (w : QVec n),
          (P_A.map (Int.castRingHom ℚ)) *ᵥ ((T_Q M_mat ^ k) w) =
          ((M_mat ^ k * P_A).map (Int.castRingHom ℚ)) *ᵥ w := fun k w => by
        rw [hpow_Q k w, Matrix.mulVec_mulVec, ← Matrix.map_mul, ← hcomm_PA k]
      have hprojA_sum : (c_AF : ℚ) • projA M_mat (castOrbit M_mat d_per x t) =
          ((M_mat ^ t * P_A).map (Int.castRingHom ℚ)) *ᵥ (fun i => (x i : ℚ)) +
          ∑ m ∈ Finset.range t, ((M_mat ^ (t - 1 - m) * P_A).map (Int.castRingHom ℚ)) *ᵥ
            (fun i => (d_per m i : ℚ)) := by
        rw [hPA_proj, hsplit, Matrix.mulVec_add, h_mul_PA t]
        congr 1
        have h_sum_mv : (P_A.map (Int.castRingHom ℚ)) *ᵥ
              (∑ m ∈ Finset.range t, (T_Q M_mat ^ (t - 1 - m)) (fun i => (d_per m i : ℚ))) =
            ∑ m ∈ Finset.range t, (P_A.map (Int.castRingHom ℚ)) *ᵥ
              ((T_Q M_mat ^ (t - 1 - m)) (fun i => (d_per m i : ℚ))) := by
          ext i; simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
          exact Finset.sum_comm
        rw [h_sum_mv]
        exact Finset.sum_congr rfl fun m _ => h_mul_PA (t - 1 - m) _
      have hdot_eq := congrArg (fun v => (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ v) hprojA_sum
      rw [dotProduct_smul, smul_eq_mul] at hdot_eq
      rw [hdot_eq, dotProduct_add, dotProduct_sum]
      congr 1
      · simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, eq_intCast, Finset.mul_sum,
          row_t, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => by ring
      · rw [Int.cast_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, eq_intCast, Finset.mul_sum,
          Int.cast_sum, Int.cast_mul]
    dsimp only [SLC.Concise.Differences.residual, dotLin, LinearMap.coe_mk, AddHom.coe_mk, guardThresholds]
    rw [hz_split, dotProduct_add, hF_dot]
    calc (c_AF : ℚ) * ((fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ projA M_mat (castOrbit M_mat d_per x t) +
            (fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ u t -
            ((P.rhs j - P.lhs j (0, d_per t) : ℤ) : ℚ))
        = (c_AF : ℚ) * ((fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ projA M_mat (castOrbit M_mat d_per x t)) +
            (c_AF : ℚ) * ((fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ u t -
              ((P.rhs j - P.lhs j (0, d_per t) : ℤ) : ℚ)) := by ring
      _ = ((∑ i : Fin n, row_t j t i * x i : ℤ) : ℚ) + const_t j t := by
          rw [hA_dot]; dsimp only [const_t]; ring
  -- Difference combinations for `k ≤ n`, `b_phase : Fin q`
  let row_diff (j : Fin r) (b_phase : Fin q) (k : ℕ) (i : Fin n) : ℤ :=
    ∑ m ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - m) * (k.choose m : ℤ) *
      row_t j (b_phase.val + q * (n + 1 + m)) i
  let const_diff (j : Fin r) (b_phase : Fin q) (k : ℕ) : ℚ :=
    ∑ m ∈ Finset.range (k + 1), ((-1 : ℚ) ^ (k - m) * (k.choose m : ℚ)) *
      const_t j (b_phase.val + q * (n + 1 + m))
  have hdiff_eq : ∀ (j : Fin r), σ_isE j = false → ∀ (x : Vec n),
      (projF M_mat (castOrbit M_mat d_per x 0) - u 0 ∈ V_sub) →
      ∀ (b_phase : Fin q) (k : ℕ),
        (c_AF : ℚ) * (delta^[k] (phase n b_phase (residual (castOrbit M_mat d_per x)
          (dotLin (fun i => (certGuardRow P M_mat j i : ℚ))) (guardThresholds P d_per j)))) 0 =
        ((∑ i : Fin n, row_diff j b_phase k i * x i : ℤ) : ℚ) + const_diff j b_phase k := by
    intro j hj x hxV b_phase k
    rw [delta_pow_eq k]
    simp only [phase, zero_add]
    rw [Finset.mul_sum]
    have hsum_eq : ∑ m ∈ Finset.range (k + 1),
          (c_AF : ℚ) * (((-1 : ℚ) ^ (k - m) * (k.choose m : ℚ)) *
            residual (castOrbit M_mat d_per x) (dotLin (fun i => (certGuardRow P M_mat j i : ℚ)))
              (guardThresholds P d_per j) (b_phase.val + q * (n + 1 + m))) =
        ∑ m ∈ Finset.range (k + 1), ((-1 : ℚ) ^ (k - m) * (k.choose m : ℚ)) *
          (((∑ i : Fin n, row_t j (b_phase.val + q * (n + 1 + m)) i * x i : ℤ) : ℚ) +
            const_t j (b_phase.val + q * (n + 1 + m))) := by
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [← hres_decomp j hj x hxV (b_phase.val + q * (n + 1 + m))]
      change (c_AF : ℚ) * (((-1 : ℚ) ^ (k - m) * (k.choose m : ℚ)) * _) =
        ((-1 : ℚ) ^ (k - m) * (k.choose m : ℚ)) * ((c_AF : ℚ) * _)
      ring
    rw [hsum_eq]
    simp_rw [mul_add, Finset.sum_add_distrib]
    refine congrArg₂ (· + ·) ?_ (by simp only [const_diff, mul_add])
    dsimp only [row_diff]
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Int.cast_natCast, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    ring_nf
  -- Bounds on `row_diff` and `const_diff` for `k ≤ n`
  have ht_bound : ∀ (b_phase : Fin q) (m : ℕ), m ≤ n →
      b_phase.val + q * (n + 1 + m) + 1 ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2) := by
    intro b_phase m hm
    have h2n3 : 2 * n + 3 ≤ 2 ^ (L + 2) := by
      have hL2 : 2 * L + 3 ≤ 2 ^ (L + 2) := by
        clear * -
        induction L with
        | zero => decide
        | succ L ih =>
          rw [show L + 1 + 2 = (L + 2) + 1 by omega, pow_succ]
          omega
      omega
    have hqm : q * (n + 1 + m) ≤ q * (2 * n + 1) := Nat.mul_le_mul_left q (by omega)
    calc b_phase.val + q * (n + 1 + m) + 1
        ≤ q + q * (2 * n + 1) := by have := b_phase.isLt; omega
      _ = q * (2 * n + 2) := by ring
      _ ≤ q * (2 * n + 3) := Nat.mul_le_mul_left q (by omega)
      _ ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2) * 2 ^ (L + 2) := Nat.mul_le_mul hq_le h2n3
      _ = 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2) := (pow_add _ _ _).symm
  have hpow_t_bound : ∀ t : ℕ, t + 1 ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2) →
      (t + 1) ^ n ≤ 2 ^ (L * T_exp + L ^ 2) := by
    intro t ht
    calc (t + 1) ^ n
        ≤ (2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2)) ^ n := Nat.pow_le_pow_left ht n
      _ = 2 ^ (n * (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2)) := by rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ (L * (T_exp + L)) := by
          refine Nat.pow_le_pow_right (by decide) ?_
          exact Nat.mul_le_mul hn_L (by dsimp only [T_exp]; omega)
      _ = 2 ^ (L * T_exp + L ^ 2) := by congr 1; ring
  have hrow_t_bd : ∀ j t i, t + 1 ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2) →
      (row_t j t i).natAbs ≤ 2 ^ (L + G_W + powW + L * T_exp + L ^ 2) := by
    intro j t i ht
    dsimp only [row_t]; refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ a : Fin n, (certGuardRow P M_mat j a * (M_mat ^ t * P_A) a i).natAbs
        ≤ ∑ _a : Fin n, 2 ^ G_W * (2 ^ powW * 2 ^ (L * T_exp + L ^ 2)) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [Int.natAbs_mul]
          exact Nat.mul_le_mul (hG_bd j a) ((hMpow_PA_bd t a i).trans (Nat.mul_le_mul_left _ (hpow_t_bound t ht)))
      _ = n * (2 ^ G_W * (2 ^ powW * 2 ^ (L * T_exp + L ^ 2))) := by simp
      _ ≤ 2 ^ L * (2 ^ G_W * (2 ^ powW * 2 ^ (L * T_exp + L ^ 2))) :=
          Nat.mul_le_mul_right _ (hn_L.trans Nat.lt_two_pow_self.le)
      _ = 2 ^ (L + G_W + powW + L * T_exp + L ^ 2) := by rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
  have hcAF_le_Binv : c_AF ≤ 2 ^ B_inv := by
    have h_af_le : bezoutAFWidthPoly.eval L ≤ B_inv :=
      le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _)
        (le_trans (Nat.le_add_right _ _) (le_trans (Nat.le_add_right _ _) hBinv_gap')))
    exact hcAF_bd.trans (Nat.pow_le_pow_right (by decide) h_af_le)
  have hconst_t_bd : ∀ j, σ_isE j = false → ∀ t, t + 1 ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2) →
      |const_t j t| ≤ (2 ^ (T_exp + 4 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2) : ℚ) := by
    intro j hj t ht
    dsimp only [const_t]
    refine (abs_add_le _ _).trans ?_
    have h1_nat : (∑ m ∈ Finset.range t, ∑ a : Fin n, certGuardRow P M_mat j a *
          ∑ b : Fin n, (M_mat ^ (t - 1 - m) * P_A) a b * d_per m b).natAbs ≤
        2 ^ (T_exp + 3 * L + G_W + powW + L * T_exp + L ^ 2 + O_W) := by
      refine (Int.natAbs_sum_le _ _).trans ?_
      have hterm : ∀ m ∈ Finset.range t,
          (∑ a : Fin n, certGuardRow P M_mat j a *
            ∑ b : Fin n, (M_mat ^ (t - 1 - m) * P_A) a b * d_per m b).natAbs ≤
          2 ^ (2 * L + G_W + powW + L * T_exp + L ^ 2 + O_W) := fun m hm => by
        have hm_t : m < t := Finset.mem_range.mp hm
        have hsub_bd : (t - 1 - m) + 1 ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2) := by omega
        refine (Int.natAbs_sum_le _ _).trans ?_
        calc ∑ a : Fin n, (certGuardRow P M_mat j a *
                ∑ b : Fin n, (M_mat ^ (t - 1 - m) * P_A) a b * d_per m b).natAbs
            ≤ ∑ _a : Fin n, 2 ^ G_W * (2 ^ L * (2 ^ powW * 2 ^ (L * T_exp + L ^ 2) * 2 ^ O_W)) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [Int.natAbs_mul]
              refine Nat.mul_le_mul (hG_bd j a) ((Int.natAbs_sum_le _ _).trans ?_)
              calc ∑ b : Fin n, ((M_mat ^ (t - 1 - m) * P_A) a b * d_per m b).natAbs
                  ≤ ∑ _b : Fin n, (2 ^ powW * 2 ^ (L * T_exp + L ^ 2)) * 2 ^ O_W := by
                    refine Finset.sum_le_sum fun b _ => ?_
                    rw [Int.natAbs_mul]
                    exact Nat.mul_le_mul ((hMpow_PA_bd (t - 1 - m) a b).trans
                      (Nat.mul_le_mul_left _ (hpow_t_bound _ hsub_bd))) (hd_bd m b)
                _ = n * ((2 ^ powW * 2 ^ (L * T_exp + L ^ 2)) * 2 ^ O_W) := by simp
                _ ≤ 2 ^ L * ((2 ^ powW * 2 ^ (L * T_exp + L ^ 2)) * 2 ^ O_W) :=
                    Nat.mul_le_mul_right _ (hn_L.trans Nat.lt_two_pow_self.le)
          _ = n * (2 ^ G_W * (2 ^ L * (2 ^ powW * 2 ^ (L * T_exp + L ^ 2) * 2 ^ O_W))) := by simp
          _ ≤ 2 ^ L * (2 ^ G_W * (2 ^ L * (2 ^ powW * 2 ^ (L * T_exp + L ^ 2) * 2 ^ O_W))) :=
              Nat.mul_le_mul_right _ (hn_L.trans Nat.lt_two_pow_self.le)
          _ = 2 ^ (2 * L + G_W + powW + L * T_exp + L ^ 2 + O_W) := by
              rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      calc ∑ m ∈ Finset.range t, _
          ≤ ∑ _m ∈ Finset.range t, 2 ^ (2 * L + G_W + powW + L * T_exp + L ^ 2 + O_W) :=
            Finset.sum_le_sum hterm
        _ = t * 2 ^ (2 * L + G_W + powW + L * T_exp + L ^ 2 + O_W) := by simp
        _ ≤ 2 ^ (T_exp + L) * 2 ^ (2 * L + G_W + powW + L * T_exp + L ^ 2 + O_W) := by
            refine Nat.mul_le_mul_right _ ?_
            have htl : l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2 ≤ T_exp + L := by dsimp [T_exp]; omega
            exact (by omega : t ≤ t + 1).trans (ht.trans (Nat.pow_le_pow_right (by decide) htl))
        _ = 2 ^ (T_exp + 3 * L + G_W + powW + L * T_exp + L ^ 2 + O_W) := by
            rw [← pow_add]; congr 1; ring
    have h1_Q : |(∑ m ∈ Finset.range t, ∑ a : Fin n, certGuardRow P M_mat j a *
          ∑ b : Fin n, (M_mat ^ (t - 1 - m) * P_A) a b * d_per m b : ℚ)| ≤
        (2 ^ (T_exp + 4 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2 - 1) : ℚ) := by
      have ha : |(∑ m ∈ Finset.range t, ∑ a : Fin n, certGuardRow P M_mat j a *
            ∑ b : Fin n, (M_mat ^ (t - 1 - m) * P_A) a b * d_per m b : ℤ)| ≤
          ((2 ^ (T_exp + 3 * L + G_W + powW + L * T_exp + L ^ 2 + O_W) : ℕ) : ℤ) := by
        rw [Int.abs_eq_natAbs]; exact_mod_cast h1_nat
      refine (show _ ≤ (2 ^ (T_exp + 3 * L + G_W + powW + L * T_exp + L ^ 2 + O_W) : ℚ) from
        by exact_mod_cast ha).trans ?_
      gcongr; norm_num; omega
    have h2_Q : |(c_AF : ℚ) * ((fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ u t -
          ((P.rhs j - P.lhs j (0, d_per t) : ℤ) : ℚ))| ≤
        (2 ^ (T_exp + 4 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2 - 1) : ℚ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hdiff_bd : |(fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ u t -
            ((P.rhs j - P.lhs j (0, d_per t) : ℤ) : ℚ)| ≤
          (2 ^ (2 * L + matW + G_W + B_kb) : ℚ) + (2 ^ (2 * L + O_W + 1) : ℚ) := by
        refine (abs_sub _ _).trans (add_le_add (hGu_eq_and_bd j hj t).2 ?_)
        have ha : |P.rhs j - P.lhs j (0, d_per t)| ≤ ((2 ^ (2 * L + O_W + 1) : ℕ) : ℤ) := by
          rw [Int.abs_eq_natAbs]; exact_mod_cast hg_bd j t
        exact_mod_cast ha
      have hsum_le : (2 ^ (2 * L + matW + G_W + B_kb) : ℚ) + (2 ^ (2 * L + O_W + 1) : ℚ) ≤
          (2 ^ (2 * L + matW + G_W + B_kb + O_W + 2) : ℚ) := by
        have h_a : (2 ^ (2 * L + matW + G_W + B_kb) : ℚ) ≤ (2 ^ (2 * L + matW + G_W + B_kb + O_W + 1) : ℚ) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h_b : (2 ^ (2 * L + O_W + 1) : ℚ) ≤ (2 ^ (2 * L + matW + G_W + B_kb + O_W + 1) : ℚ) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        calc _ ≤ (2 ^ (2 * L + matW + G_W + B_kb + O_W + 1) : ℚ) +
                (2 ^ (2 * L + matW + G_W + B_kb + O_W + 1) : ℚ) := add_le_add h_a h_b
          _ = (2 ^ (2 * L + matW + G_W + B_kb + O_W + 2) : ℚ) := by rw [pow_succ]; ring
      calc (c_AF : ℚ) * |(fun i => (certGuardRow P M_mat j i : ℚ)) ⬝ᵥ u t -
              ((P.rhs j - P.lhs j (0, d_per t) : ℤ) : ℚ)|
          ≤ (2 ^ B_inv : ℚ) * (2 ^ (2 * L + matW + G_W + B_kb + O_W + 2) : ℚ) :=
            mul_le_mul (by exact_mod_cast hcAF_le_Binv) (hdiff_bd.trans hsum_le) (abs_nonneg _) (by positivity)
        _ = (2 ^ (B_inv + 2 * L + matW + G_W + B_kb + O_W + 2) : ℚ) := by push_cast; ring
        _ ≤ (2 ^ (T_exp + 4 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2 - 1) : ℚ) :=
            pow_le_pow_right₀ (by norm_num) (by dsimp only [T_exp]; omega)
    have h1_Q' : |((∑ m ∈ Finset.range t, ∑ a : Fin n, certGuardRow P M_mat j a *
          ∑ b : Fin n, (M_mat ^ (t - 1 - m) * P_A) a b * d_per m b : ℤ) : ℚ)| ≤
        (2 ^ (T_exp + 4 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2 - 1) : ℚ) := by
      simpa [Int.cast_sum, Int.cast_mul] using h1_Q
    calc _ ≤ (2 ^ (T_exp + 4 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2 - 1) : ℚ) +
            (2 ^ (T_exp + 4 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2 - 1) : ℚ) :=
          add_le_add h1_Q' h2_Q
      _ = (2 ^ (T_exp + 4 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2) : ℚ) := by
          have hexp : T_exp + 4 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2 =
              (T_exp + 4 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2 - 1) + 1 := by
            dsimp only [T_exp]; omega
          conv_rhs => rw [hexp, pow_succ]
          ring
  have hbx_big : T_exp + 6 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2 + 4 ≤ b_x := by
    dsimp only [b_x]
    have hLL : L ^ 2 ≤ 4 * (L * L) := by
      rw [sq]
      exact Nat.le_mul_of_pos_left (L * L) (by decide)
    have hLT_le : L * T_exp ≤ L * (T_exp * (L + M_W + 2)) :=
      Nat.mul_le_mul_left L (Nat.le_mul_of_pos_right T_exp (by omega))
    have h4L : 4 * L * (L + M_W + B_inv + B_kb + G_W + charpolyWidthPoly.eval (L + M_W) +
        T_exp * (L + M_W + 2) + powW + matW + O_W + inputBitsPoly.eval L + 10) =
        4 * (L * L) + 4 * (L * M_W) + 4 * (L * B_inv) + 4 * (L * B_kb) + 4 * (L * G_W) +
        4 * (L * charpolyWidthPoly.eval (L + M_W)) + 4 * (L * (T_exp * (L + M_W + 2))) +
        4 * (L * powW) + 4 * (L * matW) + 4 * (L * O_W) + 4 * (L * inputBitsPoly.eval L) + 40 * L := by ring
    have hT_le : T_exp ≤ L * (T_exp * (L + M_W + 2)) := by
      calc T_exp ≤ L * T_exp := Nat.le_mul_of_pos_left T_exp hL_pos
        _ ≤ L * (T_exp * (L + M_W + 2)) := hLT_le
    have hBinv_le : B_inv ≤ L * B_inv := Nat.le_mul_of_pos_left B_inv hL_pos
    have hGW_le : G_W ≤ L * G_W := Nat.le_mul_of_pos_left G_W hL_pos
    have hOW_le : O_W ≤ L * O_W := Nat.le_mul_of_pos_left O_W hL_pos
    have hmatW_le : matW ≤ L * matW := Nat.le_mul_of_pos_left matW hL_pos
    have hBkb_le : B_kb ≤ L * B_kb := Nat.le_mul_of_pos_left B_kb hL_pos
    have hpowW_le : powW ≤ L * powW := Nat.le_mul_of_pos_left powW hL_pos
    rw [h4L]
    omega
  -- Witness `k*` on `x_orig` for each `(j, b_phase)`
  let k_wit_fn (j : Fin r) (b_phase : Fin q) : Option ℕ :=
    if h : ∃ k ≤ n, 0 < (delta^[k] (phase n b_phase (residual (castOrbit M_mat d_per x_orig)
        (dotLin (fun i => (certGuardRow P M_mat j i : ℚ))) (guardThresholds P d_per j)))) 0 ∧
      ∀ m, k < m → m ≤ n → (delta^[m] (phase n b_phase (residual (castOrbit M_mat d_per x_orig)
        (dotLin (fun i => (certGuardRow P M_mat j i : ℚ))) (guardThresholds P d_per j)))) 0 = 0
    then some (Classical.choose h) else none
  let RowIdx := (Fin k_F ⊕ Fin k_F) ⊕ (Fin r × Fin q × Fin (n + 1) × Bool)
  let eq_rhs : Fin k_F → ℤ := fun l =>
    ∑ i : Fin n, C_inv ⟨d_A + d_V + l.val, by omega⟩ i * x_orig i
  let A_row : RowIdx → Fin n → ℤ := fun idx i =>
    match idx with
    | .inl (.inl l) => C_inv ⟨d_A + d_V + l.val, by omega⟩ i
    | .inl (.inr l) => -C_inv ⟨d_A + d_V + l.val, by omega⟩ i
    | .inr (j, b_phase, k, dir) =>
      if σ_isE j = false then
        match k_wit_fn j b_phase with
        | none => if dir = false then row_diff j b_phase k.val i else -row_diff j b_phase k.val i
        | some k_star =>
          if k_star < k.val then
            if dir = false then row_diff j b_phase k.val i else -row_diff j b_phase k.val i
          else if k.val = k_star then
            if dir = false then row_diff j b_phase k.val i else 0
          else 0
      else 0
  let b_row : RowIdx → ℤ := fun idx =>
    match idx with
    | .inl (.inl l) => eq_rhs l
    | .inl (.inr l) => -eq_rhs l
    | .inr (j, b_phase, k, dir) =>
      if σ_isE j = false then
        let Ck := const_diff j b_phase k.val
        match k_wit_fn j b_phase with
        | none => if dir = false then Int.ceil (-Ck) else Int.ceil Ck
        | some k_star =>
          if k_star < k.val then
            if dir = false then Int.ceil (-Ck) else Int.ceil Ck
          else if k.val = k_star then
            if dir = false then Int.floor (-Ck) + 1 else 0
          else 0
      else 0
  let e_row := Fintype.equivFin RowIdx
  let M_rows := Fintype.card RowIdx
  let A_Z : Matrix (Fin M_rows) (Fin n) ℤ := fun a i => A_row (e_row.symm a) i
  let b_Z : Fin M_rows → ℤ := fun a => b_row (e_row.symm a)
  have heq_rhs_bd : ∀ l : Fin k_F, (eq_rhs l).natAbs ≤ 2 ^ (B_inv + matW) := by
    intro l
    have hq_eq : (eq_rhs l : ℚ) = (c_C : ℚ) * B.repr (R_proj M_mat V_sub (u 0)) l := by
      have hR : R_proj M_mat V_sub (castOrbit M_mat d_per x_orig 0) = R_proj M_mat V_sub (u 0) := by
        have hsub : castOrbit M_mat d_per x_orig 0 - u 0 =
            projA M_mat (castOrbit M_mat d_per x_orig 0) + (projF M_mat (castOrbit M_mat d_per x_orig 0) - u 0) := by
          have hz : castOrbit M_mat d_per x_orig 0 =
              projA M_mat (castOrbit M_mat d_per x_orig 0) + projF M_mat (castOrbit M_mat d_per x_orig 0) := by
            rw [← LinearMap.add_apply, projA_add_projF M_mat, Module.End.one_apply]
          nth_rw 1 [hz]; abel
        rw [← sub_eq_zero, ← map_sub, hsub, ← LinearMap.mem_ker]
        dsimp only [R_proj]; rw [Submodule.ker_mkQ]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (projA_mem M_mat _))
          (Submodule.mem_sup_right hx_orig_mem)
      rw [← hR, hB_repr]
      have hc0 : (c_C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcC_pos.ne'
      rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      simp [eq_rhs, castOrbit, orbit]
    have hR_bd : |(eq_rhs l : ℝ)| ≤ (2 : ℝ) ^ (B_inv + matW) := by
      have heqR : (eq_rhs l : ℝ) = (c_C : ℝ) * ((B.repr (R_proj M_mat V_sub (u 0)) l : ℚ) : ℝ) := by
        exact_mod_cast hq_eq
      rw [heqR, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hmat0 : |((B.repr (R_proj M_mat V_sub (u 0)) l : ℚ) : ℝ)| ≤ (2 : ℝ) ^ matW := by
        have h1 := hMat 0 l
        rwa [Complex.norm_ratCast] at h1
      calc (c_C : ℝ) * |((B.repr (R_proj M_mat V_sub (u 0)) l : ℚ) : ℝ)|
          ≤ (2 ^ B_inv : ℝ) * (2 ^ matW : ℝ) :=
            mul_le_mul (by exact_mod_cast hcC_bd) hmat0 (abs_nonneg _) (by positivity)
        _ = (2 : ℝ) ^ (B_inv + matW) := by rw [← pow_add]
    have hint : ((eq_rhs l).natAbs : ℤ) ≤ ((2 ^ (B_inv + matW) : ℕ) : ℤ) := by
      rw [← Int.abs_eq_natAbs]
      exact_mod_cast hR_bd
    exact_mod_cast hint
  have hrow_diff_bd : ∀ j b_phase k i, k ≤ n →
      (row_diff j b_phase k i).natAbs ≤ 2 ^ (3 * L + 1 + G_W + powW + L * T_exp + L ^ 2) := by
    intro j b_phase k i hk
    dsimp only [row_diff]; refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ m ∈ Finset.range (k + 1), ((-1 : ℤ) ^ (k - m) * (k.choose m : ℤ) *
            row_t j (b_phase.val + q * (n + 1 + m)) i).natAbs
        ≤ ∑ _m ∈ Finset.range (k + 1), 2 ^ L * 2 ^ (L + G_W + powW + L * T_exp + L ^ 2) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_n : m ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hk
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
            one_pow, one_mul, Int.natAbs_natCast]
          have hch : k.choose m ≤ 2 ^ L :=
            (Nat.choose_le_two_pow k m).trans (Nat.pow_le_pow_right (by decide) (hk.trans hn_L))
          exact Nat.mul_le_mul hch (hrow_t_bd j _ i (ht_bound b_phase m hm_n))
      _ = (k + 1) * (2 ^ L * 2 ^ (L + G_W + powW + L * T_exp + L ^ 2)) := by simp
      _ ≤ 2 ^ (L + 1) * (2 ^ L * 2 ^ (L + G_W + powW + L * T_exp + L ^ 2)) :=
          Nat.mul_le_mul_right _ ((Nat.add_le_add_right (hk.trans hn_L) 1).trans Nat.lt_two_pow_self.le)
      _ = 2 ^ (3 * L + 1 + G_W + powW + L * T_exp + L ^ 2) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
  have hconst_diff_bd : ∀ j, σ_isE j = false → ∀ b_phase k, k ≤ n →
      |const_diff j b_phase k| ≤
        (2 ^ (T_exp + 6 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2 + 1) : ℚ) := by
    intro j hj b_phase k hk
    dsimp only [const_diff]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ m ∈ Finset.range (k + 1), |(-1 : ℚ) ^ (k - m) * (k.choose m : ℚ) *
            const_t j (b_phase.val + q * (n + 1 + m))|
        ≤ ∑ _m ∈ Finset.range (k + 1), (2 ^ L : ℚ) *
            (2 ^ (T_exp + 4 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2) : ℚ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_n : m ≤ n := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hk
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _)]
          have hch : (k.choose m : ℚ) ≤ (2 ^ L : ℚ) := by
            exact_mod_cast (Nat.choose_le_two_pow k m).trans (Nat.pow_le_pow_right (by decide) (hk.trans hn_L))
          exact mul_le_mul hch (hconst_t_bd j hj _ (ht_bound b_phase m hm_n)) (abs_nonneg _) (by positivity)
      _ = ((k + 1 : ℕ) : ℚ) * ((2 ^ L : ℚ) *
            (2 ^ (T_exp + 4 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2) : ℚ)) := by simp
      _ ≤ (2 ^ (L + 1) : ℚ) * ((2 ^ L : ℚ) *
            (2 ^ (T_exp + 4 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2) : ℚ)) := by
          gcongr
          exact_mod_cast (Nat.add_le_add_right (hk.trans hn_L) 1).trans Nat.lt_two_pow_self.le
      _ = (2 ^ (T_exp + 6 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2 + 1) : ℚ) := by
          push_cast; ring
  have hAZ_bd : ∀ a i, (A_Z a i).natAbs ≤ 2 ^ b_x := by
    intro a i
    dsimp only [A_Z, A_row]
    rcases e_row.symm a with (l | l) | ⟨j, b_phase, k, dir⟩
    · exact (hCinv_bd _ i).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [Int.natAbs_neg]; exact (hCinv_bd _ i).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · by_cases hj : σ_isE j = false
      · dsimp only; rw [if_pos hj]
        have hrb := (hrow_diff_bd j b_phase k.val i (Nat.lt_succ_iff.mp k.isLt)).trans
          (Nat.pow_le_pow_right (by decide) (by omega : 3 * L + 1 + G_W + powW + L * T_exp + L ^ 2 ≤ b_x))
        cases k_wit_fn j b_phase with
        | none =>
          cases dir
          · simpa using hrb
          · simpa [Int.natAbs_neg] using hrb
        | some k_star =>
          dsimp only
          cases dir <;> simp only [↓reduceIte, Bool.true_eq_false] <;> split_ifs <;>
            simp [Int.natAbs_neg, hrb]
      · dsimp only; rw [if_neg hj]; simp
  have hbZ_bd : ∀ a, (b_Z a).natAbs ≤ 2 ^ b_x := by
    intro a
    dsimp only [b_Z, b_row]
    rcases e_row.symm a with (l | l) | ⟨j, b_phase, k, dir⟩
    · exact (heq_rhs_bd l).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · rw [Int.natAbs_neg]; exact (heq_rhs_bd l).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · by_cases hj : σ_isE j = false
      · dsimp only; rw [if_pos hj]
        have hC_bd := hconst_diff_bd j hj b_phase k.val (Nat.lt_succ_iff.mp k.isLt)
        set E := T_exp + 6 * L + B_inv + G_W + O_W + matW + B_kb + powW + L * T_exp + L ^ 2 + 1
        have hE_le : E + 2 ≤ b_x := by dsimp only [E]; omega
        have h_abs_ceil_neg : ∀ C : ℚ, |C| ≤ (2 ^ E : ℚ) → (Int.ceil (-C)).natAbs ≤ 2 ^ (E + 2) := by
          intro C hC
          have h1 : (-C) ≤ (2 ^ E : ℚ) + 1 := by linarith [(abs_le.mp hC).1]
          have h2 : -(2 ^ E : ℚ) ≤ -C := by linarith [(abs_le.mp hC).2]
          have h_up : Int.ceil (-C) ≤ ((2 ^ E : ℕ) : ℤ) + 1 := by
            rw [Int.ceil_le]; push_cast; exact h1
          have h_lo : -((2 ^ E : ℕ) : ℤ) ≤ Int.ceil (-C) := by
            have hq : ((-((2 ^ E : ℕ) : ℤ) : ℤ) : ℚ) ≤ (Int.ceil (-C) : ℚ) := by
              push_cast; exact h2.trans (Int.le_ceil (-C))
            exact_mod_cast hq
          have hnat : (Int.ceil (-C)).natAbs ≤ 2 ^ E + 1 := by omega
          exact hnat.trans (by
            calc 2 ^ E + 1 ≤ 2 ^ E + 2 ^ E := Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
              _ = 2 ^ (E + 1) := by rw [← two_mul, mul_comm, ← pow_succ]
              _ ≤ 2 ^ (E + 2) := Nat.pow_le_pow_right (by decide) (by omega))
        have h_abs_floor_succ : ∀ C : ℚ, |C| ≤ (2 ^ E : ℚ) → (Int.floor (-C) + 1).natAbs ≤ 2 ^ (E + 2) := by
          intro C hC
          have h1 : (-C) ≤ (2 ^ E : ℚ) := by linarith [(abs_le.mp hC).1]
          have h2 : -(2 ^ E : ℚ) ≤ -C := by linarith [(abs_le.mp hC).2]
          have h_up : Int.floor (-C) ≤ ((2 ^ E : ℕ) : ℤ) := by
            have hq : (Int.floor (-C) : ℚ) ≤ (((2 ^ E : ℕ) : ℤ) : ℚ) := by
              push_cast; exact (Int.floor_le (-C)).trans h1
            exact_mod_cast hq
          have h_lo : -((2 ^ E : ℕ) : ℤ) - 1 < Int.floor (-C) := by
            have hlt := Int.lt_floor_add_one (-C)
            have h2' : -((2 ^ E : ℕ) : ℚ) ≤ -C := by push_cast; exact h2
            exact_mod_cast (by linarith : (-((2 ^ E : ℕ) : ℚ) - 1 < (Int.floor (-C) : ℚ)))
          have hnat : (Int.floor (-C) + 1).natAbs ≤ 2 ^ E + 1 := by omega
          exact hnat.trans (by
            calc 2 ^ E + 1 ≤ 2 ^ E + 2 ^ E := Nat.add_le_add_left (Nat.one_le_pow _ _ (by decide)) _
              _ = 2 ^ (E + 1) := by rw [← two_mul, mul_comm, ← pow_succ]
              _ ≤ 2 ^ (E + 2) := Nat.pow_le_pow_right (by decide) (by omega))
        have h2E : 2 ^ (E + 2) ≤ 2 ^ b_x := Nat.pow_le_pow_right (by decide) hE_le
        cases k_wit_fn j b_phase with
        | none =>
          cases dir
          · exact (h_abs_ceil_neg _ hC_bd).trans h2E
          · have hc' := h_abs_ceil_neg (-_) (by rwa [abs_neg]); rw [neg_neg] at hc'; exact hc'.trans h2E
        | some k_star =>
          dsimp only
          cases dir <;> simp only [↓reduceIte, Bool.true_eq_false]
          · split_ifs
            · exact (h_abs_ceil_neg _ hC_bd).trans h2E
            · exact (h_abs_floor_succ _ hC_bd).trans h2E
            · simp
          · split_ifs
            · have hc' := h_abs_ceil_neg (-_) (by rwa [abs_neg]); rw [neg_neg] at hc'; exact hc'.trans h2E
            · simp
            · simp
      · dsimp only; rw [if_neg hj]; simp
  have hx_orig_sol : ∀ a, b_Z a ≤ ∑ i : Fin n, A_Z a i * x_orig i := by
    intro a
    dsimp only [b_Z, A_Z, b_row, A_row]
    rcases e_row.symm a with (l | l) | ⟨j, b_phase, k, dir⟩
    · exact le_rfl
    · simp [eq_rhs, Finset.sum_neg_distrib]
    · by_cases hj : σ_isE j = false
      · dsimp only; simp only [hj, ↓reduceIte]
        have hiff := ((last_nonneg_iff_witness n _).1).mp (hx_orig_res j hj b_phase)
        have h_eq_c : ∀ m : ℕ,
            ((∑ i : Fin n, row_diff j b_phase m i * x_orig i : ℤ) : ℚ) + const_diff j b_phase m =
            (c_AF : ℚ) * (delta^[m] (phase n b_phase (residual (castOrbit M_mat d_per x_orig)
              (dotLin (fun i => (certGuardRow P M_mat j i : ℚ))) (guardThresholds P d_per j)))) 0 :=
          fun m => (hdiff_eq j hj x_orig hx_orig_mem b_phase m).symm
        cases hkw : k_wit_fn j b_phase with
        | none =>
          have hall0 : ∀ m ≤ n, (delta^[m] (phase n b_phase (residual (castOrbit M_mat d_per x_orig)
              (dotLin (fun i => (certGuardRow P M_mat j i : ℚ))) (guardThresholds P d_per j)))) 0 = 0 := by
            rcases hiff with hz | hex
            · exact hz
            · dsimp only [k_wit_fn] at hkw; rw [dif_pos hex] at hkw; cases hkw
          have hev0 := h_eq_c k.val
          rw [hall0 k.val (Nat.lt_succ_iff.mp k.isLt), mul_zero] at hev0
          cases dir
          · simp only [↓reduceIte]
            rw [Int.ceil_le]; linarith
          · simp only [Bool.true_eq_false, ↓reduceIte]
            rw [Int.ceil_le]; simp only [neg_mul, Finset.sum_neg_distrib, Int.cast_neg]
            linarith
        | some k_star =>
          have hex : ∃ m ≤ n, 0 < (delta^[m] (phase n b_phase (residual (castOrbit M_mat d_per x_orig)
              (dotLin (fun i => (certGuardRow P M_mat j i : ℚ))) (guardThresholds P d_per j)))) 0 ∧
            ∀ m', m < m' → m' ≤ n → (delta^[m'] (phase n b_phase (residual (castOrbit M_mat d_per x_orig)
              (dotLin (fun i => (certGuardRow P M_mat j i : ℚ))) (guardThresholds P d_per j)))) 0 = 0 := by
            by_contra hnot
            dsimp only [k_wit_fn] at hkw; rw [dif_neg hnot] at hkw; cases hkw
          have hspec := Classical.choose_spec hex
          have hkstar_eq : Classical.choose hex = k_star := by
            dsimp only [k_wit_fn] at hkw; rw [dif_pos hex] at hkw; exact Option.some.inj hkw
          rw [hkstar_eq] at hspec
          cases dir
          · simp only [↓reduceIte]
            split_ifs with hgt heq
            · have hev0 := h_eq_c k.val
              rw [hspec.2.2 k.val hgt (Nat.lt_succ_iff.mp k.isLt), mul_zero] at hev0
              rw [Int.ceil_le]; linarith
            · have hev_pos := h_eq_c k.val
              rw [heq] at hev_pos
              have hcAF_q : (0 : ℚ) < c_AF := Nat.cast_pos.mpr hcAF_pos
              have hlt0 : 0 < ((∑ i, row_diff j b_phase k.val i * x_orig i : ℤ) : ℚ) + const_diff j b_phase k.val := by
                rw [heq, hev_pos]; exact mul_pos hcAF_q hspec.2.1
              have hfl : Int.floor (-const_diff j b_phase k.val) < ∑ i, row_diff j b_phase k.val i * x_orig i := by
                rw [Int.floor_lt]; linarith
              omega
            · simp
          · simp only [Bool.true_eq_false, ↓reduceIte]
            split_ifs with hgt heq
            · have hev0 := h_eq_c k.val
              rw [hspec.2.2 k.val hgt (Nat.lt_succ_iff.mp k.isLt), mul_zero] at hev0
              rw [Int.ceil_le]; simp only [neg_mul, Finset.sum_neg_distrib, Int.cast_neg]
              linarith
            · simp
            · simp
      · dsimp only; simp [hj]
  obtain ⟨x_init, hx_bd, hx_sol⟩ := int_polyhedron_small_sol A_Z b_Z hAZ_bd hbZ_bd x_orig hx_orig_sol
  have hx_init_bd : ∀ i, (x_init i).natAbs ≤ 2 ^ xInitWidthPoly.eval L := fun i => by
    refine (hx_bd i).trans (Nat.pow_le_pow_right (by decide) ?_)
    have hxinit_eq : xInitWidthPoly.eval L = kerBasisWidthPoly.eval (L + (L + 1) + b_x) + (L + 1) := by
      unfold xInitWidthPoly
      simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_C, Polynomial.eval_X]
      rw [← hbx_eq]
    rw [hxinit_eq]
    exact Nat.add_le_add (poly_nat_mono kerBasisWidthPoly (by omega)) (by omega)
  have hx_init_mem : projF M_mat (castOrbit M_mat d_per x_init 0) - u 0 ∈ V_sub := by
    have hR_eq : R_proj M_mat V_sub (castOrbit M_mat d_per x_init 0) =
        R_proj M_mat V_sub (castOrbit M_mat d_per x_orig 0) := by
      apply B.repr.injective
      ext l
      rw [hB_repr, hB_repr]
      congr 1
      have hl_ge : (∑ i : Fin n, C_inv ⟨d_A + d_V + l.val, by omega⟩ i * x_init i) ≥ eq_rhs l := by
        have h := hx_sol (e_row (.inl (.inl l)))
        simpa [A_Z, b_Z, e_row, A_row, b_row] using h
      have hl_le : -(∑ i : Fin n, C_inv ⟨d_A + d_V + l.val, by omega⟩ i * x_init i) ≥ -eq_rhs l := by
        have h := hx_sol (e_row (.inl (.inr l)))
        simpa [A_Z, b_Z, e_row, A_row, b_row, Finset.sum_neg_distrib] using h
      have hl_eq : ∑ i : Fin n, C_inv ⟨d_A + d_V + l.val, by omega⟩ i * x_init i = eq_rhs l := by omega
      have hcast := congrArg (Int.cast : ℤ → ℚ) hl_eq
      simpa [eq_rhs, castOrbit, orbit, Int.cast_sum, Int.cast_mul] using hcast
    have hker : castOrbit M_mat d_per x_init 0 - castOrbit M_mat d_per x_orig 0 ∈ subspaceA M_mat ⊔ V_sub := by
      have hk1 : castOrbit M_mat d_per x_init 0 - castOrbit M_mat d_per x_orig 0 ∈ LinearMap.ker (R_proj M_mat V_sub) := by
        rw [LinearMap.mem_ker, map_sub, hR_eq, sub_self]
      dsimp only [R_proj] at hk1; rwa [Submodule.ker_mkQ] at hk1
    have hF_sup : projF M_mat (castOrbit M_mat d_per x_init 0) - projF M_mat (castOrbit M_mat d_per x_orig 0) ∈
        subspaceA M_mat ⊔ V_sub := by
      have h1 : projF M_mat (castOrbit M_mat d_per x_init 0) =
          castOrbit M_mat d_per x_init 0 - projA M_mat (castOrbit M_mat d_per x_init 0) := by
        have ha : castOrbit M_mat d_per x_init 0 =
            projA M_mat (castOrbit M_mat d_per x_init 0) + projF M_mat (castOrbit M_mat d_per x_init 0) := by
          rw [← LinearMap.add_apply, projA_add_projF M_mat, Module.End.one_apply]
        exact eq_sub_of_add_eq' ha.symm
      have h2 : projF M_mat (castOrbit M_mat d_per x_orig 0) =
          castOrbit M_mat d_per x_orig 0 - projA M_mat (castOrbit M_mat d_per x_orig 0) := by
        have ha : castOrbit M_mat d_per x_orig 0 =
            projA M_mat (castOrbit M_mat d_per x_orig 0) + projF M_mat (castOrbit M_mat d_per x_orig 0) := by
          rw [← LinearMap.add_apply, projA_add_projF M_mat, Module.End.one_apply]
        exact eq_sub_of_add_eq' ha.symm
      have heq : projF M_mat (castOrbit M_mat d_per x_init 0) - projF M_mat (castOrbit M_mat d_per x_orig 0) =
          (castOrbit M_mat d_per x_init 0 - castOrbit M_mat d_per x_orig 0) -
            (projA M_mat (castOrbit M_mat d_per x_init 0) - projA M_mat (castOrbit M_mat d_per x_orig 0)) := by
        rw [h1, h2]; abel
      rw [heq]
      exact Submodule.sub_mem _ hker (Submodule.mem_sup_left (Submodule.sub_mem _ (projA_mem M_mat _) (projA_mem M_mat _)))
    obtain ⟨a, ha, v, hv, hav⟩ := Submodule.mem_sup.mp hF_sup
    have ha_F : a ∈ subspaceF M_mat := by
      have : a = (projF M_mat (castOrbit M_mat d_per x_init 0) - projF M_mat (castOrbit M_mat d_per x_orig 0)) - v := by
        rw [← hav]; abel
      rw [this]
      exact Submodule.sub_mem _ (Submodule.sub_mem _ (projF_mem M_mat _) (projF_mem M_mat _)) (hVF hv)
    have ha0 : a = 0 := (Submodule.disjoint_def.mp (isCompl_A_F M_mat).disjoint) a ha ha_F
    have hdiff_V : projF M_mat (castOrbit M_mat d_per x_init 0) - projF M_mat (castOrbit M_mat d_per x_orig 0) ∈ V_sub := by
      rw [← hav, ha0, zero_add]; exact hv
    have heq2 : projF M_mat (castOrbit M_mat d_per x_init 0) - u 0 =
        (projF M_mat (castOrbit M_mat d_per x_init 0) - projF M_mat (castOrbit M_mat d_per x_orig 0)) +
          (projF M_mat (castOrbit M_mat d_per x_orig 0) - u 0) := by abel
    rw [heq2]; exact Submodule.add_mem _ hdiff_V hx_orig_mem
  refine ⟨x_init, hx_init_bd, hx_init_mem, fun j hj b_phase => ?_⟩
  rw [(last_nonneg_iff_witness n _).1]
  have hcAF_q : (0 : ℚ) < c_AF := Nat.cast_pos.mpr hcAF_pos
  have hzero_of : ∀ k : Fin (n + 1),
      Int.ceil (-const_diff j b_phase k.val) ≤ ∑ i : Fin n, row_diff j b_phase k.val i * x_init i →
      Int.ceil (const_diff j b_phase k.val) ≤ -(∑ i : Fin n, row_diff j b_phase k.val i * x_init i) →
      (delta^[k.val] (phase n b_phase (residual (castOrbit M_mat d_per x_init)
        (dotLin (fun i => (certGuardRow P M_mat j i : ℚ))) (guardThresholds P d_per j)))) 0 = 0 := by
    intro k h1 h2
    have h1' : -const_diff j b_phase k.val ≤ ((∑ i, row_diff j b_phase k.val i * x_init i : ℤ) : ℚ) :=
      (Int.le_ceil _).trans (by exact_mod_cast h1)
    have h2' : const_diff j b_phase k.val ≤ -((∑ i, row_diff j b_phase k.val i * x_init i : ℤ) : ℚ) :=
      (Int.le_ceil _).trans (by exact_mod_cast h2)
    have hev := hdiff_eq j hj x_init hx_init_mem b_phase k.val
    have hsum0 : ((∑ i, row_diff j b_phase k.val i * x_init i : ℤ) : ℚ) + const_diff j b_phase k.val = 0 := by
      linarith
    rw [hsum0] at hev
    exact (mul_eq_zero.mp hev).resolve_left hcAF_q.ne'
  cases hkw : k_wit_fn j b_phase with
  | none =>
    left; intro k hk
    have h1 := hx_sol (e_row (.inr (j, b_phase, ⟨k, Nat.lt_succ_of_le hk⟩, false)))
    have h2 := hx_sol (e_row (.inr (j, b_phase, ⟨k, Nat.lt_succ_of_le hk⟩, true)))
    dsimp only [A_Z, b_Z, e_row] at h1 h2
    rw [Equiv.symm_apply_apply] at h1 h2
    dsimp only [A_row, b_row] at h1 h2
    simp only [hj, ↓reduceIte, hkw, Bool.true_eq_false] at h1 h2
    simp only [neg_mul, Finset.sum_neg_distrib] at h2
    exact hzero_of ⟨k, Nat.lt_succ_of_le hk⟩ h1 h2
  | some k_star =>
    have hex : ∃ m ≤ n, 0 < (delta^[m] (phase n b_phase (residual (castOrbit M_mat d_per x_orig)
        (dotLin (fun i => (certGuardRow P M_mat j i : ℚ))) (guardThresholds P d_per j)))) 0 ∧
      ∀ m', m < m' → m' ≤ n → (delta^[m'] (phase n b_phase (residual (castOrbit M_mat d_per x_orig)
        (dotLin (fun i => (certGuardRow P M_mat j i : ℚ))) (guardThresholds P d_per j)))) 0 = 0 := by
      by_contra hnot
      dsimp only [k_wit_fn] at hkw; rw [dif_neg hnot] at hkw; cases hkw
    have hk_le : k_star ≤ n := by
      have hsp := (Classical.choose_spec hex).1
      dsimp only [k_wit_fn] at hkw; rw [dif_pos hex] at hkw
      rw [← Option.some.inj hkw]; exact hsp
    right
    refine ⟨k_star, hk_le, ?_, fun m hm1 hm2 => ?_⟩
    · have h1 := hx_sol (e_row (.inr (j, b_phase, ⟨k_star, Nat.lt_succ_of_le hk_le⟩, false)))
      dsimp only [A_Z, b_Z, e_row] at h1
      rw [Equiv.symm_apply_apply] at h1
      dsimp only [A_row, b_row] at h1
      simp only [hj, ↓reduceIte, hkw, lt_irrefl] at h1
      have hlt_Q : Int.floor (-const_diff j b_phase k_star) < ∑ i, row_diff j b_phase k_star i * x_init i := by omega
      have hpos_Q : 0 < ((∑ i, row_diff j b_phase k_star i * x_init i : ℤ) : ℚ) + const_diff j b_phase k_star := by
        have := Int.floor_lt.mp hlt_Q; linarith
      rw [← hdiff_eq j hj x_init hx_init_mem b_phase k_star] at hpos_Q
      exact (mul_pos_iff_of_pos_left hcAF_q).mp hpos_Q
    · have h1 := hx_sol (e_row (.inr (j, b_phase, ⟨m, Nat.lt_succ_of_le hm2⟩, false)))
      have h2 := hx_sol (e_row (.inr (j, b_phase, ⟨m, Nat.lt_succ_of_le hm2⟩, true)))
      dsimp only [A_Z, b_Z, e_row] at h1 h2
      rw [Equiv.symm_apply_apply] at h1 h2
      dsimp only [A_row, b_row] at h1 h2
      simp only [hj, ↓reduceIte, hkw, hm1, Bool.true_eq_false] at h1 h2
      simp only [neg_mul, Finset.sum_neg_distrib] at h2
      exact hzero_of ⟨m, Nat.lt_succ_of_le hm2⟩ h1 h2

end Prop68Completeness4c
end SLC.Unconditional.VerifiersB
end
