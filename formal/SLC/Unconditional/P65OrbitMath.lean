import SLC.Unconditional.VerifiersPSPACEFinal5d

/-! # Unconditional PSPACE Orbit & Tightness Reduction (`P65OrbitMath`)

Pure mathematics / algebra module reducing `Prop68Cert.TightValid` and
`Prop68Cert.OrbitValid` to explicitly polynomial-bit-bounded integer witnesses
(`TightValidBox` and `OrbitValidExec`) for Savitch reachability and bounded
tuple search.
-/

noncomputable section

namespace SLC.Unconditional.P65OrbitMath

open Matrix Polynomial Finset
open SLC.Complexity SLC.Complexity.Decision SLC.Complexity.AlgebraicOrbits
open SLC.Labels SLC.Bit SLC.Unconditional.MatveevBounds
open SLC.Concise.GuardOrbit SLC.Concise.Differences SLC.Concise.PeriodicComplete SLC.Concise.BranchingComplete
open SLC.PeriodShift SLC.PeriodShift.Matrices

/-! ## Section 1: Bounded-Box Characterization of `TightValid` -/

/-- Explicit polynomial bit-width bound for tightness counterexamples. -/
def tightBoxWidthPoly : Polynomial ℕ := VerifiersB.tightWidthPoly

/-- Bounded-box equivalence of `Prop68Cert.TightValid`: no tight row has
an integral recession vector in the `2 ^ tightBoxWidthPoly.eval L` box with
nonzero slack. -/
def TightValidBox {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r) : Prop :=
  let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
  ∀ j : Fin r, C.tightMask j = true →
    ¬ ∃ v : Vec n, (∀ i : Fin n, (v i).natAbs ≤ 2 ^ tightBoxWidthPoly.eval L) ∧
      Labels.Cone P (VerifiersB.matHom C.M_mat) v ∧
      Labels.J P (VerifiersB.matHom C.M_mat) j v ≠ 0

private lemma tightWidth_with_matrixWidthPoly_le {n r : ℕ} (P : Rows n r) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    Labels.tightWidth n (Labels.inputBits P) (matrixWidthPoly.eval L) ≤
      tightBoxWidthPoly.eval L := by
  set L := (Decision.encodePackedRows ⟨n, r, P⟩).length
  change Labels.tightWidth n (Labels.inputBits P) (matrixWidthPoly.eval L) ≤
    tightBoxWidthPoly.eval L
  have hn : n ≤ L := (Decision.encodePackedRows_converse_bounds P).1
  have hb : Labels.inputBits P ≤ inputBitsPoly.eval L := (labels_guess_polyBounded P).1
  unfold Labels.tightWidth SLC.Branching.Short.bits SLC.Branching.Short.widths Labels.growth
    IntegerHull.Box.edgeBits IntegerHull.Box.rayExponent tightBoxWidthPoly VerifiersB.tightWidthPoly
    edgeBitsPoly rayExponentPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have h1 : 2 * n + Labels.inputBits P + matrixWidthPoly.eval L + 2 ≤
      2 * L + inputBitsPoly.eval L + matrixWidthPoly.eval L + 2 := by omega
  have h2 : (2 * n + Labels.inputBits P + matrixWidthPoly.eval L + 2 + 2) * (n + 1) + 1 ≤
      (2 * L + inputBitsPoly.eval L + matrixWidthPoly.eval L + 2 + 2) * (L + 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 1
  have h3 : (1 + (4 * n + 1) + (2 * n + Labels.inputBits P + matrixWidthPoly.eval L + 2)) *
        (4 * n + 1) ≤
      (1 + (4 * L + 1) + (2 * L + inputBitsPoly.eval L + matrixWidthPoly.eval L + 2)) *
        (4 * L + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

theorem tightValid_iff_tightValidBox {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (hM : ∀ i j, (C.M_mat i j).natAbs ≤
      2 ^ matrixWidthPoly.eval (Decision.encodePackedRows ⟨n, r, P⟩).length) :
    C.TightValid P ↔ TightValidBox P C := by
  let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
  let M_hom := VerifiersB.matHom C.M_mat
  have hM_size : Labels.MatrixSize M_hom (matrixWidthPoly.eval L) := by
    intro i j
    rw [Labels.small_iff]
    change (M_hom (Rows.unitVec j) i).natAbs ≤ 2 ^ matrixWidthPoly.eval L
    rw [VerifiersB.matHom_unitVec]
    exact hM i j
  constructor
  · intro hTight j hj ⟨v, _, hvCone, hvNe⟩
    exact hvNe (hTight j hj v hvCone)
  · intro hBox j hj
    by_contra hNotTight
    obtain ⟨v, hvFits, hvCone, hvNe⟩ :=
      Labels.loose_small P M_hom (Labels.input_height P) hM_size j hNotTight
    have htw := tightWidth_with_matrixWidthPoly_le P
    have hvBd : ∀ i : Fin n, (v i).natAbs ≤ 2 ^ tightBoxWidthPoly.eval L := fun i =>
      (Labels.small_iff.mp (hvFits i)).trans (Nat.pow_le_pow_right (by decide) htw)
    exact hBox j hj ⟨v, hvBd, hvCone, hvNe⟩

theorem labelWithMask_eq_label {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (hAlg : C.AlgValid P) (hTight : C.TightValid P) (x : Vec n) :
    VerifiersB.labelWithMask P C.M_mat C.tightMask x =
      Labels.label P (VerifiersB.matHom C.M_mat) x := by
  funext j i
  rw [VerifiersB.labelWithMask, Labels.label_apply, Labels.observe]
  dsimp only
  cases hm : C.tightMask i
  · have hloose := hAlg.1 i hm
    have hnot : ¬ Labels.Tight P (VerifiersB.matHom C.M_mat) i := by
      intro ht
      exact hloose.2.2 (ht (C.v_loose i) hloose.2.1)
    rw [if_neg hnot, if_neg Bool.false_ne_true]
    rfl
  · rw [if_pos (hTight i hm), if_pos rfl]

/-! ## Section 2: Polynomial Bit-Width Bounds & Integer Recurrence Definitions -/

/-- Polynomial upper bound for `Labels.magnitude` of a box-bounded label. -/
def magnitudePoly : Polynomial ℕ :=
  inputBitsPoly + labelGuessPoly + Polynomial.X * (matrixWidthPoly + Polynomial.X) +
  (Polynomial.C 2 * Polynomial.X + inputBitsPoly + matrixWidthPoly + Polynomial.C 2)

/-- Polynomial bit-width bound for step edge witnesses `(x_t, y_t)`. -/
def edgeWitnessWidthPoly : Polynomial ℕ :=
  edgeBitsPoly Polynomial.X magnitudePoly
    (Polynomial.X + Polynomial.X * (Polynomial.X * Polynomial.C 2))

/-- Polynomial bit-width bound for forcing offsets `d_t = y_t - C.M_mat *ᵥ x_t`. -/
def dPerWidthPoly : Polynomial ℕ :=
  Polynomial.X + matrixWidthPoly + edgeWitnessWidthPoly + Polynomial.C 1

/-- Polynomial bit-width bound for quotient matrix entries `certQuotMat`. -/
def quotMatMaxPoly : Polynomial ℕ :=
  Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * VerifiersB.certMainWidthPoly +
    matrixWidthPoly

/-- Polynomial bit-width bound for quotient states `z_{Q,t}` via Matveev's bound. -/
def quotStateWidthPoly : Polynomial ℕ :=
  let p_M := Classical.choose MatveevBounds.matveevWidth_polyBounded
  let u_Q_poly := Polynomial.X + VerifiersB.certMainWidthPoly + dPerWidthPoly + Polynomial.C 2
  VerifiersB.certMainWidthPoly +
    p_M.comp (Polynomial.C 2 * Polynomial.X + quotMatMaxPoly + periodBitsPoly + u_Q_poly)

/-- Polynomial bit-width bound for `P_A = intPM Φ_F * intPM V_AF`. -/
def projAMatWidthPoly : Polynomial ℕ :=
  Polynomial.C 2 * VerifiersB.certMainWidthPoly +
    Polynomial.C 2 * Polynomial.X * (Polynomial.X + matrixWidthPoly) +
    Polynomial.C 3 * Polynomial.X + Polynomial.C 2

/-- Polynomial exponent for `T_exp = l_s + (2 * L^2 + 1)^2 + 4`. -/
def horizonExpPoly : Polynomial ℕ :=
  periodBitsPoly + (Polynomial.C 2 * Polynomial.X ^ 2 + Polynomial.C 1) ^ 2 + Polynomial.C 4

/-- Polynomial bit-width bound for `subspaceA` states `w_{A,t}` over the horizon. -/
def aStateWidthPoly : Polynomial ℕ :=
  let powW_poly := VerifiersB.powOnAPoly.comp
    (Polynomial.C 2 * Polynomial.X + matrixWidthPoly + projAMatWidthPoly)
  horizonExpPoly + Polynomial.C 2 * Polynomial.X + powW_poly +
    Polynomial.X * horizonExpPoly + Polynomial.X ^ 2 +
    VerifiersB.certMainWidthPoly + dPerWidthPoly + Polynomial.C 1

/-- Integer matrix polynomial evaluation `∑ k ≤ deg f, f.coeff k • M_mat ^ k`. -/
def intPM {n : ℕ} (M_mat : Matrix (Fin n) (Fin n) ℤ) (f : ℤ[X]) : Matrix (Fin n) (Fin n) ℤ :=
  ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k • (M_mat ^ k)

/-- Integer `subspaceA` projector matrix `intPM M_mat Φ_F * intPM M_mat V_AF`. -/
def matPA {n : ℕ} (M_mat : Matrix (Fin n) (Fin n) ℤ) (Φ_F V_AF : ℤ[X]) :
    Matrix (Fin n) (Fin n) ℤ :=
  intPM M_mat Φ_F * intPM M_mat V_AF

/-- Zero-padded quotient integer coordinates (`0` for `i < d_A + d_V`). -/
def quotCoord {n : ℕ} (C_inv : Matrix (Fin n) (Fin n) ℤ) (d_A d_V : ℕ) (v : Vec n) :
    Fin n → ℤ :=
  fun i => if d_A + d_V ≤ i.val then (C_inv *ᵥ v) i else 0

/-- Zero-padded quotient transition matrix (`(C_inv * M_mat * C_bas) i j` for `d_A + d_V ≤ i, j`). -/
def quotStepMat {n : ℕ} (M_mat C_bas C_inv : Matrix (Fin n) (Fin n) ℤ) (d_A d_V : ℕ) :
    Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if d_A + d_V ≤ i.val ∧ d_A + d_V ≤ j.val then (C_inv * M_mat * C_bas) i j else 0

/-- Integer Z-row residual scaled by `c_AF * c_C` at `(d, z_Q, w_A)`. -/
def intScaledResidual {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (j : Fin r) (d z_Q w_A : Vec n) : ℤ :=
  (C.c_C : ℤ) * (∑ i : Fin n, VerifiersB.certGuardRow P C.M_mat j i * w_A i) +
  (C.c_AF : ℤ) * (∑ l : Fin n, if C.d_A + C.d_V ≤ l.val then
    (∑ i : Fin n, VerifiersB.certGuardRow P C.M_mat j i * C.C_bas i l) * z_Q l else 0) -
  (C.c_AF : ℤ) * (C.c_C : ℤ) * (P.rhs j - ∑ k : Fin n, P.B j k * d k)

/-- Integer `k`-th forward difference at `0` of `f : ℕ → ℤ`. -/
def intForwardDiff (f : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - m) * (k.choose m : ℤ) * f m

/-- Exact integer characterization of `0 ≤ Differences.last d f`. -/
def intLastNonneg (d : ℕ) (f : ℕ → ℤ) : Prop :=
  (∀ k ≤ d, intForwardDiff f k = 0) ∨
  ∃ k ≤ d, 0 < intForwardDiff f k ∧ ∀ m, k < m → m ≤ d → intForwardDiff f m = 0

/-- Single bounded integer transition step `(a, z_Q, w_A) --(x, y)--> (a', z_Q', w_A')`. -/
def OrbitStepExec {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (a : Labels.Label n r) (z_Q w_A : Vec n) (x y : Vec n)
    (a' : Labels.Label n r) (z_Q' w_A' : Vec n) : Prop :=
  let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
  let d := y - C.M_mat *ᵥ x
  (∀ i, (x i).natAbs ≤ 2 ^ edgeWitnessWidthPoly.eval L) ∧
  (∀ i, (y i).natAbs ≤ 2 ^ edgeWitnessWidthPoly.eval L) ∧
  P.Step x y ∧
  VerifiersB.labelWithMask P C.M_mat C.tightMask x = a ∧
  VerifiersB.labelWithMask P C.M_mat C.tightMask y = a' ∧
  Labels.Inside (2 ^ Labels.boxWidth P) a ∧
  Labels.Inside (2 ^ Labels.boxWidth P) a' ∧
  (∀ i, (z_Q i).natAbs ≤ 2 ^ quotStateWidthPoly.eval L) ∧
  (∀ i, (z_Q' i).natAbs ≤ 2 ^ quotStateWidthPoly.eval L) ∧
  (∀ i, i.val < C.d_A + C.d_V → z_Q i = 0) ∧
  (∀ i, i.val < C.d_A + C.d_V → z_Q' i = 0) ∧
  (∀ i : Fin n, (C.c_C : ℤ) * z_Q' i =
    (quotStepMat C.M_mat C.C_bas C.C_inv C.d_A C.d_V *ᵥ z_Q) i +
    (C.c_C : ℤ) * quotCoord C.C_inv C.d_A C.d_V d i) ∧
  (∀ i, (w_A i).natAbs ≤ 2 ^ aStateWidthPoly.eval L) ∧
  (∀ i, (w_A' i).natAbs ≤ 2 ^ aStateWidthPoly.eval L) ∧
  w_A' = C.M_mat *ᵥ w_A + matPA C.M_mat C.Φ_F C.V_AF *ᵥ d

/-- Bounded integer witness characterization of `Prop68Cert.OrbitValid`. -/
def OrbitValidExec {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r) : Prop :=
  let q := C.s_per * universalPeriod n
  Labels.Inside (2 ^ Labels.boxWidth P) C.a_lbl ∧
  0 < C.s_per ∧
  C.s_per ≤ Labels.volume n r (2 ^ Labels.boxWidth P) ∧
  (∃ (a_seq : ℕ → Labels.Label n r) (z_Q_seq w_A_seq x_seq y_seq : ℕ → Vec n),
    a_seq 0 = C.a_lbl ∧
    z_Q_seq 0 = quotCoord C.C_inv C.d_A C.d_V C.x_init ∧
    w_A_seq 0 = matPA C.M_mat C.Φ_F C.V_AF *ᵥ C.x_init ∧
    (∀ t < C.s_per, OrbitStepExec P C (a_seq t) (z_Q_seq t) (w_A_seq t)
      (x_seq t) (y_seq t) (a_seq (t + 1)) (z_Q_seq (t + 1)) (w_A_seq (t + 1))) ∧
    a_seq C.s_per = C.a_lbl ∧
    z_Q_seq C.s_per = quotCoord C.C_inv C.d_A C.d_V C.x_init) ∧
  (∀ j : Fin r, C.σ_isE j = false →
    ∀ b_phase : ℕ, b_phase < q →
      let T_len := b_phase + (2 * n + 1) * q + 1
      ∃ (a_seq : ℕ → Labels.Label n r) (z_Q_seq w_A_seq x_seq y_seq : ℕ → Vec n),
        a_seq 0 = C.a_lbl ∧
        z_Q_seq 0 = quotCoord C.C_inv C.d_A C.d_V C.x_init ∧
        w_A_seq 0 = matPA C.M_mat C.Φ_F C.V_AF *ᵥ C.x_init ∧
        (∀ t < T_len, OrbitStepExec P C (a_seq t) (z_Q_seq t) (w_A_seq t)
          (x_seq t) (y_seq t) (a_seq (t + 1)) (z_Q_seq (t + 1)) (w_A_seq (t + 1))) ∧
        intLastNonneg n (fun m =>
          let tm := b_phase + (n + 1 + m) * q
          intScaledResidual P C j (y_seq tm - C.M_mat *ᵥ x_seq tm) (z_Q_seq tm) (w_A_seq tm)))

/-! ## Section 3: Algebraic Bridge Helpers (Replay, Quotient Step, `projA`, `intScaledResidual`) -/

private lemma matHom_apply {n : ℕ} (M_mat : Matrix (Fin n) (Fin n) ℤ) (x : Vec n) :
    VerifiersB.matHom M_mat x = M_mat *ᵥ x := rfl

private lemma update_mat_vec {n : ℕ} (M_mat : Matrix (Fin n) (Fin n) ℤ) (x : Vec n) :
    update (fun i => M_mat i) x = M_mat *ᵥ x := rfl

private lemma algValid_roots {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (hAlg : C.AlgValid P) :
    (∀ μ : ℂ, Polynomial.aeval μ C.Φ_A = 0 → μ = 0 ∨ μ ^ universalPeriod n = 1) ∧
    (∀ μ : ℂ, Polynomial.aeval μ C.Φ_F = 0 → μ ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ ^ m ≠ 1) := by
  obtain ⟨hcycFac_prod, hcycFac_dvd, _, _, hcyc_cop, _⟩ := hAlg.2.2.2.2.2.2
  have hprod_χ : C.Φ_A * C.Φ_F = C.M_mat.charpoly := hAlg.2.2.2.2.1
  refine ⟨fun μ hμ => VerifiersB.roots_of_cycFacs_witness hAlg.2.1 C.cycDegs C.cycFacs
    (by rw [← Polynomial.map_prod, hcycFac_prod]) (fun i => ?_) hμ, fun μ hμ => ⟨fun h0 => ?_, fun m hm hμm => ?_⟩⟩
  · have hi := hcycFac_dvd i
    split_ifs with h0
    · rw [if_pos h0] at hi
      exact ⟨(C.cycQuots i).map (algebraMap ℤ ℚ), by rw [← Polynomial.map_mul, hi.2, Polynomial.map_X]⟩
    · rw [if_neg h0] at hi
      refine ⟨hi.2.1, hi.2.2.1, (C.cycQuots i).map (algebraMap ℤ ℚ), ?_⟩
      rw [← Polynomial.map_mul, hi.2.2.2, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  · subst h0
    have h1 := congrArg Complex.re hμ
    rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, eq_intCast, Complex.intCast_re] at h1
    exact hAlg.2.2.2.2.2.1 (Int.cast_injective h1)
  · have hχ_root : Polynomial.aeval μ (C.M_mat.map (Int.castRingHom ℚ)).charpoly = 0 := by
      have hmap : (C.M_mat.map (Int.castRingHom ℚ)).charpoly = C.M_mat.charpoly.map (algebraMap ℤ ℚ) := by
        rw [Matrix.charpoly, Matrix.charpoly, ← Polynomial.coe_mapRingHom, RingHom.map_det, Matrix.charmatrix_map]; rfl
      rw [hmap, Polynomial.aeval_map_algebraMap, ← hprod_χ, map_mul, hμ, mul_zero]
    let m₀ := orderOf μ
    have hm₀_pos : 0 < m₀ := orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, hm, hμm⟩)
    have hmin_dvd : Polynomial.cyclotomic m₀ ℚ ∣ (C.M_mat.map (Int.castRingHom ℚ)).charpoly := by
      rw [Polynomial.cyclotomic_eq_minpoly_rat (IsPrimitiveRoot.orderOf μ) hm₀_pos]; exact minpoly.dvd ℚ μ hχ_root
    have hdeg_cyc : Nat.totient m₀ ≤ n := by
      have h1 := Polynomial.natDegree_le_of_dvd hmin_dvd (Matrix.charpoly_monic _).ne_zero
      rwa [Polynomial.natDegree_cyclotomic, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h1
    have hm₀_le : m₀ ≤ max 1 (2 * n ^ 2) :=
      ((totient_sq_bound m₀).trans (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hdeg_cyc 2))).trans (le_max_right 1 _)
    obtain ⟨hc_pos, hbez⟩ := hcyc_cop ⟨m₀ - 1, by omega⟩
    have h1 := congrArg (Polynomial.aeval μ) hbez
    rw [map_add, map_mul, map_mul, hμ, mul_zero, zero_add, map_sub, map_pow, Polynomial.aeval_X, map_one,
      show (⟨m₀ - 1, by omega⟩ : Fin (max 1 (2 * n ^ 2))).val + 1 = m₀ by dsimp; omega,
      pow_orderOf_eq_one, sub_self, mul_zero, Polynomial.aeval_C, eq_intCast] at h1
    exact hc_pos.ne' (by exact_mod_cast Int.cast_injective (α := ℂ) h1.symm)

private lemma quot_matrix_zero_below {n : ℕ} (M_mat C_bas C_inv : Matrix (Fin n) (Fin n) ℤ)
    (Φ_A Φ_F U_AF V_AF : ℤ[X]) (c_AF : ℕ) (hcAF_pos : 0 < c_AF)
    (hΦA_m : Φ_A.Monic) (hΦF_m : Φ_F.Monic) (hprod : Φ_A * Φ_F = M_mat.charpoly)
    (hbezAF : Φ_A * U_AF + Φ_F * V_AF = Polynomial.C (c_AF : ℤ))
    (hA_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_A = 0 → μ = 0 ∨ μ ^ universalPeriod n = 1)
    (hF_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_F = 0 → μ ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ ^ m ≠ 1)
    (d_A d_V k_F : ℕ) (c_C : ℕ) (hd_sum : d_A + d_V + k_F = n) (hcC_pos : 0 < c_C)
    (hC_mul : C_bas * C_inv = (c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hbas_A : ∀ k : Fin n, k.val < d_A → VerifiersB.intPolyEvalMatVec M_mat Φ_A (fun i => C_bas i k) = 0)
    (hbas_F : ∀ k : Fin n, d_A ≤ k.val → VerifiersB.intPolyEvalMatVec M_mat Φ_F (fun i => C_bas i k) = 0)
    (hV_inv_mat : ∀ i j : Fin n, d_A ≤ j.val → j.val < d_A + d_V →
      (i.val < d_A ∨ d_A + d_V ≤ i.val) → (C_inv * M_mat * C_bas) i j = 0)
    {i j : Fin n} (hi : d_A + d_V ≤ i.val) (hj : j.val < d_A + d_V) :
    (C_inv * M_mat * C_bas) i j = 0 := by
  by_cases hjV : d_A ≤ j.val
  · exact hV_inv_mat i j hjV hj (Or.inr hi)
  · have hjA : j.val < d_A := by omega
    obtain ⟨B, _, hB_repr, _⟩ := VerifiersB.adapted_basis_quotient M_mat Φ_A Φ_F U_AF V_AF c_AF
      hcAF_pos hΦA_m hΦF_m hprod hbezAF hA_roots hF_roots d_A d_V k_F C_bas C_inv c_C
      hd_sum hcC_pos hC_mul hbas_A hbas_F
    obtain ⟨hkerA, _⟩ := VerifiersB.ker_phi_eq_subspaceA_F M_mat hcAF_pos hΦA_m hΦF_m hprod
      hbezAF hA_roots hF_roots
    let V_sub : Submodule ℚ (QVec n) :=
      Submodule.span ℚ (Set.range fun k : Fin d_V => fun i =>
        (if hk : d_A + k.val < n then (C_bas i ⟨d_A + k.val, hk⟩ : ℚ) else 0))
    let col_j : QVec n := fun a => (C_bas a j : ℚ)
    have hcol_A : col_j ∈ subspaceA M_mat := by
      rw [← hkerA, LinearMap.mem_ker, ← VerifiersB.intPolyEvalMatVec_eq, hbas_A j hjA]
      ext a; simp
    have hTcol_A : T_Q M_mat col_j ∈ subspaceA M_mat := subspaceA_invariant M_mat hcol_A
    have hR0 : R_proj M_mat V_sub (T_Q M_mat col_j) = 0 := by
      rw [← LinearMap.mem_ker]
      dsimp only [R_proj]
      rw [Submodule.ker_mkQ]
      exact Submodule.mem_sup_left hTcol_A
    let l : Fin k_F := ⟨i.val - (d_A + d_V), by omega⟩
    have hl_idx : (⟨d_A + d_V + l.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [l]; omega)
    have hrep0 := congrArg (fun q => B.repr q l) hR0
    rw [map_zero, hB_repr, hl_idx] at hrep0
    have hcC_ne : (c_C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcC_pos.ne'
    have hsum0 : ∑ r0 : Fin n, (C_inv i r0 : ℚ) * T_Q M_mat col_j r0 = 0 :=
      (mul_eq_zero.mp hrep0).resolve_left (inv_ne_zero hcC_ne)
    have hmat_eq : ((C_inv * M_mat * C_bas) i j : ℚ) =
        ∑ r0 : Fin n, (C_inv i r0 : ℚ) * T_Q M_mat col_j r0 := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Int.cast_sum]
      refine Finset.sum_congr rfl fun r0 _ => ?_
      rw [Int.cast_mul, Matrix.mul_apply, Int.cast_sum]
      congr 1
      simp only [T_Q, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, col_j, Matrix.map_apply,
        eq_intCast, Int.cast_mul]
    exact Int.cast_injective (α := ℚ) (hmat_eq.trans hsum0)

private lemma quotCoord_step {n : ℕ} (M_mat C_bas C_inv : Matrix (Fin n) (Fin n) ℤ)
    (Φ_A Φ_F U_AF V_AF : ℤ[X]) (c_AF : ℕ) (hcAF_pos : 0 < c_AF)
    (hΦA_m : Φ_A.Monic) (hΦF_m : Φ_F.Monic) (hprod : Φ_A * Φ_F = M_mat.charpoly)
    (hbezAF : Φ_A * U_AF + Φ_F * V_AF = Polynomial.C (c_AF : ℤ))
    (hA_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_A = 0 → μ = 0 ∨ μ ^ universalPeriod n = 1)
    (hF_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_F = 0 → μ ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ ^ m ≠ 1)
    (d_A d_V k_F : ℕ) (c_C : ℕ) (hd_sum : d_A + d_V + k_F = n) (hcC_pos : 0 < c_C)
    (hC_mul : C_bas * C_inv = (c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hbas_A : ∀ k : Fin n, k.val < d_A → VerifiersB.intPolyEvalMatVec M_mat Φ_A (fun i => C_bas i k) = 0)
    (hbas_F : ∀ k : Fin n, d_A ≤ k.val → VerifiersB.intPolyEvalMatVec M_mat Φ_F (fun i => C_bas i k) = 0)
    (hV_inv_mat : ∀ i j : Fin n, d_A ≤ j.val → j.val < d_A + d_V →
      (i.val < d_A ∨ d_A + d_V ≤ i.val) → (C_inv * M_mat * C_bas) i j = 0)
    (z d : Vec n) (i : Fin n) :
    (c_C : ℤ) * quotCoord C_inv d_A d_V (M_mat *ᵥ z + d) i =
      (quotStepMat M_mat C_bas C_inv d_A d_V *ᵥ quotCoord C_inv d_A d_V z) i +
      (c_C : ℤ) * quotCoord C_inv d_A d_V d i := by
  dsimp only [quotCoord, quotStepMat]
  by_cases hi : d_A + d_V ≤ i.val
  · rw [if_pos hi, if_pos hi, Matrix.mulVec_add, Pi.add_apply, mul_add]
    congr 1
    have hmul : (c_C : ℤ) * (C_inv *ᵥ (M_mat *ᵥ z)) i =
        ((C_inv * M_mat * C_bas) *ᵥ (C_inv *ᵥ z)) i := by
      have h1 : (C_inv * M_mat * C_bas) * C_inv = (c_C : ℤ) • (C_inv * M_mat) := by
        rw [Matrix.mul_assoc (C_inv * M_mat) C_bas C_inv, hC_mul, Matrix.mul_smul, Matrix.mul_one]
      calc (c_C : ℤ) * (C_inv *ᵥ (M_mat *ᵥ z)) i
          = ((c_C : ℤ) • ((C_inv * M_mat) *ᵥ z)) i := by rw [Matrix.mulVec_mulVec]; rfl
        _ = (((C_inv * M_mat * C_bas) * C_inv) *ᵥ z) i := by rw [h1, Matrix.smul_mulVec]
        _ = ((C_inv * M_mat * C_bas) *ᵥ (C_inv *ᵥ z)) i := by rw [Matrix.mulVec_mulVec]
    rw [hmul, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : d_A + d_V ≤ j.val
    · simp only [quotStepMat, quotCoord, hi, hj, and_self, ↓reduceIte]
    · have hj_lt : j.val < d_A + d_V := by omega
      have h0 := quot_matrix_zero_below M_mat C_bas C_inv Φ_A Φ_F U_AF V_AF c_AF hcAF_pos
        hΦA_m hΦF_m hprod hbezAF hA_roots hF_roots d_A d_V k_F c_C hd_sum hcC_pos hC_mul
        hbas_A hbas_F hV_inv_mat hi hj_lt
      rw [h0, zero_mul]
      dsimp only [quotStepMat, quotCoord]
      rw [if_neg (by omega), zero_mul]
  · simp only [hi, false_and, ↓reduceIte, mul_zero, zero_add]
    rw [Matrix.mulVec, dotProduct, add_zero]
    symm
    exact Finset.sum_eq_zero fun j _ => by simp [quotStepMat, hi]

private lemma projF_col_decomp {n : ℕ} (M_mat C_bas C_inv : Matrix (Fin n) (Fin n) ℤ)
    (Φ_A Φ_F U_AF V_AF : ℤ[X]) (c_AF : ℕ) (hcAF_pos : 0 < c_AF)
    (hΦA_m : Φ_A.Monic) (hΦF_m : Φ_F.Monic) (hprod : Φ_A * Φ_F = M_mat.charpoly)
    (hbezAF : Φ_A * U_AF + Φ_F * V_AF = Polynomial.C (c_AF : ℤ))
    (hA_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_A = 0 → μ = 0 ∨ μ ^ universalPeriod n = 1)
    (hF_roots : ∀ μ : ℂ, Polynomial.aeval μ Φ_F = 0 → μ ≠ 0 ∧ ∀ m : ℕ, 0 < m → μ ^ m ≠ 1)
    (d_A c_C : ℕ) (_hcC_pos : 0 < c_C)
    (hC_mul : C_bas * C_inv = (c_C : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ))
    (hbas_A : ∀ k : Fin n, k.val < d_A → VerifiersB.intPolyEvalMatVec M_mat Φ_A (fun i => C_bas i k) = 0)
    (hbas_F : ∀ k : Fin n, d_A ≤ k.val → VerifiersB.intPolyEvalMatVec M_mat Φ_F (fun i => C_bas i k) = 0)
    (w : QVec n) :
    (c_C : ℚ) • projF M_mat w =
      ∑ l : Fin n, if d_A ≤ l.val then
        (∑ r0 : Fin n, (C_inv l r0 : ℚ) * w r0) • (fun i => (C_bas i l : ℚ)) else 0 := by
  obtain ⟨hkerA, hkerF⟩ := VerifiersB.ker_phi_eq_subspaceA_F M_mat hcAF_pos hΦA_m hΦF_m hprod
    hbezAF hA_roots hF_roots
  have hcol_decomp : (c_C : ℚ) • w =
      ∑ l : Fin n, (∑ r0 : Fin n, (C_inv l r0 : ℚ) * w r0) • (fun i => (C_bas i l : ℚ)) := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    calc (c_C : ℚ) * w i
        = ∑ r0 : Fin n, ((C_bas * C_inv) i r0 : ℚ) * w r0 := by rw [hC_mul]; simp [Matrix.one_apply]
      _ = ∑ r0 : Fin n, (∑ l : Fin n, (C_bas i l : ℚ) * (C_inv l r0 : ℚ)) * w r0 :=
            Finset.sum_congr rfl fun r0 _ => by
              rw [Matrix.mul_apply, Int.cast_sum]; congr 1
              exact Finset.sum_congr rfl fun l _ => Int.cast_mul _ _
      _ = ∑ l : Fin n, (∑ r0 : Fin n, (C_inv l r0 : ℚ) * w r0) * (C_bas i l : ℚ) := by
            simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun r0 _ => by ring
  rw [← map_smul, hcol_decomp, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hadd : ∀ v : QVec n, projA M_mat v + projF M_mat v = v := fun v => by
    rw [← LinearMap.add_apply, projA_add_projF M_mat, Module.End.one_apply]
  by_cases hl : d_A ≤ l.val
  · rw [if_pos hl, map_smul]; congr 1
    have hF_mem : (fun i => (C_bas i l : ℚ)) ∈ subspaceF M_mat := by
      rw [← hkerF, LinearMap.mem_ker, ← VerifiersB.intPolyEvalMatVec_eq, hbas_F l hl]; ext i; simp
    have hA0 : projA M_mat (fun i => (C_bas i l : ℚ)) = 0 :=
      (Submodule.disjoint_def.mp (isCompl_A_F M_mat).disjoint) _ (projA_mem M_mat _)
        (by rw [eq_sub_of_add_eq (hadd _)]; exact Submodule.sub_mem _ hF_mem (projF_mem M_mat _))
    simpa [hA0] using hadd (fun i => (C_bas i l : ℚ))
  · rw [if_neg hl, map_smul]
    have hA_mem : (fun i => (C_bas i l : ℚ)) ∈ subspaceA M_mat := by
      rw [← hkerA, LinearMap.mem_ker, ← VerifiersB.intPolyEvalMatVec_eq, hbas_A l (by omega)]; ext i; simp
    have hF0 : projF M_mat (fun i => (C_bas i l : ℚ)) = 0 :=
      (Submodule.disjoint_def.mp (isCompl_A_F M_mat).disjoint.symm) _ (projF_mem M_mat _)
        (by rw [eq_sub_of_add_eq' (hadd _)]; exact Submodule.sub_mem _ hA_mem (projA_mem M_mat _))
    rw [hF0, smul_zero]

private lemma intLastNonneg_iff_last (d c_AF c_C : ℕ) (hcAF : 0 < c_AF) (hcC : 0 < c_C)
    (R_int : ℕ → ℤ) (f_seq : Seq)
    (hR : ∀ m ≤ d, (R_int m : ℚ) = (c_AF : ℚ) * (c_C : ℚ) * f_seq m) :
    intLastNonneg d R_int ↔ 0 ≤ last d f_seq := by
  have hdiff : ∀ k ≤ d, (intForwardDiff R_int k : ℚ) =
      (c_AF : ℚ) * (c_C : ℚ) * (delta^[k] f_seq) 0 := fun k hk => by
    rw [VerifiersB.delta_pow_eq k f_seq 0, Finset.mul_sum]
    dsimp only [intForwardDiff]; push_cast
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [zero_add, hR m ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)).trans hk)]
    ring
  have hc_pos : (0 : ℚ) < (c_AF : ℚ) * (c_C : ℚ) :=
    mul_pos (Nat.cast_pos.mpr hcAF) (Nat.cast_pos.mpr hcC)
  rw [(VerifiersB.last_nonneg_iff_witness d f_seq).1]
  constructor
  · rintro (hz | ⟨k, hk, hpos, hmax⟩)
    · left; intro k hk
      have hq := hdiff k hk; rw [hz k hk, Int.cast_zero] at hq
      exact (mul_eq_zero.mp hq.symm).resolve_left hc_pos.ne'
    · right; refine ⟨k, hk, ?_, fun m hm1 hm2 => ?_⟩
      · have hq := hdiff k hk
        exact (mul_pos_iff_of_pos_left hc_pos).mp (by rw [← hq]; exact_mod_cast hpos)
      · have hq := hdiff m hm2; rw [hmax m hm1 hm2, Int.cast_zero] at hq
        exact (mul_eq_zero.mp hq.symm).resolve_left hc_pos.ne'
  · rintro (hz | ⟨k, hk, hpos, hmax⟩)
    · left; intro k hk
      exact Int.cast_injective (α := ℚ) (by rw [hdiff k hk, hz k hk, mul_zero, Int.cast_zero])
    · right; refine ⟨k, hk, ?_, fun m hm1 hm2 => ?_⟩
      · exact_mod_cast (by rw [hdiff k hk]; exact mul_pos hc_pos hpos : (0 : ℚ) < (intForwardDiff R_int k : ℚ))
      · exact Int.cast_injective (α := ℚ) (by rw [hdiff m hm2, hmax m hm1 hm2, mul_zero, Int.cast_zero])

private lemma intScaledResidual_eq {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (hAlg : C.AlgValid P) (j : Fin r) (hj : C.σ_isE j = false)
    (z d w_A : Vec n)
    (hw_A : (fun i => (w_A i : ℚ)) = (C.c_AF : ℚ) • projA C.M_mat (fun i => (z i : ℚ))) :
    (intScaledResidual P C j d (quotCoord C.C_inv C.d_A C.d_V z) w_A : ℚ) =
      (C.c_AF : ℚ) * (C.c_C : ℚ) *
        (((fun i => (VerifiersB.certGuardRow P C.M_mat j i : ℚ)) ⬝ᵥ (fun i => (z i : ℚ))) -
          ((P.rhs j - P.lhs j (0, d) : ℤ) : ℚ)) := by
  obtain ⟨_, _, hcAF_pos, hbezAF, _, _, hcC_pos, hC_mul, hbas_A, hbas_F, _, _, _, hrows_spec⟩ :=
    hAlg.2.2.2.2.2.2
  have ⟨hA_roots, hF_roots⟩ := algValid_roots P C hAlg
  have hZ_ann := hrows_spec j; rw [if_pos hj] at hZ_ann
  let G_Q : QVec n := fun i => (VerifiersB.certGuardRow P C.M_mat j i : ℚ)
  let z_Q_rat : QVec n := fun i => (z i : ℚ)
  have hsplit : z_Q_rat = projA C.M_mat z_Q_rat + projF C.M_mat z_Q_rat := by
    rw [← LinearMap.add_apply, projA_add_projF C.M_mat, Module.End.one_apply]
  have hA_term : (C.c_AF : ℚ) * (C.c_C : ℚ) * (G_Q ⬝ᵥ projA C.M_mat z_Q_rat) =
      (C.c_C : ℚ) * ∑ i : Fin n, (VerifiersB.certGuardRow P C.M_mat j i : ℚ) * (w_A i : ℚ) := by
    have hdot : G_Q ⬝ᵥ (fun i => (w_A i : ℚ)) = (C.c_AF : ℚ) * (G_Q ⬝ᵥ projA C.M_mat z_Q_rat) := by
      rw [hw_A, dotProduct_smul, smul_eq_mul]
    rw [mul_comm (C.c_AF : ℚ) (C.c_C : ℚ), mul_assoc, ← hdot]; rfl
  have hF_term : (C.c_AF : ℚ) * (C.c_C : ℚ) * (G_Q ⬝ᵥ projF C.M_mat z_Q_rat) =
      (C.c_AF : ℚ) * ∑ l : Fin n, if C.d_A + C.d_V ≤ l.val then
        (∑ i : Fin n, (VerifiersB.certGuardRow P C.M_mat j i : ℚ) * (C.C_bas i l : ℚ)) *
          (quotCoord C.C_inv C.d_A C.d_V z l : ℚ) else 0 := by
    have hpf := projF_col_decomp C.M_mat C.C_bas C.C_inv C.Φ_A C.Φ_F C.U_AF C.V_AF C.c_AF
      hcAF_pos hAlg.2.1 hAlg.2.2.1 hAlg.2.2.2.2.1 hbezAF hA_roots hF_roots C.d_A C.c_C
      hcC_pos hC_mul hbas_A hbas_F z_Q_rat
    rw [mul_assoc]; congr 1
    have h1 : (C.c_C : ℚ) * (G_Q ⬝ᵥ projF C.M_mat z_Q_rat) =
        ∑ l : Fin n, if C.d_A ≤ l.val then
          (∑ r0 : Fin n, (C.C_inv l r0 : ℚ) * z_Q_rat r0) *
            (G_Q ⬝ᵥ fun i => (C.C_bas i l : ℚ)) else 0 := by
      rw [← smul_eq_mul, ← dotProduct_smul, hpf, dotProduct_sum]
      exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp [dotProduct_smul, smul_eq_mul]
    rw [h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    by_cases hl2 : C.d_A + C.d_V ≤ l.val
    · rw [if_pos (by omega : C.d_A ≤ l.val), if_pos hl2, mul_comm]
      congr 1; simp [quotCoord, hl2, Matrix.mulVec, dotProduct, z_Q_rat]
    · rw [if_neg hl2]; split_ifs with hl1
      · have h0q : (G_Q ⬝ᵥ fun i => (C.C_bas i l : ℚ)) = 0 := by
          dsimp only [G_Q, dotProduct]; exact_mod_cast hZ_ann l hl1 (by omega)
        rw [h0q, mul_zero]
      · rfl
  have hB_term : (C.c_AF : ℚ) * (C.c_C : ℚ) * ((P.rhs j - P.lhs j (0, d) : ℤ) : ℚ) =
      (C.c_AF : ℚ) * (C.c_C : ℚ) * ((P.rhs j : ℚ) - ∑ k : Fin n, (P.B j k : ℚ) * (d k : ℚ)) := by
    rw [Rows.lhs_eq]; simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    push_cast; rfl
  have hdot_split : G_Q ⬝ᵥ z_Q_rat = G_Q ⬝ᵥ projA C.M_mat z_Q_rat + G_Q ⬝ᵥ projF C.M_mat z_Q_rat := by
    conv_lhs => rw [hsplit]; exact dotProduct_add _ _ _
  rw [hdot_split]; dsimp only [intScaledResidual]; push_cast
  rw [← hA_term, ← hF_term, ← hB_term]; push_cast; ring

/-! ## Section 4: Soundness (`prop68CertExec_sound`) -/

private lemma replay_periodic_of_cycle {n r : ℕ} (T : Labels.Table n r) (a : Labels.Label n r)
    {s : ℕ} (hs : 0 < s) (hcyc : Labels.Cycle T a s) (t : ℕ) :
    Labels.replay T a t = Labels.replay T a (t % s) := by
  have hadd : ∀ u v, Labels.replay T a (u + v) = Labels.replay T (Labels.replay T a u) v := by
    intro u v
    induction v with
    | zero => rfl
    | succ v ih => rw [← Nat.add_assoc, Labels.replay, ih, Labels.replay]
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases lt_or_ge t s with lt | ge
    · rw [Nat.mod_eq_of_lt lt]
    · have hsub : Labels.replay T a t = Labels.replay T a (t - s) := by
        calc Labels.replay T a t
            = Labels.replay T a (s + (t - s)) := by congr 1; omega
          _ = Labels.replay T (Labels.replay T a s) (t - s) := hadd s (t - s)
          _ = Labels.replay T a (t - s) := by rw [hcyc.1]
      rw [hsub, Nat.mod_eq_sub_mod ge]
      exact ih (t - s) (by omega)

private lemma path_tracks_lookup_replay {n r : ℕ} (P : Rows n r) (hfunc : Labels.Functional P)
    (C : VerifiersB.Prop68Cert n r) (hAlg : C.AlgValid P) (hTight : C.TightValid P)
    {T_len : ℕ} {a_seq : ℕ → Labels.Label n r} {x_seq y_seq : ℕ → Vec n}
    (ha0 : a_seq 0 = C.a_lbl)
    (hstep : ∀ t < T_len,
      P.Step (x_seq t) (y_seq t) ∧
      VerifiersB.labelWithMask P C.M_mat C.tightMask (x_seq t) = a_seq t ∧
      VerifiersB.labelWithMask P C.M_mat C.tightMask (y_seq t) = a_seq (t + 1)) :
    let T_tbl := Labels.lookup P (VerifiersB.matHom C.M_mat)
    (∀ t ≤ T_len, a_seq t = Labels.replay T_tbl C.a_lbl t) ∧
    (∀ t < T_len, T_tbl (Labels.replay T_tbl C.a_lbl t) =
      some (y_seq t - C.M_mat *ᵥ x_seq t, a_seq (t + 1)) ∧
      Labels.offset T_tbl C.a_lbl t = y_seq t - C.M_mat *ᵥ x_seq t) := by
  intro T_tbl
  have hT_eq : ∀ t < T_len,
      T_tbl (a_seq t) = some (y_seq t - C.M_mat *ᵥ x_seq t, a_seq (t + 1)) := by
    intro t ht
    obtain ⟨hst, hx_lbl, hy_lbl⟩ := hstep t ht
    rw [labelWithMask_eq_label P C hAlg hTight] at hx_lbl hy_lbl
    have hlkp := Labels.lookup_correct P (VerifiersB.matHom C.M_mat) hfunc _ _ hst
    rw [hx_lbl, hy_lbl] at hlkp
    exact hlkp
  have ha_eq : ∀ t ≤ T_len, a_seq t = Labels.replay T_tbl C.a_lbl t := by
    intro t ht
    induction t with
    | zero => exact ha0
    | succ t ih =>
      have ht_lt : t < T_len := by omega
      have ih' := ih ht_lt.le
      rw [Labels.replay, ← ih']
      dsimp only
      rw [hT_eq t ht_lt]
      rfl
  refine ⟨ha_eq, fun t ht => ?_⟩
  have h1 := hT_eq t ht
  rw [ha_eq t ht.le] at h1
  refine ⟨h1, ?_⟩
  rw [Labels.offset, h1]
  rfl

private lemma path_tracks_states {n r : ℕ} (P : Rows n r) (C : VerifiersB.Prop68Cert n r)
    (hAlg : C.AlgValid P)
    (d_per : ℕ → Vec n)
    {T_len : ℕ} {z_Q_seq w_A_seq x_seq y_seq : ℕ → Vec n}
    (hz0 : z_Q_seq 0 = quotCoord C.C_inv C.d_A C.d_V C.x_init)
    (hw0 : w_A_seq 0 = matPA C.M_mat C.Φ_F C.V_AF *ᵥ C.x_init)
    (hd_eq : ∀ t < T_len, y_seq t - C.M_mat *ᵥ x_seq t = d_per t)
    (hz_step : ∀ t < T_len, ∀ i : Fin n,
      (C.c_C : ℤ) * z_Q_seq (t + 1) i =
        (quotStepMat C.M_mat C.C_bas C.C_inv C.d_A C.d_V *ᵥ z_Q_seq t) i +
        (C.c_C : ℤ) * quotCoord C.C_inv C.d_A C.d_V (y_seq t - C.M_mat *ᵥ x_seq t) i)
    (hw_step : ∀ t < T_len,
      w_A_seq (t + 1) = C.M_mat *ᵥ w_A_seq t +
        matPA C.M_mat C.Φ_F C.V_AF *ᵥ (y_seq t - C.M_mat *ᵥ x_seq t)) :
    let z_orb := orbit (update (fun i => C.M_mat i)) d_per C.x_init
    (∀ t ≤ T_len, z_Q_seq t = quotCoord C.C_inv C.d_A C.d_V (z_orb t)) ∧
    (∀ t ≤ T_len, (fun i => (w_A_seq t i : ℚ)) =
      (C.c_AF : ℚ) • projA C.M_mat (castOrbit C.M_mat d_per C.x_init t)) := by
  intro z_orb
  obtain ⟨_, _, hcAF_pos, hbezAF, _, hd_sum, hcC_pos, hC_mul, hbas_A, hbas_F, hV_inv_mat, _⟩ :=
    hAlg.2.2.2.2.2.2
  have ⟨hA_roots, hF_roots⟩ := algValid_roots P C hAlg
  obtain ⟨_, hPA_proj⟩ := VerifiersB.projA_PA_eq C.M_mat C.Φ_A C.Φ_F C.U_AF C.V_AF C.c_AF
    hcAF_pos hAlg.2.1 hAlg.2.2.1 hAlg.2.2.2.2.1 hbezAF hA_roots hF_roots
  have hzQ_eq : ∀ t ≤ T_len, z_Q_seq t = quotCoord C.C_inv C.d_A C.d_V (z_orb t) := by
    intro t ht
    induction t with
    | zero => exact hz0
    | succ t ih =>
      have ht_lt : t < T_len := by omega
      have ih' := ih ht_lt.le
      ext i
      have h1 := hz_step t ht_lt i
      rw [ih', hd_eq t ht_lt] at h1
      have h2 := quotCoord_step C.M_mat C.C_bas C.C_inv C.Φ_A C.Φ_F C.U_AF C.V_AF C.c_AF
        hcAF_pos hAlg.2.1 hAlg.2.2.1 hAlg.2.2.2.2.1 hbezAF hA_roots hF_roots
        C.d_A C.d_V C.k_F C.c_C hd_sum hcC_pos hC_mul hbas_A hbas_F hV_inv_mat
        (z_orb t) (d_per t) i
      have hmul_eq : (C.c_C : ℤ) * z_Q_seq (t + 1) i =
          (C.c_C : ℤ) * quotCoord C.C_inv C.d_A C.d_V (z_orb (t + 1)) i := by
        rw [h1, ← h2]
        rfl
      exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr hcC_pos.ne') hmul_eq
  have hwA_eq : ∀ t ≤ T_len, (fun i => (w_A_seq t i : ℚ)) =
      (C.c_AF : ℚ) • projA C.M_mat (castOrbit C.M_mat d_per C.x_init t) := by
    intro t ht
    induction t with
    | zero =>
      rw [hw0, hPA_proj]
      ext i
      simp [matPA, intPM, castOrbit, orbit, Matrix.mulVec, dotProduct]
    | succ t ih =>
      have ht_lt : t < T_len := by omega
      have ih' := ih ht_lt.le
      have horb := castOrbit_is_orbit C.M_mat d_per C.x_init t
      have hstep_A : (C.c_AF : ℚ) • projA C.M_mat (castOrbit C.M_mat d_per C.x_init (t + 1)) =
          T_Q C.M_mat ((C.c_AF : ℚ) • projA C.M_mat (castOrbit C.M_mat d_per C.x_init t)) +
          (C.c_AF : ℚ) • projA C.M_mat (fun i => (d_per t i : ℚ)) := by
        rw [horb, map_add, smul_add, ← Module.End.mul_apply, projA_comm C.M_mat,
          Module.End.mul_apply, map_smul]
      rw [hstep_A, ← ih', hPA_proj, hw_step t ht_lt, hd_eq t ht_lt]
      ext i
      simp [T_Q, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, matPA, intPM]
  exact ⟨hzQ_eq, hwA_eq⟩

theorem prop68CertExec_sound {n r : ℕ} (P : Rows n r) (hfunc : Labels.Functional P)
    (C : VerifiersB.Prop68Cert n r) (hAlg : C.AlgValid P) (hTight : C.TightValid P)
    (hOrb : OrbitValidExec P C) : Nontermination P.Step := by
  let M_hom := VerifiersB.matHom C.M_mat
  let T_tbl := Labels.lookup P M_hom
  let d_per := modForcing (Labels.offset T_tbl C.a_lbl) C.s_per
  obtain ⟨ha_in, hs_pos, hs_vol, ⟨a_seq, z_Q_seq, w_A_seq, x_seq, y_seq,
    ha0, hz0, hw0, hsteps, ha_end, hz_end⟩, hZ_phases⟩ := hOrb
  have htr := path_tracks_lookup_replay P hfunc C hAlg hTight ha0
    (fun t ht => let h := hsteps t ht; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
  have hall_in : ∀ j < C.s_per, Labels.Inside (2 ^ Labels.boxWidth P) (Labels.replay T_tbl C.a_lbl j) := by
    intro j hj
    rw [← htr.1 j hj.le]
    exact (hsteps j hj).2.2.2.2.2.1
  have hcyc : Labels.Cycle T_tbl C.a_lbl C.s_per := by
    refine ⟨(htr.1 C.s_per le_rfl).symm.trans ha_end, fun t ht => ?_⟩
    exact ⟨_, (htr.2 t ht).1⟩
  have hd_per_eq : ∀ {T_len : ℕ} {a_s : ℕ → Labels.Label n r} {x_s y_s : ℕ → Vec n},
      a_s 0 = C.a_lbl →
      (∀ t < T_len, P.Step (x_s t) (y_s t) ∧
        VerifiersB.labelWithMask P C.M_mat C.tightMask (x_s t) = a_s t ∧
        VerifiersB.labelWithMask P C.M_mat C.tightMask (y_s t) = a_s (t + 1)) →
      ∀ t < T_len, y_s t - C.M_mat *ᵥ x_s t = d_per t := by
    intro T_len a_s x_s y_s ha0' hsteps' t ht
    have htr' := path_tracks_lookup_replay P hfunc C hAlg hTight ha0' hsteps'
    rw [← (htr'.2 t ht).2]
    dsimp only [d_per, modForcing, Labels.offset]
    rw [replay_periodic_of_cycle T_tbl C.a_lbl hs_pos hcyc t]
  have hst_cyc := path_tracks_states P C hAlg d_per hz0 hw0
    (hd_per_eq ha0 (fun t ht => let h := hsteps t ht; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩))
    (fun t ht => (hsteps t ht).2.2.2.2.2.2.2.2.2.2.2.1)
    (fun t ht => (hsteps t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2)
  have hquot_eq : quotCoord C.C_inv C.d_A C.d_V (orbit (update (fun i => C.M_mat i)) d_per C.x_init C.s_per) =
      quotCoord C.C_inv C.d_A C.d_V (orbit (update (fun i => C.M_mat i)) d_per C.x_init 0) := by
    rw [← hst_cyc.1 C.s_per le_rfl, hz_end]
    rfl
  obtain ⟨_, _, hcAF_pos, hbezAF, _, hd_sum, hcC_pos, hC_mul, hbas_A, hbas_F, _⟩ :=
    hAlg.2.2.2.2.2.2
  have ⟨hA_roots, hF_roots⟩ := algValid_roots P C hAlg
  obtain ⟨B, _, hB_repr, _⟩ := VerifiersB.adapted_basis_quotient C.M_mat C.Φ_A C.Φ_F C.U_AF C.V_AF
    C.c_AF hcAF_pos hAlg.2.1 hAlg.2.2.1 hAlg.2.2.2.2.1 hbezAF hA_roots hF_roots
    C.d_A C.d_V C.k_F C.C_bas C.C_inv C.c_C hd_sum hcC_pos hC_mul hbas_A hbas_F
  let V_sub : Submodule ℚ (QVec n) :=
    Submodule.span ℚ (Set.range fun k : Fin C.d_V => fun i =>
      (if hk : C.d_A + k.val < n then (C.C_bas i ⟨C.d_A + k.val, hk⟩ : ℚ) else 0))
  have hclose : R_proj C.M_mat V_sub (castOrbit C.M_mat d_per C.x_init C.s_per) =
      R_proj C.M_mat V_sub (castOrbit C.M_mat d_per C.x_init 0) := by
    apply B.repr.injective; ext l; rw [hB_repr, hB_repr]; congr 1
    have hi : C.d_A + C.d_V ≤ (⟨C.d_A + C.d_V + l.val, by omega⟩ : Fin n).val := by dsimp; omega
    have hq := congrFun hquot_eq ⟨C.d_A + C.d_V + l.val, by omega⟩
    simp only [quotCoord, hi, ↓reduceIte] at hq
    simpa [castOrbit, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] using
      congrArg (Int.cast : ℤ → ℚ) hq
  have hZ_res : ∀ j : Fin r, C.σ_isE j = false →
      ∀ b_phase : Fin (C.s_per * universalPeriod n),
        0 ≤ last n (phase n b_phase
          (SLC.Concise.Differences.residual (castOrbit C.M_mat d_per C.x_init)
            (dotLin (guardRows P M_hom j)) (guardThresholds P d_per j))) := by
    intro j hj b_phase
    obtain ⟨a_s, z_s, w_s, x_s, y_s, ha0', hz0', hw0', hsteps', hlast⟩ :=
      hZ_phases j hj b_phase.val b_phase.isLt
    let q := C.s_per * universalPeriod n
    let T_len := b_phase.val + (2 * n + 1) * q + 1
    have hd_s := hd_per_eq ha0' (fun t ht => let h := hsteps' t ht; ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)
    have hst_s := path_tracks_states P C hAlg d_per hz0' hw0' hd_s
      (fun t ht => (hsteps' t ht).2.2.2.2.2.2.2.2.2.2.2.1)
      (fun t ht => (hsteps' t ht).2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    let f_seq : Seq := phase n b_phase
      (SLC.Concise.Differences.residual (castOrbit C.M_mat d_per C.x_init)
        (dotLin (guardRows P M_hom j)) (guardThresholds P d_per j))
    let R_int : ℕ → ℤ := fun m =>
      let tm := b_phase.val + (n + 1 + m) * q
      intScaledResidual P C j (y_s tm - C.M_mat *ᵥ x_s tm) (z_s tm) (w_s tm)
    have hR_eq : ∀ m ≤ n, (R_int m : ℚ) = (C.c_AF : ℚ) * (C.c_C : ℚ) * f_seq m := fun m hm => by
      let tm := b_phase.val + (n + 1 + m) * q
      have htm_lt : tm < T_len := by
        have : (n + 1 + m) * q ≤ (2 * n + 1) * q := Nat.mul_le_mul_right q (by omega)
        dsimp only [tm, T_len]; omega
      have h1 := intScaledResidual_eq P C hAlg j hj
        (orbit (update (fun i => C.M_mat i)) d_per C.x_init tm) (d_per tm) (w_s tm) (hst_s.2 tm htm_lt.le)
      dsimp only [R_int]
      rw [hst_s.1 tm htm_lt.le, hd_s tm htm_lt, h1]
      dsimp only [f_seq, phase, SLC.Concise.Differences.residual, dotLin, LinearMap.coe_mk, AddHom.coe_mk]
      rw [show b_phase.val + q * (n + 1 + m) = tm by dsimp [tm]; ring,
        show guardRows P M_hom j = fun i => (VerifiersB.certGuardRow P C.M_mat j i : ℚ) from
          funext fun i => VerifiersB.guardRows_matHom_eq P C.M_mat j i]
      rfl
    exact (intLastNonneg_iff_last n C.c_AF C.c_C hcAF_pos hcC_pos R_int f_seq hR_eq).mp hlast
  have hOrb_orig : C.OrbitValid P :=
    ⟨ha_in, hs_pos, hs_vol, hall_in, hcyc, hclose, hZ_res⟩
  exact VerifiersB.prop68Cert_sound P C hAlg hOrb_orig

/-! ## Section 5: Completeness (`orbitValid_implies_orbitValidExec`, `prop68CertExec_complete`, `nontermination_iff_exists_prop68CertExec`) -/

private lemma natAbs_mulVec_le {n L B_A B_v : ℕ} (hn_L : n ≤ L)
    {A : Matrix (Fin n) (Fin n) ℤ} {v : Vec n}
    (hA : ∀ i j, (A i j).natAbs ≤ B_A) (hv : ∀ j, (v j).natAbs ≤ B_v) (i : Fin n) :
    ((A *ᵥ v) i).natAbs ≤ 2 ^ L * (B_A * B_v) := by
  rw [Matrix.mulVec, dotProduct]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ j : Fin n, (A i j * v j).natAbs
      ≤ ∑ _j : Fin n, B_A * B_v := Finset.sum_le_sum fun j _ => by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hA i j) (hv j)
    _ = n * (B_A * B_v) := by simp
    _ ≤ 2 ^ L * (B_A * B_v) := Nat.mul_le_mul_right _ (hn_L.trans Nat.lt_two_pow_self.le)

private lemma natAbs_matMul_le {n L B_A B_B : ℕ} (hn_L : n ≤ L)
    {A B : Matrix (Fin n) (Fin n) ℤ}
    (hA : ∀ i j, (A i j).natAbs ≤ B_A) (hB : ∀ i j, (B i j).natAbs ≤ B_B) (i j : Fin n) :
    ((A * B) i j).natAbs ≤ 2 ^ L * (B_A * B_B) := by
  rw [Matrix.mul_apply]
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc ∑ c : Fin n, (A i c * B c j).natAbs
      ≤ ∑ _c : Fin n, B_A * B_B := Finset.sum_le_sum fun c _ => by
          rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hA i c) (hB c j)
    _ = n * (B_A * B_B) := by simp
    _ ≤ 2 ^ L * (B_A * B_B) := Nat.mul_le_mul_right _ (hn_L.trans Nat.lt_two_pow_self.le)

private lemma fitsVec_of_mem_points {w n : ℕ} {x : Vec n} (hx : x ∈ Labels.points w n) :
    Labels.FitsVec w x := by
  induction n with
  | zero => intro i; exact i.elim0
  | succ d ih =>
    rw [Labels.points, List.mem_flatMap] at hx
    obtain ⟨j, hj, hx'⟩ := hx; rw [List.mem_map] at hx'; obtain ⟨x', hx', rfl⟩ := hx'
    have hj_lt : j < 2 * 2 ^ w + 1 := List.mem_range.mp hj
    intro i; cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, Labels.Small, abs_le]
      have hjz : (j : ℤ) ≤ 2 * (2 : ℤ) ^ w := by exact_mod_cast (by omega : j ≤ 2 * 2 ^ w)
      constructor <;> linarith
    | succ i => rw [Fin.cons_succ]; exact ih hx' i

private lemma sizeBound_le_edgeWitnessWidthPoly {n r : ℕ} (P : Rows n r)
    {h : Labels.Label n r} (hin : Labels.Inside (2 ^ Labels.boxWidth P) h) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    Labels.sizeBound n r (Labels.inputBits P) (matrixWidthPoly.eval L) (Labels.labelBits h) ≤
      edgeWitnessWidthPoly.eval L := by
  set L := (Decision.encodePackedRows ⟨n, r, P⟩).length
  change Labels.sizeBound n r (Labels.inputBits P) (matrixWidthPoly.eval L) (Labels.labelBits h) ≤
    edgeWitnessWidthPoly.eval L
  have hconv := Decision.encodePackedRows_converse_bounds P
  have hn : n ≤ L := hconv.1; have hr : r ≤ L := hconv.2.1
  have hguess := labels_guess_polyBounded P
  have hb : Labels.inputBits P ≤ inputBitsPoly.eval L := hguess.1
  have hbox : Labels.boxWidth P ≤ boxWidthPoly.eval L := hguess.2.2.1
  have hlab : Labels.labelBits h ≤ labelGuessPoly.eval L := (Labels.bits_le hin).trans (by
    simp only [labelGuessPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    exact Nat.mul_le_mul hn (Nat.mul_le_mul hr (Nat.add_le_add_right hbox 1)))
  have hmag : Labels.magnitude n (Labels.inputBits P) (matrixWidthPoly.eval L)
      (Labels.labelBits h) ≤ magnitudePoly.eval L := by
    unfold Labels.magnitude Labels.growth magnitudePoly
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hmul : n * (matrixWidthPoly.eval L + n) ≤ L * (matrixWidthPoly.eval L + L) :=
      Nat.mul_le_mul hn (Nat.add_le_add le_rfl hn)
    omega
  have hrho : r + n * (r * 2) ≤ L + L * (L * 2) :=
    Nat.add_le_add hr (Nat.mul_le_mul hn (Nat.mul_le_mul_right 2 hr))
  unfold Labels.sizeBound IntegerHull.Box.edgeBits IntegerHull.Box.rayExponent
    edgeWitnessWidthPoly edgeBitsPoly rayExponentPoly
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  have hray : (1 + (4 * n + 1) + Labels.magnitude n (Labels.inputBits P)
      (matrixWidthPoly.eval L) (Labels.labelBits h)) * (4 * n + 1) ≤
      (1 + (4 * L + 1) + magnitudePoly.eval L) * (4 * L + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 4 hn) le_rfl) hrho) hray

private lemma lookup_some_bounded_witness {n r : ℕ} (P : Rows n r) (hfunc : Labels.Functional P)
    (C : VerifiersB.Prop68Cert n r) (hBnd : C.Bounded P)
    {h : Labels.Label n r} (hin : Labels.Inside (2 ^ Labels.boxWidth P) h)
    {p : Vec n × Labels.Label n r}
    (hlkp : Labels.lookup P (VerifiersB.matHom C.M_mat) h = some p) :
    let L := (Decision.encodePackedRows ⟨n, r, P⟩).length
    ∃ x y : Vec n,
      (∀ i, (x i).natAbs ≤ 2 ^ edgeWitnessWidthPoly.eval L) ∧
      (∀ i, (y i).natAbs ≤ 2 ^ edgeWitnessWidthPoly.eval L) ∧
      P.Step x y ∧
      Labels.label P (VerifiersB.matHom C.M_mat) x = h ∧
      Labels.label P (VerifiersB.matHom C.M_mat) y = p.2 ∧
      y - C.M_mat *ᵥ x = p.1 := by
  intro L
  let M_hom := VerifiersB.matHom C.M_mat
  have hM_size : Labels.MatrixSize M_hom (matrixWidthPoly.eval L) := fun i j => by
    rw [Labels.small_iff]
    change (M_hom (Rows.unitVec j) i).natAbs ≤ 2 ^ matrixWidthPoly.eval L
    rw [VerifiersB.matHom_unitVec]; exact hBnd.1 i j
  have hex : ∃ a : Vec n × Vec n, P.Step a.1 a.2 ∧ Labels.label P M_hom a.1 = h := by
    by_contra hnot; dsimp only [Labels.lookup] at hlkp; rw [dif_neg hnot] at hlkp; cases hlkp
  obtain ⟨a0, ha0_step, ha0_lab⟩ := hex
  have hsb := sizeBound_le_edgeWitnessWidthPoly P hin
  let w := Labels.sizeBound n r (Labels.inputBits P) (matrixWidthPoly.eval L) (Labels.labelBits h)
  obtain ⟨⟨x, y⟩, hrep⟩ := Labels.representative_complete P M_hom (Labels.input_height P) hM_size ha0_step ha0_lab
  have hsound := Labels.representative_sound P M_hom (Labels.input_height P) hM_size hrep
  have hmem : (x, y) ∈ Labels.candidates n w := List.mem_of_find?_eq_some hrep
  rw [Labels.candidates, List.mem_flatMap] at hmem
  obtain ⟨x', hx', hmem'⟩ := hmem; rw [List.mem_map] at hmem'; obtain ⟨y', hy', heq_xy⟩ := hmem'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq_xy
  have hx_bd : ∀ i, (x' i).natAbs ≤ 2 ^ edgeWitnessWidthPoly.eval L := fun i =>
    (Labels.small_iff.mp (fitsVec_of_mem_points hx' i)).trans (Nat.pow_le_pow_right (by decide) hsb)
  have hy_bd : ∀ i, (y' i).natAbs ≤ 2 ^ edgeWitnessWidthPoly.eval L := fun i =>
    (Labels.small_iff.mp (fitsVec_of_mem_points hy' i)).trans (Nat.pow_le_pow_right (by decide) hsb)
  have hlkp_xy := Labels.lookup_correct P M_hom hfunc x' y' hsound.1
  rw [hsound.2, hlkp, Option.some.injEq] at hlkp_xy
  obtain ⟨hd_eq, hy_eq⟩ := Prod.mk.inj hlkp_xy
  exact ⟨x', y', hx_bd, hy_bd, hsound.1, hsound.2, hy_eq.symm, hd_eq.symm⟩

theorem orbitValid_implies_orbitValidExec {n r : ℕ} (P : Rows n r) (hfunc : Labels.Functional P)
    (C : VerifiersB.Prop68Cert n r) (hBnd : C.Bounded P) (hAlg : C.AlgValid P)
    (hTight : C.TightValid P) (hOrb : C.OrbitValid P) :
    OrbitValidExec P C := by
  classical
  set L := (Decision.encodePackedRows ⟨n, r, P⟩).length
  set W := VerifiersB.certMainWidthPoly.eval L
  set M_W := matrixWidthPoly.eval L
  have hconv := Decision.encodePackedRows_converse_bounds P
  have hn_L : n ≤ L := hconv.1
  have hL_pos : 1 ≤ L := VerifiersB.encodePackedRows_length_pos P
  have hBnd' := hBnd
  obtain ⟨hM_bd, _, _, _, _, hs_len, hΦA_deg, hΦA_c, hΦF_deg, hΦF_c, _, _, _, hVAF_deg, hVAF_c,
    _, _, _, hd_sum, hCbas_bd, hCinv_bd, hcC_pos, hcC_bd, _, _, _, hx_init_bd⟩ := hBnd'
  have hAlg' := hAlg
  obtain ⟨_, hΦA_m, hΦF_m, _, hprod_χ, _, _, _, hcAF_pos, hbezAF, _, _, _, hC_mul,
    hbas_A, hbas_F, hV_inv_mat, _, _, hrows_spec⟩ := hAlg'
  have ⟨hA_roots, hF_roots⟩ := algValid_roots P C hAlg
  obtain ⟨ha_in, hs_pos, hs_vol, hall_in, hcyc, hclose, hZ_res⟩ := hOrb
  let M_hom := VerifiersB.matHom C.M_mat
  let T_tbl := Labels.lookup P M_hom
  let d_per := modForcing (Labels.offset T_tbl C.a_lbl) C.s_per
  have hd_per_per : ∀ t, d_per (t + C.s_per) = d_per t := fun t => by
    dsimp only [d_per, modForcing]; rw [Nat.add_mod_right]
  have ha_mod_in : ∀ t, Labels.Inside (2 ^ Labels.boxWidth P) (Labels.replay T_tbl C.a_lbl t) := by
    intro t
    rw [replay_periodic_of_cycle T_tbl C.a_lbl hs_pos hcyc t]
    exact hall_in (t % C.s_per) (Nat.mod_lt t hs_pos)
  have hstep_wit : ∀ t : ℕ, ∃ x y : Vec n,
      (∀ i, (x i).natAbs ≤ 2 ^ edgeWitnessWidthPoly.eval L) ∧
      (∀ i, (y i).natAbs ≤ 2 ^ edgeWitnessWidthPoly.eval L) ∧
      P.Step x y ∧
      VerifiersB.labelWithMask P C.M_mat C.tightMask x = Labels.replay T_tbl C.a_lbl t ∧
      VerifiersB.labelWithMask P C.M_mat C.tightMask y = Labels.replay T_tbl C.a_lbl (t + 1) ∧
      y - C.M_mat *ᵥ x = d_per t := by
    intro t
    have hrep_mod := replay_periodic_of_cycle T_tbl C.a_lbl hs_pos hcyc t
    have hm_lt : t % C.s_per < C.s_per := Nat.mod_lt t hs_pos
    obtain ⟨p, hp⟩ := hcyc.2 (t % C.s_per) hm_lt
    rw [← hrep_mod] at hp
    change T_tbl (Labels.replay T_tbl C.a_lbl t) = some p at hp
    obtain ⟨x, y, hx_bd, hy_bd, hst, hx_lbl, hy_lbl, hd_xy⟩ :=
      lookup_some_bounded_witness P hfunc C hBnd (ha_mod_in t) hp
    have hd_t : p.1 = d_per t := by
      dsimp only [d_per, modForcing, Labels.offset]
      rw [← hrep_mod, hp]
      rfl
    have ha_next : p.2 = Labels.replay T_tbl C.a_lbl (t + 1) := by
      rw [Labels.replay]
      dsimp only
      rw [hp]
      rfl
    simp_rw [labelWithMask_eq_label P C hAlg hTight]
    exact ⟨x, y, hx_bd, hy_bd, hst, hx_lbl, hy_lbl.trans ha_next, hd_xy.trans hd_t⟩
  choose x_seq y_seq hx_wit_spec using hstep_wit
  have hd_bd : ∀ t i, (d_per t i).natAbs ≤ 2 ^ dPerWidthPoly.eval L := by
    intro t i
    obtain ⟨hx_bd, hy_bd, _, _, _, hd_xy⟩ := hx_wit_spec t
    rw [← hd_xy, Pi.sub_apply]
    refine (Int.natAbs_sub_le _ _).trans ?_
    have hMx : ((C.M_mat *ᵥ x_seq t) i).natAbs ≤ 2 ^ (L + M_W + edgeWitnessWidthPoly.eval L) :=
      (natAbs_mulVec_le hn_L hM_bd hx_bd i).trans_eq (by rw [← pow_add, ← pow_add]; ring)
    have hy_le : (y_seq t i).natAbs ≤ 2 ^ (L + M_W + edgeWitnessWidthPoly.eval L) :=
      (hy_bd i).trans (Nat.pow_le_pow_right (by decide) (by omega))
    calc (y_seq t i).natAbs + ((C.M_mat *ᵥ x_seq t) i).natAbs
        ≤ 2 ^ (L + M_W + edgeWitnessWidthPoly.eval L) + 2 ^ (L + M_W + edgeWitnessWidthPoly.eval L) :=
          Nat.add_le_add hy_le hMx
      _ = 2 ^ (L + M_W + edgeWitnessWidthPoly.eval L + 1) := by rw [pow_succ]; ring
      _ = 2 ^ dPerWidthPoly.eval L := by
          dsimp only [dPerWidthPoly, M_W]
          simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
  let V_sub : Submodule ℚ (QVec n) :=
    Submodule.span ℚ (Set.range fun k : Fin C.d_V => fun i =>
      (if hk : C.d_A + k.val < n then (C.C_bas i ⟨C.d_A + k.val, hk⟩ : ℚ) else 0))
  obtain ⟨_, hkerF⟩ := VerifiersB.ker_phi_eq_subspaceA_F C.M_mat hcAF_pos hΦA_m hΦF_m hprod_χ
    hbezAF hA_roots hF_roots
  have hVF : V_sub ≤ subspaceF C.M_mat := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    dsimp only
    have hlt : C.d_A + k.val < n := by omega
    have hvec : (fun i => if hk : C.d_A + k.val < n then (C.C_bas i ⟨C.d_A + k.val, hk⟩ : ℚ) else 0) =
        fun i => (C.C_bas i ⟨C.d_A + k.val, hlt⟩ : ℚ) := by ext i; simp [hlt]
    rw [hvec, SetLike.mem_coe, ← hkerF, LinearMap.mem_ker, ← VerifiersB.intPolyEvalMatVec_eq,
      hbas_F ⟨C.d_A + k.val, hlt⟩ (by dsimp; omega)]
    ext i; simp
  have hVinv : ∀ v ∈ V_sub, T_Q C.M_mat v ∈ V_sub := by
    intro v hv
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hv
    rw [Finsupp.sum, map_sum]; refine Submodule.sum_mem _ fun k _ => ?_
    rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    let j_idx : Fin n := ⟨C.d_A + k.val, by omega⟩
    have hj1 : C.d_A ≤ j_idx.val := by simp [j_idx]
    have hj2 : j_idx.val < C.d_A + C.d_V := by simp [j_idx, k.isLt]
    have hmul_col : (C.c_C : ℤ) • (C.M_mat *ᵥ fun r0 => C.C_bas r0 j_idx) =
        C.C_bas *ᵥ (C.C_inv *ᵥ (C.M_mat *ᵥ fun r0 => C.C_bas r0 j_idx)) := by
      rw [Matrix.mulVec_mulVec, hC_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hcoeff_col : ∀ i : Fin n, (C.C_inv *ᵥ (C.M_mat *ᵥ fun r0 => C.C_bas r0 j_idx)) i =
        (C.C_inv * C.M_mat * C.C_bas) i j_idx := fun i => by
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      simp only [Matrix.mulVec, Matrix.mul_apply, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm
    have hsum_V : (C.c_C : ℚ) • T_Q C.M_mat (fun i => if hk : C.d_A + k.val < n then
          (C.C_bas i ⟨C.d_A + k.val, hk⟩ : ℚ) else 0) =
        ∑ m : Fin C.d_V, ((C.C_inv * C.M_mat * C.C_bas) ⟨C.d_A + m.val, by omega⟩ j_idx : ℚ) •
          (fun i => if hk : C.d_A + m.val < n then (C.C_bas i ⟨C.d_A + m.val, hk⟩ : ℚ) else 0) := by
      ext r0
      have hvec_V : (fun a => (C.C_bas a j_idx : ℚ)) = fun i =>
          if hk : C.d_A + k.val < n then (C.C_bas i ⟨C.d_A + k.val, hk⟩ : ℚ) else 0 := by
        ext a; simp [j_idx, show C.d_A + k.val < n by omega]
      have hlhs : ((C.c_C : ℚ) • T_Q C.M_mat (fun a => (C.C_bas a j_idx : ℚ))) r0 =
          ((C.c_C : ℤ) * (C.M_mat *ᵥ fun r1 => C.C_bas r1 j_idx) r0 : ℚ) := by
        simp [T_Q, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      have hr0 : ((C.c_C : ℤ) * (C.M_mat *ᵥ fun r1 => C.C_bas r1 j_idx) r0 : ℚ) =
          ∑ i : Fin n, (C.C_bas r0 i : ℚ) * ((C.C_inv *ᵥ (C.M_mat *ᵥ fun r1 => C.C_bas r1 j_idx)) i : ℚ) := by
        simpa [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] using
          congrArg (Int.cast : ℤ → ℚ) (congrFun hmul_col r0)
      rw [← hvec_V, hlhs, hr0, ← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun i : Fin n => C.d_A ≤ i.val ∧ i.val < C.d_A + C.d_V)]
      have h0 : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ (C.d_A ≤ i.val ∧ i.val < C.d_A + C.d_V)),
          (C.C_bas r0 i : ℚ) * ((C.C_inv *ᵥ (C.M_mat *ᵥ fun r1 => C.C_bas r1 j_idx)) i : ℚ) = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have := (Finset.mem_filter.mp hi).2
          rw [hcoeff_col i, hV_inv_mat i j_idx hj1 hj2 (by omega), Int.cast_zero, mul_zero]
      rw [h0, add_zero, Finset.sum_apply]
      refine Finset.sum_bij (fun i hi => ⟨i.val - C.d_A, by have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun a ha b hb h => Fin.ext (by
          have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2
          have := congrArg Fin.val h; dsimp at *; omega))
        (fun m _ => ⟨⟨C.d_A + m.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩, Fin.ext (by dsimp; omega)⟩)
        (fun i hi => by
          have := (Finset.mem_filter.mp hi).2
          have hfin : (⟨C.d_A + (i.val - C.d_A), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          rw [hcoeff_col i]; simp [Pi.smul_apply, smul_eq_mul, show C.d_A + (i.val - C.d_A) < n by omega, hfin, mul_comm])
    have hcC_ne : (C.c_C : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcC_pos.ne'
    rw [show T_Q C.M_mat (fun i => if hk : C.d_A + k.val < n then (C.C_bas i ⟨C.d_A + k.val, hk⟩ : ℚ) else 0) =
        (C.c_C : ℚ)⁻¹ • ((C.c_C : ℚ) • T_Q C.M_mat (fun i => if hk : C.d_A + k.val < n then
          (C.C_bas i ⟨C.d_A + k.val, hk⟩ : ℚ) else 0)) by rw [smul_smul, inv_mul_cancel₀ hcC_ne, one_smul],
      hsum_V]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun m _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩))
  let d_Q : ℕ → QVec n := fun t i => (d_per t i : ℚ)
  have hd_Q : ∀ t, d_Q (t + C.s_per) = d_Q t := fun t => by ext i; simp [d_Q, hd_per_per t]
  obtain ⟨u, ⟨hu_mem, hu_orb, hu_per⟩, _⟩ := exists_unique_periodic_on_F C.M_mat hs_pos d_Q hd_Q
  have hx_mem : projF C.M_mat (castOrbit C.M_mat d_per C.x_init 0) - u 0 ∈ V_sub :=
    (quotient_closes_iff C.M_mat hVF hVinv hs_pos (castOrbit_is_orbit C.M_mat d_per C.x_init)
      hu_mem hu_orb (by simpa using hu_per 0)).mp hclose
  obtain ⟨B, _, hB_repr, hB_mat⟩ := VerifiersB.adapted_basis_quotient C.M_mat C.Φ_A C.Φ_F
    C.U_AF C.V_AF C.c_AF hcAF_pos hAlg.2.1 hAlg.2.2.1 hprod_χ hbezAF hA_roots hF_roots
    C.d_A C.d_V C.k_F C.C_bas C.C_inv C.c_C hd_sum hcC_pos hC_mul hbas_A hbas_F
  let b_Q := quotMatMaxPoly.eval L; let l_s := periodBitsPoly.eval L
  let u_Q := (Polynomial.X + VerifiersB.certMainWidthPoly + dPerWidthPoly + Polynomial.C 2).eval L
  let p_M := Classical.choose MatveevBounds.matveevWidth_polyBounded
  have hs_le : C.s_per ≤ 2 ^ l_s := (Decision.lt_two_pow_length_encodeNat C.s_per).le.trans
    (Nat.pow_le_pow_right (by decide) hs_len)
  have hQM_bd : ∀ i j : Fin C.k_F,
      (VerifiersB.certQuotMat C.M_mat C.C_bas C.C_inv C.d_A C.d_V C.k_F i j).natAbs ≤ 2 ^ b_Q := fun i j => by
    have h1 : C.d_A + C.d_V + i.val < n := by omega
    have h2 : C.d_A + C.d_V + j.val < n := by omega
    dsimp only [VerifiersB.certQuotMat]; rw [dif_pos h1, dif_pos h2]
    have hCM : ∀ a b, ((C.C_inv * C.M_mat) a b).natAbs ≤ 2 ^ (L + W + M_W) := fun a b =>
      (natAbs_matMul_le hn_L hCinv_bd hM_bd a b).trans_eq (by rw [← pow_add, ← pow_add]; ring)
    refine (natAbs_matMul_le hn_L hCM hCbas_bd ⟨C.d_A + C.d_V + i.val, h1⟩ ⟨C.d_A + C.d_V + j.val, h2⟩).trans_eq ?_
    rw [← pow_add, ← pow_add]; dsimp only [b_Q, quotMatMaxPoly, W, M_W]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; congr 1; ring
  let M_Q : Matrix (Fin C.k_F) (Fin C.k_F) ℚ := LinearMap.toMatrix B B (D_quot C.M_mat V_sub hVinv)
  have hMQ_dvd : M_Q.den ∣ C.c_C := by
    rw [Matrix.den_dvd_iff]; intro i j
    have hij : M_Q i j = (VerifiersB.certQuotMat C.M_mat C.C_bas C.C_inv C.d_A C.d_V C.k_F i j : ℚ) / (C.c_C : ℚ) :=
      hB_mat hVinv i j
    rw [← Rat.num_div_den (M_Q i j)] at hij
    field_simp [Nat.cast_ne_zero.mpr hcC_pos.ne', Nat.cast_ne_zero.mpr (M_Q i j).den_nz] at hij
    have hnum_nat : (M_Q i j).num.natAbs * C.c_C =
        (VerifiersB.certQuotMat C.M_mat C.C_bas C.C_inv C.d_A C.d_V C.k_F i j).natAbs * (M_Q i j).den := by
      have hZ : (M_Q i j).num * (C.c_C : ℤ) =
          VerifiersB.certQuotMat C.M_mat C.C_bas C.C_inv C.d_A C.d_V C.k_F i j * ((M_Q i j).den : ℤ) := by
        exact_mod_cast hij.trans (mul_comm _ _)
      simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hZ
    exact (M_Q i j).reduced.symm.dvd_of_dvd_mul_left ⟨_, by rw [hnum_nat, mul_comm]⟩
  have hMQ_den_le_c : M_Q.den ≤ C.c_C := Nat.le_of_dvd hcC_pos hMQ_dvd
  have hcC_bd' : C.c_C ≤ 2 ^ W := hcC_bd
  have hMQ_den_bd : M_Q.den ≤ 2 ^ b_Q :=
    hMQ_den_le_c.trans (hcC_bd'.trans (Nat.pow_le_pow_right (by decide) (by
      simp only [b_Q, quotMatMaxPoly, W, M_W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      omega)))
  have hMQ_num_bd : ∀ i j : Fin C.k_F, |M_Q.num i j| ≤ (2 ^ b_Q : ℤ) := fun i j => by
    have h1 : (M_Q.num i j : ℚ) = M_Q i j * (M_Q.den : ℚ) :=
      (div_eq_iff (Nat.cast_ne_zero.mpr M_Q.den_ne_zero)).mp (M_Q.num_div_den i j)
    have hij : M_Q i j = (VerifiersB.certQuotMat C.M_mat C.C_bas C.C_inv C.d_A C.d_V C.k_F i j : ℚ) / (C.c_C : ℚ) :=
      hB_mat hVinv i j
    have h2 : |M_Q i j| ≤ (2 ^ b_Q : ℚ) / (C.c_C : ℚ) := by
      rw [hij, abs_div, abs_of_pos (show (0 : ℚ) < C.c_C from Nat.cast_pos.mpr hcC_pos)]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact_mod_cast (by rw [Int.abs_eq_natAbs]; exact_mod_cast hQM_bd i j :
        |(VerifiersB.certQuotMat C.M_mat C.C_bas C.C_inv C.d_A C.d_V C.k_F i j : ℤ)| ≤ ((2 ^ b_Q : ℕ) : ℤ))
    have h3 : |(M_Q.num i j : ℚ)| ≤ (2 ^ b_Q : ℚ) := by
      calc |(M_Q.num i j : ℚ)| = |M_Q i j| * (M_Q.den : ℚ) := by
            rw [h1, abs_mul, abs_of_nonneg (show (0 : ℚ) ≤ (M_Q.den : ℚ) from Nat.cast_nonneg _)]
        _ ≤ ((2 ^ b_Q : ℚ) / (C.c_C : ℚ)) * (C.c_C : ℚ) :=
            mul_le_mul h2 (Nat.cast_le.mpr hMQ_den_le_c) (Nat.cast_nonneg _) (by positivity)
        _ = (2 ^ b_Q : ℚ) := div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hcC_pos.ne')
    exact_mod_cast h3
  have hu_bd : ∀ t (i : Fin C.k_F),
      ‖((B.repr (R_proj C.M_mat V_sub (projF C.M_mat (fun j => (d_per t j : ℚ)))) i : ℚ) : ℂ)‖ ≤
        (2 : ℝ) ^ u_Q := fun t i => by
    have hR_proj : R_proj C.M_mat V_sub (projF C.M_mat (fun j => (d_per t j : ℚ))) =
        R_proj C.M_mat V_sub (fun j => (d_per t j : ℚ)) := by
      have hsub : projF C.M_mat (fun j => (d_per t j : ℚ)) - (fun j => (d_per t j : ℚ)) =
          -projA C.M_mat (fun j => (d_per t j : ℚ)) := by change (projF C.M_mat - 1) _ = _; simp [projF]
      rw [← sub_eq_zero, ← map_sub, hsub, map_neg, neg_eq_zero, ← LinearMap.mem_ker]
      dsimp only [R_proj]; rw [Submodule.ker_mkQ]; exact Submodule.mem_sup_left (projA_mem C.M_mat _)
    rw [hR_proj, hB_repr, Complex.norm_ratCast]; push_cast
    rw [abs_mul, abs_inv, abs_of_pos (Nat.cast_pos.mpr hcC_pos)]
    have hnat : ((C.C_inv *ᵥ d_per t) ⟨C.d_A + C.d_V + i.val, by omega⟩).natAbs ≤
        2 ^ (L + W + dPerWidthPoly.eval L) :=
      (natAbs_mulVec_le hn_L hCinv_bd (hd_bd t) _).trans_eq (by rw [← pow_add, ← pow_add]; ring)
    have h_sum_le : |(∑ r0 : Fin n, (C.C_inv ⟨C.d_A + C.d_V + i.val, by omega⟩ r0 : ℝ) * (d_per t r0 : ℝ))| ≤
        (2 : ℝ) ^ (L + W + dPerWidthPoly.eval L) := by
      have hint : |(C.C_inv *ᵥ d_per t) ⟨C.d_A + C.d_V + i.val, by omega⟩| ≤
          ((2 ^ (L + W + dPerWidthPoly.eval L) : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hnat
      simpa [Matrix.mulVec, dotProduct] using (by exact_mod_cast hint :
        |((C.C_inv *ᵥ d_per t) ⟨C.d_A + C.d_V + i.val, by omega⟩ : ℝ)| ≤ (2 : ℝ) ^ (L + W + dPerWidthPoly.eval L))
    calc (C.c_C : ℝ)⁻¹ * _ ≤ 1 * (2 : ℝ) ^ (L + W + dPerWidthPoly.eval L) :=
          mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast hcC_pos)) h_sum_le (abs_nonneg _) (by positivity)
      _ ≤ (2 : ℝ) ^ u_Q := by
          rw [one_mul]; gcongr; norm_num
          simp only [u_Q, W, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]; omega
  let z_orb := orbit (update (fun i => C.M_mat i)) d_per C.x_init
  let z_Q_seq : ℕ → Vec n := fun t => quotCoord C.C_inv C.d_A C.d_V (z_orb t)
  have hzQ_bd : ∀ t i, (z_Q_seq t i).natAbs ≤ 2 ^ quotStateWidthPoly.eval L := fun t i => by
    dsimp only [z_Q_seq, quotCoord]; split_ifs with hi
    · let l : Fin C.k_F := ⟨i.val - (C.d_A + C.d_V), by omega⟩
      have hl_idx : (⟨C.d_A + C.d_V + l.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [l]; omega)
      have horb_F : ∀ s, projF C.M_mat (castOrbit C.M_mat d_per C.x_init s) - u s =
          (T_Q C.M_mat ^ s) (projF C.M_mat (castOrbit C.M_mat d_per C.x_init 0) - u 0) := fun s => by
        induction s with
        | zero => simp
        | succ s ih =>
          rw [castOrbit_is_orbit C.M_mat d_per C.x_init s, map_add, hu_orb s, pow_succ', Module.End.mul_apply, ← ih]
          have hcomm : projF C.M_mat (T_Q C.M_mat (castOrbit C.M_mat d_per C.x_init s)) =
              T_Q C.M_mat (projF C.M_mat (castOrbit C.M_mat d_per C.x_init s)) :=
            congrArg (fun f : Module.End ℚ (QVec n) => f (castOrbit C.M_mat d_per C.x_init s)) (projF_comm C.M_mat)
          rw [hcomm, map_sub]; dsimp only [d_Q]; abel
      have hpow_V : ∀ s, (T_Q C.M_mat ^ s) (projF C.M_mat (castOrbit C.M_mat d_per C.x_init 0) - u 0) ∈ V_sub := fun s => by
        induction s with
        | zero => simpa using hx_mem
        | succ s ih => rw [pow_succ', Module.End.mul_apply]; exact hVinv _ ih
      have hR_eq : R_proj C.M_mat V_sub (castOrbit C.M_mat d_per C.x_init t) = R_proj C.M_mat V_sub (u t) := by
        rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker]; dsimp only [R_proj]; rw [Submodule.ker_mkQ]
        have hz : castOrbit C.M_mat d_per C.x_init t =
            projA C.M_mat (castOrbit C.M_mat d_per C.x_init t) + projF C.M_mat (castOrbit C.M_mat d_per C.x_init t) := by
          rw [← LinearMap.add_apply, projA_add_projF C.M_mat, Module.End.one_apply]
        rw [show castOrbit C.M_mat d_per C.x_init t - u t = projA C.M_mat (castOrbit C.M_mat d_per C.x_init t) +
            (projF C.M_mat (castOrbit C.M_mat d_per C.x_init t) - u t) by nth_rw 1 [hz]; abel]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (projA_mem C.M_mat _))
          (Submodule.mem_sup_right ((horb_F t).symm ▸ hpow_V t))
      have hrepr_eq : ((C.C_inv *ᵥ z_orb t) i : ℚ) = (C.c_C : ℚ) * B.repr (R_proj C.M_mat V_sub (u t)) l := by
        rw [← hR_eq, hB_repr, hl_idx, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hcC_pos.ne'), one_mul]
        simp [z_orb, castOrbit, Matrix.mulVec, dotProduct]
      have hmat := quotient_periodic_height_log_bound C.M_mat hVF hVinv B hs_pos hs_le hu_orb
        (fun s => congrArg (R_proj C.M_mat V_sub) (hu_per s)) hMQ_den_bd hMQ_num_bd hu_bd t
      have hnorm_l : ‖((B.repr (R_proj C.M_mat V_sub (u t)) l : ℚ) : ℂ)‖ ≤ (2 : ℝ) ^ matveevWidth C.k_F C.k_F b_Q l_s u_Q :=
        (norm_le_pi_norm (fun a : Fin C.k_F => ((B.repr (R_proj C.M_mat V_sub (u t)) a : ℚ) : ℂ)) l).trans (by linarith [hmat])
      rw [Complex.norm_ratCast] at hnorm_l
      have hmono : matveevWidth C.k_F C.k_F b_Q l_s u_Q ≤ p_M.eval (2 * L + b_Q + l_s + u_Q) :=
        ((Classical.choose_spec MatveevBounds.matveevWidth_polyBounded) C.k_F C.k_F b_Q l_s u_Q).trans
          (VerifiersB.poly_nat_mono p_M (by omega))
      have hR_bd : |((C.C_inv *ᵥ z_orb t) i : ℝ)| ≤ (2 : ℝ) ^ quotStateWidthPoly.eval L := by
        rw [(by exact_mod_cast hrepr_eq : ((C.C_inv *ᵥ z_orb t) i : ℝ) =
            (C.c_C : ℝ) * ((B.repr (R_proj C.M_mat V_sub (u t)) l : ℚ) : ℝ)), abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        have hnorm_l' : |((B.repr (R_proj C.M_mat V_sub (u t)) l : ℚ) : ℝ)| ≤ (2 : ℝ) ^ p_M.eval (2 * L + b_Q + l_s + u_Q) :=
          (by exact_mod_cast hnorm_l : |((B.repr (R_proj C.M_mat V_sub (u t)) l : ℚ) : ℝ)| ≤
            (2 : ℝ) ^ matveevWidth C.k_F C.k_F b_Q l_s u_Q).trans (pow_le_pow_right₀ (by norm_num) hmono)
        calc (C.c_C : ℝ) * _ ≤ (2 ^ W : ℝ) * (2 : ℝ) ^ p_M.eval (2 * L + b_Q + l_s + u_Q) :=
              mul_le_mul (by exact_mod_cast hcC_bd) hnorm_l' (abs_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ quotStateWidthPoly.eval L := by
              rw [← pow_add]; dsimp only [quotStateWidthPoly, W, b_Q, l_s, u_Q, p_M]
              simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
      exact_mod_cast (by rw [← Int.abs_eq_natAbs]; exact_mod_cast hR_bd :
        (((C.C_inv *ᵥ z_orb t) i).natAbs : ℤ) ≤ ((2 ^ quotStateWidthPoly.eval L : ℕ) : ℤ))
    · simp
  -- Bound `w_A_seq` over `t + 1 ≤ 2 ^ (l_s + (2 * L^2 + 1)^2 + L + 2)`
  let P_A := matPA C.M_mat C.Φ_F C.V_AF
  let w_A_seq : ℕ → Vec n := fun t =>
    (C.M_mat ^ t * P_A) *ᵥ C.x_init +
    ∑ m ∈ Finset.range t, (C.M_mat ^ (t - 1 - m) * P_A) *ᵥ d_per m
  have hwA_0 : w_A_seq 0 = P_A *ᵥ C.x_init := by simp [w_A_seq]
  have hwA_step : ∀ t, w_A_seq (t + 1) = C.M_mat *ᵥ w_A_seq t + P_A *ᵥ d_per t := by
    intro t
    dsimp only [w_A_seq]
    rw [Matrix.mulVec_add, Matrix.mulVec_sum, Finset.sum_range_succ,
      show t + 1 - 1 - t = 0 by omega, pow_zero, Matrix.one_mul, add_assoc]
    congr 1
    · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, pow_succ']
    · congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm_lt : m < t := Finset.mem_range.mp hm
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ',
        show t - 1 - m + 1 = t + 1 - 1 - m by omega]
  have hpow_M : ∀ (k : ℕ) (a b : Fin n), ((C.M_mat ^ k) a b).natAbs ≤ 2 ^ (k * (L + M_W)) := by
    intro k
    induction k with
    | zero => intro a b; rw [pow_zero, Matrix.one_apply]; split_ifs <;> simp
    | succ k ih =>
      intro a b; rw [pow_succ]
      exact (natAbs_matMul_le hn_L ih hM_bd a b).trans_eq (by rw [← pow_add, ← pow_add]; congr 1; ring)
  have hintPM_bd : ∀ {f : ℤ[X]}, f.natDegree ≤ n → (∀ k, (f.coeff k).natAbs ≤ 2 ^ W) →
      ∀ i j, (intPM C.M_mat f i j).natAbs ≤ 2 ^ (W + L * (L + M_W) + L + 1) := by
    intro f hf_d hf_c i j
    rw [show intPM C.M_mat f i j = ∑ k ∈ Finset.range (f.natDegree + 1), f.coeff k * (C.M_mat ^ k) i j from by
      dsimp only [intPM]; rw [Finset.sum_apply, Finset.sum_apply]; rfl]
    refine (Int.natAbs_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.range (f.natDegree + 1), (f.coeff k * (C.M_mat ^ k) i j).natAbs
        ≤ ∑ _k ∈ Finset.range (f.natDegree + 1), 2 ^ W * 2 ^ (L * (L + M_W)) :=
          Finset.sum_le_sum fun k hk => by
            have hk_le : k ≤ L := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans (hf_d.trans hn_L)
            rw [Int.natAbs_mul]; exact Nat.mul_le_mul (hf_c k)
              ((hpow_M k i j).trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hk_le)))
      _ = (f.natDegree + 1) * (2 ^ W * 2 ^ (L * (L + M_W))) := by simp
      _ ≤ 2 ^ (L + 1) * (2 ^ W * 2 ^ (L * (L + M_W))) :=
          Nat.mul_le_mul_right _ ((Nat.add_le_add_right (hf_d.trans hn_L) 1).trans Nat.lt_two_pow_self.le)
      _ = 2 ^ (W + L * (L + M_W) + L + 1) := by rw [← pow_add, ← pow_add]; congr 1; ring
  have hPA_bd : ∀ i j, (P_A i j).natAbs ≤ 2 ^ projAMatWidthPoly.eval L := fun i j => by
    refine (natAbs_matMul_le hn_L (hintPM_bd hΦF_deg hΦF_c) (hintPM_bd hVAF_deg hVAF_c) i j).trans_eq ?_
    rw [← pow_add, ← pow_add]; dsimp only [projAMatWidthPoly, W, M_W]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    congr 1; ring
  have hPA_ann : Polynomial.aeval C.M_mat C.Φ_A * P_A = 0 :=
    (VerifiersB.projA_PA_eq C.M_mat C.Φ_A C.Φ_F C.U_AF C.V_AF C.c_AF hcAF_pos
      hΦA_m hΦF_m hprod_χ hbezAF hA_roots hF_roots).1
  have hA_norm1 : ∀ μ : ℂ, Polynomial.aeval μ C.Φ_A = 0 → ‖μ‖ ≤ 1 := fun μ hμ => by
    rcases hA_roots μ hμ with rfl | hpow
    · simp
    · have h1 := congrArg norm hpow; rw [norm_pow, norm_one] at h1
      by_contra hgt; push Not at hgt
      linarith [one_lt_pow₀ hgt (universalPeriod_pos n).ne']
  let T_exp := horizonExpPoly.eval L
  let powW := (VerifiersB.powOnAPoly.comp
    (Polynomial.C 2 * Polynomial.X + matrixWidthPoly + projAMatWidthPoly)).eval L
  have hMpow_PA_bd : ∀ k i j, ((C.M_mat ^ k * P_A) i j).natAbs ≤ 2 ^ powW * (k + 1) ^ n := fun k i j => by
    refine (VerifiersB.pow_on_A_matrix_bound hΦA_m hΦA_deg hA_norm1 hM_bd hPA_bd hPA_ann k i j).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ?_))
    change VerifiersB.powOnAPoly.eval (n + n + M_W + projAMatWidthPoly.eval L) ≤ powW
    dsimp only [powW]; rw [Polynomial.eval_comp]
    refine VerifiersB.poly_nat_mono VerifiersB.powOnAPoly ?_
    simp only [M_W, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; omega
  have hwA_bd : ∀ t : ℕ, t + 1 ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2) →
      ∀ i, (w_A_seq t i).natAbs ≤ 2 ^ aStateWidthPoly.eval L := by
    intro t ht i
    have hT_exp_eq : T_exp = l_s + (2 * L ^ 2 + 1) ^ 2 + 4 := by
      simp only [T_exp, horizonExpPoly, l_s, Polynomial.eval_add, Polynomial.eval_pow,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have hpow_t : ∀ k ≤ t, (k + 1) ^ n ≤ 2 ^ (L * T_exp + L ^ 2) := fun k hk => by
      calc (k + 1) ^ n ≤ (t + 1) ^ n := Nat.pow_le_pow_left (by omega) n
        _ ≤ (2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2)) ^ n := Nat.pow_le_pow_left ht n
        _ = 2 ^ (n * (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2)) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ (L * (T_exp + L)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hn_L (by omega))
        _ = 2 ^ (L * T_exp + L ^ 2) := by congr 1; ring
    have hterm1 : (((C.M_mat ^ t * P_A) *ᵥ C.x_init) i).natAbs ≤ 2 ^ (L + powW + L * T_exp + L ^ 2 + W) :=
      (natAbs_mulVec_le hn_L (fun r0 c0 => (hMpow_PA_bd t r0 c0).trans
        (Nat.mul_le_mul_left _ (hpow_t t le_rfl))) hx_init_bd i).trans_eq
        (by rw [← pow_add, ← pow_add, ← pow_add]; ring)
    have hterm2 : (∑ m ∈ Finset.range t, ((C.M_mat ^ (t - 1 - m) * P_A) *ᵥ d_per m) i).natAbs ≤
        2 ^ (T_exp + 2 * L + powW + L * T_exp + L ^ 2 + dPerWidthPoly.eval L) := by
      refine (Int.natAbs_sum_le _ _).trans ?_
      calc ∑ m ∈ Finset.range t, (((C.M_mat ^ (t - 1 - m) * P_A) *ᵥ d_per m) i).natAbs
          ≤ ∑ _m ∈ Finset.range t, 2 ^ (L + powW + L * T_exp + L ^ 2 + dPerWidthPoly.eval L) :=
            Finset.sum_le_sum fun m hm =>
              have hm_t : m < t := Finset.mem_range.mp hm
              (natAbs_mulVec_le hn_L (fun r0 c0 => (hMpow_PA_bd (t - 1 - m) r0 c0).trans
                (Nat.mul_le_mul_left _ (hpow_t (t - 1 - m) (by omega)))) (hd_bd m) i).trans_eq
                (by rw [← pow_add, ← pow_add, ← pow_add]; ring)
        _ = t * 2 ^ (L + powW + L * T_exp + L ^ 2 + dPerWidthPoly.eval L) := by simp
        _ ≤ 2 ^ (T_exp + L) * 2 ^ (L + powW + L * T_exp + L ^ 2 + dPerWidthPoly.eval L) :=
            Nat.mul_le_mul_right _ ((by omega : t ≤ t + 1).trans (ht.trans (Nat.pow_le_pow_right (by decide) (by omega))))
        _ = 2 ^ (T_exp + 2 * L + powW + L * T_exp + L ^ 2 + dPerWidthPoly.eval L) := by
            rw [← pow_add]; congr 1; ring
    let E_max := T_exp + 2 * L + powW + L * T_exp + L ^ 2 + W + dPerWidthPoly.eval L
    have hE_eq : E_max + 1 = aStateWidthPoly.eval L := by
      dsimp only [E_max, aStateWidthPoly, T_exp, powW, W]
      simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    dsimp only [w_A_seq]; rw [Pi.add_apply, Finset.sum_apply]
    refine (Int.natAbs_add_le _ _).trans ?_
    calc _ ≤ 2 ^ E_max + 2 ^ E_max := Nat.add_le_add
          (hterm1.trans (Nat.pow_le_pow_right (by decide) (by omega)))
          (hterm2.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      _ = 2 ^ (E_max + 1) := by rw [pow_succ]; ring
      _ = 2 ^ aStateWidthPoly.eval L := by rw [hE_eq]
  -- Assemble `OrbitStepExec` on any horizon `T_len` with `T_len + 1 ≤ 2 ^ (l_s + (2 * L^2 + 1)^2 + L + 2)`
  have horbit_steps : ∀ T_len : ℕ, T_len + 1 ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2) →
      ∀ t < T_len, OrbitStepExec P C (Labels.replay T_tbl C.a_lbl t) (z_Q_seq t) (w_A_seq t)
        (x_seq t) (y_seq t) (Labels.replay T_tbl C.a_lbl (t + 1)) (z_Q_seq (t + 1)) (w_A_seq (t + 1)) := by
    intro T_len hT_len t ht
    obtain ⟨hx_bd, hy_bd, hst, hx_lbl, hy_lbl, hd_xy⟩ := hx_wit_spec t
    have hz_step : ∀ i : Fin n, (C.c_C : ℤ) * z_Q_seq (t + 1) i =
        (quotStepMat C.M_mat C.C_bas C.C_inv C.d_A C.d_V *ᵥ z_Q_seq t) i +
        (C.c_C : ℤ) * quotCoord C.C_inv C.d_A C.d_V (y_seq t - C.M_mat *ᵥ x_seq t) i := by
      intro i
      rw [hd_xy]
      exact quotCoord_step C.M_mat C.C_bas C.C_inv C.Φ_A C.Φ_F C.U_AF C.V_AF C.c_AF hcAF_pos
        hAlg.2.1 hAlg.2.2.1 hprod_χ hbezAF hA_roots hF_roots C.d_A C.d_V C.k_F C.c_C hd_sum
        hcC_pos hC_mul hbas_A hbas_F hV_inv_mat (z_orb t) (d_per t) i
    refine ⟨hx_bd, hy_bd, hst, hx_lbl, hy_lbl, ha_mod_in t, ha_mod_in (t + 1),
      hzQ_bd t, hzQ_bd (t + 1),
      fun i hi => by simp [z_Q_seq, quotCoord, show ¬ C.d_A + C.d_V ≤ i.val by omega],
      fun i hi => by simp [z_Q_seq, quotCoord, show ¬ C.d_A + C.d_V ≤ i.val by omega],
      hz_step,
      hwA_bd t (by omega), hwA_bd (t + 1) (by omega),
      by rw [hd_xy]; exact hwA_step t⟩
  let q := C.s_per * universalPeriod n
  have hq_le : q ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2) :=
    Nat.mul_le_mul hs_le (VerifiersB.universalPeriod_le hn_L hL_pos) |>.trans_eq (pow_add _ _ _).symm
  have hs_per_bd : C.s_per + 1 ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2) := by
    have hq_pos : 0 < q := Nat.mul_pos hs_pos (universalPeriod_pos n)
    have hcs_le : C.s_per ≤ q := Nat.le_mul_of_pos_right C.s_per (universalPeriod_pos n)
    have h2 : 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2) + 1 ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2) := by
      have hp : 1 ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2) := Nat.one_le_pow _ _ (by decide)
      calc 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2) + 1
          ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2) + 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2) := by omega
        _ = 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + 1) := by rw [pow_succ]; ring
        _ ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hquot_close : z_Q_seq C.s_per = quotCoord C.C_inv C.d_A C.d_V C.x_init := by
    ext i
    dsimp only [z_Q_seq, quotCoord]
    split_ifs with hi
    · let l : Fin C.k_F := ⟨i.val - (C.d_A + C.d_V), by omega⟩
      have hl_idx : (⟨C.d_A + C.d_V + l.val, by omega⟩ : Fin n) = i := Fin.ext (by dsimp [l]; omega)
      have hrep := congrArg (fun qv => B.repr qv l) hclose
      rw [hB_repr, hB_repr, hl_idx] at hrep
      have hsum_q : ∑ r0 : Fin n, (C.C_inv i r0 : ℚ) * castOrbit C.M_mat d_per C.x_init C.s_per r0 =
          ∑ r0 : Fin n, (C.C_inv i r0 : ℚ) * castOrbit C.M_mat d_per C.x_init 0 r0 :=
        mul_left_cancel₀ (inv_ne_zero (Nat.cast_ne_zero.mpr hcC_pos.ne')) hrep
      exact Int.cast_injective (α := ℚ) (by
        simpa [z_orb, castOrbit, orbit, Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul] using hsum_q)
    · rfl
  refine ⟨ha_in, hs_pos, hs_vol,
    ⟨Labels.replay T_tbl C.a_lbl, z_Q_seq, w_A_seq, x_seq, y_seq,
      rfl, rfl, hwA_0, horbit_steps C.s_per hs_per_bd, hcyc.1, hquot_close⟩, ?_⟩
  intro j hj b_phase hb_lt
  let T_len := b_phase + (2 * n + 1) * q + 1
  have hT_bd : T_len + 1 ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2) := by
    have h2n3 : 2 * n + 3 ≤ 2 ^ (L + 2) := by
      have hL2 : 2 * L + 3 ≤ 2 ^ (L + 2) := by
        clear * -
        induction L with
        | zero => decide
        | succ L ih => rw [show L + 1 + 2 = (L + 2) + 1 by omega, pow_succ]; omega
      omega
    have hq_pos : 0 < q := Nat.mul_pos hs_pos (universalPeriod_pos n)
    calc T_len + 1
        = b_phase + 1 + (2 * n + 1) * q + 1 := by dsimp [T_len]; omega
      _ ≤ q + (2 * n + 1) * q + q := by omega
      _ = q * (2 * n + 3) := by ring
      _ ≤ 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2) * 2 ^ (L + 2) := Nat.mul_le_mul hq_le h2n3
      _ = 2 ^ (l_s + (2 * L ^ 2 + 1) ^ 2 + L + 2) := (pow_add _ _ _).symm
  refine ⟨Labels.replay T_tbl C.a_lbl, z_Q_seq, w_A_seq, x_seq, y_seq,
    rfl, rfl, hwA_0, horbit_steps T_len hT_bd, ?_⟩
  let b_fin : Fin q := ⟨b_phase, hb_lt⟩
  have hres_nn := hZ_res j hj b_fin
  let f_seq : Seq := phase n b_fin
    (SLC.Concise.Differences.residual (castOrbit C.M_mat d_per C.x_init)
      (dotLin (guardRows P M_hom j)) (guardThresholds P d_per j))
  let R_int : ℕ → ℤ := fun m =>
    let tm := b_phase + (n + 1 + m) * q
    intScaledResidual P C j (y_seq tm - C.M_mat *ᵥ x_seq tm) (z_Q_seq tm) (w_A_seq tm)
  have hwA_proj : ∀ t, (fun i => (w_A_seq t i : ℚ)) =
      (C.c_AF : ℚ) • projA C.M_mat (castOrbit C.M_mat d_per C.x_init t) := fun t =>
    (path_tracks_states P C hAlg d_per (z_Q_seq := z_Q_seq) rfl hwA_0
      (fun s _ => (hx_wit_spec s).2.2.2.2.2)
      (fun s _ i => by
        rw [(hx_wit_spec s).2.2.2.2.2]
        exact quotCoord_step C.M_mat C.C_bas C.C_inv C.Φ_A C.Φ_F C.U_AF C.V_AF C.c_AF hcAF_pos
          hAlg.2.1 hAlg.2.2.1 hprod_χ hbezAF hA_roots hF_roots C.d_A C.d_V C.k_F C.c_C hd_sum
          hcC_pos hC_mul hbas_A hbas_F hV_inv_mat (z_orb s) (d_per s) i)
      (fun s _ => by rw [(hx_wit_spec s).2.2.2.2.2]; exact hwA_step s)).2 t le_rfl
  have hR_eq : ∀ m, (R_int m : ℚ) = (C.c_AF : ℚ) * (C.c_C : ℚ) * f_seq m := by
    intro m
    let tm := b_phase + (n + 1 + m) * q
    have hd_tm := (hx_wit_spec tm).2.2.2.2.2
    have h1 := intScaledResidual_eq P C hAlg j hj (z_orb tm) (d_per tm) (w_A_seq tm) (hwA_proj tm)
    dsimp only [R_int]
    rw [hd_tm, h1]
    dsimp only [f_seq, phase, SLC.Concise.Differences.residual, dotLin, LinearMap.coe_mk,
      AddHom.coe_mk, b_fin]
    have htm_comm : b_phase + q * (n + 1 + m) = tm := by dsimp [tm]; ring
    rw [htm_comm]
    have hgrow : guardRows P M_hom j = fun i => (VerifiersB.certGuardRow P C.M_mat j i : ℚ) :=
      funext fun i => VerifiersB.guardRows_matHom_eq P C.M_mat j i
    rw [hgrow]; rfl
  exact (intLastNonneg_iff_last n C.c_AF C.c_C hcAF_pos hcC_pos R_int f_seq (fun m _ => hR_eq m)).mpr hres_nn

theorem prop68CertExec_complete {n r : ℕ} (hn_pos : 0 < n) (P : Rows n r)
    (hfunc : Labels.Functional P) (hdev : ∃ M : Vec n →+ Vec n, Labels.RealDeviation P M)
    (hnt : Nontermination P.Step) :
    ∃ C : VerifiersB.Prop68Cert n r,
      C.Bounded P ∧ C.AlgValid P ∧ TightValidBox P C ∧ OrbitValidExec P C := by
  obtain ⟨C, hBnd, hAlg, hTight, hOrb⟩ :=
    VerifiersB.prop68Cert_complete hn_pos P hfunc hdev hnt
  exact ⟨C, hBnd, hAlg, (tightValid_iff_tightValidBox P C hBnd.1).mp hTight,
    orbitValid_implies_orbitValidExec P hfunc C hBnd hAlg hTight hOrb⟩

theorem nontermination_iff_exists_prop68CertExec {n r : ℕ} (hn_pos : 0 < n) (P : Rows n r)
    (hfunc : Labels.Functional P) (hdev : ∃ M : Vec n →+ Vec n, Labels.RealDeviation P M) :
    Nontermination P.Step ↔
      ∃ C : VerifiersB.Prop68Cert n r,
        C.Bounded P ∧ C.AlgValid P ∧ TightValidBox P C ∧ OrbitValidExec P C := by
  constructor
  · exact prop68CertExec_complete hn_pos P hfunc hdev
  · rintro ⟨C, hBnd, hAlg, hTightBox, hOrbExec⟩
    have hTight := (tightValid_iff_tightValidBox P C hBnd.1).mpr hTightBox
    exact prop68CertExec_sound P hfunc C hAlg hTight hOrbExec

end SLC.Unconditional.P65OrbitMath
end
