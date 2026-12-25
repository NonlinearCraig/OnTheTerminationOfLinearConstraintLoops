import SLC.Concise.HeightUnconditional
import SLC.Concise.PeriodicComplete
import Matveev.Statement
import Matveev.Sized
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Matveev Unit-Circle Separation and Logarithmic-Period Height Bounds

This module proves an unconditional polynomial-exponent unit-circle separation bound
for eigenvalues of rational matrices `D = q⁻¹ • M` via Matveev's linear forms in
logarithms (`Matveev.matveev` and `Matveev.Sized`), and upgrades Lemma 74 and the
quotient periodic height bound to depend only logarithmically on the period `s`
(`s ≤ 2 ^ l`).
-/

noncomputable section

namespace SLC.Unconditional.MatveevBounds

open Matrix Polynomial Finset
open SLC.Concise.PeriodicComplete

/-- Explicit closed-form polynomial exponent in Matveev's unit-circle separation bound
for an `n × n` rational matrix `q⁻¹ • M` with `q ≤ 2 ^ b` and `|M i j| ≤ 2 ^ b`. -/
def matveevUnitExp (n b : ℕ) : ℕ :=
  3 * 30 ^ 5 * 64 * (n + 1) ^ 3 * (3 * (4 + 2 * n * (n + b)))

theorem matveevUnitExp_polyBounded :
    ∃ p : Polynomial ℕ, ∀ n b, matveevUnitExp n b ≤ p.eval (n + b) := by
  refine ⟨C (3 * 30 ^ 5 * 64 * 3) * (X + 1) ^ 3 * (C 4 + C 2 * X ^ 2), fun n b => ?_⟩
  simp only [matveevUnitExp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one]
  have hn : n ≤ n + b := Nat.le_add_right n b
  have h1 : (n + 1) ^ 3 ≤ (n + b + 1) ^ 3 :=
    Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 3
  have h2 : 4 + 2 * n * (n + b) ≤ 4 + 2 * (n + b) ^ 2 := by
    rw [sq, ← mul_assoc]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right (n + b) (Nat.mul_le_mul_left 2 hn)) 4
  have h3 : 3 * 30 ^ 5 * 64 * (n + 1) ^ 3 * (3 * (4 + 2 * n * (n + b))) =
      (3 * 30 ^ 5 * 64 * 3) * (n + 1) ^ 3 * (4 + 2 * n * (n + b)) := by ring
  rw [h3]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2

section SeparationHelpers

private theorem map_charpoly_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix ι ι R) :
    A.charpoly.map f = (A.map f).charpoly := by
  rw [Matrix.charpoly, Matrix.charpoly, ← Polynomial.coe_mapRingHom, RingHom.map_det,
    Matrix.charmatrix_map]
  rfl

private theorem aeval_charpoly_eq_zero_of_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) {w : ι → ℂ} (hw : w ≠ 0) {μ : ℂ}
    (heig : (A.map (Int.castRingHom ℂ)) *ᵥ w = μ • w) :
    Polynomial.aeval μ A.charpoly = 0 := by
  have hker : (Matrix.scalar ι μ - A.map (Int.castRingHom ℂ)) *ᵥ w = 0 := by
    have hm : Matrix.scalar ι μ = μ • (1 : Matrix ι ι ℂ) := by
      ext i j
      by_cases ij : i = j <;> simp [ij]
    rw [sub_mulVec, hm, smul_mulVec, one_mulVec, heig, sub_self]
  have hdet : (Matrix.scalar ι μ - A.map (Int.castRingHom ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, hker⟩
  rw [← Matrix.eval_charpoly, ← map_charpoly_eq] at hdet
  simpa [Polynomial.aeval_def, Polynomial.eval_map] using hdet

private theorem charpoly_root_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ} {q : ℕ}
    (hq : 0 < q) {z : ℂ}
    (hz : z ∈ (((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ))).charpoly.roots) :
    ∃ v : Fin n → ℂ, v ≠ 0 ∧ (M.map (Int.castRingHom ℂ)) *ᵥ v = ((q : ℂ) * z) • v := by
  let D : Matrix (Fin n) (Fin n) ℂ := (q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ)
  have he := (Polynomial.mem_roots D.charpoly_monic.ne_zero).mp hz
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at he
  obtain ⟨v, hv, eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have hD : D *ᵥ v = z • v := by
    have hm : Matrix.scalar (Fin n) z = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      by_cases ij : i = j <;> simp [ij]
    rw [sub_mulVec, hm, smul_mulVec, one_mulVec, sub_eq_zero] at eq
    exact eq.symm
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  refine ⟨v, hv, ?_⟩
  calc
    (M.map (Int.castRingHom ℂ)) *ᵥ v
      = ((q : ℂ) • D) *ᵥ v := by
        rw [smul_smul, mul_inv_cancel₀ hq0, one_smul]
    _ = (q : ℂ) • (D *ᵥ v) := Matrix.smul_mulVec _ _ _
    _ = ((q : ℂ) * z) • v := by rw [hD, smul_smul]

private theorem norm_complex_log_unit_le_four {z : ℂ} (hz1 : ‖z‖ = 1) :
    ‖Complex.log z‖ ≤ 4 := by
  have hre_im := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
  rw [Complex.log_re, Complex.log_im, hz1, Real.log_one, abs_zero, zero_add] at hre_im
  exact hre_im.trans ((Complex.abs_arg_le_pi z).trans Real.pi_lt_four.le)

end SeparationHelpers

/-- Unconditional Matveev separation bound on the unit circle:
for any eigenvalue `z` of `D = q⁻¹ • M` with `‖z‖ = 1` and `z ^ s ≠ 1` (`s ≥ 2`),
`1 ≤ s ^ (matveevUnitExp n b) * ‖z ^ s - 1‖`. -/
theorem matveev_unit_circle_separation {n b q s : ℕ} (hq : 0 < q) (hqb : q ≤ 2 ^ b)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, |M i j| ≤ (2 ^ b : ℤ))
    {z : ℂ} (hz : z ∈ (((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ))).charpoly.roots)
    (hz1 : ‖z‖ = 1) (hs : 2 ≤ s) (hne : z ^ s ≠ 1) :
    1 ≤ (s : ℝ) ^ (matveevUnitExp n b) * ‖z ^ s - 1‖ := by
  let D_mat : Matrix (Fin n) (Fin n) ℂ := (q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ)
  let M_C : Matrix (Fin n) (Fin n) ℂ := M.map (Int.castRingHom ℂ)
  let D_Q : Matrix (Fin n) (Fin n) ℚ := (q : ℚ)⁻¹ • M.map (Int.castRingHom ℚ)
  have hD_map : D_Q.map (algebraMap ℚ ℂ) = D_mat := by
    ext i j
    simp [D_Q, D_mat]
  have hz_eval_C : Polynomial.eval z D_mat.charpoly = 0 :=
    (Polynomial.mem_roots D_mat.charpoly_monic.ne_zero).mp hz
  have hz_aeval_Q : Polynomial.aeval z D_Q.charpoly = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, map_charpoly_eq, hD_map]
    exact hz_eval_C
  have hz_int : IsIntegral ℚ z := ⟨D_Q.charpoly, D_Q.charpoly_monic, hz_aeval_Q⟩
  let K := IntermediateField.adjoin ℚ ({z} : Set ℂ)
  have : FiniteDimensional ℚ K := IntermediateField.adjoin.finiteDimensional hz_int
  have : NumberField K := {}
  have hfinrank_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hfinrank_le : Module.finrank ℚ K ≤ n := by
    rw [IntermediateField.adjoin.finrank hz_int]
    have hdeg := minpoly.degree_le_of_ne_zero ℚ z D_Q.charpoly_monic.ne_zero hz_aeval_Q
    have hnat := Polynomial.natDegree_le_natDegree hdeg
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hnat
  let α₀ : K := IntermediateField.AdjoinSimple.gen ℚ z
  let σ : K →+* ℂ := K.val
  have hσα₀ : σ α₀ = z := rfl
  have hα₀_ne : α₀ ≠ 0 := by
    intro h0
    have hz0 : z = 0 := by
      have := congrArg σ h0
      simpa [hσα₀] using this
    rw [hz0, norm_zero] at hz1
    norm_num at hz1
  obtain ⟨v, hv, hMv⟩ := charpoly_root_mulVec hq hz
  have hqz_aeval : Polynomial.aeval ((q : ℂ) * z) M.charpoly = 0 :=
    aeval_charpoly_eq_zero_of_mulVec M hv hMv
  have hqα_aeval : Polynomial.aeval ((q : K) * α₀) M.charpoly = 0 := by
    apply Subtype.val_injective
    change σ (Polynomial.aeval ((q : K) * α₀) M.charpoly) = σ 0
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂]
    have hcomp : σ.comp (algebraMap ℤ K) = algebraMap ℤ ℂ := RingHom.ext_int _ _
    rw [hcomp, ← Polynomial.aeval_def, map_mul, map_natCast, hσα₀]
    exact hqz_aeval
  have hqα_int : IsIntegral ℤ ((q : K) * α₀) := ⟨M.charpoly, M.charpoly_monic, hqα_aeval⟩
  have hMC_entry : ∀ i j, ‖M_C i j‖ ≤ (2 : ℝ) ^ b := by
    intro i j
    change ‖(M i j : ℂ)‖ ≤ (2 : ℝ) ^ b
    rw [Complex.norm_intCast]
    exact_mod_cast hM i j
  have hqα_house : NumberField.house ((q : K) * α₀) ≤ (2 : ℝ) ^ (n + b) := by
    refine Matveev.house_le_of (by positivity) fun τ => ?_
    have hτ_aeval : Polynomial.aeval (τ ((q : K) * α₀)) M.charpoly = 0 := by
      have h1 : Polynomial.aeval (τ ((q : K) * α₀)) M.charpoly =
          τ (Polynomial.aeval ((q : K) * α₀) M.charpoly) := by
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        have hcomp : τ.comp (algebraMap ℤ K) = algebraMap ℤ ℂ := RingHom.ext_int _ _
        rw [hcomp]
      rw [h1, hqα_aeval, map_zero]
    have hτ_root : τ ((q : K) * α₀) ∈ M_C.charpoly.roots := by
      rw [Polynomial.mem_roots M_C.charpoly_monic.ne_zero, Polynomial.IsRoot.def,
        ← map_charpoly_eq (Int.castRingHom ℂ) M, Polynomial.eval_map]
      exact hτ_aeval
    have heig := SLC.PeriodHeight.eigen_bound (by positivity) hMC_entry hτ_root
    refine heig.trans ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.lt_two_pow_self.le : n ≤ 2 ^ n))
      (by positivity)
  have hsized : Matveev.Sized q ((2 : ℝ) ^ (n + b)) α₀ := by
    refine ⟨hq, ?_, hqα_int, hqα_house⟩
    have hqnb : q ≤ 2 ^ (n + b) := hqb.trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left b n))
    exact_mod_cast hqnb
  have hlogH : Height.logHeight₁ α₀ ≤ 2 * (n : ℝ) * ((n + b : ℕ) : ℝ) := by
    have h1 := hsized.logHeight₁_le
    rw [Real.log_pow] at h1
    have hD : (Module.finrank ℚ K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hfinrank_le
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hD_nonneg : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
    have hlog2_nonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    calc
      Height.logHeight₁ α₀
        ≤ 2 * (Module.finrank ℚ K : ℝ) * ((n + b : ℕ) * Real.log 2) := h1
      _ ≤ 2 * (n : ℝ) * ((n + b : ℕ) * 1) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hD (by norm_num))
            (mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg _)) (by positivity) (by positivity)
      _ = 2 * (n : ℝ) * ((n + b : ℕ) : ℝ) := by rw [mul_one]
  let A₀ : ℝ := (4 + 2 * n * (n + b) : ℕ)
  have hA : ∀ _i : Fin 1,
      Height.logHeight₁ α₀ ≤ A₀ ∧ ‖Complex.log (σ α₀)‖ ≤ A₀ ∧ 0.16 ≤ A₀ := by
    intro _
    have hA₀_eq : A₀ = 4 + 2 * (n : ℝ) * ((n + b : ℕ) : ℝ) := by
      simp [A₀, Nat.cast_add, Nat.cast_mul]
    refine ⟨?_, ?_, ?_⟩
    · rw [hA₀_eq]
      linarith
    · rw [hσα₀, hA₀_eq]
      have hlogz := norm_complex_log_unit_le_four hz1
      have hnn : 0 ≤ 2 * (n : ℝ) * ((n + b : ℕ) : ℝ) := by positivity
      linarith
    · rw [hA₀_eq]
      have hnn : 0 ≤ 2 * (n : ℝ) * ((n + b : ℕ) : ℝ) := by positivity
      linarith
  have hΛ : (∏ _i : Fin 1, α₀ ^ (s : ℤ)) ≠ 1 := by
    rw [Fin.prod_univ_one, zpow_natCast]
    intro h1
    apply hne
    have := congrArg σ h1
    simpa [map_pow, map_one, hσα₀] using this
  have hmat := Matveev.matveev σ one_pos (fun _ : Fin 1 => α₀) (fun _ => hα₀_ne)
    (fun _ : Fin 1 => (s : ℤ)) (fun _ : Fin 1 => A₀) hA (s : ℝ)
    (fun _ => by simp) hΛ
  simp only [Fin.prod_univ_one, zpow_natCast, map_pow, hσα₀, Nat.cast_one, one_mul] at hmat
  have hC1 : Matveev.C 1 ≤ (3 * 30 ^ 5 * 64 : ℝ) := by
    unfold Matveev.C
    have hrpow : ((1 : ℝ) + 1) ^ (5.5 : ℝ) ≤ (64 : ℝ) := by
      have h1 : ((1 : ℝ) + 1) ^ (5.5 : ℝ) ≤ (2 : ℝ) ^ (6 : ℝ) := by
        rw [show (1 : ℝ) + 1 = 2 by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have h2 : (2 : ℝ) ^ (6 : ℝ) = (64 : ℝ) := by
        rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      exact h1.trans_eq h2
    calc
      3 * 30 ^ (1 + 4) * ((1 : ℝ) + 1) ^ (5.5 : ℝ)
        ≤ 3 * 30 ^ 5 * 64 := mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ = (3 * 30 ^ 5 * 64 : ℝ) := by norm_num
  have hD_le : (Module.finrank ℚ K : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast hfinrank_le.trans (Nat.le_succ n)
  have h1logD : 1 + Real.log (Module.finrank ℚ K : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    have hD_pos : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast hfinrank_pos
    have hlogD := Real.log_le_sub_one_of_pos hD_pos
    linarith
  have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogs_ge : Real.log 2 ≤ Real.log (s : ℝ) := Real.log_le_log (by norm_num) hs_real
  have h1logs : 1 + Real.log (s : ℝ) ≤ 3 * Real.log (s : ℝ) := by
    have hlog2_gt : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    linarith
  have hlogD_nonneg : 0 ≤ Real.log (Module.finrank ℚ K : ℝ) :=
    Real.log_nonneg (by exact_mod_cast hfinrank_pos)
  have h1logD_nonneg : 0 ≤ 1 + Real.log (Module.finrank ℚ K : ℝ) := by linarith
  have h1logs_nonneg : 0 ≤ 1 + Real.log (s : ℝ) := by linarith
  have hC1_nonneg : 0 ≤ Matveev.C 1 := by unfold Matveev.C; positivity
  have hA₀_nonneg : 0 ≤ A₀ := by positivity
  have hE_le :
      Matveev.C 1 * (Module.finrank ℚ K : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ K : ℝ)) *
          (1 + Real.log (s : ℝ)) * A₀ ≤
        (matveevUnitExp n b : ℝ) * Real.log (s : ℝ) := by
    have hD2 : (Module.finrank ℚ K : ℝ) ^ 2 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le 2
    have hpart1 :
        Matveev.C 1 * (Module.finrank ℚ K : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ K : ℝ)) ≤
          (3 * 30 ^ 5 * 64 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) :=
      mul_le_mul (mul_le_mul hC1 hD2 (by positivity) (by positivity))
        h1logD h1logD_nonneg (by positivity)
    have hpart2 :
        Matveev.C 1 * (Module.finrank ℚ K : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ K : ℝ)) *
            (1 + Real.log (s : ℝ)) ≤
          (3 * 30 ^ 5 * 64 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) *
            (3 * Real.log (s : ℝ)) :=
      mul_le_mul hpart1 h1logs h1logs_nonneg (by positivity)
    have hpart3 :
        Matveev.C 1 * (Module.finrank ℚ K : ℝ) ^ 2 * (1 + Real.log (Module.finrank ℚ K : ℝ)) *
            (1 + Real.log (s : ℝ)) * A₀ ≤
          (3 * 30 ^ 5 * 64 : ℝ) * ((n + 1 : ℕ) : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) *
            (3 * Real.log (s : ℝ)) * A₀ :=
      mul_le_mul_of_nonneg_right hpart2 hA₀_nonneg
    refine hpart3.trans_eq ?_
    simp only [matveevUnitExp, A₀, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hlog_pow : Real.log ((s : ℝ) ^ (matveevUnitExp n b)) =
      (matveevUnitExp n b : ℝ) * Real.log (s : ℝ) := Real.log_pow (s : ℝ) (matveevUnitExp n b)
  have hnorm_pos : 0 < ‖z ^ s - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hs_pow_pos : 0 < (s : ℝ) ^ (matveevUnitExp n b) := by positivity
  have hprod_log :
      0 < Real.log ((s : ℝ) ^ (matveevUnitExp n b) * ‖z ^ s - 1‖) := by
    rw [Real.log_mul hs_pow_pos.ne' hnorm_pos.ne', hlog_pow]
    linarith
  have hprod_gt_one : 1 < (s : ℝ) ^ (matveevUnitExp n b) * ‖z ^ s - 1‖ :=
    (Real.log_pos_iff (mul_pos hs_pow_pos hnorm_pos).le).mp hprod_log
  exact hprod_gt_one.le

/-- Explicit polynomial-bounded height width for `lemma74_log_unconditional`. -/
def matveevWidth (n d b l u : ℕ) : ℕ :=
  SLC.PeriodHeight.unitDataWidth n d b (matveevUnitExp n b) l u

theorem matveevWidth_polyBounded :
    ∃ p : Polynomial ℕ, ∀ n d b l u, matveevWidth n d b l u ≤ p.eval (n + d + b + l + u) := by
  let hP : Polynomial ℕ :=
    (C 2 * X * (X * X) + C 2 * (C 2 * X + 1) * (X * X)) +
      (X * X + (C 2 * X + 1) * X + (X + 1) * X)
  let kP : Polynomial ℕ :=
    C (3 * 30 ^ 5 * 64 * 3) * (X + 1) ^ 3 * (C 4 + C 2 * (X * X))
  let p : Polynomial ℕ :=
    X + ((hP + C 2 * X + 1 + X * (kP + 1)) + (X + 1) + X + C 2) * X + C 2
  refine ⟨p, fun n d b l u => ?_⟩
  let S : ℕ := n + d + b + l + u
  have hn : n ≤ S := by omega
  have hd : d ≤ S := by omega
  have hb : b ≤ S := by omega
  have hl : l ≤ S := by omega
  have hu : u ≤ S := by omega
  have hoff : SLC.PeriodHeight.offCircleBits n b ≤
      2 * S * (S * S) + 2 * (2 * S + 1) * (S * S) := by
    unfold SLC.PeriodHeight.offCircleBits
    exact Nat.add_le_add
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) (Nat.mul_le_mul hn hn))
      (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hb) 1))
        (Nat.mul_le_mul hn hn))
  have hunit1 : SLC.PeriodHeight.unitOneBits n b ≤
      S * S + (2 * S + 1) * S + (S + 1) * S := by
    unfold SLC.PeriodHeight.unitOneBits SLC.PeriodHeight.periodRootBits
    simp only [mul_one]
    exact Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul hn hn)
        (Nat.mul_le_mul (Nat.add_le_add_right (by omega : n + b ≤ 2 * S) 1) hn))
      (Nat.mul_le_mul (Nat.add_le_add_right hb 1) hn)
  have hmax : max (SLC.PeriodHeight.offCircleBits n b) (SLC.PeriodHeight.unitOneBits n b) ≤
      hP.eval S := by
    have hev : hP.eval S =
        (2 * S * (S * S) + 2 * (2 * S + 1) * (S * S)) +
          (S * S + (2 * S + 1) * S + (S + 1) * S) := by
      simp [hP]
    rw [hev]
    exact max_le (hoff.trans (Nat.le_add_right _ _)) (hunit1.trans (Nat.le_add_left _ _))
  have hk : matveevUnitExp n b ≤ kP.eval S := by
    have hev : kP.eval S = 3 * 30 ^ 5 * 64 * 3 * (S + 1) ^ 3 * (4 + 2 * (S * S)) := by
      simp [kP]
    rw [hev]
    unfold matveevUnitExp
    have h1 : (n + 1) ^ 3 ≤ (S + 1) ^ 3 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right hn 1) 3
    have h2 : 4 + 2 * n * (n + b) ≤ 4 + 2 * (S * S) := by
      have hnb : n + b ≤ S := by omega
      rw [← mul_assoc]
      exact Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hn) hnb) 4
    have h3 : 3 * 30 ^ 5 * 64 * (n + 1) ^ 3 * (3 * (4 + 2 * n * (n + b))) =
        3 * 30 ^ 5 * 64 * 3 * (n + 1) ^ 3 * (4 + 2 * n * (n + b)) := by ring
    rw [h3]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2
  have hp_eval : p.eval S =
      S + ((hP.eval S + 2 * S + 1 + S * (kP.eval S + 1)) + (S + 1) + S + 2) * S + 2 := by
    simp [p]
  rw [hp_eval]
  unfold matveevWidth SLC.PeriodHeight.unitDataWidth SLC.PeriodHeight.width
  refine Nat.add_le_add_right (Nat.add_le_add hu (Nat.mul_le_mul ?_ hn)) 2
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ (Nat.add_le_add_right hd 1)) hb) le_rfl
  refine Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add hmax (by omega : d + b ≤ 2 * S)) 1) ?_
  exact Nat.mul_le_mul hl (Nat.add_le_add_right hk 1)

/-- Unconditional Lemma 74 with logarithmic dependence on the period `s` (`s ≤ 2 ^ l`). -/
theorem lemma74_log_unconditional {n d b q s l u : ℕ}
    (hs : 0 < s) (hl : s ≤ 2 ^ l) (hn : n ≤ 2 ^ d)
    (hq : 0 < q) (hqb : q ≤ 2 ^ b)
    (M : Matrix (Fin n) (Fin n) ℤ) (hM : ∀ i j, |M i j| ≤ (2 ^ b : ℤ))
    {x e : ℕ → Fin n → ℂ} (he : ∀ t i, ‖e t i‖ ≤ (2 : ℝ) ^ u)
    (no_root : ∀ z ∈ (((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ))).charpoly.roots, z ^ s ≠ 1)
    (per : ∀ t, x (t + s) = x t)
    (rec : ∀ t, x (t + 1) = ((q : ℂ)⁻¹ • M.map (Int.castRingHom ℂ)) *ᵥ x t + e t)
    (t : ℕ) :
    2 + ‖x t‖ ≤ (2 : ℝ) ^ (matveevWidth n d b l u) := by
  refine SLC.PeriodHeight.lemma74_of_unitData hs hl hn hq hqb M hM he ?_ ?_ per rec t
  · intro z hz _ hs1
    have hne := no_root z hz
    rw [hs1, pow_one] at hne
    exact hne
  · intro z hz hz1 hs2
    exact matveev_unit_circle_separation hq hqb M hM hz hz1 hs2 (no_root z hz)

/-- Logarithmic-period upgrade of `SLC.Concise.PeriodicComplete.quotient_periodic_height_bound`:
any `s`-periodic quotient orbit (`s ≤ 2 ^ l`) has norm bounded by `2 ^ (matveevWidth m m b l u)`. -/
theorem quotient_periodic_height_log_bound {n m b s l u : ℕ}
    (T : Matrix (Fin n) (Fin n) ℤ)
    {V : Submodule ℚ (QVec n)} (hVF : V ≤ subspaceF T) (hVinv : ∀ v ∈ V, T_Q T v ∈ V)
    (B : Module.Basis (Fin m) ℚ (Q_mod T V))
    (hs : 0 < s) (hl : s ≤ 2 ^ l)
    {d z : ℕ → QVec n}
    (hz : SLC.Concise.Differences.Orbit (T_Q T) d z)
    (hper : ∀ t, R_proj T V (z (t + s)) = R_proj T V (z t))
    (hb_den : (LinearMap.toMatrix B B (D_quot T V hVinv)).den ≤ 2 ^ b)
    (hb_num : ∀ i j, |(LinearMap.toMatrix B B (D_quot T V hVinv)).num i j| ≤ (2 ^ b : ℤ))
    (hu : ∀ t i, ‖((B.repr (R_proj T V (d t)) i : ℚ) : ℂ)‖ ≤ (2 : ℝ) ^ u)
    (t : ℕ) :
    2 + ‖fun i : Fin m => ((B.repr (R_proj T V (z t)) i : ℚ) : ℂ)‖ ≤
      (2 : ℝ) ^ (matveevWidth m m b l u) := by
  let M_Q : Matrix (Fin m) (Fin m) ℚ := LinearMap.toMatrix B B (D_quot T V hVinv)
  let q : ℕ := M_Q.den
  have hq : 0 < q := Nat.pos_of_ne_zero M_Q.den_ne_zero
  let M_Z : Matrix (Fin m) (Fin m) ℤ := M_Q.num
  have hM_Q : M_Q.map (algebraMap ℚ ℂ) = (q : ℂ)⁻¹ • M_Z.map (Int.castRingHom ℂ) := by
    ext i j
    have hij := M_Q.num_div_den i j
    have hC := congrArg (algebraMap ℚ ℂ) hij
    simp only [div_eq_inv_mul] at hC
    simpa [M_Z, q] using hC.symm
  let xC : ℕ → Fin m → ℂ := fun k i => ((B.repr (R_proj T V (z k)) i : ℚ) : ℂ)
  let eC : ℕ → Fin m → ℂ := fun k i => ((B.repr (R_proj T V (d k)) i : ℚ) : ℂ)
  have hno : ∀ μ ∈ (((q : ℂ)⁻¹ • M_Z.map (Int.castRingHom ℂ))).charpoly.roots, μ ^ s ≠ 1 := by
    intro μ hμ hμs
    rw [← hM_Q] at hμ
    exact D_quot_no_root_of_unity T hVF hVinv B μ hμ ⟨s, hs, hμs⟩
  have hxper : ∀ k, xC (k + s) = xC k := by
    intro k
    ext i
    simp [xC, hper k]
  have hxrec : ∀ k, xC (k + 1) = ((q : ℂ)⁻¹ • M_Z.map (Int.castRingHom ℂ)) *ᵥ xC k + eC k := by
    intro k
    rw [← hM_Q]
    ext i
    have hstep : R_proj T V (z (k + 1)) = D_quot T V hVinv (R_proj T V (z k)) + R_proj T V (d k) := by
      rw [hz k, map_add, D_quot_comm]
    have hrep := congrArg (fun v => (B.repr v) i) hstep
    rw [map_add, FunLike.coe_add, Pi.add_apply] at hrep
    have hmul : (B.repr (D_quot T V hVinv (R_proj T V (z k)))) i =
        (M_Q *ᵥ (B.repr (R_proj T V (z k)))) i := by
      have hm := LinearMap.toMatrix_mulVec_repr B B (D_quot T V hVinv) (R_proj T V (z k))
      exact (congrFun hm i).symm
    rw [hmul] at hrep
    have hC := congrArg (fun qval : ℚ => (qval : ℂ)) hrep
    simp only [xC, eC, Pi.add_apply, Rat.cast_add, Matrix.mulVec, dotProduct,
      Rat.cast_sum, Rat.cast_mul, Matrix.map_apply, eq_ratCast] at hC ⊢
    exact hC
  exact lemma74_log_unconditional hs hl Nat.lt_two_pow_self.le hq hb_den M_Z hb_num hu hno
    hxper hxrec t

end SLC.Unconditional.MatveevBounds
