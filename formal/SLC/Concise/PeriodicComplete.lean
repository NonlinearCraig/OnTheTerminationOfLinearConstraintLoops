import SLC.Concise.CyclotomicPeriod
import SLC.Concise.SpectralPrimary
import SLC.Concise.PeriodSubspace
import SLC.Concise.HeightUnconditional
import SLC.Concise.DifferencesOrbit
import SLC.Branching.Phases
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Projection

/-!
# Canonical Rational Primary Decomposition, Cesàro Positivity, and Proposition 68

This module completes Appendix C of "On the Termination of Linear Constraint Loops":
1. Canonical rational primary decomposition `ℚ^n = 𝒜 ⊕ ℱ` from `T` alone using
   `M_A(T) = (T^p - 1)^n T^n` where `p = universalPeriod n`.
2. Cesàro mean positivity (`lem:br-positive`, Lemma 56) via finite geometric sums
   and frequency orthogonality.
3. Quotient closure on `ℚ^n / (𝒜 ⊕ V)`, non-cyclotomic spectrum of `D_quot` with
   unconditional height bound (`HeightUnconditional.lemma74_unconditional`), and the
   two-way characterization `proposition68_iff`.
-/

noncomputable section

namespace SLC.Concise.PeriodicComplete

open Filter Finset Matrix Polynomial Topology
open SLC.Concise.GuardOrbit SLC.Concise.Differences SLC.Spectral
open SLC.PeriodShift SLC.PeriodShift.Matrices SLC.PeriodHeight

/-! ## Section 1: Canonical Rational Primary Decomposition `ℚ^n = 𝒜 ⊕ ℱ` -/

section RationalPrimary

/-- Rational state space `ℚ^n`. -/
abbrev QVec (n : ℕ) := Fin n → ℚ

/-- Rational linear endomorphism induced by an integer matrix `T`. -/
def T_Q {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) : Module.End ℚ (QVec n) :=
  Matrix.toLin' (T.map (Int.castRingHom ℚ))

/-- Complex linear endomorphism induced by an integer matrix `T`. -/
def T_C {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) : Module.End ℂ (Fin n → ℂ) :=
  Matrix.toLin' (T.map (Int.castRingHom ℂ))

/-- Canonical annihilating polynomial endomorphism `M_A(T) = (T^p - 1)^n * T^n`
with `p = universalPeriod n`. -/
def M_A {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) : Module.End ℚ (QVec n) :=
  (T_Q T ^ universalPeriod n - 1) ^ n * T_Q T ^ n

/-- Rational-matrix analogue of `M_A`. -/
def M_A_rat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Module.End ℚ (QVec n) :=
  (Matrix.toLin' A ^ universalPeriod n - 1) ^ n * Matrix.toLin' A ^ n

/-- Complexification of `M_A_rat`. -/
private def M_C_rat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Module.End ℂ (Fin n → ℂ) :=
  (Matrix.toLin' (A.map (algebraMap ℚ ℂ)) ^ universalPeriod n - 1) ^ n *
    Matrix.toLin' (A.map (algebraMap ℚ ℂ)) ^ n

/-- Coordinatewise embedding `ℚ^n → ℂ^n`. -/
private def embedQC {n : ℕ} (x : QVec n) : Fin n → ℂ := fun i => (x i : ℂ)

private theorem embedQC_injective {n : ℕ} : Function.Injective (embedQC (n := n)) := by
  intro x y h
  ext i
  exact Rat.cast_injective (congrFun h i)

private theorem embedQC_zero {n : ℕ} : embedQC (0 : QVec n) = 0 := by
  ext i
  simp [embedQC]

private theorem embedQC_sub {n : ℕ} (x y : QVec n) :
    embedQC (x - y) = embedQC x - embedQC y := by
  ext i
  simp [embedQC]

private theorem embedQC_toLin' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (x : QVec n) :
    embedQC (Matrix.toLin' A x) = Matrix.toLin' (A.map (algebraMap ℚ ℂ)) (embedQC x) := by
  ext i
  simp [embedQC, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]

private theorem embedQC_toLin'_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) (x : QVec n) :
    embedQC ((Matrix.toLin' A ^ k) x) =
      (Matrix.toLin' (A.map (algebraMap ℚ ℂ)) ^ k) (embedQC x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply,
      embedQC_toLin', ih]

private theorem embedQC_sub_one_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (p k : ℕ)
    (x : QVec n) :
    embedQC (((Matrix.toLin' A ^ p - 1) ^ k) x) =
      ((Matrix.toLin' (A.map (algebraMap ℚ ℂ)) ^ p - 1) ^ k) (embedQC x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply,
      LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply,
      embedQC_sub, embedQC_toLin'_pow, ih]

private theorem embedQC_M_A_rat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) (x : QVec n) :
    embedQC (M_A_rat A x) = M_C_rat A (embedQC x) := by
  rw [M_A_rat, M_C_rat, Module.End.mul_apply, Module.End.mul_apply,
    embedQC_sub_one_pow, embedQC_toLin'_pow]

private theorem toLin'_T_Q {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    T_Q T = Matrix.toLin' (T.map (Int.castRingHom ℚ)) := rfl

private theorem map_int_rat_complex {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    (T.map (Int.castRingHom ℚ)).map (algebraMap ℚ ℂ) = T.map (Int.castRingHom ℂ) := by
  ext i j
  simp

private theorem M_A_eq_M_A_rat {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    M_A T = M_A_rat (T.map (Int.castRingHom ℚ)) := rfl

private theorem M_C_rat_eq_aeval {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    M_C_rat A =
      Polynomial.aeval (Matrix.toLin' (A.map (algebraMap ℚ ℂ)))
        (((X : ℂ[X]) ^ universalPeriod n - 1) ^ n * (X : ℂ[X]) ^ n) := by
  simp only [M_C_rat, map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X]

private theorem aeval_shift {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (μ : ℂ) :
    Polynomial.aeval f (X - C μ) = SLC.Spectral.shift f μ := by
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    SLC.Spectral.shift]

private theorem commute_aeval {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f : Module.End ℂ V) (P Q : ℂ[X]) :
    Commute (Polynomial.aeval f P) (Polynomial.aeval f Q) := by
  rw [Commute, SemiconjBy, ← map_mul, ← map_mul, mul_comm]

private theorem mem_maxGenEigenspace_of_aeval {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (f : Module.End ℂ V) (P : ℂ[X]) (μ : ℂ) {u : V}
    (hu : u ∈ f.maxGenEigenspace μ) :
    Polynomial.aeval f P u ∈ f.maxGenEigenspace μ := by
  rw [SLC.Spectral.mem_maxGenEigenspace_iff_shift_pow] at hu ⊢
  have hcomm : Commute (SLC.Spectral.shift f μ ^ Module.finrank ℂ V) (Polynomial.aeval f P) := by
    rw [← aeval_shift, ← map_pow]
    exact commute_aeval f _ P
  rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, hu, map_zero]

private theorem coprime_X_sub_C_pow_of_eval_ne_zero (P : ℂ[X]) {μ : ℂ} (hμ : P.eval μ ≠ 0)
    (n : ℕ) :
    IsCoprime ((X - C μ) ^ n) P := by
  have hndvd : ¬ (X - C μ ∣ P) := by
    intro hdvd
    exact hμ (Polynomial.dvd_iff_isRoot.mp hdvd)
  exact ((Polynomial.irreducible_X_sub_C μ).coprime_iff_not_dvd.mpr hndvd).pow_left

private theorem aeval_root_of_eigenvector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    {μ : ℂ} {y : Fin n → ℂ} (hy : y ≠ 0)
    (heig : Matrix.toLin' (A.map (algebraMap ℚ ℂ)) y = μ • y) :
    Polynomial.aeval μ A.charpoly = 0 := by
  let A_C := A.map (algebraMap ℚ ℂ)
  have hker : (Matrix.scalar (Fin n) μ - A_C) *ᵥ y = 0 := by
    have hm : Matrix.scalar (Fin n) μ = μ • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j
      by_cases ij : i = j <;> simp [ij]
    rw [Matrix.sub_mulVec, hm, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hmul : A_C *ᵥ y = μ • y := by simpa [Matrix.toLin'_apply] using heig
    rw [hmul, sub_self]
  have hdet : (Matrix.scalar (Fin n) μ - A_C).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨y, hy, hker⟩
  rw [← Matrix.eval_charpoly, Matrix.charpoly_map] at hdet
  simpa [Polynomial.aeval_def, Polynomial.eval_map] using hdet

private theorem root_of_unity_pow_universalPeriod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    {μ : ℂ} (hroot : Polynomial.aeval μ A.charpoly = 0)
    {k : ℕ} (hk : 0 < k) (hμk : μ ^ k = 1) :
    μ ^ universalPeriod n = 1 := by
  have hfin : IsOfFinOrder μ := isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hμk⟩
  let m₀ := orderOf μ
  have hm₀_pos : 0 < m₀ := orderOf_pos_iff.mpr hfin
  have hprim : IsPrimitiveRoot μ m₀ := IsPrimitiveRoot.orderOf μ
  have hmin : Polynomial.cyclotomic m₀ ℚ = minpoly ℚ μ :=
    Polynomial.cyclotomic_eq_minpoly_rat hprim hm₀_pos
  have hdvd_char : Polynomial.cyclotomic m₀ ℚ ∣ A.charpoly := by
    rw [hmin]
    exact minpoly.dvd ℚ μ hroot
  have hdeg : (Polynomial.cyclotomic m₀ ℚ).natDegree ≤ A.charpoly.natDegree :=
    Polynomial.natDegree_le_of_dvd hdvd_char A.charpoly_monic.ne_zero
  rw [Polynomial.natDegree_cyclotomic m₀ ℚ, Matrix.charpoly_natDegree_eq_dim,
    Fintype.card_fin] at hdeg
  obtain ⟨m, hm⟩ := dvd_universalPeriod hm₀_pos hdeg
  rw [show universalPeriod n = m₀ * m from hm, pow_mul, pow_orderOf_eq_one, one_pow]

private theorem ker_M_C_rat_sq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    LinearMap.ker (M_C_rat A * M_C_rat A) = LinearMap.ker (M_C_rat A) := by
  ext w
  simp only [LinearMap.mem_ker, Module.End.mul_apply]
  constructor
  · intro hww
    let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (A.map (algebraMap ℚ ℂ))
    let p := universalPeriod n
    let P : ℂ[X] := (X ^ p - 1) ^ n * X ^ n
    have hMC : M_C_rat A = Polynomial.aeval f P := M_C_rat_eq_aeval A
    have hfin : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
    let s := SLC.Spectral.primarySupport f w
    have hsum : w = ∑ μ ∈ s, SLC.Spectral.primaryPart f μ w :=
      (SLC.Spectral.sum_primaryPart f w).symm
    have hsum2 : ∑ μ ∈ s, M_C_rat A (M_C_rat A (SLC.Spectral.primaryPart f μ w)) = 0 := by
      have h1 : M_C_rat A (M_C_rat A w) =
          ∑ μ ∈ s, M_C_rat A (M_C_rat A (SLC.Spectral.primaryPart f μ w)) := by
        conv_lhs => rw [hsum]
        simp only [map_sum]
      rw [← h1, hww]
    have hmem2 : ∀ μ ∈ s,
        M_C_rat A (M_C_rat A (SLC.Spectral.primaryPart f μ w)) ∈ f.maxGenEigenspace μ := by
      intro μ _
      rw [hMC]
      exact mem_maxGenEigenspace_of_aeval f P μ
        (mem_maxGenEigenspace_of_aeval f P μ (SLC.Spectral.primaryPart_mem f μ w))
    have hind := (iSupIndep_iff_finsetSum_eq_imp_eq f.maxGenEigenspace).mp
      f.independent_maxGenEigenspace s
      (fun μ => M_C_rat A (M_C_rat A (SLC.Spectral.primaryPart f μ w)))
      (fun _ => 0)
      (fun μ hμ => ⟨hmem2 μ hμ, Submodule.zero_mem _⟩)
      (by simpa using hsum2)
    have hkill : ∀ μ ∈ s, M_C_rat A (SLC.Spectral.primaryPart f μ w) = 0 := by
      intro μ hμ
      let u := SLC.Spectral.primaryPart f μ w
      have hnil : (SLC.Spectral.shift f μ ^ n) u = 0 := by
        have h := SLC.Spectral.primaryPart_shift_pow f μ w
        rwa [hfin] at h
      have hnil_aeval : Polynomial.aeval f ((X - C μ) ^ n) u = 0 := by
        rwa [map_pow, aeval_shift]
      by_cases hμ0 : μ = 0
      · subst hμ0
        have hu0 : (f ^ n) u = 0 := by
          simpa [SLC.Spectral.shift] using hnil
        rw [M_C_rat, Module.End.mul_apply, hu0, map_zero]
      · by_cases hμp : μ ^ p = 1
        · have hdvd1 : X - C μ ∣ X ^ p - 1 :=
            Polynomial.dvd_iff_isRoot.mpr (by simp [hμp])
          obtain ⟨Q, hQ⟩ := pow_dvd_pow_of_dvd hdvd1 n
          have hP : P = (X ^ n * Q) * (X - C μ) ^ n := by
            dsimp only [P]
            rw [hQ]
            ring
          rw [hMC, hP, map_mul, Module.End.mul_apply, hnil_aeval, map_zero]
        · have hPeval : P.eval μ ≠ 0 := by
            simp [P, hμp, hμ0, sub_ne_zero]
          obtain ⟨A_poly, B_poly, hAB⟩ := coprime_X_sub_C_pow_of_eval_ne_zero P hPeval n
          have h1 := congrArg (Polynomial.aeval f) hAB
          rw [map_add, map_mul, map_mul, map_one, ← hMC] at h1
          have h_id : ∀ v, (Polynomial.aeval f A_poly * Polynomial.aeval f ((X - C μ) ^ n)) v +
              (Polynomial.aeval f B_poly * M_C_rat A) v = v := by
            intro v
            rw [← LinearMap.add_apply, h1, Module.End.one_apply]
          have hshift_MC : Polynomial.aeval f ((X - C μ) ^ n) (M_C_rat A u) = 0 := by
            rw [hMC, ← Module.End.mul_apply, (commute_aeval f ((X - C μ) ^ n) P).eq,
              Module.End.mul_apply, hnil_aeval, map_zero]
          have hM2u : M_C_rat A (M_C_rat A u) = 0 := hind μ hμ
          have eq_u := h_id (M_C_rat A u)
          rw [Module.End.mul_apply, hshift_MC, map_zero, zero_add,
            Module.End.mul_apply, hM2u, map_zero] at eq_u
          exact eq_u.symm
    conv_lhs => rw [hsum]
    rw [map_sum]
    exact Finset.sum_eq_zero hkill
  · intro hw
    rw [hw, map_zero]

/-- `ker(M_A(T)^2) = ker(M_A(T))` over `ℚ` for any rational matrix `A`. -/
theorem ker_sq_eq_ker_rat {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) :
    LinearMap.ker (M_A_rat A * M_A_rat A) = LinearMap.ker (M_A_rat A) := by
  ext x
  simp only [LinearMap.mem_ker, Module.End.mul_apply]
  constructor
  · intro hxx
    apply embedQC_injective
    rw [embedQC_M_A_rat, embedQC_zero]
    have hC : M_C_rat A (M_C_rat A (embedQC x)) = 0 := by
      rw [← embedQC_M_A_rat, ← embedQC_M_A_rat, hxx, embedQC_zero]
    exact LinearMap.mem_ker.mp ((ker_M_C_rat_sq A).le (LinearMap.mem_ker.mpr hC))
  · intro hx
    rw [hx, map_zero]

/-- `ker(M_A(T)^2) = ker(M_A(T))` over `ℚ` for any integer matrix `T`. -/
theorem ker_sq_eq_ker {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    LinearMap.ker (M_A T * M_A T) = LinearMap.ker (M_A T) :=
  ker_sq_eq_ker_rat (T.map (Int.castRingHom ℚ))

/-- Canonical non-growing rational subspace `𝒜 = ker(M_A(T))`. -/
def subspaceA {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) : Submodule ℚ (QVec n) :=
  LinearMap.ker (M_A T)

/-- Canonical growing rational subspace `ℱ = range(M_A(T))`. -/
def subspaceF {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) : Submodule ℚ (QVec n) :=
  LinearMap.range (M_A T)

/-- `𝒜 ∩ ℱ = {0}`. -/
theorem disjoint_A_F {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    Disjoint (subspaceA T) (subspaceF T) := by
  rw [Submodule.disjoint_def]
  intro x hxA hxF
  obtain ⟨y, rfl⟩ := hxF
  have hy : y ∈ LinearMap.ker (M_A T * M_A T) := by
    rw [LinearMap.mem_ker, Module.End.mul_apply]
    exact hxA
  rw [ker_sq_eq_ker T, LinearMap.mem_ker] at hy
  exact hy

/-- Canonical direct-sum decomposition `ℚ^n = 𝒜 ⊕ ℱ`. -/
theorem isCompl_A_F {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    IsCompl (subspaceA T) (subspaceF T) := by
  rw [isCompl_iff]
  refine ⟨disjoint_A_F T, ?_⟩
  rw [codisjoint_iff]
  apply Submodule.eq_top_of_finrank_eq
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq (subspaceA T) (subspaceF T)
  have hinf : (subspaceA T ⊓ subspaceF T) = ⊥ := (disjoint_A_F T).eq_bot
  rw [hinf, finrank_bot, add_zero] at hsup
  have hrn := LinearMap.finrank_range_add_finrank_ker (M_A T)
  change Module.finrank ℚ (subspaceF T) + Module.finrank ℚ (subspaceA T) =
    Module.finrank ℚ (QVec n) at hrn
  omega

/-- Canonical rational projection onto `𝒜` along `ℱ`. -/
def projA {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) : Module.End ℚ (QVec n) :=
  (subspaceA T).projection (subspaceF T) (isCompl_A_F T)

/-- Canonical rational projection onto `ℱ` along `𝒜`. -/
def projF {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) : Module.End ℚ (QVec n) :=
  1 - projA T

theorem projA_mem {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (x : QVec n) :
    projA T x ∈ subspaceA T :=
  Submodule.projection_apply_mem (isCompl_A_F T) x

theorem projA_apply_of_mem_A {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) {x : QVec n}
    (hx : x ∈ subspaceA T) : projA T x = x :=
  Submodule.projection_apply_of_mem_left (isCompl_A_F T) hx

theorem projA_apply_of_mem_F {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) {x : QVec n}
    (hx : x ∈ subspaceF T) : projA T x = 0 :=
  (Submodule.projection_apply_eq_zero_iff (isCompl_A_F T)).mpr hx

theorem projF_mem {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (x : QVec n) :
    projF T x ∈ subspaceF T := by
  have hsum : projA T x + projF T x = x := by
    simp [projF]
  have hcod : subspaceA T ⊔ subspaceF T = ⊤ := (isCompl_A_F T).codisjoint.eq_top
  obtain ⟨a, ha, f, hf, haf⟩ := Submodule.mem_sup.mp (hcod ▸ Submodule.mem_top (x := x))
  have hpa : projA T x = a := by
    rw [← haf, map_add, projA_apply_of_mem_A T ha, projA_apply_of_mem_F T hf, add_zero]
  have hpf : projF T x = f := by
    have : projA T x + projF T x = a + f := hsum.trans haf.symm
    rw [hpa] at this
    exact add_left_cancel this
  rwa [hpf]

theorem projF_apply_of_mem_F {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) {x : QVec n}
    (hx : x ∈ subspaceF T) : projF T x = x := by
  simp [projF, projA_apply_of_mem_F T hx]

theorem projF_apply_of_mem_A {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) {x : QVec n}
    (hx : x ∈ subspaceA T) : projF T x = 0 := by
  simp [projF, projA_apply_of_mem_A T hx]

theorem projA_add_projF {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    projA T + projF T = 1 := by
  apply LinearMap.ext
  intro x
  simp [projF]

theorem projA_mul_projF {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    projA T * projF T = 0 := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_apply, projA_apply_of_mem_F T (projF_mem T x), LinearMap.zero_apply]

theorem projF_mul_projA {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    projF T * projA T = 0 := by
  apply LinearMap.ext
  intro x
  rw [Module.End.mul_apply, projF_apply_of_mem_A T (projA_mem T x), LinearMap.zero_apply]

private theorem T_Q_comm_M_A {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    Commute (T_Q T) (M_A T) := by
  have hc : Commute (T_Q T) ((T_Q T ^ universalPeriod n - 1) ^ n * T_Q T ^ n) := by
    refine Commute.mul_right ?_ (Commute.pow_right (Commute.refl _) n)
    exact Commute.pow_right
      (Commute.sub_right (Commute.pow_right (Commute.refl _) _) (Commute.one_right _)) n
  exact hc

theorem subspaceA_invariant {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    ∀ ⦃x : QVec n⦄, x ∈ subspaceA T → T_Q T x ∈ subspaceA T := by
  intro x hx
  rw [subspaceA, LinearMap.mem_ker] at hx ⊢
  rw [← Module.End.mul_apply, ← (T_Q_comm_M_A T).eq, Module.End.mul_apply, hx, map_zero]

theorem subspaceF_invariant {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    ∀ ⦃x : QVec n⦄, x ∈ subspaceF T → T_Q T x ∈ subspaceF T := by
  intro x hx
  obtain ⟨y, rfl⟩ := hx
  exact ⟨T_Q T y, by rw [← Module.End.mul_apply, ← (T_Q_comm_M_A T).eq, Module.End.mul_apply]⟩

theorem subspaceA_pow_invariant {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (k : ℕ)
    {x : QVec n} (hx : x ∈ subspaceA T) : (T_Q T ^ k) x ∈ subspaceA T := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact subspaceA_invariant T ih

theorem subspaceF_pow_invariant {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (k : ℕ)
    {x : QVec n} (hx : x ∈ subspaceF T) : (T_Q T ^ k) x ∈ subspaceF T := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact subspaceF_invariant T ih

theorem projA_comm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    projA T * T_Q T = T_Q T * projA T := by
  apply LinearMap.ext
  intro x
  have hx : x = projA T x + projF T x := by
    rw [← LinearMap.add_apply, projA_add_projF T, Module.End.one_apply]
  have h1 : projA T (T_Q T x) = T_Q T (projA T x) := by
    conv_lhs => rw [hx, map_add, map_add]
    rw [projA_apply_of_mem_A T (subspaceA_invariant T (projA_mem T x)),
      projA_apply_of_mem_F T (subspaceF_invariant T (projF_mem T x)), add_zero]
  exact h1

theorem projF_comm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) :
    projF T * T_Q T = T_Q T * projF T := by
  calc
    projF T * T_Q T = (1 - projA T) * T_Q T := rfl
    _ = T_Q T - projA T * T_Q T := by rw [sub_mul, one_mul]
    _ = T_Q T - T_Q T * projA T := by rw [projA_comm T]
    _ = T_Q T * (1 - projA T) := by rw [mul_sub, mul_one]
    _ = T_Q T * projF T := rfl

private theorem X_pow_sub_one_dvd_mul (p s : ℕ) {R : Type*} [CommRing R] :
    (X ^ p - 1 : R[X]) ∣ X ^ (s * p) - 1 := by
  rw [mul_comm, pow_mul]
  have h := sub_dvd_pow_sub_pow (X ^ p : R[X]) 1 s
  simpa using h

/-- For every `s ≥ 1`, `(T^{s p} - 1)^n (T^{s p})^n` annihilates `𝒜`. -/
theorem annihilates_on_A_apply {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) {s : ℕ} (hs : 0 < s)
    {x : QVec n} (hx : x ∈ subspaceA T) :
    ((T_Q T ^ (s * universalPeriod n) - 1) ^ n) (((T_Q T ^ (s * universalPeriod n)) ^ n) x) = 0 := by
  let p := universalPeriod n
  have hp : 0 < p := universalPeriod_pos n
  have hsp : 1 ≤ s * p := Nat.mul_pos hs hp
  have hle : n ≤ s * p * n := Nat.le_mul_of_pos_left n hsp
  have hdvd1 : (X ^ p - 1 : ℚ[X]) ^ n ∣ (X ^ (s * p) - 1) ^ n :=
    pow_dvd_pow_of_dvd (X_pow_sub_one_dvd_mul p s) n
  have hdvd2 : (X : ℚ[X]) ^ n ∣ (X ^ (s * p)) ^ n := by
    rw [← pow_mul]
    exact pow_dvd_pow X hle
  obtain ⟨Q, hQ⟩ := mul_dvd_mul hdvd1 hdvd2
  have hQ' : (X ^ (s * p) - 1 : ℚ[X]) ^ n * (X ^ (s * p)) ^ n = Q * ((X ^ p - 1) ^ n * X ^ n) := by
    rw [hQ, mul_comm]
  have heval := congrArg (Polynomial.aeval (T_Q T)) hQ'
  simp only [map_mul, map_pow, map_sub, map_one, Polynomial.aeval_X] at heval
  have hM : (T_Q T ^ p - 1) ^ n * T_Q T ^ n = M_A T := rfl
  rw [hM] at heval
  have hx0 : M_A T x = 0 := hx
  have hfx := congrArg (fun f : Module.End ℚ (QVec n) => f x) heval
  dsimp only [Module.End.mul_apply] at hfx
  rw [hfx, hx0, map_zero]

/-- `Differences.Annihilates` on the restricted endomorphism `T_Q|_𝒜` at period `s * p`. -/
theorem annihilates_on_A {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) {s : ℕ} (hs : 0 < s) :
    Annihilates ((T_Q T).restrict (subspaceA_invariant T)) (s * universalPeriod n) n := by
  intro ⟨x, hx⟩
  ext i
  let A_end : Module.End ℚ (subspaceA T) := (T_Q T).restrict (subspaceA_invariant T)
  have hpow : ∀ k (y : subspaceA T),
      ((A_end ^ k) y : QVec n) = (T_Q T ^ k) (y : QVec n) := by
    intro k y
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply,
        LinearMap.coe_restrict_apply, ih]
  have hsubpow : ∀ k (y : subspaceA T),
      (((A_end ^ (s * universalPeriod n) - (1 : Module.End ℚ (subspaceA T))) ^ k) y : QVec n) =
        (((T_Q T ^ (s * universalPeriod n) - (1 : Module.End ℚ (QVec n))) ^ k) (y : QVec n)) := by
    intro k y
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply,
        LinearMap.sub_apply, LinearMap.sub_apply, Module.End.one_apply, Module.End.one_apply,
        Submodule.coe_sub, hpow, ih]
  have h1 : ((A_end ^ (s * universalPeriod n)) ^ n) ⟨x, hx⟩ =
      (A_end ^ (s * universalPeriod n * n)) ⟨x, hx⟩ := by
    rw [← pow_mul]
  have h2 : (T_Q T ^ (s * universalPeriod n * n)) x = ((T_Q T ^ (s * universalPeriod n)) ^ n) x := by
    rw [pow_mul]
  change (((A_end ^ (s * universalPeriod n) - (1 : Module.End ℚ (subspaceA T))) ^ n)
    (((A_end ^ (s * universalPeriod n)) ^ n) ⟨x, hx⟩) : QVec n) i = 0
  rw [hsubpow n _, h1, hpow (s * universalPeriod n * n) ⟨x, hx⟩]
  change ((T_Q T ^ (s * universalPeriod n) - 1) ^ n) ((T_Q T ^ (s * universalPeriod n * n)) x) i = 0
  rw [h2]
  have h0 := annihilates_on_A_apply T hs hx
  exact congrFun h0 i

/-- On `ℱ`, `T^s` has no nontrivial fixed vectors for any `s ≥ 1`. -/
theorem no_fixed_on_F {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) {s : ℕ} (hs : 0 < s) :
    ∀ v ∈ subspaceF T, (T_Q T ^ s) v = v → v = 0 := by
  intro v hv hfix
  obtain ⟨w, rfl⟩ := hv
  apply embedQC_injective
  rw [embedQC_zero]
  let A : Matrix (Fin n) (Fin n) ℚ := T.map (Int.castRingHom ℚ)
  let f : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (A.map (algebraMap ℚ ℂ))
  let p := universalPeriod n
  let P : ℂ[X] := (X ^ p - 1) ^ n * X ^ n
  have hMC : M_C_rat A = Polynomial.aeval f P := M_C_rat_eq_aeval A
  have hfin : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
  have hv_fix : (f ^ s - 1) (M_C_rat A (embedQC w)) = 0 := by
    rw [LinearMap.sub_apply, Module.End.one_apply, ← embedQC_M_A_rat, ← M_A_eq_M_A_rat,
      ← embedQC_toLin'_pow, ← toLin'_T_Q, hfix, sub_self]
  let supp := SLC.Spectral.primarySupport f (embedQC w)
  have hw_sum : embedQC w = ∑ μ ∈ supp, SLC.Spectral.primaryPart f μ (embedQC w) :=
    (SLC.Spectral.sum_primaryPart f (embedQC w)).symm
  have hv_sum : M_C_rat A (embedQC w) =
      ∑ μ ∈ supp, M_C_rat A (SLC.Spectral.primaryPart f μ (embedQC w)) := by
    conv_lhs => rw [hw_sum]
    simp only [map_sum]
  have hmem : ∀ μ ∈ supp,
      (f ^ s - 1) (M_C_rat A (SLC.Spectral.primaryPart f μ (embedQC w))) ∈
        f.maxGenEigenspace μ := by
    intro μ _
    rw [show f ^ s - 1 = Polynomial.aeval f ((X : ℂ[X]) ^ s - 1) by simp, hMC]
    exact mem_maxGenEigenspace_of_aeval f ((X : ℂ[X]) ^ s - 1) μ
      (mem_maxGenEigenspace_of_aeval f P μ (SLC.Spectral.primaryPart_mem f μ (embedQC w)))
  have hsum_zero : ∑ μ ∈ supp,
      (f ^ s - 1) (M_C_rat A (SLC.Spectral.primaryPart f μ (embedQC w))) = 0 := by
    rw [← map_sum, ← hv_sum, hv_fix]
  have hind := (iSupIndep_iff_finsetSum_eq_imp_eq f.maxGenEigenspace).mp
    f.independent_maxGenEigenspace supp
    (fun μ => (f ^ s - 1) (M_C_rat A (SLC.Spectral.primaryPart f μ (embedQC w))))
    (fun _ => 0)
    (fun μ hμ => ⟨hmem μ hμ, Submodule.zero_mem _⟩)
    (by simpa using hsum_zero)
  have hzero_comp : ∀ μ ∈ supp, M_C_rat A (SLC.Spectral.primaryPart f μ (embedQC w)) = 0 := by
    intro μ hμ
    let u := SLC.Spectral.primaryPart f μ (embedQC w)
    have hnil : (SLC.Spectral.shift f μ ^ n) u = 0 := by
      have h := SLC.Spectral.primaryPart_shift_pow f μ (embedQC w)
      rwa [hfin] at h
    have hnil_MC : (SLC.Spectral.shift f μ ^ n) (M_C_rat A u) = 0 := by
      have hcomm : Commute (Polynomial.aeval f ((X - C μ) ^ n)) (M_C_rat A) := by
        rw [hMC]
        exact commute_aeval f _ P
      rw [map_pow, aeval_shift] at hcomm
      rw [← Module.End.mul_apply, hcomm.eq, Module.End.mul_apply, hnil, map_zero]
    by_cases hμs : μ ^ s = 1
    · by_cases hμ0 : M_C_rat A u = 0
      · exact hμ0
      · exfalso
        obtain ⟨y, hy0, heig⟩ := SLC.Spectral.eigenvector_of_component f hμ0 hnil_MC
        have hroot := aeval_root_of_eigenvector A hy0 heig
        have hμp : μ ^ p = 1 := root_of_unity_pow_universalPeriod A hroot hs hμs
        have hdvd1 : X - C μ ∣ X ^ p - 1 := Polynomial.dvd_iff_isRoot.mpr (by simp [hμp])
        obtain ⟨Q, hQ⟩ := pow_dvd_pow_of_dvd hdvd1 n
        have hP : P = (X ^ n * Q) * (X - C μ) ^ n := by
          dsimp only [P]
          rw [hQ]
          ring
        have hkill : M_C_rat A u = 0 := by
          rw [hMC, hP, map_mul, Module.End.mul_apply, map_pow, aeval_shift, hnil, map_zero]
        exact hμ0 hkill
    · have hXeval : (X ^ s - 1 : ℂ[X]).eval μ ≠ 0 := by
        simp [hμs, sub_ne_zero]
      obtain ⟨A_poly, B_poly, hAB⟩ := coprime_X_sub_C_pow_of_eval_ne_zero (X ^ s - 1) hXeval n
      have h1 := congrArg (Polynomial.aeval f) hAB
      rw [map_add, map_mul, map_mul, map_one, map_pow, aeval_shift, map_sub, map_pow, map_one,
        Polynomial.aeval_X] at h1
      have hcomp := congrArg (fun g : Module.End ℂ (Fin n → ℂ) => g (M_C_rat A u)) h1
      simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply] at hcomp
      have h_fix_u : (f ^ s - 1) (M_C_rat A u) = 0 := hind μ hμ
      rw [hnil_MC, map_zero, zero_add, h_fix_u, map_zero] at hcomp
      exact hcomp.symm
  rw [M_A_eq_M_A_rat, embedQC_M_A_rat]
  change M_C_rat A (embedQC w) = 0
  rw [hv_sum]
  exact Finset.sum_eq_zero hzero_comp

/-- For any `s`-periodic forcing `d`, there is a unique `s`-periodic rational particular
solution `u_t ∈ ℱ` satisfying `u_{t+1} = T u_t + projF d_t`. -/
theorem exists_unique_periodic_on_F {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {s : ℕ} (hs : 0 < s) (d : ℕ → QVec n) (hd : ∀ t, d (t + s) = d t) :
    ∃! u : ℕ → QVec n,
      (∀ t, u t ∈ subspaceF T) ∧
      Orbit (T_Q T) (fun t => projF T (d t)) u ∧
      (∀ t, u (t + s) = u t) := by
  let F_end : Module.End ℚ (subspaceF T) := (T_Q T).restrict (subspaceF_invariant T)
  let G_end : Module.End ℚ (subspaceF T) := 1 - F_end ^ s
  have hF_pow : ∀ k (y : subspaceF T),
      ((F_end ^ k) y : QVec n) = (T_Q T ^ k) (y : QVec n) := by
    intro k y
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply,
        LinearMap.coe_restrict_apply, ih]
  have hG_inj : Function.Injective G_end := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have hy' : (y : QVec n) - (T_Q T ^ s) (y : QVec n) = 0 := by
      have := congrArg Subtype.val hy
      simpa [G_end, LinearMap.sub_apply, Module.End.one_apply, hF_pow] using this
    have hfix : (T_Q T ^ s) (y : QVec n) = (y : QVec n) := (sub_eq_zero.mp hy').symm
    exact Subtype.ext (no_fixed_on_F T hs (y : QVec n) y.2 hfix)
  have hG_surj : Function.Surjective G_end :=
    LinearMap.injective_iff_surjective.mp hG_inj
  let w : subspaceF T :=
    ∑ j ∈ Finset.range s, (F_end ^ (s - 1 - j)) ⟨projF T (d j), projF_mem T (d j)⟩
  obtain ⟨u₀, hu₀⟩ := hG_surj w
  let u_sub : ℕ → subspaceF T := Nat.rec (motive := fun _ => subspaceF T) u₀
    (fun t cur => F_end cur + ⟨projF T (d t), projF_mem T (d t)⟩)
  let u : ℕ → QVec n := fun t => (u_sub t).val
  have hu_mem : ∀ t, u t ∈ subspaceF T := fun t => (u_sub t).2
  have hu_orb : Orbit (T_Q T) (fun t => projF T (d t)) u := by
    intro t
    rfl
  have hu_step_sub : ∀ k : ℕ, u_sub k =
      (F_end ^ k) u₀ +
        ∑ j ∈ Finset.range k, (F_end ^ (k - 1 - j)) ⟨projF T (d j), projF_mem T (d j)⟩ := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Module.End.one_apply, Finset.range_zero, Finset.sum_empty, add_zero]
      rfl
    | succ k ih =>
      have hk : ∀ j ∈ Finset.range k, k - 1 - j + 1 = k - j := by
        intro j hj
        rw [Finset.mem_range] at hj
        omega
      change F_end (u_sub k) + ⟨projF T (d k), projF_mem T (d k)⟩ = _
      rw [ih, map_add, map_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
        pow_zero, Module.End.one_apply, ← add_assoc]
      congr 1
      congr 1
      · simp [pow_succ', Module.End.mul_apply]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [← Module.End.mul_apply, ← pow_succ', hk j hj]
  have hu_s : u s = u 0 := by
    have hs_sub : u_sub s = u₀ := by
      have h0 := hu_step_sub s
      have heq : (F_end ^ s) u₀ + w = u₀ := by
        have hG : u₀ - (F_end ^ s) u₀ = w := hu₀
        exact add_eq_of_eq_sub' hG.symm
      simpa [w, Module.End.mul_apply] using h0.trans heq
    exact congrArg Subtype.val hs_sub
  have hdF : ∀ t, projF T (d (t + s)) = projF T (d t) := fun t => by rw [hd t]
  have hu_per : ∀ t, u (t + s) = u t := repeats hu_orb hdF hu_s
  refine ⟨u, ⟨hu_mem, hu_orb, hu_per⟩, ?_⟩
  intro v ⟨hv_mem, hv_orb, hv_per⟩
  have hv0 : v 0 = u 0 := by
    have hdiff := difference hv_orb hu_orb s
    have hv_s : v s = v 0 := by simpa using hv_per 0
    have hu_s' : u s = u 0 := by simpa using hu_per 0
    rw [hv_s, hu_s'] at hdiff
    have hv_sub : v 0 - u 0 ∈ subspaceF T := Submodule.sub_mem _ (hv_mem 0) (hu_mem 0)
    exact sub_eq_zero.mp (no_fixed_on_F T hs _ hv_sub hdiff.symm)
  funext t
  induction t with
  | zero => exact hv0
  | succ t ih => rw [hv_orb t, hu_orb t, ih]

end RationalPrimary

/-! ## Section 2: Cesàro Mean Positivity (`lem:br-positive`, Lemma 56) -/

section CesaroPositivity

/-- Finite geometric sum bound for a unit complex number `ω ≠ 1`. -/
theorem geom_sum_unit_bound {ω : ℂ} (hω : ‖ω‖ = 1) (hne : ω ≠ 1) (M : ℕ) :
    ‖∑ t ∈ Finset.range M, ω ^ t‖ ≤ 2 / ‖1 - ω‖ := by
  rw [geom_sum_eq hne, norm_div]
  have hden : ‖ω - 1‖ = ‖1 - ω‖ := norm_sub_rev ω 1
  rw [hden]
  refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, hω, one_pow, norm_one, one_add_one_eq_two]

/-- Orthogonality of Cesàro second moments for a finite sum of unit frequencies. -/
theorem cesaro_norm_sq_tendsto {S : Finset ℂ} (hunit : ∀ ω ∈ S, ‖ω‖ = 1) (c : ℂ → ℂ) :
    Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, ‖∑ ω ∈ S, c ω * ω ^ t‖ ^ 2)
      atTop (𝓝 (∑ ω ∈ S, ‖c ω‖ ^ 2)) :=
  SLC.Spectral.rmean_square (s := S) (z := id) c hunit (fun _ _ _ _ h => h)

/-- Cesàro mean of the real part converges to the frequency-`1` coefficient. -/
theorem cesaro_re_tendsto {S : Finset ℂ} (hunit : ∀ ω ∈ S, ‖ω‖ = 1) (c : ℂ → ℂ) :
    Tendsto (fun M : ℕ => (M : ℝ)⁻¹ * ∑ t ∈ Finset.range M, (∑ ω ∈ S, c ω * ω ^ t).re)
      atTop (𝓝 (if (1 : ℂ) ∈ S then (c 1).re else 0)) := by
  have h := SLC.Spectral.rmean_wave (s := S) (z := id) c hunit
  have hconst : SLC.Spectral.constantTerm S id c = if (1 : ℂ) ∈ S then c 1 else 0 := by
    classical
    unfold SLC.Spectral.constantTerm
    by_cases h1 : (1 : ℂ) ∈ S
    · rw [if_pos h1, Finset.sum_eq_single_of_mem (1 : ℂ) h1]
      · simp
      · intro ω _ hne
        simp [hne]
    · rw [if_neg h1]
      refine Finset.sum_eq_zero fun ω hω => ?_
      have hne : ω ≠ 1 := fun eq => h1 (eq ▸ hω)
      simp [hne]
  rw [hconst] at h
  have hre : (if (1 : ℂ) ∈ S then c 1 else 0).re = if (1 : ℂ) ∈ S then (c 1).re else 0 := by
    split_ifs <;> simp
  rw [hre] at h
  exact h

/-- Lemma 56 (`lem:br-positive`): any real-valued nonvanishing trigonometric polynomial
whose negative part tends to zero has frequency `1` in its support with strictly positive
coefficient. -/
theorem cesaro_positive_frequency {S : Finset ℂ} (hunit : ∀ ω ∈ S, ‖ω‖ = 1) (c : ℂ → ℂ)
    (hreal : ∀ t : ℕ, (∑ ω ∈ S, c ω * ω ^ t).im = 0)
    (hne : ∃ ω ∈ S, c ω ≠ 0)
    (hnonneg : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ t ≥ N, -ε ≤ (∑ ω ∈ S, c ω * ω ^ t).re) :
    (1 : ℂ) ∈ S ∧ 0 < (c 1).re := by
  let D : ℕ → ℂ := fun t => ∑ ω ∈ S, c ω * ω ^ t
  let x : ℕ → ℝ := fun t => max 0 (D t).re
  have hx : ∀ᶠ t in atTop, 0 ≤ x t := Eventually.of_forall fun t => le_max_left 0 _
  have he : Tendsto (fun t => (x t : ℂ) - SLC.Spectral.wave S id c t) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hnonneg (ε / 2) (half_pos hε)
    refine ⟨N, fun t ht => ?_⟩
    have hdiff : (x t : ℂ) - SLC.Spectral.wave S id c t = ((x t - (D t).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [SLC.Spectral.wave, D]
      · simp [SLC.Spectral.wave, D, hreal t]
    have hnn : (0 : ℝ) ≤ x t - (D t).re := sub_nonneg.mpr (le_max_right (0 : ℝ) (D t).re)
    have hle : x t - (D t).re ≤ ε / 2 := by
      rcases le_total (0 : ℝ) (D t).re with hpos | hneg
      · simp only [x, max_eq_right hpos, sub_self]
        linarith
      · simp only [x, max_eq_left hneg, zero_sub]
        exact neg_le.mp (hN t ht)
    calc
      dist ((x t : ℂ) - SLC.Spectral.wave S id c t) 0
          = ‖((x t - (D t).re : ℝ) : ℂ)‖ := by rw [dist_zero_right, hdiff]
      _ = x t - (D t).re := by rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      _ ≤ ε / 2 := hle
      _ < ε := half_lt_self hε
  obtain ⟨ω, hωS, hω1, hpos, _⟩ :=
    SLC.Spectral.frequency_one_pos (s := S) (z := id) (a := c) hunit (fun _ _ _ _ h => h) hne hx he
  change ω = 1 at hω1
  subst hω1
  exact ⟨hωS, hpos⟩

end CesaroPositivity

/-! ## Section 3: Quotient Closure, Height Bounds, and Proposition 68 -/

section QuotientAndProp68

private theorem sup_invariant {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {V : Submodule ℚ (QVec n)} (hVinv : ∀ v ∈ V, T_Q T v ∈ V) :
    ∀ x ∈ subspaceA T ⊔ V, T_Q T x ∈ subspaceA T ⊔ V := by
  intro x hx
  obtain ⟨a, ha, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
  rw [map_add]
  exact Submodule.add_mem _
    (Submodule.mem_sup_left (subspaceA_invariant T ha))
    (Submodule.mem_sup_right (hVinv v hv))

/-- Quotient state space `ℚ^n / (𝒜 ⊕ V)`. -/
def Q_mod {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (V : Submodule ℚ (QVec n)) : Type :=
  QVec n ⧸ (subspaceA T ⊔ V)

instance {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (V : Submodule ℚ (QVec n)) :
    AddCommGroup (Q_mod T V) :=
  inferInstanceAs (AddCommGroup (QVec n ⧸ (subspaceA T ⊔ V)))

instance {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (V : Submodule ℚ (QVec n)) :
    Module ℚ (Q_mod T V) :=
  inferInstanceAs (Module ℚ (QVec n ⧸ (subspaceA T ⊔ V)))

/-- Canonical quotient projection `R : ℚ^n → ℚ^n / (𝒜 ⊕ V)`. -/
def R_proj {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (V : Submodule ℚ (QVec n)) :
    QVec n →ₗ[ℚ] Q_mod T V :=
  Submodule.mkQ (subspaceA T ⊔ V)

/-- Induced quotient endomorphism `D_quot : ℚ^n / (𝒜 ⊕ V) → ℚ^n / (𝒜 ⊕ V)`. -/
def D_quot {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (V : Submodule ℚ (QVec n))
    (hVinv : ∀ v ∈ V, T_Q T v ∈ V) : Module.End ℚ (Q_mod T V) :=
  Submodule.mapQ (subspaceA T ⊔ V) (subspaceA T ⊔ V) (T_Q T)
    (fun x hx => sup_invariant T hVinv x hx)

theorem D_quot_comm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (V : Submodule ℚ (QVec n))
    (hVinv : ∀ v ∈ V, T_Q T v ∈ V) (x : QVec n) :
    D_quot T V hVinv (R_proj T V x) = R_proj T V (T_Q T x) :=
  rfl

theorem D_quot_pow_comm {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (V : Submodule ℚ (QVec n))
    (hVinv : ∀ v ∈ V, T_Q T v ∈ V) (k : ℕ) (x : QVec n) :
    (D_quot T V hVinv ^ k) (R_proj T V x) = R_proj T V ((T_Q T ^ k) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, D_quot_comm, pow_succ', Module.End.mul_apply]

private theorem mem_V_of_mem_sup_of_mem_F {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {V : Submodule ℚ (QVec n)} (hVF : V ≤ subspaceF T) {x : QVec n}
    (hxsup : x ∈ subspaceA T ⊔ V) (hxF : x ∈ subspaceF T) : x ∈ V := by
  obtain ⟨a, ha, v, hv, rfl⟩ := Submodule.mem_sup.mp hxsup
  have haF : a ∈ subspaceF T := by
    have : a = (a + v) - v := by abel
    rw [this]
    exact Submodule.sub_mem _ hxF (hVF hv)
  have ha0 : a = 0 := (Submodule.disjoint_def.mp (disjoint_A_F T)) a ha haF
  simpa [ha0] using hv

/-- On `ℚ^n / (𝒜 ⊕ V)`, `D_quot^s - 1` is injective for every `s ≥ 1`. -/
theorem D_quot_no_fixed {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) {V : Submodule ℚ (QVec n)}
    (hVF : V ≤ subspaceF T) (hVinv : ∀ v ∈ V, T_Q T v ∈ V) {s : ℕ} (hs : 0 < s) :
    ∀ y : Q_mod T V, (D_quot T V hVinv ^ s) y = y → y = 0 := by
  intro y hy
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective (subspaceA T ⊔ V) y
  change (D_quot T V hVinv ^ s) (R_proj T V x) = R_proj T V x at hy
  rw [D_quot_pow_comm] at hy
  have hmem : (T_Q T ^ s) x - x ∈ subspaceA T ⊔ V := by
    change Submodule.mkQ (subspaceA T ⊔ V) ((T_Q T ^ s) x) =
      Submodule.mkQ (subspaceA T ⊔ V) x at hy
    rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, hy, sub_self]
  have hx : x = projA T x + projF T x := by
    rw [← LinearMap.add_apply, projA_add_projF T, Module.End.one_apply]
  have hA : (T_Q T ^ s) (projA T x) - projA T x ∈ subspaceA T :=
    Submodule.sub_mem _ (subspaceA_pow_invariant T s (projA_mem T x)) (projA_mem T x)
  have hF_sup : (T_Q T ^ s) (projF T x) - projF T x ∈ subspaceA T ⊔ V := by
    have heq : (T_Q T ^ s) (projF T x) - projF T x =
        ((T_Q T ^ s) x - x) - ((T_Q T ^ s) (projA T x) - projA T x) := by
      conv_lhs => rw [show projF T x = x - projA T x from by rw [eq_sub_iff_add_eq', ← hx]]
      rw [map_sub]
      abel
    rw [heq]
    exact Submodule.sub_mem _ hmem (Submodule.mem_sup_left hA)
  have hF_mem : (T_Q T ^ s) (projF T x) - projF T x ∈ subspaceF T :=
    Submodule.sub_mem _ (subspaceF_pow_invariant T s (projF_mem T x)) (projF_mem T x)
  have hV_mem : (T_Q T ^ s) (projF T x) - projF T x ∈ V :=
    mem_V_of_mem_sup_of_mem_F T hVF hF_sup hF_mem
  have hV_inv_s : ∀ ⦃z : QVec n⦄, z ∈ V → (T_Q T ^ s - 1) z ∈ V := by
    intro z hz
    have hpowV : ∀ k, (T_Q T ^ k) z ∈ V := by
      intro k
      induction k with
      | zero => simpa using hz
      | succ k ih =>
        rw [pow_succ', Module.End.mul_apply]
        exact hVinv _ ih
    exact Submodule.sub_mem _ (hpowV s) hz
  let G_V : Module.End ℚ V := (T_Q T ^ s - 1).restrict hV_inv_s
  have hGV_inj : Function.Injective G_V := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz' : (T_Q T ^ s) (z : QVec n) - (z : QVec n) = 0 := by
      have := congrArg Subtype.val hz
      simpa [G_V, LinearMap.sub_apply, Module.End.one_apply] using this
    exact Subtype.ext (no_fixed_on_F T hs (z : QVec n) (hVF z.2) (sub_eq_zero.mp hz'))
  have hGV_surj : Function.Surjective G_V :=
    LinearMap.injective_iff_surjective.mp hGV_inj
  obtain ⟨v, hv⟩ := hGV_surj ⟨(T_Q T ^ s) (projF T x) - projF T x, hV_mem⟩
  have hv_eq : (T_Q T ^ s - 1) (v : QVec n) = (T_Q T ^ s - 1) (projF T x) := by
    have := congrArg Subtype.val hv
    simpa [G_V] using this
  have hdiff_fix : (T_Q T ^ s) ((v : QVec n) - projF T x) = (v : QVec n) - projF T x := by
    have h0 : (T_Q T ^ s - 1) ((v : QVec n) - projF T x) = 0 := by
      rw [map_sub, hv_eq, sub_self]
    rw [LinearMap.sub_apply, Module.End.one_apply] at h0
    exact sub_eq_zero.mp h0
  have hdiff_zero : (v : QVec n) - projF T x = 0 :=
    no_fixed_on_F T hs _ (Submodule.sub_mem _ (hVF v.2) (projF_mem T x)) hdiff_fix
  have hfxV : projF T x ∈ V := by
    have : (v : QVec n) = projF T x := sub_eq_zero.mp hdiff_zero
    rw [← this]
    exact v.2
  change R_proj T V x = 0
  rw [show R_proj T V x = 0 from (Submodule.Quotient.mk_eq_zero (subspaceA T ⊔ V)).mpr ?_]
  rw [hx]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (projA_mem T x))
    (Submodule.mem_sup_right hfxV)

/-- Quotient closure characterization: `R(z_s) = R(z_0) ↔ projF(z_0) - u_0 ∈ V`. -/
theorem quotient_closes_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {V : Submodule ℚ (QVec n)} (hVF : V ≤ subspaceF T) (hVinv : ∀ v ∈ V, T_Q T v ∈ V)
    {s : ℕ} (hs : 0 < s) {d z u : ℕ → QVec n}
    (hz : Orbit (T_Q T) d z)
    (hu_mem : ∀ t, u t ∈ subspaceF T)
    (hu_orb : Orbit (T_Q T) (fun t => projF T (d t)) u)
    (hu_per : u s = u 0) :
    R_proj T V (z s) = R_proj T V (z 0) ↔ projF T (z 0) - u 0 ∈ V := by
  have hRz : Orbit (D_quot T V hVinv) (fun t => R_proj T V (d t)) (fun t => R_proj T V (z t)) :=
    project (R_proj T V) (D_quot T V hVinv) (D_quot_comm T V hVinv) hz
  have hd_eq : ∀ t, R_proj T V (projF T (d t)) = R_proj T V (d t) := by
    intro t
    have hadd := congrArg (R_proj T V) (LinearMap.ext_iff.mp (projA_add_projF T) (d t))
    simp only [LinearMap.add_apply, Module.End.one_apply, map_add] at hadd
    have hA0 : R_proj T V (projA T (d t)) = 0 :=
      (Submodule.Quotient.mk_eq_zero (subspaceA T ⊔ V)).mpr
        (Submodule.mem_sup_left (projA_mem T (d t)))
    rw [hA0, zero_add] at hadd
    exact hadd
  have hRu : Orbit (D_quot T V hVinv) (fun t => R_proj T V (d t)) (fun t => R_proj T V (u t)) := by
    have h := project (R_proj T V) (D_quot T V hVinv) (D_quot_comm T V hVinv) hu_orb
    simpa only [hd_eq] using h
  have hRu_per : R_proj T V (u s) = R_proj T V (u 0) := congrArg (R_proj T V) hu_per
  have hcl := closes_iff hRz hRu hRu_per (D_quot_no_fixed T hVF hVinv hs)
  rw [hcl, ← sub_eq_zero, ← map_sub]
  change (subspaceA T ⊔ V).mkQ (z 0 - u 0) = 0 ↔ projF T (z 0) - u 0 ∈ V
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have hz0 : z 0 = projA T (z 0) + projF T (z 0) := by
    rw [← LinearMap.add_apply, projA_add_projF T, Module.End.one_apply]
  constructor
  · intro hmem
    have hF_sup : projF T (z 0) - u 0 ∈ subspaceA T ⊔ V := by
      rw [show projF T (z 0) - u 0 = (z 0 - u 0) - projA T (z 0) by
        nth_rw 2 [hz0]; abel]
      exact Submodule.sub_mem _ hmem (Submodule.mem_sup_left (projA_mem T (z 0)))
    have hF_mem : projF T (z 0) - u 0 ∈ subspaceF T :=
      Submodule.sub_mem _ (projF_mem T (z 0)) (hu_mem 0)
    exact mem_V_of_mem_sup_of_mem_F T hVF hF_sup hF_mem
  · intro hV
    rw [show z 0 - u 0 = projA T (z 0) + (projF T (z 0) - u 0) by
      nth_rw 1 [hz0]; abel]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (projA_mem T (z 0)))
      (Submodule.mem_sup_right hV)

private theorem mulVec_pow_map {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ)
    (k : ℕ) (v : Fin m → ℂ) (μ : ℂ)
    (h : (M.map (algebraMap ℚ ℂ)) *ᵥ v = μ • v) :
    ((M ^ k).map (algebraMap ℚ ℂ)) *ᵥ v = μ ^ k • v := by
  have hpow : (M ^ k).map (algebraMap ℚ ℂ) = (M.map (algebraMap ℚ ℂ)) ^ k := by
    change (algebraMap ℚ ℂ).mapMatrix (M ^ k) = ((algebraMap ℚ ℂ).mapMatrix M) ^ k
    exact map_pow _ M k
  rw [hpow]
  clear hpow
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, h, smul_smul, pow_succ]

/-- In any rational basis of `ℚ^n / (𝒜 ⊕ V)`, the matrix of `D_quot` has no root of unity
as a complex eigenvalue. -/
theorem D_quot_no_root_of_unity {n m : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {V : Submodule ℚ (QVec n)} (hVF : V ≤ subspaceF T) (hVinv : ∀ v ∈ V, T_Q T v ∈ V)
    (B : Module.Basis (Fin m) ℚ (Q_mod T V)) :
    ∀ μ ∈ ((LinearMap.toMatrix B B (D_quot T V hVinv)).map (algebraMap ℚ ℂ)).charpoly.roots,
      ¬ ∃ k : ℕ, 0 < k ∧ μ ^ k = 1 := by
  let M : Matrix (Fin m) (Fin m) ℚ := LinearMap.toMatrix B B (D_quot T V hVinv)
  let M_C : Matrix (Fin m) (Fin m) ℂ := M.map (algebraMap ℚ ℂ)
  intro μ hμ ⟨k, hk, hμk⟩
  have he := (Polynomial.mem_roots M_C.charpoly_monic.ne_zero).mp hμ
  rw [Polynomial.IsRoot.def, Matrix.eval_charpoly] at he
  obtain ⟨v, hv, hker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr he
  have hMv : M_C *ᵥ v = μ • v := by
    have hm : Matrix.scalar (Fin m) μ = μ • (1 : Matrix (Fin m) (Fin m) ℂ) := by
      ext i j
      by_cases ij : i = j <;> simp [ij]
    rw [Matrix.sub_mulVec, hm, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hker
    exact hker.symm
  have hMkv : ((M ^ k - 1).map (algebraMap ℚ ℂ)) *ᵥ v = 0 := by
    have hmap : (M ^ k - 1).map (algebraMap ℚ ℂ) = (M ^ k).map (algebraMap ℚ ℂ) - 1 := by
      ext i j
      by_cases ij : i = j <;> simp [ij]
    rw [hmap, Matrix.sub_mulVec, Matrix.one_mulVec, mulVec_pow_map M k v μ hMv, hμk,
      one_smul, sub_self]
  have hdetC : ((M ^ k - 1).map (algebraMap ℚ ℂ)).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hMkv⟩
  have hdetQ : (M ^ k - 1).det = 0 := by
    apply (algebraMap ℚ ℂ).injective
    rw [map_zero, ← hdetC]
    exact RingHom.map_det (algebraMap ℚ ℂ) (M ^ k - 1)
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ
  have hMw : (M ^ k) *ᵥ w = w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hw
    exact hw
  let y : Q_mod T V := B.equivFun.symm w
  have hy0 : y ≠ 0 := by
    intro h0
    apply hw0
    have := congrArg B.equivFun h0
    rw [map_zero] at this
    simpa only [y, LinearEquiv.apply_symm_apply] using this
  have hyfix : (D_quot T V hVinv ^ k) y = y := by
    have hmat_pow : LinearMap.toMatrix B B (D_quot T V hVinv ^ k) = M ^ k := by
      change LinearMap.toMatrixAlgEquiv B (D_quot T V hVinv ^ k) =
        (LinearMap.toMatrixAlgEquiv B (D_quot T V hVinv)) ^ k
      exact map_pow _ _ _
    apply B.equivFun.injective
    have h1 : B.equivFun ((D_quot T V hVinv ^ k) y) =
        (LinearMap.toMatrix B B (D_quot T V hVinv ^ k)) *ᵥ (B.equivFun y) :=
      (LinearMap.toMatrix_mulVec_repr B B (D_quot T V hVinv ^ k) y).symm
    rw [h1, hmat_pow]
    simpa only [y, LinearEquiv.apply_symm_apply] using hMw
  exact hy0 (D_quot_no_fixed T hVF hVinv hk y hyfix)

/-- Applying `HeightUnconditional.lemma74_unconditional` to any `s`-periodic quotient orbit
`y_t = R(z_t)` represented in a rational basis `B` of `ℚ^n / (𝒜 ⊕ V)`. -/
theorem quotient_periodic_height_bound {n m b s u : ℕ}
    (T : Matrix (Fin n) (Fin n) ℤ)
    {V : Submodule ℚ (QVec n)} (hVF : V ≤ subspaceF T) (hVinv : ∀ v ∈ V, T_Q T v ∈ V)
    (B : Module.Basis (Fin m) ℚ (Q_mod T V))
    (hs : 0 < s)
    {d z : ℕ → QVec n}
    (hz : Orbit (T_Q T) d z)
    (hper : ∀ t, R_proj T V (z (t + s)) = R_proj T V (z t))
    (hb_den : (LinearMap.toMatrix B B (D_quot T V hVinv)).den ≤ 2 ^ b)
    (hb_num : ∀ i j, |(LinearMap.toMatrix B B (D_quot T V hVinv)).num i j| ≤ (2 ^ b : ℤ))
    (hu : ∀ t i, ‖((B.repr (R_proj T V (d t)) i : ℚ) : ℂ)‖ ≤ (2 : ℝ) ^ u)
    (t : ℕ) :
    2 + ‖fun i : Fin m => ((B.repr (R_proj T V (z t)) i : ℚ) : ℂ)‖ ≤
      (2 : ℝ) ^ (unconditionalWidth m b s u) := by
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
    rw [map_add, Finsupp.coe_add, Pi.add_apply] at hrep
    have hmul : (B.repr (D_quot T V hVinv (R_proj T V (z k)))) i =
        (M_Q *ᵥ (B.repr (R_proj T V (z k)))) i := by
      have hm := LinearMap.toMatrix_mulVec_repr B B (D_quot T V hVinv) (R_proj T V (z k))
      exact (congrFun hm i).symm
    rw [hmul] at hrep
    have hC := congrArg (fun qval : ℚ => (qval : ℂ)) hrep
    simp only [xC, eC, Pi.add_apply, Rat.cast_add, Matrix.mulVec, dotProduct,
      Rat.cast_sum, Rat.cast_mul, Matrix.map_apply, eq_ratCast] at hC ⊢
    exact hC
  exact lemma74_unconditional hs hq hb_den M_Z hb_num hu hno hxper hxrec t

/-- Linear form on `QVec n` given by dot product with `g : QVec n`. -/
def dotLin {n : ℕ} (g : QVec n) : QVec n →ₗ[ℚ] ℚ where
  toFun v := g ⬝ᵥ v
  map_add' x y := dotProduct_add g x y
  map_smul' c x := by
    simp [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- Rational cast of an integer orbit. -/
def castOrbit {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (d : ℕ → Z n) (x : Z n) (t : ℕ) :
    QVec n :=
  fun i => (orbit (update (fun i => T i)) d x t i : ℚ)

theorem castOrbit_is_orbit {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (d : ℕ → Z n) (x : Z n) :
    Orbit (T_Q T) (fun t i => (d t i : ℚ)) (castOrbit T d x) := by
  intro t
  ext i
  change ((∑ j, T i j * orbit (update (fun i => T i)) d x t j + d t i : ℤ) : ℚ) =
    (∑ j, (T i j : ℚ) * (orbit (update (fun i => T i)) d x t j : ℚ)) + (d t i : ℚ)
  simp

private theorem dotLin_castOrbit {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ) (d : ℕ → Z n) (x : Z n)
    (g : QVec n) (t : ℕ) :
    dotLin g (castOrbit T d x t) = ∑ i, g i * orbit (update (fun i => T i)) d x t i := by
  simp [dotLin, dotProduct, castOrbit]

private theorem pow_T_Q_mem_V {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {V : Submodule ℚ (QVec n)} (hVinv : ∀ v ∈ V, T_Q T v ∈ V)
    {v : QVec n} (hv : v ∈ V) (t : ℕ) :
    (T_Q T ^ t) v ∈ V := by
  induction t with
  | zero => simpa using hv
  | succ t ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact hVinv _ ih

private theorem residual_z_eq_residual_A {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {V : Submodule ℚ (QVec n)} (hVinv : ∀ v ∈ V, T_Q T v ∈ V)
    (d : ℕ → QVec n)
    (z u : ℕ → QVec n)
    (hz : Orbit (T_Q T) d z)
    (hu_orb : Orbit (T_Q T) (fun t => projF T (d t)) u)
    (hzu0 : projF T (z 0) - u 0 ∈ V)
    (g_row : QVec n) (hgV : ∀ v ∈ V, g_row ⬝ᵥ v = 0)
    (g_seq : Seq) :
    let a_orb : ℕ → subspaceA T := fun t => ⟨projA T (z t), projA_mem T (z t)⟩
    let g' : Seq := fun t => g_seq t - g_row ⬝ᵥ u t
    ∀ t, Differences.residual z (dotLin g_row) g_seq t =
      Differences.residual a_orb ((dotLin g_row).comp (subspaceA T).subtype) g' t := by
  intro a_orb g' t
  have hdecomp : ∀ k, z k - (projA T (z k) + u k) = (T_Q T ^ k) (projF T (z 0) - u 0) := by
    intro k
    induction k with
    | zero =>
      have hz0 : z 0 = projA T (z 0) + projF T (z 0) := by
        rw [← LinearMap.add_apply, projA_add_projF T, Module.End.one_apply]
      rw [pow_zero, Module.End.one_apply]
      nth_rw 1 [hz0]
      abel
    | succ k ih =>
      have hpa : projA T (z (k + 1)) = T_Q T (projA T (z k)) + projA T (d k) := by
        rw [hz k, map_add, ← Module.End.mul_apply, projA_comm T, Module.End.mul_apply]
      have hsum_d : projA T (d k) + projF T (d k) = d k := by
        rw [← LinearMap.add_apply, projA_add_projF T, Module.End.one_apply]
      have hstep : z (k + 1) - (projA T (z (k + 1)) + u (k + 1)) =
          T_Q T (z k - (projA T (z k) + u k)) := by
        rw [hpa, hz k, hu_orb k, map_sub, map_add]
        calc
          T_Q T (z k) + d k - (T_Q T (projA T (z k)) + projA T (d k) +
              (T_Q T (u k) + projF T (d k)))
              = T_Q T (z k) - T_Q T (projA T (z k)) - T_Q T (u k) +
                  (d k - (projA T (d k) + projF T (d k))) := by abel
          _ = T_Q T (z k) - (T_Q T (projA T (z k)) + T_Q T (u k)) + 0 := by
                  rw [hsum_d, sub_self, add_zero]
                  abel
          _ = T_Q T (z k) - (T_Q T (projA T (z k)) + T_Q T (u k)) := by rw [add_zero]
      rw [hstep, ih, pow_succ', Module.End.mul_apply]
  have hv_mem : z t - (projA T (z t) + u t) ∈ V := by
    rw [hdecomp t]
    exact pow_T_Q_mem_V T hVinv hzu0 t
  have hdot : g_row ⬝ᵥ z t = g_row ⬝ᵥ projA T (z t) + g_row ⬝ᵥ u t := by
    have h0 := hgV _ hv_mem
    rw [dotProduct_sub, dotProduct_add, sub_eq_zero] at h0
    exact h0
  dsimp only [Differences.residual, a_orb, g']
  simp only [LinearMap.comp_apply, Submodule.coe_subtype, dotLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [hdot]
  ring

private theorem periodic_mul {α : Type*} (f : ℕ → α) {s : ℕ} (hf : ∀ t, f (t + s) = f t)
    (k t : ℕ) : f (t + s * k) = f t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, hf, ih]

/-- Finite forward-difference residual test (`Differences.residual_test`) for a `V`-annihilated
row `g_row` under quotient closure `R(z_s) = R(z_0)` at period `q = s * universalPeriod n`. -/
theorem z_residual_test_iff {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {V : Submodule ℚ (QVec n)} (hVF : V ≤ subspaceF T) (hVinv : ∀ v ∈ V, T_Q T v ∈ V)
    {s : ℕ} (hs : 0 < s) {d : ℕ → Z n} (hd : ∀ t, d (t + s) = d t)
    (x : Z n) (g_row : QVec n) (hgV : ∀ v ∈ V, g_row ⬝ᵥ v = 0)
    (g_seq : Seq) (hg_per : ∀ t, g_seq (t + s) = g_seq t)
    (hclose : R_proj T V (castOrbit T d x s) = R_proj T V (castOrbit T d x 0)) :
    (∃ N, ∀ t ≥ N, g_seq t ≤ g_row ⬝ᵥ castOrbit T d x t) ↔
      ∀ b_phase : Fin (s * universalPeriod n),
        0 ≤ last n (phase n b_phase
          (Differences.residual (castOrbit T d x) (dotLin g_row) g_seq)) := by
  let d_Q : ℕ → QVec n := fun t i => (d t i : ℚ)
  have hd_Q : ∀ t, d_Q (t + s) = d_Q t := by
    intro t
    ext i
    simp [d_Q, hd t]
  obtain ⟨u, ⟨hu_mem, hu_orb, hu_per⟩, _⟩ := exists_unique_periodic_on_F T hs d_Q hd_Q
  have hz_orb : Orbit (T_Q T) d_Q (castOrbit T d x) := castOrbit_is_orbit T d x
  have hu_s : u s = u 0 := by simpa using hu_per 0
  have hzu0 : projF T (castOrbit T d x 0) - u 0 ∈ V :=
    (quotient_closes_iff T hVF hVinv hs hz_orb hu_mem hu_orb hu_s).mp hclose
  let q := s * universalPeriod n
  have hq : 0 < q := Nat.mul_pos hs (universalPeriod_pos n)
  let A_end : Module.End ℚ (subspaceA T) := (T_Q T).restrict (subspaceA_invariant T)
  let a_orb : ℕ → subspaceA T := fun t => ⟨projA T (castOrbit T d x t), projA_mem T _⟩
  let d_A : ℕ → subspaceA T := fun t => ⟨projA T (d_Q t), projA_mem T _⟩
  have ha_orb : Orbit A_end d_A a_orb := by
    intro t
    ext i
    have hstep : projA T (castOrbit T d x (t + 1)) =
        T_Q T (projA T (castOrbit T d x t)) + projA T (d_Q t) := by
      rw [hz_orb t, map_add, ← Module.End.mul_apply, projA_comm T, Module.End.mul_apply]
    exact congrFun hstep i
  have hd_A_per : ∀ t, d_A (t + q) = d_A t := by
    intro t
    ext i
    have hdq : d_Q (t + q) = d_Q t := periodic_mul d_Q hd_Q (universalPeriod n) t
    exact congrFun (congrArg (projA T) hdq) i
  let g' : Seq := fun t => g_seq t - g_row ⬝ᵥ u t
  have hg'_per : ∀ t, g' (t + q) = g' t := by
    intro t
    dsimp only [g']
    rw [periodic_mul g_seq hg_per (universalPeriod n) t,
      periodic_mul u hu_per (universalPeriod n) t]
  have hres_eq : Differences.residual (castOrbit T d x) (dotLin g_row) g_seq =
      Differences.residual a_orb ((dotLin g_row).comp (subspaceA T).subtype) g' := by
    funext t
    exact residual_z_eq_residual_A T hVinv d_Q (castOrbit T d x) u hz_orb hu_orb
      hzu0 g_row hgV g_seq t
  have htest := Differences.residual_test (T := A_end) (d := d_A) (x := a_orb) (q := q) (n := n)
    (I := Unit) hq ha_orb hd_A_per (annihilates_on_A T hs)
    (fun _ => (dotLin g_row).comp (subspaceA T).subtype) (fun _ => g') (fun _ => hg'_per)
  have h_lhs : (∃ N, ∀ t ≥ N, g_seq t ≤ g_row ⬝ᵥ castOrbit T d x t) ↔
      (∃ N, ∀ t ≥ N, ∀ _ : Unit,
        g' t ≤ ((dotLin g_row).comp (subspaceA T).subtype) (a_orb t)) := by
    constructor
    · rintro ⟨N, hN⟩
      refine ⟨N, fun t ht _ => ?_⟩
      have h1 : 0 ≤ Differences.residual (castOrbit T d x) (dotLin g_row) g_seq t :=
        sub_nonneg.mpr (hN t ht)
      rw [hres_eq] at h1
      exact sub_nonneg.mp h1
    · rintro ⟨N, hN⟩
      refine ⟨N, fun t ht => ?_⟩
      have h1 : 0 ≤ Differences.residual a_orb ((dotLin g_row).comp (subspaceA T).subtype) g' t :=
        sub_nonneg.mpr (hN t ht ())
      rw [← hres_eq] at h1
      exact sub_nonneg.mp h1
  rw [h_lhs, htest]
  simp only [hres_eq, forall_const]
  rfl

private theorem mem_V_of_span_embed {n : ℕ} {I : Type} [Fintype I]
    (V : Submodule ℚ (QVec n)) (V_gens : I → QVec n)
    (hVspan : ∀ w : QVec n, w ∈ V ↔ RatSpan V_gens w)
    {b : Z n} (hb : Span V_gens (embed b)) :
    (fun i => (b i : ℚ)) ∈ V := by
  let m := Module.finrank ℚ (QVec n ⧸ V)
  let B := Module.finBasis ℚ (QVec n ⧸ V)
  let L : Fin m → QVec n := fun k j => (B.repr (V.mkQ (Pi.single j 1))) k
  have hL_eval : ∀ (k : Fin m) (w : QVec n), (∑ j : Fin n, L k j * w j) = (B.repr (V.mkQ w)) k := by
    intro k w
    have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : ℚ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hw, map_sum, map_sum]
    simp only [map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, L]
    refine Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hV_rat : ∀ i : I, RatKernel L (V_gens i) := by
    intro i k
    rw [hL_eval k (V_gens i)]
    have hiV : V_gens i ∈ V := by
      classical
      exact (hVspan (V_gens i)).mpr ⟨fun j => if i = j then 1 else 0, by simp⟩
    have hmk : V.mkQ (V_gens i) = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hiV
    rw [hmk, map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hb_real : ∀ k : Fin m, SLC.Transfer.realRows L k (embed b) = 0 :=
    realRows_eq_zero_of_ratKernel L V_gens hV_rat hb
  have hb_rat : ∀ k : Fin m, (B.repr (V.mkQ (fun i => (b i : ℚ)))) k = 0 := by
    intro k
    rw [← hL_eval k (fun i => (b i : ℚ))]
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_sum, Rat.cast_zero]
    simpa [SLC.Transfer.realRows, SLC.Chain.row_apply, SLC.Transfer.up, embed,
      Rat.cast_mul, Rat.cast_intCast] using hb_real k
  have hmk0 : V.mkQ (fun i => (b i : ℚ)) = 0 := by
    apply B.repr.injective
    ext k
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact hb_rat k
  exact (Submodule.Quotient.mk_eq_zero V).mp hmk0

private theorem Z_row_shift_invariant {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {V : Submodule ℚ (QVec n)} (hVinv : ∀ v ∈ V, T_Q T v ∈ V)
    {d : ℕ → Z n} {x b : Z n} (hb : (fun i => (b i : ℚ)) ∈ V)
    (g_row : QVec n) (hgV : ∀ v ∈ V, g_row ⬝ᵥ v = 0) (t : ℕ) :
    g_row ⬝ᵥ castOrbit T d (x + b) t = g_row ⬝ᵥ castOrbit T d x t := by
  have horb : castOrbit T d (x + b) t - castOrbit T d x t =
      (T_Q T ^ t) (fun i => (b i : ℚ)) := by
    have h1 := castOrbit_is_orbit T d (x + b)
    have h2 := castOrbit_is_orbit T d x
    rw [difference h1 h2 t]
    congr 1
    ext i
    simp [castOrbit, orbit]
  have hmem : castOrbit T d (x + b) t - castOrbit T d x t ∈ V := by
    rw [horb]
    exact pow_T_Q_mem_V T hVinv hb t
  have h0 := hgV _ hmem
  rw [dotProduct_sub, sub_eq_zero] at h0
  exact h0

private theorem Z_row_realRows_zero {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {V : Submodule ℚ (QVec n)} (hVinv : ∀ v ∈ V, T_Q T v ∈ V)
    {I : Type} [Fintype I] (V_gens : I → QVec n)
    (hVspan : ∀ w : QVec n, w ∈ V ↔ RatSpan V_gens w)
    (g_row : QVec n) (hgV : ∀ v ∈ V, g_row ⬝ᵥ v = 0) (i : I) (t : ℕ) :
    (∑ j, (g_row j : ℝ) * ((realUpdate (fun k => T k))^[t] (SLC.Transfer.up (V_gens i))) j) = 0 := by
  have hpow : (realUpdate (fun k => T k))^[t] (SLC.Transfer.up (V_gens i)) =
      SLC.Transfer.up ((T_Q T ^ t) (V_gens i)) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ', Module.End.mul_apply]
      ext m
      change (∑ j, (T m j : ℝ) * (((T_Q T ^ t) (V_gens i) j : ℚ) : ℝ)) =
        (((∑ j, (T m j : ℚ) * (T_Q T ^ t) (V_gens i) j) : ℚ) : ℝ)
      simp
  rw [hpow]
  have hVi : V_gens i ∈ V := by
    classical
    exact (hVspan (V_gens i)).mpr ⟨fun j => if i = j then 1 else 0, by simp⟩
  have hmem : (T_Q T ^ t) (V_gens i) ∈ V := pow_T_Q_mem_V T hVinv hVi t
  have h0 := hgV _ hmem
  have hcast : ((∑ j, g_row j * (T_Q T ^ t) (V_gens i) j : ℚ) : ℝ) = 0 := by
    simpa [dotProduct] using congrArg (Rat.cast : ℚ → ℝ) h0
  simpa [SLC.Transfer.up, Rat.cast_sum, Rat.cast_mul] using hcast

/-- Proposition 68 (two-way characterization): on a periodic affine integer orbit
`z_{t+1} = T z_t + d_{t mod s}` with invariant subspace `V ≤ ℱ`, quotient closure
`R(z_s) = R(z_0)` together with existence of a `V ∩ ℤ^n` shift satisfying all guards
`Z ∪ E` is equivalent to `projF(z_0) - u_0 ∈ V` together with the finite forward-difference
residual test (`Differences.residual_test` at `q = s * universalPeriod n`) on the
`V`-annihilated rows `Z`. -/
theorem proposition68_iff {n : ℕ} {I J : Type} [Fintype I] [Fintype J]
    (T : Matrix (Fin n) (Fin n) ℤ)
    {V : Submodule ℚ (QVec n)} (hVF : V ≤ subspaceF T) (hVinv : ∀ v ∈ V, T_Q T v ∈ V)
    (V_gens : I → QVec n) (hVspan : ∀ w : QVec n, w ∈ V ↔ RatSpan V_gens w)
    {s : ℕ} (hs : 0 < s) (d : ℕ → Z n) (hd : ∀ t, d (t + s) = d t)
    (G : J → QVec n) (g : J → ℕ → ℚ) (hg_per : ∀ j t, g j (t + s) = g j t)
    (x : Z n) (roots : Finset ℝ) (hpos : ∀ r ∈ roots, 0 < r) (D : ℕ) (σ : J → Option (ℝ × ℕ))
    (hZ : ∀ j, σ j = none → ∀ v ∈ V, G j ⬝ᵥ v = 0)
    (hE_spec : ∀ j r k, σ j = some (r, k) → RowSpectral (fun i => T i) d G g x V_gens roots D σ j)
    (hE_sys : ∀ r ∈ roots, System (fun i => T i) G V_gens D σ r)
    {u : ℕ → QVec n} (hu_mem : ∀ t, u t ∈ subspaceF T)
    (hu_orb : Orbit (T_Q T) (fun t => projF T (fun i => (d t i : ℚ))) u)
    (hu_per : ∀ t, u (t + s) = u t) :
    (R_proj T V (castOrbit T d x s) = R_proj T V (castOrbit T d x 0) ∧
      ∃ b : Z n, (fun i => (b i : ℚ)) ∈ V ∧
        ∃ N, ∀ t ≥ N, ∀ j : J,
          g j t ≤ ∑ i, G j i * orbit (update (fun i => T i)) d (x + b) t i) ↔
    (projF T (castOrbit T d x 0) - u 0 ∈ V ∧
      ∀ j : J, σ j = none →
        ∀ b_phase : Fin (s * universalPeriod n),
          0 ≤ last n (phase n b_phase
            (Differences.residual (castOrbit T d x) (dotLin (G j)) (g j)))) := by
  have hz_orb : Orbit (T_Q T) (fun t i => (d t i : ℚ)) (castOrbit T d x) := castOrbit_is_orbit T d x
  have hu_s : u s = u 0 := by simpa using hu_per 0
  have hcl := quotient_closes_iff T hVF hVinv hs hz_orb hu_mem hu_orb hu_s
  constructor
  · rintro ⟨hclose, b, hbV, N, hN⟩
    refine ⟨hcl.mp hclose, fun j hj => ?_⟩
    refine (z_residual_test_iff T hVF hVinv hs hd x (G j) (hZ j hj) (g j) (hg_per j) hclose).mp
      ⟨N, fun t ht => ?_⟩
    have hshift := Z_row_shift_invariant T hVinv (d := d) (x := x) hbV (G j) (hZ j hj) t
    have hle : g j t ≤ G j ⬝ᵥ castOrbit T d (x + b) t := by
      simpa only [dotProduct, castOrbit] using hN t ht j
    rwa [hshift] at hle
  · rintro ⟨hV, hres⟩
    have hclose : R_proj T V (castOrbit T d x s) = R_proj T V (castOrbit T d x 0) := hcl.mpr hV
    refine ⟨hclose, ?_⟩
    have hspec : SpectralWitness (fun i => T i) d G g x V_gens roots D σ := by
      refine ⟨fun j => ?_⟩
      unfold RowSpectral
      cases eσ : σ j with
      | none =>
        dsimp only
        constructor
        · intro i t
          exact Z_row_realRows_zero T hVinv V_gens hVspan (G j) (hZ j eσ) i t
        · have hev := (z_residual_test_iff T hVF hVinv hs hd x (G j) (hZ j eσ) (g j)
            (hg_per j) hclose).mpr (hres j eσ)
          simpa [dotProduct, castOrbit] using hev
      | some p =>
        have hE := hE_spec j p.1 p.2 eσ
        unfold RowSpectral at hE
        rw [eσ] at hE
        exact hE
    obtain ⟨b, hb_span, N, hN⟩ :=
      integer_shift_of_spectral (fun i => T i) d G g x V_gens roots D σ hpos hspec hE_sys
    exact ⟨b, mem_V_of_span_embed V V_gens hVspan hb_span, N, hN⟩

private theorem norm_pow_A_poly_bound {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {a₀ : QVec n} (ha₀ : a₀ ∈ subspaceA T) :
    ∃ C : ℝ, ∀ t : ℕ, ‖(T_C T ^ t) (embedQC a₀)‖ ≤ C * ((t : ℝ) + 1) ^ n := by
  let A : Matrix (Fin n) (Fin n) ℚ := T.map (Int.castRingHom ℚ)
  let f : Module.End ℂ (Fin n → ℂ) := T_C T
  have hf : f = Matrix.toLin' (A.map (algebraMap ℚ ℂ)) := by
    simp only [f, T_C, A, map_int_rat_complex]
  let p := universalPeriod n
  let P : ℂ[X] := (X ^ p - 1) ^ n * X ^ n
  have hMC : M_C_rat A = Polynomial.aeval f P := by
    rw [hf]
    exact M_C_rat_eq_aeval A
  have ha0C : M_C_rat A (embedQC a₀) = 0 := by
    rw [← embedQC_M_A_rat, ← M_A_eq_M_A_rat]
    have : M_A T a₀ = 0 := ha₀
    rw [this, embedQC_zero]
  let s := SLC.Spectral.primarySupport f (embedQC a₀)
  have hfin : Module.finrank ℂ (Fin n → ℂ) = n := Module.finrank_fin_fun ℂ
  have hunit : ∀ μ ∈ s, ‖μ‖ ≤ 1 := by
    intro μ hμ
    let u := SLC.Spectral.primaryPart f μ (embedQC a₀)
    have hu_ne : u ≠ 0 := (SLC.Spectral.mem_primarySupport_iff f).mp hμ
    have hnil : (SLC.Spectral.shift f μ ^ n) u = 0 := by
      have h := SLC.Spectral.primaryPart_shift_pow f μ (embedQC a₀)
      rwa [hfin] at h
    have hsum_zero : ∑ ν ∈ s, M_C_rat A (SLC.Spectral.primaryPart f ν (embedQC a₀)) = 0 := by
      rw [← map_sum, SLC.Spectral.sum_primaryPart f (embedQC a₀), ha0C]
    have hmem : ∀ ν ∈ s,
        M_C_rat A (SLC.Spectral.primaryPart f ν (embedQC a₀)) ∈ f.maxGenEigenspace ν := by
      intro ν _
      rw [hMC]
      exact mem_maxGenEigenspace_of_aeval f P ν (SLC.Spectral.primaryPart_mem f ν (embedQC a₀))
    have hind := (iSupIndep_iff_finsetSum_eq_imp_eq f.maxGenEigenspace).mp
      f.independent_maxGenEigenspace s
      (fun ν => M_C_rat A (SLC.Spectral.primaryPart f ν (embedQC a₀)))
      (fun _ => 0)
      (fun ν hν => ⟨hmem ν hν, Submodule.zero_mem _⟩)
      (by simpa using hsum_zero)
    have hMu0 : M_C_rat A u = 0 := hind μ hμ
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · by_cases hμp : μ ^ p = 1
      · have hnp : ‖μ‖ ^ p = 1 := by rw [← norm_pow, hμp, norm_one]
        have h1 : ‖μ‖ = 1 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt_p : ‖μ‖ ^ p < (1 : ℝ) ^ p :=
              pow_lt_pow_left₀ hlt (norm_nonneg μ) (universalPeriod_pos n).ne'
            rw [one_pow] at hlt_p
            exact hlt_p.ne hnp
          · have hgt_p : (1 : ℝ) ^ p < ‖μ‖ ^ p :=
              pow_lt_pow_left₀ hgt zero_le_one (universalPeriod_pos n).ne'
            rw [one_pow] at hgt_p
            exact hgt_p.ne' hnp
        exact h1.le
      · exfalso
        have hPeval : P.eval μ ≠ 0 := by
          dsimp only [P]
          rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_pow, Polynomial.eval_X]
          exact mul_ne_zero (pow_ne_zero n (sub_ne_zero.mpr hμp)) (pow_ne_zero n hμ0)
        obtain ⟨A_poly, B_poly, hAB⟩ := coprime_X_sub_C_pow_of_eval_ne_zero P hPeval n
        have h1 := congrArg (Polynomial.aeval f) hAB
        rw [map_add, map_mul, map_mul, map_one, map_pow, aeval_shift] at h1
        have heq := congrArg (fun g : Module.End ℂ (Fin n → ℂ) => g u) h1
        simp only [LinearMap.add_apply, Module.End.mul_apply, Module.End.one_apply] at heq
        rw [hnil, map_zero, zero_add, ← hMC, hMu0, map_zero] at heq
        exact hu_ne heq.symm
  let B : ℝ := ∑ μ ∈ s, ∑ d ∈ Finset.range n,
    ∑ i : Fin n, ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ (embedQC a₀))) i‖
  refine ⟨max B 0, fun t => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (le_max_right B 0) (pow_nonneg (by positivity) n))]
  intro i
  let ei : (Fin n → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj i
  have hexp := SLC.Spectral.row_expansion_finite f ei (embedQC a₀) t
  rw [hfin] at hexp
  have hi_eq : ((f ^ t) (embedQC a₀)) i =
      ∑ μ ∈ s, ∑ d ∈ Finset.range n,
        SLC.Spectral.jordanTerm μ d (SLC.Spectral.rowCoeff f ei
          (fun ν => SLC.Spectral.primaryPart f ν (embedQC a₀)) μ d) t := hexp
  rw [hi_eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    ∑ μ ∈ s, ‖∑ d ∈ Finset.range n, SLC.Spectral.jordanTerm μ d _ t‖
      ≤ ∑ μ ∈ s, ∑ d ∈ Finset.range n, ‖SLC.Spectral.jordanTerm μ d _ t‖ :=
        Finset.sum_le_sum fun μ _ => norm_sum_le _ _
    _ ≤ ∑ μ ∈ s, ∑ d ∈ Finset.range n,
          ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ (embedQC a₀))) i‖ *
            ((t : ℝ) + 1) ^ n := by
        refine Finset.sum_le_sum fun μ hμ => Finset.sum_le_sum fun d hd => ?_
        rw [SLC.Spectral.jordanTerm, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        have hch : (t.choose d : ℝ) ≤ ((t : ℝ) + 1) ^ n := by
          have h1 : t.choose d ≤ t ^ d := by
            calc t.choose d ≤ d.factorial * t.choose d := Nat.le_mul_of_pos_left _ (Nat.factorial_pos d)
              _ = t.descFactorial d := (Nat.descFactorial_eq_factorial_mul_choose t d).symm
              _ ≤ t ^ d := Nat.descFactorial_le_pow _ _
          have h2 : (t : ℝ) ^ d ≤ ((t : ℝ) + 1) ^ d :=
            pow_le_pow_left₀ (Nat.cast_nonneg t) (by linarith) d
          have h3 : ((t : ℝ) + 1) ^ d ≤ ((t : ℝ) + 1) ^ n :=
            pow_le_pow_right₀ (by linarith) (Finset.mem_range.mp hd).le
          exact ((by exact_mod_cast h1 : (t.choose d : ℝ) ≤ (t : ℝ) ^ d).trans h2).trans h3
        have hup : ‖μ‖ ^ (t - d) ≤ 1 := pow_le_one₀ (norm_nonneg μ) (hunit μ hμ)
        have hrc : ‖SLC.Spectral.rowCoeff f ei
            (fun ν => SLC.Spectral.primaryPart f ν (embedQC a₀)) μ d‖ =
            ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ (embedQC a₀))) i‖ := rfl
        rw [hrc]
        calc
          (t.choose d : ℝ) * ‖μ‖ ^ (t - d) *
              ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ (embedQC a₀))) i‖
            ≤ ((t : ℝ) + 1) ^ n * 1 *
                ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ (embedQC a₀))) i‖ := by
                gcongr
          _ = ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ (embedQC a₀))) i‖ *
                ((t : ℝ) + 1) ^ n := by ring
    _ ≤ ∑ μ ∈ s, ∑ d ∈ Finset.range n,
          (∑ k : Fin n,
            ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ (embedQC a₀))) k‖) *
            ((t : ℝ) + 1) ^ n := by
        refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun d _ => ?_
        gcongr
        exact Finset.single_le_sum (f := fun k : Fin n =>
          ‖((SLC.Spectral.shift f μ ^ d) (SLC.Spectral.primaryPart f μ (embedQC a₀))) k‖)
          (fun _ _ => norm_nonneg _) (Finset.mem_univ i)
    _ = B * ((t : ℝ) + 1) ^ n := by
        simp only [← Finset.sum_mul, B]
    _ ≤ max B 0 * ((t : ℝ) + 1) ^ n :=
        mul_le_mul_of_nonneg_right (le_max_left B 0) (pow_nonneg (by positivity) n)

/-- Under quotient closure `R(z_s) = R(z_0)` and `b ∈ V`, the shifted residual
`v'_0 = projF(z_0) - u_0 + b` remains inside `V`. -/
theorem shifted_residual_mem_V {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {V : Submodule ℚ (QVec n)} (hVF : V ≤ subspaceF T) (hVinv : ∀ v ∈ V, T_Q T v ∈ V)
    {s : ℕ} (hs : 0 < s) (d : ℕ → Z n) (x b : Z n) (hbV : (fun i => (b i : ℚ)) ∈ V)
    (hclose : R_proj T V (castOrbit T d x s) = R_proj T V (castOrbit T d x 0))
    {u : ℕ → QVec n} (hu_mem : ∀ t, u t ∈ subspaceF T)
    (hu_orb : Orbit (T_Q T) (fun t => projF T (fun i => (d t i : ℚ))) u)
    (hu_per : ∀ t, u (t + s) = u t) :
    projF T (castOrbit T d x 0) - u 0 + (fun j => (b j : ℚ)) ∈ V := by
  have hz_orb : Orbit (T_Q T) (fun t i => (d t i : ℚ)) (castOrbit T d x) := castOrbit_is_orbit T d x
  have hu_s : u s = u 0 := by simpa using hu_per 0
  have hzu0 : projF T (castOrbit T d x 0) - u 0 ∈ V :=
    (quotient_closes_iff T hVF hVinv hs hz_orb hu_mem hu_orb hu_s).mp hclose
  exact Submodule.add_mem _ hzu0 hbV

/-- Necessity on growing rows `E`: under quotient closure `R(z_s) = R(z_0)` and a shift `b`,
if a guard row `G_j` is eventually satisfied and its `ℱ`-component `v'_0 = projF(z_0) - u_0 + b`
has any growing complex spectral term (`‖μ‖ > 1`), then `T` has a real eigenvalue `r > 1` with a
real eigenvector and positive leading Jordan coefficient. -/
theorem growing_row_necessity {n : ℕ} (T : Matrix (Fin n) (Fin n) ℤ)
    {V : Submodule ℚ (QVec n)} (hVF : V ≤ subspaceF T) (hVinv : ∀ v ∈ V, T_Q T v ∈ V)
    {s : ℕ} (hs : 0 < s) (d : ℕ → Z n) (hd : ∀ t, d (t + s) = d t)
    (x b : Z n)
    (g_row : QVec n) (g_seq : Seq) (hg_per : ∀ t, g_seq (t + s) = g_seq t)
    (hclose : R_proj T V (castOrbit T d x s) = R_proj T V (castOrbit T d x 0))
    (hguard : ∃ N, ∀ t ≥ N, g_seq t ≤ g_row ⬝ᵥ castOrbit T d (x + b) t)
    {u : ℕ → QVec n} (hu_mem : ∀ t, u t ∈ subspaceF T)
    (hu_orb : Orbit (T_Q T) (fun t => projF T (fun i => (d t i : ℚ))) u)
    (hu_per : ∀ t, u (t + s) = u t)
    (hgrow : ∃ (μ : ℂ) (k : ℕ), 1 < ‖μ‖ ∧
      rowCoeff (realMatEnd (T.map Int.cast)) (realRowLinear (fun i => (g_row i : ℝ)))
        (fun z => primaryPart (realMatEnd (T.map Int.cast)) z
          (realVec (fun i => ((projF T (castOrbit T d x 0) - u 0 +
            (fun j => (b j : ℚ))) i : ℝ)))) μ k ≠ 0) :
    ∃ (r : ℝ) (k : ℕ), 1 < r ∧
      (∃ y : Fin n → ℝ, y ≠ 0 ∧ (T.map (Int.cast : ℤ → ℝ)) *ᵥ y = r • y) ∧
      0 < (rowCoeff (realMatEnd (T.map Int.cast)) (realRowLinear (fun i => (g_row i : ℝ)))
        (fun z => primaryPart (realMatEnd (T.map Int.cast)) z
          (realVec (fun i => ((projF T (castOrbit T d x 0) - u 0 +
            (fun j => (b j : ℚ))) i : ℝ)))) r k).re ∧
      (rowCoeff (realMatEnd (T.map Int.cast)) (realRowLinear (fun i => (g_row i : ℝ)))
        (fun z => primaryPart (realMatEnd (T.map Int.cast)) z
          (realVec (fun i => ((projF T (castOrbit T d x 0) - u 0 +
            (fun j => (b j : ℚ))) i : ℝ)))) r k).im = 0 := by
  let d_Q : ℕ → QVec n := fun t i => (d t i : ℚ)
  have hd_Q : ∀ t, d_Q (t + s) = d_Q t := by
    intro t
    ext i
    simp [d_Q, hd t]
  let z' := castOrbit T d (x + b)
  let v'_0 : QVec n := projF T (castOrbit T d x 0) - u 0 + (fun j => (b j : ℚ))
  have hz'_orb : Orbit (T_Q T) d_Q z' := castOrbit_is_orbit T d (x + b)
  have hz_orb : Orbit (T_Q T) d_Q (castOrbit T d x) := castOrbit_is_orbit T d x
  have hu_s : u s = u 0 := by simpa using hu_per 0
  have hzu0 : projF T (castOrbit T d x 0) - u 0 ∈ V :=
    (quotient_closes_iff T hVF hVinv hs hz_orb hu_mem hu_orb hu_s).mp hclose
  have hdecomp : ∀ t, z' t = projA T (castOrbit T d x t) + u t + (T_Q T ^ t) v'_0 := by
    intro t
    induction t with
    | zero =>
      have h0 : castOrbit T d x 0 = projA T (castOrbit T d x 0) + projF T (castOrbit T d x 0) := by
        rw [← LinearMap.add_apply, projA_add_projF T, Module.End.one_apply]
      have hz'0 : z' 0 = castOrbit T d x 0 + fun j => (b j : ℚ) := by
        ext i; simp [z', castOrbit, orbit]
      rw [pow_zero, Module.End.one_apply, hz'0]
      conv_lhs => rw [h0]
      dsimp only [v'_0]
      abel
    | succ t ih =>
      have hpa : projA T (castOrbit T d x (t + 1)) =
          T_Q T (projA T (castOrbit T d x t)) + projA T (d_Q t) := by
        rw [hz_orb t, map_add, ← Module.End.mul_apply, projA_comm T, Module.End.mul_apply]
      have hsum_d : projA T (d_Q t) + projF T (d_Q t) = d_Q t := by
        rw [← LinearMap.add_apply, projA_add_projF T, Module.End.one_apply]
      rw [hz'_orb t, ih, hpa, hu_orb t, pow_succ', Module.End.mul_apply, map_add, map_add]
      calc
        T_Q T (projA T (castOrbit T d x t)) + T_Q T (u t) + T_Q T ((T_Q T ^ t) v'_0) + d_Q t
            = T_Q T (projA T (castOrbit T d x t)) + T_Q T (u t) +
                (projA T (d_Q t) + projF T (d_Q t)) + T_Q T ((T_Q T ^ t) v'_0) := by
                rw [hsum_d]; abel
        _ = (T_Q T (projA T (castOrbit T d x t)) + projA T (d_Q t)) +
              (T_Q T (u t) + projF T (d_Q t)) + T_Q T ((T_Q T ^ t) v'_0) := by abel
  have horbit_A : ∀ t, projA T (castOrbit T d x t) =
      (T_Q T ^ t) (projA T (castOrbit T d x 0)) +
        ∑ j ∈ Finset.range t, (T_Q T ^ (t - 1 - j)) (projA T (d_Q j)) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have hpa : projA T (castOrbit T d x (t + 1)) =
          T_Q T (projA T (castOrbit T d x t)) + projA T (d_Q t) := by
        rw [hz_orb t, map_add, ← Module.End.mul_apply, projA_comm T, Module.End.mul_apply]
      rw [hpa, ih, map_add, map_sum, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self,
        pow_zero, Module.End.one_apply, ← add_assoc]
      congr 1
      congr 1
      · rw [pow_succ', Module.End.mul_apply]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hj' := Finset.mem_range.mp hj
        rw [← Module.End.mul_apply, ← pow_succ', show t - 1 - j + 1 = t - j by omega]
  obtain ⟨C₀, hC₀⟩ := norm_pow_A_poly_bound T (projA_mem T (castOrbit T d x 0))
  have hC_d : ∀ r : Fin s, ∃ C : ℝ, ∀ k : ℕ,
      ‖(T_C T ^ k) (embedQC (projA T (d_Q r.val)))‖ ≤ C * ((k : ℝ) + 1) ^ n :=
    fun r => norm_pow_A_poly_bound T (projA_mem T (d_Q r.val))
  choose C_d hC_d using hC_d
  let C_sum : ℝ := ∑ r : Fin s, max (C_d r) 0
  have hC_sum_nn : 0 ≤ C_sum := Finset.sum_nonneg fun r _ => le_max_right _ _
  have hA_bound : ∀ t : ℕ, ‖embedQC (projA T (castOrbit T d x t))‖ ≤
      (max C₀ 0 + C_sum) * ((t : ℝ) + 1) ^ (n + 1) := by
    intro t
    have hcast : embedQC (projA T (castOrbit T d x t)) =
        (T_C T ^ t) (embedQC (projA T (castOrbit T d x 0))) +
          ∑ j ∈ Finset.range t, (T_C T ^ (t - 1 - j)) (embedQC (projA T (d_Q j))) := by
      have h1 := horbit_A t
      have h2 := congrArg embedQC h1
      have hadd : ∀ a b : QVec n, embedQC (a + b) = embedQC a + embedQC b := fun a b => by
        ext i; simp [embedQC]
      have hsum : ∀ (S : Finset ℕ) (f : ℕ → QVec n),
          embedQC (∑ j ∈ S, f j) = ∑ j ∈ S, embedQC (f j) := by
        intro S f
        ext i
        simp [embedQC, Finset.sum_apply]
      rw [hadd, hsum] at h2
      rw [h2]
      congr 1
      · simpa [T_Q, T_C, map_int_rat_complex] using
          embedQC_toLin'_pow (T.map (Int.castRingHom ℚ)) t (projA T (castOrbit T d x 0))
      · refine Finset.sum_congr rfl fun j _ => ?_
        simpa [T_Q, T_C, map_int_rat_complex] using
          embedQC_toLin'_pow (T.map (Int.castRingHom ℚ)) (t - 1 - j) (projA T (d_Q j))
    rw [hcast]
    refine (norm_add_le _ _).trans ?_
    have hterm1 : ‖(T_C T ^ t) (embedQC (projA T (castOrbit T d x 0)))‖ ≤
        max C₀ 0 * ((t : ℝ) + 1) ^ (n + 1) := by
      refine (hC₀ t).trans ?_
      have ht1 : ((t : ℝ) + 1) ^ n ≤ ((t : ℝ) + 1) ^ (n + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (pow_nonneg (by linarith) n) (by linarith)
      calc
        C₀ * ((t : ℝ) + 1) ^ n ≤ max C₀ 0 * ((t : ℝ) + 1) ^ n :=
          mul_le_mul_of_nonneg_right (le_max_left C₀ 0) (pow_nonneg (by linarith) n)
        _ ≤ max C₀ 0 * ((t : ℝ) + 1) ^ (n + 1) :=
          mul_le_mul_of_nonneg_left ht1 (le_max_right C₀ 0)
    have hterm2 : ‖∑ j ∈ Finset.range t,
          (T_C T ^ (t - 1 - j)) (embedQC (projA T (d_Q j)))‖ ≤
        C_sum * ((t : ℝ) + 1) ^ (n + 1) := by
      refine (norm_sum_le _ _).trans ?_
      have hle : ∀ j ∈ Finset.range t,
          ‖(T_C T ^ (t - 1 - j)) (embedQC (projA T (d_Q j)))‖ ≤ C_sum * ((t : ℝ) + 1) ^ n := by
        intro j _
        let r : Fin s := ⟨j % s, Nat.mod_lt j hs⟩
        have hdj : d_Q j = d_Q r.val := by
          have hdiv := Nat.mod_add_div j s
          have hper' := periodic_mul d_Q hd_Q (j / s) (j % s)
          rw [hdiv] at hper'
          exact hper'
        rw [hdj]
        have hk : (((t - 1 - j : ℕ) : ℝ) + 1) ^ n ≤ ((t : ℝ) + 1) ^ n := by
          have : ((t - 1 - j : ℕ) : ℝ) + 1 ≤ (t : ℝ) + 1 := by
            have hle' : t - 1 - j ≤ t := by omega
            have : ((t - 1 - j : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hle'
            linarith
          exact pow_le_pow_left₀ (by linarith) this n
        have hcr : max (C_d r) 0 ≤ C_sum :=
          Finset.single_le_sum (f := fun r : Fin s => max (C_d r) 0)
            (fun _ _ => le_max_right _ _) (Finset.mem_univ r)
        calc
          ‖(T_C T ^ (t - 1 - j)) (embedQC (projA T (d_Q r.val)))‖
            ≤ C_d r * (((t - 1 - j : ℕ) : ℝ) + 1) ^ n := hC_d r (t - 1 - j)
          _ ≤ max (C_d r) 0 * ((t : ℝ) + 1) ^ n := by
              refine mul_le_mul (le_max_left _ _) hk (pow_nonneg (by linarith) n)
                (le_max_right _ _)
          _ ≤ C_sum * ((t : ℝ) + 1) ^ n :=
              mul_le_mul_of_nonneg_right hcr (pow_nonneg (by linarith) n)
      refine (Finset.sum_le_sum hle).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      calc
        (t : ℝ) * (C_sum * ((t : ℝ) + 1) ^ n)
          ≤ ((t : ℝ) + 1) * (C_sum * ((t : ℝ) + 1) ^ n) :=
            mul_le_mul_of_nonneg_right (by linarith)
              (mul_nonneg hC_sum_nn (pow_nonneg (by linarith) n))
        _ = C_sum * ((t : ℝ) + 1) ^ (n + 1) := by rw [pow_succ]; ring
    linarith [hterm1, hterm2]
  let u_max : ℝ := ∑ r : Fin s, ∑ i : Fin n, |(u r.val i : ℝ)|
  have hu_bound : ∀ t : ℕ, ‖embedQC (u t)‖ ≤ u_max := by
    intro t
    let r : Fin s := ⟨t % s, Nat.mod_lt t hs⟩
    have hut : u t = u r.val := by
      have hdiv := Nat.mod_add_div t s
      have hper' := periodic_mul u hu_per (t / s) (t % s)
      rw [hdiv] at hper'
      exact hper'
    rw [hut, pi_norm_le_iff_of_nonneg
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    intro i
    change ‖(u r.val i : ℂ)‖ ≤ u_max
    rw [Complex.norm_ratCast]
    have h1 : |(u r.val i : ℝ)| ≤ ∑ j : Fin n, |(u r.val j : ℝ)| :=
      Finset.single_le_sum (f := fun j : Fin n => |(u r.val j : ℝ)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    have h2 : (∑ j : Fin n, |(u r.val j : ℝ)|) ≤ u_max :=
      Finset.single_le_sum (f := fun q : Fin s => ∑ j : Fin n, |(u q.val j : ℝ)|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ r)
    exact h1.trans h2
  let g_max : ℝ := ∑ r : Fin s, |(g_seq r.val : ℝ)|
  have hg_bound : ∀ t : ℕ, |(g_seq t : ℝ)| ≤ g_max := by
    intro t
    let r : Fin s := ⟨t % s, Nat.mod_lt t hs⟩
    have hgt : g_seq t = g_seq r.val := by
      have hdiv := Nat.mod_add_div t s
      have hper' := periodic_mul g_seq hg_per (t / s) (t % s)
      rw [hdiv] at hper'
      exact hper'
    rw [hgt]
    exact Finset.single_le_sum (f := fun q : Fin s => |(g_seq q.val : ℝ)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ r)
  let slack : ℕ → ℝ := fun t => ((g_row ⬝ᵥ z' t : ℚ) : ℝ) - (g_seq t : ℝ)
  let e : ℕ → ℂ := fun t =>
    (((g_row ⬝ᵥ projA T (castOrbit T d x t) + g_row ⬝ᵥ u t - g_seq t : ℚ) : ℝ) : ℂ)
  let M_Q : Matrix (Fin n) (Fin n) ℚ := T.map (Int.castRingHom ℚ)
  have hslack : ∀ᶠ t in atTop,
      (slack t : ℂ) = e t + (((g_row ⬝ᵥ ((M_Q ^ t) *ᵥ v'_0) : ℚ) : ℝ) : ℂ) := by
    refine Eventually.of_forall fun t => ?_
    have hpow_mat : (T_Q T ^ t) v'_0 = (M_Q ^ t) *ᵥ v'_0 := by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [pow_succ', Module.End.mul_apply, ih, pow_succ', ← Matrix.mulVec_mulVec]
        rfl
    have hdt := hdecomp t
    rw [hpow_mat] at hdt
    have hdot : g_row ⬝ᵥ z' t =
        (g_row ⬝ᵥ projA T (castOrbit T d x t) + g_row ⬝ᵥ u t) + g_row ⬝ᵥ ((M_Q ^ t) *ᵥ v'_0) := by
      rw [hdt, dotProduct_add, dotProduct_add]
    simp only [slack, e, hdot, Rat.cast_add, Rat.cast_sub, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  let g_L1 : ℝ := ∑ i : Fin n, |(g_row i : ℝ)|
  have he_bound : ∃ (C : ℝ) (D : ℕ), ∀ᶠ t in atTop, ‖e t‖ ≤ C * (t : ℝ) ^ D := by
    let C_tot : ℝ := g_L1 * (max C₀ 0 + C_sum) * (2 : ℝ) ^ (n + 1) + g_L1 * u_max + g_max
    refine ⟨C_tot, n + 1, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with t ht1
    have hgnn : 0 ≤ g_L1 := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hdot_le : ∀ w : QVec n, |((g_row ⬝ᵥ w : ℚ) : ℝ)| ≤ g_L1 * ‖embedQC w‖ := by
      intro w
      rw [dotProduct, Rat.cast_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ i : Fin n, |((g_row i * w i : ℚ) : ℝ)|
          = ∑ i : Fin n, |(g_row i : ℝ)| * ‖embedQC w i‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Rat.cast_mul, abs_mul]
            congr 1
            change |(w i : ℝ)| = ‖(w i : ℂ)‖
            rw [Complex.norm_ratCast]
        _ ≤ ∑ i : Fin n, |(g_row i : ℝ)| * ‖embedQC w‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (embedQC w) i) (abs_nonneg _)
        _ = g_L1 * ‖embedQC w‖ := (Finset.sum_mul _ _ _).symm
    have h1 : |((g_row ⬝ᵥ projA T (castOrbit T d x t) : ℚ) : ℝ)| ≤
        g_L1 * (max C₀ 0 + C_sum) * (2 : ℝ) ^ (n + 1) * (t : ℝ) ^ (n + 1) := by
      have ht_le : ((t : ℝ) + 1) ^ (n + 1) ≤ (2 * (t : ℝ)) ^ (n + 1) := by
        have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
        exact pow_le_pow_left₀ (by linarith) (by linarith) (n + 1)
      rw [mul_pow] at ht_le
      calc
        |((g_row ⬝ᵥ projA T (castOrbit T d x t) : ℚ) : ℝ)|
          ≤ g_L1 * ‖embedQC (projA T (castOrbit T d x t))‖ := hdot_le _
        _ ≤ g_L1 * ((max C₀ 0 + C_sum) * ((t : ℝ) + 1) ^ (n + 1)) :=
            mul_le_mul_of_nonneg_left (hA_bound t) hgnn
        _ ≤ g_L1 * ((max C₀ 0 + C_sum) * ((2 : ℝ) ^ (n + 1) * (t : ℝ) ^ (n + 1))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ht_le (add_nonneg (le_max_right _ _) hC_sum_nn)) hgnn
        _ = g_L1 * (max C₀ 0 + C_sum) * (2 : ℝ) ^ (n + 1) * (t : ℝ) ^ (n + 1) := by ring
    have h2 : |((g_row ⬝ᵥ u t : ℚ) : ℝ)| ≤ g_L1 * u_max * (t : ℝ) ^ (n + 1) := by
      have ht_pow : (1 : ℝ) ≤ (t : ℝ) ^ (n + 1) := by
        have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
        exact one_le_pow₀ ht_r
      have hu_nn : 0 ≤ u_max :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      calc
        |((g_row ⬝ᵥ u t : ℚ) : ℝ)| ≤ g_L1 * ‖embedQC (u t)‖ := hdot_le (u t)
        _ ≤ g_L1 * u_max := mul_le_mul_of_nonneg_left (hu_bound t) hgnn
        _ ≤ g_L1 * u_max * (t : ℝ) ^ (n + 1) :=
            le_mul_of_one_le_right (mul_nonneg hgnn hu_nn) ht_pow
    have h3 : |(g_seq t : ℝ)| ≤ g_max * (t : ℝ) ^ (n + 1) := by
      have ht_pow : (1 : ℝ) ≤ (t : ℝ) ^ (n + 1) := by
        have ht_r : (1 : ℝ) ≤ t := by exact_mod_cast ht1
        exact one_le_pow₀ ht_r
      exact (hg_bound t).trans (le_mul_of_one_le_right
        (Finset.sum_nonneg fun _ _ => abs_nonneg _) ht_pow)
    have hnorm : ‖e t‖ =
        |((g_row ⬝ᵥ projA T (castOrbit T d x t) : ℚ) : ℝ) + ((g_row ⬝ᵥ u t : ℚ) : ℝ) -
          (g_seq t : ℝ)| := by
      dsimp only [e]
      rw [Complex.norm_real]
      simp
    rw [hnorm]
    have htri : |((g_row ⬝ᵥ projA T (castOrbit T d x t) : ℚ) : ℝ) + ((g_row ⬝ᵥ u t : ℚ) : ℝ) -
          (g_seq t : ℝ)| ≤
        |((g_row ⬝ᵥ projA T (castOrbit T d x t) : ℚ) : ℝ)| + |((g_row ⬝ᵥ u t : ℚ) : ℝ)| +
          |(g_seq t : ℝ)| := by
      calc
        |(((g_row ⬝ᵥ projA T (castOrbit T d x t) : ℚ) : ℝ) + ((g_row ⬝ᵥ u t : ℚ) : ℝ)) -
            (g_seq t : ℝ)|
          ≤ |((g_row ⬝ᵥ projA T (castOrbit T d x t) : ℚ) : ℝ) + ((g_row ⬝ᵥ u t : ℚ) : ℝ)| +
              |(g_seq t : ℝ)| :=
            abs_sub _ _
        _ ≤ |((g_row ⬝ᵥ projA T (castOrbit T d x t) : ℚ) : ℝ)| + |((g_row ⬝ᵥ u t : ℚ) : ℝ)| +
              |(g_seq t : ℝ)| := by
            linarith [abs_add_le ((g_row ⬝ᵥ projA T (castOrbit T d x t) : ℚ) : ℝ)
              ((g_row ⬝ᵥ u t : ℚ) : ℝ)]
    refine htri.trans ?_
    dsimp only [C_tot]
    linarith
  have hslack_nonneg : ∀ᶠ t in atTop, 0 ≤ slack t := by
    obtain ⟨N, hN⟩ := hguard
    rw [eventually_atTop]
    refine ⟨N, fun t ht => ?_⟩
    dsimp only [slack]
    exact sub_nonneg.mpr (by exact_mod_cast hN t ht)
  have hmap_rat_real : M_Q.map (Rat.cast : ℚ → ℝ) = T.map (Int.cast : ℤ → ℝ) := by
    ext i j
    simp [M_Q]
  have hvec_eq : (fun i => (v'_0 i : ℝ)) =
      fun i => ((projF T (castOrbit T d x 0) - u 0 + fun j => (b j : ℚ)) i : ℝ) := rfl
  have hgrow' : ∃ (μ : ℂ) (k : ℕ), 1 < ‖μ‖ ∧
      rowCoeff (realMatEnd (M_Q.map Rat.cast)) (realRowLinear (fun i => (g_row i : ℝ)))
        (fun z => primaryPart (realMatEnd (M_Q.map Rat.cast)) z
          (realVec (fun i => (v'_0 i : ℝ)))) μ k ≠ 0 := by
    rw [hmap_rat_real, hvec_eq]
    exact hgrow
  have h72 := SLC.Spectral.lemma72_rat_matrix M_Q g_row v'_0 hslack he_bound hslack_nonneg hgrow'
  rwa [hmap_rat_real, hvec_eq] at h72

end QuotientAndProp68

end SLC.Concise.PeriodicComplete
