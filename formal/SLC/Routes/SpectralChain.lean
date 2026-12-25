import SLC.Concise.SpectralPrimary
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Appendix A.3: Number-Field Bézout Spectral Projectors, Galois Equivariance, and Cyclic Jordan Chain Markers

This module formalizes Appendix A.3 (lines 336–348, 396–401, and 408–417 of
`field-certificates.tex`) for an invertible rational matrix `M_W : Matrix (Fin d_W) (Fin d_W) ℚ`
and a cyclic rational vector `α₀ : Fin d_W → ℚ`:

1. **Spectrum and Galois conjugates (`specSet`, `specSet_ne_zero`, `conjugate_mem_specSet`)**:
   Defines `specSet M_W` as the complex root set of `M_W.charpoly`, shows invertibility
   implies all eigenvalues are nonzero algebraic numbers, and proves that any complex root
   of `minpoly ℚ ρ` (for a real eigenvalue `ρ`) has the same minimal polynomial and lies in
   `specSet M_W`.
2. **Number-field Bézout spectral projectors (`projPolyMat`, `spectralProj`, `realSpectralProj`)**:
   For `p = minpoly ℚ μ`, factors `M_W.charpoly` at `ξ = AdjoinRoot.root p` over `AdjoinRoot p`
   as `(X - C ξ) ^ m * q` with `q(ξ) ≠ 0`, extracts a Bézout identity
   `u * (X - C ξ) ^ m + v * q = 1`, evaluates `(v * q)(M_W)` in `AdjoinRoot p`, and lifts
   entries to `ℚ[X]` (`projPolyMatOfMinpoly`, `projPolyMat`). Evaluates to complex and real
   spectral projectors `spectralProj` and `realSpectralProj`, proving Galois equivariance
   (`projPolyMat_conjugate_eval`) and all spectral projector identities (`spectralProj_idempotent`,
   `spectralProj_comm`, `spectralProj_nilpotent`, `spectralProj_on_genEigen`,
   `sum_spectralProj_eq_one`, `realSpectralProj_on_genEigen`).
3. **Cyclic Jordan chain and left-eigenvector marker (`markerVec`)**:
   From `Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤`, proves
   `complex_orbit_spans`, constructs the cyclic Jordan basis of `W_μ = range (Π_μ *ᵥ ·)`
   of length `s_μ ≥ 1` (`chainBasis`), defines the left-eigenvector coordinate marker
   `markerVec M_W α₀ μ`, and proves `markerVec_mulVec`, `markerVec_alpha`,
   `markerVec_other`, and the triangularity generator theorem `span_of_markerVec_ne_zero`.
-/

namespace SLC.Routes.SpectralChain

open Finset Matrix Polynomial
open SLC.Spectral

noncomputable section

section Spectrum

variable {d_W : ℕ}

/-- Complex matrix induced by a rational matrix `M_W`. -/
abbrev complexMat (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) : Matrix (Fin d_W) (Fin d_W) ℂ :=
  M_W.map (algebraMap ℚ ℂ)

/-- Real matrix induced by a rational matrix `M_W`. -/
abbrev realMat (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) : Matrix (Fin d_W) (Fin d_W) ℝ :=
  M_W.map (algebraMap ℚ ℝ)

/-- Complex vector induced by a rational vector `α₀`. -/
abbrev complexVec (α₀ : Fin d_W → ℚ) : Fin d_W → ℂ :=
  fun i => (α₀ i : ℂ)

/-- Set of distinct complex eigenvalues of a rational matrix `M_W`. -/
def specSet (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) : Finset ℂ :=
  (M_W.charpoly.map (algebraMap ℚ ℂ)).roots.toFinset

theorem mem_specSet_iff (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) {μ : ℂ} :
    μ ∈ specSet M_W ↔ Polynomial.aeval μ M_W.charpoly = 0 := by
  have hmonic : (M_W.charpoly.map (algebraMap ℚ ℂ)).Monic :=
    M_W.charpoly_monic.map (algebraMap ℚ ℂ)
  rw [specSet, Multiset.mem_toFinset, Polynomial.mem_roots hmonic.ne_zero,
    Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap]

theorem mem_specSet_real_iff (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) {ρ : ℝ} :
    (ρ : ℂ) ∈ specSet M_W ↔ Polynomial.aeval ρ M_W.charpoly = 0 := by
  rw [mem_specSet_iff]
  change Polynomial.aeval (algebraMap ℝ ℂ ρ) M_W.charpoly = 0 ↔ _
  rw [Polynomial.aeval_algebraMap_apply]
  exact Complex.ofReal_eq_zero

theorem specSet_isAlgebraic {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {μ : ℂ}
    (hμ : μ ∈ specSet M_W) : IsAlgebraic ℚ μ :=
  ⟨M_W.charpoly, M_W.charpoly_monic.ne_zero, (mem_specSet_iff M_W).mp hμ⟩

theorem specSet_ne_zero {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} (hdet : M_W.det ≠ 0)
    {μ : ℂ} (hμ : μ ∈ specSet M_W) : μ ≠ 0 := by
  intro hzero
  rw [mem_specSet_iff, hzero] at hμ
  have h0 : Polynomial.aeval (0 : ℚ) M_W.charpoly = 0 := by
    have hcast : (algebraMap ℚ ℂ) (Polynomial.aeval (0 : ℚ) M_W.charpoly) = 0 := by
      have h0q : (algebraMap ℚ ℂ) (0 : ℚ) = (0 : ℂ) := map_zero _
      calc
        (algebraMap ℚ ℂ) (Polynomial.aeval (0 : ℚ) M_W.charpoly)
            = Polynomial.aeval ((algebraMap ℚ ℂ) (0 : ℚ)) M_W.charpoly :=
              (Polynomial.aeval_algebraMap_apply ℂ (0 : ℚ) M_W.charpoly).symm
        _ = Polynomial.aeval (0 : ℂ) M_W.charpoly := by rw [h0q]
        _ = 0 := hμ
    exact (RingHom.injective (algebraMap ℚ ℂ)) (by simpa using hcast)
  have heval : M_W.charpoly.eval 0 = (-1) ^ Fintype.card (Fin d_W) * M_W.det := by
    have h := Matrix.det_eq_sign_charpoly_coeff M_W
    rw [Polynomial.coeff_zero_eq_eval_zero] at h
    calc
      M_W.charpoly.eval 0 = (-1) ^ Fintype.card (Fin d_W) *
          ((-1) ^ Fintype.card (Fin d_W) * M_W.charpoly.eval 0) := by
        rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
      _ = (-1) ^ Fintype.card (Fin d_W) * M_W.det := by rw [← h]
  have haeval0 : M_W.charpoly.eval 0 = 0 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero]
    simpa [Polynomial.aeval_def] using h0
  rw [haeval0] at heval
  have hsign : ((-1 : ℚ) ^ Fintype.card (Fin d_W)) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact hdet ((mul_eq_zero.mp heval.symm).resolve_left hsign)

theorem specSet_norm_pos {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} (hdet : M_W.det ≠ 0)
    {μ : ℂ} (hμ : μ ∈ specSet M_W) : 0 < ‖μ‖ :=
  norm_pos_iff.mpr (specSet_ne_zero hdet hμ)

theorem minpoly_ofReal (ρ : ℝ) : minpoly ℚ (ρ : ℂ) = minpoly ℚ ρ := by
  change minpoly ℚ (algebraMap ℝ ℂ ρ) = minpoly ℚ ρ
  exact minpoly.algebraMap_eq Complex.ofReal_injective ρ

theorem conjugate_mem_specSet {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {ρ : ℝ}
    (hρ : Polynomial.aeval ρ M_W.charpoly = 0) {μ : ℂ}
    (hμ : Polynomial.aeval μ (minpoly ℚ ρ) = 0) :
    minpoly ℚ μ = minpoly ℚ ρ ∧ μ ∈ specSet M_W := by
  have hint : IsIntegral ℚ ρ := ⟨M_W.charpoly, M_W.charpoly_monic, hρ⟩
  have hint_mu : IsIntegral ℚ μ := ⟨minpoly ℚ ρ, minpoly.monic hint, hμ⟩
  have hdvd1 : minpoly ℚ μ ∣ minpoly ℚ ρ := minpoly.dvd ℚ μ hμ
  have hdvd2 : minpoly ℚ ρ ∣ minpoly ℚ μ :=
    (minpoly.irreducible hint_mu).dvd_symm (minpoly.irreducible hint) hdvd1
  have hmin : minpoly ℚ μ = minpoly ℚ ρ :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic hint_mu) (minpoly.monic hint)
      (associated_of_dvd_dvd hdvd1 hdvd2)
  have hdvd : minpoly ℚ ρ ∣ M_W.charpoly := minpoly.dvd ℚ ρ hρ
  have hchar : Polynomial.aeval μ M_W.charpoly = 0 := by
    obtain ⟨r, hr⟩ := hdvd
    rw [hr, map_mul, hμ, zero_mul]
  exact ⟨hmin, (mem_specSet_iff M_W).mpr hchar⟩

end Spectrum

section BezoutProjector

variable {d_W : ℕ}

private lemma isCoprime_X_sub_C_of_not_dvd {K : Type*} [Field K] (ξ : K) (q : K[X])
    (hnot : ¬ (X - C ξ) ∣ q) : IsCoprime (X - C ξ) q := by
  classical
  exact (Polynomial.irreducible_X_sub_C ξ).coprime_iff_not_dvd.mpr hnot

private lemma exists_bezout_data (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) {p : ℚ[X]}
    (hp : Irreducible p) :
    letI : Fact (Irreducible p) := ⟨hp⟩
    ∃ q u v : (AdjoinRoot p)[X],
      M_W.charpoly.map (AdjoinRoot.of p) =
        (X - C (AdjoinRoot.root p)) ^
          ((M_W.charpoly.map (AdjoinRoot.of p)).rootMultiplicity (AdjoinRoot.root p)) * q ∧
      ¬ (X - C (AdjoinRoot.root p)) ∣ q ∧
      u * (X - C (AdjoinRoot.root p)) ^
          ((M_W.charpoly.map (AdjoinRoot.of p)).rootMultiplicity (AdjoinRoot.root p)) +
        v * q = 1 := by
  classical
  letI : Fact (Irreducible p) := ⟨hp⟩
  let ξ : AdjoinRoot p := AdjoinRoot.root p
  let χ : (AdjoinRoot p)[X] := M_W.charpoly.map (AdjoinRoot.of p)
  let m : ℕ := χ.rootMultiplicity ξ
  have hχ_ne : χ ≠ 0 := (M_W.charpoly_monic.map (AdjoinRoot.of p)).ne_zero
  obtain ⟨q, hχ_eq, hnotdvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd χ hχ_ne ξ
  have hcop1 : IsCoprime (X - C ξ) q := isCoprime_X_sub_C_of_not_dvd ξ q hnotdvd
  have hcop : IsCoprime ((X - C ξ) ^ m) q := hcop1.pow_left
  obtain ⟨u, v, huv⟩ := hcop
  exact ⟨q, u, v, hχ_eq, hnotdvd, huv⟩

/-- Rational polynomial matrix representing the spectral projector associated with a
minimal polynomial `p : ℚ[X]`, constructed by Bézout factoring of `M_W.charpoly` over
`AdjoinRoot p` and lifting entries back to `ℚ[X]`. -/
def projPolyMatOfMinpoly (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (p : ℚ[X]) :
    Matrix (Fin d_W) (Fin d_W) ℚ[X] := by
  classical
  exact if h : Irreducible p ∧ p ∣ M_W.charpoly then
    letI : Fact (Irreducible p) := ⟨h.1⟩
    let K := AdjoinRoot p
    let data := exists_bezout_data M_W h.1
    let q : K[X] := Classical.choose data
    let v : K[X] := Classical.choose (Classical.choose_spec (Classical.choose_spec data))
    let M_K : Matrix (Fin d_W) (Fin d_W) K := M_W.map (AdjoinRoot.of p)
    let P_K : Matrix (Fin d_W) (Fin d_W) K := Polynomial.aeval M_K (v * q)
    P_K.map fun x => Classical.choose (AdjoinRoot.mk_surjective x)
  else
    0

/-- Rational polynomial matrix `projPolyMat M_W μ` depending only on `M_W` and `minpoly ℚ μ`. -/
def projPolyMat (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (μ : ℂ) :
    Matrix (Fin d_W) (Fin d_W) ℚ[X] :=
  projPolyMatOfMinpoly M_W (minpoly ℚ μ)

/-- Complex spectral projector `Π_μ` of `M_W` at `μ : ℂ`. -/
def spectralProj (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (μ : ℂ) :
    Matrix (Fin d_W) (Fin d_W) ℂ :=
  if μ ∈ specSet M_W then
    (projPolyMat M_W μ).map fun f => Polynomial.aeval μ f
  else
    0

/-- Real spectral projector of `M_W` at a real point `ρ : ℝ`. -/
def realSpectralProj (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (ρ : ℝ) :
    Matrix (Fin d_W) (Fin d_W) ℝ :=
  (projPolyMat M_W (ρ : ℂ)).map fun f => Polynomial.aeval ρ f

theorem projPolyMat_eq_of_minpoly_eq (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) {μ ν : ℂ}
    (h : minpoly ℚ μ = minpoly ℚ ν) :
    projPolyMat M_W μ = projPolyMat M_W ν := by
  simp only [projPolyMat, h]

theorem minpoly_specSet_cond (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) {μ : ℂ}
    (hμ : μ ∈ specSet M_W) :
    Irreducible (minpoly ℚ μ) ∧ minpoly ℚ μ ∣ M_W.charpoly := by
  have hchar : Polynomial.aeval μ M_W.charpoly = 0 := (mem_specSet_iff M_W).mp hμ
  have hint : IsIntegral ℚ μ := ⟨M_W.charpoly, M_W.charpoly_monic, hchar⟩
  exact ⟨minpoly.irreducible hint, minpoly.dvd ℚ μ hchar⟩

theorem projPolyMat_eq_zero_of_notMem (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) {μ : ℂ}
    (hμ : μ ∉ specSet M_W) :
    projPolyMat M_W μ = 0 := by
  classical
  rw [projPolyMat, projPolyMatOfMinpoly]
  split_ifs with h
  · exfalso
    apply hμ
    rw [mem_specSet_iff]
    obtain ⟨r, hr⟩ := h.2
    have hzero : Polynomial.aeval μ (minpoly ℚ μ) = 0 := by
      by_cases hint : IsIntegral ℚ μ
      · exact minpoly.aeval ℚ μ
      · rw [minpoly.eq_zero hint, map_zero]
    rw [hr, map_mul, hzero, zero_mul]
  · rfl

theorem realSpectralProj_map_ofReal (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (ρ : ℝ) :
    (realSpectralProj M_W ρ).map Complex.ofRealHom = spectralProj M_W (ρ : ℂ) := by
  by_cases hρ : (ρ : ℂ) ∈ specSet M_W
  · rw [spectralProj, if_pos hρ, realSpectralProj, Matrix.map_map]
    ext i j
    simp only [Matrix.map_apply, Function.comp_apply]
    change (algebraMap ℝ ℂ) (Polynomial.aeval ρ (projPolyMat M_W (ρ : ℂ) i j)) =
      Polynomial.aeval (algebraMap ℝ ℂ ρ) (projPolyMat M_W (ρ : ℂ) i j)
    rw [Polynomial.aeval_algebraMap_apply]
  · rw [spectralProj, if_neg hρ, realSpectralProj, projPolyMat_eq_zero_of_notMem M_W hρ]
    ext i j
    simp

theorem projPolyMat_conjugate_eval (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) {ρ : ℝ}
    (hρ : (ρ : ℂ) ∈ specSet M_W) {μ : ℂ}
    (hμ : Polynomial.aeval μ (minpoly ℚ ρ) = 0) :
    projPolyMat M_W (ρ : ℂ) = projPolyMat M_W μ ∧
      (realSpectralProj M_W ρ).map Complex.ofRealHom = spectralProj M_W (ρ : ℂ) := by
  have hρ' : Polynomial.aeval ρ M_W.charpoly = 0 := (mem_specSet_real_iff M_W).mp hρ
  obtain ⟨hmin, _⟩ := conjugate_mem_specSet hρ' hμ
  rw [← minpoly_ofReal ρ] at hmin
  exact ⟨projPolyMat_eq_of_minpoly_eq M_W hmin.symm, realSpectralProj_map_ofReal M_W ρ⟩

private lemma mapMatrix_aeval {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (M : Matrix (Fin d_W) (Fin d_W) A) (f : A[X]) :
    (Polynomial.aeval M f).map φ = Polynomial.aeval (M.map φ) (f.map φ) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [map_add, Polynomial.map_add]
    calc
      ((Polynomial.aeval M f + Polynomial.aeval M g).map φ)
          = (Polynomial.aeval M f).map φ + (Polynomial.aeval M g).map φ := by
            ext i j; simp
      _ = Polynomial.aeval (M.map φ) (f.map φ) + Polynomial.aeval (M.map φ) (g.map φ) := by
            rw [hf, hg]
      _ = Polynomial.aeval (M.map φ) (f.map φ + g.map φ) := (map_add _ _ _).symm
  | monomial n a =>
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul, smul_mul_assoc, one_mul]
    have hpow : ∀ k : ℕ, (M ^ k).map φ = (M.map φ) ^ k := by
      intro k
      induction k with
      | zero =>
        ext i j
        simp [Matrix.one_apply, apply_ite φ]
      | succ k ih =>
        rw [pow_succ, pow_succ, Matrix.map_mul, ih]
    ext i j
    simp [← hpow n]

private structure SpecPolyData (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (μ : ℂ) where
  m : ℕ
  hm : 1 ≤ m
  q : ℂ[X]
  u : ℂ[X]
  v : ℂ[X]
  hchar : (complexMat M_W).charpoly = (X - C μ) ^ m * q
  hq_eval : q.eval μ ≠ 0
  hbez : u * (X - C μ) ^ m + v * q = 1
  hproj : spectralProj M_W μ = Polynomial.aeval (complexMat M_W) (v * q)

private lemma specPolyData_of_mem {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {μ : ℂ}
    (hμ : μ ∈ specSet M_W) : Nonempty (SpecPolyData M_W μ) := by
  classical
  let p := minpoly ℚ μ
  have hp : Irreducible p ∧ p ∣ M_W.charpoly := minpoly_specSet_cond M_W hμ
  letI : Fact (Irreducible p) := ⟨hp.1⟩
  let K := AdjoinRoot p
  let ξ : K := AdjoinRoot.root p
  let χ : K[X] := M_W.charpoly.map (AdjoinRoot.of p)
  let m : ℕ := χ.rootMultiplicity ξ
  let data := exists_bezout_data M_W hp.1
  let qK : K[X] := Classical.choose data
  let uK : K[X] := Classical.choose (Classical.choose_spec data)
  let vK : K[X] := Classical.choose (Classical.choose_spec (Classical.choose_spec data))
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec data))
  have hχ_eq : χ = (X - C ξ) ^ m * qK := hspec.1
  have hnotdvd : ¬ (X - C ξ) ∣ qK := hspec.2.1
  have hbezK : uK * (X - C ξ) ^ m + vK * qK = 1 := hspec.2.2
  have hmin_zero : Polynomial.aeval μ p = 0 := minpoly.aeval ℚ μ
  let φ : K →ₐ[ℚ] ℂ := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ ℂ) μ
    (by simpa [Polynomial.aeval_def] using hmin_zero)
  have hφ_of : ∀ r : ℚ, φ (AdjoinRoot.of p r) = algebraMap ℚ ℂ r :=
    fun r => AdjoinRoot.liftAlgHom_of p (Algebra.ofId ℚ ℂ) μ _ r
  have hφ_root : φ.toRingHom ξ = μ := AdjoinRoot.liftAlgHom_root p (Algebra.ofId ℚ ℂ) μ _
  have hφ_M : (M_W.map (AdjoinRoot.of p)).map φ.toRingHom = complexMat M_W := by
    ext i j
    simp only [Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hφ_of]
  have hφ_χ : χ.map φ.toRingHom = (complexMat M_W).charpoly := by
    change (M_W.charpoly.map (AdjoinRoot.of p)).map φ.toRingHom = _
    rw [Polynomial.map_map]
    have hcomp : φ.toRingHom.comp (AdjoinRoot.of p) = algebraMap ℚ ℂ := by
      ext r
      exact hφ_of r
    rw [hcomp, Matrix.charpoly_map]
  have hm : 1 ≤ m := by
    have hrootC : (complexMat M_W).charpoly.IsRoot μ := by
      rw [Polynomial.IsRoot.def, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
      exact (mem_specSet_iff M_W).mp hμ
    have hrootK : χ.IsRoot ξ := by
      rw [Polynomial.IsRoot.def]
      by_contra hne
      have hφne : φ.toRingHom (χ.eval ξ) ≠ 0 := (map_ne_zero φ.toRingHom).mpr hne
      have hev : φ.toRingHom (χ.eval ξ) = (complexMat M_W).charpoly.eval μ := by
        calc
          φ.toRingHom (χ.eval ξ)
              = φ.toRingHom (χ.eval₂ (RingHom.id K) ξ) := rfl
          _ = χ.eval₂ (φ.toRingHom.comp (RingHom.id K)) (φ.toRingHom ξ) :=
              Polynomial.hom_eval₂ χ (RingHom.id K) φ.toRingHom ξ
          _ = (χ.map φ.toRingHom).eval (φ.toRingHom ξ) := by
              rw [Polynomial.eval_map]; rfl
          _ = (complexMat M_W).charpoly.eval μ := by rw [hφ_χ, hφ_root]
      rw [hev] at hφne
      exact hφne hrootC
    exact (Polynomial.rootMultiplicity_pos (M_W.charpoly_monic.map (AdjoinRoot.of p)).ne_zero).mpr hrootK
  have hqK_eval : qK.eval ξ ≠ 0 := fun h0 => hnotdvd (Polynomial.dvd_iff_isRoot.mpr h0)
  have hq_eval : (qK.map φ.toRingHom).eval μ ≠ 0 := by
    have hev : (qK.map φ.toRingHom).eval μ = φ.toRingHom (qK.eval ξ) := by
      calc
        (qK.map φ.toRingHom).eval μ
            = (qK.map φ.toRingHom).eval (φ.toRingHom ξ) := by rw [hφ_root]
        _ = qK.eval₂ φ.toRingHom (φ.toRingHom ξ) := by rw [Polynomial.eval_map]
        _ = φ.toRingHom (qK.eval₂ (RingHom.id K) ξ) :=
            (Polynomial.hom_eval₂ qK (RingHom.id K) φ.toRingHom ξ).symm
        _ = φ.toRingHom (qK.eval ξ) := rfl
    rw [hev]
    exact (map_ne_zero φ.toRingHom).mpr hqK_eval
  have hcharC : (complexMat M_W).charpoly = (X - C μ) ^ m * (qK.map φ.toRingHom) := by
    rw [← hφ_χ, hχ_eq, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, hφ_root]
  have hbezC : (uK.map φ.toRingHom) * (X - C μ) ^ m +
      (vK.map φ.toRingHom) * (qK.map φ.toRingHom) = 1 := by
    have h1 := congrArg (Polynomial.map φ.toRingHom) hbezK
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one] at h1
    change Polynomial.map φ.toRingHom uK * (X - C (φ.toRingHom ξ)) ^ m +
      Polynomial.map φ.toRingHom vK * Polynomial.map φ.toRingHom qK = 1 at h1
    rwa [hφ_root] at h1
  have hproj : spectralProj M_W μ =
      Polynomial.aeval (complexMat M_W) ((vK.map φ.toRingHom) * (qK.map φ.toRingHom)) := by
    rw [spectralProj, if_pos hμ, projPolyMat, projPolyMatOfMinpoly, dif_pos hp]
    ext i j
    simp only [Matrix.map_apply]
    set x := (Polynomial.aeval (M_W.map (AdjoinRoot.of p)) (vK * qK)) i j
    have hmk : AdjoinRoot.mk p (Classical.choose (AdjoinRoot.mk_surjective x)) = x :=
      Classical.choose_spec (AdjoinRoot.mk_surjective x)
    have hlhs : Polynomial.aeval μ (Classical.choose (AdjoinRoot.mk_surjective x)) =
        φ x := by
      have hof : (↑(Algebra.ofId ℚ ℂ) : ℚ →+* ℂ) = algebraMap ℚ ℂ := by
        ext r
        simp [Algebra.ofId_apply]
      conv_rhs => rw [← hmk]
      dsimp only [φ]
      rw [AdjoinRoot.liftAlgHom_mk, Polynomial.aeval_def, hof]
    rw [hlhs]
    have hmat := mapMatrix_aeval φ.toRingHom (M_W.map (AdjoinRoot.of p)) (vK * qK)
    rw [hφ_M, Polynomial.map_mul] at hmat
    exact congrArg (fun M => M i j) hmat
  exact ⟨⟨m, hm, qK.map φ.toRingHom, uK.map φ.toRingHom, vK.map φ.toRingHom,
    hcharC, hq_eval, hbezC, hproj⟩⟩

private lemma aeval_charpoly_complexMat (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) :
    Polynomial.aeval (complexMat M_W) (complexMat M_W).charpoly = 0 :=
  Matrix.aeval_self_charpoly (complexMat M_W)

private lemma aeval_X_sub_C (M : Matrix (Fin d_W) (Fin d_W) ℂ) (μ : ℂ) :
    Polynomial.aeval M (X - C μ) = M - μ • (1 : Matrix (Fin d_W) (Fin d_W) ℂ) := by
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]

theorem spectralProj_idempotent (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (μ : ℂ) :
    spectralProj M_W μ * spectralProj M_W μ = spectralProj M_W μ := by
  by_cases hμ : μ ∈ specSet M_W
  · obtain ⟨d⟩ := specPolyData_of_mem hμ
    rw [d.hproj]
    have h1 : (d.v * d.q) * (1 - d.v * d.q) =
        (d.u * d.v) * (complexMat M_W).charpoly := by
      have hsub : 1 - d.v * d.q = d.u * (X - C μ) ^ d.m :=
        sub_eq_of_eq_add d.hbez.symm
      rw [hsub, d.hchar]
      ring
    have h2 : Polynomial.aeval (complexMat M_W) (d.v * d.q) *
        (1 - Polynomial.aeval (complexMat M_W) (d.v * d.q)) = 0 := by
      calc
        Polynomial.aeval (complexMat M_W) (d.v * d.q) *
            (1 - Polynomial.aeval (complexMat M_W) (d.v * d.q))
            = Polynomial.aeval (complexMat M_W) (d.v * d.q) *
                Polynomial.aeval (complexMat M_W) (1 - d.v * d.q) := by
              rw [map_sub, map_one]
        _ = Polynomial.aeval (complexMat M_W) ((d.v * d.q) * (1 - d.v * d.q)) :=
              (map_mul _ _ _).symm
        _ = Polynomial.aeval (complexMat M_W) ((d.u * d.v) * (complexMat M_W).charpoly) := by
              rw [h1]
        _ = Polynomial.aeval (complexMat M_W) (d.u * d.v) *
              Polynomial.aeval (complexMat M_W) (complexMat M_W).charpoly := map_mul _ _ _
        _ = 0 := by rw [aeval_charpoly_complexMat, mul_zero]
    rw [mul_sub, mul_one, sub_eq_zero] at h2
    exact h2.symm
  · rw [spectralProj, if_neg hμ, zero_mul]

theorem spectralProj_comm (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (μ : ℂ) :
    spectralProj M_W μ * complexMat M_W = complexMat M_W * spectralProj M_W μ := by
  by_cases hμ : μ ∈ specSet M_W
  · obtain ⟨d⟩ := specPolyData_of_mem hμ
    rw [d.hproj]
    have hX : complexMat M_W = Polynomial.aeval (complexMat M_W) (X : ℂ[X]) :=
      (Polynomial.aeval_X _).symm
    conv_lhs => arg 2; rw [hX]
    conv_rhs => arg 1; rw [hX]
    rw [← map_mul, ← map_mul, mul_comm (d.v * d.q) X]
  · rw [spectralProj, if_neg hμ, zero_mul, mul_zero]

theorem spectralProj_nilpotent (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (μ : ℂ) :
    ((complexMat M_W - μ • 1) ^ d_W) * spectralProj M_W μ = 0 := by
  by_cases hμ : μ ∈ specSet M_W
  · obtain ⟨d⟩ := specPolyData_of_mem hμ
    have hm_le : d.m ≤ d_W := by
      have hdeg : (complexMat M_W).charpoly.natDegree = d_W := by
        simp [Matrix.charpoly_natDegree_eq_dim]
      have hdvd : (X - C μ) ^ d.m ∣ (complexMat M_W).charpoly := ⟨d.q, d.hchar⟩
      have hne : (complexMat M_W).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
      have h1 := Polynomial.natDegree_le_of_dvd hdvd hne
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one, hdeg] at h1
      exact h1
    rw [d.hproj, ← aeval_X_sub_C, ← map_pow, ← map_mul]
    have hsplit : (X - C μ) ^ d_W * (d.v * d.q) =
        ((X - C μ) ^ (d_W - d.m) * d.v) * (complexMat M_W).charpoly := by
      rw [d.hchar]
      have hpow : (X - C μ) ^ d_W = (X - C μ) ^ (d_W - d.m) * (X - C μ) ^ d.m := by
        rw [← pow_add, Nat.sub_add_cancel hm_le]
      rw [hpow]
      ring
    rw [hsplit, map_mul, aeval_charpoly_complexMat, mul_zero]
  · rw [spectralProj, if_neg hμ, mul_zero]

theorem spectralProj_on_genEigen (M_W : Matrix (Fin d_W) (Fin d_W) ℚ)
    (μ ν : ℂ) (D : ℕ) (v : Fin d_W → ℂ)
    (hv : ((complexMat M_W - ν • 1) ^ D) *ᵥ v = 0) :
    spectralProj M_W μ *ᵥ v = if ν = μ then v else 0 := by
  have haeval_mulVec : ∀ f g : ℂ[X],
      Polynomial.aeval (complexMat M_W) (f * g) *ᵥ v =
        Polynomial.aeval (complexMat M_W) f *ᵥ (Polynomial.aeval (complexMat M_W) g *ᵥ v) := by
    intro f g
    rw [map_mul, Matrix.mulVec_mulVec]
  have hpow_v : Polynomial.aeval (complexMat M_W) ((X - C ν) ^ D) *ᵥ v = 0 := by
    rw [map_pow, aeval_X_sub_C]
    exact hv
  have hchar_v : Polynomial.aeval (complexMat M_W) (complexMat M_W).charpoly *ᵥ v = 0 := by
    rw [aeval_charpoly_complexMat, Matrix.zero_mulVec]
  by_cases hν : ν ∈ specSet M_W
  · by_cases hne : ν = μ
    · subst hne
      rw [if_pos rfl]
      obtain ⟨d⟩ := specPolyData_of_mem hν
      have hnotdvd : ¬ (X - C ν) ∣ d.q := fun hd => d.hq_eval (Polynomial.dvd_iff_isRoot.mp hd)
      have hcop : IsCoprime ((X - C ν) ^ D) d.q :=
        (isCoprime_X_sub_C_of_not_dvd ν d.q hnotdvd).pow_left
      obtain ⟨a, b, hab⟩ := hcop
      have hmul : (a * (X - C ν) ^ d.m) * (X - C ν) ^ D +
          b * (complexMat M_W).charpoly = (X - C ν) ^ d.m := by
        rw [d.hchar]
        calc
          (a * (X - C ν) ^ d.m) * (X - C ν) ^ D + b * ((X - C ν) ^ d.m * d.q)
              = (a * (X - C ν) ^ D + b * d.q) * (X - C ν) ^ d.m := by ring
          _ = 1 * (X - C ν) ^ d.m := by rw [hab]
          _ = (X - C ν) ^ d.m := one_mul _
      have hm_v : Polynomial.aeval (complexMat M_W) ((X - C ν) ^ d.m) *ᵥ v = 0 := by
        rw [← hmul, map_add, Matrix.add_mulVec, haeval_mulVec, haeval_mulVec,
          hpow_v, hchar_v, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
      have h1sub : 1 - d.v * d.q = d.u * (X - C ν) ^ d.m := sub_eq_of_eq_add d.hbez.symm
      have h1eq : (1 : Matrix (Fin d_W) (Fin d_W) ℂ) =
          Polynomial.aeval (complexMat M_W) (1 : ℂ[X]) := (map_one _).symm
      have hsub_v : (1 - spectralProj M_W ν) *ᵥ v = 0 := by
        rw [d.hproj, h1eq, ← map_sub, h1sub, haeval_mulVec, hm_v, Matrix.mulVec_zero]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hsub_v
      exact hsub_v.symm
    · rw [if_neg hne]
      by_cases hμ : μ ∈ specSet M_W
      · obtain ⟨d⟩ := specPolyData_of_mem hμ
        have hcop1 : IsCoprime (X - C ν) (X - C μ) := by
          refine ⟨C (μ - ν)⁻¹, -C (μ - ν)⁻¹, ?_⟩
          have hnz : μ - ν ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
          calc
            C (μ - ν)⁻¹ * (X - C ν) + -C (μ - ν)⁻¹ * (X - C μ)
                = C ((μ - ν)⁻¹ * (μ - ν)) := by simp only [map_sub, map_mul]; ring
            _ = C 1 := by rw [inv_mul_cancel₀ hnz]
            _ = 1 := map_one C
        have hcop : IsCoprime ((X - C ν) ^ D) ((X - C μ) ^ d.m) := hcop1.pow_left.pow_right
        obtain ⟨a, b, hab⟩ := hcop
        have hmul : (a * (d.v * d.q)) * (X - C ν) ^ D +
            (b * d.v) * (complexMat M_W).charpoly = d.v * d.q := by
          rw [d.hchar]
          calc
            (a * (d.v * d.q)) * (X - C ν) ^ D + (b * d.v) * ((X - C μ) ^ d.m * d.q)
                = (a * (X - C ν) ^ D + b * (X - C μ) ^ d.m) * (d.v * d.q) := by ring
            _ = 1 * (d.v * d.q) := by rw [hab]
            _ = d.v * d.q := one_mul _
        rw [d.hproj, ← hmul, map_add, Matrix.add_mulVec, haeval_mulVec, haeval_mulVec,
          hpow_v, hchar_v, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
      · rw [spectralProj, if_neg hμ, Matrix.zero_mulVec]
  · have hnotroot : ¬ (complexMat M_W).charpoly.IsRoot ν := by
      rw [Polynomial.IsRoot.def, Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
      exact fun h => hν ((mem_specSet_iff M_W).mpr h)
    have hnotdvd : ¬ (X - C ν) ∣ (complexMat M_W).charpoly :=
      fun hd => hnotroot (Polynomial.dvd_iff_isRoot.mp hd)
    have hcop : IsCoprime ((X - C ν) ^ D) (complexMat M_W).charpoly :=
      (isCoprime_X_sub_C_of_not_dvd ν (complexMat M_W).charpoly hnotdvd).pow_left
    obtain ⟨a, b, hab⟩ := hcop
    have hv0 : v = 0 := by
      calc
        v = Polynomial.aeval (complexMat M_W) (1 : ℂ[X]) *ᵥ v := by rw [map_one, Matrix.one_mulVec]
        _ = Polynomial.aeval (complexMat M_W) (a * (X - C ν) ^ D + b * (complexMat M_W).charpoly) *ᵥ v := by
            rw [hab]
        _ = 0 := by
            rw [map_add, Matrix.add_mulVec, haeval_mulVec, haeval_mulVec,
              hpow_v, hchar_v, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]
    rw [hv0, Matrix.mulVec_zero]
    split_ifs <;> rfl

theorem sum_spectralProj_eq_one (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) :
    ∑ μ ∈ specSet M_W, spectralProj M_W μ = 1 := by
  let T : Module.End ℂ (Fin d_W → ℂ) := (complexMat M_W).toLin'
  have hmul_sum : ∀ x : Fin d_W → ℂ, (∑ μ ∈ specSet M_W, spectralProj M_W μ) *ᵥ x = x := by
    intro x
    have hx := sum_primaryPart T x
    have hcomp : ∀ u ∈ primarySupport T x,
        (∑ μ ∈ specSet M_W, spectralProj M_W μ) *ᵥ primaryPart T u x = primaryPart T u x := by
      intro u hu
      have hnil : ((complexMat M_W - u • 1) ^ d_W) *ᵥ primaryPart T u x = 0 := by
        have h := primaryPart_shift_pow T u x
        rw [Module.finrank_fin_fun] at h
        have hshift : shift T u = (complexMat M_W - u • 1).toLin' := by
          ext w i
          simp [shift, T]
        rw [hshift] at h
        clear hshift
        have hpow : ∀ k : ℕ, (complexMat M_W - u • 1).toLin' ^ k =
            ((complexMat M_W - u • 1) ^ k).toLin' := by
          intro k
          induction k with
          | zero => ext w i; simp
          | succ k ih =>
            rw [pow_succ, pow_succ, ih, Module.End.mul_eq_comp, ← Matrix.toLin'_mul]
        rw [hpow, Matrix.toLin'_apply] at h
        exact h
      have hu_spec : u ∈ specSet M_W := by
        by_contra hnot
        have h0 := spectralProj_on_genEigen M_W u u d_W (primaryPart T u x) hnil
        rw [if_pos rfl, spectralProj, if_neg hnot, Matrix.zero_mulVec] at h0
        exact (mem_primarySupport_iff T).mp hu h0.symm
      rw [Matrix.sum_mulVec]
      have hterm : ∀ μ ∈ specSet M_W,
          spectralProj M_W μ *ᵥ primaryPart T u x =
            if u = μ then primaryPart T u x else 0 :=
        fun μ _ => spectralProj_on_genEigen M_W μ u d_W (primaryPart T u x) hnil
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq, if_pos hu_spec]
    calc
      (∑ μ ∈ specSet M_W, spectralProj M_W μ) *ᵥ x
          = (∑ μ ∈ specSet M_W, spectralProj M_W μ).mulVecLin
              (∑ u ∈ primarySupport T x, primaryPart T u x) := by
            rw [hx, Matrix.mulVecLin_apply]
      _ = ∑ u ∈ primarySupport T x,
            (∑ μ ∈ specSet M_W, spectralProj M_W μ) *ᵥ primaryPart T u x := by
            rw [map_sum]
            rfl
      _ = ∑ u ∈ primarySupport T x, primaryPart T u x := Finset.sum_congr rfl hcomp
      _ = x := hx
  ext i j
  have h := congrFun (hmul_sum (Pi.single j (1 : ℂ))) i
  simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h

theorem realSpectralProj_on_genEigen (M_W : Matrix (Fin d_W) (Fin d_W) ℚ)
    {ρ : ℝ} (_hρ : (ρ : ℂ) ∈ specSet M_W) (D : ℕ) (w : Fin d_W → ℝ)
    (hw : ((realMat M_W - ρ • 1) ^ D) *ᵥ w = 0) :
    realSpectralProj M_W ρ *ᵥ w = w ∧
      w = ∑ s : Fin d_W, w s • (realSpectralProj M_W ρ *ᵥ (Pi.single s 1 : Fin d_W → ℝ)) := by
  have hcast_mat : (realMat M_W - ρ • (1 : Matrix (Fin d_W) (Fin d_W) ℝ)).map Complex.ofRealHom =
      complexMat M_W - (ρ : ℂ) • 1 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, realMat, complexMat, map_sub, map_mul, Complex.ofRealHom_eq_coe]
    split_ifs <;> simp
  have hwC : ((complexMat M_W - (ρ : ℂ) • 1) ^ D) *ᵥ (fun i => (w i : ℂ)) = 0 := by
    have hpow : ∀ k : ℕ,
        (((realMat M_W - ρ • (1 : Matrix (Fin d_W) (Fin d_W) ℝ)) ^ k).map Complex.ofRealHom) =
          (complexMat M_W - (ρ : ℂ) • 1) ^ k := by
      intro k
      induction k with
      | zero =>
        ext i j
        simp [Matrix.one_apply, apply_ite Complex.ofRealHom]
      | succ k ih =>
        rw [pow_succ, pow_succ, Matrix.map_mul, ih, hcast_mat]
    have hmap := congrArg (fun u : Fin d_W → ℝ => fun i => (u i : ℂ)) hw
    ext i
    have hi := congrFun hmap i
    rw [← hpow D]
    simpa [Matrix.mulVec, dotProduct] using hi
  have hspec := spectralProj_on_genEigen M_W (ρ : ℂ) (ρ : ℂ) D (fun i => (w i : ℂ)) hwC
  rw [if_pos rfl, ← realSpectralProj_map_ofReal M_W ρ] at hspec
  have hreal : realSpectralProj M_W ρ *ᵥ w = w := by
    ext i
    apply Complex.ofReal_injective
    have hi := congrFun hspec i
    simpa [Matrix.mulVec, dotProduct] using hi
  refine ⟨hreal, ?_⟩
  have hdecomp : w = ∑ s : Fin d_W, w s • (Pi.single s 1 : Fin d_W → ℝ) := by
    ext i
    simp [Pi.single_apply]
  conv_lhs => rw [← hreal, hdecomp]
  rw [← Matrix.mulVecLin_apply, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul]

end BezoutProjector

section CyclicJordanChain

variable {d_W : ℕ}

theorem complex_orbit_spans {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {α₀ : Fin d_W → ℚ}
    (hcyc : Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤) :
    Submodule.span ℂ (Set.range fun j : ℕ => (complexMat M_W ^ j) *ᵥ complexVec α₀) = ⊤ := by
  have hpow : ∀ j : ℕ, (complexMat M_W ^ j) *ᵥ complexVec α₀ = complexVec ((M_W ^ j) *ᵥ α₀) := by
    intro j
    have hmat : complexMat M_W ^ j = (M_W ^ j).map (algebraMap ℚ ℂ) := by
      induction j with
      | zero =>
        ext i k
        simp [Matrix.one_apply, apply_ite (algebraMap ℚ ℂ)]
      | succ j ih =>
        rw [pow_succ, pow_succ, ih, ← Matrix.map_mul]
    rw [hmat]
    ext i
    simp [complexVec, Matrix.mulVec, dotProduct]
  rw [eq_top_iff]
  intro x _
  have hx : x = ∑ i : Fin d_W, x i • (Pi.single i 1 : Fin d_W → ℂ) := by
    ext k
    simp [Pi.single_apply]
  rw [hx]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
  have hi : (Pi.single i (1 : ℚ) : Fin d_W → ℚ) ∈
      Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) := by
    rw [hcyc]
    trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hi
  obtain ⟨c, hc⟩ := hi
  have hc' : (Pi.single i (1 : ℂ) : Fin d_W → ℂ) =
      c.sum fun j q => (q : ℂ) • ((complexMat M_W ^ j) *ᵥ complexVec α₀) := by
    ext k
    have hck := congrFun hc k
    have hcast : (((Pi.single i (1 : ℚ) : Fin d_W → ℚ) k : ℚ) : ℂ) =
        ((c.sum (fun j q => q • ((M_W ^ j) *ᵥ α₀)) k : ℚ) : ℂ) := by
      rw [← hck]
    have hsingle : (((Pi.single i (1 : ℚ) : Fin d_W → ℚ) k : ℚ) : ℂ) =
        (Pi.single i (1 : ℂ) : Fin d_W → ℂ) k := by
      simp only [Pi.single_apply]
      split_ifs <;> simp
    rw [hsingle] at hcast
    rw [hcast]
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Rat.cast_sum, Rat.cast_mul, hpow]
  rw [hc']
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Generalized eigenspace `W_μ = range (Π_μ *ᵥ ·)` in `Fin d_W → ℂ`. -/
def spectralSpace (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (μ : ℂ) :
    Submodule ℂ (Fin d_W → ℂ) :=
  LinearMap.range (spectralProj M_W μ).mulVecLin

/-- Shifted nilpotent-on-`W_μ` matrix `N_μ = M_ℂ - μ • 1`. -/
abbrev shiftMat (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (μ : ℂ) :
    Matrix (Fin d_W) (Fin d_W) ℂ :=
  complexMat M_W - μ • 1

/-- Projected cyclic seed `α_μ = Π_μ *ᵥ α₀`. -/
def cyclicSeed (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (α₀ : Fin d_W → ℚ) (μ : ℂ) :
    Fin d_W → ℂ :=
  spectralProj M_W μ *ᵥ complexVec α₀

private lemma spectralProj_comm_shift (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (μ : ℂ) :
    spectralProj M_W μ * shiftMat M_W μ = shiftMat M_W μ * spectralProj M_W μ := by
  rw [shiftMat, mul_sub, sub_mul, spectralProj_comm M_W μ, mul_smul_one, smul_one_mul]

private lemma spectralProj_comm_shift_pow (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (μ : ℂ) (k : ℕ) :
    spectralProj M_W μ * shiftMat M_W μ ^ k = shiftMat M_W μ ^ k * spectralProj M_W μ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, spectralProj_comm_shift, ← mul_assoc, ← pow_succ]

private lemma shift_pow_cyclicSeed_mem (M_W : Matrix (Fin d_W) (Fin d_W) ℚ)
    (α₀ : Fin d_W → ℚ) (μ : ℂ) (k : ℕ) :
    (shiftMat M_W μ ^ k) *ᵥ cyclicSeed M_W α₀ μ ∈ spectralSpace M_W μ := by
  refine ⟨(shiftMat M_W μ ^ k) *ᵥ complexVec α₀, ?_⟩
  change spectralProj M_W μ *ᵥ ((shiftMat M_W μ ^ k) *ᵥ complexVec α₀) = _
  rw [Matrix.mulVec_mulVec, spectralProj_comm_shift_pow, ← Matrix.mulVec_mulVec]
  rfl

private lemma shift_pow_d_W_cyclicSeed (M_W : Matrix (Fin d_W) (Fin d_W) ℚ)
    (α₀ : Fin d_W → ℚ) (μ : ℂ) :
    (shiftMat M_W μ ^ d_W) *ᵥ cyclicSeed M_W α₀ μ = 0 := by
  rw [cyclicSeed, Matrix.mulVec_mulVec, spectralProj_nilpotent, Matrix.zero_mulVec]

theorem spectralSpace_ne_bot {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {μ : ℂ}
    (hμ : μ ∈ specSet M_W) :
    spectralSpace M_W μ ≠ ⊥ := by
  have hdet : (Matrix.diagonal (fun _ : Fin d_W => μ) - complexMat M_W).det = 0 := by
    have hroot : (complexMat M_W).charpoly.eval μ = 0 := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
      exact (mem_specSet_iff M_W).mp hμ
    rw [Matrix.eval_charpoly] at hroot
    exact hroot
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hv_shift : (complexMat M_W - μ • (1 : Matrix (Fin d_W) (Fin d_W) ℂ)) *ᵥ v = 0 := by
    have hmat : complexMat M_W - μ • (1 : Matrix (Fin d_W) (Fin d_W) ℂ) =
        -(Matrix.diagonal (fun _ : Fin d_W => μ) - complexMat M_W) := by
      ext i j
      simp [Matrix.one_apply, Matrix.diagonal_apply]
    rw [hmat, Matrix.neg_mulVec, hv_ker, neg_zero]
  have hv_mem : v ∈ spectralSpace M_W μ := by
    refine ⟨v, ?_⟩
    change spectralProj M_W μ *ᵥ v = v
    have h := spectralProj_on_genEigen M_W μ μ 1 v (by simpa [pow_one] using hv_shift)
    simpa using h
  intro hbot
  rw [hbot] at hv_mem
  exact hv_ne ((Submodule.mem_bot ℂ).mp hv_mem)

theorem spectralSpace_eq_span_chain {M_W : Matrix (Fin d_W) (Fin d_W) ℚ}
    {α₀ : Fin d_W → ℚ}
    (hcyc : Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤)
    (μ : ℂ) :
    Submodule.span ℂ (Set.range fun r : Fin d_W => (shiftMat M_W μ ^ r.val) *ᵥ cyclicSeed M_W α₀ μ) =
      spectralSpace M_W μ := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro y ⟨r, rfl⟩
    exact shift_pow_cyclicSeed_mem M_W α₀ μ r.val
  · rintro y ⟨x, rfl⟩
    change spectralProj M_W μ *ᵥ x ∈ _
    have hx : x ∈ Submodule.span ℂ (Set.range fun j : ℕ => (complexMat M_W ^ j) *ᵥ complexVec α₀) := by
      rw [complex_orbit_spans hcyc]
      trivial
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [Finsupp.sum, ← Matrix.mulVecLin_apply, map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul]
    refine Submodule.smul_mem _ _ ?_
    have hcomm_pow : ∀ k : ℕ,
        spectralProj M_W μ * complexMat M_W ^ k = complexMat M_W ^ k * spectralProj M_W μ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, ← mul_assoc, ih, mul_assoc, spectralProj_comm, ← mul_assoc, ← pow_succ]
    rw [Matrix.mulVec_mulVec, hcomm_pow, ← Matrix.mulVec_mulVec]
    change (complexMat M_W ^ j) *ᵥ cyclicSeed M_W α₀ μ ∈ _
    have hhc : Commute (μ • (1 : Matrix (Fin d_W) (Fin d_W) ℂ)) (shiftMat M_W μ) := by
      rw [← Algebra.algebraMap_eq_smul_one]
      exact Algebra.commutes μ _
    have hsplit : complexMat M_W = μ • (1 : Matrix (Fin d_W) (Fin d_W) ℂ) + shiftMat M_W μ := by
      rw [shiftMat, add_sub_cancel]
    rw [hsplit, hhc.add_pow, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun r _ => ?_
    rw [mul_assoc, ← Matrix.mulVec_mulVec]
    have hpow_smul : (μ • (1 : Matrix (Fin d_W) (Fin d_W) ℂ)) ^ r =
        μ ^ r • (1 : Matrix (Fin d_W) (Fin d_W) ℂ) := by
      rw [smul_pow, one_pow]
    rw [hpow_smul, Matrix.smul_mulVec, Matrix.one_mulVec]
    refine Submodule.smul_mem _ _ ?_
    rw [← Matrix.mulVec_mulVec]
    have hnat : ((j.choose r : ℕ) : Matrix (Fin d_W) (Fin d_W) ℂ) *ᵥ cyclicSeed M_W α₀ μ =
        (j.choose r : ℂ) • cyclicSeed M_W α₀ μ := by
      rw [← nsmul_one (j.choose r), Matrix.smul_mulVec, Matrix.one_mulVec, Nat.cast_smul_eq_nsmul]
    rw [hnat, Matrix.mulVec_smul]
    refine Submodule.smul_mem _ _ ?_
    by_cases hr : j - r < d_W
    · exact Submodule.subset_span ⟨⟨j - r, hr⟩, rfl⟩
    · have hge : d_W ≤ j - r := Nat.le_of_not_lt hr
      have h0 : (shiftMat M_W μ ^ (j - r)) *ᵥ cyclicSeed M_W α₀ μ = 0 := by
        rw [← Nat.sub_add_cancel hge, pow_add, ← Matrix.mulVec_mulVec,
          shift_pow_d_W_cyclicSeed, Matrix.mulVec_zero]
      rw [h0]
      exact Submodule.zero_mem _

theorem cyclicSeed_ne_zero {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {α₀ : Fin d_W → ℚ}
    (hcyc : Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤)
    {μ : ℂ} (hμ : μ ∈ specSet M_W) :
    cyclicSeed M_W α₀ μ ≠ 0 := by
  intro h0
  have hbot : spectralSpace M_W μ = ⊥ := by
    rw [← spectralSpace_eq_span_chain hcyc μ]
    rw [Submodule.span_eq_bot]
    rintro y ⟨r, rfl⟩
    dsimp only
    rw [h0, Matrix.mulVec_zero]
  exact spectralSpace_ne_bot hμ hbot

private lemma exists_shift_pow_eq_zero (M_W : Matrix (Fin d_W) (Fin d_W) ℚ)
    (α₀ : Fin d_W → ℚ) (μ : ℂ) :
    ∃ k : ℕ, (shiftMat M_W μ ^ k) *ᵥ cyclicSeed M_W α₀ μ = 0 :=
  ⟨d_W, shift_pow_d_W_cyclicSeed M_W α₀ μ⟩

/-- Length `s_μ` of the cyclic Jordan chain generated by `α_μ = Π_μ *ᵥ α₀`. -/
def chainLen (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (α₀ : Fin d_W → ℚ) (μ : ℂ) : ℕ :=
  Nat.find (exists_shift_pow_eq_zero M_W α₀ μ)

theorem chainLen_le (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (α₀ : Fin d_W → ℚ) (μ : ℂ) :
    chainLen M_W α₀ μ ≤ d_W :=
  Nat.find_min' (exists_shift_pow_eq_zero M_W α₀ μ) (shift_pow_d_W_cyclicSeed M_W α₀ μ)

theorem chainLen_pow_eq_zero (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (α₀ : Fin d_W → ℚ) (μ : ℂ) :
    (shiftMat M_W μ ^ chainLen M_W α₀ μ) *ᵥ cyclicSeed M_W α₀ μ = 0 :=
  Nat.find_spec (exists_shift_pow_eq_zero M_W α₀ μ)

theorem chainLen_pow_ne_zero_of_lt (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (α₀ : Fin d_W → ℚ)
    (μ : ℂ) {r : ℕ} (hr : r < chainLen M_W α₀ μ) :
    (shiftMat M_W μ ^ r) *ᵥ cyclicSeed M_W α₀ μ ≠ 0 :=
  Nat.find_min (exists_shift_pow_eq_zero M_W α₀ μ) hr

theorem chainLen_pos {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {α₀ : Fin d_W → ℚ}
    (hcyc : Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤)
    {μ : ℂ} (hμ : μ ∈ specSet M_W) :
    0 < chainLen M_W α₀ μ := by
  rw [Nat.pos_iff_ne_zero]
  intro h0
  have hspec := chainLen_pow_eq_zero M_W α₀ μ
  rw [h0, pow_zero, Matrix.one_mulVec] at hspec
  exact cyclicSeed_ne_zero hcyc hμ hspec

theorem chainLen_pow_eq_zero_of_le (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (α₀ : Fin d_W → ℚ)
    (μ : ℂ) {r : ℕ} (hr : chainLen M_W α₀ μ ≤ r) :
    (shiftMat M_W μ ^ r) *ᵥ cyclicSeed M_W α₀ μ = 0 := by
  rw [← Nat.sub_add_cancel hr, pow_add, ← Matrix.mulVec_mulVec,
    chainLen_pow_eq_zero, Matrix.mulVec_zero]

theorem chain_linearIndependent (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (α₀ : Fin d_W → ℚ)
    (μ : ℂ) :
    LinearIndependent ℂ
      (fun r : Fin (chainLen M_W α₀ μ) => (shiftMat M_W μ ^ r.val) *ᵥ cyclicSeed M_W α₀ μ) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc r
  by_contra hne
  let S : Finset (Fin (chainLen M_W α₀ μ)) := Finset.univ.filter fun i => c i ≠ 0
  have hS : S.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  let r₀ := S.min' hS
  have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hS
  have hc₀ : c r₀ ≠ 0 := (Finset.mem_filter.mp hr₀_mem).2
  have hmin : ∀ i : Fin (chainLen M_W α₀ μ), i < r₀ → c i = 0 := by
    intro i hi
    by_contra hci
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hci⟩
    exact not_lt_of_ge (Finset.min'_le S i hiS) hi
  let k := chainLen M_W α₀ μ - 1 - r₀.val
  have happ := congrArg (fun v => (shiftMat M_W μ ^ k) *ᵥ v) hc
  rw [Matrix.mulVec_zero, ← Matrix.mulVecLin_apply, map_sum] at happ
  have hsingle : ∀ i : Fin (chainLen M_W α₀ μ),
      (shiftMat M_W μ ^ k).mulVecLin (c i • ((shiftMat M_W μ ^ i.val) *ᵥ cyclicSeed M_W α₀ μ)) =
        if i = r₀ then c r₀ • ((shiftMat M_W μ ^ (chainLen M_W α₀ μ - 1)) *ᵥ cyclicSeed M_W α₀ μ)
        else 0 := by
    intro i
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add]
    rcases lt_trichotomy i r₀ with hlt | heq | hgt
    · rw [if_neg hlt.ne, hmin i hlt, zero_smul]
    · subst heq
      rw [if_pos rfl]
      have hexp : k + r₀.val = chainLen M_W α₀ μ - 1 := by
        have hr_lt : r₀.val < chainLen M_W α₀ μ := r₀.isLt
        omega
      rw [hexp]
    · rw [if_neg hgt.ne']
      have hge : chainLen M_W α₀ μ ≤ k + i.val := by
        have hi_gt : r₀.val < i.val := hgt
        have hr_lt : r₀.val < chainLen M_W α₀ μ := r₀.isLt
        omega
      rw [chainLen_pow_eq_zero_of_le M_W α₀ μ hge, smul_zero]
  rw [Finset.sum_congr rfl fun i _ => hsingle i, Finset.sum_ite_eq',
    if_pos (Finset.mem_univ r₀)] at happ
  have hvec0 : (shiftMat M_W μ ^ (chainLen M_W α₀ μ - 1)) *ᵥ cyclicSeed M_W α₀ μ = 0 :=
    (smul_eq_zero.mp happ).resolve_left hc₀
  have hlt_len : chainLen M_W α₀ μ - 1 < chainLen M_W α₀ μ := by
    have := r₀.isLt
    omega
  exact chainLen_pow_ne_zero_of_lt M_W α₀ μ hlt_len hvec0

/-- Cyclic Jordan basis `α_μ, N_μ α_μ, ..., N_μ^(s_μ - 1) α_μ` of `W_μ`. -/
def chainBasis {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {α₀ : Fin d_W → ℚ}
    (hcyc : Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤)
    (μ : ℂ) :
    Module.Basis (Fin (chainLen M_W α₀ μ)) ℂ (spectralSpace M_W μ) :=
  Module.Basis.mk
    (v := fun r => ⟨(shiftMat M_W μ ^ r.val) *ᵥ cyclicSeed M_W α₀ μ,
      shift_pow_cyclicSeed_mem M_W α₀ μ r.val⟩)
    (by
      have hind := chain_linearIndependent M_W α₀ μ
      exact (LinearMap.linearIndependent_iff (spectralSpace M_W μ).subtype
        (Submodule.ker_subtype _)).mp hind)
    (by
      rw [top_le_iff, eq_top_iff]
      intro y _
      have hy : (y : Fin d_W → ℂ) ∈
          Submodule.span ℂ (Set.range fun r : Fin d_W =>
            (shiftMat M_W μ ^ r.val) *ᵥ cyclicSeed M_W α₀ μ) := by
        rw [spectralSpace_eq_span_chain hcyc μ]
        exact y.2
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hy
      obtain ⟨c, hc⟩ := hy
      have hy_eq : y = c.sum fun r a =>
          if h : r.val < chainLen M_W α₀ μ then
            a • ⟨(shiftMat M_W μ ^ r.val) *ᵥ cyclicSeed M_W α₀ μ,
              shift_pow_cyclicSeed_mem M_W α₀ μ r.val⟩
          else 0 := by
        ext i
        have hi := congrFun hc i
        rw [← hi]
        simp only [Finsupp.sum, Submodule.coe_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs with h
        · rfl
        · have hge : chainLen M_W α₀ μ ≤ r.val := Nat.le_of_not_lt h
          rw [chainLen_pow_eq_zero_of_le M_W α₀ μ hge, smul_zero, Pi.zero_apply]
          rfl
      rw [hy_eq]
      refine Submodule.sum_mem _ fun r _ => ?_
      dsimp only
      split_ifs with h
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨r.val, h⟩, rfl⟩)
      · exact Submodule.zero_mem _)

@[simp]
theorem chainBasis_apply {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {α₀ : Fin d_W → ℚ}
    (hcyc : Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤)
    (μ : ℂ) (r : Fin (chainLen M_W α₀ μ)) :
    ((chainBasis hcyc μ r : spectralSpace M_W μ) : Fin d_W → ℂ) =
      (shiftMat M_W μ ^ r.val) *ᵥ cyclicSeed M_W α₀ μ := by
  simp [chainBasis]

/-- Explicit `ℂ`-linear functional `x ↦ e_μ(x)` extracting the `0`-th coordinate of
`Π_μ *ᵥ x` in the cyclic Jordan basis of `W_μ`. -/
def markerFunctional {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {α₀ : Fin d_W → ℚ}
    (hcyc : Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤)
    {μ : ℂ} (hμ : μ ∈ specSet M_W) :
    (Fin d_W → ℂ) →ₗ[ℂ] ℂ :=
  ((chainBasis hcyc μ).coord ⟨0, chainLen_pos hcyc hμ⟩).comp
    ((spectralProj M_W μ).mulVecLin.codRestrict (spectralSpace M_W μ)
      (fun x => LinearMap.mem_range_self _ x))

/-- Explicit marker vector `e_μ : Fin d_W → ℂ` representing `markerFunctional` via
dot product `markerVec M_W α₀ μ ⬝ᵥ x`. -/
def markerVec (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (α₀ : Fin d_W → ℚ) (μ : ℂ) :
    Fin d_W → ℂ := by
  classical
  exact if h : Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤ ∧ μ ∈ specSet M_W then
    fun i => markerFunctional h.1 h.2 (Pi.single i (1 : ℂ) : Fin d_W → ℂ)
  else
    0

theorem markerVec_dot_eq {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {α₀ : Fin d_W → ℚ}
    (hcyc : Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤)
    {μ : ℂ} (hμ : μ ∈ specSet M_W) (x : Fin d_W → ℂ) :
    markerVec M_W α₀ μ ⬝ᵥ x = markerFunctional hcyc hμ x := by
  have hx : x = ∑ i : Fin d_W, x i • (Pi.single i 1 : Fin d_W → ℂ) := by
    ext k
    simp [Pi.single_apply]
  calc
    markerVec M_W α₀ μ ⬝ᵥ x
        = ∑ i : Fin d_W, markerFunctional hcyc hμ (Pi.single i 1 : Fin d_W → ℂ) * x i := by
          simp [markerVec, dif_pos (And.intro hcyc hμ), dotProduct]
    _ = ∑ i : Fin d_W, markerFunctional hcyc hμ (x i • (Pi.single i 1 : Fin d_W → ℂ)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]
    _ = markerFunctional hcyc hμ (∑ i : Fin d_W, x i • (Pi.single i 1 : Fin d_W → ℂ)) :=
          (map_sum _ _ _).symm
    _ = markerFunctional hcyc hμ x := by rw [← hx]

theorem markerVec_mulVec {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {α₀ : Fin d_W → ℚ}
    (hcyc : Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤)
    {μ : ℂ} (hμ : μ ∈ specSet M_W) (x : Fin d_W → ℂ) :
    markerVec M_W α₀ μ ⬝ᵥ (complexMat M_W *ᵥ x) = μ * (markerVec M_W α₀ μ ⬝ᵥ x) := by
  rw [markerVec_dot_eq hcyc hμ, markerVec_dot_eq hcyc hμ]
  let B := chainBasis hcyc μ
  let i₀ : Fin (chainLen M_W α₀ μ) := ⟨0, chainLen_pos hcyc hμ⟩
  let y : spectralSpace M_W μ :=
    ⟨spectralProj M_W μ *ᵥ x, LinearMap.mem_range_self _ x⟩
  have hy_repr : y = ∑ r : Fin (chainLen M_W α₀ μ), B.repr y r • B r := (B.sum_repr y).symm
  have hshift_y : (shiftMat M_W μ) *ᵥ (y : Fin d_W → ℂ) =
      ((∑ r : Fin (chainLen M_W α₀ μ),
        if h : r.val + 1 < chainLen M_W α₀ μ then
          B.repr y r • B ⟨r.val + 1, h⟩
        else 0 : spectralSpace M_W μ) : Fin d_W → ℂ) := by
    have hy_coe := congrArg Subtype.val hy_repr
    rw [Submodule.coe_sum] at hy_coe
    conv_lhs => rw [hy_coe]
    rw [← Matrix.mulVecLin_apply, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Matrix.mulVecLin_apply, SetLike.val_smul, Matrix.mulVec_smul]
    change B.repr y r • (shiftMat M_W μ *ᵥ ((B r : spectralSpace M_W μ) : Fin d_W → ℂ)) = _
    rw [chainBasis_apply, Matrix.mulVec_mulVec, ← pow_succ']
    split_ifs with h
    · rw [SetLike.val_smul]
      congr 1
      exact (chainBasis_apply hcyc μ ⟨r.val + 1, h⟩).symm
    · have hge : chainLen M_W α₀ μ ≤ r.val + 1 := Nat.le_of_not_lt h
      rw [chainLen_pow_eq_zero_of_le M_W α₀ μ hge, smul_zero, ZeroMemClass.coe_zero]
  have hNy_mem : shiftMat M_W μ *ᵥ (y : Fin d_W → ℂ) ∈ spectralSpace M_W μ := by
    refine ⟨shiftMat M_W μ *ᵥ x, ?_⟩
    change spectralProj M_W μ *ᵥ (shiftMat M_W μ *ᵥ x) = shiftMat M_W μ *ᵥ (spectralProj M_W μ *ᵥ x)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, spectralProj_comm_shift]
  let Ny : spectralSpace M_W μ := ⟨shiftMat M_W μ *ᵥ (y : Fin d_W → ℂ), hNy_mem⟩
  have hNy_eq : Ny = ∑ r : Fin (chainLen M_W α₀ μ),
      if h : r.val + 1 < chainLen M_W α₀ μ then
        B.repr y r • B ⟨r.val + 1, h⟩
      else 0 := Subtype.ext hshift_y
  have hcoord_Ny : B.coord i₀ Ny = 0 := by
    rw [hNy_eq, map_sum]
    refine Finset.sum_eq_zero fun r _ => ?_
    split_ifs with h
    · rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      have hne : (⟨r.val + 1, h⟩ : Fin (chainLen M_W α₀ μ)) ≠ i₀ := by
        intro heq
        have := congrArg Fin.val heq
        simp only [i₀] at this
        omega
      rw [if_neg hne.symm, smul_zero]
    · simp
  have hMy : (spectralProj M_W μ).mulVecLin.codRestrict (spectralSpace M_W μ)
      (fun z => LinearMap.mem_range_self _ z) (complexMat M_W *ᵥ x) = μ • y + Ny := by
    ext i
    have hcomm : spectralProj M_W μ *ᵥ (complexMat M_W *ᵥ x) =
        complexMat M_W *ᵥ (spectralProj M_W μ *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, spectralProj_comm]
    have hsplit : complexMat M_W = μ • (1 : Matrix (Fin d_W) (Fin d_W) ℂ) + shiftMat M_W μ := by
      rw [shiftMat, add_sub_cancel]
    have hvec : spectralProj M_W μ *ᵥ (complexMat M_W *ᵥ x) =
        μ • (y : Fin d_W → ℂ) + (Ny : Fin d_W → ℂ) := by
      rw [hcomm, hsplit, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact congrFun hvec i
  have hy_cod : (spectralProj M_W μ).mulVecLin.codRestrict (spectralSpace M_W μ)
      (fun z => LinearMap.mem_range_self _ z) x = y := Subtype.ext rfl
  simp only [markerFunctional, LinearMap.comp_apply]
  rw [hMy, hy_cod, map_add, map_smul, hcoord_Ny, add_zero, smul_eq_mul]

theorem markerVec_alpha {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {α₀ : Fin d_W → ℚ}
    (hcyc : Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤)
    {μ : ℂ} (hμ : μ ∈ specSet M_W) :
    markerVec M_W α₀ μ ⬝ᵥ complexVec α₀ = 1 := by
  rw [markerVec_dot_eq hcyc hμ]
  let B := chainBasis hcyc μ
  let i₀ : Fin (chainLen M_W α₀ μ) := ⟨0, chainLen_pos hcyc hμ⟩
  have heq : (spectralProj M_W μ).mulVecLin.codRestrict (spectralSpace M_W μ)
      (fun z => LinearMap.mem_range_self _ z) (complexVec α₀) = B i₀ := by
    ext i
    simp [B, i₀, cyclicSeed]
  simp only [markerFunctional, LinearMap.comp_apply]
  rw [heq, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

theorem markerVec_alpha_pow {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {α₀ : Fin d_W → ℚ}
    (hcyc : Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤)
    {μ : ℂ} (hμ : μ ∈ specSet M_W) (j : ℕ) :
    markerVec M_W α₀ μ ⬝ᵥ ((complexMat M_W ^ j) *ᵥ complexVec α₀) = μ ^ j := by
  induction j with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec, pow_zero]
    exact markerVec_alpha hcyc hμ
  | succ j ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, markerVec_mulVec hcyc hμ, ih, pow_succ']

theorem markerVec_other {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {α₀ : Fin d_W → ℚ}
    (hcyc : Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤)
    {μ ν : ℂ} (hμ : μ ∈ specSet M_W) (hne : ν ≠ μ) (x : Fin d_W → ℂ) :
    markerVec M_W α₀ μ ⬝ᵥ (spectralProj M_W ν *ᵥ x) = 0 := by
  rw [markerVec_dot_eq hcyc hμ]
  have hnil : ((complexMat M_W - ν • 1) ^ d_W) *ᵥ (spectralProj M_W ν *ᵥ x) = 0 := by
    rw [Matrix.mulVec_mulVec, spectralProj_nilpotent, Matrix.zero_mulVec]
  have hzero : spectralProj M_W μ *ᵥ (spectralProj M_W ν *ᵥ x) = 0 := by
    rw [spectralProj_on_genEigen M_W μ ν d_W (spectralProj M_W ν *ᵥ x) hnil, if_neg hne]
  have hsub : (spectralProj M_W μ).mulVecLin.codRestrict (spectralSpace M_W μ)
      (fun z => LinearMap.mem_range_self _ z) (spectralProj M_W ν *ᵥ x) = 0 :=
    Subtype.ext hzero
  simp only [markerFunctional, LinearMap.comp_apply]
  rw [hsub, map_zero]

/-- Triangularity generator theorem: any `b ∈ W_μ` whose `0`-th cyclic Jordan
coefficient `(markerVec M_W α₀ μ) ⬝ᵥ b` is nonzero generates `W_μ` under powers of
`M_ℂ - μ • 1`. -/
theorem span_of_markerVec_ne_zero {M_W : Matrix (Fin d_W) (Fin d_W) ℚ} {α₀ : Fin d_W → ℚ}
    (hcyc : Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤)
    {μ : ℂ} (hμ : μ ∈ specSet M_W) {b : Fin d_W → ℂ}
    (hb_mem : spectralProj M_W μ *ᵥ b = b)
    (hb_ne : markerVec M_W α₀ μ ⬝ᵥ b ≠ 0) :
    Submodule.span ℂ (Set.range fun r : Fin d_W => (shiftMat M_W μ ^ r.val) *ᵥ b) =
      spectralSpace M_W μ := by
  let S_b := Submodule.span ℂ (Set.range fun r : Fin d_W => (shiftMat M_W μ ^ r.val) *ᵥ b)
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro y ⟨r, rfl⟩
    refine ⟨(shiftMat M_W μ ^ r.val) *ᵥ b, ?_⟩
    change spectralProj M_W μ *ᵥ ((shiftMat M_W μ ^ r.val) *ᵥ b) = _
    rw [Matrix.mulVec_mulVec, spectralProj_comm_shift_pow, ← Matrix.mulVec_mulVec, hb_mem]
  · rw [← spectralSpace_eq_span_chain hcyc μ, Submodule.span_le]
    rintro y ⟨r, rfl⟩
    by_cases hr : r.val < chainLen M_W α₀ μ
    · let B := chainBasis hcyc μ
      let i₀ : Fin (chainLen M_W α₀ μ) := ⟨0, chainLen_pos hcyc hμ⟩
      let b_sub : spectralSpace M_W μ := ⟨b, ⟨b, hb_mem⟩⟩
      let c := B.repr b_sub
      have hb_exp : b = ∑ j : Fin (chainLen M_W α₀ μ),
          c j • ((shiftMat M_W μ ^ j.val) *ᵥ cyclicSeed M_W α₀ μ) := by
        have h := congrArg Subtype.val (B.sum_repr b_sub)
        rw [Submodule.coe_sum] at h
        simpa [c, b_sub, B, chainBasis_apply] using h.symm
      have hc₀ : c i₀ ≠ 0 := by
        rw [markerVec_dot_eq hcyc hμ] at hb_ne
        have hcoord : markerFunctional hcyc hμ b = c i₀ := by
          simp only [markerFunctional, LinearMap.comp_apply]
          have heq : (spectralProj M_W μ).mulVecLin.codRestrict (spectralSpace M_W μ)
              (fun z => LinearMap.mem_range_self _ z) b = b_sub :=
            Subtype.ext (by simp [hb_mem, b_sub])
          change B.coord i₀ _ = B.repr b_sub i₀
          rw [heq, Module.Basis.coord_apply]
        rwa [← hcoord]
      have hdown : ∀ m : ℕ, ∀ k : ℕ, k < chainLen M_W α₀ μ →
          chainLen M_W α₀ μ - k ≤ m →
          (shiftMat M_W μ ^ k) *ᵥ cyclicSeed M_W α₀ μ ∈ S_b := by
        intro m
        induction m with
        | zero =>
          intro k hk hle
          omega
        | succ m ih =>
          intro k hk hle
          have hk_d : k < d_W := lt_of_lt_of_le hk (chainLen_le M_W α₀ μ)
          have hkb_mem : (shiftMat M_W μ ^ k) *ᵥ b ∈ S_b :=
            Submodule.subset_span ⟨⟨k, hk_d⟩, rfl⟩
          have hkb_exp : (shiftMat M_W μ ^ k) *ᵥ b =
              c i₀ • ((shiftMat M_W μ ^ k) *ᵥ cyclicSeed M_W α₀ μ) +
              ∑ j ∈ Finset.univ.erase i₀,
                c j • ((shiftMat M_W μ ^ (k + j.val)) *ᵥ cyclicSeed M_W α₀ μ) := by
            conv_lhs => rw [hb_exp]
            rw [← Matrix.mulVecLin_apply, map_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
            congr 1
            · rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add]
              simp [i₀]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [Matrix.mulVecLin_apply, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_add]
          have htail_mem : ∑ j ∈ Finset.univ.erase i₀,
              c j • ((shiftMat M_W μ ^ (k + j.val)) *ᵥ cyclicSeed M_W α₀ μ) ∈ S_b := by
            refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ ?_
            have hj_pos : 0 < j.val := by
              have hjne : j ≠ i₀ := (Finset.mem_erase.mp hj).1
              exact Nat.pos_of_ne_zero fun h0 => hjne (Fin.ext h0)
            by_cases hkj : k + j.val < chainLen M_W α₀ μ
            · exact ih (k + j.val) hkj (by omega)
            · rw [chainLen_pow_eq_zero_of_le M_W α₀ μ (Nat.le_of_not_lt hkj)]
              exact Submodule.zero_mem _
          have hscaled : c i₀ • ((shiftMat M_W μ ^ k) *ᵥ cyclicSeed M_W α₀ μ) ∈ S_b := by
            have heq : c i₀ • ((shiftMat M_W μ ^ k) *ᵥ cyclicSeed M_W α₀ μ) =
                (shiftMat M_W μ ^ k) *ᵥ b - ∑ j ∈ Finset.univ.erase i₀,
                  c j • ((shiftMat M_W μ ^ (k + j.val)) *ᵥ cyclicSeed M_W α₀ μ) :=
              eq_sub_of_add_eq hkb_exp.symm
            rw [heq]
            exact Submodule.sub_mem _ hkb_mem htail_mem
          have hres := S_b.smul_mem (c i₀)⁻¹ hscaled
          rwa [smul_smul, inv_mul_cancel₀ hc₀, one_smul] at hres
      exact hdown (chainLen M_W α₀ μ) r.val hr (Nat.sub_le _ _)
    · dsimp only
      rw [chainLen_pow_eq_zero_of_le M_W α₀ μ (Nat.le_of_not_lt hr)]
      exact Submodule.zero_mem _

end CyclicJordanChain

end

end SLC.Routes.SpectralChain
