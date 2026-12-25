import SLC.Routes.RationalRecurrence
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Appendix A.3: Field Descent, Galois Transport, and Removal of Slower Conjugates

This module formalizes Appendix A.3 of `field-certificates.tex`:

1. **Field descent for linear systems (`exists_sol_subfield_of_ext`)**:
   If a linear system `A *ᵥ x = b` over a field `K` admits a solution over an extension
   field `L`, then it already admits a solution over `K`, proved via `Aᵀ *ᵥ w = 0` duality.
2. **Galois conjugate transport of mode equations (`transport_mode_lift`)**:
   For an algebraic real rate `ρ` and a complex conjugate `lam` (`aeval lam (minpoly ℚ ρ) = 0`),
   any degree-bounded polynomial profile `q_ℂ` solving `P_mat`, vanishing on `zeroMask`, and
   realizing `aeval lam (target_poly i)` under `E_stack` at `0` descends to
   `AdjoinRoot (minpoly ℚ ρ)` and transports to a real polynomial profile `q_ℝ` solving the
   same conditions at `ρ`.
3. **Full slower-conjugate removal (`remove_slower_conjugates`)**:
   Given a regular real solution `(D_star, t, p, r_lead, d_lead)` together with the spectral
   projector family `E_proj` and `keepW` lifts at complex conjugates, subtracts transported lifts
   at offending rates (`ρ < ‖lam‖`) to annihilate their `E_stack` state while preserving all
   leading pairs `(r_lead ν, d_lead ν)` and positive leading coefficients, and shifts to a
   strictly positive tail `N_shift` where every rate satisfies `(a)` or `(b)`.
-/

namespace SLC.Routes.GaloisTransport

open Finset Matrix Polynomial
open SLC.Covers SLC.Routes.RationalRecurrence

noncomputable section

section FieldDescent

/-- If a linear system `A *ᵥ x = b` over a field `K` has a solution in a field extension `L`,
then it already has a solution in `K`. -/
theorem exists_sol_subfield_of_ext {K L : Type*} [Field K] [Field L] [Algebra K L]
    {m n : ℕ} (A : Matrix (Fin m) (Fin n) K) (b : Fin m → K)
    (hx : ∃ x_L : Fin n → L,
      (A.map (algebraMap K L)) *ᵥ x_L = fun i => algebraMap K L (b i)) :
    ∃ x_K : Fin n → K, A *ᵥ x_K = b := by
  classical
  by_contra hno
  have hb_not_mem : b ∉ LinearMap.range A.mulVecLin := by
    rintro ⟨x, rfl⟩
    exact hno ⟨x, rfl⟩
  let S : Submodule K (Fin m → K) := LinearMap.range A.mulVecLin
  let Q := (Fin m → K) ⧸ S
  let q : Q := S.mkQ b
  have hq : q ≠ 0 := by
    intro h0
    apply hb_not_mem
    exact (Submodule.Quotient.mk_eq_zero S).mp h0
  let L1 : Submodule K Q := Submodule.span K {q}
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl L1
  let f_span : K →ₗ[K] L1 :=
    (LinearMap.toSpanSingleton K Q q).codRestrict L1
      (fun c => Submodule.mem_span_singleton.mpr ⟨c, rfl⟩)
  have hf_inj : Function.Injective f_span := by
    intro c₁ c₂ h
    have hval : c₁ • q = c₂ • q := congrArg Subtype.val h
    have hsub : (c₁ - c₂) • q = 0 := by rw [sub_smul, hval, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | hq0
    · exact sub_eq_zero.mp h0
    · exact absurd hq0 hq
  have hf_surj : Function.Surjective f_span := by
    rintro ⟨y, hy⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
    exact ⟨c, Subtype.ext hc⟩
  let e_span : K ≃ₗ[K] L1 := LinearEquiv.ofBijective f_span ⟨hf_inj, hf_surj⟩
  let e_prod : (↥L1 × ↥C) ≃ₗ[K] Q := Submodule.prodEquivOfIsCompl L1 C hC
  let φ : (Fin m → K) →ₗ[K] K :=
    e_span.symm.toLinearMap.comp
      ((LinearMap.fst K L1 C).comp (e_prod.symm.toLinearMap.comp S.mkQ))
  have hφ_range : ∀ x : Fin n → K, φ (A *ᵥ x) = 0 := by
    intro x
    have hmk : S.mkQ (A *ᵥ x) = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨x, rfl⟩
    change e_span.symm (e_prod.symm (S.mkQ (A *ᵥ x))).1 = 0
    rw [hmk, map_zero, Prod.fst_zero, map_zero]
  have hφ_b : φ b = 1 := by
    have hq_prod : e_prod (e_span 1, 0) = S.mkQ b := by
      change (e_span 1 : Q) + (0 : Q) = q
      rw [add_zero]
      change ((1 : K) • q) = q
      rw [one_smul]
    have hsymm : e_prod.symm (S.mkQ b) = (e_span 1, 0) :=
      e_prod.symm_apply_eq.mpr hq_prod.symm
    change e_span.symm (e_prod.symm (S.mkQ b)).1 = 1
    rw [hsymm]
    dsimp only
    exact e_span.symm_apply_apply 1
  let w : Fin m → K := fun i => φ (Pi.single i (1 : K))
  have hφ_eq_dot : ∀ v : Fin m → K, φ v = w ⬝ᵥ v := by
    intro v
    have hv : v = ∑ i : Fin m, v i • (Pi.single i (1 : K) : Fin m → K) := by
      ext j
      simp [Pi.single_apply]
    calc
      φ v = φ (∑ i : Fin m, v i • (Pi.single i (1 : K) : Fin m → K)) := by rw [← hv]
      _ = ∑ i : Fin m, v i * φ (Pi.single i (1 : K)) := by
        simp only [map_sum, map_smul, smul_eq_mul]
      _ = w ⬝ᵥ v := by
        unfold dotProduct
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm]
  have hwb : w ⬝ᵥ b = 1 := by
    rw [← hφ_eq_dot, hφ_b]
  have hAw : Aᵀ *ᵥ w = 0 := by
    ext j
    change (Aᵀ *ᵥ w) j = 0
    have hj : φ (A *ᵥ Pi.single j (1 : K)) = 0 := hφ_range (Pi.single j 1)
    rw [hφ_eq_dot] at hj
    rw [← hj]
    unfold mulVec dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    have hAi : (A *ᵥ (Pi.single j (1 : K) : Fin n → K)) i = A i j := by
      simp [mulVec, dotProduct, Pi.single_apply]
    change Aᵀ j i * w i = w i * (A *ᵥ (Pi.single j (1 : K) : Fin n → K)) i
    rw [hAi, Matrix.transpose_apply, mul_comm]
  obtain ⟨x_L, hx_L⟩ := hx
  let w_L : Fin m → L := fun i => algebraMap K L (w i)
  have h_lhs : w_L ⬝ᵥ (fun i => algebraMap K L (b i)) = 1 := by
    have hmap : w_L ⬝ᵥ (fun i => algebraMap K L (b i)) = algebraMap K L (w ⬝ᵥ b) := by
      unfold dotProduct
      simp [w_L, map_sum, map_mul]
    rw [hmap, hwb, map_one]
  have h_rhs : w_L ⬝ᵥ ((A.map (algebraMap K L)) *ᵥ x_L) = 0 := by
    rw [Matrix.dotProduct_mulVec]
    have hATw : (A.map (algebraMap K L))ᵀ *ᵥ w_L = 0 := by
      ext j
      change ((A.map (algebraMap K L))ᵀ *ᵥ w_L) j = 0
      have hj : (Aᵀ *ᵥ w) j = 0 := congrFun hAw j
      have hmap : ((A.map (algebraMap K L))ᵀ *ᵥ w_L) j = algebraMap K L ((Aᵀ *ᵥ w) j) := by
        simp [mulVec, dotProduct, w_L, map_sum, map_mul]
      rw [hmap, hj, map_zero]
    have hvec : Matrix.vecMul w_L (A.map (algebraMap K L)) =
        (A.map (algebraMap K L))ᵀ *ᵥ w_L := by
      ext j
      unfold Matrix.vecMul Matrix.mulVec dotProduct
      dsimp only
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.transpose_apply, mul_comm]
    rw [hvec, hATw]
    simp [dotProduct]
  rw [hx_L] at h_rhs
  exact zero_ne_one (h_rhs.symm.trans h_lhs)

/-- `Fintype`-indexed version of `exists_sol_subfield_of_ext`. -/
theorem exists_sol_subfield_of_ext_fintype {K L : Type*} [Field K] [Field L] [Algebra K L]
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ K) (b : ι → K)
    (hx : ∃ x_L : κ → L,
      (A.map (algebraMap K L)) *ᵥ x_L = fun i => algebraMap K L (b i)) :
    ∃ x_K : κ → K, A *ᵥ x_K = b := by
  let eι := Fintype.equivFin ι
  let eκ := Fintype.equivFin κ
  let A' : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card κ)) K :=
    A.submatrix eι.symm eκ.symm
  let b' : Fin (Fintype.card ι) → K := fun i => b (eι.symm i)
  have hx' : ∃ x_L' : Fin (Fintype.card κ) → L,
      (A'.map (algebraMap K L)) *ᵥ x_L' = fun i => algebraMap K L (b' i) := by
    obtain ⟨x_L, hx_L⟩ := hx
    refine ⟨fun j => x_L (eκ.symm j), ?_⟩
    ext i
    have hi := congrFun hx_L (eι.symm i)
    simp only [A', b', Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply]
    rw [← hi]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact Fintype.sum_equiv eκ.symm _ _ (fun _ => rfl)
  obtain ⟨x_K', hx_K'⟩ := exists_sol_subfield_of_ext A' b' hx'
  refine ⟨fun j => x_K' (eκ j), ?_⟩
  ext i
  have hi := congrFun hx_K' (eι i)
  simp only [A', b', Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Equiv.symm_apply_apply] at hi
  rw [← hi]
  simp only [Matrix.mulVec, dotProduct]
  symm
  exact Fintype.sum_equiv eκ.symm _ (fun j => A i j * x_K' (eκ j))
    (fun j => by simp)

end FieldDescent

section GaloisModeTransport

private def polyOfVec {F : Type*} [Semiring F] (D_star k : ℕ)
    (x : Fin k × Fin (D_star + 1) → F) (ν : Fin k) : F[X] :=
  ∑ c : Fin (D_star + 1), Polynomial.C (x (ν, c)) * Polynomial.X ^ (c : ℕ)

private theorem polyOfVec_natDegree_le {F : Type*} [Semiring F] (D_star k : ℕ)
    (x : Fin k × Fin (D_star + 1) → F) (ν : Fin k) :
    (polyOfVec D_star k x ν).natDegree ≤ D_star := by
  unfold polyOfVec
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun c _ => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_X_pow_le (c : ℕ)).trans ?_
  omega

private theorem polyOfVec_coeff {F : Type*} [Semiring F] {D_star k : ℕ}
    (q : Fin k → F[X]) (hq : ∀ ν, (q ν).natDegree ≤ D_star) (ν : Fin k) :
    polyOfVec D_star k (fun p => (q p.1).coeff (p.2 : ℕ)) ν = q ν := by
  unfold polyOfVec
  ext d
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ c : Fin (D_star + 1),
      (Polynomial.C ((q ν).coeff (c : ℕ)) * Polynomial.X ^ (c : ℕ)).coeff d =
        if d = (c : ℕ) then (q ν).coeff (c : ℕ) else 0 := by
    intro c
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp_rw [hterm]
  by_cases hd : d < D_star + 1
  · let c₀ : Fin (D_star + 1) := ⟨d, hd⟩
    refine (Finset.sum_eq_single c₀ ?_ ?_).trans (by simp [c₀])
    · intro c _ hc
      have hne : d ≠ (c : ℕ) := fun heq => hc (Fin.ext heq.symm)
      simp [hne]
    · intro hc₀
      exact absurd (Finset.mem_univ c₀) hc₀
  · have hgt : (q ν).natDegree < d := lt_of_le_of_lt (hq ν) (by omega)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hne : d ≠ (c : ℕ) := by omega
    simp [hne]

private def modePolyRow {F : Type*} [Field F] [Algebra ℚ F] {r k : ℕ}
    (M : Matrix (Fin r) (Fin k) ℚ[X]) (ξ : F) (q : Fin k → F[X]) (i : Fin r) : F[X] :=
  ∑ ν : Fin k, ∑ l ∈ (M i ν).support,
    Polynomial.C (algebraMap ℚ F ((M i ν).coeff l) * ξ ^ l) *
      (q ν).comp (Polynomial.X + Polynomial.C (l : F))

private theorem modePolyRow_natDegree_le {F : Type*} [Field F] [Algebra ℚ F] {r k D_star : ℕ}
    (M : Matrix (Fin r) (Fin k) ℚ[X]) (ξ : F) (q : Fin k → F[X])
    (hq : ∀ ν, (q ν).natDegree ≤ D_star) (i : Fin r) :
    (modePolyRow M ξ q i).natDegree ≤ D_star := by
  unfold modePolyRow
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun ν _ => ?_)
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun l _ => ?_)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  rw [Polynomial.natDegree_comp]
  have h1 : (Polynomial.X + Polynomial.C (l : F)).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    simp [Polynomial.natDegree_X]
  exact (Nat.mul_le_mul_left _ h1).trans (by simpa using hq ν)

private theorem evalPolyMat_eq_modePolyRow {F : Type} [Field F] [Algebra ℚ F] {r k : ℕ}
    (M : Matrix (Fin r) (Fin k) ℚ[X]) (ξ : F) (q : Fin k → F[X]) (n : ℕ) (i : Fin r) :
    evalPolyMat M (fun t ν => ξ ^ t * (q ν).eval (t : F)) n i =
      ξ ^ n * (modePolyRow M ξ q i).eval (n : F) := by
  unfold evalPolyMat evalScalarPoly Polynomial.sum modePolyRow
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pow_add, Nat.cast_add]
  ring

private theorem modePolyRow_polyOfVec_coeff {F : Type*} [Field F] [Algebra ℚ F] {r k D_star : ℕ}
    (M : Matrix (Fin r) (Fin k) ℚ[X]) (ξ : F) (x : Fin k × Fin (D_star + 1) → F)
    (i : Fin r) (d : ℕ) :
    (modePolyRow M ξ (polyOfVec D_star k x) i).coeff d =
      ∑ p : Fin k × Fin (D_star + 1),
        (∑ l ∈ (M i p.1).support,
          algebraMap ℚ F ((M i p.1).coeff l) * ξ ^ l *
            ((Polynomial.X + Polynomial.C (l : F)) ^ (p.2 : ℕ)).coeff d) * x p := by
  unfold modePolyRow polyOfVec
  simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp,
    Finset.mul_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h1 : ∀ l ∈ (M i ν).support,
      ∑ c : Fin (D_star + 1),
        algebraMap ℚ F ((M i ν).coeff l) * ξ ^ l *
          (x (ν, c) * ((Polynomial.X + Polynomial.C (l : F)) ^ (c : ℕ)).coeff d) =
      ∑ c : Fin (D_star + 1),
        (algebraMap ℚ F ((M i ν).coeff l) * ξ ^ l *
          ((Polynomial.X + Polynomial.C (l : F)) ^ (c : ℕ)).coeff d) * x (ν, c) := by
    intro l _
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_mul]

private theorem modePolyRow_polyOfVec_eval_zero {F : Type*} [Field F] [Algebra ℚ F]
    {r k D_star : ℕ} (M : Matrix (Fin r) (Fin k) ℚ[X]) (ξ : F)
    (x : Fin k × Fin (D_star + 1) → F) (i : Fin r) :
    (modePolyRow M ξ (polyOfVec D_star k x) i).eval 0 =
      ∑ p : Fin k × Fin (D_star + 1),
        (∑ l ∈ (M i p.1).support,
          algebraMap ℚ F ((M i p.1).coeff l) * ξ ^ l * (l : F) ^ (p.2 : ℕ)) * x p := by
  unfold modePolyRow polyOfVec
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow, zero_add]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have h1 : ∀ l ∈ (M i ν).support,
      algebraMap ℚ F ((M i ν).coeff l) * ξ ^ l *
          ∑ c : Fin (D_star + 1), x (ν, c) * (l : F) ^ (c : ℕ) =
        ∑ c : Fin (D_star + 1),
          (algebraMap ℚ F ((M i ν).coeff l) * ξ ^ l * (l : F) ^ (c : ℕ)) * x (ν, c) := by
    intro l _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [Finset.sum_congr rfl h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_mul]

private theorem poly_eq_zero_of_natCast_eval_eq_zero {F : Type*} [Field F] [CharZero F]
    (p : F[X]) (hp : ∀ n : ℕ, p.eval (n : F) = 0) : p = 0 := by
  classical
  by_contra hne
  have hcard : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  let S : Finset F := (Finset.range (p.natDegree + 1)).image (fun n : ℕ => (n : F))
  have hS_sub : S ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hp n
  have hS_card : S.card = p.natDegree + 1 := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hle : S.card ≤ p.roots.toFinset.card := Finset.card_le_card hS_sub
  have hle2 : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
  omega

private theorem map_add_X_C_nat_pow_coeff {K L : Type*} [Field K] [Field L] [Algebra K L]
    (l c d : ℕ) :
    algebraMap K L (((Polynomial.X + Polynomial.C (l : K)) ^ c).coeff d) =
      ((Polynomial.X + Polynomial.C (l : L)) ^ c).coeff d := by
  have hpoly : Polynomial.map (algebraMap K L) ((Polynomial.X + Polynomial.C (l : K)) ^ c) =
      (Polynomial.X + Polynomial.C (l : L)) ^ c := by
    simp [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_X]
  rw [← hpoly, Polynomial.coeff_map]

private theorem poly_eval_eq_zero_iff_coeffs_zero {F : Type} [Field F] [Algebra ℚ F] [CharZero F]
    {m k D_star : ℕ} (P_mat : Matrix (Fin m) (Fin k) ℚ[X]) {ξ : F} (hξ : ξ ≠ 0)
    (q : Fin k → F[X]) (hq : ∀ ν, (q ν).natDegree ≤ D_star) :
    evalPolyMat P_mat (fun n ν => ξ ^ n * (q ν).eval (n : F)) = 0 ↔
      ∀ (i : Fin m) (c : Fin (D_star + 1)), (modePolyRow P_mat ξ q i).coeff (c : ℕ) = 0 := by
  constructor
  · intro hsol i c
    have hnat : ∀ n : ℕ, (modePolyRow P_mat ξ q i).eval (n : F) = 0 := by
      intro n
      have h0 := congrFun (congrFun hsol n) i
      rw [evalPolyMat_eq_modePolyRow] at h0
      exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n hξ)
    have hp0 := poly_eq_zero_of_natCast_eval_eq_zero (modePolyRow P_mat ξ q i) hnat
    rw [hp0, Polynomial.coeff_zero]
  · intro hcoeff
    funext n i
    rw [evalPolyMat_eq_modePolyRow]
    have hp0 : modePolyRow P_mat ξ q i = 0 := by
      ext d
      rw [Polynomial.coeff_zero]
      by_cases hd : d < D_star + 1
      · exact hcoeff i ⟨d, hd⟩
      · have hdeg := modePolyRow_natDegree_le P_mat ξ q hq i
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega))
    rw [hp0, Polynomial.eval_zero, mul_zero]
    rfl

/-- **Galois Conjugate Transport of Mode Equations**:
If `ρ : ℝ` is algebraic over `ℚ` and `lam : ℂ` is a root of `minpoly ℚ ρ`, then any
degree-bounded complex mode solution `q_ℂ` solving `P_mat`, vanishing on `zeroMask`, and
producing `aeval lam (target_poly i)` under `E_stack` at `0` yields a real mode solution `q_ℝ`
with the same degree bound, the same `zeroMask`, solving `P_mat`, and producing
`aeval ρ (target_poly i)` under `E_stack` at `0`. -/
theorem transport_mode_lift {m k h D_star : ℕ}
    (P_mat : Matrix (Fin m) (Fin k) ℚ[X])
    (E_stack : Matrix (Fin h) (Fin k) ℚ[X])
    (zeroMask : Fin k → Bool)
    {ρ : ℝ} (hρ_alg : IsAlgebraic ℚ ρ)
    {lam : ℂ} (hlam : Polynomial.aeval lam (minpoly ℚ ρ) = 0)
    (target_poly : Fin h → ℚ[X])
    (hq_ℂ : ∃ q_ℂ : Fin k → ℂ[X],
      (∀ ν, (q_ℂ ν).natDegree ≤ D_star) ∧
      (∀ ν, zeroMask ν = true → q_ℂ ν = 0) ∧
      evalPolyMat P_mat (fun n ν => lam ^ n * (q_ℂ ν).eval (n : ℂ)) = 0 ∧
      evalPolyMat E_stack (fun n ν => lam ^ n * (q_ℂ ν).eval (n : ℂ)) 0 =
        fun i => Polynomial.aeval lam (target_poly i)) :
    ∃ q_ℝ : Fin k → ℝ[X],
      (∀ ν, (q_ℝ ν).natDegree ≤ D_star) ∧
      (∀ ν, zeroMask ν = true → q_ℝ ν = 0) ∧
      evalPolyMat P_mat (fun n ν => ρ ^ n * (q_ℝ ν).eval (n : ℝ)) = 0 ∧
      evalPolyMat E_stack (fun n ν => ρ ^ n * (q_ℝ ν).eval (n : ℝ)) 0 =
        fun i => Polynomial.aeval ρ (target_poly i) := by
  classical
  obtain ⟨q_ℂ, hq_deg, hq_zero, hq_P, hq_E⟩ := hq_ℂ
  by_cases hρ0 : ρ = 0
  · subst hρ0
    have hmin_X : minpoly ℚ (0 : ℝ) = Polynomial.X := by
      refine (minpoly.unique ℚ (0 : ℝ) Polynomial.monic_X (by simp) ?_).symm
      intro q hq_monic hq0
      have hc0 : algebraMap ℚ ℝ (q.coeff 0) = 0 := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using hq0
      have hdvd : Polynomial.X ∣ q :=
        Polynomial.X_dvd_iff.mpr ((map_eq_zero (algebraMap ℚ ℝ)).mp hc0)
      exact Polynomial.degree_le_of_dvd hdvd hq_monic.ne_zero
    have hlam0 : lam = 0 := by simpa [hmin_X] using hlam
    subst hlam0
    let ι := Fin m ⊕ Fin h ⊕ (Fin k × Fin (D_star + 1))
    let κ := Fin k × Fin (D_star + 1)
    let A : Matrix ι κ ℚ := fun row p => match row with
      | .inl i =>
        ∑ l ∈ (P_mat i p.1).support,
          (P_mat i p.1).coeff l * ((0 : ℚ) ^ l) * ((l : ℚ) ^ (p.2 : ℕ))
      | .inr (.inl i) =>
        ∑ l ∈ (E_stack i p.1).support,
          (E_stack i p.1).coeff l * ((0 : ℚ) ^ l) * ((l : ℚ) ^ (p.2 : ℕ))
      | .inr (.inr p') => if zeroMask p'.1 = true ∧ p' = p then 1 else 0
    let b : ι → ℚ := fun row => match row with
      | .inl _ => 0
      | .inr (.inl i) => Polynomial.aeval (0 : ℚ) (target_poly i)
      | .inr (.inr _) => 0
    let x_ℂ : κ → ℂ := fun p => (q_ℂ p.1).coeff (p.2 : ℕ)
    have hx_ℂ : (A.map (algebraMap ℚ ℂ)) *ᵥ x_ℂ = fun i => algebraMap ℚ ℂ (b i) := by
      have hq_rec : ∀ ν, polyOfVec D_star k x_ℂ ν = q_ℂ ν := fun ν => polyOfVec_coeff q_ℂ hq_deg ν
      ext row
      rcases row with i | i | p'
      · have h0 := congrFun (congrFun hq_P 0) i
        rw [evalPolyMat_eq_modePolyRow, pow_zero, one_mul, Nat.cast_zero] at h0
        have hsum := modePolyRow_polyOfVec_eval_zero P_mat (0 : ℂ) x_ℂ i
        have hrec_fun : polyOfVec D_star k x_ℂ = q_ℂ := funext hq_rec
        rw [hrec_fun, h0] at hsum
        simp only [A, b, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, map_pow,
          map_zero, map_natCast]
        convert hsum.symm using 2
      · have h0 := congrFun hq_E i
        rw [evalPolyMat_eq_modePolyRow, pow_zero, one_mul, Nat.cast_zero] at h0
        have hsum := modePolyRow_polyOfVec_eval_zero E_stack (0 : ℂ) x_ℂ i
        have hrec_fun : polyOfVec D_star k x_ℂ = q_ℂ := funext hq_rec
        rw [hrec_fun, h0] at hsum
        simp only [A, b, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, map_pow,
          map_zero, map_natCast]
        rw [← hsum]
        have htarget : algebraMap ℚ ℂ (Polynomial.aeval (0 : ℚ) (target_poly i)) =
            Polynomial.aeval (0 : ℂ) (target_poly i) := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.aeval_def,
            Polynomial.eval₂_at_zero, Algebra.algebraMap_self, RingHom.id_apply]
        exact htarget.symm
      · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.map_apply]
        by_cases hmask : zeroMask p'.1 = true
        · have hq0 : q_ℂ p'.1 = 0 := hq_zero p'.1 hmask
          have hx0 : x_ℂ p' = 0 := by simp [x_ℂ, hq0]
          rw [map_zero]
          refine Finset.sum_eq_zero fun p _ => ?_
          by_cases heq : p' = p
          · subst heq; simp [hmask, hx0]
          · simp [hmask, heq]
        · simp [hmask]
    obtain ⟨x_ℚ, hx_ℚ⟩ := exists_sol_subfield_of_ext_fintype A b ⟨x_ℂ, hx_ℂ⟩
    let q_ℝ : Fin k → ℝ[X] := polyOfVec D_star k (fun p => algebraMap ℚ ℝ (x_ℚ p))
    refine ⟨q_ℝ, fun ν => polyOfVec_natDegree_le D_star k _ ν, ?_, ?_, ?_⟩
    · intro ν hmask
      unfold q_ℝ polyOfVec
      refine Finset.sum_eq_zero fun c _ => ?_
      have hrow := congrFun hx_ℚ (.inr (.inr (ν, c)))
      simp only [A, b, Matrix.mulVec, dotProduct, hmask, true_and] at hrow
      have hsingle : (∑ p : κ, (if (ν, c) = p then (1 : ℚ) else 0) * x_ℚ p) = x_ℚ (ν, c) := by
        refine (Finset.sum_eq_single (ν, c) ?_ ?_).trans (by simp)
        · intro p _ hp; simp [hp.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hx0 : x_ℚ (ν, c) = 0 := hsingle.symm.trans hrow
      simp [hx0]
    · funext n i
      rw [evalPolyMat_eq_modePolyRow]
      cases n with
      | zero =>
        rw [pow_zero, one_mul, Nat.cast_zero]
        have hrow := congrFun hx_ℚ (.inl i)
        have hmap := congrArg (algebraMap ℚ ℝ) hrow
        rw [map_zero] at hmap
        change (modePolyRow P_mat (0 : ℝ) q_ℝ i).eval 0 = 0
        unfold q_ℝ
        rw [modePolyRow_polyOfVec_eval_zero]
        simp only [A, Matrix.mulVec, dotProduct, map_sum, map_mul, map_pow, map_zero,
          map_natCast] at hmap
        exact hmap
      | succ n =>
        rw [zero_pow (Nat.succ_ne_zero n), zero_mul]
        rfl
    · ext i
      rw [evalPolyMat_eq_modePolyRow, pow_zero, one_mul, Nat.cast_zero]
      have hrow := congrFun hx_ℚ (.inr (.inl i))
      have hmap := congrArg (algebraMap ℚ ℝ) hrow
      change (modePolyRow E_stack (0 : ℝ) q_ℝ i).eval 0 = Polynomial.aeval (0 : ℝ) (target_poly i)
      unfold q_ℝ
      rw [modePolyRow_polyOfVec_eval_zero]
      simp only [A, b, Matrix.mulVec, dotProduct, map_sum, map_mul, map_pow, map_zero,
        map_natCast] at hmap
      have htarget : algebraMap ℚ ℝ (Polynomial.aeval (0 : ℚ) (target_poly i)) =
          Polynomial.aeval (0 : ℝ) (target_poly i) := by
        rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, Polynomial.aeval_def,
          Polynomial.eval₂_at_zero, Algebra.algebraMap_self, RingHom.id_apply]
      rw [← htarget]
      exact hmap
  · have hρ_int : IsIntegral ℚ ρ := hρ_alg.isIntegral
    haveI : Fact (Irreducible (minpoly ℚ ρ)) := ⟨minpoly.irreducible hρ_int⟩
    let K_p := AdjoinRoot (minpoly ℚ ρ)
    let ξ_p : K_p := AdjoinRoot.root (minpoly ℚ ρ)
    have hlam_eval₂ : Polynomial.eval₂ (Algebra.ofId ℚ ℂ) lam (minpoly ℚ ρ) = 0 := by
      simpa [Polynomial.aeval_def] using hlam
    have hρ_eval₂ : Polynomial.eval₂ (Algebra.ofId ℚ ℝ) ρ (minpoly ℚ ρ) = 0 := by
      simpa [Polynomial.aeval_def] using minpoly.aeval ℚ ρ
    let φ_ℂ : K_p →ₐ[ℚ] ℂ :=
      AdjoinRoot.liftAlgHom (minpoly ℚ ρ) (Algebra.ofId ℚ ℂ) lam hlam_eval₂
    let φ_ℝ : K_p →ₐ[ℚ] ℝ :=
      AdjoinRoot.liftAlgHom (minpoly ℚ ρ) (Algebra.ofId ℚ ℝ) ρ hρ_eval₂
    have hφ_ℂ_root : φ_ℂ ξ_p = lam :=
      AdjoinRoot.liftAlgHom_root (minpoly ℚ ρ) (Algebra.ofId ℚ ℂ) lam hlam_eval₂
    have hφ_ℝ_root : φ_ℝ ξ_p = ρ :=
      AdjoinRoot.liftAlgHom_root (minpoly ℚ ρ) (Algebra.ofId ℚ ℝ) ρ hρ_eval₂
    have hξ_p_ne : ξ_p ≠ 0 := by
      intro h0
      apply hρ0
      rw [← hφ_ℝ_root, h0, map_zero]
    have hlam_ne : lam ≠ 0 := by
      rw [← hφ_ℂ_root]
      exact (map_ne_zero φ_ℂ.toRingHom).mpr hξ_p_ne
    letI : Algebra K_p ℂ := RingHom.toAlgebra φ_ℂ.toRingHom
    haveI : IsScalarTower ℚ K_p ℂ := IsScalarTower.of_algebraMap_eq fun q => by
      change algebraMap ℚ ℂ q = φ_ℂ (algebraMap ℚ K_p q)
      rw [AlgHom.commutes]
    let ι := (Fin m × Fin (D_star + 1)) ⊕ Fin h ⊕ (Fin k × Fin (D_star + 1))
    let κ := Fin k × Fin (D_star + 1)
    let A : Matrix ι κ K_p := fun row p => match row with
      | .inl (i, d) =>
        ∑ l ∈ (P_mat i p.1).support,
          algebraMap ℚ K_p ((P_mat i p.1).coeff l) * ξ_p ^ l *
            ((Polynomial.X + Polynomial.C (l : K_p)) ^ (p.2 : ℕ)).coeff (d : ℕ)
      | .inr (.inl i) =>
        ∑ l ∈ (E_stack i p.1).support,
          algebraMap ℚ K_p ((E_stack i p.1).coeff l) * ξ_p ^ l * (l : K_p) ^ (p.2 : ℕ)
      | .inr (.inr p') => if zeroMask p'.1 = true ∧ p' = p then 1 else 0
    let b : ι → K_p := fun row => match row with
      | .inl _ => 0
      | .inr (.inl i) => Polynomial.aeval ξ_p (target_poly i)
      | .inr (.inr _) => 0
    let x_ℂ : κ → ℂ := fun p => (q_ℂ p.1).coeff (p.2 : ℕ)
    have hcoeff_P := (poly_eval_eq_zero_iff_coeffs_zero P_mat hlam_ne q_ℂ hq_deg).mp hq_P
    have hx_ℂ : (A.map (algebraMap K_p ℂ)) *ᵥ x_ℂ = fun i => algebraMap K_p ℂ (b i) := by
      have hq_rec : ∀ ν, polyOfVec D_star k x_ℂ ν = q_ℂ ν := fun ν => polyOfVec_coeff q_ℂ hq_deg ν
      have hrec_fun : polyOfVec D_star k x_ℂ = q_ℂ := funext hq_rec
      ext row
      rcases row with ⟨i, d⟩ | i | p'
      · have hd := hcoeff_P i d
        have hsum := modePolyRow_polyOfVec_coeff P_mat lam x_ℂ i (d : ℕ)
        rw [hrec_fun, hd] at hsum
        simp only [A, b, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, map_pow,
          map_zero]
        have hterm : ∀ p : κ,
            (∑ l ∈ (P_mat i p.1).support,
              (algebraMap K_p ℂ) (algebraMap ℚ K_p ((P_mat i p.1).coeff l)) *
                ((algebraMap K_p ℂ) ξ_p) ^ l *
                (algebraMap K_p ℂ) (((Polynomial.X + Polynomial.C (l : K_p)) ^ (p.2 : ℕ)).coeff
                  (d : ℕ))) * x_ℂ p =
            (∑ l ∈ (P_mat i p.1).support,
              algebraMap ℚ ℂ ((P_mat i p.1).coeff l) * lam ^ l *
                ((Polynomial.X + Polynomial.C (l : ℂ)) ^ (p.2 : ℕ)).coeff (d : ℕ)) * x_ℂ p := by
          intro p
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← IsScalarTower.algebraMap_apply ℚ K_p ℂ, show (algebraMap K_p ℂ) ξ_p = lam from hφ_ℂ_root,
            map_add_X_C_nat_pow_coeff]
        simp_rw [hterm]
        exact hsum.symm
      · have h0 := congrFun hq_E i
        rw [evalPolyMat_eq_modePolyRow, pow_zero, one_mul, Nat.cast_zero] at h0
        have hsum := modePolyRow_polyOfVec_eval_zero E_stack lam x_ℂ i
        rw [hrec_fun, h0] at hsum
        simp only [A, b, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, map_pow,
          map_natCast]
        have hterm : ∀ p : κ,
            (∑ l ∈ (E_stack i p.1).support,
              (algebraMap K_p ℂ) (algebraMap ℚ K_p ((E_stack i p.1).coeff l)) *
                ((algebraMap K_p ℂ) ξ_p) ^ l * (l : ℂ) ^ (p.2 : ℕ)) * x_ℂ p =
            (∑ l ∈ (E_stack i p.1).support,
              algebraMap ℚ ℂ ((E_stack i p.1).coeff l) * lam ^ l * (l : ℂ) ^ (p.2 : ℕ)) *
              x_ℂ p := by
          intro p
          congr 1
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← IsScalarTower.algebraMap_apply ℚ K_p ℂ, show (algebraMap K_p ℂ) ξ_p = lam from hφ_ℂ_root]
        simp_rw [hterm]
        rw [← hsum]
        change Polynomial.aeval lam (target_poly i) = φ_ℂ (Polynomial.aeval ξ_p (target_poly i))
        rw [← Polynomial.aeval_algHom_apply, hφ_ℂ_root]
      · simp only [A, b, Matrix.mulVec, dotProduct, Matrix.map_apply]
        by_cases hmask : zeroMask p'.1 = true
        · have hq0 : q_ℂ p'.1 = 0 := hq_zero p'.1 hmask
          have hx0 : x_ℂ p' = 0 := by simp [x_ℂ, hq0]
          rw [map_zero]
          refine Finset.sum_eq_zero fun p _ => ?_
          by_cases heq : p' = p
          · subst heq; simp [hmask, hx0]
          · simp [hmask, heq]
        · simp [hmask]
    obtain ⟨x_K, hx_K⟩ := exists_sol_subfield_of_ext_fintype A b ⟨x_ℂ, hx_ℂ⟩
    letI : Algebra K_p ℝ := RingHom.toAlgebra φ_ℝ.toRingHom
    haveI : IsScalarTower ℚ K_p ℝ := IsScalarTower.of_algebraMap_eq fun q => by
      change algebraMap ℚ ℝ q = φ_ℝ (algebraMap ℚ K_p q)
      rw [AlgHom.commutes]
    let x_ℝ : κ → ℝ := fun p => φ_ℝ (x_K p)
    let q_ℝ : Fin k → ℝ[X] := polyOfVec D_star k x_ℝ
    have hq_ℝ_deg : ∀ ν, (q_ℝ ν).natDegree ≤ D_star := fun ν => polyOfVec_natDegree_le D_star k x_ℝ ν
    refine ⟨q_ℝ, hq_ℝ_deg, ?_, ?_, ?_⟩
    · intro ν hmask
      unfold q_ℝ polyOfVec
      refine Finset.sum_eq_zero fun c _ => ?_
      have hrow := congrFun hx_K (.inr (.inr (ν, c)))
      simp only [A, b, Matrix.mulVec, dotProduct, hmask, true_and] at hrow
      have hsingle : (∑ p : κ, (if (ν, c) = p then (1 : K_p) else 0) * x_K p) = x_K (ν, c) := by
        refine (Finset.sum_eq_single (ν, c) ?_ ?_).trans (by simp)
        · intro p _ hp; simp [hp.symm]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      have hx0 : x_K (ν, c) = 0 := hsingle.symm.trans hrow
      simp [x_ℝ, hx0]
    · rw [poly_eval_eq_zero_iff_coeffs_zero P_mat hρ0 q_ℝ hq_ℝ_deg]
      intro i d
      have hrow := congrFun hx_K (.inl (i, d))
      have hmap := congrArg φ_ℝ hrow
      rw [map_zero] at hmap
      rw [modePolyRow_polyOfVec_coeff]
      simp only [A, Matrix.mulVec, dotProduct, map_sum, map_mul, map_pow] at hmap
      refine (Eq.trans ?_ hmap)
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      have h1 : algebraMap ℚ ℝ ((P_mat i p.1).coeff l) =
          φ_ℝ (algebraMap ℚ K_p ((P_mat i p.1).coeff l)) := (AlgHom.commutes φ_ℝ _).symm
      have h2pow : ρ ^ l = (φ_ℝ ξ_p) ^ l := congrArg (· ^ l) hφ_ℝ_root.symm
      have h3 : ((Polynomial.X + Polynomial.C (l : ℝ)) ^ (p.2 : ℕ)).coeff (d : ℕ) =
          φ_ℝ (((Polynomial.X + Polynomial.C (l : K_p)) ^ (p.2 : ℕ)).coeff (d : ℕ)) :=
        (map_add_X_C_nat_pow_coeff (K := K_p) (L := ℝ) l (p.2 : ℕ) (d : ℕ)).symm
      rw [h1, h2pow, h3]
    · ext i
      rw [evalPolyMat_eq_modePolyRow, pow_zero, one_mul, Nat.cast_zero, modePolyRow_polyOfVec_eval_zero]
      have hrow := congrFun hx_K (.inr (.inl i))
      have hmap := congrArg φ_ℝ hrow
      simp only [A, b, Matrix.mulVec, dotProduct, map_sum, map_mul, map_pow, map_natCast] at hmap
      have htarget : φ_ℝ (Polynomial.aeval ξ_p (target_poly i)) =
          Polynomial.aeval ρ (target_poly i) := by
        rw [← Polynomial.aeval_algHom_apply, hφ_ℝ_root]
      rw [htarget] at hmap
      refine (Eq.trans ?_ hmap)
      refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      have h1 : algebraMap ℚ ℝ ((E_stack i p.1).coeff l) =
          φ_ℝ (algebraMap ℚ K_p ((E_stack i p.1).coeff l)) := (AlgHom.commutes φ_ℝ _).symm
      have h2pow : ρ ^ l = (φ_ℝ ξ_p) ^ l := congrArg (· ^ l) hφ_ℝ_root.symm
      rw [h1, h2pow]

end GaloisModeTransport

section SlowerConjugateRemoval

private theorem evalPolyMat_shift {K : Type} [CommRing K] [Algebra ℚ K] {r k : ℕ}
    (M : Matrix (Fin r) (Fin k) ℚ[X]) (u : ℕ → Covers.Point K k) (N_shift n : ℕ) :
    evalPolyMat M (fun t => u (t + N_shift)) n = evalPolyMat M u (n + N_shift) := by
  ext i
  unfold evalPolyMat evalScalarPoly Polynomial.sum
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only
  rw [show n + l + N_shift = n + N_shift + l by omega]

private theorem evalPolyMat_fun_smul_poly {F : Type} [Field F] [Algebra ℚ F] {r k : ℕ}
    (M : Matrix (Fin r) (Fin k) ℚ[X]) (a : F) (ξ : F) (q : Fin k → F[X]) :
    evalPolyMat M (fun n ν => ξ ^ n * (Polynomial.C a * q ν).eval (n : F)) =
      a • evalPolyMat M (fun n ν => ξ ^ n * (q ν).eval (n : F)) := by
  ext n i
  unfold evalPolyMat evalScalarPoly Polynomial.sum
  simp only [Pi.smul_apply, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_C]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

private theorem evalPolyMat_fun_sum_mode {F : Type} [Field F] [Algebra ℚ F] {r k : ℕ}
    {ι : Type*} (s : Finset ι) (M : Matrix (Fin r) (Fin k) ℚ[X]) (ξ : F)
    (q : ι → Fin k → F[X]) :
    evalPolyMat M (fun n ν => ξ ^ n * (∑ a ∈ s, q a ν).eval (n : F)) =
      ∑ a ∈ s, evalPolyMat M (fun n ν => ξ ^ n * (q a ν).eval (n : F)) := by
  ext n i
  unfold evalPolyMat evalScalarPoly Polynomial.sum
  simp only [Polynomial.eval_finsetSum, Finset.mul_sum, Finset.sum_apply]
  have hswap : ∀ j : Fin k,
      (∑ l ∈ (M i j).support, ∑ a ∈ s,
        (algebraMap ℚ F) ((M i j).coeff l) * (ξ ^ (n + l) * (q a j).eval ↑(n + l))) =
      ∑ a ∈ s, ∑ l ∈ (M i j).support,
        (algebraMap ℚ F) ((M i j).coeff l) * (ξ ^ (n + l) * (q a j).eval ↑(n + l)) :=
    fun j => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]

private theorem evalPolyMat_fun_sum_finset {K : Type} [CommRing K] [Algebra ℚ K] {r k : ℕ}
    {ι : Type} (s : Finset ι) (M : Matrix (Fin r) (Fin k) ℚ[X])
    (f : ι → ℕ → Covers.Point K k) :
    evalPolyMat M (fun n ν => ∑ a ∈ s, f a n ν) = ∑ a ∈ s, evalPolyMat M (f a) := by
  ext n i
  unfold evalPolyMat
  simp only [Finset.sum_apply]
  have hterm : ∀ j : Fin k,
      evalScalarPoly (M i j) (fun t => ∑ a ∈ s, f a t j) n =
        ∑ a ∈ s, evalScalarPoly (M i j) (fun t => f a t j) n :=
    fun j => evalScalarPoly_fun_sum s (M i j) (fun a t => f a t j) n
  simp_rw [hterm]
  exact Finset.sum_comm

private theorem mul_pow_intertwine {R : Type*} [Ring R] {m n : ℕ}
    (C : Matrix (Fin m) (Fin m) R) (I : Matrix (Fin m) (Fin n) R)
    (M : Matrix (Fin n) (Fin n) R) (h : C * I = I * M) (e : ℕ) :
    C ^ e * I = I * M ^ e := by
  induction e with
  | zero => simp
  | succ e ih =>
    calc
      C ^ (e + 1) * I = C ^ e * (C * I) := by rw [pow_succ, Matrix.mul_assoc]
      _ = C ^ e * (I * M) := by rw [h]
      _ = (C ^ e * I) * M := by rw [← Matrix.mul_assoc]
      _ = (I * M ^ e) * M := by rw [ih]
      _ = I * M ^ (e + 1) := by rw [Matrix.mul_assoc, ← pow_succ]

private theorem shift_pow_intertwine {F : Type*} [CommRing F] {m n : ℕ}
    (C : Matrix (Fin m) (Fin m) F) (I : Matrix (Fin m) (Fin n) F)
    (M : Matrix (Fin n) (Fin n) F) (h : C * I = I * M) (μ : F) (e : ℕ) :
    (C - μ • (1 : Matrix (Fin m) (Fin m) F)) ^ e * I =
      I * (M - μ • (1 : Matrix (Fin n) (Fin n) F)) ^ e := by
  refine mul_pow_intertwine _ I _ ?_ e
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, h]

private theorem mulVec_eq_zero_of_charpoly_aeval_ne_zero {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℚ) {ρ : ℝ}
    (hρ : Polynomial.aeval ρ M.charpoly ≠ 0) (e : ℕ) (w : Fin d → ℝ)
    (hw : ((M.map (algebraMap ℚ ℝ) - ρ • (1 : Matrix (Fin d) (Fin d) ℝ)) ^ e) *ᵥ w = 0) :
    w = 0 := by
  let A : Matrix (Fin d) (Fin d) ℝ := M.map (algebraMap ℚ ℝ) - ρ • 1
  have hchar : (M.map (algebraMap ℚ ℝ)).charpoly = M.charpoly.map (algebraMap ℚ ℝ) :=
    Matrix.charpoly_map M (algebraMap ℚ ℝ)
  have heval : Polynomial.eval ρ (M.map (algebraMap ℚ ℝ)).charpoly ≠ 0 := by
    rw [hchar, ← Polynomial.eval₂_eq_eval_map]
    exact hρ
  rw [Matrix.eval_charpoly] at heval
  have hA_eq : A = -(Matrix.scalar (Fin d) ρ - M.map (algebraMap ℚ ℝ)) := by
    ext i j
    simp only [A, Matrix.neg_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij]
  have hdet : A.det ≠ 0 := by
    rw [hA_eq, Matrix.det_neg]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) heval
  have hunitA : IsUnit A := (Matrix.isUnit_iff_isUnit_det A).mpr (isUnit_iff_ne_zero.mpr hdet)
  have hunitPow : IsUnit (A ^ e) := hunitA.pow e
  obtain ⟨B, hBA⟩ := hunitPow.exists_left_inv
  have hmul := congrArg (fun v => B *ᵥ v) hw
  rw [Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
  exact hmul

private theorem state_iterate {K : Type} [Field K] [Algebra ℚ K] {m k h : ℕ}
    (P_mat : Matrix (Fin m) (Fin k) ℚ[X])
    (E_stack : Matrix (Fin h) (Fin k) ℚ[X])
    (C : Matrix (Fin h) (Fin h) ℚ)
    (h_shift_inv : ∀ (F : Type) [Field F] [Algebra ℚ F] (v : ℕ → Covers.Point F k),
      evalPolyMat P_mat v = 0 →
      ∀ n, evalPolyMat E_stack v (n + 1) = (C.map (algebraMap ℚ F)) *ᵥ evalPolyMat E_stack v n)
    (v : ℕ → Covers.Point K k) (hv : evalPolyMat P_mat v = 0) (n : ℕ) :
    evalPolyMat E_stack v n = (C.map (algebraMap ℚ K)) ^ n *ᵥ evalPolyMat E_stack v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [h_shift_inv K v hv n, ih, Matrix.mulVec_mulVec, ← pow_succ']

private theorem poly_eval_pos_tail {q : ℝ[X]} {d : ℕ}
    (hd : q.natDegree = d) (ha : 0 < q.coeff d) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, (q.coeff d / 2) * (n : ℝ) ^ d ≤ q.eval (n : ℝ) := by
  let a := q.coeff d
  let B : ℝ := ∑ j ∈ Finset.range d, |q.coeff j|
  have ha_pos : 0 < a := ha
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (B / (a / 2))
  let N := max N₀ 1
  refine ⟨N, le_max_right _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hq_split : q.eval (n : ℝ) =
      a * (n : ℝ) ^ d + ∑ j ∈ Finset.range d, q.coeff j * (n : ℝ) ^ j := by
    rw [Polynomial.eval_eq_sum_range' (by omega : q.natDegree < d + 1), Finset.sum_range_succ,
      add_comm]
  have hB_bound : |∑ j ∈ Finset.range d, q.coeff j * (n : ℝ) ^ j| ≤
      (a / 2) * (n : ℝ) ^ d := by
    have h1 : |∑ j ∈ Finset.range d, q.coeff j * (n : ℝ) ^ j| ≤
        ∑ j ∈ Finset.range d, |q.coeff j| * (n : ℝ) ^ j := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_pow, Nat.abs_cast]
    have h2 : (∑ j ∈ Finset.range d, |q.coeff j| * (n : ℝ) ^ j) * (n : ℝ) ≤ B * (n : ℝ) ^ d := by
      rw [Finset.sum_mul]
      calc
        ∑ j ∈ Finset.range d, |q.coeff j| * (n : ℝ) ^ j * (n : ℝ)
            = ∑ j ∈ Finset.range d, |q.coeff j| * ((n : ℝ) ^ j * (n : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ => by ring
        _ ≤ ∑ j ∈ Finset.range d, |q.coeff j| * (n : ℝ) ^ d := by
          refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hj1 : j + 1 ≤ d := Finset.mem_range.mp hj
          rw [← pow_succ]
          exact pow_le_pow_right₀ h1n hj1
        _ = B * (n : ℝ) ^ d := by rw [← Finset.sum_mul]
    have hB_n : B ≤ (a / 2) * (n : ℝ) := by
      have hlt : B / (a / 2) < (n : ℝ) := hN₀.trans_le (Nat.cast_le.mpr hnN₀)
      exact ((div_lt_iff₀ (by linarith)).mp hlt).le.trans_eq (mul_comm _ _)
    have h3 : (∑ j ∈ Finset.range d, |q.coeff j| * (n : ℝ) ^ j) * (n : ℝ) ≤
        ((a / 2) * (n : ℝ) ^ d) * (n : ℝ) := by
      calc
        (∑ j ∈ Finset.range d, |q.coeff j| * (n : ℝ) ^ j) * (n : ℝ) ≤ B * (n : ℝ) ^ d := h2
        _ ≤ ((a / 2) * (n : ℝ)) * (n : ℝ) ^ d :=
          mul_le_mul_of_nonneg_right hB_n (pow_nonneg (Nat.cast_nonneg n) d)
        _ = ((a / 2) * (n : ℝ) ^ d) * (n : ℝ) := by ring
    exact h1.trans (le_of_mul_le_mul_right h3 hn_pos)
  rw [hq_split]
  have hneg := (abs_le.mp hB_bound).1
  linarith

private theorem slower_rate_poly_bound {ρ r : ℝ} (hρ : 0 < ρ) (hρr : ρ < r)
    (q : ℝ[X]) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |ρ ^ n * q.eval (n : ℝ)| ≤ ε * r ^ n := by
  let θ := ρ / r
  have hθ_nn : 0 ≤ θ := div_nonneg hρ.le (hρ.trans hρr).le
  have hθ_lt : θ < 1 := (div_lt_one (hρ.trans hρr)).mpr hρr
  let L := q.natDegree + 1
  have hterm : ∀ j : Fin L, ∃ N_j : ℕ, ∀ n ≥ N_j,
      |q.coeff (j : ℕ)| * ((n : ℝ) ^ (j : ℕ) * θ ^ n) ≤ ε / (L : ℝ) := by
    intro j
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast Nat.succ_pos q.natDegree
    have htend := (tendsto_pow_const_mul_const_pow_of_lt_one (j : ℕ) hθ_nn hθ_lt).const_mul
      |q.coeff (j : ℕ)|
    rw [mul_zero] at htend
    have hball : Set.Iio (ε / (L : ℝ)) ∈ nhds (0 : ℝ) :=
      Iio_mem_nhds (div_pos hε hL_pos)
    obtain ⟨N_j, hN_j⟩ := Filter.eventually_atTop.mp (htend hball)
    refine ⟨N_j, fun n hn => (hN_j n hn).le⟩
  choose N_j hN_j using hterm
  refine ⟨Finset.univ.sup N_j, fun n hn => ?_⟩
  have hq_eq : q.eval (n : ℝ) = ∑ j : Fin L, q.coeff (j : ℕ) * (n : ℝ) ^ (j : ℕ) := by
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_self q.natDegree), ← Fin.sum_univ_eq_sum_range]
  have hr_pos : 0 < r := hρ.trans hρr
  rw [abs_mul, abs_of_nonneg (pow_nonneg hρ.le n), hq_eq]
  have hsum_le : |∑ j : Fin L, q.coeff (j : ℕ) * (n : ℝ) ^ (j : ℕ)| ≤
      ∑ j : Fin L, |q.coeff (j : ℕ)| * (n : ℝ) ^ (j : ℕ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun j _ => ?_
    rw [abs_mul, abs_pow, Nat.abs_cast]
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero q.natDegree)
  calc
    ρ ^ n * |∑ j : Fin L, q.coeff (j : ℕ) * (n : ℝ) ^ (j : ℕ)|
        ≤ ρ ^ n * ∑ j : Fin L, |q.coeff (j : ℕ)| * (n : ℝ) ^ (j : ℕ) :=
      mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hρ.le n)
    _ = r ^ n * ∑ j : Fin L, |q.coeff (j : ℕ)| * ((n : ℝ) ^ (j : ℕ) * θ ^ n) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hρ_eq : ρ ^ n = r ^ n * θ ^ n := by
        dsimp [θ]
        rw [← mul_pow, mul_div_cancel₀ _ hr_pos.ne']
      rw [hρ_eq]
      ring
    _ ≤ r ^ n * ∑ _j : Fin L, (ε / (L : ℝ)) := by
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr_pos.le n)
      refine Finset.sum_le_sum fun j _ => hN_j j n (le_trans (Finset.le_sup (Finset.mem_univ j)) hn)
    _ = ε * r ^ n := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hL0]
      ring

private theorem pos_of_leading_rate_poly {t : Finset ℝ} (ht_pos : ∀ ρ ∈ t, 0 < ρ)
    (q : ℝ → ℝ[X]) {r : ℝ} (hr : r ∈ t) {d : ℕ}
    (hd : (q r).natDegree = d) (ha : 0 < (q r).coeff d)
    (hdom : ∀ ρ ∈ t, r < ρ → q ρ = 0) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < ∑ ρ ∈ t, ρ ^ n * (q ρ).eval (n : ℝ) := by
  classical
  have hr_pos : 0 < r := ht_pos r hr
  let a := (q r).coeff d
  obtain ⟨N₀, hN₀_ge1, hN₀⟩ := poly_eval_pos_tail hd ha
  let s_lt := (t.erase r).filter (fun ρ => ρ < r)
  have hterm : ∀ ρ ∈ s_lt, ∃ N_ρ : ℕ, ∀ n ≥ N_ρ,
      |ρ ^ n * (q ρ).eval (n : ℝ)| ≤ (a / (4 * (s_lt.card + 1 : ℝ))) * r ^ n := by
    intro ρ hρ
    have hρ_mem : ρ ∈ t := Finset.mem_of_mem_erase (Finset.mem_filter.mp hρ).1
    have hρ_lt : ρ < r := (Finset.mem_filter.mp hρ).2
    have hε : 0 < a / (4 * (s_lt.card + 1 : ℝ)) := by positivity
    exact slower_rate_poly_bound (ht_pos ρ hρ_mem) hρ_lt (q ρ) _ hε
  let N_fun : ℝ → ℕ := fun ρ =>
    if h : ρ ∈ s_lt then Classical.choose (hterm ρ h) else 0
  let N := max N₀ (s_lt.sup N_fun)
  refine ⟨N, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans hN₀_ge1 (le_trans (le_max_left _ _) hn)
  have hnN₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ d := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    exact one_le_pow₀ this
  have hsum_split : ∑ ρ ∈ t, ρ ^ n * (q ρ).eval (n : ℝ) =
      r ^ n * (q r).eval (n : ℝ) + ∑ ρ ∈ s_lt, ρ ^ n * (q ρ).eval (n : ℝ) := by
    rw [← Finset.add_sum_erase t _ hr]
    congr 1
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ρ hρ_erase hρ_nfilt => ?_
    have hρ_t : ρ ∈ t := Finset.mem_of_mem_erase hρ_erase
    have hρ_ne : ρ ≠ r := (Finset.mem_erase.mp hρ_erase).1
    have hnot_lt : ¬ ρ < r := fun hlt => hρ_nfilt (Finset.mem_filter.mpr ⟨hρ_erase, hlt⟩)
    have hgt : r < ρ := lt_of_le_of_ne (not_lt.mp hnot_lt) hρ_ne.symm
    simp [hdom ρ hρ_t hgt]
  have hmain : (a / 2) * r ^ n * (n : ℝ) ^ d ≤ r ^ n * (q r).eval (n : ℝ) := by
    calc
      (a / 2) * r ^ n * (n : ℝ) ^ d = r ^ n * ((a / 2) * (n : ℝ) ^ d) := by ring
      _ ≤ r ^ n * (q r).eval (n : ℝ) :=
        mul_le_mul_of_nonneg_left (hN₀ n hnN₀) (pow_nonneg hr_pos.le n)
  have hrem_abs : |∑ ρ ∈ s_lt, ρ ^ n * (q ρ).eval (n : ℝ)| ≤ (a / 4) * r ^ n := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      ∑ ρ ∈ s_lt, |ρ ^ n * (q ρ).eval (n : ℝ)|
          ≤ ∑ _ρ ∈ s_lt, (a / (4 * (s_lt.card + 1 : ℝ))) * r ^ n := by
        refine Finset.sum_le_sum fun ρ hρ => ?_
        have hNρ : N_fun ρ ≤ n := le_trans (Finset.le_sup hρ) (le_trans (le_max_right _ _) hn)
        have hNρ' : Classical.choose (hterm ρ hρ) ≤ n := by simpa [N_fun, hρ] using hNρ
        exact Classical.choose_spec (hterm ρ hρ) n hNρ'
      _ = (s_lt.card : ℝ) * (a / (4 * (s_lt.card + 1 : ℝ))) * r ^ n := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ (a / 4) * r ^ n := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hr_pos.le n)
        have hcard_le : (s_lt.card : ℝ) ≤ (s_lt.card + 1 : ℝ) := by linarith
        have hpos1 : (0 : ℝ) < (s_lt.card + 1 : ℝ) := by positivity
        calc
          (s_lt.card : ℝ) * (a / (4 * (s_lt.card + 1 : ℝ)))
              = (a / 4) * ((s_lt.card : ℝ) / (s_lt.card + 1 : ℝ)) := by
            field_simp
          _ ≤ (a / 4) * 1 := by
            refine mul_le_mul_of_nonneg_left ((div_le_one hpos1).mpr hcard_le) (by positivity)
          _ = a / 4 := mul_one _
  have hrem_le : |∑ ρ ∈ s_lt, ρ ^ n * (q ρ).eval (n : ℝ)| ≤ (a / 4) * r ^ n * (n : ℝ) ^ d := by
    calc
      |∑ ρ ∈ s_lt, ρ ^ n * (q ρ).eval (n : ℝ)| ≤ (a / 4) * r ^ n := hrem_abs
      _ = ((a / 4) * r ^ n) * 1 := (mul_one _).symm
      _ ≤ ((a / 4) * r ^ n) * (n : ℝ) ^ d :=
        mul_le_mul_of_nonneg_left hn_ge1 (by positivity)
      _ = (a / 4) * r ^ n * (n : ℝ) ^ d := by ring
  have hrem_neg := (abs_le.mp hrem_le).1
  have hpos_margin : 0 < (a / 4) * r ^ n * (n : ℝ) ^ d := by
    have hrn : 0 < r ^ n := pow_pos hr_pos n
    positivity
  rw [hsum_split]
  linarith

/-- **Full Slower-Conjugate Removal Theorem (Appendix A.3)**:
Given a regular real solution `(D_star, t, p, r_lead, d_lead)` of `P_mat(S) y = 0` whose mode
states lie in `W = im I_W`, together with the spectral projector family `E_proj` and `keepW`
lifts at complex eigenvalues of `M_W`, produces a shifted polynomial profile family `p'` such that:
1. every mode `y'_mode ρ` and the sum `y'` still solve `P_mat(S) = 0`,
2. `y' n ν > 0` for all `n` and `ν`,
3. every coordinate `ν` preserves its exact leading pair `(r_lead ν, d_lead ν)` with strictly
   positive leading coefficient, and
4. every rate `ρ ∈ t` satisfies either `(a)` `evalPolyMat E_stack (y'_mode ρ) 0 = 0`, or
   `(b)` `aeval ρ M_W.charpoly = 0` and every algebraic conjugate `lam : ℂ` of `ρ` satisfies
   `‖lam‖ ≤ ρ`. -/
theorem remove_slower_conjugates {m k h d_W : ℕ}
    (P_mat : Matrix (Fin m) (Fin k) ℚ[X])
    (E_stack : Matrix (Fin h) (Fin k) ℚ[X])
    (C : Matrix (Fin h) (Fin h) ℚ)
    (I_W : Matrix (Fin h) (Fin d_W) ℚ)
    (P_W : Matrix (Fin d_W) (Fin h) ℚ)
    (M_W : Matrix (Fin d_W) (Fin d_W) ℚ)
    (hPW_IW : P_W * I_W = 1)
    (hC_IW : C * I_W = I_W * M_W)
    (_hMW_det : M_W.det ≠ 0)
    (h_mode_annih : ∀ (K : Type) [Field K] [Algebra ℚ K] (μ : K) (D : ℕ) (q : Fin k → K[X]),
      (∀ ν, (q ν).natDegree ≤ D) →
      evalPolyMat P_mat (fun n ν => μ ^ n * (q ν).eval (n : K)) = 0 →
      (((C.map (algebraMap ℚ K)) - μ • 1) ^ (D + 1)) *ᵥ
        (evalPolyMat E_stack (fun n ν => μ ^ n * (q ν).eval (n : K)) 0) = 0)
    (h_shift_inv : ∀ (K : Type) [Field K] [Algebra ℚ K] (v : ℕ → Covers.Point K k),
      evalPolyMat P_mat v = 0 →
      ∀ n, evalPolyMat E_stack v (n + 1) = (C.map (algebraMap ℚ K)) *ᵥ evalPolyMat E_stack v n)
    (D_star : ℕ)
    (E_proj : ℂ → Matrix (Fin d_W) (Fin d_W) ℚ[X])
    (hE_proj_conj : ∀ (ρ : ℝ), Polynomial.aeval ρ M_W.charpoly = 0 →
      ∀ (lam : ℂ), Polynomial.aeval lam (minpoly ℚ ρ) = 0 → E_proj lam = E_proj (ρ : ℂ))
    (hE_proj_real : ∀ (ρ : ℝ), Polynomial.aeval ρ M_W.charpoly = 0 →
      ∀ w : Fin d_W → ℝ,
        ((M_W.map (algebraMap ℚ ℝ) - ρ • (1 : Matrix (Fin d_W) (Fin d_W) ℝ)) ^ (D_star + 1)) *ᵥ
          w = 0 →
        ((E_proj (ρ : ℂ)).map (Polynomial.aeval ρ)) *ᵥ w = w)
    (t : Finset ℝ) (p : ℝ → Fin k → ℝ[X]) (r_lead : Fin k → ℝ) (d_lead : Fin k → ℕ)
    (h_keepW : ∀ (lam : ℂ), Polynomial.aeval lam M_W.charpoly = 0 → ∀ (s : Fin d_W),
      ∃ q_ℂ : Fin k → ℂ[X],
        (∀ ν, (q_ℂ ν).natDegree ≤ D_star) ∧
        (∀ ν, q_ℂ ν ≠ 0 → ‖lam‖ < r_lead ν ∨ (‖lam‖ = r_lead ν ∧ (q_ℂ ν).natDegree ≤ d_lead ν)) ∧
        evalPolyMat P_mat (fun n ν => lam ^ n * (q_ℂ ν).eval (n : ℂ)) = 0 ∧
        evalPolyMat E_stack (fun n ν => lam ^ n * (q_ℂ ν).eval (n : ℂ)) 0 =
          (I_W.map (algebraMap ℚ ℂ)) *ᵥ
            (((E_proj lam).map (Polynomial.aeval lam)) *ᵥ Pi.single s 1))
    (ht_pos : ∀ ρ ∈ t, 0 < ρ)
    (hp_deg : ∀ ρ ∈ t, ∀ ν, (p ρ ν).natDegree ≤ D_star)
    (hp_sol : ∀ ρ ∈ t, evalPolyMat P_mat (fun n ν => ρ ^ n * (p ρ ν).eval (n : ℝ)) = 0)
    (hp_state : ∀ ρ ∈ t,
      evalPolyMat E_stack (fun n ν => ρ ^ n * (p ρ ν).eval (n : ℝ)) 0 =
        (I_W.map (algebraMap ℚ ℝ)) *ᵥ
          ((P_W.map (algebraMap ℚ ℝ)) *ᵥ
            evalPolyMat E_stack (fun n ν => ρ ^ n * (p ρ ν).eval (n : ℝ)) 0))
    (hr_mem : ∀ ν, r_lead ν ∈ t)
    (h_lead_deg : ∀ ν, (p (r_lead ν) ν).natDegree = d_lead ν)
    (h_lead_pos : ∀ ν, 0 < (p (r_lead ν) ν).coeff (d_lead ν))
    (h_lead_dom : ∀ ν, ∀ ρ ∈ t, r_lead ν < ρ → p ρ ν = 0) :
    ∃ (p' : ℝ → Fin k → ℝ[X]),
      (∀ ρ ∈ t, ∀ ν, (p' ρ ν).natDegree ≤ D_star) ∧
      let y'_mode := fun (ρ : ℝ) (n : ℕ) (ν : Fin k) => ρ ^ n * (p' ρ ν).eval (n : ℝ)
      let y' := fun (n : ℕ) (ν : Fin k) => ∑ ρ ∈ t, y'_mode ρ n ν
      (∀ ρ ∈ t, evalPolyMat P_mat (y'_mode ρ) = 0) ∧
      evalPolyMat P_mat y' = 0 ∧
      (∀ n ν, 0 < y' n ν) ∧
      (∀ ν, (p' (r_lead ν) ν).natDegree = d_lead ν ∧
        0 < (p' (r_lead ν) ν).coeff (d_lead ν) ∧
        ∀ ρ ∈ t, r_lead ν < ρ → p' ρ ν = 0) ∧
      ∀ ρ ∈ t,
        evalPolyMat E_stack (y'_mode ρ) 0 = 0 ∨
        (Polynomial.aeval ρ M_W.charpoly = 0 ∧
          ∀ lam : ℂ, Polynomial.aeval lam (minpoly ℚ ρ) = 0 → ‖lam‖ ≤ ρ) := by
  classical
  have hPW_IW_ℝ : P_W.map (algebraMap ℚ ℝ) * I_W.map (algebraMap ℚ ℝ) = 1 := by
    rw [← Matrix.map_mul, hPW_IW, Matrix.map_one _ (map_zero _) (map_one _)]
  have hC_IW_ℝ : C.map (algebraMap ℚ ℝ) * I_W.map (algebraMap ℚ ℝ) =
      I_W.map (algebraMap ℚ ℝ) * M_W.map (algebraMap ℚ ℝ) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hC_IW]
  have h_modify : ∀ ρ : ℝ, ρ ∈ t →
      ∃ q_mod : Fin k → ℝ[X],
        (∀ ν, (q_mod ν).natDegree ≤ D_star) ∧
        (∀ ν, r_lead ν ≤ ρ → q_mod ν = p ρ ν) ∧
        evalPolyMat P_mat (fun n ν => ρ ^ n * (q_mod ν).eval (n : ℝ)) = 0 ∧
        (evalPolyMat E_stack (fun n ν => ρ ^ n * (q_mod ν).eval (n : ℝ)) 0 = 0 ∨
          (Polynomial.aeval ρ M_W.charpoly = 0 ∧
            ∀ lam : ℂ, Polynomial.aeval lam (minpoly ℚ ρ) = 0 → ‖lam‖ ≤ ρ)) := by
    intro ρ hρ
    let a₀ := evalPolyMat E_stack (fun n ν => ρ ^ n * (p ρ ν).eval (n : ℝ)) 0
    by_cases ha₀ : a₀ = 0
    · refine ⟨p ρ, hp_deg ρ hρ, fun _ _ => rfl, hp_sol ρ hρ, Or.inl ha₀⟩
    · let w₀ := P_W.map (algebraMap ℚ ℝ) *ᵥ a₀
      have ha₀_eq : a₀ = I_W.map (algebraMap ℚ ℝ) *ᵥ w₀ := hp_state ρ hρ
      have hCa₀ : ((C.map (algebraMap ℚ ℝ) - ρ • 1) ^ (D_star + 1)) *ᵥ a₀ = 0 :=
        h_mode_annih ℝ ρ D_star (p ρ) (hp_deg ρ hρ) (hp_sol ρ hρ)
      have hMw₀ : ((M_W.map (algebraMap ℚ ℝ) - ρ • 1) ^ (D_star + 1)) *ᵥ w₀ = 0 := by
        have h1 : I_W.map (algebraMap ℚ ℝ) *ᵥ
            (((M_W.map (algebraMap ℚ ℝ) - ρ • 1) ^ (D_star + 1)) *ᵥ w₀) = 0 := by
          rw [Matrix.mulVec_mulVec, ← shift_pow_intertwine _ _ _ hC_IW_ℝ ρ (D_star + 1),
            ← Matrix.mulVec_mulVec, ← ha₀_eq, hCa₀]
        have h2 := congrArg (fun v => P_W.map (algebraMap ℚ ℝ) *ᵥ v) h1
        rw [Matrix.mulVec_mulVec, hPW_IW_ℝ, Matrix.one_mulVec, Matrix.mulVec_zero] at h2
        exact h2
      have hw₀_ne : w₀ ≠ 0 := by
        intro hw0
        apply ha₀
        rw [ha₀_eq, hw0, Matrix.mulVec_zero]
      have hρ_eig : Polynomial.aeval ρ M_W.charpoly = 0 := by
        by_contra hne
        exact hw₀_ne (mulVec_eq_zero_of_charpoly_aeval_ne_zero M_W hne (D_star + 1) w₀ hMw₀)
      by_cases hdom_conj : ∀ lam : ℂ, Polynomial.aeval lam (minpoly ℚ ρ) = 0 → ‖lam‖ ≤ ρ
      · refine ⟨p ρ, hp_deg ρ hρ, fun _ _ => rfl, hp_sol ρ hρ, Or.inr ⟨hρ_eig, hdom_conj⟩⟩
      · push Not at hdom_conj
        obtain ⟨lam, hlam_min, hlam_norm⟩ := hdom_conj
        have hρ_alg : IsAlgebraic ℚ ρ :=
          ⟨M_W.charpoly, (Matrix.charpoly_monic M_W).ne_zero, hρ_eig⟩
        have hmin_dvd : minpoly ℚ ρ ∣ M_W.charpoly := minpoly.dvd ℚ ρ hρ_eig
        have hlam_eig : Polynomial.aeval lam M_W.charpoly = 0 := by
          obtain ⟨g, hg⟩ := hmin_dvd
          rw [hg, map_mul, hlam_min, zero_mul]
        have hE_eq : E_proj lam = E_proj (ρ : ℂ) := hE_proj_conj ρ hρ_eig lam hlam_min
        let zeroMask : Fin k → Bool := fun ν => decide (r_lead ν ≤ ρ)
        have h_lift_ℝ : ∀ s : Fin d_W, ∃ q_ℝ : Fin k → ℝ[X],
            (∀ ν, (q_ℝ ν).natDegree ≤ D_star) ∧
            (∀ ν, r_lead ν ≤ ρ → q_ℝ ν = 0) ∧
            evalPolyMat P_mat (fun n ν => ρ ^ n * (q_ℝ ν).eval (n : ℝ)) = 0 ∧
            evalPolyMat E_stack (fun n ν => ρ ^ n * (q_ℝ ν).eval (n : ℝ)) 0 =
              I_W.map (algebraMap ℚ ℝ) *ᵥ
                (((E_proj (ρ : ℂ)).map (Polynomial.aeval ρ)) *ᵥ Pi.single s 1) := by
          intro s
          obtain ⟨q_ℂ, hq_deg, hq_cap, hq_P, hq_E⟩ := h_keepW lam hlam_eig s
          let target_poly : Fin h → ℚ[X] := fun i =>
            ∑ j : Fin d_W, Polynomial.C (I_W i j) * E_proj (ρ : ℂ) j s
          have hq_zero : ∀ ν, zeroMask ν = true → q_ℂ ν = 0 := by
            intro ν hmask
            have hrle : r_lead ν ≤ ρ := decide_eq_true_eq.mp hmask
            by_contra hne
            rcases hq_cap ν hne with hlt | ⟨heq, _⟩
            · linarith
            · linarith
          have hq_E_target :
              evalPolyMat E_stack (fun n ν => lam ^ n * (q_ℂ ν).eval (n : ℂ)) 0 =
                fun i => Polynomial.aeval lam (target_poly i) := by
            rw [hq_E]
            ext i
            simp only [target_poly, map_sum, map_mul, Polynomial.aeval_C,
              Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply, mul_ite, mul_one,
              mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hE_eq]
          obtain ⟨q_ℝ, hℝ_deg, hℝ_zero, hℝ_P, hℝ_E⟩ :=
            transport_mode_lift P_mat E_stack zeroMask hρ_alg hlam_min target_poly
              ⟨q_ℂ, hq_deg, hq_zero, hq_P, hq_E_target⟩
          refine ⟨q_ℝ, hℝ_deg, fun ν hrle => hℝ_zero ν (decide_eq_true hrle), hℝ_P, ?_⟩
          rw [hℝ_E]
          ext i
          simp only [target_poly, map_sum, map_mul, Polynomial.aeval_C,
            Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.single_apply, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        choose q_ℝ hqℝ_deg hqℝ_zero hqℝ_P hqℝ_E using h_lift_ℝ
        let v_ρ : Fin k → ℝ[X] := fun ν => ∑ s : Fin d_W, Polynomial.C (w₀ s) * q_ℝ s ν
        let q_mod : Fin k → ℝ[X] := fun ν => p ρ ν - v_ρ ν
        have hv_deg : ∀ ν, (v_ρ ν).natDegree ≤ D_star := by
          intro ν
          refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun s _ => ?_)
          exact (Polynomial.natDegree_C_mul_le _ _).trans (hqℝ_deg s ν)
        have hqmod_deg : ∀ ν, (q_mod ν).natDegree ≤ D_star := fun ν =>
          (Polynomial.natDegree_sub_le _ _).trans (max_le (hp_deg ρ hρ ν) (hv_deg ν))
        have hv_zero : ∀ ν, r_lead ν ≤ ρ → v_ρ ν = 0 := by
          intro ν hrle
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [hqℝ_zero s ν hrle, mul_zero]
        have hv_P : evalPolyMat P_mat (fun n ν => ρ ^ n * (v_ρ ν).eval (n : ℝ)) = 0 := by
          have hv_eq : evalPolyMat P_mat (fun n ν => ρ ^ n * (v_ρ ν).eval (n : ℝ)) =
              ∑ s : Fin d_W, (w₀ s) • evalPolyMat P_mat
                (fun n ν => ρ ^ n * (q_ℝ s ν).eval (n : ℝ)) := by
            rw [evalPolyMat_fun_sum_mode Finset.univ P_mat ρ (fun s ν => Polynomial.C (w₀ s) * q_ℝ s ν)]
            refine Finset.sum_congr rfl fun s _ => ?_
            exact evalPolyMat_fun_smul_poly P_mat (w₀ s) ρ (q_ℝ s)
          rw [hv_eq]
          refine Finset.sum_eq_zero fun s _ => ?_
          rw [hqℝ_P s, smul_zero]
        have hv_E : evalPolyMat E_stack (fun n ν => ρ ^ n * (v_ρ ν).eval (n : ℝ)) 0 = a₀ := by
          have hv_eq : evalPolyMat E_stack (fun n ν => ρ ^ n * (v_ρ ν).eval (n : ℝ)) 0 =
              ∑ s : Fin d_W, (w₀ s) • (evalPolyMat E_stack
                (fun n ν => ρ ^ n * (q_ℝ s ν).eval (n : ℝ)) 0) := by
            have hsum := evalPolyMat_fun_sum_mode Finset.univ E_stack ρ
              (fun s ν => Polynomial.C (w₀ s) * q_ℝ s ν)
            have h0 := congrFun hsum 0
            simp only [Finset.sum_apply] at h0
            rw [h0]
            refine Finset.sum_congr rfl fun s _ => ?_
            have hsm := congrFun (evalPolyMat_fun_smul_poly E_stack (w₀ s) ρ (q_ℝ s)) 0
            exact hsm
          rw [hv_eq]
          simp_rw [hqℝ_E]
          have hw₀_sum : w₀ = ∑ s : Fin d_W, w₀ s • (Pi.single s (1 : ℝ) : Fin d_W → ℝ) := by
            ext j
            simp [Pi.single_apply]
          have hlin : (∑ s : Fin d_W, w₀ s • (I_W.map (algebraMap ℚ ℝ) *ᵥ
              (((E_proj (ρ : ℂ)).map (Polynomial.aeval ρ)) *ᵥ Pi.single s 1))) =
              I_W.map (algebraMap ℚ ℝ) *ᵥ
                (((E_proj (ρ : ℂ)).map (Polynomial.aeval ρ)) *ᵥ w₀) := by
            conv_rhs => rw [hw₀_sum]
            simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
          rw [hlin, hE_proj_real ρ hρ_eig w₀ hMw₀, ← ha₀_eq]
        have hqmod_P : evalPolyMat P_mat (fun n ν => ρ ^ n * (q_mod ν).eval (n : ℝ)) = 0 := by
          have hsub : (fun (n : ℕ) (ν : Fin k) => ρ ^ n * (q_mod ν).eval (n : ℝ)) =
              (fun (n : ℕ) (ν : Fin k) => (ρ ^ n * (p ρ ν).eval (n : ℝ)) -
                (ρ ^ n * (v_ρ ν).eval (n : ℝ))) := by
            ext n ν
            simp only [q_mod, Polynomial.eval_sub]
            ring
          rw [hsub, evalPolyMat_fun_sub, hp_sol ρ hρ, hv_P, sub_zero]
        have hqmod_E : evalPolyMat E_stack (fun n ν => ρ ^ n * (q_mod ν).eval (n : ℝ)) 0 = 0 := by
          have hsub : (fun (n : ℕ) (ν : Fin k) => ρ ^ n * (q_mod ν).eval (n : ℝ)) =
              (fun (n : ℕ) (ν : Fin k) => (ρ ^ n * (p ρ ν).eval (n : ℝ)) -
                (ρ ^ n * (v_ρ ν).eval (n : ℝ))) := by
            ext n ν
            simp only [q_mod, Polynomial.eval_sub]
            ring
          rw [hsub, evalPolyMat_fun_sub, Pi.sub_apply]
          change a₀ - evalPolyMat E_stack (fun n ν => ρ ^ n * (v_ρ ν).eval (n : ℝ)) 0 = 0
          rw [hv_E, sub_self]
        refine ⟨q_mod, hqmod_deg, ?_, hqmod_P, Or.inl hqmod_E⟩
        intro ν hrle
        simp [q_mod, hv_zero ν hrle]
  let p_mod : ℝ → Fin k → ℝ[X] := fun ρ =>
    if h : ρ ∈ t then Classical.choose (h_modify ρ h) else p ρ
  have hpmod_deg : ∀ ρ ∈ t, ∀ ν, (p_mod ρ ν).natDegree ≤ D_star := by
    intro ρ hρ ν
    simpa [p_mod, hρ] using (Classical.choose_spec (h_modify ρ hρ)).1 ν
  have hpmod_keep : ∀ ρ ∈ t, ∀ ν, r_lead ν ≤ ρ → p_mod ρ ν = p ρ ν := by
    intro ρ hρ ν hrle
    simpa [p_mod, hρ] using (Classical.choose_spec (h_modify ρ hρ)).2.1 ν hrle
  have hpmod_sol : ∀ ρ ∈ t, evalPolyMat P_mat (fun n ν => ρ ^ n * (p_mod ρ ν).eval (n : ℝ)) = 0 := by
    intro ρ hρ
    simpa [p_mod, hρ] using (Classical.choose_spec (h_modify ρ hρ)).2.2.1
  have hpmod_dich : ∀ ρ ∈ t,
      evalPolyMat E_stack (fun n ν => ρ ^ n * (p_mod ρ ν).eval (n : ℝ)) 0 = 0 ∨
      (Polynomial.aeval ρ M_W.charpoly = 0 ∧
        ∀ lam : ℂ, Polynomial.aeval lam (minpoly ℚ ρ) = 0 → ‖lam‖ ≤ ρ) := by
    intro ρ hρ
    simpa [p_mod, hρ] using (Classical.choose_spec (h_modify ρ hρ)).2.2.2
  have hpmod_lead_eq : ∀ ν, p_mod (r_lead ν) ν = p (r_lead ν) ν := fun ν =>
    hpmod_keep (r_lead ν) (hr_mem ν) ν le_rfl
  have hpmod_dom : ∀ ν, ∀ ρ ∈ t, r_lead ν < ρ → p_mod ρ ν = 0 := by
    intro ν ρ hρ hgt
    rw [hpmod_keep ρ hρ ν hgt.le, h_lead_dom ν ρ hρ hgt]
  have hpos_coord : ∀ ν : Fin k,
      ∃ N_ν : ℕ, ∀ n ≥ N_ν, 0 < ∑ ρ ∈ t, ρ ^ n * (p_mod ρ ν).eval (n : ℝ) := by
    intro ν
    have hdeg : (p_mod (r_lead ν) ν).natDegree = d_lead ν := by
      rw [hpmod_lead_eq ν]
      exact h_lead_deg ν
    have hpos : 0 < (p_mod (r_lead ν) ν).coeff (d_lead ν) := by
      rw [hpmod_lead_eq ν]
      exact h_lead_pos ν
    exact pos_of_leading_rate_poly ht_pos (fun ρ => p_mod ρ ν) (hr_mem ν) hdeg hpos
      (hpmod_dom ν)
  choose N_ν hN_ν using hpos_coord
  let N_shift : ℕ := Finset.univ.sup N_ν
  let p' : ℝ → Fin k → ℝ[X] := fun ρ ν =>
    Polynomial.C (ρ ^ N_shift) * (p_mod ρ ν).comp (Polynomial.X + Polynomial.C (N_shift : ℝ))
  refine ⟨p', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ hρ ν
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [Polynomial.natDegree_comp]
    have h1 : (Polynomial.X + Polynomial.C (N_shift : ℝ)).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans ?_
      simp [Polynomial.natDegree_X]
    exact (Nat.mul_le_mul_left _ h1).trans (by simpa using hpmod_deg ρ hρ ν)
  · intro ρ hρ
    dsimp only
    have heq : (fun (n : ℕ) (ν : Fin k) => ρ ^ n * (p' ρ ν).eval (n : ℝ)) =
        (fun (n : ℕ) (ν : Fin k) => ρ ^ (n + N_shift) * (p_mod ρ ν).eval ((n + N_shift : ℕ) : ℝ)) := by
      ext n ν
      simp only [p', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, pow_add, Nat.cast_add]
      ring
    rw [heq]
    have hsh : evalPolyMat P_mat
        (fun (n : ℕ) (ν : Fin k) => ρ ^ (n + N_shift) * (p_mod ρ ν).eval ((n + N_shift : ℕ) : ℝ)) =
        fun n => evalPolyMat P_mat
          (fun (t : ℕ) (ν : Fin k) => ρ ^ t * (p_mod ρ ν).eval (t : ℝ)) (n + N_shift) := by
      ext n i
      exact congrFun (evalPolyMat_shift P_mat
        (fun (t : ℕ) (ν : Fin k) => ρ ^ t * (p_mod ρ ν).eval (t : ℝ)) N_shift n) i
    rw [hsh, hpmod_sol ρ hρ]
    rfl
  · dsimp only
    have heq_sum : (fun (n : ℕ) (ν : Fin k) => ∑ ρ ∈ t, ρ ^ n * (p' ρ ν).eval (n : ℝ)) =
        (fun (n : ℕ) (ν : Fin k) => ∑ ρ ∈ t, ρ ^ (n + N_shift) * (p_mod ρ ν).eval ((n + N_shift : ℕ) : ℝ)) := by
      ext n ν
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp only [p', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, pow_add, Nat.cast_add]
      ring
    rw [heq_sum]
    have hsum_op := evalPolyMat_fun_sum_finset t P_mat
      (fun (ρ : ℝ) (n : ℕ) (ν : Fin k) => ρ ^ (n + N_shift) * (p_mod ρ ν).eval ((n + N_shift : ℕ) : ℝ))
    have hsum_op' : evalPolyMat P_mat
        (fun (n : ℕ) (ν : Fin k) => ∑ ρ ∈ t, ρ ^ (n + N_shift) * (p_mod ρ ν).eval ((n + N_shift : ℕ) : ℝ)) =
        ∑ ρ ∈ t, evalPolyMat P_mat
          (fun (n : ℕ) (ν : Fin k) => ρ ^ (n + N_shift) * (p_mod ρ ν).eval ((n + N_shift : ℕ) : ℝ)) := by
      convert hsum_op using 1
    rw [hsum_op']
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    ext n i
    have hsh := congrFun (evalPolyMat_shift P_mat
      (fun (t : ℕ) (ν : Fin k) => ρ ^ t * (p_mod ρ ν).eval (t : ℝ)) N_shift n) i
    rw [hsh, hpmod_sol ρ hρ]
    rfl
  · intro n ν
    dsimp only
    have heq : (∑ ρ ∈ t, ρ ^ n * (p' ρ ν).eval (n : ℝ)) =
        ∑ ρ ∈ t, ρ ^ (n + N_shift) * (p_mod ρ ν).eval ((n + N_shift : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp only [p', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
        Polynomial.eval_add, Polynomial.eval_X, pow_add, Nat.cast_add]
      ring
    rw [heq]
    exact hN_ν ν (n + N_shift) (le_trans (Finset.le_sup (Finset.mem_univ ν)) (Nat.le_add_left _ _))
  · intro ν
    have hshift_deg : (Polynomial.X + Polynomial.C (N_shift : ℝ)).natDegree = 1 :=
      Polynomial.natDegree_X_add_C (N_shift : ℝ)
    have hshift_lc : (Polynomial.X + Polynomial.C (N_shift : ℝ)).leadingCoeff = 1 :=
      Polynomial.leadingCoeff_X_add_C (N_shift : ℝ)
    have hq_deg : (p_mod (r_lead ν) ν).natDegree = d_lead ν := by
      rw [hpmod_lead_eq ν]
      exact h_lead_deg ν
    have hq_lc_pos : 0 < (p_mod (r_lead ν) ν).leadingCoeff := by
      rw [Polynomial.leadingCoeff, hq_deg, hpmod_lead_eq ν]
      exact h_lead_pos ν
    have hrpow_pos : 0 < (r_lead ν) ^ N_shift := pow_pos (ht_pos (r_lead ν) (hr_mem ν)) N_shift
    have hcomp_deg : ((p_mod (r_lead ν) ν).comp (Polynomial.X + Polynomial.C (N_shift : ℝ))).natDegree =
        d_lead ν := by
      rw [Polynomial.natDegree_comp, hshift_deg, mul_one, hq_deg]
    have hcomp_lc : ((p_mod (r_lead ν) ν).comp (Polynomial.X + Polynomial.C (N_shift : ℝ))).leadingCoeff =
        (p_mod (r_lead ν) ν).leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp (by omega : (Polynomial.X + Polynomial.C (N_shift : ℝ)).natDegree ≠ 0),
        hshift_lc, one_pow, mul_one]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [p']
      rw [Polynomial.natDegree_C_mul hrpow_pos.ne', hcomp_deg]
    · dsimp only [p']
      rw [Polynomial.coeff_C_mul, ← hcomp_deg, ← Polynomial.leadingCoeff, hcomp_lc]
      exact mul_pos hrpow_pos hq_lc_pos
    · intro ρ hρ hgt
      simp [p', hpmod_dom ν ρ hρ hgt]
  · intro ρ hρ
    rcases hpmod_dich ρ hρ with hzero | hconj
    · left
      dsimp only
      have heq : (fun (n : ℕ) (ν : Fin k) => ρ ^ n * (p' ρ ν).eval (n : ℝ)) =
          (fun (n : ℕ) (ν : Fin k) => ρ ^ (n + N_shift) * (p_mod ρ ν).eval ((n + N_shift : ℕ) : ℝ)) := by
        ext n ν
        simp only [p', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, pow_add, Nat.cast_add]
        ring
      rw [heq]
      have hsh := evalPolyMat_shift E_stack
        (fun (t : ℕ) (ν : Fin k) => ρ ^ t * (p_mod ρ ν).eval (t : ℝ)) N_shift 0
      rw [zero_add] at hsh
      change evalPolyMat E_stack
        (fun t => (fun (s : ℕ) (ν : Fin k) => ρ ^ s * (p_mod ρ ν).eval (s : ℝ)) (t + N_shift)) 0 = 0
      rw [hsh]
      have hiter := state_iterate P_mat E_stack C h_shift_inv
        (fun (s : ℕ) (ν : Fin k) => ρ ^ s * (p_mod ρ ν).eval (s : ℝ)) (hpmod_sol ρ hρ) N_shift
      rw [hiter, hzero, Matrix.mulVec_zero]
    · exact Or.inr hconj

end SlowerConjugateRemoval

end

end SLC.Routes.GaloisTransport
