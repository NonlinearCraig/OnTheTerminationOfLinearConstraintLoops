import SLC.Routes.ConjugateCertificate
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Appendix A.4: Weak Approximation in `ℚ(ρ)` and Dominant-Conjugate Field-Trace Realization

This module formalizes Appendix A.4 (`field-certificates.tex`, lines 442–492):
approximating any type-(b) real polynomial-exponential mode `y_ρ(n) = ρ^n p(n)` by
a rational field-trace sequence `u_ρ(n) = Tr_{ℚ(ρ)/ℚ}(ρ^n p̃(n))` solving the same
homogeneous rational polynomial recurrence `P_mat(S) u_ρ = 0` and preserving zero
responses and leading degree/sign (`ConjugateCertificate.TraceDominanceSpec` and
`ConjugateCertificate.TraceOutcome`) simultaneously across any finite family of
rational polynomial test rows `G_fam`, as well as common-grid integrality when `ρ`
is an algebraic integer.
-/

namespace SLC.Routes.FieldTraceRealization

open Finset Matrix Polynomial
open SLC.Covers SLC.Routes.RationalRecurrence SLC.Routes.ConjugateCertificate

noncomputable section

section SimultaneousApproximation

/-- The finite set of complex conjugates of `ρ : ℝ` (roots in `ℂ` of `minpoly ℚ ρ`). -/
def conjRoots (ρ : ℝ) : Finset ℂ :=
  ((minpoly ℚ ρ).map (algebraMap ℚ ℂ)).roots.toFinset

theorem minpoly_rat_irreducible {ρ : ℝ} (h_alg : IsAlgebraic ℚ ρ) :
    Irreducible (minpoly ℚ ρ) :=
  minpoly.irreducible h_alg.isIntegral

theorem minpoly_rat_monic {ρ : ℝ} (h_alg : IsAlgebraic ℚ ρ) :
    (minpoly ℚ ρ).Monic :=
  minpoly.monic h_alg.isIntegral

theorem minpoly_rat_separable {ρ : ℝ} (h_alg : IsAlgebraic ℚ ρ) :
    (minpoly ℚ ρ).Separable :=
  (minpoly_rat_irreducible h_alg).separable

theorem mem_conjRoots_iff {ρ : ℝ} (h_alg : IsAlgebraic ℚ ρ) (z : ℂ) :
    z ∈ conjRoots ρ ↔ Polynomial.aeval z (minpoly ℚ ρ) = 0 := by
  have hne : (minpoly ℚ ρ).map (algebraMap ℚ ℂ) ≠ 0 :=
    ((minpoly_rat_monic h_alg).map (algebraMap ℚ ℂ)).ne_zero
  simp only [conjRoots, Multiset.mem_toFinset, Polynomial.mem_roots hne,
    Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.aeval_def]

theorem mem_conjRoots_self {ρ : ℝ} (h_alg : IsAlgebraic ℚ ρ) :
    (ρ : ℂ) ∈ conjRoots ρ := by
  rw [mem_conjRoots_iff h_alg]
  have h0 : Polynomial.aeval ρ (minpoly ℚ ρ) = 0 := minpoly.aeval ℚ ρ
  have heq : Polynomial.aeval (ρ : ℂ) (minpoly ℚ ρ) =
      ((Polynomial.aeval ρ (minpoly ℚ ρ) : ℝ) : ℂ) := by
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
    push_cast
    rfl
  rw [heq, h0, Complex.ofReal_zero]

theorem conjRoots_card {ρ : ℝ} (h_alg : IsAlgebraic ℚ ρ) :
    (conjRoots ρ).card = (minpoly ℚ ρ).natDegree := by
  have hsep : ((minpoly ℚ ρ).map (algebraMap ℚ ℂ)).Separable :=
    (minpoly_rat_separable h_alg).map
  have hnodup : ((minpoly ℚ ρ).map (algebraMap ℚ ℂ)).roots.Nodup :=
    Polynomial.nodup_roots hsep
  have hsplit : ((minpoly ℚ ρ).map (algebraMap ℚ ℂ)).Splits :=
    IsAlgClosed.splits _
  rw [conjRoots, Multiset.toFinset_card_of_nodup hnodup,
    Polynomial.splits_iff_card_roots.mp hsplit,
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℂ))]

theorem minpoly_natDegree_pos {ρ : ℝ} (h_alg : IsAlgebraic ℚ ρ) :
    0 < (minpoly ℚ ρ).natDegree :=
  minpoly.natDegree_pos h_alg.isIntegral

private theorem conj_mem_conjRoots_iff {ρ : ℝ} (h_alg : IsAlgebraic ℚ ρ) (z : ℂ) :
    starRingEnd ℂ z ∈ conjRoots ρ ↔ z ∈ conjRoots ρ := by
  rw [mem_conjRoots_iff h_alg, mem_conjRoots_iff h_alg]
  have hconj : Polynomial.aeval (starRingEnd ℂ z) (minpoly ℚ ρ) =
      starRingEnd ℂ (Polynomial.aeval z (minpoly ℚ ρ)) := by
    simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [eq_ratCast, map_ratCast]
  rw [hconj, map_eq_zero]

/-- Simultaneous weak approximation in `ℚ(ρ)`: for any real target `α` and `ε > 0`,
there exists `g : ℚ[X]` of degree strictly less than `[ℚ(ρ) : ℚ]` that evaluates within
`ε` of `α` at `ρ` and within `ε` of `0` at every other complex conjugate of `ρ`. -/
theorem approx_at_id_small_at_conjugates {ρ : ℝ} (h_alg : IsAlgebraic ℚ ρ)
    (α ε : ℝ) (hε : 0 < ε) :
    ∃ g : ℚ[X], g.natDegree < (minpoly ℚ ρ).natDegree ∧
      |Polynomial.aeval ρ g - α| < ε ∧
      ∀ z ∈ conjRoots ρ, z ≠ (ρ : ℂ) → ‖Polynomial.aeval z g‖ < ε := by
  let f_min := minpoly ℚ ρ
  let d_K := f_min.natDegree
  have hd_pos : 0 < d_K := minpoly_natDegree_pos h_alg
  have hcard : (conjRoots ρ).card = d_K := conjRoots_card h_alg
  have hρ_mem : (ρ : ℂ) ∈ conjRoots ρ := mem_conjRoots_self h_alg
  let target : ℂ → ℂ := fun z => if z = (ρ : ℂ) then (α : ℂ) else 0
  have htarget_conj : ∀ z : ℂ, target (starRingEnd ℂ z) = starRingEnd ℂ (target z) := by
    intro z
    by_cases hz : z = (ρ : ℂ)
    · subst hz
      simp [target]
    · have hz' : starRingEnd ℂ z ≠ (ρ : ℂ) := by
        intro h
        apply hz
        have h2 := congrArg (starRingEnd ℂ) h
        simpa using h2
      simp [target, hz, hz']
  let lagBasis : ℂ → ℂ[X] := fun z =>
    ∏ w ∈ (conjRoots ρ).erase z, Polynomial.C (z - w)⁻¹ * (Polynomial.X - Polynomial.C w)
  let L_C : ℂ[X] := ∑ z ∈ conjRoots ρ, Polynomial.C (target z) * lagBasis z
  have hL_deg : L_C.natDegree < (conjRoots ρ).card := by
    have hcard_pos : 0 < (conjRoots ρ).card := hcard.symm ▸ hd_pos
    have hbasis_deg : ∀ z ∈ conjRoots ρ, (lagBasis z).natDegree < (conjRoots ρ).card := by
      intro z hz
      have hsub_le : (lagBasis z).natDegree ≤ ((conjRoots ρ).erase z).card := by
        refine (Polynomial.natDegree_prod_le _ _).trans ?_
        calc
          ∑ w ∈ (conjRoots ρ).erase z, (Polynomial.C (z - w)⁻¹ * (Polynomial.X - Polynomial.C w)).natDegree
              ≤ ∑ _w ∈ (conjRoots ρ).erase z, 1 := by
            refine Finset.sum_le_sum fun w _ => ?_
            refine (Polynomial.natDegree_mul_le).trans ?_
            simp
          _ = ((conjRoots ρ).erase z).card := by simp
      have herase : ((conjRoots ρ).erase z).card = (conjRoots ρ).card - 1 :=
        Finset.card_erase_of_mem hz
      omega
    refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hcard_pos, fun z hz => ?_⟩
    exact (Polynomial.natDegree_C_mul_le _ _).trans_lt (hbasis_deg z hz)
  have hL_eval : ∀ z ∈ conjRoots ρ, L_C.eval z = target z := by
    intro z hz
    simp only [L_C, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]
    rw [Finset.sum_eq_single z]
    · have h1 : (lagBasis z).eval z = 1 := by
        simp only [lagBasis, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X]
        refine Finset.prod_eq_one fun w hw => ?_
        have hne : z - w ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hw).symm
        exact inv_mul_cancel₀ hne
      rw [h1, mul_one]
    · intro w hw hwz
      have h0 : (lagBasis w).eval z = 0 := by
        simp only [lagBasis, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_sub, Polynomial.eval_X]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hwz.symm, hz⟩) ?_
        simp
      rw [h0, mul_zero]
    · intro hnot
      exact False.elim (hnot hz)
  let L_conj : ℂ[X] := L_C.map (starRingEnd ℂ)
  have hL_conj_eq : L_conj = L_C := by
    have hdeg_conj : L_conj.natDegree < (conjRoots ρ).card :=
      (Polynomial.natDegree_map_le).trans_lt hL_deg
    by_contra hne
    have hsub_ne : L_conj - L_C ≠ 0 := sub_ne_zero.mpr hne
    have hsub_deg : (L_conj - L_C).natDegree < (conjRoots ρ).card :=
      (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt hdeg_conj hL_deg)
    have hsub_roots : conjRoots ρ ⊆ (L_conj - L_C).roots.toFinset := by
      intro z hz
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hsub_ne, Polynomial.IsRoot.def,
        Polynomial.eval_sub, sub_eq_zero]
      have hz_conj : starRingEnd ℂ z ∈ conjRoots ρ := (conj_mem_conjRoots_iff h_alg z).mpr hz
      have h1 : L_conj.eval z = starRingEnd ℂ (L_C.eval (starRingEnd ℂ z)) := by
        simp only [L_conj, Polynomial.eval_map]
        simp only [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range, map_sum,
          map_mul, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply]
      rw [h1, hL_eval _ hz_conj, htarget_conj, starRingEnd_self_apply]
      exact (hL_eval z hz).symm
    have hcard_le := Finset.card_le_card hsub_roots
    have hroots_le : (L_conj - L_C).roots.toFinset.card ≤ (L_conj - L_C).natDegree :=
      (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
    omega
  let L_R : ℝ[X] := ∑ c ∈ Finset.range d_K, Polynomial.monomial c ((L_C.coeff c).re)
  have hL_R_map : L_R.map Complex.ofRealHom = L_C := by
    ext c
    simp only [L_R, Polynomial.map_sum, Polynomial.map_monomial, Complex.ofRealHom_eq_coe,
      Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    by_cases hc : c < d_K
    · rw [Finset.sum_eq_single c]
      · simp only [Finsupp.single_eq_same]
        have him : (L_C.coeff c).im = 0 := by
          have hcoeff := congrArg (fun p : ℂ[X] => p.coeff c) hL_conj_eq
          simp only [L_conj, Polynomial.coeff_map] at hcoeff
          exact Complex.conj_eq_iff_im.mp hcoeff
        exact Complex.ext rfl him.symm
      · intro b _ hb
        simp [hb]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hc))
    · have hge : d_K ≤ c := Nat.le_of_not_lt hc
      have h0 : L_C.coeff c = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt ((hL_deg.trans_eq hcard).trans_le hge)
      rw [h0, Finset.sum_eq_zero]
      intro b hb
      have hbc : b ≠ c := ((Finset.mem_range.mp hb).trans_le hge).ne
      simp [hbc]
  let M : ℝ := 1 + ∑ z ∈ conjRoots ρ, ‖z‖
  have hM_ge_one : 1 ≤ M := by
    have hnn : 0 ≤ ∑ z ∈ conjRoots ρ, ‖z‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hz_le_M : ∀ z ∈ conjRoots ρ, ‖z‖ ≤ M := by
    intro z hz
    have hsingle : ‖z‖ ≤ ∑ w ∈ conjRoots ρ, ‖w‖ :=
      Finset.single_le_sum (f := fun w : ℂ => ‖w‖) (fun _ _ => norm_nonneg _) hz
    linarith
  let δ : ℝ := ε / ((d_K : ℝ) * M ^ d_K)
  have hd_real_pos : (0 : ℝ) < (d_K : ℝ) := by exact_mod_cast hd_pos
  have hδ_pos : 0 < δ := div_pos hε (mul_pos hd_real_pos (pow_pos hM_pos d_K))
  have hq : ∀ c : ℕ, ∃ q : ℚ, |((q : ℝ) - L_R.coeff c)| < δ := by
    intro c
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show L_R.coeff c - δ < L_R.coeff c + δ by linarith)
    refine ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose q_coeff hq_coeff using hq
  let g : ℚ[X] := ∑ c ∈ Finset.range d_K, Polynomial.monomial c (q_coeff c)
  have hbound : ∀ z ∈ conjRoots ρ, ‖Polynomial.aeval z g - L_C.eval z‖ < ε := by
    intro z hz
    rw [← hL_R_map, Polynomial.eval_map]
    have hg_eval : Polynomial.aeval z g =
        ∑ c ∈ Finset.range d_K, ((q_coeff c : ℝ) : ℂ) * z ^ c := by
      simp only [g, map_sum, Polynomial.aeval_monomial, eq_ratCast]
      refine Finset.sum_congr rfl fun c _ => by push_cast; rfl
    have hLR_eval : L_R.eval₂ Complex.ofRealHom z =
        ∑ c ∈ Finset.range d_K, ((L_R.coeff c : ℝ) : ℂ) * z ^ c := by
      have hLR_deg : L_R.natDegree < d_K := by
        refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
        rw [Finset.fold_max_lt]
        exact ⟨hd_pos, fun c hc => (Polynomial.natDegree_monomial_le _).trans_lt (Finset.mem_range.mp hc)⟩
      rw [Polynomial.eval₂_eq_sum_range' (R := ℝ) Complex.ofRealHom (n := d_K) hLR_deg]
      simp only [Complex.ofRealHom_eq_coe]
    rw [hg_eval, hLR_eval, ← Finset.sum_sub_distrib]
    have hnorm_sum : ‖∑ c ∈ Finset.range d_K, (((q_coeff c : ℝ) : ℂ) * z ^ c - ((L_R.coeff c : ℝ) : ℂ) * z ^ c)‖ ≤
        ∑ c ∈ Finset.range d_K, |((q_coeff c : ℝ) - L_R.coeff c)| * ‖z‖ ^ c := by
      refine (norm_sum_le _ _).trans ?_
      refine Finset.sum_le_sum fun c _ => ?_
      rw [← sub_mul, norm_mul, norm_pow]
      have hsub : ((q_coeff c : ℝ) : ℂ) - ((L_R.coeff c : ℝ) : ℂ) = (((q_coeff c : ℝ) - L_R.coeff c : ℝ) : ℂ) := by
        push_cast; rfl
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    have hstrict : ∑ c ∈ Finset.range d_K, |((q_coeff c : ℝ) - L_R.coeff c)| * ‖z‖ ^ c <
        ∑ _c ∈ Finset.range d_K, δ * M ^ d_K := by
      refine Finset.sum_lt_sum ?_ ⟨0, Finset.mem_range.mpr hd_pos, ?_⟩
      · intro c hc
        have hpow1 : ‖z‖ ^ c ≤ M ^ c := pow_le_pow_left₀ (norm_nonneg _) (hz_le_M z hz) c
        have hpow2 : M ^ c ≤ M ^ d_K := pow_le_pow_right₀ hM_ge_one (Finset.mem_range.mp hc).le
        exact mul_le_mul (hq_coeff c).le (hpow1.trans hpow2) (pow_nonneg (norm_nonneg _) c) hδ_pos.le
      · have hpow_le : ‖z‖ ^ 0 ≤ M ^ d_K := by
          simpa using one_le_pow₀ hM_ge_one (n := d_K)
        calc
          |((q_coeff 0 : ℝ) - L_R.coeff 0)| * ‖z‖ ^ 0
              ≤ |((q_coeff 0 : ℝ) - L_R.coeff 0)| * M ^ d_K :=
            mul_le_mul_of_nonneg_left hpow_le (abs_nonneg _)
          _ < δ * M ^ d_K :=
            mul_lt_mul_of_pos_right (hq_coeff 0) (pow_pos hM_pos d_K)
    calc
      ‖∑ c ∈ Finset.range d_K, (((q_coeff c : ℝ) : ℂ) * z ^ c - ((L_R.coeff c : ℝ) : ℂ) * z ^ c)‖
          ≤ ∑ c ∈ Finset.range d_K, |((q_coeff c : ℝ) - L_R.coeff c)| * ‖z‖ ^ c := hnorm_sum
      _ < ∑ _c ∈ Finset.range d_K, δ * M ^ d_K := hstrict
      _ = (d_K : ℝ) * (δ * M ^ d_K) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ε := by
        dsimp only [δ]
        field_simp [hd_real_pos.ne', (pow_pos hM_pos d_K).ne']
  refine ⟨g, ?_, ?_, ?_⟩
  · refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨hd_pos, fun c hc => ?_⟩
    exact (Polynomial.natDegree_monomial_le (q_coeff c)).trans_lt (Finset.mem_range.mp hc)
  · have haeval_eq : (Polynomial.aeval ρ g : ℝ) - α =
        (Polynomial.aeval (ρ : ℂ) g - L_C.eval (ρ : ℂ)).re := by
      have h1 : L_C.eval (ρ : ℂ) = (α : ℂ) := by
        rw [hL_eval (ρ : ℂ) hρ_mem]
        simp [target]
      have h2 : Polynomial.aeval (ρ : ℂ) g = ((Polynomial.aeval ρ g : ℝ) : ℂ) := by
        simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range]
        push_cast
        rfl
      rw [h1, h2]
      simp
    have hre_le : |(Polynomial.aeval (ρ : ℂ) g - L_C.eval (ρ : ℂ)).re| ≤
        ‖Polynomial.aeval (ρ : ℂ) g - L_C.eval (ρ : ℂ)‖ := Complex.abs_re_le_norm _
    rw [haeval_eq]
    exact hre_le.trans_lt (hbound (ρ : ℂ) hρ_mem)
  · intro z hz hzne
    have hL0 : L_C.eval z = 0 := by
      rw [hL_eval z hz]
      simp [target, hzne]
    simpa [hL0] using hbound z hz

end SimultaneousApproximation

section RationalTraceSum

/-- Rational field trace of `h : ℚ[X]` evaluated at the canonical root of `f : ℚ[X]`
in `AdjoinRoot f`. -/
def ratTraceEval (f h : ℚ[X]) : ℚ :=
  Algebra.trace ℚ (AdjoinRoot f) (AdjoinRoot.mk f h)

/-- Bijection between `ℚ`-algebra embeddings `AdjoinRoot (minpoly ℚ ρ) →ₐ[ℚ] ℂ` and
complex conjugate roots `conjRoots ρ`. -/
def adjoinRootEquivConjRoots {ρ : ℝ} (h_alg : IsAlgebraic ℚ ρ) :
    (AdjoinRoot (minpoly ℚ ρ) →ₐ[ℚ] ℂ) ≃ conjRoots ρ where
  toFun σ := ⟨σ (AdjoinRoot.root (minpoly ℚ ρ)), by
    rw [mem_conjRoots_iff h_alg]
    exact AdjoinRoot.aeval_algHom_eq_zero (minpoly ℚ ρ) σ⟩
  invFun z := AdjoinRoot.liftAlgHom (minpoly ℚ ρ) (Algebra.ofId ℚ ℂ) z.1
    (by simpa [Polynomial.aeval_def] using (mem_conjRoots_iff h_alg z.1).mp z.2)
  left_inv σ := by
    dsimp only
    exact AdjoinRoot.liftAlgHom_eq_algHom (minpoly ℚ ρ) σ
  right_inv z := by
    ext
    exact AdjoinRoot.liftAlgHom_root _ _ _ _

theorem algebraTrace_adjoinRoot_cast_complex {ρ : ℝ} (h_alg : IsAlgebraic ℚ ρ)
    (x : AdjoinRoot (minpoly ℚ ρ))
    [Fintype (AdjoinRoot (minpoly ℚ ρ) →ₐ[ℚ] ℂ)] :
    ((Algebra.trace ℚ (AdjoinRoot (minpoly ℚ ρ)) x : ℚ) : ℂ) =
      ∑ σ : (AdjoinRoot (minpoly ℚ ρ) →ₐ[ℚ] ℂ), σ x := by
  haveI : Fact (Irreducible (minpoly ℚ ρ)) := ⟨minpoly_rat_irreducible h_alg⟩
  haveI : Module.Finite ℚ (AdjoinRoot (minpoly ℚ ρ)) :=
    (minpoly_rat_monic h_alg).finite_adjoinRoot
  have htr := _root_.trace_eq_sum_embeddings (K := ℚ) (L := AdjoinRoot (minpoly ℚ ρ)) ℂ (x := x)
  have hcoe : ((Algebra.trace ℚ (AdjoinRoot (minpoly ℚ ρ)) x : ℚ) : ℂ) =
      algebraMap ℚ ℂ (Algebra.trace ℚ (AdjoinRoot (minpoly ℚ ρ)) x) := by
    simp only [eq_ratCast]
  rw [hcoe, htr]
  congr 1
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

theorem ratTraceEval_cast_complex {ρ : ℝ} (h_alg : IsAlgebraic ℚ ρ) (h : ℚ[X]) :
    ((ratTraceEval (minpoly ℚ ρ) h : ℚ) : ℂ) =
      ∑ z ∈ conjRoots ρ, Polynomial.aeval z h := by
  unfold ratTraceEval
  letI : Fintype (AdjoinRoot (minpoly ℚ ρ) →ₐ[ℚ] ℂ) :=
    Fintype.ofEquiv (conjRoots ρ) (adjoinRootEquivConjRoots h_alg).symm
  rw [algebraTrace_adjoinRoot_cast_complex h_alg]
  let e := adjoinRootEquivConjRoots h_alg
  rw [← Equiv.sum_comp e.symm (fun σ => σ (AdjoinRoot.mk (minpoly ℚ ρ) h))]
  rw [← Finset.sum_coe_sort (conjRoots ρ)]
  refine Finset.sum_congr rfl fun z _ => ?_
  change (AdjoinRoot.liftAlgHom (minpoly ℚ ρ) (Algebra.ofId ℚ ℂ) z.1 _)
    (AdjoinRoot.mk (minpoly ℚ ρ) h) = Polynomial.aeval z.1 h
  rw [AdjoinRoot.liftAlgHom_mk]
  simp [Polynomial.aeval_def]

end RationalTraceSum

section SubfieldLinearDescent

theorem linearIndependent_map_of_linearIndependent {K : Type*} [Field K] (φ : K →+* ℝ)
    {N : ℕ} : ∀ {t : ℕ} (v : Fin t → (Fin N → K)),
    LinearIndependent K v → LinearIndependent ℝ (fun i j => φ (v i j))
  | 0, _, _ => linearIndependent_empty_type
  | t + 1, v, hv => by
    rw [Fintype.linearIndependent_iff] at hv ⊢
    intro c hc
    have hv0_ne : v 0 ≠ 0 := by
      intro h0
      have h0' := hv (Pi.single 0 1) (by
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        rw [Finset.sum_eq_single 0]
        · simp [h0]
        · intro i _ hi
          simp [Pi.single_eq_of_ne hi]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ 0)))
      have h10 : (Pi.single 0 (1 : K) : Fin (t + 1) → K) 0 = 0 := h0' 0
      simp at h10
    obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, v 0 j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0_ne (funext hall)
    let w : Fin t → (Fin N → K) := fun i => v i.succ - (v i.succ j₀ / v 0 j₀) • v 0
    have hw_ind : LinearIndependent K w := by
      rw [Fintype.linearIndependent_iff]
      intro d hd
      let d0 : K := ∑ i : Fin t, -(d i * (v i.succ j₀ / v 0 j₀))
      let d' : Fin (t + 1) → K := Fin.cons d0 d
      have hd' : ∑ i : Fin (t + 1), d' i • v i = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [d', Fin.cons_zero, Fin.cons_succ]
        have hsum_w : ∑ i : Fin t, d i • w i =
            (∑ i : Fin t, d i • v i.succ) + d0 • v 0 := by
          simp only [w, smul_sub, Finset.sum_sub_distrib, d0, Finset.sum_smul, neg_smul,
            Finset.sum_neg_distrib, smul_smul]
          abel
        rw [add_comm, ← hsum_w, hd]
      have h0 := hv d' hd'
      intro i
      simpa [d'] using h0 i.succ
    have hc_split : ∀ j : Fin N,
        (c 0 + ∑ i : Fin t, c i.succ * φ (v i.succ j₀ / v 0 j₀)) * φ (v 0 j) +
          ∑ i : Fin t, c i.succ * φ (w i j) = 0 := by
      intro j
      have hcj := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_succ, Pi.zero_apply] at hcj
      have hwj : ∀ i : Fin t, φ (w i j) = φ (v i.succ j) - φ (v i.succ j₀ / v 0 j₀) * φ (v 0 j) := by
        intro i
        simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul]
      simp_rw [hwj, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
      linarith
    have hw_j0 : ∀ i : Fin t, w i j₀ = 0 := by
      intro i
      dsimp only [w]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [div_mul_cancel₀ _ hj₀, sub_self]
    have hc0_eq : c 0 + ∑ i : Fin t, c i.succ * φ (v i.succ j₀ / v 0 j₀) = 0 := by
      have h0 := hc_split j₀
      have hsum_w0 : ∑ i : Fin t, c i.succ * φ (w i j₀) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hw_j0 i, map_zero, mul_zero]
      rw [hsum_w0, add_zero, mul_eq_zero] at h0
      rcases h0 with h | h
      · exact h
      · exact False.elim (hj₀ ((RingHom.injective φ).eq_iff.mp (by simpa using h)))
    have hc_succ : ∀ i : Fin t, c i.succ = 0 := by
      have hsum_w : ∑ i : Fin t, c i.succ • (fun j => φ (w i j)) = 0 := by
        ext j
        have h0 := hc_split j
        rw [hc0_eq, zero_mul, zero_add] at h0
        simpa [Finset.sum_apply, smul_eq_mul] using h0
      exact (Fintype.linearIndependent_iff.mp
        (linearIndependent_map_of_linearIndependent φ w hw_ind)) (fun i => c i.succ) hsum_w
    have hc0 : c 0 = 0 := by
      have hzero : ∑ i : Fin t, c i.succ * φ (v i.succ j₀ / v 0 j₀) = 0 :=
        Finset.sum_eq_zero fun i _ => by rw [hc_succ i, zero_mul]
      linarith
    intro i
    refine Fin.cases hc0 hc_succ i

/-- Any real kernel vector of a matrix over a subfield `K ⊆ ℝ` lies in the `ℝ`-span of
a `K`-basis of the `K`-kernel of that matrix. -/
theorem mem_real_span_of_subfield_ker {K : Type*} [Field K] (φ : K →+* ℝ)
    {M N : ℕ} (A : Matrix (Fin M) (Fin N) K) (x : Fin N → ℝ)
    (hx : (A.map φ) *ᵥ x = 0) :
    ∃ (t : ℕ) (B : Fin t → (Fin N → K)) (α : Fin t → ℝ),
      (∀ b, A *ᵥ B b = 0) ∧
      x = ∑ b : Fin t, α b • (fun j => φ (B b j)) := by
  let L_K : (Fin N → K) →ₗ[K] (Fin M → K) := Matrix.mulVecLin A
  let L_R : (Fin N → ℝ) →ₗ[ℝ] (Fin M → ℝ) := Matrix.mulVecLin (A.map φ)
  set t : ℕ := Module.finrank K (LinearMap.ker L_K)
  have hb_ker_exists : ∃ B : Fin t → (Fin N → K),
      (∀ b, A *ᵥ B b = 0) ∧ LinearIndependent K B := by
    have b_ker : Module.Basis (Fin t) K (LinearMap.ker L_K) := Module.finBasis K (LinearMap.ker L_K)
    refine ⟨fun i => (b_ker i).1, fun i => (b_ker i).2, ?_⟩
    exact b_ker.linearIndependent.map' (LinearMap.ker L_K).subtype (Submodule.ker_subtype _)
  obtain ⟨B, hB_ker, hB_ind⟩ := hb_ker_exists
  let f_vec : Fin t → (Fin N → ℝ) := fun i j => φ (B i j)
  have hf_ker : ∀ i : Fin t, f_vec i ∈ LinearMap.ker L_R := by
    intro i
    rw [LinearMap.mem_ker]
    ext r
    simp only [L_R, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      f_vec, Pi.zero_apply]
    have h0 : (A *ᵥ B i) r = 0 := congrFun (hB_ker i) r
    simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using congrArg φ h0
  let f_sub : Fin t → LinearMap.ker L_R := fun i => ⟨f_vec i, hf_ker i⟩
  have hf_vec_ind : LinearIndependent ℝ f_vec :=
    linearIndependent_map_of_linearIndependent φ B hB_ind
  have hf_sub_ind : LinearIndependent ℝ f_sub := by
    rw [Fintype.linearIndependent_iff] at hf_vec_ind ⊢
    intro c hc
    apply hf_vec_ind c
    have hval := congrArg Subtype.val hc
    simpa [f_sub, Finset.sum_apply] using hval
  set r_dim : ℕ := Module.finrank K (LinearMap.range L_K)
  have hb_ran_exists : ∃ u : Fin r_dim → (Fin M → K),
      (∀ i, ∃ z, A *ᵥ z = u i) ∧ LinearIndependent K u := by
    have b_ran : Module.Basis (Fin r_dim) K (LinearMap.range L_K) :=
      Module.finBasis K (LinearMap.range L_K)
    refine ⟨fun i => (b_ran i).1, fun i => (b_ran i).2, ?_⟩
    exact b_ran.linearIndependent.map' (LinearMap.range L_K).subtype (Submodule.ker_subtype _)
  obtain ⟨u, hu_ran, hu_ind⟩ := hb_ran_exists
  let g_vec : Fin r_dim → (Fin M → ℝ) := fun i r => φ (u i r)
  have hg_ran : ∀ i : Fin r_dim, g_vec i ∈ LinearMap.range L_R := by
    intro i
    obtain ⟨z, hz⟩ := hu_ran i
    refine ⟨fun j => φ (z j), ?_⟩
    ext r
    simp only [L_R, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, g_vec]
    have hzr : (A *ᵥ z) r = u i r := congrFun hz r
    simpa [Matrix.mulVec, dotProduct, map_sum, map_mul] using congrArg φ hzr
  let g_sub : Fin r_dim → LinearMap.range L_R := fun i => ⟨g_vec i, hg_ran i⟩
  have hg_vec_ind : LinearIndependent ℝ g_vec :=
    linearIndependent_map_of_linearIndependent φ u hu_ind
  have hg_sub_ind : LinearIndependent ℝ g_sub := by
    rw [Fintype.linearIndependent_iff] at hg_vec_ind ⊢
    intro c hc
    apply hg_vec_ind c
    have hval := congrArg Subtype.val hc
    simpa [g_sub, Finset.sum_apply] using hval
  have hr_le : r_dim ≤ Module.finrank ℝ (LinearMap.range L_R) := by
    simpa using hg_sub_ind.fintype_card_le_finrank
  have hrn_K : r_dim + t = N := by
    simpa [r_dim, t, Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker L_K
  have hrn_R : Module.finrank ℝ (LinearMap.range L_R) + Module.finrank ℝ (LinearMap.ker L_R) = N := by
    simpa [Module.finrank_fin_fun] using LinearMap.finrank_range_add_finrank_ker L_R
  have hker_le : Module.finrank ℝ (LinearMap.ker L_R) ≤ t := by omega
  have ht_le : t ≤ Module.finrank ℝ (Submodule.span ℝ (Set.range f_sub)) := by
    have hspan : Module.finrank ℝ (Submodule.span ℝ (Set.range f_sub)) = Fintype.card (Fin t) :=
      finrank_span_eq_card hf_sub_ind
    rw [Fintype.card_fin] at hspan
    omega
  have hspan_top : Submodule.span ℝ (Set.range f_sub) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hle1 : Module.finrank ℝ (Submodule.span ℝ (Set.range f_sub)) ≤
        Module.finrank ℝ (LinearMap.ker L_R) := Submodule.finrank_le _
    omega
  have hx_ker : x ∈ LinearMap.ker L_R := by
    rw [LinearMap.mem_ker]
    exact hx
  have hx_mem : (⟨x, hx_ker⟩ : LinearMap.ker L_R) ∈ Submodule.span ℝ (Set.range f_sub) := by
    rw [hspan_top]
    trivial
  rw [Submodule.mem_span_range_iff_exists_fun ℝ] at hx_mem
  obtain ⟨α, hα⟩ := hx_mem
  refine ⟨t, B, α, hB_ker, ?_⟩
  have hval := congrArg Subtype.val hα
  simpa [f_sub, f_vec, Finset.sum_apply] using hval.symm

end SubfieldLinearDescent

section PolynomialModeEvaluation

/-- Given a rational polynomial row `G : Matrix (Fin 1) (Fin k) ℚ[X]`, a base `r : K`,
and polynomial amplitudes `p : Fin k → K[X]`, `respPoly G r p` is the unique polynomial
such that `(G(S)(r^n p(n)))_n = r^n * (respPoly G r p).eval n`. -/
def respPoly {K : Type} [CommRing K] [Algebra ℚ K] {k : ℕ}
    (G : Matrix (Fin 1) (Fin k) ℚ[X]) (r : K) (p : Fin k → K[X]) : K[X] :=
  ∑ ν : Fin k, ∑ l ∈ (G 0 ν).support,
    Polynomial.C (algebraMap ℚ K ((G 0 ν).coeff l) * r ^ l) *
      (p ν).comp (Polynomial.X + Polynomial.C (l : K))

theorem evalPolyMat_mode_eq {K : Type} [CommRing K] [Algebra ℚ K] {k : ℕ}
    (G : Matrix (Fin 1) (Fin k) ℚ[X]) (r : K) (p : Fin k → K[X]) (n : ℕ) :
    RationalRecurrence.evalPolyMat G (fun t ν => r ^ t * (p ν).eval (t : K)) n 0 =
      r ^ n * (respPoly G r p).eval (n : K) := by
  unfold RationalRecurrence.evalPolyMat RationalRecurrence.evalScalarPoly Polynomial.sum respPoly
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [pow_add, Nat.cast_add]
  ring

theorem respPoly_natDegree_le {K : Type} [CommRing K] [Algebra ℚ K] {k : ℕ}
    (G : Matrix (Fin 1) (Fin k) ℚ[X]) (r : K) (p : Fin k → K[X])
    {D_star : ℕ} (hdeg : ∀ ν, (p ν).natDegree ≤ D_star) :
    (respPoly G r p).natDegree ≤ D_star := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ν _ => ?_
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun l _ => ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine Polynomial.natDegree_comp_le.trans ?_
  have hdegX : (Polynomial.X + Polynomial.C (l : K)).natDegree ≤ 1 := by
    refine (Polynomial.natDegree_add_le _ _).trans ?_
    simpa using Polynomial.natDegree_X_le
  exact (Nat.mul_le_mul (hdeg ν) hdegX).trans (by simp)

theorem respPoly_map {K L : Type} [CommRing K] [Algebra ℚ K] [CommRing L] [Algebra ℚ L]
    {k : ℕ} (φ : K →ₐ[ℚ] L) (G : Matrix (Fin 1) (Fin k) ℚ[X]) (r : K)
    (p : Fin k → K[X]) :
    (respPoly G r p).map φ.toRingHom =
      respPoly G (φ r) (fun ν => (p ν).map φ.toRingHom) := by
  simp only [respPoly, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, map_natCast,
    Polynomial.map_natCast]
  refine Finset.sum_congr rfl fun ν _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, AlgHom.commutes]

theorem respPoly_smul_sum {K : Type} [CommRing K] [Algebra ℚ K] {k t : ℕ}
    (G : Matrix (Fin 1) (Fin k) ℚ[X]) (r : K) (α : Fin t → K)
    (B : Fin t → Fin k → K[X]) :
    respPoly G r (fun ν => ∑ b : Fin t, Polynomial.C (α b) * B b ν) =
      ∑ b : Fin t, Polynomial.C (α b) * respPoly G r (B b) := by
  unfold respPoly
  have hcomp : ∀ (ν : Fin k) (l : ℕ),
      (∑ b : Fin t, Polynomial.C (α b) * B b ν).comp (Polynomial.X + Polynomial.C (l : K)) =
        ∑ b : Fin t, Polynomial.C (α b) * (B b ν).comp (Polynomial.X + Polynomial.C (l : K)) := by
    intro ν l
    simp only [Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp]
  simp_rw [hcomp, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext ν
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr rfl fun ν _ => ?_
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

/-- Coefficient linear-system weight for `(respPoly G r p).coeff c` at `(ν, d)`. -/
def respCoeffWeight {K : Type} [CommRing K] [Algebra ℚ K] {k : ℕ}
    (G : Matrix (Fin 1) (Fin k) ℚ[X]) (r : K) (c : ℕ) (ν : Fin k) (d : ℕ) : K :=
  ∑ l ∈ (G 0 ν).support,
    algebraMap ℚ K ((G 0 ν).coeff l) * r ^ l * ((Polynomial.X + Polynomial.C (l : K)) ^ d).coeff c

theorem map_respCoeffWeight {K L : Type} [CommRing K] [Algebra ℚ K] [CommRing L] [Algebra ℚ L]
    {k : ℕ} (φ : K →ₐ[ℚ] L) (G : Matrix (Fin 1) (Fin k) ℚ[X]) (r : K)
    (c : ℕ) (ν : Fin k) (d : ℕ) :
    φ (respCoeffWeight G r c ν d) = respCoeffWeight G (φ r) c ν d := by
  simp only [respCoeffWeight, map_sum, map_mul, map_pow, AlgHom.commutes]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hcoeff : φ (((Polynomial.X + Polynomial.C (l : K)) ^ d).coeff c) =
      ((Polynomial.X + Polynomial.C (l : L)) ^ d).coeff c := by
    have hmap : ((Polynomial.X + Polynomial.C (l : K)) ^ d).map φ.toRingHom =
        (Polynomial.X + Polynomial.C (l : L)) ^ d := by
      simp
    have hc := congrArg (fun q : L[X] => q.coeff c) hmap
    change ((Polynomial.map φ.toRingHom ((Polynomial.X + Polynomial.C (l : K)) ^ d)).coeff c) =
      ((Polynomial.X + Polynomial.C (l : L)) ^ d).coeff c at hc
    rw [Polynomial.coeff_map] at hc
    exact hc
  rw [hcoeff]

theorem respPoly_coeff_eq {K : Type} [CommRing K] [Algebra ℚ K] {k : ℕ}
    (G : Matrix (Fin 1) (Fin k) ℚ[X]) (r : K) (p : Fin k → K[X])
    {D_star : ℕ} (hdeg : ∀ ν, (p ν).natDegree ≤ D_star) (c : ℕ) :
    (respPoly G r p).coeff c =
      ∑ ν : Fin k, ∑ d ∈ Finset.range (D_star + 1),
        respCoeffWeight G r c ν d * (p ν).coeff d := by
  have hp_expand : ∀ ν : Fin k, p ν =
      ∑ d ∈ Finset.range (D_star + 1), Polynomial.C ((p ν).coeff d) * Polynomial.X ^ d := by
    intro ν
    apply Polynomial.ext
    intro d
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hd : d < D_star + 1
    · rw [Finset.sum_eq_single d]
      · simp
      · intro b _ hb
        simp [hb.symm]
      · intro hnot
        exact False.elim (hnot (Finset.mem_range.mpr hd))
    · have hge : D_star < d := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hdeg ν).trans_lt hge), Finset.sum_eq_zero]
      intro b hb
      have hne : d ≠ b := ((Finset.mem_range.mp hb).trans_le (by omega)).ne'
      simp [hne]
  unfold respPoly
  simp only [Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun ν _ => ?_
  conv_lhs =>
    arg 2; ext l
    rw [hp_expand ν, Polynomial.sum_comp]
  simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
  simp only [Finset.mul_sum, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [respCoeffWeight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem evalPolyMat_linearMap {K : Type} [CommRing K] [Algebra ℚ K] {m k : ℕ}
    (M : Matrix (Fin m) (Fin k) ℚ[X]) (T : K →ₗ[ℚ] ℚ)
    (u : ℕ → Covers.Point K k) (n : ℕ) (i : Fin m) :
    RationalRecurrence.evalPolyMat M (fun t ν => T (u t ν)) n i =
      T (RationalRecurrence.evalPolyMat M u n i) := by
  unfold RationalRecurrence.evalPolyMat RationalRecurrence.evalScalarPoly Polynomial.sum
  rw [map_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  dsimp only
  rw [Algebra.algebraMap_self, RingHom.id_apply,
    ← Algebra.smul_def (M i ν |>.coeff l) (u (n + l) ν), T.map_smul, smul_eq_mul]

end PolynomialModeEvaluation

section TypeBModeRealization

private theorem real_poly_eq_zero_of_eval_nat_eq_zero (q : ℝ[X])
    (hq : ∀ n : ℕ, q.eval (n : ℝ) = 0) : q = 0 := by
  by_contra hne
  let S : Finset ℝ := (Finset.range (q.natDegree + 1)).image (Nat.cast : ℕ → ℝ)
  have hsub : S ⊆ q.roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨n, _, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    exact hq n
  have hcard1 : S.card = q.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hcard2 : q.roots.toFinset.card ≤ q.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)
  have hle := Finset.card_le_card hsub
  omega

private theorem isIntegral_adjoinRoot_root {ρ : ℝ}
    (h_int : IsIntegral ℤ ρ) :
    IsIntegral ℤ (AdjoinRoot.root (minpoly ℚ ρ)) := by
  refine ⟨minpoly ℤ ρ, minpoly.monic h_int, ?_⟩
  have hmap : (minpoly ℤ ρ).map (algebraMap ℤ ℚ) = minpoly ℚ ρ :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ h_int).symm
  have hev : Polynomial.eval₂ (algebraMap ℤ (AdjoinRoot (minpoly ℚ ρ)))
      (AdjoinRoot.root (minpoly ℚ ρ)) (minpoly ℤ ρ) =
      Polynomial.aeval (AdjoinRoot.root (minpoly ℚ ρ)) (minpoly ℚ ρ) := by
    rw [← hmap, Polynomial.aeval_def, Polynomial.eval₂_map]
    rfl
  rw [hev, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

private theorem adjoinRoot_trace_of_isIntegral {ρ : ℝ} (h_alg : IsAlgebraic ℚ ρ)
    (y : AdjoinRoot (minpoly ℚ ρ)) (hy : IsIntegral ℤ y) :
    ∃ z : ℤ, Algebra.trace ℚ (AdjoinRoot (minpoly ℚ ρ)) y = (z : ℚ) := by
  haveI : Fact (Irreducible (minpoly ℚ ρ)) := ⟨minpoly_rat_irreducible h_alg⟩
  haveI : Module.Finite ℚ (AdjoinRoot (minpoly ℚ ρ)) :=
    (minpoly_rat_monic h_alg).finite_adjoinRoot
  have htr : IsIntegral ℤ (Algebra.trace ℚ (AdjoinRoot (minpoly ℚ ρ)) y) :=
    Algebra.isIntegral_trace hy
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp htr
  exact ⟨z, hz.symm⟩

private theorem trace_rat_of_rho_eq_one {k D_star : ℕ}
    {ρ : ℝ} (hρ1 : ρ = 1) (h_alg : IsAlgebraic ℚ ρ)
    (G : Matrix (Fin 1) (Fin k) ℚ[X])
    (p_tilde : Fin k → (AdjoinRoot (minpoly ℚ ρ))[X])
    (hdeg_r : (respPoly G (AdjoinRoot.root (minpoly ℚ ρ)) p_tilde).natDegree ≤ D_star) :
    ∃ q_rat : ℚ[X], ∀ n : ℕ,
      RationalRecurrence.evalPolyMat G
        (fun t ν => Algebra.trace ℚ (AdjoinRoot (minpoly ℚ ρ))
          ((AdjoinRoot.root (minpoly ℚ ρ)) ^ t * (p_tilde ν).eval (t : AdjoinRoot (minpoly ℚ ρ)))) n 0 =
        q_rat.eval (n : ℚ) := by
  let f_min := minpoly ℚ ρ
  let K_ρ := AdjoinRoot f_min
  let ξ : K_ρ := AdjoinRoot.root f_min
  haveI : Fact (Irreducible f_min) := ⟨minpoly_rat_irreducible h_alg⟩
  haveI : Module.Finite ℚ K_ρ := (minpoly_rat_monic h_alg).finite_adjoinRoot
  have hf1 : f_min = Polynomial.X - 1 := by
    dsimp only [f_min]
    rw [hρ1]
    have h1 : (1 : ℝ) = algebraMap ℚ ℝ (1 : ℚ) := by simp
    rw [h1, minpoly.eq_X_sub_C]
    simp
  have hdeg1 : f_min.natDegree = 1 := by
    rw [hf1]
    exact Polynomial.natDegree_X_sub_C 1
  let pb := AdjoinRoot.powerBasis' (minpoly_rat_monic h_alg)
  have hpb_dim : pb.dim = 1 := by
    dsimp only [pb]
    rw [AdjoinRoot.powerBasis'_dim]
    exact hdeg1
  have hfin1 : Module.finrank ℚ K_ρ = 1 := by
    rw [Module.finrank_eq_card_basis pb.basis, Fintype.card_fin]
    exact hpb_dim
  have hξ1 : ξ = 1 := by
    have hroot : ξ - 1 = 0 := by
      have h0 : Polynomial.aeval ξ (Polynomial.X - 1 : ℚ[X]) = 0 := by
        rw [← hf1, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      simpa [Polynomial.aeval_sub] using h0
    exact sub_eq_zero.mp hroot
  let T_tr : K_ρ →ₗ[ℚ] ℚ := Algebra.trace ℚ K_ρ
  let q_rat : ℚ[X] := ∑ j ∈ Finset.range (D_star + 1),
    Polynomial.C (T_tr ((respPoly G ξ p_tilde).coeff j)) * Polynomial.X ^ j
  refine ⟨q_rat, fun n => ?_⟩
  have hcoeff_rat : ∀ x : K_ρ, algebraMap ℚ K_ρ (T_tr x) = x := by
    intro x
    let idx0 : Fin pb.dim := ⟨0, hpb_dim.symm ▸ Nat.zero_lt_one⟩
    have hrepr : x = algebraMap ℚ K_ρ (pb.basis.repr x idx0) := by
      have hsum := pb.basis.sum_repr x
      rw [Finset.sum_eq_single idx0] at hsum
      · have hb0 : pb.basis idx0 = 1 := by
          rw [pb.basis_eq_pow]
          simp [idx0]
        rw [hb0, Algebra.smul_def, mul_one] at hsum
        exact hsum.symm
      · intro j _ hj
        exfalso
        apply hj
        ext
        have hj_lt : j.val < 1 := hpb_dim ▸ j.isLt
        change j.val = 0
        omega
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    conv_lhs => rw [hrepr]
    dsimp only [T_tr]
    rw [Algebra.trace_algebraMap, hfin1, nsmul_eq_mul, Nat.cast_one, one_mul, ← hrepr]
  have hg_tr : RationalRecurrence.evalPolyMat G
      (fun t ν => T_tr (ξ ^ t * (p_tilde ν).eval (t : K_ρ))) n 0 =
      T_tr (ξ ^ n * (respPoly G ξ p_tilde).eval (n : K_ρ)) := by
    rw [evalPolyMat_linearMap G T_tr (fun (t : ℕ) ν => ξ ^ t * (p_tilde ν).eval (t : K_ρ)) n 0,
      evalPolyMat_mode_eq G ξ p_tilde n]
  rw [hg_tr, hξ1, one_pow, one_mul]
  have heval_eq : (respPoly G 1 p_tilde).eval (n : K_ρ) =
      algebraMap ℚ K_ρ (q_rat.eval (n : ℚ)) := by
    rw [← hξ1, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_r)]
    simp only [q_rat, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, map_sum, map_mul, map_pow, map_natCast]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hcoeff_rat]
  rw [heval_eq]
  dsimp only [T_tr]
  rw [Algebra.trace_algebraMap, hfin1, nsmul_eq_mul, Nat.cast_one, one_mul]

private theorem trace_common_grid_of_isIntegral {k D_star : ℕ}
    {ρ : ℝ} (h_alg : IsAlgebraic ℚ ρ) (h_int : IsIntegral ℤ ρ)
    (p_tilde : Fin k → (AdjoinRoot (minpoly ℚ ρ))[X])
    (hp_deg : ∀ ν, (p_tilde ν).natDegree ≤ D_star) :
    ∃ q_den : ℕ, 0 < q_den ∧
      ∀ (n : ℕ) (ν : Fin k), ∃ z : ℤ,
        Algebra.trace ℚ (AdjoinRoot (minpoly ℚ ρ))
          ((AdjoinRoot.root (minpoly ℚ ρ)) ^ n * (p_tilde ν).eval (n : AdjoinRoot (minpoly ℚ ρ))) =
          (z : ℚ) / q_den := by
  let f_min := minpoly ℚ ρ
  let K_ρ := AdjoinRoot f_min
  let ξ : K_ρ := AdjoinRoot.root f_min
  haveI : Fact (Irreducible f_min) := ⟨minpoly_rat_irreducible h_alg⟩
  haveI : Module.Finite ℚ K_ρ := (minpoly_rat_monic h_alg).finite_adjoinRoot
  have hξ_int : IsIntegral ℤ ξ := isIntegral_adjoinRoot_root h_int
  let pb := AdjoinRoot.powerBasis' (minpoly_rat_monic h_alg)
  let q_den : ℕ := ∏ ν : Fin k, ∏ c : Fin (D_star + 1), ∏ j : Fin pb.dim,
    (pb.basis.repr ((p_tilde ν).coeff c.val) j).den
  have hq_pos : 0 < q_den := by
    refine Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => ?_
    exact Rat.pos _
  refine ⟨q_den, hq_pos, fun n ν => ?_⟩
  have hdvd : ∀ (c : Fin (D_star + 1)) (j : Fin pb.dim),
      ∃ z : ℤ, (q_den : ℚ) * pb.basis.repr ((p_tilde ν).coeff c.val) j = (z : ℚ) := by
    intro c j
    let r_q := pb.basis.repr ((p_tilde ν).coeff c.val) j
    have hd1 : r_q.den ∣ ∏ j' : Fin pb.dim, (pb.basis.repr ((p_tilde ν).coeff c.val) j').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hd2 : (∏ j' : Fin pb.dim, (pb.basis.repr ((p_tilde ν).coeff c.val) j').den) ∣
        ∏ c' : Fin (D_star + 1), ∏ j' : Fin pb.dim,
          (pb.basis.repr ((p_tilde ν).coeff c'.val) j').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ c)
    have hd3 : (∏ c' : Fin (D_star + 1), ∏ j' : Fin pb.dim,
          (pb.basis.repr ((p_tilde ν).coeff c'.val) j').den) ∣ q_den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ ν)
    obtain ⟨m_q, hm_q⟩ := hd1.trans (hd2.trans hd3)
    refine ⟨r_q.num * (m_q : ℤ), ?_⟩
    have hden_ne : (r_q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.pos r_q).ne'
    have hmul_den : (r_q.den : ℚ) * r_q = (r_q.num : ℚ) := by
      conv_lhs => rhs; rw [← Rat.num_div_den r_q]
      field_simp [hden_ne]
    calc
      (q_den : ℚ) * r_q = (m_q : ℚ) * ((r_q.den : ℚ) * r_q) := by
        rw [hm_q, Nat.cast_mul]; ring
      _ = ((r_q.num * (m_q : ℤ) : ℤ) : ℚ) := by
        rw [hmul_den]; push_cast; ring
  choose z_coeff hz_coeff using hdvd
  have hmul_int : IsIntegral ℤ ((q_den : K_ρ) * (ξ ^ n * (p_tilde ν).eval (n : K_ρ))) := by
    have hpt : (p_tilde ν).eval (n : K_ρ) =
        ∑ c : Fin (D_star + 1), (p_tilde ν).coeff c.val * (n : K_ρ) ^ c.val := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hp_deg ν)),
        ← Fin.sum_univ_eq_sum_range]
    have hcoeff_sum : ∀ c : Fin (D_star + 1),
        (p_tilde ν).coeff c.val =
          ∑ j : Fin pb.dim, algebraMap ℚ K_ρ (pb.basis.repr ((p_tilde ν).coeff c.val) j) *
            ξ ^ j.val := by
      intro c
      have hrepr := (pb.basis.sum_repr ((p_tilde ν).coeff c.val)).symm
      conv_lhs => rw [hrepr]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pb.basis_eq_pow, Algebra.smul_def]
      rfl
    have h_expand : (q_den : K_ρ) * (ξ ^ n * (p_tilde ν).eval (n : K_ρ)) =
        ∑ c : Fin (D_star + 1), ∑ j : Fin pb.dim,
          algebraMap ℤ K_ρ ((n : ℤ) ^ c.val * z_coeff c j) * ξ ^ (n + j.val) := by
      rw [hpt, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hcoeff_sum c, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hq_alg : (q_den : K_ρ) * algebraMap ℚ K_ρ (pb.basis.repr ((p_tilde ν).coeff c.val) j) =
          algebraMap ℤ K_ρ (z_coeff c j) := by
        have h1 : (q_den : K_ρ) = algebraMap ℚ K_ρ (q_den : ℚ) := by simp
        rw [h1, ← map_mul, hz_coeff c j]
        simp [IsScalarTower.algebraMap_eq ℤ ℚ K_ρ]
      calc
        (q_den : K_ρ) * (ξ ^ n * (algebraMap ℚ K_ρ (pb.basis.repr ((p_tilde ν).coeff c.val) j) *
            ξ ^ j.val * (n : K_ρ) ^ c.val))
            = ((q_den : K_ρ) * algebraMap ℚ K_ρ (pb.basis.repr ((p_tilde ν).coeff c.val) j)) *
                (n : K_ρ) ^ c.val * (ξ ^ n * ξ ^ j.val) := by ring
        _ = algebraMap ℤ K_ρ (z_coeff c j) * algebraMap ℤ K_ρ ((n : ℤ) ^ c.val) *
              ξ ^ (n + j.val) := by
          rw [hq_alg, pow_add]
          simp
        _ = algebraMap ℤ K_ρ ((n : ℤ) ^ c.val * z_coeff c j) * ξ ^ (n + j.val) := by
          rw [map_mul]
          ring
    rw [h_expand]
    refine IsIntegral.sum _ fun c _ => IsIntegral.sum _ fun j _ => ?_
    exact IsIntegral.mul isIntegral_algebraMap (hξ_int.pow _)
  obtain ⟨z, hz⟩ := adjoinRoot_trace_of_isIntegral h_alg
    ((q_den : K_ρ) * (ξ ^ n * (p_tilde ν).eval (n : K_ρ))) hmul_int
  have htr_mul : (q_den : ℚ) * Algebra.trace ℚ K_ρ (ξ ^ n * (p_tilde ν).eval (n : K_ρ)) = (z : ℚ) := by
    have hsmul : (q_den : K_ρ) * (ξ ^ n * (p_tilde ν).eval (n : K_ρ)) =
        (q_den : ℚ) • (ξ ^ n * (p_tilde ν).eval (n : K_ρ)) := by
      rw [Algebra.smul_def]
      simp
    rw [hsmul, LinearMap.map_smul, smul_eq_mul] at hz
    exact hz
  refine ⟨z, ?_⟩
  have hq_ne : (q_den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  exact (eq_div_iff hq_ne).mpr (by linarith)

private theorem trace_dominance_of_approx {k t D_star : ℕ}
    {ρ : ℝ} (hρ : 0 < ρ) (h_alg : IsAlgebraic ℚ ρ)
    (h_conj : ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ ρ) = 0 → ‖z‖ ≤ ρ)
    (G : Matrix (Fin 1) (Fin k) ℚ[X]) (p : Fin k → ℝ[X])
    (hp_deg : ∀ ν, (p ν).natDegree ≤ D_star)
    (hi_ne : respPoly G ρ p ≠ 0)
    (α : Fin t → ℝ)
    (p_B : Fin t → Fin k → (AdjoinRoot (minpoly ℚ ρ))[X])
    (hp_eq_span : ∀ ν : Fin k,
      p ν = ∑ b : Fin t, Polynomial.C (α b) *
        (p_B b ν).map (AdjoinRoot.liftAlgHom (minpoly ℚ ρ) (Algebra.ofId ℚ ℝ) ρ
          (by simpa [Polynomial.aeval_def] using minpoly.aeval ℚ ρ)).toRingHom)
    (hp_B_G_deg : ∀ b : Fin t,
      (respPoly G (AdjoinRoot.root (minpoly ℚ ρ)) (p_B b)).natDegree ≤
        (respPoly G ρ p).natDegree)
    (g_b : Fin t → ℚ[X])
    {B_bound ε : ℝ} (hB_nn : 0 ≤ B_bound) (hε_pos : 0 < ε)
    [Fintype (AdjoinRoot (minpoly ℚ ρ) →ₐ[ℚ] ℂ)]
    (hB_bound_le : ∀ b (σ : AdjoinRoot (minpoly ℚ ρ) →ₐ[ℚ] ℂ) c, c < D_star + 1 →
      ‖((respPoly G (AdjoinRoot.root (minpoly ℚ ρ)) (p_B b)).map σ.toRingHom).coeff c‖ ≤ B_bound)
    (hg_b_id : ∀ b : Fin t, |Polynomial.aeval ρ (g_b b) - α b| < ε)
    (hg_b_conj : ∀ b : Fin t, ∀ z ∈ conjRoots ρ, z ≠ (ρ : ℂ) → ‖Polynomial.aeval z (g_b b)‖ < ε)
    (hε_total : ((1 + ((conjRoots ρ).card : ℝ)) * (t : ℝ) * B_bound) * ε <
      |(respPoly G ρ p).leadingCoeff| / 2) :
    ConjugateCertificate.TraceDominanceSpec ρ (respPoly G ρ p).natDegree
      (respPoly G ρ p).leadingCoeff
      (fun n => RationalRecurrence.evalPolyMat G
        (fun t_idx ν => Algebra.trace ℚ (AdjoinRoot (minpoly ℚ ρ))
          ((AdjoinRoot.root (minpoly ℚ ρ)) ^ t_idx *
            (∑ b : Fin t, Polynomial.C (AdjoinRoot.mk (minpoly ℚ ρ) (g_b b)) * p_B b ν).eval
              (t_idx : AdjoinRoot (minpoly ℚ ρ)))) n 0) := by
  classical
  let f_min := minpoly ℚ ρ
  let K_ρ := AdjoinRoot f_min
  let ξ : K_ρ := AdjoinRoot.root f_min
  haveI : Fact (Irreducible f_min) := ⟨minpoly_rat_irreducible h_alg⟩
  haveI : Module.Finite ℚ K_ρ := (minpoly_rat_monic h_alg).finite_adjoinRoot
  let ι_id : K_ρ →ₐ[ℚ] ℝ := AdjoinRoot.liftAlgHom f_min (Algebra.ofId ℚ ℝ) ρ
    (by simpa [Polynomial.aeval_def] using minpoly.aeval ℚ ρ)
  have hι_ξ : ι_id ξ = ρ := AdjoinRoot.liftAlgHom_root _ _ _ _
  let σ_id : K_ρ →ₐ[ℚ] ℂ := (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp ι_id
  have hσ_ξ : σ_id ξ = (ρ : ℂ) := by
    simp only [σ_id, AlgHom.comp_apply, hι_ξ]
    rfl
  let p_tilde : Fin k → K_ρ[X] := fun ν =>
    ∑ b : Fin t, Polynomial.C (AdjoinRoot.mk f_min (g_b b)) * p_B b ν
  let T_tr : K_ρ →ₗ[ℚ] ℚ := Algebra.trace ℚ K_ρ
  let g_i : ℕ → ℚ := fun n => RationalRecurrence.evalPolyMat G
    (fun (t_idx : ℕ) ν => T_tr (ξ ^ t_idx * (p_tilde ν).eval (t_idx : K_ρ))) n 0
  let deg_i : ℕ := (respPoly G ρ p).natDegree
  let a_i : ℝ := (respPoly G ρ p).leadingCoeff
  have ha_ne : a_i ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hi_ne
  have hdeg_i_le : deg_i ≤ D_star := respPoly_natDegree_le G ρ p hp_deg
  have hdeg_tilde : (respPoly G ξ p_tilde).natDegree ≤ deg_i := by
    dsimp only [p_tilde]
    rw [respPoly_smul_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hp_B_G_deg b)
  have hg_formula : ∀ n : ℕ, ((g_i n : ℝ) : ℂ) =
      ∑ σ : (K_ρ →ₐ[ℚ] ℂ),
        (σ ξ) ^ n * ((respPoly G ξ p_tilde).map σ.toRingHom).eval (n : ℂ) := by
    intro n
    have hg_tr : g_i n = T_tr (ξ ^ n * (respPoly G ξ p_tilde).eval (n : K_ρ)) := by
      dsimp only [g_i]
      rw [evalPolyMat_linearMap G T_tr
        (fun (t_idx : ℕ) ν => ξ ^ t_idx * (p_tilde ν).eval (t_idx : K_ρ)) n 0,
        evalPolyMat_mode_eq G ξ p_tilde n]
    have htr := algebraTrace_adjoinRoot_cast_complex h_alg
      (ξ ^ n * (respPoly G ξ p_tilde).eval (n : K_ρ))
    have hcast_eq : ((g_i n : ℝ) : ℂ) =
        ((Algebra.trace ℚ (AdjoinRoot (minpoly ℚ ρ))
          (ξ ^ n * (respPoly G ξ p_tilde).eval (n : K_ρ)) : ℚ) : ℂ) := by
      rw [hg_tr]
      push_cast
      rfl
    rw [hcast_eq, htr]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [map_mul, map_pow, AlgHom.toRingHom_eq_coe]
    congr 1
    rw [Polynomial.eval_map]
    simp only [Polynomial.eval₂_eq_sum_range, Polynomial.eval_eq_sum_range,
      RingHom.coe_coe, map_sum, map_mul, map_pow, map_natCast]
    rfl
  let OtherEmb := {σ : K_ρ →ₐ[ℚ] ℂ // σ ≠ σ_id}
  let k_conj : ℕ := Fintype.card OtherEmb
  let e_other : OtherEmb ≃ Fin k_conj := Fintype.equivFin OtherEmb
  let ι_conj : Fin k_conj → ℂ := fun s' => (e_other.symm s').1 ξ
  have hι_le : ∀ s', ‖ι_conj s'‖ ≤ ρ := by
    intro s'
    apply h_conj
    have hmem : (adjoinRootEquivConjRoots h_alg (e_other.symm s').1).1 ∈ conjRoots ρ :=
      (adjoinRootEquivConjRoots h_alg (e_other.symm s').1).2
    rw [mem_conjRoots_iff h_alg] at hmem
    exact hmem
  let c_conj : Fin k_conj → ℕ → ℂ := fun s' j =>
    ((respPoly G ξ p_tilde).map (e_other.symm s').1.toRingHom).coeff j
  have hc_conj_bound : ∀ s', ‖c_conj s' deg_i‖ ≤ (t : ℝ) * B_bound * ε := by
    intro s'
    let σ := (e_other.symm s').1
    have hσ_ne : σ ≠ σ_id := (e_other.symm s').2
    have hσ_ξ_mem : σ ξ ∈ conjRoots ρ := (adjoinRootEquivConjRoots h_alg σ).2
    have hσ_ξ_ne : σ ξ ≠ (ρ : ℂ) := by
      intro heq
      apply hσ_ne
      apply (adjoinRootEquivConjRoots h_alg).injective
      ext
      dsimp only [adjoinRootEquivConjRoots]
      change σ ξ = σ_id ξ
      rw [hσ_ξ]
      exact heq
    have hmap_sum : (respPoly G ξ p_tilde).map σ.toRingHom =
        ∑ b : Fin t, Polynomial.C (Polynomial.aeval (σ ξ) (g_b b)) *
          (respPoly G ξ (p_B b)).map σ.toRingHom := by
      dsimp only [p_tilde]
      rw [respPoly_smul_sum, Polynomial.map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_C]
      congr 2
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← AdjoinRoot.aeval_eq, Polynomial.aeval_algHom_apply]
    have hc_eq : c_conj s' deg_i = ∑ b : Fin t,
        Polynomial.aeval (σ ξ) (g_b b) *
          ((respPoly G ξ (p_B b)).map σ.toRingHom).coeff deg_i := by
      dsimp only [c_conj]
      rw [hmap_sum]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    rw [hc_eq]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ b : Fin t, ‖Polynomial.aeval (σ ξ) (g_b b) *
          ((respPoly G ξ (p_B b)).map σ.toRingHom).coeff deg_i‖
          ≤ ∑ _b : Fin t, ε * B_bound := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [norm_mul]
        exact mul_le_mul (hg_b_conj b (σ ξ) hσ_ξ_mem hσ_ξ_ne).le
          (hB_bound_le b σ deg_i (Nat.lt_succ_of_le hdeg_i_le))
          (norm_nonneg _) hε_pos.le
      _ = (t : ℝ) * B_bound * ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hresp_id_eq : (respPoly G ξ p_tilde).map σ_id.toRingHom =
      (respPoly G ρ p).map Complex.ofRealHom +
        ∑ b : Fin t, Polynomial.C ((Polynomial.aeval ρ (g_b b) - α b : ℝ) : ℂ) *
          (respPoly G ξ (p_B b)).map σ_id.toRingHom := by
    have hp_map_eq : respPoly G ρ p =
        ∑ b : Fin t, Polynomial.C (α b) * (respPoly G ξ (p_B b)).map ι_id.toRingHom := by
      have h1 : respPoly G ρ p =
          respPoly G ρ (fun ν => ∑ b : Fin t, Polynomial.C (α b) * (p_B b ν).map ι_id.toRingHom) := by
        congr 1; funext ν; exact hp_eq_span ν
      rw [h1, respPoly_smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      congr 1
      rw [respPoly_map ι_id, hι_ξ]
    have hmap_real : (respPoly G ρ p).map Complex.ofRealHom =
        ∑ b : Fin t, Polynomial.C ((α b : ℝ) : ℂ) *
          (respPoly G ξ (p_B b)).map σ_id.toRingHom := by
      rw [hp_map_eq, Polynomial.map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_map]
      rfl
    have hmap_tilde : (respPoly G ξ p_tilde).map σ_id.toRingHom =
        ∑ b : Fin t, Polynomial.C ((Polynomial.aeval ρ (g_b b) : ℝ) : ℂ) *
          (respPoly G ξ (p_B b)).map σ_id.toRingHom := by
      dsimp only [p_tilde]
      rw [respPoly_smul_sum, Polynomial.map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h_c : σ_id.toRingHom (AdjoinRoot.mk f_min (g_b b)) =
          ((Polynomial.aeval ρ (g_b b) : ℝ) : ℂ) := by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, σ_id, AlgHom.comp_apply]
        rw [← AdjoinRoot.aeval_eq, ← Polynomial.aeval_algHom_apply ι_id, hι_ξ]
        rfl
      rw [Polynomial.map_mul, Polynomial.map_C, h_c]
    rw [hmap_tilde, hmap_real, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Complex.ofReal_sub, map_sub]
    ring
  let diff_poly : ℂ[X] := ∑ b : Fin t,
    Polynomial.C ((Polynomial.aeval ρ (g_b b) - α b : ℝ) : ℂ) *
      (respPoly G ξ (p_B b)).map σ_id.toRingHom
  have hdiff_deg : diff_poly.natDegree ≤ deg_i := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_map_le.trans (hp_B_G_deg b))
  let rem_lo : ℕ → ℂ := fun j => diff_poly.coeff j + ((respPoly G ρ p).coeff j : ℂ)
  let rem : ℕ → ℂ := fun n =>
    (ρ : ℂ) ^ n * (diff_poly.coeff deg_i * (n : ℂ) ^ deg_i +
      ∑ j ∈ Finset.range deg_i, rem_lo j * (n : ℂ) ^ j)
  let err_id : ℝ := ‖diff_poly.coeff deg_i‖
  have herr_id_le : err_id ≤ (t : ℝ) * B_bound * ε := by
    dsimp only [err_id, diff_poly]
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ b : Fin t, ‖((Polynomial.aeval ρ (g_b b) - α b : ℝ) : ℂ) *
          ((respPoly G ξ (p_B b)).map σ_id.toRingHom).coeff deg_i‖
          ≤ ∑ _b : Fin t, ε * B_bound := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul (hg_b_id b).le
          (hB_bound_le b σ_id deg_i (Nat.lt_succ_of_le hdeg_i_le))
          (norm_nonneg _) hε_pos.le
      _ = (t : ℝ) * B_bound * ε := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  refine ⟨hρ, ha_ne, k_conj, err_id, ι_conj, c_conj, rem, hι_le, ?_, ?_, ?_⟩
  · have hk_le : k_conj ≤ (conjRoots ρ).card := by
      have hcard_emb : Fintype.card (K_ρ →ₐ[ℚ] ℂ) = (conjRoots ρ).card := by
        rw [Fintype.card_congr (adjoinRootEquivConjRoots h_alg), Fintype.card_coe]
      rw [← hcard_emb]
      exact Fintype.card_subtype_le _
    have hk_real : (k_conj : ℝ) ≤ ((conjRoots ρ).card : ℝ) := Nat.cast_le.mpr hk_le
    have hsum_le : err_id + ∑ s' : Fin k_conj, ‖c_conj s' deg_i‖ ≤
        ((1 + ((conjRoots ρ).card : ℝ)) * (t : ℝ) * B_bound) * ε := by
      have h1 : ∑ s' : Fin k_conj, ‖c_conj s' deg_i‖ ≤ (k_conj : ℝ) * ((t : ℝ) * B_bound * ε) := by
        calc
          ∑ s' : Fin k_conj, ‖c_conj s' deg_i‖
              ≤ ∑ _s' : Fin k_conj, (t : ℝ) * B_bound * ε :=
            Finset.sum_le_sum fun s' _ => hc_conj_bound s'
          _ = (k_conj : ℝ) * ((t : ℝ) * B_bound * ε) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have h2 : (k_conj : ℝ) * ((t : ℝ) * B_bound * ε) ≤
          ((conjRoots ρ).card : ℝ) * ((t : ℝ) * B_bound * ε) :=
        mul_le_mul_of_nonneg_right hk_real (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB_nn) hε_pos.le)
      linarith
    exact hsum_le.trans_lt hε_total
  · intro ε' hε'
    let C_lo : ℝ := ∑ j ∈ Finset.range deg_i, ‖rem_lo j‖
    obtain ⟨N0, hN0⟩ := exists_nat_gt (C_lo / ε')
    refine ⟨max N0 1, fun n hn => ?_⟩
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hnN0 : N0 ≤ n := le_trans (le_max_left _ _) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hClo : C_lo ≤ ε' * (n : ℝ) := by
      have hlt : C_lo / ε' < (n : ℝ) := hN0.trans_le (Nat.cast_le.mpr hnN0)
      exact ((div_lt_iff₀ hε').mp hlt).le.trans_eq (mul_comm _ _)
    have hlo_bound : ‖∑ j ∈ Finset.range deg_i, rem_lo j * (n : ℂ) ^ j‖ ≤
        ε' * (n : ℝ) ^ deg_i := by
      have hpow_le : ∀ j ∈ Finset.range deg_i, (n : ℝ) ^ j * (n : ℝ) ≤ (n : ℝ) ^ deg_i := by
        intro j hj
        rw [← pow_succ]
        exact pow_le_pow_right₀ h1n (Finset.mem_range.mp hj)
      have hsum_norm : ‖∑ j ∈ Finset.range deg_i, rem_lo j * (n : ℂ) ^ j‖ ≤
          ∑ j ∈ Finset.range deg_i, ‖rem_lo j‖ * (n : ℝ) ^ j := by
        refine (norm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul, norm_pow, Complex.norm_natCast]
      have hmul_n : (∑ j ∈ Finset.range deg_i, ‖rem_lo j‖ * (n : ℝ) ^ j) * (n : ℝ) ≤
          (ε' * (n : ℝ) ^ deg_i) * (n : ℝ) := by
        calc
          (∑ j ∈ Finset.range deg_i, ‖rem_lo j‖ * (n : ℝ) ^ j) * (n : ℝ)
              = ∑ j ∈ Finset.range deg_i, ‖rem_lo j‖ * ((n : ℝ) ^ j * (n : ℝ)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
          _ ≤ ∑ j ∈ Finset.range deg_i, ‖rem_lo j‖ * (n : ℝ) ^ deg_i :=
            Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hpow_le j hj) (norm_nonneg _)
          _ = C_lo * (n : ℝ) ^ deg_i := by rw [← Finset.sum_mul]
          _ ≤ (ε' * (n : ℝ)) * (n : ℝ) ^ deg_i :=
            mul_le_mul_of_nonneg_right hClo (pow_nonneg (Nat.cast_nonneg n) deg_i)
          _ = (ε' * (n : ℝ) ^ deg_i) * (n : ℝ) := by ring
      exact hsum_norm.trans (le_of_mul_le_mul_right hmul_n hn_pos)
    dsimp only [rem]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have hinner : ‖diff_poly.coeff deg_i * (n : ℂ) ^ deg_i +
        ∑ j ∈ Finset.range deg_i, rem_lo j * (n : ℂ) ^ j‖ ≤
        (err_id + ε') * (n : ℝ) ^ deg_i := by
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖diff_poly.coeff deg_i * (n : ℂ) ^ deg_i‖ = err_id * (n : ℝ) ^ deg_i := by
        rw [norm_mul, norm_pow, Complex.norm_natCast]
      rw [h1, add_mul]
      exact add_le_add le_rfl hlo_bound
    calc
      ρ ^ n * ‖diff_poly.coeff deg_i * (n : ℂ) ^ deg_i +
          ∑ j ∈ Finset.range deg_i, rem_lo j * (n : ℂ) ^ j‖
          ≤ ρ ^ n * ((err_id + ε') * (n : ℝ) ^ deg_i) :=
        mul_le_mul_of_nonneg_left hinner (pow_nonneg hρ.le n)
      _ = (err_id + ε') * ρ ^ n * (n : ℝ) ^ deg_i := by ring
  · intro n
    rw [hg_formula n]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ σ_id)]
    have hother : (∑ σ ∈ Finset.univ.erase σ_id,
        (σ ξ) ^ n * ((respPoly G ξ p_tilde).map σ.toRingHom).eval (n : ℂ)) =
        ∑ s' : Fin k_conj, (ι_conj s') ^ n *
          ∑ j ∈ Finset.range (deg_i + 1), c_conj s' j * (n : ℂ) ^ j := by
      rw [← Finset.sum_coe_sort (Finset.univ.erase σ_id)]
      let e_sub : ↥(Finset.univ.erase σ_id) ≃ OtherEmb :=
        Equiv.subtypeEquivRight fun σ => by simp
      refine Fintype.sum_equiv (e_sub.trans e_other) _ _ fun σ_sub => ?_
      dsimp only [ι_conj, c_conj, e_sub]
      rw [Equiv.trans_apply, Equiv.symm_apply_apply]
      congr 1
      have hdeg_map : ((respPoly G ξ p_tilde).map σ_sub.1.toRingHom).natDegree ≤ deg_i :=
        Polynomial.natDegree_map_le.trans hdeg_tilde
      exact Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_map) (n : ℂ)
    have hid_term : (σ_id ξ) ^ n *
        ((respPoly G ξ p_tilde).map σ_id.toRingHom).eval (n : ℂ) =
        (a_i : ℂ) * (ρ : ℂ) ^ n * (n : ℂ) ^ deg_i + rem n := by
      rw [hσ_ξ, hresp_id_eq, Polynomial.eval_add]
      have h_real_poly : ((respPoly G ρ p).map Complex.ofRealHom).eval (n : ℂ) =
          (a_i : ℂ) * (n : ℂ) ^ deg_i +
            ∑ j ∈ Finset.range deg_i, ((respPoly G ρ p).coeff j : ℂ) * (n : ℂ) ^ j := by
        rw [Polynomial.eval_map, Polynomial.eval₂_eq_sum_range]
        dsimp only [deg_i, a_i]
        rw [Finset.sum_range_succ, Polynomial.coeff_natDegree, add_comm]
        rfl
      have h_diff_poly : diff_poly.eval (n : ℂ) =
          diff_poly.coeff deg_i * (n : ℂ) ^ deg_i +
            ∑ j ∈ Finset.range deg_i, diff_poly.coeff j * (n : ℂ) ^ j := by
        rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdiff_deg),
          Finset.sum_range_succ, add_comm]
      have hdiff_eq : (∑ b : Fin t, Polynomial.C ((Polynomial.aeval ρ (g_b b) - α b : ℝ) : ℂ) *
          (respPoly G ξ (p_B b)).map σ_id.toRingHom) = diff_poly := rfl
      rw [hdiff_eq, h_real_poly, h_diff_poly]
      have hsum_add : (∑ j ∈ Finset.range deg_i,
            ((respPoly G ρ p).coeff j : ℂ) * (n : ℂ) ^ j) +
          (∑ j ∈ Finset.range deg_i, diff_poly.coeff j * (n : ℂ) ^ j) =
          ∑ j ∈ Finset.range deg_i, rem_lo j * (n : ℂ) ^ j := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [rem_lo]
        ring
      dsimp only [rem]
      calc
        (ρ : ℂ) ^ n *
            ((a_i : ℂ) * (n : ℂ) ^ deg_i +
              ∑ j ∈ Finset.range deg_i, ((respPoly G ρ p).coeff j : ℂ) * (n : ℂ) ^ j +
              (diff_poly.coeff deg_i * (n : ℂ) ^ deg_i +
                ∑ j ∈ Finset.range deg_i, diff_poly.coeff j * (n : ℂ) ^ j))
            = (ρ : ℂ) ^ n * ((a_i : ℂ) * (n : ℂ) ^ deg_i +
                diff_poly.coeff deg_i * (n : ℂ) ^ deg_i +
                ((∑ j ∈ Finset.range deg_i, ((respPoly G ρ p).coeff j : ℂ) * (n : ℂ) ^ j) +
                  ∑ j ∈ Finset.range deg_i, diff_poly.coeff j * (n : ℂ) ^ j)) := by ring
        _ = (ρ : ℂ) ^ n * ((a_i : ℂ) * (n : ℂ) ^ deg_i +
              (diff_poly.coeff deg_i * (n : ℂ) ^ deg_i +
                ∑ j ∈ Finset.range deg_i, rem_lo j * (n : ℂ) ^ j)) := by
            rw [hsum_add]
            ring
        _ = (a_i : ℂ) * (ρ : ℂ) ^ n * (n : ℂ) ^ deg_i +
              (ρ : ℂ) ^ n * (diff_poly.coeff deg_i * (n : ℂ) ^ deg_i +
                ∑ j ∈ Finset.range deg_i, rem_lo j * (n : ℂ) ^ j) := by ring
    rw [hid_term, hother]

/-- **Main Appendix A.4 Type-(b) Realization Theorem (`realize_type_b_mode`)**:
Given a rational polynomial shift operator `P_mat`, a finite family of rational test rows
`G_fam`, an algebraic rate `ρ > 0` dominating all its complex conjugates (`‖z‖ ≤ ρ`), and a
real polynomial-exponential solution `y_ρ(n) = ρ^n p(n)` of `P_mat(S) y_ρ = 0` with
`deg p ≤ D_star`, there exists a rational field-trace sequence `u_ρ : ℕ → Covers.Point ℚ k`
that:
1. Solves `evalPolyMat P_mat u_ρ = 0`;
2. Preserves every zero response `respPoly (G_fam i) ρ p = 0` identically, and for every
   nonzero response achieves `ConjugateCertificate.TraceDominanceSpec ρ deg_i a_i` (with
   exact degree `deg_i` and leading coefficient `a_i`, plus rational polynomial witness when
   `ρ = 1`) and `ConjugateCertificate.TraceOutcome ρ`;
3. Lies on a common rational grid `ℤ / q_den` whenever `ρ` is an algebraic integer. -/
theorem realize_type_b_mode {m k s D_star : ℕ}
    (P_mat : Matrix (Fin m) (Fin k) ℚ[X])
    (G_fam : Fin s → Matrix (Fin 1) (Fin k) ℚ[X])
    {ρ : ℝ} (hρ : 0 < ρ) (h_alg : IsAlgebraic ℚ ρ)
    (h_conj : ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ ρ) = 0 → ‖z‖ ≤ ρ)
    (p : Fin k → ℝ[X]) (hp_deg : ∀ ν, (p ν).natDegree ≤ D_star)
    (hp_sol : RationalRecurrence.evalPolyMat P_mat (fun n ν => ρ ^ n * (p ν).eval (n : ℝ)) = 0) :
    ∃ u_ρ : ℕ → Covers.Point ℚ k,
      RationalRecurrence.evalPolyMat P_mat u_ρ = 0 ∧
      (∀ i : Fin s,
        (respPoly (G_fam i) ρ p = 0 →
          (∀ n : ℕ, RationalRecurrence.evalPolyMat (G_fam i) u_ρ n 0 = 0) ∧
          ConjugateCertificate.TraceOutcome ρ (fun n => RationalRecurrence.evalPolyMat (G_fam i) u_ρ n 0)) ∧
        (respPoly (G_fam i) ρ p ≠ 0 →
          let deg_i := (respPoly (G_fam i) ρ p).natDegree
          let a_i := (respPoly (G_fam i) ρ p).leadingCoeff
          let g_i := fun n => RationalRecurrence.evalPolyMat (G_fam i) u_ρ n 0
          ConjugateCertificate.TraceDominanceSpec ρ deg_i a_i g_i ∧
          (ρ = 1 → ∃ q_rat : ℚ[X], ∀ n : ℕ, g_i n = q_rat.eval (n : ℚ)) ∧
          ConjugateCertificate.TraceOutcome ρ g_i)) ∧
      (IsIntegral ℤ ρ → ∃ q_den : ℕ, 0 < q_den ∧
        ∀ (n : ℕ) (ν : Fin k), ∃ z : ℤ, u_ρ n ν = (z : ℚ) / q_den) := by
  classical
  let f_min : ℚ[X] := minpoly ℚ ρ
  let K_ρ := AdjoinRoot f_min
  let ξ : K_ρ := AdjoinRoot.root f_min
  haveI : Fact (Irreducible f_min) := ⟨minpoly_rat_irreducible h_alg⟩
  haveI : Module.Finite ℚ K_ρ := (minpoly_rat_monic h_alg).finite_adjoinRoot
  let ι_id : K_ρ →ₐ[ℚ] ℝ := AdjoinRoot.liftAlgHom f_min (Algebra.ofId ℚ ℝ) ρ
    (by simpa [Polynomial.aeval_def] using minpoly.aeval ℚ ρ)
  have hι_ξ : ι_id ξ = ρ := AdjoinRoot.liftAlgHom_root _ _ _ _
  let σ_id : K_ρ →ₐ[ℚ] ℂ := (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp ι_id
  have hσ_ξ : σ_id ξ = (ρ : ℂ) := by
    simp only [σ_id, AlgHom.comp_apply, hι_ξ]
    rfl
  let P_row : Fin m → Matrix (Fin 1) (Fin k) ℚ[X] := fun r => Matrix.of (fun _ ν => P_mat r ν)
  have hP_row_eval : ∀ {F : Type} [CommRing F] [Algebra ℚ F]
      (r : Fin m) (u : ℕ → Covers.Point F k) (n : ℕ),
      RationalRecurrence.evalPolyMat (P_row r) u n 0 =
        RationalRecurrence.evalPolyMat P_mat u n r := fun _ _ _ => rfl
  have hP_resp_zero : ∀ r : Fin m, respPoly (P_row r) ρ p = 0 := by
    intro r
    apply real_poly_eq_zero_of_eval_nat_eq_zero
    intro n
    have h0 : RationalRecurrence.evalPolyMat (P_row r)
        (fun t ν => ρ ^ t * (p ν).eval (t : ℝ)) n 0 = 0 := by
      rw [hP_row_eval, hp_sol]
      rfl
    rw [evalPolyMat_mode_eq] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n hρ.ne')
  let eRow : (Fin m × Fin (D_star + 1)) ⊕ (Fin s × Fin (D_star + 1)) ≃
      Fin (m * (D_star + 1) + s * (D_star + 1)) :=
    (Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv
  let eCol : Fin k × Fin (D_star + 1) ≃ Fin (k * (D_star + 1)) := finProdFinEquiv
  let A_sys : Matrix (Fin (m * (D_star + 1) + s * (D_star + 1))) (Fin (k * (D_star + 1))) K_ρ :=
    Matrix.of fun r_idx c_idx =>
      match eRow.symm r_idx with
      | Sum.inl (r, c) =>
        respCoeffWeight (P_row r) ξ c.val (eCol.symm c_idx).1 (eCol.symm c_idx).2.val
      | Sum.inr (i, c) =>
        if (respPoly (G_fam i) ρ p).coeff c.val = 0 then
          respCoeffWeight (G_fam i) ξ c.val (eCol.symm c_idx).1 (eCol.symm c_idx).2.val
        else 0
  let x_p : Fin (k * (D_star + 1)) → ℝ := fun c_idx =>
    (p (eCol.symm c_idx).1).coeff (eCol.symm c_idx).2.val
  have hx_p : (A_sys.map ι_id.toRingHom) *ᵥ x_p = 0 := by
    ext r_idx
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, A_sys, x_p,
      Matrix.of_apply]
    have hsum_eq : (∑ c_idx : Fin (k * (D_star + 1)),
        ι_id.toRingHom (match eRow.symm r_idx with
          | Sum.inl (r, c) => respCoeffWeight (P_row r) ξ c.val (eCol.symm c_idx).1 (eCol.symm c_idx).2.val
          | Sum.inr (i, c) =>
            if (respPoly (G_fam i) ρ p).coeff c.val = 0 then
              respCoeffWeight (G_fam i) ξ c.val (eCol.symm c_idx).1 (eCol.symm c_idx).2.val
            else 0) * (p (eCol.symm c_idx).1).coeff (eCol.symm c_idx).2.val) =
        ∑ vd : Fin k × Fin (D_star + 1),
          ι_id.toRingHom (match eRow.symm r_idx with
          | Sum.inl (r, c) => respCoeffWeight (P_row r) ξ c.val vd.1 vd.2.val
          | Sum.inr (i, c) =>
            if (respPoly (G_fam i) ρ p).coeff c.val = 0 then
              respCoeffWeight (G_fam i) ξ c.val vd.1 vd.2.val
            else 0) * (p vd.1).coeff vd.2.val :=
      Fintype.sum_equiv eCol.symm _ _ fun _ => rfl
    rw [hsum_eq, Fintype.sum_prod_type]
    cases hrow : eRow.symm r_idx with
    | inl rc =>
      rcases rc with ⟨r, c⟩
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_respCoeffWeight, hι_ξ]
      have hsum : (∑ ν : Fin k, ∑ d : Fin (D_star + 1),
          respCoeffWeight (P_row r) ρ c.val ν d.val * (p ν).coeff d.val) =
          (respPoly (P_row r) ρ p).coeff c.val := by
        rw [respPoly_coeff_eq (P_row r) ρ p hp_deg]
        refine Finset.sum_congr rfl fun ν _ => ?_
        exact Fin.sum_univ_eq_sum_range
          (fun d => respCoeffWeight (P_row r) ρ c.val ν d * (p ν).coeff d) _
      rw [hsum, hP_resp_zero r, Polynomial.coeff_zero]
    | inr ic =>
      rcases ic with ⟨i, c⟩
      by_cases h0 : (respPoly (G_fam i) ρ p).coeff c.val = 0
      · simp only [h0, ↓reduceIte, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_respCoeffWeight, hι_ξ]
        have hsum : (∑ ν : Fin k, ∑ d : Fin (D_star + 1),
            respCoeffWeight (G_fam i) ρ c.val ν d.val * (p ν).coeff d.val) =
            (respPoly (G_fam i) ρ p).coeff c.val := by
          rw [respPoly_coeff_eq (G_fam i) ρ p hp_deg]
          refine Finset.sum_congr rfl fun ν _ => ?_
          exact Fin.sum_univ_eq_sum_range
            (fun d => respCoeffWeight (G_fam i) ρ c.val ν d * (p ν).coeff d) _
        rw [hsum, h0]
      · simp [h0]
  obtain ⟨t, B, α, hB_ker, hx_span⟩ := mem_real_span_of_subfield_ker ι_id.toRingHom A_sys x_p hx_p
  let p_B : Fin t → Fin k → K_ρ[X] := fun b ν =>
    ∑ d : Fin (D_star + 1), Polynomial.C (B b (eCol (ν, d))) * Polynomial.X ^ d.val
  have hp_B_deg : ∀ b ν, (p_B b ν).natDegree ≤ D_star := by
    intro b ν
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d _ => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (Polynomial.natDegree_X_pow_le d.val).trans (Nat.lt_succ_iff.mp d.isLt)
  have hp_B_coeff : ∀ b ν (d : Fin (D_star + 1)), (p_B b ν).coeff d.val = B b (eCol (ν, d)) := by
    intro b ν d
    simp only [p_B, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single d]
    · simp
    · intro d' _ hd'
      have hne : d.val ≠ d'.val := fun h => hd' (Fin.ext h.symm)
      simp [hne]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ d))
  have hp_eq_span : ∀ ν : Fin k,
      p ν = ∑ b : Fin t, Polynomial.C (α b) * (p_B b ν).map ι_id.toRingHom := by
    intro ν
    have hdeg_rhs : (∑ b : Fin t, Polynomial.C (α b) * (p_B b ν).map ι_id.toRingHom).natDegree ≤
        D_star := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
      exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_map_le.trans (hp_B_deg b ν))
    apply Polynomial.ext
    intro d
    by_cases hd : d < D_star + 1
    · let d_fin : Fin (D_star + 1) := ⟨d, hd⟩
      have hx_d := congrFun hx_span (eCol (ν, d_fin))
      simp only [x_p, Equiv.symm_apply_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hx_d
      rw [hx_d]
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_map,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hp_B_coeff b ν d_fin]
    · have hge : D_star < d := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hp_deg ν).trans_lt hge),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg_rhs.trans_lt hge)]
  have hp_B_P_zero : ∀ (b : Fin t) (r : Fin m), respPoly (P_row r) ξ (p_B b) = 0 := by
    intro b r
    apply Polynomial.ext
    intro c
    rw [Polynomial.coeff_zero]
    by_cases hc : c < D_star + 1
    · let c_fin : Fin (D_star + 1) := ⟨c, hc⟩
      have h0 := congrFun (hB_ker b) (eRow (Sum.inl (r, c_fin)))
      simp only [Matrix.mulVec, dotProduct, A_sys, Matrix.of_apply, Equiv.symm_apply_apply,
        Pi.zero_apply] at h0
      have hsum_eq : (∑ c_idx : Fin (k * (D_star + 1)),
          respCoeffWeight (P_row r) ξ c_fin.val (eCol.symm c_idx).1 (eCol.symm c_idx).2.val * B b c_idx) =
          ∑ vd : Fin k × Fin (D_star + 1),
            respCoeffWeight (P_row r) ξ c vd.1 vd.2.val * B b (eCol vd) :=
        Fintype.sum_equiv eCol.symm _ _ fun c_idx => by
          change respCoeffWeight (P_row r) ξ c (eCol.symm c_idx).1 (eCol.symm c_idx).2.val * B b c_idx = _
          rw [eCol.apply_symm_apply]
      rw [hsum_eq, Fintype.sum_prod_type] at h0
      rw [respPoly_coeff_eq (P_row r) ξ (p_B b) (hp_B_deg b) c, ← h0]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hp_B_coeff b ν d]
    · have hge : D_star < c := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((respPoly_natDegree_le (P_row r) ξ (p_B b) (hp_B_deg b)).trans_lt hge)
  have hp_B_G_coeff : ∀ (b : Fin t) (i : Fin s) (c : ℕ),
      (respPoly (G_fam i) ρ p).coeff c = 0 →
      (respPoly (G_fam i) ξ (p_B b)).coeff c = 0 := by
    intro b i c hc0
    by_cases hc : c < D_star + 1
    · let c_fin : Fin (D_star + 1) := ⟨c, hc⟩
      have h0 := congrFun (hB_ker b) (eRow (Sum.inr (i, c_fin)))
      simp only [Matrix.mulVec, dotProduct, A_sys, Matrix.of_apply, Equiv.symm_apply_apply,
        Pi.zero_apply] at h0
      dsimp only [c_fin] at h0
      simp only [hc0, ↓reduceIte] at h0
      have hsum_eq : (∑ c_idx : Fin (k * (D_star + 1)),
          respCoeffWeight (G_fam i) ξ c (eCol.symm c_idx).1 (eCol.symm c_idx).2.val * B b c_idx) =
          ∑ vd : Fin k × Fin (D_star + 1),
            respCoeffWeight (G_fam i) ξ c vd.1 vd.2.val * B b (eCol vd) :=
        Fintype.sum_equiv eCol.symm _ _ fun c_idx => by
          rw [eCol.apply_symm_apply]
      rw [hsum_eq, Fintype.sum_prod_type] at h0
      rw [respPoly_coeff_eq (G_fam i) ξ (p_B b) (hp_B_deg b) c, ← h0]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [hp_B_coeff b ν d]
    · have hge : D_star < c := by omega
      exact Polynomial.coeff_eq_zero_of_natDegree_lt
        ((respPoly_natDegree_le (G_fam i) ξ (p_B b) (hp_B_deg b)).trans_lt hge)
  have hp_B_G_zero : ∀ i : Fin s, respPoly (G_fam i) ρ p = 0 →
      ∀ b : Fin t, respPoly (G_fam i) ξ (p_B b) = 0 := by
    intro i hi b
    apply Polynomial.ext
    intro c
    rw [Polynomial.coeff_zero]
    exact hp_B_G_coeff b i c (by rw [hi, Polynomial.coeff_zero])
  have hp_B_G_deg : ∀ i : Fin s, respPoly (G_fam i) ρ p ≠ 0 →
      ∀ b : Fin t, (respPoly (G_fam i) ξ (p_B b)).natDegree ≤ (respPoly (G_fam i) ρ p).natDegree := by
    intro i _ b
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro c hc
    exact hp_B_G_coeff b i c (Polynomial.coeff_eq_zero_of_natDegree_lt hc)
  let I_nz : Finset (Fin s) := Finset.univ.filter fun i => respPoly (G_fam i) ρ p ≠ 0
  let a_min : ℝ :=
    if hI : I_nz.Nonempty then
      I_nz.inf' hI (fun i => |(respPoly (G_fam i) ρ p).leadingCoeff|)
    else 1
  have ha_min_pos : 0 < a_min := by
    by_cases hI : I_nz.Nonempty
    · simp only [a_min, dif_pos hI, Finset.lt_inf'_iff]
      intro i hi
      rw [Finset.mem_filter] at hi
      exact abs_pos.mpr (Polynomial.leadingCoeff_ne_zero.mpr hi.2)
    · simp [a_min, hI]
  letI : Fintype (K_ρ →ₐ[ℚ] ℂ) :=
    Fintype.ofEquiv (conjRoots ρ) (adjoinRootEquivConjRoots h_alg).symm
  let d_K : ℕ := (conjRoots ρ).card
  let B_bound : ℝ := 1 + ∑ i : Fin s, ∑ b : Fin t, ∑ σ : (K_ρ →ₐ[ℚ] ℂ),
    ∑ c ∈ Finset.range (D_star + 1),
      ‖((respPoly (G_fam i) ξ (p_B b)).map σ.toRingHom).coeff c‖
  have hB_ge_one : 1 ≤ B_bound := by
    have hnn : 0 ≤ ∑ i : Fin s, ∑ b : Fin t, ∑ σ : (K_ρ →ₐ[ℚ] ℂ),
        ∑ c ∈ Finset.range (D_star + 1),
          ‖((respPoly (G_fam i) ξ (p_B b)).map σ.toRingHom).coeff c‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  have hB_bound_le : ∀ i b (σ : K_ρ →ₐ[ℚ] ℂ) c, c < D_star + 1 →
      ‖((respPoly (G_fam i) ξ (p_B b)).map σ.toRingHom).coeff c‖ ≤ B_bound := by
    intro i b σ c hc
    have h1 : ‖((respPoly (G_fam i) ξ (p_B b)).map σ.toRingHom).coeff c‖ ≤
        ∑ c' ∈ Finset.range (D_star + 1),
          ‖((respPoly (G_fam i) ξ (p_B b)).map σ.toRingHom).coeff c'‖ :=
      Finset.single_le_sum (f := fun c' => ‖((respPoly (G_fam i) ξ (p_B b)).map σ.toRingHom).coeff c'‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hc)
    have h2 : (∑ c' ∈ Finset.range (D_star + 1),
          ‖((respPoly (G_fam i) ξ (p_B b)).map σ.toRingHom).coeff c'‖) ≤
        ∑ σ' : (K_ρ →ₐ[ℚ] ℂ), ∑ c' ∈ Finset.range (D_star + 1),
          ‖((respPoly (G_fam i) ξ (p_B b)).map σ'.toRingHom).coeff c'‖ :=
      Finset.single_le_sum (f := fun σ' : (K_ρ →ₐ[ℚ] ℂ) => ∑ c' ∈ Finset.range (D_star + 1),
          ‖((respPoly (G_fam i) ξ (p_B b)).map σ'.toRingHom).coeff c'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ σ)
    have h3 : (∑ σ' : (K_ρ →ₐ[ℚ] ℂ), ∑ c' ∈ Finset.range (D_star + 1),
          ‖((respPoly (G_fam i) ξ (p_B b)).map σ'.toRingHom).coeff c'‖) ≤
        ∑ b' : Fin t, ∑ σ' : (K_ρ →ₐ[ℚ] ℂ), ∑ c' ∈ Finset.range (D_star + 1),
          ‖((respPoly (G_fam i) ξ (p_B b')).map σ'.toRingHom).coeff c'‖ :=
      Finset.single_le_sum (f := fun b' : Fin t => ∑ σ' : (K_ρ →ₐ[ℚ] ℂ),
          ∑ c' ∈ Finset.range (D_star + 1),
            ‖((respPoly (G_fam i) ξ (p_B b')).map σ'.toRingHom).coeff c'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ b)
    have h4 : (∑ b' : Fin t, ∑ σ' : (K_ρ →ₐ[ℚ] ℂ), ∑ c' ∈ Finset.range (D_star + 1),
          ‖((respPoly (G_fam i) ξ (p_B b')).map σ'.toRingHom).coeff c'‖) ≤
        ∑ i' : Fin s, ∑ b' : Fin t, ∑ σ' : (K_ρ →ₐ[ℚ] ℂ), ∑ c' ∈ Finset.range (D_star + 1),
          ‖((respPoly (G_fam i') ξ (p_B b')).map σ'.toRingHom).coeff c'‖ :=
      Finset.single_le_sum (f := fun i' : Fin s => ∑ b' : Fin t, ∑ σ' : (K_ρ →ₐ[ℚ] ℂ),
          ∑ c' ∈ Finset.range (D_star + 1),
            ‖((respPoly (G_fam i') ξ (p_B b')).map σ'.toRingHom).coeff c'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
        (Finset.mem_univ i)
    linarith
  let denom : ℝ := (1 + (d_K : ℝ)) * (t : ℝ) * B_bound + 1
  have hdenom_pos : 0 < denom := by positivity
  let ε : ℝ := (a_min / 4) / denom
  have hε_pos : 0 < ε := div_pos (by linarith) hdenom_pos
  have hε_total : ((1 + (d_K : ℝ)) * (t : ℝ) * B_bound) * ε < a_min / 2 := by
    have hlt1 : ((1 + (d_K : ℝ)) * (t : ℝ) * B_bound) / denom < 1 := by
      rw [div_lt_one hdenom_pos]
      linarith
    calc
      ((1 + (d_K : ℝ)) * (t : ℝ) * B_bound) * ε
          = (a_min / 4) * (((1 + (d_K : ℝ)) * (t : ℝ) * B_bound) / denom) := by
        dsimp only [ε]; ring
      _ ≤ (a_min / 4) * 1 := mul_le_mul_of_nonneg_left hlt1.le (by linarith)
      _ < a_min / 2 := by linarith
  have hg_exists : ∀ b : Fin t, ∃ g : ℚ[X], g.natDegree < f_min.natDegree ∧
      |Polynomial.aeval ρ g - α b| < ε ∧
      ∀ z ∈ conjRoots ρ, z ≠ (ρ : ℂ) → ‖Polynomial.aeval z g‖ < ε :=
    fun b => approx_at_id_small_at_conjugates h_alg (α b) ε hε_pos
  choose g_b hg_b_deg hg_b_id hg_b_conj using hg_exists
  let p_tilde : Fin k → K_ρ[X] := fun ν =>
    ∑ b : Fin t, Polynomial.C (AdjoinRoot.mk f_min (g_b b)) * p_B b ν
  have hp_tilde_deg : ∀ ν, (p_tilde ν).natDegree ≤ D_star := by
    intro ν
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    exact (Polynomial.natDegree_C_mul_le _ _).trans (hp_B_deg b ν)
  let u_K : ℕ → Covers.Point K_ρ k := fun n ν => ξ ^ n * (p_tilde ν).eval (n : K_ρ)
  let T_tr : K_ρ →ₗ[ℚ] ℚ := Algebra.trace ℚ K_ρ
  let u_ρ : ℕ → Covers.Point ℚ k := fun n ν => T_tr (u_K n ν)
  refine ⟨u_ρ, ?_, ?_, ?_⟩
  · ext n r
    rw [← hP_row_eval r u_ρ n, evalPolyMat_linearMap (P_row r) T_tr u_K n 0]
    have hu_eq : u_K = fun (t_idx : ℕ) ν => ξ ^ t_idx * (p_tilde ν).eval (t_idx : K_ρ) := rfl
    rw [hu_eq, evalPolyMat_mode_eq (P_row r) ξ p_tilde n]
    have hresp0 : respPoly (P_row r) ξ p_tilde = 0 := by
      dsimp only [p_tilde]
      rw [respPoly_smul_sum]
      exact Finset.sum_eq_zero fun b _ => by rw [hp_B_P_zero b r, mul_zero]
    simp [hresp0]
  · intro i
    refine ⟨?_, ?_⟩
    · intro hi0
      have hresp0 : respPoly (G_fam i) ξ p_tilde = 0 := by
        dsimp only [p_tilde]
        rw [respPoly_smul_sum]
        exact Finset.sum_eq_zero fun b _ => by rw [hp_B_G_zero i hi0 b, mul_zero]
      have hg0 : ∀ n : ℕ, RationalRecurrence.evalPolyMat (G_fam i) u_ρ n 0 = 0 := by
        intro n
        rw [evalPolyMat_linearMap (G_fam i) T_tr u_K n 0]
        have hu_eq : u_K = fun (t_idx : ℕ) ν => ξ ^ t_idx * (p_tilde ν).eval (t_idx : K_ρ) := rfl
        rw [hu_eq, evalPolyMat_mode_eq (G_fam i) ξ p_tilde n, hresp0]
        simp
      exact ⟨hg0, TraceOutcome.zero hg0⟩
    · intro hi_ne
      let deg_i : ℕ := (respPoly (G_fam i) ρ p).natDegree
      let a_i : ℝ := (respPoly (G_fam i) ρ p).leadingCoeff
      let g_i : ℕ → ℚ := fun n => RationalRecurrence.evalPolyMat (G_fam i) u_ρ n 0
      have ha_ne : a_i ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hi_ne
      have ha_min_le : a_min ≤ |a_i| := by
        have hi_mem : i ∈ I_nz := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_ne⟩
        have hI : I_nz.Nonempty := ⟨i, hi_mem⟩
        simp only [a_min, dif_pos hI]
        exact Finset.inf'_le _ hi_mem
      have hdeg_i_le : deg_i ≤ D_star := respPoly_natDegree_le (G_fam i) ρ p hp_deg
      have hdeg_tilde : (respPoly (G_fam i) ξ p_tilde).natDegree ≤ deg_i := by
        dsimp only [p_tilde]
        rw [respPoly_smul_sum]
        refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
        exact (Polynomial.natDegree_C_mul_le _ _).trans (hp_B_G_deg i hi_ne b)
      have hspec : ConjugateCertificate.TraceDominanceSpec ρ deg_i a_i g_i := by
        have hε_i : ((1 + ((conjRoots ρ).card : ℝ)) * (t : ℝ) * B_bound) * ε < |a_i| / 2 :=
          hε_total.trans_le (by linarith)
        exact trace_dominance_of_approx hρ h_alg h_conj (G_fam i) p hp_deg hi_ne α p_B
          hp_eq_span (hp_B_G_deg i hi_ne) g_b (by linarith) hε_pos (hB_bound_le i) hg_b_id hg_b_conj hε_i
      have hrat_one : ρ = 1 → ∃ q_rat : ℚ[X], ∀ n : ℕ, g_i n = q_rat.eval (n : ℚ) := by
        intro hρ1
        exact trace_rat_of_rho_eq_one hρ1 h_alg (G_fam i) p_tilde (hdeg_tilde.trans hdeg_i_le)
      exact ⟨hspec, hrat_one, TraceOutcome.dom deg_i a_i ha_ne hspec hrat_one⟩
  · intro h_int
    exact trace_common_grid_of_isIntegral h_alg h_int p_tilde hp_tilde_deg

end TypeBModeRealization

end

end SLC.Routes.FieldTraceRealization
