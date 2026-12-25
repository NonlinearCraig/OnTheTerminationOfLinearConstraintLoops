import SLC.Routes.RationalRecurrence
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Projection
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-!
# Block Companion Matrix and Invertible Rational Cyclic Orbit Subspace

This module formalizes Appendix A.2 (lines 280–294) and Appendix A.3 (lines 326–335)
of `field-certificates.tex`:

1. **Scale-pencil projection with positive degree (`pencil_projection_with_scale`)**:
   Any rational degree-1 pencil `P_mat = PencilBasis.pencil A_mat B_mat` with a scale
   row `(0, ..., X - 1, ..., 0)` admits a recurrence projection `(R, Z, δ)` with `δ ≠ 0`,
   vanishing `(1 - R) t_τ j = 0`, degree bounds `≤ m + 1` and `δ.natDegree ≤ order P_mat`,
   and `1 ≤ δ.natDegree` whenever a rational solution has `u 0 t_τ ≠ 0`.
2. **Stacked state operator `stateStack` and rational block companion matrix `companionMat`**:
   For `l₀ = δ.natDegree ≥ 1`, `stateStack R l₀` stacks `X^s • R` (`s < l₀`) into an
   `(l₀ * k) × k` polynomial matrix, and `companionMat δ k l₀` is the `(l₀ * k) × (l₀ * k)`
   rational block companion matrix of `δ`. We prove `stateStack_deg`, `stateStack_step`,
   `stateStack_pow`, `stateStack_zero_iff`, and `stateStack_mode_annihilate`.
3. **Invertible rational cyclic orbit subspace extraction (`extract_cyclic_orbit`)**:
   For any `C : Matrix (Fin h) (Fin h) ℚ` and `a₀ : Fin h → ℚ`, extracts a stabilization
   tail `N_nil ≤ h` and an invertible cyclic rational subspace `W` of dimension `d_W ≤ h`
   with left-inverse projection `P_W * I_W = 1`, intertwining `C * I_W = I_W * M_W`,
   `M_W.det ≠ 0`, cyclic orbit spanning `⊤`, and algebraic integrality of every complex
   eigenvalue of `M_W` when the `C`-orbit of `a₀` lies on a common rational grid.
-/

namespace SLC.Routes.CompanionOrbit

open Finset Matrix Polynomial
open SLC.Covers SLC.RecurrenceProjection SLC.PencilBasis SLC.Routes.RationalRecurrence

noncomputable section

section ScalePencilProjection

/-- Projection + positive degree on rational degree-1 pencils having a scale row
`(0, ..., X - 1, ..., 0)` at row `i_τ`, column `t_τ`. -/
theorem pencil_projection_with_scale {m k : ℕ}
    (A_mat B_mat : Matrix (Fin m) (Fin k) ℚ)
    (i_τ : Fin m) (t_τ : Fin k)
    (hscale : ∀ j : Fin k,
      PencilBasis.pencil A_mat B_mat i_τ j = if j = t_τ then Polynomial.X - 1 else 0) :
    let P_mat := PencilBasis.pencil A_mat B_mat
    ∃ (R : Matrix (Fin k) (Fin k) ℚ[X]) (Z : Matrix (Fin k) (Fin m) ℚ[X]) (δ : ℚ[X]),
      RecurrenceProjection.Projects P_mat R Z δ ∧
      δ ≠ 0 ∧
      (∀ j : Fin k, (1 - R) t_τ j = 0) ∧
      (∀ i j, (R i j).natDegree ≤ m + 1) ∧
      (∀ i j, ((1 - R) i j).natDegree ≤ m + 1) ∧
      δ.natDegree ≤ RecurrenceProjection.order P_mat ∧
      ((∃ u : ℕ → Covers.Point ℚ k,
        RationalRecurrence.evalPolyMat P_mat u = 0 ∧ u 0 t_τ ≠ 0) →
        1 ≤ δ.natDegree) := by
  dsimp only
  let P_mat := PencilBasis.pencil A_mat B_mat
  obtain ⟨J, I, hδ_ne⟩ := RationalRecurrence.exists_nonzero_minor A_mat B_mat
  obtain ⟨R, Z, hproj, hRdeg, _, hδdeg⟩ := RecurrenceProjection.for_minor A_mat B_mat J I
  let δ := (P_mat.submatrix J I).det
  have hFrow : ∀ j : Fin k, (1 - R) t_τ j = 0 :=
    fun j => hproj.scale i_τ t_τ hscale j
  have hFdeg : ∀ i j, ((1 - R) i j).natDegree ≤ m + 1 := by
    intro i j
    refine (natDegree_sub_le _ _).trans (max_le ?_ (hRdeg i j))
    rw [Matrix.one_apply]
    split <;> simp
  refine ⟨R, Z, δ, hproj, hδ_ne, hFrow, hRdeg, hFdeg, hδdeg, ?_⟩
  rintro ⟨u, hu_zero, hu0⟩
  by_contra hdeg_lt
  have hdeg0 : δ.natDegree = 0 := by omega
  have hδC : δ = Polynomial.C (δ.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
  have hc0 : δ.coeff 0 ≠ 0 := by
    intro hc
    apply hδ_ne
    change δ = 0
    rw [hδC, hc, map_zero]
  have hu_const : ∀ n : ℕ, u n t_τ = u 0 t_τ := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have e := congrFun (congrFun hu_zero n) i_τ
      change RationalRecurrence.evalPolyMat P_mat u n i_τ = 0 at e
      have hrow : RationalRecurrence.evalPolyMat P_mat u n i_τ = u (n + 1) t_τ - u n t_τ := by
        unfold RationalRecurrence.evalPolyMat
        have hterm : ∀ j : Fin k,
            RationalRecurrence.evalScalarPoly (P_mat i_τ j) (fun t => u t j) n =
              if j = t_τ then u (n + 1) t_τ - u n t_τ else 0 := by
          intro j
          rw [show P_mat i_τ j = if j = t_τ then Polynomial.X - 1 else 0 from hscale j]
          split_ifs with hjt
          · subst hjt
            rw [evalScalarPoly_sub, evalScalarPoly_X, evalScalarPoly_one]
          · simp
        simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hrow, sub_eq_zero] at e
      exact e.trans ih
  let w : ℕ → Covers.Point ℚ k := RationalRecurrence.evalPolyMat R u
  have hF_eval : ∀ n : ℕ, RationalRecurrence.evalPolyMat (1 - R) u n t_τ = 0 := by
    intro n
    unfold RationalRecurrence.evalPolyMat
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hFrow j, evalScalarPoly_zero]
  have hw_eq : ∀ n : ℕ, w n t_τ = u 0 t_τ := by
    intro n
    have hsum : RationalRecurrence.evalPolyMat R u + RationalRecurrence.evalPolyMat (1 - R) u = u := by
      rw [← evalPolyMat_add, add_sub_cancel, evalPolyMat_one]
    have e := congrFun (congrFun hsum n) t_τ
    change w n t_τ + RationalRecurrence.evalPolyMat (1 - R) u n t_τ = u n t_τ at e
    rw [hF_eval n, add_zero] at e
    exact e.trans (hu_const n)
  have hδw : evalScalarPoly δ (fun t => w t t_τ) 0 = 0 := by
    rw [← evalPolyMat_smul]
    change RationalRecurrence.evalPolyMat (δ • R) u 0 t_τ = 0
    rw [hproj.factor, evalPolyMat_mul, hu_zero, evalPolyMat_fun_zero]
    rfl
  rw [hδC, evalScalarPoly_C, Algebra.algebraMap_self, RingHom.id_apply, hw_eq 0] at hδw
  exact (mul_ne_zero hc0 hu0) hδw

end ScalePencilProjection

section StateStackAndCompanion

/-- Stacked state polynomial operator `\mathcal{E}(z)` of size `(l₀ * k) × k`:
block row `s : Fin l₀` has row `ν : Fin k` equal to `X ^ s.val • R ν`. -/
def stateStack {k : ℕ} (R : Matrix (Fin k) (Fin k) ℚ[X]) (l₀ : ℕ) :
    Matrix (Fin (l₀ * k)) (Fin k) ℚ[X] :=
  Matrix.of fun idx j =>
    let p := finProdFinEquiv.symm idx
    Polynomial.X ^ p.1.val * R p.2 j

/-- Rational block companion matrix `C` of size `(l₀ * k) × (l₀ * k)` associated to `δ`. -/
def companionMat (δ : ℚ[X]) (k l₀ : ℕ) :
    Matrix (Fin (l₀ * k)) (Fin (l₀ * k)) ℚ :=
  Matrix.of fun row col =>
    let (s, ν) := finProdFinEquiv.symm row
    let (t, μ) := finProdFinEquiv.symm col
    if s.val + 1 < l₀ then
      if t.val = s.val + 1 ∧ μ = ν then 1 else 0
    else
      if μ = ν then -δ.coeff t.val / δ.coeff l₀ else 0

@[simp]
theorem companionMat_apply (δ : ℚ[X]) (k l₀ : ℕ) (s t : Fin l₀) (ν μ : Fin k) :
    companionMat δ k l₀ (finProdFinEquiv (s, ν)) (finProdFinEquiv (t, μ)) =
      if s.val + 1 < l₀ then
        if t.val = s.val + 1 ∧ μ = ν then 1 else 0
      else
        if μ = ν then -δ.coeff t.val / δ.coeff l₀ else 0 := by
  unfold companionMat
  rw [Matrix.of_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

@[simp]
theorem evalPolyMat_stateStack {K : Type} [Field K] [Algebra ℚ K] {k l₀ : ℕ}
    (R : Matrix (Fin k) (Fin k) ℚ[X]) (v : ℕ → Covers.Point K k) (n : ℕ)
    (s : Fin l₀) (ν : Fin k) :
    RationalRecurrence.evalPolyMat (stateStack R l₀) v n (finProdFinEquiv (s, ν)) =
      RationalRecurrence.evalPolyMat R v (n + s.val) ν := by
  unfold RationalRecurrence.evalPolyMat stateStack
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Matrix.of_apply, Equiv.symm_apply_apply]
  rw [evalScalarPoly_mul]
  have hXpow : ∀ (r : ℕ) (f : ℕ → K) (t : ℕ),
      evalScalarPoly (Polynomial.X ^ r) f t = f (t + r) := by
    intro r
    induction r with
    | zero => intro f t; simp
    | succ r ihr =>
      intro f t
      rw [pow_succ, evalScalarPoly_mul, ihr, evalScalarPoly_X, add_assoc]
  exact hXpow s.val (evalScalarPoly (R ν j) (fun t => v t j)) n

theorem stateStack_deg {k l₀ D_R : ℕ} {R : Matrix (Fin k) (Fin k) ℚ[X]}
    (hR : ∀ i j, (R i j).natDegree ≤ D_R) :
    ∀ idx j, (stateStack R l₀ idx j).natDegree ≤ D_R + l₀ := by
  intro idx j
  unfold stateStack
  rw [Matrix.of_apply]
  dsimp only
  refine natDegree_mul_le.trans ?_
  have hX : (Polynomial.X ^ (finProdFinEquiv.symm idx).1.val : ℚ[X]).natDegree ≤ l₀ := by
    rw [natDegree_X_pow]
    exact (finProdFinEquiv.symm idx).1.isLt.le
  have hR' : (R (finProdFinEquiv.symm idx).2 j).natDegree ≤ D_R :=
    hR (finProdFinEquiv.symm idx).2 j
  omega

theorem stateStack_step {K : Type} [Field K] [Algebra ℚ K] {m k l₀ : ℕ}
    {P_mat : Matrix (Fin m) (Fin k) ℚ[X]}
    {R : Matrix (Fin k) (Fin k) ℚ[X]} {Z : Matrix (Fin k) (Fin m) ℚ[X]} {δ : ℚ[X]}
    (hproj : RecurrenceProjection.Projects P_mat R Z δ) (hδ : δ ≠ 0)
    (hl₀_eq : l₀ = δ.natDegree) (_hl₀ : 1 ≤ l₀)
    {v : ℕ → Covers.Point K k} (hv : RationalRecurrence.evalPolyMat P_mat v = 0)
    (n : ℕ) :
    RationalRecurrence.evalPolyMat (stateStack R l₀) v (n + 1) =
      (companionMat δ k l₀).map (algebraMap ℚ K) *ᵥ
        RationalRecurrence.evalPolyMat (stateStack R l₀) v n := by
  let C_K := (companionMat δ k l₀).map (algebraMap ℚ K)
  let a := RationalRecurrence.evalPolyMat (stateStack R l₀) v
  let w := RationalRecurrence.evalPolyMat R v
  funext idx
  obtain ⟨⟨s, ν⟩, rfl⟩ := finProdFinEquiv.surjective idx
  change a (n + 1) (finProdFinEquiv (s, ν)) = (C_K *ᵥ a n) (finProdFinEquiv (s, ν))
  have ha_eval : ∀ r (t : Fin l₀) (μ : Fin k),
      a r (finProdFinEquiv (t, μ)) = w (r + t.val) μ :=
    fun r t μ => evalPolyMat_stateStack R v r t μ
  rw [ha_eval (n + 1) s ν, Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  by_cases hs : s.val + 1 < l₀
  · let s1 : Fin l₀ := ⟨s.val + 1, hs⟩
    have hterm : ∀ (t : Fin l₀) (μ : Fin k),
        C_K (finProdFinEquiv (s, ν)) (finProdFinEquiv (t, μ)) *
          a n (finProdFinEquiv (t, μ)) =
        if t = s1 ∧ μ = ν then w (n + t.val) μ else 0 := by
      intro t μ
      rw [ha_eval n t μ]
      simp only [C_K, Matrix.map_apply, companionMat_apply, if_pos hs]
      have htv : t.val = s.val + 1 ↔ t = s1 :=
        ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      simp only [htv]
      by_cases hcond : t = s1 ∧ μ = ν
      · simp [hcond]
      · simp [hcond]
    simp_rw [hterm]
    have hsum1 : ∀ t : Fin l₀,
        (∑ μ : Fin k, if t = s1 ∧ μ = ν then w (n + t.val) μ else 0) =
        if t = s1 then w (n + t.val) ν else 0 := by
      intro t
      by_cases ht : t = s1 <;> simp [ht]
    simp_rw [hsum1]
    have hsum2 : (∑ t : Fin l₀, if t = s1 then w (n + t.val) ν else 0) = w (n + s1.val) ν := by
      simp
    rw [hsum2]
    congr 1
    dsimp [s1]
    omega
  · have hsl : s.val + 1 = l₀ := by
      have := s.isLt
      omega
    have hterm : ∀ (t : Fin l₀) (μ : Fin k),
        C_K (finProdFinEquiv (s, ν)) (finProdFinEquiv (t, μ)) *
          a n (finProdFinEquiv (t, μ)) =
        if μ = ν then algebraMap ℚ K (-δ.coeff t.val / δ.coeff l₀) * w (n + t.val) μ else 0 := by
      intro t μ
      rw [ha_eval n t μ]
      simp only [C_K, Matrix.map_apply, companionMat_apply, if_neg hs]
      by_cases hμ : μ = ν <;> simp [hμ]
    simp_rw [hterm]
    have hsum_μ : ∀ t : Fin l₀,
        (∑ μ : Fin k,
          if μ = ν then algebraMap ℚ K (-δ.coeff t.val / δ.coeff l₀) * w (n + t.val) μ else 0) =
        algebraMap ℚ K (-δ.coeff t.val / δ.coeff l₀) * w (n + t.val) ν := by
      intro t
      simp
    simp_rw [hsum_μ]
    have hδ_ann : evalScalarPoly δ (fun r => w r ν) n = 0 := by
      rw [← evalPolyMat_smul, hproj.factor, evalPolyMat_mul, hv, evalPolyMat_fun_zero]
      rfl
    have hδ_lt : δ.natDegree < l₀ + 1 := by omega
    rw [evalScalarPoly_eq_sum_range δ hδ_lt, Finset.sum_range_succ] at hδ_ann
    rw [← Fin.sum_univ_eq_sum_range] at hδ_ann
    have hlead_rat : δ.coeff l₀ ≠ 0 := by
      rw [hl₀_eq]
      exact Polynomial.leadingCoeff_ne_zero.mpr hδ
    have hlead : algebraMap ℚ K (δ.coeff l₀) ≠ 0 := by
      intro h
      apply hlead_rat
      exact (algebraMap ℚ K).injective (h.trans (map_zero _).symm)
    have hsol : w (n + l₀) ν =
        ∑ t : Fin l₀, algebraMap ℚ K (-δ.coeff t.val / δ.coeff l₀) * w (n + t.val) ν := by
      have hdiv : algebraMap ℚ K (δ.coeff l₀) * w (n + l₀) ν =
          ∑ t : Fin l₀, -(algebraMap ℚ K (δ.coeff t.val) * w (n + t.val) ν) := by
        rw [Finset.sum_neg_distrib]
        exact eq_neg_of_add_eq_zero_right hδ_ann
      have hmul := congrArg (fun x => (algebraMap ℚ K (δ.coeff l₀))⁻¹ * x) hdiv
      rw [← mul_assoc, inv_mul_cancel₀ hlead, one_mul, Finset.mul_sum] at hmul
      rw [hmul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [map_div₀, map_neg]
      ring
    rw [show n + 1 + s.val = n + l₀ by omega, hsol]

theorem stateStack_pow {K : Type} [Field K] [Algebra ℚ K] {m k l₀ : ℕ}
    {P_mat : Matrix (Fin m) (Fin k) ℚ[X]}
    {R : Matrix (Fin k) (Fin k) ℚ[X]} {Z : Matrix (Fin k) (Fin m) ℚ[X]} {δ : ℚ[X]}
    (hproj : RecurrenceProjection.Projects P_mat R Z δ) (hδ : δ ≠ 0)
    (hl₀_eq : l₀ = δ.natDegree) (hl₀ : 1 ≤ l₀)
    {v : ℕ → Covers.Point K k} (hv : RationalRecurrence.evalPolyMat P_mat v = 0)
    (n : ℕ) :
    RationalRecurrence.evalPolyMat (stateStack R l₀) v n =
      ((companionMat δ k l₀).map (algebraMap ℚ K) ^ n) *ᵥ
        RationalRecurrence.evalPolyMat (stateStack R l₀) v 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [stateStack_step hproj hδ hl₀_eq hl₀ hv n, ih, Matrix.mulVec_mulVec, ← pow_succ']

theorem stateStack_zero_iff {K : Type} [Field K] [Algebra ℚ K] {m k l₀ : ℕ}
    {P_mat : Matrix (Fin m) (Fin k) ℚ[X]}
    {R : Matrix (Fin k) (Fin k) ℚ[X]} {Z : Matrix (Fin k) (Fin m) ℚ[X]} {δ : ℚ[X]}
    (hproj : RecurrenceProjection.Projects P_mat R Z δ) (hδ : δ ≠ 0)
    (hl₀_eq : l₀ = δ.natDegree) (hl₀ : 1 ≤ l₀)
    {v : ℕ → Covers.Point K k} (hv : RationalRecurrence.evalPolyMat P_mat v = 0) :
    RationalRecurrence.evalPolyMat (stateStack R l₀) v 0 = 0 ↔
      RationalRecurrence.evalPolyMat R v = 0 := by
  constructor
  · intro h0
    funext n ν
    have hn := stateStack_pow hproj hδ hl₀_eq hl₀ hv n
    rw [h0, Matrix.mulVec_zero] at hn
    have hpt := congrFun hn (finProdFinEquiv (⟨0, hl₀⟩, ν))
    rw [evalPolyMat_stateStack, add_zero] at hpt
    exact hpt
  · intro hR
    funext idx
    obtain ⟨⟨s, ν⟩, rfl⟩ := finProdFinEquiv.surjective idx
    rw [evalPolyMat_stateStack, hR]
    rfl

private theorem diffOp_iterate_eq_matPow {K : Type} [Field K] {h : ℕ}
    (C_K : Matrix (Fin h) (Fin h) K) (μ : K) (a : ℕ → Fin h → K)
    (hstep : ∀ n : ℕ, a (n + 1) = C_K *ᵥ a n) (r n : ℕ) :
    ((fun f : ℕ → Fin h → K => fun t => f (t + 1) - μ • f t)^[r] a) n =
      ((C_K - μ • 1) ^ r) *ᵥ a n := by
  let D : (ℕ → Fin h → K) → (ℕ → Fin h → K) := fun f t => f (t + 1) - μ • f t
  change (D^[r] a) n = ((C_K - μ • 1) ^ r) *ᵥ a n
  induction r generalizing n with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have hdiff : D (D^[r] a) n =
        ((C_K - μ • 1) ^ r) *ᵥ a (n + 1) - μ • (((C_K - μ • 1) ^ r) *ᵥ a n) := by
      dsimp only [D]
      rw [ih (n + 1), ih n]
    have hsm : μ • (((C_K - μ • 1) ^ r) *ᵥ a n) = ((C_K - μ • 1) ^ r * (μ • 1)) *ᵥ a n := by
      rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul]
    rw [hdiff, hstep n, Matrix.mulVec_mulVec, hsm,
      ← Matrix.sub_mulVec, ← Matrix.mul_sub, ← pow_succ]

private theorem scalarDiffOp_poly_iterate_zero {K : Type} [Field K] (μ : K) :
    ∀ (D : ℕ) (p : Polynomial K), p.natDegree ≤ D →
      ((fun f : ℕ → K => fun t => f (t + 1) - μ * f t)^[D + 1]
        (fun (n : ℕ) => μ ^ n * p.eval (n : K))) = 0 := by
  intro D
  induction D with
  | zero =>
    intro p hp
    have hpC : p = Polynomial.C (p.coeff 0) :=
      Polynomial.eq_C_of_natDegree_le_zero hp
    funext (n : ℕ)
    rw [hpC]
    simp [pow_succ]
    ring
  | succ D ih =>
    intro p hp
    let T : (ℕ → K) → (ℕ → K) := fun f t => f (t + 1) - μ * f t
    have hT_scale : ∀ (r : ℕ) (f : ℕ → K),
        T^[r] (fun t => μ * f t) = fun t => μ * T^[r] f t := by
      intro r
      induction r with
      | zero => intro f; rfl
      | succ r ihr =>
        intro f
        rw [Function.iterate_succ_apply', ihr, Function.iterate_succ_apply']
        funext t
        simp only [T]
        ring
    let q : Polynomial K := p.comp (Polynomial.X + Polynomial.C 1) - p
    have hq_deg : q.natDegree ≤ D := by
      by_cases hp0 : p = 0
      · simp [q, hp0]
      · have hX1_monic : (Polynomial.X + Polynomial.C (1 : K)).Monic :=
          Polynomial.monic_X_add_C 1
        have hcomp_deg : (p.comp (Polynomial.X + Polynomial.C 1)).natDegree = p.natDegree := by
          rw [Polynomial.natDegree_comp, Polynomial.natDegree_X_add_C, mul_one]
        have hcomp_lc : (p.comp (Polynomial.X + Polynomial.C 1)).leadingCoeff = p.leadingCoeff := by
          rw [Polynomial.leadingCoeff_comp (by rw [Polynomial.natDegree_X_add_C]; omega),
            hX1_monic.leadingCoeff, one_pow, mul_one]
        have hcoeff_top : q.coeff p.natDegree = 0 := by
          change (p.comp (Polynomial.X + Polynomial.C 1) - p).coeff p.natDegree = 0
          rw [Polynomial.coeff_sub, ← hcomp_deg, Polynomial.coeff_natDegree,
            hcomp_deg, Polynomial.coeff_natDegree, hcomp_lc, sub_self]
        by_cases hpd : p.natDegree = 0
        · have hpC := Polynomial.eq_C_of_natDegree_eq_zero hpd
          have hq0 : q = 0 := by
            dsimp only [q]
            rw [hpC, Polynomial.C_comp, sub_self]
          rw [hq0, natDegree_zero]
          exact Nat.zero_le D
        · have hlt : q.natDegree < p.natDegree := by
            by_cases hq0 : q = 0
            · rw [hq0, natDegree_zero]
              exact Nat.pos_of_ne_zero hpd
            · refine lt_of_le_of_ne ?_ ?_
              · exact (Polynomial.natDegree_sub_le _ _).trans (max_le hcomp_deg.le le_rfl)
              · intro heq
                apply hq0
                rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, heq]
                exact hcoeff_top
          omega
    have hstep : T (fun (n : ℕ) => μ ^ n * p.eval (n : K)) =
        fun (n : ℕ) => μ * (μ ^ n * q.eval (n : K)) := by
      funext (n : ℕ)
      dsimp only [T, q]
      rw [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C, Nat.cast_add, Nat.cast_one, pow_succ]
      ring
    change T^[D + 1 + 1] (fun (n : ℕ) => μ ^ n * p.eval (n : K)) = 0
    rw [Function.iterate_succ_apply, hstep, hT_scale (D + 1), ih q hq_deg]
    funext n
    simp

theorem stateStack_mode_annihilate {K : Type} [Field K] [Algebra ℚ K] {m k l₀ : ℕ}
    {P_mat : Matrix (Fin m) (Fin k) ℚ[X]}
    {R : Matrix (Fin k) (Fin k) ℚ[X]} {Z : Matrix (Fin k) (Fin m) ℚ[X]} {δ : ℚ[X]}
    (hproj : RecurrenceProjection.Projects P_mat R Z δ) (hδ : δ ≠ 0)
    (hl₀_eq : l₀ = δ.natDegree) (hl₀ : 1 ≤ l₀)
    (μ : K) (D : ℕ) (q : Fin k → Polynomial K) (hq : ∀ ν, (q ν).natDegree ≤ D)
    (v : ℕ → Covers.Point K k) (hv_eq : v = fun (n : ℕ) ν => μ ^ n * (q ν).eval (n : K))
    (hv : RationalRecurrence.evalPolyMat P_mat v = 0) :
    (((companionMat δ k l₀).map (algebraMap ℚ K) - μ • 1) ^ (D + 1)) *ᵥ
      RationalRecurrence.evalPolyMat (stateStack R l₀) v 0 = 0 := by
  let C_K := (companionMat δ k l₀).map (algebraMap ℚ K)
  let a := RationalRecurrence.evalPolyMat (stateStack R l₀) v
  have hstep : ∀ n : ℕ, a (n + 1) = C_K *ᵥ a n :=
    stateStack_step hproj hδ hl₀_eq hl₀ hv
  rw [← diffOp_iterate_eq_matPow C_K μ a hstep (D + 1) 0]
  funext idx
  have hcoord : ∀ (r : ℕ) (n : ℕ),
      ((fun f : ℕ → Fin (l₀ * k) → K => fun t => f (t + 1) - μ • f t)^[r] a) n idx =
        ((fun f : ℕ → K => fun t => f (t + 1) - μ * f t)^[r] (fun t => a t idx)) n := by
    intro r
    induction r with
    | zero => intro n; rfl
    | succ r ihr =>
      intro n
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg₂ (· - μ * ·) (ihr (n + 1)) (ihr n)
  rw [hcoord (D + 1) 0]
  let Q : Polynomial K :=
    ∑ ν : Fin k, ∑ r ∈ (stateStack R l₀ idx ν).support,
      Polynomial.C (algebraMap ℚ K ((stateStack R l₀ idx ν).coeff r) * μ ^ r) *
        (q ν).comp (Polynomial.X + Polynomial.C (r : K))
  have hQ_deg : Q.natDegree ≤ D := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun ν _ => ?_
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
    refine natDegree_mul_le.trans ?_
    rw [natDegree_C, zero_add]
    refine natDegree_comp_le.trans ?_
    have hXC : (Polynomial.X + Polynomial.C (r : K)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (by simp)
    exact (Nat.mul_le_mul_left _ hXC).trans (by simpa using hq ν)
  have ha_poly : (fun (t : ℕ) => a t idx) = fun (t : ℕ) => μ ^ t * Q.eval (t : K) := by
    funext (t : ℕ)
    dsimp only [a, RationalRecurrence.evalPolyMat, Q]
    simp_rw [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    unfold RationalRecurrence.evalScalarPoly Polynomial.sum
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hv_eq]
    dsimp only
    rw [Nat.cast_add, pow_add]
    ring
  rw [ha_poly, scalarDiffOp_poly_iterate_zero μ D Q hQ_deg]
  rfl

end StateStackAndCompanion

section CyclicOrbitSubspace

private theorem exists_stationary_finrank {V : Type} [AddCommGroup V] [Module ℚ V]
    [Module.Finite ℚ V]
    (h : ℕ) (U : ℕ → Submodule ℚ V) (hle : ∀ n, U (n + 1) ≤ U n)
    (hdim : Module.finrank ℚ (U 0) ≤ h) :
    ∃ N ≤ h, Module.finrank ℚ (U (N + 1)) = Module.finrank ℚ (U N) := by
  by_contra hcontra
  push Not at hcontra
  have hdec : ∀ n ≤ h + 1, Module.finrank ℚ (U n) + n ≤ h := by
    intro n
    induction n with
    | zero => intro _; simpa using hdim
    | succ n ih =>
      intro hn
      have hn' : n ≤ h := by omega
      have hlt : Module.finrank ℚ (U (n + 1)) < Module.finrank ℚ (U n) :=
        lt_of_le_of_ne (Submodule.finrank_mono (hle n)) (hcontra n hn')
      have ih' := ih (by omega)
      omega
  have := hdec (h + 1) le_rfl
  omega

private theorem mem_rat_span_scaled {V : Type} [AddCommGroup V] [Module ℚ V]
    (S : Submodule ℤ V) {v : V} (hv : v ∈ Submodule.span ℚ (S : Set V)) :
    ∃ d : ℕ, 0 < d ∧ (d : ℚ) • v ∈ S := by
  let W : Submodule ℚ V :=
    { carrier := { x | ∃ d : ℕ, 0 < d ∧ (d : ℚ) • x ∈ S }
      zero_mem' := ⟨1, Nat.one_pos, by simp⟩
      add_mem' := by
        rintro x y ⟨d₁, hd₁, hx⟩ ⟨d₂, hd₂, hy⟩
        refine ⟨d₁ * d₂, Nat.mul_pos hd₁ hd₂, ?_⟩
        have heq : ((d₁ * d₂ : ℕ) : ℚ) • (x + y) =
            (d₂ : ℤ) • ((d₁ : ℚ) • x) + (d₁ : ℤ) • ((d₂ : ℚ) • y) := by
          rw [← Int.cast_smul_eq_zsmul ℚ (d₂ : ℤ), ← Int.cast_smul_eq_zsmul ℚ (d₁ : ℤ)]
          push_cast
          rw [smul_add, smul_smul, smul_smul, mul_comm (d₂ : ℚ) (d₁ : ℚ)]
        rw [heq]
        exact S.add_mem (S.smul_mem _ hx) (S.smul_mem _ hy)
      smul_mem' := by
        rintro c x ⟨d, hd, hx⟩
        refine ⟨d * c.den, Nat.mul_pos hd c.den_pos, ?_⟩
        have hcd : (c.den : ℚ) * c = (c.num : ℚ) := by
          rw [mul_comm, Rat.mul_den_eq_num]
        have heq : ((d * c.den : ℕ) : ℚ) • (c • x) = c.num • ((d : ℚ) • x) := by
          rw [← Int.cast_smul_eq_zsmul ℚ c.num]
          push_cast
          rw [smul_smul, smul_smul]
          congr 1
          calc
            (d : ℚ) * (c.den : ℚ) * c = (d : ℚ) * ((c.den : ℚ) * c) := by ring
            _ = (d : ℚ) * (c.num : ℚ) := by rw [hcd]
            _ = (c.num : ℚ) * (d : ℚ) := by ring
        rw [heq]
        exact S.smul_mem _ hx }
  have hSW : (S : Set V) ⊆ W := fun s hs => ⟨1, Nat.one_pos, by simpa using hs⟩
  exact (Submodule.span_le.mpr hSW) hv

private theorem matrix_aeval_mulVec_of_mulVec_eq {n : ℕ} {K : Type} [CommRing K]
    (A : Matrix (Fin n) (Fin n) K) (v : Fin n → K) (lam : K)
    (hv : A *ᵥ v = lam • v) (f : Polynomial ℤ) :
    (Polynomial.aeval A f) *ᵥ v = (Polynomial.aeval lam f) • v := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [map_add, Matrix.add_mulVec, add_smul, ihp, ihq]
  | monomial k c =>
    have hpow : ∀ r : ℕ, (A ^ r) *ᵥ v = (lam ^ r) • v := by
      intro r
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ihr, smul_smul,
          ← pow_succ']
    simp only [Polynomial.aeval_monomial, algebraMap_int_eq, eq_intCast]
    have hsmul : ∀ (z : ℤ) (M : Matrix (Fin n) (Fin n) K),
        ((z : Matrix (Fin n) (Fin n) K) * M) *ᵥ v = (z : K) • (M *ᵥ v) := by
      intro z M
      have hz : (z : Matrix (Fin n) (Fin n) K) = algebraMap ℤ (Matrix (Fin n) (Fin n) K) z := rfl
      rw [hz, ← Algebra.smul_def, Matrix.smul_mulVec, Int.cast_smul_eq_zsmul]
    rw [hsmul c (A ^ k), hpow k, smul_smul, mul_comm (c : K) (lam ^ k), ← smul_smul]

/-- Invertible rational cyclic orbit subspace extraction (Appendix A.3):
given `C : Matrix (Fin h) (Fin h) ℚ` and `a₀ : Fin h → ℚ`, finds a stabilization step
`N_nil ≤ h`, dimension `d_W ≤ h`, left-inverse pair `(I_W, P_W)` with `P_W * I_W = 1`,
invertible restriction `M_W` (`C * I_W = I_W * M_W`, `M_W.det ≠ 0`) on which `α₀` has
cyclic `M_W`-orbit spanning `ℚ^{d_W}`, and proves algebraic integrality of every complex
eigenvalue of `M_W` whenever the `C`-orbit of `a₀` lies on a common rational grid. -/
theorem extract_cyclic_orbit (h : ℕ) (C : Matrix (Fin h) (Fin h) ℚ) (a₀ : Fin h → ℚ) :
    ∃ (N_nil d_W : ℕ)
      (I_W : Matrix (Fin h) (Fin d_W) ℚ)
      (P_W : Matrix (Fin d_W) (Fin h) ℚ)
      (M_W : Matrix (Fin d_W) (Fin d_W) ℚ)
      (α₀ : Fin d_W → ℚ),
      N_nil ≤ h ∧
      d_W ≤ h ∧
      P_W * I_W = 1 ∧
      C * I_W = I_W * M_W ∧
      M_W.det ≠ 0 ∧
      I_W *ᵥ α₀ = (C ^ N_nil) *ᵥ a₀ ∧
      (∀ j : ℕ, (C ^ (N_nil + j)) *ᵥ a₀ = I_W *ᵥ ((M_W ^ j) *ᵥ α₀)) ∧
      Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤ ∧
      ((∃ q : ℕ, 0 < q ∧ ∀ j : ℕ, ∃ z : Fin h → ℤ,
        (C ^ j) *ᵥ a₀ = fun i => (z i : ℚ) / q) →
        ∀ lam : ℂ, Polynomial.aeval lam M_W.charpoly = 0 → IsIntegral ℤ lam) := by
  let T : Module.End ℚ (Fin h → ℚ) := Matrix.toLin' C
  let U : ℕ → Submodule ℚ (Fin h → ℚ) :=
    fun n => Submodule.span ℚ (Set.range fun j : ℕ => (C ^ (n + j)) *ᵥ a₀)
  have hU_le : ∀ n : ℕ, U (n + 1) ≤ U n := by
    intro n
    refine Submodule.span_le.mpr ?_
    rintro x ⟨j, rfl⟩
    refine Submodule.subset_span ⟨j + 1, ?_⟩
    dsimp only
    rw [show n + (j + 1) = n + 1 + j by omega]
  have hU_dim : Module.finrank ℚ (U 0) ≤ h := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (U 0)
  obtain ⟨N_nil, hN_le, hstat⟩ := exists_stationary_finrank h U hU_le hU_dim
  have hU_eq : U (N_nil + 1) = U N_nil :=
    Submodule.eq_of_le_of_finrank_eq (hU_le N_nil) hstat
  let W : Submodule ℚ (Fin h → ℚ) := U N_nil
  have hW_map : W.map T = W := by
    calc
      W.map T = Submodule.span ℚ (T '' Set.range fun j : ℕ => (C ^ (N_nil + j)) *ᵥ a₀) :=
        Submodule.map_span T _
      _ = Submodule.span ℚ (Set.range fun j : ℕ => (C ^ (N_nil + 1 + j)) *ᵥ a₀) := by
        congr 1
        ext x
        simp only [Set.mem_image, Set.mem_range]
        constructor
        · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
          refine ⟨j, ?_⟩
          simp only [T, Matrix.toLin'_apply]
          rw [show N_nil + 1 + j = (N_nil + j) + 1 by omega, pow_succ', Matrix.mulVec_mulVec]
        · rintro ⟨j, rfl⟩
          refine ⟨(C ^ (N_nil + j)) *ᵥ a₀, ⟨j, rfl⟩, ?_⟩
          simp only [T, Matrix.toLin'_apply]
          rw [show N_nil + 1 + j = (N_nil + j) + 1 by omega, pow_succ', Matrix.mulVec_mulVec]
      _ = U (N_nil + 1) := rfl
      _ = W := hU_eq
  let T_W : Module.End ℚ W := T.restrict fun x hx => hW_map ▸ Submodule.mem_map_of_mem hx
  have hT_W_surj : Function.Surjective T_W := by
    rintro ⟨y, hy⟩
    have hy' : y ∈ W.map T := hW_map.symm ▸ hy
    obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy'
    exact ⟨⟨x, hx⟩, rfl⟩
  have hT_W_bij : Function.Bijective T_W :=
    ⟨LinearMap.injective_iff_surjective.mpr hT_W_surj, hT_W_surj⟩
  let d_W : ℕ := Module.finrank ℚ W
  have hd_W_le : d_W ≤ h := by
    simpa [d_W, Module.finrank_fin_fun] using Submodule.finrank_le W
  let b : Module.Basis (Fin d_W) ℚ W := Module.finBasis ℚ W
  let I_lin : (Fin d_W → ℚ) →ₗ[ℚ] (Fin h → ℚ) := W.subtype.comp b.equivFun.symm.toLinearMap
  let I_W : Matrix (Fin h) (Fin d_W) ℚ := LinearMap.toMatrix' I_lin
  obtain ⟨W_compl, hcompl⟩ := Submodule.exists_isCompl W
  let π : (Fin h → ℚ) →ₗ[ℚ] W := W.projectionOnto W_compl hcompl
  let P_lin : (Fin h → ℚ) →ₗ[ℚ] (Fin d_W → ℚ) := b.equivFun.toLinearMap.comp π
  let P_W : Matrix (Fin d_W) (Fin h) ℚ := LinearMap.toMatrix' P_lin
  let M_W : Matrix (Fin d_W) (Fin d_W) ℚ := LinearMap.toMatrix b b T_W
  have ha₀_mem : (C ^ N_nil) *ᵥ a₀ ∈ W :=
    Submodule.subset_span ⟨0, by simp⟩
  let α₀ : Fin d_W → ℚ := b.equivFun ⟨(C ^ N_nil) *ᵥ a₀, ha₀_mem⟩
  have hPI : P_W * I_W = 1 := by
    rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_one]
    congr 1
    apply LinearMap.ext
    intro v
    dsimp only [P_lin, I_lin, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Submodule.coe_subtype, LinearMap.id_apply, LinearEquiv.coe_toLinearMap]
    rw [Submodule.projectionOnto_apply_left]
    exact b.equivFun.apply_symm_apply v
  have hI_mulVec : ∀ x : Fin d_W → ℚ, I_W *ᵥ x = (b.equivFun.symm x : Fin h → ℚ) := by
    intro x
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have hCI : C * I_W = I_W * M_W := by
    rw [show C = LinearMap.toMatrix' T from (LinearMap.toMatrix'_toLin' C).symm,
      show M_W = LinearMap.toMatrix' (Matrix.toLin' M_W) from (LinearMap.toMatrix'_toLin' M_W).symm,
      ← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_comp]
    congr 1
    apply LinearMap.ext
    intro x
    dsimp only [LinearMap.comp_apply, I_lin, LinearEquiv.coe_coe, Submodule.coe_subtype]
    change C *ᵥ (b.equivFun.symm x : Fin h → ℚ) = (b.equivFun.symm (M_W *ᵥ x) : Fin h → ℚ)
    have hM_mul : b.equivFun.symm (M_W *ᵥ x) = T_W (b.equivFun.symm x) := by
      have hx : (b.repr (b.equivFun.symm x) : Fin d_W → ℚ) = x :=
        b.equivFun.apply_symm_apply x
      have e1 : b.equivFun (T_W (b.equivFun.symm x)) = M_W *ᵥ x := by
        calc
          b.equivFun (T_W (b.equivFun.symm x)) = (b.repr (T_W (b.equivFun.symm x)) : Fin d_W → ℚ) := rfl
          _ = M_W *ᵥ (b.repr (b.equivFun.symm x) : Fin d_W → ℚ) :=
            (LinearMap.toMatrix_mulVec_repr b b T_W (b.equivFun.symm x)).symm
          _ = M_W *ᵥ x := congrArg (M_W *ᵥ ·) hx
      rw [← e1, b.equivFun.symm_apply_apply]
    rw [hM_mul]
    rfl
  have hM_det : M_W.det ≠ 0 := by
    let e_T : W ≃ₗ[ℚ] W := LinearEquiv.ofBijective T_W hT_W_bij
    let M_inv : Matrix (Fin d_W) (Fin d_W) ℚ := LinearMap.toMatrix b b e_T.symm.toLinearMap
    have hprod : M_inv * M_W = 1 := by
      rw [← LinearMap.toMatrix_comp b b b]
      have hcomp : e_T.symm.toLinearMap.comp T_W = LinearMap.id :=
        LinearMap.ext fun x => e_T.left_inv x
      rw [hcomp, LinearMap.toMatrix_id]
    intro hdet
    have hdet1 := congrArg Matrix.det hprod
    rw [Matrix.det_mul, hdet, mul_zero, Matrix.det_one] at hdet1
    exact zero_ne_one hdet1
  have hIα₀ : I_W *ᵥ α₀ = (C ^ N_nil) *ᵥ a₀ := by
    rw [hI_mulVec]
    dsimp only [α₀]
    exact congrArg Subtype.val (b.equivFun.symm_apply_apply ⟨(C ^ N_nil) *ᵥ a₀, ha₀_mem⟩)
  have horbit : ∀ j : ℕ, (C ^ (N_nil + j)) *ᵥ a₀ = I_W *ᵥ ((M_W ^ j) *ᵥ α₀) := by
    intro j
    induction j with
    | zero => simpa using hIα₀.symm
    | succ j ih =>
      rw [show N_nil + (j + 1) = (N_nil + j) + 1 by omega, pow_succ', ← Matrix.mulVec_mulVec,
        ih, Matrix.mulVec_mulVec, hCI, ← Matrix.mulVec_mulVec]
      congr 1
      rw [Matrix.mulVec_mulVec, ← pow_succ']
  have hcyclic : Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) = ⊤ := by
    rw [eq_top_iff]
    intro α _
    have hmem : (I_W *ᵥ α) ∈ W := by
      rw [hI_mulVec]
      exact (b.equivFun.symm α).property
    have hpre : ∀ u : Fin h → ℚ, u ∈ W →
        P_W *ᵥ u ∈ Submodule.span ℚ (Set.range fun j : ℕ => (M_W ^ j) *ᵥ α₀) := by
      intro u hu
      refine Submodule.span_induction ?_ (by rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ ha hb => by rw [Matrix.mulVec_add]; exact Submodule.add_mem _ ha hb)
        (fun c _ _ ha => by rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c ha) hu
      rintro _ ⟨j, rfl⟩
      refine Submodule.subset_span ⟨j, ?_⟩
      dsimp only
      rw [horbit j, Matrix.mulVec_mulVec, hPI, Matrix.one_mulVec]
    have hα_eq : P_W *ᵥ (I_W *ᵥ α) = α := by
      rw [Matrix.mulVec_mulVec, hPI, Matrix.one_mulVec]
    rw [← hα_eq]
    exact hpre (I_W *ᵥ α) hmem
  refine ⟨N_nil, d_W, I_W, P_W, M_W, α₀, hN_le, hd_W_le, hPI, hCI, hM_det, hIα₀, horbit,
    hcyclic, ?_⟩
  rintro ⟨q, _, hgrid⟩ lam hchar
  choose z_vec hz_eq using hgrid
  let L_ℤ : Submodule ℤ (Fin h → ℤ) :=
    Submodule.span ℤ (Set.range fun j : ℕ => z_vec (N_nil + j))
  have hL_fg : L_ℤ.FG := IsNoetherian.noetherian L_ℤ
  let φ : (Fin h → ℤ) →ₗ[ℤ] (Fin d_W → ℚ) :=
    { toFun := fun z => (q : ℚ)⁻¹ • (P_W *ᵥ fun i => (z i : ℚ))
      map_add' := fun x y => by
        have hxy : (fun i => ((x + y) i : ℚ)) = (fun i => (x i : ℚ)) + (fun i => (y i : ℚ)) := by
          ext i; simp
        rw [hxy, Matrix.mulVec_add, smul_add]
      map_smul' := fun r x => by
        have hrx : (fun i => ((r • x) i : ℚ)) = (r : ℚ) • (fun i => (x i : ℚ)) := by
          ext i; simp
        rw [hrx, Matrix.mulVec_smul, smul_comm, RingHom.id_apply, Int.cast_smul_eq_zsmul] }
  let S_ℤ : Submodule ℤ (Fin d_W → ℚ) := L_ℤ.map φ
  have hS_fg : S_ℤ.FG := hL_fg.map φ
  have hφ_orbit : ∀ j : ℕ, φ (z_vec (N_nil + j)) = (M_W ^ j) *ᵥ α₀ := by
    intro j
    have hz' : (q : ℚ)⁻¹ • (fun i => (z_vec (N_nil + j) i : ℚ)) = (C ^ (N_nil + j)) *ᵥ a₀ := by
      rw [hz_eq (N_nil + j)]
      ext i
      rw [Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    calc
      φ (z_vec (N_nil + j)) = (q : ℚ)⁻¹ • (P_W *ᵥ fun i => (z_vec (N_nil + j) i : ℚ)) := rfl
      _ = P_W *ᵥ ((q : ℚ)⁻¹ • fun i => (z_vec (N_nil + j) i : ℚ)) := by
        rw [Matrix.mulVec_smul]
      _ = P_W *ᵥ ((C ^ (N_nil + j)) *ᵥ a₀) := by rw [hz']
      _ = P_W *ᵥ (I_W *ᵥ ((M_W ^ j) *ᵥ α₀)) := by rw [horbit j]
      _ = (M_W ^ j) *ᵥ α₀ := by rw [Matrix.mulVec_mulVec, hPI, Matrix.one_mulVec]
  have horbit_in_S : ∀ j : ℕ, (M_W ^ j) *ᵥ α₀ ∈ S_ℤ := by
    intro j
    rw [← hφ_orbit j]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨j, rfl⟩)
  have hM_preserves_S : ∀ v ∈ S_ℤ, M_W *ᵥ v ∈ S_ℤ := by
    rintro _ ⟨w, hw, rfl⟩
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
    · rintro _ ⟨j, rfl⟩
      dsimp only
      rw [hφ_orbit j, Matrix.mulVec_mulVec, ← pow_succ']
      exact horbit_in_S (j + 1)
    · simp
    · intro x y _ _ hx hy
      rw [map_add, Matrix.mulVec_add]
      exact S_ℤ.add_mem hx hy
    · intro r x _ hx
      rw [map_smul, Matrix.mulVec_smul]
      exact S_ℤ.smul_mem r hx
  have hS_span_top : Submodule.span ℚ (S_ℤ : Set (Fin d_W → ℚ)) = ⊤ := by
    rw [eq_top_iff, ← hcyclic]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span (horbit_in_S j)
  have hscale_basis : ∀ i : Fin d_W, ∃ d : ℕ, 0 < d ∧ (d : ℚ) • Pi.single i (1 : ℚ) ∈ S_ℤ := by
    intro i
    apply mem_rat_span_scaled S_ℤ
    rw [hS_span_top]
    trivial
  choose d_i hd_i_pos hd_i_mem using hscale_basis
  let D : ℕ := ∏ i : Fin d_W, d_i i
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => hd_i_pos i
  have hD_mem : ∀ i : Fin d_W, (D : ℚ) • Pi.single i (1 : ℚ) ∈ S_ℤ := by
    intro i
    have hdvd : d_i i ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    obtain ⟨c, hc⟩ := hdvd
    convert S_ℤ.smul_mem (c : ℤ) (hd_i_mem i) using 1
    rw [hc, Nat.cast_mul, ← Int.cast_smul_eq_zsmul ℚ (c : ℤ), Int.cast_natCast,
      smul_smul, mul_comm]
  let A_alg : Subalgebra ℤ (Matrix (Fin d_W) (Fin d_W) ℚ) :=
    { carrier := { X | ∀ v ∈ S_ℤ, X *ᵥ v ∈ S_ℤ }
      mul_mem' := fun ha hb v hv => by rw [← Matrix.mulVec_mulVec]; exact ha _ (hb v hv)
      one_mem' := fun v hv => by simpa using hv
      add_mem' := fun ha hb v hv => by rw [Matrix.add_mulVec]; exact S_ℤ.add_mem (ha v hv) (hb v hv)
      zero_mem' := fun v _ => by simp
      algebraMap_mem' := fun r v hv => by
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec]
        exact S_ℤ.smul_mem r hv }
  have hA_mem : M_W ∈ A_alg := hM_preserves_S
  let ψ : A_alg.toSubmodule →ₗ[ℤ] (Fin d_W → S_ℤ) :=
    { toFun := fun X i => ⟨X.1 *ᵥ ((D : ℚ) • Pi.single i (1 : ℚ)), X.2 _ (hD_mem i)⟩
      map_add' := fun X Y => by
        ext i j
        simp [Matrix.add_mulVec]
      map_smul' := fun r X => by
        ext i j
        change ((r • X.1) *ᵥ ((D : ℚ) • Pi.single i (1 : ℚ))) j =
          (r • (X.1 *ᵥ ((D : ℚ) • Pi.single i (1 : ℚ)))) j
        rw [Matrix.smul_mulVec] }
  have hψ_inj : Function.Injective ψ := by
    intro X Y hXY
    ext i j
    have h1 := congrArg (fun f => (f j).1 i) hXY
    dsimp only [ψ, LinearMap.coe_mk, AddHom.coe_mk] at h1
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul, Matrix.mulVec_single, Matrix.mulVec_single,
      MulOpposite.op_one, one_smul] at h1
    simp only [one_smul, Matrix.col_apply] at h1
    have hD_ne : (D : ℚ) ≠ 0 := by exact_mod_cast hD_pos.ne'
    exact mul_left_cancel₀ hD_ne h1
  haveI : Module.Finite ℤ S_ℤ := Module.Finite.of_fg hS_fg
  haveI : IsNoetherian ℤ (Fin d_W → S_ℤ) := isNoetherian_of_isNoetherianRing_of_finite ℤ _
  have hNoeth : IsNoetherian ℤ A_alg.toSubmodule := isNoetherian_of_injective ψ hψ_inj
  have hIntM : IsIntegral ℤ M_W := isIntegral_of_submodule_noetherian A_alg hNoeth M_W hA_mem
  obtain ⟨f, hf_monic, hf_eval⟩ := hIntM
  let M_ℂ : Matrix (Fin d_W) (Fin d_W) ℂ := M_W.map (algebraMap ℚ ℂ)
  have hdet0 : (Matrix.scalar (Fin d_W) lam - M_ℂ).det = 0 := by
    rw [← Matrix.eval_charpoly]
    have hmap : M_ℂ.charpoly = M_W.charpoly.map (algebraMap ℚ ℂ) := Matrix.charpoly_map M_W _
    rw [hmap, Polynomial.eval_map]
    exact hchar
  obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hv_eig : M_ℂ *ᵥ v = lam • v := by
    have h2 : (Matrix.scalar (Fin d_W) lam) *ᵥ v = lam • v := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    rw [Matrix.sub_mulVec, h2] at hv_zero
    exact (sub_eq_zero.mp hv_zero).symm
  have hf_ℂ : Polynomial.aeval M_ℂ f = 0 := by
    let φ_alg : Matrix (Fin d_W) (Fin d_W) ℚ →ₐ[ℤ] Matrix (Fin d_W) (Fin d_W) ℂ :=
      { toFun := fun A => A.map (algebraMap ℚ ℂ)
        map_one' := by simp
        map_mul' := fun A B => Matrix.map_mul
        map_zero' := by simp
        map_add' := fun A B => (algebraMap ℚ ℂ).mapMatrix.map_add A B
        commutes' := fun r => by
          change (algebraMap ℚ ℂ).mapMatrix (r : Matrix (Fin d_W) (Fin d_W) ℚ) =
            (r : Matrix (Fin d_W) (Fin d_W) ℂ)
          exact map_intCast _ r }
    have h1 : Polynomial.aeval (φ_alg M_W) f = φ_alg (Polynomial.aeval M_W f) :=
      Polynomial.aeval_algHom_apply φ_alg M_W f
    rw [show M_ℂ = φ_alg M_W from rfl, h1, show Polynomial.aeval M_W f = 0 from hf_eval, map_zero]
  have hzero_vec : (Polynomial.aeval lam f) • v = 0 := by
    rw [← matrix_aeval_mulVec_of_mulVec_eq M_ℂ v lam hv_eig f, hf_ℂ, Matrix.zero_mulVec]
  have hlam_f : Polynomial.aeval lam f = 0 := by
    by_contra hne
    apply hv_ne
    ext i
    have hi := congrFun hzero_vec i
    rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left hne
  exact ⟨f, hf_monic, hlam_f⟩

end CyclicOrbitSubspace

end

end SLC.Routes.CompanionOrbit
