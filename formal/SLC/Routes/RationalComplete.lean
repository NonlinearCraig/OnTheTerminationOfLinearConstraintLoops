import SLC.Routes.LiftedPencil
import SLC.Routes.CompanionOrbit
import SLC.Routes.SpectralChain
import SLC.Routes.PhaseRegularization
import SLC.Routes.GaloisTransport
import SLC.Routes.FieldTraceRealization
import SLC.Routes.FreeAndTraceRounding
import SLC.Routes.ShortA5Bounds

/-!
# Appendix A.2–A.5 Complete Rational & Common-Grid Certificates, Theorem 13, and Corollary 14

This module assembles the 8 pillar modules into the unconditional Appendix A.2
certificate characterizations (`RealMixedA2Cert`, `RealA2Cert`, `RationalMixedA2Cert`,
`RationalA2Cert`, `GridMixedA2Cert`, `GridA2Cert`), Appendix A.5 polynomial degree
bounds (`rat_a2Cert_polyBounded_degree`), unconditional Theorem 13 rational sign
stabilization, and unconditional Corollary 14 over `ℚ` (for both `Rows` and arbitrary
rational linear forms, weak and mixed).
-/

namespace SLC.Routes.RationalComplete

open Finset Matrix Polynomial
open SLC.Covers SLC.RegularSigns SLC.RegularSigns.Polynomial SLC.RegularSigns.Windows
open SLC.RationalStabilization SLC.Routes.RationalRecurrence
open SLC.Routes.LiftedPencil SLC.Routes.CompanionOrbit SLC.Routes.SpectralChain
open SLC.Routes.PhaseRegularization SLC.Routes.GaloisTransport
open SLC.Routes.FieldTraceRealization SLC.Routes.FreeAndTraceRounding
open SLC.Routes.ShortA5Bounds

noncomputable section

/-! ## Section 1: Appendix A.2 Certificate Structures -/

section Certificates

/-- Real Appendix A.2 certificate for mixed `Rows` systems `OrbitCover.realMixed P strict`. -/
structure RealMixedA2Cert {d r : ℕ} (P : Rows d r) (strict : Fin r → Bool) where
  zeroFace : Fin r → Bool
  hstrict : ∀ i : Fin r, strict i = true → zeroFace i = false
  D_star : ℕ
  t : Finset ℝ
  ht_pos : ∀ ρ ∈ t, 0 < ρ
  p : ℝ → Fin (LiftedPencil.kRetained d zeroFace) → Polynomial ℝ
  hp_deg : ∀ ρ ∈ t, ∀ ν, (p ρ ν).natDegree ≤ D_star
  hp_sol : ∀ ρ ∈ t,
    RationalRecurrence.evalPolyMat (LiftedPencil.liftedPencil P zeroFace)
      (fun (n : ℕ) ν => ρ ^ n * (p ρ ν).eval (n : ℝ)) = 0
  hy_pos : ∀ (n : ℕ) (ν : Fin (LiftedPencil.kRetained d zeroFace)),
    0 < ∑ ρ ∈ t, ρ ^ n * (p ρ ν).eval (n : ℝ)

/-- Real Appendix A.2 certificate for weak `Rows` systems `Separations.Over ℝ P`. -/
abbrev RealA2Cert {d r : ℕ} (P : Rows d r) := RealMixedA2Cert P (fun _ => false)

/-- Rational Appendix A.2 certificate for mixed `Rows` systems `FixedCert.mixed P strict`. -/
structure RationalMixedA2Cert {d r : ℕ} (P : Rows d r) (strict : Fin r → Bool)
    extends RealMixedA2Cert P strict where
  R : Matrix (Fin (LiftedPencil.kRetained d zeroFace))
    (Fin (LiftedPencil.kRetained d zeroFace)) (Polynomial ℚ)
  Z : Matrix (Fin (LiftedPencil.kRetained d zeroFace)) (Fin (1 + r)) (Polynomial ℚ)
  δ : Polynomial ℚ
  hproj : RecurrenceProjection.Projects (LiftedPencil.liftedPencil P zeroFace) R Z δ
  hδ_ne : δ ≠ 0
  hδ_pos : 1 ≤ δ.natDegree
  hmodes : ∀ ρ ∈ t,
    RationalRecurrence.evalPolyMat R (fun (n : ℕ) ν => ρ ^ n * (p ρ ν).eval (n : ℝ)) = 0 ∨
    (Polynomial.aeval ρ
      (CompanionOrbit.companionMat δ (LiftedPencil.kRetained d zeroFace) δ.natDegree).charpoly = 0 ∧
     ∀ lam : ℂ, Polynomial.aeval lam (minpoly ℚ ρ) = 0 → ‖lam‖ ≤ ρ)

/-- Rational Appendix A.2 certificate for weak `Rows` systems `Separations.Over ℚ P`. -/
abbrev RationalA2Cert {d r : ℕ} (P : Rows d r) := RationalMixedA2Cert P (fun _ => false)

/-- Common-grid Appendix A.2 certificate for `FixedCert.grid P strict q`. -/
structure GridMixedA2Cert {d r : ℕ} (P : Rows d r) (strict : Fin r → Bool)
    extends RationalMixedA2Cert P strict where
  hr_ge_one : ∀ ν : Fin (LiftedPencil.kRetained d zeroFace), ∃ ρ ∈ t, p ρ ν ≠ 0 ∧ 1 ≤ ρ
  hint : ∀ ρ ∈ t,
    RationalRecurrence.evalPolyMat R (fun (n : ℕ) ν => ρ ^ n * (p ρ ν).eval (n : ℝ)) ≠ 0 →
      IsIntegral ℤ ρ

/-- Common-grid Appendix A.2 certificate for `Grid.OnGrid P q`. -/
abbrev GridA2Cert {d r : ℕ} (P : Rows d r) := GridMixedA2Cert P (fun _ => false)

end Certificates

/-! ## Section 2: Completeness (Forward Direction) -/

section Completeness

private theorem real_mixed_tail_decomposition {d r : ℕ} (P : Rows d r) (strict : Fin r → Bool)
    {x : ℕ → Covers.Point ℝ d} (run : ∀ n, OrbitCover.realMixed P strict (x n) (x (n + 1))) :
    ∃ (zeroFace : Fin r → Bool) (N₀ : ℕ),
      let y : ℕ → Covers.Point ℝ d := fun n => x (n + N₀)
      (∀ i, strict i = true → zeroFace i = false) ∧
      (∀ n, OrbitCover.realMixed P strict (y n) (y (n + 1))) ∧
      (∀ n, FaceEqualities P zeroFace (y n) (y (n + 1))) ∧
      (∀ i, zeroFace i = false → ∀ N, ∃ n ≥ N, 0 < rowSlack P (y n) (y (n + 1)) i) := by
  classical
  let Q (i : Fin r) : Prop := ∀ N, ∃ n ≥ N, 0 < rowSlack P (x n) (x (n + 1)) i
  let zeroFace : Fin r → Bool := fun i => decide (¬ Q i)
  have hstrict : ∀ i, strict i = true → zeroFace i = false := by
    intro i hi
    have hq : Q i := fun N => ⟨N, le_rfl, sub_pos.mpr ((run N).2 ⟨i, hi⟩)⟩
    exact decide_eq_false (not_not.mpr hq)
  have silent (i : Fin r) : ∃ N, zeroFace i = true →
      ∀ n ≥ N, rowSlack P (x n) (x (n + 1)) i = 0 := by
    by_cases h : Q i
    · exact ⟨0, fun ht => absurd h (of_decide_eq_true ht)⟩
    · have h' : ¬ Q i := h
      unfold Q at h'
      push Not at h'
      obtain ⟨N, hN⟩ := h'
      exact ⟨N, fun _ n hn => le_antisymm (hN n hn) (sub_nonneg.mpr ((run n).1 i))⟩
  choose cut ok using silent
  let N₀ := ∑ i, cut i
  let y (n : ℕ) : Covers.Point ℝ d := x (n + N₀)
  refine ⟨zeroFace, N₀, hstrict, ?_, ?_, ?_⟩
  · intro n
    simpa only [y, show n + 1 + N₀ = n + N₀ + 1 by omega] using run (n + N₀)
  · intro n i hi
    have bd : cut i ≤ N₀ := single_le_sum (fun j _ => Nat.zero_le (cut j)) (mem_univ i)
    have hz := ok i hi (n + N₀) (bd.trans (Nat.le_add_left _ _))
    simpa only [y, rowSlack, sub_eq_zero, show n + 1 + N₀ = n + N₀ + 1 by omega] using hz
  · intro i hi N
    have hq : Q i := by
      by_contra nq
      have ht : zeroFace i = true := decide_eq_true nq
      rw [ht] at hi
      exact absurd hi (by decide)
    obtain ⟨t, ht, pos⟩ := hq (N + N₀)
    refine ⟨t - N₀, by omega, ?_⟩
    have e : t - N₀ + N₀ = t := by omega
    have e1 : t - N₀ + 1 + N₀ = t + 1 := by omega
    dsimp only [y, rowSlack]
    rw [e, e1]
    exact pos

private def liftRealPoint {d r : ℕ} (P : Rows d r) (zeroFace : Fin r → Bool)
    (y : ℕ → Covers.Point ℝ d) (n : ℕ) : Covers.Point ℝ (kRetained d zeroFace) :=
  fun ν => match (retainedEquiv d zeroFace).symm ν with
    | .inl () => 1
    | .inr (.inl (true, j)) => max (y n j) 0 + 1
    | .inr (.inl (false, j)) => max (-y n j) 0 + 1
    | .inr (.inr i) => rowSlack P (y n) (y (n + 1)) i.val

private theorem liftRealPoint_diff {d r : ℕ} (P : Rows d r) (zeroFace : Fin r → Bool)
    (y : ℕ → Covers.Point ℝ d) (n : ℕ) (j : Fin d) :
    liftRealPoint P zeroFace y n (posVarIdx zeroFace j) -
      liftRealPoint P zeroFace y n (negVarIdx zeroFace j) = y n j := by
  simp only [liftRealPoint, posVarIdx, negVarIdx, Equiv.symm_apply_apply]
  rcases le_total 0 (y n j) with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring

private theorem liftRealPoint_eq_zero {d r : ℕ} (P : Rows d r) (zeroFace : Fin r → Bool)
    (y : ℕ → Covers.Point ℝ d)
    (hface : ∀ n, FaceEqualities P zeroFace (y n) (y (n + 1))) :
    evalPolyMat (liftedPencil P zeroFace) (liftRealPoint P zeroFace y) = 0 := by
  rw [evalPolyMat_liftedPencil_eq_zero_iff]
  constructor
  · intro n
    simp [liftRealPoint]
  · intro n i
    simp only [liftRealPoint_diff]
    simp only [liftRealPoint, slackIdx, ← retainedEquiv_inl d zeroFace,
      Equiv.symm_apply_apply, mul_one]
    by_cases hi : zeroFace i = false
    · rw [dif_pos hi]
      unfold rowSlack
      ring
    · rw [dif_neg hi, add_zero]
      exact hface n i (Bool.eq_true_of_not_eq_false hi)

private theorem liftedPencil_natDegree_le_one {d r : ℕ} (P : Rows d r) (zeroFace : Fin r → Bool)
    (i : Fin (1 + r)) (ν : Fin (kRetained d zeroFace)) :
    (liftedPencil P zeroFace i ν).natDegree ≤ 1 := by
  unfold liftedPencil PencilBasis.pencil
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)

private theorem evalPolyMat_liftedPencil_eq_window {d r : ℕ} (P : Rows d r)
    (zeroFace : Fin r → Bool) (v : ℕ → Covers.Point ℝ (kRetained d zeroFace))
    (n : ℕ) (i : Fin (1 + r)) :
    evalPolyMat (liftedPencil P zeroFace) v n i =
      ∑ t : Fin 2, ∑ ν : Fin (kRetained d zeroFace),
        ((liftedPencil P zeroFace i ν).coeff t.val : ℝ) * v (n + t.val) ν := by
  unfold evalPolyMat
  have hterm : ∀ ν : Fin (kRetained d zeroFace),
      evalScalarPoly (liftedPencil P zeroFace i ν) (fun m => v m ν) n =
        ∑ t : Fin 2, ((liftedPencil P zeroFace i ν).coeff t.val : ℝ) * v (n + t.val) ν := by
    intro ν
    have hdeg : (liftedPencil P zeroFace i ν).natDegree < 2 :=
      Nat.lt_succ_of_le (liftedPencil_natDegree_le_one P zeroFace i ν)
    rw [evalScalarPoly_eq_sum_range _ hdeg, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp
  simp_rw [hterm]
  exact Finset.sum_comm

/-- Completeness for real mixed `Rows` systems: every infinite execution of
`OrbitCover.realMixed P strict` yields a `RealMixedA2Cert P strict`. -/
theorem real_mixed_a2Cert_of_nontermination {d r : ℕ} (P : Rows d r) (strict : Fin r → Bool)
    (nt : Nontermination (OrbitCover.realMixed P strict)) :
    Nonempty (RealMixedA2Cert P strict) := by
  obtain ⟨_, x, _, hx⟩ := nt
  obtain ⟨zeroFace, N₀, hstrict, hmixed, hface, hoften⟩ := real_mixed_tail_decomposition P strict hx
  let y : ℕ → Covers.Point ℝ d := fun n => x (n + N₀)
  let k := LiftedPencil.kRetained d zeroFace
  let u := liftRealPoint P zeroFace y
  have hu_eq : evalPolyMat (liftedPencil P zeroFace) u = 0 :=
    liftRealPoint_eq_zero P zeroFace y hface
  have hnn : ∀ n ν, 0 ≤ u n ν := by
    intro n ν
    dsimp only [u, liftRealPoint]
    rcases (retainedEquiv d zeroFace).symm ν with ⟨⟩ | ⟨⟨b, j⟩ | i⟩
    · exact zero_le_one
    · cases b <;> exact add_nonneg (le_max_right _ _) zero_le_one
    · exact sub_nonneg.mpr ((hmixed n).1 i.val)
  have hpos : ∀ ν N, ∃ n ≥ N, 0 < u n ν := by
    intro ν N
    dsimp only [u, liftRealPoint]
    rcases (retainedEquiv d zeroFace).symm ν with ⟨⟩ | ⟨⟨b, j⟩ | i⟩
    · exact ⟨N, le_rfl, zero_lt_one⟩
    · refine ⟨N, le_rfl, ?_⟩
      cases b <;> exact add_pos_of_nonneg_of_pos (le_max_right _ _) zero_lt_one
    · exact hoften i.val i.property N
  let T_win : Windows.Matrix (Fin (1 + r)) 0 k :=
    fun i t ν => ((liftedPencil P zeroFace i ν).coeff t.val : ℝ)
  have hsol_win : Windows.Solves T_win u := by
    intro n i
    rw [← evalPolyMat_liftedPencil_eq_window P zeroFace u n i, hu_eq]
    rfl
  obtain ⟨t, p_act, _ht_card, ht_pos, hp_solves, hp_deg, _ht_solves,
      ⟨N_pos, hN_pos⟩, _h_lead⟩ := Windows.lemma65 hsol_win hnn hpos
  let D_star : ℕ := k
  have hpoly_act : ∀ (ρ : ℝ), ρ ∈ t → ∀ ν : Fin k,
      ∃ q : ℝ[X], q.natDegree ≤ D_star ∧ ∀ n : ℕ, p_act ρ n ν = q.eval (n : ℝ) := by
    intro ρ hρ ν
    obtain ⟨q, hq_deg, hq_eval⟩ := Degree.real_polynomial (hp_deg ρ hρ ν)
    exact ⟨q, hq_deg.trans (by simp [D_star]), hq_eval⟩
  choose q_act hq_act_deg hq_act_eval using hpoly_act
  let q_full : ℝ → Fin k → ℝ[X] := fun ρ ν =>
    if hρ : ρ ∈ t then q_act ρ hρ ν else 0
  let p : ℝ → Fin k → ℝ[X] := fun ρ ν =>
    Polynomial.C (ρ ^ N_pos) * (q_full ρ ν).comp (Polynomial.X + Polynomial.C (N_pos : ℝ))
  have hp_deg' : ∀ ρ ∈ t, ∀ ν, (p ρ ν).natDegree ≤ D_star := by
    intro ρ hρ ν
    refine (poly_shift_nat (q_full ρ ν) ρ (ht_pos ρ hρ).ne' N_pos).1.trans ?_
    simp only [q_full, dif_pos hρ]
    exact hq_act_deg ρ hρ ν
  have hp_mode_eq : ∀ ρ ∈ t, ∀ (n : ℕ) (ν : Fin k),
      ρ ^ n * (p ρ ν).eval (n : ℝ) = ρ ^ (n + N_pos) * p_act ρ (n + N_pos) ν := by
    intro ρ hρ n ν
    have hsh := (poly_shift_nat (q_full ρ ν) ρ (ht_pos ρ hρ).ne' N_pos).2.1 n
    dsimp only [p]
    rw [hsh]
    simp only [q_full, dif_pos hρ]
    rw [hq_act_eval ρ hρ ν (n + N_pos)]
  have hp_sol' : ∀ ρ ∈ t,
      evalPolyMat (liftedPencil P zeroFace) (fun (n : ℕ) ν => ρ ^ n * (p ρ ν).eval (n : ℝ)) = 0 := by
    intro ρ hρ
    funext n i
    rw [evalPolyMat_liftedPencil_eq_window]
    have heq : (∑ s : Fin 2, ∑ ν : Fin k,
        T_win i s ν * ((ρ ^ (n + s.val) * (p ρ ν).eval ((n + s.val : ℕ) : ℝ)))) =
        ∑ s : Fin 2, ∑ ν : Fin k,
          T_win i s ν * (ρ ^ (n + N_pos + s.val) * p_act ρ (n + N_pos + s.val) ν) := by
      refine sum_congr rfl fun s _ => sum_congr rfl fun ν _ => ?_
      rw [hp_mode_eq ρ hρ (n + s.val) ν, show n + s.val + N_pos = n + N_pos + s.val by omega]
    exact heq.trans (hp_solves ρ hρ (n + N_pos) i)
  have hy_pos' : ∀ (n : ℕ) (ν : Fin k), 0 < ∑ ρ ∈ t, ρ ^ n * (p ρ ν).eval (n : ℝ) := by
    intro n ν
    have heq : (∑ ρ ∈ t, ρ ^ n * (p ρ ν).eval (n : ℝ)) =
        Windows.realize t p_act (n + N_pos) ν := by
      unfold Windows.realize
      refine sum_congr rfl fun ρ hρ => hp_mode_eq ρ hρ n ν
    rw [heq]
    exact hN_pos (n + N_pos) (by omega) ν
  exact ⟨⟨zeroFace, hstrict, D_star, t, ht_pos, p, hp_deg', hp_sol', hy_pos'⟩⟩

private theorem algebraMap_rat_cast_complex (q : ℚ) : algebraMap ℚ ℂ q = (q : ℂ) :=
  map_ratCast (algebraMap ℚ ℂ) q

private theorem algebraMap_rat_cast_real (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) :=
  map_ratCast (algebraMap ℚ ℝ) q

private theorem mat_one_sub_mul_map {K : Type} [Field K] [Algebra ℚ K] {h d_W : ℕ}
    (A : Matrix (Fin h) (Fin d_W) ℚ) (B : Matrix (Fin d_W) (Fin h) ℚ) :
    ((1 - A * B).map (algebraMap ℚ K)) =
      1 - (A.map (algebraMap ℚ K)) * (B.map (algebraMap ℚ K)) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, map_sub, map_sum,
    map_mul]
  split_ifs <;> simp

private theorem eval_map_real_complex (f : ℝ[X]) (n : ℕ) :
    (f.map (algebraMap ℝ ℂ)).eval (n : ℂ) = Complex.ofReal (f.eval (n : ℝ)) := by
  rw [Polynomial.eval_map]
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [eval₂_add, Polynomial.eval_add, Complex.ofReal_add, ihp, ihq]
  | monomial k c =>
    simp only [eval₂_monomial, Polynomial.eval_monomial, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_natCast]
    rfl

private theorem phase_regularize_keepW_bounded
    {m k h d_W : ℕ}
    (P_mat : Matrix (Fin m) (Fin k) ℚ[X])
    (E_stack : Matrix (Fin h) (Fin k) ℚ[X])
    (L_deg : ℕ) (_hL_pos : 1 ≤ L_deg)
    (hP_deg : ∀ i j, (P_mat i j).natDegree ≤ L_deg)
    (hE_deg : ∀ i j, (E_stack i j).natDegree ≤ L_deg)
    (C : Matrix (Fin h) (Fin h) ℚ)
    (I_W : Matrix (Fin h) (Fin d_W) ℚ)
    (P_W : Matrix (Fin d_W) (Fin h) ℚ)
    (M_W : Matrix (Fin d_W) (Fin d_W) ℚ)
    (hPW_IW : P_W * I_W = 1)
    (hC_IW : C * I_W = I_W * M_W)
    (α₀ : Fin d_W → ℚ)
    (h_step : ∀ (K : Type) [Field K] [Algebra ℚ K] (v : ℕ → Covers.Point K k),
      evalPolyMat P_mat v = 0 → ∀ n : ℕ,
      evalPolyMat E_stack v (n + 1) = (C.map (algebraMap ℚ K)) *ᵥ evalPolyMat E_stack v n)
    (Spec : Finset ℂ) (hSpec_ne : ∀ lam ∈ Spec, lam ≠ 0)
    (Pi_map : ℂ → Matrix (Fin d_W) (Fin d_W) ℂ)
    (e_vec : ℂ → (Fin d_W → ℂ))
    (hPi_idem : ∀ lam ∈ Spec, Pi_map lam * Pi_map lam = Pi_map lam)
    (_hPi_comm : ∀ lam ∈ Spec,
      Pi_map lam * (M_W.map (algebraMap ℚ ℂ)) = (M_W.map (algebraMap ℚ ℂ)) * Pi_map lam)
    (hPi_ann : ∀ lam ∈ Spec, ∀ (μ : ℂ) (D : ℕ) (w : Fin d_W → ℂ),
      ((M_W.map (algebraMap ℚ ℂ) - μ • 1) ^ D) *ᵥ w = 0 →
      Pi_map lam *ᵥ w = if μ = lam then w else 0)
    (hPi_sum : ∑ μ ∈ Spec, Pi_map μ = 1)
    (he_eval : ∀ lam ∈ Spec, ∀ n : ℕ,
      (e_vec lam) ⬝ᵥ (((M_W.map (algebraMap ℚ ℂ)) ^ n) *ᵥ (fun i => (α₀ i : ℂ))) = lam ^ n)
    (he_span : ∀ lam ∈ Spec, ∀ (b : Fin d_W → ℂ),
      Pi_map lam *ᵥ b = b → (e_vec lam) ⬝ᵥ b ≠ 0 →
      Submodule.span ℂ (Set.range fun r : Fin d_W =>
        ((M_W.map (algebraMap ℚ ℂ) - lam • 1) ^ r.val) *ᵥ b) =
        LinearMap.range (Pi_map lam).mulVecLin)
    (h_mode_ann : ∀ (μ : ℂ) (D : ℕ) (q : Fin k → ℂ[X]),
      (∀ ν, (q ν).natDegree ≤ D) →
      evalPolyMat P_mat (fun n ν => μ ^ n * (q ν).eval (n : ℂ)) = 0 →
      (((C.map (algebraMap ℚ ℂ)) - μ • 1) ^ (D + 1)) *ᵥ
        (evalPolyMat E_stack (fun n ν => μ ^ n * (q ν).eval (n : ℂ)) 0) = 0)
    (u : ℕ → Covers.Point ℝ k)
    (hu_eq : evalPolyMat P_mat u = 0)
    (hu_nn : ∀ n ν, 0 ≤ u n ν)
    (hu_often : ∀ ν N, ∃ n ≥ N, 0 < u n ν)
    (hu_orbit : ∀ n, evalPolyMat E_stack u n =
      ((I_W.map (algebraMap ℚ ℝ)) *ᵥ (((M_W.map (algebraMap ℚ ℝ)) ^ n) *ᵥ (fun i => (α₀ i : ℝ))))) :
    let D_star : ℕ := (L_deg + 1) * Fintype.card (PhaseCol Spec k)
    ∃ (t : Finset ℝ) (p : ℝ → Fin k → ℝ[X])
      (r_lead : Fin k → ℝ) (d_lead : Fin k → ℕ),
      (∀ ρ ∈ t, 0 < ρ) ∧
      (∀ ρ ∈ t, ∀ ν, (p ρ ν).natDegree ≤ D_star) ∧
      (∀ ν, r_lead ν ∈ t ∧ d_lead ν ≤ D_star) ∧
      let y_mode : ℝ → ℕ → Fin k → ℝ := fun ρ n ν => ρ ^ n * (p ρ ν).eval (n : ℝ)
      let y : ℕ → Fin k → ℝ := fun n ν => ∑ ρ ∈ t, y_mode ρ n ν
      (∀ ρ ∈ t, evalPolyMat P_mat (y_mode ρ) = 0) ∧
      evalPolyMat P_mat y = 0 ∧
      (∀ n ν, 0 < y n ν) ∧
      (∀ ν : Fin k,
        p (r_lead ν) ν ≠ 0 ∧
        (p (r_lead ν) ν).natDegree = d_lead ν ∧
        0 < (p (r_lead ν) ν).coeff (d_lead ν) ∧
        (∀ ρ ∈ t, r_lead ν < ρ → p ρ ν = 0) ∧
        (¬ RegularSigns.Polynomial.BoundedSum (fun n => u n ν) → 1 ≤ r_lead ν)) ∧
      (evalPolyMat E_stack y 0 =
        (I_W.map (algebraMap ℚ ℝ)) *ᵥ ((P_W.map (algebraMap ℚ ℝ)) *ᵥ evalPolyMat E_stack y 0)) ∧
      (∀ ρ ∈ t, evalPolyMat E_stack (y_mode ρ) 0 =
        (I_W.map (algebraMap ℚ ℝ)) *ᵥ ((P_W.map (algebraMap ℚ ℝ)) *ᵥ evalPolyMat E_stack (y_mode ρ) 0)) ∧
      (∀ lam ∈ Spec, ∀ w : Fin d_W → ℂ, Pi_map lam *ᵥ w = w →
        ∃ q : Fin k → ℂ[X],
          (∀ ν, (q ν).natDegree ≤ D_star) ∧
          (∀ ν, q ν ≠ 0 → ‖lam‖ < r_lead ν ∨ (‖lam‖ = r_lead ν ∧ (q ν).natDegree ≤ d_lead ν)) ∧
          evalPolyMat P_mat (fun n ν => lam ^ n * (q ν).eval (n : ℂ)) = 0 ∧
          evalPolyMat E_stack (fun n ν => lam ^ n * (q ν).eval (n : ℂ)) 0 =
            (I_W.map (algebraMap ℚ ℂ)) *ᵥ w) := by
  classical
  let K_tot := Fintype.card (PhaseCol Spec k)
  let eJ : PhaseCol Spec k ≃ Fin K_tot := Fintype.equivFin (PhaseCol Spec k)
  let T_full := phaseMatrix Spec L_deg P_mat E_stack I_W P_W e_vec eJ
  let Q_W : Matrix (Fin h) (Fin k) ℚ[X] := (1 - I_W * P_W).map Polynomial.C * E_stack
  have hQ_deg : ∀ i j, (Q_W i j).natDegree ≤ L_deg :=
    const_mul_natDegree_le L_deg (1 - I_W * P_W) E_stack hE_deg
  have hPhase_ne : ∀ ω ∈ PhaseAll Spec, ω ≠ 0 := by
    intro ω hω
    rcases mem_insert.mp hω with rfl | himg
    · exact one_ne_zero
    · obtain ⟨lam, hlam, rfl⟩ := mem_image.mp himg
      exact phaseOf_ne_zero (hSpec_ne lam hlam)
  have hPhase_norm : ∀ ω ∈ PhaseAll Spec, ‖ω‖ = 1 := by
    intro ω hω
    rcases mem_insert.mp hω with rfl | himg
    · simp
    · obtain ⟨lam, hlam, rfl⟩ := mem_image.mp himg
      exact phaseOf_norm (hSpec_ne lam hlam)
  let U_init : ℕ → PhaseCol Spec k → ℝ := fun n c =>
    match c with
    | .inl ν => u n ν
    | .inr (.inl (ω, q, ν)) =>
      let z := ω.val⁻¹ ^ n * (u n ν : ℂ)
      match q with
      | 0 => u n ν + z.re
      | 1 => u n ν - z.re
      | 2 => u n ν + z.im
      | 3 => u n ν - z.im
    | .inr (.inr lam) => ‖lam.val‖ ^ n
  have hU_nn : ∀ n c, 0 ≤ U_init n c := by
    intro n c
    rcases c with ν | ⟨ω, q, ν⟩ | lam
    · exact hu_nn n ν
    · have hω_all : ω.val ∈ PhaseAll Spec := mem_of_mem_erase ω.2
      have hnorm : ‖ω.val⁻¹ ^ n * (u n ν : ℂ)‖ = u n ν := by
        rw [norm_mul, norm_pow, norm_inv, hPhase_norm ω.val hω_all, inv_one, one_pow, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (hu_nn n ν)]
      have hre : |(ω.val⁻¹ ^ n * (u n ν : ℂ)).re| ≤ u n ν :=
        (Complex.abs_re_le_norm _).trans_eq hnorm
      have him : |(ω.val⁻¹ ^ n * (u n ν : ℂ)).im| ≤ u n ν :=
        (Complex.abs_im_le_norm _).trans_eq hnorm
      fin_cases q
      · exact (abs_le.mp hre).1 |> fun h1 => by linarith
      · exact (abs_le.mp hre).2 |> fun h1 => by linarith
      · exact (abs_le.mp him).1 |> fun h1 => by linarith
      · exact (abs_le.mp him).2 |> fun h1 => by linarith
    · exact pow_nonneg (norm_nonneg _) n
  have hU_extract : ∀ ω ∈ PhaseAll Spec, ∀ n ν,
      extractV Spec ω (U_init n) ν = ω⁻¹ ^ n * (u n ν : ℂ) := by
    intro ω hω n ν
    by_cases h1 : ω = 1
    · subst h1
      simp [extractV, U_init]
    · have hω' : ω ∈ PhaseOther Spec := mem_erase.mpr ⟨h1, hω⟩
      rw [extractV, if_neg h1, dif_pos hω']
      dsimp only [U_init]
      apply Complex.ext <;> simp
  have hU_solves : Solves T_full (fun n j => U_init n (eJ.symm j)) := by
    rw [solves_phaseMatrix_iff]
    intro n r
    rcases r with ⟨ω, ν⟩ | ⟨ω, ν⟩ | ⟨ω, b, i⟩ | ⟨ω, b, i⟩ | ⟨lam, b⟩
    · simp only [phaseRowLin, LinearMap.coe_mk, AddHom.coe_mk, U_init]
      ring
    · simp only [phaseRowLin, LinearMap.coe_mk, AddHom.coe_mk, U_init]
      ring
    · have hω_ne : ω.val ≠ 0 := hPhase_ne ω.val ω.2
      have hwin : winPhaseMatLin Spec L_deg ω.val P_mat (fun t => U_init (n + t.val)) i =
          ω.val⁻¹ ^ n * (evalPolyMat (K := ℝ) P_mat u n i : ℂ) := by
        rw [winPhaseMatLin_slide]
        have heq : (fun s => extractV Spec ω.val (U_init s)) =
            fun s ν => ω.val⁻¹ ^ s * (u s ν : ℂ) := by
          funext s ν; exact hU_extract ω.val ω.2 s ν
        rw [heq, evalPolyMatPhase_inv_real L_deg hω_ne P_mat hP_deg u n i]
      simp only [phaseRowLin, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [hwin, hu_eq]
      simp [cPartLin]
    · have hω_ne : ω.val ≠ 0 := hPhase_ne ω.val ω.2
      have hQ_u : evalPolyMat (K := ℝ) Q_W u n = 0 := by
        rw [evalPolyMat_const_mul, hu_orbit n, Matrix.mulVec_mulVec]
        have hzero : ((1 - I_W * P_W).map (algebraMap ℚ ℝ)) * (I_W.map (algebraMap ℚ ℝ)) = 0 := by
          rw [← Matrix.map_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hPW_IW,
            Matrix.mul_one, sub_self]
          ext i j; simp
        rw [hzero, Matrix.zero_mulVec]
      have hwin : winPhaseMatLin Spec L_deg ω.val Q_W (fun t => U_init (n + t.val)) i =
          ω.val⁻¹ ^ n * (evalPolyMat (K := ℝ) Q_W u n i : ℂ) := by
        rw [winPhaseMatLin_slide]
        have heq : (fun s => extractV Spec ω.val (U_init s)) =
            fun s ν => ω.val⁻¹ ^ s * (u s ν : ℂ) := by
          funext s ν; exact hU_extract ω.val ω.2 s ν
        rw [heq, evalPolyMatPhase_inv_real L_deg hω_ne Q_W hQ_deg u n i]
      simp only [phaseRowLin, LinearMap.comp_apply, LinearMap.proj_apply]
      rw [hwin, hQ_u]
      simp [cPartLin]
    · let ω := phaseOf lam.val
      have hω_all : ω ∈ PhaseAll Spec := mem_insert_of_mem (mem_image_of_mem _ lam.2)
      have hω_ne : ω ≠ 0 := phaseOf_ne_zero (hSpec_ne lam.val lam.2)
      have hwin : winPhaseMatLin Spec L_deg ω E_stack (fun t => U_init (n + t.val)) =
          ω⁻¹ ^ n • (fun i => (evalPolyMat (K := ℝ) E_stack u n i : ℂ)) := by
        ext i
        rw [winPhaseMatLin_slide]
        have heq : (fun s => extractV Spec ω (U_init s)) =
            fun s ν => ω⁻¹ ^ s * (u s ν : ℂ) := by
          funext s ν; exact hU_extract ω hω_all s ν
        rw [heq, evalPolyMatPhase_inv_real L_deg hω_ne E_stack hE_deg u n i]
        rfl
      have hdot : e_vec lam.val ⬝ᵥ
          ((P_W.map (algebraMap ℚ ℂ)) *ᵥ
            winPhaseMatLin Spec L_deg ω E_stack (fun t => U_init (n + t.val))) =
          (‖lam.val‖ ^ n : ℂ) := by
        rw [hwin, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
        have hpow_lift : ∀ n i j,
            (((M_W.map (algebraMap ℚ ℝ)) ^ n) i j : ℂ) =
              ((M_W.map (algebraMap ℚ ℂ)) ^ n) i j := by
          intro n' i' j'
          induction n' generalizing i' j' with
          | zero => simp [Matrix.one_apply]; split_ifs <;> simp
          | succ n' ih =>
            simp only [pow_succ, Matrix.mul_apply, Complex.ofReal_sum, Complex.ofReal_mul]
            refine sum_congr rfl fun r _ => ?_
            rw [ih i' r, Matrix.map_apply, Matrix.map_apply, algebraMap_rat_cast_real,
              algebraMap_rat_cast_complex, Complex.ofReal_ratCast]
        have hlift : (fun i => (evalPolyMat (K := ℝ) E_stack u n i : ℂ)) =
            (I_W.map (algebraMap ℚ ℂ)) *ᵥ
              (((M_W.map (algebraMap ℚ ℂ)) ^ n) *ᵥ (fun i => (α₀ i : ℂ))) := by
          have horb := hu_orbit n
          ext i
          have hi := congrFun horb i
          rw [hi]
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, algebraMap_rat_cast_real,
            algebraMap_rat_cast_complex, Complex.ofReal_sum, Complex.ofReal_mul,
            Complex.ofReal_ratCast]
          refine sum_congr rfl fun j _ => ?_
          congr 1
          refine sum_congr rfl fun r _ => ?_
          rw [hpow_lift n j r]
        have hPW_IW_C : (P_W.map (algebraMap ℚ ℂ)) * (I_W.map (algebraMap ℚ ℂ)) = 1 := by
          rw [← Matrix.map_mul, hPW_IW]
          ext i j; simp [Matrix.one_apply]
        rw [hlift, Matrix.mulVec_mulVec, hPW_IW_C, Matrix.one_mulVec, he_eval lam.val lam.2 n,
          ← mul_pow, phaseOf_inv_mul_self (hSpec_ne lam.val lam.2)]
      simp only [phaseRowLin, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, U_init]
      rw [hdot]
      simp [cPartLin]
  let P_act : Fin K_tot → Prop := fun j => ∀ N, ∃ n ≥ N, 0 < U_init n (eJ.symm j)
  have h_time : ∀ j : Fin K_tot, ∃ N, ¬ P_act j → ∀ n ≥ N, U_init n (eJ.symm j) = 0 := by
    intro j
    by_cases hp : P_act j
    · exact ⟨0, fun no => (no hp).elim⟩
    · unfold P_act at hp
      push Not at hp
      obtain ⟨N, hN⟩ := hp
      exact ⟨N, fun _ n hn => le_antisymm (hN n hn) (hU_nn n _)⟩
  choose cut_zero hcut_zero using h_time
  let N_0 : ℕ := ∑ j : Fin K_tot, cut_zero j
  let J_act := { j : Fin K_tot // P_act j }
  let K_act := Fintype.card J_act
  let eAct : J_act ≃ Fin K_act := Fintype.equivFin J_act
  let T_act : Windows.Matrix (PhaseRow Spec m h k) L_deg K_act :=
    fun r t j => T_full r t (eAct.symm j).val
  let u_act : ℕ → Fin K_act → ℝ :=
    fun n j => U_init (n + N_0) (eJ.symm (eAct.symm j).val)
  have h_silent : ∀ (j : Fin K_tot), ¬ P_act j → ∀ n, U_init (n + N_0) (eJ.symm j) = 0 := by
    intro j hj n
    have hle : cut_zero j ≤ N_0 := single_le_sum (fun i _ => Nat.zero_le (cut_zero i)) (mem_univ j)
    exact hcut_zero j hj (n + N_0) (hle.trans (Nat.le_add_left _ _))
  have hu_act_solves : Solves T_act u_act := by
    intro n r
    have h0 := hU_solves (n + N_0) r
    have hsplit : (∑ t : Fin (L_deg + 2), ∑ j : Fin K_tot,
        T_full r t j * U_init (n + N_0 + t.val) (eJ.symm j)) =
        ∑ t : Fin (L_deg + 2), ∑ j : Fin K_act, T_act r t j * u_act (n + t.val) j := by
      refine sum_congr rfl fun t _ => ?_
      rw [← Fintype.sum_subtype_add_sum_subtype P_act (fun j =>
        T_full r t j * U_init (n + N_0 + t.val) (eJ.symm j))]
      have hzero_sum : ∑ j : { j : Fin K_tot // ¬ P_act j },
          T_full r t j.val * U_init (n + N_0 + t.val) (eJ.symm j.val) = 0 := by
        refine sum_eq_zero fun j _ => ?_
        have h1 : n + N_0 + t.val = (n + t.val) + N_0 := by omega
        rw [h1, h_silent j.val j.2, mul_zero]
      rw [hzero_sum, add_zero, ← Equiv.sum_comp eAct.symm]
      refine sum_congr rfl fun j _ => ?_
      simp only [T_act, u_act, show n + t.val + N_0 = n + N_0 + t.val by omega]
    exact hsplit.symm.trans h0
  have hu_act_nn : ∀ n j, 0 ≤ u_act n j := fun n j => hU_nn _ _
  have hu_act_often : ∀ j N, ∃ n ≥ N, 0 < u_act n j := by
    intro j N
    obtain ⟨n, hn, hpos⟩ := (eAct.symm j).2 (N + N_0)
    refine ⟨n - N_0, by omega, ?_⟩
    simpa only [u_act, show n - N_0 + N_0 = n by omega] using hpos
  obtain ⟨t, p_act, _ht_card, ht_pos, hp_solves, hp_deg, _ht_solves,
      ⟨N_pos, hN_pos⟩, h_lead_act⟩ :=
    Windows.lemma65 hu_act_solves hu_act_nn hu_act_often
  let D_star : ℕ := (L_deg + 1) * K_tot
  have hK_act_le : K_act ≤ K_tot := by
    simpa only [K_act, K_tot, Fintype.card_fin] using Fintype.card_subtype_le P_act
  have hp_deg_bound : (L_deg + 1) * K_act ≤ D_star :=
    Nat.mul_le_mul_left (L_deg + 1) hK_act_le
  have hpoly_act : ∀ (a : ℝ), a ∈ t → ∀ (j : Fin K_act),
      ∃ q : ℝ[X], q.natDegree ≤ D_star ∧ ∀ n : ℕ, p_act a n j = q.eval (n : ℝ) := by
    intro a ha j
    obtain ⟨q, hq_deg, hq_eval⟩ := Degree.real_polynomial (hp_deg a ha j)
    exact ⟨q, hq_deg.trans hp_deg_bound, hq_eval⟩
  choose q_act hq_act_deg hq_act_eval using hpoly_act
  let q_full : ℝ → PhaseCol Spec k → ℝ[X] := fun a c =>
    if ha : a ∈ t then
      if hc : P_act (eJ c) then q_act a ha (eAct ⟨eJ c, hc⟩) else 0
    else 0
  let p_pos_col : ℝ → PhaseCol Spec k → ℝ[X] := fun a c =>
    Polynomial.C (a ^ N_pos) * (q_full a c).comp (X + Polynomial.C (N_pos : ℝ))
  let U_pos_mode : ℝ → ℕ → PhaseCol Spec k → ℝ := fun a n c =>
    a ^ n * (p_pos_col a c).eval (n : ℝ)
  let U_pos : ℕ → PhaseCol Spec k → ℝ := fun n c =>
    ∑ a ∈ t, U_pos_mode a n c
  have hp_pos_col_deg : ∀ a ∈ t, ∀ c, (p_pos_col a c).natDegree ≤ D_star := by
    intro a ha c
    have h1 := (poly_shift_nat (q_full a c) a (ht_pos a ha).ne' N_pos).1
    refine h1.trans ?_
    by_cases hc : P_act (eJ c)
    · simp only [q_full, dif_pos ha, dif_pos hc]
      exact hq_act_deg a ha _
    · simp [q_full, dif_pos ha, dif_neg hc]
  have hU_pos_mode_eq : ∀ a ∈ t, ∀ n c,
      U_pos_mode a n c =
        if hc : P_act (eJ c) then
          a ^ (n + N_pos) * p_act a (n + N_pos) (eAct ⟨eJ c, hc⟩)
        else 0 := by
    intro a ha n c
    have hsh := (poly_shift_nat (q_full a c) a (ht_pos a ha).ne' N_pos).2.1 n
    change U_pos_mode a n c = _
    unfold U_pos_mode
    rw [hsh]
    by_cases hc : P_act (eJ c)
    · simp only [dif_pos hc, q_full, dif_pos ha]
      rw [hq_act_eval a ha (eAct ⟨eJ c, hc⟩) (n + N_pos)]
    · simp [q_full, dif_pos ha, dif_neg hc]
  have hU_pos_solves_mode : ∀ a ∈ t,
      Solves T_full (fun n j => U_pos_mode a n (eJ.symm j)) := by
    intro a ha n r
    have hsol := hp_solves a ha (n + N_pos) r
    have hsplit : (∑ s : Fin (L_deg + 2), ∑ j : Fin K_tot,
        T_full r s j * U_pos_mode a (n + s.val) (eJ.symm j)) =
        ∑ s : Fin (L_deg + 2), ∑ j : Fin K_act,
          T_act r s j * (a ^ (n + N_pos + s.val) * p_act a (n + N_pos + s.val) j) := by
      refine sum_congr rfl fun s _ => ?_
      rw [← Fintype.sum_subtype_add_sum_subtype P_act (fun j =>
        T_full r s j * U_pos_mode a (n + s.val) (eJ.symm j))]
      have hzero_sum : ∑ j : { j : Fin K_tot // ¬ P_act j },
          T_full r s j.val * U_pos_mode a (n + s.val) (eJ.symm j.val) = 0 := by
        refine sum_eq_zero fun j _ => ?_
        rw [hU_pos_mode_eq a ha (n + s.val) (eJ.symm j.val)]
        have hnot : ¬ P_act (eJ (eJ.symm j.val)) := by simpa using j.2
        rw [dif_neg hnot, mul_zero]
      rw [hzero_sum, add_zero, ← Equiv.sum_comp eAct.symm]
      refine sum_congr rfl fun j _ => ?_
      rw [hU_pos_mode_eq a ha (n + s.val) (eJ.symm (eAct.symm j).val)]
      have hP : P_act (eJ (eJ.symm (eAct.symm j).val)) := by
        simpa using (eAct.symm j).2
      rw [dif_pos hP]
      have heq_idx : eAct ⟨eJ (eJ.symm (eAct.symm j).val), hP⟩ = j := by
        apply eAct.symm.injective
        ext
        simp
      rw [heq_idx, show n + s.val + N_pos = n + N_pos + s.val by omega]
    rw [hsplit]
    exact hsol
  have hU_pos_solves : Solves T_full (fun n j => U_pos n (eJ.symm j)) := by
    intro n r
    have hsum : (∑ s : Fin (L_deg + 2), ∑ j : Fin K_tot,
        T_full r s j * U_pos (n + s.val) (eJ.symm j)) =
        ∑ a ∈ t, ∑ s : Fin (L_deg + 2), ∑ j : Fin K_tot,
          T_full r s j * U_pos_mode a (n + s.val) (eJ.symm j) := by
      simp only [U_pos, mul_sum]
      calc
        ∑ s : Fin (L_deg + 2), ∑ j : Fin K_tot, ∑ a ∈ t,
            T_full r s j * U_pos_mode a (n + s.val) (eJ.symm j)
          = ∑ s : Fin (L_deg + 2), ∑ a ∈ t, ∑ j : Fin K_tot,
              T_full r s j * U_pos_mode a (n + s.val) (eJ.symm j) :=
            sum_congr rfl fun s _ => sum_comm
        _ = ∑ a ∈ t, ∑ s : Fin (L_deg + 2), ∑ j : Fin K_tot,
              T_full r s j * U_pos_mode a (n + s.val) (eJ.symm j) := sum_comm
    rw [hsum]
    exact sum_eq_zero fun a ha => hU_pos_solves_mode a ha n r
  have h_orig_act : ∀ ν : Fin k, P_act (eJ (.inl ν)) := by
    intro ν N
    obtain ⟨n, hn, hpos⟩ := hu_often ν N
    exact ⟨n, hn, by simpa [U_init] using hpos⟩
  have h_marker_act : ∀ lam : Spec, P_act (eJ (.inr (.inr lam))) := by
    intro lam N
    exact ⟨N, le_rfl, by simpa [U_init] using pow_pos (norm_pos_iff.mpr (hSpec_ne lam.val lam.2)) N⟩
  have hU_pos_nn : ∀ n c, 0 ≤ U_pos n c := by
    intro n c
    by_cases hc : P_act (eJ c)
    · have hle := hN_pos (n + N_pos) (by omega) (eAct ⟨eJ c, hc⟩)
      have heq : U_pos n c = realize t p_act (n + N_pos) (eAct ⟨eJ c, hc⟩) := by
        unfold U_pos realize
        refine sum_congr rfl fun a ha => ?_
        rw [hU_pos_mode_eq a ha n c, dif_pos hc]
      rw [heq]
      exact hle.le
    · have hz : U_pos n c = 0 := by
        unfold U_pos
        refine sum_eq_zero fun a ha => ?_
        rw [hU_pos_mode_eq a ha n c, dif_neg hc]
      rw [hz]
  have hU_pos_active_pos : ∀ c, P_act (eJ c) → ∀ n, 0 < U_pos n c := by
    intro c hc n
    have heq : U_pos n c = realize t p_act (n + N_pos) (eAct ⟨eJ c, hc⟩) := by
      unfold U_pos realize
      refine sum_congr rfl fun a ha => ?_
      rw [hU_pos_mode_eq a ha n c, dif_pos hc]
    rw [heq]
    exact hN_pos (n + N_pos) (by omega) (eAct ⟨eJ c, hc⟩)
  let p : ℝ → Fin k → ℝ[X] := fun ρ ν => p_pos_col ρ (.inl ν)
  have h_lead_choose : ∀ ν : Fin k, ∃ a ∈ t,
      (∀ n, 1 ≤ p_act a n (eAct ⟨eJ (.inl ν), h_orig_act ν⟩)) ∧
      (∀ b ∈ t, a < b → ∀ n, p_act b n (eAct ⟨eJ (.inl ν), h_orig_act ν⟩) = 0) ∧
      Margin a 0 (fun n => realize t p_act n (eAct ⟨eJ (.inl ν), h_orig_act ν⟩)) ∧
      (¬ RegularSigns.Polynomial.BoundedSum (fun n => u n ν) → 1 ≤ a) := by
    intro ν
    obtain ⟨a, ha, hge1, htop, hmar, hdiv⟩ := h_lead_act (eAct ⟨eJ (.inl ν), h_orig_act ν⟩)
    refine ⟨a, ha, hge1, htop, hmar, fun hnot => hdiv fun hb => hnot ?_⟩
    have hu_eq' : (fun n => u_act n (eAct ⟨eJ (.inl ν), h_orig_act ν⟩)) =
        fun n => u (n + N_0) ν := by
      funext n
      simp [u_act, U_init]
    rw [hu_eq'] at hb
    exact boundedSum_of_shift (fun n => hu_nn n ν) N_0 hb
  choose r_lead hr_mem hr_ge1 hr_top hr_margin hr_div using h_lead_choose
  let d_lead : Fin k → ℕ := fun ν => (p (r_lead ν) ν).natDegree
  have h_p_top : ∀ ν : Fin k, ∀ ρ ∈ t, r_lead ν < ρ → p ρ ν = 0 := by
    intro ν ρ hρ hgt
    have hev : ∀ n : ℕ, (q_full ρ (.inl ν)).eval (n : ℝ) = 0 := by
      intro n
      simp only [q_full, dif_pos hρ, dif_pos (h_orig_act ν)]
      rw [← hq_act_eval ρ hρ _ n]
      exact hr_top ν ρ hρ hgt n
    have hq0 : q_full ρ (.inl ν) = 0 := realPoly_eq_zero_of_eval_nat_zero _ hev
    exact (poly_shift_nat (q_full ρ (.inl ν)) ρ (ht_pos ρ hρ).ne' N_pos).2.2.mpr hq0
  have h_y_margin : ∀ ν : Fin k,
      Margin (r_lead ν) 0 (expPolySum t (fun ρ => p ρ ν)) := by
    intro ν
    obtain ⟨c, hc, N, hN⟩ := hr_margin ν
    refine ⟨c * (r_lead ν) ^ N_pos, mul_pos hc (pow_pos (ht_pos _ (hr_mem ν)) N_pos),
      N, fun n hn => ?_⟩
    have heq : expPolySum t (fun ρ => p ρ ν) n =
        realize t p_act (n + N_pos) (eAct ⟨eJ (.inl ν), h_orig_act ν⟩) := by
      unfold expPolySum realize
      refine sum_congr rfl fun a ha => ?_
      have hm := hU_pos_mode_eq a ha n (.inl ν)
      rw [dif_pos (h_orig_act ν)] at hm
      exact hm
    rw [heq]
    have h1 := hN (n + N_pos) (by omega)
    simp only [RegularSigns.monomial, pow_zero, mul_one, pow_add] at h1 ⊢
    linarith [h1]
  have h_lead_prop : ∀ ν : Fin k,
      p (r_lead ν) ν ≠ 0 ∧ (p (r_lead ν) ν).natDegree = d_lead ν ∧
      0 < (p (r_lead ν) ν).coeff (d_lead ν) := by
    intro ν
    obtain ⟨hne, hpos⟩ := expPolySum_leading_pos ht_pos
      (fun ρ hρ => hp_pos_col_deg ρ hρ (.inl ν)) (hr_mem ν) (h_p_top ν) (h_y_margin ν)
    exact ⟨hne, rfl, hpos⟩
  let y_mode : ℝ → ℕ → Fin k → ℝ := fun ρ n ν => ρ ^ n * (p ρ ν).eval (n : ℝ)
  let y : ℕ → Fin k → ℝ := fun n ν => ∑ ρ ∈ t, y_mode ρ n ν
  have hy_mode_P : ∀ ρ ∈ t, evalPolyMat P_mat (y_mode ρ) = 0 := by
    intro ρ hρ
    have hsol := (solves_phaseMatrix_iff Spec L_deg P_mat E_stack I_W P_W e_vec eJ
      (U_pos_mode ρ)).mp (hU_pos_solves_mode ρ hρ)
    funext n i
    have hrow := hsol n (.inr (.inr (.inl (⟨1, mem_insert_self _ _⟩, true, i))))
    have hex : (fun s => extractV Spec 1 (U_pos_mode ρ s)) =
        fun s ν => (y_mode ρ s ν : ℂ) := by
      funext s ν
      simp [extractV, y_mode, p, U_pos_mode]
    have hwin : winPhaseMatLin Spec L_deg 1 P_mat (fun t => U_pos_mode ρ (n + t.val)) i =
        (evalPolyMat (K := ℝ) P_mat (y_mode ρ) n i : ℂ) := by
      rw [winPhaseMatLin_slide, hex]
      have h1 := evalPolyMatPhase_inv_real L_deg (ω := 1) one_ne_zero P_mat hP_deg (y_mode ρ) n i
      simpa only [inv_one, one_pow, one_mul] using h1
    simp only [phaseRowLin, LinearMap.comp_apply, LinearMap.proj_apply, hwin, cPartLin,
      if_true] at hrow
    exact hrow
  have hy_P : evalPolyMat P_mat y = 0 := by
    funext n i
    have hsum : evalPolyMat P_mat y n i = ∑ ρ ∈ t, evalPolyMat P_mat (y_mode ρ) n i := by
      unfold evalPolyMat
      rw [sum_comm]
      refine sum_congr rfl fun ν _ => ?_
      exact evalScalarPoly_fun_sum t (P_mat i ν) (fun ρ s => y_mode ρ s ν) n
    rw [hsum]
    exact sum_eq_zero fun ρ hρ => congrFun (congrFun (hy_mode_P ρ hρ) n) i
  have hy_pos : ∀ n ν, 0 < y n ν := by
    intro n ν
    exact hU_pos_active_pos (.inl ν) (h_orig_act ν) n
  have hy_mode_W : ∀ ρ ∈ t, evalPolyMat E_stack (y_mode ρ) 0 =
      (I_W.map (algebraMap ℚ ℝ)) *ᵥ ((P_W.map (algebraMap ℚ ℝ)) *ᵥ evalPolyMat E_stack (y_mode ρ) 0) := by
    intro ρ hρ
    have hsol := (solves_phaseMatrix_iff Spec L_deg P_mat E_stack I_W P_W e_vec eJ
      (U_pos_mode ρ)).mp (hU_pos_solves_mode ρ hρ)
    have hQ0 : evalPolyMat Q_W (y_mode ρ) 0 = 0 := by
      ext i
      have hrow := hsol 0 (.inr (.inr (.inr (.inl (⟨1, mem_insert_self _ _⟩, true, i)))))
      have hex : (fun s => extractV Spec 1 (U_pos_mode ρ s)) =
          fun s ν => (y_mode ρ s ν : ℂ) := by
        funext s ν
        simp [extractV, y_mode, p, U_pos_mode]
      have hwin : winPhaseMatLin Spec L_deg 1 Q_W (fun t => U_pos_mode ρ (0 + t.val)) i =
          (evalPolyMat (K := ℝ) Q_W (y_mode ρ) 0 i : ℂ) := by
        rw [winPhaseMatLin_slide, hex]
        have h1 := evalPolyMatPhase_inv_real L_deg (ω := 1) one_ne_zero Q_W hQ_deg (y_mode ρ) 0 i
        simpa only [inv_one, one_pow, one_mul] using h1
      simp only [phaseRowLin, LinearMap.comp_apply, LinearMap.proj_apply, zero_add] at hrow
      rw [show (fun t : Fin (L_deg + 1) => U_pos_mode ρ t.val) =
          fun t : Fin (L_deg + 1) => U_pos_mode ρ (0 + t.val) by funext t; simp,
        hwin] at hrow
      simpa [cPartLin] using hrow
    rw [evalPolyMat_const_mul, mat_one_sub_mul_map I_W P_W, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at hQ0
    exact sub_eq_zero.mp hQ0
  have hy_W : evalPolyMat E_stack y 0 =
      (I_W.map (algebraMap ℚ ℝ)) *ᵥ ((P_W.map (algebraMap ℚ ℝ)) *ᵥ evalPolyMat E_stack y 0) := by
    have heq : evalPolyMat E_stack y 0 = ∑ ρ ∈ t, evalPolyMat E_stack (y_mode ρ) 0 := by
      ext i
      unfold evalPolyMat
      rw [Finset.sum_apply, sum_comm]
      refine sum_congr rfl fun ν _ => ?_
      exact evalScalarPoly_fun_sum t (E_stack i ν) (fun ρ s => y_mode ρ s ν) 0
    rw [heq, Matrix.mulVec_sum, Matrix.mulVec_sum]
    exact sum_congr rfl fun ρ hρ => hy_mode_W ρ hρ
  refine ⟨t, p, r_lead, d_lead, ht_pos,
    fun ρ hρ ν => hp_pos_col_deg ρ hρ (.inl ν),
    fun ν => ⟨hr_mem ν, (h_lead_prop ν).2.1 ▸ hp_pos_col_deg (r_lead ν) (hr_mem ν) (.inl ν)⟩,
    hy_mode_P, hy_P, hy_pos,
    fun ν => ⟨(h_lead_prop ν).1, (h_lead_prop ν).2.1, (h_lead_prop ν).2.2,
      h_p_top ν, hr_div ν⟩,
    hy_W, hy_mode_W, ?_⟩
  intro lam hlam w hw_fix
  let I_W_C : Matrix (Fin h) (Fin d_W) ℂ := I_W.map (algebraMap ℚ ℂ)
  let P_W_C : Matrix (Fin d_W) (Fin h) ℂ := P_W.map (algebraMap ℚ ℂ)
  let C_C : Matrix (Fin h) (Fin h) ℂ := C.map (algebraMap ℚ ℂ)
  let M_W_C : Matrix (Fin d_W) (Fin d_W) ℂ := M_W.map (algebraMap ℚ ℂ)
  let V_pred : (Fin d_W → ℂ) → Prop := fun z =>
    ∃ q : Fin k → ℂ[X],
      (∀ ν, (q ν).natDegree ≤ D_star) ∧
      (∀ ν, q ν ≠ 0 → ‖lam‖ < r_lead ν ∨ (‖lam‖ = r_lead ν ∧ (q ν).natDegree ≤ d_lead ν)) ∧
      evalPolyMat P_mat (fun n ν => lam ^ n * (q ν).eval (n : ℂ)) = 0 ∧
      evalPolyMat E_stack (fun n ν => lam ^ n * (q ν).eval (n : ℂ)) 0 = I_W_C *ᵥ z
  let V_sub : Submodule ℂ (Fin d_W → ℂ) :=
    { carrier := { z | V_pred z }
      zero_mem' := by
        refine ⟨0, fun ν => by simp, fun ν h => (h rfl).elim, ?_, ?_⟩
        · ext n i; simp [evalPolyMat, evalScalarPoly_fun_zero]
        · simp [show (fun (n : ℕ) (ν : Fin k) => (0 : ℂ)) = 0 from rfl]
      add_mem' := by
        rintro z₁ z₂ ⟨q₁, hdeg₁, hcap₁, hP₁, hE₁⟩ ⟨q₂, hdeg₂, hcap₂, hP₂, hE₂⟩
        refine ⟨q₁ + q₂, fun ν => (natDegree_add_le _ _).trans (max_le (hdeg₁ ν) (hdeg₂ ν)),
          fun ν hne => ?_, ?_, ?_⟩
        · have hne12 : q₁ ν ≠ 0 ∨ q₂ ν ≠ 0 := by
            by_contra hboth
            push Not at hboth
            apply hne
            simp [hboth.1, hboth.2]
          by_cases hlt : ‖lam‖ < r_lead ν
          · exact .inl hlt
          · refine .inr ⟨?_, ?_⟩
            · rcases hne12 with h1 | h2
              · exact (hcap₁ ν h1).resolve_left hlt |>.1
              · exact (hcap₂ ν h2).resolve_left hlt |>.1
            · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
              · by_cases h1 : q₁ ν = 0
                · simp [h1]
                · exact (hcap₁ ν h1).resolve_left hlt |>.2
              · by_cases h2 : q₂ ν = 0
                · simp [h2]
                · exact (hcap₂ ν h2).resolve_left hlt |>.2
        · have hfun : (fun (n : ℕ) (ν : Fin k) => lam ^ n * ((q₁ + q₂) ν).eval (n : ℂ)) =
              fun (n : ℕ) (ν : Fin k) =>
                lam ^ n * (q₁ ν).eval (n : ℂ) + lam ^ n * (q₂ ν).eval (n : ℂ) := by
            funext n ν; simp [mul_add]
          rw [hfun, evalPolyMat_fun_add, hP₁, hP₂, add_zero]
        · have hfun : (fun (n : ℕ) (ν : Fin k) => lam ^ n * ((q₁ + q₂) ν).eval (n : ℂ)) =
              fun (n : ℕ) (ν : Fin k) =>
                lam ^ n * (q₁ ν).eval (n : ℂ) + lam ^ n * (q₂ ν).eval (n : ℂ) := by
            funext n ν; simp [mul_add]
          rw [hfun, evalPolyMat_fun_add, Pi.add_apply, hE₁, hE₂, Matrix.mulVec_add]
      smul_mem' := by
        rintro c z ⟨q, hdeg, hcap, hP, hE⟩
        refine ⟨fun ν => Polynomial.C c * q ν, fun ν => (natDegree_C_mul_le _ _).trans (hdeg ν),
          fun ν hne => ?_, ?_, ?_⟩
        · have hqnz : q ν ≠ 0 := right_ne_zero_of_mul hne
          rcases hcap ν hqnz with hlt | ⟨heq, hle⟩
          · exact .inl hlt
          · exact .inr ⟨heq, (natDegree_C_mul_le _ _).trans hle⟩
        · have hfun : (fun (n : ℕ) (ν : Fin k) => lam ^ n * (Polynomial.C c * q ν).eval (n : ℂ)) =
              fun (n : ℕ) (ν : Fin k) => c * (lam ^ n * (q ν).eval (n : ℂ)) := by
            funext n ν; simp only [eval_mul, eval_C]; ring
          rw [hfun]
          funext n
          rw [evalPolyMat_fun_smul, hP, Pi.zero_apply, smul_zero]
        · have hfun : (fun (n : ℕ) (ν : Fin k) => lam ^ n * (Polynomial.C c * q ν).eval (n : ℂ)) =
              fun (n : ℕ) (ν : Fin k) => c * (lam ^ n * (q ν).eval (n : ℂ)) := by
            funext n ν; simp only [eval_mul, eval_C]; ring
          rw [hfun, evalPolyMat_fun_smul, hE, Matrix.mulVec_smul] }
  have hV_inv : ∀ z ∈ V_sub, ((M_W_C - lam • 1) *ᵥ z) ∈ V_sub := by
    rintro z ⟨q, hdeg, hcap, hP, hE⟩
    let q' : Fin k → ℂ[X] := fun ν => Polynomial.C lam * ((q ν).comp (X + 1) - q ν)
    have hq'_deg : ∀ ν, (q' ν).natDegree ≤ (q ν).natDegree := by
      intro ν
      refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le ?_ le_rfl))
      rw [natDegree_comp, show (X + (1 : ℂ[X])) = X + Polynomial.C 1 by simp,
        natDegree_X_add_C, mul_one]
    let v_q : ℕ → Fin k → ℂ := fun n ν => lam ^ n * (q ν).eval (n : ℂ)
    have hfun : (fun (n : ℕ) (ν : Fin k) => lam ^ n * (q' ν).eval (n : ℂ)) =
        fun (n : ℕ) (ν : Fin k) => v_q (n + 1) ν - lam * v_q n ν := by
      funext n ν
      simp only [v_q, q', eval_mul, eval_C, eval_sub, eval_comp, eval_add, eval_X, eval_one,
        Nat.cast_add, Nat.cast_one, pow_succ']
      ring
    refine ⟨q', fun ν => (hq'_deg ν).trans (hdeg ν), fun ν hne => ?_, ?_, ?_⟩
    · have hqnz : q ν ≠ 0 := by
        intro hz
        apply hne
        simp [q', hz]
      rcases hcap ν hqnz with hlt | ⟨heq, hle⟩
      · exact .inl hlt
      · exact .inr ⟨heq, (hq'_deg ν).trans hle⟩
    · rw [hfun, evalPolyMat_fun_sub]
      funext n
      rw [Pi.sub_apply, evalPolyMat_shift P_mat v_q n, evalPolyMat_fun_smul P_mat lam v_q n,
        hP, Pi.zero_apply, Pi.zero_apply, smul_zero, sub_zero]
    · rw [hfun, evalPolyMat_fun_sub, Pi.sub_apply, evalPolyMat_shift E_stack v_q 0,
        evalPolyMat_fun_smul E_stack lam v_q 0,
        h_step ℂ v_q hP 0, hE, Matrix.mulVec_mulVec,
        show C_C * I_W_C = I_W_C * M_W_C by
          rw [← Matrix.map_mul, ← Matrix.map_mul, hC_IW],
        ← Matrix.mulVec_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_sub,
        Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  let ω := phaseOf lam
  have hω_all : ω ∈ PhaseAll Spec := mem_insert_of_mem (mem_image_of_mem _ hlam)
  have hω_ne : ω ≠ 0 := phaseOf_ne_zero (hSpec_ne lam hlam)
  let q_re : ℝ → Fin k → ℝ[X] := fun ρ ν =>
    if h1 : ω = 1 then p_pos_col ρ (.inl ν)
    else
      let hω' : ω ∈ PhaseOther Spec := mem_erase.mpr ⟨h1, hω_all⟩
      Polynomial.C (1 / 2 : ℝ) * (p_pos_col ρ (.inr (.inl (⟨ω, hω'⟩, 0, ν))) -
        p_pos_col ρ (.inr (.inl (⟨ω, hω'⟩, 1, ν))))
  let q_im : ℝ → Fin k → ℝ[X] := fun ρ ν =>
    if h1 : ω = 1 then 0
    else
      let hω' : ω ∈ PhaseOther Spec := mem_erase.mpr ⟨h1, hω_all⟩
      Polynomial.C (1 / 2 : ℝ) * (p_pos_col ρ (.inr (.inl (⟨ω, hω'⟩, 2, ν))) -
        p_pos_col ρ (.inr (.inl (⟨ω, hω'⟩, 3, ν))))
  let q_C : ℝ → Fin k → ℂ[X] := fun ρ ν =>
    (q_re ρ ν).map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * (q_im ρ ν).map (algebraMap ℝ ℂ)
  have hq_re_deg : ∀ ρ ∈ t, ∀ ν, (q_re ρ ν).natDegree ≤ D_star := by
    intro ρ hρ ν
    dsimp only [q_re]
    split_ifs with h1
    · exact hp_pos_col_deg ρ hρ (.inl ν)
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
        (max_le (hp_pos_col_deg ρ hρ _) (hp_pos_col_deg ρ hρ _)))
  have hq_im_deg : ∀ ρ ∈ t, ∀ ν, (q_im ρ ν).natDegree ≤ D_star := by
    intro ρ hρ ν
    dsimp only [q_im]
    split_ifs with h1
    · simp
    · exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans
        (max_le (hp_pos_col_deg ρ hρ _) (hp_pos_col_deg ρ hρ _)))
  have hq_C_deg : ∀ ρ ∈ t, ∀ ν, (q_C ρ ν).natDegree ≤ D_star := by
    intro ρ hρ ν
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_map_le.trans (hq_re_deg ρ hρ ν)
    · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hq_im_deg ρ hρ ν))
  have h_extract_mode : ∀ ρ ∈ t, ∀ n ν,
      extractV Spec ω (U_pos_mode ρ n) ν = (ρ : ℂ) ^ n * (q_C ρ ν).eval (n : ℂ) := by
    intro ρ hρ n ν
    simp only [q_C, eval_add, eval_mul, eval_C, eval_map_real_complex, q_re, q_im]
    rw [← Complex.ofReal_pow]
    split_ifs with h1
    · simp [extractV, h1, U_pos_mode]
    · have hω' : ω ∈ PhaseOther Spec := mem_erase.mpr ⟨h1, hω_all⟩
      rw [extractV, if_neg h1, dif_pos hω']
      simp only [U_pos_mode, eval_mul, eval_C, eval_sub, Complex.ofReal_pow]
      rw [← Complex.ofReal_pow]
      apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re,
        Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] <;> ring
  have hU_pos_re_im : ∀ ν,
      (∀ n, |expPolySum t (fun ρ => q_re ρ ν) n| ≤ expPolySum t (fun ρ => p ρ ν) n) ∧
      (∀ n, |expPolySum t (fun ρ => q_im ρ ν) n| ≤ expPolySum t (fun ρ => p ρ ν) n) := by
    intro ν
    have hsol_pos := (solves_phaseMatrix_iff Spec L_deg P_mat E_stack I_W P_W e_vec eJ
      U_pos).mp hU_pos_solves
    have hre_pair : ∀ (ω' : PhaseOther Spec) (ν' : Fin k) (n : ℕ),
        U_pos n (.inr (.inl (ω', 0, ν'))) + U_pos n (.inr (.inl (ω', 1, ν'))) -
          2 * U_pos n (.inl ν') = 0 := by
      intro ω' ν' n
      simpa [phaseRowLin] using hsol_pos n (.inl (ω', ν'))
    have him_pair : ∀ (ω' : PhaseOther Spec) (ν' : Fin k) (n : ℕ),
        U_pos n (.inr (.inl (ω', 2, ν'))) + U_pos n (.inr (.inl (ω', 3, ν'))) -
          2 * U_pos n (.inl ν') = 0 := by
      intro ω' ν' n
      simpa [phaseRowLin] using hsol_pos n (.inr (.inl (ω', ν')))
    have h_sum_re : ∀ n, expPolySum t (fun ρ => q_re ρ ν) n = (extractV Spec ω (U_pos n) ν).re := by
      intro n
      unfold expPolySum
      have hex_sum : extractV Spec ω (U_pos n) ν =
          ∑ ρ ∈ t, extractV Spec ω (U_pos_mode ρ n) ν := by
        have hU_fun : U_pos n = ∑ ρ ∈ t, U_pos_mode ρ n := by
          ext c; simp [U_pos]
        rw [hU_fun]
        have hlin := congrFun (map_sum (extractVLin Spec ω) (fun ρ => U_pos_mode ρ n) t) ν
        simp only [Finset.sum_apply] at hlin
        exact hlin
      rw [hex_sum, Complex.re_sum]
      refine sum_congr rfl fun ρ hρ => ?_
      rw [h_extract_mode ρ hρ n ν]
      have hC_re : ((ρ : ℂ) ^ n * (q_C ρ ν).eval (n : ℂ)).re =
          ρ ^ n * (q_re ρ ν).eval (n : ℝ) := by
        simp only [q_C, eval_add, eval_mul, eval_C, eval_map_real_complex]
        rw [← Complex.ofReal_pow]
        simp only [Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      exact hC_re.symm
    have h_sum_im : ∀ n, expPolySum t (fun ρ => q_im ρ ν) n = (extractV Spec ω (U_pos n) ν).im := by
      intro n
      unfold expPolySum
      have hex_sum : extractV Spec ω (U_pos n) ν =
          ∑ ρ ∈ t, extractV Spec ω (U_pos_mode ρ n) ν := by
        have hU_fun : U_pos n = ∑ ρ ∈ t, U_pos_mode ρ n := by
          ext c; simp [U_pos]
        rw [hU_fun]
        have hlin := congrFun (map_sum (extractVLin Spec ω) (fun ρ => U_pos_mode ρ n) t) ν
        simp only [Finset.sum_apply] at hlin
        exact hlin
      rw [hex_sum, Complex.im_sum]
      refine sum_congr rfl fun ρ hρ => ?_
      rw [h_extract_mode ρ hρ n ν]
      have hC_im : ((ρ : ℂ) ^ n * (q_C ρ ν).eval (n : ℂ)).im =
          ρ ^ n * (q_im ρ ν).eval (n : ℝ) := by
        simp only [q_C, eval_add, eval_mul, eval_C, eval_map_real_complex]
        rw [← Complex.ofReal_pow]
        simp only [Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
        ring
      exact hC_im.symm
    have hy_sum_eq : ∀ n, expPolySum t (fun ρ => p ρ ν) n = U_pos n (.inl ν) := fun _ => rfl
    constructor
    · intro n
      rw [h_sum_re n, hy_sum_eq n]
      exact (extractV_re_im_bound Spec ω hω_all (U_pos n) (hU_pos_nn n)
        (fun ω' ν' => hre_pair ω' ν' n) (fun ω' ν' => him_pair ω' ν' n) ν).1
    · intro n
      rw [h_sum_im n, hy_sum_eq n]
      exact (extractV_re_im_bound Spec ω hω_all (U_pos n) (hU_pos_nn n)
        (fun ω' ν' => hre_pair ω' ν' n) (fun ω' ν' => him_pair ω' ν' n) ν).2
  have hq_C_cap : ∀ ρ ∈ t, ∀ ν, q_C ρ ν ≠ 0 →
      ρ < r_lead ν ∨ (ρ = r_lead ν ∧ (q_C ρ ν).natDegree ≤ d_lead ν) := by
    intro ρ hρ ν hqnz
    have hre_cap := expPolySum_cap_of_abs_le ht_pos
      (fun a ha => hp_pos_col_deg a ha (.inl ν)) (fun a ha => hq_re_deg a ha ν)
      (hr_mem ν) (h_p_top ν) (h_lead_prop ν).2.1 (hU_pos_re_im ν).1 ρ hρ
    have him_cap := expPolySum_cap_of_abs_le ht_pos
      (fun a ha => hp_pos_col_deg a ha (.inl ν)) (fun a ha => hq_im_deg a ha ν)
      (hr_mem ν) (h_p_top ν) (h_lead_prop ν).2.1 (hU_pos_re_im ν).2 ρ hρ
    have hnz_or : q_re ρ ν ≠ 0 ∨ q_im ρ ν ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hqnz
      simp [q_C, hboth.1, hboth.2]
    have hdeg_le : (q_C ρ ν).natDegree ≤ max (q_re ρ ν).natDegree (q_im ρ ν).natDegree := by
      refine (natDegree_add_le _ _).trans (max_le (natDegree_map_le.trans (le_max_left _ _)) ?_)
      exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (le_max_right _ _))
    by_cases hlt : ρ < r_lead ν
    · exact .inl hlt
    · refine .inr ⟨?_, hdeg_le.trans (max_le ?_ ?_)⟩
      · rcases hnz_or with hre | him
        · exact (hre_cap hre).resolve_left hlt |>.1
        · exact (him_cap him).resolve_left hlt |>.1
      · by_cases hre : q_re ρ ν = 0
        · simp [hre]
        · exact (hre_cap hre).resolve_left hlt |>.2
      · by_cases him : q_im ρ ν = 0
        · simp [him]
        · exact (him_cap him).resolve_left hlt |>.2
  have hv_mode_P : ∀ ρ ∈ t,
      evalPolyMat P_mat (fun n ν => (ω * (ρ : ℂ)) ^ n * (q_C ρ ν).eval (n : ℂ)) = 0 := by
    intro ρ hρ
    have hsol := (solves_phaseMatrix_iff Spec L_deg P_mat E_stack I_W P_W e_vec eJ
      (U_pos_mode ρ)).mp (hU_pos_solves_mode ρ hρ)
    have hphase_zero : ∀ n i, evalPolyMatPhase L_deg ω P_mat (fun s => extractV Spec ω (U_pos_mode ρ s)) n i = 0 := by
      intro n i
      have hre := hsol n (.inr (.inr (.inl (⟨ω, hω_all⟩, true, i))))
      have him := hsol n (.inr (.inr (.inl (⟨ω, hω_all⟩, false, i))))
      simp only [phaseRowLin, LinearMap.comp_apply, LinearMap.proj_apply, winPhaseMatLin_slide,
        cPartLin, if_true] at hre him
      exact Complex.ext hre him
    rw [evalPolyMatPhase_eq_zero_iff L_deg hω_ne P_mat hP_deg] at hphase_zero
    have heq : (fun (s : ℕ) (ν : Fin k) => ω ^ s * extractV Spec ω (U_pos_mode ρ s) ν) =
        fun (s : ℕ) (ν : Fin k) => (ω * (ρ : ℂ)) ^ s * (q_C ρ ν).eval (s : ℂ) := by
      funext s ν
      rw [h_extract_mode ρ hρ s ν, mul_pow, mul_assoc]
    rwa [← heq]
  have hv_mode_W : ∀ ρ ∈ t,
      evalPolyMat Q_W (fun n ν => (ω * (ρ : ℂ)) ^ n * (q_C ρ ν).eval (n : ℂ)) = 0 := by
    intro ρ hρ
    have hsol := (solves_phaseMatrix_iff Spec L_deg P_mat E_stack I_W P_W e_vec eJ
      (U_pos_mode ρ)).mp (hU_pos_solves_mode ρ hρ)
    have hphase_zero : ∀ n i, evalPolyMatPhase L_deg ω Q_W (fun s => extractV Spec ω (U_pos_mode ρ s)) n i = 0 := by
      intro n i
      have hre := hsol n (.inr (.inr (.inr (.inl (⟨ω, hω_all⟩, true, i)))))
      have him := hsol n (.inr (.inr (.inr (.inl (⟨ω, hω_all⟩, false, i)))))
      simp only [phaseRowLin, LinearMap.comp_apply, LinearMap.proj_apply, winPhaseMatLin_slide,
        cPartLin, if_true] at hre him
      exact Complex.ext hre him
    rw [evalPolyMatPhase_eq_zero_iff L_deg hω_ne Q_W hQ_deg] at hphase_zero
    have heq : (fun (s : ℕ) (ν : Fin k) => ω ^ s * extractV Spec ω (U_pos_mode ρ s) ν) =
        fun (s : ℕ) (ν : Fin k) => (ω * (ρ : ℂ)) ^ s * (q_C ρ ν).eval (s : ℂ) := by
      funext s ν
      rw [h_extract_mode ρ hρ s ν, mul_pow, mul_assoc]
    rwa [← heq]
  let w_mode : ℝ → Fin d_W → ℂ := fun ρ =>
    P_W_C *ᵥ evalPolyMat E_stack (fun n ν => (ω * (ρ : ℂ)) ^ n * (q_C ρ ν).eval (n : ℂ)) 0
  have hw_mode_IW : ∀ ρ ∈ t,
      evalPolyMat E_stack (fun n ν => (ω * (ρ : ℂ)) ^ n * (q_C ρ ν).eval (n : ℂ)) 0 =
        I_W_C *ᵥ w_mode ρ := by
    intro ρ hρ
    have h0 := congrFun (hv_mode_W ρ hρ) 0
    rw [evalPolyMat_const_mul, mat_one_sub_mul_map I_W P_W, Matrix.sub_mulVec,
      Matrix.one_mulVec, ← Matrix.mulVec_mulVec] at h0
    exact sub_eq_zero.mp h0
  have hw_mode_ann : ∀ ρ ∈ t,
      ((M_W_C - (ω * (ρ : ℂ)) • 1) ^ (D_star + 1)) *ᵥ w_mode ρ = 0 := by
    intro ρ hρ
    have hE_ann := h_mode_ann (ω * (ρ : ℂ)) D_star (q_C ρ) (hq_C_deg ρ hρ) (hv_mode_P ρ hρ)
    rw [hw_mode_IW ρ hρ, Matrix.mulVec_mulVec,
      matrix_sub_smul_pow_mul_right C_C I_W_C M_W_C
        (by rw [← Matrix.map_mul, ← Matrix.map_mul, hC_IW]) (ω * (ρ : ℂ)) (D_star + 1),
      ← Matrix.mulVec_mulVec] at hE_ann
    have hmul := congrArg (P_W_C *ᵥ ·) hE_ann
    have hPW_IW_C : P_W_C * I_W_C = 1 := by
      rw [← Matrix.map_mul, hPW_IW]
      ext a b; simp [Matrix.one_apply]
    rw [Matrix.mulVec_mulVec, hPW_IW_C, Matrix.one_mulVec, Matrix.mulVec_zero] at hmul
    exact hmul
  have hw_mode_Pi : ∀ ρ ∈ t, Pi_map lam *ᵥ w_mode ρ = if ρ = ‖lam‖ then w_mode ρ else 0 := by
    intro ρ hρ
    have h1 := hPi_ann lam hlam (ω * (ρ : ℂ)) (D_star + 1) (w_mode ρ) (hw_mode_ann ρ hρ)
    have hiff : ω * (ρ : ℂ) = lam ↔ ρ = ‖lam‖ := by
      have hlam_eq : lam = ω * (‖lam‖ : ℂ) := (phaseOf_mul_norm (hSpec_ne lam hlam)).symm
      conv_lhs => rhs; rw [hlam_eq]
      rw [mul_right_inj' hω_ne, Complex.ofReal_inj]
    simp only [hiff] at h1
    exact h1
  have hsol_pos := (solves_phaseMatrix_iff Spec L_deg P_mat E_stack I_W P_W e_vec eJ
    U_pos).mp hU_pos_solves
  have hmarker_0 : e_vec lam ⬝ᵥ (P_W_C *ᵥ winPhaseMatLin Spec L_deg ω E_stack
      (fun s => U_pos (0 + s.val))) = (U_pos 0 (.inr (.inr ⟨lam, hlam⟩)) : ℂ) := by
    have hre := hsol_pos 0 (.inr (.inr (.inr (.inr (⟨lam, hlam⟩, true)))))
    have him := hsol_pos 0 (.inr (.inr (.inr (.inr (⟨lam, hlam⟩, false)))))
    simp only [phaseRowLin, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      zero_add, cPartLin, if_true] at hre him
    have hsub0 : e_vec lam ⬝ᵥ (P_W_C *ᵥ winPhaseMatLin Spec L_deg ω E_stack
        (fun s => U_pos (0 + s.val))) - (U_pos 0 (.inr (.inr ⟨lam, hlam⟩)) : ℂ) = 0 := by
      simpa [zero_add] using Complex.ext hre him
    exact sub_eq_zero.mp hsub0
  have hwin_sum : winPhaseMatLin Spec L_deg ω E_stack (fun s => U_pos (0 + s.val)) =
      ∑ ρ ∈ t, evalPolyMat E_stack (fun n ν => (ω * (ρ : ℂ)) ^ n * (q_C ρ ν).eval (n : ℂ)) 0 := by
    ext i
    rw [winPhaseMatLin_slide, Finset.sum_apply]
    have hU_fun : (fun s => extractV Spec ω (U_pos s)) =
        fun s => ∑ ρ ∈ t, extractV Spec ω (U_pos_mode ρ s) := by
      funext s
      have hUs : U_pos s = ∑ ρ ∈ t, U_pos_mode ρ s := by ext c; simp [U_pos]
      rw [hUs]
      exact map_sum (extractVLin Spec ω) (fun ρ => U_pos_mode ρ s) t
    have hphase_sum : evalPolyMatPhase L_deg ω E_stack (fun s => extractV Spec ω (U_pos s)) 0 i =
        ∑ ρ ∈ t, evalPolyMatPhase L_deg ω E_stack
          (fun s => extractV Spec ω (U_pos_mode ρ s)) 0 i := by
      unfold evalPolyMatPhase
      rw [hU_fun]
      simp only [Finset.sum_apply, mul_sum]
      calc
        ∑ ν : Fin k, ∑ s : Fin (L_deg + 1), ∑ ρ ∈ t,
            ((E_stack i ν).coeff s.val : ℂ) * ω ^ s.val * extractV Spec ω (U_pos_mode ρ (0 + s.val)) ν
          = ∑ ν : Fin k, ∑ ρ ∈ t, ∑ s : Fin (L_deg + 1),
              ((E_stack i ν).coeff s.val : ℂ) * ω ^ s.val * extractV Spec ω (U_pos_mode ρ (0 + s.val)) ν :=
            sum_congr rfl fun ν _ => sum_comm
        _ = ∑ ρ ∈ t, ∑ ν : Fin k, ∑ s : Fin (L_deg + 1),
              ((E_stack i ν).coeff s.val : ℂ) * ω ^ s.val * extractV Spec ω (U_pos_mode ρ (0 + s.val)) ν :=
            sum_comm
    rw [hphase_sum]
    refine sum_congr rfl fun ρ hρ => ?_
    rw [evalPolyMatPhase_at_zero L_deg ω E_stack hE_deg]
    congr 1
    funext s ν
    rw [h_extract_mode ρ hρ s ν, mul_pow, mul_assoc]
  let w_sum := ∑ ρ ∈ t, w_mode ρ
  have hw_sum_dot : e_vec lam ⬝ᵥ (Pi_map lam *ᵥ w_sum) ≠ 0 := by
    rw [← e_vec_dot_Pi_eq M_W α₀ Spec Pi_map e_vec hPi_idem hPi_ann hPi_sum he_eval he_span hlam]
    have hw_eq : w_sum = P_W_C *ᵥ winPhaseMatLin Spec L_deg ω E_stack (fun s => U_pos (0 + s.val)) := by
      rw [hwin_sum, Matrix.mulVec_sum]
    rw [hw_eq, hmarker_0, Complex.ofReal_ne_zero]
    exact (hU_pos_active_pos (.inr (.inr ⟨lam, hlam⟩)) (h_marker_act ⟨lam, hlam⟩) 0).ne'
  have hnorm_mem : ‖lam‖ ∈ t := by
    by_contra hnot
    have hzero : Pi_map lam *ᵥ w_sum = 0 := by
      simp only [w_sum, Matrix.mulVec_sum]
      refine sum_eq_zero fun ρ hρ => ?_
      rw [hw_mode_Pi ρ hρ]
      have hne : ρ ≠ ‖lam‖ := fun he => hnot (he ▸ hρ)
      simp [hne]
    rw [hzero, dotProduct_zero] at hw_sum_dot
    exact hw_sum_dot rfl
  have hb₀_Pi : Pi_map lam *ᵥ w_mode ‖lam‖ = w_mode ‖lam‖ := by
    rw [hw_mode_Pi ‖lam‖ hnorm_mem, if_pos rfl]
  have hb₀_dot : e_vec lam ⬝ᵥ w_mode ‖lam‖ ≠ 0 := by
    have hPi_sum_eq : Pi_map lam *ᵥ w_sum = w_mode ‖lam‖ := by
      simp only [w_sum, Matrix.mulVec_sum]
      rw [sum_eq_single ‖lam‖]
      · exact hb₀_Pi
      · intro ρ hρ hne
        rw [hw_mode_Pi ρ hρ, if_neg hne]
      · intro hno
        exact (hno hnorm_mem).elim
    rwa [← hPi_sum_eq]
  have hb₀_mem : w_mode ‖lam‖ ∈ V_sub := by
    refine ⟨q_C ‖lam‖, hq_C_deg ‖lam‖ hnorm_mem, hq_C_cap ‖lam‖ hnorm_mem, ?_, ?_⟩
    · have heq : (fun (n : ℕ) (ν : Fin k) => lam ^ n * (q_C ‖lam‖ ν).eval (n : ℂ)) =
          fun (n : ℕ) (ν : Fin k) => (ω * (‖lam‖ : ℂ)) ^ n * (q_C ‖lam‖ ν).eval (n : ℂ) := by
        funext n ν
        rw [phaseOf_mul_norm (hSpec_ne lam hlam)]
      rw [heq]
      exact hv_mode_P ‖lam‖ hnorm_mem
    · have heq : (fun (n : ℕ) (ν : Fin k) => lam ^ n * (q_C ‖lam‖ ν).eval (n : ℂ)) =
          fun (n : ℕ) (ν : Fin k) => (ω * (‖lam‖ : ℂ)) ^ n * (q_C ‖lam‖ ν).eval (n : ℂ) := by
        funext n ν
        rw [phaseOf_mul_norm (hSpec_ne lam hlam)]
      rw [heq]
      exact hw_mode_IW ‖lam‖ hnorm_mem
  have hpow_mem : ∀ r : ℕ, ((M_W_C - lam • 1) ^ r) *ᵥ w_mode ‖lam‖ ∈ V_sub := by
    intro r
    induction r with
    | zero => simpa using hb₀_mem
    | succ r ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hV_inv _ ih
  have hspan := he_span lam hlam (w_mode ‖lam‖) hb₀_Pi hb₀_dot
  have hw_range : w ∈ LinearMap.range (Pi_map lam).mulVecLin := ⟨w, hw_fix⟩
  rw [← hspan] at hw_range
  have hle : Submodule.span ℂ (Set.range fun r : Fin d_W =>
      ((M_W_C - lam • 1) ^ r.val) *ᵥ w_mode ‖lam‖) ≤ V_sub := by
    rw [Submodule.span_le]
    rintro z ⟨r, rfl⟩
    exact hpow_mem r.val
  exact hle hw_range

private theorem lift_mat_mulVec_real {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ) (v : Fin n → ℚ) :
    (fun i => ((M *ᵥ v) i : ℝ)) = (M.map (algebraMap ℚ ℝ)) *ᵥ (fun j => (v j : ℝ)) := by
  ext i
  simp [Matrix.mulVec, dotProduct]

private theorem lift_mat_pow_real {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) (k : ℕ) :
    (M ^ k).map (algebraMap ℚ ℝ) = (M.map (algebraMap ℚ ℝ)) ^ k := by
  induction k with
  | zero =>
    ext i j
    simp [Matrix.one_apply, apply_ite (algebraMap ℚ ℝ)]
  | succ k ih =>
    rw [pow_succ, pow_succ, Matrix.map_mul, ih]

private theorem charpoly_aeval_companion_of_MW {h d_W : ℕ}
    (C : Matrix (Fin h) (Fin h) ℚ) (I_W : Matrix (Fin h) (Fin d_W) ℚ)
    (P_W : Matrix (Fin d_W) (Fin h) ℚ) (M_W : Matrix (Fin d_W) (Fin d_W) ℚ)
    (hPW_IW : P_W * I_W = 1) (hC_IW : C * I_W = I_W * M_W)
    {ρ : ℝ} (hρ : Polynomial.aeval ρ M_W.charpoly = 0) :
    Polynomial.aeval ρ C.charpoly = 0 := by
  have heval_M : (M_W.map (algebraMap ℚ ℝ)).charpoly.eval ρ = 0 := by
    rw [Matrix.charpoly_map, Polynomial.eval_map]
    exact hρ
  rw [Matrix.eval_charpoly] at heval_M
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr heval_M
  have hv_eig : (M_W.map (algebraMap ℚ ℝ)) *ᵥ v = ρ • v := by
    have hs : Matrix.scalar (Fin d_W) ρ *ᵥ v = ρ • v := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    rw [Matrix.sub_mulVec, hs] at hv_ker
    exact (sub_eq_zero.mp hv_ker).symm
  let I_R := I_W.map (algebraMap ℚ ℝ)
  let P_R := P_W.map (algebraMap ℚ ℝ)
  let C_R := C.map (algebraMap ℚ ℝ)
  let w := I_R *ᵥ v
  have hw_ne : w ≠ 0 := by
    intro hw0
    apply hv_ne
    have hPR_IR : P_R * I_R = 1 := by
      rw [← Matrix.map_mul, hPW_IW, Matrix.map_one _ (map_zero _) (map_one _)]
    have h1 : P_R *ᵥ w = v := by
      rw [show w = I_R *ᵥ v from rfl, Matrix.mulVec_mulVec, hPR_IR, Matrix.one_mulVec]
    rw [hw0, Matrix.mulVec_zero] at h1
    exact h1.symm
  have hCR_IR : C_R * I_R = I_R * (M_W.map (algebraMap ℚ ℝ)) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, hC_IW]
  have hw_eig : C_R *ᵥ w = ρ • w := by
    calc
      C_R *ᵥ w = (C_R * I_R) *ᵥ v := Matrix.mulVec_mulVec _ _ _
      _ = (I_R * (M_W.map (algebraMap ℚ ℝ))) *ᵥ v := by rw [hCR_IR]
      _ = I_R *ᵥ ((M_W.map (algebraMap ℚ ℝ)) *ᵥ v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = I_R *ᵥ (ρ • v) := by rw [hv_eig]
      _ = ρ • w := Matrix.mulVec_smul _ _ _
  have hw_ker : (Matrix.scalar (Fin h) ρ - C_R) *ᵥ w = 0 := by
    have hs : Matrix.scalar (Fin h) ρ *ᵥ w = ρ • w := by
      ext i; simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    rw [Matrix.sub_mulVec, hs, hw_eig, sub_self]
  have hdet0 : (Matrix.scalar (Fin h) ρ - C_R).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hw_ker⟩
  rw [← Matrix.eval_charpoly, Matrix.charpoly_map, Polynomial.eval_map] at hdet0
  exact hdet0

private theorem isIntegral_real_of_complex {ρ : ℝ} (h : IsIntegral ℤ (ρ : ℂ)) :
    IsIntegral ℤ ρ := by
  obtain ⟨f, hf_monic, hf_eval⟩ := h
  refine ⟨f, hf_monic, ?_⟩
  apply Complex.ofReal_injective
  have hev : ((Polynomial.aeval ρ f : ℝ) : ℂ) = Polynomial.aeval (ρ : ℂ) f := by
    rw [Polynomial.aeval_def, Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℝ) (Nat.lt_succ_self f.natDegree),
      Polynomial.eval₂_eq_sum_range' (algebraMap ℤ ℂ) (Nat.lt_succ_self f.natDegree),
      Complex.ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    simp [eq_intCast]
  change ((Polynomial.aeval ρ f : ℝ) : ℂ) = ((0 : ℝ) : ℂ)
  rw [hev, Complex.ofReal_zero]
  simpa [Polynomial.aeval_def] using hf_eval

private theorem exists_rational_mixed_a2Cert_core {d r : ℕ} (P : Rows d r) (strict : Fin r → Bool)
    (zeroFace : Fin r → Bool)
    (hstrict : ∀ i : Fin r, strict i = true → zeroFace i = false)
    (u_rat : ℕ → Covers.Point ℚ (LiftedPencil.kRetained d zeroFace))
    (heq : evalPolyMat (LiftedPencil.liftedPencil P zeroFace) u_rat = 0)
    (htau : ∀ n, u_rat n ⟨0, LiftedPencil.kRetained_pos d zeroFace⟩ = 1)
    (hnn : ∀ n ν, 0 ≤ u_rat n ν)
    (hpos : ∀ ν N, ∃ n ≥ N, 0 < u_rat n ν) :
    ∃ cert : RationalMixedA2Cert P strict,
      cert.D_star ≤ 2 * ShortA5Bounds.a2DegreeBound d r ∧
      ((∀ ν : Fin (LiftedPencil.kRetained d zeroFace),
          ¬ RegularSigns.Polynomial.BoundedSum (fun n => (u_rat n ν : ℝ))) →
        ∀ ν : Fin (LiftedPencil.kRetained d cert.zeroFace), ∃ ρ ∈ cert.t, cert.p ρ ν ≠ 0 ∧ 1 ≤ ρ) ∧
      ((∃ q : ℕ, 0 < q ∧ ∀ n ν, ∃ z : ℤ, u_rat n ν = (z : ℚ) / q) →
        ∀ ρ ∈ cert.t,
          RationalRecurrence.evalPolyMat cert.R (fun (n : ℕ) ν => ρ ^ n * (cert.p ρ ν).eval (n : ℝ)) ≠ 0 →
            IsIntegral ℤ ρ) := by
  let k := LiftedPencil.kRetained d zeroFace
  let P_mat := LiftedPencil.liftedPencil P zeroFace
  obtain ⟨R, Z, δ, hproj, hδ_ne, _hscale_R, hR_deg, _hF_deg, hδ_ord, hδ_pos_fn⟩ :=
    CompanionOrbit.pencil_projection_with_scale (LiftedPencil.liftedA P zeroFace)
      (LiftedPencil.liftedB P zeroFace) 0 ⟨0, LiftedPencil.kRetained_pos d zeroFace⟩
      (LiftedPencil.liftedPencil_scale_row P zeroFace)
  have hδ_pos : 1 ≤ δ.natDegree :=
    hδ_pos_fn ⟨u_rat, heq, by rw [htau 0]; exact one_ne_zero⟩
  let l₀ := δ.natDegree
  let E_stack := CompanionOrbit.stateStack R l₀
  let h := l₀ * k
  let C := CompanionOrbit.companionMat δ k l₀
  let a₀ : Fin h → ℚ := evalPolyMat E_stack u_rat 0
  let L_deg := (1 + r) + 1 + l₀
  have hL_pos : 1 ≤ L_deg := by omega
  have hP_deg : ∀ i j, (P_mat i j).natDegree ≤ L_deg := fun i j =>
    (liftedPencil_natDegree_le_one P zeroFace i j).trans (by omega)
  have hE_deg : ∀ i j, (E_stack i j).natDegree ≤ L_deg :=
    CompanionOrbit.stateStack_deg hR_deg
  obtain ⟨N_nil, d_W, I_W, P_W, M_W, α₀, _hN_le, hd_W_le, hPW_IW, hC_IW, hMW_det,
      _hIα₀, horbit, hcyclic, hgrid_int⟩ :=
    CompanionOrbit.extract_cyclic_orbit h C a₀
  let u_shift : ℕ → Covers.Point ℚ k := fun n => u_rat (n + N_nil)
  let u_real : ℕ → Covers.Point ℝ k := RegularSigns.lift u_shift
  have hu_shift_eq : evalPolyMat (K := ℚ) P_mat u_shift = 0 := by
    funext n i
    have hsh : evalPolyMat (K := ℚ) P_mat u_shift n i =
        evalPolyMat (K := ℚ) P_mat u_rat (n + N_nil) i := by
      unfold evalPolyMat evalScalarPoly Polynomial.sum
      refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
      dsimp only [u_shift]
      rw [show n + l + N_nil = n + N_nil + l by omega]
    rw [hsh, heq]
    rfl
  have hu_real_eq : evalPolyMat P_mat u_real = 0 := by
    funext n i
    rw [RationalRecurrence.evalPolyMat_lift, hu_shift_eq]
    simp
  have hu_real_nn : ∀ n ν, 0 ≤ u_real n ν := fun n ν => by
    change (0 : ℝ) ≤ (u_rat (n + N_nil) ν : ℝ)
    exact_mod_cast hnn (n + N_nil) ν
  have hu_real_often : ∀ ν N, ∃ n ≥ N, 0 < u_real n ν := by
    intro ν N
    obtain ⟨m, hm_ge, hm_pos⟩ := hpos ν (N + N_nil)
    refine ⟨m - N_nil, by omega, ?_⟩
    have heq_m : m - N_nil + N_nil = m := by omega
    dsimp only [u_real, RegularSigns.lift, u_shift]
    rw [heq_m]
    exact_mod_cast hm_pos
  have hu_real_orbit : ∀ n, evalPolyMat E_stack u_real n =
      (I_W.map (algebraMap ℚ ℝ)) *ᵥ
        (((M_W.map (algebraMap ℚ ℝ)) ^ n) *ᵥ (fun i => (α₀ i : ℝ))) := by
    intro n
    have h1 : evalPolyMat (K := ℚ) E_stack u_shift n =
        evalPolyMat (K := ℚ) E_stack u_rat (n + N_nil) := by
      ext i
      unfold evalPolyMat evalScalarPoly Polynomial.sum
      refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
      dsimp only [u_shift]
      rw [show n + l + N_nil = n + N_nil + l by omega]
    have h2 : evalPolyMat (K := ℚ) E_stack u_rat (n + N_nil) =
        (C ^ (n + N_nil)) *ᵥ a₀ := by
      have hp := CompanionOrbit.stateStack_pow hproj hδ_ne rfl hδ_pos heq (n + N_nil)
      have hC_self : C.map (algebraMap ℚ ℚ) = C := by
        ext i j; simp
      rwa [hC_self] at hp
    have h3 : (C ^ (n + N_nil)) *ᵥ a₀ = I_W *ᵥ ((M_W ^ n) *ᵥ α₀) := by
      rw [add_comm n N_nil]
      exact horbit n
    have h_rat : evalPolyMat (K := ℚ) E_stack u_shift n = I_W *ᵥ ((M_W ^ n) *ᵥ α₀) :=
      h1.trans (h2.trans h3)
    ext i
    rw [RationalRecurrence.evalPolyMat_lift, congrFun h_rat i]
    have hl1 := congrFun (lift_mat_mulVec_real I_W ((M_W ^ n) *ᵥ α₀)) i
    have hl2 := lift_mat_mulVec_real (M_W ^ n) α₀
    rw [lift_mat_pow_real] at hl2
    rw [hl1, hl2]
  let Spec := SpectralChain.specSet M_W
  have hSpec_ne : ∀ lam ∈ Spec, lam ≠ 0 := fun lam hlam =>
    SpectralChain.specSet_ne_zero hMW_det hlam
  let Pi_map := SpectralChain.spectralProj M_W
  let e_vec := SpectralChain.markerVec M_W α₀
  have h_step : ∀ (K : Type) [Field K] [Algebra ℚ K] (v : ℕ → Covers.Point K k),
      evalPolyMat P_mat v = 0 → ∀ n : ℕ,
      evalPolyMat E_stack v (n + 1) = (C.map (algebraMap ℚ K)) *ᵥ evalPolyMat E_stack v n :=
    fun K _ _ v hv n => CompanionOrbit.stateStack_step hproj hδ_ne rfl hδ_pos hv n
  have h_mode_ann : ∀ (μ : ℂ) (D : ℕ) (q : Fin k → ℂ[X]),
      (∀ ν, (q ν).natDegree ≤ D) →
      evalPolyMat P_mat (fun n ν => μ ^ n * (q ν).eval (n : ℂ)) = 0 →
      (((C.map (algebraMap ℚ ℂ)) - μ • 1) ^ (D + 1)) *ᵥ
        (evalPolyMat E_stack (fun n ν => μ ^ n * (q ν).eval (n : ℂ)) 0) = 0 :=
    fun μ D q hq hv => CompanionOrbit.stateStack_mode_annihilate hproj hδ_ne rfl hδ_pos μ D q hq _ rfl hv
  obtain ⟨t, p, r_lead, d_lead, ht_pos, hp_deg, hr_lead, hy_mode_P, hy_P, hy_pos,
      h_lead_prop, hy_W, hy_mode_W, h_keepW⟩ :=
    phase_regularize_keepW_bounded P_mat E_stack L_deg hL_pos hP_deg hE_deg
      C I_W P_W M_W hPW_IW hC_IW α₀ h_step Spec hSpec_ne Pi_map e_vec
      (fun lam _ => SpectralChain.spectralProj_idempotent M_W lam)
      (fun lam _ => SpectralChain.spectralProj_comm M_W lam)
      (fun lam _ μ D w hw => SpectralChain.spectralProj_on_genEigen M_W lam μ D w hw)
      (SpectralChain.sum_spectralProj_eq_one M_W)
      (fun lam hlam n => SpectralChain.markerVec_alpha_pow hcyclic hlam n)
      (fun lam hlam b hb hbne => SpectralChain.span_of_markerVec_ne_zero hcyclic hlam hb hbne)
      h_mode_ann u_real hu_real_eq hu_real_nn hu_real_often hu_real_orbit
  let D_star : ℕ := (L_deg + 1) * Fintype.card (PhaseCol Spec k)
  have hD_bound : D_star ≤ 2 * ShortA5Bounds.a2DegreeBound d r := by
    let k_max := 1 + 2 * d + r
    let l_max := 1 + r
    let h_max := k_max * l_max
    have hk_le : k ≤ k_max := by
      dsimp only [k, LiftedPencil.kRetained, k_max]
      have hc : Fintype.card (LiftedPencil.PosSlackIdx zeroFace) ≤ r := by
        simpa [Fintype.card_fin] using Fintype.card_subtype_le (fun i : Fin r => zeroFace i = false)
      omega
    have hl₀_le : l₀ ≤ l_max := by
      have hord : RecurrenceProjection.order P_mat ≤ 1 + r :=
        (ConjugateCertificate.order_le_height_width P_mat).1
      exact hδ_ord.trans hord
    have hh_le : h ≤ h_max := Nat.mul_le_mul hl₀_le hk_le |>.trans_eq (mul_comm _ _)
    have hd_W_hmax : d_W ≤ h_max := hd_W_le.trans hh_le
    have hSpec_card : Spec.card ≤ h_max := by
      have h1 : Spec.card ≤ (M_W.charpoly.map (algebraMap ℚ ℂ)).roots.card :=
        Multiset.toFinset_card_le _
      have h2 : (M_W.charpoly.map (algebraMap ℚ ℂ)).roots.card ≤
          (M_W.charpoly.map (algebraMap ℚ ℂ)).natDegree := Polynomial.card_roots' _
      have h3 : (M_W.charpoly.map (algebraMap ℚ ℂ)).natDegree ≤ M_W.charpoly.natDegree :=
        Polynomial.natDegree_map_le
      have h4 : M_W.charpoly.natDegree = d_W := by simp [Matrix.charpoly_natDegree_eq_dim]
      exact h1.trans (h2.trans (h3.trans (by rw [h4]; exact hd_W_hmax)))
    have hPhaseOther_card : (PhaseOther Spec).card ≤ h_max := by
      have h1 : (PhaseOther Spec).card ≤ (Spec.image phaseOf).card :=
        Finset.card_le_card (Finset.erase_insert_subset _ _)
      exact h1.trans (Finset.card_image_le.trans hSpec_card)
    have hK_tot : Fintype.card (PhaseCol Spec k) ≤ k_max * (1 + 4 * h_max) + h_max := by
      simp only [PhaseCol, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe]
      calc
        k + ((PhaseOther Spec).card * (4 * k) + Spec.card)
            = k * (1 + 4 * (PhaseOther Spec).card) + Spec.card := by ring
        _ ≤ k_max * (1 + 4 * h_max) + h_max := by gcongr
    have hk_pos : 1 ≤ k := LiftedPencil.kRetained_pos d zeroFace
    have hl₀_hmax : l₀ ≤ h_max := by
      calc
        l₀ = l₀ * 1 := (mul_one l₀).symm
        _ ≤ l₀ * k := Nat.mul_le_mul_left l₀ hk_pos
        _ ≤ h_max := hh_le
    have hL_deg_le : L_deg + 1 ≤ 2 * (1 + l_max + h_max) := by
      dsimp only [L_deg, l_max]
      omega
    calc
      D_star = (L_deg + 1) * Fintype.card (PhaseCol Spec k) := rfl
      _ ≤ (2 * (1 + l_max + h_max)) * (k_max * (1 + 4 * h_max) + h_max) :=
          Nat.mul_le_mul hL_deg_le hK_tot
      _ = 2 * ShortA5Bounds.a2DegreeBound d r := by
          dsimp only [ShortA5Bounds.a2DegreeBound, k_max, l_max, h_max]
          ring
  have hE_proj_conj : ∀ (ρ : ℝ), Polynomial.aeval ρ M_W.charpoly = 0 →
      ∀ (lam : ℂ), Polynomial.aeval lam (minpoly ℚ ρ) = 0 →
        SpectralChain.projPolyMat M_W lam = SpectralChain.projPolyMat M_W (ρ : ℂ) := by
    intro ρ hρ lam hlam
    obtain ⟨hmin, _⟩ := SpectralChain.conjugate_mem_specSet hρ hlam
    rw [← SpectralChain.minpoly_ofReal ρ] at hmin
    exact SpectralChain.projPolyMat_eq_of_minpoly_eq M_W hmin
  have hE_proj_real : ∀ (ρ : ℝ), Polynomial.aeval ρ M_W.charpoly = 0 →
      ∀ w : Fin d_W → ℝ,
        ((M_W.map (algebraMap ℚ ℝ) - ρ • (1 : Matrix (Fin d_W) (Fin d_W) ℝ)) ^ (D_star + 1)) *ᵥ w = 0 →
        ((SpectralChain.projPolyMat M_W (ρ : ℂ)).map (Polynomial.aeval ρ)) *ᵥ w = w := by
    intro ρ hρ w hw
    have hρ_spec : (ρ : ℂ) ∈ SpectralChain.specSet M_W :=
      (SpectralChain.mem_specSet_real_iff M_W).mpr hρ
    exact (SpectralChain.realSpectralProj_on_genEigen M_W hρ_spec (D_star + 1) w hw).1
  have h_keepW_proj : ∀ (lam : ℂ), Polynomial.aeval lam M_W.charpoly = 0 → ∀ (s : Fin d_W),
      ∃ q_ℂ : Fin k → ℂ[X],
        (∀ ν, (q_ℂ ν).natDegree ≤ D_star) ∧
        (∀ ν, q_ℂ ν ≠ 0 → ‖lam‖ < r_lead ν ∨ (‖lam‖ = r_lead ν ∧ (q_ℂ ν).natDegree ≤ d_lead ν)) ∧
        evalPolyMat P_mat (fun n ν => lam ^ n * (q_ℂ ν).eval (n : ℂ)) = 0 ∧
        evalPolyMat E_stack (fun n ν => lam ^ n * (q_ℂ ν).eval (n : ℂ)) 0 =
          (I_W.map (algebraMap ℚ ℂ)) *ᵥ
            (((SpectralChain.projPolyMat M_W lam).map (Polynomial.aeval lam)) *ᵥ Pi.single s 1) := by
    intro lam hlam s
    have hlam_spec : lam ∈ Spec := (SpectralChain.mem_specSet_iff M_W).mpr hlam
    let w : Fin d_W → ℂ :=
      ((SpectralChain.projPolyMat M_W lam).map (Polynomial.aeval lam)) *ᵥ Pi.single s 1
    have hw_eq : w = Pi_map lam *ᵥ Pi.single s 1 := by
      dsimp only [Pi_map, w]
      rw [SpectralChain.spectralProj, if_pos hlam_spec]
    have hw_fix : Pi_map lam *ᵥ w = w := by
      rw [hw_eq, Matrix.mulVec_mulVec, SpectralChain.spectralProj_idempotent M_W lam]
    exact h_keepW lam hlam_spec w hw_fix
  obtain ⟨p', hp'_deg, hp'_mode_P, _hp'_P, hy'_pos, hp'_lead, hp'_dich⟩ :=
    GaloisTransport.remove_slower_conjugates P_mat E_stack C I_W P_W M_W hPW_IW hC_IW hMW_det
      (fun K _ _ μ D q hq hv =>
        CompanionOrbit.stateStack_mode_annihilate hproj hδ_ne rfl hδ_pos μ D q hq _ rfl hv)
      h_step D_star (SpectralChain.projPolyMat M_W) hE_proj_conj hE_proj_real
      t p r_lead d_lead h_keepW_proj ht_pos hp_deg hy_mode_P hy_mode_W
      (fun ν => (hr_lead ν).1) (fun ν => (h_lead_prop ν).2.1) (fun ν => (h_lead_prop ν).2.2.1)
      (fun ν => (h_lead_prop ν).2.2.2.1)
  have hmodes : ∀ ρ ∈ t,
      evalPolyMat R (fun (n : ℕ) ν => ρ ^ n * (p' ρ ν).eval (n : ℝ)) = 0 ∨
      (Polynomial.aeval ρ (CompanionOrbit.companionMat δ k l₀).charpoly = 0 ∧
       ∀ lam : ℂ, Polynomial.aeval lam (minpoly ℚ ρ) = 0 → ‖lam‖ ≤ ρ) := by
    intro ρ hρ
    rcases hp'_dich ρ hρ with hE0 | ⟨hchar_M, hconj⟩
    · left
      exact (CompanionOrbit.stateStack_zero_iff hproj hδ_ne rfl hδ_pos (hp'_mode_P ρ hρ)).mp hE0
    · right
      exact ⟨charpoly_aeval_companion_of_MW C I_W P_W M_W hPW_IW hC_IW hchar_M, hconj⟩
  let cert : RationalMixedA2Cert P strict :=
    { zeroFace := zeroFace
      hstrict := hstrict
      D_star := D_star
      t := t
      ht_pos := ht_pos
      p := p'
      hp_deg := hp'_deg
      hp_sol := hp'_mode_P
      hy_pos := hy'_pos
      R := R
      Z := Z
      δ := δ
      hproj := hproj
      hδ_ne := hδ_ne
      hδ_pos := hδ_pos
      hmodes := hmodes }
  refine ⟨cert, hD_bound, ?_, ?_⟩
  · intro hdiv ν
    have hdiv_shift : ¬ RegularSigns.Polynomial.BoundedSum (fun n => u_real n ν) := by
      intro hb
      apply hdiv ν
      exact boundedSum_of_shift (fun n => by exact_mod_cast hnn n ν) N_nil hb
    have hr1 : 1 ≤ r_lead ν := (h_lead_prop ν).2.2.2.2 hdiv_shift
    have hp'_nz : p' (r_lead ν) ν ≠ 0 := by
      intro h0
      have hpos_coeff := (hp'_lead ν).2.1
      rw [h0, Polynomial.coeff_zero] at hpos_coeff
      exact lt_irrefl 0 hpos_coeff
    exact ⟨r_lead ν, (hr_lead ν).1, hp'_nz, hr1⟩
  · rintro ⟨q, hq_pos, hgrid_u⟩ ρ hρ hnot_free
    have h_not_E0 : evalPolyMat E_stack (fun (n : ℕ) ν => ρ ^ n * (p' ρ ν).eval (n : ℝ)) 0 ≠ 0 := by
      intro hE0
      apply hnot_free
      exact (CompanionOrbit.stateStack_zero_iff hproj hδ_ne rfl hδ_pos (hp'_mode_P ρ hρ)).mp hE0
    have hchar_M : Polynomial.aeval ρ M_W.charpoly = 0 :=
      ((hp'_dich ρ hρ).resolve_left h_not_E0).1
    let D_E : ℕ := ∏ idx : Fin h, ∏ ν : Fin k, ∏ l : Fin (L_deg + 1), ((E_stack idx ν).coeff l.val).den
    have hDE_pos : 0 < D_E := Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ =>
      Finset.prod_pos fun _ _ => Rat.den_pos _
    have hDE_dvd : ∀ idx ν (l : Fin (L_deg + 1)), ((E_stack idx ν).coeff l.val).den ∣ D_E := by
      intro idx ν l
      have h1 : ((E_stack idx ν).coeff l.val).den ∣
          ∏ l' : Fin (L_deg + 1), ((E_stack idx ν).coeff l'.val).den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ l)
      have h2 : (∏ l' : Fin (L_deg + 1), ((E_stack idx ν).coeff l'.val).den) ∣
          ∏ ν' : Fin k, ∏ l' : Fin (L_deg + 1), ((E_stack idx ν').coeff l'.val).den :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ ν)
      have h3 : (∏ ν' : Fin k, ∏ l' : Fin (L_deg + 1), ((E_stack idx ν').coeff l'.val).den) ∣ D_E :=
        Finset.dvd_prod_of_mem _ (Finset.mem_univ idx)
      exact h1.trans (h2.trans h3)
    have hcoeff_int : ∀ idx ν (l : Fin (L_deg + 1)),
        ∃ m : ℤ, (E_stack idx ν).coeff l.val = (m : ℚ) / D_E := by
      intro idx ν l
      let c := (E_stack idx ν).coeff l.val
      refine ⟨((D_E / c.den : ℕ) : ℤ) * c.num, ?_⟩
      have hdvd := hDE_dvd idx ν l
      have hDE_ne : (D_E : ℚ) ≠ 0 := (Nat.cast_pos.mpr hDE_pos).ne'
      have hcden_ne : (c.den : ℚ) ≠ 0 := (Nat.cast_pos.mpr c.den_pos).ne'
      have hmul : (c.num : ℚ) = c * (c.den : ℚ) := (Rat.mul_den_eq_num c).symm
      push_cast
      rw [hmul]
      have hdiv : ((D_E / c.den : ℕ) : ℚ) * (c.den : ℚ) = (D_E : ℚ) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hdvd]
      calc
        c = ((D_E : ℚ) * c) / (D_E : ℚ) := by field_simp [hDE_ne]
        _ = ((((D_E / c.den : ℕ) : ℚ) * (c.den : ℚ)) * c) / (D_E : ℚ) := by rw [hdiv]
        _ = (((D_E / c.den : ℕ) : ℚ) * (c * (c.den : ℚ))) / (D_E : ℚ) := by ring
    choose m_E hm_E using hcoeff_int
    choose z_u hz_u using hgrid_u
    have hC_grid : ∃ q_C : ℕ, 0 < q_C ∧ ∀ j : ℕ, ∃ z : Fin h → ℤ,
        (C ^ j) *ᵥ a₀ = fun i => (z i : ℚ) / q_C := by
      refine ⟨D_E * q, Nat.mul_pos hDE_pos hq_pos, fun j => ?_⟩
      have hpow : (C ^ j) *ᵥ a₀ = evalPolyMat (K := ℚ) E_stack u_rat j := by
        have hp := CompanionOrbit.stateStack_pow hproj hδ_ne rfl hδ_pos heq j
        have hC_self : C.map (algebraMap ℚ ℚ) = C := by ext a b; simp
        rw [hC_self] at hp
        exact hp.symm
      refine ⟨fun idx => ∑ ν : Fin k, ∑ l : Fin (L_deg + 1), m_E idx ν l * z_u (j + l.val) ν, ?_⟩
      ext idx
      rw [hpow]
      unfold evalPolyMat
      have hterm : ∀ ν : Fin k,
          evalScalarPoly (K := ℚ) (E_stack idx ν) (fun t => u_rat t ν) j =
            ∑ l : Fin (L_deg + 1),
              ((m_E idx ν l * z_u (j + l.val) ν : ℤ) : ℚ) / ((D_E * q : ℕ) : ℚ) := by
        intro ν
        rw [evalScalarPoly_eq_sum_range (E_stack idx ν) (Nat.lt_succ_of_le (hE_deg idx ν)),
          ← Fin.sum_univ_eq_sum_range]
        refine sum_congr rfl fun l _ => ?_
        rw [Algebra.algebraMap_self, RingHom.id_apply, hm_E idx ν l, hz_u (j + l.val) ν]
        have hDE_ne : (D_E : ℚ) ≠ 0 := (Nat.cast_pos.mpr hDE_pos).ne'
        have hq_ne : (q : ℚ) ≠ 0 := (Nat.cast_pos.mpr hq_pos).ne'
        push_cast
        field_simp [hDE_ne, hq_ne]
      simp_rw [hterm]
      simp only [div_eq_mul_inv, ← Finset.sum_mul, Int.cast_sum, Int.cast_mul]
      push_cast
      rfl
    have hchar_C : Polynomial.aeval (ρ : ℂ) M_W.charpoly = 0 := by
      have heq_ev : Polynomial.aeval (ρ : ℂ) M_W.charpoly =
          ((Polynomial.aeval ρ M_W.charpoly : ℝ) : ℂ) := by
        change Polynomial.aeval (algebraMap ℝ ℂ ρ) M_W.charpoly = _
        rw [Polynomial.aeval_algebraMap_apply]
        rfl
      rw [heq_ev, hchar_M, Complex.ofReal_zero]
    exact isIntegral_real_of_complex (hgrid_int hC_grid (ρ : ℂ) hchar_C)

/-- Completeness for rational mixed `Rows` systems with Appendix A.5 polynomial degree bound. -/
theorem exists_rational_mixed_a2Cert_bounded {d r : ℕ} (P : Rows d r) (strict : Fin r → Bool)
    (nt : Nontermination (FixedCert.mixed P strict)) :
    ∃ cert : RationalMixedA2Cert P strict,
      cert.D_star ≤ 2 * ShortA5Bounds.a2DegreeBound d r ∧
      cert.D_star ≤ 2 * ShortA5Bounds.a2DegreePoly.eval
        (Complexity.Decision.encodePackedRows ⟨d, r, P⟩).length := by
  obtain ⟨zeroFace, u_rat, hstrict, heq, htau, hnn, hpos, _, _⟩ :=
    LiftedPencil.lift_mixed_run P strict nt
  obtain ⟨cert, hD_bound, _, _⟩ :=
    exists_rational_mixed_a2Cert_core P strict zeroFace hstrict u_rat heq htau hnn hpos
  have hpoly := ShortA5Bounds.a2Degree_polyBounded P
  exact ⟨cert, hD_bound, hD_bound.trans (Nat.mul_le_mul_left 2 hpoly)⟩

/-- Completeness for common-grid mixed `Rows` systems `FixedCert.grid P strict q`. -/
theorem grid_mixed_a2Cert_of_nontermination {d r : ℕ} (P : Rows d r) (strict : Fin r → Bool)
    {q : ℕ} (hq : 0 < q) (nt : Nontermination (FixedCert.grid P strict q)) :
    Nonempty (GridMixedA2Cert P strict) := by
  obtain ⟨zeroFace, u_rat, z_grid, hstrict, heq, htau, hnn, hpos, huz, hdiv⟩ :=
    LiftedPencil.lift_grid_run P strict hq nt
  obtain ⟨cert, _hD_bound, hge1, hint⟩ :=
    exists_rational_mixed_a2Cert_core P strict zeroFace hstrict u_rat heq htau hnn hpos
  exact ⟨{
    toRationalMixedA2Cert := cert
    hr_ge_one := hge1 hdiv
    hint := hint ⟨q, hq, fun n ν => ⟨z_grid n ν, huz n ν⟩⟩
  }⟩

end Completeness

/-! ## Section 3: Soundness (Backward Direction) -/

section Soundness

/-- Real soundness: a `RealMixedA2Cert P strict` yields a real infinite run of
`OrbitCover.realMixed P strict`. -/
theorem real_mixed_nontermination_of_a2Cert {d r : ℕ} {P : Rows d r} {strict : Fin r → Bool}
    (cert : RealMixedA2Cert P strict) :
    Nontermination (OrbitCover.realMixed P strict) := by
  let u : ℕ → Covers.Point ℝ (kRetained d cert.zeroFace) :=
    fun n ν => ∑ ρ ∈ cert.t, ρ ^ n * (cert.p ρ ν).eval (n : ℝ)
  have hu_eq : evalPolyMat (liftedPencil P cert.zeroFace) u = 0 := by
    funext n i
    have hsum : evalPolyMat (liftedPencil P cert.zeroFace) u n i =
        ∑ ρ ∈ cert.t, evalPolyMat (liftedPencil P cert.zeroFace)
          (fun m ν => ρ ^ m * (cert.p ρ ν).eval (m : ℝ)) n i := by
      unfold evalPolyMat
      rw [sum_comm]
      refine sum_congr rfl fun ν _ => ?_
      exact evalScalarPoly_fun_sum cert.t (liftedPencil P cert.zeroFace i ν)
        (fun ρ m => ρ ^ m * (cert.p ρ ν).eval (m : ℝ)) n
    rw [hsum]
    exact sum_eq_zero fun ρ hρ => congrFun (congrFun (cert.hp_sol ρ hρ) n) i
  have hτ_pos : 0 < u 0 ⟨0, kRetained_pos d cert.zeroFace⟩ :=
    cert.hy_pos 0 ⟨0, kRetained_pos d cert.zeroFace⟩
  let τ₀ : ℝ := u 0 ⟨0, kRetained_pos d cert.zeroFace⟩
  have hτ_const : ∀ n, u n ⟨0, kRetained_pos d cert.zeroFace⟩ = τ₀ :=
    fun n => liftedPencil_scale_const P cert.zeroFace hu_eq n
  have hrow_sys := (evalPolyMat_liftedPencil_eq_zero_iff P cert.zeroFace u).mp hu_eq |>.2
  let x : ℕ → Covers.Point ℝ d := fun n j =>
    (u n (posVarIdx cert.zeroFace j) - u n (negVarIdx cert.zeroFace j)) / τ₀
  have hrow_eval : ∀ n i,
      (∑ j, (P.A i j : ℝ) * x n j) + ∑ j, (P.B i j : ℝ) * x (n + 1) j =
        (P.rhs i : ℝ) +
          (if hi : cert.zeroFace i = false then u n (slackIdx ⟨i, hi⟩) else 0) / τ₀ := by
    intro n i
    have hi := hrow_sys n i
    rw [hτ_const n] at hi
    have hmul : τ₀ * ((∑ j, (P.A i j : ℝ) * x n j) + ∑ j, (P.B i j : ℝ) * x (n + 1) j) =
        τ₀ * (P.rhs i : ℝ) +
          (if hi : cert.zeroFace i = false then u n (slackIdx ⟨i, hi⟩) else 0) := by
      have hx_mul : ∀ t j, τ₀ * x t j =
          u t (posVarIdx cert.zeroFace j) - u t (negVarIdx cert.zeroFace j) := by
        intro t j
        dsimp only [x]
        exact mul_div_cancel₀ _ hτ_pos.ne'
      simp only [mul_add, Finset.mul_sum]
      conv_lhs =>
        arg 1; arg 2; ext j
        rw [mul_left_comm, hx_mul]
      conv_lhs =>
        arg 2; arg 2; ext j
        rw [mul_left_comm, hx_mul]
      rw [hi, mul_comm (P.rhs i : ℝ) τ₀]
    have hdiv := congrArg (· / τ₀) hmul
    rw [mul_div_cancel_left₀ _ hτ_pos.ne', add_div, mul_div_cancel_left₀ _ hτ_pos.ne'] at hdiv
    exact hdiv
  have hrun : ∀ n, OrbitCover.realMixed P strict (x n) (x (n + 1)) := by
    intro n
    constructor
    · intro i
      change (P.rhs i : ℝ) ≤ (∑ j, (P.A i j : ℝ) * x n j) + ∑ j, (P.B i j : ℝ) * x (n + 1) j
      rw [hrow_eval n i]
      by_cases hi : cert.zeroFace i = false
      · rw [dif_pos hi]
        exact le_add_of_nonneg_right (div_pos (cert.hy_pos n _) hτ_pos).le
      · rw [dif_neg hi, zero_div, add_zero]
    · intro j
      have hj : cert.zeroFace j.val = false := cert.hstrict j.val j.property
      change (P.rhs j.val : ℝ) <
        (∑ k, (P.A j.val k : ℝ) * x n k) + ∑ k, (P.B j.val k : ℝ) * x (n + 1) k
      rw [hrow_eval n j.val, dif_pos hj]
      exact lt_add_of_pos_right _ (div_pos (cert.hy_pos n _) hτ_pos)
  exact ⟨x 0, x, rfl, hrun⟩

/-- Rational soundness + test sign stabilization: any `RationalMixedA2Cert P strict`
realizes a rational infinite execution of `FixedCert.mixed P strict` (and `Separations.Over ℚ P`)
stabilizing all transition tests in `F`. -/
theorem rat_mixed_run_and_signs_of_a2Cert {d r m : ℕ} {P : Rows d r} {strict : Fin r → Bool}
    (cert : RationalMixedA2Cert P strict) (F : Fin m → Covers.Test d) :
    ∃ x : ℕ → Covers.Point ℚ d,
      (∀ n, FixedCert.mixed P strict (x n) (x (n + 1))) ∧
      (∀ n, Separations.Over ℚ P (x n) (x (n + 1))) ∧
      ∃ N_s : ℕ, ∀ l : Fin m, ∀ n ≥ N_s,
        (F l).sign (x n) (x (n + 1)) = (F l).sign (x N_s) (x (N_s + 1)) := by
  classical
  let k := LiftedPencil.kRetained d cert.zeroFace
  let P_mat := LiftedPencil.liftedPencil P cert.zeroFace
  let y_mode : ℝ → ℕ → Covers.Point ℝ k := fun ρ n ν => ρ ^ n * (cert.p ρ ν).eval (n : ℝ)
  let t_free : Finset ℝ := cert.t.filter (fun ρ => evalPolyMat cert.R (y_mode ρ) = 0)
  let t_rec : Finset ℝ := cert.t.filter (fun ρ => evalPolyMat cert.R (y_mode ρ) ≠ 0)
  have ht_union : cert.t = t_free ∪ t_rec := by
    ext ρ
    simp only [t_free, t_rec, Finset.mem_union, Finset.mem_filter]
    tauto
  have ht_disj : Disjoint t_free t_rec := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  let G_fam : Fin m → Matrix (Fin 1) (Fin k) ℚ[X] :=
    fun l => LiftedPencil.liftedTestMat cert.zeroFace (F l)
  let eAll : Fin k ⊕ Fin m ≃ Fin (k + m) := finSumFinEquiv
  let G_all : Fin (k + m) → Matrix (Fin 1) (Fin k) ℚ[X] :=
    fun idx => Sum.elim FreeAndTraceRounding.coordRow G_fam (eAll.symm idx)
  let C_mat := CompanionOrbit.companionMat cert.δ k cert.δ.natDegree
  have hrealize_rec : ∀ ρ ∈ t_rec, ∃ u_ρ : ℕ → Covers.Point ℚ k,
      RationalRecurrence.evalPolyMat (K := ℚ) P_mat u_ρ = 0 ∧
      ∀ idx : Fin (k + m),
        (FreeAndTraceRounding.respPoly (G_all idx) ρ (cert.p ρ) = 0 →
          ∀ n : ℕ, RationalRecurrence.evalPolyMat (K := ℚ) (G_all idx) u_ρ n 0 = 0) ∧
        (FreeAndTraceRounding.respPoly (G_all idx) ρ (cert.p ρ) ≠ 0 →
          ConjugateCertificate.TraceDominanceSpec ρ
            (FreeAndTraceRounding.respPoly (G_all idx) ρ (cert.p ρ)).natDegree
            (FreeAndTraceRounding.respPoly (G_all idx) ρ (cert.p ρ)).leadingCoeff
            (fun n => RationalRecurrence.evalPolyMat (K := ℚ) (G_all idx) u_ρ n 0)) := by
    intro ρ hρ
    have hρ_t : ρ ∈ cert.t := (Finset.mem_filter.mp hρ).1
    have hρ_ne : evalPolyMat cert.R (y_mode ρ) ≠ 0 := (Finset.mem_filter.mp hρ).2
    have hρ_pos : 0 < ρ := cert.ht_pos ρ hρ_t
    obtain ⟨hchar, hconj⟩ := (cert.hmodes ρ hρ_t).resolve_left hρ_ne
    have h_alg : IsAlgebraic ℚ ρ :=
      ⟨C_mat.charpoly, (Matrix.charpoly_monic C_mat).ne_zero, hchar⟩
    obtain ⟨u_ρ, hu_P, hu_all, _⟩ :=
      FieldTraceRealization.realize_type_b_mode P_mat G_all hρ_pos h_alg hconj
        (cert.p ρ) (cert.hp_deg ρ hρ_t) (cert.hp_sol ρ hρ_t)
    refine ⟨u_ρ, hu_P, fun idx => ⟨fun h0 => (hu_all idx).1 h0 |>.1,
      fun hne => (hu_all idx).2 hne |>.1⟩⟩
  let u_mode : ℝ → ℕ → Covers.Point ℚ k := fun ρ =>
    if hρ : ρ ∈ t_rec then Classical.choose (hrealize_rec ρ hρ) else 0
  have hu_P : ∀ ρ ∈ t_rec, evalPolyMat (K := ℚ) P_mat (u_mode ρ) = 0 := by
    intro ρ hρ
    simp only [u_mode, dif_pos hρ]
    exact (Classical.choose_spec (hrealize_rec ρ hρ)).1
  have hu_zero : ∀ ρ ∈ t_rec, ∀ H : Matrix (Fin 1) (Fin k) ℚ[X],
      ((∃ ν, H = coordRow ν) ∨ (∃ i, H = G_fam i)) →
      (∀ n, evalPolyMat H (fun n ν => ρ ^ n * (cert.p ρ ν).eval (n : ℝ)) n 0 = 0) →
      ∀ n, evalPolyMat (K := ℚ) H (u_mode ρ) n 0 = 0 := by
    intro ρ hρ H hH h0
    have hρ_t : ρ ∈ cert.t := (Finset.mem_filter.mp hρ).1
    have hresp0 : FreeAndTraceRounding.respPoly H ρ (cert.p ρ) = 0 :=
      (FreeAndTraceRounding.evalPolyMat_mode_zero_iff H (cert.ht_pos ρ hρ_t) (cert.p ρ)).mp h0
    rcases hH with ⟨ν, rfl⟩ | ⟨i, rfl⟩
    · have hG : G_all (eAll (.inl ν)) = coordRow ν := by simp [G_all]
      have hspec := ((Classical.choose_spec (hrealize_rec ρ hρ)).2 (eAll (.inl ν))).1
      rw [hG] at hspec
      simpa only [u_mode, dif_pos hρ] using hspec hresp0
    · have hG : G_all (eAll (.inr i)) = G_fam i := by simp [G_all]
      have hspec := ((Classical.choose_spec (hrealize_rec ρ hρ)).2 (eAll (.inr i))).1
      rw [hG] at hspec
      simpa only [u_mode, dif_pos hρ] using hspec hresp0
  have hu_dom : ∀ ρ ∈ t_rec, ∀ H : Matrix (Fin 1) (Fin k) ℚ[X],
      ((∃ ν, H = coordRow ν) ∨ (∃ i, H = G_fam i)) →
      ∀ Q : ℝ[X], Q ≠ 0 →
      (∀ n, evalPolyMat H (fun n ν => ρ ^ n * (cert.p ρ ν).eval (n : ℝ)) n 0 = ρ ^ n * Q.eval (n : ℝ)) →
      ConjugateCertificate.TraceDominanceSpec ρ Q.natDegree Q.leadingCoeff
        (fun n => evalPolyMat (K := ℚ) H (u_mode ρ) n 0) := by
    intro ρ hρ H hH Q hQ_ne hQ_eq
    have hρ_t : ρ ∈ cert.t := (Finset.mem_filter.mp hρ).1
    have hρ_pos : 0 < ρ := cert.ht_pos ρ hρ_t
    have hresp_eq : FreeAndTraceRounding.respPoly H ρ (cert.p ρ) = Q := by
      rw [← sub_eq_zero]
      refine FreeAndTraceRounding.poly_eq_zero_of_nat_eval_zero _ fun n => ?_
      have hn := hQ_eq n
      rw [FreeAndTraceRounding.evalPolyMat_mode_eq_respPoly] at hn
      have hmul := mul_left_cancel₀ (pow_pos hρ_pos n).ne' hn
      rw [Polynomial.eval_sub, hmul, sub_self]
    rcases hH with ⟨ν, rfl⟩ | ⟨i, rfl⟩
    · have hG : G_all (eAll (.inl ν)) = coordRow ν := by simp [G_all]
      have hspec := ((Classical.choose_spec (hrealize_rec ρ hρ)).2 (eAll (.inl ν))).2
      rw [hG, hresp_eq] at hspec
      simpa only [u_mode, dif_pos hρ] using hspec hQ_ne
    · have hG : G_all (eAll (.inr i)) = G_fam i := by simp [G_all]
      have hspec := ((Classical.choose_spec (hrealize_rec ρ hρ)).2 (eAll (.inr i))).2
      rw [hG, hresp_eq] at hspec
      simpa only [u_mode, dif_pos hρ] using hspec hQ_ne
  obtain ⟨u_rat, N₀, hu_rat_P, hu_rat_pos, hu_rat_st⟩ :=
    FreeAndTraceRounding.combine_trace_and_free_rat P_mat cert.R cert.hproj.free.1 G_fam
      cert.t t_free t_rec cert.ht_pos ht_union ht_disj cert.p
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2) cert.hy_pos u_mode hu_P hu_zero hu_dom
  obtain ⟨_, x, hmixed, hover, _, _, hsigns⟩ :=
    LiftedPencil.recover_mixed_run P strict cert.zeroFace cert.hstrict u_rat N₀ hu_rat_P hu_rat_pos
      F hu_rat_st
  exact ⟨x, hmixed, hover, hsigns⟩

/-- Common-grid soundness: any `GridMixedA2Cert P strict` yields a common denominator `q > 0`
and infinite common-grid executions of `FixedCert.grid P strict q` and `Grid.OnGrid P q`. -/
theorem grid_mixed_nontermination_of_a2Cert {d r : ℕ} {P : Rows d r} {strict : Fin r → Bool}
    (cert : GridMixedA2Cert P strict) :
    ∃ q : ℕ, 0 < q ∧ Nontermination (FixedCert.grid P strict q) ∧ Nontermination (Grid.OnGrid P q) := by
  classical
  let k := LiftedPencil.kRetained d cert.zeroFace
  let P_mat := LiftedPencil.liftedPencil P cert.zeroFace
  let y_mode : ℝ → ℕ → Covers.Point ℝ k := fun ρ n ν => ρ ^ n * (cert.p ρ ν).eval (n : ℝ)
  let t_free : Finset ℝ := cert.t.filter (fun ρ => evalPolyMat cert.R (y_mode ρ) = 0)
  let t_rec : Finset ℝ := cert.t.filter (fun ρ => evalPolyMat cert.R (y_mode ρ) ≠ 0)
  have ht_union : cert.t = t_free ∪ t_rec := by
    ext ρ
    simp only [t_free, t_rec, Finset.mem_union, Finset.mem_filter]
    tauto
  have ht_disj : Disjoint t_free t_rec := by
    rw [Finset.disjoint_left]
    intro ρ h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  let C_mat := CompanionOrbit.companionMat cert.δ k cert.δ.natDegree
  have hrealize_rec : ∀ ρ ∈ t_rec, ∃ u_ρ : ℕ → Covers.Point ℚ k,
      RationalRecurrence.evalPolyMat (K := ℚ) P_mat u_ρ = 0 ∧
      (∀ ν : Fin k,
        (FreeAndTraceRounding.respPoly (coordRow ν) ρ (cert.p ρ) = 0 →
          ∀ n : ℕ, RationalRecurrence.evalPolyMat (K := ℚ) (coordRow ν) u_ρ n 0 = 0) ∧
        (FreeAndTraceRounding.respPoly (coordRow ν) ρ (cert.p ρ) ≠ 0 →
          ConjugateCertificate.TraceDominanceSpec ρ
            (FreeAndTraceRounding.respPoly (coordRow ν) ρ (cert.p ρ)).natDegree
            (FreeAndTraceRounding.respPoly (coordRow ν) ρ (cert.p ρ)).leadingCoeff
            (fun n => RationalRecurrence.evalPolyMat (K := ℚ) (coordRow ν) u_ρ n 0))) ∧
      (∃ q_den : ℕ, 0 < q_den ∧ ∀ (n : ℕ) (ν : Fin k), ∃ z : ℤ, u_ρ n ν = (z : ℚ) / q_den) := by
    intro ρ hρ
    have hρ_t : ρ ∈ cert.t := (Finset.mem_filter.mp hρ).1
    have hρ_ne : evalPolyMat cert.R (y_mode ρ) ≠ 0 := (Finset.mem_filter.mp hρ).2
    have hρ_pos : 0 < ρ := cert.ht_pos ρ hρ_t
    obtain ⟨hchar, hconj⟩ := (cert.hmodes ρ hρ_t).resolve_left hρ_ne
    have h_alg : IsAlgebraic ℚ ρ :=
      ⟨C_mat.charpoly, (Matrix.charpoly_monic C_mat).ne_zero, hchar⟩
    have h_int : IsIntegral ℤ ρ := cert.hint ρ hρ_t hρ_ne
    obtain ⟨u_ρ, hu_P, hu_all, hu_grid⟩ :=
      FieldTraceRealization.realize_type_b_mode P_mat (coordRow (k := k)) hρ_pos h_alg hconj
        (cert.p ρ) (cert.hp_deg ρ hρ_t) (cert.hp_sol ρ hρ_t)
    exact ⟨u_ρ, hu_P, fun ν => ⟨fun h0 => (hu_all ν).1 h0 |>.1,
      fun hne => (hu_all ν).2 hne |>.1⟩, hu_grid h_int⟩
  let u_mode : ℝ → ℕ → Covers.Point ℚ k := fun ρ =>
    if hρ : ρ ∈ t_rec then Classical.choose (hrealize_rec ρ hρ) else 0
  have hu_P : ∀ ρ ∈ t_rec, evalPolyMat (K := ℚ) P_mat (u_mode ρ) = 0 := by
    intro ρ hρ
    simp only [u_mode, dif_pos hρ]
    exact (Classical.choose_spec (hrealize_rec ρ hρ)).1
  have hu_zero : ∀ ρ ∈ t_rec, ∀ ν : Fin k,
      (∀ n, evalPolyMat (coordRow ν) (fun n j => ρ ^ n * (cert.p ρ j).eval (n : ℝ)) n 0 = 0) →
      ∀ n, evalPolyMat (K := ℚ) (coordRow ν) (u_mode ρ) n 0 = 0 := by
    intro ρ hρ ν h0
    have hρ_t : ρ ∈ cert.t := (Finset.mem_filter.mp hρ).1
    have hresp0 : FreeAndTraceRounding.respPoly (coordRow ν) ρ (cert.p ρ) = 0 :=
      (FreeAndTraceRounding.evalPolyMat_mode_zero_iff (coordRow ν) (cert.ht_pos ρ hρ_t) (cert.p ρ)).mp h0
    simp only [u_mode, dif_pos hρ]
    exact ((Classical.choose_spec (hrealize_rec ρ hρ)).2.1 ν).1 hresp0
  have hu_dom : ∀ ρ ∈ t_rec, ∀ ν : Fin k, ∀ Q : ℝ[X], Q ≠ 0 →
      (∀ n, evalPolyMat (coordRow ν) (fun n j => ρ ^ n * (cert.p ρ j).eval (n : ℝ)) n 0 = ρ ^ n * Q.eval (n : ℝ)) →
      ConjugateCertificate.TraceDominanceSpec ρ Q.natDegree Q.leadingCoeff
        (fun n => evalPolyMat (K := ℚ) (coordRow ν) (u_mode ρ) n 0) := by
    intro ρ hρ ν Q hQ_ne hQ_eq
    have hρ_t : ρ ∈ cert.t := (Finset.mem_filter.mp hρ).1
    have hρ_pos : 0 < ρ := cert.ht_pos ρ hρ_t
    have hresp_eq : FreeAndTraceRounding.respPoly (coordRow ν) ρ (cert.p ρ) = Q := by
      rw [← sub_eq_zero]
      refine FreeAndTraceRounding.poly_eq_zero_of_nat_eval_zero _ fun n => ?_
      have hn := hQ_eq n
      rw [FreeAndTraceRounding.evalPolyMat_mode_eq_respPoly] at hn
      have hmul := mul_left_cancel₀ (pow_pos hρ_pos n).ne' hn
      rw [Polynomial.eval_sub, hmul, sub_self]
    simp only [u_mode, dif_pos hρ]
    have hspec := ((Classical.choose_spec (hrealize_rec ρ hρ)).2.1 ν).2
    rw [hresp_eq] at hspec
    exact hspec hQ_ne
  have hu_grid : ∀ ρ ∈ t_rec, ∃ q_ρ : ℕ, 0 < q_ρ ∧ ∀ n ν, ∃ z : ℤ, u_mode ρ n ν = (z : ℚ) / q_ρ := by
    intro ρ hρ
    simp only [u_mode, dif_pos hρ]
    exact (Classical.choose_spec (hrealize_rec ρ hρ)).2.2
  obtain ⟨u_grid, N₀, q_tot, z_tot, hq_tot_pos, hu_grid_P, hu_grid_pos, hu_grid_z⟩ :=
    FreeAndTraceRounding.combine_trace_and_free_grid P_mat cert.R cert.hproj.free.1
      cert.t t_free t_rec cert.ht_pos ht_union ht_disj cert.p
      (fun ρ hρ => (Finset.mem_filter.mp hρ).2) cert.hy_pos cert.hr_ge_one
      u_mode hu_P hu_zero hu_dom hu_grid
  obtain ⟨q', w, hq'_pos, hw_grid, hw_onGrid, _⟩ :=
    LiftedPencil.recover_grid_run P strict cert.zeroFace cert.hstrict u_grid N₀ hu_grid_P hu_grid_pos
      ⟨q_tot, z_tot, hq_tot_pos, hu_grid_z⟩ (Fin.elim0 : Fin 0 → Covers.Test d) (fun l => l.elim0)
  exact ⟨q', hq'_pos, ⟨w 0, w, rfl, hw_grid⟩, ⟨w 0, w, rfl, hw_onGrid⟩⟩

end Soundness

/-! ## Section 4: Top-Level Unconditional Equivalences, Theorem 13, and Corollary 14 over `ℚ` -/

section TopLevel

variable {d r m k : ℕ}

/-- Unconditional Appendix A.2 equivalence for real mixed `Rows` systems. -/
theorem real_mixed_nontermination_iff_a2Cert (P : Rows d r) (strict : Fin r → Bool) :
    Nontermination (OrbitCover.realMixed P strict) ↔ Nonempty (RealMixedA2Cert P strict) :=
  ⟨real_mixed_a2Cert_of_nontermination P strict, fun ⟨c⟩ => real_mixed_nontermination_of_a2Cert c⟩

/-- Unconditional Appendix A.2 equivalence for real weak `Rows` systems. -/
theorem real_nontermination_iff_a2Cert (P : Rows d r) :
    Nontermination (Separations.Over ℝ P) ↔ Nonempty (RealA2Cert P) := by
  rw [← RationalStabilization.realMixed_false_eq_over P]
  exact real_mixed_nontermination_iff_a2Cert P (fun _ => false)

/-- Unconditional Appendix A.2 equivalence for rational mixed `Rows` systems. -/
theorem rat_mixed_nontermination_iff_a2Cert (P : Rows d r) (strict : Fin r → Bool) :
    Nontermination (FixedCert.mixed P strict) ↔ Nonempty (RationalMixedA2Cert P strict) := by
  constructor
  · intro nt
    obtain ⟨cert, _⟩ := exists_rational_mixed_a2Cert_bounded P strict nt
    exact ⟨cert⟩
  · rintro ⟨cert⟩
    obtain ⟨x, hx, _⟩ := rat_mixed_run_and_signs_of_a2Cert cert (Fin.elim0 : Fin 0 → Covers.Test d)
    exact ⟨x 0, x, rfl, hx⟩

/-- Unconditional Appendix A.2 equivalence for rational weak `Rows` systems. -/
theorem rat_nontermination_iff_a2Cert (P : Rows d r) :
    Nontermination (Separations.Over ℚ P) ↔ Nonempty (RationalA2Cert P) := by
  have heq : FixedCert.mixed P (fun _ => false) = Separations.Over ℚ P := by
    funext x y
    exact propext (LiftedPencil.mixed_false_iff_over P x y)
  rw [← heq]
  exact rat_mixed_nontermination_iff_a2Cert P (fun _ => false)

/-- Appendix A.5 polynomial degree bound on `RationalA2Cert P`. -/
theorem rat_a2Cert_polyBounded_degree (P : Rows d r)
    (nt : Nontermination (Separations.Over ℚ P)) :
    ∃ cert : RationalA2Cert P,
      cert.D_star ≤ 2 * ShortA5Bounds.a2DegreeBound d r ∧
      cert.D_star ≤ 2 * ShortA5Bounds.a2DegreePoly.eval
        (Complexity.Decision.encodePackedRows ⟨d, r, P⟩).length := by
  have nt_mixed : Nontermination (FixedCert.mixed P (fun _ => false)) := by
    obtain ⟨z, x, hx0, hx⟩ := nt
    exact ⟨z, x, hx0, fun n => (LiftedPencil.mixed_false_iff_over P (x n) (x (n + 1))).mpr (hx n)⟩
  exact exists_rational_mixed_a2Cert_bounded P (fun _ => false) nt_mixed

/-- Unconditional Appendix A.2 equivalence for common-grid mixed `Rows` systems. -/
theorem grid_mixed_nontermination_iff_a2Cert (P : Rows d r) (strict : Fin r → Bool) :
    (∃ q : ℕ, 0 < q ∧ Nontermination (FixedCert.grid P strict q)) ↔
      Nonempty (GridMixedA2Cert P strict) := by
  constructor
  · rintro ⟨q, hq, nt⟩
    exact grid_mixed_a2Cert_of_nontermination P strict hq nt
  · rintro ⟨cert⟩
    obtain ⟨q, hq, hmixed, _⟩ := grid_mixed_nontermination_of_a2Cert cert
    exact ⟨q, hq, hmixed⟩

/-- Unconditional Appendix A.2 equivalence for common-grid weak `Rows` systems. -/
theorem grid_nontermination_iff_a2Cert (P : Rows d r) :
    (∃ q : ℕ, 0 < q ∧ Nontermination (Grid.OnGrid P q)) ↔ Nonempty (GridA2Cert P) := by
  have heq : ∀ q : ℕ, FixedCert.grid P (fun _ => false) q = Grid.OnGrid P q := by
    intro q
    funext u v
    exact propext (LiftedPencil.grid_false_iff_onGrid P q u v)
  simp_rw [← heq]
  exact grid_mixed_nontermination_iff_a2Cert P (fun _ => false)

/-- Unconditional Theorem 13 rational sign stabilization for mixed `Rows` systems. -/
theorem rows_rat_mixed_stabilizes (P : Rows d r) (strict : Fin r → Bool)
    (F : Fin m → Covers.Test d) :
    Covers.Stabilizes (FixedCert.mixed P strict) F := by
  intro nt
  obtain ⟨cert⟩ := (rat_mixed_nontermination_iff_a2Cert P strict).mp nt
  obtain ⟨x, hmixed, _, N_s, hsigns⟩ := rat_mixed_run_and_signs_of_a2Cert cert F
  exact ⟨x, hmixed, fun l => ⟨N_s, fun n hn => hsigns l n hn⟩⟩

/-- Unconditional Theorem 13 rational sign stabilization for weak `Rows` systems. -/
theorem rows_rat_stabilizes (P : Rows d r) (F : Fin m → Covers.Test d) :
    Covers.Stabilizes (Separations.Over ℚ P) F := by
  have heq : FixedCert.mixed P (fun _ => false) = Separations.Over ℚ P := by
    funext x y
    exact propext (LiftedPencil.mixed_false_iff_over P x y)
  rw [← heq]
  exact rows_rat_mixed_stabilizes P (fun _ => false) F

/-- Unconditional Theorem 13 rational sign stabilization for `Isolation.FE (K := ℚ) P`. -/
theorem fe_rat_stabilizes (P : Rows d r) (F : Fin m → Covers.Test d) :
    Covers.Stabilizes (Isolation.FE (K := ℚ) P) F := by
  rw [RationalStabilization.fe_eq_over]
  exact rows_rat_stabilizes P F

/-- Unconditional Theorem 13 rational sign stabilization for arbitrary rational mixed linear systems. -/
theorem rat_mixed_stabilizes {J : Type} [Fintype J]
    (A B : Fin r → Covers.Point ℚ d →ₗ[ℚ] ℚ) (c : Fin r → ℚ) (sel : J → Fin r)
    (F : Fin m → Covers.Test d) :
    Covers.Stabilizes (RegularSigns.Mixed A B c sel) F := by
  obtain ⟨P, strict, hiff⟩ := LiftedPencil.clear_rat_mixed A B c sel
  have heq : RegularSigns.Mixed A B c sel = FixedCert.mixed P strict := by
    funext x y
    exact propext (hiff x y)
  rw [heq]
  exact rows_rat_mixed_stabilizes P strict F

/-- Unconditional Theorem 13 rational sign stabilization for arbitrary rational weak linear systems. -/
theorem rat_stabilizes (A B : Fin r → Covers.Point ℚ d →ₗ[ℚ] ℚ) (c : Fin r → ℚ)
    (F : Fin m → Covers.Test d) :
    Covers.Stabilizes (Chain.Edge A B c) F := by
  obtain ⟨P, hiff⟩ := LiftedPencil.clear_rat_edge A B c
  have heq : Chain.Edge A B c = Separations.Over ℚ P := by
    funext x y
    exact propext (hiff x y)
  rw [heq]
  exact rows_rat_stabilizes P F

/-- Unconditional Corollary 14 over `ℚ` for mixed `Rows` systems. -/
theorem rows_rat_mixed_terminating_cover (P : Rows d r) (strict : Fin r → Bool)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y, FixedCert.mixed P strict x y → ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℚ) F (U a))) :
    ¬ Nontermination (FixedCert.mixed P strict) :=
  Covers.terminating_cover _ F U (rows_rat_mixed_stabilizes P strict F) cover terminates

/-- Unconditional Corollary 14 over `ℚ` for weak `Rows` systems. -/
theorem rows_rat_terminating_cover (P : Rows d r)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y, Separations.Over ℚ P x y → ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℚ) F (U a))) :
    ¬ Nontermination (Separations.Over ℚ P) :=
  Covers.terminating_cover _ F U (rows_rat_stabilizes P F) cover terminates

/-- Unconditional Corollary 14 over `ℚ` for `Isolation.FE (K := ℚ) P`. -/
theorem fe_rat_terminating_cover (P : Rows d r)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y, Isolation.FE (K := ℚ) P x y → ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℚ) F (U a))) :
    ¬ Nontermination (Isolation.FE (K := ℚ) P) :=
  Covers.terminating_cover _ F U (fe_rat_stabilizes P F) cover terminates

/-- Unconditional Corollary 14 over `ℚ` for arbitrary rational mixed linear systems. -/
theorem rat_mixed_terminating_cover {J : Type} [Fintype J]
    (A B : Fin r → Covers.Point ℚ d →ₗ[ℚ] ℚ) (c : Fin r → ℚ) (sel : J → Fin r)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y, RegularSigns.Mixed A B c sel x y → ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℚ) F (U a))) :
    ¬ Nontermination (RegularSigns.Mixed A B c sel) :=
  Covers.terminating_cover _ F U (rat_mixed_stabilizes A B c sel F) cover terminates

/-- Unconditional Corollary 14 over `ℚ` for arbitrary rational weak linear systems. -/
theorem rat_terminating_cover (A B : Fin r → Covers.Point ℚ d →ₗ[ℚ] ℚ) (c : Fin r → ℚ)
    (F : Fin m → Covers.Test d) (U : Fin k → (Fin m → Covers.Sign) → Prop)
    (cover : ∀ x y, Chain.Edge A B c x y → ∃ a, Covers.member F (U a) x y)
    (terminates : ∀ a, ¬ Nontermination (Covers.member (K := ℚ) F (U a))) :
    ¬ Nontermination (Chain.Edge A B c) :=
  Covers.terminating_cover _ F U (rat_stabilizes A B c F) cover terminates

end TopLevel

end

end SLC.Routes.RationalComplete
