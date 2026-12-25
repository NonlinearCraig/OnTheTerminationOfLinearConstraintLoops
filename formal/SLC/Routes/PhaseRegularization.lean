import SLC.Paper.RegularSignsNewton
import SLC.Routes.RationalRecurrence
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Phase-Preserving Real Regularization and Generator Preservation (`W_λ ⊆ V_λ`)

Formalizes Appendix A.3 of `field-certificates.tex`: given a rational recurrence
system `P_mat(S) u = 0` with companion shift `E_stack(S) u = I_W *ᵥ (M_W^n *ᵥ α₀)`
and cyclic spectral data `(Spec, Π_map, e_vec)`, builds a phase-augmented real
system combining `y`, four nonnegative real/imaginary blocks per non-unit phase
`ω = λ / ‖λ‖`, and positive real markers `m_λ = ‖λ‖^n`. Applying
`Windows.lemma65` and `Degree.real_polynomial` yields a strictly positive
exponential-polynomial trajectory `y` whose leading pairs cap every complex mode
`W_λ` inside `V_λ`.
-/

namespace SLC.Routes.PhaseRegularization

open Finset Matrix Polynomial
open SLC.Covers SLC.RegularSigns SLC.RegularSigns.Polynomial SLC.RegularSigns.Windows
open SLC.Routes.RationalRecurrence

noncomputable section

section PhaseHelpers

/-- Unit-circle phase `z / ‖z‖` of a complex number `z`. -/
def phaseOf (z : ℂ) : ℂ :=
  z / (‖z‖ : ℂ)

theorem phaseOf_norm {z : ℂ} (hz : z ≠ 0) : ‖phaseOf z‖ = 1 := by
  rw [phaseOf, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  exact div_self (norm_ne_zero_iff.mpr hz)

theorem phaseOf_ne_zero {z : ℂ} (hz : z ≠ 0) : phaseOf z ≠ 0 := by
  intro h
  have hn : ‖phaseOf z‖ = 0 := by rw [h, norm_zero]
  rw [phaseOf_norm hz] at hn
  exact one_ne_zero hn

theorem phaseOf_mul_norm {z : ℂ} (hz : z ≠ 0) : phaseOf z * (‖z‖ : ℂ) = z := by
  rw [phaseOf, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

theorem phaseOf_inv_mul_self {z : ℂ} (hz : z ≠ 0) : (phaseOf z)⁻¹ * z = (‖z‖ : ℂ) := by
  rw [inv_mul_eq_iff_eq_mul₀ (phaseOf_ne_zero hz), phaseOf_mul_norm hz]

/-- Phase-twisted shift evaluation `M(ω S) v` up to shift degree `L`. -/
def evalPolyMatPhase (L : ℕ) (ω : ℂ) {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℚ[X]) (v : ℕ → Covers.Point ℂ d₂)
    (n : ℕ) (i : Fin d₁) : ℂ :=
  ∑ j : Fin d₂, ∑ t : Fin (L + 1),
    ((M i j).coeff t.val : ℂ) * ω ^ t.val * v (n + t.val) j

private theorem algebraMap_rat_cast_complex (q : ℚ) : algebraMap ℚ ℂ q = (q : ℂ) :=
  map_ratCast (algebraMap ℚ ℂ) q

private theorem algebraMap_rat_cast_real (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) :=
  map_ratCast (algebraMap ℚ ℝ) q

theorem evalPolyMatPhase_mul_pow (L : ℕ) (ω : ℂ) {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℚ[X]) (hdeg : ∀ i j, (M i j).natDegree ≤ L)
    (v : ℕ → Covers.Point ℂ d₂) (n : ℕ) (i : Fin d₁) :
    ω ^ n * evalPolyMatPhase L ω M v n i =
      evalPolyMat M (fun s j => ω ^ s * v s j) n i := by
  unfold evalPolyMatPhase evalPolyMat
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [evalScalarPoly_eq_sum_range (M i j) (Nat.lt_succ_of_le (hdeg i j)),
    ← Fin.sum_univ_eq_sum_range, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  dsimp only
  rw [algebraMap_rat_cast_complex, pow_add]
  ring

theorem evalPolyMatPhase_eq_zero_iff (L : ℕ) {ω : ℂ} (hω : ω ≠ 0) {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℚ[X]) (hdeg : ∀ i j, (M i j).natDegree ≤ L)
    (v : ℕ → Covers.Point ℂ d₂) :
    (∀ n i, evalPolyMatPhase L ω M v n i = 0) ↔
      evalPolyMat M (fun s j => ω ^ s * v s j) = 0 := by
  constructor
  · intro h
    funext n i
    rw [← evalPolyMatPhase_mul_pow L ω M hdeg v n i, h n i, mul_zero]
    rfl
  · intro h n i
    have h0 := congrFun (congrFun h n) i
    rw [← evalPolyMatPhase_mul_pow L ω M hdeg v n i] at h0
    exact (mul_eq_zero.mp h0).resolve_left (pow_ne_zero n hω)

theorem evalPolyMatPhase_at_zero (L : ℕ) (ω : ℂ) {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℚ[X]) (hdeg : ∀ i j, (M i j).natDegree ≤ L)
    (v : ℕ → Covers.Point ℂ d₂) (i : Fin d₁) :
    evalPolyMatPhase L ω M v 0 i = evalPolyMat M (fun s j => ω ^ s * v s j) 0 i := by
  simpa only [pow_zero, one_mul] using evalPolyMatPhase_mul_pow L ω M hdeg v 0 i

theorem evalPolyMatPhase_inv_real (L : ℕ) {ω : ℂ} (hω : ω ≠ 0) {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℚ[X]) (hdeg : ∀ i j, (M i j).natDegree ≤ L)
    (u : ℕ → Covers.Point ℝ d₂) (n : ℕ) (i : Fin d₁) :
    evalPolyMatPhase L ω M (fun s j => ω⁻¹ ^ s * (u s j : ℂ)) n i =
      ω⁻¹ ^ n * (evalPolyMat (K := ℝ) M u n i : ℂ) := by
  have h1 : ω ^ n * evalPolyMatPhase L ω M (fun s j => ω⁻¹ ^ s * (u s j : ℂ)) n i =
      evalPolyMat (K := ℂ) M (fun s j => (u s j : ℂ)) n i := by
    rw [evalPolyMatPhase_mul_pow L ω M hdeg]
    congr 1
    funext s j
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hω, one_pow, one_mul]
  have h2 : evalPolyMat (K := ℂ) M (fun s j => (u s j : ℂ)) n i =
      (evalPolyMat (K := ℝ) M u n i : ℂ) := by
    unfold evalPolyMat evalScalarPoly Polynomial.sum
    push_cast
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    rw [algebraMap_rat_cast_complex, algebraMap_rat_cast_real, Complex.ofReal_ratCast]
  rw [h2] at h1
  apply mul_left_cancel₀ (pow_ne_zero n hω)
  rw [h1, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hω, one_pow, one_mul]

theorem evalPolyMat_const_mul {K : Type} [Field K] [Algebra ℚ K] {d₁ d₂ d₃ : ℕ}
    (A : Matrix (Fin d₁) (Fin d₂) ℚ) (M : Matrix (Fin d₂) (Fin d₃) ℚ[X])
    (v : ℕ → Covers.Point K d₃) (n : ℕ) :
    evalPolyMat (A.map C * M) v n = (A.map (algebraMap ℚ K)) *ᵥ evalPolyMat M v n := by
  rw [evalPolyMat_mul]
  ext i
  unfold evalPolyMat Matrix.mulVec dotProduct
  refine sum_congr rfl fun j _ => ?_
  simp only [Matrix.map_apply, evalScalarPoly_C]

theorem const_mul_natDegree_le {d₁ d₂ d₃ : ℕ} (L : ℕ)
    (A : Matrix (Fin d₁) (Fin d₂) ℚ) (M : Matrix (Fin d₂) (Fin d₃) ℚ[X])
    (hdeg : ∀ i j, (M i j).natDegree ≤ L) (i : Fin d₁) (j : Fin d₃) :
    ((A.map C * M) i j).natDegree ≤ L := by
  rw [Matrix.mul_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun r _ => ?_
  rw [Matrix.map_apply]
  exact (natDegree_C_mul_le _ _).trans (hdeg r j)

end PhaseHelpers

section ExpPolyAsymptotics

/-- Sum of real exponential-polynomial terms over `t : Finset ℝ`. -/
def expPolySum (t : Finset ℝ) (p : ℝ → ℝ[X]) (n : ℕ) : ℝ :=
  ∑ ρ ∈ t, ρ ^ n * (p ρ).eval (n : ℝ)

theorem expPolySum_eq_series (t : Finset ℝ) (p : ℝ → ℝ[X]) (D : ℕ)
    (hdeg : ∀ ρ ∈ t, (p ρ).natDegree ≤ D) :
    expPolySum t p =
      RegularSigns.series t id (fun ρ j => (p ρ).coeff j) (fun _ => D) := by
  funext n
  unfold expPolySum RegularSigns.series RegularSigns.term
  refine sum_congr rfl fun ρ hρ => ?_
  rw [id_eq, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hdeg ρ hρ))]

theorem expPolySum_leading_pos {t : Finset ℝ} {p : ℝ → ℝ[X]} {D : ℕ} {r_lead : ℝ}
    (ht_pos : ∀ ρ ∈ t, 0 < ρ) (hdeg : ∀ ρ ∈ t, (p ρ).natDegree ≤ D)
    (hr_mem : r_lead ∈ t) (htop : ∀ ρ ∈ t, r_lead < ρ → p ρ = 0)
    (hmargin : Margin r_lead 0 (expPolySum t p)) :
    p r_lead ≠ 0 ∧ 0 < (p r_lead).coeff (p r_lead).natDegree := by
  have hne : p r_lead ≠ 0 := by
    intro hz
    have hminor : Minor r_lead 0 (expPolySum t p) := by
      rw [expPolySum_eq_series t p D hdeg]
      refine Minor.sum (ht_pos _ hr_mem) t _ fun ρ hρ => ?_
      by_cases hlt : ρ < r_lead
      · have hsub : ∀ j ∈ range (D + 1),
            Minor r_lead 0 (fun n => (p ρ).coeff j * RegularSigns.monomial ρ j n) :=
          fun j _ => Minor.coeff (ht_pos ρ hρ) (.inl hlt) _
        have hms := Minor.sum (ht_pos _ hr_mem) (range (D + 1))
          (fun j n => (p ρ).coeff j * RegularSigns.monomial ρ j n) hsub
        have heq : RegularSigns.term (id ρ) (fun j => (p ρ).coeff j) D =
            fun n => ∑ j ∈ range (D + 1), (p ρ).coeff j * RegularSigns.monomial ρ j n := by
          funext n
          simp only [RegularSigns.term, id_eq, mul_sum, RegularSigns.monomial]
          refine sum_congr rfl fun j _ => by ring
        simpa only [heq] using hms
      · have hle : r_lead ≤ ρ := le_of_not_gt hlt
        have hp0 : p ρ = 0 := by
          rcases eq_or_lt_of_le hle with rfl | hgt
          · exact hz
          · exact htop ρ hρ hgt
        have hzfun : RegularSigns.term (id ρ) (fun j => (p ρ).coeff j) D = fun _ => 0 := by
          funext n
          simp [RegularSigns.term, hp0]
        simpa only [hzfun] using Minor.zero (ht_pos _ hr_mem) 0
    obtain ⟨c, hc, N, hN⟩ := hmargin
    obtain ⟨M, hM⟩ := hminor _ (half_pos hc)
    let n := N + M + 1
    have h1 := hN n (by omega)
    have h2 := (le_abs_self _).trans (hM n (by omega))
    have hlt := mul_lt_mul_of_pos_right (half_lt_self hc)
      (monomial_pos (ht_pos _ hr_mem) 0 (by omega : 0 < n))
    linarith
  refine ⟨hne, ?_⟩
  let d_lead := (p r_lead).natDegree
  have hlead_eq : RegularSigns.combined t id (fun ρ j => (p ρ).coeff j) (fun _ => D)
      r_lead d_lead = (p r_lead).coeff d_lead := by
    unfold RegularSigns.combined
    have hinner (ρ : ℝ) (_ : ρ ∈ t) :
        (∑ j ∈ range (D + 1), if id ρ = r_lead ∧ j = d_lead then (p ρ).coeff j else 0) =
          if ρ = r_lead then (p r_lead).coeff d_lead else 0 := by
      rw [id_eq]
      split_ifs with h
      · have hd_mem : d_lead ∈ range (D + 1) :=
          mem_range.mpr (Nat.lt_succ_of_le (hdeg r_lead hr_mem))
        rw [h, sum_eq_single d_lead]
        · simp
        · intro j _ hj
          simp [hj]
        · intro hno
          exact (hno hd_mem).elim
      · refine sum_eq_zero fun j _ => ?_
        simp [h]
    rw [sum_congr rfl hinner, sum_ite_eq', if_pos hr_mem]
  have hlead : Leading r_lead d_lead ((p r_lead).coeff d_lead) (expPolySum t p) := by
    rw [← hlead_eq, expPolySum_eq_series t p D hdeg]
    refine series_leading t id (fun ρ j => (p ρ).coeff j) (fun _ => D)
      (ht_pos _ hr_mem) ht_pos fun ρ hρ j _ hcoeff => ?_
    dsimp only [id_eq] at hcoeff ⊢
    rcases lt_trichotomy ρ r_lead with hlt | rfl | hgt
    · exact .inr (.inl hlt)
    · have hjle : j ≤ d_lead := Polynomial.le_natDegree_of_ne_zero hcoeff
      rcases eq_or_lt_of_le hjle with rfl | hjlt
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inr ⟨rfl, hjlt⟩)
    · exfalso
      apply hcoeff
      rw [htop ρ hρ hgt, coeff_zero]
  have hcoeff_ne : (p r_lead).coeff d_lead ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  rcases hcoeff_ne.lt_or_gt with hneg | hpos
  · exfalso
    obtain ⟨N, hN⟩ := hlead.sign (ht_pos _ hr_mem) hcoeff_ne
    obtain ⟨M, hM⟩ := hmargin.positive (ht_pos _ hr_mem)
    have hlt := ((hN (N + M) (by omega)).2).mpr hneg
    have hgt := hM (N + M) (by omega)
    linarith
  · exact hpos

theorem expPolySum_cap_of_abs_le {t : Finset ℝ} {p q : ℝ → ℝ[X]} {D : ℕ}
    {r_lead : ℝ} {d_lead : ℕ}
    (ht_pos : ∀ ρ ∈ t, 0 < ρ)
    (hp_deg : ∀ ρ ∈ t, (p ρ).natDegree ≤ D)
    (hq_deg : ∀ ρ ∈ t, (q ρ).natDegree ≤ D)
    (hr_mem : r_lead ∈ t)
    (htop : ∀ ρ ∈ t, r_lead < ρ → p ρ = 0)
    (hd_eq : (p r_lead).natDegree = d_lead)
    (habs : ∀ n, |expPolySum t q n| ≤ expPolySum t p n) :
    ∀ σ ∈ t, q σ ≠ 0 → σ < r_lead ∨ (σ = r_lead ∧ (q σ).natDegree ≤ d_lead) := by
  classical
  intro σ hσ hqσ
  by_contra hbad
  have hgt_lex : Earlier r_lead d_lead σ (q σ).natDegree := by
    rcases lt_trichotomy σ r_lead with hlt | rfl | hgt
    · exact (hbad (.inl hlt)).elim
    · refine .inr ⟨rfl, Nat.lt_of_not_ge fun hle => hbad (.inr ⟨rfl, hle⟩)⟩
    · exact .inl hgt
  let s_nz := t.filter fun ρ => q ρ ≠ 0
  have hs_ne : s_nz.Nonempty := ⟨σ, mem_filter.mpr ⟨hσ, hqσ⟩⟩
  obtain ⟨σ_max, hσ_max_mem, hσ_max_top⟩ := exists_max_image s_nz id hs_ne
  obtain ⟨hσ_max_t, hσ_max_nz⟩ := mem_filter.mp hσ_max_mem
  let d_max := (q σ_max).natDegree
  have hσ_le : σ ≤ σ_max := hσ_max_top σ (mem_filter.mpr ⟨hσ, hqσ⟩)
  have htop_lead : Earlier r_lead d_lead σ_max d_max := by
    rcases hgt_lex with hlt | ⟨rfl, hdeg_lt⟩
    · exact .inl (hlt.trans_le hσ_le)
    · rcases eq_or_lt_of_le hσ_le with rfl | hlt
      · exact .inr ⟨rfl, hdeg_lt⟩
      · exact .inl hlt
  have hlead_eq : RegularSigns.combined t id (fun ρ j => (q ρ).coeff j) (fun _ => D)
      σ_max d_max = (q σ_max).coeff d_max := by
    unfold RegularSigns.combined
    have hinner (ρ : ℝ) (_ : ρ ∈ t) :
        (∑ j ∈ range (D + 1), if id ρ = σ_max ∧ j = d_max then (q ρ).coeff j else 0) =
          if ρ = σ_max then (q σ_max).coeff d_max else 0 := by
      rw [id_eq]
      split_ifs with h
      · have hd_mem : d_max ∈ range (D + 1) :=
          mem_range.mpr (Nat.lt_succ_of_le (hq_deg σ_max hσ_max_t))
        rw [h, sum_eq_single d_max]
        · simp
        · intro j _ hj
          simp [hj]
        · intro hno
          exact (hno hd_mem).elim
      · refine sum_eq_zero fun j _ => ?_
        simp [h]
    rw [sum_congr rfl hinner, sum_ite_eq', if_pos hσ_max_t]
  have hlead : Leading σ_max d_max ((q σ_max).coeff d_max) (expPolySum t q) := by
    rw [← hlead_eq, expPolySum_eq_series t q D hq_deg]
    refine series_leading t id (fun ρ j => (q ρ).coeff j) (fun _ => D)
      (ht_pos _ hσ_max_t) ht_pos fun ρ hρ j _ hcoeff => ?_
    dsimp only [id_eq] at hcoeff ⊢
    have hρ_nz : q ρ ≠ 0 := by
      intro hz
      apply hcoeff
      rw [hz, coeff_zero]
    have hρ_le : ρ ≤ σ_max := hσ_max_top ρ (mem_filter.mpr ⟨hρ, hρ_nz⟩)
    rcases eq_or_lt_of_le hρ_le with rfl | hlt
    · have hjle : j ≤ d_max := Polynomial.le_natDegree_of_ne_zero hcoeff
      rcases eq_or_lt_of_le hjle with rfl | hjlt
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inr ⟨rfl, hjlt⟩)
    · exact .inr (.inl hlt)
  let c := (q σ_max).coeff d_max
  have hc_ne : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hσ_max_nz
  have hminor_p : Minor σ_max d_max (expPolySum t p) := by
    rw [expPolySum_eq_series t p D hp_deg]
    refine Minor.sum (ht_pos _ hσ_max_t) t _ fun ρ hρ => ?_
    by_cases hp0 : p ρ = 0
    · have hz : RegularSigns.term (id ρ) (fun j => (p ρ).coeff j) D = fun _ => 0 := by
        funext n
        simp [RegularSigns.term, hp0]
      simpa only [hz] using Minor.zero (ht_pos _ hσ_max_t) d_max
    · have hρ_le : ρ ≤ r_lead := le_of_not_gt fun hgt => hp0 (htop ρ hρ hgt)
      have heq : RegularSigns.term (id ρ) (fun j => (p ρ).coeff j) D =
          fun n => ∑ j ∈ range (D + 1), (p ρ).coeff j * RegularSigns.monomial ρ j n := by
        funext n
        simp only [RegularSigns.term, id_eq, mul_sum, RegularSigns.monomial]
        refine sum_congr rfl fun j _ => by ring
      rw [heq]
      refine Minor.sum (ht_pos _ hσ_max_t) (range (D + 1)) _ fun j _ => ?_
      by_cases hcj : (p ρ).coeff j = 0
      · simp only [hcj, zero_mul]
        exact Minor.zero (ht_pos _ hσ_max_t) d_max
      · have hj_le : j ≤ (p ρ).natDegree := Polynomial.le_natDegree_of_ne_zero hcj
        have hearly : Earlier ρ j σ_max d_max := by
          rcases eq_or_lt_of_le hρ_le with rfl | hlt
          · rw [hd_eq] at hj_le
            rcases htop_lead with hlt | ⟨rfl, hd_lt⟩
            · exact .inl hlt
            · exact .inr ⟨rfl, hj_le.trans_lt hd_lt⟩
          · rcases htop_lead with hlt2 | ⟨rfl, _⟩
            · exact .inl (hlt.trans hlt2)
            · exact .inl hlt
        exact Minor.coeff (ht_pos ρ hρ) hearly _
  obtain ⟨N₁, hN₁⟩ := hlead (|c| / 2) (half_pos (abs_pos.mpr hc_ne))
  obtain ⟨N₂, hN₂⟩ := hminor_p (|c| / 4) (by positivity)
  let n := N₁ + N₂ + 1
  have h1 := hN₁ n (by omega)
  have h2 := hN₂ n (by omega)
  have h3 := habs n
  have hmono : 0 < RegularSigns.monomial σ_max d_max n :=
    monomial_pos (ht_pos _ hσ_max_t) d_max (by omega)
  have h_lower : (|c| / 2) * RegularSigns.monomial σ_max d_max n ≤ |expPolySum t q n| := by
    have htri := abs_sub_abs_le_abs_sub (c * RegularSigns.monomial σ_max d_max n) (expPolySum t q n)
    rw [abs_sub_comm, abs_mul,
      abs_of_nonneg (monomial_nonneg (ht_pos _ hσ_max_t) d_max n)] at htri
    linarith
  have h_upper : expPolySum t p n ≤ (|c| / 4) * RegularSigns.monomial σ_max d_max n :=
    (le_abs_self _).trans h2
  have h_gap : (|c| / 4) * RegularSigns.monomial σ_max d_max n <
      (|c| / 2) * RegularSigns.monomial σ_max d_max n :=
    mul_lt_mul_of_pos_right (by linarith [abs_pos.mpr hc_ne]) hmono
  linarith

theorem realPoly_eq_zero_of_eval_nat_zero (p : ℝ[X]) (h : ∀ n : ℕ, p.eval (n : ℝ) = 0) :
    p = 0 := by
  by_contra hp
  let s : Finset ℝ := (range (p.natDegree + 1)).image (fun n : ℕ => (n : ℝ))
  have hsub : s ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr (h n))
  have hcard1 : s.card = p.natDegree + 1 := by
    rw [card_image_of_injective _ Nat.cast_injective, card_range]
  have hcard2 : p.roots.toFinset.card ≤ p.natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' p)
  have hle := card_le_card hsub
  omega

theorem poly_shift_nat (q : ℝ[X]) (ρ : ℝ) (hρ : ρ ≠ 0) (N : ℕ) :
    let q' := C (ρ ^ N) * q.comp (X + C (N : ℝ))
    q'.natDegree ≤ q.natDegree ∧
      (∀ n : ℕ, ρ ^ n * q'.eval (n : ℝ) = ρ ^ (n + N) * q.eval ((n + N : ℕ) : ℝ)) ∧
      (q' = 0 ↔ q = 0) := by
  intro q'
  have hdeg : q'.natDegree ≤ q.natDegree := by
    refine (natDegree_C_mul_le _ _).trans ?_
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  refine ⟨hdeg, fun n => ?_, ?_⟩
  · simp only [q', eval_mul, eval_C, eval_comp, eval_add, eval_X, Nat.cast_add]
    rw [pow_add]
    ring
  · constructor
    · intro hq'
      have h1 : q.comp (X + C (N : ℝ)) = 0 :=
        (mul_eq_zero.mp hq').resolve_left (C_ne_zero.mpr (pow_ne_zero N hρ))
      have h2 := congrArg (fun f : ℝ[X] => f.comp (X - C (N : ℝ))) h1
      simpa only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X,
        zero_comp] using h2
    · intro hq
      simp [q', hq]

end ExpPolyAsymptotics

section SpectralAlgebra

private theorem matrix_sub_smul_pow_mulVec {d_W : ℕ}
    (M : Matrix (Fin d_W) (Fin d_W) ℂ) (μ : ℂ) (D : ℕ) (v : Fin d_W → ℂ) :
    ((M - μ • (1 : Matrix (Fin d_W) (Fin d_W) ℂ)) ^ D) *ᵥ v =
      ((M.mulVecLin - μ • (1 : Module.End ℂ (Fin d_W → ℂ))) ^ D) v := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [pow_succ', pow_succ', ← Matrix.mulVec_mulVec, ih, Module.End.mul_apply]
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec]

/-- Every vector fixed by `Pi_map lam` lies in a generalized eigenspace `(M_W - lam • 1)^D`. -/
theorem mem_maxGen_of_Pi_mulVec {d_W : ℕ}
    (M_W : Matrix (Fin d_W) (Fin d_W) ℚ)
    (Spec : Finset ℂ) (Pi_map : ℂ → Matrix (Fin d_W) (Fin d_W) ℂ)
    (hPi_ann : ∀ lam ∈ Spec, ∀ (μ : ℂ) (D : ℕ) (w : Fin d_W → ℂ),
      ((M_W.map (algebraMap ℚ ℂ) - μ • 1) ^ D) *ᵥ w = 0 →
      Pi_map lam *ᵥ w = if μ = lam then w else 0)
    {lam : ℂ} (hlam : lam ∈ Spec) {x : Fin d_W → ℂ} (hx : Pi_map lam *ᵥ x = x) :
    ∃ D : ℕ, ((M_W.map (algebraMap ℚ ℂ) - lam • 1) ^ D) *ᵥ x = 0 := by
  classical
  let M_C : Matrix (Fin d_W) (Fin d_W) ℂ := M_W.map (algebraMap ℚ ℂ)
  let T : Module.End ℂ (Fin d_W → ℂ) := M_C.mulVecLin
  let equiv := T.independent_maxGenEigenspace.linearEquiv T.iSup_maxGenEigenspace_eq_top
  let f : Π₀ μ : ℂ, T.maxGenEigenspace μ := equiv.symm x
  have hsum : ∑ μ ∈ f.support, (f μ : Fin d_W → ℂ) = x := by
    have h1 := equiv.apply_symm_apply x
    change (T.independent_maxGenEigenspace.linearEquiv T.iSup_maxGenEigenspace_eq_top) f = x at h1
    rw [iSupIndep.linearEquiv_apply, DFinsupp.sumAddHom_apply] at h1
    simpa [DFinsupp.sum] using h1
  have hPi_f : ∀ μ ∈ f.support, Pi_map lam *ᵥ (f μ : Fin d_W → ℂ) =
      if μ = lam then (f μ : Fin d_W → ℂ) else 0 := by
    intro μ _
    have hmem : (f μ : Fin d_W → ℂ) ∈ T.maxGenEigenspace μ := (f μ).2
    rw [Module.End.mem_maxGenEigenspace] at hmem
    obtain ⟨D, hD⟩ := hmem
    apply hPi_ann lam hlam μ D (f μ : Fin d_W → ℂ)
    rw [matrix_sub_smul_pow_mulVec]
    exact hD
  have hx_eq : x = if lam ∈ f.support then (f lam : Fin d_W → ℂ) else 0 := by
    calc
      x = Pi_map lam *ᵥ x := hx.symm
      _ = Pi_map lam *ᵥ (∑ μ ∈ f.support, (f μ : Fin d_W → ℂ)) := by rw [← hsum]
      _ = ∑ μ ∈ f.support, Pi_map lam *ᵥ (f μ : Fin d_W → ℂ) := by
        simp only [Matrix.mulVec_sum]
      _ = ∑ μ ∈ f.support, (if μ = lam then (f μ : Fin d_W → ℂ) else 0) :=
        sum_congr rfl hPi_f
      _ = if lam ∈ f.support then (f lam : Fin d_W → ℂ) else 0 := by
        split_ifs with h
        · rw [sum_eq_single lam]
          · simp
          · intro μ _ hμ; simp [hμ]
          · intro hno; exact (hno h).elim
        · refine sum_eq_zero fun μ hμ => ?_
          have hne : μ ≠ lam := fun he => h (he ▸ hμ)
          simp [hne]
  split_ifs at hx_eq with hmem
  · have hm : (f lam : Fin d_W → ℂ) ∈ T.maxGenEigenspace lam := (f lam).2
    rw [Module.End.mem_maxGenEigenspace] at hm
    obtain ⟨D, hD⟩ := hm
    refine ⟨D, ?_⟩
    rw [hx_eq, matrix_sub_smul_pow_mulVec]
    exact hD
  · exact ⟨0, by simp [hx_eq]⟩

/-- Action of a complex polynomial shift operator `p(S)` on `ℕ → ℂ`. -/
def cShiftPoly (p : ℂ[X]) (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  p.sum fun k c => c * f (n + k)

theorem cShiftPoly_zero (f : ℕ → ℂ) : cShiftPoly 0 f = 0 := by
  funext n; simp [cShiftPoly]

theorem cShiftPoly_monomial (k : ℕ) (c : ℂ) (f : ℕ → ℂ) (n : ℕ) :
    cShiftPoly (monomial k c) f n = c * f (n + k) := by
  rw [cShiftPoly, Polynomial.sum_monomial_index]
  simp

theorem cShiftPoly_one (f : ℕ → ℂ) : cShiftPoly 1 f = f := by
  funext n
  rw [← monomial_zero_one, cShiftPoly_monomial, one_mul, add_zero]

theorem cShiftPoly_add (p q : ℂ[X]) (f : ℕ → ℂ) :
    cShiftPoly (p + q) f = cShiftPoly p f + cShiftPoly q f := by
  funext n
  unfold cShiftPoly
  dsimp only [Pi.add_apply]
  rw [Polynomial.sum_add_index]
  · simp
  · simp [add_mul]

theorem cShiftPoly_fun_add (p : ℂ[X]) (f g : ℕ → ℂ) :
    cShiftPoly p (f + g) = cShiftPoly p f + cShiftPoly p g := by
  funext n
  unfold cShiftPoly Polynomial.sum
  simp only [Pi.add_apply, mul_add, sum_add_distrib]

theorem cShiftPoly_fun_sub (p : ℂ[X]) (f g : ℕ → ℂ) :
    cShiftPoly p (f - g) = cShiftPoly p f - cShiftPoly p g := by
  funext n
  unfold cShiftPoly Polynomial.sum
  simp only [Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem cShiftPoly_fun_sum {ι : Type} (s : Finset ι) (p : ℂ[X]) (f : ι → ℕ → ℂ) :
    cShiftPoly p (fun n => ∑ i ∈ s, f i n) = fun n => ∑ i ∈ s, cShiftPoly p (f i) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    funext n
    simp [cShiftPoly, Polynomial.sum]
  | @insert i s hi ih =>
    have hfun : (fun n => ∑ j ∈ insert i s, f j n) = f i + fun n => ∑ j ∈ s, f j n := by
      funext n; simp [sum_insert hi]
    rw [hfun, cShiftPoly_fun_add, ih]
    funext n; simp [sum_insert hi]

theorem cShiftPoly_mul (p q : ℂ[X]) (f : ℕ → ℂ) :
    cShiftPoly (p * q) f = cShiftPoly p (cShiftPoly q f) := by
  induction p using Polynomial.induction_on' with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [add_mul, cShiftPoly_add, ih₁, ih₂, cShiftPoly_add]
  | monomial k a =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ih₁ ih₂ =>
      funext n
      rw [mul_add, cShiftPoly_add, Pi.add_apply, ih₁, ih₂, cShiftPoly_monomial,
        cShiftPoly_monomial, cShiftPoly_monomial, cShiftPoly_add, Pi.add_apply, mul_add]
    | monomial l b =>
      funext n
      rw [monomial_mul_monomial, cShiftPoly_monomial, cShiftPoly_monomial,
        cShiftPoly_monomial, mul_assoc, add_assoc]

theorem cShiftPoly_X_sub_C_pow_geom (μ : ℂ) :
    cShiftPoly (X - C μ) (fun n => μ ^ n) = 0 := by
  funext n
  have heq : X - C μ = monomial 1 (1 : ℂ) + monomial 0 (-μ) := by
    simp [monomial_one_one_eq_X, sub_eq_add_neg]
  rw [heq, cShiftPoly_add]
  simp only [Pi.add_apply, cShiftPoly_monomial, one_mul, add_zero, pow_succ', Pi.zero_apply]
  ring

theorem cShiftPoly_matrix_pow {d_W : ℕ} (M : Matrix (Fin d_W) (Fin d_W) ℂ)
    (e w : Fin d_W → ℂ) (p : ℂ[X]) (n : ℕ) :
    cShiftPoly p (fun t => e ⬝ᵥ ((M ^ t) *ᵥ w)) n =
      e ⬝ᵥ ((M ^ n) *ᵥ (aeval M p *ᵥ w)) := by
  induction p using Polynomial.induction_on' generalizing n with
  | add p₁ p₂ ih₁ ih₂ =>
    rw [cShiftPoly_add, Pi.add_apply, ih₁, ih₂, map_add, Matrix.add_mulVec,
      Matrix.mulVec_add, dotProduct_add]
  | monomial k a =>
    rw [cShiftPoly_monomial, aeval_monomial, ← Algebra.smul_def, Matrix.smul_mulVec,
      Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, add_comm n k, pow_add,
      Matrix.mulVec_mulVec, ← pow_add, add_comm k n, pow_add, ← Matrix.mulVec_mulVec]

theorem e_vec_dot_Pi_eq {d_W : ℕ}
    (M_W : Matrix (Fin d_W) (Fin d_W) ℚ) (α₀ : Fin d_W → ℚ)
    (Spec : Finset ℂ) (Pi_map : ℂ → Matrix (Fin d_W) (Fin d_W) ℂ)
    (e_vec : ℂ → (Fin d_W → ℂ))
    (hPi_idem : ∀ lam ∈ Spec, Pi_map lam * Pi_map lam = Pi_map lam)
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
    {lam : ℂ} (hlam : lam ∈ Spec) (x : Fin d_W → ℂ) :
    e_vec lam ⬝ᵥ x = e_vec lam ⬝ᵥ (Pi_map lam *ᵥ x) := by
  classical
  let M_C : Matrix (Fin d_W) (Fin d_W) ℂ := M_W.map (algebraMap ℚ ℂ)
  let α_C : Fin d_W → ℚ := α₀
  let α_vec : Fin d_W → ℂ := fun i => (α_C i : ℂ)
  have hnil : ∀ μ ∈ Spec, ∃ D : ℕ, ((M_C - μ • 1) ^ D) *ᵥ (Pi_map μ *ᵥ α_vec) = 0 := by
    intro μ hμ
    refine mem_maxGen_of_Pi_mulVec M_W Spec Pi_map hPi_ann hμ ?_
    rw [Matrix.mulVec_mulVec, hPi_idem μ hμ]
  let D_of : ℂ → ℕ := fun μ => if hμ : μ ∈ Spec then Classical.choose (hnil μ hμ) else 0
  have hD_of : ∀ μ ∈ Spec, ((M_C - μ • 1) ^ D_of μ) *ᵥ (Pi_map μ *ᵥ α_vec) = 0 := by
    intro μ hμ
    simp only [D_of, dif_pos hμ]
    exact Classical.choose_spec (hnil μ hμ)
  have hf_zero : ∀ ν ∈ Spec, ∀ μ ∈ Spec.erase ν,
      ∀ n : ℕ, e_vec ν ⬝ᵥ ((M_C ^ n) *ᵥ (Pi_map μ *ᵥ α_vec)) = 0 := by
    intro ν hν μ hμ
    have hμ_spec : μ ∈ Spec := mem_of_mem_erase hμ
    have hμ_ne : μ ≠ ν := (mem_erase.mp hμ).1
    let rest := (Spec.erase ν).erase μ
    let Q : ℂ[X] := (X - C ν) ^ (D_of ν + 1) *
      ∏ κ ∈ rest, (X - C κ) ^ D_of κ
    let f : ℂ → ℕ → ℂ := fun κ n => e_vec ν ⬝ᵥ ((M_C ^ n) *ᵥ (Pi_map κ *ᵥ α_vec))
    have hsum_f : (fun n => ∑ κ ∈ Spec, f κ n) = fun n => ν ^ n := by
      funext n
      calc
        ∑ κ ∈ Spec, f κ n = e_vec ν ⬝ᵥ ((M_C ^ n) *ᵥ (∑ κ ∈ Spec, Pi_map κ *ᵥ α_vec)) := by
          simp only [f, Matrix.mulVec_sum, dotProduct_sum]
        _ = e_vec ν ⬝ᵥ ((M_C ^ n) *ᵥ α_vec) := by
          simp only [← Matrix.sum_mulVec, hPi_sum, Matrix.one_mulVec]
        _ = ν ^ n := he_eval ν hν n
    have hann_κ : ∀ κ ∈ Spec, cShiftPoly ((X - C κ) ^ D_of κ) (f κ) = 0 := by
      intro κ hκ
      funext n
      rw [cShiftPoly_matrix_pow, map_pow, map_sub, aeval_X, aeval_C,
        Algebra.algebraMap_eq_smul_one, hD_of κ hκ, Matrix.mulVec_zero, dotProduct_zero]
      rfl
    have hQ_geom : cShiftPoly Q (fun n => ν ^ n) = 0 := by
      have hdiv : X - C ν ∣ Q := dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.succ_ne_zero _)) _
      obtain ⟨R, hR⟩ := hdiv
      rw [hR, mul_comm _ R, cShiftPoly_mul, cShiftPoly_X_sub_C_pow_geom]
      funext n; simp [cShiftPoly, Polynomial.sum]
    have hQ_ν : cShiftPoly Q (f ν) = 0 := by
      have hdiv : (X - C ν) ^ D_of ν ∣ Q :=
        dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ _)) _
      obtain ⟨R, hR⟩ := hdiv
      rw [hR, mul_comm _ R, cShiftPoly_mul, hann_κ ν hν]
      funext n; simp [cShiftPoly, Polynomial.sum]
    have hQ_other : ∀ κ ∈ rest, cShiftPoly Q (f κ) = 0 := by
      intro κ hκ
      have hκ_mem : κ ∈ Spec := mem_of_mem_erase (mem_of_mem_erase hκ)
      have hdiv : (X - C κ) ^ D_of κ ∣ Q :=
        dvd_mul_of_dvd_right (dvd_prod_of_mem _ hκ) _
      obtain ⟨R, hR⟩ := hdiv
      rw [hR, mul_comm _ R, cShiftPoly_mul, hann_κ κ hκ_mem]
      funext n; simp [cShiftPoly, Polynomial.sum]
    have hQ_fμ : cShiftPoly Q (f μ) = 0 := by
      have hsplit : f μ = (fun n => ν ^ n) -
          ((fun n => f ν n) + fun n => ∑ κ ∈ rest, f κ n) := by
        funext n
        have h1 : ∑ κ ∈ Spec, f κ n = f ν n + ∑ κ ∈ Spec.erase ν, f κ n :=
          (add_sum_erase Spec (fun κ => f κ n) hν).symm
        have h2 : ∑ κ ∈ Spec.erase ν, f κ n = f μ n + ∑ κ ∈ rest, f κ n :=
          (add_sum_erase (Spec.erase ν) (fun κ => f κ n) hμ).symm
        have h3 := congrFun hsum_f n
        simp only [Pi.sub_apply, Pi.add_apply]
        rw [← h3, h1, h2]
        ring
      rw [hsplit, cShiftPoly_fun_sub, cShiftPoly_fun_add, hQ_geom, hQ_ν, cShiftPoly_fun_sum]
      have hsum0 : (fun n => ∑ κ ∈ rest, cShiftPoly Q (f κ) n) = 0 := by
        funext n
        exact sum_eq_zero fun κ hκ => congrFun (hQ_other κ hκ) n
      rw [hsum0, zero_add, sub_zero]
    have hQ_eval : Q.eval μ ≠ 0 := by
      simp only [Q, eval_mul, eval_pow, eval_sub, eval_X, eval_C, Polynomial.eval_prod,
        mul_ne_zero_iff, pow_ne_zero_iff (Nat.succ_ne_zero _), sub_ne_zero]
      refine ⟨hμ_ne, prod_ne_zero_iff.mpr fun κ hκ => ?_⟩
      have hκ_ne : κ ≠ μ := (mem_erase.mp hκ).1
      rcases eq_or_ne (D_of κ) 0 with h0 | hne
      · simp [h0]
      · exact pow_ne_zero _ (sub_ne_zero.mpr hκ_ne.symm)
    have hcop_lin : IsCoprime (X - C μ) Q := by
      have hdvd : X - C μ ∣ C (Q.eval μ) - Q := by
        rw [dvd_iff_isRoot, IsRoot, eval_sub, eval_C, sub_self]
      obtain ⟨S, hS⟩ := hdvd
      refine ⟨C (Q.eval μ)⁻¹ * S, C (Q.eval μ)⁻¹, ?_⟩
      calc
        C (Q.eval μ)⁻¹ * S * (X - C μ) + C (Q.eval μ)⁻¹ * Q
          = C (Q.eval μ)⁻¹ * ((X - C μ) * S + Q) := by ring
        _ = C (Q.eval μ)⁻¹ * C (Q.eval μ) := by rw [← hS, sub_add_cancel]
        _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hQ_eval, C_1]
    obtain ⟨A, B, hAB⟩ := hcop_lin.pow_left (m := D_of μ)
    have hfμ_zero : f μ = 0 := by
      calc
        f μ = cShiftPoly 1 (f μ) := (cShiftPoly_one (f μ)).symm
        _ = cShiftPoly (A * (X - C μ) ^ D_of μ + B * Q) (f μ) := by rw [hAB]
        _ = cShiftPoly A (cShiftPoly ((X - C μ) ^ D_of μ) (f μ)) +
              cShiftPoly B (cShiftPoly Q (f μ)) := by
          rw [cShiftPoly_add, cShiftPoly_mul, cShiftPoly_mul]
        _ = 0 := by
          rw [hann_κ μ hμ_spec, hQ_fμ]
          funext n; simp [cShiftPoly, Polynomial.sum]
    intro n
    exact congrFun hfμ_zero n
  have hgen_nz : ∀ μ ∈ Spec, e_vec μ ⬝ᵥ (Pi_map μ *ᵥ α_vec) ≠ 0 := by
    intro μ hμ
    have hsum0 : ∑ κ ∈ Spec, e_vec μ ⬝ᵥ ((M_C ^ 0) *ᵥ (Pi_map κ *ᵥ α_vec)) = 1 := by
      calc
        ∑ κ ∈ Spec, e_vec μ ⬝ᵥ ((M_C ^ 0) *ᵥ (Pi_map κ *ᵥ α_vec))
          = e_vec μ ⬝ᵥ ((M_C ^ 0) *ᵥ (∑ κ ∈ Spec, Pi_map κ *ᵥ α_vec)) := by
            simp only [Matrix.mulVec_sum, dotProduct_sum]
        _ = e_vec μ ⬝ᵥ ((M_C ^ 0) *ᵥ α_vec) := by
            simp only [← Matrix.sum_mulVec, hPi_sum, Matrix.one_mulVec]
        _ = μ ^ 0 := he_eval μ hμ 0
        _ = 1 := pow_zero μ
    rw [← add_sum_erase _ _ hμ] at hsum0
    have hrest : ∑ κ ∈ Spec.erase μ, e_vec μ ⬝ᵥ ((M_C ^ 0) *ᵥ (Pi_map κ *ᵥ α_vec)) = 0 :=
      sum_eq_zero fun κ hκ => hf_zero μ hμ κ hκ 0
    rw [hrest, add_zero, pow_zero, Matrix.one_mulVec] at hsum0
    rw [hsum0]
    exact one_ne_zero
  have hkill : ∀ μ ∈ Spec.erase lam, e_vec lam ⬝ᵥ (Pi_map μ *ᵥ x) = 0 := by
    intro μ hμ
    have hμ_spec : μ ∈ Spec := mem_of_mem_erase hμ
    let bμ := Pi_map μ *ᵥ α_vec
    have hbμ_fix : Pi_map μ *ᵥ bμ = bμ := by
      rw [Matrix.mulVec_mulVec, hPi_idem μ hμ_spec]
    have hspan := he_span μ hμ_spec bμ hbμ_fix (hgen_nz μ hμ_spec)
    let L_dot : (Fin d_W → ℂ) →ₗ[ℂ] ℂ :=
      { toFun := fun v => e_vec lam ⬝ᵥ v
        map_add' := fun u v => dotProduct_add _ _ _
        map_smul' := fun c v => dotProduct_smul _ _ _ }
    have hmem : Pi_map μ *ᵥ x ∈ LinearMap.range (Pi_map μ).mulVecLin := ⟨x, rfl⟩
    rw [← hspan, Submodule.mem_span_range_iff_exists_fun] at hmem
    obtain ⟨c, hc⟩ := hmem
    change L_dot (Pi_map μ *ᵥ x) = 0
    rw [← hc, map_sum]
    refine sum_eq_zero fun r _ => ?_
    rw [map_smul, smul_eq_mul]
    have hr0 : L_dot (((M_C - μ • 1) ^ r.val) *ᵥ bμ) = 0 := by
      change e_vec lam ⬝ᵥ (((M_C - μ • 1) ^ r.val) *ᵥ bμ) = 0
      have hpow : e_vec lam ⬝ᵥ (((M_C - μ • 1) ^ r.val) *ᵥ bμ) =
          cShiftPoly ((X - C μ) ^ r.val)
            (fun n => e_vec lam ⬝ᵥ ((M_C ^ n) *ᵥ bμ)) 0 := by
        rw [cShiftPoly_matrix_pow, pow_zero, Matrix.one_mulVec, map_pow, map_sub,
          aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
      rw [hpow]
      have hseq0 : (fun n => e_vec lam ⬝ᵥ ((M_C ^ n) *ᵥ bμ)) = 0 := by
        funext n
        exact hf_zero lam hlam μ hμ n
      rw [hseq0]
      simp [cShiftPoly, Polynomial.sum]
    rw [hr0, mul_zero]
  calc
    e_vec lam ⬝ᵥ x = e_vec lam ⬝ᵥ ((∑ μ ∈ Spec, Pi_map μ) *ᵥ x) := by
      rw [hPi_sum, Matrix.one_mulVec]
    _ = ∑ μ ∈ Spec, e_vec lam ⬝ᵥ (Pi_map μ *ᵥ x) := by
      simp only [Matrix.sum_mulVec, dotProduct_sum]
    _ = e_vec lam ⬝ᵥ (Pi_map lam *ᵥ x) +
          ∑ μ ∈ Spec.erase lam, e_vec lam ⬝ᵥ (Pi_map μ *ᵥ x) :=
      (add_sum_erase Spec _ hlam).symm
    _ = e_vec lam ⬝ᵥ (Pi_map lam *ᵥ x) := by
      rw [sum_congr rfl fun μ hμ => hkill μ hμ, sum_const_zero, add_zero]

end SpectralAlgebra

section PhaseRegularizationConstruction

/-- All unit-circle phases appearing in the phase-augmented system: `1` and `phaseOf λ` for `λ ∈ Spec`. -/
abbrev PhaseAll (Spec : Finset ℂ) : Finset ℂ :=
  insert (1 : ℂ) (Spec.image phaseOf)

/-- Non-unit phases in `PhaseAll Spec`. -/
abbrev PhaseOther (Spec : Finset ℂ) : Finset ℂ :=
  (PhaseAll Spec).erase 1

/-- Column index type of the phase-augmented real constraint system. -/
abbrev PhaseCol (Spec : Finset ℂ) (k : ℕ) :=
  Fin k ⊕ (PhaseOther Spec × Fin 4 × Fin k) ⊕ Spec

/-- Row index type of the phase-augmented real constraint system. -/
abbrev PhaseRow (Spec : Finset ℂ) (m h k : ℕ) :=
  (PhaseOther Spec × Fin k) ⊕
  (PhaseOther Spec × Fin k) ⊕
  (PhaseAll Spec × Bool × Fin m) ⊕
  (PhaseAll Spec × Bool × Fin h) ⊕
  (Spec × Bool)

/-- Linearly extract the complex sequence `v^ω` from a real state vector `x : PhaseCol Spec k → ℝ`. -/
def extractV (Spec : Finset ℂ) {k : ℕ} (ω : ℂ) (x : PhaseCol Spec k → ℝ) (ν : Fin k) : ℂ :=
  if ω = 1 then (x (.inl ν) : ℂ)
  else if hω : ω ∈ PhaseOther Spec then
    ⟨(x (.inr (.inl (⟨ω, hω⟩, 0, ν))) - x (.inr (.inl (⟨ω, hω⟩, 1, ν)))) / 2,
     (x (.inr (.inl (⟨ω, hω⟩, 2, ν))) - x (.inr (.inl (⟨ω, hω⟩, 3, ν)))) / 2⟩
  else 0

theorem extractV_add (Spec : Finset ℂ) {k : ℕ} (ω : ℂ) (x y : PhaseCol Spec k → ℝ) :
    extractV Spec ω (x + y) = extractV Spec ω x + extractV Spec ω y := by
  funext ν
  unfold extractV
  split_ifs with h1 h2
  · simp
  · apply Complex.ext <;> simp <;> ring
  · simp

theorem extractV_smul (Spec : Finset ℂ) {k : ℕ} (ω : ℂ) (a : ℝ) (x : PhaseCol Spec k → ℝ) :
    extractV Spec ω (a • x) = fun ν => (a : ℂ) * extractV Spec ω x ν := by
  funext ν
  unfold extractV
  split_ifs with h1 h2
  · simp
  · apply Complex.ext <;> simp <;> ring
  · simp

/-- `ℝ`-linear map extracting `v^ω` from a real state vector. -/
def extractVLin (Spec : Finset ℂ) {k : ℕ} (ω : ℂ) :
    (PhaseCol Spec k → ℝ) →ₗ[ℝ] (Fin k → ℂ) where
  toFun := extractV Spec ω
  map_add' := extractV_add Spec ω
  map_smul' a x := by
    change extractV Spec ω (a • x) = a • extractV Spec ω x
    rw [extractV_smul]
    rfl

/-- Real/imaginary coordinate selector (`true ↦ re`, `false ↦ im`). -/
def cPartLin (b : Bool) : ℂ →ₗ[ℝ] ℝ where
  toFun z := if b then z.re else z.im
  map_add' z₁ z₂ := by cases b <;> simp
  map_smul' a z := by cases b <;> simp

/-- `ℝ`-linear map evaluating `M(ω S)` on a window `Fin (L + 1) → PhaseCol Spec k → ℝ`. -/
def winPhaseMatLin (Spec : Finset ℂ) (L : ℕ) (ω : ℂ) {d₁ k : ℕ}
    (M : Matrix (Fin d₁) (Fin k) ℚ[X]) :
    (Fin (L + 1) → PhaseCol Spec k → ℝ) →ₗ[ℝ] (Fin d₁ → ℂ) where
  toFun w i := ∑ ν : Fin k, ∑ t : Fin (L + 1),
    ((M i ν).coeff t.val : ℂ) * ω ^ t.val * extractV Spec ω (w t) ν
  map_add' w₁ w₂ := by
    ext i
    simp only [Pi.add_apply, extractV_add, mul_add, sum_add_distrib]
  map_smul' a w := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply]
    change (∑ ν : Fin k, ∑ t : Fin (L + 1),
      ((M i ν).coeff t.val : ℂ) * ω ^ t.val * extractV Spec ω (a • w t) ν) =
      a • (∑ ν : Fin k, ∑ t : Fin (L + 1),
        ((M i ν).coeff t.val : ℂ) * ω ^ t.val * extractV Spec ω (w t) ν)
    rw [Complex.real_smul, mul_sum]
    refine sum_congr rfl fun ν _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [extractV_smul]
    ring

theorem winPhaseMatLin_slide (Spec : Finset ℂ) (L : ℕ) (ω : ℂ) {d₁ k : ℕ}
    (M : Matrix (Fin d₁) (Fin k) ℚ[X]) (x : ℕ → PhaseCol Spec k → ℝ) (n : ℕ) :
    winPhaseMatLin Spec L ω M (fun t => x (n + t.val)) =
      evalPolyMatPhase L ω M (fun s => extractV Spec ω (x s)) n := rfl

/-- Linear constraint functional for each row of the phase-augmented system. -/
def phaseRowLin (Spec : Finset ℂ) {m h k d_W : ℕ} (L_deg : ℕ)
    (P_mat : Matrix (Fin m) (Fin k) ℚ[X])
    (E_stack : Matrix (Fin h) (Fin k) ℚ[X])
    (I_W : Matrix (Fin h) (Fin d_W) ℚ)
    (P_W : Matrix (Fin d_W) (Fin h) ℚ)
    (e_vec : ℂ → (Fin d_W → ℂ))
    (r : PhaseRow Spec m h k) :
    (Fin (L_deg + 1) → PhaseCol Spec k → ℝ) →ₗ[ℝ] ℝ :=
  let Q_W : Matrix (Fin h) (Fin k) ℚ[X] := (1 - I_W * P_W).map Polynomial.C * E_stack
  let P_W_C : Matrix (Fin d_W) (Fin h) ℂ := P_W.map (algebraMap ℚ ℂ)
  match r with
  | .inl (ω, ν) =>
    { toFun := fun w => w 0 (.inr (.inl (ω, 0, ν))) + w 0 (.inr (.inl (ω, 1, ν))) - 2 * w 0 (.inl ν)
      map_add' := fun w₁ w₂ => by simp; ring
      map_smul' := fun a w => by simp; ring }
  | .inr (.inl (ω, ν)) =>
    { toFun := fun w => w 0 (.inr (.inl (ω, 2, ν))) + w 0 (.inr (.inl (ω, 3, ν))) - 2 * w 0 (.inl ν)
      map_add' := fun w₁ w₂ => by simp; ring
      map_smul' := fun a w => by simp; ring }
  | .inr (.inr (.inl (ω, b, i))) =>
    (cPartLin b).comp ((LinearMap.proj i).comp (winPhaseMatLin Spec L_deg ω.val P_mat))
  | .inr (.inr (.inr (.inl (ω, b, i)))) =>
    (cPartLin b).comp ((LinearMap.proj i).comp (winPhaseMatLin Spec L_deg ω.val Q_W))
  | .inr (.inr (.inr (.inr (lam, b)))) =>
    let evalMarker : (Fin (L_deg + 1) → PhaseCol Spec k → ℝ) →ₗ[ℝ] ℂ :=
      { toFun := fun w =>
          e_vec lam.val ⬝ᵥ (P_W_C *ᵥ winPhaseMatLin Spec L_deg (phaseOf lam.val) E_stack w) -
            (w 0 (.inr (.inr lam)) : ℂ)
        map_add' := fun w₁ w₂ => by
          simp only [map_add, Matrix.mulVec_add, dotProduct_add, Pi.add_apply, Complex.ofReal_add]
          ring
        map_smul' := fun a w => by
          simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          have h1 : P_W_C *ᵥ (a • winPhaseMatLin Spec L_deg (phaseOf lam.val) E_stack w) =
              (a : ℂ) • (P_W_C *ᵥ winPhaseMatLin Spec L_deg (phaseOf lam.val) E_stack w) := by
            ext i
            simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
            rw [mul_sum]
            refine sum_congr rfl fun j _ => by ring
          rw [h1, dotProduct_smul, smul_eq_mul, Complex.real_smul, Complex.ofReal_mul]
          ring }
    (cPartLin b).comp evalMarker

/-- The `Windows.Matrix` encoding `phaseRowLin` on `Fin (Fintype.card (PhaseCol Spec k))`. -/
def phaseMatrix (Spec : Finset ℂ) {m h k d_W : ℕ} (L_deg : ℕ)
    (P_mat : Matrix (Fin m) (Fin k) ℚ[X])
    (E_stack : Matrix (Fin h) (Fin k) ℚ[X])
    (I_W : Matrix (Fin h) (Fin d_W) ℚ)
    (P_W : Matrix (Fin d_W) (Fin h) ℚ)
    (e_vec : ℂ → (Fin d_W → ℂ))
    (eJ : PhaseCol Spec k ≃ Fin (Fintype.card (PhaseCol Spec k))) :
    Windows.Matrix (PhaseRow Spec m h k) L_deg (Fintype.card (PhaseCol Spec k)) :=
  fun r t j =>
    if ht : t.val < L_deg + 1 then
      phaseRowLin Spec L_deg P_mat E_stack I_W P_W e_vec r
        (Pi.single ⟨t.val, ht⟩ (Pi.single (eJ.symm j) 1))
    else 0

theorem solves_phaseMatrix_iff (Spec : Finset ℂ) {m h k d_W : ℕ} (L_deg : ℕ)
    (P_mat : Matrix (Fin m) (Fin k) ℚ[X])
    (E_stack : Matrix (Fin h) (Fin k) ℚ[X])
    (I_W : Matrix (Fin h) (Fin d_W) ℚ)
    (P_W : Matrix (Fin d_W) (Fin h) ℚ)
    (e_vec : ℂ → (Fin d_W → ℂ))
    (eJ : PhaseCol Spec k ≃ Fin (Fintype.card (PhaseCol Spec k)))
    (x : ℕ → PhaseCol Spec k → ℝ) :
    Solves (phaseMatrix Spec L_deg P_mat E_stack I_W P_W e_vec eJ) (fun n j => x n (eJ.symm j)) ↔
      ∀ n r, phaseRowLin Spec L_deg P_mat E_stack I_W P_W e_vec r (fun t => x (n + t.val)) = 0 := by
  have eval_eq (n : ℕ) (r : PhaseRow Spec m h k) :
      (∑ t : Fin (L_deg + 2), ∑ j : Fin (Fintype.card (PhaseCol Spec k)),
        phaseMatrix Spec L_deg P_mat E_stack I_W P_W e_vec eJ r t j * x (n + t.val) (eJ.symm j)) =
      phaseRowLin Spec L_deg P_mat E_stack I_W P_W e_vec r (fun t => x (n + t.val)) := by
    rw [Fin.sum_univ_castSucc]
    have hlast : ∑ j : Fin (Fintype.card (PhaseCol Spec k)),
        phaseMatrix Spec L_deg P_mat E_stack I_W P_W e_vec eJ r (Fin.last (L_deg + 1)) j *
          x (n + (Fin.last (L_deg + 1)).val) (eJ.symm j) = 0 := by
      refine sum_eq_zero fun j _ => ?_
      simp [phaseMatrix]
    rw [hlast, add_zero]
    have hsum1 : (∑ t : Fin (L_deg + 1), ∑ j : Fin (Fintype.card (PhaseCol Spec k)),
        phaseMatrix Spec L_deg P_mat E_stack I_W P_W e_vec eJ r t.castSucc j *
          x (n + t.castSucc.val) (eJ.symm j)) =
        ∑ t : Fin (L_deg + 1), ∑ c : PhaseCol Spec k,
          x (n + t.val) c •
            phaseRowLin Spec L_deg P_mat E_stack I_W P_W e_vec r
              (Pi.single t (Pi.single c 1)) := by
      refine sum_congr rfl fun t _ => ?_
      rw [← Equiv.sum_comp eJ.symm]
      refine sum_congr rfl fun j _ => ?_
      simp only [phaseMatrix, Fin.val_castSucc, dif_pos t.isLt, Fin.eta, smul_eq_mul, mul_comm]
    rw [hsum1]
    simp only [← map_smul, ← map_sum]
    congr 1
    funext t₀ c₀
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [Finset.sum_eq_single t₀]
    · simp only [↓reduceIte]
      rw [Finset.sum_eq_single c₀]
      · simp
      · intro c _ hc; simp [hc]
      · intro hno; exact (hno (mem_univ c₀)).elim
    · intro t _ ht
      refine sum_eq_zero fun c _ => ?_
      simp [ht.symm]
    · intro hno; exact (hno (mem_univ t₀)).elim
  exact ⟨fun h n r => (eval_eq n r).symm.trans (h n r),
    fun h n r => (eval_eq n r).trans (h n r)⟩

theorem extractV_re_im_bound (Spec : Finset ℂ) {k : ℕ} (ω : ℂ) (hω : ω ∈ PhaseAll Spec)
    (x : PhaseCol Spec k → ℝ) (hx_nn : ∀ c, 0 ≤ x c)
    (hre : ∀ (ω' : PhaseOther Spec) (ν : Fin k),
      x (.inr (.inl (ω', 0, ν))) + x (.inr (.inl (ω', 1, ν))) - 2 * x (.inl ν) = 0)
    (him : ∀ (ω' : PhaseOther Spec) (ν : Fin k),
      x (.inr (.inl (ω', 2, ν))) + x (.inr (.inl (ω', 3, ν))) - 2 * x (.inl ν) = 0)
    (ν : Fin k) :
    |(extractV Spec ω x ν).re| ≤ x (.inl ν) ∧ |(extractV Spec ω x ν).im| ≤ x (.inl ν) := by
  by_cases h1 : ω = 1
  · simp [extractV, h1, abs_of_nonneg (hx_nn (.inl ν)), hx_nn (.inl ν)]
  · have hω' : ω ∈ PhaseOther Spec := mem_erase.mpr ⟨h1, hω⟩
    have hre_eq := hre ⟨ω, hω'⟩ ν
    have him_eq := him ⟨ω, hω'⟩ ν
    have h0 := hx_nn (.inr (.inl (⟨ω, hω'⟩, 0, ν)))
    have h1' := hx_nn (.inr (.inl (⟨ω, hω'⟩, 1, ν)))
    have h2 := hx_nn (.inr (.inl (⟨ω, hω'⟩, 2, ν)))
    have h3 := hx_nn (.inr (.inl (⟨ω, hω'⟩, 3, ν)))
    rw [extractV, if_neg h1, dif_pos hω']
    dsimp only
    constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem evalPolyMat_shift {K : Type} [CommRing K] [Algebra ℚ K] {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℚ[X]) (v : ℕ → Covers.Point K d₂) (n : ℕ) :
    evalPolyMat M (fun t => v (t + 1)) n = evalPolyMat M v (n + 1) := by
  ext i
  unfold evalPolyMat evalScalarPoly Polynomial.sum
  refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => ?_
  dsimp only
  rw [show n + r + 1 = n + 1 + r by omega]

theorem evalPolyMat_fun_smul {K : Type} [CommRing K] [Algebra ℚ K] {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁) (Fin d₂) ℚ[X]) (c : K) (v : ℕ → Covers.Point K d₂) (n : ℕ) :
    evalPolyMat M (fun t ν => c * v t ν) n = c • evalPolyMat M v n := by
  ext i
  simp only [evalPolyMat, evalScalarPoly_fun_smul, Pi.smul_apply, smul_eq_mul, mul_sum]

theorem matrix_sub_smul_pow_mul_right {h d_W : ℕ}
    (C : Matrix (Fin h) (Fin h) ℂ) (I_W : Matrix (Fin h) (Fin d_W) ℂ)
    (M_W : Matrix (Fin d_W) (Fin d_W) ℂ) (hC : C * I_W = I_W * M_W)
    (μ : ℂ) (r : ℕ) :
    ((C - μ • 1) ^ r) * I_W = I_W * ((M_W - μ • 1) ^ r) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : (C - μ • 1) * I_W = I_W * (M_W - μ • 1) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.one_mul,
        Matrix.mul_smul, Matrix.mul_one, hC]
    rw [pow_succ, pow_succ, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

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

theorem boundedSum_of_shift {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n) (N : ℕ)
    (hb : RegularSigns.Polynomial.BoundedSum (fun n => u (n + N))) :
    RegularSigns.Polynomial.BoundedSum u := by
  obtain ⟨B, hB⟩ := hb
  refine ⟨(∑ j ∈ range N, u j) + B, fun n => ?_⟩
  rcases le_or_gt n N with hle | hgt
  · have h1 : ∑ j ∈ range n, u j ≤ ∑ j ∈ range N, u j :=
      sum_le_sum_of_subset_of_nonneg (range_mono hle) fun j _ _ => hu j
    have h0 : 0 ≤ B := by simpa using hB 0
    linarith
  · have hsplit : ∑ j ∈ range n, u j = (∑ j ∈ range N, u j) + ∑ j ∈ range (n - N), u (j + N) := by
      have h1 : range n = range (N + (n - N)) := by rw [Nat.add_sub_cancel' hgt.le]
      rw [h1, sum_range_add]
      congr 1
      refine sum_congr rfl fun j _ => by rw [add_comm]
    rw [hsplit]
    linarith [hB (n - N)]

/-- Appendix A.3 (`phase_regularize_keepW`): phase-preserving real regularization
that guarantees strict positivity, leading pairs, orbit membership at `ω = 1`,
and generator preservation `W_λ ⊆ V_λ` for every `λ ∈ Spec`. -/
theorem phase_regularize_keepW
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
    ∃ (D_star : ℕ) (t : Finset ℝ) (p : ℝ → Fin k → ℝ[X])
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
  -- Initial trajectory `U_init`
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
  -- Pass to a common tail `N_0` where eventually-zero coordinates vanish identically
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
  -- Restore deleted coordinates as 0 and convert `Degree` to real polynomials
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
  -- Active status of original `y` coordinates and markers
  have h_orig_act : ∀ ν : Fin k, P_act (eJ (.inl ν)) := by
    intro ν N
    obtain ⟨n, hn, hpos⟩ := hu_often ν N
    exact ⟨n, hn, by simpa [U_init] using hpos⟩
  have h_marker_act : ∀ lam : Spec, P_act (eJ (.inr (.inr lam))) := by
    intro lam N
    exact ⟨N, le_rfl, by simpa [U_init] using pow_pos (norm_pos_iff.mpr (hSpec_ne lam.val lam.2)) N⟩
  -- Nonnegativity of `U_pos` and strict positivity of active coordinates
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
  -- Define `p`, `r_lead`, `d_lead`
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
  -- Equations satisfied by `y_mode`, `y`, and `U_pos_mode`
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
  -- Package witness up to part 4 and prove part 5 (`W_lam ⊆ V_lam`)
  refine ⟨D_star, t, p, r_lead, d_lead, ht_pos,
    fun ρ hρ ν => hp_pos_col_deg ρ hρ (.inl ν),
    fun ν => ⟨hr_mem ν, (h_lead_prop ν).2.1 ▸ hp_pos_col_deg (r_lead ν) (hr_mem ν) (.inl ν)⟩,
    hy_mode_P, hy_P, hy_pos,
    fun ν => ⟨(h_lead_prop ν).1, (h_lead_prop ν).2.1, (h_lead_prop ν).2.2,
      h_p_top ν, hr_div ν⟩,
    hy_W, hy_mode_W, ?_⟩
  -- Part 5: Generator preservation `W_lam ⊆ V_lam`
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
  -- Construct generator `b₀ ∈ V_sub` from `ω = phaseOf lam` at `σ = ‖lam‖`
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
  -- Cap condition on `q_re` and `q_im`, hence on `q_C`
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
        simpa only [Finset.sum_apply, extractVLin, LinearMap.coe_mk, AddHom.coe_mk] using hlin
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
        simpa only [Finset.sum_apply, extractVLin, LinearMap.coe_mk, AddHom.coe_mk] using hlin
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
    have hy_sum_eq : ∀ n, expPolySum t (fun ρ => p ρ ν) n = U_pos n (.inl ν) := by
      intro n; rfl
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
  -- Mode equations and state projections at phase `ω = phaseOf lam`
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
  -- Total marker equation at `n = 0` for `U_pos`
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
  -- Hence `b₀ := w_mode ‖lam‖` lies in `V_sub` and generates `W_lam`!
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

end PhaseRegularizationConstruction

end
end SLC.Routes.PhaseRegularization
