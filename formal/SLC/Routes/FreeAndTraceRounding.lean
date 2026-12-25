import SLC.Routes.ConjugateCertificate

/-!
# Appendix A.4: Combining Disjoint-Rate Field Traces and Free Modes via `round_family`

This module formalizes Appendix A.4 (`field-certificates.tex`, lines 493–532): combining a
disjoint-rate sum of type-`(b)` rational field-trace sequences `u_ρ` (`ρ ∈ t_rec`) with a
type-`(a)` free real exponential-polynomial sequence `f = ∑ ρ ∈ t_free, y_mode ρ`
(`evalPolyMat R (y_mode ρ) = 0`, hence `evalPolyMat (1 - R) f = f`), and rounding `f` via
either `RegularSigns.round_family` (for rational sign stabilization) or fine grid floor
rounding (for common-grid executions).

1. **Polynomial Matrix Window Composition (`matRowWindow`, `polyRowToWindow`)**:
   Bridges `RationalRecurrence.evalPolyMat (G * F_mat) b n 0` and
   `RegularSigns.window (matRowWindow L (G * F_mat)) b n`.
2. **Linear Independence of Distinct Positive Exponential-Polynomial Modes
   (`distinct_rates_zero_iff`)**:
   Shows that a finite sum `∑ ρ ∈ t, ρ^n * (Q ρ).eval n = 0` over distinct positive rates
   `t` forces `Q ρ = 0` for every `ρ ∈ t`, and deduces rate-dominance (`Controlled` /
   `Margin`) on `u_trace + f` for any rational polynomial row `G`.
3. **Rational Combination and Rounding (`combine_trace_and_free_rat`)**:
   Combines `u_trace` and `f` via `RegularSigns.round_family` to obtain a rational
   solution `u_rat` annihilating `P_mat`, strictly positive in all coordinates on a tail,
   and sign-stable on every test row `G_fam i`.
4. **Common-Grid Combination and Rounding (`combine_trace_and_free_grid`)**:
   When every coordinate's maximal responding rate is at least `1` and each trace mode
   `u_mode ρ` lies on a fixed rational grid, rounds `f` on a sufficiently fine grid to
   obtain a joint-denominator rational solution `u_grid` annihilating `P_mat` and strictly
   positive in all coordinates on a tail.
-/

namespace SLC.Routes.FreeAndTraceRounding

open Finset Matrix Polynomial
open SLC.Covers SLC.RegularSigns SLC.RationalStabilization
open SLC.Routes.RationalRecurrence SLC.Routes.ConjugateCertificate

noncomputable section

/-! ## 1. Polynomial Matrix Window Composition -/

section WindowComposition

/-- Extract the coefficient window `Fin L → Fin k → ℝ` of a `1 × k` rational polynomial
matrix `M` up to shift degree `< L`. -/
def matRowWindow {k : ℕ} (L : ℕ) (M : Matrix (Fin 1) (Fin k) ℚ[X]) :
    Fin L → Fin k → ℝ :=
  fun l ν => ((M 0 ν).coeff l.val : ℝ)

theorem evalPolyMat_row_eq_window {k L : ℕ} (M : Matrix (Fin 1) (Fin k) ℚ[X])
    (hdeg : ∀ ν, (M 0 ν).natDegree < L) (b : ℕ → Covers.Point ℝ k) (n : ℕ) :
    RationalRecurrence.evalPolyMat M b n 0 =
      RegularSigns.window (matRowWindow L M) b n := by
  unfold RationalRecurrence.evalPolyMat RegularSigns.window matRowWindow
  have hterm : ∀ ν : Fin k,
      RationalRecurrence.evalScalarPoly (M 0 ν) (fun t => b t ν) n =
        ∑ l : Fin L, ((M 0 ν).coeff l.val : ℝ) * b (n + l.val) ν := by
    intro ν
    rw [RationalRecurrence.evalScalarPoly_eq_sum_range (M 0 ν) (hdeg ν),
      ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp
  simp_rw [hterm]
  exact Finset.sum_comm

/-- Window composition for a rational row `G` composed with `F_mat`:
identifies `evalPolyMat (G * F_mat) b n 0` with `RegularSigns.window (matRowWindow L (G * F_mat)) b n`
so `RegularSigns.round_family` applies directly to composed rational polynomial rows. -/
theorem polyRowToWindow {k L : ℕ} (G : Matrix (Fin 1) (Fin k) ℚ[X])
    (F_mat : Matrix (Fin k) (Fin k) ℚ[X])
    (hdeg : ∀ ν, ((G * F_mat) 0 ν).natDegree < L)
    (b : ℕ → Covers.Point ℝ k) (n : ℕ) :
    RationalRecurrence.evalPolyMat (G * F_mat) b n 0 =
      RegularSigns.window (matRowWindow L (G * F_mat)) b n :=
  evalPolyMat_row_eq_window (G * F_mat) hdeg b n

theorem polyRowToWindow_lift {k L : ℕ} (G : Matrix (Fin 1) (Fin k) ℚ[X])
    (F_mat : Matrix (Fin k) (Fin k) ℚ[X])
    (hdeg : ∀ ν, ((G * F_mat) 0 ν).natDegree < L)
    (b : ℕ → Covers.Point ℚ k) (n : ℕ) :
    (RationalRecurrence.evalPolyMat (K := ℚ) (G * F_mat) b n 0 : ℝ) =
      RegularSigns.window (matRowWindow L (G * F_mat)) (RegularSigns.lift b) n := by
  rw [← RationalRecurrence.evalPolyMat_lift, polyRowToWindow G F_mat hdeg (RegularSigns.lift b) n]

end WindowComposition

/-! ## 2. Distinct Positive Exponential-Polynomial Modes and Dominance -/

section DistinctRates

private theorem ratCast_real (q : ℚ) : algebraMap ℚ ℝ q = (q : ℝ) :=
  map_ratCast (algebraMap ℚ ℝ) q

/-- A real polynomial vanishing on all natural numbers is the zero polynomial. -/
theorem poly_eq_zero_of_nat_eval_zero (Q : ℝ[X]) (h : ∀ n : ℕ, Q.eval (n : ℝ) = 0) :
    Q = 0 := by
  by_contra hnz
  have hsub : (Finset.range (Q.natDegree + 1)).image (Nat.cast : ℕ → ℝ) ⊆ Q.roots.toFinset := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hx
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hnz).mpr (h n))
  have hcard : Q.natDegree + 1 ≤ Q.roots.toFinset.card := by
    calc
      Q.natDegree + 1 = (Finset.range (Q.natDegree + 1)).card := (Finset.card_range _).symm
      _ = ((Finset.range (Q.natDegree + 1)).image (Nat.cast : ℕ → ℝ)).card :=
        (Finset.card_image_of_injective _ Nat.cast_injective).symm
      _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
  have hle := (Multiset.toFinset_card_le Q.roots).trans (Polynomial.card_roots' Q)
  omega

/-- Linear independence of distinct positive exponential-polynomial modes:
a finite sum `∑ ρ ∈ t, ρ^n * (Q ρ).eval n` over distinct positive rates `t : Finset ℝ`
vanishes for all `n : ℕ` if and only if `Q ρ = 0` for every `ρ ∈ t`. -/
theorem distinct_rates_zero_iff (t : Finset ℝ) (ht : ∀ ρ ∈ t, 0 < ρ) (Q : ℝ → ℝ[X]) :
    (∀ n : ℕ, ∑ ρ ∈ t, ρ ^ n * (Q ρ).eval (n : ℝ) = 0) ↔ ∀ ρ ∈ t, Q ρ = 0 := by
  constructor
  · intro hsum
    by_contra hne
    push Not at hne
    let S_nz : Finset ℝ := t.filter (fun ρ => Q ρ ≠ 0)
    have hSnz : S_nz.Nonempty := by
      obtain ⟨ρ, hρ, hQ⟩ := hne
      exact ⟨ρ, Finset.mem_filter.mpr ⟨hρ, hQ⟩⟩
    let ρ_star : ℝ := S_nz.max' hSnz
    have hρ_star_mem : ρ_star ∈ S_nz := Finset.max'_mem S_nz hSnz
    have hρ_star_t : ρ_star ∈ t := (Finset.mem_filter.mp hρ_star_mem).1
    have hQ_star_nz : Q ρ_star ≠ 0 := (Finset.mem_filter.mp hρ_star_mem).2
    have hρ_star_pos : 0 < ρ_star := ht ρ_star hρ_star_t
    let d_star : ℕ := (Q ρ_star).natDegree
    let a : ℝ → ℕ → ℝ := fun ρ j => (Q ρ).coeff j
    let D : ℝ → ℕ := fun ρ => (Q ρ).natDegree
    have htop : ∀ ρ ∈ t, ∀ j ≤ D ρ, a ρ j ≠ 0 →
        (ρ = ρ_star ∧ j = d_star) ∨ Earlier ρ j ρ_star d_star := by
      intro ρ hρ j hj haj
      have hQρ : Q ρ ≠ 0 := by
        intro hz
        apply haj
        simp [a, hz]
      have hρ_le : ρ ≤ ρ_star := Finset.le_max' S_nz ρ (Finset.mem_filter.mpr ⟨hρ, hQρ⟩)
      rcases lt_or_eq_of_le hρ_le with hlt | rfl
      · exact .inr (.inl hlt)
      · rcases lt_or_eq_of_le hj with hj_lt | rfl
        · exact .inr (.inr ⟨rfl, hj_lt⟩)
        · exact .inl ⟨rfl, rfl⟩
    have hcomb_eq : RegularSigns.combined t id a D ρ_star d_star = (Q ρ_star).leadingCoeff := by
      unfold RegularSigns.combined
      have hinner : ∀ ρ : ℝ,
          (∑ j ∈ Finset.range (D ρ + 1), if id ρ = ρ_star ∧ j = d_star then a ρ j else 0) =
            if ρ = ρ_star then (Q ρ_star).leadingCoeff else 0 := by
        intro ρ
        by_cases hρ : ρ = ρ_star
        · subst hρ
          simp only [id_eq, true_and, ↓reduceIte]
          rw [Finset.sum_ite_eq']
          simp only [D, d_star, Finset.mem_range, Nat.lt_succ_self, ↓reduceIte]
          rfl
        · simp [hρ]
      simp_rw [hinner]
      rw [Finset.sum_ite_eq']
      simp [hρ_star_t]
    have hcomb_nz : RegularSigns.combined t id a D ρ_star d_star ≠ 0 := by
      rw [hcomb_eq]
      exact Polynomial.leadingCoeff_ne_zero.mpr hQ_star_nz
    obtain ⟨N, hN⟩ := RegularSigns.series_leading_sign t id a D hρ_star_pos ht htop hcomb_nz
    have hser_N : RegularSigns.series t id a D N = ∑ ρ ∈ t, ρ ^ N * (Q ρ).eval (N : ℝ) := by
      unfold RegularSigns.series RegularSigns.term
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Polynomial.eval_eq_sum_range]
      rfl
    have hz_N : RegularSigns.series t id a D N = 0 := hser_N.trans (hsum N)
    rcases ne_iff_lt_or_gt.mp hcomb_nz with hc_lt | hc_gt
    · have hlt : RegularSigns.series t id a D N < 0 := (hN N le_rfl).2.mpr hc_lt
      linarith only [hz_N, hlt]
    · have hgt : 0 < RegularSigns.series t id a D N := (hN N le_rfl).1.mpr hc_gt
      linarith only [hz_N, hgt]
  · intro hQ n
    exact Finset.sum_eq_zero fun ρ hρ => by simp [hQ ρ hρ]

/-- Response polynomial of applying a scalar rational shift polynomial `q : ℚ[X]` to the
exponential-polynomial sequence `n ↦ ρ^n * r.eval n`. -/
noncomputable def scalarRespPoly (q : ℚ[X]) (ρ : ℝ) (r : ℝ[X]) : ℝ[X] :=
  q.sum fun l c => Polynomial.C ((c : ℝ) * ρ ^ l) * r.comp (Polynomial.X + Polynomial.C (l : ℝ))

theorem evalScalarPoly_mode_eq (q : ℚ[X]) (ρ : ℝ) (r : ℝ[X]) (n : ℕ) :
    RationalRecurrence.evalScalarPoly q (fun t => ρ ^ t * r.eval (t : ℝ)) n =
      ρ ^ n * (scalarRespPoly q ρ r).eval (n : ℝ) := by
  unfold RationalRecurrence.evalScalarPoly scalarRespPoly Polynomial.sum
  rw [Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X, ratCast_real, pow_add, Nat.cast_add]
  ring

@[simp]
theorem scalarRespPoly_zero (ρ : ℝ) (r : ℝ[X]) : scalarRespPoly (0 : ℚ[X]) ρ r = 0 := by
  simp [scalarRespPoly]

@[simp]
theorem scalarRespPoly_one (ρ : ℝ) (r : ℝ[X]) : scalarRespPoly (1 : ℚ[X]) ρ r = r := by
  unfold scalarRespPoly
  rw [← Polynomial.C_1, Polynomial.sum_C_index]
  · simp
  · simp

/-- Response polynomial of applying a `1 × k` rational polynomial row `G` to a
vector exponential-polynomial mode `n ↦ (ρ^n * (p_ρ ν).eval n)_ν`. -/
noncomputable def respPoly {k : ℕ} (G : Matrix (Fin 1) (Fin k) ℚ[X]) (ρ : ℝ)
    (p_ρ : Fin k → ℝ[X]) : ℝ[X] :=
  ∑ ν : Fin k, scalarRespPoly (G 0 ν) ρ (p_ρ ν)

/-- Standard `ν`-th coordinate selector row `e_νᵀ : Matrix (Fin 1) (Fin k) ℚ[X]`. -/
def coordRow {k : ℕ} (ν : Fin k) : Matrix (Fin 1) (Fin k) ℚ[X] :=
  fun _ j => if j = ν then 1 else 0

@[simp]
theorem evalPolyMat_coordRow {K : Type} [CommRing K] [Algebra ℚ K] {k : ℕ}
    (ν : Fin k) (u : ℕ → Covers.Point K k) (n : ℕ) :
    RationalRecurrence.evalPolyMat (coordRow ν) u n 0 = u n ν := by
  unfold RationalRecurrence.evalPolyMat coordRow
  rw [Finset.sum_eq_single ν]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact (hmem (Finset.mem_univ ν)).elim

@[simp]
theorem respPoly_coordRow {k : ℕ} (ν : Fin k) (ρ : ℝ) (p_ρ : Fin k → ℝ[X]) :
    respPoly (coordRow ν) ρ p_ρ = p_ρ ν := by
  unfold respPoly coordRow
  rw [Finset.sum_eq_single ν]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hmem
    exact (hmem (Finset.mem_univ ν)).elim

theorem evalPolyMat_mode_eq_respPoly {k : ℕ} (G : Matrix (Fin 1) (Fin k) ℚ[X])
    (ρ : ℝ) (p_ρ : Fin k → ℝ[X]) (n : ℕ) :
    RationalRecurrence.evalPolyMat G (fun t ν => ρ ^ t * (p_ρ ν).eval (t : ℝ)) n 0 =
      ρ ^ n * (respPoly G ρ p_ρ).eval (n : ℝ) := by
  unfold RationalRecurrence.evalPolyMat respPoly
  simp_rw [evalScalarPoly_mode_eq, ← Finset.mul_sum, Polynomial.eval_finsetSum]

theorem evalPolyMat_sum_modes_eq {k : ℕ} (G : Matrix (Fin 1) (Fin k) ℚ[X])
    (t : Finset ℝ) (p : ℝ → Fin k → ℝ[X]) (n : ℕ) :
    RationalRecurrence.evalPolyMat G
        (fun m ν => ∑ ρ ∈ t, ρ ^ m * (p ρ ν).eval (m : ℝ)) n 0 =
      ∑ ρ ∈ t, ρ ^ n * (respPoly G ρ (p ρ)).eval (n : ℝ) := by
  unfold RationalRecurrence.evalPolyMat
  have hswap : ∀ ν : Fin k,
      RationalRecurrence.evalScalarPoly (G 0 ν)
          (fun m => ∑ ρ ∈ t, ρ ^ m * (p ρ ν).eval (m : ℝ)) n =
        ∑ ρ ∈ t, RationalRecurrence.evalScalarPoly (G 0 ν)
          (fun m => ρ ^ m * (p ρ ν).eval (m : ℝ)) n :=
    fun ν => RationalRecurrence.evalScalarPoly_fun_sum t (G 0 ν) _ n
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  exact evalPolyMat_mode_eq_respPoly G ρ (p ρ) n

theorem evalPolyMat_mode_zero_iff {k : ℕ} (G : Matrix (Fin 1) (Fin k) ℚ[X])
    {ρ : ℝ} (hρ : 0 < ρ) (p_ρ : Fin k → ℝ[X]) :
    (∀ n : ℕ, RationalRecurrence.evalPolyMat G
        (fun t ν => ρ ^ t * (p_ρ ν).eval (t : ℝ)) n 0 = 0) ↔
      respPoly G ρ p_ρ = 0 := by
  constructor
  · intro h
    refine poly_eq_zero_of_nat_eval_zero (respPoly G ρ p_ρ) fun n => ?_
    have hn := h n
    rw [evalPolyMat_mode_eq_respPoly] at hn
    exact (mul_eq_zero.mp hn).resolve_left (pow_pos hρ n).ne'
  · intro hz n
    rw [evalPolyMat_mode_eq_respPoly, hz, Polynomial.eval_zero, mul_zero]

/-- If `G(S) y = 0` on `y n ν = ∑ ρ ∈ t, ρ^n * (p ρ ν).eval n` with distinct positive
rates `t`, then `G(S) y_mode ρ = 0` (equivalently `respPoly G ρ (p ρ) = 0`) for every
`ρ ∈ t` separately. -/
theorem evalPolyMat_sum_modes_zero_iff {k : ℕ} (G : Matrix (Fin 1) (Fin k) ℚ[X])
    (t : Finset ℝ) (ht : ∀ ρ ∈ t, 0 < ρ) (p : ℝ → Fin k → ℝ[X]) :
    (∀ n : ℕ, RationalRecurrence.evalPolyMat G
        (fun m ν => ∑ ρ ∈ t, ρ ^ m * (p ρ ν).eval (m : ℝ)) n 0 = 0) ↔
      ∀ ρ ∈ t, ∀ n : ℕ, RationalRecurrence.evalPolyMat G
        (fun m ν => ρ ^ m * (p ρ ν).eval (m : ℝ)) n 0 = 0 := by
  simp_rw [evalPolyMat_sum_modes_eq, distinct_rates_zero_iff t ht (fun ρ => respPoly G ρ (p ρ))]
  exact ⟨fun h ρ hρ => (evalPolyMat_mode_zero_iff G (ht ρ hρ) (p ρ)).mpr (h ρ hρ),
    fun h ρ hρ => (evalPolyMat_mode_zero_iff G (ht ρ hρ) (p ρ)).mp (h ρ hρ)⟩

private theorem leading_pow_mul_eval {ρ : ℝ} (hρ : 0 < ρ) (Q : ℝ[X]) :
    RegularSigns.Leading ρ Q.natDegree Q.leadingCoeff
      (fun n : ℕ => ρ ^ n * Q.eval (n : ℝ)) := by
  unfold RegularSigns.Leading
  have heq : (fun n : ℕ => ρ ^ n * Q.eval (n : ℝ) -
      Q.leadingCoeff * RegularSigns.monomial ρ Q.natDegree n) =
      fun n : ℕ => ∑ j ∈ Finset.range Q.natDegree, Q.coeff j * RegularSigns.monomial ρ j n := by
    funext n
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, mul_add, mul_sum]
    have hlead : ρ ^ n * (Q.coeff Q.natDegree * (n : ℝ) ^ Q.natDegree) =
        Q.leadingCoeff * RegularSigns.monomial ρ Q.natDegree n := by
      rw [Polynomial.leadingCoeff, RegularSigns.monomial]
      ring
    rw [hlead, add_sub_cancel_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RegularSigns.monomial]
    ring
  rw [heq]
  exact Minor.sum hρ (Finset.range Q.natDegree) _ fun j hj =>
    Minor.coeff hρ (.inr ⟨rfl, Finset.mem_range.mp hj⟩) (Q.coeff j)

private theorem minor_pow_mul_eval_of_lt {ρ R : ℝ} (hρ : 0 < ρ) {d : ℕ} (hlt : ρ < R)
    (Q : ℝ[X]) : Minor R d (fun n : ℕ => ρ ^ n * Q.eval (n : ℝ)) := by
  have heq : (fun n : ℕ => ρ ^ n * Q.eval (n : ℝ)) =
      fun n : ℕ => ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * RegularSigns.monomial ρ j n := by
    funext n
    rw [Polynomial.eval_eq_sum_range, mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [RegularSigns.monomial]
    ring
  rw [heq]
  exact Minor.sum (hρ.trans hlt) (Finset.range (Q.natDegree + 1)) _ fun j _ =>
    Minor.coeff hρ (.inl hlt) (Q.coeff j)

theorem evalPolyMat_sum_rat_modes {k : ℕ} (G : Matrix (Fin 1) (Fin k) ℚ[X])
    (t_rec : Finset ℝ) (u_mode : ℝ → ℕ → Covers.Point ℚ k) (n : ℕ) :
    (RationalRecurrence.evalPolyMat (K := ℚ) G (fun m ν => ∑ ρ ∈ t_rec, u_mode ρ m ν) n 0 : ℝ) =
      ∑ ρ ∈ t_rec, (RationalRecurrence.evalPolyMat (K := ℚ) G (u_mode ρ) n 0 : ℝ) := by
  unfold RationalRecurrence.evalPolyMat
  have hswap : ∀ ν : Fin k,
      RationalRecurrence.evalScalarPoly (K := ℚ) (G 0 ν)
          (fun m => ∑ ρ ∈ t_rec, u_mode ρ m ν) n =
        ∑ ρ ∈ t_rec, RationalRecurrence.evalScalarPoly (K := ℚ) (G 0 ν) (u_mode ρ · ν) n :=
    fun ν => RationalRecurrence.evalScalarPoly_fun_sum t_rec (G 0 ν) _ n
  simp_rw [hswap]
  push_cast
  exact Finset.sum_comm

/-- Dominant-rate `Controlled` / `Margin` theorem for combining a rational trace sum
`u_trace := ∑ ρ ∈ t_rec, u_mode ρ` with a free exponential-polynomial sum
`f := ∑ ρ ∈ t_free, y_mode ρ` on a rational polynomial test row `G`:
- If `G(S) y = 0`, then `G(S) u_trace + G(S) f = 0` everywhere (`Controlled 1 0`).
- Otherwise let `ρ_max` be the largest rate in `t = t_free ∪ t_rec` with `respPoly G ρ (p ρ) ≠ 0`,
  `d_max := (respPoly G ρ_max (p ρ_max)).natDegree`, and
  `a_max := (respPoly G ρ_max (p ρ_max)).leadingCoeff ≠ 0`.
  Then `G(S) u_trace + G(S) f` has `Margin ρ_max d_max` if `0 < a_max`, and its negation
  has `Margin ρ_max d_max` if `a_max < 0` (so in particular `0 < a_max` and `Margin ρ_max d_max`
  whenever `∀ n, 0 < G(S) y n 0`). -/
theorem controlled_of_trace_and_free {k : ℕ} (G : Matrix (Fin 1) (Fin k) ℚ[X])
    (t t_free t_rec : Finset ℝ) (ht_pos : ∀ ρ ∈ t, 0 < ρ)
    (ht_union : t = t_free ∪ t_rec) (ht_disj : Disjoint t_free t_rec)
    (p : ℝ → Fin k → ℝ[X])
    (u_mode : ℝ → ℕ → Covers.Point ℚ k)
    (hu_zero : ∀ ρ ∈ t_rec,
      (∀ n, RationalRecurrence.evalPolyMat G
        (fun m ν => ρ ^ m * (p ρ ν).eval (m : ℝ)) n 0 = 0) →
      ∀ n, RationalRecurrence.evalPolyMat (K := ℚ) G (u_mode ρ) n 0 = 0)
    (hu_dom : ∀ ρ ∈ t_rec, ∀ Q : ℝ[X], Q ≠ 0 →
      (∀ n, RationalRecurrence.evalPolyMat G
        (fun m ν => ρ ^ m * (p ρ ν).eval (m : ℝ)) n 0 = ρ ^ n * Q.eval (n : ℝ)) →
      ConjugateCertificate.TraceDominanceSpec ρ Q.natDegree Q.leadingCoeff
        (fun n => RationalRecurrence.evalPolyMat (K := ℚ) G (u_mode ρ) n 0)) :
    let f : ℕ → Covers.Point ℝ k := fun m ν => ∑ ρ ∈ t_free, ρ ^ m * (p ρ ν).eval (m : ℝ)
    let u_trace : ℕ → Covers.Point ℚ k := fun m ν => ∑ ρ ∈ t_rec, u_mode ρ m ν
    let w : ℕ → ℝ := fun n =>
      (RationalRecurrence.evalPolyMat (K := ℚ) G u_trace n 0 : ℝ) +
        RationalRecurrence.evalPolyMat G f n 0
    ∃ (R_dom : ℝ) (d_dom : ℕ), 0 < R_dom ∧
      RegularSigns.Controlled R_dom d_dom w ∧
      ((∀ n, 0 < RationalRecurrence.evalPolyMat G
          (fun m ν => ∑ ρ ∈ t, ρ ^ m * (p ρ ν).eval (m : ℝ)) n 0) →
        RegularSigns.Margin R_dom d_dom w ∧
        ∃ ρ_max ∈ t, respPoly G ρ_max (p ρ_max) ≠ 0 ∧
          (∀ ρ ∈ t, respPoly G ρ (p ρ) ≠ 0 → ρ ≤ ρ_max) ∧ R_dom = ρ_max) := by
  intro f u_trace w
  let S_resp : Finset ℝ := t.filter (fun ρ => respPoly G ρ (p ρ) ≠ 0)
  by_cases hS : S_resp.Nonempty
  · let ρ_max : ℝ := S_resp.max' hS
    have hρ_max_S : ρ_max ∈ S_resp := Finset.max'_mem S_resp hS
    have hρ_max_t : ρ_max ∈ t := (Finset.mem_filter.mp hρ_max_S).1
    have hQ_max_nz : respPoly G ρ_max (p ρ_max) ≠ 0 := (Finset.mem_filter.mp hρ_max_S).2
    have hρ_max_pos : 0 < ρ_max := ht_pos ρ_max hρ_max_t
    let Q_max : ℝ[X] := respPoly G ρ_max (p ρ_max)
    let d_max : ℕ := Q_max.natDegree
    let a_max : ℝ := Q_max.leadingCoeff
    have ha_max_nz : a_max ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_max_nz
    have hf_eq : ∀ n, RationalRecurrence.evalPolyMat G f n 0 =
        ∑ ρ ∈ t_free, ρ ^ n * (respPoly G ρ (p ρ)).eval (n : ℝ) :=
      fun n => evalPolyMat_sum_modes_eq G t_free p n
    have hu_eq : ∀ n, (RationalRecurrence.evalPolyMat (K := ℚ) G u_trace n 0 : ℝ) =
        ∑ ρ ∈ t_rec, (RationalRecurrence.evalPolyMat (K := ℚ) G (u_mode ρ) n 0 : ℝ) :=
      fun n => evalPolyMat_sum_rat_modes G t_rec u_mode n
    have hu_minor_of_ne : ∀ ρ ∈ t_rec, ρ ≠ ρ_max →
        Minor ρ_max d_max (fun n => (RationalRecurrence.evalPolyMat (K := ℚ) G (u_mode ρ) n 0 : ℝ)) := by
      intro ρ hρ hne
      have hρ_t : ρ ∈ t := ht_union ▸ Finset.mem_union_right t_free hρ
      by_cases hQ : respPoly G ρ (p ρ) = 0
      · have hz := hu_zero ρ hρ ((evalPolyMat_mode_zero_iff G (ht_pos ρ hρ_t) (p ρ)).mpr hQ)
        simpa only [hz, Rat.cast_zero] using Minor.zero hρ_max_pos d_max
      · have hle : ρ ≤ ρ_max := Finset.le_max' S_resp ρ (Finset.mem_filter.mpr ⟨hρ_t, hQ⟩)
        have hlt : ρ < ρ_max := lt_of_le_of_ne hle hne
        have hspec := hu_dom ρ hρ (respPoly G ρ (p ρ)) hQ
          (fun m => evalPolyMat_mode_eq_respPoly G ρ (p ρ) m)
        exact trace_dominance_spec_minor hspec (.inl hlt)
    have hf_minor_of_ne : ∀ ρ ∈ t_free, ρ ≠ ρ_max →
        Minor ρ_max d_max (fun n => ρ ^ n * (respPoly G ρ (p ρ)).eval (n : ℝ)) := by
      intro ρ hρ hne
      have hρ_t : ρ ∈ t := ht_union ▸ Finset.mem_union_left t_rec hρ
      by_cases hQ : respPoly G ρ (p ρ) = 0
      · simpa only [hQ, Polynomial.eval_zero, mul_zero] using Minor.zero hρ_max_pos d_max
      · have hle : ρ ≤ ρ_max := Finset.le_max' S_resp ρ (Finset.mem_filter.mpr ⟨hρ_t, hQ⟩)
        have hlt : ρ < ρ_max := lt_of_le_of_ne hle hne
        exact minor_pow_mul_eval_of_lt (ht_pos ρ hρ_t) hlt (respPoly G ρ (p ρ))
    have ha_pos_of_ypos : (∀ n, 0 < RationalRecurrence.evalPolyMat G
        (fun m ν => ∑ ρ ∈ t, ρ ^ m * (p ρ ν).eval (m : ℝ)) n 0) → 0 < a_max := by
      intro hy_pos
      have hy_lead : RegularSigns.Leading ρ_max d_max a_max
          (fun n => RationalRecurrence.evalPolyMat G
            (fun m ν => ∑ ρ ∈ t, ρ ^ m * (p ρ ν).eval (m : ℝ)) n 0) := by
        have hy_split : (fun n : ℕ => RationalRecurrence.evalPolyMat G
            (fun m ν => ∑ ρ ∈ t, ρ ^ m * (p ρ ν).eval (m : ℝ)) n 0) =
            fun n : ℕ => (ρ_max ^ n * Q_max.eval (n : ℝ)) +
              ∑ ρ ∈ t.erase ρ_max, ρ ^ n * (respPoly G ρ (p ρ)).eval (n : ℝ) := by
          funext n
          rw [evalPolyMat_sum_modes_eq, ← Finset.add_sum_erase t _ hρ_max_t]
        rw [hy_split]
        unfold RegularSigns.Leading
        have heq : (fun n : ℕ => (ρ_max ^ n * Q_max.eval (n : ℝ) +
            ∑ ρ ∈ t.erase ρ_max, ρ ^ n * (respPoly G ρ (p ρ)).eval (n : ℝ)) -
            a_max * RegularSigns.monomial ρ_max d_max n) =
            fun n : ℕ => (ρ_max ^ n * Q_max.eval (n : ℝ) -
              a_max * RegularSigns.monomial ρ_max d_max n) +
              ∑ ρ ∈ t.erase ρ_max, ρ ^ n * (respPoly G ρ (p ρ)).eval (n : ℝ) := by
          funext n; ring
        rw [heq]
        refine (leading_pow_mul_eval hρ_max_pos Q_max).add
          (Minor.sum hρ_max_pos (t.erase ρ_max) _ fun ρ hρ => ?_)
        have hne : ρ ≠ ρ_max := (Finset.mem_erase.mp hρ).1
        have hρ_t : ρ ∈ t := (Finset.mem_erase.mp hρ).2
        by_cases hQ : respPoly G ρ (p ρ) = 0
        · simpa only [hQ, Polynomial.eval_zero, mul_zero] using Minor.zero hρ_max_pos d_max
        · have hle : ρ ≤ ρ_max := Finset.le_max' S_resp ρ (Finset.mem_filter.mpr ⟨hρ_t, hQ⟩)
          exact minor_pow_mul_eval_of_lt (ht_pos ρ hρ_t) (lt_of_le_of_ne hle hne) _
      obtain ⟨N, hN⟩ := hy_lead.sign hρ_max_pos ha_max_nz
      exact (hN N le_rfl).1.mp (hy_pos N)
    have hctrl : RegularSigns.Controlled ρ_max d_max w ∧
        (0 < a_max → RegularSigns.Margin ρ_max d_max w) := by
      have hmem_or : ρ_max ∈ t_rec ∨ ρ_max ∈ t_free := by
        have hu : ρ_max ∈ t_free ∪ t_rec := ht_union ▸ hρ_max_t
        exact (Finset.mem_union.mp hu).symm
      rcases hmem_or with hrec | hfree_m
      · have hnot_free : ρ_max ∉ t_free :=
          fun h => (Finset.disjoint_left.mp ht_disj) h hrec
        have hw_split : w = fun n : ℕ =>
            (RationalRecurrence.evalPolyMat (K := ℚ) G (u_mode ρ_max) n 0 : ℝ) +
              ((∑ ρ ∈ t_rec.erase ρ_max,
                  (RationalRecurrence.evalPolyMat (K := ℚ) G (u_mode ρ) n 0 : ℝ)) +
                ∑ ρ ∈ t_free, ρ ^ n * (respPoly G ρ (p ρ)).eval (n : ℝ)) := by
          funext n
          dsimp only [w]
          rw [hu_eq n, hf_eq n, ← Finset.add_sum_erase t_rec _ hrec, add_assoc]
        have herr : Minor ρ_max d_max (fun n : ℕ =>
            (∑ ρ ∈ t_rec.erase ρ_max,
              (RationalRecurrence.evalPolyMat (K := ℚ) G (u_mode ρ) n 0 : ℝ)) +
              ∑ ρ ∈ t_free, ρ ^ n * (respPoly G ρ (p ρ)).eval (n : ℝ)) := by
          refine (Minor.sum hρ_max_pos (t_rec.erase ρ_max) _ fun ρ hρ => ?_).add
            (Minor.sum hρ_max_pos t_free _ fun ρ hρ => ?_)
          · exact hu_minor_of_ne ρ (Finset.mem_erase.mp hρ).2 (Finset.mem_erase.mp hρ).1
          · exact hf_minor_of_ne ρ hρ (fun heq => hnot_free (heq ▸ hρ))
        have hspec := hu_dom ρ_max hrec Q_max hQ_max_nz
          (fun m => evalPolyMat_mode_eq_respPoly G ρ_max (p ρ_max) m)
        have hstb := trace_dominance_spec_stable hspec
        have hm_pos : 0 < a_max → RegularSigns.Margin ρ_max d_max w := by
          intro hapos
          rw [hw_split]
          exact (hstb.2.1 hapos).add_minor herr
        refine ⟨?_, hm_pos⟩
        rcases ha_max_nz.lt_or_gt with haneg | hapos
        · refine .inr (.inl ?_)
          have hw_neg : (fun n => -w n) = fun n : ℕ =>
              -(RationalRecurrence.evalPolyMat (K := ℚ) G (u_mode ρ_max) n 0 : ℝ) +
                -((∑ ρ ∈ t_rec.erase ρ_max,
                    (RationalRecurrence.evalPolyMat (K := ℚ) G (u_mode ρ) n 0 : ℝ)) +
                  ∑ ρ ∈ t_free, ρ ^ n * (respPoly G ρ (p ρ)).eval (n : ℝ)) := by
            rw [hw_split]
            funext n
            ring
          rw [hw_neg]
          exact (hstb.2.2.1 haneg).add_minor herr.neg
        · exact .inl (hm_pos hapos)
      · have hnot_rec : ρ_max ∉ t_rec :=
          fun h => (Finset.disjoint_right.mp ht_disj) h hfree_m
        have hw_split : w = fun n : ℕ => (ρ_max ^ n * Q_max.eval (n : ℝ)) +
            ((∑ ρ ∈ t_rec, (RationalRecurrence.evalPolyMat (K := ℚ) G (u_mode ρ) n 0 : ℝ)) +
              ∑ ρ ∈ t_free.erase ρ_max, ρ ^ n * (respPoly G ρ (p ρ)).eval (n : ℝ)) := by
          funext n
          dsimp only [w]
          rw [hu_eq n, hf_eq n, ← Finset.add_sum_erase t_free _ hfree_m]
          ring
        have herr : Minor ρ_max d_max (fun n : ℕ =>
            (∑ ρ ∈ t_rec, (RationalRecurrence.evalPolyMat (K := ℚ) G (u_mode ρ) n 0 : ℝ)) +
              ∑ ρ ∈ t_free.erase ρ_max, ρ ^ n * (respPoly G ρ (p ρ)).eval (n : ℝ)) := by
          refine (Minor.sum hρ_max_pos t_rec _ fun ρ hρ => ?_).add
            (Minor.sum hρ_max_pos (t_free.erase ρ_max) _ fun ρ hρ => ?_)
          · exact hu_minor_of_ne ρ hρ (fun heq => hnot_rec (heq ▸ hρ))
          · exact hf_minor_of_ne ρ (Finset.mem_erase.mp hρ).2 (Finset.mem_erase.mp hρ).1
        have hlead := leading_pow_mul_eval hρ_max_pos Q_max
        have hm_pos : 0 < a_max → RegularSigns.Margin ρ_max d_max w := by
          intro hapos
          rw [hw_split]
          exact (hlead.positive hapos).add_minor herr
        refine ⟨?_, hm_pos⟩
        rcases ha_max_nz.lt_or_gt with haneg | hapos
        · refine .inr (.inl ?_)
          have hw_neg : (fun n => -w n) = fun n : ℕ => -(ρ_max ^ n * Q_max.eval (n : ℝ)) +
              -((∑ ρ ∈ t_rec, (RationalRecurrence.evalPolyMat (K := ℚ) G (u_mode ρ) n 0 : ℝ)) +
                ∑ ρ ∈ t_free.erase ρ_max, ρ ^ n * (respPoly G ρ (p ρ)).eval (n : ℝ)) := by
            rw [hw_split]
            funext n
            ring
          rw [hw_neg]
          exact (hlead.neg.positive (neg_pos.mpr haneg)).add_minor herr.neg
        · exact .inl (hm_pos hapos)
    refine ⟨ρ_max, d_max, hρ_max_pos, hctrl.1, fun hy_pos => ?_⟩
    refine ⟨hctrl.2 (ha_pos_of_ypos hy_pos), ρ_max, hρ_max_t, hQ_max_nz, ?_, rfl⟩
    intro ρ hρ hQ
    exact Finset.le_max' S_resp ρ (Finset.mem_filter.mpr ⟨hρ, hQ⟩)
  · have hQ_zero : ∀ ρ ∈ t, respPoly G ρ (p ρ) = 0 := by
      intro ρ hρ
      by_contra hnz
      exact hS ⟨ρ, Finset.mem_filter.mpr ⟨hρ, hnz⟩⟩
    have hw_zero : ∀ n, w n = 0 := by
      intro n
      dsimp only [w]
      have hf0 : RationalRecurrence.evalPolyMat G f n 0 = 0 := by
        rw [evalPolyMat_sum_modes_eq]
        refine Finset.sum_eq_zero fun ρ hρ => ?_
        have hρ_t : ρ ∈ t := ht_union ▸ Finset.mem_union_left t_rec hρ
        simp [hQ_zero ρ hρ_t]
      have hu0 : RationalRecurrence.evalPolyMat (K := ℚ) G u_trace n 0 = 0 := by
        have hcast : (RationalRecurrence.evalPolyMat (K := ℚ) G u_trace n 0 : ℝ) = 0 := by
          rw [evalPolyMat_sum_rat_modes]
          refine Finset.sum_eq_zero fun ρ hρ => ?_
          have hρ_t : ρ ∈ t := ht_union ▸ Finset.mem_union_right t_free hρ
          have hz_mode := (evalPolyMat_mode_zero_iff G (ht_pos ρ hρ_t) (p ρ)).mpr (hQ_zero ρ hρ_t)
          simp [hu_zero ρ hρ hz_mode n]
        exact Rat.cast_eq_zero.mp hcast
      simp [hu0, hf0]
    refine ⟨1, 0, zero_lt_one, .inr (.inr hw_zero), fun hy_pos => ?_⟩
    exfalso
    have hy0 : RationalRecurrence.evalPolyMat G
        (fun m ν => ∑ ρ ∈ t, ρ ^ m * (p ρ ν).eval (m : ℝ)) 0 0 = 0 := by
      rw [evalPolyMat_sum_modes_eq]
      exact Finset.sum_eq_zero fun ρ hρ => by simp [hQ_zero ρ hρ]
    exact (hy_pos 0).ne' hy0

end DistinctRates

/-! ## 3. Main Rational Combination and Rounding Theorem -/

section RationalCombination

private theorem evalPolyMat_free_one_sub {k : ℕ} (R : Matrix (Fin k) (Fin k) ℚ[X])
    (t_free : Finset ℝ) (p : ℝ → Fin k → ℝ[X])
    (hfree : ∀ ρ ∈ t_free, RationalRecurrence.evalPolyMat R
      (fun m ν => ρ ^ m * (p ρ ν).eval (m : ℝ)) = 0) :
    let f : ℕ → Covers.Point ℝ k := fun m ν => ∑ ρ ∈ t_free, ρ ^ m * (p ρ ν).eval (m : ℝ)
    RationalRecurrence.evalPolyMat (1 - R) f = f := by
  intro f
  have hRf : RationalRecurrence.evalPolyMat R f = 0 := by
    funext n i
    unfold RationalRecurrence.evalPolyMat
    have hswap : ∀ ν : Fin k,
        RationalRecurrence.evalScalarPoly (R i ν) (fun m => f m ν) n =
          ∑ ρ ∈ t_free, RationalRecurrence.evalScalarPoly (R i ν)
            (fun m => ρ ^ m * (p ρ ν).eval (m : ℝ)) n :=
      fun ν => RationalRecurrence.evalScalarPoly_fun_sum t_free (R i ν) _ n
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun ρ hρ => ?_
    have h0 := congrFun (congrFun (hfree ρ hρ) n) i
    exact h0
  rw [RationalRecurrence.evalPolyMat_sub, RationalRecurrence.evalPolyMat_one, hRf, sub_zero]

private theorem evalPolyMat_sum_rat_P {m k : ℕ} (P_mat : Matrix (Fin m) (Fin k) ℚ[X])
    (t_rec : Finset ℝ) (u_mode : ℝ → ℕ → Covers.Point ℚ k)
    (hu_P : ∀ ρ ∈ t_rec, RationalRecurrence.evalPolyMat (K := ℚ) P_mat (u_mode ρ) = 0) :
    RationalRecurrence.evalPolyMat (K := ℚ) P_mat (fun n ν => ∑ ρ ∈ t_rec, u_mode ρ n ν) = 0 := by
  funext n i
  unfold RationalRecurrence.evalPolyMat
  have hswap : ∀ ν : Fin k,
      RationalRecurrence.evalScalarPoly (K := ℚ) (P_mat i ν)
          (fun t => ∑ ρ ∈ t_rec, u_mode ρ t ν) n =
        ∑ ρ ∈ t_rec, RationalRecurrence.evalScalarPoly (K := ℚ) (P_mat i ν) (u_mode ρ · ν) n :=
    fun ν => RationalRecurrence.evalScalarPoly_fun_sum t_rec (P_mat i ν) _ n
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun ρ hρ => ?_
  exact congrFun (congrFun (hu_P ρ hρ) n) i

/-- **Appendix A.4 Main Rational Combination & Rounding Theorem**:
Combines a disjoint-rate family of rational trace modes `u_mode ρ` (`ρ ∈ t_rec`) annihilating
`P_mat` with a real free component `f := ∑ ρ ∈ t_free, y_mode ρ` (`R(S) y_mode ρ = 0`,
`P_mat * (1 - R) = 0`) by rounding `f` via `RegularSigns.round_family` and applying `(1 - R)(S)`.
Produces a rational trajectory `u_rat` annihilating `P_mat`, strictly positive in every
coordinate for `n ≥ N₀`, and sign-stable on every rational test row `G_fam i`. -/
theorem combine_trace_and_free_rat {m k s : ℕ}
    (P_mat : Matrix (Fin m) (Fin k) ℚ[X])
    (R : Matrix (Fin k) (Fin k) ℚ[X])
    (hPR : P_mat * (1 - R) = 0)
    (G_fam : Fin s → Matrix (Fin 1) (Fin k) ℚ[X])
    (t t_free t_rec : Finset ℝ) (ht_pos : ∀ ρ ∈ t, 0 < ρ)
    (ht_union : t = t_free ∪ t_rec) (ht_disj : Disjoint t_free t_rec)
    (p : ℝ → Fin k → ℝ[X])
  (hfree : ∀ ρ ∈ t_free, RationalRecurrence.evalPolyMat R
    (fun (n : ℕ) (ν : Fin k) => ρ ^ n * (p ρ ν).eval (n : ℝ)) = 0)
  (hy_pos : ∀ (n : ℕ) (ν : Fin k), 0 < ∑ ρ ∈ t, ρ ^ n * (p ρ ν).eval (n : ℝ))
  (u_mode : ℝ → ℕ → Covers.Point ℚ k)
  (hu_P : ∀ ρ ∈ t_rec, RationalRecurrence.evalPolyMat (K := ℚ) P_mat (u_mode ρ) = 0)
  (hu_zero : ∀ ρ ∈ t_rec, ∀ H : Matrix (Fin 1) (Fin k) ℚ[X],
    ((∃ ν, H = coordRow ν) ∨ (∃ i, H = G_fam i)) →
    (∀ n, RationalRecurrence.evalPolyMat H
      (fun (n : ℕ) (ν : Fin k) => ρ ^ n * (p ρ ν).eval (n : ℝ)) n 0 = 0) →
    ∀ n, RationalRecurrence.evalPolyMat (K := ℚ) H (u_mode ρ) n 0 = 0)
  (hu_dom : ∀ ρ ∈ t_rec, ∀ H : Matrix (Fin 1) (Fin k) ℚ[X],
    ((∃ ν, H = coordRow ν) ∨ (∃ i, H = G_fam i)) →
    ∀ Q : ℝ[X], Q ≠ 0 →
    (∀ n, RationalRecurrence.evalPolyMat H
      (fun (n : ℕ) (ν : Fin k) => ρ ^ n * (p ρ ν).eval (n : ℝ)) n 0 = ρ ^ n * Q.eval (n : ℝ)) →
      ConjugateCertificate.TraceDominanceSpec ρ Q.natDegree Q.leadingCoeff
        (fun n => RationalRecurrence.evalPolyMat (K := ℚ) H (u_mode ρ) n 0)) :
    ∃ (u_rat : ℕ → Covers.Point ℚ k) (N₀ : ℕ),
      RationalRecurrence.evalPolyMat (K := ℚ) P_mat u_rat = 0 ∧
      (∀ n ≥ N₀, ∀ ν : Fin k, 0 < u_rat n ν) ∧
      (∀ i : Fin s, RegularSigns.Stable
        (fun n => (RationalRecurrence.evalPolyMat (K := ℚ) (G_fam i) u_rat n 0 : ℝ))) := by
  let F_mat : Matrix (Fin k) (Fin k) ℚ[X] := 1 - R
  let f : ℕ → Covers.Point ℝ k := fun n ν => ∑ ρ ∈ t_free, ρ ^ n * (p ρ ν).eval (n : ℝ)
  let u_trace : ℕ → Covers.Point ℚ k := fun n ν => ∑ ρ ∈ t_rec, u_mode ρ n ν
  have hf_eq : RationalRecurrence.evalPolyMat F_mat f = f :=
    evalPolyMat_free_one_sub R t_free p hfree
  let Idx := Fin k ⊕ Fin s
  let H : Idx → Matrix (Fin 1) (Fin k) ℚ[X] := Sum.elim coordRow G_fam
  have hH_mem : ∀ idx : Idx, (∃ ν, H idx = coordRow ν) ∨ (∃ i, H idx = G_fam i) := by
    rintro (ν | i)
    · exact .inl ⟨ν, rfl⟩
    · exact .inr ⟨i, rfl⟩
  let L : ℕ :=
    (Finset.univ.sup fun idx : Idx =>
      Finset.univ.sup fun ν : Fin k => ((H idx * F_mat) 0 ν).natDegree) + 1
  have hdeg : ∀ (idx : Idx) (ν : Fin k), ((H idx * F_mat) 0 ν).natDegree < L := by
    intro idx ν
    have h1 : ((H idx * F_mat) 0 ν).natDegree ≤
        Finset.univ.sup (fun ν' : Fin k => ((H idx * F_mat) 0 ν').natDegree) :=
      Finset.le_sup (f := fun ν' : Fin k => ((H idx * F_mat) 0 ν').natDegree) (Finset.mem_univ ν)
    have h2 : Finset.univ.sup (fun ν' : Fin k => ((H idx * F_mat) 0 ν').natDegree) ≤
        Finset.univ.sup (fun idx' : Idx =>
          Finset.univ.sup (fun ν' : Fin k => ((H idx' * F_mat) 0 ν').natDegree)) :=
      Finset.le_sup (f := fun idx' : Idx =>
        Finset.univ.sup (fun ν' : Fin k => ((H idx' * F_mat) 0 ν').natDegree)) (Finset.mem_univ idx)
    exact Nat.lt_succ_of_le (h1.trans h2)
  let G_win : Idx → Fin L → Fin k → ℝ := fun idx => matRowWindow L (H idx * F_mat)
  let t_idx : Idx → ℕ → ℝ := fun idx n =>
    (RationalRecurrence.evalPolyMat (K := ℚ) (H idx) u_trace n 0 : ℝ)
  have hwin_f : ∀ idx : Idx, ∀ n,
      RegularSigns.window (G_win idx) f n =
        RationalRecurrence.evalPolyMat (H idx) f n 0 := by
    intro idx n
    rw [← polyRowToWindow (H idx) F_mat (hdeg idx) f n,
      RationalRecurrence.evalPolyMat_mul, hf_eq]
  choose r_idx d_idx hr_pos hctrl_idx hmargin_idx using fun idx : Idx =>
    controlled_of_trace_and_free (H idx) t t_free t_rec ht_pos ht_union ht_disj p u_mode
      (fun ρ hρ => hu_zero ρ hρ (H idx) (hH_mem idx))
      (fun ρ hρ => hu_dom ρ hρ (H idx) (hH_mem idx))
  have hforms : ∀ idx : Idx, RegularSigns.Controlled (r_idx idx) (d_idx idx)
      (fun n => t_idx idx n + RegularSigns.window (G_win idx) f n) := by
    intro idx
    have heq : (fun n => t_idx idx n + RegularSigns.window (G_win idx) f n) =
        fun n => (RationalRecurrence.evalPolyMat (K := ℚ) (H idx) u_trace n 0 : ℝ) +
          RationalRecurrence.evalPolyMat (H idx) f n 0 := by
      funext n
      rw [hwin_f idx n]
    rw [heq]
    exact hctrl_idx idx
  obtain ⟨b, hb⟩ := RegularSigns.round_family G_win t_idx r_idx d_idx f hr_pos hforms
  let u_rat : ℕ → Covers.Point ℚ k := fun n ν =>
    u_trace n ν + RationalRecurrence.evalPolyMat (K := ℚ) F_mat b n ν
  have hu_rat_P : RationalRecurrence.evalPolyMat (K := ℚ) P_mat u_rat = 0 := by
    have hu_sum : u_rat = fun n ν =>
        u_trace n ν + RationalRecurrence.evalPolyMat (K := ℚ) F_mat b n ν := rfl
    rw [hu_sum, RationalRecurrence.evalPolyMat_fun_add,
      evalPolyMat_sum_rat_P P_mat t_rec u_mode hu_P,
      ← RationalRecurrence.evalPolyMat_mul, hPR, RationalRecurrence.evalPolyMat_zero, zero_add]
  have hresp_urat : ∀ (idx : Idx) (n : ℕ),
      (RationalRecurrence.evalPolyMat (K := ℚ) (H idx) u_rat n 0 : ℝ) =
        t_idx idx n + RegularSigns.window (G_win idx) (RegularSigns.lift b) n := by
    intro idx n
    have hu_sum : u_rat = fun m ν =>
        u_trace m ν + RationalRecurrence.evalPolyMat (K := ℚ) F_mat b m ν := rfl
    rw [hu_sum, RationalRecurrence.evalPolyMat_fun_add]
    simp only [Pi.add_apply, Rat.cast_add]
    rw [← RationalRecurrence.evalPolyMat_mul, polyRowToWindow_lift (H idx) F_mat (hdeg idx) b n]
  have hcoord_pos : ∀ ν : Fin k, ∃ N_ν : ℕ, ∀ n ≥ N_ν, 0 < u_rat n ν := by
    intro ν
    have hy_coord : ∀ n, 0 < RationalRecurrence.evalPolyMat (H (.inl ν))
        (fun m j => ∑ ρ ∈ t, ρ ^ m * (p ρ j).eval (m : ℝ)) n 0 := by
      intro n
      simpa only [H, Sum.elim_inl, evalPolyMat_coordRow] using hy_pos n ν
    have hmarg_f : RegularSigns.Margin (r_idx (.inl ν)) (d_idx (.inl ν))
        (fun n => t_idx (.inl ν) n + RegularSigns.window (G_win (.inl ν)) f n) := by
      have heq : (fun n => t_idx (.inl ν) n + RegularSigns.window (G_win (.inl ν)) f n) =
          fun n => (RationalRecurrence.evalPolyMat (K := ℚ) (H (.inl ν)) u_trace n 0 : ℝ) +
            RationalRecurrence.evalPolyMat (H (.inl ν)) f n 0 := by
        funext n
        rw [hwin_f (.inl ν) n]
      rw [heq]
      exact (hmargin_idx (.inl ν) hy_coord).1
    obtain ⟨N_ν, hN_ν⟩ := ((hb (.inl ν)).2.1 hmarg_f).positive (hr_pos (.inl ν))
    refine ⟨N_ν, fun n hn => ?_⟩
    have hreal : 0 < (RationalRecurrence.evalPolyMat (K := ℚ) (H (.inl ν)) u_rat n 0 : ℝ) := by
      rw [hresp_urat (.inl ν) n]
      exact hN_ν n hn
    have hrat : 0 < RationalRecurrence.evalPolyMat (K := ℚ) (H (.inl ν)) u_rat n 0 :=
      Rat.cast_pos.mp hreal
    simpa only [H, Sum.elim_inl, evalPolyMat_coordRow] using hrat
  choose cut hcut using hcoord_pos
  let N₀ : ℕ := ∑ ν : Fin k, cut ν
  refine ⟨u_rat, N₀, hu_rat_P, fun n hn ν => ?_, fun i => ?_⟩
  · have hle : cut ν ≤ N₀ :=
      Finset.single_le_sum (fun j _ => Nat.zero_le (cut j)) (Finset.mem_univ ν)
    exact hcut ν n (hle.trans hn)
  · have heq : (fun n => (RationalRecurrence.evalPolyMat (K := ℚ) (G_fam i) u_rat n 0 : ℝ)) =
        fun n => t_idx (.inr i) n + RegularSigns.window (G_win (.inr i)) (RegularSigns.lift b) n := by
      funext n
      simpa only [H, Sum.elim_inr] using hresp_urat (.inr i) n
    rw [heq]
    exact (hb (.inr i)).1

end RationalCombination

/-! ## 4. Main Common-Grid Combination and Rounding Theorem -/

section CommonGridCombination

private theorem exists_common_den_rat {ι : Type} (s : Finset ι) (a : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i ∈ s, ∃ m : ℤ, a i = (m : ℚ) / D := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, fun _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert i s hi ih =>
    obtain ⟨D_s, hDs_pos, hDs⟩ := ih
    refine ⟨(a i).den * D_s, Nat.mul_pos (a i).den_pos hDs_pos, fun j hj => ?_⟩
    have hDs_ne : (D_s : ℚ) ≠ 0 := (Nat.cast_pos.mpr hDs_pos).ne'
    have hden_ne : ((a i).den : ℚ) ≠ 0 := (Nat.cast_pos.mpr (a i).den_pos).ne'
    rcases Finset.mem_insert.mp hj with rfl | hj_s
    · refine ⟨(a j).num * (D_s : ℤ), ?_⟩
      have hrat : a j = ((a j).num : ℚ) / ((a j).den : ℚ) := (Rat.num_div_den _).symm
      conv_lhs => rw [hrat]
      push_cast
      field_simp [hden_ne, hDs_ne]
    · obtain ⟨m, hm⟩ := hDs j hj_s
      refine ⟨m * ((a i).den : ℤ), ?_⟩
      rw [hm]
      push_cast
      field_simp [hden_ne, hDs_ne]

private theorem exists_common_den_seq {ι α : Type} (s : Finset ι)
    (g : ι → ℕ → α → ℚ)
    (hg : ∀ i ∈ s, ∃ q_i : ℕ, 0 < q_i ∧ ∀ n x, ∃ z : ℤ, g i n x = (z : ℚ) / q_i) :
    ∃ (Q : ℕ) (z_sum : ℕ → α → ℤ), 0 < Q ∧
      ∀ n x, ∑ i ∈ s, g i n x = (z_sum n x : ℚ) / Q := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun _ _ => 0, zero_lt_one, fun _ _ => by simp⟩
  | @insert i s hi ih =>
    obtain ⟨q_i, hqi_pos, hqi⟩ := hg i (Finset.mem_insert_self _ _)
    obtain ⟨Q_s, z_s, hQs_pos, hQs⟩ := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    choose z_i hz_i using hqi
    refine ⟨q_i * Q_s, fun n x => z_i n x * (Q_s : ℤ) + z_s n x * (q_i : ℤ),
      Nat.mul_pos hqi_pos hQs_pos, fun n x => ?_⟩
    rw [Finset.sum_insert hi, hz_i n x, hQs n x]
    have hqi_ne : (q_i : ℚ) ≠ 0 := (Nat.cast_pos.mpr hqi_pos).ne'
    have hQs_ne : (Q_s : ℚ) ≠ 0 := (Nat.cast_pos.mpr hQs_pos).ne'
    push_cast
    field_simp [hqi_ne, hQs_ne]

/-- **Appendix A.4 Main Common-Grid Combination & Rounding Theorem**:
When every coordinate's maximal responding rate is at least `1` (witnessed by
`∃ ρ ∈ t, p ρ ν ≠ 0 ∧ 1 ≤ ρ`, yielding a uniform positive lower margin `δ > 0` on a tail)
and each rational trace mode `u_mode ρ` lies on a fixed rational grid `q_ρ⁻¹ ℤ^k`,
rounding the free component `f` on a sufficiently fine grid `q₂⁻¹ ℤ^k` and applying
`(1 - R)(S)` yields a joint denominator `q_tot > 0`, integer grid trajectory `z_tot`, and
rational execution `u_grid` annihilating `P_mat` and strictly positive in all coordinates on
a tail. -/
theorem combine_trace_and_free_grid {m k : ℕ}
    (P_mat : Matrix (Fin m) (Fin k) ℚ[X])
    (R : Matrix (Fin k) (Fin k) ℚ[X])
    (hPR : P_mat * (1 - R) = 0)
    (t t_free t_rec : Finset ℝ) (ht_pos : ∀ ρ ∈ t, 0 < ρ)
    (ht_union : t = t_free ∪ t_rec) (ht_disj : Disjoint t_free t_rec)
    (p : ℝ → Fin k → ℝ[X])
    (hfree : ∀ ρ ∈ t_free, RationalRecurrence.evalPolyMat R
      (fun (n : ℕ) (ν : Fin k) => ρ ^ n * (p ρ ν).eval (n : ℝ)) = 0)
    (hy_pos : ∀ (n : ℕ) (ν : Fin k), 0 < ∑ ρ ∈ t, ρ ^ n * (p ρ ν).eval (n : ℝ))
    (hr_ge_one : ∀ ν : Fin k, ∃ ρ ∈ t, p ρ ν ≠ 0 ∧ 1 ≤ ρ)
    (u_mode : ℝ → ℕ → Covers.Point ℚ k)
    (hu_P : ∀ ρ ∈ t_rec, RationalRecurrence.evalPolyMat (K := ℚ) P_mat (u_mode ρ) = 0)
    (hu_zero : ∀ ρ ∈ t_rec, ∀ ν : Fin k,
      (∀ n, RationalRecurrence.evalPolyMat (coordRow ν)
        (fun (n : ℕ) (j : Fin k) => ρ ^ n * (p ρ j).eval (n : ℝ)) n 0 = 0) →
      ∀ n, RationalRecurrence.evalPolyMat (K := ℚ) (coordRow ν) (u_mode ρ) n 0 = 0)
    (hu_dom : ∀ ρ ∈ t_rec, ∀ ν : Fin k, ∀ Q : ℝ[X], Q ≠ 0 →
      (∀ n, RationalRecurrence.evalPolyMat (coordRow ν)
        (fun (n : ℕ) (j : Fin k) => ρ ^ n * (p ρ j).eval (n : ℝ)) n 0 = ρ ^ n * Q.eval (n : ℝ)) →
      ConjugateCertificate.TraceDominanceSpec ρ Q.natDegree Q.leadingCoeff
        (fun n => RationalRecurrence.evalPolyMat (K := ℚ) (coordRow ν) (u_mode ρ) n 0))
    (hu_grid : ∀ ρ ∈ t_rec, ∃ q_ρ : ℕ, 0 < q_ρ ∧ ∀ n ν, ∃ z : ℤ, u_mode ρ n ν = (z : ℚ) / q_ρ) :
    ∃ (u_grid : ℕ → Covers.Point ℚ k) (N₀ q_tot : ℕ) (z_tot : ℕ → Fin k → ℤ),
      0 < q_tot ∧
      RationalRecurrence.evalPolyMat (K := ℚ) P_mat u_grid = 0 ∧
      (∀ n ≥ N₀, ∀ ν : Fin k, 0 < u_grid n ν) ∧
      (∀ n ν, u_grid n ν = (z_tot n ν : ℚ) / q_tot) := by
  let F_mat : Matrix (Fin k) (Fin k) ℚ[X] := 1 - R
  let f : ℕ → Covers.Point ℝ k := fun n ν => ∑ ρ ∈ t_free, ρ ^ n * (p ρ ν).eval (n : ℝ)
  let u_trace : ℕ → Covers.Point ℚ k := fun n ν => ∑ ρ ∈ t_rec, u_mode ρ n ν
  have hf_eq : RationalRecurrence.evalPolyMat F_mat f = f :=
    evalPolyMat_free_one_sub R t_free p hfree
  have hcoord_margin : ∀ ν : Fin k, ∃ (δ_ν : ℝ) (N_ν : ℕ), 0 < δ_ν ∧
      ∀ n ≥ N_ν, δ_ν ≤ (u_trace n ν : ℝ) + f n ν := by
    intro ν
    obtain ⟨r_dom, d_dom, _, _, hmarg⟩ :=
      controlled_of_trace_and_free (coordRow ν) t t_free t_rec ht_pos ht_union ht_disj p u_mode
        (fun ρ hρ => hu_zero ρ hρ ν) (fun ρ hρ => hu_dom ρ hρ ν)
    have hy_coord : ∀ n, 0 < RationalRecurrence.evalPolyMat (coordRow ν)
        (fun m j => ∑ ρ ∈ t, ρ ^ m * (p ρ j).eval (m : ℝ)) n 0 := by
      intro n
      simpa only [evalPolyMat_coordRow] using hy_pos n ν
    obtain ⟨hm, ρ_max, _, _, hmax, hr_eq⟩ := hmarg hy_coord
    obtain ⟨ρ₁, hρ₁_t, hρ₁_nz, hρ₁_ge1⟩ := hr_ge_one ν
    have hresp_nz : respPoly (coordRow ν) ρ₁ (p ρ₁) ≠ 0 := by
      simpa only [respPoly_coordRow] using hρ₁_nz
    have hr_ge1 : 1 ≤ r_dom := hr_eq ▸ (hρ₁_ge1.trans (hmax ρ₁ hρ₁_t hresp_nz))
    obtain ⟨δ_ν, hδ_ν, N_ν, hN_ν⟩ := hm.uniform hr_ge1
    refine ⟨δ_ν, N_ν, hδ_ν, fun n hn => ?_⟩
    simpa only [evalPolyMat_coordRow] using hN_ν n hn
  choose δ_fun N_fun hδ_pos hN_margin using hcoord_margin
  have hunif : ∃ (δ : ℝ) (N₀ : ℕ), 0 < δ ∧
      ∀ n ≥ N₀, ∀ ν : Fin k, δ ≤ (u_trace n ν : ℝ) + f n ν := by
    by_cases hk : k = 0
    · subst hk
      exact ⟨1, 0, zero_lt_one, fun _ _ ν => ν.elim0⟩
    · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk
      have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk_pos⟩, Finset.mem_univ _⟩
      let δ : ℝ := Finset.univ.inf' hne δ_fun
      have hδ : 0 < δ := (Finset.lt_inf'_iff hne).mpr fun ν _ => hδ_pos ν
      let N₀ : ℕ := ∑ ν : Fin k, N_fun ν
      refine ⟨δ, N₀, hδ, fun n hn ν => ?_⟩
      have hle_N : N_fun ν ≤ N₀ :=
        Finset.single_le_sum (fun j _ => Nat.zero_le (N_fun j)) (Finset.mem_univ ν)
      have hle_δ : δ ≤ δ_fun ν := Finset.inf'_le δ_fun (Finset.mem_univ ν)
      exact hle_δ.trans (hN_margin ν n (hle_N.trans hn))
  obtain ⟨δ, N₀, hδ_pos, hunif_margin⟩ := hunif
  let L : ℕ :=
    (Finset.univ.sup fun ν : Fin k =>
      Finset.univ.sup fun j : Fin k => ((coordRow ν * F_mat) 0 j).natDegree) + 1
  have hdeg : ∀ ν j : Fin k, ((coordRow ν * F_mat) 0 j).natDegree < L := by
    intro ν j
    have h1 : ((coordRow ν * F_mat) 0 j).natDegree ≤
        Finset.univ.sup (fun j' : Fin k => ((coordRow ν * F_mat) 0 j').natDegree) :=
      Finset.le_sup (f := fun j' : Fin k => ((coordRow ν * F_mat) 0 j').natDegree) (Finset.mem_univ j)
    have h2 : Finset.univ.sup (fun j' : Fin k => ((coordRow ν * F_mat) 0 j').natDegree) ≤
        Finset.univ.sup (fun ν' : Fin k =>
          Finset.univ.sup (fun j' : Fin k => ((coordRow ν' * F_mat) 0 j').natDegree)) :=
      Finset.le_sup (f := fun ν' : Fin k =>
        Finset.univ.sup (fun j' : Fin k => ((coordRow ν' * F_mat) 0 j').natDegree)) (Finset.mem_univ ν)
    exact Nat.lt_succ_of_le (h1.trans h2)
  have hdeg_F : ∀ ν j : Fin k, (F_mat ν j).natDegree < L := by
    intro ν j
    have hrow : (coordRow ν * F_mat) 0 j = F_mat ν j := by
      rw [Matrix.mul_apply, Finset.sum_eq_single ν]
      · simp [coordRow]
      · intro l _ hl
        simp [coordRow, hl]
      · intro hmem
        exact (hmem (Finset.mem_univ ν)).elim
    simpa only [hrow] using hdeg ν j
  let M_tot : ℝ := ∑ ν : Fin k, RegularSigns.mass (matRowWindow L (coordRow ν * F_mat))
  obtain ⟨q₂_raw, hq₂_raw⟩ := exists_nat_gt (M_tot / δ)
  let q₂ : ℕ := max 1 q₂_raw
  have hq₂ : 0 < q₂ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hq₂_real : (0 : ℝ) < (q₂ : ℝ) := Nat.cast_pos.mpr hq₂
  have hq₂_gt : M_tot / δ < (q₂ : ℝ) := hq₂_raw.trans_le (Nat.cast_le.mpr (le_max_right _ _))
  have hM_lt : M_tot / (q₂ : ℝ) < δ := (div_lt_iff₀ hq₂_real).mpr
    (by
      have h1 := (div_lt_iff₀ hδ_pos).mp hq₂_gt
      linarith only [h1])
  let z_b : ℕ → Fin k → ℤ := fun n j => ⌊(q₂ : ℝ) * f n j⌋
  let b : ℕ → Covers.Point ℚ k := fun n j => (z_b n j : ℚ) / q₂
  have hb_err : ∀ n j, |RegularSigns.lift b n j - f n j| ≤ 1 / (q₂ : ℝ) := by
    intro n j
    have hlo : (z_b n j : ℝ) ≤ (q₂ : ℝ) * f n j := Int.floor_le _
    have hhi : (q₂ : ℝ) * f n j < (z_b n j : ℝ) + 1 := Int.lt_floor_add_one _
    have hcast_b : RegularSigns.lift b n j = (z_b n j : ℝ) / (q₂ : ℝ) := by
      simp [RegularSigns.lift, b]
    rw [hcast_b, abs_le]
    constructor
    · have h1 : -1 < (z_b n j : ℝ) - (q₂ : ℝ) * f n j := by linarith only [hhi]
      have h2 : (-1 : ℝ) / (q₂ : ℝ) < ((z_b n j : ℝ) - (q₂ : ℝ) * f n j) / (q₂ : ℝ) :=
        (div_lt_div_iff_of_pos_right hq₂_real).mpr h1
      have h_eq : (z_b n j : ℝ) / (q₂ : ℝ) - f n j =
          ((z_b n j : ℝ) - (q₂ : ℝ) * f n j) / (q₂ : ℝ) := by field_simp
      have hneg : (-1 : ℝ) / (q₂ : ℝ) = -(1 / (q₂ : ℝ)) := neg_div _ _
      linarith only [h2, h_eq, hneg]
    · have h1 : (z_b n j : ℝ) - (q₂ : ℝ) * f n j ≤ 0 := by linarith only [hlo]
      have h2 : ((z_b n j : ℝ) - (q₂ : ℝ) * f n j) / (q₂ : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg h1 hq₂_real.le
      have h3 : 0 ≤ 1 / (q₂ : ℝ) := by positivity
      have h_eq : (z_b n j : ℝ) / (q₂ : ℝ) - f n j =
          ((z_b n j : ℝ) - (q₂ : ℝ) * f n j) / (q₂ : ℝ) := by field_simp
      linarith only [h2, h3, h_eq]
  let u_grid : ℕ → Covers.Point ℚ k := fun n ν =>
    u_trace n ν + RationalRecurrence.evalPolyMat (K := ℚ) F_mat b n ν
  have hu_grid_P : RationalRecurrence.evalPolyMat (K := ℚ) P_mat u_grid = 0 := by
    have hu_sum : u_grid = fun n ν =>
        u_trace n ν + RationalRecurrence.evalPolyMat (K := ℚ) F_mat b n ν := rfl
    rw [hu_sum, RationalRecurrence.evalPolyMat_fun_add,
      evalPolyMat_sum_rat_P P_mat t_rec u_mode hu_P,
      ← RationalRecurrence.evalPolyMat_mul, hPR, RationalRecurrence.evalPolyMat_zero, zero_add]
  have hu_grid_pos : ∀ n ≥ N₀, ∀ ν : Fin k, 0 < u_grid n ν := by
    intro n hn ν
    apply (Rat.cast_lt (K := ℝ)).mp
    have hdiff : (u_grid n ν : ℝ) - ((u_trace n ν : ℝ) + f n ν) =
        RegularSigns.window (matRowWindow L (coordRow ν * F_mat))
          (fun t j => RegularSigns.lift b t j - f t j) n := by
      have hu_eq : (u_grid n ν : ℝ) = (u_trace n ν : ℝ) +
          RegularSigns.window (matRowWindow L (coordRow ν * F_mat)) (RegularSigns.lift b) n := by
        dsimp only [u_grid]
        rw [Rat.cast_add]
        congr 1
        have h1 : (RationalRecurrence.evalPolyMat (K := ℚ) F_mat b n ν : ℝ) =
            (RationalRecurrence.evalPolyMat (K := ℚ) (coordRow ν * F_mat) b n 0 : ℝ) := by
          rw [RationalRecurrence.evalPolyMat_mul, evalPolyMat_coordRow]
        rw [h1, polyRowToWindow_lift (coordRow ν) F_mat (hdeg ν) b n]
      have hf_win : f n ν = RegularSigns.window (matRowWindow L (coordRow ν * F_mat)) f n := by
        rw [← polyRowToWindow (coordRow ν) F_mat (hdeg ν) f n,
          RationalRecurrence.evalPolyMat_mul, hf_eq, evalPolyMat_coordRow]
      rw [hu_eq, hf_win]
      dsimp only [RegularSigns.window]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    have herr_win : |(u_grid n ν : ℝ) - ((u_trace n ν : ℝ) + f n ν)| ≤
        RegularSigns.mass (matRowWindow L (coordRow ν * F_mat)) * (1 / (q₂ : ℝ)) := by
      rw [hdiff]
      exact RegularSigns.window_abs _ _ _ _ fun t _ j => hb_err t j
    have hmass_le : RegularSigns.mass (matRowWindow L (coordRow ν * F_mat)) ≤ M_tot :=
      Finset.single_le_sum (f := fun ν' : Fin k => RegularSigns.mass (matRowWindow L (coordRow ν' * F_mat)))
        (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
        (Finset.mem_univ ν)
    have herr_lt : |(u_grid n ν : ℝ) - ((u_trace n ν : ℝ) + f n ν)| < δ := by
      refine herr_win.trans_lt ?_
      have hmul : RegularSigns.mass (matRowWindow L (coordRow ν * F_mat)) * (1 / (q₂ : ℝ)) ≤
          M_tot / (q₂ : ℝ) :=
        (mul_le_mul_of_nonneg_right hmass_le (by positivity)).trans_eq (mul_one_div M_tot _)
      exact hmul.trans_lt hM_lt
    have hm := hunif_margin n hn ν
    have hneg := (abs_lt.mp herr_lt).1
    simpa only [Rat.cast_zero] using show (0 : ℝ) < (u_grid n ν : ℝ) by linarith only [hm, hneg]
  obtain ⟨Q_rec, z_rec, hQ_rec_pos, hz_rec⟩ :=
    exists_common_den_seq t_rec u_mode hu_grid
  let F_op := RationalRecurrence.matToOp (L := L) F_mat
  obtain ⟨D_op, hD_op_pos, hD_op⟩ :=
    exists_common_den_rat (Finset.univ : Finset (Fin L × Fin k × Fin k))
      (fun p => F_op p.1 p.2.1 p.2.2)
  choose num_F hnum_F using fun (p : Fin L × Fin k × Fin k) => hD_op p (Finset.mem_univ p)
  let q_tot : ℕ := Q_rec * (D_op * q₂)
  have hq_tot_pos : 0 < q_tot := Nat.mul_pos hQ_rec_pos (Nat.mul_pos hD_op_pos hq₂)
  let z_tot : ℕ → Fin k → ℤ := fun n ν =>
    z_rec n ν * ((D_op * q₂ : ℕ) : ℤ) +
      (Q_rec : ℤ) * ∑ l : Fin L, ∑ j : Fin k, num_F (l, ν, j) * z_b (n + l.val) j
  refine ⟨u_grid, N₀, q_tot, z_tot, hq_tot_pos, hu_grid_P, hu_grid_pos, fun n ν => ?_⟩
  have hQ_ne : (Q_rec : ℚ) ≠ 0 := (Nat.cast_pos.mpr hQ_rec_pos).ne'
  have hD_ne : (D_op : ℚ) ≠ 0 := (Nat.cast_pos.mpr hD_op_pos).ne'
  have hq₂_ne : (q₂ : ℚ) ≠ 0 := (Nat.cast_pos.mpr hq₂).ne'
  have hFb : RationalRecurrence.evalPolyMat (K := ℚ) F_mat b n ν =
      ((∑ l : Fin L, ∑ j : Fin k, num_F (l, ν, j) * z_b (n + l.val) j : ℤ) : ℚ) /
        ((D_op * q₂ : ℕ) : ℚ) := by
    rw [← RationalRecurrence.applyOp_matToOp (F := ℚ) F_mat hdeg_F b]
    simp only [RationalStabilization.applyOp, Rat.cast_id]
    have hterm : ∀ l : Fin L, ∀ j : Fin k,
        RationalRecurrence.matToOp (L := L) F_mat l ν j * b (n + l.val) j =
          ((num_F (l, ν, j) * z_b (n + l.val) j : ℤ) : ℚ) / ((D_op * q₂ : ℕ) : ℚ) := by
      intro l j
      rw [show RationalRecurrence.matToOp (L := L) F_mat l ν j = F_op l ν j from rfl,
        hnum_F (l, ν, j)]
      dsimp only [b]
      push_cast
      field_simp [hD_ne, hq₂_ne]
    simp_rw [hterm, div_eq_mul_inv, ← Finset.sum_mul, ← div_eq_mul_inv]
    push_cast
    rfl
  dsimp only [u_grid, u_trace, z_tot, q_tot]
  rw [hz_rec n ν, hFb]
  push_cast
  field_simp [hQ_ne, hD_ne, hq₂_ne]

end CommonGridCombination

end

end SLC.Routes.FreeAndTraceRounding
