import SLC.Paper.RegularSignsPower

/-!
# Leading pairs and perturbations

Finite leading-coefficient sums permit ties and cancellation. A perturbation
may be of the same order if its coefficient bound is strictly smaller than
the magnitude of the leading coefficient. This also accommodates the
equal-modulus terms of the trace argument in Appendix A.4.
-/

namespace SLC.RegularSigns
open Finset

variable {r R a : ℝ} {d k : ℕ} {f g : ℕ → ℝ}

/-- The leading coefficient is specified separately from the lower terms. -/
def Leading (R : ℝ) (d : ℕ) (a : ℝ) (f : ℕ → ℝ) : Prop :=
  Minor R d (fun n => f n - a * monomial R d n)

/-- A positive tail margin, in the scale of a given monomial. -/
def Margin (R : ℝ) (d : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N, ∀ n ≥ N, c * monomial R d n ≤ f n

theorem Margin.positive (h : Margin R d f) (hr : 0 < R) :
    ∃ N, ∀ n ≥ N, 0 < f n := by
  obtain ⟨c,hc,N,hN⟩ := h
  exact ⟨max N 1,fun n hn => (mul_pos hc (monomial_pos hr d (by omega : 0 < n))).trans_le
    (hN _ (by omega))⟩

theorem Margin.add_minor (h : Margin R d f) (hg : Minor R d g) :
    Margin R d (fun n => f n + g n) := by
  obtain ⟨c,hc,N,hN⟩ := h
  obtain ⟨M,hM⟩ := hg _ (half_pos hc)
  refine ⟨_,half_pos hc,max N M,fun n hn => ?_⟩
  linarith only [hN n (by omega),(abs_le.mp (hM n (by omega))).1]

theorem Margin.uniform (h : Margin R d f) (hr : 1 ≤ R) :
    ∃ c : ℝ, 0 < c ∧ ∃ N, ∀ n ≥ N, c ≤ f n := by
  obtain ⟨c,hc,N,hN⟩ := h
  refine ⟨c,hc,max N 1,fun n hn => ?_⟩
  have one : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have main : 1 ≤ monomial R d n := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr)
    (one_le_pow₀ one)
  exact (le_mul_of_one_le_right hc.le main).trans (hN _ (by omega))

theorem Leading.positive (h : Leading R d a f) (ha : 0 < a) : Margin R d f := by
  obtain ⟨N,hN⟩ := h _ (half_pos ha)
  refine ⟨_,half_pos ha,N,fun n hn => ?_⟩
  linarith only [(abs_le.mp (hN n hn)).1]

theorem Leading.neg (h : Leading R d a f) : Leading R d (-a) (fun n => -f n) := by
  intro ε he
  obtain ⟨N,hN⟩ := h ε he
  refine ⟨N,fun n hn => ?_⟩
  change |-f n - -a * monomial R d n| ≤ _
  rw [neg_mul, neg_sub_neg, abs_sub_comm]
  exact hN _ hn

/-- If the error budget at the same scale is strictly smaller than the
leading coefficient, a positive margin survives. -/
theorem Leading.perturb (h : Leading R d a f) {C : ℝ} (hc : C < a)
    (bound : ∃ N, ∀ n ≥ N, |g n| ≤ C * monomial R d n) :
    Margin R d (fun n => f n + g n) := by
  have gap := half_pos (sub_pos.mpr hc)
  obtain ⟨N,hN⟩ := h _ gap
  obtain ⟨M,hM⟩ := bound
  refine ⟨_,gap,max N M,fun n hn => ?_⟩
  linarith only [(abs_le.mp (hN n (by omega))).1,(abs_le.mp (hM n (by omega))).1]

theorem Leading.sign (h : Leading R d a f) (hr : 0 < R) (ha : a ≠ 0) :
    ∃ N, ∀ n ≥ N, (0 < f n ↔ 0 < a) ∧ (f n < 0 ↔ a < 0) := by
  rcases ha.lt_or_gt with neg|pos
  · obtain ⟨N,hN⟩ := (h.neg.positive (neg_pos.mpr neg)).positive hr
    refine ⟨N,fun n hn => ?_⟩
    have hneg := neg_pos.mp (hN n hn)
    simp [hneg,neg,not_lt.mpr hneg.le,not_lt.mpr neg.le]
  obtain ⟨N,hN⟩ := (h.positive pos).positive hr
  refine ⟨N,fun n hn => ?_⟩
  have hpos := hN n hn
  simp [hpos,pos,not_lt.mpr hpos.le,not_lt.mpr pos.le]

/-- Add all coefficients of the specified pair before taking signs. -/
noncomputable def combined {I : Type} (s : Finset I) (ρ : I → ℝ) (a : I → ℕ → ℝ)
    (D : I → ℕ) (R : ℝ) (d : ℕ) :=
  ∑ i ∈ s, ∑ j ∈ range (D i+1), if ρ i = R ∧ j = d then a i j else 0

theorem series_leading {I : Type} (s : Finset I) (ρ : I → ℝ) (a : I → ℕ → ℝ)
    (D : I → ℕ) (hr : 0 < R) (pos : ∀ i ∈ s, 0 < ρ i)
    (top : ∀ i ∈ s, ∀ j ≤ D i, a i j ≠ 0 →
      (ρ i = R ∧ j = d) ∨ Earlier (ρ i) j R d) :
    Leading R d (combined s ρ a D R d) (series s ρ a D) := by
  let err (i : I) (j n : ℕ) := a i j * monomial (ρ i) j n -
    (if ρ i = R ∧ j = d then a i j else 0) * monomial R d n
  have sm (i : I) (hi : i ∈ s) (j : ℕ) (hj : j ∈ range (D i+1)) :
      Minor R d (err i j) := by
    by_cases he : ρ i = R ∧ j = d
    · have hz : err i j = fun _ => 0 := by funext n; simp [err,he.1,he.2]
      rw [hz]
      exact Minor.zero hr d
    by_cases hz : a i j = 0
    · simpa only [err,hz,if_neg he,zero_mul,sub_self] using Minor.zero hr d
    have hp := (top i hi j (Nat.le_of_lt_succ (mem_range.mp hj)) hz).resolve_left he
    simpa only [err,if_neg he,zero_mul,sub_zero] using Minor.coeff (pos i hi) hp (a i j)
  have eq : (fun n => series s ρ a D n - combined s ρ a D R d * monomial R d n) =
      fun n => ∑ i ∈ s, ∑ j ∈ range (D i+1), err i j n := by
    funext n
    simp only [series,combined,term,err,sum_mul,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => by simp only [monomial]; ring
  unfold Leading
  rw [eq]
  exact Minor.sum hr s (fun i n => ∑ j ∈ range (D i+1), err i j n)
    fun i hi => Minor.sum hr (range (D i+1)) (err i) (sm i hi)

/-- Neither a zero summand nor lower degree cancellations obstruct the
leading sign criterion when the combined leading coefficient is nonzero. -/
theorem series_leading_sign {I : Type} (s : Finset I) (ρ : I → ℝ) (a : I → ℕ → ℝ)
    (D : I → ℕ) (hr : 0 < R) (pos : ∀ i ∈ s, 0 < ρ i)
    (top : ∀ i ∈ s, ∀ j ≤ D i, a i j ≠ 0 →
      (ρ i = R ∧ j = d) ∨ Earlier (ρ i) j R d)
    (nz : combined s ρ a D R d ≠ 0) :
    ∃ N, ∀ n ≥ N, (0 < series s ρ a D n ↔ 0 < combined s ρ a D R d) ∧
      (series s ρ a D n < 0 ↔ combined s ρ a D R d < 0) :=
  (series_leading s ρ a D hr pos top).sign hr nz

end SLC.RegularSigns
