import SLC.Paper.SignsDensity

/-!
# Extending a finite rational-point cover to real points

The covered polyhedron has rational data. Each covering set is a
conjunction of weak inequalities with arbitrary real coefficients.
The proof also works when a covering set has infinitely many rows:
outside it one violated row suffices.
-/

namespace SLC.Paper
open Finset

variable {I J G L : Type} [Fintype J]

/-- A violated weak inequality stays violated inside a sufficiently small box. -/
private theorem stable_failure (a x : J → ℝ) (b : ℝ) (h : ∑ j, a j * x j < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y : J → ℝ, (∀ j, |y j - x j| < ε) → ∑ j, a j * y j < b := by
  let W := ∑ j, |a j|
  have hn : 0 ≤ W := sum_nonneg (fun _ _ => abs_nonneg _)
  have hp : 0 < W + 1 := add_pos_of_nonneg_of_pos hn zero_lt_one
  let ε := (b - ∑ j, a j * x j) / (W+1)
  have he : 0 < ε := div_pos (sub_pos.mpr h) hp
  have eq : ε * (W+1) = b - ∑ j, a j * x j := div_mul_cancel₀ _ hp.ne'
  refine ⟨ε,he,fun y hy => ?_⟩
  have err : (∑ j, a j * y j) - (∑ j, a j * x j) ≤ ε * W := by
    rw [← sum_sub_distrib, mul_comm ε W]
    unfold W
    rw [sum_mul]
    apply sum_le_sum
    intro j _
    rw [← mul_sub]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hy j).le (abs_nonneg _)
  linarith only [err,eq,he]

private theorem radius (s : Finset G) (ε : G → ℝ) (h : ∀ g, 0 < ε g) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ g ∈ s, δ ≤ ε g := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert g s _ ih =>
    obtain ⟨δ,hd,hδ⟩ := ih
    refine ⟨min δ (ε g), lt_min hd (h g), fun t ht => ?_⟩
    rcases mem_insert.mp ht with rfl | ht
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hδ t ht)

/-- A finite cover of rational solutions by intersections of closed real
halfspaces also covers every real solution of the same rational system. -/
theorem dense_cover [Fintype I] [Fintype G]
    (A : I → J → ℚ) (c : I → ℚ) (U : G → L → J → ℝ) (b : G → L → ℝ)
    (cov : ∀ y : J → ℚ, (∀ i, c i ≤ ∑ j, A i j * y j) →
      ∃ g, ∀ l, b g l ≤ ∑ j, U g l j * (y j : ℝ))
    (x : J → ℝ) (hx : ∀ i, (c i : ℝ) ≤ ∑ j, (A i j : ℝ) * x j) :
    ∃ g, ∀ l, b g l ≤ ∑ j, U g l j * x j := by
  classical
  by_contra missing
  have bad (g : G) : ∃ l, ∑ j, U g l j * x j < b g l := by
    by_contra h
    exact missing ⟨g,fun l => le_of_not_gt fun gt => h ⟨l,gt⟩⟩
  choose l hl using bad
  choose ε he stable using fun g => stable_failure (U g (l g)) x (b g (l g)) (hl g)
  obtain ⟨δ,hd,bound⟩ := radius univ ε he
  obtain ⟨y,realized,near⟩ := dense_rows A c x hx δ hd
  obtain ⟨g,win⟩ := cov y realized
  exact (stable g (fun j => y j) (fun j =>
    (near j).trans_le (bound g (mem_univ g)))).not_ge (win (l g))

end SLC.Paper
