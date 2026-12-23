import SLC.Paper.RegularSignsAvoid
import SLC.Paper.RegularSignsLeading
import SLC.Paper.RegularSignsCovers

/-!
# Rational rounding of the free part in Appendix A.4

For any finite collection of composed polynomial rows, the same rational
input approximates the given real input plus a small geometric direction.
The summable error estimate below is uniform across time.
-/

namespace SLC.RegularSigns
open Finset Covers

variable {L d : ℕ} {ε : ℝ}

def window (G : Fin L → Fin d → ℝ) (x : ℕ → Point ℝ d) (n : ℕ) : ℝ :=
  ∑ i, ∑ j, G i j * x (n+i.val) j

def mass (G : Fin L → Fin d → ℝ) := ∑ i, ∑ j, |G i j|

theorem window_abs (G : Fin L → Fin d → ℝ) (x : ℕ → Point ℝ d) (n : ℕ)
    (B : ℝ) (bound : ∀ t ≥ n, ∀ j, |x t j| ≤ B) : |window G x n| ≤ mass G * B := by
  unfold window mass
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (bound _ (Nat.le_add_right _ _) j) (abs_nonneg _)

/-- Coordinatewise rational approximation after adding the same direction
at scale εⁿ. -/
theorem round_input (f : ℕ → Point ℝ d) (he : 0 < ε) (v : Point ℝ d) :
    ∃ b : ℕ → Point ℚ d, ∀ n j, |lift b n j - f n j - ε^n * v j| ≤ (ε^2)^n := by
  have each (n : ℕ) (j : Fin d) :
      ∃ q : ℚ, |(q : ℝ) - f n j - ε^n * v j| ≤ (ε^2)^n := by
    obtain ⟨q,hq,h⟩ := exists_rat_btwn (lt_add_of_pos_right (f n j + ε^n * v j)
      (pow_pos (pow_pos he 2) n))
    refine ⟨q,?_⟩
    rw [sub_sub,abs_of_pos (sub_pos.mpr hq)]
    exact (sub_lt_iff_lt_add'.mpr h).le
  choose b ok using each
  exact ⟨b,ok⟩

theorem window_change (G : Fin L → Fin d → ℝ) (b : ℕ → Point ℚ d) (f : ℕ → Point ℝ d)
    (v : Point ℝ d) (ε : ℝ) (n : ℕ) :
    window G (lift b) n - window G f n - value G ε v * ε^n =
      window G (fun t j => lift b t j - f t j - ε^t * v j) n := by
  simp only [window,value,sum_mul,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring

/-- The constant in the uniform remainder bound is the sum of absolute
values of the entries of the composed row GF. -/
theorem round_windows (f : ℕ → Point ℝ d) (he : 0 < ε) (h1 : ε < 1) (v : Point ℝ d) :
    ∃ b : ℕ → Point ℚ d, ∀ (L : ℕ) (G : Fin L → Fin d → ℝ) (n : ℕ),
      |window G (lift b) n - window G f n - value G ε v * ε^n| ≤ mass G * (ε^2)^n := by
  obtain ⟨b,ok⟩ := round_input f he v
  refine ⟨b,fun L G n => ?_⟩
  rw [window_change]
  refine window_abs G _ _ _ fun t ht j => (ok _ _).trans ?_
  exact pow_le_pow_of_le_one (pow_pos he 2).le (pow_le_one₀ he.le h1.le) ht

/-- The pure exponential perturbation is minor at every original rate. -/
private theorem change_minor {r c C : ℝ} {k : ℕ} {g : ℕ → ℝ}
    (he : 0 < ε) (h1 : ε < 1) (hr : ε < r)
    (bound : ∀ n, |g n - c * ε^n| ≤ C * (ε^2)^n) : Minor r k g := by
  have sq : ε^2 < ε := by rw [sq]; exact mul_lt_of_lt_one_right he h1
  have low : Minor r k (fun n => g n - c * ε^n) :=
    Minor.of_bound (pow_pos he 2) (.inl (sq.trans hr) : Earlier (ε^2) 0 r k) C 0
      fun n _ => by simpa only [monomial,pow_zero,mul_one] using bound n
  have main := Minor.coeff he (.inl hr : Earlier ε 0 r k) c
  simpa only [monomial,pow_zero,mul_one,sub_add_cancel] using low.add main

theorem Minor.neg {r : ℝ} {k : ℕ} {g : ℕ → ℝ} (h : Minor r k g) :
    Minor r k (fun n => -g n) := by
  intro δ hp
  obtain ⟨N,hN⟩ := h δ hp
  exact ⟨N,fun n hn => by rw [abs_neg]; exact hN n hn⟩

/-- Three possible responses of a test, including an identically zero row. -/
def Controlled (r : ℝ) (k : ℕ) (x : ℕ → ℝ) : Prop :=
  Margin r k x ∨ Margin r k (fun n => -x n) ∨ ∀ n, x n = 0

private theorem after_zero {c C : ℝ} {g : ℕ → ℝ} (he : 0 < ε) (h1 : ε < 1)
    (bound : ∀ n, |g n - c * ε^n| ≤ C * (ε^2)^n) (zero : c = 0 → ∀ n, g n = 0) :
    Stable g := by
  by_cases h : c = 0
  · exact ⟨0,.inr (.inl (fun n _ => zero h n))⟩
  have sq : ε^2 < ε := by rw [sq]; exact mul_lt_of_lt_one_right he h1
  have lead : Leading ε 0 c g :=
    Minor.of_bound (pow_pos he 2) (.inl sq : Earlier (ε^2) 0 ε 0) C 0
      fun n _ => by simpa only [monomial,pow_zero,mul_one] using bound n
  rcases (show c ≠ 0 from h).lt_or_gt with neg|pos
  · obtain ⟨N,hN⟩ := (lead.neg.positive (neg_pos.mpr neg)).positive he
    exact ⟨N,.inr (.inr fun n hn => neg_pos.mp (hN n hn))⟩
  obtain ⟨N,hN⟩ := (lead.positive pos).positive he
  exact ⟨N,.inl hN⟩

/-- The fixed part t can contain trace contributions. No regularity of
their individual summands is needed once the leading margins are known.
One rational assignment b handles all rows at once, and preserves the
margin scale on every originally positive row. -/
theorem round_family {I : Type} [Fintype I] (G : I → Fin L → Fin d → ℝ)
    (t : I → ℕ → ℝ) (r : I → ℝ) (k : I → ℕ) (f : ℕ → Point ℝ d)
    (hr : ∀ i, 0 < r i)
    (good : ∀ i, Controlled (r i) (k i) (fun n => t i n + window (G i) f n)) :
    ∃ b : ℕ → Point ℚ d, ∀ i,
      Stable (fun n => t i n + window (G i) (lift b) n) ∧
      (Margin (r i) (k i) (fun n => t i n + window (G i) f n) →
        Margin (r i) (k i) (fun n => t i n + window (G i) (lift b) n)) ∧
      (Margin (r i) (k i) (fun n => -(t i n + window (G i) f n)) →
        Margin (r i) (k i) (fun n => -(t i n + window (G i) (lift b) n))) := by
  obtain ⟨ε,v,he,h1,avoid⟩ := avoid_rows G r hr
  obtain ⟨b,bnd⟩ := round_windows f he h1 (fun j => v j)
  refine ⟨b,fun i => ?_⟩
  let u (n : ℕ) := t i n + window (G i) f n
  let w (n : ℕ) := t i n + window (G i) (lift b) n
  let g (n : ℕ) := window (G i) (lift b) n - window (G i) f n
  have eq : w = fun n => u n + g n := by funext n; unfold u w g; ring
  have neg : (fun n => -w n) = fun n => -u n + -g n := by rw [eq]; simp only [neg_add]
  have small : Minor (r i) (k i) g := change_minor he h1 (avoid i).1 (bnd L (G i))
  have pos : Margin (r i) (k i) u → Margin (r i) (k i) w :=
    fun h => by rw [eq]; exact h.add_minor small
  have minus : Margin (r i) (k i) (fun n => -u n) → Margin (r i) (k i) (fun n => -w n) :=
    fun h => by rw [neg]; exact h.add_minor small.neg
  refine ⟨?_,pos,minus⟩
  change Stable w
  rcases good i with hp|hn|hz
  · obtain ⟨N,hN⟩ := (pos hp).positive (hr i)
    exact ⟨N,.inl hN⟩
  · obtain ⟨N,hN⟩ := (minus hn).positive (hr i)
    exact ⟨N,.inr (.inr fun n ht => neg_pos.mp (hN n ht))⟩
  have zero : w = g := by rw [eq]; funext n; simp only [u,hz,zero_add]
  rw [zero]
  refine after_zero he h1 (bnd L (G i)) (fun h n => ?_)
  have a : G i = 0 := Classical.byContradiction fun ne => (avoid i).2 ne h
  simp [g,a,window]

end SLC.RegularSigns
