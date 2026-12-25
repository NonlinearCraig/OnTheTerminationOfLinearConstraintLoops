import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cesàro orthogonality for the leading term of a guard row

For the proof of `lem:br-positive` in `periodic-guards.tex`. The index can be
an eigenvalue or an arbitrary label. The two limit formulas concern
complex-valued waves, with no reality hypothesis.
-/
noncomputable section

open Filter Finset Topology
open scoped ComplexConjugate

namespace SLC.Spectral

variable {ι : Type*}

/-- Mean on the half-open time interval [0,n). -/
def mean (f : ℕ → ℂ) (n : ℕ) : ℂ :=
  (∑ t ∈ range n, f t) / (n : ℂ)

/-- Finite superposition of powers. -/
def wave (s : Finset ι) (z a : ι → ℂ) (t : ℕ) : ℂ :=
  ∑ i ∈ s, a i * z i ^ t

/-- All coefficients at frequency one. -/
def constantTerm (s : Finset ι) (z a : ι → ℂ) : ℂ :=
  ∑ i ∈ s, if z i = 1 then a i else 0

/-- First moment of one unit frequency, including roots of unity. -/
theorem mean_pow {z : ℂ} (hz : ‖z‖ = 1) :
    Tendsto (mean (fun t => z ^ t)) atTop (𝓝 (if z = 1 then 1 else 0)) := by
  split
  next h =>
    subst z
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    simp [mean, hn']
  next h =>
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hinv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hb : Tendsto (fun n : ℕ => (2 / ‖z - 1‖) / (n : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hinv.const_mul (2 / ‖z - 1‖)
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hb
    rw [mean, geom_sum_eq h, norm_div, norm_div, Complex.norm_natCast]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hz, one_pow, norm_one, one_add_one_eq_two]

theorem mean_sum {s : Finset ι} {f : ι → ℕ → ℂ} {c : ι → ℂ}
    (h : ∀ i ∈ s, Tendsto (mean (f i)) atTop (𝓝 (c i))) :
    Tendsto (mean (fun t => ∑ i ∈ s, f i t)) atTop (𝓝 (∑ i ∈ s, c i)) := by
  refine (tendsto_finsetSum s h).congr' (Eventually.of_forall (fun n => ?_))
  simp only [mean, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_comm (s := s) (t := range n)]

variable {s : Finset ι} {z a : ι → ℂ}

/-- The constant Fourier coefficient is the Cesàro mean. -/
theorem mean_wave (a : ι → ℂ) (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    Tendsto (mean (wave s z a)) atTop (𝓝 (constantTerm s z a)) := by
  refine mean_sum (f := fun i t => a i * z i ^ t)
    (c := fun i => if z i = 1 then a i else 0) (fun i hi => ?_)
  have h := (mean_pow (hz i hi)).const_mul (a i)
  unfold mean
  simpa only [mean, ← Finset.mul_sum, ← mul_div_assoc, mul_ite, mul_one, mul_zero] using h

private theorem unit_mul_conj {u : ℂ} (hu : ‖u‖ = 1) :
    u * conj u = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]

private theorem diagonal_term (a : ι → ℂ)
    (hz : ∀ i ∈ s, ‖z i‖ = 1) (hinj : Set.InjOn z ↑s) {i : ι} (hi : i ∈ s) :
    constantTerm s (fun j => z i * conj (z j)) (fun j => a i * conj (a j)) =
      ((‖a i‖ ^ 2 : ℝ) : ℂ) := by
  classical
  unfold constantTerm
  rw [sum_eq_single_of_mem i hi]
  · simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz i hi]
  · intro j hj hne
    apply if_neg
    intro he
    have hdiag := unit_mul_conj (hz j hj)
    have hc : conj (z j) ≠ 0 := by
      intro hc
      rw [hc, mul_zero] at hdiag
      exact zero_ne_one hdiag
    exact hne (hinj hj hi (mul_right_cancel₀ hc (hdiag.trans he.symm)))

private theorem wave_mul_conj (s : Finset ι) (z a : ι → ℂ) (t : ℕ) :
    wave s z a t * conj (wave s z a t) =
    ∑ i ∈ s, wave s (fun j => z i * conj (z j)) (fun j => a i * conj (a j)) t := by
  unfold wave
  rw [Finset.sum_mul]
  simp only [map_sum, map_mul, map_pow, Finset.mul_sum, mul_pow]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ring

/-- Orthogonality of distinct unit frequencies for the second moment. -/
theorem mean_square (a : ι → ℂ) (hz : ∀ i ∈ s, ‖z i‖ = 1) (hinj : Set.InjOn z ↑s) :
    Tendsto (mean (fun t => wave s z a t * conj (wave s z a t))) atTop
      (𝓝 ((∑ i ∈ s, ‖a i‖ ^ 2 : ℝ) : ℂ)) := by
  simp_rw [wave_mul_conj, Complex.ofReal_sum]
  refine mean_sum (f := fun i => wave s (fun j => z i * conj (z j))
    (fun j => a i * conj (a j))) (fun i hi => ?_)
  rw [← diagonal_term a hz hinj hi]
  apply mean_wave
  intro j hj
  rw [norm_mul, Complex.norm_conj, hz i hi, hz j hj, one_mul]

/-- Real Cesàro mean, in the form used by `Filter.Tendsto.cesaro`. -/
def rmean (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ range n, f t

theorem mean_re (f : ℕ → ℂ) (n : ℕ) :
    (mean f n).re = rmean (fun t => (f t).re) n := by
  rw [mean, ← Complex.ofReal_natCast, Complex.div_ofReal_re, Complex.re_sum,
    div_eq_inv_mul, rmean]

theorem mean_im (f : ℕ → ℂ) (n : ℕ) :
    (mean f n).im = rmean (fun t => (f t).im) n := by
  rw [mean, ← Complex.ofReal_natCast, Complex.div_ofReal_im, Complex.im_sum,
    div_eq_inv_mul, rmean]

theorem rmean_wave (a : ι → ℂ) (hz : ∀ i ∈ s, ‖z i‖ = 1) :
    Tendsto (rmean (fun t => (wave s z a t).re)) atTop (𝓝 (constantTerm s z a).re) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp (mean_wave a hz)
  simpa only [Function.comp_def, mean_re] using h

theorem rmean_square (a : ι → ℂ) (hz : ∀ i ∈ s, ‖z i‖ = 1) (hinj : Set.InjOn z ↑s) :
    Tendsto (rmean (fun t => ‖wave s z a t‖ ^ 2)) atTop (𝓝 (∑ i ∈ s, ‖a i‖ ^ 2)) := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp (mean_square a hz hinj)
  simpa only [Function.comp_def, mean_re, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_re] using h

theorem wave_bound (a : ι → ℂ) (hz : ∀ i ∈ s, ‖z i‖ = 1) (t : ℕ) :
    ‖wave s z a t‖ ≤ ∑ i ∈ s, ‖a i‖ := by
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl ?_))
  intro i hi
  rw [norm_mul, norm_pow, hz i hi, one_pow, mul_one]

end SLC.Spectral
