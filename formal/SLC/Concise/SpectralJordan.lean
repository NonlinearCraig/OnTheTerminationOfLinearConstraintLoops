import SLC.Concise.SpectralExpansion
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Data.Nat.Choose.Sum

/-!
# The leading eigenvalue of a guard row

We derive the full binomial expansion from a decomposition of the
initial vector into generalized eigenvectors. The ambient vector space
need not be finite-dimensional. The exponent n gives a simultaneous
nilpotence bound on these components.
-/

noncomputable section

open Filter Finset Topology

namespace SLC.Spectral

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (T : Module.End ℂ V) (G : V →ₗ[ℂ] ℂ)

/-- The nilpotent operator on the generalized eigenspace at u. -/
def shift (u : ℂ) : Module.End ℂ V := T - u • (1 : Module.End ℂ V)

/-- Unscaled Jordan coefficient of a guard row. The vector `p u` is the
component of the starting vector at u. -/
def rowCoeff (p : ℂ → V) (u : ℂ) (d : ℕ) : ℂ := G ((shift T u ^ d) (p u))

variable {s : Finset ℂ} {p : ℂ → V} {u : ℂ} {n k : ℕ} {x v : V} {r : ℝ}
  {slack : ℕ → ℝ} {e : ℕ → ℂ}

/-- Binomial theorem for one generalized eigenvector, also valid for u = 0. -/
theorem single_block (hx : (shift T u ^ n) x = 0) (t : ℕ) :
    G ((T ^ t) x) =
      ∑ d ∈ range n, jordanTerm u d (G ((shift T u ^ d) x)) t := by
  have hc : Commute (shift T u) (u • (1 : Module.End ℂ V)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact (Algebra.commutes u _).symm
  have hb := hc.add_pow t
  rw [show shift T u + u • (1 : Module.End ℂ V) = T from sub_add_cancel _ _] at hb
  rw [hb, LinearMap.sum_apply, map_sum]
  trans ∑ d ∈ range (t+1), jordanTerm u d (G ((shift T u ^ d) x)) t
  · refine sum_congr rfl (fun d _ => ?_)
    simp only [jordanTerm, smul_pow, one_pow, Module.End.mul_apply,
      Module.End.natCast_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_smul, map_nsmul, smul_eq_mul, nsmul_eq_mul]
    ring
  rcases le_total (t+1) n with h | h
  · refine sum_subset (range_mono h) (fun d _ hd => ?_)
    have htd : t < d := Nat.le_of_not_gt (mt mem_range.mpr hd)
    rw [jordanTerm, Nat.choose_eq_zero_of_lt htd, Nat.cast_zero, zero_mul, zero_mul]
  · symm
    refine sum_subset (range_mono h) (fun d _ hd => ?_)
    have hnd : n ≤ d := Nat.le_of_not_gt (mt mem_range.mpr hd)
    rw [jordanTerm, Module.End.pow_map_zero_of_le hnd hx, map_zero, mul_zero]

/-- Equation `eq:br-exp`, derived directly from the generalized
eigenspace decomposition. -/
theorem row_expansion (hv : v = ∑ u ∈ s, p u)
    (hnil : ∀ u ∈ s, (shift T u ^ n) (p u) = 0) (t : ℕ) :
    G ((T ^ t) v) = ∑ u ∈ s, ∑ d ∈ range n, jordanTerm u d (rowCoeff T G p u d) t := by
  rw [hv, map_sum, map_sum]
  exact sum_congr rfl (fun u hu => single_block T G (hnil u hu) t)

/-- A nonzero generalized eigenvector gives a genuine eigenvector. -/
theorem eigenvector_of_component (hx : x ≠ 0) (hn : (shift T u ^ n) x = 0) :
    ∃ y : V, y ≠ 0 ∧ T y = u • y := by
  induction n generalizing x with
  | zero =>
    rw [pow_zero, Module.End.one_apply] at hn
    exact (hx hn).elim
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply] at hn
    by_cases hs : shift T u x = 0
    · rw [shift, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply] at hs
      exact ⟨x, hx, sub_eq_zero.mp hs⟩
    exact ih hs hn

/-- Lemma 72 for a row with a specified leading order (r,k) on the
growing part. The only expansion input is the decomposition `v = ∑ p u`
with its nilpotence bound. The remainder can have arbitrary polynomial
growth. The result includes an actual nonzero eigenvector. -/
theorem lemma72 (hv : v = ∑ u ∈ s, p u)
    (hnil : ∀ u ∈ s, (shift T u ^ n) (p u) = 0)
    (hr : 1 < r) (hk : k < n) (hmax : MaxOrder s n (rowCoeff T G p) r k)
    (hn : ∃ u ∈ s, ‖u‖ = r ∧ rowCoeff T G p u k ≠ 0)
    (hslack : ∀ᶠ t in atTop, (slack t : ℂ) = e t + G ((T ^ t) v))
    (he : ∃ (C : ℝ) (D : ℕ), ∀ᶠ t in atTop, ‖e t‖ ≤ C * (t : ℝ) ^ D)
    (hg : ∀ᶠ t in atTop, 0 ≤ slack t) :
    (r : ℂ) ∈ s ∧ (∃ y : V, y ≠ 0 ∧ T y = (r : ℂ) • y) ∧
    0 < (rowCoeff T G p r k).re ∧ (rowCoeff T G p r k).im = 0 := by
  have hp := positive_of_expansion hr hk hmax hn
    (hslack.mono (fun t ht => ht.trans (congrArg (e t + ·) (row_expansion T G hv hnil t)))) he hg
  have hpr : p (r : ℂ) ≠ 0 := by
    intro hzero
    have ht := hp.2.1
    rw [rowCoeff, hzero, map_zero, map_zero, Complex.zero_re] at ht
    exact lt_irrefl _ ht
  exact ⟨hp.1, eigenvector_of_component T hpr (hnil _ hp.1), hp.2⟩

end SLC.Spectral
