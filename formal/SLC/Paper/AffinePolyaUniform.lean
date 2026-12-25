import SLC.Paper.AffinePolyaCoeff
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Uniform positivity of the deformed homogeneous form

Strict positivity on positive arguments gives positivity in the interior
of the segment. At the endpoints nonvanishing of the leading and constant
coefficients upgrades the inequalities obtained by continuity. Compactness
then gives one interval of permissible step sizes for every mesh point.
-/

namespace SLC.Saturated.Elevation
open Finset Polynomial
noncomputable section

theorem continuous_form (p : ℝ[X]) : Continuous (fun z : ℝ × ℝ => form p z.1 z.2) := by
  have cont (i : ℕ) (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      Continuous (fun z => falling (f z) z.2 i) :=
    continuous_finsetProd _ fun _ _ => hf.sub (continuous_const.mul continuous_snd)
  exact continuous_finsetSum _ fun i _ =>
    (continuous_const.mul (cont i Prod.fst continuous_fst)).mul
      (cont _ (fun z => 1-z.1) (continuous_const.sub continuous_fst))

theorem interior (p : ℝ[X]) {t : ℝ} (lt : t < 1) :
    form p t 0 = p.eval (t/(1-t)) * (1-t)^p.natDegree := by
  have nz := (sub_pos.mpr lt).ne'
  rw [form,eval_eq_sum_range,sum_mul]
  apply sum_congr rfl
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [falling_zero,falling_zero,div_pow,← mul_div_assoc]
  calc
    _ = (p.coeff i * t^i / (1-t)^i) * ((1-t)^i * (1-t)^(p.natDegree-i)) := by
      rw [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ nz)]
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le le]

theorem right_end (p : ℝ[X]) : form p 1 0 = p.leadingCoeff := by
  rw [form,sum_eq_single p.natDegree]
  · simp [falling_zero]
  · intro i hi ne
    have le := mem_range.mp hi
    simp [falling_zero,zero_pow (show p.natDegree-i ≠ 0 by omega)]
  · simp

theorem closed_positive {p : ℝ[X]} (h : ∀ z : ℝ, 0 < z → 0 < p.eval z)
    (hc : p.coeff 0 ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < form p t 0 := by
  have inside {z : ℝ} (hz : z ∈ Set.Ioo (0 : ℝ) 1) : 0 < form p z 0 := by
    have pos := sub_pos.mpr hz.2
    rw [interior p hz.2]
    exact mul_pos (h _ (div_pos hz.1 pos)) (pow_pos pos _)
  have nonneg : 0 ≤ form p t 0 := by
    let g : ℝ → ℝ := (fun z : ℝ × ℝ => form p z.1 z.2) ∘ fun z : ℝ => (z, 0)
    have ct : Continuous g :=
      (continuous_form p).comp (continuous_id.prodMk continuous_const)
    have subset : Set.Ioo (0 : ℝ) 1 ⊆ {z | 0 ≤ g z} := fun _ hz => (inside hz).le
    have cl := closure_minimal subset (isClosed_le continuous_const ct)
    rw [closure_Ioo zero_ne_one] at cl
    exact cl ht
  rcases ht.1.eq_or_lt with eq|lo
  · subst t
    refine lt_of_le_of_ne nonneg ?_
    rw [interior _ zero_lt_one]
    simpa [Polynomial.coeff_zero_eq_eval_zero] using hc.symm
  rcases ht.2.eq_or_lt with eq|hi
  · subst t
    have nz : p ≠ 0 := by intro eq; rw [eq,coeff_zero] at hc; exact hc rfl
    exact lt_of_le_of_ne nonneg (by rw [right_end]; exact (leadingCoeff_ne_zero.mpr nz).symm)
  exact inside ⟨lo,hi⟩

private lemma uniform_of_continuous {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (sub : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < f (t, 0)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℝ, 0 ≤ r → r < δ → 0 < f (t, r) := by
  have op : IsOpen {z : ℝ × ℝ | 0 < f z} := isOpen_lt continuous_const hf
  have sub' : Set.Icc (0 : ℝ) 1 ×ˢ ({(0 : ℝ)} : Set ℝ) ⊆ {z : ℝ × ℝ | 0 < f z} := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    have hs0 : s = 0 := Set.mem_singleton_iff.mp hs
    show 0 < f (t, s)
    rw [hs0]
    exact sub t ht
  obtain ⟨V, W, _, ow, v, w, ok⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton op sub'
  obtain ⟨δ, pos, ball⟩ := Metric.isOpen_iff.mp ow 0 (w (Set.mem_singleton 0))
  refine ⟨δ, pos, fun t ht r hr small => ?_⟩
  have mem : r ∈ Metric.ball (0 : ℝ) δ := by
    rwa [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hr]
  exact ok ⟨v ht, ball mem⟩

theorem uniform {p : ℝ[X]} (h : ∀ z : ℝ, 0 < z → 0 < p.eval z)
    (hc : p.coeff 0 ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ r : ℝ, 0 ≤ r → r < δ → 0 < form p t r :=
  uniform_of_continuous (continuous_form p) (fun _ ht => closed_positive h hc ht)

end
end SLC.Saturated.Elevation
