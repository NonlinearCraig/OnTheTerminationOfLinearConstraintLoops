import SLC.Paper.UniformFixed
import Mathlib.Tactic.FieldSimp

/-! The formal derivative test of Lemma 25 is the numerator of the
actual real difference-quotient limit at every nonsingular point. -/

namespace SLC.Uniform
open Polynomial Filter Topology
open PencilBasis (liftQ)
noncomputable section

private theorem real_limit (p q : ℝ[X]) (a : ℝ) (ha : q.eval a ≠ 0)
    {l : Filter ℝ} (hl : l ≤ 𝓝 a) (ne : ∀ᶠ x in l, x ≠ a) :
    Tendsto (fun x => (p.eval x / q.eval x - p.eval a / q.eval a) / (x-a)) l
      (𝓝 ((p.derivative.eval a * q.eval a - q.derivative.eval a * p.eval a) /
        (q.eval a)^2)) := by
  let z := p * C (q.eval a) - q * C (p.eval a)
  have root : IsRoot z a := by simp [IsRoot,z,mul_comm]
  obtain ⟨w,hw⟩ := dvd_iff_isRoot.mpr root
  have e (x : ℝ) :
      p.eval x * q.eval a - q.eval x * p.eval a = (x-a) * w.eval x := by
    simpa [z] using congrArg (Polynomial.eval x) hw
  have slope : p.derivative.eval a * q.eval a - q.derivative.eval a * p.eval a = w.eval a := by
    have he := congrArg (Polynomial.eval a) (congrArg derivative hw)
    simpa [z,derivative_mul] using he
  have tq : Tendsto (fun x => q.eval x) l (𝓝 (q.eval a)) :=
    q.continuous.continuousAt.tendsto.mono_left hl
  have tw : Tendsto (fun x => w.eval x) l (𝓝 (w.eval a)) :=
    w.continuous.continuousAt.tendsto.mono_left hl
  rw [slope,sq]
  apply (tw.div (tq.mul tendsto_const_nhds) (mul_ne_zero ha ha)).congr'
  filter_upwards [ne,tq.eventually_ne ha] with x hx hq
  simp only [Pi.div_apply]
  rw [div_sub_div _ _ hq ha,e]
  have hn := sub_ne_zero.mpr hx
  field_simp

private def realPoly (p : ℤ[X]) := (liftQ p).map (Rat.castHom ℝ)

private theorem real_eval (p : ℤ[X]) (a : ℝ) : (realPoly p).eval a = atReal a p :=
  eval_map _ _

private theorem real_deriv (p : ℤ[X]) (a : ℝ) :
    (realPoly p).derivative.eval a = atReal a p.derivative := by
  rw [← real_eval,realPoly,realPoly,derivative_map]
  rw [show (liftQ p).derivative = liftQ p.derivative from derivative_map p (Int.castRingHom ℚ)]

theorem derivative_limit (p q : ℤ[X]) (a : ℝ) (ha : atReal a q ≠ 0)
    {l : Filter ℝ} (hl : l ≤ 𝓝 a) (ne : ∀ᶠ x in l, x ≠ a) :
    Tendsto (fun x => (atReal x p / atReal x q - atReal a p / atReal a q) / (x-a)) l
      (𝓝 (atReal a (critical p q) / (atReal a q)^2)) := by
  have h := real_limit (realPoly p) (realPoly q) a (by rwa [real_eval]) hl ne
  simpa only [real_eval,real_deriv,critical,comparePoly,map_sub,map_mul] using h

theorem critical_of_local_min (p q : ℤ[X]) (a : ℝ) (ha : atReal a q ≠ 0)
    (h : ∀ᶠ x in 𝓝 a, atReal a p / atReal a q ≤ atReal x p / atReal x q) :
    atReal a (critical p q) = 0 := by
  have left : ∀ᶠ x in 𝓝[<] a, x < a := self_mem_nhdsWithin
  have right : ∀ᶠ x in 𝓝[>] a, a < x := self_mem_nhdsWithin
  have tl := derivative_limit p q a ha nhdsWithin_le_nhds (left.mono fun _ hx => hx.ne)
  have tr := derivative_limit p q a ha nhdsWithin_le_nhds (right.mono fun _ hx => hx.ne')
  suffices e : atReal a (critical p q) / (atReal a q)^2 = 0 from
    (div_eq_zero_iff.mp e).resolve_right (pow_ne_zero _ ha)
  apply le_antisymm
  · apply le_of_tendsto tl
    filter_upwards [left,h.filter_mono nhdsWithin_le_nhds] with x hx he
    exact div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he) (sub_nonpos.mpr hx.le)
  · apply ge_of_tendsto tr
    filter_upwards [right,h.filter_mono nhdsWithin_le_nhds] with x hx he
    exact div_nonneg (sub_nonneg.mpr he) (sub_nonneg.mpr hx.le)

end
end SLC.Uniform
