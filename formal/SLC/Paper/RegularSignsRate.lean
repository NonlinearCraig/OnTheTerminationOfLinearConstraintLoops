import SLC.Paper.RegularSignsGrowth
import Mathlib.Algebra.BigOperators.Pi

/-!
# Critical rates for nonnegative windows (Lemma 65)

A rate is critical when all strictly larger geometric bounds hold and
all strictly smaller positive ones fail. This formulation avoids taking
roots at zero and treats arbitrarily fast and arbitrarily slow growth
as separate cases.
-/

namespace SLC.RegularSigns.Rate
open Finset

variable {D : ℕ} {r s : ℝ} {u : ℕ → ℝ}

def Bound (u : ℕ → ℝ) (s : ℝ) : Prop := ∃ C : ℝ, 0 ≤ C ∧ ∀ n, u n ≤ C * s^n

def Critical (u : ℕ → ℝ) (r : ℝ) : Prop :=
  0 < r ∧ (∀ s, r < s → Bound u s) ∧ (∀ s, 0 < s → s < r → ¬ Bound u s)

theorem Bound.mono (h : Bound u r) (hr : 0 < r) (le : r ≤ s) : Bound u s := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,fun n => (h n).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr.le le n) hC)⟩

theorem trichotomy (u : ℕ → ℝ) :
    (∀ s, 0 < s → Bound u s) ∨ (∃ r, Critical u r) ∨ (∀ s, 0 < s → ¬ Bound u s) := by
  let S := {s : ℝ | 0 < s ∧ Bound u s}
  by_cases ne : S.Nonempty
  · have lb : (0 : ℝ) ∈ lowerBounds S := fun _ h => h.1.le
    have pos : 0 ≤ sInf S := le_csInf ne lb
    have upper (s : ℝ) (hs : sInf S < s) : Bound u s := by
      by_contra no
      exact hs.not_ge (le_csInf ne fun r hr =>
        le_of_not_gt fun lt => no (Bound.mono hr.2 hr.1 lt.le))
    rcases pos.eq_or_lt with eq|lt
    · exact .inl fun s hs => upper s (eq ▸ hs)
    refine .inr (.inl ⟨sInf S,lt,upper,fun s hs h b => ?_⟩)
    exact h.not_ge (csInf_le ⟨0,lb⟩ (show s ∈ S from ⟨hs,b⟩))
  exact .inr (.inr (fun s hs b => ne ⟨s,hs,b⟩))

theorem Critical.normalized (h : Critical u r) :
    Critical (fun n => r⁻¹ ^ n * u n) 1 := by
  refine ⟨zero_lt_one,fun s hs => ?_,fun s hs lt b => ?_⟩
  · obtain ⟨C,hC,b⟩ := h.2.1 (r*s) (lt_mul_of_one_lt_right h.1 hs)
    refine ⟨C,hC,fun n => ?_⟩
    calc
      _ ≤ r⁻¹ ^ n * (C * (r*s)^n) :=
        mul_le_mul_of_nonneg_left (b n) (pow_pos (inv_pos.mpr h.1) _).le
      _ = C * s^n := by
        rw [mul_pow,mul_left_comm,← mul_assoc (r⁻¹ ^ n),← mul_pow,inv_mul_cancel₀ h.1.ne',
          one_pow,one_mul]
  · obtain ⟨C,hC,g⟩ := b
    apply h.2.2 (r*s) (mul_pos h.1 hs) (mul_lt_of_lt_one_right h.1 lt)
    refine ⟨C,hC,fun n => ?_⟩
    have p : r⁻¹ ^ n * u n ≤ C * s^n := g n
    rw [inv_pow,inv_mul_le_iff₀ (pow_pos h.1 n)] at p
    rw [mul_pow,mul_left_comm]
    exact p

noncomputable def mass (D : ℕ) : (Fin D → ℝ) →ₗ[ℝ] ℝ := Chain.row (fun _ => 1)

theorem mass_apply (x : Fin D → ℝ) : mass D x = ∑ j, x j := by
  simp [mass,Chain.row_apply]

theorem mass_nonneg {x : Fin D → ℝ} (nn : ∀ j, 0 ≤ x j) : 0 ≤ mass D x := by
  rw [mass_apply]
  exact sum_nonneg fun j _ => nn j

theorem component_le {x : Fin D → ℝ} (nn : ∀ j, 0 ≤ x j) (j : Fin D) : x j ≤ mass D x := by
  rw [mass_apply]
  exact single_le_sum (fun i _ => nn i) (mem_univ j)

/-- A finite coefficient bound for a linear functional on the positive orthant. -/
theorem functional_bound (f : (Fin D → ℝ) →ₗ[ℝ] ℝ) :
    ∃ C : ℝ, 1 < C ∧ ∀ x, (∀ j, 0 ≤ x j) → |f x| ≤ C * mass D x := by
  let e (i j : Fin D) : ℝ := if i = j then 1 else 0
  let C := ∑ i, |f (e i)|
  have cn : 0 ≤ C := sum_nonneg fun i _ => abs_nonneg _
  refine ⟨C+2,by linarith only [cn],fun x nn => ?_⟩
  have basis : x = ∑ i, x i • e i := by funext j; simp [e,sum_apply,mul_ite]
  have eval : f x = ∑ i, x i * f (e i) := by
    conv => lhs; rw [basis]
    simp only [map_sum,map_smul,smul_eq_mul]
  rw [eval]
  calc
    _ ≤ ∑ i, |x i * f (e i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, |f (e i)| * mass D x := by
      refine sum_le_sum fun i _ => ?_
      rw [abs_mul,abs_of_nonneg (nn i),mul_comm]
      exact mul_le_mul_of_nonneg_left (component_le nn i) (abs_nonneg _)
    _ = C * mass D x := (sum_mul _ _ _).symm
    _ ≤ (C+2) * mass D x :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_two) (mass_nonneg nn)

theorem Critical.subexponential {x : ℕ → Fin D → ℝ}
    (h : Critical (fun n => mass D (x n)) 1) (nn : ∀ n j, 0 ≤ x n j) :
    Polynomial.Subexponential x := by
  intro f R hr
  obtain ⟨s,hs,hR⟩ := exists_between hr
  obtain ⟨C,_,b⟩ := h.2.1 s hs
  obtain ⟨B,hB,g⟩ := functional_bound f
  apply Minor.of_bound (zero_lt_one.trans hs) (.inl hR : Earlier s 0 R 0) (B*C) 0
  intro n _
  rw [monomial,pow_zero,mul_one,mul_assoc]
  exact (g _ (nn n)).trans (mul_le_mul_of_nonneg_left (b n) (zero_le_one.trans hB.le))

end SLC.RegularSigns.Rate
