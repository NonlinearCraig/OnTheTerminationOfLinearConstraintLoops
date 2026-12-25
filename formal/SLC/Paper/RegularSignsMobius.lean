import SLC.Paper.RegularSignsMobiusRows
import SLC.Paper.RegularSignsMobiusSelect

/-! # The inverse Möbius change of rates in Lemma 65 -/

open Polynomial

namespace SLC.RegularSigns.Shift
open Finset
noncomputable section

namespace Mobius

variable {η β μ : ℝ} {I L : Type} [Fintype L] {t : Finset ℝ}

private theorem block_kernel {Q : I → L → ℝ[X]} {u : L → Seq} {b : ℕ}
    (he : 0 < η) (hb : 0 < β) (hp : 0 < μ)
    (deg : ∀ i j, (Q i j).natDegree ≤ b) (hu : ∀ j, Block μ (u j))
    (eq : Kernel (fun i j => warp η β b (Q i j)) u) :
    ∃ y : L → Seq, Kernel Q y ∧ (∀ j, Block (rate η β μ) (y j)) ∧
      ∀ j, (u j = 0 ∧ y j = 0) ∨
        (Margin μ 0 (u j) ∧ Margin (rate η β μ) 0 (y j)) ∨
        (Margin μ 0 (-u j) ∧ Margin (rate η β μ) 0 (-y j)) := by
  have finite (j : L) : ∃ m, Killed μ m (u j) := hu j
  choose n kill using finite
  let m := ∑ j, n j
  have all (j : L) : Killed μ m (u j) :=
    (kill j).mono (single_le_sum (fun i _ => Nat.zero_le (n i)) (mem_univ j))
  obtain ⟨g,inv⟩ := inverse he hb hp m
  have signs (j : L) := classify he hb hp inv le_rfl (all j)
  refine ⟨fun j => psi g (u j),recover_kernel deg inv all eq,fun j => (signs j).1,fun j => ?_⟩
  rcases (signs j).2 with zero|other
  · exact .inl ⟨zero,by simp only [zero,map_zero]⟩
  exact .inr other

omit [Fintype L] in
private theorem image_family (he : 0 < η) (hb : 0 < β)
    (pos : ∀ a ∈ t, 0 < a) (u : ℝ → L → Seq)
    (hu : ∀ a ∈ t, ∀ j, Block (rate η β a) (u a j)) :
    Family (t.image (rate η β)) (∑ a ∈ t, u a) := by
  let pre (s : ℝ) := η * s / (1-β*s)
  have left (a : ℝ) (ha : a ∈ t) : pre (rate η β a) = a := by
    have p := pos a ha
    apply (div_eq_iff (rate_gap he hb p).ne').mpr
    have h : rate η β a * (η + β*a) = a := div_mul_cancel₀ _ (add_pos he (mul_pos hb p)).ne'
    linarith only [h]
  have inj : Set.InjOn (rate η β) (↑t : Set ℝ) := by
    intro a ha b hb e
    exact (left a ha).symm.trans ((congrArg pre e).trans (left b hb))
  refine ⟨fun s => u (pre s),fun s hs j => ?_,?_⟩
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    simp only [left a ha]
    exact hu a ha j
  rw [sum_image inj]
  exact sum_congr rfl fun a ha => by rw [left a ha]

end Mobius

open Mobius

/-- Transform a regular solution of the denominator-cleared equations
back to the original system. Every rate is strictly below 1/β.
Divergent coordinates retain a margin at rate at least one when the
change of rate fixes one. -/
theorem unwarp {I L : Type} [Fintype L] {Q : I → L → ℝ[X]} {v u : L → Seq}
    {η β : ℝ} {b : ℕ} {t : Finset ℝ} (he : 0 < η) (hb : 0 < β)
    (deg : ∀ i j, (Q i j).natDegree ≤ b)
    (div : ∀ j, ¬ RegularSigns.Polynomial.BoundedSum (v j) →
      η + β = 1 ∧ ¬ RegularSigns.Polynomial.BoundedSum (u j))
    (w : Witness (fun i j => warp η β b (Q i j)) u t) :
    ∃ s, Witness Q v s ∧ (∀ a ∈ s, a < β⁻¹) := by
  classical
  obtain ⟨card,pos,z,⟨x,hx,rfl⟩,eq,sel⟩ := w
  choose! y hy blocks same using fun a ha => block_kernel he hb (pos a ha) deg (hx a ha)
    (separate_rows _ t x hx eq a ha)
  refine ⟨t.image (rate η β),⟨card_image_le.trans card,?_,∑ a ∈ t, y a,
    image_family he hb pos y blocks,?_,fun j => ?_⟩,?_⟩
  · intro s hs
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
    exact rate_pos he hb (pos a ha)
  · intro i
    rw [rows_sum]
    exact sum_eq_zero fun a ha => hy a ha i
  · obtain ⟨μ,mem,margin,large⟩ := sel j
    rw [Finset.sum_apply] at margin
    obtain ⟨a,ha,le,good⟩ := transfer_margin he hb (x := fun a => x a j)
      (y := fun a => y a j) pos (fun a h => hx a h j) (fun a h => blocks a h j)
      (fun a h => same a h j) mem margin
    refine ⟨_,mem_image_of_mem (rate η β) ha,?_,fun h => ?_⟩
    · rw [Finset.sum_apply]
      exact good
    exact rate_one he hb (div _ h).1 ((large (div _ h).2).trans le)
  intro s hs
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hs
  exact rate_cap he hb (pos a ha)

end
end SLC.RegularSigns.Shift
