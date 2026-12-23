import SLC.Paper.BoundedGraphHard

/-!
# Coefficient bounds and the two bounded reductions

All entries are bounded by 8 (b+1)^2 times the radius. The number
of columns and rows in the simulation is independent of the tape
width, as are the additive dimension bounds for the isolated loop.
-/

namespace SLC.BoundedGraph.Tape

open Finset

variable {Q b s d r : ℕ}

private def Probe (x : Vector Q b) : Prop :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ total x ≤ 1

private theorem zero_probe : Probe (0 : Vector Q b) := by simp [Probe,total]

private theorem unit_probe (σ : Col Q b ≃ Fin d) (j : Fin d) :
    Probe (read σ (Rows.unitVec j)) := by
  constructor
  · intro i
    simp only [read,Rows.unitVec]
    split <;> omega
  · obtain ⟨c,rfl⟩ := σ.surjective j
    cases c <;> simp [total,read,Rows.unitVec]

private theorem value_le {x : Vector Q b} (h : Probe x)
    (f : Key Q b → ℕ) (hf : ∀ i, f i ≤ radius Q b s) :
    |value f x| ≤ (radius Q b s : ℤ) := by
  have nn : 0 ≤ value f x :=
    sum_nonneg (fun i _ => mul_nonneg (Int.natCast_nonneg _) (h.1 _).1)
  rw [abs_of_nonneg nn]
  calc
    _ ≤ ∑ i, (radius Q b s : ℤ) * x (.sel i) :=
      sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hf i) (h.1 _).1)
    _ = (radius Q b s : ℤ) * total x := by rw [total,mul_sum]
    _ ≤ _ := mul_le_of_le_one_right (Int.natCast_nonneg _) h.2

private theorem probe_le {x : Vector Q b} (h : Probe x) (j : Col Q b) :
    |x j| ≤ (radius Q b s : ℤ) := by
  rw [abs_le]
  have := h.1 j
  unfold radius
  omega

private theorem observe_le {x : Vector Q b} (h : Probe x) (j : Option Field) :
    |observe x j| ≤ limit Q b s := by
  unfold limit
  apply grow
  rcases j with _|(_|_|_|_) <;> simp only [observe]
  · exact grow b (probe_le h _)
  · apply grow; apply value_le h; intro i; have := i.1.isLt; unfold radius; omega
  · apply grow; apply value_le h; intro i; have := i.2.1.isLt; unfold radius; omega
  · apply scaled _ (probe_le h _)
    apply value_le h; intro i; have := i.2.2.1.isLt; unfold radius; omega
  · apply scaled _ (probe_le h _)
    apply value_le h; intro i; have := i.2.2.2.isLt; unfold radius; omega

theorem big_enough (Q b s : ℕ) : (radius Q b s : ℤ) ≤ relax Q b s := by
  have h₁ := grow b (le_refl |(radius Q b s : ℤ)|)
  have h₂ := grow b h₁
  rw [abs_of_nonneg (Int.natCast_nonneg _)] at h₂
  unfold relax
  linarith only [h₂,Int.natCast_nonneg (radius Q b s)]

variable (M : Machine Q b) (init : Config Q b s)

private theorem gate_le {x y : Vector Q b} (h : Probe x) (g : Probe y)
    (k : Key Q b) (j : Option Field) :
    |observe y j - target M init k x j| ≤ relax Q b s := by
  apply (abs_sub _ _).trans
  have eq : relax Q b s = limit Q b s + limit Q b s := by
    unfold relax limit
    ring
  rw [eq]
  refine add_le_add (observe_le g j)
    (target_bound M init x k j (probe_le h _) (probe_le h _) ?_)
  rw [abs_le]
  have := h.1 .time
  unfold radius
  omega

private theorem slack_le {x y : Vector Q b} (h : Probe x) (g : Probe y) (j : Row Q b) :
    |slack M init x y j| ≤ 2*relax Q b s := by
  have big := big_enough Q b s
  have pos : (1 : ℤ) ≤ radius Q b s := by unfold radius; omega
  have hp (e : Bool) : Probe (side e x y) := by cases e; exact h; exact g
  cases j with
  | box e upper i =>
    have lo : -1 ≤ top s i := by cases i <;> simp only [top] <;> omega
    have hi := bounded_top (s := s) i
    have pair := (hp e).1 i
    cases upper <;> rw [slack,abs_le] <;> omega
  | count e neg =>
    have up := (hp e).2
    have low : 0 ≤ total (side e x y) := sum_nonneg (fun i _ => ((hp e).1 _).1)
    cases neg <;> simp only [slack,sign,Bool.false_eq_true,if_true,if_false,abs_le] <;> omega
  | transition neg k f =>
    have gate := gate_le M init h g k f
    have on := h.1 (.sel k)
    have bit : x (.sel k) = 0 ∨ x (.sel k) = 1 := by omega
    rw [abs_le] at gate
    rcases bit with bit|bit <;> cases neg <;>
      simp only [slack,bit,sign,Bool.false_eq_true,if_false,if_true,sub_self,sub_zero,
        mul_zero,mul_one,abs_le] <;> omega

theorem height (σ : Col Q b ≃ Fin d) (τ : Row Q b ≃ Fin r) :
    Isolation.Height (rows M init σ τ) (4*relax Q b s) := by
  intro i
  have z := slack_le M init zero_probe zero_probe (τ.symm i)
  refine ⟨?_,fun j => ?_⟩
  · simp only [rows,abs_neg]
    have := (abs_nonneg _).trans z
    omega
  · have e := slack_le M init (unit_probe σ j) zero_probe (τ.symm i)
    have f := slack_le M init zero_probe (unit_probe σ j) (τ.symm i)
    rw [abs_le] at z e f
    simp only [Rows.A,Rows.B,rows,form,AddMonoidHom.mk'_apply,abs_le]
    have eq : read σ 0 = 0 := rfl
    rw [eq]
    omega

end SLC.BoundedGraph.Tape
