import SLC.Paper.RegularSignsEliminate
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.Choose

/-!
# Separation and lifting of arbitrary finite sets of distinct rates

Operators supported at a different rate act injectively on the given
block. This separates the terms of any zero sum. It allows projection
and lifting without any a priori splitting of the equations by rate.
-/

open Polynomial

namespace SLC.RegularSigns.Shift
open Finset
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {r s : ℝ} {x : Seq}

theorem weighted_difference (r : ℝ) (p : Seq) (m n : ℕ) :
    act ((X-C r)^m) (fun j => r^j * p j) n =
      r^(n+m) * (diff 1)^[m] p n := by
  induction m generalizing n with
  | zero => simp only [pow_zero,act_one,Function.iterate_zero_apply,add_zero]
  | succ m ih =>
    rw [pow_succ',act_mul,act_diff,diff,ih,ih,Function.iterate_succ_apply',diff,
      show n+1+m=n+m+1 by omega,Nat.add_succ,pow_succ]
    ring

theorem of_degree {m : ℕ} {p : Seq} (h : RegularSigns.Polynomial.Degree m p) (r : ℝ) :
    Block r (fun n => r^n * p n) := by
  refine ⟨m+1,?_⟩
  funext n
  rw [weighted_difference,show (diff 1)^[m+1] p = fun _ => 0 from h]
  exact mul_zero _

theorem Block.polynomial (h : Block r x) (hr : r ≠ 0) :
    ∃ (m : ℕ) (p : Seq), RegularSigns.Polynomial.Degree m p ∧ ∀ n, x n = r^n * p n := by
  obtain ⟨m,hm⟩ := h
  let p (n : ℕ) := r⁻¹ ^ n * x n
  have eq : x = fun n => r^n * p n := by
    funext n
    simp only [p,← mul_assoc,← mul_pow,mul_inv_cancel₀ hr,one_pow,one_mul]
  refine ⟨m,p,?_,fun n => congrFun eq n⟩
  have step : act ((X-C r)^(m+1)) x = 0 := by rw [pow_succ',act_mul,hm,map_zero]
  rw [eq] at step
  funext n
  have g : r^(n+(m+1)) * (diff 1)^[m+1] p n = 0 :=
    (weighted_difference r p (m+1) n).symm.trans (congrFun step n)
  exact (mul_eq_zero.mp g).resolve_left (pow_ne_zero _ hr)

theorem Block.inj (h : Block r x) (ne : r ≠ s) (m : ℕ)
    (zero : act ((X-C s)^m) x = 0) : x = 0 := by
  induction m generalizing x with
  | zero => simpa only [pow_zero,act_one] using zero
  | succ m ih =>
    rw [pow_succ,act_mul] at zero
    have z : act (X-C s) x = 0 := ih (h.image _) zero
    have step : act (X-C r) x = (s-r) • x := by
      rw [act_sub,act_const] at z
      rw [act_sub,act_const,sub_eq_zero.mp z,sub_smul]
    have pow (n : ℕ) : act ((X-C r)^n) x = (s-r)^n • x := by
      induction n with
      | zero => rw [pow_zero,act_one,pow_zero,one_smul]
      | succ n ih => rw [pow_succ',act_mul,ih,map_smul,step,smul_smul,pow_succ]
    obtain ⟨n,hn⟩ := h
    rw [pow] at hn
    exact (smul_eq_zero.mp hn).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr ne.symm))

private theorem independent (t : Finset ℝ) (u : ℝ → Seq) (h : Block r x)
    (ne : r ∉ t) (hu : ∀ a ∈ t, Block a (u a)) (eq : x + ∑ a ∈ t, u a = 0) : x = 0 := by
  classical
  induction t using Finset.induction_on generalizing x u with
  | empty => simpa using eq
  | @insert s t hs ih =>
    obtain ⟨m,hm⟩ := hu s (mem_insert_self _ _)
    let p := (X-C s)^m
    have diff : r ≠ s := fun eq => ne (mem_insert.mpr (.inl eq))
    have notin : r ∉ t := fun h => ne (mem_insert_of_mem h)
    apply h.inj diff m
    apply ih (fun a => act p (u a)) (h.image p) notin
      (fun a ha => (hu a (mem_insert_of_mem ha)).image p)
    rw [sum_insert hs] at eq
    have g := congrArg (fun y => act p y) eq
    simpa only [p,map_add,map_sum,map_zero,hm,zero_add] using g

theorem separate (t : Finset ℝ) (u : ℝ → Seq) (hu : ∀ a ∈ t, Block a (u a))
    (eq : ∑ a ∈ t, u a = 0) (r : ℝ) (hr : r ∈ t) : u r = 0 := by
  classical
  exact independent (t.erase r) u (hu _ hr) (notMem_erase _ _)
    (fun _ h => hu _ (mem_of_mem_erase h)) (by rw [add_sum_erase _ _ hr,eq])

def Family (t : Finset ℝ) (x : J → Seq) : Prop :=
  ∃ u : ℝ → J → Seq, (∀ a ∈ t, ∀ j, Block a (u a j)) ∧ x = ∑ a ∈ t, u a

omit [Fintype I] in
theorem rows_sum (A : I → J → ℝ[X]) (t : Finset ℝ) (v : ℝ → J → Seq) (i : I) :
    rows A (∑ a ∈ t, v a) i = ∑ a ∈ t, rows A (v a) i := by
  simp only [rows,Finset.sum_apply,map_sum]
  exact sum_comm

omit [Fintype I] in
theorem separate_rows (A : I → J → ℝ[X]) (t : Finset ℝ) (v : ℝ → J → Seq)
    (hv : ∀ a ∈ t, ∀ j, Block a (v a j))
    (eq : ∀ i, rows A (∑ a ∈ t, v a) i = 0) (a : ℝ) (ha : a ∈ t) (i : I) :
    rows A (v a) i = 0 :=
  separate t (fun b => rows A (v b) i) (fun b hb => rows_block _ _ (hv b hb) i)
    (by rw [← rows_sum,eq]) a ha

/-- The entire regular solution lifts at once and all rates remain in t. -/
theorem eliminate_family {n : ℕ} (A : I → Fin n → ℝ[X]) (B : I → J → ℝ[X]) :
    ∃ Q : I → J → ℝ[X],
      (∀ y z, Joint A B y z → ∀ i, rows Q z i = 0) ∧
      ∀ (t : Finset ℝ) (z : J → Seq), Family t z →
        (∀ i, rows Q z i = 0) → ∃ y, Family t y ∧ Joint A B y z := by
  obtain ⟨Q,down,up⟩ := eliminate A B
  refine ⟨Q,down,fun t z reg eq => ?_⟩
  obtain ⟨v,hv,rfl⟩ := reg
  choose! w hw solve using fun a ha =>
    up a (v a) (hv a ha) (separate_rows Q t v hv eq a ha)
  refine ⟨∑ a ∈ t, w a,⟨w,hw,rfl⟩,fun i => ?_⟩
  rw [rows_sum,rows_sum,← sum_add_distrib]
  exact sum_eq_zero fun a ha => solve a ha i

end
end SLC.RegularSigns.Shift
