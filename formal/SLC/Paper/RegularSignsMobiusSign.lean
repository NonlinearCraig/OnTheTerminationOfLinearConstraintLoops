import SLC.Paper.RegularSignsMobiusAction

/-!
# Signs of Möbius-transformed rate blocks

Induct on the order of the generalized eigenspace. For the original
sequence x, put y = g(S)(S-μ)x. Its order is smaller, and the two
first differences are respectively (η+βS)y and a positive multiple
of ψ y. A positive exponential lower bound on a first difference
gives the same type of lower bound on the sequence itself.
-/

open Polynomial

namespace SLC.RegularSigns.Shift.Mobius
open Finset
noncomputable section

variable {η β μ ν : ℝ} {g : ℝ[X]} {m : ℕ} {x y : Seq}

private theorem increment (hp : 0 < μ) (h : Margin μ 0 (diff μ x)) : Margin μ 0 x := by
  obtain ⟨c,hc,N,hN⟩ := h
  let δ := c / μ
  let a := x N / μ^N
  have dp : 0 < δ := div_pos hc hp
  have eq : δ * μ = c := div_mul_cancel₀ _ hp.ne'
  have bound (n : ℕ) (hn : N ≤ n) : (a + δ * ((n:ℝ) - N)) * μ^n ≤ x n := by
    induction n,hn using Nat.le_induction with
    | base =>
      rw [sub_self,mul_zero,add_zero]
      exact (div_mul_cancel₀ _ (pow_pos hp N).ne').le
    | succ n hn ih =>
      have b : c * μ^n ≤ x (n+1) - μ * x n := by
        simpa only [monomial,pow_zero,mul_one,diff] using hN n hn
      calc
        _ = μ * ((a + δ * ((n:ℝ)-N)) * μ^n) + c * μ^n := by
          rw [Nat.cast_succ,pow_succ,← eq]
          ring
        _ ≤ x (n+1) := by linarith only [mul_le_mul_of_nonneg_left ih hp.le,b]
  obtain ⟨M,hM⟩ := exists_nat_gt ((1-a)/δ + N)
  refine ⟨1,zero_lt_one,max N M,fun n hn => ?_⟩
  have large : (1-a)/δ + N ≤ (n:ℝ) := hM.le.trans (Nat.cast_le.mpr (by omega))
  have grow := (div_le_iff₀ dp).mp (le_sub_iff_add_le.mpr large)
  rw [monomial,pow_zero,mul_one]
  exact (mul_le_mul_of_nonneg_right (by linarith only [grow] : 1 ≤ a + δ*((n:ℝ) - N))
    (pow_pos hp n).le).trans (bound _ (by omega))

private theorem scale {a : ℝ} (ha : 0 < a) (h : Margin μ 0 x) : Margin μ 0 (a • x) := by
  obtain ⟨c,hc,N,hN⟩ := h
  refine ⟨_,mul_pos ha hc,N,fun n hn => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hN n hn) ha.le

private theorem denominator (he : 0 < η) (hb : 0 < β) (hp : 0 < μ)
    (h : Margin μ 0 x) : Margin μ 0 (act (den η β) x) := by
  obtain ⟨c,hc,N,hN⟩ := h
  refine ⟨_,mul_pos he hc,N,fun n hn => ?_⟩
  rw [den,act_add,act_mul,act_const,act_const,show act X = forward by rw [act,aeval_X]]
  change η*c*monomial μ 0 n ≤ η*x n + β*x (n+1)
  rw [mul_assoc]
  exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (hN n hn) he.le)
    (mul_nonneg hb.le ((mul_nonneg hc.le (monomial_nonneg hp _ _)).trans (hN _ (by omega))))

private theorem geometric (h : diff μ x = 0) (n : ℕ) : x n = x 0 * μ^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : x (n+1) - μ * x n = 0 := congrFun h n
    rw [sub_eq_zero.mp e,ih,pow_succ]
    ring

private theorem geometric_pos (h : diff μ x = 0) (p : 0 < x 0) : Margin μ 0 x := by
  refine ⟨_,p,0,fun n _ => ?_⟩
  rw [monomial,pow_zero,mul_one,geometric h n]

private theorem diff_neg (r : ℝ) (v : Seq) : diff r (-v) = -diff r v := by
  rw [← act_diff,map_neg,act_diff]

/-- Either the original is zero or both blocks have strict margins of
the same sign. The transformed sequence belongs to the predicted block. -/
theorem classify (he : 0 < η) (hb : 0 < β) (hp : 0 < μ)
    (inv : Inverse η β μ m g) {k : ℕ} (le : k ≤ m) (h : Killed μ k x) :
    Block (rate η β μ) (psi g x) ∧
      (x = 0 ∨
        (Margin μ 0 x ∧ Margin (rate η β μ) 0 (psi g x)) ∨
        (Margin μ 0 (-x) ∧ Margin (rate η β μ) 0 (-(psi g x)))) := by
  induction k generalizing x with
  | zero =>
    unfold Killed at h
    rw [pow_zero,act_one] at h
    rw [h,map_zero]
    exact ⟨Block.zero _,.inl rfl⟩
  | succ k ih =>
    let ν := rate η β μ
    let y := act g (diff μ x)
    have np : 0 < ν := rate_pos he hb hp
    have gap := rate_gap he hb hp
    have small : Killed μ k (diff μ x) := by
      unfold Killed at h
      rw [pow_succ,act_mul,act_diff] at h
      exact h
    have first : diff μ x = act (den η β) y := by
      unfold y
      rw [← act_mul,inv _ (small.mono (by omega))]
    have second : diff ν (psi g x) = (1-β*ν) • psi g y := psi_diff he hb hp inv (h.mono le)
    obtain ⟨⟨d,hd⟩,zero|pos|neg⟩ := ih (Nat.le_of_succ_le le) (small.image g)
    all_goals
      refine ⟨⟨d+1,?_⟩,?_⟩
      · rw [pow_succ,act_mul,act_diff,second,map_smul,hd,smul_zero]
    · change y = 0 at zero
      rw [zero,map_zero] at first
      rw [zero,map_zero,smul_zero] at second
      rcases lt_trichotomy (x 0) 0 with hn|hz|hp0
      · refine .inr (.inr ⟨geometric_pos ?_ (neg_pos.mpr hn),geometric_pos ?_ ?_⟩)
        · rw [diff_neg,first,neg_zero]
        · rw [diff_neg,second,neg_zero]
        · rw [Pi.neg_apply,psi_zero]
          exact neg_pos.mpr hn
      · exact .inl (funext fun n => by rw [geometric first n,hz,zero_mul,Pi.zero_apply])
      exact .inr (.inl ⟨geometric_pos first hp0,geometric_pos second (by rwa [psi_zero])⟩)
    · refine .inr (.inl ⟨increment hp ?_,increment np ?_⟩)
      · rw [first]
        exact denominator he hb hp pos.1
      rw [second]
      exact scale gap pos.2
    refine .inr (.inr ⟨increment hp ?_,increment np ?_⟩)
    · rw [diff_neg,first,← map_neg]
      exact denominator he hb hp neg.1
    rw [diff_neg,second,← smul_neg]
    exact scale gap neg.2

end
end SLC.RegularSigns.Shift.Mobius
