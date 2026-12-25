import SLC.Piecewise
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# A terminating loop outside the affine transition-invariant class

The proof works over both fields, and its test edges are integral.
An integer trajectory embeds into a rational one.
-/

namespace SLC.Doubling

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

def edge {R : Type} [Ring R] [LinearOrder R] (x y : Fin 2 → R) : Prop :=
  1 ≤ x 1 ∧ x 1 ≤ x 0 ∧ y 0 = 2*x 0 ∧ y 1 = 3*x 1

/-- Compare (t+2) x(0)₁ / 2 with x(0)₀ by cross-multiplication. -/
theorem terminates : ¬ Nontermination (@edge K _ _) := by
  rintro ⟨_, x, _, h⟩
  have growth (t : ℕ) :
      ((t : K)+2) * x t 0 ≤ 2 * x 0 0 * x t 1 := by
    induction t with
    | zero =>
      have h1 := (h 0).1
      have h0 := (h 0).2.1
      rw [Nat.cast_zero]
      nlinarith
    | succ t ih =>
      obtain ⟨hy, hx, h0, h1⟩ := h t
      rw [Nat.cast_succ, h0, h1]
      have ht : 0 ≤ (t : K) := Nat.cast_nonneg t
      nlinarith [mul_nonneg ht (show 0 ≤ x t 0 by linarith)]
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * x 0 0)
  have one := (h n).1
  have order := (h n).2.1
  have h0 : 0 ≤ x 0 0 := le_trans zero_le_one ((h 0).1.trans (h 0).2.1)
  have hi : 0 < x n 0 := by linarith
  have bound := (growth n).trans (mul_le_mul_of_nonneg_left order (by positivity))
  exact (not_lt_of_ge bound) (mul_lt_mul_of_pos_right (by linarith) hi)

theorem integer_terminates : ¬ Nontermination (@edge ℤ _ _) := by
  rintro ⟨_, x, _, h⟩
  let y := fun t j => (x t j : ℚ)
  apply terminates (K := ℚ)
  refine ⟨y 0, y, rfl, fun t => ?_⟩
  unfold edge y
  exact_mod_cast h t

/-- Each affine function eventually fails on every edge from (t²,t). -/
private theorem defeat (a b c : K) :
    ∃ N : ℕ, ∀ t : ℕ, N ≤ t →
      ¬ (0 ≤ a * (t:K)^2 + b * t + c ∧ 1 ≤ -a * (t:K)^2 - 2*b*t) := by
  rcases lt_trichotomy a 0 with ha|rfl|ha
  · obtain ⟨n, hn⟩ := exists_nat_gt ((b + |c| + 1) / (-a))
    refine ⟨n+1, fun t ht h => ?_⟩
    have h1 : (1 : K) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
    have hh : b + |c| + 1 < (t:K) * -a :=
      (div_lt_iff₀ (by linarith)).mp (hn.trans_le (by exact_mod_cast (by omega : n ≤ t)))
    have ht' := mul_lt_mul_of_pos_right hh (by linarith : (0 : K) < t)
    nlinarith [h.1, le_abs_self c, mul_le_mul_of_nonneg_left h1 (abs_nonneg c)]
  · rcases lt_or_ge b 0 with hb|hb
    · obtain ⟨n, hn⟩ := exists_nat_gt (c / (-b))
      refine ⟨n, fun t ht h => ?_⟩
      have hh : c < (t:K) * -b :=
        (div_lt_iff₀ (by linarith)).mp (hn.trans_le (by exact_mod_cast ht))
      nlinarith [h.1]
    · refine ⟨0, fun t _ h => ?_⟩
      nlinarith [h.2, mul_nonneg hb (Nat.cast_nonneg (α := K) t)]
  · obtain ⟨n, hn⟩ := exists_nat_gt ((-2*b) / a)
    refine ⟨n, fun t ht h => ?_⟩
    have hh : -2*b < (t:K)*a :=
      (div_lt_iff₀ ha).mp (hn.trans_le (by exact_mod_cast ht))
    nlinarith [h.2, mul_le_mul_of_nonneg_right hh.le (Nat.cast_nonneg (α := K) t)]

/-- The same positive integer t defeats the entire finite list. -/
theorem uncovered {k : ℕ} (a b c : Fin k → K) :
    ∃ t : ℕ, 1 ≤ t ∧ ∀ i,
      ¬ (0 ≤ a i * (t:K)^2 + b i * t + c i ∧
        1 ≤ -a i * (t:K)^2 - 2*b i*t) := by
  choose N hN using fun i => defeat (a i) (b i) (c i)
  refine ⟨Finset.univ.sup N + 1, by omega, fun i => hN i _ ?_⟩
  exact (Finset.le_sup (f := N) (Finset.mem_univ i)).trans (Nat.le_succ _)

private theorem sample {R : Type} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (t : ℕ) (ht : 1 ≤ t) :
    edge ![(t:R)^2, t] ![2*(t:R)^2, 3*(t:R)] := by
  have h : (1:R) ≤ t := by exact_mod_cast ht
  exact ⟨h, by simp; nlinarith, rfl, rfl⟩

theorem integer_no_dti : ¬ Piecewise.DTI (@edge ℤ _ _) := by
  rintro ⟨k, f, cover⟩
  obtain ⟨t, ht, h⟩ := uncovered (fun i => (f i).coeff 0) (fun i => (f i).coeff 1)
    (fun i => (f i).constant)
  obtain ⟨i, hp, hd⟩ := cover _ _ _ (sample t ht) (.nil _)
  simp [Ranking.Affine.eval, Fin.sum_univ_two] at hp hd
  exact h i ⟨by linarith, by linarith⟩

theorem field_no_dti {k : ℕ} (a b c : Fin k → K) :
    ¬ Piecewise.CoversPaths edge (fun i (x : Fin 2 → K) => a i*x 0 + b i*x 1 + c i) := by
  intro cover
  obtain ⟨t, ht, h⟩ := uncovered a b c
  obtain ⟨i, hp, hd⟩ := cover _ _ _ (sample t ht) (.nil _)
  simp at hp hd
  exact h i ⟨hp, by linarith⟩

end SLC.Doubling
