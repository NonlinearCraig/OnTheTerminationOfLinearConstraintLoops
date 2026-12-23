import SLC.Paper.MarkovTestForward
import SLC.Paper.Transfer

/-!
# Rational and real interpretations of the finite Markov hull

A rational separator excludes real convex combinations too. This avoids any
assumption that the real coordinate equalities can be preserved by rounding.
-/

namespace SLC.Markov
open Reachable Transfer Matrix
noncomputable section

variable {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℚ) (p : Fin n → ℚ)
  (a b : Fin m → Fin n) (N : ℕ)

def realMatrix : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (P i j : ℝ)

theorem orbit_real (j : ℕ) : (realMatrix P ^ j) *ᵥ up p = up ((P ^ j) *ᵥ p) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, pow_succ', ← mulVec_mulVec]
    funext i
    simp [mulVec, dotProduct, realMatrix, up]

theorem hull_real {I : Type} [Fintype I] (u : I → Fin m → ℚ) :
    InHull u 0 ↔ InHull (fun i => up (u i)) 0 := by
  constructor
  · rintro ⟨w, nn, sw, eq⟩
    refine ⟨fun i => w i, fun i => Rat.cast_nonneg.mpr (nn i), ?_, ?_⟩
    · change ∑ i, (w i : ℝ) = 1
      rw [← Rat.cast_sum, sw, Rat.cast_one]
    · funext j
      have e := congrFun eq j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, up] at e ⊢
      exact_mod_cast e
  · intro h
    by_contra miss
    obtain ⟨x, hx⟩ := (separate u).mp miss
    apply (separate _).mpr _ h
    refine ⟨up x, fun i => ?_⟩
    rw [row_up]
    exact_mod_cast hx i

/-- Real convex weights and rational convex weights give the same answer. -/
theorem hit_real : Hit P p a b N ↔ Hit (realMatrix P) (up p) a b N := by
  rw [hit_iff, hit_iff, hull_real]
  simp only [orbit_real]
  apply iff_of_eq
  apply congrArg (fun u => InHull u 0)
  funext i j
  exact Rat.cast_sub _ _

theorem hit_real_thresholds (hN : 1 ≤ N) :
    (Hit P p a b N ↔ (loop (realMatrix P) (up p) a b N).Time N) ∧
    (Hit P p a b N ↔ ((loop (realMatrix P) (up p) a b N).toDepth N).Depth N) := by
  have e := hit_real P p a b N
  obtain ⟨ht, hd, _⟩ := hit_thresholds (realMatrix P) (up p) a b N hN
  exact ⟨e.trans ht, e.trans hd⟩

end
end SLC.Markov
