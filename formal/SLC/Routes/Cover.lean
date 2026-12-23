import SLC.Routes.CoverDrift
import SLC.Covers

/-! # Sign stabilization and covers for recurrent and bounded weak loops

A single subsequence growing sublinearly suffices. The original execution
need not have stable signs. The witness produced is constant and has a
common rational denominator, even for an original execution over ℝ.
-/

namespace SLC.OrbitCover
open Isolation Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {d r : ℕ} (P : Rows d r)

/-- A subsequence of states has size o(n). -/
def SlowReturns (x : ℕ → Point K d) : Prop :=
  ∀ ε : K, 0 < ε → ∀ M : K, ∃ n : ℕ, M < (n : K) ∧ ∀ j, |x n j| ≤ ε * n

theorem bounded_returns [Archimedean K] {x : ℕ → Point K d} {B : K}
    (h : ∀ N : ℕ, ∃ n, N ≤ n ∧ ∀ j, |x n j| ≤ B) : SlowReturns x := by
  intro ε he M
  obtain ⟨N,hN⟩ := exists_nat_gt (max M (B / ε))
  obtain ⟨n,h₁,h₂⟩ := h N
  have h₃ := hN.trans_le (Nat.cast_le.mpr h₁)
  have h₄ := div_lt_iff₀ he |>.mp (lt_of_le_of_lt (le_max_right _ _) h₃)
  rw [mul_comm] at h₄
  exact ⟨n,lt_of_le_of_lt (le_max_left _ _) h₃,fun j => (h₂ j).trans h₄.le⟩

private theorem upper (p : Fin d → ℚ) (x : Point K d) (B : K)
    (h : ∀ j, |x j| ≤ B) :
    value p x ≤ (∑ j, |(p j : K)|)*B := by
  rw [sum_mul]
  refine sum_le_sum fun j _ => (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

theorem fixed_of_returns {x : ℕ → Point K d} (edges : ∀ n, FE P (x n) (x (n+1)))
    (h : SlowReturns x) : ∃ y : Point ℚ d, FE P y y := by
  by_contra bad
  obtain ⟨p,a,ha,drift⟩ := rational_drift P bad
  have slope (n : ℕ) : value p (x 0) + (a : K) * n ≤ value p (x n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,mul_add,mul_one,← add_assoc]
      exact (add_le_add_left ih _).trans (drift (edges n))
  let C := ∑ j, |(p j : K)|
  have hc : 0 < C + 1 := add_pos_of_nonneg_of_pos
    (sum_nonneg fun _ _ => abs_nonneg _) one_pos
  let ε := (a : K) / (C+1)
  have he : 0 < ε := div_pos (Rat.cast_pos.mpr ha) hc
  obtain ⟨n,hn,box⟩ := h ε he (-value p (x 0) / ε)
  have low := (div_lt_iff₀ he).mp hn
  have high : value p (x 0) + (a : K) * n ≤ C * (ε * n) :=
    (slope n).trans (upper p _ _ box)
  have eq : C * ε + ε = (a : K) := by
    rw [← add_one_mul,mul_div_cancel₀ _ hc.ne']
  rw [← eq,add_mul,mul_assoc] at high
  linarith only [low,high]

theorem nt_of_fixed {x : Point ℚ d} (h : FE P x x) : Nontermination (FE P (K := K)) :=
  ⟨_,fun _ => fun j => (x j : K),rfl,fun _ => lift_fixed P h⟩

theorem bounded_iff [Archimedean K] (hb : Bounded K P) :
    Nontermination (FE P (K := K)) ↔ ∃ x : Point ℚ d, FE P x x := by
  constructor
  · rintro ⟨_,x,_,edges⟩
    obtain ⟨B,_,box⟩ := hb
    exact fixed_of_returns P edges (bounded_returns (B := B)
      (fun N => ⟨N,le_rfl,fun j => (box _ _ (edges N) j).1⟩))
  · rintro ⟨x,h⟩
    exact nt_of_fixed P h

theorem decision [Archimedean K] (hb : Bounded K P) :
    check P = true ↔ Nontermination (FE P (K := K)) :=
  (check_iff P).trans (bounded_iff P hb).symm

theorem signs [Archimedean K] (hb : Bounded K P) {m : ℕ} (F : Fin m → Covers.Test d) :
    Covers.Stabilizes (FE P (K := K)) F := by
  intro nt
  obtain ⟨x,hx⟩ := (bounded_iff P hb).mp nt
  exact ⟨fun _ j => (x j : K),fun _ => lift_fixed P hx,fun _ => ⟨0,fun _ _ => rfl⟩⟩

/-- Even arbitrary covers work on this subclass, including infinite ones. -/
theorem covered [Archimedean K] (hb : Bounded K P) {I : Type}
    (U : I → Point K d → Point K d → Prop)
    (cover : ∀ x y, FE P x y → ∃ a, U a x y) (run : Nontermination (FE P (K := K))) :
    ∃ a, Nontermination (fun x y => FE P x y ∧ U a x y) := by
  obtain ⟨x,hx⟩ := (bounded_iff P hb).mp run
  have good := lift_fixed (K := K) P hx
  obtain ⟨a,ha⟩ := cover _ _ good
  exact ⟨a,_,fun _ j => (x j : K),rfl,fun _ => ⟨good,ha⟩⟩

theorem terminating_cover [Archimedean K] (hb : Bounded K P) {I : Type}
    (U : I → Point K d → Point K d → Prop)
    (cover : ∀ x y, FE P x y → ∃ a, U a x y)
    (terminates : ∀ a, ¬Nontermination (U a)) : ¬Nontermination (FE P (K := K)) := by
  intro run
  obtain ⟨a,z,x,h₀,hx⟩ := covered P hb U cover run
  exact terminates a ⟨z,x,h₀,fun n => (hx n).2⟩

end SLC.OrbitCover
