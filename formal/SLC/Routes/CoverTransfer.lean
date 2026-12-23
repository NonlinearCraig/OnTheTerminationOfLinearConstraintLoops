import SLC.Routes.CoverMixed
import SLC.Routes.CoverDrift
import SLC.Routes.CertCheck

/-!
# Rational fixed points for real executions with divergent strict slacks

A rational lower bound strictly above the original threshold is chosen
separately for each strict row. The weak feasibility theorem then handles
lower dimensional faces without requiring a strict interior for weak rows.
-/

namespace SLC.OrbitCover

open Isolation RegularSigns Finset

variable {d r b : ℕ} (P : Rows d r) (strict : Fin r → Bool)

noncomputable def leftForm (i : Fin r) := Chain.row (fun j => (P.A i j : ℝ))
noncomputable def rightForm (i : Fin r) := Chain.row (fun j => (P.B i j : ℝ))
def threshold (i : Fin r) := (P.rhs i : ℝ)
def strictIndex (i : {a // strict a = true}) := i.val

def realMixed (x y : Point ℝ d) :=
  Mixed (leftForm P) (rightForm P) (threshold P) (strictIndex strict) x y

theorem rational_mixed_fixed {x : Point ℝ d} (h : realMixed P strict x x) :
    ∃ y, FixedCert.mixed P strict y y := by
  have lower (i : Fin r) : ∃ q : ℚ, (P.rhs i : ℚ) ≤ q ∧
      (strict i = true → (P.rhs i : ℚ) < q) ∧
      (q : ℝ) ≤ leftForm P i x + rightForm P i x := by
    by_cases hi : strict i = true
    · obtain ⟨q,hq,lt⟩ := exists_rat_btwn (h.2 ⟨i,hi⟩)
      have e : (P.rhs i : ℚ) < q := by
        apply (Rat.cast_lt (K := ℝ)).mp
        rw [Rat.cast_intCast]
        exact hq
      exact ⟨q,e.le,fun _ => e,lt.le⟩
    · exact ⟨_,le_rfl,fun yes => False.elim (hi yes),by rw [Rat.cast_intCast]; exact h.1 i⟩
  choose c weak strong valid using lower
  have feasible (i) : (c i : ℝ) ≤ ∑ j, (diagonal P i j : ℝ)*x j := by
    simp only [diagonal,Rat.cast_add,Rat.cast_intCast,add_mul,sum_add_distrib]
    exact valid i
  obtain ⟨y,hy⟩ := Paper.rational_feasible _ _ x feasible
  have good (i) : c i ≤ evaluate y y (P.lhs i) := by
    have e := hy i
    simp only [diagonal,add_mul,sum_add_distrib] at e
    exact e
  exact ⟨y,fun i => (weak i).trans (good i), fun i hi => (strong i hi).trans_le (good i)⟩

/-- These hypotheses concern the original execution. They do not impose
any advance bound on the distance of a strict row to its boundary. -/
def DivergentRun : Prop :=
  ∃ x : ℕ → Point ℝ d, (∀ n, realMixed P strict (x n) (x (n+1))) ∧
    (∀ i, ∃ C, ∀ n, rightForm P i (x n) ≤ C) ∧
    ∀ i, strict i = true → ∀ M : ℝ, ∃ n,
      M < ∑ t ∈ range n,
        slack (leftForm P) (rightForm P) (threshold P) (x t) (x (t+1)) i

theorem strict_fixed_iff : DivergentRun P strict ↔ ∃ y, FixedCert.mixed P strict y y := by
  constructor
  · rintro ⟨x,e,ub,div⟩
    obtain ⟨y,hy⟩ := mixed_fixed_of_slacks (leftForm P) (rightForm P)
      (threshold P) (strictIndex strict) x e ub (fun j => div j.val j.property)
    exact rational_mixed_fixed P strict (x := y) hy
  · rintro ⟨y,weak,strong⟩
    let z : Point ℝ d := fun j => y j
    have strictRows (i : Fin r) (hi : strict i = true) :
        threshold P i < leftForm P i z + rightForm P i z := by
      have f := (Rat.cast_lt (K := ℝ)).mpr (strong i hi)
      change ((P.rhs i : ℚ) : ℝ) < (((∑ j, (P.A i j : ℚ)*y j) +
        ∑ j, (P.B i j : ℚ)*y j : ℚ) : ℝ) at f
      simp only [Rat.cast_add,Rat.cast_intCast,Rat.cast_sum,Rat.cast_mul] at f
      exact f
    have edge : realMixed P strict z z :=
      ⟨lift_fixed P weak,fun j => strictRows j.val j.property⟩
    refine ⟨fun _ => z,fun _ => edge,fun i => ⟨_,fun _ => le_rfl⟩,?_⟩
    intro i hi M
    let a := slack (leftForm P) (rightForm P) (threshold P) z z i
    have pos : 0 < a := sub_pos.mpr (strictRows i hi)
    obtain ⟨n,hn⟩ := exists_nat_gt (M / a)
    exact ⟨n,by simpa [a] using (div_lt_iff₀ pos).mp hn⟩

theorem strict_certificate (size : IntegerHull.Box.Height P (2^b)) :
    DivergentRun P strict ↔ ∃ w : FixedCert.Word d b, FixedCert.verify P strict w = true :=
  (strict_fixed_iff P strict).trans (FixedCert.certificate P strict size)

end SLC.OrbitCover
