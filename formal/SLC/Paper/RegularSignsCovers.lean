import SLC.Paper.RegularSigns
import SLC.Covers
import Mathlib.Data.Rat.BigOperators

/-!
# Transition tests on regular trajectories (Appendix A.4)

All tests use the same trajectory with one common cutoff. A rational
trajectory may have irrational positive bases when viewed over the reals.
The existence of a trajectory of this kind is a separate hypothesis below.
-/

namespace SLC.RegularSigns
open Finset Covers

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
variable {d m k : ℕ}

def sign (z : K) : Sign :=
  if z < 0 then .negative else if z = 0 then .zero else .positive

omit [IsStrictOrderedRing K] in
theorem Stable.sign_constant {u : ℕ → K} (h : Stable u) :
    ∃ N, ∀ n ≥ N, sign (u n) = sign (u N) := by
  obtain ⟨N,p|z|q⟩ := h
  · refine ⟨N,fun n hn => ?_⟩
    have h1 := p n hn
    have h2 := p N le_rfl
    simp only [sign,not_lt.mpr h1.le,not_lt.mpr h2.le,h1.ne',h2.ne',if_false]
  · exact ⟨N,fun n hn => by rw [z n hn,z N le_rfl]⟩
  · exact ⟨N,fun n hn => by simp only [sign,q n hn,q N le_rfl,if_true]⟩

/-- Coordinatewise annihilation is only needed on one tail. -/
def Tail (x : ℕ → Point K d) : Prop :=
  ∃ N, ∀ j, Split (fun n => x (n+N) j)

/-- A finite real or rational series per coordinate, without a disjointness
condition on the bases or an exact-degree condition on their coefficients. -/
def Regular (x : ℕ → Point K d) : Prop :=
  ∃ N l : ℕ, ∃ ρ : Fin l → K, ∃ a : Fin d → Fin l → ℕ → K, ∃ D : Fin d → Fin l → ℕ,
    (∀ i, 0 < ρ i) ∧ ∀ n j, x (n+N) j = series univ ρ (a j) (D j) n

omit [IsStrictOrderedRing K] in
theorem Regular.tail {x : ℕ → Point K d} (h : Regular x) : Tail x := by
  obtain ⟨N,_,ρ,a,D,pos,eq⟩ := h
  refine ⟨N,fun j => ?_⟩
  rw [show (fun n => x (n+N) j) = series univ ρ (a j) (D j) by
    funext n; exact eq n j]
  exact series_split _ _ _ _ fun i _ => pos i

def response (F : Test d) (x : ℕ → Point K d) (n : ℕ) : K :=
  F.constant + ∑ j, ((F.source j : K) * x n j + (F.target j : K) * x (n+1) j)

theorem response_split (F : Test d) {x : ℕ → Point K d}
    (h : ∀ j, Split (fun n => x n j)) : Split (response F x) := by
  apply (Split.const (F.constant : K)).add
  exact Split.sum univ (fun j n =>
      (F.source j : K) * x n j + (F.target j : K) * x (n+1) j)
    fun j _ => ((h j).scale _).add (((h j).shift 1).scale _)

/-- Polynomial rows in the forward shift, of arbitrary finite length. -/
theorem window_stable {x : ℕ → Point K d} (h : ∀ j, Split (fun n => x n j))
    (L : ℕ) (G : Fin L → Fin d → K) (b : K) :
    Stable (fun n => b + ∑ i, ∑ j, G i j * x (n+i.val) j) := by
  apply Split.stable
  apply (Split.const b).add
  refine Split.sum univ (fun i n => ∑ j, G i j * x (n+i.val) j) ?_
  intro i _
  exact Split.sum univ (fun j n => G i j * x (n+i.val) j)
    fun j _ => ((h j).shift i.val).scale _

theorem Tail.signs {x : ℕ → Point K d} (h : Tail x) (F : Test d) :
    ∃ N, ∀ n ≥ N, F.sign (x n) (x (n+1)) = F.sign (x N) (x (N+1)) := by
  obtain ⟨k,hk⟩ := h
  let y (i : ℕ) := x (i+k)
  obtain ⟨N,good⟩ := (response_split F (x := y) hk).stable.sign_constant
  refine ⟨N+k,fun n hn => ?_⟩
  have e : F.sign (x (n-k+k)) (x (n-k+1+k)) = F.sign (x (N+k)) (x (N+1+k)) :=
    good (n-k) (by omega)
  rw [show n-k+k=n by omega, show n-k+1+k=n+1 by omega,
    show N+1+k=N+k+1 by omega] at e
  exact e

omit [IsStrictOrderedRing K] in
/-- Sign stabilization on a finite test family with a single cutoff. -/
theorem common_cutoff {x : ℕ → Point K d} (F : Fin m → Test d)
    (good : ∀ i, ∃ N, ∀ n ≥ N, (F i).sign (x n) (x (n+1)) =
      (F i).sign (x N) (x (N+1))) :
    ∃ N, ∀ i, ∀ n ≥ N, (F i).sign (x n) (x (n+1)) =
      (F i).sign (x N) (x (N+1)) := by
  choose cut ok using good
  refine ⟨∑ i, cut i,fun i n hn => ?_⟩
  have bd : cut i ≤ ∑ j, cut j :=
    single_le_sum (fun j _ => Nat.zero_le (cut j)) (mem_univ i)
  exact (ok _ _ (bd.trans hn)).trans (ok _ _ bd).symm

theorem regular_signs {x : ℕ → Point K d} (h : Regular x) (F : Fin m → Test d) :
    ∃ N, ∀ i, ∀ n ≥ N, (F i).sign (x n) (x (n+1)) =
      (F i).sign (x N) (x (N+1)) :=
  common_cutoff F fun i => h.tail.signs (F i)

def lift (x : ℕ → Point ℚ d) (n : ℕ) : Point ℝ d := fun j => x n j

private theorem cast_sign (u : ℚ) : sign (u : ℝ) = sign u := by
  simp [sign]

theorem lift_sign (F : Test d) (x : ℕ → Point ℚ d) (n : ℕ) :
    F.sign (lift x n) (lift x (n+1)) = F.sign (x n) (x (n+1)) := by
  have e : response F (lift x) n = ((response (K := ℚ) F x n : ℚ) : ℝ) := by
    simp [response,lift]
  exact (congrArg sign e).trans (cast_sign _)

theorem rational_signs {x : ℕ → Point ℚ d} (h : Regular (lift x)) (F : Fin m → Test d) :
    ∃ N, ∀ i, ∀ n ≥ N, (F i).sign (x n) (x (n+1)) =
      (F i).sign (x N) (x (N+1)) := by
  obtain ⟨N,good⟩ := regular_signs h F
  exact ⟨N,fun i n hn => by simpa only [lift_sign] using good i n hn⟩

/-- Existence of one regular run implies the sign conclusion of Theorem 13. -/
theorem stabilizes {R : Point K d → Point K d → Prop}
    (produce : Nontermination R →
      ∃ x : ℕ → Point K d, (∀ n, R (x n) (x (n+1))) ∧ Regular x)
    (F : Fin m → Test d) : Covers.Stabilizes R F := by
  intro nt
  obtain ⟨x,run,h⟩ := produce nt
  exact ⟨x,run,fun i => h.tail.signs (F i)⟩

theorem rational_stabilizes {R : Point ℚ d → Point ℚ d → Prop}
    (produce : Nontermination R →
      ∃ x : ℕ → Point ℚ d, (∀ n, R (x n) (x (n+1))) ∧ Regular (lift x))
    (F : Fin m → Test d) : Covers.Stabilizes R F := by
  intro nt
  obtain ⟨x,run,h⟩ := produce nt
  obtain ⟨N,good⟩ := rational_signs h F
  exact ⟨x,run,fun i => ⟨N,good i⟩⟩

/-- Corollary 14 on any relation admitting a regular witness for nontermination. -/
theorem terminating_cover {R : Point K d → Point K d → Prop}
    (produce : Nontermination R →
      ∃ x : ℕ → Point K d, (∀ n, R (x n) (x (n+1))) ∧ Regular x)
    (F : Fin m → Test d) (U : Fin k → (Fin m → Sign) → Prop)
    (cover : ∀ x y, R x y → ∃ a, member F (U a) x y)
    (terminates : ∀ a, ¬Nontermination (member (K := K) F (U a))) :
    ¬Nontermination R :=
  Covers.terminating_cover R F U (stabilizes produce F) cover terminates

theorem rational_terminating_cover {R : Point ℚ d → Point ℚ d → Prop}
    (produce : Nontermination R →
      ∃ x : ℕ → Point ℚ d, (∀ n, R (x n) (x (n+1))) ∧ Regular (lift x))
    (F : Fin m → Test d) (U : Fin k → (Fin m → Sign) → Prop)
    (cover : ∀ x y, R x y → ∃ a, member F (U a) x y)
    (terminates : ∀ a, ¬Nontermination (member (K := ℚ) F (U a))) :
    ¬Nontermination R :=
  Covers.terminating_cover R F U (rational_stabilizes produce F) cover terminates

end SLC.RegularSigns

