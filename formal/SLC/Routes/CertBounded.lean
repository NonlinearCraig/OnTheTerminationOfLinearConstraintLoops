import SLC.Routes.CertCheck
import SLC.Routes.CoverGrid

/-!
# Theorem 13, uniform bounded cases

On a bounded weak relation the very same certificate works over every
Archimedean ordered field and on a common grid. With strict rows the
grid argument still works under a bound on the mixed relation itself.
-/

namespace SLC.FixedCert
open Isolation

variable {d r b : ℕ} (P : Rows d r) (strict : Fin r → Bool)
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]

theorem no_strict (x y : Point ℚ d) :
    mixed P (fun _ => false) x y ↔ FE P x y := by simp [mixed]

theorem bounded_fields (size : IntegerHull.Box.Height P (2^b)) (hb : Bounded K P) :
    Nontermination (FE P (K := K)) ↔
      ∃ w : Word d b, verify P (fun _ => false) w = true := by
  rw [OrbitCover.bounded_iff P hb,← certificate P _ size]
  simp only [no_strict]

theorem run_of_word {w : Word d b} (h : verify P strict w = true) :
    0 < den w ∧ Nontermination (grid P strict (den w)) := by
  obtain ⟨pos,step⟩ := (accept_iff P strict _ _).mp h
  exact ⟨pos,_,fun _ => num w,rfl,fun _ => step⟩

theorem bounded_grid (size : IntegerHull.Box.Height P (2^b)) (hb : Bounded ℚ P) :
    (∃ q : ℕ, 0 < q ∧ Nontermination (grid P strict q)) ↔
      ∃ w : Word d b, verify P strict w = true := by
  constructor
  · rintro ⟨q,hq,nt⟩
    exact (certificate P strict size).mp (OrbitCover.mixed_grid_fixed P strict hb hq nt)
  · rintro ⟨w,h⟩
    exact ⟨den w,run_of_word P strict h⟩

theorem weak_grid (size : IntegerHull.Box.Height P (2^b)) (hb : Bounded ℚ P) :
    (∃ q : ℕ, 0 < q ∧ Nontermination (Grid.OnGrid P q)) ↔
      ∃ w : Word d b, verify P (fun _ => false) w = true := by
  have eq : Grid.OnGrid P = grid P (fun _ => false) := by
    funext q x y
    simp [Grid.OnGrid,grid,margin]
  rw [eq]
  exact bounded_grid P (fun _ => false) size hb

/-- A bound on sources of mixed edges suffices. We allow the polyhedron
obtained by weakening strict rows to contain additional unbounded edges. -/
theorem mixed_grid (size : IntegerHull.Box.Height P (2^b))
    (bound : ∃ B : ℚ, ∀ x y, mixed P strict x y → ∀ j, |x j| ≤ B) :
    (∃ q : ℕ, 0 < q ∧ Nontermination (grid P strict q)) ↔
      ∃ w : Word d b, verify P strict w = true := by
  constructor
  · rintro ⟨q,hq,_,x,_,edges⟩
    obtain ⟨B,hB⟩ := bound
    apply (certificate P strict size).mp
    refine OrbitCover.grid_returns P strict hq edges
      (OrbitCover.bounded_returns (B := B*q) ?_)
    intro N
    refine ⟨N,le_rfl,fun j => ?_⟩
    have e := hB _ _ ((grid_iff P strict hq _ _).mp (edges N)) j
    have pos : 0 < (q : ℚ) := by exact_mod_cast hq
    rw [abs_div,abs_of_pos pos] at e
    exact (div_le_iff₀ pos).mp e
  · rintro ⟨w,h⟩
    exact ⟨den w,run_of_word P strict h⟩

end SLC.FixedCert
