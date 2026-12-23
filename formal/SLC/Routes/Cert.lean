import SLC.Routes.CertArithmetic
import SLC.Routes.CertBounded

/-! # The three bounded weak-row problems share one arithmetic verifier -/

namespace SLC.FixedCert
open Isolation

variable {d r b : ℕ} (P : Rows d r)

theorem restrict_bound (hb : Bounded ℝ P) : Bounded ℚ P := by
  obtain ⟨M,_,box⟩ := hb
  obtain ⟨N,lt⟩ := exists_nat_gt M
  refine ⟨N,by positivity,?_⟩
  intro x y h j
  have lift : FE P (fun i => (x i : ℝ)) (fun i => (y i : ℝ)) := by
    rw [matrix_iff] at h ⊢
    intro i
    have s := Rat.cast_le (K := ℝ) |>.mpr (h i)
    simpa only [Rat.cast_intCast,Rat.cast_add,Rat.cast_sum,Rat.cast_mul] using s
  obtain ⟨u,v⟩ := box _ _ lift j
  constructor
  · exact_mod_cast u.trans lt.le
  · exact_mod_cast v.trans lt.le

def accepted (b : ℕ) : Prop :=
  ∃ w : Word d b, Expr.check P (fun _ => false) w = true

/-- No choice of a denominator is required from the input. The same
fixed-point word certifies all three domains. -/
theorem theorem13_bounded (size : IntegerHull.Box.Height P (2^b)) (hb : Bounded ℝ P) :
    (Nontermination (FE P (K := ℝ)) ↔ accepted P b) ∧
    (Nontermination (FE P (K := ℚ)) ↔ accepted P b) ∧
    ((∃ q : ℕ, 0 < q ∧ Nontermination (Grid.OnGrid P q)) ↔ accepted P b) ∧
    Fintype.card (Word d b) = 2 ^ ((width d b + 1) * (d+1)) ∧
    Expr.operations d r = 1 + r * (4*d+4) := by
  have hq := restrict_bound P hb
  simp only [accepted,Expr.check_eq]
  exact ⟨bounded_fields P size hb,bounded_fields P size hq,weak_grid P size hq,
    word_count _ _,Expr.operations_eq _ _⟩

end SLC.FixedCert
