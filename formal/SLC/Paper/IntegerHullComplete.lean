import SLC.Paper.IntegerHullMatrix

/-!
# Integer-hull transfer and the size conclusions

Use a single small extended system over the fields at all depths.
It has integral coefficients. A depth cutoff on systems of the stated
size therefore supplies an integer cutoff. The grid result is also
stated on the actual rational states rather than only on numerators.
-/

namespace SLC.IntegerHull

open Separations Box

variable {n r b ρ : ℕ}

def RealDepth (P : Rows n r) (d : ℕ) :=
  ∃ a c, Chain.Rank (K := ℝ) (Over ℝ P) d a c

theorem real_iff (P : Rows n r) (k : ℕ) :
    Depth (Over ℚ P) (k+1) ↔ RealDepth P (k+1) := by
  let A := fun i j => (P.A i j : ℚ)
  let B := fun i j => (P.B i j : ℚ)
  let c := fun i => (P.rhs i : ℚ)
  have eq : Chain.Edge (Transfer.realRows A) (Transfer.realRows B) (Transfer.realRhs c) =
      Over ℝ P := by
    funext x y
    simp [Chain.Edge,Chain.row_apply,Transfer.realRows,Transfer.realRhs,Transfer.up,A,B,c,Over]
  have keep := Transfer.rank_iff A B c (Nat.succ_pos k)
  rw [eq] at keep
  exact keep

def matrixExponent (n b ρ : ℕ) := auxExponent n b (edgeBits n b ρ)

/-- Theorem 31, explicit extended matrices. They use at most 3n+1
state variables, r+6n+5 rows, and integral entries of bounded height. -/
theorem theorem31_rows (P : Rows n r) (h : Height P (2^b)) (hr : r < 2^ρ) :
    ∃ s : ℕ, s ≤ 2*n+1 ∧ ∃ Q : Rows (n+s) (3*s+r+2),
      Height Q (2 ^ matrixExponent n b ρ) ∧
      ∀ k : ℕ, (IntegerRank P.Step k ↔ Depth (Over ℚ Q) (k+1)) ∧
        (IntegerRank P.Step k ↔ RealDepth Q (k+1)) := by
  obtain ⟨I,inst,v,size,ok,keep⟩ := augmentation_bits P h hr
  obtain ⟨Q,small,eq⟩ := numbered P h v (fun i => (ok i).2)
  refine ⟨Fintype.card I,size,Q,small,fun k => ?_⟩
  have rat := (keep k).trans (eq (k+1)).symm
  exact ⟨rat,rat.trans (real_iff Q k)⟩

/-- A uniform field cutoff for the displayed finite sizes transfers
to integer depth. The field cutoff is an explicit hypothesis. -/
theorem transfer_cutoff (P : Rows n r) (h : Height P (2^b)) (hr : r < 2^ρ) (D : ℕ)
    (cut : ∀ s ≤ 2*n+1, ∀ Q : Rows (n+s) (3*s+r+2),
      Height Q (2 ^ matrixExponent n b ρ) →
      (∃ k, Depth (Over ℚ Q) (k+1)) → ∃ k, k+1 ≤ D ∧ Depth (Over ℚ Q) (k+1)) :
    Ranking.HasDepth P.Step → ∃ k, k+1 ≤ D ∧ IntegerRank P.Step k := by
  obtain ⟨s,size,Q,small,eq⟩ := theorem31_rows P h hr
  rintro ⟨k,rank⟩
  obtain ⟨j,bnd,hj⟩ := cut s size Q small ⟨k,(eq k).1.mp rank⟩
  exact ⟨j,bnd,(eq j).1.mpr hj⟩

/-- A form of the infinite-depth certificate with ordinary integer
matrices in the field subproblem. Every numbered realization of the
listed points gives an equivalent query. -/
theorem theorem31_certificate (P : Rows n r) (h : Height P (2^b)) (hr : r < 2^ρ) :
    ¬ Ranking.HasDepth P.Step ↔
      ∃ (I : Type) (_ : Fintype I) (v : I → ZEdge n),
        Fintype.card I ≤ 2*n+1 ∧ (∀ i, valid P (v i) ∧ Fits (edgeBits n b ρ) (v i)) ∧
        ∃ Q : Rows (n + Fintype.card I) (3 * Fintype.card I + r + 2),
          Height Q (2 ^ matrixExponent n b ρ) ∧
          (∀ k, Depth (Over ℚ Q) k ↔
            ∃ a c, Chain.Rank (K := ℚ) (Aux.edge P (fun i => liftPair (v i)) 1) k a c) ∧
          ∀ k, ¬ Depth (Over ℚ Q) (k+1) := by
  rw [certificate_bits P h hr]
  constructor
  · rintro ⟨I,inst,v,size,ok,no⟩
    obtain ⟨Q,small,eq⟩ := numbered P h v (fun i => (ok i).2)
    exact ⟨I,inst,v,size,ok,Q,small,eq,fun k rank => no k ((eq _).mp rank)⟩
  · rintro ⟨I,inst,v,size,ok,Q,_,eq,no⟩
    exact ⟨I,inst,v,size,ok,fun k rank => no k ((eq _).mpr rank)⟩

/-- P restricted to actual points of (1/q)ℤ in both state blocks. -/
def GridEdge (P : Rows n r) (q : ℕ) (x y : QVec n) :=
  Over ℚ P x y ∧ (∃ u : Vec n, x = fun j => (u j:ℚ) / q) ∧
    ∃ v : Vec n, y = fun j => (v j:ℚ) / q

private theorem inv_scale (q : ℕ) (u : Vec n) :
    (q:ℚ)⁻¹ • castVec u = fun j => (u j:ℚ) / q := by
  ext
  simp [castVec,div_eq_inv_mul]

theorem grid_numerators (P : Rows n r) {q : ℕ} (pos : 0 < q) (k : ℕ) :
    Depth (GridEdge P q) (k+1) ↔ IntegerRank (Grid.OnGrid P q) k := by
  constructor
  · intro rank
    apply (rank.scaled (q:ℚ)⁻¹).restrict
    intro x y e
    rw [inv_scale,inv_scale]
    exact ⟨(Grid.grid_iff P pos x y).mp e,⟨x,rfl⟩,⟨y,rfl⟩⟩
  · intro rank
    rw [← scaled_step,rank_iff_hull] at rank
    apply (rank.scaled q).mono
    rintro _ _ ⟨e,⟨x,rfl⟩,⟨y,rfl⟩⟩
    have good : (scaledRows P q).Step x y := (Grid.grid_iff P pos x y).mpr e
    have nz : (q:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr pos.ne'
    rw [← inv_scale,← inv_scale,smul_inv_smul₀ nz,smul_inv_smul₀ nz]
    exact hull_single good

/-- Theorem 42, ranking part. The polynomial magnitude-bit bound
D = (1+m+b)m(2n+1)+1 uses m = 4n+1. The same q works at every depth
and every positive multiple of q also works. -/
theorem theorem42_depth (P : Rows n r) (h : Height P (2^b)) :
    ∃ q : ℕ, 0 < q ∧ q < 2 ^ denominatorBits n b ∧
      ∀ m : ℕ, 0 < m → q ∣ m → ∀ k : ℕ,
        (Depth (GridEdge P m) (k+1) ↔ Depth (Over ℚ P) (k+1)) ∧
        (IntegerRank (Grid.OnGrid P m) k ↔ RealDepth P (k+1)) := by
  obtain ⟨q,pq,bound,keep⟩ := denominator_bits P h
  refine ⟨q,pq,bound,fun m hm dvd k => ?_⟩
  have eq := keep m hm dvd k
  exact ⟨(grid_numerators P hm k).trans eq,eq.trans (real_iff P k)⟩

end SLC.IntegerHull
