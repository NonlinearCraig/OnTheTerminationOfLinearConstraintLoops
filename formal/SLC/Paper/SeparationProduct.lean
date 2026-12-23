import SLC.Paper.SeparationChain

/-!
# Lemma 40, the synchronous product

Put both matrices in block diagonal form. Paths and displacement
chains combine at the same finite length. For a common-grid run,
the product of the two denominators works for both factors.
-/

namespace SLC.Separations

namespace Sync

variable {d e r s : ℕ} {K : Type}

/-- Build additive rows from the two rectangular integer matrices. -/
def rows (A B : Fin r → Vec d) (c : Vec r) : Rows d r where
  rhs := c
  lhs := fun i => AddMonoidHom.mk' (fun z =>
    (∑ j, A i j * z.1 j) + ∑ j, B i j * z.2 j)
    (by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      omega)

@[simp] theorem rows_A (A B : Fin r → Vec d) (c : Vec r) : (rows A B c).A = A := by
  funext i j
  simp [Rows.A, rows, Rows.unitVec, mul_ite]

@[simp] theorem rows_B (A B : Fin r → Vec d) (c : Vec r) : (rows A B c).B = B := by
  funext i j
  simp [Rows.B, rows, Rows.unitVec, mul_ite]

@[simp] theorem rows_rhs (A B : Fin r → Vec d) (c : Vec r) : (rows A B c).rhs = c := rfl

def diag (A : Fin r → Vec d) (B : Fin s → Vec e) : Fin (r+s) → Vec (d+e) :=
  Fin.append (fun i => Fin.append (A i) (0 : Vec e)) (fun i => Fin.append (0 : Vec d) (B i))

def left (x : Fin (d+e) → K) : Fin d → K := fun i => x (Fin.castAdd e i)
def right (x : Fin (d+e) → K) : Fin e → K := fun i => x (Fin.natAdd d i)

@[simp] theorem left_pair (x : Fin d → K) (y : Fin e → K) :
    left (Fin.append x y) = x := funext (Fin.append_left x y)

@[simp] theorem right_pair (x : Fin d → K) (y : Fin e → K) :
    right (Fin.append x y) = y := funext (Fin.append_right x y)

@[simp] theorem left_add [Add K] (x y : Fin (d+e) → K) :
    left (x+y) = left x + left y := rfl

@[simp] theorem right_add [Add K] (x y : Fin (d+e) → K) :
    right (x+y) = right x + right y := rfl

end Sync

open Sync

/-- The same construction for all five classes. Each matrix has
the sum of the two row counts and the sum of the two dimensions. -/
def product (P Q : Loop) : Loop :=
  ⟨P.dim + Q.dim, P.rows + Q.rows,
    rows (diag P.data.A Q.data.A) (diag P.data.B Q.data.B)
      (Fin.append P.data.rhs Q.data.rhs)⟩

theorem product_size (P Q : Loop) :
    (product P Q).dim = P.dim + Q.dim ∧
    (product P Q).rows = P.rows + Q.rows := ⟨rfl, rfl⟩

/-- There are no new nonzero entries in the block diagonal construction. -/
theorem product_bounded_entries_iff (P Q : Loop) (H : ℕ) :
    BoundedEntries (product P Q) H ↔ BoundedEntries P H ∧ BoundedEntries Q H := by
  simp [BoundedEntries, product, diag, Fin.forall_fin_add]

theorem product_bounded_entries {P Q : Loop} {H : ℕ}
    (hp : BoundedEntries P H) (hq : BoundedEntries Q H) :
    BoundedEntries (product P Q) H :=
  (product_bounded_entries_iff P Q H).mpr ⟨hp, hq⟩

namespace Sync

variable {K : Type}

section Field

variable [Field K] [LinearOrder K]

/-- Scale 1 gives ordinary rows and 0 gives homogeneous rows. -/
def atScale (P : Loop) (u : K) (x y : Fin P.dim → K) : Prop :=
  ∀ i, u * P.data.rhs i ≤
    (∑ j, (P.data.A i j : K) * x j) + ∑ j, (P.data.B i j : K) * y j

theorem atScale_one (P : Loop) (x y : Fin P.dim → K) :
    atScale P 1 x y ↔ Over K P.data x y := by simp only [atScale, Over, one_mul]

theorem scale_iff (P Q : Loop) (u : K) (x y : Fin (P.dim+Q.dim) → K) :
    atScale (product P Q) u x y ↔
      atScale P u (left x) (left y) ∧ atScale Q u (right x) (right y) := by
  unfold atScale
  simp only [product, rows_rhs, rows_A, rows_B, Fin.forall_fin_add,
    Fin.sum_univ_add, diag, Fin.append_left, Fin.append_right, Pi.zero_apply,
    Int.cast_zero, zero_mul, Finset.sum_const_zero, zero_add, add_zero, left, right]

theorem over_iff (P Q : Loop) (x y : Fin (P.dim+Q.dim) → K) :
    Over K (product P Q).data x y ↔
      Over K P.data (left x) (left y) ∧ Over K Q.data (right x) (right y) := by
  simpa only [atScale_one] using scale_iff P Q (1 : K) x y

theorem paths (P Q : Loop) (n : ℕ) :
    (∃ x, PathFrom (Over K (product P Q).data) x n) ↔
      (∃ x, PathFrom (Over K P.data) x n) ∧ (∃ x, PathFrom (Over K Q.data) x n) := by
  constructor
  · rintro ⟨_,u,_,path⟩
    exact ⟨⟨_,fun t => left (u t),rfl,fun t ht => ((over_iff P Q _ _).mp (path t ht)).1⟩,
      ⟨_,fun t => right (u t),rfl,fun t ht => ((over_iff P Q _ _).mp (path t ht)).2⟩⟩
  · rintro ⟨⟨_,x,_,p⟩,⟨_,y,_,q⟩⟩
    refine ⟨_,fun t => Fin.append (x t) (y t),rfl,fun t ht => ?_⟩
    rw [over_iff, left_pair, left_pair, right_pair, right_pair]
    exact ⟨p t ht, q t ht⟩

theorem runs (P Q : Loop) :
    Nontermination (Over K (product P Q).data) ↔
      Nontermination (Over K P.data) ∧ Nontermination (Over K Q.data) := by
  constructor
  · rintro ⟨_,u,_,path⟩
    exact ⟨⟨_,fun t => left (u t),rfl,fun t => ((over_iff P Q _ _).mp (path t)).1⟩,
      ⟨_,fun t => right (u t),rfl,fun t => ((over_iff P Q _ _).mp (path t)).2⟩⟩
  · rintro ⟨⟨_,x,_,p⟩,⟨_,y,_,q⟩⟩
    refine ⟨_,fun t => Fin.append (x t) (y t),rfl,fun t => ?_⟩
    rw [over_iff, left_pair, left_pair, right_pair, right_pair]
    exact ⟨p t, q t⟩

end Field

/-- Formula (13), on a bundled input. -/
def hasChain (P : Loop) (d : ℕ) : Prop :=
  ∃ (x : Fin P.dim → ℚ) (y : ℕ → Fin P.dim → ℚ),
    atScale P 1 x (x + y 0) ∧
    ∀ t < d, atScale P 0 (y t) (y t + y (t+1))

theorem rank_iff (P : Loop) (d : ℕ) (hd : 1 ≤ d) :
    (∃ a b, Chain.Rank (K := ℚ) (Over ℚ P.data) d a b) ↔ ¬ hasChain P d := by
  let A := fun i => Chain.row (fun j => (P.data.A i j : ℚ))
  let B := fun i => Chain.row (fun j => (P.data.B i j : ℚ))
  let c := fun i => (P.data.rhs i : ℚ)
  have eq : Chain.Displacements A B c d ↔ hasChain P d := by
    simp only [Chain.Displacements, A, B, c, hasChain, atScale, Chain.row_apply,
      one_mul, zero_mul, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_assoc]
  exact (Dual.rank_iff_no_chain A B c hd).trans (not_congr eq)

theorem chains (P Q : Loop) (d : ℕ) :
    hasChain (product P Q) d ↔ hasChain P d ∧ hasChain Q d := by
  constructor
  · rintro ⟨x,y,start,later⟩
    have h := (scale_iff P Q _ _ _).mp start
    have g (t : ℕ) (ht : t < d) := (scale_iff P Q _ _ _).mp (later t ht)
    exact ⟨⟨left x, fun t => left (y t), h.1, fun t ht => (g t ht).1⟩,
      ⟨right x, fun t => right (y t), h.2, fun t ht => (g t ht).2⟩⟩
  · rintro ⟨⟨x,y,h₁,h₂⟩,⟨z,w,g₁,g₂⟩⟩
    refine ⟨Fin.append x z, fun t => Fin.append (y t) (w t), ?_, ?_⟩
    · rw [scale_iff, left_add, right_add]
      simpa only [left_pair, right_pair] using And.intro h₁ g₁
    · intro t ht
      rw [scale_iff, left_add, right_add]
      simpa only [left_pair, right_pair] using And.intro (h₂ t ht) (g₂ t ht)

theorem grid_iff (P Q : Loop) {q : ℕ} (hq : 0 < q)
    (x y : Vec (P.dim+Q.dim)) :
    Grid.OnGrid (product P Q).data q x y ↔
      Grid.OnGrid P.data q (left x) (left y) ∧ Grid.OnGrid Q.data q (right x) (right y) := by
  rw [Grid.grid_iff _ hq, Grid.grid_iff _ hq, Grid.grid_iff _ hq]
  exact over_iff P Q (fun j => (x j : ℚ) / q) (fun j => (y j : ℚ) / q)

theorem grids (P Q : Loop) {q : ℕ} (hq : 0 < q) :
    Nontermination (Grid.OnGrid (product P Q).data q) ↔
      Nontermination (Grid.OnGrid P.data q) ∧ Nontermination (Grid.OnGrid Q.data q) := by
  constructor
  · rintro ⟨_,u,_,path⟩
    exact ⟨⟨_,fun t => left (u t),rfl,fun t => ((grid_iff P Q hq _ _).mp (path t)).1⟩,
      ⟨_,fun t => right (u t),rfl,fun t => ((grid_iff P Q hq _ _).mp (path t)).2⟩⟩
  · rintro ⟨⟨_,x,_,p⟩,⟨_,y,_,q'⟩⟩
    refine ⟨_,fun t => Fin.append (x t) (y t),rfl,fun t => ?_⟩
    rw [grid_iff P Q hq, left_pair, left_pair, right_pair, right_pair]
    exact ⟨p t, q' t⟩

/-- A grid execution stays on any grid with a multiple of the denominator. -/
theorem refine_grid {q k : ℕ} (P : Loop) (hq : 0 < q) (hk : 0 < k)
    (run : Nontermination (Grid.OnGrid P.data q)) :
    Nontermination (Grid.OnGrid P.data (q*k)) := by
  obtain ⟨_,x,_,steps⟩ := run
  refine ⟨_,fun t j => x t j * (k:ℤ), rfl, fun t => ?_⟩
  have kn : (k : ℚ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
  rw [Grid.grid_iff _ (Nat.mul_pos hq hk)]
  simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_div_mul_right _ _ kn]
  exact (Grid.grid_iff P.data hq _ _).mp (steps t)

end Sync

theorem product_C1 (P Q : Loop) : product P Q ∈ C1 ↔ P ∈ C1 ∨ Q ∈ C1 := by
  constructor
  · rintro ⟨n,b⟩
    by_cases h : ∃ x, PathFrom (Over ℚ P.data) x (n+1)
    · refine .inr ⟨n, fun y p => ?_⟩
      obtain ⟨z,r⟩ := (paths P Q (n+1)).mpr ⟨h,y,p⟩
      exact b z r
    · exact .inl ⟨n, fun x r => h ⟨x,r⟩⟩
  · rintro (⟨n,b⟩|⟨n,b⟩)
    · refine ⟨n, fun z r => ?_⟩
      obtain ⟨x,p⟩ := ((paths P Q (n+1)).mp ⟨z,r⟩).1
      exact b x p
    · refine ⟨n, fun z r => ?_⟩
      obtain ⟨y,p⟩ := ((paths P Q (n+1)).mp ⟨z,r⟩).2
      exact b y p

theorem product_C2 (P Q : Loop) : product P Q ∈ C2 ↔ P ∈ C2 ∨ Q ∈ C2 := by
  constructor
  · rintro ⟨d,hd,b⟩
    have no := (rank_iff _ _ hd).mp b
    by_cases h : hasChain P d
    · exact .inr ⟨d,hd,(rank_iff Q d hd).mpr (fun g => no ((chains P Q d).mpr ⟨h,g⟩))⟩
    · exact .inl ⟨d,hd,(rank_iff P d hd).mpr h⟩
  · rintro (⟨d,hd,b⟩|⟨d,hd,b⟩)
    · exact ⟨d,hd,(rank_iff _ _ hd).mpr (fun h => (rank_iff P d hd).mp b ((chains P Q d).mp h).1)⟩
    · exact ⟨d,hd,(rank_iff _ _ hd).mpr (fun h => (rank_iff Q d hd).mp b ((chains P Q d).mp h).2)⟩

theorem product_C3 (P Q : Loop) : product P Q ∈ C3 ↔ P ∈ C3 ∨ Q ∈ C3 :=
  (not_congr (runs (K := ℝ) P Q)).trans not_and_or

theorem product_C4 (P Q : Loop) : product P Q ∈ C4 ↔ P ∈ C4 ∨ Q ∈ C4 :=
  (not_congr (runs (K := ℚ) P Q)).trans not_and_or

theorem product_C5 (P Q : Loop) : product P Q ∈ C5 ↔ P ∈ C5 ∨ Q ∈ C5 := by
  constructor
  · intro h
    by_cases hx : P ∈ C5
    · exact .inl hx
    · right
      change ¬ ∀ q : ℕ, 0 < q → ¬ Nontermination (Grid.OnGrid P.data q) at hx
      push Not at hx
      obtain ⟨q,hq,p⟩ := hx
      intro k hk u
      apply h (q*k) (Nat.mul_pos hq hk)
      apply (grids P Q (Nat.mul_pos hq hk)).mpr
      exact ⟨refine_grid P hq hk p, by rw [Nat.mul_comm]; exact refine_grid Q hk hq u⟩
  · rintro (p|q) k hk r
    · exact p k hk ((grids P Q hk).mp r).1
    · exact q k hk ((grids P Q hk).mp r).2

end SLC.Separations
