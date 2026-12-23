import SLC.Paper.ChainDefs
import Mathlib.Tactic.Linarith
import SLC.Covers

/-!
# Multiphase rankings exclude displacement chains

Proposition 18, first implication. A chain of length parameter `d` has
one inhomogeneous inequality block and `d` homogeneous blocks. The
first component drops on every edge. This forces its linear part to be
nonpositive on the homogeneous displacements. Add a sufficiently large
multiple of the next block to each block. The new source makes the first
component negative, and all homogeneous blocks respect the extra guard.
The proof works over any linearly ordered field.
-/

namespace SLC.Chain

variable {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X]
  {A B : I → X →ₗ[K] K} {c : I → K} {a : ℕ → X →ₗ[K] K} {b : ℕ → K}
  {d : ℕ} {x : X} {y : ℕ → X}

/-- Formula (13), with the witnesses made explicit. -/
structure Segment (A B : I → X →ₗ[K] K) (c : I → K) (d : ℕ) (x : X) (y : ℕ → X) :
    Prop where
  first : ∀ i, c i ≤ A i x + B i x + B i (y 0)
  later : ∀ j < d, ∀ i, 0 ≤ A i (y j) + B i (y j) + B i (y (j+1))

omit [IsStrictOrderedRing K] in
theorem displacements_iff : Displacements A B c d ↔ ∃ x y, Segment A B c d x y := by
  constructor
  · rintro ⟨x,y,h₁,h₂⟩
    exact ⟨x,y,h₁,h₂⟩
  · rintro ⟨x,y,h⟩
    exact ⟨x,y,h.first,h.later⟩

omit [IsStrictOrderedRing K] in
theorem Segment.edge (h : Segment A B c d x y) : Edge A B c x (x + y 0) := by
  intro i
  rw [map_add,← add_assoc]
  exact h.first i

/-- A homogeneous block may be added with arbitrary nonnegative weight. -/
theorem Segment.ray (h : Segment A B c d x y) {j : ℕ} (hj : j < d)
    {t : K} (ht : 0 ≤ t) :
    Edge A B c (x + t • y j) ((x + t • y j) + (y 0 + t • y (j+1))) := by
  intro i
  simp only [map_add, map_smul, smul_eq_mul]
  linarith only [h.first i, mul_nonneg ht (h.later j hj i)]

/-- The one-step shortening used to remove the first phase. -/
theorem Segment.shorten (h : Segment A B c (d+1) x y) {t : K} (ht : 0 ≤ t) :
    Segment A B c d (x + t • y 0) (fun j => y j + t • y (j+1)) := by
  constructor
  · intro i
    simp only [map_add, map_smul, smul_eq_mul]
    linarith only [h.first i, mul_nonneg ht (h.later 0 (Nat.succ_pos d) i)]
  · intro j hj i
    simp only [map_add, map_smul, smul_eq_mul]
    linarith only [h.later j (Nat.lt_succ_of_lt hj) i,
      mul_nonneg ht (h.later (j+1) (Nat.succ_lt_succ hj) i)]

theorem Rank.first {R : X → X → Prop} (rank : Rank R d a b)
    {u v : X} (edge : R u (u+v)) : a 0 v ≤ -1 := by
  obtain ⟨i,_,_,_,drop⟩ := rank _ _ edge
  have h := drop 0 (Nat.zero_le i)
  rw [map_add] at h
  linarith only [h]

/-- The gradient of the first component is nonpositive on all later
displacements. A positive value could cancel the initial decrement. -/
theorem Segment.gradient (h : Segment A B c d x y)
    (rank : Rank (Edge A B c) d a b) (j : ℕ) (hj : j ≤ d) : a 0 (y j) ≤ 0 := by
  have initial := rank.first h.edge
  cases j with
  | zero => linarith only [initial]
  | succ j =>
    by_contra! pos
    let t := -(a 0 (y 0)) / a 0 (y (j+1))
    have ht : 0 ≤ t := div_nonneg (by linarith only [initial]) pos.le
    have hit := rank.first (h.ray (Nat.lt_of_succ_le hj) ht)
    rw [map_add, map_smul, smul_eq_mul] at hit
    have cancel : t * a 0 (y (j+1)) = -a 0 (y 0) := div_mul_cancel₀ _ pos.ne'
    linarith only [hit,cancel]

private def insert {T : Type} (z : T) (f : I → T) : Option I → T
  | none => z
  | some i => f i

private theorem Rank.tail (rank : Rank (Edge A B c) (d+1) a b) :
    Rank (Edge (insert (-a 0) A) (insert 0 B) (insert (b 0 + 1) c)) d
      (fun j => a (j+1)) (fun j => b (j+1)) := by
  intro u v r
  have edge : Edge A B c u v := fun i => r (some i)
  have guard : b 0 + 1 ≤ -a 0 u + 0 := r none
  obtain ⟨i,hi,on,off,drop⟩ := rank u v edge
  cases i with
  | zero => linarith only [guard,on]
  | succ i =>
    exact ⟨i, Nat.lt_of_succ_lt_succ hi, on,
      fun j hj => off _ (Nat.succ_lt_succ hj), fun j hj => drop _ (Nat.succ_le_succ hj)⟩

private theorem Segment.remove (h : Segment A B c (d+1) x y)
    (rank : Rank (Edge A B c) (d+1) a b) :
    Displacements (insert (-a 0) A) (insert 0 B) (insert (b 0 + 1) c) d := by
  let t := max 0 (a 0 x + b 0 + 1)
  have ht : 0 ≤ t := le_max_left _ _
  have big : a 0 x + b 0 + 1 ≤ t := le_max_right _ _
  have g := h.shorten ht
  refine ⟨x + t • y 0, fun j => y j + t • y (j+1), ?_, ?_⟩
  · rintro (_|i)
    · change b 0 + 1 ≤ -a 0 (x + t • y 0) + 0 + 0
      rw [map_add,map_smul,smul_eq_mul]
      linarith only [big, mul_le_mul_of_nonneg_left (rank.first h.edge) ht]
    · exact g.first i
  · rintro j hj (_|i)
    · change 0 ≤ -a 0 (y j + t • y (j+1)) + 0 + 0
      rw [map_add,map_smul,smul_eq_mul]
      have left := h.gradient rank j (by omega)
      have right := h.gradient rank (j+1) (by omega)
      linarith only [left,mul_nonpos_of_nonneg_of_nonpos ht right]
    · exact g.later j hj i

/-- Proposition 18, forward implication for (13), including the empty
relation. No finiteness assumptions on the row set are needed. -/
theorem rank_no_chain (rank : Rank (Edge A B c) d a b) : ¬ Displacements A B c d := by
  induction d generalizing I a b with
  | zero =>
    intro h
    obtain ⟨x,y,s⟩ := displacements_iff.mp h
    obtain ⟨i,hi,_⟩ := rank _ _ s.edge
    exact Nat.not_lt_zero _ hi
  | succ d ih =>
    intro h
    obtain ⟨x,y,s⟩ := displacements_iff.mp h
    exact ih rank.tail (s.remove rank)

/-- The natural-number presentation agrees with the original project
definition for rational-valued components. -/
theorem rank_iff_multiphase {V : Type} [AddCommGroup V] [Module ℚ V]
    {R : V → V → Prop} {k : ℕ} {l : ℕ → V →ₗ[ℚ] ℚ} {g : ℕ → ℚ} :
    Rank R (k+1) l g ↔
      Ranking.Multiphase R (fun (i : Fin (k+1)) x => l i.val x + g i.val) := by
  constructor
  · intro h u v e
    obtain ⟨i,hi,on,off,drop⟩ := h u v e
    refine ⟨⟨i,hi⟩, on, fun j hj => off j.val hj, fun j hj => ?_⟩
    rw [add_sub_add_right_eq_sub]
    exact drop j.val hj
  · intro h u v e
    obtain ⟨i,on,off,drop⟩ := h u v e
    refine ⟨i.val,i.isLt,on,fun j hj => off ⟨j,hj.trans i.isLt⟩ hj,fun j hj => ?_⟩
    have dec := drop ⟨j,hj.trans_lt i.isLt⟩ hj
    rwa [add_sub_add_right_eq_sub] at dec

/-- The matrix instance of Proposition 18. The quantified arrays have
exactly the source and target columns of the original system. -/
theorem matrix_rank_no_chain {n m : ℕ} (U V : Fin m → Fin n → K) (w : Fin m → K)
    {f : ℕ → Fin n → K} {g : ℕ → K}
    (rank : Rank (fun x z => ∀ i, w i ≤ (∑ j, U i j * x j) + ∑ j, V i j * z j)
      d (fun t => row (f t)) g) :
    ¬ Displacements (fun i => row (U i)) (fun i => row (V i)) w d :=
  rank_no_chain rank

end SLC.Chain
