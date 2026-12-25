import SLC.Paper.Separations
import SLC.Paper.Transfer

/-!
# The strict inclusion chain of Theorem 39

The five classes use the same integer matrices, with arbitrary dimensions
and numbers of rows. Rational matrices are expressible by clearing positive
denominators. C₁ and C₂ use the rational interpretation. The other three
classes vary the state domain. The conclusions here concern inclusions
and witnesses, without a complexity assertion.
-/

namespace SLC.Chain

variable {X K I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X] {A B : I → X →ₗ[K] K} {c : I → K}
  {a : ℕ → X →ₗ[K] K} {b : ℕ → K} {d : ℕ}

/-- Successively adding adjacent displacement blocks with unit weight
produces an ordinary path with d+1 edges, starting at the same point. -/
theorem Segment.path {x : X} {y : ℕ → X} (h : Segment A B c d x y) :
    PathFrom (Edge A B c) x (d+1) := by
  induction d generalizing x y with
  | zero =>
    refine ⟨fun t => Nat.casesOn t x (fun _ => x + y 0), rfl, ?_⟩
    rintro (_|t) ht
    · exact h.edge
    · omega
  | succ d ih =>
    have shorter := h.shorten (t := 1) zero_le_one
    simp only [one_smul] at shorter
    obtain ⟨z, hz, step⟩ := ih shorter
    refine ⟨fun t => Nat.casesOn t x z, rfl, ?_⟩
    rintro (_|t) ht
    · change Edge A B c x (z 0)
      rw [hz]
      exact h.edge
    · exact step t (Nat.lt_of_succ_lt_succ ht)

theorem Displacements.path (h : Displacements A B c d) :
    ∃ x, PathFrom (Edge A B c) x (d+1) := by
  obtain ⟨x, y, s⟩ := displacements_iff.mp h
  exact ⟨x, s.path⟩

/-- Any positive runtime bound is also a depth bound. -/
theorem rank_of_runtime [Fintype I] (hd : 1 ≤ d)
    (h : ∀ x, ¬ PathFrom (Edge A B c) x (d+1)) :
    ∃ a b, Rank (K := K) (Edge A B c) d a b := by
  apply (Dual.rank_iff_no_chain A B c hd).mpr
  intro chain
  obtain ⟨x, p⟩ := chain.path
  exact h x p

/-- On an infinite run, eventually every phase before j would be
strictly negative. While this holds, phase j must decrease at every
step. The Archimedean property ensures that it too becomes negative. -/
theorem Rank.terminates [Archimedean K] {R : X → X → Prop}
    (h : Rank R d a b) : ¬ Nontermination R := by
  rintro ⟨_, u, _, run⟩
  have neg (j : ℕ) (hj : j ≤ d) :
      ∃ N, ∀ t ≥ N, ∀ k < j, a k (u t) + b k < 0 := by
    induction j with
    | zero => exact ⟨0, fun _ _ k hk => (Nat.not_lt_zero k hk).elim⟩
    | succ j ih =>
      obtain ⟨N, early⟩ := ih (by omega)
      have step (t : ℕ) (ht : N ≤ t) : 1 ≤ a j (u t) - a j (u (t+1)) := by
        obtain ⟨i,_,on,_,drop⟩ := h _ _ (run t)
        exact drop _ (le_of_not_gt fun lt => (early t ht i lt).not_ge on)
      have bound (m : ℕ) : a j (u (N+m)) + m ≤ a j (u N) := by
        induction m with
        | zero => simp
        | succ m hi =>
          rw [Nat.cast_succ, ← Nat.add_assoc]
          linarith only [hi, step (N+m) (by omega)]
      obtain ⟨m, hm⟩ := exists_nat_gt (a j (u N) + b j)
      refine ⟨N+m, fun t ht k hk => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt | rfl
      · exact early t (by omega) k lt
      · have hmt : (m : K) ≤ ((t-N : ℕ) : K) := by exact_mod_cast (show m ≤ t-N by omega)
        have last := bound (t-N)
        rw [Nat.add_sub_of_le (by omega : N ≤ t)] at last
        linarith only [hm, hmt, last]
  obtain ⟨N, bad⟩ := neg d le_rfl
  obtain ⟨i, hi, on, _⟩ := h _ _ (run N)
  exact (bad N le_rfl i hi).not_ge on

end SLC.Chain

namespace SLC.Separations

/-- Bundle the finite dimensions so that all five sets have one type. -/
structure Loop where
  dim : ℕ
  rows : ℕ
  data : Rows dim rows

def C1 : Set Loop := {P | ∃ n : ℕ, ∀ z, ¬ PathFrom (Over ℚ P.data) z (n+1)}
def C2 : Set Loop := {P | ∃ d : ℕ, 1 ≤ d ∧ ∃ a b, Chain.Rank (K := ℚ) (Over ℚ P.data) d a b}
def C3 : Set Loop := {P | ¬ Nontermination (Over ℝ P.data)}
def C4 : Set Loop := {P | ¬ Nontermination (Over ℚ P.data)}
def C5 : Set Loop := {P | ∀ q : ℕ, 0 < q → ¬ Nontermination (Grid.OnGrid P.data q)}

theorem incl12 : C1 ⊆ C2 := by
  rintro P ⟨n, bound⟩
  let A := fun i => Chain.row (fun j => (P.data.A i j : ℚ))
  let B := fun i => Chain.row (fun j => (P.data.B i j : ℚ))
  let c := fun i => (P.data.rhs i : ℚ)
  refine ⟨n+1, Nat.succ_pos _, ?_⟩
  apply Chain.rank_of_runtime (A := A) (B := B) (c := c) (d := n+1) (by omega)
  rintro x ⟨u, start, path⟩
  exact bound x ⟨u, start, fun t ht => path t (by omega)⟩

private theorem over_real (P : Loop) :
    Chain.Edge (Transfer.realRows (fun i j => (P.data.A i j : ℚ)))
      (Transfer.realRows (fun i j => (P.data.B i j : ℚ)))
      (Transfer.realRhs (fun i => (P.data.rhs i : ℚ))) = Over ℝ P.data := by
  funext x y
  simp [Chain.Edge, Chain.row_apply, Transfer.realRows, Transfer.up, Transfer.realRhs, Over]

/-- The runtime class is unchanged by passing to real states. -/
theorem c1_real (P : Loop) :
    P ∈ C1 ↔ ∃ n : ℕ, ∀ z, ¬ PathFrom (Over ℝ P.data) z (n+1) := by
  apply exists_congr
  intro n
  have eq := Transfer.runtime_iff
    (fun i j => (P.data.A i j : ℚ)) (fun i j => (P.data.B i j : ℚ))
    (fun i => (P.data.rhs i : ℚ)) n
  rw [over_real P] at eq
  exact eq

/-- Finite rational depth and finite real depth define the same class. -/
theorem c2_real (P : Loop) :
    P ∈ C2 ↔ ∃ d : ℕ, 1 ≤ d ∧ ∃ a b, Chain.Rank (K := ℝ) (Over ℝ P.data) d a b := by
  apply exists_congr
  intro d
  apply and_congr_right
  intro hd
  have eq := Transfer.rank_iff
    (fun i j => (P.data.A i j : ℚ)) (fun i j => (P.data.B i j : ℚ))
    (fun i => (P.data.rhs i : ℚ)) hd
  rw [over_real P] at eq
  exact eq

theorem incl23 : C2 ⊆ C3 := by
  intro P h
  obtain ⟨_, _, _, _, r⟩ := (c2_real P).mp h
  exact r.terminates

theorem incl34 : C3 ⊆ C4 := by
  rintro P no ⟨_, u, _, path⟩
  apply no
  refine ⟨_, fun n j => (u n j : ℝ), rfl, fun t i => ?_⟩
  have h := (Rat.cast_le (K := ℝ)).mpr (path t i)
  simpa only [Rat.cast_intCast, Rat.cast_add, Rat.cast_sum, Rat.cast_mul] using h

theorem incl45 : C4 ⊆ C5 := by
  rintro P no q hq ⟨_, u, _, path⟩
  apply no
  exact ⟨_, fun n j => (u n j : ℚ) / q, rfl, fun t => (Grid.grid_iff _ hq _ _).mp (path t)⟩

theorem witness1 : (⟨1,3,mat1⟩ : Loop) ∈ C2 \ C1 := by
  constructor
  · refine ⟨1, le_rfl, fun _ => Chain.row ![(1 : ℚ)], fun _ => 0, ?_⟩
    change Chain.Rank (Over ℚ mat1) _ _ _
    rw [mat1_eq]
    exact s1_rank
  · rintro ⟨n, bound⟩
    obtain ⟨z, path⟩ := s1_paths (K := ℚ) (n+1)
    apply bound z
    change PathFrom (Over ℚ mat1) z (n+1)
    rwa [mat1_eq]

theorem witness2 : (⟨2,6,mat2⟩ : Loop) ∈ C3 \ C2 := by
  constructor
  · change ¬ Nontermination (Over ℝ mat2)
    rw [mat2_eq]
    exact Doubling.terminates
  · rintro ⟨d, _, a, b, rank⟩
    change Chain.Rank (Over ℚ mat2) d a b at rank
    rw [mat2_eq] at rank
    exact s2_no_rank _ _ _ rank

theorem witness3 : (⟨2,5,mat3⟩ : Loop) ∈ C4 \ C3 :=
  ⟨fun h => s3_rational (mat3_runs.mp h), fun h => h (mat3_runs.mpr s3_real)⟩

theorem witness4 : (⟨1,3,mat4⟩ : Loop) ∈ C5 \ C4 :=
  ⟨mat4_no_grid, fun h => h (mat4_runs.mpr s4_rational)⟩

/-- Theorem 39, the strictness assertion. The four explicit
matrices distinguish successive properties. -/
theorem strict_inclusions :
    C1 ⊂ C2 ∧ C2 ⊂ C3 ∧ C3 ⊂ C4 ∧ C4 ⊂ C5 :=
  ⟨⟨incl12, fun h => witness1.2 (h witness1.1)⟩,
   ⟨incl23, fun h => witness2.2 (h witness2.1)⟩,
   ⟨incl34, fun h => witness3.2 (h witness3.1)⟩,
   ⟨incl45, fun h => witness4.2 (h witness4.1)⟩⟩
/-- Clearing one common denominator preserves the real and rational
relations used in the five classes. It is applied once to both matrices
and the right side, regardless of the state domain. -/
theorem over_clear {d r : ℕ} (A B : Matrix (Fin r) (Fin d) ℚ) (h : Fin r → ℚ)
    (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y : Fin d → K) :
    Over K (clearRows A B h) x y ↔
      ∀ i, (h i : K) ≤ (∑ j, (A i j : K) * x j) + ∑ j, (B i j : K) * y j := by
  let M : Matrix (Fin r) (Option (Fin d ⊕ Fin d)) ℚ :=
    Matrix.of fun i k => match k with
      | none => h i
      | some (.inl j) => A i j
      | some (.inr j) => B i j
  have numA (i j) : (clearRows A B h).A i j = M.num i (some (.inl j)) := by
    change (∑ k, M.num i (some (.inl k)) * Rows.unitVec j k) +
      (∑ k, M.num i (some (.inr k)) * 0) = _
    simp [Rows.unitVec, mul_ite]
  have numB (i j) : (clearRows A B h).B i j = M.num i (some (.inr j)) := by
    change (∑ k, M.num i (some (.inl k)) * 0) +
      (∑ k, M.num i (some (.inr k)) * Rows.unitVec j k) = _
    simp [Rows.unitVec, mul_ite]
  have numH (i) : (clearRows A B h).rhs i = M.num i none := rfl
  have den : 0 < M.den := Nat.pos_of_ne_zero M.den_ne_zero
  have pos : (0 : K) < M.den := Nat.cast_pos.mpr den
  have scaled (i j) : (M.num i j : K) = (M i j : K) * M.den := by
    have he : (M.num i j : ℚ) = M i j * M.den :=
      (div_eq_iff (Nat.cast_pos.mpr den).ne').mp (M.num_div_den i j)
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using
      congrArg (fun v : ℚ => (v : K)) he
  apply forall_congr'
  intro i
  rw [← mul_le_mul_iff_left₀ pos (b := (h i : K))]
  simp only [numA, numB, numH, scaled]
  simp only [M, Matrix.of_apply, add_mul, Finset.sum_mul, mul_right_comm]

/-- The same positive scaling preserves every fixed denominator q. -/
theorem grid_clear {d r : ℕ} (A B : Matrix (Fin r) (Fin d) ℚ) (h : Fin r → ℚ)
    (q : ℕ) (hq : 0 < q) (x y : Vec d) :
    Grid.OnGrid (clearRows A B h) q x y ↔
      ∀ i, h i ≤ (∑ j, A i j * (x j / (q : ℚ))) + ∑ j, B i j * (y j / (q : ℚ)) := by
  rw [Grid.grid_iff _ hq]
  have eq := over_clear A B h ℚ (fun j => x j / (q : ℚ)) (fun j => y j / (q : ℚ))
  simpa only [Over, Rat.cast_id] using eq

/-- Simultaneous magnitude bound on all matrix and right-hand side entries. -/
def BoundedEntries (P : Loop) (H : ℕ) : Prop :=
  ∀ i, (P.data.rhs i).natAbs ≤ H ∧
    (∀ j, (P.data.A i j).natAbs ≤ H) ∧ ∀ j, (P.data.B i j).natAbs ≤ H

end SLC.Separations
