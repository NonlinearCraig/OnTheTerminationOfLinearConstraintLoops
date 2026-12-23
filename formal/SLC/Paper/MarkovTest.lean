import SLC.Paper.MarkovTestDefs

/-!
# Theorem 51. From a finite orbit to the runtime of a deterministic loop

The separator is static, the register evolves by the transpose of the
given matrix, and a freely scaled clock enforces exact initialization.
-/

namespace SLC.Markov
open Matrix Reachable

noncomputable section
variable {m n : ℕ} {K : Type} [Field K]
  (P : Matrix (Fin n) (Fin n) K) (p : Fin n → K) (a b : Fin m → Fin n) (N : ℕ)

/-- The matrix whose rows have the indicated coordinate differences. -/
def H : Matrix (Fin m) (Fin n) K :=
  Matrix.of fun i => Pi.single (a i) 1 - Pi.single (b i) 1

theorem H_apply (v : Fin n → K) :
    H a b *ᵥ v = fun i => v (a i) - v (b i) := by
  funext i
  change ((Pi.single (a i) 1 : Fin n → K) - Pi.single (b i) 1) ⬝ᵥ v = _
  rw [sub_dotProduct, single_dotProduct, single_dotProduct, one_mul, one_mul]

/-- The register started at the transpose of H applied to the separator. -/
def reg (x : Fin m → K) (j : ℕ) : Fin n → K :=
  (Pᵀ ^ j) *ᵥ ((H a b)ᵀ *ᵥ x)

theorem reg_zero (x : Fin m → K) : reg P a b x 0 = (H a b)ᵀ *ᵥ x := by
  rw [reg, pow_zero, one_mulVec]

theorem reg_succ (x : Fin m → K) (j : ℕ) :
    reg P a b x (j+1) = Pᵀ *ᵥ reg P a b x j := by
  rw [reg, pow_succ', ← mulVec_mulVec]
  rfl

theorem reg_pairing (x : Fin m → K) (j : ℕ) :
    reg P a b x j ⬝ᵥ p = x ⬝ᵥ H a b *ᵥ ((P ^ j) *ᵥ p) := by
  rw [reg, ← transpose_pow, mulVec_transpose, ← dotProduct_mulVec,
    mulVec_transpose, ← dotProduct_mulVec]

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The sign in the finite separation lemma is reversed to obtain
the guard of the deterministic loop. -/
theorem separator : (¬ Hit P p a b N) ↔
    ∃ x, ∀ j ≤ N, 1 ≤ reg P a b x j ⬝ᵥ p := by
  rw [hit_iff, separate]
  constructor
  · rintro ⟨x, h⟩
    refine ⟨-x, fun j hj => ?_⟩
    rw [reg_pairing, H_apply, neg_dotProduct, le_neg]
    exact h ⟨j, Nat.lt_succ_of_le hj⟩
  · rintro ⟨x, h⟩
    refine ⟨-x, fun j => ?_⟩
    have hj := h j.val (Nat.le_of_lt_succ j.isLt)
    rw [reg_pairing, H_apply] at hj
    change (-x) ⬝ᵥ _ ≤ _
    rw [neg_dotProduct, neg_le_neg_iff]
    exact hj

/-- Registers are ordered x, y, s, t. -/
abbrev State (m n : ℕ) (K : Type) := (Fin m → K) × (Fin n → K) × K × K

def update (z : State m n K) : State m n K :=
  (z.1, Pᵀ *ᵥ z.2.1, z.2.2.1, z.2.2.2 + z.2.2.1)

structure Guard (z : State m n K) : Prop where
  scale : 1 ≤ z.2.2.1
  lower : 0 ≤ z.2.2.2
  upper : z.2.2.2 ≤ N * z.2.2.1
  init : ∀ i, |z.2.1 i - ((H a b)ᵀ *ᵥ z.1) i| ≤ z.2.2.2
  sep : 1 ≤ z.2.1 ⬝ᵥ p

/-- The test is imposed at the source of each transition. -/
def Step (z w : State m n K) : Prop := Guard p a b N z ∧ w = update P z

omit [IsStrictOrderedRing K] in
theorem deterministic {z u v : State m n K}
    (h : Step P p a b N z u) (g : Step P p a b N z v) : u = v := h.2.trans g.2.symm

/-- A full path is pinned to clock zero, since its last guard is tested
after N clock increments. -/
theorem initial {z : ℕ → State m n K}
    (h : ∀ j < N+1, Step P p a b N (z j) (z (j+1))) :
    (z 0).2.2.2 = 0 ∧ (z 0).2.1 = (H a b)ᵀ *ᵥ (z 0).1 := by
  have clocks (j : ℕ) (hj : j ≤ N) :
      (z j).2.2.1 = (z 0).2.2.1 ∧ (z j).2.2.2 = (z 0).2.2.2 + j * (z 0).2.2.1 := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨s, t⟩ := ih (by omega)
      rw [(h j (by omega)).2]
      simp only [update, s, t, Nat.cast_succ, add_mul, one_mul, add_assoc, and_self]
  have last := (h N (Nat.lt_succ_self _)).1.upper
  rw [(clocks N le_rfl).1, (clocks N le_rfl).2] at last
  have first := (h 0 (Nat.succ_pos _)).1
  have zero : (z 0).2.2.2 = 0 := le_antisymm (by linarith only [last]) first.lower
  refine ⟨zero, ?_⟩
  funext i
  have init := first.init i
  rw [zero] at init
  exact sub_eq_zero.mp (abs_nonpos_iff.mp init)

/-- The clock and register guards of a full path yield a separator. -/
theorem of_path {z₀ : State m n K} (path : PathFrom (Step P p a b N) z₀ (N+1)) :
    ¬ Hit P p a b N := by
  obtain ⟨z, _, h⟩ := path
  apply (separator P p a b N).mpr
  refine ⟨(z 0).1, fun j hj => ?_⟩
  have reg_eq : (z j).2.1 = reg P a b (z 0).1 j := by
    induction j with
    | zero => rw [reg_zero]; exact (initial P p a b N h).2
    | succ j ih =>
      rw [(h j (by omega)).2, reg_succ]
      exact congrArg (fun y => Pᵀ *ᵥ y) (ih (by omega))
  rw [← reg_eq]
  exact (h j (Nat.lt_succ_of_le hj)).1.sep

/-- A single finite sum bounds every later deviation. No Archimedean
hypothesis is needed on the ordered field. -/
theorem scale_exists (x : Fin m → K) :
    ∃ s : K, 1 ≤ s ∧ ∀ j ≤ N, ∀ i,
      |reg P a b x j i - ((H a b)ᵀ *ᵥ x) i| ≤ (j : K) * s := by
  let D (j : Fin (N+1)) (i : Fin n) := |reg P a b x j.val i - ((H a b)ᵀ *ᵥ x) i|
  have nn (j i) : 0 ≤ D j i := abs_nonneg _
  have row (j) : 0 ≤ ∑ i, D j i := Finset.sum_nonneg fun i _ => nn j i
  let s := 1 + ∑ j, ∑ i, D j i
  have one : 1 ≤ s := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => row j)
  refine ⟨s, one, ?_⟩
  rintro (_ | j) hj i
  · simp [reg_zero]
  · let l : Fin (N+1) := ⟨j+1, Nat.lt_succ_of_le hj⟩
    have h₁ : D l i ≤ ∑ k, D l k :=
      Finset.single_le_sum (fun k _ => nn l k) (Finset.mem_univ i)
    have h₂ : ∑ i, D l i ≤ ∑ k, ∑ i, D k i :=
      Finset.single_le_sum (fun k _ => row k) (Finset.mem_univ l)
    have h₃ : (1 : K) ≤ ((j+1 : ℕ) : K) := by exact_mod_cast Nat.succ_pos j
    have h₄ : s ≤ ((j+1 : ℕ) : K) * s := le_mul_of_one_le_left (zero_le_one.trans one) h₃
    exact h₁.trans (h₂.trans ((le_add_of_nonneg_left zero_le_one).trans h₄))

theorem path_of_miss (miss : ¬ Hit P p a b N) :
    ∃ z, PathFrom (Step P p a b N) z (N+1) := by
  obtain ⟨x, hx⟩ := (separator P p a b N).mp miss
  obtain ⟨s, hs, bound⟩ := scale_exists P a b N x
  let z (j : ℕ) : State m n K := (x, reg P a b x j, s, j * s)
  refine ⟨z 0, z, rfl, fun j hj => ?_⟩
  have le := Nat.le_of_lt_succ hj
  have nn := zero_le_one.trans hs
  refine ⟨⟨hs, mul_nonneg (Nat.cast_nonneg _) nn, ?_, bound j le, hx j le⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast le : (j : K) ≤ N) nn
  · simp only [z, update, reg_succ, Nat.cast_succ, add_mul, one_mul]

/-- Theorem 51, first reduction with runtime measured in transitions. -/
theorem hit_time : Hit P p a b N ↔
    ∀ z t, PathFrom (Step P p a b N) z t → t ≤ N := by
  constructor
  · rintro hit z t ⟨u, init, h⟩
    by_contra! long
    exact of_path P p a b N (z₀ := z) ⟨u, init, fun j hj => h j (by omega)⟩ hit
  · intro bound
    by_contra miss
    obtain ⟨z, path⟩ := path_of_miss P p a b N miss
    exact (Nat.not_succ_le_self N) (bound z (N+1) path)

end
end SLC.Markov
