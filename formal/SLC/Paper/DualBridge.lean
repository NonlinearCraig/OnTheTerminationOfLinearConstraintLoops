import SLC.Paper.Dual
import SLC.Paper.Chain
import SLC.Paper.Farkas
import Mathlib.Algebra.BigOperators.Fin

/-!
# Proposition 18, finite Farkas multipliers and the rank and runtime equivalences

The same finite block system treats a displacement chain and a path. A block
is a linear functional on sequences, but its only arguments are two consecutive
coordinates. Testing the vanishing dual combination on one coordinate at a time
recovers every coefficient of the polynomial identity.
-/

namespace SLC.Dual
open Finset

variable {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X] [Fintype I]

/-- The variable at time j occurs in blocks j−1 and j when present. -/
private def block (C B : I → X →ₗ[K] K) (d : ℕ)
    (p : Fin (d+1) × I) : (ℕ → X) →ₗ[K] K where
  toFun z := C p.2 (z p.1.val) + B p.2 (z (p.1.val + 1))
  map_add' z w := by simp only [Pi.add_apply, map_add]; exact add_add_add_comm _ _ _ _
  map_smul' t z := by simp only [Pi.smul_apply, map_smul, RingHom.id_apply, smul_add]

private def extend {d : ℕ} (w : Fin (d+1) × I → K) (t : ℕ) (i : I) : K :=
  if ht : t < d+1 then w (⟨t,ht⟩,i) else 0

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem unroll {d : ℕ} (w : Fin (d+1) × I → K) (v : ℕ → I → K) :
    (∑ t ∈ range (d+1), ∑ i, extend w t i * v t i) =
      ∑ p, w p * v p.1.val p.2 := by
  rw [sum_range, Fintype.sum_prod_type]
  simp only [extend, dif_pos (Fin.isLt _), Fin.eta]

omit [IsStrictOrderedRing K] in
private theorem kernel_of_cancel {C B : I → X →ₗ[K] K} {d : ℕ} {u : ℕ → I → K}
    (hu : ∀ t ≤ d, ∀ i, 0 ≤ u t i)
    (cancel : ∀ z : ℕ → X, (∑ t ∈ range (d+1),
      ∑ i, u t i * (C i (z t) + B i (z (t+1)))) = 0) : Kernel C B d u := by
  refine ⟨hu, ?_, ?_, ?_⟩
  · intro x
    have h := cancel (fun t => if t = 0 then x else 0)
    simpa [apply_ite, mul_ite, sum_ite_irrel] using h
  · intro j hj x
    have h := cancel (fun t => if t = j+1 then x else 0)
    have lt : j < d+1 := Nat.lt_succ_of_lt hj
    rw [add_comm]
    simp only [mul_add, sum_add_distrib, Nat.add_right_cancel_iff, apply_ite (C _),
      apply_ite (B _), map_zero, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero,
      sum_ite_eq', mem_range] at h
    simpa [hj, lt] using h
  · intro x
    have h := cancel (fun t => if t = d+1 then x else 0)
    simp only [mul_add, sum_add_distrib, Nat.add_right_cancel_iff, apply_ite (C _),
      apply_ite (B _), map_zero, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero,
      sum_ite_eq', mem_range] at h
    simpa using h

/-- The finite system with arbitrary time-dependent right sides. -/
theorem block_alternative (C B : I → X →ₗ[K] K) (rhs : ℕ → I → K) (d : ℕ) :
    (¬ ∃ z : ℕ → X, ∀ t ≤ d, ∀ i, rhs t i ≤ C i (z t) + B i (z (t+1))) ↔
      ∃ u, Kernel C B d u ∧ 0 < ∑ t ∈ range (d+1), ∑ i, u t i * rhs t i := by
  constructor
  · intro no
    have impossible : ¬ ∃ z, ∀ p, rhs p.1.val p.2 ≤ block C B d p z := by
      rintro ⟨z,hz⟩
      exact no ⟨z,fun t ht i => hz (⟨t,Nat.lt_succ_of_le ht⟩,i)⟩
    obtain ⟨w,hw,zero,pos⟩ :=
      (SLC.Paper.farkas (block C B d) (fun p => rhs p.1.val p.2)).mp impossible
    refine ⟨extend w, kernel_of_cancel ?_ ?_, ?_⟩
    · intro t ht i
      rw [extend, dif_pos (Nat.lt_succ_of_le ht)]
      exact hw _
    · intro z
      rw [unroll]
      exact zero z
    · rw [unroll]
      exact pos
  · rintro ⟨u,h,pos⟩ ⟨z,hz⟩
    apply pos.not_ge
    rw [← h.cancel z]
    refine sum_le_sum fun t ht => sum_le_sum fun i _ => ?_
    have le := Nat.le_of_lt_succ (mem_range.mp ht)
    exact mul_le_mul_of_nonneg_left (hz t le i) (h.1 t le i)

variable (A B : I → X →ₗ[K] K) (c : I → K)

omit [IsStrictOrderedRing K] [Fintype I] in
/-- A displacement chain uses just one inhomogeneous right side. -/
private theorem displacement_blocks (d : ℕ) :
    Chain.Displacements A B c d ↔
      ∃ z : ℕ → X, ∀ t ≤ d, ∀ i, (if t = 0 then c i else 0) ≤
        (A i + B i) (z t) + B i (z (t+1)) := by
  constructor
  · rintro ⟨x,y,h₀,h⟩
    refine ⟨fun t => Nat.casesOn t x y, ?_⟩
    rintro (_ | t) ht i
    · exact h₀ i
    · exact h t ht i
  · rintro ⟨z,h⟩
    exact ⟨z 0,fun t => z (t+1),h 0 (Nat.zero_le _),fun t ht => h (t+1) ht⟩

/-- Infeasibility of (13) is the existence of a certificate for (14). -/
theorem no_chain_iff (d : ℕ) :
    (¬ Chain.Displacements A B c d) ↔ ∃ u, RankCert A B c d u := by
  rw [displacement_blocks, block_alternative (fun i => A i + B i) B
      (fun t i => if t = 0 then c i else 0) d]
  apply exists_congr
  intro u
  simp [RankCert, mul_ite, sum_ite_irrel]

/-- The depth test in Proposition 18. -/
theorem rank_iff_no_chain {d : ℕ} (hd : 1 ≤ d) :
    (∃ a b, Chain.Rank (K := K) (Chain.Edge A B c) d a b) ↔
      ¬ Chain.Displacements A B c d := by
  constructor
  · rintro ⟨a,b,h⟩
    exact Chain.rank_no_chain h
  · intro no
    obtain ⟨u,h⟩ := (no_chain_iff A B c d).mp no
    exact h.rank hd

theorem rank_iff {d : ℕ} (hd : 1 ≤ d) :
    (∃ a b, Chain.Rank (K := K) (Chain.Edge A B c) d a b) ↔ ∃ u, RankCert A B c d u :=
  (rank_iff_no_chain A B c hd).trans (no_chain_iff A B c d)

/-- The time test in Proposition 18. The forbidden path has d + 1 edges. -/
theorem runtime_iff (d : ℕ) :
    (∀ z, ¬ PathFrom (Chain.Edge A B c) z (d+1)) ↔ ∃ u, TimeCert A B c d u := by
  constructor
  · intro h
    apply (block_alternative A B (fun _ => c) d).mp
    rintro ⟨z,hz⟩
    exact h (z 0) ⟨z,rfl,fun t ht => hz t (Nat.le_of_lt_succ ht)⟩
  · rintro ⟨u,h⟩
    exact h.bound

/-- Equivalently all finite paths have length at most d. -/
theorem all_lengths_iff (d : ℕ) :
    (∀ z n, PathFrom (Chain.Edge A B c) z n → n ≤ d) ↔ ∃ u, TimeCert A B c d u := by
  constructor
  · exact fun len => (runtime_iff A B c d).mp
      (fun z hp => Nat.not_succ_le_self d (len z _ hp))
  · rintro ⟨u,h⟩ z n hp
    exact h.length hp

end SLC.Dual

