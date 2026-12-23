import SLC.Paper.DualDefs
import SLC.Paths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Proposition 18, sufficiency of the polynomial certificates

A time certificate excludes paths of length d + 1 by telescoping.
A ranking certificate yields explicit affine functions over the coefficient
field. Normalizing the objective uses only field arithmetic.
-/

namespace SLC.Dual
open Finset

variable {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X] [Fintype I]
  {A B C : I → X →ₗ[K] K} {c : I → K} {d : ℕ} {u : ℕ → I → K}

omit [IsStrictOrderedRing K] in
/-- Multiply and add all rows through time t. Only the right endpoint
contribution survives. -/
theorem Kernel.prefix (h : Kernel C B d u) (x : ℕ → X) (t : ℕ) (ht : t ≤ d) :
    (∑ j ∈ range (t+1), ∑ i, u j i * (C i (x j) + B i (x (j+1)))) =
      ∑ i, u t i * B i (x (t+1)) := by
  induction t with
  | zero =>
    rw [sum_range_succ, sum_range_zero, zero_add]
    simp only [mul_add, sum_add_distrib, h.2.1, zero_add]
  | succ t ih =>
    rw [sum_range_succ, ih (Nat.le_of_succ_le ht)]
    simp only [mul_add, sum_add_distrib]
    rw [← add_assoc, h.2.2.1 t ht, zero_add]

omit [IsStrictOrderedRing K] in
theorem Kernel.cancel (h : Kernel C B d u) (x : ℕ → X) :
    (∑ t ∈ range (d+1), ∑ i, u t i * (C i (x t) + B i (x (t+1)))) = 0 :=
  (h.prefix x d le_rfl).trans (h.2.2.2 _)

/-- A nonnegative combination preserves the row inequalities. -/
private theorem weigh {a b : I → K} (h : ∀ i, a i ≤ b i) (v : I → K)
    (hv : ∀ i, 0 ≤ v i) : (∑ i, v i * a i) ≤ ∑ i, v i * b i :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hv i)

/-- Applies also at d = 0, where a certificate excludes every edge. -/
theorem TimeCert.bound (h : TimeCert A B c d u) : ∀ z, ¬ PathFrom (Chain.Edge A B c) z (d+1) := by
  rintro z ⟨x,_,hx⟩
  apply (not_le_of_gt h.2)
  rw [← h.1.cancel x]
  refine sum_le_sum fun t ht => ?_
  have lt := mem_range.mp ht
  exact weigh (hx t lt) _ (h.1.1 t (Nat.le_of_lt_succ lt))

theorem TimeCert.length (h : TimeCert A B c d u) {z : X} {n : ℕ}
    (hp : PathFrom (Chain.Edge A B c) z n) : n ≤ d := by
  obtain ⟨x,h₀,hx⟩ := hp
  by_contra! gt
  exact h.bound z ⟨x,h₀,fun t ht => hx t (lt_of_lt_of_le ht gt)⟩

/-- The certificate excludes even a single chain attaining length d + 1,
regardless of whether we construct a tuple. -/
theorem RankCert.infeasible (h : RankCert A B c d u) :
    ¬ Chain.Displacements A B c d := by
  rintro ⟨x,y,first,tail⟩
  let z : ℕ → X := fun t => Nat.casesOn t x y
  let f (t : ℕ) := ∑ i, u t i * ((A i + B i) (z t) + B i (z (t+1)))
  have start : 0 < f 0 := h.2.trans_le (weigh first _ (h.1.1 0 (Nat.zero_le _)))
  have later (t : ℕ) (lt : t < d) : 0 ≤ f (t+1) :=
    sum_nonneg fun i _ => mul_nonneg (h.1.1 _ lt i) (tail t lt i)
  have positive (t : ℕ) (ht : t ≤ d) : 0 < ∑ j ∈ range (t+1), f j := by
    induction t with
    | zero => simpa only [sum_range_succ, sum_range_zero, zero_add] using start
    | succ t ih =>
      rw [sum_range_succ]
      exact add_pos_of_pos_of_nonneg (ih (Nat.le_of_succ_le ht)) (later t ht)
  exact (ne_of_gt (positive d le_rfl)) (h.1.cancel z)

/-- Divide every row multiplier by the positive value of the objective. -/
theorem RankCert.normalize (h : RankCert A B c d u) :
    ∃ v, Kernel (fun i => A i + B i) B d v ∧ (∑ i, v 0 i * c i) = 1 := by
  let m := ∑ i, u 0 i * c i
  let v := fun t i => m⁻¹ * u t i
  have scale (t : ℕ) (f : I → K) :
      (∑ i, v t i * f i) = m⁻¹ * ∑ i, u t i * f i := by
    simp only [v, mul_sum, mul_assoc]
  refine ⟨v, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun t ht i => mul_nonneg (inv_pos.mpr h.2).le (h.1.1 t ht i)
  · intro x
    rw [scale, h.1.2.1, mul_zero]
  · intro t ht x
    rw [scale, scale (t+1), ← mul_add, h.1.2.2.1 t ht, mul_zero]
  · intro x
    rw [scale, h.1.2.2.2, mul_zero]
  · rw [scale]
    exact inv_mul_cancel₀ h.2.ne'

/-- The gradient at index t (the paper numbers phases starting at one). -/
def gradient (B : I → X →ₗ[K] K) (u : ℕ → I → K) (t : ℕ) : X →ₗ[K] K where
  toFun x := -(∑ i, u t i * B i x)
  map_add' x z := by simp only [map_add, mul_add, sum_add_distrib, neg_add]
  map_smul' a x := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, mul_neg, mul_sum]
    exact congrArg Neg.neg (sum_congr rfl fun _ _ => mul_left_comm _ _ _)

def intercept (c : I → K) (u : ℕ → I → K) (t : ℕ) : K :=
  1 - ∑ i, u (t+1) i * c i

omit [IsStrictOrderedRing K] [LinearOrder K] in
theorem gradient_apply (x : X) (t : ℕ) : gradient B u t x = -(∑ i, u t i * B i x) := rfl

/-- In the displacement coordinates A x + B z = (A+B) x + B (z−x).
After multiplying block t, the last term is exactly the decrease. -/
private theorem weighted_edge (h : Kernel (fun i => A i + B i) B d u)
    {x z : X} (hx : Chain.Edge A B c x z) (t : ℕ) (ht : t ≤ d) :
    (∑ i, u t i * c i) ≤
      (∑ i, u t i * (A i + B i) x) + (gradient B u t x - gradient B u t z) := by
  apply (weigh hx (u t) (h.1 _ ht)).trans
  simp only [LinearMap.add_apply, mul_add, sum_add_distrib, gradient_apply]
  exact le_of_eq (by ring)

/-- The final phase is positive at the source. Every phase before the
first nonnegative one is strictly negative and forces a drop in its successor. -/
theorem rank_normalized (h : Kernel (fun i => A i + B i) B d u)
    (first : (∑ i, u 0 i * c i) = 1) (hd : 1 ≤ d) :
    Chain.Rank (Chain.Edge A B c) d (gradient B u) (intercept c u) := by
  classical
  intro x z hx
  have start : 1 ≤ gradient B u 0 x - gradient B u 0 z := by
    have w := weighted_edge h hx 0 (Nat.zero_le _)
    rwa [first, h.2.1 x, zero_add] at w
  have bridge (j : ℕ) (hj : j < d) :
      1 ≤ gradient B u j x + intercept c u j +
        (gradient B u (j+1) x - gradient B u (j+1) z) := by
    have w := weighted_edge h hx (j+1) hj
    have zero := h.2.2.1 j hj x
    rw [gradient_apply _ j, intercept]
    linarith only [w, zero]
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  have last : 1 ≤ gradient B u k x + intercept c u k := by
    have w := bridge k (Nat.lt_succ_self _)
    have drop (y : X) : gradient B u (k+1) y = 0 := by
      rw [gradient_apply, h.2.2.2 y, neg_zero]
    rwa [drop x, drop z, sub_zero, add_zero] at w
  have ex : ∃ i, i < k+1 ∧ 0 ≤ gradient B u i x + intercept c u i :=
    ⟨k, Nat.lt_succ_self _, zero_le_one.trans last⟩
  obtain ⟨lt, nonneg⟩ := Nat.find_spec ex
  have early (j : ℕ) (hj : j < Nat.find ex) :
      gradient B u j x + intercept c u j ≤ 0 :=
    le_of_not_gt fun pos => Nat.find_min ex hj ⟨hj.trans lt, pos.le⟩
  refine ⟨Nat.find ex, lt, nonneg, early, ?_⟩
  rintro (_ | j) hj
  · exact start
  · have hj' : j < Nat.find ex := hj
    linarith only [early j hj', bridge j (hj'.trans lt)]

/-- A polynomial witness for (14) constructs a depth d multiphase tuple. -/
theorem RankCert.rank (h : RankCert A B c d u) (hd : 1 ≤ d) :
    ∃ a b, Chain.Rank (K := K) (Chain.Edge A B c) d a b := by
  obtain ⟨v,hv,one⟩ := h.normalize
  exact ⟨_, _, rank_normalized hv one hd⟩

end SLC.Dual

