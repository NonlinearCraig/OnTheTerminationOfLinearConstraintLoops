import SLC.Paper.MarkovEmbedCore
import SLC.Paper.MarkovTestDefs

/-!
# Convex hulls in the Markov embedding

Positive reweighting preserves membership of the origin. The pair test
can be transported to numbered coordinates while retaining all the
stochasticity and positivity promises.
-/

namespace SLC.MarkovEmbed

open Matrix Finset Reachable

variable {m n : ℕ} {I : Type} [Fintype I]

private theorem total_pos {w : I → ℚ} (hw : ∀ i, 0 ≤ w i) (sw : ∑ i, w i = 1)
    {r : I → ℚ} (hr : ∀ i, 0 < r i) : 0 < ∑ i, w i * r i := by
  have ex : ∃ i, 0 < w i := by
    by_contra! no
    have z : ∑ i, w i = 0 := sum_eq_zero fun i _ => le_antisymm (no i) (hw i)
    exact one_ne_zero (sw.symm.trans z)
  obtain ⟨i,h⟩ := ex
  exact lt_of_lt_of_le (mul_pos h (hr i)) (single_le_sum (f := fun j => w j * r j)
    (fun j _ => mul_nonneg (hw j) (hr j).le) (mem_univ i))

private theorem unscale {v : I → Fin m → ℚ} {c : I → ℚ} (hc : ∀ i, 0 < c i)
    (h : InHull (fun i => c i • v i) 0) : InHull v 0 := by
  obtain ⟨w,hw,sw,z⟩ := h
  let C := ∑ i, w i * c i
  have hp : 0 < C := total_pos hw sw hc
  refine ⟨fun i => C⁻¹ * (w i * c i), fun i => mul_nonneg (inv_nonneg.mpr hp.le)
    (mul_nonneg (hw i) (hc i).le), ?_, ?_⟩
  · rw [← mul_sum]
    exact inv_mul_cancel₀ hp.ne'
  · simp only [← smul_smul, ← Finset.smul_sum, z, smul_zero]

theorem rescale_zero (v : I → Fin m → ℚ) {c : I → ℚ} (hc : ∀ i, 0 < c i) :
    InHull (fun i => c i • v i) 0 ↔ InHull v 0 := by
  refine ⟨unscale hc, fun h => unscale (c := fun i => (c i)⁻¹)
    (fun i => inv_pos.mpr (hc i)) ?_⟩
  have cancel : (fun i => (c i)⁻¹ • c i • v i) = v := by
    funext i
    rw [smul_smul, inv_mul_cancel₀ (hc i).ne', one_smul]
  rw [cancel]
  exact h

/-- All numerical and coordinate promises, including bounds on the initial column. -/
structure Valid (P : Matrix (Fin n) (Fin n) ℚ) (p : Fin n → ℚ)
    (a b : Fin m → Fin n) : Prop where
  order_pos : 0 < n
  positive : ∀ i j, 0 < P i j
  rows : ∀ i, ∑ j, P i j = 1
  cols : ∀ j, ∑ i, P i j = 1
  probability : ∀ i, 0 < p i
  total : ∑ i, p i = 1
  bounds : ∀ i j, 1 / (2 * (n : ℚ)) ≤ P i j ∧ P i j ≤ 3 / (2 * (n : ℚ))
  p_bounds : ∀ i, 1 / (2 * (n : ℚ)) ≤ p i ∧ p i ≤ 3 / (2 * (n : ℚ))
  left : Function.Injective a
  right : Function.Injective b
  disjoint : ∀ i j, a i ≠ b j

section Probability
variable {P : Matrix (Fin n) (Fin n) ℚ} {p q : Fin n → ℚ} {a b : Fin m → Fin n}

def Distribution (v : Fin n → ℚ) : Prop := (∀ i, 0 < v i) ∧ ∑ i, v i = 1

theorem Valid.orbit (h : Valid P p a b) (j : ℕ) : Distribution ((P ^ j) *ᵥ p) := by
  induction j with
  | zero =>
    rw [pow_zero,Matrix.one_mulVec]
    exact ⟨h.probability,h.total⟩
  | succ j ih =>
    rw [pow_succ',← Matrix.mulVec_mulVec]
    refine ⟨fun i => total_pos (fun l => (h.positive i l).le) (h.rows i) ih.1, ?_⟩
    change ∑ i, ∑ l, P i l * ((P ^ j) *ᵥ p) l = 1
    rw [sum_comm]
    simp only [← sum_mul,h.cols,one_mul]
    exact ih.2

theorem Valid.hull (h : Valid P p a b) {N : ℕ}
    (hq : InHull (fun j : Fin (N+1) => (P ^ j.val) *ᵥ p) q) : Distribution q := by
  obtain ⟨w,hw,sw,rfl⟩ := hq
  constructor
  · intro i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact total_pos hw sw (fun j => (h.orbit j.val).1 i)
  · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm]
    simp only [← mul_sum, (h.orbit _).2,mul_one]
    exact sw

end Probability

section Reindex

variable [Nonempty I] (e : (I ⊕ I) ≃ Fin (dim I)) (A : Matrix I I ℚ)
  (w : I → ℚ) (f : Fin m → I)

def number : Matrix (Fin (dim I)) (Fin (dim I)) ℚ :=
  Matrix.of fun i j => matrix A (e.symm i) (e.symm j)

def initial : Fin (dim I) → ℚ := fun i => start w (e.symm i)
def first : Fin m → Fin (dim I) := fun i => e (.inl (f i))
def second : Fin m → Fin (dim I) := fun i => e (.inr (f i))

theorem valid (hf : Function.Injective f) :
    Valid (number e A) (initial e w) (first e f) (second e f) where
  order_pos := dim_pos I
  positive i j := entry_pos A (e.symm i) (e.symm j)
  rows i := (Equiv.sum_comp e.symm (matrix A (e.symm i))).trans (row_sum _ _)
  cols j := (Equiv.sum_comp e.symm (fun i => matrix A i (e.symm j))).trans (col_sum _ _)
  probability i := start_pos w (e.symm i)
  total := (Equiv.sum_comp e.symm (start w)).trans (start_sum w)
  bounds i j := entry_bounds A (e.symm i) (e.symm j)
  p_bounds i := start_bounds w (e.symm i)
  left _ _ he := hf (Sum.inl.inj (e.injective he))
  right _ _ he := hf (Sum.inr.inj (e.injective he))
  disjoint _ _ he := by cases e.injective he

variable [DecidableEq I]

theorem orbit_at (j : ℕ) (i : I ⊕ I) :
    ((number e A ^ j) *ᵥ initial e w) (e i) = ((matrix A ^ j) *ᵥ start w) i := by
  induction j generalizing i with
  | zero => simp [initial]
  | succ j ih =>
    rw [pow_succ',pow_succ' (matrix A),← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    change (∑ k, number e A (e i) k * ((number e A^j) *ᵥ initial e w) k) =
      ∑ k, matrix A i k * ((matrix A^j) *ᵥ start w) k
    rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun k _ => ?_
    rw [ih]
    simp [number]

theorem pair_diff (j : ℕ) (i : Fin m) :
    ((number e A ^ j) *ᵥ initial e w) (first e f i) -
      ((number e A ^ j) *ᵥ initial e w) (second e f i) =
      2 * beta w * (2 * alpha A)^j * ((A ^ j) *ᵥ w) (f i) := by
  unfold first second
  rw [orbit_at,orbit_at]
  exact congrFun (diff_orbit A w j) (f i)

theorem hit_pairs (N : ℕ) :
    Markov.Hit (number e A) (initial e w) (first e f) (second e f) N ↔
      InHull (fun j : Fin (N+1) => fun i => ((A ^ j.val) *ᵥ w) (f i)) 0 := by
  rw [Markov.hit_iff]
  simp only [pair_diff]
  exact rescale_zero (fun j : Fin (N+1) => fun i => ((A ^ j.val) *ᵥ w) (f i))
    (c := fun j => 2 * beta w * (2 * alpha A)^j.val)
    (fun j => mul_pos (mul_pos zero_lt_two (beta_pos w))
      (pow_pos (mul_pos zero_lt_two (alpha_pos A)) j.val))

end Reindex
end SLC.MarkovEmbed
