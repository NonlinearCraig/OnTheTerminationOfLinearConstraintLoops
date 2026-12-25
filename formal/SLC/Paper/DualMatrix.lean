import SLC.Paper.DualBridge
import Mathlib.Algebra.Polynomial.Basic

/-!
# Equations (14) and (15) as identities of vector polynomials

Store a vector polynomial of degree at most d by coefficients 0 through d.
Each column of the transposed pencil equation below is checked in K[X],
not by sampling values of the indeterminate.
-/

namespace SLC.Dual
open Finset Polynomial

noncomputable section
variable {K I : Type} [Field K] [Fintype I] {d n : ℕ}

/-- Vector of polynomials with a prescribed degree bound. -/
def polynomial (d : ℕ) (u : ℕ → I → K) (i : I) : K[X] :=
  ∑ t ∈ range (d+1), monomial t (u t i)

private theorem coeffPlus (p q : K[X]) (t : ℕ) :
    (p + q).coeff t = p.coeff t + q.coeff t := by
  cases p
  cases q
  rfl

private theorem coeffSum {J : Type} (s : Finset J) (Y : J → K[X]) (t : ℕ) :
    (∑ j ∈ s, Y j).coeff t = ∑ j ∈ s, (Y j).coeff t := by
  let f : K[X] →+ K := ⟨⟨fun p => p.coeff t,coeff_zero _⟩,fun p q => coeffPlus p q t⟩
  exact map_sum f Y s

omit [Fintype I] in
theorem polynomial_coeff (u : ℕ → I → K) (i : I) (t : ℕ) :
    (polynomial d u i).coeff t = if t ≤ d then u t i else 0 := by
  simp [polynomial, coeffSum, coeff_monomial, Finsupp.single_apply, Nat.lt_succ_iff]

private theorem coeffScalar (p : K[X]) (a : K) (t : ℕ) :
    (C a * p).coeff t = p.coeff t * a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, coeffPlus, hp, hq, coeffPlus, add_mul]
  | monomial j b => simp [C_mul_monomial, coeff_monomial, Finsupp.single_apply, mul_comm]

private theorem coeffShiftZero (p : K[X]) : (X * p).coeff 0 = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, coeffPlus, hp, hq, add_zero]
  | monomial j b => simp

private theorem coeffShift (p : K[X]) (t : ℕ) :
    (X * p).coeff (t+1) = p.coeff t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, coeffPlus, hp, hq, coeffPlus]
  | monomial j b => simp [coeff_monomial, Finsupp.single_apply]

/-- The scalar product of a linear pencil row with the vector polynomial. -/
def pencil (a b : I → K) (Y : I → K[X]) : K[X] :=
  ∑ i, (C (a i) + X * C (b i)) * Y i

private theorem pencil_zero (a b : I → K) (Y : I → K[X]) :
    (pencil a b Y).coeff 0 = ∑ i, (Y i).coeff 0 * a i := by
  simp only [pencil, coeffSum, add_mul, mul_assoc, coeffPlus, coeffScalar,
    coeffShiftZero, add_zero]

private theorem pencil_succ (a b : I → K) (Y : I → K[X]) (t : ℕ) :
    (pencil a b Y).coeff (t+1) =
      (∑ i, (Y i).coeff t * b i) + ∑ i, (Y i).coeff (t+1) * a i := by
  simp only [pencil, coeffSum, add_mul, mul_assoc, coeffPlus, coeffScalar,
    coeffShift, sum_add_distrib]
  exact add_comm _ _

variable {E : Type} [AddCommGroup E] [Module K E] [LinearOrder K]

/-- Coefficient cancellation is equivalent to vanishing as a polynomial
for every argument of the linear forms, also in infinite-dimensional spaces. -/
theorem kernel_iff_polynomial (L B : I → E →ₗ[K] K) (d : ℕ) (u : ℕ → I → K) :
    Kernel L B d u ↔
      (∀ i t, 0 ≤ (polynomial d u i).coeff t) ∧
      ∀ x, pencil (fun i => L i x) (fun i => B i x) (polynomial d u) = 0 := by
  have first (x : E) : (pencil (fun i => L i x) (fun i => B i x)
      (polynomial d u)).coeff 0 = ∑ i, u 0 i * L i x := by
    simp [pencil_zero, polynomial_coeff]
  have mid (t : ℕ) (ht : t < d) (x : E) :
      (pencil (fun i => L i x) (fun i => B i x) (polynomial d u)).coeff (t+1) =
      (∑ i, u t i * B i x) + (∑ i, u (t+1) i * L i x) := by
    simp only [pencil_succ, polynomial_coeff, if_pos ht.le, if_pos (Nat.succ_le_iff.mpr ht)]
  have last (x : E) :
      (pencil (fun i => L i x) (fun i => B i x) (polynomial d u)).coeff (d+1) =
      ∑ i, u d i * B i x := by
    simp [pencil_succ, polynomial_coeff]
  constructor
  · rintro ⟨nn,h₀,h,hf⟩
    constructor
    · intro i t
      rw [polynomial_coeff]
      split
      · exact nn _ ‹_› i
      · exact le_rfl
    · intro x
      apply Polynomial.ext
      rintro (_|t)
      · rw [first,h₀,coeff_zero]
      · rcases lt_trichotomy t d with lt|rfl|gt
        · rw [mid _ lt,h _ lt,coeff_zero]
        · rw [last,hf,coeff_zero]
        · simp [pencil_succ, polynomial_coeff, not_le.mpr gt,
            not_le.mpr (Nat.lt_succ_of_lt gt)]
  · rintro ⟨nn,h⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro t ht i
      simpa only [polynomial_coeff, if_pos ht] using nn i t
    · intro x
      rw [← first, h, coeff_zero]
    · intro t ht x
      rw [← mid _ ht, h, coeff_zero]
    · intro x
      rw [← last, h, coeff_zero]

omit [LinearOrder K] in
/-- Evaluating each matrix row on a vector amounts to taking the
same linear combination of the coordinate polynomial identities. -/
private theorem expand_pencil (A B : I → Fin n → K) (Y : I → K[X]) (x : Fin n → K) :
    pencil (fun i => Chain.row (A i) x) (fun i => Chain.row (B i) x) Y =
      ∑ j, C (x j) * pencil (fun i => A i j) (fun i => B i j) Y := by
  simp only [pencil, Chain.row_apply, map_sum, map_mul, mul_sum, ← sum_add_distrib, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  ring

def MatrixKernel (A B : I → Fin n → K) (d : ℕ) (u : ℕ → I → K) : Prop :=
  (∀ i t, 0 ≤ (polynomial d u i).coeff t) ∧
  ∀ j, (∑ i, (C (A i j) + X * C (B i j)) * polynomial d u i) = 0

theorem matrix_kernel_iff (A B : I → Fin n → K) (d : ℕ) (u : ℕ → I → K) :
    Kernel (fun i => Chain.row (A i)) (fun i => Chain.row (B i)) d u ↔
      MatrixKernel A B d u := by
  rw [kernel_iff_polynomial, MatrixKernel]
  apply and_congr_right
  intro _
  constructor
  · intro h j
    have e := h (fun k => if j = k then 1 else 0)
    simpa [Chain.row_apply, mul_ite, pencil] using e
  · intro h x
    rw [expand_pencil]
    exact sum_eq_zero fun j _ => by rw [show pencil (fun i => A i j) (fun i => B i j)
      (polynomial d u) = 0 from h j, mul_zero]

/-- A literal matrix polynomial witness of degree at most d. -/
def PolyKernel (A B : I → Fin n → K) (d : ℕ) (Y : I → K[X]) : Prop :=
  (∀ i, (Y i).support ⊆ range (d+1)) ∧
  (∀ i t, 0 ≤ (Y i).coeff t) ∧
  ∀ j, (∑ i, (C (A i j) + X * C (B i j)) * Y i) = 0

omit [Fintype I] [LinearOrder K] in
theorem polynomial_support (u : ℕ → I → K) (i : I) :
    (polynomial d u i).support ⊆ range (d+1) := by
  intro t ht
  by_contra h
  have gt := Nat.not_le.mpr (Nat.lt_of_not_ge
    (show ¬ t ≤ d from fun le => h (mem_range.mpr (Nat.lt_succ_of_le le))))
  exact (Polynomial.mem_support_iff.mp ht) (by rw [polynomial_coeff, if_neg gt])

theorem poly_kernel_iff (A B : I → Fin n → K) (d : ℕ) (P : (I → K[X]) → Prop) :
    (∃ u, MatrixKernel A B d u ∧ P (polynomial d u)) ↔
      ∃ Y, PolyKernel A B d Y ∧ P Y := by
  constructor
  · rintro ⟨u,h,ok⟩
    exact ⟨_, ⟨polynomial_support u,h⟩,ok⟩
  · rintro ⟨Y,⟨bd,nn,eq⟩,ok⟩
    let u := fun t i => (Y i).coeff t
    have repr : polynomial d u = Y := by
      funext i
      apply Polynomial.ext
      intro t
      rw [polynomial_coeff]
      split
      · rfl
      · rename_i high
        exact (Polynomial.notMem_support_iff.mp
          (fun ht => high (Nat.le_of_lt_succ (mem_range.mp (bd i ht))))).symm
    refine ⟨u, ?_⟩
    rw [MatrixKernel, repr]
    exact ⟨⟨nn,eq⟩,ok⟩

/-- Evaluation at 1 is the sum of all coefficients. -/
def atOne (p : K[X]) : K := p.sum (fun _ a => a)

omit [LinearOrder K] in
theorem objective_one (c : I → K) (d : ℕ) (u : ℕ → I → K) :
    (∑ i, atOne (polynomial d u i) * c i) =
      ∑ t ∈ range (d+1), ∑ i, u t i * c i := by
  rw [sum_comm (s := range (d+1))]
  refine sum_congr rfl fun i _ => ?_
  rw [atOne, Polynomial.sum_eq_of_subset _ (fun _ => rfl) (polynomial_support u i), sum_mul]
  exact sum_congr rfl fun t ht => by
    rw [polynomial_coeff, if_pos (Nat.le_of_lt_succ (mem_range.mp ht))]

omit [LinearOrder K] [Fintype I] in
private theorem rowPlus (A B : I → Fin n → K) :
    (fun i => Chain.row (A i) + Chain.row (B i)) =
      (fun i => Chain.row ((A+B) i)) := by
  funext i
  apply LinearMap.ext
  intro x
  simp only [LinearMap.add_apply, Chain.row_apply, Pi.add_apply, add_mul, sum_add_distrib]

variable [IsStrictOrderedRing K] (A B : I → Fin n → K) (c : I → K)

/-- Equation (14) with an actual vector polynomial and positive constant objective. -/
theorem rank_matrix_iff {d : ℕ} (hd : 1 ≤ d) :
    (∃ a b, Chain.Rank (K := K)
      (Chain.Edge (fun i => Chain.row (A i)) (fun i => Chain.row (B i)) c) d a b) ↔
    ∃ Y, PolyKernel (A+B) B d Y ∧ 0 < ∑ i, (Y i).coeff 0 * c i := by
  rw [rank_iff _ _ _ hd, ← poly_kernel_iff (A+B) B d (fun Y => 0 < ∑ i, (Y i).coeff 0 * c i)]
  apply exists_congr
  intro u
  rw [RankCert, rowPlus, matrix_kernel_iff]
  simp only [polynomial_coeff, Nat.zero_le, if_true]

/-- Equation (15), including horizons of length zero. -/
theorem runtime_matrix_iff (d : ℕ) :
    (∀ z t, PathFrom (Chain.Edge (fun i => Chain.row (A i))
      (fun i => Chain.row (B i)) c) z t → t ≤ d) ↔
    ∃ Y, PolyKernel A B d Y ∧ 0 < ∑ i, atOne (Y i) * c i := by
  rw [all_lengths_iff, ← poly_kernel_iff A B d (fun Y => 0 < ∑ i, atOne (Y i) * c i)]
  apply exists_congr
  intro u
  rw [TimeCert, matrix_kernel_iff, objective_one]

end
end SLC.Dual

