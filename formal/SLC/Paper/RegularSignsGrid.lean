import SLC.Paper.RegularSignsAffine
import SLC.Paper.ChainLattice

/-!
# Concrete field and common-grid consequences of slow growth

The finite differences of the polynomial witness are arithmetic in the
original field. Clearing the first D+1 rational points therefore works
for the entire infinite sequence.
-/

namespace SLC.RegularSigns
open Finset Covers Chain
open Polynomial (Degree)

variable {d m D : ℕ} {I : Type} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem clear_degree {u : ℕ → ℚ} (deg : Degree D u) {q : ℕ}
    (initial : ∀ n ≤ D, ∃ z : ℤ, (z : ℚ) = q * u n) :
    ∀ n, ∃ z : ℤ, (z : ℚ) = q * u n := by
  induction D generalizing u with
  | zero =>
    have step : diff 1 u = fun _ => 0 := deg
    have eq (n : ℕ) : u (n+1) = u n := by
      simpa only [diff,one_mul,sub_eq_zero] using congrFun step n
    intro n
    induction n with
    | zero => exact initial 0 le_rfl
    | succ n h => rw [eq]; exact h
  | succ D ih =>
    have lower : Degree D (diff 1 u) := by
      rw [Polynomial.Degree,Function.iterate_succ_apply] at deg
      exact deg
    have values (n : ℕ) (hn : n ≤ D) : ∃ z : ℤ, (z : ℚ) = q * diff 1 u n := by
      obtain ⟨a,ha⟩ := initial (n+1) (by omega)
      obtain ⟨b,hb⟩ := initial n (by omega)
      exact ⟨a-b,by rw [Int.cast_sub,ha,hb,diff,one_mul,mul_sub]⟩
    intro n
    induction n with
    | zero => exact initial 0 (Nat.zero_le _)
    | succ n hn =>
      obtain ⟨a,ha⟩ := ih lower values n
      obtain ⟨b,hb⟩ := hn
      exact ⟨a+b,by rw [Int.cast_add,ha,hb,diff,one_mul,mul_sub,sub_add_cancel]⟩

theorem polynomial_grid (y : ℕ → Point ℚ d) (deg : ∀ j, Degree D (fun n => y n j)) :
    ∃ (q : ℕ) (z : ℕ → Vec d), 0 < q ∧ ∀ n, castVec (z n) = (q : ℚ) • y n := by
  obtain ⟨q,t,hq,ht⟩ := clear_path y D
  have all (n : ℕ) (j : Fin d) : ∃ z : ℤ, (z : ℚ) = q * y n j :=
    clear_degree (deg j) (q := q) (fun a ha => ⟨t a j,congrFun (ht a ha) j⟩) n
  choose z hz using all
  exact ⟨q,z,hq,fun n => funext (hz n)⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem slow_of_polynomial_bound {φ : K →+* ℝ} {x : ℕ → Point K d}
    (poly : ∀ j, ∃ (k : ℕ) (C : ℝ) (N : ℕ), ∀ n ≥ N, |φ (x n j)| ≤ C * (n : ℝ)^k) :
    Slow φ x := by
  intro j r hr
  obtain ⟨k,C,N,hN⟩ := poly j
  exact Minor.of_bound zero_lt_one (.inl hr : Earlier 1 k r 0) C N
    fun n hn => by simpa only [monomial,one_pow,one_mul] using hN n hn

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem slow_of_bounded_steps {φ : K →+* ℝ} {x : ℕ → Point K d}
    (steps : ∀ j, ∃ C : ℝ, ∀ n, |φ (x (n+1) j) - φ (x n j)| ≤ C) :
    Slow φ x := by
  apply slow_of_polynomial_bound
  intro j
  obtain ⟨C,hC⟩ := steps j
  have linear (n : ℕ) : |φ (x n j)| ≤ |φ (x 0 j)| + C * n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := abs_add_le (φ (x (n+1) j) - φ (x n j)) (φ (x n j))
      rw [sub_add_cancel] at h
      rw [Nat.cast_succ]
      linarith only [h,hC n,ih]
  refine ⟨1,|φ (x 0 j)|+C,1,fun n hn => ?_⟩
  rw [pow_one,add_mul]
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact (linear n).trans (add_le_add_left (le_mul_of_one_le_right (abs_nonneg _) one) _)

variable [Fintype I]

theorem real_witness {A B : I → Point ℝ d →ₗ[ℝ] ℝ} {c : I → ℝ} (x : ℕ → Point ℝ d)
    (run : ∀ n, Edge A B c (x n) (x (n+1)))
    (growth : ∀ j, ∀ r : ℝ, 1 < r → Minor r 0 (fun n => x n j)) (F : Fin m → Test d) :
    ∃ y : ℕ → Point ℝ d, (∀ n, Edge A B c (y n) (y (n+1))) ∧
      (∀ j, Degree (d+1) (fun n => y n j)) ∧
      ∃ N, ∀ i, ∀ n ≥ N, (F i).sign (y n) (y (n+1)) = (F i).sign (y N) (y (N+1)) := by
  obtain ⟨y,hy,deg⟩ := affine_witness (φ := RingHom.id ℝ) (fun _ _ h => h) x run growth
  have reg : Tail y := ⟨0,fun j => (deg (coordinate j)).split⟩
  exact ⟨y,hy,fun j => deg (coordinate j),common_cutoff F fun i => reg.signs (F i)⟩

/-- The same rational run has stable signs and one common denominator. -/
theorem rational_grid_witness {A B : I → Point ℚ d →ₗ[ℚ] ℚ} {c : I → ℚ}
    (x : ℕ → Point ℚ d) (run : ∀ n, Edge A B c (x n) (x (n+1)))
    (growth : ∀ j, ∀ r : ℝ, 1 < r → Minor r 0 (fun n => (x n j : ℝ))) (F : Fin m → Test d) :
    ∃ (y : ℕ → Point ℚ d) (q : ℕ) (z : ℕ → Vec d), 0 < q ∧
      (∀ n, castVec (z n) = (q : ℚ) • y n) ∧ (∀ n, Edge A B c (y n) (y (n+1))) ∧
      (∀ j, Degree (d+1) (fun n => y n j)) ∧
      ∃ N, ∀ i, ∀ n ≥ N, (F i).sign (y n) (y (n+1)) = (F i).sign (y N) (y (N+1)) := by
  have ord : Monotone (Rat.castHom ℝ) := fun _ _ h => Rat.cast_le.mpr h
  obtain ⟨y,hy,deg⟩ := affine_witness ord x run growth
  have reg : Tail y := ⟨0,fun j => (deg (coordinate j)).split⟩
  obtain ⟨q,z,hq,hz⟩ := polynomial_grid y (D := d+1) (fun j => deg (coordinate j))
  exact ⟨y,q,z,hq,hz,hy,fun j => deg (coordinate j),common_cutoff F fun i => reg.signs (F i)⟩

/-- Concrete sufficient condition checked directly on single transitions.
Every coordinate increment has a two-sided constant bound. -/
theorem bounded_step_stabilizes {φ : K →+* ℝ} (ord : Monotone φ)
    {A B : I → Point K d →ₗ[K] K} {c : I → K}
    (bound : ∀ j, ∃ C : ℝ, ∀ x y, Edge A B c x y → |φ (y j) - φ (x j)| ≤ C)
    (F : Fin m → Test d) : Stabilizes (Edge A B c) F := by
  refine affine_stabilizes ord ?_ F
  rintro ⟨_,x,_,hx⟩
  refine ⟨x,hx,slow_of_bounded_steps fun j => ?_⟩
  obtain ⟨C,hC⟩ := bound j
  exact ⟨C,fun n => hC _ _ (hx n)⟩

end SLC.RegularSigns
