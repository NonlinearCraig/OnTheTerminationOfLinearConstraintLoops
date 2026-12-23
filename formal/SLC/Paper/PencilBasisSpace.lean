import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

/-!
# Lemma 34. The increasing sequence of attainable constant rows

The indexing of stage starts at zero for the bottom subspace, so W d
is stage (d+1). All vectors are row vectors.
-/

namespace SLC.PencilBasis

open Polynomial Matrix Module

variable {s n : ℕ}

noncomputable def pencil {R : Type} [CommRing R] (A B : Matrix (Fin s) (Fin n) R) :
    Matrix (Fin s) (Fin n) R[X] := Matrix.of fun i j => C (A i j) + C (B i j) * X

theorem degree_linear {R : Type} [CommRing R] [Nontrivial R] (a b : R) :
    (C a + C b * X).natDegree ≤ 1 := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
  simp

variable (A B : Matrix (Fin s) (Fin n) ℚ)

abbrev Space (n : ℕ) := Submodule ℚ (Fin n → ℚ)

def stage : ℕ → Space n
  | 0 => ⊥
  | d+1 => ((stage d).comap B.vecMulLinear).map A.vecMulLinear

def W (d : ℕ) : Space n := stage A B (d+1)

theorem stage_succ (d : ℕ) (u : Fin n → ℚ) :
    u ∈ stage A B (d+1) ↔
      ∃ a, B.vecMulLinear a ∈ stage A B d ∧ A.vecMulLinear a = u := by
  rw [stage,Submodule.mem_map]
  exact Iff.rfl

theorem stage_mono : Monotone (stage A B) := by
  apply monotone_nat_of_le_succ
  intro d
  induction d with
  | zero => rw [stage]; exact bot_le
  | succ d ih =>
    intro u h
    obtain ⟨a,b,e⟩ := (stage_succ A B d u).mp h
    exact (stage_succ A B (d+1) u).mpr ⟨a,ih b,e⟩

theorem stationary {d : ℕ} (he : stage A B d = stage A B (d+1)) {k : ℕ} (hk : d ≤ k) :
    stage A B k = stage A B (k+1) := by
  induction k, hk using Nat.le_induction with
  | base => exact he
  | succ k _ ih =>
    exact congrArg (fun P : Space n => (P.comap B.vecMulLinear).map A.vecMulLinear) ih

/-- A strict increase at each index up to n would give n+1 independent
vectors in dimension n. -/
theorem stable_stage : stage A B n = stage A B (n+1) := by
  by_contra ne
  have lt (d : ℕ) (hd : d ≤ n) : stage A B d < stage A B (d+1) :=
    lt_of_le_of_ne (stage_mono A B (Nat.le_succ d)) (fun e => ne (stationary A B e hd))
  have large (k : ℕ) (hk : k ≤ n+1) : k ≤ finrank ℚ (stage A B k) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have l := Submodule.finrank_lt_finrank_of_lt (lt k (by omega))
      exact lt_of_le_of_lt (ih (by omega)) l
  have u := (large (n+1) le_rfl).trans (stage A B (n+1)).finrank_le
  rw [finrank_pi,Fintype.card_fin] at u
  omega

theorem stable {d : ℕ} (hd : n ≤ d) : W A B d = W A B (d+1) :=
  stationary A B (stable_stage A B) (by omega)

theorem closed (a : Fin s → ℚ) (ha : B.vecMulLinear a ∈ W A B n) :
    A.vecMulLinear a ∈ W A B n := by
  rw [stable A B (le_refl n)]
  exact (stage_succ A B (n+1) _).mpr ⟨a,ha,rfl⟩

/-- A multiplier of degree at most d producing a constant row. -/
def Attains (d : ℕ) (u : Fin n → ℚ) : Prop :=
  ∃ f : Fin s → ℚ[X], (∀ i, (f i).natDegree ≤ d) ∧
    ∀ j, (∑ i, f i * pencil A B i j) = C (u j)

theorem split_row (a : Fin s → ℚ) (f : Fin s → ℚ[X]) (j : Fin n) :
    (∑ i, (C (a i) - X*f i) * pencil A B i j) =
      C (A.vecMulLinear a j) + X*(C (B.vecMulLinear a j) -
        ∑ i, f i * pencil A B i j) := by
  simp only [vecMulLinear_apply,vecMul,dotProduct,map_sum,map_mul,mul_sub,Finset.mul_sum,
    ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [pencil,Matrix.of_apply]
  ring

theorem constant_row (a : Fin s → ℚ) (j : Fin n) :
    (∑ i, C (a i) * pencil A B i j) =
      C (A.vecMulLinear a j) + X*C (B.vecMulLinear a j) := by
  simpa using split_row A B a 0 j

theorem W_attains (d : ℕ) (u : Fin n → ℚ) (hu : u ∈ W A B d) : Attains A B d u := by
  induction d generalizing u with
  | zero =>
    obtain ⟨a,h,rfl⟩ := (stage_succ A B 0 u).mp hu
    rw [stage,Submodule.mem_bot] at h
    refine ⟨fun i => C (a i),fun i => by simp,fun j => ?_⟩
    simpa [h] using constant_row A B a j
  | succ d ih =>
    obtain ⟨a,h,rfl⟩ := (stage_succ A B (d+1) u).mp hu
    obtain ⟨f,hf,hg⟩ := ih _ h
    refine ⟨fun i => C (a i) - X*f i,fun i => ?_,fun j => ?_⟩
    · refine (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
      rw [natDegree_X]
      have := hf i
      omega
    · rw [split_row,hg,sub_self,mul_zero,add_zero]

private theorem separate {a b : ℚ} {p : ℚ[X]} (eq : C a + X*p = C b) :
    a = b ∧ p = 0 := by
  have h := congrArg (fun f : ℚ[X] => f.coeff 0) eq
  simp at h
  subst b
  have e : X*p = 0 := add_left_cancel (eq.trans (add_zero _).symm)
  exact ⟨rfl,(mul_eq_zero.mp e).resolve_left X_ne_zero⟩

theorem mem_W_of_attains (d : ℕ) (u : Fin n → ℚ) (hu : Attains A B d u) : u ∈ W A B d := by
  induction d generalizing u with
  | zero =>
    obtain ⟨f,hf,hg⟩ := hu
    let a := fun i => (f i).coeff 0
    have eq (j : Fin n) : A.vecMulLinear a j = u j ∧ C (B.vecMulLinear a j) = 0 := by
      apply separate
      rw [← constant_row]
      exact (Finset.sum_congr rfl fun i _ => congrArg (· * pencil A B i j)
        (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (hf i))).symm).trans (hg j)
    refine (stage_succ A B 0 u).mpr ⟨a,?_,funext fun j => (eq j).1⟩
    rw [stage,Submodule.mem_bot]
    exact funext fun j => C_injective ((eq j).2.trans C_0.symm)
  | succ d ih =>
    obtain ⟨f,hf,hg⟩ := hu
    let a := fun i => (f i).coeff 0
    let g := fun i => -(f i).divX
    have split (i : Fin s) : C (a i)-X*g i = f i := by
      unfold a g
      rw [mul_neg,sub_neg_eq_add,add_comm,X_mul_divX_add]
    have eq (j : Fin n) := separate ((split_row A B a g j).symm.trans
      ((Finset.sum_congr rfl fun i _ => congrArg (· * pencil A B i j) (split i)).trans (hg j)))
    refine (stage_succ A B (d+1) u).mpr ⟨a,ih _ ⟨g,fun i => ?_,fun j => ?_⟩,funext fun j => (eq j).1⟩
    · unfold g
      rw [natDegree_neg,natDegree_divX_eq_natDegree_tsub_one]
      have := hf i
      omega
    · exact (sub_eq_zero.mp (eq j).2).symm

theorem W_iff (d : ℕ) (u : Fin n → ℚ) : u ∈ W A B d ↔ Attains A B d u :=
  ⟨W_attains A B d u,mem_W_of_attains A B d u⟩

end SLC.PencilBasis
