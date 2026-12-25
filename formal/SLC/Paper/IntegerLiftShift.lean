import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.Content

/-!
# Polynomial forward shifts for Lemma 35

A word assigns a sequence to every coordinate. Multiplication of
polynomial matrices acts by composition on such words.
-/

namespace SLC.IntegerLift
open Polynomial Finset

variable {R S : Type} [CommRing R] [CommRing S]

abbrev Stream (R : Type) := ℕ → R
abbrev Word (ι R : Type) := ι → Stream R

def shift (R : Type) [CommRing R] : Module.End R (Stream R) where
  toFun x t := x (t+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def act (p : R[X]) : Module.End R (Stream R) := aeval (shift R) p

@[simp] theorem act_zero : act (0 : R[X]) = 0 := map_zero (aeval (shift R))
@[simp] theorem act_one : act (1 : R[X]) = 1 := map_one (aeval (shift R))
@[simp] theorem act_add (p q : R[X]) : act (p+q) = act p + act q := map_add (aeval (shift R)) _ _
@[simp] theorem act_sub (p q : R[X]) : act (p-q) = act p - act q := map_sub (aeval (shift R)) _ _
theorem act_mul (p q : R[X]) : act (p*q) = act p * act q := map_mul (aeval (shift R)) _ _

@[simp] theorem act_C (r : R) (x : Stream R) : act (C r) x = r • x := by
  rw [act,aeval_C,Module.algebraMap_end_apply]

@[simp] theorem act_X (x : Stream R) (t : ℕ) : act X x t = x (t+1) := by
  rw [act,aeval_X]
  rfl

theorem act_pow (d : ℕ) (x : Stream R) (t : ℕ) : act (X^d) x t = x (t+d) := by
  induction d generalizing t with
  | zero => simp
  | succ d ih =>
    rw [pow_succ',act_mul,Module.End.mul_apply,act_X,ih]
    congr 1
    omega

theorem act_sum (p : R[X]) (x : Stream R) (t : ℕ) :
    act p x t = ∑ i ∈ p.support, p.coeff i * x (t+i) := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  unfold act
  rw [map_sum,LinearMap.sum_apply,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  change act (C (p.coeff i) * X^i) x t = _
  rw [act_mul,Module.End.mul_apply,act_C,Pi.smul_apply,smul_eq_mul,act_pow]

theorem act_map (f : R →+* S) (p : R[X]) (x : Stream R) (t : ℕ) :
    act (p.map f) (f ∘ x) t = f (act p x t) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq]
  | monomial i r =>
    rw [Polynomial.map_monomial,← C_mul_X_pow_eq_monomial,← C_mul_X_pow_eq_monomial]
    simp only [act_mul,Module.End.mul_apply,act_C,Pi.smul_apply,smul_eq_mul,
      act_pow,Function.comp_apply,map_mul]

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ]

noncomputable def run (M : Matrix κ ι R[X]) (x : Word ι R) : Word κ R :=
  fun i => ∑ j, act (M i j) (x j)

omit [Fintype κ] in
theorem run_apply (M : Matrix κ ι R[X]) (x : Word ι R) (i : κ) (t : ℕ) :
    run M x i t = ∑ j, act (M i j) (x j) t := Finset.sum_apply _ _ _

omit [Fintype κ] in
theorem run_zero (x : Word ι R) : run (0 : Matrix κ ι R[X]) x = 0 := by
  funext i
  simp [run]

@[simp] theorem run_one [DecidableEq ι] (x : Word ι R) :
    run (1 : Matrix ι ι R[X]) x = x := by
  funext i
  unfold run
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

omit [Fintype κ] in
theorem run_add (M : Matrix κ ι R[X]) (x y : Word ι R) :
    run M (x+y) = run M x + run M y := by
  funext i
  simp [run,sum_add_distrib]

omit [Fintype κ] in
theorem run_sub (M N : Matrix κ ι R[X]) (x : Word ι R) :
    run (M-N) x = run M x - run N x := by
  funext i
  simp [run,sum_sub_distrib]

omit [Fintype κ] in
theorem run_smul (M : Matrix κ ι R[X]) (c : R) (x : Word ι R) :
    run M (c • x) = c • run M x := by
  funext i
  simp [run,smul_sum]

theorem run_mul (M : Matrix ρ κ R[X]) (N : Matrix κ ι R[X]) (x : Word ι R) :
    run (M*N) x = run M (run N x) := by
  funext i
  simp only [run,Matrix.mul_apply,act,map_sum,LinearMap.sum_apply,map_mul,Module.End.mul_apply]
  rw [sum_comm]

def castWord (f : R →+* S) (x : Word ι R) : Word ι S := fun i => f ∘ x i

omit [Fintype κ] in
theorem run_map (f : R →+* S) (M : Matrix κ ι R[X]) (x : Word ι R) :
    run (M.map (Polynomial.mapRingHom f)) (castWord f x) = castWord f (run M x) := by
  funext i t
  simp only [castWord,Function.comp_apply,run_apply,Matrix.map_apply,
    map_sum]
  exact sum_congr rfl (fun j _ => act_map f (M i j) (x j) t)

def Fits (M : Matrix κ ι R[X]) (ℓ t : ℕ) : Prop :=
  ∀ i j d, d ∈ (M i j).support → t + d < ℓ

def Agree (ℓ : ℕ) (x y : Word ι R) : Prop := ∀ i t, t < ℓ → x i t = y i t

omit [Fintype κ] in
theorem run_local {M : Matrix κ ι R[X]} {ℓ t : ℕ} {x y : Word ι R}
    (h : Agree ℓ x y) (fit : Fits M ℓ t) (i : κ) :
    run M x i t = run M y i t := by
  rw [run_apply,run_apply]
  apply sum_congr rfl
  intro j _
  rw [act_sum,act_sum]
  apply sum_congr rfl
  intro d hd
  rw [h j _ (fit i j d hd)]

end SLC.IntegerLift
