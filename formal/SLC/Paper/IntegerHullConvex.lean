import SLC.Paper.IntegerHullBalance
import Mathlib.LinearAlgebra.Matrix.Integer
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Pi

/-!
# Finite rational convex combinations

Clearing the weights and repeating each point converts any rational
convex combination into an equal-weight average. This allows the
integer exchange argument to be applied without changing the average.
-/

namespace SLC.IntegerHull

open Finset
variable {n r : ℕ} {α X : Type} [AddCommGroup X] [Module ℚ X]
  {s : α → Prop} {f : α → X} {x y : X}

/-- The rational convex hull of the images of the admissible points. -/
def Conv (s : α → Prop) (f : α → X) (x : X) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (z : I → α) (w : I → ℚ),
    (∀ i, s (z i)) ∧ (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • f (z i) = x

theorem Conv.single {z : α} (hz : s z) : Conv s f (f z) :=
  ⟨Unit,inferInstance,fun _ => z,fun _ => 1,fun _ => hz,fun _ => zero_le_one,by simp,by simp⟩

theorem Conv.combine {I : Type} [Fintype I] (v : I → X) (w : I → ℚ)
    (hv : ∀ i, Conv s f (v i)) (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) :
    Conv s f (∑ i, w i • v i) := by
  unfold Conv at hv
  choose J inst u a hu ha m e using hv
  letI : ∀ i, Fintype (J i) := inst
  refine ⟨Σ i, J i,inferInstance,fun p => u p.1 p.2,fun p => w p.1 * a p.1 p.2,
    fun p => hu p.1 p.2,fun p => mul_nonneg (hw _) (ha _ _),?_,?_⟩
  · simp only [Fintype.sum_sigma,← mul_sum,m,mul_one,mass]
  · simp only [Fintype.sum_sigma,mul_smul,← Finset.smul_sum,e]

theorem Conv.mix (hx : Conv s f x) (hy : Conv s f y) {a b : ℚ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ab : a + b = 1) :
    Conv s f (a • x + b • y) := by
  let z (i : Bool) := if i then x else y
  let w (i : Bool) := if i then a else b
  have h := Conv.combine (s := s) (f := f) z w (by intro i; cases i <;> assumption)
    (by intro i; cases i <;> assumption) (by simpa [w] using ab)
  simpa [w,z] using h

/-- A single positive denominator, also for empty finite indexing types. -/
theorem commonDen {I : Type} [Fintype I] (a : I → ℚ) :
    ∃ q : ℕ, 0 < q ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = q * a i := by
  let M : Matrix I Unit ℚ := Matrix.of fun i _ => a i
  refine ⟨M.den,Nat.pos_of_ne_zero M.den_ne_zero,fun i => ⟨M.num i (),?_⟩⟩
  rw [mul_comm]
  exact (div_eq_iff (Nat.cast_ne_zero.mpr M.den_ne_zero)).mp (M.num_div_den i ())

theorem Conv.average (h : Conv s f x) :
    ∃ (I : Type) (_ : Fintype I) (z : I → α), (∀ i, s (z i)) ∧
      0 < (Fintype.card I : ℚ) ∧ ∑ i, f (z i) = (Fintype.card I : ℚ) • x := by
  obtain ⟨I,inst,z,w,hz,hw,mass,rfl⟩ := h
  obtain ⟨q,hq,scaled⟩ := commonDen w
  choose v hv using scaled
  have hq' : (0:ℚ) < q := Nat.cast_pos.mpr hq
  let m (i : I) := (v i).toNat
  have counts (i : I) : (m i : ℚ) = q * w i := by
    have pos : 0 ≤ v i := by
      have p : (0:ℚ) ≤ v i := by rw [hv]; exact mul_nonneg hq'.le (hw i)
      exact_mod_cast p
    unfold m
    rw [← hv,← Int.cast_natCast,Int.toNat_of_nonneg pos]
  let J := Σ i, Fin (m i)
  have size : (Fintype.card J : ℚ) = q := by
    simp only [J,Fintype.card_sigma,Fintype.card_fin,Nat.cast_sum,counts,← mul_sum,mass,mul_one]
  refine ⟨J,inferInstance,fun p => z p.1,fun p => hz _,size.symm ▸ hq',?_⟩
  rw [size]
  simp only [J,Fintype.sum_sigma,sum_const,card_univ,Fintype.card_fin]
  rw [Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← Nat.cast_smul_eq_nsmul ℚ,counts,mul_smul]

abbrev QVec (n : ℕ) := Fin n → ℚ
abbrev QEdge (n : ℕ) := QVec n × QVec n

def castVec (x : Vec n) : QVec n := fun j => x j

def liftPair : ZEdge n →+ QEdge n where
  toFun z := (castVec z.1,castVec z.2)
  map_zero' := by ext <;> simp [castVec]
  map_add' a b := by ext <;> simp [castVec]

theorem liftPair_apply (x y : Vec n) :
    liftPair (x,y) = (castVec x,castVec y) := rfl

/-- Integer edge hull, interpreted over ℚ. -/
def hull (P : Rows n r) (x y : QVec n) := Conv (valid P) liftPair (x,y)

theorem hull_single {P : Rows n r} {x y : Vec n} (e : P.Step x y) :
    hull P (castVec x) (castVec y) := Conv.single (f := liftPair) (s := valid P) (z := (x,y)) e

/-- Uniformly close integer representatives for every edge of the hull. -/
theorem balancedAverage (P : Rows n r) :
    ∃ M : Fin n → ℕ, ∀ x y, hull P x y →
      ∃ (I : Type) (_ : Fintype I) (z : I → ZEdge n), (∀ i, valid P (z i)) ∧
        (∀ i l j, (z i).1 j - (z l).1 j ≤ M j) ∧ 0 < (Fintype.card I : ℚ) ∧
        ∑ i, castVec (z i).1 = (Fintype.card I : ℚ) • x ∧
        ∑ i, castVec (z i).2 = (Fintype.card I : ℚ) • y := by
  obtain ⟨M,bal⟩ := balance P
  refine ⟨M,fun x y e => ?_⟩
  obtain ⟨I,inst,u,hu,pos,avg⟩ := Conv.average e
  obtain ⟨z,hz,sum,diff⟩ := bal I u hu
  rw [← map_sum,← sum,map_sum] at avg
  have hl (w : ZEdge n) : liftPair w = (castVec w.1, castVec w.2) := rfl
  refine ⟨I,inst,z,hz,diff,pos,?_,?_⟩
  · simpa only [hl,Prod.fst_sum,Prod.smul_fst] using congrArg Prod.fst avg
  · simpa only [hl,Prod.snd_sum,Prod.smul_snd] using congrArg Prod.snd avg

end SLC.IntegerHull
