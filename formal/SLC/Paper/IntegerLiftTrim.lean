import SLC.Paper.IntegerLiftAlphabet
import SLC.Paper.CentralSlacks
import SLC.RowMatrices

/-! Transfer the finite alphabet test to integer inequalities at arbitrary starts. -/

namespace SLC.IntegerLift
open Chain Slacks Finset Polynomial

variable {n r s : ℕ}

private def form (a : Vec n) : (Fin n → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ j, (a j : ℚ) * x j
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _

variable (P : Rows n r)

private theorem embed (i : Fin r) (x y : Vec n) :
    form (P.A i) (castVec x) + form (P.B i) (castVec y) = (P.lhs i (x,y) : ℚ) := by
  rw [P.lhs_eq]
  simp [form,castVec]

private theorem edge_iff (x y : Vec n) :
    Edge (form ∘ P.A) (form ∘ P.B) (fun i => (P.rhs i : ℚ)) (castVec x) (castVec y) ↔
      P.Step x y := by
  simp only [Edge,Function.comp_apply,embed,Int.cast_le,Rows.Step]

def Length (k : ℕ) : Prop := ∃ z, PathFrom P.Step z k

variable (p : Fin s → Fin r)

def subA : Matrix (Fin s) (Fin n) ℤ := Matrix.of (P.A ∘ p)
def subB : Matrix (Fin s) (Fin n) ℤ := Matrix.of (P.B ∘ p)

theorem sub_eq (x y : Vec n) (j : Fin s) :
    step (subA P p) (subB P p) x y j = P.lhs (p j) (x,y) := (P.lhs_eq _ _ _).symm

structure Trim (D U : ℕ) : Prop where
  cut : ∀ k, Length P (k+D+D) → BoxPath (subA P p) (subB P p) (P.rhs ∘ p) U k
  restore : ∀ k, BoxPath (subA P p) (subB P p) (P.rhs ∘ p) U k → Length P k

theorem trim_exists : ∃ (s : ℕ) (p : Fin s → Fin r) (D U : ℕ),
    Function.Injective p ∧ Trim P p D U := by
  classical
  let A := form ∘ P.A
  let B := form ∘ P.B
  let c := fun i => (P.rhs i : ℚ)
  let J := { i // Supported A B i }
  letI : Fintype J := by unfold J; infer_instance
  let s := Fintype.card J
  let e : Fin s ≃ J := (Fintype.equivFin J).symm
  let p : Fin s → Fin r := fun j => (e j).val
  obtain ⟨D,U,h⟩ := central A B c
  refine ⟨s,p,D,U,fun i j g => e.injective (Subtype.ext g),?_,?_⟩
  · rintro k ⟨_,x,_,hx⟩
    have q := h (fun t => castVec (x t)) (k+D+D)
      (fun t ht => (edge_iff P _ _).mpr (hx t ht))
    refine ⟨fun t => x (D+t),fun t ht j => ?_⟩
    have a := q (D+t) (by omega) (by omega) (p j) (e j).property
    simp only [slack,A,B,c,Function.comp_apply,embed] at a
    rw [sub_eq]
    simp only [Function.comp_apply,← Nat.add_assoc]
    have z : 0 ≤ P.lhs (p j) (x (D+t),x (D+t+1)) - P.rhs (p j) ∧
        P.lhs (p j) (x (D+t),x (D+t+1)) - P.rhs (p j) ≤ (U : ℤ) := by exact_mod_cast a
    omega
  · rintro k ⟨x,hx⟩
    have g : ∀ t < k, ∀ i, Supported A B i →
        c i ≤ A i (castVec (x t)) + B i (castVec (x (t+1))) := by
      intro t ht i hi
      obtain ⟨j,e'⟩ := e.surjective (⟨i,hi⟩ : J)
      have eq : p j = i := congrArg Subtype.val e'
      have a := (hx t ht j).1
      rw [sub_eq,Function.comp_apply,eq] at a
      simp only [A,B,c,Function.comp_apply,embed,Int.cast_le]
      exact a
    obtain ⟨z,hz⟩ := extend_integer A B c k x g
    exact ⟨_,z,rfl,fun t ht => (edge_iff P _ _).mp (hz t ht)⟩

variable {P p} {D U m : ℕ}

theorem cutoff {L} (trim : Trim P p D U) (spec : Correct (subA P p) (subB P p) L m) :
    Length P (threshold n m U + D + D) ↔ ∀ k, Length P k := by
  constructor
  · intro h k
    exact trim.restore k (box_cutoff _ _ _ _ spec (trim.cut _ h) k)
  · exact fun h => h _

/-- This decision procedure uses all letters in the box, so it avoids
a preliminary feasibility test for alphabet membership. The sharper
cutoff above still uses the projected cardinality. -/
def timeCheck (P : Rows n r) (p : Fin s → Fin r) (U m : ℕ) [NeZero m]
    (L : Matrix (Fin s) (Fin s) ℚ[X]) : Bool :=
  graphCheck (arc (m := m) (subA P p) (subB P p) L (value (U := U) (P.rhs ∘ p)))

theorem timeCheck_iff [NeZero m] {L} (trim : Trim P p D U)
    (spec : Correct (subA P p) (subB P p) L m) :
    timeCheck P p U m L = true ↔ ∀ k, Length P k := by
  rw [timeCheck,check_over _ _ _ _ spec]
  constructor
  · intro h k
    obtain ⟨x,a,hx⟩ := h k
    apply trim.restore
    refine ⟨x,fun t ht i => ?_⟩
    rw [hx t ht]
    have := (a t i).isLt
    simp only [value]
    omega
  · intro h k
    obtain ⟨x,a,hx⟩ := box_over _ _ _ _ (Nat.zero_lt_succ k)
      (trim.cut (k+1) (h _))
    exact ⟨x,fun t => (a t).val,fun t ht => hx t (by omega)⟩

end SLC.IntegerLift
