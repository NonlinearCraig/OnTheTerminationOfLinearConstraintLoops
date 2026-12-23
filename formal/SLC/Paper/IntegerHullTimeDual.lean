import SLC.Paper.IntegerHullTimeGrowth

/-!
# A polynomial trajectory for bounded right sides

Use Farkas on the coefficients in the binomial basis. The constant
coefficient has to satisfy the inequalities. Every higher coefficient
of the right sides must vanish. The alternative would give the
forbidden dual sequence from the bounded-letter lemma.
-/

namespace SLC.IntegerHull.Runtime
open Finset

variable {I : Type} [Fintype I] {n : ℕ}

abbrev Level (I : Type) [Fintype I] := Fin (Fintype.card I+1)
abbrev Test (I : Type) [Fintype I] := Level I × I × Bool

def sign (t : ℕ) (b : Bool) : ℚ := if b then 1 else if t = 0 then 1 else -1

def rhs (c : I → ℚ) (p : Test I) := if p.1.val = 0 then c p.2.1 else 0

def piece (A B : I → QVec n →ₗ[ℚ] ℚ) (t : ℕ) (i : I) (x : ℕ → QVec n) :=
  (A+B) i (x t) + if t < Fintype.card I then B i (x (t+1)) else 0

def system (A B : I → QVec n →ₗ[ℚ] ℚ) (p : Test I) : (ℕ → QVec n) →ₗ[ℚ] ℚ where
  toFun x := sign p.1.val p.2.2 * piece A B p.1.val p.2.1 x
  map_add' x y := by
    simp only [piece,Pi.add_apply,map_add,mul_add]
    split <;> ring
  map_smul' a x := by
    simp only [piece,Pi.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply]
    split <;> ring

def Program (A B : I → QVec n →ₗ[ℚ] ℚ) (c : I → ℚ) (x : ℕ → QVec n) :=
  ∀ p : Test I, rhs c p ≤ system A B p x

theorem program (A B : I → QVec n →ₗ[ℚ] ℚ) (c : I → ℚ) {U : ℚ}
    (long : Long A B c U) : ∃ x, Program A B c x := by
  let s := Fintype.card I
  by_contra bad
  obtain ⟨w,nn,cancel,pos⟩ := (SLC.Paper.farkas (system A B) (rhs c)).mp bad
  let a (t : Level I) (i : I) := w (t,i,true) + w (t,i,false) * sign t.val false
  let u (t : ℕ) := if h : t < s+1 then a ⟨t,h⟩ else 0
  have ua (t : Level I) : u t.val = a t := dif_pos t.isLt
  have inz (i : I) : 0 ≤ u 0 i := by
    rw [show u 0 = a 0 from ua 0]
    simpa [a,sign] using add_nonneg (nn (0,i,true)) (nn (0,i,false))
  have init : 0 < ∑ i, u 0 i * c i := by
    rw [show u 0 = a 0 from ua 0]
    simp only [Fintype.sum_prod_type,rhs,Fintype.sum_bool,← add_mul,mul_ite,mul_zero,
      sum_ite_irrel,sum_const_zero] at pos
    have eq (t : Level I) : t.val = 0 ↔ t = 0 := Fin.val_eq_zero_iff
    simpa [eq,a,sign,add_mul] using pos
  have ann (x) : ∑ t ∈ range (s+1), ∑ i, u t i * piece A B t i x = 0 := by
    rw [← Fin.sum_univ_eq_sum_range]
    have e := cancel x
    simp only [Fintype.sum_prod_type,Fintype.sum_bool] at e
    apply Eq.trans _ e
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro i _
    rw [ua]
    change (w (t,i,true) + w (t,i,false) * sign t.val false) * piece A B t.val i x =
      w (t,i,true) * (1 * piece A B t.val i x) +
        w (t,i,false) * (sign t.val false * piece A B t.val i x)
    ring
  have col (j : ℕ) (hj : j ≤ s) (x : QVec n) :
      (∑ t ∈ range (s+1), if t = j then test (A+B) x (u t) else 0) +
      (∑ t ∈ range (s+1), if t+1 = j then test B x (u t) else 0) = 0 := by
    let y (t : ℕ) := if t = j then x else 0
    have e (t : ℕ) (i : I) : piece A B t i y =
        (if t = j then (A+B) i x else 0) + (if t+1 = j then B i x else 0) := by
      simp only [piece,y,apply_ite ((A+B) i),apply_ite (B i),map_zero]
      by_cases h : t < Fintype.card I
      · simp [h]
      have : t+1 ≠ j := by unfold s at hj; omega
      simp [h,this]
    rw [← sum_add_distrib]
    apply Eq.trans _ (ann y)
    apply sum_congr rfl
    intro t _
    simp only [e,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_irrel,sum_const_zero]
    rfl
  apply no_dual long u inz init
  · intro x
    simpa using col 0 (Nat.zero_le _) x
  · intro j hj x
    have b : j < s := hj
    have l : j < s+1 := by omega
    have p : j+1 < s+1 := by omega
    simpa [l,p] using col (j+1) b x

end SLC.IntegerHull.Runtime
