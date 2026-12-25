import SLC.Paper.IntegerHullCoordinates
import Mathlib.Data.Rat.Floor

/-!
# A bounded set of integral points

Subtract integer parts of all coefficients on zero-scale directions.
The remaining integral point is still feasible. The sum of the positive
scales is one, so every remaining coefficient is in [0,1].
-/

namespace SLC.IntegerHull.Box
open Finset Separations

variable {n r H : ℕ} {I : Type}

def intBound (n r H : ℕ) := (4*n+1+r) * bound n H

private theorem bounded_sum [Fintype I] {m B : ℕ} (size : Fintype.card I ≤ m)
    (w : I → ℚ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1) (u : I → ℤ)
    (hu : ∀ i, (u i).natAbs ≤ B) (z : ℤ)
    (sum : ∑ i, w i * u i = (z:ℚ)) : z.natAbs ≤ m * B := by
  have le : |(z:ℚ)| ≤ (↑(m * B):ℚ) := by
    rw [← sum]
    calc
      _ ≤ ∑ i, |w i * (u i:ℚ)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : I, (B:ℚ) := by
        apply sum_le_sum
        intro i _
        rw [abs_mul,abs_of_nonneg (hw i).1]
        have b : |(u i:ℚ)| ≤ (B:ℚ) := by
          have := hu i
          exact_mod_cast (show |u i| ≤ (B:ℤ) from abs_le.mpr (by omega))
        exact (mul_le_of_le_one_left (abs_nonneg _) (hw i).2).trans b
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr size) (Nat.cast_nonneg _)
  have ans : |z| ≤ (↑(m * B):ℤ) := by exact_mod_cast le
  have := abs_le.mp ans
  omega

theorem bounded_below (P : Rows n r) (pos : 1 ≤ H) (h : Height P H)
    (x : ZEdge n) (hx : valid P x) :
    ∃ z : ZEdge n, valid P z ∧ Bounded (intBound n r H) z ∧
      Ray P (liftPair x - liftPair z) := by
  have e : Over ℚ P (liftPair x).1 (liftPair x).2 := by
    intro i
    change (P.rhs i:ℚ) ≤ form P i (liftPair x)
    rw [form_lift]
    exact Int.cast_le.mpr (hx i)
  obtain ⟨J,inst,v,s,w,size,ok,nn,mass,sum⟩ := decompose P pos h e
  let c (i : J) := if s i = 0 then ⌊w i⌋₊ else 0
  let a (i : J) := w i - (c i:ℚ)
  have bounds (i : J) : 0 ≤ a i ∧ a i ≤ 1 := by
    by_cases z : s i = 0
    · simp only [a,c,if_pos z]
      exact ⟨sub_nonneg.mpr (Nat.floor_le (nn i)),
        (sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (w i))).le⟩
    have le : (1:ℚ) ≤ s i := by exact_mod_cast (show 1 ≤ s i by omega)
    have single : w i * (s i:ℚ) ≤ 1 :=
      (single_le_sum (f := fun j => w j * (s j:ℚ))
        (fun j _ => mul_nonneg (nn j) (Nat.cast_nonneg _)) (mem_univ i)).trans mass.le
    simp only [a,c,if_neg z,Nat.cast_zero,sub_zero]
    exact ⟨nn i,(le_mul_of_one_le_right (nn i) le).trans single⟩
  have eq (i : J) : a i * s i = w i * s i := by
    by_cases z : s i = 0 <;> simp [a,c,z]
  let z := x - ∑ i, c i • v i
  have avg : ∑ i, a i • liftPair (v i) = liftPair z := by
    simp only [z,map_sub,map_sum,map_nsmul,a,sub_smul,sum_sub_distrib,sum,Nat.cast_smul_eq_nsmul]
  refine ⟨z,fun j => ?_,⟨fun j => ?_,fun j => ?_⟩,fun j => ?_⟩
  · change P.rhs j ≤ P.lhs j z
    rw [← Int.cast_le (R := ℚ),← form_lift,← avg,map_sum]
    calc
      _ = ∑ i, w i * s i * P.rhs j := by rw [← sum_mul,mass,one_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        rw [← eq i,mul_assoc,map_smul,smul_eq_mul]
        exact mul_le_mul_of_nonneg_left ((ok i).2.2 j) (bounds i).1
  · apply bounded_sum size a bounds (fun i => (v i).1 j) (fun i => (ok i).2.1.1 j)
    have hl (w : ZEdge n) : liftPair w = (castVec w.1, castVec w.2) := rfl
    have p := congrFun (congrArg Prod.fst avg) j
    simp only [hl,castVec,Prod.fst_sum,Prod.smul_fst,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at p
    exact p
  · apply bounded_sum size a bounds (fun i => (v i).2 j) (fun i => (ok i).2.1.2 j)
    have hl (w : ZEdge n) : liftPair w = (castVec w.1, castVec w.2) := rfl
    have p := congrFun (congrArg Prod.snd avg) j
    simp only [hl,castVec,Prod.snd_sum,Prod.smul_snd,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at p
    exact p
  · rw [← map_sub,show x - z = ∑ i, c i • v i from sub_sub_cancel x _,
      map_sum,map_sum]
    apply sum_nonneg
    intro i _
    by_cases zero : s i = 0
    · have ray : 0 ≤ form P j (liftPair (v i)) := by simpa [zero] using (ok i).2.2 j
      rw [map_nsmul,map_nsmul,nsmul_eq_mul]
      exact mul_nonneg (Nat.cast_nonneg _) ray
    simp [c,zero]

theorem integer_bounded_generators (P : Rows n r) (pos : 1 ≤ H) (h : Height P H) :
    ∃ (I : Type) (_ : Fintype I) (v : I → ZEdge n),
      (∀ i, valid P (v i) ∧ Bounded (intBound n r H) (v i)) ∧
      ∀ z : QEdge n, hull P z.1 z.2 ↔ Generated P (fun i => liftPair (v i)) z := by
  obtain ⟨I,inst,u,ok,gen⟩ := integer_generators P
  choose v hv small dir using fun i => bounded_below P pos h (u i) (ok i)
  refine ⟨I,inst,v,fun i => ⟨hv i,small i⟩,fun z => ⟨?_,
    generated_in_hull (fun i => Conv.single (hv i))⟩⟩
  intro hz
  obtain ⟨y,⟨J,inst',t,w,_,hw,mass,rfl⟩,ray⟩ := (gen z).mp hz
  refine ⟨_,⟨J,inst',t,w,fun _ => trivial,hw,mass,rfl⟩,fun j => ?_⟩
  have hr := ray j
  rw [map_sub,map_sum,sub_nonneg] at hr ⊢
  apply le_trans _ hr
  apply sum_le_sum
  intro i _
  have hd := dir (t i) j
  rw [map_sub,sub_nonneg] at hd
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left hd (hw i)

end SLC.IntegerHull.Box
