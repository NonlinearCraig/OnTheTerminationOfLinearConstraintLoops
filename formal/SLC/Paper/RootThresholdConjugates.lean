import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integral polynomial for all signed square-root sums

Adjoining a number with integral square replaces P(X) by P(X−v)P(X+v).
A simultaneous expansion of the two translates proves integrality over ℤ.
The factor list retains repetitions and zero sums, so the radicands need
not be independent or distinct.
-/

namespace SLC.RootThreshold

open Polynomial Finset

noncomputable section

private theorem split_translation (p : ℤ[X]) {v : ℝ} {a : ℕ} (hv : v*v = (a : ℝ)) :
    ∃ A B : ℤ[X],
      (p.map (Int.castRingHom ℝ)).comp (X-C v) =
        A.map (Int.castRingHom ℝ) - C v * B.map (Int.castRingHom ℝ) ∧
      (p.map (Int.castRingHom ℝ)).comp (X+C v) =
        A.map (Int.castRingHom ℝ) + C v * B.map (Int.castRingHom ℝ) := by
  have cv : C ((Int.castRingHom ℝ) (a : ℤ)) = C v * C v := by
    rw [← map_mul,hv]
    simp
  induction p using Polynomial.induction_on with
  | C z => exact ⟨C z,0,by simp,by simp⟩
  | add p q hp hq =>
    obtain ⟨A,B,ha,hb⟩ := hp
    obtain ⟨D,E,hd,he⟩ := hq
    refine ⟨A+D,B+E,?_,?_⟩
    · rw [Polynomial.map_add,add_comp,ha,hd,Polynomial.map_add,Polynomial.map_add]
      ring
    · rw [Polynomial.map_add,add_comp,hb,he,Polynomial.map_add,Polynomial.map_add]
      ring
  | monomial n z ih =>
    obtain ⟨A,B,ha,hb⟩ := ih
    refine ⟨A*X + C (a : ℤ)*B,A+B*X,?_,?_⟩
    · rw [pow_succ,← mul_assoc,Polynomial.map_mul,Polynomial.map_X,mul_X_comp,ha]
      simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,map_C,cv]
      ring
    · rw [pow_succ,← mul_assoc,Polynomial.map_mul,Polynomial.map_X,mul_X_comp,hb]
      simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,map_C,cv]
      ring

theorem translation_product (p : ℤ[X]) {v : ℝ} {a : ℕ} (hv : v*v = (a : ℝ)) :
    ∃ q : ℤ[X], q.map (Int.castRingHom ℝ) =
      (p.map (Int.castRingHom ℝ)).comp (X-C v) * (p.map (Int.castRingHom ℝ)).comp (X+C v) := by
  obtain ⟨A,B,hA,hB⟩ := split_translation p hv
  have cv : C ((Int.castRingHom ℝ) (a : ℤ)) = C v * C v := by
    rw [← map_mul,hv]
    simp
  refine ⟨A*A - C (a : ℤ)*(B*B),?_⟩
  rw [hA,hB]
  simp only [Polynomial.map_sub,Polynomial.map_mul,map_C,cv]
  ring

def factors (l : List ℝ) : ℝ[X] := (l.map (fun v => X-C v)).prod

theorem factors_nil : factors [] = 1 := rfl

theorem factors_cons (x : ℝ) (l : List ℝ) :
    factors (x :: l) = (X-C x)*factors l := rfl

theorem factors_append (l t : List ℝ) : factors (l ++ t) = factors l * factors t := by
  simp [factors]

theorem factors_shift (l : List ℝ) (v : ℝ) :
    factors (l.map (· + v)) = (factors l).comp (X-C v) := by
  induction l with
  | nil => simp [factors_nil]
  | cons x l ih =>
    rw [List.map_cons,factors_cons,factors_cons,mul_comp,sub_comp,X_comp,C_comp,ih,map_add]
    ring

/-- Every chosen signed sum occurs among the roots. The list length
counts the multiplicities of all sign choices. -/
theorem conjugates {I : Type} (s : Finset I) (a : I → ℕ) (v : I → ℝ)
    (hv : ∀ i, v i * v i = (a i : ℝ)) (b : ℝ) (hb : ∀ i, |v i| ≤ b) :
    ∃ (p : ℤ[X]) (l : List ℝ),
      p.map (Int.castRingHom ℝ) = factors l ∧
      (∑ i ∈ s, v i) ∈ l ∧ l.length = 2^s.card ∧
      ∀ x ∈ l, |x| ≤ (s.card : ℝ)*b := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨X,[0],by simp [factors],by simp,by simp,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨p,l,hp,hx,hl,hu⟩ := ih
    obtain ⟨q,hq⟩ := translation_product p (hv i)
    refine ⟨q,l.map (· + v i) ++ l.map (· + -v i),?_,?_,?_,?_⟩
    · rw [hq,hp,factors_append,factors_shift,factors_shift,map_neg,sub_neg_eq_add]
    · rw [sum_insert hi,add_comm,List.mem_append]
      exact Or.inl (List.mem_map.mpr ⟨_,hx,rfl⟩)
    · simp only [List.length_append,List.length_map,hl,card_insert_of_notMem hi,pow_succ]
      omega
    · rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
      intro x h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        exact (abs_add_le _ _).trans (add_le_add (hu y hy) (hb i))
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        exact (abs_add_le _ _).trans (add_le_add (hu y hy) (by simpa using hb i))

end
end SLC.RootThreshold
