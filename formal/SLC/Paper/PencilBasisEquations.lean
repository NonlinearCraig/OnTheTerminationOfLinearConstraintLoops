import SLC.Paper.PencilBasisSmall
import SLC.Paper.PencilBasisClear

/-!
# Explicit coefficient equations for small polynomial multipliers

The variables are the coefficients of s multipliers of degree at most n.
The test coordinates can be chosen arbitrarily from the product rows.
-/

namespace SLC.PencilBasis

open Polynomial Matrix

noncomputable section

abbrev Variables (s n : ℕ) := Fin s × Fin (n+1)

variable {s n : ℕ} {R : Type} [CommRing R]

def polynomial (z : Variables s n → R) (i : Fin s) :=
  ∑ k : Fin (n+1), C (z (i,k)) * X^k.val

def entry (A B : Matrix (Fin s) (Fin n) R) (w : Variables s n) (j : Fin n) (t : ℕ) :=
  (X^w.2.val * pencil A B w.1 j).coeff t

theorem entry_eq (A B : Matrix (Fin s) (Fin n) R) (w : Variables s n) (j : Fin n) (t : ℕ) :
    entry A B w j t =
      (if t = w.2.val then A w.1 j else 0) +
      (if t = w.2.val+1 then B w.1 j else 0) := by
  have e : X^w.2.val * pencil A B w.1 j =
      C (A w.1 j)*X^w.2.val + C (B w.1 j)*X^(w.2.val+1) := by
    simp only [pencil,Matrix.of_apply,pow_succ]
    ring
  rw [entry,e,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X_pow]

theorem extract (A B : Matrix (Fin s) (Fin n) R) (z : Variables s n → R)
    (j : Fin n) (t : ℕ) :
    (∑ i, polynomial z i * pencil A B i j).coeff t = ∑ w, z w*entry A B w j t := by
  rw [Fintype.sum_prod_type]
  simp only [polynomial,Finset.sum_mul,finset_sum_coeff,mul_assoc,coeff_C_mul,entry]

theorem poly_coeff (z : Variables s n → R) (i : Fin s) (k : Fin (n+1)) :
    (polynomial z i).coeff k.val = z (i,k) := by
  simp [polynomial,finset_sum_coeff,Fin.val_inj]

theorem poly_above (z : Variables s n → R) (i : Fin s) (t : ℕ) (ht : n < t) :
    (polynomial z i).coeff t = 0 := by
  rw [polynomial,finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro k _
  rw [coeff_C_mul_X_pow,if_neg (show t ≠ k.val by omega)]

theorem poly_degree (z : Variables s n → R) (i : Fin s) :
    (polynomial z i).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  exact poly_above z i

theorem poly_recover (f : Fin s → R[X]) (hf : ∀ i, (f i).natDegree ≤ n) :
    polynomial (n := n) (fun w => (f w.1).coeff w.2.val) = f := by
  funext i
  ext t
  by_cases h : t < n+1
  · exact poly_coeff _ i ⟨t,h⟩
  · rw [poly_above _ _ _ (by omega),coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hf i) (by omega))]

variable (A B : Matrix (Fin s) (Fin n) ℤ)

abbrev overQ (A : Matrix (Fin s) (Fin n) ℤ) := A.map (Int.castRingHom ℚ)

structure Bounded (H : ℕ) : Prop where
  ha : ∀ i j, (A i j).natAbs ≤ H
  hb : ∀ i j, (B i j).natAbs ≤ H

variable {A B} {H : ℕ}

theorem Bounded.entry (h : Bounded A B H) (w : Variables s n) (j : Fin n) (t : ℕ) :
    (entry A B w j t).natAbs ≤ H := by
  rw [entry_eq]
  split_ifs
  · omega
  · simpa using h.ha w.1 j
  · simpa using h.hb w.1 j
  · simp

def multBound (n H : ℕ) := smallBound (n + (n+1)*n) (H+1)

theorem multBound_pos (n H : ℕ) : 0 < multBound n H := smallBound_pos _ _

theorem prescribed {I : Type} [Fintype I] (h : Bounded A B H)
    (card : Fintype.card I ≤ n + (n+1)*n)
    (col : I → Fin n) (pos : I → ℕ) (target : I → ℤ) (ht : ∀ i, (target i).natAbs ≤ 1)
    (f : Fin s → ℚ[X]) (hf : ∀ i, (f i).natDegree ≤ n)
    (fit : ∀ l, (∑ i, f i * pencil (overQ A) (overQ B) i (col l)).coeff (pos l) = target l) :
    ∃ (d : ℤ) (u : Fin s → ℤ[X]), d ≠ 0 ∧
      (∀ i, (u i).natDegree ≤ n) ∧ (∀ i t, ((u i).coeff t).natAbs ≤ multBound n H) ∧
      ∀ l, (∑ i, u i * pencil A B i (col l)).coeff (pos l) = d * target l := by
  let a (w : Variables s n) (l : I) := entry A B w (col l) (pos l)
  have ha (w l) : (a w l).natAbs ≤ H+1 := (h.entry w _ _).trans (Nat.le_succ _)
  have hv (l : I) : (target l).natAbs ≤ H+1 := (ht l).trans (by omega)
  have solve : ∃ x : Variables s n → ℚ, ∀ l, ∑ w, x w*(a w l : ℚ) = (target l : ℚ) := by
    refine ⟨fun w => (f w.1).coeff w.2.val,fun l => ?_⟩
    have e := fit l
    rw [← poly_recover f hf,extract] at e
    simpa [a,entry_eq,overQ] using e
  obtain ⟨d,z,hd,_,hz,he⟩ := small_solution a target ha hv solve
  have le : smallBound (Fintype.card I) (H+1) ≤ multBound n H := by
    unfold multBound smallBound IntegerHull.Box.radius
    exact (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left 2 (Nat.add_le_add_right card 1))) 1) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.add_le_add_right card 1))
  refine ⟨d,polynomial z,hd,poly_degree z,fun i t => ?_,fun l => ?_⟩
  · by_cases ht : t < n+1
    · exact (congrArg Int.natAbs (poly_coeff z i ⟨t,ht⟩)).le.trans ((hz _).trans le)
    · rw [poly_above _ _ _ (by omega)]
      exact Nat.zero_le _
  · rw [extract]
    exact he l

end
end SLC.PencilBasis
