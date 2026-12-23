import SLC.Paper.IntegerLiftProjection

/-!
# Lemma 33 with a quantitative midpoint bound

Apply the degree-one row basis to the transposed Bernstein pencil
A + t(B − A). Its bounded reverse multiplier gives controlled positive
weights in the saturated fiber at 1/2. The only remaining quantitative
hypothesis for the time test is runtime sufficiency with the degree
bound from Theorem 24.
-/

namespace SLC.IntegerLift
open Polynomial Matrix

variable {n r s L : ℕ} (P : Rows n r) (p : Fin s → Fin r)

private theorem bern_matrix :
    Saturated.pencil (qrows P.A ∘ p) (qrows P.B ∘ p) =
      (rational (pencil (subA P p) (subB P p - subA P p)))ᵀ := by
  ext i j : 1
  change (1-X)*C (P.A (p j) i : ℚ) + X*C (P.B (p j) i : ℚ) =
    Polynomial.map rat (C (P.A (p j) i) + C (P.B (p j) i - P.A (p j) i)*X)
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_X,Polynomial.map_C,
    Polynomial.map_C,map_sub,map_sub]
  change _ = C (P.A (p j) i : ℚ) + (C (P.B (p j) i : ℚ) - C (P.A (p j) i : ℚ))*X
  ring

private theorem bern_bound (h : InputBits P L) :
    PencilBasis.Bounded (subA P p) (subB P p - subA P p) (2^(L+1)) := by
  refine ⟨fun i j => (h.2.1 (p i) j).trans (Nat.pow_le_pow_right (by decide) (by omega)),?_⟩
  intro i j
  change (P.B (p i) j - P.A (p i) j).natAbs ≤ 2^(L+1)
  have := h.2.1 (p i) j
  have := h.2.2 (p i) j
  rw [pow_succ]
  omega

def midpointWidth (n L : ℕ) := sumWidth n L (reverseWidth n (L+1))

theorem midpointWidth_affine (n L : ℕ) :
    midpointWidth n L = ((2*((n+(n+1)*n+3)*(n*3+1))+1)*(n+2))*L + midpointWidth n 0 := by
  unfold midpointWidth sumWidth
  rw [(widths_affine n (L+1)).1,(widths_affine n (0+1)).1]
  ring

theorem midpoint_weights (h : InputBits P L) {R}
    (hs : Support (qrows P.A) (qrows P.B) p) (proj : Projected (qrows P.A) (qrows P.B) p R) :
    ∃ v ∈ Saturated.feasibleSet R (1/2), ∀ i, (1:ℝ) / 2^(midpointWidth n L) ≤ v i := by
  have ne : 0 < s := by
    obtain ⟨k,lt,_⟩ := proj
    exact Nat.zero_lt_of_lt lt
  haveI : Nonempty (Fin s) := ⟨⟨0,ne⟩⟩
  have sr : s ≤ r := by simpa using Fintype.card_le_of_injective p hs.inj
  have sl := sr.trans h.1
  have sl' := sl.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ L))
  obtain ⟨k,E,U,V,_,he,hm,_,_,_,_,dv,_,_,hv,⟨I,nz⟩,_⟩ :=
    basis_and_modulus_bits (L := L+1) (H := 2^(L+1)) (bern_bound P p h) sl' le_rfl
  have kn : k ≤ n := by simpa using Fintype.card_le_of_injective I (minor_injective E I nz)
  exact midpoint_from_basis (M := pencil (subA P p) (subB P p - subA P p)) (E := E)
    (U := U) (V := V) (I := I) (H := 2^reverseWidth n (L+1)) (N := midpointWidth n L)
    proj (bern_matrix P p) he hm nz hv dv (sum_bound (W := reverseWidth n (L+1)) sl kn) hs

theorem midpoint_height (h : InputBits P L) :
    MidpointHeight (qrows P.A) (qrows P.B) (midpointWidth n L) := by
  intro s p hs R proj _
  obtain ⟨v,feas,weights⟩ := midpoint_weights P p h hs proj
  refine ⟨1,2^(midpointWidth n L),Nat.zero_lt_one,Nat.pow_pos (by decide),le_rfl,v,feas,?_⟩
  simpa only [Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] using weights

/-- An explicit supported-row mass bound with the actual midpoint
objective. No hypothesis about heights of real LP optima is needed. -/
theorem row_mass {D : ℕ} (bits : InputBits P L)
    (degree : Degree24 (qrows P.A) (qrows P.B) (midpointWidth n L+1) D) :
    KernelBounds (overQ ∘ P.A) (overQ ∘ P.B) (2^D) (2^(midpointWidth n L+1)) :=
  kernel_bound_of_local _ _ (midpoint_height P bits) degree

def scale (n L D : ℕ) := max D (midpointWidth n L+1)

theorem time_of_degree {D : ℕ} (bits : InputBits P L)
    (hc : ∀ i, -((2 : ℤ)^L) ≤ P.rhs i)
    (degree : Degree24 (qrows P.A) (qrows P.B) (midpointWidth n L+1) D) :
    (scaleCheck P L (scale n L D) = true ↔ FiniteRuntime P) ∧
    (FiniteRuntime P → ∀ k, Length P k → k < 2^(runtimeExponent n L (scale n L D))) :=
  time_of_local P bits hc (midpoint_height P bits) degree

end SLC.IntegerLift
