import SLC.Paper.IntegerLiftCore

/-!
# Lemma 35, finite integer lifting for a matrix pencil

For arbitrary integer matrices A and B, the hypotheses are the two
factorizations in Lemma 34, the degree bound on V, and any nonzero
column minor of the full row size of E. The modulus is the positive
coefficient gcd, including the empty minor at rank zero.
-/

namespace SLC.IntegerLift
open Polynomial Finset

variable {N S R K T : Type} [Fintype N] [Fintype S] [Fintype R]
    [DecidableEq N] [DecidableEq S] [DecidableEq R] [CommRing K] [CommRing T]

noncomputable def pencil (A B : Matrix S N K) : Matrix S N K[X] :=
  Matrix.of fun i j => C (A i j) + C (B i j) * X

def step (A B : Matrix S N K) (x y : N → K) : S → K :=
  A.mulVec x + B.mulVec y

omit [Fintype S] [DecidableEq S] [DecidableEq N] in
theorem run_pencil (A B : Matrix S N K) (x : Word N K) (i : S) (t : ℕ) :
    run (pencil A B) x i t = step A B (fun j => x j t) (fun j => x j (t+1)) i := by
  simp only [run_apply,pencil,Matrix.of_apply,act_add,act_mul,Module.End.mul_apply,
    LinearMap.add_apply,act_C,Pi.add_apply,Pi.smul_apply,smul_eq_mul,act_X,
    sum_add_distrib,step,Matrix.mulVec,dotProduct]

omit [Fintype S] [Fintype N] [DecidableEq N] [DecidableEq S] in
theorem map_pencil (A B : Matrix S N K) (f : K →+* T) :
    (pencil A B).map (Polynomial.mapRingHom f) = pencil (A.map f) (B.map f) := by
  ext i j : 1
  change Polynomial.map f (C (A i j) + C (B i j) * X) = C (f (A i j)) + C (f (B i j)) * X
  simp

def FiniteRun (A B : Matrix S N K) (b : Word S K) (ℓ : ℕ)
    (x : Fin (ℓ+1) → N → K) : Prop :=
  ∀ t : Fin ℓ, step A B (x t.castSucc) (x t.succ) = fun i => b i t.val

omit [Fintype S] [DecidableEq S] [DecidableEq N] in
theorem finite_iff (A B : Matrix S N K) (b : Word S K) (ℓ : ℕ) :
    (∃ x, FiniteRun A B b ℓ x) ↔ (∃ x, Agree ℓ (run (pencil A B) x) b) := by
  constructor
  · rintro ⟨x,hx⟩
    let y := fun j t => if h : t < ℓ+1 then x ⟨t,h⟩ j else 0
    refine ⟨y,fun i t ht => ?_⟩
    rw [run_pencil]
    simp only [y,dif_pos (show t < ℓ+1 by omega),dif_pos (show t+1 < ℓ+1 by omega)]
    exact congrFun (hx ⟨t,ht⟩) i
  · rintro ⟨x,hx⟩
    refine ⟨fun t j => x j t.val,fun t => ?_⟩
    funext i
    exact (run_pencil A B x i t.val).symm.trans (hx i t.val t.isLt)

variable (A B : Matrix S N ℤ) (E : Matrix R N ℤ[X]) (U : Matrix R S ℤ[X])
    (V : Matrix S R ℚ[X]) (I : R → N) (b : Word S ℤ)

def ResidueWord (m : ℕ) (r : ℕ → N → ZMod m) : Prop :=
  ∀ t, step (A.map (Int.castRingHom (ZMod m))) (B.map (Int.castRingHom (ZMod m)))
    (r t) (r (t+1)) = fun i => (b i t : ZMod m)

omit [Fintype S] [DecidableEq N] [DecidableEq S] in
theorem residue_pencil {m : ℕ} (r : ℕ → N → ZMod m) :
    ResidueWord A B b m r ↔ Residue (pencil A B) b m (fun j t => r t j) := by
  unfold Residue
  rw [map_pencil]
  constructor
  · intro h
    funext i t
    rw [run_pencil]
    exact congrFun (h t) i
  · intro h t
    funext i
    have e := congrFun (congrFun h i) t
    rw [run_pencil] at e
    exact e

theorem finite_integer_lifting
    (hE : E = U * pencil A B) (hM : rational (pencil A B) = V * rational E)
    (hV : ∀ i j, (V i j).natDegree ≤ 1) (nz : (E.submatrix id I).det ≠ 0) :
    0 < modulus E I ∧
    ((run (P₀ U V) (castWord rat b) = 0) →
      (∃ r, ResidueWord A B b (modulus E I) r) →
      ∀ ℓ, ∃ x, FiniteRun A B b ℓ x) ∧
    (∀ ℓ x, FiniteRun A B b ℓ x →
      (∃ r, FiniteRun (A.map (Int.castRingHom (ZMod (modulus E I))))
        (B.map (Int.castRingHom (ZMod (modulus E I))))
        (castWord (Int.castRingHom (ZMod (modulus E I))) b) ℓ r) ∧
      ∀ t, Fits (P₀ U V) ℓ t → ∀ i, run (P₀ U V) (castWord rat b) i t = 0) := by
  refine ⟨modulus_pos E I nz,?_,?_⟩
  · rintro hb ⟨r,hr⟩ ℓ
    exact (finite_iff A B b ℓ).mpr (lift_word _ E U V I b hE hM hV hb _
      ((residue_pencil A B b r).mp hr) ℓ)
  · intro ℓ x hx
    obtain ⟨y,hy⟩ := (finite_iff A B b ℓ).mp ⟨x,hx⟩
    obtain ⟨res,test⟩ := necessary _ E U V b hE hM hy (modulus E I)
    rw [map_pencil] at res
    exact ⟨(finite_iff _ _ _ _).mpr res,test⟩

end SLC.IntegerLift
