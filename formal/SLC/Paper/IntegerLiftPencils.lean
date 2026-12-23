import SLC.Paper.IntegerLiftTests
import SLC.Paper.PencilBasisClear

/-!
# Lemmas 34 and 35 together

One modulus and one bounded-window identity work for every word for
the given integer pencil. Arbitrarily long finite realizations yield
one infinite residue word by compactness of its finite alphabet.
No assertion of an infinite integer realization is made.
-/

namespace SLC.IntegerLift
open Polynomial Finset

variable {n s r : ℕ} (A B : Matrix (Fin s) (Fin n) ℤ)

theorem all_lengths_iff
    (E : Matrix (Fin r) (Fin n) ℤ[X]) (U : Matrix (Fin r) (Fin s) ℤ[X])
    (V : Matrix (Fin s) (Fin r) ℚ[X]) (I : Fin r → Fin n)
    (hE : E = U * pencil A B) (hM : rational (pencil A B) = V * rational E)
    (du : ∀ i j, (U i j).natDegree ≤ n) (dv : ∀ i j, (V i j).natDegree ≤ 1)
    (nz : (E.submatrix id I).det ≠ 0) (b : Word (Fin s) ℤ) :
    (∀ ℓ, ∃ x, FiniteRun A B b ℓ x) ↔
      run (P₀ U V) (castWord rat b) = 0 ∧ ∃ z, ResidueWord A B b (modulus E I) z := by
  obtain ⟨pos,fwd,rev⟩ := finite_integer_lifting A B E U V I b hE hM dv nz
  constructor
  · intro h
    constructor
    · funext i t
      have fit : Fits (P₀ U V) (t+(n+1)+1) t := by
        intro a j d hd
        have := (le_natDegree_of_mem_supp d hd).trans (degree_projector du dv a j)
        omega
      obtain ⟨x,hx⟩ := h (t+(n+1)+1)
      exact (rev _ x hx).2 t fit i
    · let m := modulus E I
      haveI : NeZero m := ⟨pos.ne'⟩
      let edge := fun (i : ℕ) (u v : Fin n → ZMod m) =>
        step (A.map (Int.castRingHom (ZMod m))) (B.map (Int.castRingHom (ZMod m))) u v =
          fun j => (b j i : ZMod m)
      apply finite_alphabet edge
      intro k
      obtain ⟨x,hx⟩ := h k
      exact ⟨fun t j => (x t j : ZMod m),finite_reduce hx m⟩
  · exact fun h => fwd h.1 h.2

theorem one_modulus :
    ∃ (m : ℕ) (L : Matrix (Fin s) (Fin s) ℚ[X]), 0 < m ∧
      L * rational (pencil A B) = 0 ∧ (∀ i j, (L i j).natDegree ≤ n+1) ∧
      ∀ b : Word (Fin s) ℤ, (∀ ℓ, ∃ x, FiniteRun A B b ℓ x) ↔
        run L (castWord rat b) = 0 ∧ ∃ z, ResidueWord A B b m z := by
  obtain ⟨r,E,U,V,hE,hM,_,du,dv,I,nz⟩ := PencilBasis.integral_factorization A B
  exact ⟨modulus E I,P₀ U V,modulus_pos E I nz,
    projector (pencil A B) E U V hE hM,degree_projector du dv,
    all_lengths_iff A B E U V I hE hM du dv nz⟩

end SLC.IntegerLift
