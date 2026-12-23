import SLC.Paper.SaturatedGram
import Mathlib.Algebra.Polynomial.Roots

/-! Exact degree control for the three polynomials in Lemma 25.
The bound uses the number of selected rows and is valid even when this
number is zero. -/

namespace SLC.Uniform
open Matrix Polynomial Saturated
noncomputable section

variable {r s t d e : ℕ} {R : Type} [CommRing R]

def Degrees (A : Matrix (Fin r) (Fin s) R[X]) (d : ℕ) : Prop :=
  ∀ i j, (A i j).natDegree ≤ d

theorem Degrees.transpose {A : Matrix (Fin r) (Fin s) R[X]} (ha : Degrees A d) :
    Degrees Aᵀ d := fun i j => ha j i

theorem Degrees.mul {A : Matrix (Fin r) (Fin s) R[X]}
    {B : Matrix (Fin s) (Fin t) R[X]} (ha : Degrees A d) (hb : Degrees B e) :
    Degrees (A * B) (d + e) := by
  intro i j
  rw [Matrix.mul_apply]
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact natDegree_mul_le.trans (Nat.add_le_add (ha i k) (hb k j))

theorem Degrees.det {A : Matrix (Fin r) (Fin r) R[X]} (ha : Degrees A d) :
    A.det.natDegree ≤ r*d := by
  rw [Matrix.det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hp : (∏ i, A (σ i) i).natDegree ≤ r*d := by
    apply (natDegree_prod_le _ _).trans
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => ha (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;>
    simpa [hs, Units.smul_def] using hp

theorem Degrees.adj {A : Matrix (Fin r) (Fin r) R[X]} (ha : Degrees A d) :
    Degrees A.adjugate ((r-1)*d) := by
  cases r with
  | zero => exact fun i => Fin.elim0 i
  | succ r =>
    intro i j
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have h : Degrees (A.submatrix j.succAbove i.succAbove) d :=
      fun a b => ha (j.succAbove a) (i.succAbove b)
    rw [show (-1 : R[X]) ^ (j+i : ℕ) = C ((-1 : R)^(j+i : ℕ)) by simp]
    exact (natDegree_C_mul_le _ _).trans h.det

theorem Degrees.q {K : Matrix (Fin s) (Fin s) R[X]} {h : R[X]}
    (hk : Degrees K d) (hh : h.natDegree ≤ d) : Degrees (Q K h) d := by
  intro i j
  apply (natDegree_sub_le _ _).trans
  refine max_le ?_ (hk i j)
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split <;> simp [hh]

theorem raw_degrees {D : Matrix (Fin r) (Fin s) R[X]} (hd : Degrees D 1) :
    (D * Dᵀ).det.natDegree ≤ 2*r ∧
    Degrees (raw D (D * Dᵀ).adjugate (D * Dᵀ).det) (2*r) := by
  have h := hd.mul hd.transpose
  have hg : (D * Dᵀ).det.natDegree ≤ 2*r := by simpa [Nat.mul_comm] using h.det
  refine ⟨hg, Degrees.q ?_ hg⟩
  cases r with
  | zero => intro i j; simp [Matrix.mul_apply]
  | succ r =>
    have hp := (hd.transpose.mul h.adj).mul hd
    rw [show 1 + (r.succ-1)*(1+1) + 1 = 2*r.succ by omega] at hp
    exact hp

theorem degree_quotient [IsDomain R] {f g p : R[X]} (hg : g ≠ 0) (e : f = g*p)
    (hf : f.natDegree ≤ d) : p.natDegree ≤ d := by
  by_cases hp : p = 0
  · simp [hp]
  rw [e, natDegree_mul hg hp] at hf
  omega

theorem reduced_degrees {F : Type} [Field F] {D : Matrix (Fin r) (Fin s) F[X]}
    {g h : F[X]} {K : Matrix (Fin s) (Fin s) F[X]}
    (q : Reduction D g K h) (hd : Degrees D 1) :
    Degrees K (2*r) ∧ h.natDegree ≤ 2*r ∧ Degrees (Q K h) (2*r) := by
  obtain ⟨ha, hn⟩ := raw_degrees hd
  have hh := degree_quotient q.nonzero q.denom ha
  have hk : Degrees K (2*r) := fun i j =>
    degree_quotient q.nonzero (congrArg (fun M => M i j) q.numer) (hn i j)
  exact ⟨hk, hh, hk.q hh⟩

end
end SLC.Uniform
