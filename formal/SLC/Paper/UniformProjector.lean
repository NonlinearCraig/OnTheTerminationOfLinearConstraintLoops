import SLC.Paper.UniformIntegral

/-! Common positive integral normalization for Lemma 25. In particular,
the operation preserves every strict sign test using a single projector
entry or its denominator. -/

namespace SLC.Uniform
open Matrix Polynomial PencilBasis Saturated
noncomputable section

variable {r s d H B : ℕ}

structure Normalization (K : Matrix (Fin s) (Fin s) ℚ[X]) (h : ℚ[X])
    (c : ℚ) (A : Matrix (Fin s) (Fin s) ℤ[X]) (a : ℤ[X]) (d H : ℕ) : Prop where
  pos : 0 < c
  numer : A.map liftQ = C c • K
  denom : liftQ a = C c * h
  complement : (Q A a).map liftQ = C c • Q K h
  numer_degree : Degrees A d
  denom_degree : a.natDegree ≤ d
  complement_degree : Degrees (Q A a) d
  numer_height : Heights A H
  denom_height : Height a H
  complement_height : Heights (Q A a) H

theorem Normalization.mono {K : Matrix (Fin s) (Fin s) ℚ[X]} {h : ℚ[X]}
    {c : ℚ} {A : Matrix (Fin s) (Fin s) ℤ[X]} {a : ℤ[X]}
    (p : Normalization K h c A a d H) (le : H ≤ B) : Normalization K h c A a d B :=
  ⟨p.pos,p.numer,p.denom,p.complement,p.numer_degree,p.denom_degree,p.complement_degree,
    fun i j => (p.numer_height i j).mono le, p.denom_height.mono le,
    fun i j => (p.complement_height i j).mono le⟩

theorem lift_Q (A : Matrix (Fin s) (Fin s) ℤ[X]) (a : ℤ[X]) :
    (Q A a).map liftQ = Q (A.map liftQ) (liftQ a) := by
  ext i j : 1
  simp [Q, Matrix.one_apply, apply_ite liftQ]

theorem lift_gram (D : Matrix (Fin r) (Fin s) ℤ[X]) :
    (D * Dᵀ).map liftQ = gram (D.map liftQ) := by
  rw [Matrix.map_mul]
  rfl

theorem lift_det (D : Matrix (Fin r) (Fin s) ℤ[X]) :
    liftQ (D * Dᵀ).det = (gram (D.map liftQ)).det := by
  rw [← lift_gram]
  exact RingHom.map_det liftQ _

theorem lift_numer (D : Matrix (Fin r) (Fin s) ℤ[X]) :
    (raw D (D * Dᵀ).adjugate (D * Dᵀ).det).map liftQ = numerator (D.map liftQ) := by
  have adj : (D * Dᵀ).adjugate.map liftQ = (gram (D.map liftQ)).adjugate := by
    rw [← lift_gram]
    exact RingHom.map_adjugate liftQ _
  change (Q (Dᵀ * (D * Dᵀ).adjugate * D) (D * Dᵀ).det).map liftQ = _
  rw [lift_Q,Matrix.map_mul,Matrix.map_mul,adj,lift_det]
  rfl

def normalizedHeight (r s H : ℕ) := 2 * factorHeight (2*r) (rawHeight r s H)

theorem uniform_integral {D : Matrix (Fin r) (Fin s) ℤ[X]}
    {g h : ℚ[X]} {K : Matrix (Fin s) (Fin s) ℚ[X]}
    (hd : Degrees D 1) (hh : Heights D H) (q : Reduction (D.map liftQ) g K h) :
    ∃ c A a, Normalization K h c A a (2*r) (normalizedHeight r s H) := by
  obtain ⟨da,dn⟩ := raw_degrees hd
  obtain ⟨ha,hn⟩ := raw_heights hd hh
  obtain ⟨c,pos,all⟩ := uniform_quotients q.nonzero
  obtain ⟨a,ea,da',ha'⟩ := all _ _ _ _ ((lift_det D).trans q.denom) da ha
  have e := (lift_numer D).trans q.numer
  choose M em dm hm using fun i j => all _ (K i j) _ _
    (congrArg (fun W => W i j) e) (dn i j) (hn i j)
  let A := Matrix.of M
  have eq : A.map liftQ = C c • K := Matrix.ext em
  have dA : Degrees A (2*r) := dm
  have hA : Heights A (factorHeight (2*r) (rawHeight r s H)) := hm
  have le : factorHeight (2*r) (rawHeight r s H) ≤ normalizedHeight r s H :=
    Nat.le_mul_of_pos_left _ (by decide)
  refine ⟨c,A,a,pos,eq,ea,?_,dA,da',dA.q da',fun i j => (hA i j).mono le,ha'.mono le,?_⟩
  · rw [lift_Q,eq,ea,Q,Q,smul_sub,smul_smul]
  · rw [normalizedHeight,two_mul]
    exact hA.q ha'

end
end SLC.Uniform
