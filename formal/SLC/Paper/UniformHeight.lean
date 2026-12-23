import SLC.Paper.UniformDegree

/-! Integer height bounds for the degree-one Gram construction of Lemma 25.
The degree used in a convolution is always that of its shorter factor. -/

namespace SLC.Uniform
open Matrix Polynomial Saturated Finset
noncomputable section

variable {r s t d H B : ℕ}

def Height (p : ℤ[X]) (H : ℕ) : Prop := ∀ k, |p.coeff k| ≤ (H : ℤ)

def Heights (A : Matrix (Fin r) (Fin s) ℤ[X]) (H : ℕ) : Prop :=
  ∀ i j, Height (A i j) H

theorem Height.mono {p : ℤ[X]} (hp : Height p H) (le : H ≤ B) : Height p B :=
  fun k => (hp k).trans (Int.ofNat_le.mpr le)

theorem Height.sub {p q : ℤ[X]} (hp : Height p H) (hq : Height q B) :
    Height (p - q) (H+B) := by
  intro k
  rw [coeff_sub,Nat.cast_add]
  exact (abs_sub _ _).trans (add_le_add (hp k) (hq k))

theorem sum_height {ι : Type} {u : Finset ι} {p : ι → ℤ[X]}
    (hp : ∀ i ∈ u, Height (p i) H) : Height (∑ i ∈ u, p i) (u.card * H) := by
  intro k
  rw [finset_sum_coeff]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (fun i hi => hp i hi k)

theorem Height.mul {p q : ℤ[X]} (hp : Height p H) (hq : Height q B)
    (dp : p.natDegree ≤ d) : Height (p * q) ((d+1)*H*B) := by
  rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le dp),sum_mul,mul_assoc]
  rw [← card_range (d+1)]
  apply sum_height
  intro i _ k
  rw [mul_assoc,mul_comm (X^i),coeff_C_mul,coeff_mul_X_pow',abs_mul,Nat.cast_mul]
  apply mul_le_mul (hp _) _ (abs_nonneg _) (by positivity)
  split
  · exact hq _
  · simp

private theorem prod_height {ι : Type} [DecidableEq ι] (u : Finset ι) (p : ι → ℤ[X])
    (hp : ∀ i, Height (p i) H) (dp : ∀ i, (p i).natDegree ≤ d) :
    Height (∏ i ∈ u, p i) (((d+1)*H)^u.card) := by
  induction u using Finset.induction_on with
  | empty =>
    intro k
    simp only [prod_empty,coeff_one,card_empty,pow_zero,Nat.cast_one]
    split <;> norm_num
  | @insert i u hi ih =>
    rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
    exact (hp i).mul ih (dp i)

theorem Heights.transpose {A : Matrix (Fin r) (Fin s) ℤ[X]} (ha : Heights A H) :
    Heights Aᵀ H := fun i j => ha j i

theorem Heights.mul {A : Matrix (Fin r) (Fin s) ℤ[X]} {M : Matrix (Fin s) (Fin t) ℤ[X]}
    (ha : Heights A H) (hm : Heights M B) (da : Degrees A d) :
    Heights (A * M) (s*((d+1)*H*B)) := by
  intro i j
  rw [Matrix.mul_apply]
  conv_rhs => rw [← Fintype.card_fin s,← card_univ]
  exact sum_height fun k _ => (ha i k).mul (hm k j) (da i k)

theorem Heights.mul_right {A : Matrix (Fin r) (Fin s) ℤ[X]} {M : Matrix (Fin s) (Fin t) ℤ[X]}
    (ha : Heights A H) (hm : Heights M B) (dm : Degrees M d) :
    Heights (A * M) (s*((d+1)*B*H)) := by
  intro i j
  rw [Matrix.mul_apply]
  conv_rhs => rw [← Fintype.card_fin s,← card_univ]
  apply sum_height
  intro k _
  rw [mul_comm]
  exact (hm k j).mul (ha i k) (dm k j)

def detHeight (r d H : ℕ) := r.factorial * ((d+1)*H)^r

theorem Heights.det {A : Matrix (Fin r) (Fin r) ℤ[X]} (ha : Heights A H) (da : Degrees A d) :
    Height A.det (detHeight r d H) := by
  rw [Matrix.det_apply,detHeight,show r.factorial = (univ : Finset (Equiv.Perm (Fin r))).card
    by simp [Fintype.card_perm]]
  apply sum_height
  intro σ _ k
  have hp := prod_height univ (fun i => A (σ i) i)
    (fun i => ha (σ i) i) (fun i => da (σ i) i) k
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs <;>
    simpa [hs, Units.smul_def] using hp

theorem Heights.adj {A : Matrix (Fin r) (Fin r) ℤ[X]} (ha : Heights A H) (da : Degrees A d) :
    Heights A.adjugate (detHeight (r-1) d H) := by
  cases r with
  | zero => exact fun i => Fin.elim0 i
  | succ r =>
    intro i j k
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    have h : Heights (A.submatrix j.succAbove i.succAbove) H :=
      fun a b => ha (j.succAbove a) (i.succAbove b)
    rw [show (-1 : ℤ[X]) ^ (j+i : ℕ) = C ((-1 : ℤ)^(j+i : ℕ)) by simp,
      coeff_C_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    exact h.det (d := d) (fun a b => da (j.succAbove a) (i.succAbove b)) k

theorem Heights.q {K : Matrix (Fin s) (Fin s) ℤ[X]} {h : ℤ[X]}
    (hk : Heights K H) (hh : Height h B) : Heights (Q K h) (B+H) := by
  intro i j
  apply Height.sub _ (hk i j)
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split
  · simpa using hh
  · intro k; simp

def gramHeight (s H : ℕ) := s*(2*H*H)

def rawHeight (r s H : ℕ) :=
  detHeight r 2 (gramHeight s H) +
    r*(2*H*(r*(2*H*detHeight (r-1) 2 (gramHeight s H))))

theorem raw_heights {D : Matrix (Fin r) (Fin s) ℤ[X]}
    (hd : Degrees D 1) (hh : Heights D H) :
    Height (D * Dᵀ).det (rawHeight r s H) ∧
    Heights (raw D (D * Dᵀ).adjugate (D * Dᵀ).det) (rawHeight r s H) := by
  have dg := hd.mul hd.transpose
  have hg := hh.mul hh.transpose hd
  have ha := hg.det dg
  exact ⟨ha.mono (Nat.le_add_right _ _),
    ((hh.transpose.mul (hg.adj dg) hd.transpose).mul_right hh hd).q ha⟩

end
end SLC.Uniform
