import SLC.Paper.PencilBasisEquations

/-!
# Bounded constant rows, via coordinate normalization

Choose independent coordinates on W. Prescribe a unit vector in these
coordinates and zero in all positive powers of the product. A small
scaled solution suffices, and independent scaling preserves the basis.
-/

namespace SLC.PencilBasis

open Polynomial Matrix Module

noncomputable section

def rowBound (s n H : ℕ) := H + s*(2*H*multBound n H)

variable {s n H : ℕ} (A B : Matrix (Fin s) (Fin n) ℤ)

abbrev K := ConstIdx (overQ A) (overQ B)
abbrev Stable := W (overQ A) (overQ B) n

theorem K_card : Fintype.card (K A B) ≤ n := by
  have h := (Stable A B).finrank_le
  rw [finrank_pi,Fintype.card_fin] at h
  change Fintype.card (Fin (finrank ℚ (Stable A B))) ≤ n
  rw [Fintype.card_fin]
  exact h

theorem projections :
    ∃ J : K A B → Fin n, ∀ y : K A B → ℚ,
      ∃ x ∈ Stable A B, ∀ i, x (J i) = y i := by
  let P := Matrix.of (constant (overQ A) (overQ B))
  obtain ⟨J,hJ⟩ := minor_of_independent P (constant_independent _ _)
  have inv := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hJ)
  refine ⟨J,fun y => ?_⟩
  obtain ⟨a,ha⟩ := Matrix.vecMul_surjective_iff_isUnit.mpr inv y
  refine ⟨∑ i, a i • P.row i,Submodule.sum_mem _ (fun i _ =>
    Submodule.smul_mem _ _ (constant_mem _ _ _)),fun i => ?_⟩
  rw [Finset.sum_apply]
  exact congrFun ha i

def output (u : Fin s → ℤ[X]) (j : Fin n) := ∑ i, u i * pencil A B i j
def vector (u : Fin s → ℤ[X]) (j : Fin n) : ℚ := (output A B u j).coeff 0

theorem output_degree {u : Fin s → ℤ[X]} (du : ∀ i, (u i).natDegree ≤ n) (j : Fin n) :
    (output A B u j).natDegree ≤ n+1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (Nat.add_le_add (du i) (degree_linear _ _))

theorem vector_mem {u : Fin s → ℤ[X]} (du : ∀ i, (u i).natDegree ≤ n)
    (de : ∀ j, (output A B u j).natDegree ≤ 0) : vector A B u ∈ Stable A B := by
  refine mem_W_of_attains _ _ _ _ ⟨fun i => liftQ (u i),
    fun i => (liftQ_degree _).le.trans (du i),fun j => ?_⟩
  have e := congrArg liftQ (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (de j)))
  rw [output,map_sum] at e
  simp only [map_mul] at e
  rw [← cast_pencil A B]
  refine e.trans ?_
  change Polynomial.map (Int.castRingHom ℚ) (C ((output A B u j).coeff 0)) = _
  rw [Polynomial.map_C]
  rfl

variable {A B}

theorem bounded_units (h : Bounded A B H) :
    ∃ (J : K A B → Fin n) (d : K A B → ℤ) (u : K A B → Fin s → ℤ[X]),
      (∀ i, d i ≠ 0) ∧ (∀ i j, (u i j).natDegree ≤ n) ∧
      (∀ i j t, ((u i j).coeff t).natAbs ≤ multBound n H) ∧
      (∀ i j, (output A B (u i) j).natDegree ≤ 0) ∧
      ∀ i j, vector A B (u i) (J j) = if i = j then (d i : ℚ) else 0 := by
  obtain ⟨J,hJ⟩ := projections A B
  let I := K A B ⊕ (Fin (n+1) × Fin n)
  let col : I → Fin n := Sum.elim J Prod.snd
  let pos : I → ℕ := Sum.elim (fun _ => 0) (fun p => p.1.val+1)
  let target (i : K A B) : I → ℤ := Sum.elim (fun j => if i = j then 1 else 0) (fun _ => 0)
  have card : Fintype.card I ≤ n + (n+1)*n := by
    simp only [I,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin]
    have le := (Stable A B).finrank_le
    rw [finrank_pi,Fintype.card_fin] at le
    exact Nat.add_le_add_right le _
  have each (i : K A B) :
      ∃ (d : ℤ) (u : Fin s → ℤ[X]), d ≠ 0 ∧
        (∀ j, (u j).natDegree ≤ n) ∧ (∀ j t, ((u j).coeff t).natAbs ≤ multBound n H) ∧
        ∀ l, (output A B u (col l)).coeff (pos l) = d * target i l := by
    obtain ⟨x,hx,cx⟩ := hJ (fun j => if i = j then 1 else 0)
    obtain ⟨f,hf,fit⟩ := W_attains _ _ _ _ hx
    apply prescribed h card col pos (target i) _ f hf
    · rintro (j|⟨t,j⟩)
      · by_cases he : i = j <;> simp [fit,col,pos,target,cx,he]
      · simp [fit,col,pos,target]
    · rintro (j|j)
      · by_cases he : i = j <;> simp [target,he]
      · simp [target]
  choose d u hd du hu fit using each
  refine ⟨J,d,u,hd,du,hu,fun i j => ?_,fun i j => ?_⟩
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro t ht
    by_cases le : t ≤ n+1
    · have e := fit i (.inr (⟨t-1,by omega⟩,j))
      simpa [pos,col,target,Nat.sub_add_cancel ht] using e
    · exact coeff_eq_zero_of_natDegree_lt ((output_degree A B (du i) j).trans_lt (by omega))
  · have e := fit i (.inl j)
    simp only [pos,col,target,Sum.elim_inl] at e
    simp [vector,e]

end
end SLC.PencilBasis
