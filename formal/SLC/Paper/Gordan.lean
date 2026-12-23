import SLC.Paper.Farkas

/-! Separation of a finitely generated cone from the open positive orthant.
No closure theorem is needed. Impose unit lower bounds on the output and
keep the nonnegative input coordinates as additional rows. -/

namespace SLC.Paper

open Finset
variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem gordan {m n : ℕ} (M : Fin m → Fin n → K) :
    (∃ c : Fin n → K, (∀ j, 0 ≤ c j) ∧ ∀ i, 0 < ∑ j, c j * M i j) ∨
    ∃ a : Fin m → K, (∀ i, 0 ≤ a i) ∧ (∃ i, 0 < a i) ∧
      ∀ j, ∑ i, a i * M i j ≤ 0 := by
  classical
  let coord (j : Fin n) : (Fin n → K) →ₗ[K] K :=
    { toFun := fun x => x j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let G : Fin m ⊕ Fin n → (Fin n → K) →ₗ[K] K :=
    Sum.elim (fun i => SLC.Chain.row (M i)) coord
  let b : Fin m ⊕ Fin n → K := Sum.elim (fun _ => 1) (fun _ => 0)
  by_cases feas : ∃ x, ∀ i, b i ≤ G i x
  · obtain ⟨c,h⟩ := feas
    refine .inl ⟨c, fun j => h (.inr j), fun i => ?_⟩
    have e : (1 : K) ≤ ∑ j, M i j * c j := h (.inl i)
    simpa only [mul_comm] using lt_of_lt_of_le zero_lt_one e
  obtain ⟨w,hw,eq,pos⟩ := (farkas G b).mp feas
  refine .inr ⟨fun i => w (.inl i),fun i => hw _,?_,?_⟩
  · simp only [Fintype.sum_sum_type,b,Sum.elim_inl,Sum.elim_inr,mul_zero,mul_one,
      sum_const_zero,add_zero] at pos
    by_contra h
    have hle : ∀ i : Fin m, w (.inl i) ≤ 0 :=
      fun i => le_of_not_gt (fun hi => h ⟨i,hi⟩)
    exact pos.not_ge (sum_nonpos fun i _ => hle i)
  · intro j
    let e : Fin n → K := fun l => if j = l then 1 else 0
    have c (i : Fin m) : G (.inl i) e = M i j := by
      simp [G,SLC.Chain.row_apply,e,mul_ite]
    have b' (l : Fin n) : G (.inr l) e = if j = l then 1 else 0 := rfl
    have h := eq e
    simp only [Fintype.sum_sum_type,c,b',mul_ite,mul_zero,mul_one,Fintype.sum_ite_eq] at h
    exact (le_add_of_nonneg_right (hw (.inr j))).trans_eq h

end SLC.Paper
