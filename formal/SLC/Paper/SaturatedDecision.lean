import SLC.Paper.SaturatedDeletion

/-!
# Correctness and termination of support elimination in Theorem 27

Traces record actual separators, objective failures or fixed-support
success. They impose no choice of a preferred pivot or separator.
The parameters of the separators are real. This file does not assert
an encoding bound or a complexity class.
-/

namespace SLC.Saturated
open Matrix Polynomial
noncomputable section

variable {s n k : ℕ} {F : Type} [Field F] [LinearOrder F]
  {e : F →+* ℝ} {A B : Fin s → Fin n → F} {c : Fin s → F} {ranking result : Bool}

/-- Recovery of a certificate over the coefficient field from the same
problem over the reals. -/
def Descends (e : F →+* ℝ) : Prop :=
  ∀ {n s : ℕ} {A B : Fin s → Fin n → F} {c : Fin s → F} {ranking : Bool},
    Certificate (fun i => e ∘ A i) (fun i => e ∘ B i) (e ∘ c) ranking →
    Certificate A B c ranking

theorem descends_rat : Descends (Rat.castHom ℝ) := by
  rintro _ _ A B c ranking ⟨d,Y,ker,supp,obj⟩
  exact ⟨d,rat_poly (A := A) (B := B) (c := c) ranking ker supp obj⟩

theorem descends_real : Descends (RingHom.id ℝ) := fun h => h

/-- A trace of the support algorithm. The last two arguments record
the number of deleted indices and the answer. The objective alone
can justify a rejection, even before condition (I) is checked. -/
inductive Run (e : F →+* ℝ) (n : ℕ) (ranking : Bool) :
    {s : ℕ} → (Fin s → Fin n → F) → (Fin s → Fin n → F) → (Fin s → F) → ℕ → Bool → Prop
  | full {s : ℕ} {A B : Fin s → Fin n → F} {c : Fin s → F}
      (bad : s ≤ genericRank (pencil A B)) : Run e n ranking A B c 0 false
  | reject {s : ℕ} {A B : Fin s → Fin n → F} {c : Fin s → F}
      (P : Projector e A B) (miss : ¬ Objective P.R (e ∘ c) ranking) :
      Run e n ranking A B c 0 false
  | accept {s : ℕ} {A B : Fin s → Fin n → F} {c : Fin s → F}
      (P : Projector e A B) (ok : Conditions P.R (e ∘ c) ranking) :
      Run e n ranking A B c 0 true
  | erase {s k : ℕ} {A B : Fin (s+1) → Fin n → F} {c : Fin (s+1) → F}
      {result : Bool} (P : Projector e A B) (i : Fin (s+1)) (step : P.CanDelete i)
      (next : Run e n ranking (A ∘ i.succAbove) (B ∘ i.succAbove) (c ∘ i.succAbove) k result) :
      Run e n ranking A B c (k+1) result

namespace Run

omit [LinearOrder F] in
theorem bound (run : Run e n ranking A B c k result) : k ≤ s := by
  induction run with
  | erase _ _ _ _ ih => exact Nat.succ_le_succ ih
  | _ => exact Nat.zero_le _

variable [IsStrictOrderedRing F]

/-- Always produce a trace. If the interior test fails, at least one
separator allows a deletion. A fresh projector is used for every step. -/
theorem exists_run (e : F →+* ℝ) (A B : Fin s → Fin n → F) (c : Fin s → F) (ranking : Bool) :
    ∃ k result, Run e n ranking A B c k result := by
  induction s with
  | zero => exact ⟨0,false,.full (Nat.zero_le _)⟩
  | succ s ih =>
    by_cases lt : genericRank (pencil A B) < s+1
    · obtain ⟨P⟩ := Projector.exists_of_lt e lt
      by_cases inter : Interior P.R
      · by_cases obj : Objective P.R (e ∘ c) ranking
        · exact ⟨0,true,.accept P ⟨inter,obj⟩⟩
        · exact ⟨0,false,.reject P obj⟩
      · obtain ⟨i,step⟩ := P.canDelete_iff.mpr inter
        obtain ⟨k,result,next⟩ := ih (A ∘ i.succAbove) (B ∘ i.succAbove) (c ∘ i.succAbove)
        exact ⟨k+1,result,.erase P i step next⟩
    · exact ⟨0,false,.full (le_of_not_gt lt)⟩

/-- Correctness for every trace, not just for one selected sequence
of deletions. In particular every negative trace rules out all supports. -/
theorem correct (run : Run e n ranking A B c k result) (he : StrictMono e)
    (down : Descends e) : Sparse A B c ranking ↔ result = true := by
  induction run with
  | full bad =>
    exact iff_of_false (fun cert => bad.not_gt (cert.rank_lt e he)) (by decide)
  | reject P miss =>
    exact iff_of_false (fun cert => miss (cert.objective e he P.acts)) (by decide)
  | accept P ok =>
    exact iff_of_true (down (sufficient24 e P.select P.reduced ok)).sparse rfl
  | erase P i step _ ih => exact (P.remove he step).trans ih

theorem unique {k' : ℕ} {result' : Bool}
    (run : Run e n ranking A B c k result) (run' : Run e n ranking A B c k' result')
    (he : StrictMono e) (down : Descends e) : result = result' := by
  have eq := (run.correct he down).symm.trans (run'.correct he down)
  cases result <;> cases result' <;> simp_all

theorem complete (e : F →+* ℝ) (he : StrictMono e) (down : Descends e)
    (A B : Fin s → Fin n → F) (c : Fin s → F) (ranking : Bool) :
    ∃ k ≤ s, ∃ result, Run e n ranking A B c k result ∧ (Sparse A B c ranking ↔ result = true) := by
  obtain ⟨k,result,run⟩ := exists_run e A B c ranking
  exact ⟨k,run.bound,result,run,run.correct he down⟩

end Run
end
end SLC.Saturated
