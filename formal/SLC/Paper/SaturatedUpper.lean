import SLC.Paper.SaturatedDecision

/-!
# Theorem 27. Semantic decision procedures for the two loop questions

A trace of length at most the number of rows decides either the existence
of a finite-depth multiphase ranking function or a uniform bound on all
path lengths. A single trace on rational rows suffices over both fields.
No bound on the encoding size of real parameters is used here.
-/

namespace SLC.Saturated
open Matrix Polynomial Finset
noncomputable section

variable {s n k : ℕ} {F : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]

def relation (A B : Fin s → Fin n → F) (c : Fin s → F) :=
  Chain.Edge (fun i => Chain.row (A i)) (fun i => Chain.row (B i)) c

def FiniteDepth (A B : Fin s → Fin n → F) (c : Fin s → F) : Prop :=
  ∃ d a b, Chain.Rank (K := F) (relation A B c) d a b

def FiniteTime (A B : Fin s → Fin n → F) (c : Fin s → F) : Prop :=
  ∃ d : ℕ, ∀ z t, PathFrom (relation A B c) z t → t ≤ d

omit [IsStrictOrderedRing F] in
private theorem pad_rank {R : (Fin n → F) → (Fin n → F) → Prop}
    {d : ℕ} {a : ℕ → (Fin n → F) →ₗ[F] F} {b : ℕ → F} (h : Chain.Rank R d a b) :
    Chain.Rank R (d+1) a b := by
  intro x y step
  obtain ⟨i,lt,v⟩ := h x y step
  exact ⟨i,Nat.lt_succ_of_lt lt,v⟩

theorem finiteDepth_iff (A B : Fin s → Fin n → F) (c : Fin s → F) :
    FiniteDepth A B c ↔ Sparse (A+B) B c true := by
  constructor
  · rintro ⟨d,a,b,h⟩
    exact ⟨d+1,(Dual.rank_matrix_iff A B c (Nat.succ_pos d)).mp ⟨a,b,pad_rank h⟩⟩
  · rintro ⟨d,Y,ker,obj⟩
    refine ⟨d+1,(Dual.rank_matrix_iff A B c (Nat.succ_pos d)).mpr ⟨Y,⟨?_,ker.2⟩,obj⟩⟩
    exact fun i => (ker.1 i).trans (range_mono (Nat.le_succ _))

theorem finiteTime_iff (A B : Fin s → Fin n → F) (c : Fin s → F) :
    FiniteTime A B c ↔ Sparse A B c false :=
  exists_congr fun d => Dual.runtime_matrix_iff A B c d

theorem finiteDepth_cast (A B : Fin s → Fin n → ℚ) (c : Fin s → ℚ) :
    FiniteDepth A B c ↔
      FiniteDepth (fun i j => (A i j:ℝ)) (fun i j => (B i j:ℝ)) (fun i => (c i:ℝ)) := by
  constructor
  · rintro ⟨d,a,b,h⟩
    exact ⟨d+1,(Transfer.rank_iff A B c (Nat.succ_pos d)).mp ⟨a,b,pad_rank h⟩⟩
  · rintro ⟨d,a,b,h⟩
    exact ⟨d+1,(Transfer.rank_iff A B c (Nat.succ_pos d)).mpr ⟨a,b,pad_rank h⟩⟩

theorem finiteTime_cast (A B : Fin s → Fin n → ℚ) (c : Fin s → ℚ) :
    FiniteTime A B c ↔
      FiniteTime (fun i j => (A i j:ℝ)) (fun i j => (B i j:ℝ)) (fun i => (c i:ℝ)) := by
  apply exists_congr
  intro d
  unfold relation
  rw [Dual.all_lengths_iff, Dual.all_lengths_iff, ← Dual.runtime_iff, ← Dual.runtime_iff]
  exact Transfer.runtime_iff A B c d

def Test (A B : Fin s → Fin n → F) (c : Fin s → F) (ranking : Bool) : Prop :=
  if ranking then FiniteDepth A B c else FiniteTime A B c

theorem test_iff (A B : Fin s → Fin n → F) (c : Fin s → F) (ranking : Bool) :
    Test A B c ranking ↔ Sparse (if ranking then A+B else A) B c ranking := by
  cases ranking
  · exact finiteTime_iff A B c
  · exact finiteDepth_iff A B c

theorem test_cast (A B : Fin s → Fin n → ℚ) (c : Fin s → ℚ) (ranking : Bool) :
    Test A B c ranking ↔
      Test (fun i j => (A i j:ℝ)) (fun i j => (B i j:ℝ)) (fun i => (c i:ℝ)) ranking := by
  cases ranking
  · exact finiteTime_cast A B c
  · exact finiteDepth_cast A B c

/-- Correctness of every trace, including one that gives a negative
answer without verifying interior feasibility. -/
theorem test_run {A B : Fin s → Fin n → F} {c : Fin s → F} {ranking result : Bool}
    (e : F →+* ℝ) (he : StrictMono e) (down : Descends e)
    (run : Run e n ranking (if ranking then A+B else A) B c k result) :
    Test A B c ranking ↔ result = true := (test_iff _ _ _ _).trans (run.correct he down)

/-- For rational data the same sequence of deletions answers the problem
over rational states and over real states. -/
theorem theorem27_rat (A B : Fin s → Fin n → ℚ) (c : Fin s → ℚ) (ranking : Bool) :
    ∃ k ≤ s, ∃ result,
      Run (Rat.castHom ℝ) n ranking (if ranking then A+B else A) B c k result ∧
      (Test A B c ranking ↔ result = true) ∧
      (Test (fun i j => (A i j:ℝ)) (fun i j => (B i j:ℝ)) (fun i => (c i:ℝ)) ranking ↔
        result = true) := by
  obtain ⟨k,le,result,run,iff⟩ := Run.complete (Rat.castHom ℝ)
    (fun _ _ h => Rat.cast_lt.mpr h) descends_rat (if ranking then A+B else A) B c ranking
  have ok := (test_iff A B c ranking).trans iff
  exact ⟨k,le,result,run,ok,(test_cast _ _ _ _).symm.trans ok⟩

/-- The semantic argument also applies directly to real input rows. -/
theorem theorem27_real (A B : Fin s → Fin n → ℝ) (c : Fin s → ℝ) (ranking : Bool) :
    ∃ k ≤ s, ∃ result,
      Run (RingHom.id ℝ) n ranking (if ranking then A+B else A) B c k result ∧
      (Test A B c ranking ↔ result = true) := by
  obtain ⟨k,le,result,run,iff⟩ := Run.complete (RingHom.id ℝ)
    (fun _ _ h => h) descends_real (if ranking then A+B else A) B c ranking
  exact ⟨k,le,result,run,(test_iff A B c ranking).trans iff⟩

end
end SLC.Saturated
