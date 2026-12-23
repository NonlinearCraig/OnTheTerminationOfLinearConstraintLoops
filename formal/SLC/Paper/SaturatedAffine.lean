import SLC.Paper.SaturatedRoots

/-!
# Theorem 27. A single fixed list of roots for all support deletions

A restricted trace only tests the interior condition and searches for
separators over the specified finite list, with the same list at every
iteration. The final objective is tested separately.
-/

namespace SLC.Saturated
open Matrix Polynomial Finset
noncomputable section

variable {F : Type} [Field F] {n s k : ℕ} {A B : Fin s → Fin n → F}
  {T : Matrix (Fin n) (Fin n) F} {e : F →+* ℝ} {ranking result : Bool} {c : Fin s → F}

def RootStep {A B : Fin (s+1) → Fin n → F} (P : Projector e A B)
    (Z : Finset ℝ) (i : Fin (s+1)) : Prop :=
  ∃ z ∈ Z, ∃ w, Separator (P.K.map (eval₂RingHom e (z/(1+z)))) w ∧ 0 < w i

theorem Paired.step_iff {A B : Fin (s+1) → Fin n → F} (pairs : Paired A B T)
    (P : Projector e A B) (i : Fin (s+1)) :
    P.CanDelete i ↔ RootStep P (positiveRoots e T) i := by
  constructor
  · rintro ⟨t,ht,w,sep,pos⟩
    have mem : t ∈ testPoints e T := mem_testPoints.mpr ⟨ht,pairs.singular P sep⟩
    have dt := sub_pos.mpr ht.2
    have gt := div_pos ht.1 dt
    have eq : t/(1-t)/(1+t/(1-t)) = t := by
      field_simp [show 1+t/(1-t) ≠ 0 by positivity]
      ring
    exact ⟨_,mem_image.mpr ⟨t,mem,rfl⟩,w,by rwa [eq],pos⟩
  · rintro ⟨z,hz,w,sep,pos⟩
    have lo := (mem_positiveRoots.mp hz).1
    have dp : 0 < 1+z := by linarith
    exact ⟨z/(1+z),⟨div_pos lo dp,(div_lt_one dp).mpr (by linarith)⟩,w,sep,pos⟩

/-- Interior queries and separators in this relation are restricted
to the supplied finite list Z, regardless of the number of deletions. -/
inductive RootRun (e : F →+* ℝ) (n : ℕ) (ranking : Bool) (Z : Finset ℝ) :
    {s : ℕ} → (Fin s → Fin n → F) → (Fin s → Fin n → F) → (Fin s → F) → ℕ → Bool → Prop
  | full {s : ℕ} {A B : Fin s → Fin n → F} {c : Fin s → F}
      (bad : s ≤ genericRank (pencil A B)) : RootRun e n ranking Z A B c 0 false
  | reject {s : ℕ} {A B : Fin s → Fin n → F} {c : Fin s → F}
      (P : Projector e A B) (miss : ¬ Objective P.R (e ∘ c) ranking) :
      RootRun e n ranking Z A B c 0 false
  | accept {s : ℕ} {A B : Fin s → Fin n → F} {c : Fin s → F}
      (hs : 0 < s) (P : Projector e A B)
      (roots : ∀ z ∈ Z, ∃ v ∈ feasibleSet P.R (z/(1+z)), ∀ i, 0 < v i)
      (obj : Objective P.R (e ∘ c) ranking) :
      RootRun e n ranking Z A B c 0 true
  | erase {s k : ℕ} {A B : Fin (s+1) → Fin n → F} {c : Fin (s+1) → F}
      {result : Bool} (P : Projector e A B) (i : Fin (s+1)) (step : RootStep P Z i)
      (next : RootRun e n ranking Z (A ∘ i.succAbove) (B ∘ i.succAbove) (c ∘ i.succAbove) k result) :
      RootRun e n ranking Z A B c (k+1) result

private theorem positive_size {s : ℕ} {R : Matrix (Fin s) (Fin s) ℝ[X]}
    (inter : Interior R) : 0 < s := by
  by_contra! h
  have z : s = 0 := Nat.eq_zero_of_le_zero h
  subst s
  obtain ⟨v,hv,_⟩ := inter (1/2) (by norm_num) (by norm_num)
  simpa using hv.2.2

theorem Paired.rootRun (pairs : Paired A B T) :
    Run e n ranking A B c k result ↔
      RootRun e n ranking (positiveRoots e T) A B c k result := by
  constructor
  · intro run
    induction run with
    | full bad => exact .full bad
    | reject P miss => exact .reject P miss
    | accept P ok =>
      have hs := positive_size ok.1
      letI : Nonempty (Fin _) := ⟨⟨0,hs⟩⟩
      exact .accept hs P ((pairs.positiveRoots_iff P).mp ok.1) ok.2
    | erase P i step _ ih =>
      exact .erase P i ((pairs.step_iff P i).mp step) (ih (pairs.survives P step))
  · intro run
    induction run with
    | full bad => exact .full bad
    | reject P miss => exact .reject P miss
    | accept hs P roots obj =>
      letI : Nonempty (Fin _) := ⟨⟨0,hs⟩⟩
      exact .accept P ⟨(pairs.positiveRoots_iff P).mpr roots,obj⟩
    | erase P i step _ ih =>
      have h := (pairs.step_iff P i).mpr step
      exact .erase P i h (ih (pairs.survives P h))

def shifted (T : Matrix (Fin n) (Fin n) F) (ranking : Bool) := if ranking then T-1 else T

theorem Paired.pencil (pairs : Paired A B T) (ranking : Bool) :
    Paired (if ranking then A+B else A) B (shifted T ranking) := by
  cases ranking
  · exact pairs
  · exact pairs.shift

variable [LinearOrder F] [IsStrictOrderedRing F]

theorem Paired.correct (pairs : Paired A B T) (he : StrictMono e) (down : Descends e)
    (run : RootRun e n ranking (positiveRoots e (shifted T ranking))
      (if ranking then A+B else A) B c k result) :
    k ≤ s ∧ (Test A B c ranking ↔ result = true) := by
  have tr := ((pairs.pencil ranking).rootRun).mpr run
  exact ⟨tr.bound,test_run e he down tr⟩

/-- The update matrix T contributes the only exceptional parameters.
Use T for runtime and T−I for ranking. The same trace works over both
state domains, and every deletion reuses exactly this root list. -/
theorem theorem27_affine {A B : Fin s → Fin n → ℚ} {T : Matrix (Fin n) (Fin n) ℚ}
    (pairs : Paired A B T) (c : Fin s → ℚ) (ranking : Bool) :
    ∃ Z : Finset ℝ, Z.card ≤ n ∧
      (∀ z, z ∈ Z ↔ 0 < z ∧
        (z • (1 : Matrix (Fin n) (Fin n) ℝ) - (shifted T ranking).map (Rat.castHom ℝ)).det = 0) ∧
      ∃ k ≤ s, ∃ result, RootRun (Rat.castHom ℝ) n ranking Z
        (if ranking then A+B else A) B c k result ∧
        (Test A B c ranking ↔ result = true) ∧
        (Test (fun i j => (A i j:ℝ)) (fun i j => (B i j:ℝ)) (fun i => (c i:ℝ)) ranking ↔
          result = true) := by
  obtain ⟨k,le,result,run,rat,real⟩ := theorem27_rat A B c ranking
  exact ⟨positiveRoots _ _,roots_bound _ _,fun _ => mem_positiveRoots,
    k,le,result,(pairs.pencil ranking).rootRun.mp run,rat,real⟩

end
end SLC.Saturated
