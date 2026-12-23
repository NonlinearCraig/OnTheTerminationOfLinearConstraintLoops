import SLC.Paper.SubsetSigns
import SLC.Paper.SeparationChain

/-!
# The common Subset Sum instances in Theorem 39

The two extremes C₁ and C₅ suffice. Negative instances have a uniform
bound on finite paths. Positive instances already run on the integer grid.
-/

namespace SLC.SubsetRows

open Fields Separations

/-- The finite arrays as the project's ordinary additive rows. -/
def asRows (I : Instance) : Rows (dimension I.n) (count I.n) where
  rhs := c I.n
  lhs := fun i => AddMonoidHom.mk' (fun z =>
    (∑ j, indexed (A I) i j * z.1 j) + ∑ j, indexed (B I) i j * z.2 j)
    (by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      omega)

def loop (I : Instance) : Loop := ⟨_,_,asRows I⟩

theorem asRows_A (I : Instance) (i j) : (asRows I).A i j = indexed (A I) i j := by
  change (∑ k, indexed (A I) i k * Rows.unitVec j k) +
    (∑ k, indexed (B I) i k * 0) = _
  simp [Rows.unitVec, mul_ite]

theorem asRows_B (I : Instance) (i j) : (asRows I).B i j = indexed (B I) i j := by
  change (∑ k, indexed (A I) i k * 0) +
    (∑ k, indexed (B I) i k * Rows.unitVec j k) = _
  simp [Rows.unitVec, mul_ite]

theorem asRows_step (I : Instance) : (asRows I).Step = Relation (K := ℤ) I := by
  funext x y
  apply propext
  simp only [Relation,Int.cast_id]
  rfl

theorem asRows_over (K : Type) [Field K] [LinearOrder K] (I : Instance) :
    Over K (asRows I) = Relation (K := K) I := by
  funext x y
  simp only [Over,asRows_A,asRows_B,Relation]
  rfl

theorem no_C1 (I : Instance) (no : ¬ Solvable I) : loop I ∈ C1 := by
  refine ⟨lengthBound I,fun x => ?_⟩
  change ¬ PathFrom (Over ℚ (asRows I)) x _
  rw [asRows_over]
  rintro ⟨u,_,p⟩
  apply Nat.not_succ_le_self _
  exact Fields.no_bound no (fun t => unpack (names (u t))) _ fun t ht =>
    (step_iff _ _ _).mp ((relation_iff _ _ _).mp (p t ht))

theorem yes_not_C5 (I : Instance) (yes : Solvable I) : loop I ∉ C5 := by
  intro h
  apply h 1 Nat.one_pos
  have run := (numbered_iff (K := ℤ) I).mpr ((integer_iff I).mpr yes)
  rw [← asRows_step] at run
  obtain ⟨_,x,_,p⟩ := run
  refine ⟨_,x,rfl,fun t i => ?_⟩
  change (1 : ℕ) * (asRows I).rhs i ≤ (asRows I).lhs i (x t,x (t+1))
  simpa only [Nat.cast_one,one_mul] using p t i

theorem between_iff (I : Instance) {C : Set Loop} (lo : C1 ⊆ C) (hi : C ⊆ C5) :
    loop I ∈ C ↔ ¬Solvable I :=
  ⟨fun h yes => yes_not_C5 I yes (hi h), fun no => lo (no_C1 I no)⟩

theorem classes (I : Instance) :
    (loop I ∈ C1 ↔ ¬Solvable I) ∧ (loop I ∈ C2 ↔ ¬Solvable I) ∧
    (loop I ∈ C3 ↔ ¬Solvable I) ∧ (loop I ∈ C4 ↔ ¬Solvable I) ∧
    (loop I ∈ C5 ↔ ¬Solvable I) :=
  ⟨between_iff I (fun _ h => h) (fun _ h => incl45 (incl34 (incl23 (incl12 h)))),
    between_iff I incl12 (fun _ h => incl45 (incl34 (incl23 h))),
    between_iff I (fun _ h => incl23 (incl12 h)) (fun _ h => incl45 (incl34 h)),
    between_iff I (fun _ h => incl34 (incl23 (incl12 h))) incl45,
    between_iff I (fun _ h => incl45 (incl34 (incl23 (incl12 h)))) (fun _ h => h)⟩

structure FiniteInstance where
  n : ℕ
  a : Fin n → ℕ
  target : ℕ

namespace FiniteInstance

def data (I : FiniteInstance) := finite I.a I.target
def toLoop (I : FiniteInstance) := loop I.data
def Yes (I : FiniteInstance) : Prop :=
  ∃ b : Fin I.n → ℕ, (∀ i, b i = 0 ∨ b i = 1) ∧ ∑ i, I.a i * b i = I.target

theorem yes_iff (I : FiniteInstance) : Solvable I.data ↔ I.Yes := finite_iff I.a I.target

theorem five (I : FiniteInstance) :
    (I.toLoop ∈ C1 ↔ ¬I.Yes) ∧ (I.toLoop ∈ C2 ↔ ¬I.Yes) ∧
    (I.toLoop ∈ C3 ↔ ¬I.Yes) ∧ (I.toLoop ∈ C4 ↔ ¬I.Yes) ∧
    (I.toLoop ∈ C5 ↔ ¬I.Yes) := by
  rw [← I.yes_iff]
  exact classes I.data

/-- The Boolean part of the pair reduction, for any two classes
distinguished by a witness S. Only the two combination laws on the
specific inputs used in the construction are needed. -/
theorem difference (I J : FiniteInstance) {C D : Set Loop} {S P R : Loop}
    (sep : S ∈ D \ C)
    (ic : I.toLoop ∈ C ↔ ¬I.Yes) (jc : J.toLoop ∈ C ↔ ¬J.Yes)
    (jd : J.toLoop ∈ D ↔ ¬J.Yes)
    (pc : P ∈ C ↔ I.toLoop ∈ C ∨ S ∈ C)
    (pd : P ∈ D ↔ I.toLoop ∈ D ∨ S ∈ D)
    (rc : R ∈ C ↔ P ∈ C ∧ J.toLoop ∈ C)
    (rd : R ∈ D ↔ P ∈ D ∧ J.toLoop ∈ D) :
    R ∈ D \ C ↔ I.Yes ∧ ¬J.Yes := by
  have inD := pd.mpr (.inr sep.1)
  constructor
  · rintro ⟨hd,hc⟩
    have no := jd.mp (rd.mp hd).2
    refine ⟨?_,no⟩
    by_contra neg
    exact hc (rc.mpr ⟨pc.mpr (.inl (ic.mpr neg)),jc.mpr no⟩)
  · rintro ⟨yes,no⟩
    refine ⟨rd.mpr ⟨inD,jd.mpr no⟩,fun h => ?_⟩
    exact (pc.mp (rc.mp h).1).elim (fun h => ic.mp h yes) sep.2

end FiniteInstance

end SLC.SubsetRows
