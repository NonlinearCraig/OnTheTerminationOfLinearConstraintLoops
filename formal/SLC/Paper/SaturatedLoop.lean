import SLC.Paper.SaturatedAffine
import SLC.Paper.MarkovTestRealDepth

/-!
# Specialization of the finite root test to the deterministic loop type

Every guard gives one row and every update gives two rows. The support
algorithm takes at most m+2n deletions and reuses one list of at most n
positive roots, even when the right side of the update is nonzero.
-/

namespace SLC.Saturated.Explicit
open AffineThreshold Matrix
noncomputable section

variable {n m : ℕ} {F : Type} [Field F] (P : Loop F (Fin n → F) (Fin m))

def index (m n : ℕ) : (Fin m ⊕ (Fin n × Bool)) ≃ Fin (m+2*n) :=
  Fintype.equivFinOfCardEq (by simp [Nat.mul_comm])

def A (r : Fin (m+2*n)) (i : Fin n) :=
  P.left (columns F (Fin n)) ((index m n).symm r) (Pi.single i 1)

def B (r : Fin (m+2*n)) (i : Fin n) :=
  P.right (columns F (Fin n)) ((index m n).symm r) (Pi.single i 1)

def rhs (r : Fin (m+2*n)) :=
  P.rhs (columns F (Fin n)) ((index m n).symm r)

def T : Matrix (Fin n) (Fin n) F := Matrix.of fun i j => P.F (Pi.single j 1) i

theorem paired : Paired (A P) (B P) (T P) := by
  intro j
  refine ⟨index m n (.inr (j,false)),index m n (.inr (j,true)),?_,?_,?_,?_⟩
  · intro i
    simp [A,Loop.left,T,columns]
  · intro i
    simp [B,Loop.right,columns,Pi.single_apply,eq_comm]
  · funext i
    simp [A,Loop.left]
  · funext i
    simp [B,Loop.right]

variable [LinearOrder F] [IsStrictOrderedRing F]

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem recover (f : (Fin n → F) →ₗ[F] F) (x : Fin n → F) :
    Chain.row (fun i => f (Pi.single i 1)) x = f x := by
  have eq : ∑ j, x j • (Pi.single j 1 : Fin n → F) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  have h := congrArg f eq
  simp only [map_sum, map_smul, smul_eq_mul] at h
  simpa [Chain.row_apply,mul_comm] using h

theorem graph : relation (A P) (B P) (rhs P) = P.Edge := by
  rw [← P.graph (columns F (Fin n))]
  funext x y
  apply propext
  have left (i) : Chain.row (A P i) x =
      P.left (columns F (Fin n)) ((index m n).symm i) x := recover _ _
  have right (i) : Chain.row (B P i) y =
      P.right (columns F (Fin n)) ((index m n).symm i) y := recover _ _
  simp only [relation, Chain.Edge, rhs, left, right]
  constructor
  · intro h i
    simpa only [Equiv.symm_apply_apply] using h (index m n i)
  · exact fun h i => h ((index m n).symm i)

def Query (ranking : Bool) : Prop :=
  if ranking then ∃ d, P.Depth d else ∃ d, P.Time d

omit [IsStrictOrderedRing F] in
private theorem depth_pos_iff : (∃ d, P.Depth d) ↔ ∃ d, P.Depth (d+1) := by
  constructor
  · rintro ⟨d,a,b,rank⟩
    refine ⟨d,a,b,fun x y step => ?_⟩
    obtain ⟨i,lt,ok⟩ := rank x y step
    exact ⟨i,Nat.lt_succ_of_lt lt,ok⟩
  · rintro ⟨d,h⟩
    exact ⟨d+1,h⟩

theorem query_iff (ranking : Bool) :
    Query P ranking ↔ Test (A P) (B P) (rhs P) ranking := by
  cases ranking
  · change (∃ d, P.Time d) ↔ FiniteTime _ _ _
    apply exists_congr
    intro d
    rw [P.time_iff, ← graph P]
    unfold relation
    rw [Dual.runtime_iff,Dual.all_lengths_iff]
  · change (∃ d, P.Depth d) ↔ FiniteDepth _ _ _
    unfold FiniteDepth
    rw [graph P]
    rfl

theorem query_cast (P : Loop ℚ (Fin n → ℚ) (Fin m)) (ranking : Bool) :
    Query (Markov.castLoop ℝ P) ranking ↔ Query P ranking := by
  cases ranking
  · exact exists_congr fun k => Markov.time_castLoop ℝ P k
  · change (∃ d, (Markov.castLoop ℝ P).Depth d) ↔ ∃ d, P.Depth d
    rw [depth_pos_iff,depth_pos_iff]
    exact exists_congr fun k => Markov.depth_realLoop P (Nat.succ_pos k)

/-- A concrete deterministic affine loop needs no external assumptions
about the row representation, its rank or the survival of update rows. -/
theorem theorem27_loop (P : Loop ℚ (Fin n → ℚ) (Fin m)) (ranking : Bool) :
    ∃ Z : Finset ℝ, Z.card ≤ n ∧
      (∀ z, z ∈ Z ↔ 0 < z ∧
        (z • (1 : Matrix (Fin n) (Fin n) ℝ) -
          (shifted (T P) ranking).map (Rat.castHom ℝ)).det = 0) ∧
      ∃ k ≤ m+2*n, ∃ result, RootRun (Rat.castHom ℝ) n ranking Z
        (if ranking then A P + B P else A P) (B P) (rhs P) k result ∧
        (Query P ranking ↔ result = true) ∧
        (Query (Markov.castLoop ℝ P) ranking ↔ result = true) := by
  obtain ⟨Z,le,roots,k,b,result,run,rat,_⟩ := theorem27_affine (paired P) (rhs P) ranking
  have ok := (query_iff P ranking).trans rat
  exact ⟨Z,le,roots,k,b,result,run,ok,(query_cast P ranking).trans ok⟩

end
end SLC.Saturated.Explicit
