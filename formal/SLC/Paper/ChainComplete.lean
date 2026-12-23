import SLC.Paper.ChainCover
import SLC.Paper.DualBridge

/-! The three equivalent field criteria of Theorem 19. -/

namespace SLC.Chain

section Criteria

variable (K : Type) {X : Type} [Field K] [LinearOrder K] [AddCommGroup X] [Module K X]

def HasCover (R : X → X → Prop) : Prop :=
  ∃ k a b, OneStep (K := K) R k a b

def HasRanking (R : X → X → Prop) : Prop :=
  ∃ d, 1 ≤ d ∧ ∃ a b, Rank (K := K) R d a b

def HasDTI (R : X → X → Prop) : Prop :=
  ∃ k a b, AllPaths (K := K) R k a b

end Criteria

variable {K X I : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X] [Fintype I]
  {A B : I → X →ₗ[K] K} {c : I → K} {a : ℕ → X →ₗ[K] K} {b : ℕ → K}
  {R : X → X → Prop} {k : ℕ}

/-- A cover by k functions gives a tuple of depth at most 3^k.
The formula also works for the empty cover of the empty relation. -/
theorem OneStep.rank (h : OneStep (Edge A B c) k a b) :
    ∃ f g, Rank (K := K) (Edge A B c) (3^k) f g :=
  (Dual.rank_iff_no_chain A B c (Nat.pow_pos (by decide))).mpr h.no_chain

theorem HasCover.ranking (h : HasCover K (Edge A B c)) : HasRanking K (Edge A B c) := by
  obtain ⟨k,_,_,cover⟩ := h
  exact ⟨3^k,Nat.pow_pos (by decide),cover.rank⟩

theorem HasRanking.dti (h : HasRanking K R) : HasDTI K R := by
  obtain ⟨d,_,f,g,rank⟩ := h
  exact ⟨d,f,g,rank.allPaths⟩

omit [IsStrictOrderedRing K] in
theorem HasDTI.cover (h : HasDTI K R) : HasCover K R := by
  obtain ⟨k,f,g,paths⟩ := h
  exact ⟨k,f,g,paths.oneStep⟩

/-- Theorem 19, the equivalences for affine functions and points over
the same field. The state space can be an arbitrary vector space. -/
theorem theorem19 (A B : I → X →ₗ[K] K) (c : I → K) :
    (HasCover K (Edge A B c) ↔ HasRanking K (Edge A B c)) ∧
    (HasRanking K (Edge A B c) ↔ HasDTI K (Edge A B c)) :=
  ⟨⟨HasCover.ranking,fun h => h.dti.cover⟩,⟨HasRanking.dti,fun h => h.cover.ranking⟩⟩

end SLC.Chain
