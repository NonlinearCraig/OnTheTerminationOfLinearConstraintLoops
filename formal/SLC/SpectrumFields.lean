import SLC.Paper.SeparationChain
import SLC.SpectrumFieldsFinite
import SLC.SpectrumFieldsSlack
import SLC.SpectrumFieldsEnds

/-!
# Theorem 37 over ordered fields

An absent bound denotes infinity. The necessary condition holds on
any finite system of linear rows. Every allowed pair has a deterministic
realization. The finite witnesses use the same two rational parameters
over both fields, and the unbounded examples have integer data.
-/

namespace SLC.SpectrumFields

def possible : Option ℕ → Option ℕ → Prop
  | some d, some t => 1 ≤ d ∧ d ≤ t
  | some d, none => 1 ≤ d
  | none, some _ => False
  | none, none => True

variable (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Exact {X : Type} [AddCommGroup X] [Module K X] (R : X → X → Prop)
    (d t : Option ℕ) : Prop :=
  (∀ k, (∃ a b, Chain.Rank (K := K) R k a b) ↔ ∃ m, d = some m ∧ m ≤ k) ∧
  ∀ n, (∃ x, PathFrom R x n) ↔ ∀ m, t = some m → n ≤ m

def Realized (d t : Option ℕ) : Prop :=
  ∃ (X I : Type) (_ : AddCommGroup X) (_ : Module K X) (_ : Module.Finite K X)
      (_ : Fintype I) (A B : I → X →ₗ[K] K) (c : I → K),
    (∃ x y, Chain.Edge A B c x y) ∧
    (∀ x y z, Chain.Edge A B c x y → Chain.Edge A B c x z → y = z) ∧
    Exact K (Chain.Edge A B c) d t

variable {K} {d t : Option ℕ}

/-- This implication does not require a deterministic update. -/
theorem necessary {X I : Type} [AddCommGroup X] [Module K X] [Fintype I]
    {A B : I → X →ₗ[K] K} {c : I → K}
    (edge : ∃ x y, Chain.Edge A B c x y)
    (exactPair : Exact K (Chain.Edge A B c) d t) : possible d t := by
  obtain ⟨x,y,e⟩ := edge
  have pos (m : ℕ) (h : d = some m) : 1 ≤ m := by
    obtain ⟨_,_,rank⟩ := (exactPair.1 m).mpr ⟨m,h,le_rfl⟩
    obtain ⟨_,hi,_⟩ := rank x y e
    omega
  cases t with
  | none =>
    cases d with
    | none => trivial
    | some m => exact pos m rfl
  | some n =>
    have p : 1 ≤ n := (exactPair.2 1).mp
      ⟨x,fun j => if j = 0 then x else y,rfl,by
        intro j hj
        have eq : j = 0 := by omega
        simpa [eq] using e⟩ n rfl
    have h : ∀ z, ¬ PathFrom (Chain.Edge A B c) z (n+1) := by
      intro z path
      exact (Nat.not_succ_le_self n) ((exactPair.2 _).mp ⟨z,path⟩ n rfl)
    obtain ⟨m,hmd,le⟩ := (exactPair.1 n).mp (Chain.rank_of_runtime p h)
    rw [hmd]
    exact ⟨pos m hmd,le⟩

variable (K)

theorem finite_realized {m n : ℕ} (h : m ≤ n) :
    Realized K (some (m+1)) (some (n+1)) := by
  obtain ⟨a,b,ha,hb,g,s,_⟩ := parameters h
  have ha' : (1 : K) ≤ a := by exact_mod_cast ha
  have hb' : (0 : K) ≤ b := by exact_mod_cast hb
  have eq := Sharp.exact_of_bounds (d := m) (t := n) ha' hb'
    (by exact_mod_cast g.ge)
    (by exact_mod_cast (show (a-1)*b < m+1 by linarith))
    (by exact_mod_cast (show (n : ℚ) ≤ a*b by linarith))
    (by exact_mod_cast (show a*b < n+1 by linarith))
  refine ⟨K × K,Sharp.Facet,_,_,inferInstance,inferInstance,Sharp.A (a : K) (b : K),Sharp.B,Sharp.rhs 1,?_⟩
  rw [Sharp.edge_eq]
  refine ⟨nonempty _ _ hb',fun _ _ _ => deterministic _ _,?_,?_⟩
  · simpa only [Sharp.HasRank,Option.some.injEq,exists_eq_left'] using eq.1
  · simpa using eq.2

theorem slack_realized (M : ℕ) : Realized K (some (M+2)) none := by
  refine ⟨Slack.Point K,Fin 10,_,_,inferInstance,inferInstance,Slack.rows (Slack.A M),Slack.rows Slack.B,
    fun i => (Slack.rhs i : K),?_,fun _ _ _ => Slack.deterministic M,?_,?_⟩
  · exact ⟨![0,1,0],_,(Slack.step_iff _ _ _).mpr ⟨by simp [Slack.guard],rfl⟩⟩
  · intro k
    simpa [Slack.Step] using Slack.depth (K := K) M k
  · intro n
    exact ⟨by simp,fun _ => Slack.runtime M n⟩

theorem dec_realized : Realized K (some 1) none := by
  refine ⟨K,Fin 3,_,_,inferInstance,inferInstance,decA,decB,decC,⟨1,_,(dec_iff _ _).mpr ⟨le_rfl,rfl⟩⟩,?_,?_,?_⟩
  · exact fun _ _ _ h g => ((dec_iff _ _).mp h).2.trans ((dec_iff _ _).mp g).2.symm
  · intro k
    simpa [dec] using dec_depth (K := K) k
  · intro n
    exact ⟨by simp,fun _ => dec_runtime n⟩

theorem stay_realized : Realized K none none := by
  refine ⟨K,Bool,_,_,inferInstance,inferInstance,idA,idB,fun _ => 0,⟨0,0,(stay_iff _ _).mpr rfl⟩,?_,?_,?_⟩
  · exact fun _ _ _ h g => ((stay_iff _ _).mp h).trans ((stay_iff _ _).mp g).symm
  · intro k
    simpa [stay] using stay_depth (K := K) k
  · intro n
    exact ⟨by simp,fun _ => stay_runtime n⟩

theorem theorem37 (d t : Option ℕ) : Realized K d t ↔ possible d t := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,edge,_,e⟩
    exact necessary edge e
  · cases d with
    | none =>
      cases t with
      | none => exact fun _ => stay_realized K
      | some n => exact fun h => False.elim h
    | some m =>
      cases t with
      | none =>
        change 1 ≤ m → _
        match m with
        | 0 => omega
        | 1 => exact fun _ => dec_realized K
        | m+2 => exact fun _ => slack_realized K m
      | some n =>
        change 1 ≤ m ∧ m ≤ n → _
        rintro ⟨h₁,h₂⟩
        obtain _|m := m
        · omega
        obtain _|n := n
        · omega
        exact finite_realized K (Nat.le_of_succ_le_succ h₂)

end SLC.SpectrumFields
