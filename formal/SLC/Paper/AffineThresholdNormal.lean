import SLC.Paper.AffineThresholdSign

/-!
# Bounded guard and substochastic update

The state consists of a doubled data vector followed by the three scalars
a, d and t. All guard constraints are linear rows. The constant term of
the update only increments t.
-/

namespace SLC.AffineThreshold.Loop
open Sign

variable {K X I J : Type} [Field K] [AddCommGroup X] [Module K X]
variable (P : Loop K X I) (e : Chart K X J)

abbrev Bits (J : Type) := Bool × Option J
abbrev State (K J : Type) := ((Doubled K (Option J) × K) × K) × K
abbrev Index (I J : Type) := I ⊕ (Bits J × Bool) ⊕ Fin 10

def total : (X × K) →ₗ[K] (X × K) where
  toFun z := (P.homogeneous z,z.2)
  map_add' x y := by rw [map_add]; rfl
  map_smul' a x := by rw [map_smul]; rfl

def matrix : (Option J → K) →ₗ[K] (Option J → K) :=
  e.extend.toLinearMap.comp (P.total.comp e.extend.symm.toLinearMap)

def unpack : Doubled K (Option J) →ₗ[K] (X × K) :=
  e.extend.symm.toLinearMap.comp Sign.read

def data : State K J →ₗ[K] Doubled K (Option J) := fstL.comp (fstL.comp fstL)

def aVar : State K J →ₗ[K] K := (sndL (X := Doubled K (Option J))).comp (fstL.comp fstL)
def dVar : State K J →ₗ[K] K := sndL.comp fstL
def tVar : State K J →ₗ[K] K := sndL

def height : State K J →ₗ[K] K := sndL.comp ((unpack e).comp data)

def normalG : Index I J → State K J →ₗ[K] K
  | .inl i => (P.homogenizedGuard i).comp ((unpack e).comp data)
  | .inr (.inl (j,false)) => ((columns K _).read j).comp data
  | .inr (.inl (j,true)) => -(((columns K _).read j).comp data)
  | .inr (.inr q) =>
    ![tVar,-tVar,aVar,-aVar,dVar,-dVar,dVar+tVar,
      tVar+aVar-height e,tVar+height e-aVar,aVar-dVar-tVar] q

def normalB (k : ℕ) : Index I J → K
  | .inl _ => 0
  | .inr (.inl (_,false)) => 0
  | .inr (.inl (_,true)) => -1
  | .inr (.inr q) => ![0,-(k : K),0,-1,0,-1,1,0,0,-(k : K)] q

variable [Fintype J] [DecidableEq J] [LinearOrder K] [IsStrictOrderedRing K]

def normal (k : ℕ) (B L : K) : Loop K (State K J) (Index I J) where
  G := P.normalG e
  b := normalB k
  F :=
    { toFun := fun z => (((act (P.matrix e) B z.1.1.1,z.1.1.2),L⁻¹ * z.1.2),z.2)
      map_add' := by
        intro x y
        change (((act (P.matrix e) B (x.1.1.1 + y.1.1.1),x.1.1.2 + y.1.1.2),
          L⁻¹ * (x.1.2 + y.1.2)), x.2 + y.2) = _
        rw [map_add,mul_add]
        rfl
      map_smul' := by
        intro a x
        change (((act (P.matrix e) B (a • x.1.1.1),a*x.1.1.2),
          L⁻¹ * (a * x.1.2)), a*x.2) = _
        rw [map_smul,mul_left_comm L⁻¹]
        rfl }
  u := (((0,0),0),1)

structure Domain (k : ℕ) (z : State K J) : Prop where
  box : ∀ j, 0 ≤ z.1.1.1 j ∧ z.1.1.1 j ≤ 1
  timeLo : 0 ≤ z.2
  timeHi : z.2 ≤ (k : K)
  aLo : 0 ≤ z.1.1.2
  aHi : z.1.1.2 ≤ 1
  dLo : 0 ≤ z.1.2
  dHi : z.1.2 ≤ 1
  dStart : 1 ≤ z.1.2 + z.2
  hHi : 0 ≤ z.2 + z.1.1.2 - (unpack e z.1.1.1).2
  hLo : 0 ≤ z.2 + (unpack e z.1.1.1).2 - z.1.1.2
  aEnd : -(k : K) ≤ z.1.1.2 - z.1.2 - z.2
  guard : ∀ i, (unpack e z.1.1.1).2 * P.b i ≤ P.G i (unpack e z.1.1.1).1

theorem normal_guard (k : ℕ) (B L : K) (z : State K J) :
    (∀ i, (P.normal e k B L).b i ≤ (P.normal e k B L).G i z) ↔ P.Domain e k z := by
  constructor
  · intro g
    refine ⟨fun j => ⟨g (.inr (.inl (j,false))),neg_le_neg_iff.mp
      (g (.inr (.inl (j,true))))⟩,g (.inr (.inr 0)),neg_le_neg_iff.mp (g (.inr (.inr 1))),
      g (.inr (.inr 2)),neg_le_neg_iff.mp (g (.inr (.inr 3))),
      g (.inr (.inr 4)),neg_le_neg_iff.mp (g (.inr (.inr 5))),
      g (.inr (.inr 6)),g (.inr (.inr 7)),g (.inr (.inr 8)),g (.inr (.inr 9)),?_⟩
    intro i
    rw [mul_comm]
    exact sub_nonneg.mp (g (.inl i))
  · rintro g (i|⟨j,_|_⟩|q)
    · exact sub_nonneg.mpr ((mul_comm _ _).le.trans (g.guard i))
    · exact (g.box j).1
    · exact neg_le_neg (g.box j).2
    · fin_cases q
      · exact g.timeLo
      · exact neg_le_neg g.timeHi
      · exact g.aLo
      · exact neg_le_neg g.aHi
      · exact g.dLo
      · exact neg_le_neg g.dHi
      · exact g.dStart
      · exact g.hHi
      · exact g.hLo
      · exact g.aEnd

theorem normal_edge (k : ℕ) (B L : K) (z w : State K J) :
    (P.normal e k B L).Edge z w ↔
    P.Domain e k z ∧ w = (((act (P.matrix e) B z.1.1.1,z.1.1.2),L⁻¹*z.1.2),z.2+1) := by
  rw [edge_iff,P.normal_guard]
  change (_ ∧ w = (((act (P.matrix e) B z.1.1.1 + 0, z.1.1.2 + 0), L⁻¹*z.1.2 + 0),z.2+1)) ↔ _
  simp only [add_zero]

theorem act_unpack (B : K) (z : Doubled K (Option J)) :
    unpack e (act (P.matrix e) B z) = B⁻¹ • P.total (unpack e z) := by
  change e.extend.symm (Sign.read (act (P.matrix e) B z)) = _
  rw [act_read,map_smul]
  change B⁻¹ • e.extend.symm (e.extend (P.total (unpack e z))) = _
  rw [LinearEquiv.symm_apply_apply]

theorem normal_gap (k : ℕ) (B L : K) : (P.normal e k B L).TimeGap k := by
  constructor
  · refine ⟨fun j => (((0,0),0),(j : K)+1),?_⟩
    intro j hj
    rw [P.normal_edge]
    have h : (j : K)+1 ≤ k := by exact_mod_cast hj
    have hn : 0 ≤ (j : K) := Nat.cast_nonneg _
    constructor
    · constructor
      all_goals simp <;> linarith
    · simp
  · rintro ⟨z,run⟩
    have step (j) (hj : j < k+1+1) := (P.normal_edge e k B L _ _).mp (run j hj)
    have lo := (step 0 (by omega)).1.timeLo
    have hi := (step (k+1) (by omega)).1.timeHi
    have ticks (j) (hj : j ≤ k+1) : (z j).2 = (z 0).2 + j := by
      induction j with
      | zero => simp
      | succ i ih =>
        rw [(step i (by omega)).2]
        dsimp
        rw [ih (by omega),Nat.cast_succ,add_assoc]
    rw [ticks _ le_rfl,Nat.cast_succ] at hi
    linarith

end SLC.AffineThreshold.Loop
