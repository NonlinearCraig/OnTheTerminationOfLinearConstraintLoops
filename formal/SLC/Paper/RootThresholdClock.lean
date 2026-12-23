import SLC.Paper.RootThresholdCompare

/-!
# The deterministic signed-root clock

The state (z,y,w,d,t) stores constant candidate ratios, two columns
per radicand, a halving register and the time. Both sign tests use the
same update and differ only in the last global guard row.
-/

namespace SLC.RootThreshold
open AffineThreshold
noncomputable section

abbrev Vec (K : Type) (m : ℕ) := Fin m → K × K
abbrev State (K : Type) (m : ℕ) := (Fin m → K) × Vec K m × Vec K m × K × K
abbrev Local := (Fin 5 × Bool) ⊕ (Fin 4 × Bool) ⊕ Bool
abbrev Row (m : ℕ) := Fin 6 ⊕ (Fin m × Local)
abbrev Coord (m : ℕ) := Bool ⊕ (Fin m × Fin 5)

variable {m : ℕ} {K : Type} [Field K]

def time : State K m →ₗ[K] K where
  toFun x := x.2.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def half : State K m →ₗ[K] K where
  toFun x := x.2.2.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cell (i : Fin m) : Fin 5 → State K m →ₗ[K] K :=
  ![{ toFun := fun x => x.1 i, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    { toFun := fun x => (x.2.1 i).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    { toFun := fun x => (x.2.1 i).2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    { toFun := fun x => (x.2.2.1 i).1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl },
    { toFun := fun x => (x.2.2.1 i).2, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }]

def coord (K : Type) [Field K] (m : ℕ) : Coordinates K (State K m) (Coord m) where
  read
    | .inl false => half
    | .inl true => time
    | .inr (i,j) => cell i j
  eq _ _ h := Prod.ext (funext fun i => h (.inr (i,0)))
    (Prod.ext (funext fun i => Prod.ext (h (.inr (i,1))) (h (.inr (i,2))))
      (Prod.ext (funext fun i => Prod.ext (h (.inr (i,3))) (h (.inr (i,4))))
        (Prod.ext (h (.inl false)) (h (.inl true)))))

def pin (i : Fin m) : Fin 4 → State K m →ₗ[K] K :=
  ![cell i 1,cell i 2,cell i 3,cell i 4 - cell i 0]

def init : Fin 4 → K := ![0,1,0,0]

namespace Input
variable (P : Input m) (K : Type) [Field K]

def goal (i : Fin m) : State K m →ₗ[K] K :=
  if P.sign i then cell i 4 - cell i 1 else cell i 3 - (P.a i : K) • cell i 2

def score : State K m →ₗ[K] K where
  toFun x := ∑ i, value (P.sign i) (x.1 i)
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    change value _ (x.1 i + y.1 i) = _
    unfold value
    split <;> simp [add_comm]
  map_smul' a x := by
    change _ = a * (∑ i, value (P.sign i) (x.1 i))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change value _ (a * x.1 i) = _
    unfold value
    split <;> simp

def rows (strict : Bool) : Row m → State K m →ₗ[K] K
  | .inl j => ![time,-time,half,-half,time + half,
      if strict then P.score K - half - time else -P.score K] j
  | .inr (i,.inl (j,false)) => cell i j
  | .inr (i,.inl (j,true)) => -cell i j
  | .inr (i,.inr (.inl (j,false))) => (P.b : K) • time + pin i j
  | .inr (i,.inr (.inl (j,true))) => (P.b : K) • time - pin i j
  | .inr (i,.inr (.inr false)) => P.goal K i - ((P.b : K)^2) • time
  | .inr (i,.inr (.inr true)) => -P.goal K i - ((P.b : K)^2) • time

def rhs (strict : Bool) : Row m → K
  | .inl j => ![0,-(P.k : K),0,-1,1,if strict then -(P.k : K) else 0] j
  | .inr (_,.inl (_,false)) => 0
  | .inr (_,.inl (_,true)) => -(P.b : K)
  | .inr (_,.inr (.inl (j,false))) => init j
  | .inr (_,.inr (.inl (j,true))) => -init j
  | .inr (_,.inr (.inr _)) => -((P.b : K)^2 * P.k)

def advance (v : Vec K m) : Vec K m :=
  fun i => pell (P.a i : K) P.b (v i)

def linear : State K m →ₗ[K] State K m where
  toFun x := (x.1,P.advance K x.2.1,P.advance K x.2.2.1,2⁻¹*x.2.2.2.1,x.2.2.2.2)
  map_add' x y := by
    have add (v w : Vec K m) : P.advance K (v+w) = P.advance K v + P.advance K w :=
      funext fun i => map_add _ (v i) (w i)
    simp only [Prod.fst_add,Prod.snd_add,add,mul_add]
    rfl
  map_smul' a x := by
    have smul (v : Vec K m) : P.advance K (a • v) = a • P.advance K v :=
      funext fun i => map_smul _ a (v i)
    simp only [Prod.smul_fst,Prod.smul_snd,smul,smul_eq_mul,mul_left_comm (2 : K)⁻¹]
    rfl

def runtime (strict : Bool) : Loop K (State K m) (Row m) where
  G := P.rows K strict
  b := P.rhs K strict
  F := P.linear K
  u := (0,0,0,0,1)

def depth (strict : Bool) := (P.runtime K strict).lift

def step (x : State K m) : State K m :=
  (x.1,P.advance K x.2.1,P.advance K x.2.2.1,2⁻¹*x.2.2.2.1,x.2.2.2.2+1)

variable [LinearOrder K]

structure Domain (strict : Bool) (x : State K m) : Prop where
  tLo : 0 ≤ time x
  tHi : time x ≤ (P.k : K)
  dLo : 0 ≤ half x
  dHi : half x ≤ 1
  start : 1 ≤ time x + half x
  test : if strict then half x - ((P.k : K)-time x) ≤ P.score K x else P.score K x ≤ 0
  data : ∀ i j, 0 ≤ cell i j x ∧ cell i j x ≤ P.b
  pinning : ∀ i j, |pin i j x - init j| ≤ P.b * time x
  final : ∀ i, |P.goal K i x| ≤ (P.b : K)^2 * (P.k-time x)

variable [IsStrictOrderedRing K]

theorem guards (strict : Bool) (x : State K m) :
    (∀ i, P.rhs K strict i ≤ P.rows K strict i x) ↔ P.Domain K strict x := by
  constructor
  · intro g
    refine ⟨g (.inl 0),neg_le_neg_iff.mp (g (.inl 1)),g (.inl 2),
      neg_le_neg_iff.mp (g (.inl 3)),g (.inl 4),?_,fun i j =>
        ⟨g (.inr (i,.inl (j,false))),neg_le_neg_iff.mp (g (.inr (i,.inl (j,true))))⟩,?_,?_⟩
    · have h := g (.inl 5)
      cases strict
      · change 0 ≤ -(P.score K x) at h
        exact neg_nonneg.mp h
      · change -(P.k : K) ≤ P.score K x - half x - time x at h
        change half x - ((P.k : K)-time x) ≤ P.score K x
        linarith
    · intro i j
      have l := g (.inr (i,.inr (.inl (j,false))))
      have u := g (.inr (i,.inr (.inl (j,true))))
      change init j ≤ P.b * time x + pin i j x at l
      change -init j ≤ P.b * time x - pin i j x at u
      rw [abs_le]
      constructor <;> linarith
    · intro i
      have l := g (.inr (i,.inr (.inr false)))
      have u := g (.inr (i,.inr (.inr true)))
      change -((P.b : K)^2 * P.k) ≤ P.goal K i x - (P.b : K)^2 * time x at l
      change -((P.b : K)^2 * P.k) ≤ -P.goal K i x - (P.b : K)^2 * time x at u
      rw [abs_le]
      constructor <;> linarith
  · rintro g (j|⟨i,⟨j,_|_⟩|⟨j,_|_⟩|_|_⟩)
    · fin_cases j
      · exact g.tLo
      · exact neg_le_neg g.tHi
      · exact g.dLo
      · exact neg_le_neg g.dHi
      · exact g.start
      · have h := g.test
        cases strict
        · exact neg_nonneg.mpr h
        · change half x - ((P.k : K)-time x) ≤ P.score K x at h
          change -(P.k : K) ≤ P.score K x - half x - time x
          linarith
    · exact (g.data i j).1
    · exact neg_le_neg (g.data i j).2
    · change init j ≤ P.b * time x + pin i j x
      linarith [(abs_le.mp (g.pinning i j)).1]
    · change -init j ≤ P.b * time x - pin i j x
      linarith [(abs_le.mp (g.pinning i j)).2]
    · change -((P.b : K)^2 * P.k) ≤ P.goal K i x - (P.b : K)^2 * time x
      linarith [(abs_le.mp (g.final i)).1]
    · change -((P.b : K)^2 * P.k) ≤ -P.goal K i x - (P.b : K)^2 * time x
      linarith [(abs_le.mp (g.final i)).2]

theorem edge (strict : Bool) (x y : State K m) :
    (P.runtime K strict).Edge x y ↔ P.Domain K strict x ∧ y = P.step K x := by
  rw [Loop.edge_iff,← P.guards]
  change (_ ∧ y = (x.1+0,P.advance K x.2.1+0,P.advance K x.2.2.1+0,
    (2:K)⁻¹*x.2.2.2.1+0,x.2.2.2.2+1)) ↔ _
  simp only [add_zero,runtime,step]

end Input
end
end SLC.RootThreshold
