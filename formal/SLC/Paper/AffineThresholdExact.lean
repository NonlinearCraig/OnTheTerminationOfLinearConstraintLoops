import SLC.Paper.AffineThresholdBox
import SLC.Paper.AffineThresholdSmall

/-!
# Explicit normalized targets over the rational field

After numbering state coordinates and guard rows, the bound depends
only on the two coefficient arrays. The normalized loop uses the base
of the bound, and computes its reciprocal power by repeated updates.
-/

namespace SLC.AffineThreshold

open Markov
noncomputable section

variable {K X I J : Type} [Field K] [AddCommGroup X] [Module K X]
variable {m n k : ℕ}

def Chart.number (e : Chart K X J) (q : Fin n ≃ J) : Chart K X (Fin n) where
  toFun x i := e x (q i)
  invFun y := e.symm (fun j => y (q.symm j))
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := by funext j; exact congrFun (map_add e x y) (q j)
  map_smul' a y := by funext j; exact congrFun (map_smul e a y) (q j)

def Chart.coordinates (e : Chart K X J) : Coordinates K X J where
  read j := ((columns K _).read j).comp e.toLinearMap
  eq _ _ h := e.injective (funext h)

namespace Loop

def numbered (P : Loop K X I) (e : Chart K X (Fin n)) (r : Fin m ≃ I) :
    Loop K (Fin n → K) (Fin m) where
  G i := (P.G (r i)).comp e.symm.toLinearMap
  b i := P.b (r i)
  F := e.toLinearMap.comp (P.F.comp e.symm.toLinearMap)
  u := e P.u

theorem numbered_edge [LinearOrder K] (P : Loop K X I) (e : Chart K X (Fin n))
    (r : Fin m ≃ I) (x y : X) : (P.numbered e r).Edge (e x) (e y) ↔ P.Edge x y := by
  rw [edge_iff,edge_iff]
  simp only [numbered,LinearMap.comp_apply,LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply,← map_add,e.injective.eq_iff]
  apply and_congr_left'
  exact (r.surjective.forall (p := fun i => P.b i ≤ P.G i x)).symm

theorem small_fin (P : Loop ℚ (Fin n → ℚ) (Fin m)) (hk : 1 ≤ k) (h : P.Path (k+1)) :
    P.SmallPath (Chart.vector ℚ (Fin n)) k (Level.sizeBase m n (Markov.height P)) := by
  obtain ⟨x,row,small⟩ := Level.small_point P hk h
  refine ⟨iter P x,?_,small⟩
  intro j hj
  rw [edge_iff]
  refine ⟨fun i => ?_,rfl⟩
  have g := row (⟨j,hj⟩,i)
  have hd := (cleared P).hd
  have ha := (cleared P).ha
  rw [trows_eval,mul_nonneg_iff_of_pos_left hd,
    mul_nonneg_iff_of_pos_left (pow_pos ha _),sub_nonneg] at g
  exact g

variable {Y : Type} [AddCommGroup Y] [Module ℚ Y]
  (P : Loop ℚ Y I) (e : Chart ℚ Y J) (q : Fin n ≃ J) (r : Fin m ≃ I)

def boundBase : ℕ := Level.sizeBase m n (Markov.height (P.numbered (e.number q) r))

theorem boundBase_pos : 1 ≤ P.boundBase e q r := Level.sizeBase_pos _ _ _

theorem small_numbered (hk : 1 ≤ k) (h : P.Path (k+1)) :
    P.SmallPath e k (P.boundBase e q r) := by
  let f := e.number q
  obtain ⟨x,run⟩ := h
  have walk : (P.numbered f r).Path (k+1) :=
    ⟨fun j => f (x j),fun j hj => (P.numbered_edge f r _ _).mpr (run j hj)⟩
  obtain ⟨z,w,small⟩ := small_fin _ hk walk
  refine ⟨fun j => f.symm (z j),?_,?_⟩
  · intro j hj
    rw [← P.numbered_edge f r]
    simpa only [LinearEquiv.apply_symm_apply] using w j hj
  · intro j
    obtain ⟨i,rfl⟩ := q.surjective j
    change |f (f.symm (z 0)) i| ≤ _
    rw [LinearEquiv.apply_symm_apply]
    exact small i

variable [Fintype J] [DecidableEq J]

def normalized (k : ℕ) :=
  P.normal e k (Sign.scale (P.matrix e)) (P.boundBase e q r)

theorem normalized_spec (hk : 1 ≤ k) :
    let Q := P.normalized e q r k
    (Q.Time k ↔ P.Time k) ∧ Q.TimeGap k ∧ Q.Bounded k ∧ Q.Substochastic :=
  P.normalize e k (Sign.scale_ok _) (by exact_mod_cast P.boundBase_pos e q r)
    (P.small_numbered e q r hk)

variable [Fintype I]

/-- The time target for a depth input, including boundedness and all row constraints. -/
def toBoundedTime (k : ℕ) :=
  (P.toTime k).normalized e.extend.extend
    (Fintype.equivFin _).symm (Fintype.equivFin _).symm k

theorem toBoundedTime_spec (hk : 1 ≤ k) :
    let Q := P.toBoundedTime e k
    (Q.Time k ↔ P.Depth k) ∧ Q.TimeGap k ∧ Q.Bounded k ∧ Q.Substochastic := by
  obtain ⟨eq,gap,box,rows⟩ := (P.toTime k).normalized_spec e.extend.extend
    (Fintype.equivFin _).symm (Fintype.equivFin _).symm hk
  exact ⟨eq.trans (P.toTime_iff e.coordinates hk),gap,box,rows⟩

/-- Both many-one transformations use only the input data and the threshold.
This theorem concerns correctness and the structural promises. -/
theorem theorem50_rational (hk : 1 ≤ k) :
    let Q := P.toBoundedTime e k
    (Q.Time k ↔ P.Depth k) ∧ Q.TimeGap k ∧ Q.Bounded k ∧ Q.Substochastic ∧
    ((P.toDepth k).Depth k ↔ P.Time k) ∧ (P.toDepth k).DepthGap k := by
  obtain ⟨eq,gap,box,rows⟩ := P.toBoundedTime_spec e hk
  exact ⟨eq,gap,box,rows,P.toDepth_iff e.coordinates hk,P.toDepth_gap e.coordinates k⟩

end Loop
end
end SLC.AffineThreshold
