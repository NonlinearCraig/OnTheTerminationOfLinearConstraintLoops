import SLC.Paper.RootThresholdMatrix

/-!
# Real diagonalization and the lifted triangular form

Each two-cell block uses the invertible change (p,q) ↦ (p+rq,p-rq)
with r the positive square root. In depth coordinates the only remaining
off-diagonal term comes from the time increment.
-/

namespace SLC.RootThreshold.Input
open AffineThreshold
noncomputable section

variable {m : ℕ} (P : Input m)

def changePair (i : Fin m) : (ℝ × ℝ) ≃ₗ[ℝ] (ℝ × ℝ) where
  toFun z := (z.1 + P.root i * z.2,z.1 - P.root i * z.2)
  invFun w := ((w.1+w.2)/2,(w.1-w.2)/(2*P.root i))
  left_inv z := by
    have rp := zero_lt_one.trans_le (P.root_one i)
    apply Prod.ext
    · dsimp only; ring
    · dsimp only; field_simp; ring
  right_inv w := by
    have rp := zero_lt_one.trans_le (P.root_one i)
    apply Prod.ext
    all_goals dsimp only; field_simp; ring
  map_add' z w := by
    apply Prod.ext
    all_goals simp only [Prod.fst_add,Prod.snd_add]; ring
  map_smul' c z := by
    apply Prod.ext
    all_goals simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,smul_eq_mul]; ring

def positiveEigen (i : Fin m) := ((P.b : ℝ) + P.root i) / (P.b + P.a i : ℝ)
def negativeBranch (i : Fin m) := ((P.b : ℝ) - P.root i) / (P.b + P.a i : ℝ)

theorem pair_diag (i : Fin m) (z : ℝ × ℝ) :
    P.changePair i (pell (P.a i : ℝ) P.b z) =
      (P.positiveEigen i * (P.changePair i z).1,P.negativeBranch i * (P.changePair i z).2) := by
  apply Prod.ext
  all_goals
    simp only [changePair,pell,LinearEquiv.coe_mk,LinearMap.coe_mk,AddHom.coe_mk,positiveEigen,negativeBranch]
    rw [← P.root_sq i]
    ring

theorem pair_bounds (i : Fin m) : 0 < P.negativeBranch i ∧ P.negativeBranch i < P.positiveEigen i ∧ P.positiveEigen i ≤ 1 := by
  have rp := zero_lt_one.trans_le (P.root_one i)
  have rb := P.root_lt i
  have den : (0 : ℝ) < P.b + P.a i := add_pos_of_pos_of_nonneg (rp.trans rb) (Nat.cast_nonneg _)
  unfold negativeBranch positiveEigen
  rw [div_lt_div_iff_of_pos_right den,div_le_one den]
  have ra := le_mul_of_one_le_right rp.le (P.root_one i)
  rw [P.root_sq] at ra
  exact ⟨div_pos (sub_pos.mpr rb) den,by linarith,by linarith⟩

def changeState : State ℝ m ≃ₗ[ℝ] State ℝ m where
  toFun x := (x.1,fun i => P.changePair i (x.2.1 i),
    fun i => P.changePair i (x.2.2.1 i),x.2.2.2)
  invFun x := (x.1,fun i => (P.changePair i).symm (x.2.1 i),
    fun i => (P.changePair i).symm (x.2.2.1 i),x.2.2.2)
  left_inv x := by simp
  right_inv x := by simp
  map_add' x y := by
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,map_add]
    rfl
  map_smul' c x := by
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,map_smul,RingHom.id_apply]
    rfl

def diagonal : State ℝ m ≃ₗ[ℝ] (Coord m → ℝ) := P.changeState.trans (raw ℝ m)

def eigen : Coord m → ℝ
  | .inl false => 2⁻¹
  | .inl true => 1
  | .inr (i,j) => ![1,P.positiveEigen i,P.negativeBranch i,P.positiveEigen i,P.negativeBranch i] j

theorem eigen_bounds (j : Coord m) : 0 < P.eigen j ∧ P.eigen j ≤ 1 := by
  rcases j with (_|_)|⟨i,l⟩
  · norm_num [eigen]
  · exact ⟨zero_lt_one,le_rfl⟩
  · obtain ⟨a,b,c⟩ := P.pair_bounds i
    fin_cases l
    · exact ⟨zero_lt_one,le_rfl⟩
    · exact ⟨a.trans b,c⟩
    · exact ⟨a,b.le.trans c⟩
    · exact ⟨a.trans b,c⟩
    · exact ⟨a,b.le.trans c⟩

theorem diagonalize (s : Bool) (x : State ℝ m) (j : Coord m) :
    P.diagonal ((P.runtime ℝ s).F x) j = P.eigen j * P.diagonal x j := by
  rcases j with (_|_)|⟨i,l⟩
  · rfl
  · exact (one_mul _).symm
  · have y := P.pair_diag i (x.2.1 i)
    have w := P.pair_diag i (x.2.2.1 i)
    fin_cases l
    · exact (one_mul _).symm
    · exact congrArg Prod.fst y
    · exact congrArg Prod.snd y
    · exact congrArg Prod.fst w
    · exact congrArg Prod.snd w

theorem offset_diag (s : Bool) (j : Coord m) :
    P.diagonal (P.runtime ℝ s).u j = if j = .inl true then 1 else 0 := by
  rcases j with (_|_)|⟨i,l⟩
  · rfl
  · rfl
  · have eq : P.changePair i 0 = 0 := map_zero _
    fin_cases l
    · rfl
    · exact congrArg Prod.fst eq
    · exact congrArg Prod.snd eq
    · exact congrArg Prod.fst eq
    · exact congrArg Prod.snd eq

/-- In the diagonal coordinates of the runtime part and one last
homogeneous coordinate, the lifted matrix is upper triangular. -/
theorem triangular (s : Bool) (x : State ℝ m) (h : ℝ) :
    let y := (P.depth ℝ s).F (x,h)
    y.2 = 2*h ∧ (∀ j, P.diagonal y.1 j =
      (1+P.eigen j)*P.diagonal x j + h*(if j = .inl true then 1 else 0)) ∧
    ∀ j, 0 < 1+P.eigen j ∧ 1+P.eigen j ≤ 2 := by
  refine ⟨(two_mul _).symm,?_,?_⟩
  · intro j
    change P.diagonal (x + ((P.runtime ℝ s).F x + h • (P.runtime ℝ s).u)) j = _
    rw [map_add,map_add,map_smul,Pi.add_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      P.diagonalize,P.offset_diag]
    ring
  · intro j
    obtain ⟨lo,hi⟩ := P.eigen_bounds j
    constructor <;> linarith

end
end SLC.RootThreshold.Input
