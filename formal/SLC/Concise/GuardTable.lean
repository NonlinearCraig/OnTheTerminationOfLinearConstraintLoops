import SLC.Concise.GuardOrbit
import SLC.Branching.Phases

/-! # Computing all integral residual constraints by evaluation at zero and unit vectors -/

namespace SLC.Concise.GuardOrbit
open Labels Differences Branching.Phases Finset

variable {n r m s q : ℕ} (P : Rows n r) (M : Vec n →+ Vec n) (d : ℕ → Vec n)

def table (s m : ℕ) (i : Fin r) (t : Fin q) (z : Vec n) : ℕ → ℕ → ℤ
  | 0,j => slack P M d s z i (t.val+q*(m+1+j))
  | k+1,j => table s m i t z k (j+1) - table s m i t z k j

theorem entries (s m : ℕ) (i : Fin r) (t : Fin q) (z : Vec n) (k j : ℕ) :
    (table P M d s m i t z k j : ℚ) = delta^[k] (phase m t (F P M d s z i)) j := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => rw [table,Int.cast_sub,ih,ih,Function.iterate_succ_apply',delta]

theorem affine (s m : ℕ) (i : Fin r) (t : Fin q) (k j : ℕ) :
    ∃ L : Vec n →+ ℤ, ∀ z, table P M d s m i t z k j - table P M d s m i t 0 k j = L z := by
  induction k generalizing j with
  | zero =>
    let u := t.val+q*(m+1+j)
    refine ⟨(J P M i).comp (T M ^ u).toAddMonoidHom,fun z => ?_⟩
    rw [table,table,slack,slack,sub_sub_sub_cancel_right,← map_sub,run_sub,sub_zero]
    rfl
  | succ k ih =>
    obtain ⟨A,ha⟩ := ih (j+1)
    obtain ⟨B,hb⟩ := ih j
    refine ⟨A-B,fun z => ?_⟩
    rw [table,table,AddMonoidHom.sub_apply,← ha,← hb]
    abel

abbrev RowsOf (r q m : ℕ) := Index (Fin r) Empty q m

def eval (s : ℕ) (z : Vec n) : RowsOf r q m → ℤ
  | .inl u => nomatch u
  | .inr (i,t,k) => table P M d s m i t z k.val 0

def A (s : ℕ) (k : RowsOf r q m) (l : Fin n) :=
  eval P M d s (Rows.unitVec l) k - eval P M d s 0 k

def c (s : ℕ) (k : RowsOf r q m) := -eval P M d s 0 k

private theorem expand (L : Vec n →+ ℤ) (z : Vec n) :
    (∑ j, L (Rows.unitVec j) * z j) = L z := by
  have e : (∑ j, z j • Rows.unitVec j) = z := by
    funext i
    simp [Finset.sum_apply,Rows.unitVec,mul_ite]
  conv => rhs; rw [← e,map_sum]
  apply sum_congr rfl
  intro j _
  rw [map_zsmul,zsmul_eq_mul,Int.cast_id,mul_comm]

theorem cleared (s q m : ℕ) :
    Cleared (q := q) (d := m) (J := Empty) (A P M d s) (c P M d s) (F P M d s) := by
  intro i t k
  obtain ⟨L,h⟩ := affine P M d s m i t k.val 0
  refine ⟨1,by decide,fun z => ?_⟩
  rw [one_mul,← entries]
  apply congrArg (Int.cast (R := ℚ))
  simp only [value,A,c,eval,h,expand]
  rw [← h]
  abel

def digits {I : Type} [Fintype I] (a : I → ℤ) :=
  Finset.univ.sup fun j => (a j).natAbs.log2 + 1

theorem digit_bound {I : Type} [Fintype I] (a : I → ℤ) (i : I) :
    (a i).natAbs ≤ 2^digits a := by
  by_cases z : (a i).natAbs = 0
  · exact z.le.trans (Nat.zero_le _)
  have le : (a i).natAbs.log2 + 1 ≤ digits a :=
    le_sup (f := fun j => (a j).natAbs.log2 + 1) (mem_univ i)
  exact ((Nat.log2_lt z).mp le).le

def coefficients (s q m : ℕ) : RowsOf r q m × Fin n → ℤ :=
  fun k => A P M d s k.1 k.2

def width (s q m : ℕ) :=
  max (digits (coefficients P M d s q m)) (digits (c (q := q) (m := m) P M d s))

def test (s q m : ℕ) :=
  search (q := q) (d := m) (J := Empty) (A P M d s) (c P M d s) (F P M d s)
    (width P M d s q m)

theorem correct (hs : 0 < s) (hp : 0 < p) (h : Poly M p m) :
    test P M d s (p*s) m = true ↔ Passes P M s d := by
  have k := multiple M h s
  have pos := Nat.mul_pos hp hs
  have deg := degree P M d (dvd_mul_left s p) pos k
  have ha (i : RowsOf r (p*s) m) j :
      (A P M d s i j).natAbs ≤ 2^width P M d s (p*s) m :=
    (digit_bound (coefficients P M d s (p*s) m) (i,j)).trans
      (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hc (i : RowsOf r (p*s) m) :
      (c P M d s i).natAbs ≤ 2^width P M d s (p*s) m :=
    (digit_bound (c P M d s) i).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [test,shared _ _ _ pos ha hc (cleared P M d s (p*s) m) deg,passes P M d]
  exact exists_congr fun _ => and_iff_right (fun j => nomatch j)

end SLC.Concise.GuardOrbit
