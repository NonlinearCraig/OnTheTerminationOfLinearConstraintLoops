import SLC.Concise.DifferencesOrbit
import SLC.Concise.LabelsInput

/-! # Periodic guards on the integral polynomial part (Proposition 68)

Every quantity in the orbit calculation uses the input integer rows.
A period multiple absorbs all finite-order eigenvalues. This section
treats an entire endomorphism annihilated by X^m (X^p - 1)^m.
-/

namespace SLC.Concise.GuardOrbit
open Labels Differences

variable {n r m s q p : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)

def T : Module.End ℤ (Vec n) where
  toFun := M
  map_add' := map_add M
  map_smul' a x := map_zsmul M a x

def Poly (p m : ℕ) : Prop := (T M ^ p - 1)^m * T M ^ m = 0

private theorem factor {R : Type} [Ring R] (a : R) (s : ℕ) :
    ∃ g, Commute g a ∧ a^s-1 = g*(a-1) := by
  induction s with
  | zero => exact ⟨0,Commute.zero_left _,by simp⟩
  | succ s ih =>
    obtain ⟨g,h,e⟩ := ih
    refine ⟨a^s+g,((Commute.refl a).pow_left _).add_left h,?_⟩
    rw [add_mul,← e,mul_sub,mul_one,pow_succ]
    abel

theorem multiple (kill : Poly M p m) (s : ℕ) : Poly M (p*s) m := by
  obtain ⟨g,h,e⟩ := factor (T M ^ p) s
  unfold Poly at *
  rw [pow_mul,e,(h.sub_right (Commute.one_right g)).mul_pow,mul_assoc,kill,mul_zero]

variable (d : ℕ → Vec n)

def run (s : ℕ) (z : Vec n) : ℕ → Vec n
  | 0 => z
  | t+1 => M (run s z t) + d (t%s)

theorem run_eq {x : ℕ → Vec n} (h : ∀ t, x (t+1) = M (x t) + d (t%s)) :
    x = run M d s (x 0) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => rw [h,run,ih]

theorem run_sub (x y : Vec n) (s t : ℕ) :
    run M d s x t - run M d s y t = (T M ^ t) (x-y) := by
  induction t with
  | zero => rw [pow_zero]; rfl
  | succ t ih =>
    rw [run,run,add_sub_add_right_eq_sub,← map_sub,ih,pow_succ',Module.End.mul_apply]
    rfl

theorem translated (dvd : s ∣ q) (z : Vec n) (t : ℕ) :
    run M d s z (t+q) - run M d s z t = (T M ^ t) (run M d s z q - z) := by
  induction t with
  | zero => rw [zero_add,pow_zero]; rfl
  | succ t ih =>
    rw [Nat.succ_add,run,run,Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd,
      add_zero,Nat.mod_mod,add_sub_add_right_eq_sub,← map_sub,ih,pow_succ',Module.End.mul_apply]
    rfl

def slack (s : ℕ) (z : Vec n) (i : Fin r) (t : ℕ) : ℤ :=
  J P M i (run M d s z t) - (P.rhs i - P.lhs i (0,d (t%s)))

def F (s : ℕ) (z : Vec n) (i : Fin r) : Seq := fun t => slack P M d s z i t

theorem passes (s : ℕ) : Passes P M s d ↔
    ∃ z N, ∀ t ≥ N, ∀ i, 0 ≤ F P M d s z i t := by
  simp only [F,Int.cast_nonneg_iff,slack,sub_nonneg]
  constructor
  · rintro ⟨x,h,c⟩
    exact ⟨x 0,by rw [← run_eq M d h]; exact c⟩
  · rintro ⟨z,h⟩
    exact ⟨run M d s z,fun _ => rfl,h⟩

theorem formula (dvd : s ∣ q) (z : Vec n) (i : Fin r) (t : Fin q) (m k j : ℕ) :
    delta^[k+1] (phase m t (F P M d s z i)) j =
    (J P M i (((T M^q-1)^k)
       ((T M^(t.val+q*(m+1+j))) (run M d s z q - z))) : ℚ) := by
  induction k generalizing j with
  | zero =>
    rw [pow_zero,Module.End.one_apply,Function.iterate_one]
    have modq (a : ℕ) : (a+q)%s = a%s := by
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd dvd,add_zero,Nat.mod_mod]
    simp only [delta,phase,F,slack,← Nat.add_assoc (m+1) j 1,Nat.mul_add q (m+1+j) 1,
      Nat.mul_one,← Nat.add_assoc,modq]
    rw [← Int.cast_sub,sub_sub_sub_cancel_right,← map_sub,translated M d dvd]
  | succ k ih =>
    rw [Function.iterate_succ_apply',delta,ih,ih,← Int.cast_sub,← map_sub,← map_sub,
      pow_succ (T M^q-1),Module.End.mul_apply,LinearMap.sub_apply,Module.End.one_apply]
    rw [show t.val+q*(m+1+(j+1)) = q+(t.val+q*(m+1+j)) by
      rw [← Nat.add_assoc (m+1),Nat.mul_succ]; omega,pow_add,Module.End.mul_apply]

theorem degree (dvd : s ∣ q) (hq : 0 < q) (kill : Poly M q m) (z : Vec n)
    (i : Fin r) (t : Fin q) : Degree m (phase m t (F P M d s z i)) := by
  funext j
  have ge : m ≤ t.val+q*(m+1+j) := le_trans (by omega : m ≤ m+1+j)
    ((Nat.le_mul_of_pos_left _ hq).trans (Nat.le_add_left _ _))
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le ge
  rw [formula P M d dvd,hl,pow_add,Module.End.mul_apply,← Module.End.mul_apply,kill,
    LinearMap.zero_apply,map_zero,Int.cast_zero]
  rfl

end SLC.Concise.GuardOrbit
