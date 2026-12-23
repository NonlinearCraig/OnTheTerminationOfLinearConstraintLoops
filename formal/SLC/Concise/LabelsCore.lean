import SLC.RowMatrices
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Integer offsets and a common source (Lemma 67)

We observe those rows of J = A + B M that vanish on the integral
recession cone. A different integral direction may witness strictness
of each remaining row. Adding these directions gives the common source
without making a choice of a relative interior point.
-/

namespace SLC.Labels
open Finset

variable {n r : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)

/-- The domain of the functional promise is the integer lattice. -/
def Functional : Prop := ∀ ⦃x y z⦄, P.Step x y → P.Step x z → y = z

def J (i : Fin r) : Vec n →+ ℤ where
  toFun x := P.lhs i (x,M x)
  map_zero' := by rw [map_zero]; exact map_zero (P.lhs i)
  map_add' x y := by
    rw [map_add]
    exact map_add (P.lhs i) (x,M x) (y,M y)

theorem J_apply (i : Fin r) (x : Vec n) :
    J P M i x = P.lhs i (x,M x) := rfl

def Cone (x : Vec n) : Prop := ∀ i, 0 ≤ J P M i x

def Tight (i : Fin r) : Prop := ∀ x, Cone P M x → J P M i x = 0

open scoped Classical in
noncomputable def observe (i : Fin r) : Vec n →+ ℤ :=
  if Tight P M i then J P M i else 0

theorem observe_ray (i : Fin r) {x : Vec n} (h : Cone P M x) : observe P M i x = 0 := by
  rw [observe]
  split
  · exact ‹Tight P M i› _ h
  · rfl

def power : ℕ → Vec n →+ Vec n
  | 0 => AddMonoidHom.id _
  | j+1 => (power j).comp M

@[simp] theorem power_zero (x : Vec n) : power M 0 x = x := rfl

theorem power_succ (j : ℕ) (x : Vec n) : power M (j+1) x = power M j (M x) := rfl

theorem power_add (a b : ℕ) (x : Vec n) : power M (a+b) x = power M a (power M b x) := by
  induction b generalizing x with
  | zero => rfl
  | succ j ih => exact ih (M x)

abbrev Label (n r : ℕ) := Fin n → Fin r → ℤ

noncomputable def label : Vec n →+ Label n r where
  toFun x j i := observe P M i (power M j.val x)
  map_zero' := by funext j i; simp
  map_add' x y := by funext j i; simp

theorem label_apply (x : Vec n) (j : Fin n) (i : Fin r) :
    label P M x j i = observe P M i (power M j.val x) := rfl

theorem observed {x : Vec n} (hx : label P M x = 0) (i : Fin r) : observe P M i x = 0 := by
  cases n with
  | zero => rw [Subsingleton.elim x 0,map_zero]
  | succ n => exact congrFun (congrFun hx 0) i

theorem translate {x y u : Vec n} (h : P.Step x y) (hu : Cone P M u) :
    P.Step (x+u) (y+M u) := by
  intro i
  change P.rhs i ≤ P.lhs i ((x,y) + (u,M u))
  rw [map_add]
  exact le_add_of_le_of_nonneg (h i) (hu i)

/-- A displacement invisible to the tight rows is a difference of two
integral recession directions, even for a cone with empty interior. -/
theorem common_direction (d : Vec n) (hd : ∀ i, observe P M i d = 0) :
    ∃ u, Cone P M u ∧ Cone P M (u+d) := by
  classical
  have localDir (i : Fin r) : ∃ v, Cone P M v ∧ 0 ≤ J P M i (v+d) := by
    by_cases t : Tight P M i
    · have h := hd i
      rw [observe,if_pos t] at h
      exact ⟨0,fun j => by simp,by simp [h]⟩
    · unfold Tight at t
      push Not at t
      obtain ⟨a,ha,ne⟩ := t
      let k := (J P M i d).natAbs
      refine ⟨k • a,fun j => ?_,?_⟩
      · rw [map_nsmul,nsmul_eq_mul]
        exact mul_nonneg (Nat.cast_nonneg _) (ha j)
      rw [map_add,map_nsmul,nsmul_eq_mul]
      have pos : 1 ≤ J P M i a := by have := ha i; omega
      have big := le_mul_of_one_le_right (Nat.cast_nonneg (α := ℤ) k) pos
      unfold k at *
      omega
  choose v hv good using localDir
  refine ⟨∑ i, v i,fun j => ?_,fun j => ?_⟩
  · rw [map_sum]
    exact sum_nonneg fun i _ => hv i j
  · rw [map_add,map_sum]
    have one := good j
    rw [map_add] at one
    exact one.trans (add_le_add_left (single_le_sum (fun i _ => hv i j) (mem_univ j)) _)

/-- Equality of source labels forces equality of integral deviations. -/
theorem common_source (funct : Functional P) {x y a b : Vec n}
    (e : P.Step x y) (f : P.Step a b) (eq : label P M x = label P M a) :
    y - M x = b - M a := by
  obtain ⟨u,h,k⟩ := common_direction P M (x-a)
    (observed P M (by rw [map_sub,eq,sub_self]))
  have g := translate P M f k
  rw [show a + (u + (x-a)) = x+u by abel] at g
  have same := funct (translate P M e h) g
  rw [map_add,map_sub] at same
  calc
    _ = (y + M u) - M u - M x := by abel
    _ = _ := by rw [same]; abel

end SLC.Labels
