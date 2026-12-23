import SLC.Paper.BoundedGraphGates
import SLC.Rows
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma

/-!
# Fixed-size integer rows for the bounded tape simulation

The column and row sets depend only on the machine alphabet and finite
control. The space bound and initial tape affect the coefficients.
-/

namespace SLC.BoundedGraph.Tape

variable {Q b s : ℕ}

inductive Row (Q b : ℕ)
  | box (endpt upper : Bool) (i : Col Q b)
  | count (endpt neg : Bool)
  | transition (neg : Bool) (k : Key Q b) (i : Option Field)
  deriving Fintype

def sign (neg : Bool) (z : ℤ) := if neg then -z else z
def side (endpt : Bool) (x y : Vector Q b) := if endpt then y else x

variable (M : Machine Q b) (init : Config Q b s)

def slack (x y : Vector Q b) : Row Q b → ℤ
  | .box e false i => side e x y i
  | .box e true i => top s i - side e x y i
  | .count e neg => sign neg (total (side e x y) - 1)
  | .transition neg k f => relax Q b s * (1 - x (.sel k)) +
      sign neg (observe y f - target M init k x f)

theorem slack_iff (x y : Vector Q b) :
    (∀ j, 0 ≤ slack M init x y j) ↔ Guarded M init x y := by
  constructor
  · intro h
    have guards (e : Bool) : Guard s (side e x y) := by
      refine ⟨fun i => ⟨h (.box e false i),sub_nonneg.mp (h (.box e true i))⟩,?_⟩
      have lo : 0 ≤ total (side e x y)-1 := h (.count e false)
      have hi : 0 ≤ -(total (side e x y)-1) := h (.count e true)
      omega
    refine ⟨guards false,guards true,fun k f => ?_⟩
    have lo := h (.transition false k f)
    have hi := h (.transition true k f)
    simp only [slack,sign,Bool.false_eq_true,if_false,if_true] at lo hi
    rw [abs_le]
    omega
  · rintro ⟨hx,hy,g⟩
    have guard (e : Bool) : Guard s (side e x y) := by cases e; exact hx; exact hy
    intro j
    cases j with
    | box e upper i =>
      cases upper
      · exact ((guard e).1 i).1
      · exact sub_nonneg.mpr ((guard e).1 i).2
    | count e neg =>
      rw [slack,(guard e).2,sub_self]
      cases neg <;> simp [sign]
    | transition neg k f =>
      have h := abs_le.mp (g k f)
      cases neg <;> simp only [slack,sign,Bool.false_eq_true,if_false,if_true] <;> omega

private theorem observe_add (x y : Vector Q b) (f : Option Field) :
    observe (x+y) f = observe x f + observe y f := by
  rcases f with _|(_|_|_|_) <;>
    simp [observe,value,mul_add,Finset.sum_add_distrib,add_add_add_comm]

private theorem target_affine (x y : Vector Q b) (k : Key Q b) (i : Option Field) :
    target M init k (x+y) i = target M init k x i + target M init k y i -
      target M init k 0 i := by
  unfold target
  cases action M k with
  | reject | accept => simp
  | move q c d =>
    rcases i with _|(_|_|_|_) <;> cases d <;>
      simp only [write,Pi.zero_apply,Pi.add_apply] <;> ring

private theorem affine (x y u v : Vector Q b) (j : Row Q b) :
    slack M init (x+u) (y+v) j =
      slack M init x y j + slack M init u v j - slack M init 0 0 j := by
  cases j with
  | box e upper i =>
    cases upper <;> cases e <;> simp [slack,side] <;> ring
  | count e neg =>
    cases e <;> cases neg <;> simp [slack,side,sign,total,Finset.sum_add_distrib] <;> ring
  | transition neg k f =>
    have z : observe (0 : Vector Q b) f = 0 := by
      have eq := observe_add (0 : Vector Q b) 0 f
      rw [zero_add] at eq
      omega
    rw [slack,slack,slack,slack,observe_add,target_affine,z]
    cases neg <;> simp [sign] <;> ring

variable {d r : ℕ} (σ : Col Q b ≃ Fin d) (τ : Row Q b ≃ Fin r)

def read (x : Vec d) : Vector Q b := fun i => x (σ i)

def point (u : State Q b s) : Vec d := fun i => pack u (σ.symm i)

@[simp] theorem read_point (u : State Q b s) : read σ (point σ u) = pack u := by
  funext i
  simp [read,point]

theorem read_injective : Function.Injective (read σ) := by
  intro x y eq
  funext i
  simpa [read] using congrFun eq (σ.symm i)

theorem point_injective : Function.Injective (point (s := s) σ) := by
  intro x y eq
  apply pack_injective
  rw [← read_point σ x,← read_point σ y,eq]

def form (j : Row Q b) : Vec d × Vec d →+ ℤ :=
  AddMonoidHom.mk' (fun z => slack M init (read σ z.1) (read σ z.2) j - slack M init 0 0 j)
    (by
      rintro ⟨x,y⟩ ⟨u,v⟩
      change slack M init (read σ x + read σ u) (read σ y + read σ v) j - _ = _
      rw [affine]
      dsimp only
      omega)

def rows : Rows d r where
  lhs i := form M init σ (τ.symm i)
  rhs i := -slack M init 0 0 (τ.symm i)

theorem rows_iff (x y : Vec d) :
    (rows M init σ τ).Step x y ↔ Guarded M init (read σ x) (read σ y) := by
  rw [← slack_iff]
  have eq (i : Fin r) : (rows M init σ τ).rhs i ≤ (rows M init σ τ).lhs i (x,y) ↔
      0 ≤ slack M init (read σ x) (read σ y) (τ.symm i) := by
    simp only [rows,form,AddMonoidHom.mk'_apply]
    omega
  constructor
  · intro h j
    simpa using (eq _).mp (h (τ j))
  · exact fun h i => (eq i).mpr (h _)

theorem integer_step (x y : Vec d) :
    (rows M init σ τ).Step x y ↔ ∃ u v, point σ u = x ∧ point σ v = y ∧ Edge M init u v := by
  rw [rows_iff]
  constructor
  · intro h
    obtain ⟨u,hu⟩ := (guard_iff _).mp h.1
    obtain ⟨v,hv⟩ := (guard_iff _).mp h.2.1
    refine ⟨u,v,read_injective σ ((read_point σ u).trans hu),
      read_injective σ ((read_point σ v).trans hv),?_⟩
    apply (guarded_iff M init u v).mp
    rwa [hu,hv]
  · rintro ⟨u,v,rfl,rfl,edge⟩
    rw [read_point,read_point]
    exact (guarded_iff M init u v).mpr edge

end SLC.BoundedGraph.Tape
