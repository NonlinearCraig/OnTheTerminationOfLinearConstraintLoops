import SLC.Concise.LabelsSizes
import SLC.Concise.LabelsReplay

/-!
# A polynomial-width box for every infinite integer run (Lemma 67)

A bounded deviation vanishes on every integral recession direction.
Subtracting such a direction brings each edge to a small edge without
changing its offset or the tight rows of its source. We then bound
successive observations by using the next state and its offset.
-/

namespace SLC.Labels
open IntegerHull IntegerHull.Box Finset

variable {n r b m ρ : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)

/-- Boundedness on the full real polyhedron, using the integral entries of M. -/
def RealDeviation : Prop :=
  ∃ C : ℝ, ∀ x y, Separations.Over ℝ P x y → ∀ i,
    |y i - ∑ j, (M (Rows.unitVec j) i : ℝ) * x j| ≤ C

def Deviations : Prop :=
  ∃ D : ℕ, ∀ x y, P.Step x y → ∀ i, |y i - M x i| ≤ (D : ℤ)

theorem real_implies_integer (h : RealDeviation P M) : Deviations P M := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := exists_nat_gt C
  refine ⟨D,fun x y edge i => ?_⟩
  have pair : Separations.Over ℝ P (fun j => x j) (fun j => y j) := by
    intro j
    have e := edge j
    rw [Rows.lhs_eq] at e
    dsimp only
    exact_mod_cast e
  let F : Vec n →+ ℤ := AddMonoidHom.mk' (fun a => M a i)
    (by intro u v; exact congrFun (map_add M u v) i)
  have eq : M x i = ∑ j, M (Rows.unitVec j) i * x j := by
    simpa only [F, AddMonoidHom.mk'_apply, mul_comm] using expansion F x
  rw [eq]
  exact_mod_cast ((hC _ _ pair i).trans hD.le)

theorem recession (h : Deviations P M) {x y : Vec n} (e : P.Step x y)
    (u v : Vec n) (dir : ∀ i, 0 ≤ P.lhs i (u,v)) : v = M u := by
  obtain ⟨D,d⟩ := h
  let k := 2*D+1
  have en : P.Step (x+k • u) (y+k • v) := by
    intro i
    change P.rhs i ≤ P.lhs i ((x,y)+k • (u,v))
    rw [map_add,map_nsmul,nsmul_eq_mul]
    exact le_add_of_le_of_nonneg (e i) (mul_nonneg (Nat.cast_nonneg _) (dir i))
  funext i
  have a := abs_le.mp (d _ _ e i)
  have b := abs_le.mp (d _ _ en i)
  simp only [Pi.add_apply,map_add,map_nsmul,Pi.smul_apply] at b
  simp only [nsmul_eq_mul] at b
  by_contra ne
  have lt : 1 ≤ |v i - M u i| := abs_pos.mpr (sub_ne_zero.mpr ne)
  have big : (k:ℤ) ≤ |(k:ℤ) * (v i-M u i)| := by
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact le_mul_of_one_le_right (Nat.cast_nonneg (α := ℤ) k) lt
  have up : |(k:ℤ) * (v i-M u i)| ≤ 2*(D:ℤ) := by
    rw [mul_sub,abs_le]
    omega
  have bad := big.trans up
  unfold k at bad
  omega

theorem small_edge (h : Deviations P M) (hp : Height P (2^b)) (hr : r < 2^ρ)
    {x y : Vec n} (e : P.Step x y) :
    ∃ a z, P.Step a z ∧ FitsVec (edgeBits n b ρ) a ∧ FitsVec (edgeBits n b ρ) z ∧
      y - M x = z - M a ∧ ∀ i, observe P M i x = observe P M i a := by
  obtain ⟨⟨a,z⟩,ok,size,ray⟩ := bounded_below P (Nat.pow_pos (by decide)) hp (x,y) e
  have dir (i : Fin r) : 0 ≤ P.lhs i (x-a,y-z) := by
    have g := ray i
    rw [← map_sub,form_lift] at g
    have p : 0 ≤ P.lhs i ((x,y)-(a,z)) := by exact_mod_cast g
    exact p
  have eq := recession P M h e _ _ dir
  have cone : Cone P M (x-a) := fun i => by rw [J_apply,← eq]; exact dir i
  obtain ⟨s,t⟩ := size.fits hr
  refine ⟨a,z,ok,fun j => small_iff.mpr (s j).le,fun j => small_iff.mpr (t j).le,?_,?_⟩
  · rw [map_sub] at eq
    calc
      _ = y - ((M x - M a) + M a) := by abel
      _ = _ := by rw [← eq]; abel
  · intro i
    have u := observe_ray P M i cone
    rwa [map_sub,sub_eq_zero] at u

def width (n b m ρ j : ℕ) := edgeBits n b ρ + (j+1)*(2*growth n b m+1)

theorem along (h : Deviations P M) (hp : Height P (2^b)) (hm : MatrixSize M m)
    (hr : r < 2^ρ) (x : ℕ → Vec n) (run : ∀ t, P.Step (x t) (x (t+1)))
    (j t : ℕ) (i : Fin r) :
    Small (width n b m ρ j) (observe P M i (power M j (x t))) := by
  induction j generalizing t with
  | zero =>
    obtain ⟨a,_,_,sa,_,_,eq⟩ := small_edge P M h hp hr (run t)
    rw [power_zero,eq i]
    apply (observed_size P M hp hm sa i).widen
    simp only [width,zero_add,one_mul]
    omega
  | succ j ih =>
    obtain ⟨a,z,_,sa,sz,off,_⟩ := small_edge P M h hp hr (run t)
    have e : M (x t) = x (t+1) - (z - M a) := by rw [← off,sub_sub_cancel]
    have prev := ih (t+1)
    have adj := observed_size P M hp hm (iterated M hm (offset_size M hm sa sz) j) i
    let l := edgeBits n b ρ + (j+2)*(2*growth n b m+1) - 1
    have small : j*(m+n) ≤ j*(2*growth n b m+1) :=
      Nat.mul_le_mul_left _ (by unfold growth; omega)
    have c : width n b m ρ j ≤ l := by
      unfold width l
      simp only [Nat.add_mul,one_mul]
      omega
    have d : edgeBits n b ρ + m+n+1 + j*(m+n) + growth n b m ≤ l := by
      unfold l
      rw [Nat.add_mul]
      have uv : m+n ≤ growth n b m := by unfold growth; omega
      omega
    rw [power_succ,e,map_sub,map_sub]
    apply ((prev.widen c).sub (adj.widen d)).widen
    unfold width l
    rw [show j+1+1 = j+2 by rfl,Nat.add_mul]
    omega

/-- Explicit short radius for every source label in every infinite run. -/
def radiusBits (n b m ρ : ℕ) := width n b m ρ n

theorem inside_run (h : Deviations P M) (hp : Height P (2^b)) (hm : MatrixSize M m)
    (hr : r < 2^ρ) (x : ℕ → Vec n) (run : ∀ t, P.Step (x t) (x (t+1))) (t : ℕ) :
    Inside (2 ^ radiusBits n b m ρ) (label P M (x t)) := by
  intro j i
  rw [label_apply]
  apply small_iff.mp
  apply (along P M h hp hm hr x run j.val t i).widen
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.succ_le_succ j.isLt.le)) _

theorem lemma67 (funct : Functional P) (h : RealDeviation P M)
    (hp : Height P (2^b)) (hm : MatrixSize M m) (hr : r < 2^ρ) :
    (∀ x y a z, P.Step x y → P.Step a z → label P M x = label P M a →
      y-M x = z-M a ∧ label P M y = label P M z) ∧
    (∀ x : ℕ → Vec n, (∀ t, P.Step (x t) (x (t+1))) →
      ∀ t, Inside (2 ^ radiusBits n b m ρ) (label P M (x t))) :=
  ⟨fun _ _ _ _ => determine P M funct,inside_run P M (real_implies_integer P M h) hp hm hr⟩

theorem bounded_guards (funct : Functional P) (h : RealDeviation P M)
    (hp : Height P (2^b)) (hm : MatrixSize M m) (hr : r < 2^ρ) :
    Nontermination P.Step ↔ ∃ a : Label n r, Inside (2 ^ radiusBits n b m ρ) a ∧
      ∃ s, 0 < s ∧ s ≤ volume n r (2 ^ radiusBits n b m ρ) ∧
        Cycle (lookup P M) a s ∧ Passes P M s (offset (lookup P M) a) :=
  periodic_iff P M _ (lookup_correct P M funct) _ (lemma67 P M funct h hp hm hr).2

end SLC.Labels
