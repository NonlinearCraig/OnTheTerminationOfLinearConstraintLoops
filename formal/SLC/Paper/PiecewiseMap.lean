import SLC.Paper.Iteration
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# From piecewise affine expressions to one fixed iteration (Lemma 46)

A plane function is represented on the slice (l,r,1) by a difference
of maxima in three coordinates. The operations below preserve this
representation. Positive homogeneity of both maxima then controls the
entire cone over that slice, including its vertex.
-/

namespace SLC.PiecewiseMap
open Iteration Bellman Finset

abbrev Plane := ℚ → ℚ → ℚ

def point (l r : ℚ) : X := ![l,r,1]

def Form (f : Plane) : Prop :=
  ∃ u : X → ℚ, Difference u ∧ ∀ l r, u (point l r) = f l r

variable {f g : Plane}

theorem affine (a b c : ℚ) : Form (fun l r => a*l + b*r + c) := by
  refine ⟨_,Difference.linear ![a,b,c],fun l r => ?_⟩
  simp [dot,point,Fin.sum_univ_succ,add_assoc]

theorem constant (c : ℚ) : Form (fun _ _ => c) := by
  simpa using affine 0 0 c

theorem left : Form (fun l _ => l) := by simpa using affine 1 0 0
theorem right : Form (fun _ r => r) := by simpa using affine 0 1 0

theorem Form.neg (hf : Form f) : Form (fun l r => -f l r) := by
  obtain ⟨_,h,e⟩ := hf
  exact ⟨_,h.neg,fun l r => congrArg Neg.neg (e l r)⟩

theorem Form.add (hf : Form f) (hg : Form g) : Form (fun l r => f l r + g l r) := by
  obtain ⟨_,u,e⟩ := hf
  obtain ⟨_,v,d⟩ := hg
  exact ⟨_,u.add v,fun l r => congrArg₂ (· + ·) (e l r) (d l r)⟩

theorem Form.sub (hf : Form f) (hg : Form g) : Form (fun l r => f l r - g l r) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem peak_mul {p : X → ℚ} (h : Peak p) {a : ℚ} (ha : 0 ≤ a) :
    Peak (fun x => a * p x) := by
  obtain ⟨n,u,e⟩ := h
  refine ⟨n,fun j => scale a (u j),fun x => ⟨fun j => ?_,?_⟩⟩
  · rw [dot_scale_left]
    exact mul_le_mul_of_nonneg_left ((e x).1 j) ha
  · obtain ⟨j,hj⟩ := (e x).2
    exact ⟨j,by rw [dot_scale_left,hj]⟩

private theorem nonnegative_mul (hf : Form f) {a : ℚ} (ha : 0 ≤ a) :
    Form (fun l r => a * f l r) := by
  obtain ⟨u,⟨p,q,hp,hq,h⟩,e⟩ := hf
  refine ⟨fun x => a * u x,⟨_,_,peak_mul hp ha,peak_mul hq ha,?_⟩,?_⟩
  · intro x
    simp only [h,mul_sub]
  · intro l r
    simp only [e]

theorem Form.mul (hf : Form f) (a : ℚ) : Form (fun l r => a * f l r) := by
  rcases le_total 0 a with h|h
  · exact nonnegative_mul hf h
  · simpa only [neg_mul,neg_neg] using (nonnegative_mul hf (neg_nonneg.mpr h)).neg

theorem Form.div (hf : Form f) (a : ℚ) : Form (fun l r => f l r / a) := by
  simpa only [div_eq_mul_inv,mul_comm a⁻¹] using hf.mul a⁻¹

theorem Form.maximum (hf : Form f) (hg : Form g) :
    Form (fun l r => max (f l r) (g l r)) := by
  obtain ⟨_,u,e⟩ := hf
  obtain ⟨_,v,d⟩ := hg
  exact ⟨_,u.maximum v,fun l r => congrArg₂ max (e l r) (d l r)⟩

theorem Form.minimum (hf : Form f) (hg : Form g) :
    Form (fun l r => min (f l r) (g l r)) := by
  have e : (fun l r => -max (-f l r) (-g l r)) = (fun l r => min (f l r) (g l r)) := by
    funext l r
    rcases le_total (f l r) (g l r) with h|h
    · rw [max_eq_left (neg_le_neg h),neg_neg,min_eq_left h]
    · rw [max_eq_right (neg_le_neg h),neg_neg,min_eq_right h]
  rw [← e]
  exact (hf.neg.maximum hg.neg).neg

theorem Form.clip (hf : Form f) : Form (fun l r => max 0 (min 1 (f l r))) :=
  (constant 0).maximum ((constant 1).minimum hf)

theorem sum {I : Type} (s : Finset I) (u : I → Plane) (h : ∀ i ∈ s, Form (u i)) :
    Form (fun l r => ∑ i ∈ s, u i l r) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using constant 0
  | @insert i s hi ih =>
    have a := h i (mem_insert_self _ _)
    have b := ih (fun j hj => h j (mem_insert_of_mem hj))
    simpa only [sum_insert hi] using a.add b

/-- The third coordinate of the update is copied, so its first two
coordinates are precisely the intended update on the unit slice. -/
theorem lift (hf : Form f) (hg : Form g) :
    ∃ G : X → X, Represented G ∧ ∀ l r s, 0 ≤ s →
      G (scale s (point l r)) = scale s (point (f l r) (g l r)) := by
  obtain ⟨u,hu,eu⟩ := hf
  obtain ⟨v,hv,ev⟩ := hg
  let G : X → X := fun x => ![u x,v x,x 2]
  have copy : Difference (fun x => x 2) := by
    have eq : dot (![0,0,1] : X) = fun x => x 2 := by
      funext x
      simp [dot,Fin.sum_univ_succ]
    rw [← eq]
    exact Difference.linear _
  have ok : Represented G := by
    intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact copy
  refine ⟨G,ok,fun l r s hs => ?_⟩
  rw [homogeneous G ok hs]
  change scale s (![u (point l r),v (point l r),1] : X) = _
  rw [eu,ev]
  rfl

theorem compile (hf : Form f) (hg : Form g) :
    ∃ (M : Model ℚ 4) (C : ℕ) (G : X → X), Compiled G M C ∧ Represented G ∧
      ∀ l r s, 0 ≤ s → G (scale s (point l r)) = scale s (point (f l r) (g l r)) := by
  obtain ⟨G,ok,e⟩ := lift hf hg
  obtain ⟨M,C,h⟩ := Iteration.compile G ok
  exact ⟨M,C,G,h,ok,e⟩

end SLC.PiecewiseMap
