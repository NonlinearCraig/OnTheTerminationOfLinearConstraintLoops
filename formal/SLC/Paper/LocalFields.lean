import SLC.Paper.RealReach

/-!
# Proposition 63 with rational coefficients

For a rational system which is locally bounded over the reals, the very
same rational affine ranking can be used in both domains. Together with
LocalInteger this proves the geometric characterization in all domains.
-/

namespace SLC.Reachable.System
open Chain Transfer Finset
variable {I J : Type} {n : ℕ} (P : System n I J ℚ)

theorem start_up {x} (hx : x ∈ P.start) : up x ∈ P.real.start := by
  intro i
  change (P.h i : ℝ) ≤ row (up (P.G i)) (up x)
  rw [row_up]
  exact Rat.cast_le.mpr (hx i)

theorem step_up {x y} (e : P.step x y) : P.real.step (up x) (up y) := by
  intro i
  change (P.c i : ℝ) ≤ row (up (P.A i)) (up x) + row (up (P.B i)) (up y)
  rw [row_up,row_up,← Rat.cast_add]
  exact Rat.cast_le.mpr (e i)

private theorem box_up {S : Set (State n ℚ)} (h : Box S) : Box (up '' S) := by
  intro i
  obtain ⟨b,hb⟩ := h i
  refine ⟨b,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  change |(x i : ℝ)| ≤ (b : ℝ)
  exact_mod_cast hb x hx

private theorem box_down {T : Set (State n ℝ)} {S : Set (State n ℚ)}
    (h : Box T) (e : ∀ x ∈ S, up x ∈ T) : Box S := by
  intro i
  obtain ⟨b,hb⟩ := h i
  obtain ⟨c,hc,_⟩ := exists_rat_btwn (lt_add_one b)
  refine ⟨c,fun x hx => ?_⟩
  have le : |(x i : ℝ)| ≤ (c : ℝ) := (hb _ (e x hx)).trans hc.le
  exact_mod_cast le

theorem local_down (h : P.real.LocalBounds) : P.LocalBounds := by
  refine ⟨box_down h.1 (fun _ => P.start_up),fun S hs => box_down (h.2 _ (box_up hs)) ?_⟩
  rintro y ⟨x,hx,e⟩
  exact ⟨up x,Set.mem_image_of_mem _ hx,P.step_up e⟩

theorem zero_up (h : zeroIn P.reach) : zeroIn P.real.reach := by
  obtain ⟨F,inst,x,y,e,w,nn,sum,center⟩ := h
  refine ⟨F,inst,fun i => up (x i),fun i => up (y i),fun i => P.reach_up (e i),
    fun i => w i,fun i => Rat.cast_nonneg.mpr (nn i),?_,?_⟩
  · simpa only [Rat.cast_sum,Rat.cast_one] using congrArg (fun q : ℚ => (q : ℝ)) sum
  · funext j
    have h := congrFun center j
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.zero_apply] at h
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.zero_apply,up]
    exact_mod_cast h

variable [Fintype I] [Fintype J]

def Common : Prop :=
  ∃ (a : State n ℚ) (b : ℚ),
    Rank P.reach 1 (fun _ => row a) (fun _ => b) ∧
    Rank P.real.reach 1 (fun _ => row (up a)) (fun _ => (b : ℝ))

theorem common_iff (h : P.LocalBounds) : P.Common ↔ Ranked P.reach := by
  constructor
  · rintro ⟨a,b,f,_⟩
    exact ⟨1,le_rfl,_,_,f⟩
  · intro r
    obtain ⟨a,b,ok⟩ := (P.geometric h).2.mp r
    exact ⟨a,b,ok,(P.rank_iff 1 (fun _ => a) (fun _ => b)).mp ok⟩

theorem common_real_iff (h : P.real.LocalBounds) : P.Common ↔ Ranked P.real.reach := by
  constructor
  · rintro ⟨a,b,_,f⟩
    exact ⟨1,le_rfl,_,_,f⟩
  · intro r
    obtain ⟨⟨k,ub⟩,no⟩ := (P.real.geometric h).1.mp r
    have down := P.local_down h
    exact (P.common_iff down).mpr ((P.geometric down).1.mpr
      ⟨⟨k,(P.time_iff k).mpr ub⟩,fun z => no (P.zero_up z)⟩)

/-- The real tuple on the left of the second equivalence may have any
real coefficients. The witness on the right always has rational data. -/
theorem proposition63_fields (h : P.real.LocalBounds) :
    (Ranked P.reach ↔ P.Common) ∧ (Ranked P.real.reach ↔ P.Common) ∧
    (P.Common ↔ boundedTime P.step P.start ∧ ¬ zeroIn P.reach) ∧
    (P.Common ↔ boundedTime P.real.step P.real.start ∧ ¬ zeroIn P.real.reach) := by
  have q := P.common_iff (P.local_down h)
  have r := P.common_real_iff h
  exact ⟨q.symm,r.symm,q.trans (P.geometric (P.local_down h)).1,r.trans (P.real.geometric h).1⟩

end SLC.Reachable.System
