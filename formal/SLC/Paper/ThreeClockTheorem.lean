import SLC.Paper.ThreeClockRank
import SLC.Paper.ThreeClockUndecidable

/-!
# Theorem 67, finite control and fixed 13-dimensional dynamics

Expose the actual coordinate relation on the thirteen axes. Each edge
checks precisely the same ten inequalities at each endpoint, and both
vertex numbers must lie in the input list.
-/

namespace RC3.GraphCode

open SLC.Budgets (Walk)
open SmallRows (Axis coord decodeX offset guarded N)
open SmallRows.Axis

abbrev Point := ℕ × (Axis → ℤ)

def Guard (x : Axis → ℤ) : Prop := ∀ i, guarded i = true → 0 ≤ x i

def Numeric (g : Input) (u v : Point) : Prop :=
  u.1 < g.2.2.length ∧ v.1 < g.2.2.length ∧ Guard u.2 ∧ Guard v.2 ∧
  ∃ b, (read g u.1 b).1 = v.1 ∧
    v.2 = u.2 + N u.2 + offset (read g u.1 b).2

def Mutual13 (g : Input) : Prop :=
  Walk (Numeric g) (g.1,0) (g.2.1,0) ∧ Walk (Numeric g) (g.2.1,0) (g.1,0)

theorem guard_iff (x : X) : Guard (coord x) ↔ ok x := by
  constructor
  · intro h
    exact ⟨⟨h x0 rfl,h y0 rfl⟩,⟨h x1 rfl,h y1 rfl⟩,⟨h x2 rfl,h y2 rfl⟩,
      ⟨h c0 rfl,h r0 rfl⟩,⟨h c1 rfl,h r1 rfl⟩⟩
  · intro h i hi
    obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩,⟨j,k⟩,l,m⟩ := h
    cases i <;> first | contradiction | (simp only [coord]; assumption)

private def point (x : ℕ × X) : Point := (x.1,coord x.2)
private def unpack (x : Point) : ℕ × X := (x.1,decodeX x.2)

variable {g : Input}

private theorem project {u v : Point} (p : Walk (Numeric g) u v) :
    Walk (Edge (read g)) (unpack u) (unpack v) := by
  induction p with
  | nil => exact .nil _
  | @cons x y z edge _ ih =>
    obtain ⟨_,_,hx,hy,b,e,d⟩ := edge
    refine .cons (y := unpack y) ⟨b,e,(guard_iff _).mp ?_,(guard_iff _).mp ?_,?_⟩ ih
    · simpa only [unpack,SmallRows.coord_decodeX] using hx
    · simpa only [unpack,SmallRows.coord_decodeX] using hy
    · have eq := SmallRows.fixed_update (decodeX x.2) (read g x.1 b).2
      rw [SmallRows.coord_decodeX,← d] at eq
      exact congrArg decodeX eq

private theorem expand (hg : Valid g) {u v : ℕ × X} (p : Walk (Edge (read g)) u v)
    (inside : u.1 < g.2.2.length) : Walk (Numeric g) (point u) (point v) := by
  induction p with
  | nil => exact .nil _
  | @cons x y z edge _ ih =>
    obtain ⟨b,e,hx,hy,d⟩ := edge
    have next : y.1 < g.2.2.length := e ▸ (hg.2.2.2.2.2.2 x.1 inside b).1
    refine .cons (y := point y) ⟨inside,next,(guard_iff _).mpr hx,(guard_iff _).mpr hy,b,e,?_⟩ (ih next)
    exact (congrArg coord d).symm.trans (SmallRows.fixed_update _ _)

private theorem zero (i : ℕ) : point (i,blank) = (i,0) := by
  refine Prod.ext rfl ?_
  funext a
  cases a <;> rfl

theorem mutual13_iff (hg : Valid g) : Mutual13 g ↔ Mutual g := by
  unfold Mutual13
  rw [← zero g.1,← zero g.2.1]
  exact ⟨fun p => ⟨project p.1,project p.2⟩,fun p => ⟨expand hg p.1 hg.1,expand hg p.2 hg.2.1⟩⟩

theorem endpoints13 (hg : Valid g) :
    Numeric g (g.1,0) (g.1,0) ∧ Numeric g (g.2.1,0) (g.2.1,0) ∧
    Numeric g (g.2.1,0) (g.1,0) := by
  have atZero (i j : ℕ) (hi : i < g.2.2.length) (hj : j < g.2.2.length) (b : Bool)
      (e : read g i b = (j,idle)) : Numeric g (i,0) (j,0) := by
    refine ⟨hi,hj,fun _ _ => le_rfl,fun _ _ => le_rfl,b,congrArg Prod.fst e,?_⟩
    change (0 : Axis → ℤ) = 0 + N 0 + offset (read g i b).2
    rw [e,map_zero,add_zero,zero_add]
    funext a
    cases a <;> rfl
  obtain ⟨hp,hq,_,p,q,r,_⟩ := hg
  exact ⟨atZero _ _ hp hp false p,atZero _ _ hq hq false q,atZero _ _ hq hp true r⟩

theorem undecidable13 :
    ¬ ∃ T : Input → Prop, ComputablePred T ∧ ∀ g, Valid g → (T g ↔ Mutual13 g) := by
  rintro ⟨T,hT,h⟩
  exact undecidable ⟨T,hT,fun g hg => (h g hg).trans (mutual13_iff hg)⟩

/-- The first assertion of Theorem 67. A basis of the range indexed by
Fin 3 witnesses rank three over the integers. -/
theorem theorem67_first :
    Fintype.card Axis = 13 ∧ Fintype.card {i : Axis // guarded i} = 10 ∧
    N.comp N = 0 ∧ Nonempty (Module.Basis (Fin 3) ℤ (LinearMap.range N)) ∧
    (∀ g, Valid g → (∀ i < g.2.2.length, ∀ c j, Small (offset (read g i c).2 j)) ∧
      Numeric g (g.1,0) (g.1,0) ∧ Numeric g (g.2.1,0) (g.2.1,0) ∧
      Numeric g (g.2.1,0) (g.1,0)) ∧
    ¬ ∃ T : Input → Prop, ComputablePred T ∧ ∀ g, Valid g → (T g ↔ Mutual13 g) :=
  ⟨SmallRows.dimension,SmallRows.ten_guards,SmallRows.N_square,SmallRows.rank_three,
    fun _ h => ⟨fun i hi c => SmallRows.small_offset (h.2.2.2.2.2.2 i hi c).2,
      endpoints13 h⟩,undecidable13⟩

end RC3.GraphCode
