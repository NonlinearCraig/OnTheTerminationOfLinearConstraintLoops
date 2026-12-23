import SLC.RoundMachine
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
# Finite typed control with one signed loading row

Number the control vertices, Boolean choices, numerical coordinates
and guards independently. The integer selector at a state records its
outgoing choice. At the terminal state of a finite walk the choice may
be specified freely. For a positive cycle it must agree with the initial
choice to close the selector path as well.
-/

namespace SLC.TypedGraph

open SLC.Budgets (Walk Cycle)
open SLC.Selectors (hot)
open Finset

abbrev State (V F : Type) := V × (F → ℤ)

structure T (V F J : Type) where
  next : V → Bool → V
  L : F → ((F → ℤ) →+ ℤ)
  offset : V → Bool → F → ℤ
  guard : J → ((F → ℤ) →+ ℤ)
  rhs : J → ℤ
  c : F
  a : F
  sign : V → Bool → ℤ

variable {V F J : Type}

namespace T

variable (G : T V F J)

def Guard (x : F → ℤ) : Prop := ∀ j, G.rhs j ≤ G.guard j x

def Chosen (p : ℕ) (x : State V F) (b : Bool) (y : State V F) : Prop :=
  G.next x.1 b = y.1 ∧ G.Guard x.2 ∧ G.Guard y.2 ∧
    x.2 G.c - x.2 G.a ≤ (p : ℤ) * G.sign x.1 b ∧
    ∀ i, y.2 i = G.L i x.2 + G.offset x.1 b i

def Step (p : ℕ) (x y : State V F) : Prop := ∃ b, G.Chosen p x b y

noncomputable section

variable [Fintype V] [Fintype F] [Fintype J]

private def num (A : Type) [Fintype A] : A ≃ Fin (Fintype.card A) :=
  Fintype.equivFin A

private def flatten (x : F → ℤ) : Vec (Fintype.card F) := fun i => x ((num F).symm i)
private def unflatten (x : Vec (Fintype.card F)) : F → ℤ := fun i => x (num F i)

private theorem inv (x : F → ℤ) : unflatten (flatten x) = x := by
  funext i
  simp [unflatten, flatten]

private theorem inv' (x : Vec (Fintype.card F)) :
    flatten (unflatten (F := F) x) = x := by
  funext i
  simp [unflatten, flatten]

private def row (f : (F → ℤ) →+ ℤ) : Vec (Fintype.card F) :=
  fun i => f (unflatten (Rows.unitVec i))

private theorem linear (f : (F → ℤ) →+ ℤ) (x : F → ℤ) :
    (∑ j, row f j * flatten x j) = f x := by
  have eq : ∑ j, flatten x j • unflatten (F := F) (Rows.unitVec j) = x := by
    funext i
    simp [sum_apply, unflatten, Rows.unitVec, mul_ite, flatten]
  conv => rhs; rw [← eq, map_sum]
  simp only [row, map_zsmul]
  simp only [zsmul_eq_mul, Int.cast_id, mul_comm]

/-- There are two edge indices per vertex, including coincident choices.
Setting the parameter is deferred to Grid.System.withCode. -/
def system : Grid.System (Fintype.card V) (Fintype.card (V × Bool))
    (Fintype.card F) (Fintype.card J) where
  G := {
    src e := num V ((num (V × Bool)).symm e).1
    dst e := num V (G.next ((num (V × Bool)).symm e).1 ((num (V × Bool)).symm e).2)
    L i := row (G.L ((num F).symm i))
    offset e := flatten (G.offset ((num (V × Bool)).symm e).1 ((num (V × Bool)).symm e).2)
    A j := row (G.guard ((num J).symm j))
    b j := G.rhs ((num J).symm j) }
  c := num F G.c
  a := num F G.a
  sign e := G.sign ((num (V × Bool)).symm e).1 ((num (V × Bool)).symm e).2
  p := 0

theorem binary : G.system.G.Binary := by
  let edge := (num (V × Bool)).symm
  intro a b c hab hac
  have h₁ : (edge a).1 = (edge b).1 := (num V).injective hab
  have h₂ : (edge a).1 = (edge c).1 := (num V).injective hac
  have same {i j} (h : (edge i).1 = (edge j).1) (e : (edge i).2 = (edge j).2) :
      i = j := edge.injective (Prod.ext h e)
  have cases_b : (edge a).2 = (edge b).2 ∨ (edge a).2 = (edge c).2 ∨
      (edge b).2 = (edge c).2 := by
    cases (edge a).2 <;> cases (edge b).2 <;> cases (edge c).2 <;> simp
  exact cases_b.imp (same h₁) (fun h => h.imp (same h₂) (same (h₁.symm.trans h₂)))

private theorem guard_iff (x : F → ℤ) : G.system.G.Guard (flatten x) ↔ G.Guard x := by
  simp only [Selectors.Graph.Guard, system, linear, Guard]
  exact ((num J).symm.surjective.forall (p := fun j => G.rhs j ≤ G.guard j x)).symm

private def index (v : V) (b : Bool) := num (V × Bool) (v,b)

private theorem update_iff (x y : State V F) (b : Bool) :
    G.system.G.Update (index x.1 b) (flatten x.2) (flatten y.2) ↔
      G.Guard x.2 ∧ G.Guard y.2 ∧ ∀ i, y.2 i = G.L i x.2 + G.offset x.1 b i := by
  rw [Selectors.Graph.Update, guard_iff, guard_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [system, index, Equiv.symm_apply_apply, linear]
  exact ((num F).symm.surjective.forall (p := fun i =>
    y.2 i = G.L i x.2 + G.offset x.1 b i)).symm

abbrev Encoded (V F : Type) [Fintype V] [Fintype F] :=
  Grid.State (Fintype.card (V × Bool)) (Fintype.card F)

/-- Attach an arbitrary outgoing choice. It need only be enabled when
this state actually serves as a source. -/
def tag (x : State V F) (b : Bool) : Encoded V F :=
  ((hot (index x.1 b),flatten x.2), G.sign x.1 b)

omit [Fintype J] in
theorem tag_injective {x y : State V F} {a b : Bool} (h : G.tag x a = G.tag y b) :
    x = y ∧ a = b := by
  have h₁ : index x.1 a = index y.1 b :=
    Selectors.hot_injective (congrArg (fun z => z.1.1) h)
  have hv : (x.1,a) = (y.1,b) := (num (V × Bool)).injective h₁
  have h₂ : flatten x.2 = flatten y.2 := congrArg (fun z => z.1.2) h
  exact ⟨Prod.ext (Prod.mk.inj hv).1 (Function.LeftInverse.injective inv h₂),
    (Prod.mk.inj hv).2⟩

private theorem label (v : V) (b : Bool) :
    G.system.label (hot (index v b)) = G.sign v b := by
  simp [Grid.System.label, system, hot, ite_mul, index]

theorem step_iff (p : ℕ) (x y : State V F) (b c : Bool) :
    (G.system.withCode p).Step 1 (G.tag x b) (G.tag y c) ↔ G.Chosen p x b y := by
  rw [Grid.System.integer_step]
  change G.system.G.Encoded (hot (index x.1 b),flatten x.2) (hot (index y.1 c),flatten y.2) ∧
    G.sign x.1 b = G.system.label (hot (index x.1 b)) ∧
    G.sign y.1 c = G.system.label (hot (index y.1 c)) ∧
    flatten x.2 (num F G.c) - flatten x.2 (num F G.a) ≤ (p : ℤ) * G.sign x.1 b ↔ _
  rw [Selectors.Graph.encoded_hot, update_iff, label, label]
  simp only [system, index, flatten, Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq,
    true_and, Chosen]
  exact ⟨fun ⟨⟨⟨a,b,c⟩,d⟩,e⟩ => ⟨d,a,b,e,c⟩,
    fun ⟨d,a,b,e,c⟩ => ⟨⟨⟨a,b,c⟩,d⟩,e⟩⟩

private theorem is_tag {u : Encoded V F} {e : Fin (Fintype.card (V × Bool))}
    (hs : u.1.1 = hot e) (hw : u.2 = G.system.label u.1.1) :
    ∃ (x : State V F) (b : Bool), u = G.tag x b := by
  obtain ⟨⟨v,b⟩,rfl⟩ := (num (V × Bool)).surjective e
  refine ⟨(v,unflatten u.1.2),b,Prod.ext (Prod.ext hs (inv' u.1.2).symm) ?_⟩
  rw [hw,hs]
  exact G.label v b

theorem unpack_step {p : ℕ} {u v : Encoded V F}
    (h : (G.system.withCode p).Step 1 u v) :
    ∃ (x y : State V F) (b c : Bool), u = G.tag x b ∧ v = G.tag y c ∧ G.Chosen p x b y := by
  obtain ⟨enc,hw,hw',_⟩ := (Grid.System.integer_step _ u v).mp h
  obtain ⟨_,_,hs,ht,_⟩ := (Selectors.Graph.encoded_iff _ _ _).mp enc
  obtain ⟨x,b,rfl⟩ := G.is_tag hs hw
  obtain ⟨y,c,rfl⟩ := G.is_tag ht hw'
  exact ⟨x,y,b,c,rfl,rfl,(G.step_iff _ _ _ _ _).mp h⟩

/-- Work backwards from the specified choice at the last vertex.
The first choice will be determined when prepending the first edge. -/
theorem lift_walk {p : ℕ} {x y : State V F} (w : Walk (G.Step p) x y) (c : Bool) :
    ∃ b, Walk ((G.system.withCode p).Step 1) (G.tag x b) (G.tag y c) := by
  induction w with
  | nil => exact ⟨c,.nil _⟩
  | cons e _ ih =>
    obtain ⟨b,hb⟩ := e
    obtain ⟨a,tail⟩ := ih
    exact ⟨b,.cons ((G.step_iff p _ _ b a).mpr hb) tail⟩

theorem project_walk {p : ℕ} {u v : Encoded V F}
    (w : Walk ((G.system.withCode p).Step 1) u v)
    {x y : State V F} {b c : Bool} (hu : u = G.tag x b) (hv : v = G.tag y c) :
    Walk (G.Step p) x y := by
  induction w generalizing x b with
  | nil =>
    have eq := (G.tag_injective (hu.symm.trans hv)).1
    subst y
    exact .nil _
  | cons e _ ih =>
    obtain ⟨a,z,i,j,h,hz,hs⟩ := G.unpack_step e
    have eq := (G.tag_injective (hu.symm.trans h)).1
    subst a
    exact .cons ⟨i,hs⟩ (ih hz hv)

/-- Closing the encoded walk with the given first choice recovers a
positive cycle, including in the one-edge case. -/
theorem cycle_iff (p : ℕ) :
    Cycle ((G.system.withCode p).Step 1) ↔ Cycle (G.Step p) := by
  constructor
  · rintro ⟨u,v,e,w⟩
    obtain ⟨x,y,b,c,hu,hv,h⟩ := G.unpack_step e
    exact ⟨x,y,⟨b,h⟩,G.project_walk w hv hu⟩
  · rintro ⟨x,y,⟨b,h⟩,w⟩
    obtain ⟨c,t⟩ := G.lift_walk w b
    exact ⟨_,_,(G.step_iff p x y b c).mpr h,t⟩

theorem nontermination_iff (p : ℕ) :
    Nontermination ((G.system.withCode p).Step 1) ↔ Nontermination (G.Step p) := by
  constructor
  · rintro ⟨_,u,_,run⟩
    have tags (t : ℕ) : ∃ x b, u t = G.tag x b := by
      obtain ⟨x,_,b,_,h,_⟩ := G.unpack_step (run t)
      exact ⟨x,b,h⟩
    choose x b hx using tags
    refine ⟨_,x,rfl,fun t => ⟨b t,(G.step_iff _ _ _ _ (b (t+1))).mp ?_⟩⟩
    rw [← hx, ← hx]
    exact run t
  · rintro ⟨_,x,_,run⟩
    have choices (t : ℕ) : ∃ b, G.Chosen p (x t) b (x (t+1)) := run t
    choose b hb using choices
    exact ⟨_,fun t => G.tag (x t) (b t),rfl,fun t => (G.step_iff _ _ _ _ _).mpr (hb t)⟩

/-- The complete compilation, including the independent waiting
components and the single varying matrix coefficient. -/
def rows := Family.rows G.system

theorem rows_cycle (p : ℕ) : Cycle (G.rows p).Step ↔ Cycle (G.Step p) :=
  (Family.positive_cycle_iff G.system p).trans (G.cycle_iff p)

theorem rows_nontermination (p : ℕ) :
    Nontermination (G.rows p).Step ↔ Nontermination (G.Step p) :=
  (Family.nt_iff G.system p).trans (G.nontermination_iff p)

theorem theorem9 (acyclic : ∀ p, ¬Cycle (G.Step p))
    (sim : ∀ p, Nontermination (G.Step p) ↔ Source.SomeDivergence p) :
    Family.Specification G.rows :=
  Family.theorem9 G.system G.binary (fun p => mt (G.cycle_iff p).mp (acyclic p))
    (fun p => (G.nontermination_iff p).trans (sim p))

/-- Only the return and finite walk obligations remain at the machine
interface. The velocity argument proves acyclicity before compilation. -/
theorem of_machine {A L : Type} [DecidableEq A] {M : L → Register.Instr A L}
    {pc : L} {i j : A} {r : ℕ} (hu : RoundMachine.IsUniversal M pc i j)
    (h : RoundMachine.Protocol G.Step r (Universal.valid M pc i j)) :
    Family.Specification G.rows :=
  G.theorem9 (fun p => (h.read p).acyclic) (h.simulation hu)

end

end T

/-- One fixed finite machine suffices for every finite typed control
representation satisfying its round protocol. -/
theorem fixed_machine :
    ∃ (A L : Type) (_ : Fintype A) (_ : Fintype L) (de : DecidableEq A)
      (M : L → Register.Instr A L) (pc : L) (i j : A),
      @RoundMachine.IsUniversal A L de M pc i j ∧
      ∀ {V F J : Type} [Fintype V] [Fintype F] [Fintype J] (G : T V F J) {r : ℕ},
        RoundMachine.Protocol G.Step r (@Universal.valid A L de M pc i j) →
          Family.Specification G.rows := by
  obtain ⟨A,L,fa,fl,de,M,pc,i,j,hu,_⟩ := RoundMachine.fixed_machine
  refine ⟨A,L,fa,fl,de,M,pc,i,j,hu,?_⟩
  intro V F J fv ff fj G r h
  exact G.of_machine hu h

end SLC.TypedGraph
