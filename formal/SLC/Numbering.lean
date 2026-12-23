import SLC.BudgetRows
import SLC.Numeric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Finite control and the fourteen numerical coordinates

The first eight entries are position and velocity of each physical clock.
Two quotas and two counter/complement pairs occupy the final six entries.
A control table offers one edge per Boolean choice, possibly two copies of
the same move. Its numbering is supplied explicitly.
-/

namespace SLC.Numbering

open SLC.Numeric
open SLC.Selectors (Graph Node hot)
open SLC.Budgets (Walk Cycle)
open SLC.BudgetRows (value funded)
open Finset

/-- Encode all fourteen numerical coordinates in physical order. -/
def flatten (s : State) : Vec 14 :=
  ![s.timer.clocks.A.x, s.timer.clocks.A.v, s.timer.clocks.B.x, s.timer.clocks.B.v,
    s.timer.clocks.C.x, s.timer.clocks.C.v, s.timer.clocks.D.x, s.timer.clocks.D.v,
    s.timer.active, s.timer.other, (s.reg false).c, (s.reg false).r, (s.reg true).c,
    (s.reg true).r]

def readState (x : Vec 14) : State :=
  ⟨⟨⟨⟨x 0, x 1⟩, ⟨x 2, x 3⟩, ⟨x 4, x 5⟩, ⟨x 6, x 7⟩⟩, x 8, x 9⟩,
   fun i => if i then ⟨x 12, x 13⟩ else ⟨x 10, x 11⟩⟩

theorem read_flatten (s : State) : readState (flatten s) = s := by
  cases s
  apply congrArg₂ State.mk
  · rfl
  · funext i
    cases i <;> rfl

theorem flatten_read (x : Vec 14) : flatten (readState x) = x := by
  funext i
  fin_cases i <;> rfl

theorem flatten_zero : flatten zero = 0 := by
  funext i
  fin_cases i <;> rfl

private theorem all14 (P : Fin 14 → Prop) :
    (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 ∧ P 6 ∧ P 7 ∧
     P 8 ∧ P 9 ∧ P 10 ∧ P 11 ∧ P 12 ∧ P 13 := by
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rfl

private def mix (i j : Fin 14) (a : ℤ) : Vec 14 := fun t => hot i t + a * hot j t

private theorem dot_hot (i : Fin 14) (x : Vec 14) : value (hot i) x = x i := by
  simp [value, hot, ite_mul]

private theorem dot_add (a b x : Vec 14) :
    value (a+b) x = value a x + value b x := by
  simp [value, add_mul, sum_add_distrib]

private theorem dot_mix (i j : Fin 14) (a : ℤ) (x : Vec 14) :
    value (mix i j a) x = x i + a * x j := by
  simp only [value, mix, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  exact congrArg₂ (· + ·) (dot_hot i x) (congrArg (a * ·) (dot_hot j x))

/-- The same velocity shear is used at every edge. -/
def linear : Fin 14 → Vec 14 :=
  ![mix 0 1 2, hot 1, mix 2 3 2, hot 3, mix 4 5 2, hot 5, mix 6 7 2, hot 7,
    hot 8, hot 9, hot 10, hot 11, hot 12, hot 13]

def offset (o : Offset) : Vec 14 :=
  ![o.accel.A, o.accel.A, o.accel.B, o.accel.B, o.accel.C, o.accel.C,
    o.accel.D, o.accel.D, o.active, o.other, (o.delta false).c, (o.delta false).r,
    (o.delta true).c, (o.delta true).r]

/-- Two inequalities per clock and six ordinary nonnegativity constraints. -/
def guards : Fin 14 → Vec 14 :=
  ![mix 0 1 (-1), mix 0 1 1, mix 2 3 (-1), mix 2 3 1, mix 4 5 (-1), mix 4 5 1,
    mix 6 7 (-1), mix 6 7 1, hot 8, hot 9, hot 10, hot 11, hot 12, hot 13]

def weight : Vec 14 :=
  hot 0 + hot 2 + hot 4 + hot 6 + hot 8 + hot 9 + hot 10 + hot 11 + hot 12 + hot 13

theorem guard_iff (s : State) :
    (∀ i, 0 ≤ value (guards i) (flatten s)) ↔ Guard s := by
  rw [all14]
  simp only [guards, Matrix.cons_val, dot_mix, dot_hot, flatten,
    Guard, Clocks.Clock.Guard, Bool.forall_bool]
  omega

theorem update (s : State) (o : Offset) (i : Fin 14) :
    flatten (s.next o) i = value (linear i) (flatten s) + offset o i := by
  fin_cases i <;> simp only [linear, Matrix.cons_val_succ',
    Matrix.cons_val_zero', dot_mix, dot_hot] <;> rfl

theorem weight_formula (s : State) :
    value weight (flatten s) =
      s.timer.clocks.A.x + s.timer.clocks.B.x + s.timer.clocks.C.x + s.timer.clocks.D.x +
      s.timer.active + s.timer.other + (s.reg false).c + (s.reg false).r +
      (s.reg true).c + (s.reg true).r := by
  simp only [weight, dot_add, dot_hot]
  rfl

theorem weight_positive (s : State) (guard : Guard s) (nonzero : flatten s ≠ 0) :
    0 < value weight (flatten s) := by
  rw [weight_formula]
  apply Classical.byContradiction
  intro h
  apply nonzero
  rw [funext_iff, all14]
  simp only [Guard, Clocks.Clock.Guard, Bool.forall_bool] at guard
  simp only [flatten, Matrix.cons_val, Pi.zero_apply]
  omega

/-! ## Numbering both Boolean choices at every vertex -/

variable {V : Type} {v : ℕ}

private def index (i : Fin v) (b : Bool) : Fin (v+v) :=
  if b then Fin.natAdd v i else i.castAdd v

private def source (v : ℕ) : Fin (v+v) → Fin v := Fin.append id id

private def choice (v : ℕ) : Fin (v+v) → Bool :=
  Fin.append (fun _ : Fin v => false) (fun _ : Fin v => true)

private theorem source_index (i : Fin v) (b : Bool) : source v (index i b) = i := by
  cases b
  · exact Fin.append_left id id i
  · exact Fin.append_right id id i

private theorem choice_index (i : Fin v) (b : Bool) : choice v (index i b) = b := by
  cases b
  · exact Fin.append_left (fun _ : Fin v => false) (fun _ : Fin v => true) i
  · exact Fin.append_right (fun _ : Fin v => false) (fun _ : Fin v => true) i

private theorem index_edge (e : Fin (v+v)) : index (source v e) (choice v e) = e := by
  cases e using Fin.addCases <;> simp only [source, choice, Fin.append_left, Fin.append_right] <;> rfl

variable (σ : V ≃ Fin v) (f : V → Bool → V × Offset)

def graph : Graph v (v+v) 14 14 where
  src := source v
  dst e := σ (f (σ.symm (source v e)) (choice v e)).1
  L := linear
  offset e := offset (f (σ.symm (source v e)) (choice v e)).2
  A := guards
  b := 0

theorem binary : (graph σ f).Binary := by
  intro a b c
  change source v a = source v b → source v a = source v c → _
  intro hab hac
  have same {i j : Fin (v+v)} (hs : source v i = source v j) (hb : choice v i = choice v j) :
      i = j := (index_edge i).symm.trans ((congrArg₂ index hs hb).trans (index_edge j))
  have h : choice v a = choice v b ∨ choice v a = choice v c ∨ choice v b = choice v c := by
    cases choice v a <;> cases choice v b <;> cases choice v c <;> simp
  exact h.imp (same hab) (fun hh => hh.imp (same hac) (same (hab.symm.trans hac)))

theorem update_iff (e : Fin (v+v)) (s t : State) :
    (graph σ f).Update e (flatten s) (flatten t) ↔
      Step s (f (σ.symm (source v e)) (choice v e)).2 t := by
  let o := (f (σ.symm (source v e)) (choice v e)).2
  change ((∀ i, 0 ≤ value (guards i) (flatten s)) ∧
      (∀ i, 0 ≤ value (guards i) (flatten t)) ∧
      ∀ i, flatten t i = value (linear i) (flatten s) + offset o i) ↔
    Guard s ∧ Guard t ∧ t = s.next o
  rw [guard_iff, guard_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  constructor
  · intro eq
    have he : flatten t = flatten (s.next o) :=
      funext fun i => (eq i).trans (update s o i).symm
    exact (read_flatten t).symm.trans ((congrArg readState he).trans (read_flatten _))
  · rintro rfl
    exact update s o

def node (x : V × State) : Node v 14 := (σ x.1, flatten x.2)

private def decode (x : Node v 14) : V × State := (σ.symm x.1, readState x.2)

private theorem decode_node (x : V × State) : decode σ (node σ x) = x := by
  simp [decode, node, read_flatten]

private theorem node_decode (x : Node v 14) : node σ (decode σ x) = x := by
  simp [decode, node, flatten_read]

theorem edge_iff (x y : V × State) :
    (graph σ f).Edge (node σ x) (node σ y) ↔ Edge f x y := by
  constructor
  · rintro ⟨e, hs, hd, hu⟩
    change source v e = σ x.1 at hs
    change σ (f (σ.symm (source v e)) (choice v e)).1 = σ y.1 at hd
    have h := (update_iff σ f e x.2 y.2).mp hu
    rw [hs, σ.symm_apply_apply] at hd h
    exact ⟨choice v e, σ.injective hd, h⟩
  · rintro ⟨b, target, step⟩
    refine ⟨index (σ x.1) b, source_index _ _, ?_, (update_iff σ f _ x.2 y.2).mpr ?_⟩
    · simp only [graph, node, source_index, choice_index, σ.symm_apply_apply, target]
    · rwa [source_index, choice_index, σ.symm_apply_apply]

private theorem map_walk {A B : Type} {R : A → A → Prop} {T : B → B → Prop}
    (g : A → B) (he : ∀ x y, R x y → T (g x) (g y)) {x y} (w : Walk R x y) :
    Walk T (g x) (g y) := by
  induction w with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (he _ _ e) ih

theorem walk_iff (x y : V × State) :
    Walk (graph σ f).Edge (node σ x) (node σ y) ↔ Walk (Edge f) x y := by
  refine ⟨fun h => ?_, map_walk (node σ) (fun a b => (edge_iff σ f a b).mpr)⟩
  have he (a b : Node v 14) (e : (graph σ f).Edge a b) :
      Edge f (decode σ a) (decode σ b) := by
    rw [← edge_iff σ f, node_decode, node_decode]
    exact e
  simpa only [decode_node] using map_walk (decode σ) he h

/-! ## From numerical endpoints to one conjunction -/

structure Ports (p q : V) : Prop where
  distinct : p ≠ q
  waitP : Edge f (p, zero) (p, zero)
  waitQ : Edge f (q, zero) (q, zero)
  back : Edge f (q, zero) (p, zero)
  noShortcut : ¬ Edge f (p, zero) (q, zero)

private theorem edge_zero (a b : V) :
    (graph σ f).Edge (σ a,0) (σ b,0) ↔ Edge f (a,zero) (b,zero) := by
  simpa only [node, flatten_zero] using edge_iff σ f (a, zero) (b, zero)

theorem setup {p q : V} (h : Ports f p q) :
    BudgetRows.Setup (graph σ f) (σ p) (σ q) weight := by
  refine ⟨fun eq => h.distinct (σ.injective eq), ?_,
    (edge_zero σ f _ _).mpr h.waitP, (edge_zero σ f _ _).mpr h.waitQ,
    (edge_zero σ f _ _).mpr h.back, fun e => h.noShortcut ((edge_zero σ f _ _).mp e)⟩
  intro x guard nonzero
  have hg : Guard (readState x) :=
    (guard_iff _).mp (by rw [flatten_read]; exact guard)
  rw [← flatten_read x] at nonzero ⊢
  exact weight_positive _ hg nonzero

/-- The compiled relation uses 2v indicators and 16 numerical coordinates. -/
def rows (p q : V) := (funded (graph σ f) (σ p) (σ q) weight).toRows

theorem reduction {p q : V} (h : Ports f p q) :
    (Walk (Edge f) (p,zero) (q,zero) ↔ Cycle (rows σ f p q).Step) ∧
    (Cycle (rows σ f p q).Step ↔ Nontermination (rows σ f p q).Step) := by
  have reach : Walk (graph σ f).Edge (σ p,0) (σ q,0) ↔ Walk (Edge f) (p,zero) (q,zero) := by
    simpa only [node, flatten_zero] using walk_iff σ f (p, zero) (q, zero)
  obtain ⟨lift, cycle⟩ := BudgetRows.reduction (setup σ f h)
  exact ⟨reach.symm.trans lift, cycle⟩

theorem two_successors (p q : V) {x y z a : Vec (v+v+16)}
    (hy : (rows σ f p q).Step x y) (hz : (rows σ f p q).Step x z)
    (ha : (rows σ f p q).Step x a) :
    y = z ∨ y = a ∨ z = a :=
  BudgetRows.two_successors (binary σ f) hy hz ha

end SLC.Numbering
