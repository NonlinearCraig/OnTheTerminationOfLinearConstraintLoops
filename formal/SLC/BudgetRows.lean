import SLC.SelectorRows
import Mathlib.Algebra.BigOperators.Fin

/-!
# The two-budget reduction as a single integer relation

Given a finite graph with a common matrix, append two nonnegative
coordinates before compiling its selectors. The budget rows use the
linear form W on the original coordinates. The construction is uniform
in the graph and does not require a path or its length as input.
-/

namespace SLC.BudgetRows

open Finset
open SLC.Selectors (Graph Node hot pack unpack pack_unpack)
open SLC.Budgets (Mark State Walk Cycle)

variable {m v d k : ℕ}

def value (w x : Vec d) : ℤ := ∑ i, w i * x i

/-- Structural requirements on the original graph. In the direct
reduction the two endpoints have zero simulation coordinates, and a
departure from P includes the preparation before any arrival at Q. -/
structure Setup (G : Graph v m d k) (p q : Fin v) (w : Vec d) : Prop where
  distinct : p ≠ q
  positive : ∀ x, G.Guard x → x ≠ 0 → 0 < value w x
  waitP : G.Edge (p, 0) (p, 0)
  waitQ : G.Edge (q, 0) (q, 0)
  back : G.Edge (q, 0) (p, 0)
  noShortcut : ¬ G.Edge (p, 0) (q, 0)

private def mark (p q a : Fin v) : Mark :=
  if a = p then .P else if a = q then .Q else .other

private def pair (a b : ℤ) : Vec 2 := fun i => if i = 0 then a else b

private def bonus (p q a : Fin v) (j : Mark) : ℤ :=
  -1 + (if mark p q a = j then 3 else 0)

/-- The last two rows of the new common matrix carry -3W and the
identity on the budgets. Only the additive offset uses the source vertex. -/
def funded (G : Graph v m d k) (p q : Fin v) (w : Vec d) :
    Graph v m (d+2) (k+2) where
  src := G.src
  dst := G.dst
  L := Fin.append (fun i => Fin.append (G.L i) (0 : Vec 2))
    (fun j => Fin.append (fun t => -3 * w t) (hot j))
  offset e := Fin.append (G.offset e)
    (pair (bonus p q (G.src e) .P) (bonus p q (G.src e) .Q))
  A := Fin.append (fun i => Fin.append (G.A i) (0 : Vec 2))
    (fun j => Fin.append (0 : Vec d) (hot j))
  b := Fin.append G.b (0 : Vec 2)

private def bundle (x : State (Node v d)) : Node v (d+2) :=
  (x.base.1, Fin.append x.base.2 (pair x.u x.v))

private def splitState (x : Node v (d+2)) : State (Node v d) :=
  ⟨(x.1, (unpack x.2).1), (unpack x.2).2 0, (unpack x.2).2 1⟩

private theorem bundle_split (x : Node v (d+2)) : bundle (splitState x) = x := by
  have eta (z : Vec 2) : pair (z 0) (z 1) = z := by
    funext i
    exact (Fin.forall_fin_two (p := fun i => pair (z 0) (z 1) i = z i)).mpr ⟨rfl, rfl⟩ i
  change (x.1, Fin.append (unpack x.2).1 (pair ((unpack x.2).2 0) ((unpack x.2).2 1))) = x
  rw [eta]
  exact Prod.ext rfl (pack_unpack x.2)

private theorem dot_append (a x : Vec d) (b y : Vec 2) :
    (∑ i, Fin.append a b i * Fin.append x y i) =
      (∑ i, a i * x i) + ∑ j, b j * y j := by
  rw [Fin.sum_univ_add (a := d) (b := 2)]
  simp only [Fin.append_left, Fin.append_right]

private theorem dot_hot (i : Fin 2) (z : Vec 2) :
    (∑ j, hot i j * z j) = z i := by
  simp [hot, ite_mul]

private theorem dot_weight (w x : Vec d) :
    (∑ i, -3 * w i * x i) = -3 * value w x := by
  simp only [value, mul_sum, mul_assoc]

variable (G : Graph v m d k) (p q : Fin v) (w : Vec d)

private theorem guard_iff (x : State (Node v d)) :
    (funded G p q w).Guard (bundle x).2 ↔ G.Guard x.base.2 ∧ 0 ≤ x.u ∧ 0 ≤ x.v := by
  unfold Graph.Guard
  rw [Fin.forall_fin_add]
  simp only [funded, bundle, Fin.append_left, Fin.append_right, dot_append, Pi.zero_apply,
    zero_mul, sum_const_zero, add_zero, zero_add, dot_hot, Fin.forall_fin_two]
  rfl

private theorem update_iff (e : Fin m) (x y : State (Node v d)) :
    (funded G p q w).Update e (bundle x).2 (bundle y).2 ↔
    G.Update e x.base.2 y.base.2 ∧ 0 ≤ x.u ∧ 0 ≤ x.v ∧ 0 ≤ y.u ∧ 0 ≤ y.v ∧
    y.u = -3 * value w x.base.2 + x.u + bonus p q (G.src e) .P ∧
    y.v = -3 * value w x.base.2 + x.v + bonus p q (G.src e) .Q := by
  rw [Graph.Update, guard_iff, guard_iff, Fin.forall_fin_add]
  simp only [funded, bundle, Fin.append_left, Fin.append_right, dot_append, Pi.zero_apply,
    zero_mul, sum_const_zero, add_zero, dot_hot, dot_weight, Fin.forall_fin_two]
  exact ⟨fun ⟨⟨g, a, b⟩, ⟨h, c, d'⟩, f, t⟩ => ⟨⟨g, h, f⟩, a, b, c, d', t⟩,
         fun ⟨⟨g, h, f⟩, a, b, c, d', t⟩ => ⟨⟨g, a, b⟩, ⟨h, c, d'⟩, f, t⟩⟩


/- Extend the weight off the guarded domain to keep the abstract graph's
zero-weight states unique. Its value there is never read by a valid edge.
The concrete matrix above always uses the original linear form. -/
private def base : Budgets.Graph (Node v d) where
  edge := G.Edge
  mark x := mark p q x.1
  weight x := if x.2 = 0 then 0 else max 1 (value w x.2).toNat

private theorem base_zero (x : Node v d) :
    (base G p q w).weight x = 0 ↔ x.2 = 0 := by
  by_cases hx : x.2 = 0
  · simp [base, hx]
  · simp [base, hx]

variable {G p q w}

private theorem endpoints (h : Setup G p q w) :
    Budgets.Endpoints (base G p q w) (p,0) (q,0) := by
  refine ⟨?_, ?_, h.waitP, h.waitQ, h.back, h.noShortcut⟩
  · rintro ⟨a, x⟩
    rw [Budgets.Graph.Exact, base_zero]
    by_cases ha : a = p <;> by_cases hb : a = q <;> simp [base, mark, ha, hb]
  · rintro ⟨a, x⟩
    rw [Budgets.Graph.Exact, base_zero]
    by_cases ha : a = p
    · simp [base, mark, ha, h.distinct]
    · by_cases hb : a = q <;> simp [base, mark, ha, hb, h.distinct.symm]

private theorem base_weight (h : Setup G p q w) (x : Node v d) (hx : G.Guard x.2) :
    ((base G p q w).weight x : ℤ) = value w x.2 := by
  by_cases he : x.2 = 0
  · simp [base, he, value]
  · have hw := h.positive _ hx he
    simp only [base, if_neg he]
    omega

private theorem delta_iff (h : Setup G p q w) (x : Node v d) (hx : G.Guard x.2)
    (a b : ℤ) (j : Mark) :
    b = -3 * value w x.2 + a + bonus p q x.1 j ↔
    b = a + (base G p q w).delta j x := by
  rw [Budgets.Graph.delta, base_weight h x hx]
  change _ ↔ b = a + (bonus p q x.1 j - 3 * value w x.2)
  omega

private theorem step_iff (h : Setup G p q w) (x y : State (Node v d)) :
    (funded G p q w).Edge (bundle x) (bundle y) ↔ (base G p q w).Step x y := by
  constructor
  · rintro ⟨e, hs, hd, update⟩
    change G.src e = x.base.1 at hs
    obtain ⟨hu, a, b, c, d', du, dv⟩ := (update_iff G p q w e x y).mp update
    rw [hs, delta_iff h x.base hu.1] at du dv
    exact ⟨⟨e, hs, hd, hu⟩, a, b, c, d', du, dv⟩
  · rintro ⟨⟨e, hs, hd, hu⟩, a, b, c, d', du, dv⟩
    refine ⟨e, hs, hd, (update_iff G p q w e x y).mpr ?_⟩
    rw [hs, delta_iff h x.base hu.1, delta_iff h x.base hu.1]
    exact ⟨hu, a, b, c, d', du, dv⟩

/-- Construct a cycle of the final integer inequalities. The given
walk is in the original graph, without budgets or selectors. -/
theorem cycle_of_path (h : Setup G p q w) (path : Walk G.Edge (p,0) (q,0)) :
    Cycle (funded G p q w).toRows.Step := by
  have lift {x y} (r : Walk (base G p q w).Step x y) :
      Walk (funded G p q w).Edge (bundle x) (bundle y) := by
    induction r with
    | nil => exact .nil _
    | cons step _ ih => exact .cons ((step_iff h _ _).mpr step) ih
  obtain ⟨x, y, step, walk⟩ := Budgets.cycle_of_path (endpoints h) path
  exact (funded G p q w).rows_cycle_iff.mpr
    ⟨bundle x, bundle y, (step_iff h x y).mpr step, lift walk⟩

/-- Project any infinite integer execution back to an exact segment. -/
theorem path_of_run (h : Setup G p q w) (run : Nontermination (funded G p q w).toRows.Step) :
    Walk G.Edge (p,0) (q,0) := by
  obtain ⟨_, x, _, hx⟩ := (funded G p q w).rows_nontermination_iff.mp run
  apply Budgets.path_of_infinite (endpoints h)
  refine ⟨fun t => splitState (x t), fun t => (step_iff h _ _).mp ?_⟩
  rw [bundle_split, bundle_split]
  exact hx t

/-- The endpoint-to-loop part of Theorem 6. No computational model
or halting predicate enters the hypotheses. -/
theorem reduction (h : Setup G p q w) :
    (Walk G.Edge (p,0) (q,0) ↔ Cycle (funded G p q w).toRows.Step) ∧
    (Cycle (funded G p q w).toRows.Step ↔ Nontermination (funded G p q w).toRows.Step) := by
  have repeatCycle (c : Cycle (funded G p q w).toRows.Step) :
      Nontermination (funded G p q w).toRows.Step := by
    obtain ⟨x, hx⟩ := c.infinite
    exact ⟨x 0, x, rfl, hx⟩
  exact ⟨⟨cycle_of_path h, fun c => path_of_run h (repeatCycle c)⟩,
         ⟨repeatCycle, fun r => cycle_of_path h (path_of_run h r)⟩⟩

/-- The final integer relation has at most two successors whenever
the input graph has at most two outgoing edges per vertex. -/
theorem two_successors (bound : G.Binary) {x y z a : Vec (m+(d+2))}
    (hy : (funded G p q w).toRows.Step x y) (hz : (funded G p q w).toRows.Step x z)
    (ha : (funded G p q w).toRows.Step x a) :
    y = z ∨ y = a ∨ z = a :=
  (funded G p q w).rows_two_successors bound hy hz ha

end SLC.BudgetRows
