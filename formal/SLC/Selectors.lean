import SLC.Rows
import SLC.Budgets
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Integer edge indicators

The encoding in `integer-termination.tex`, equation `eq:edgecode`.
There are v vertices, m edges, d numerical coordinates and k guard rows.
The graph state records the vertex. Its encoded state instead selects
the outgoing edge about to be taken. This accounts for the extra
endpoint choice on a finite path.
-/

namespace SLC.Selectors

open Finset
open SLC.Budgets (Walk Cycle)

variable {m v d k : ℕ}

def hot (e : Fin m) : Vec m := fun i => if i = e then 1 else 0

def Valid (s : Vec m) : Prop := (∀ i, 0 ≤ s i) ∧ ∑ i, s i = 1

theorem hot_injective {e f : Fin m} (h : hot e = hot f) : e = f := by
  have he := congrFun h e
  by_cases eq : e = f
  · exact eq
  · simp [hot, eq] at he

/-- Integrality is used when a nonzero entry is shown to be one. -/
theorem Valid.one_hot {s : Vec m} (h : Valid s) : ∃! e, s = hot e := by
  have hne : ∑ i, s i ≠ 0 := by rw [h.2]; decide
  obtain ⟨e, he, hpos⟩ := exists_ne_zero_of_sum_ne_zero hne
  have h1 : s e = 1 := by
    have hle : s e ≤ 1 := h.2 ▸ single_le_sum (fun i _ => h.1 i) he
    have h0 := h.1 e
    omega
  have h0 : ∑ i ∈ univ.erase e, s i = 0 := by
    have hs := sum_erase_add univ s he
    rw [h.2, h1] at hs
    omega
  have hz := (sum_eq_zero_iff_of_nonneg (fun i _ => h.1 i)).mp h0
  have hs : s = hot e := by
    funext i
    by_cases hi : i = e
    · simp [hot, hi, h1]
    · simpa [hot, hi] using hz i (mem_erase.mpr ⟨hi, mem_univ i⟩)
  exact ⟨e, hs, fun _ hf => hot_injective (hf.symm.trans hs)⟩

theorem valid_hot (e : Fin m) : Valid (hot e) := by
  refine ⟨fun i => ?_, by simp [hot]⟩
  unfold hot
  split <;> decide

/-- For a subset of the edges, sum the selected entries. -/
def flow (vertex : Fin m → Fin v) (s : Vec m) (u : Fin v) : ℤ :=
  ∑ i, if vertex i = u then s i else 0

theorem flow_hot (vertex : Fin m → Fin v) (e : Fin m) (u : Fin v) :
    flow vertex (hot e) u = if vertex e = u then 1 else 0 := by
  unfold flow
  rw [sum_eq_single e]
  · simp [hot]
  · intro i _ hi
    simp [hot, hi]
  · simp

/-- The common linear part L and the guard A Y ≥ b do not depend on e. -/
structure Graph (v m d k : ℕ) where
  src : Fin m → Fin v
  dst : Fin m → Fin v
  L : Fin d → Vec d
  offset : Fin m → Vec d
  A : Fin k → Vec d
  b : Vec k

abbrev Node (v d : ℕ) := Fin v × Vec d
abbrev Point (m d : ℕ) := Vec m × Vec d

namespace Graph

variable (G : Graph v m d k)

def Guard (x : Vec d) : Prop := ∀ r, G.b r ≤ ∑ j, G.A r j * x j

def Update (e : Fin m) (x y : Vec d) : Prop :=
  G.Guard x ∧ G.Guard y ∧ ∀ i, y i = (∑ j, G.L i j * x j) + G.offset e i

def Edge (x y : Node v d) : Prop :=
  ∃ e, G.src e = x.1 ∧ G.dst e = y.1 ∧ G.Update e x.2 y.2

/-- The encoded relation uses only a conjunction of linear constraints.
The two vectors of edge indicators are part of the integer states. -/
def Encoded (x y : Point m d) : Prop :=
  Valid x.1 ∧ Valid y.1 ∧ G.Guard x.2 ∧ G.Guard y.2 ∧
  (∀ i, y.2 i = (∑ j, G.L i j * x.2 j) + ∑ e, x.1 e * G.offset e i) ∧
  (∀ u, flow G.dst x.1 u = flow G.src y.1 u)

theorem link_iff (e f : Fin m) :
    (∀ u, flow G.dst (hot e) u = flow G.src (hot f) u) ↔ G.dst e = G.src f := by
  simp only [flow_hot]
  constructor
  · intro h
    have he := h (G.src f)
    by_cases eq : G.dst e = G.src f
    · exact eq
    · simp [eq] at he
  · intro h u
    rw [h]

theorem encoded_hot (e f : Fin m) (x y : Vec d) :
    G.Encoded (hot e, x) (hot f, y) ↔ G.Update e x y ∧ G.dst e = G.src f := by
  have offset (i : Fin d) : ∑ a, hot e a * G.offset a i = G.offset e i := by
    simp [hot, ite_mul]
  simp only [Encoded, valid_hot, true_and, offset, link_iff, Update, and_assoc]

theorem encoded_iff (x y : Point m d) :
    G.Encoded x y ↔ ∃ e f, x.1 = hot e ∧ y.1 = hot f ∧
      G.Update e x.2 y.2 ∧ G.dst e = G.src f := by
  obtain ⟨s, x⟩ := x
  obtain ⟨t, y⟩ := y
  constructor
  · intro h
    obtain ⟨e, hs, _⟩ := h.1.one_hot
    obtain ⟨f, ht, _⟩ := h.2.1.one_hot
    change s = hot e at hs
    change t = hot f at ht
    subst s t
    exact ⟨e, f, rfl, rfl, (G.encoded_hot e f x y).mp h⟩
  · rintro ⟨e, f, hs, ht, h⟩
    change s = hot e at hs
    change t = hot f at ht
    subst s t
    exact (G.encoded_hot e f x y).mpr h

/-- A finite graph path can be encoded once an outgoing edge at the
last vertex is specified. No guard is required beyond that vertex. -/
theorem lift_walk {x y : Node v d} (w : Walk G.Edge x y) (f : Fin m)
    (hf : G.src f = y.1) :
    ∃ e, G.src e = x.1 ∧ Walk G.Encoded (hot e, x.2) (hot f, y.2) := by
  induction w with
  | nil => exact ⟨f, hf, .nil _⟩
  | @cons x z y step _ ih =>
    obtain ⟨e, he, hz, h⟩ := step
    obtain ⟨a, ha, path⟩ := ih hf
    exact ⟨e, he, .cons ((G.encoded_hot e a x.2 z.2).mpr ⟨h, hz.trans ha.symm⟩) path⟩

theorem project_walk {x y : Point m d} (w : Walk G.Encoded x y)
    {e f : Fin m} (he : x.1 = hot e) (hf : y.1 = hot f) :
    Walk G.Edge (G.src e, x.2) (G.src f, y.2) := by
  induction w generalizing e with
  | nil =>
    have eq := hot_injective (he.symm.trans hf)
    subst e
    exact .nil _
  | @cons x z y step _ ih =>
    obtain ⟨a, b, ha, hb, h, link⟩ := (G.encoded_iff x z).mp step
    have eq := hot_injective (he.symm.trans ha)
    subst a
    exact .cons ⟨e, rfl, link, h⟩ (ih hb hf)

/-- Repeat the first selector at the end to close a positive cycle. -/
theorem cycle_iff : Cycle G.Encoded ↔ Cycle G.Edge := by
  constructor
  · rintro ⟨x, y, step, w⟩
    obtain ⟨e, f, he, hf, h, link⟩ := (G.encoded_iff x y).mp step
    exact ⟨(G.src e, x.2), (G.src f, y.2), ⟨e, rfl, link, h⟩, G.project_walk w hf he⟩
  · rintro ⟨x, y, ⟨e, he, hy, h⟩, w⟩
    obtain ⟨f, hf, path⟩ := G.lift_walk w e he
    exact ⟨(hot e, x.2), (hot f, y.2),
      (G.encoded_hot e f x.2 y.2).mpr ⟨h, hy.trans hf.symm⟩, path⟩

/-- Infinite executions correspond with arbitrary initial states on both sides. -/
theorem nontermination_iff : Nontermination G.Encoded ↔ Nontermination G.Edge := by
  constructor
  · rintro ⟨_, x, _, run⟩
    have sel (t : ℕ) : ∃ e, (x t).1 = hot e := (run t).1.one_hot.exists
    let e t := Classical.choose (sel t)
    have he (t : ℕ) : (x t).1 = hot (e t) := Classical.choose_spec (sel t)
    let y : ℕ → Node v d := fun t => (G.src (e t), (x t).2)
    refine ⟨y 0, y, rfl, fun t => ?_⟩
    obtain ⟨a, b, ha, hb, h, link⟩ := (G.encoded_iff _ _).mp (run t)
    have ea := hot_injective (ha.symm.trans (he t))
    have eb := hot_injective (hb.symm.trans (he (t+1)))
    exact ⟨a, congrArg G.src ea, link.trans (congrArg G.src eb), h⟩
  · rintro ⟨_, y, _, run⟩
    let e t := Classical.choose (run t)
    have he (t : ℕ) : G.src (e t) = (y t).1 ∧ G.dst (e t) = (y (t+1)).1 ∧
        G.Update (e t) (y t).2 (y (t+1)).2 := Classical.choose_spec (run t)
    let x : ℕ → Point m d := fun t => (hot (e t), (y t).2)
    refine ⟨x 0, x, rfl, fun t => ?_⟩
    exact (G.encoded_hot _ _ _ _).mpr ⟨(he t).2.2, (he t).2.1.trans (he (t+1)).1.symm⟩

/-- Count edges, so parallel edges are covered too. -/
def Binary : Prop :=
  ∀ a b c, G.src a = G.src b → G.src a = G.src c → a = b ∨ a = c ∨ b = c

private theorem successor {x y z : Point m d} {e f : Fin m}
    (h : G.Encoded x y) (k : G.Encoded x z) (he : y.1 = hot e) (hf : z.1 = hot f) :
    G.src e = G.src f ∧ (e = f → y = z) := by
  obtain ⟨a, b, ha, hb, hu, link⟩ := (G.encoded_iff x y).mp h
  obtain ⟨c, d', hc, hd, hv, link'⟩ := (G.encoded_iff x z).mp k
  have eq := hot_injective (ha.symm.trans hc)
  have eb := hot_injective (hb.symm.trans he)
  have ed := hot_injective (hd.symm.trans hf)
  subst c b d'
  refine ⟨link.symm.trans link', fun ef => Prod.ext ?_ ?_⟩
  · exact he.trans ((congrArg hot ef).trans hf.symm)
  · exact funext (fun i => (hu.2.2 i).trans (hv.2.2 i).symm)

theorem two_successors (bound : G.Binary) {x y z w : Point m d}
    (hy : G.Encoded x y) (hz : G.Encoded x z) (hw : G.Encoded x w) :
    y = z ∨ y = w ∨ z = w := by
  obtain ⟨a, ha, _⟩ := hy.2.1.one_hot
  obtain ⟨b, hb, _⟩ := hz.2.1.one_hot
  obtain ⟨c, hc, _⟩ := hw.2.1.one_hot
  obtain ⟨hab, ab⟩ := G.successor hy hz ha hb
  obtain ⟨hac, ac⟩ := G.successor hy hw ha hc
  exact (bound a b c hab hac).imp ab
    (fun h => h.imp ac (G.successor hz hw hb hc).2)

end Graph

end SLC.Selectors
