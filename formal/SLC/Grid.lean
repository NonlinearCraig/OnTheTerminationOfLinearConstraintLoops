import SLC.Selectors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Extra properties in Theorem 9. We use the entire edge-indicator graph,
including edges outside the three distinguished loops. The additional
coordinate w and the source-only inequality c-a ≤ p w are explicit.

A point on the grid with denominator q is represented by its integer
numerators. Every row is multiplied by q. At q = 1 the selector part
reduces to `Selectors.Graph.Encoded`.
-/

namespace SLC.Grid
open Finset SLC.Selectors
open SLC.Budgets (Walk Cycle)

variable {v m d k : ℕ}

structure System (v m d k : ℕ) where
  G : Graph v m d k
  sign : Fin m → ℤ
  p : ℕ
  c : Fin d
  a : Fin d

abbrev State (m d : ℕ) := Point m d × ℤ

namespace System

variable (S : System v m d k)

def RowsAt (q : ℕ) (x : Point m d) : Prop :=
  (∀ i, 0 ≤ x.1 i) ∧ ∑ i, x.1 i = (q : ℤ) ∧
    ∀ r, (q : ℤ) * S.G.b r ≤ ∑ j, S.G.A r j * x.2 j

def label (s : Vec m) : ℤ := ∑ e, s e * S.sign e

def Step (q : ℕ) (x y : State m d) : Prop :=
  S.RowsAt q x.1 ∧ S.RowsAt q y.1 ∧
  (∀ i, y.1.2 i = (∑ j, S.G.L i j * x.1.2 j) + ∑ e, x.1.1 e * S.G.offset e i) ∧
  (∀ u, flow S.G.dst x.1.1 u = flow S.G.src y.1.1 u) ∧
  x.2 = S.label x.1.1 ∧ y.2 = S.label y.1.1 ∧ x.1.2 S.c - x.1.2 S.a ≤ S.p * x.2

theorem integer_step (x y : State m d) :
    S.Step 1 x y ↔ S.G.Encoded x.1 y.1 ∧
      x.2 = S.label x.1.1 ∧ y.2 = S.label y.1.1 ∧ x.1.2 S.c - x.1.2 S.a ≤ S.p * x.2 := by
  simp only [Step, RowsAt, Nat.cast_one, one_mul, Graph.Encoded, Valid, Graph.Guard]
  exact ⟨fun ⟨⟨e,f,g⟩, ⟨h,i,j⟩, l,n,a⟩ => ⟨⟨⟨e,f⟩, ⟨h,i⟩, g,j,l,n⟩, a⟩,
    fun ⟨⟨⟨e,f⟩, ⟨h,i⟩, g,j,l,n⟩, a⟩ => ⟨⟨e,f,g⟩, ⟨h,i,j⟩, l,n,a⟩⟩

theorem two_successors (hb : S.G.Binary) {x y z w : State m d}
    (hy : S.Step 1 x y) (hz : S.Step 1 x z) (hw : S.Step 1 x w) :
    y = z ∨ y = w ∨ z = w := by
  rw [integer_step] at hy hz hw
  have lift {u t : State m d} (hu : u.2 = S.label u.1.1) (ht : t.2 = S.label t.1.1)
      (eq : u.1 = t.1) : u = t :=
    Prod.ext eq (by rw [hu, ht, eq])
  exact (S.G.two_successors hb hy.1 hz.1 hw.1).imp
    (lift hy.2.2.1 hz.2.2.1)
    (fun h => h.imp (lift hy.2.2.1 hw.2.2.1) (lift hz.2.2.1 hw.2.2.1))

end System

/-- The wait at P, the two new edges, and the indices of the budgets. -/
structure Ports (m d : ℕ) where
  P : Fin m
  R : Fin m
  T : Fin m
  first : Fin d
  second : Fin d
  different : first ≠ second

def Ports.cash (a : Ports m d) (u v : ℤ) : Vec d :=
  fun i => if i = a.first then u else if i = a.second then v else 0

/-- Hypotheses to discharge for the numerical rows of the reduction.
The common linear part acts identically on pure budget vectors. -/
structure Loops (S : System v m d k) (b : Ports m d) : Prop where
  wait : S.G.dst b.P = S.G.src b.P
  left : S.G.dst b.R = S.G.src b.R
  right : S.G.dst b.T = S.G.src b.T
  signs : S.sign b.P = 1 ∧ S.sign b.R = 1 ∧ S.sign b.T = 1
  delta : S.G.offset b.P = b.cash 2 (-1)
  opposite : S.G.offset b.R = -S.G.offset b.P
  twice : ∀ i, S.G.offset b.T i = -2 * S.G.offset b.P i
  admissible : ∀ u w, 0 ≤ u → 0 ≤ w → S.G.Guard (b.cash u w)
  linear : ∀ u w i, (∑ j, S.G.L i j * b.cash u w j) = b.cash u w i
  equal : ∀ u w, b.cash u w S.c = b.cash u w S.a

theorem decompose (q : ℕ) (hq : 2 ≤ q) : ∃ u v : ℕ, q = 2*u + 3*v := by
  by_cases he : q % 2 = 0
  · exact ⟨q / 2, 0, by omega⟩
  · exact ⟨(q - 3) / 2, 1, by omega⟩

def blend (b : Ports m d) (u v : ℕ) : Vec m :=
  fun i => ((u : ℤ) + 2*v) * hot b.P i + u * hot b.R i + v * hot b.T i

private lemma blend_dot (b : Ports m d) (u v : ℕ) (f : Fin m → ℤ) :
    (∑ i, blend b u v i * f i) =
      ((u : ℤ) + 2*v) * f b.P + u * f b.R + v * f b.T := by
  simp only [blend, add_mul, mul_assoc, sum_add_distrib, ← mul_sum]
  simp [hot, ite_mul]

private lemma blend_flow (b : Ports m d) (u v : ℕ) (f : Fin m → Fin k) (w : Fin k) :
    flow f (blend b u v) w =
      ((u : ℤ) + 2*v) * (if f b.P = w then 1 else 0) +
        u * (if f b.R = w then 1 else 0) + v * (if f b.T = w then 1 else 0) := by
  simpa only [flow, mul_ite, mul_one, mul_zero] using
    blend_dot b u v (fun i => if f i = w then 1 else 0)

variable {S : System v m d k} {b : Ports m d}

namespace Loops

theorem fixed_grid (h : Loops S b) (q : ℕ) (hq : 2 ≤ q) :
    ∃ x : State m d, S.Step q x x ∧ x.1.2 = 0 ∧ x.2 = q := by
  obtain ⟨u, w, he⟩ := decompose q hq
  have hq' : (q : ℤ) = 2*(u : ℤ) + 3*w := by exact_mod_cast he
  let s := blend b u w
  have hl : S.label s = q := by
    unfold System.label s
    rw [blend_dot, h.signs.1, h.signs.2.1, h.signs.2.2]
    linarith only [hq']
  have hr : S.RowsAt q (s, 0) := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hn (e : Fin m) := (valid_hot e).1 i
      change 0 ≤ ((u : ℤ) + 2*w) * hot b.P i + u * hot b.R i + w * hot b.T i
      exact add_nonneg (add_nonneg (mul_nonneg (by omega) (hn _))
        (mul_nonneg (Nat.cast_nonneg _) (hn _))) (mul_nonneg (Nat.cast_nonneg _) (hn _))
    · have ht := blend_dot b u w (fun _ => 1)
      simp only [mul_one] at ht
      change (∑ i, blend b u w i) = (q : ℤ)
      linarith only [hq', ht]
    · intro r
      have hc : b.cash 0 0 = 0 := by funext i; simp [Ports.cash]
      have hg := h.admissible 0 0 le_rfl le_rfl r
      rw [hc] at hg
      simp only [Pi.zero_apply, mul_zero, sum_const_zero] at hg
      simpa using mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℤ) q) hg
  refine ⟨((s,0),q), ⟨hr, hr, ?_, ?_, hl.symm, hl.symm, ?_⟩, rfl, rfl⟩
  · intro i
    have ht := blend_dot b u w (fun e => S.G.offset e i)
    rw [h.opposite, Pi.neg_apply, h.twice] at ht
    change (0 : Vec d) i = (∑ j, S.G.L i j * (0 : Vec d) j) +
      ∑ e, blend b u w e * S.G.offset e i
    rw [ht]
    simp only [Pi.zero_apply, mul_zero, sum_const_zero]
    ring
  · intro i
    change flow S.G.dst (blend b u w) i = flow S.G.src (blend b u w) i
    rw [blend_flow, blend_flow, h.wait, h.left, h.right]
  · exact (sub_self _).le.trans (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))


def atEdge (b : Ports m d) (e : Fin m) (u w : ℤ) : State m d :=
  ((hot e, b.cash u w), 1)

private lemma on_loop (h : Loops S b) (e : Fin m) (he : S.G.dst e = S.G.src e)
    (hs : S.sign e = 1) (u w r t : ℤ) (hu : 0 ≤ u) (hw : 0 ≤ w)
    (hr : 0 ≤ r) (ht : 0 ≤ t) (step : ∀ i, b.cash r t i = b.cash u w i + S.G.offset e i) :
    S.Step 1 (atEdge b e u w) (atEdge b e r t) := by
  have hl : S.label (hot e) = 1 := by simp [System.label, hot, ite_mul, hs]
  rw [S.integer_step]
  refine ⟨(S.G.encoded_hot e e _ _).mpr
    ⟨⟨h.admissible _ _ hu hw, h.admissible _ _ hr ht, ?_⟩, he⟩, hl.symm, hl.symm, ?_⟩
  · intro i
    rw [h.linear, step]
  · simp [atEdge, h.equal]

theorem wait_step (h : Loops S b) (u w : ℤ) (hu : 0 ≤ u) (hw : 1 ≤ w) :
    S.Step 1 (atEdge b b.P u w) (atEdge b b.P (u + 2) (w - 1)) := by
  apply h.on_loop b.P h.wait h.signs.1 _ _ _ _ hu (by omega) (by omega) (by omega)
  intro i
  rw [h.delta]
  by_cases hf : i = b.first
  · simp [Ports.cash, hf]
  by_cases hs : i = b.second <;> simp [Ports.cash, hf, hs, b.different.symm, sub_eq_add_neg]

/-- Opposite full displacements. The selectors of the two edges are
different but remain unchanged during their respective transitions. -/
theorem opposite_steps (h : Loops S b) :
    ∃ x y z w : State m d, S.Step 1 x y ∧ S.Step 1 z w ∧
      y - x = -(w - z) ∧ y ≠ x := by
  have hr : S.Step 1 (atEdge b b.R 2 0) (atEdge b b.R 0 1) := by
    apply h.on_loop b.R h.left h.signs.2.1 _ _ _ _
      (by decide) (by decide) (by decide) (by decide)
    intro i
    rw [h.opposite, h.delta, Pi.neg_apply]
    by_cases hf : i = b.first
    · simp [Ports.cash, hf]
    by_cases hs : i = b.second <;> simp [Ports.cash, hf, hs, b.different.symm]
  refine ⟨_, _, _, _, h.wait_step 0 1 le_rfl le_rfl, hr, ?_, ?_⟩
  · rw [neg_sub]
    simp [atEdge]
  · intro he
    have ht := congrArg (fun x : State m d => x.1.2 b.first) he
    simp [atEdge, Ports.cash] at ht

/-- Arbitrarily long finite waits use a fresh starting balance for each
required length. The final selector is still the wait at P. -/
theorem arbitrary_lengths (h : Loops S b) (n : ℕ) : ∃ x, PathFrom (S.Step 1) x n := by
  let path (t : ℕ) := atEdge b b.P (2*t) ((n : ℤ) - t)
  refine ⟨path 0, path, rfl, ?_⟩
  intro t ht
  unfold path
  rw [show 2 * ((t+1 : ℕ) : ℤ) = 2 * (t : ℤ) + 2 by omega,
    show (n : ℤ) - ((t+1 : ℕ) : ℤ) = n - (t : ℤ) - 1 by omega]
  exact h.wait_step _ _ (by omega) (by omega)

end Loops

/-- The vertex R is isolated in the graph. The first budget is guarded
and its common linear update, before the offset, never increases it.
For the schedule in §3 the common term is U₁ − 3 W. -/
structure Isolated (S : System v m d k) (b : Ports m d) : Prop where
  src : ∀ e, S.G.src e = S.G.src b.R ↔ e = b.R ∨ e = b.T
  dst : ∀ e, S.G.dst e = S.G.src b.R ↔ e = b.R ∨ e = b.T
  guard : ∀ x, S.G.Guard x → 0 ≤ x b.first
  linear : ∀ x, S.G.Guard x → (∑ j, S.G.L b.first j * x j) ≤ x b.first

def AtR (b : Ports m d) (x : State m d) : Prop := x.1.1 = hot b.R ∨ x.1.1 = hot b.T

/-- The original component, viewed as the restriction excluding R. -/
def main (S : System v m d k) (b : Ports m d) (x y : State m d) : Prop :=
  S.Step 1 x y ∧ ¬AtR b x ∧ ¬AtR b y

namespace Isolated

private lemma at_iff {x : State m d} {e : Fin m} (he : x.1.1 = hot e) :
    AtR b x ↔ e = b.R ∨ e = b.T := by
  unfold AtR
  rw [he]
  exact ⟨fun h => h.imp hot_injective hot_injective,
    fun h => h.imp (congrArg hot) (congrArg hot)⟩

lemma preserved (hi : Isolated S b) {x y : State m d} (step : S.Step 1 x y) :
    AtR b x ↔ AtR b y := by
  obtain ⟨e, f, he, hf, _, link⟩ :=
    (S.G.encoded_iff _ _).mp ((S.integer_step _ _).mp step).1
  rw [at_iff he, at_iff hf, ← hi.dst, ← hi.src, link]

lemma drops (hi : Isolated S b) (h : Loops S b) {x y : State m d} (step : S.Step 1 x y)
    (hx : AtR b x) : 0 ≤ x.1.2 b.first ∧ y.1.2 b.first ≤ x.1.2 b.first - 2 := by
  obtain ⟨e, _, he, _, hu, _⟩ :=
    (S.G.encoded_iff _ _).mp ((S.integer_step _ _).mp step).1
  refine ⟨hi.guard _ hu.1, ?_⟩
  have hd : S.G.offset e b.first ≤ -2 := by
    rcases (at_iff he).mp hx with rfl | rfl
    · rw [h.opposite, h.delta]
      simp [Ports.cash]
    · rw [h.twice, h.delta]
      simp [Ports.cash]
  rw [hu.2.2]
  have hl := hi.linear _ hu.1
  omega

private lemma avoids (hi : Isolated S b) (h : Loops S b)
    {x : ℕ → State m d} (run : ∀ i, S.Step 1 (x i) (x (i + 1))) (t : ℕ) :
    ¬AtR b (x t) := by
  intro hx
  have fall (j : ℕ) : AtR b (x (t+j)) ∧
      (x (t+j)).1.2 b.first ≤ (x t).1.2 b.first - 2 * j := by
    induction j with
    | zero => simp [hx]
    | succ j ih =>
      exact ⟨(hi.preserved (run (t+j))).mp ih.1,
        by have := (hi.drops h (run (t+j)) ih.1).2; rw [← Nat.add_assoc]; omega⟩
  let N := ((x t).1.2 b.first).toNat + 1
  have hN := fall N
  have := (hi.drops h (run (t+N)) hN.1).1
  unfold N at *
  omega

/-- All states of an infinite integer path belong to the original component. -/
theorem nontermination_iff (hi : Isolated S b) (h : Loops S b) :
    Nontermination (S.Step 1) ↔ Nontermination (main S b) := by
  constructor
  · rintro ⟨z, x, h0, run⟩
    exact ⟨z, x, h0, fun t => ⟨run t, hi.avoids h run t, hi.avoids h run (t+1)⟩⟩
  · rintro ⟨z, x, h0, run⟩
    exact ⟨z, x, h0, fun t => (run t).1⟩

private lemma walk_fall (hi : Isolated S b) (h : Loops S b) {x y : State m d}
    (w : Walk (S.Step 1) x y) (hx : AtR b x) : y.1.2 b.first ≤ x.1.2 b.first := by
  induction w with
  | nil => exact le_rfl
  | cons e _ ih =>
    have := ih ((hi.preserved e).mp hx)
    have := (hi.drops h e hx).2
    omega

private lemma walk_main (hi : Isolated S b) {x y : State m d}
    (w : Walk (S.Step 1) x y) (hx : ¬AtR b x) : Walk (main S b) x y := by
  induction w with
  | nil => exact .nil _
  | cons e _ ih =>
    have hy := mt (hi.preserved e).mpr hx
    exact .cons ⟨e, hx, hy⟩ (ih hy)

/-- Positive-length integer cycles are also unchanged. -/
theorem cycle_iff (hi : Isolated S b) (h : Loops S b) :
    Cycle (S.Step 1) ↔ Cycle (main S b) := by
  constructor
  · rintro ⟨x, y, step, w⟩
    have hx : ¬AtR b x := by
      intro hx
      have hf := hi.walk_fall h w ((hi.preserved step).mp hx)
      have hd := (hi.drops h step hx).2
      omega
    have hy := mt (hi.preserved step).mpr hx
    exact ⟨x, y, ⟨step, hx, hy⟩, hi.walk_main w hy⟩
  · have lift {x y} (w : Walk (main S b) x y) : Walk (S.Step 1) x y := by
      induction w with
      | nil => exact .nil _
      | cons e _ ih => exact .cons e.1 ih
    rintro ⟨x, y, step, w⟩
    exact ⟨x, y, step.1, lift w⟩

end Isolated

end SLC.Grid
