import SLC.Grid
import SLC.SelectorRows

/-!
The signed selector construction of Theorem 9 as a fixed-size family of
integer rows. The first coordinate is w. The first inequality is the only
one in which the program number appears. Clearing a common denominator q
changes the right-hand side to q times its original value.
-/

namespace SLC.Grid

open Finset SLC.Selectors
open SLC.Budgets (Walk Cycle)

variable {m d v k r t n : ℕ}

def encode (x : State m d) : Vec (m+d+1) := Fin.cons x.2 (pack x.1)

def decode (x : Vec (m+d+1)) : State m d := (unpack (Fin.tail x), x 0)

@[simp] theorem decode_encode (x : State m d) : decode (encode x) = x := by
  simp [encode, decode]

@[simp] theorem encode_decode (x : Vec (m+d+1)) : encode (decode x) = x := by
  simp [encode, decode]

theorem decode_add (x y : Vec (m+d+1)) : decode (m := m) (x+y) = decode x + decode y := rfl

/-- For positive q, x and y stand for x/q and y/q on the same grid. -/
def OnGrid (P : Rows n r) (q : ℕ) (x y : Vec n) : Prop :=
  ∀ i, (q : ℤ) * P.rhs i ≤ P.lhs i (x,y)

private def both (P : Rows n r) (Q : Rows n t) : Rows n (r+t) :=
  ⟨Fin.append P.lhs Q.lhs, Fin.append P.rhs Q.rhs⟩

private lemma both_iff (P : Rows n r) (Q : Rows n t) (q : ℕ) (x y : Vec n) :
    OnGrid (both P Q) q x y ↔ OnGrid P q x y ∧ OnGrid Q q x y := by
  unfold OnGrid
  rw [Fin.forall_fin_add]
  simp only [both, Fin.append_left, Fin.append_right]

private def exactRows (P : Rows n r) : Rows n (r+r) :=
  both P ⟨fun i => -P.lhs i, fun i => -P.rhs i⟩

private lemma exactRows_iff (P : Rows n r) (q : ℕ) (x y : Vec n) :
    OnGrid (exactRows P) q x y ↔ ∀ i, P.lhs i (x,y) = (q : ℤ) * P.rhs i := by
  rw [exactRows, both_iff]
  simp only [OnGrid, AddMonoidHom.neg_apply, mul_neg, neg_le_neg_iff]
  exact ⟨fun ⟨h, g⟩ i => le_antisymm (g i) (h i),
    fun e => ⟨fun i => (e i).ge, fun i => (e i).le⟩⟩

private def reverseRows (P : Rows n r) : Rows n r :=
  ⟨fun i => (P.lhs i).comp (AddMonoidHom.mk' Prod.swap Prod.swap_add), P.rhs⟩

private lemma reverseRows_iff (P : Rows n r) (q : ℕ) (x y : Vec n) :
    OnGrid (reverseRows P) q x y ↔ OnGrid P q y x := Iff.rfl

private lemma flow_add (f : Fin m → Fin v) (a b : Vec m) (u : Fin v) :
    flow f (a+b) u = flow f a u + flow f b u := by
  unfold flow
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases eq : f i = u <;> simp [eq]

namespace System

variable (S : System v m d k)

private def positive (m d : ℕ) : Rows (m+d+1) m :=
  ⟨fun i => AddMonoidHom.mk' (fun z => (decode (m := m) z.1).1.1 i)
    (by intro x y; rfl), fun _ => 0⟩

private def mass (m d : ℕ) : Rows (m+d+1) 1 :=
  ⟨fun _ => AddMonoidHom.mk' (fun z => ∑ e, (decode (m := m) z.1).1.1 e)
    (by intro x y; simp only [Prod.fst_add, decode_add, Pi.add_apply, sum_add_distrib]),
    fun _ => 1⟩

private def signRow : Rows (m+d+1) 1 :=
  ⟨fun _ => AddMonoidHom.mk' (fun z =>
    (decode (m := m) z.1).2 - S.label (decode (m := m) z.1).1.1)
    (by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, decode_add, label, Pi.add_apply,
        add_mul, sum_add_distrib]
      omega), fun _ => 0⟩

private def guards : Rows (m+d+1) k :=
  ⟨fun i => AddMonoidHom.mk' (fun z => ∑ j, S.G.A i j * (decode (m := m) z.1).1.2 j)
    (by intro x y; simp only [Prod.fst_add, Prod.snd_add, decode_add, Pi.add_apply,
      mul_add, sum_add_distrib]), S.G.b⟩

private def side : Rows (m+d+1) (m+2+k+2) :=
  both (both (both (positive m d) (exactRows (mass m d))) S.guards) (exactRows S.signRow)

private lemma side_iff (q : ℕ) (x y : Vec (m+d+1)) :
    OnGrid S.side q x y ↔ S.RowsAt q (decode x).1 ∧ (decode x).2 = S.label (decode x).1.1 := by
  rw [side, both_iff, both_iff, both_iff, exactRows_iff, exactRows_iff,
    Fin.forall_fin_one, Fin.forall_fin_one]
  change ((((∀ i, (q : ℤ)*0 ≤ (decode (m := m) x).1.1 i) ∧
    (∑ i, (decode (m := m) x).1.1 i) = (q : ℤ)*1) ∧ _) ∧
    (decode (m := m) x).2 - S.label (decode (m := m) x).1.1 = (q : ℤ)*0) ↔ _
  simp only [RowsAt, mul_zero, mul_one, sub_eq_zero, and_assoc]
  rfl

private def dynamics : Rows (m+d+1) d :=
  ⟨fun i => AddMonoidHom.mk' (fun z =>
    (decode (m := m) z.2).1.2 i - ((∑ j, S.G.L i j * (decode (m := m) z.1).1.2 j) +
      ∑ e, (decode (m := m) z.1).1.1 e * S.G.offset e i))
    (by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, decode_add, Pi.add_apply,
        mul_add, add_mul, sum_add_distrib]
      omega), fun _ => 0⟩

private def links : Rows (m+d+1) v :=
  ⟨fun u => AddMonoidHom.mk' (fun z =>
    flow S.G.dst (decode (m := m) z.1).1.1 u - flow S.G.src (decode (m := m) z.2).1.1 u)
    (by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, decode_add, flow_add]
      omega), fun _ => 0⟩

private def load : Vec (m+d+1) × Vec (m+d+1) →+ ℤ :=
  AddMonoidHom.mk' (fun z => (S.p : ℤ) * z.1 0 -
    ((decode (m := m) z.1).1.2 S.c - (decode (m := m) z.1).1.2 S.a))
    (by
      intro x y
      simp only [Prod.fst_add, Prod.snd_add, decode_add, Pi.add_apply, mul_add]
      omega)

abbrev count (v m d k : ℕ) := (m+2+k+2 + (m+2+k+2)) + (d+d + (v+v))

private def core : Rows (m+d+1) (count v m d k) :=
  both (both S.side (reverseRows S.side)) (both (exactRows S.dynamics) (exactRows S.links))

/-- One source inequality in addition to the unsigned selector rows and
the two equalities defining w at both endpoints. -/
def compile : Rows (m+d+1) (count v m d k + 1) :=
  ⟨Fin.cons S.load S.core.lhs, Fin.cons 0 S.core.rhs⟩

theorem compile_iff (q : ℕ) (x y : Vec (m+d+1)) :
    OnGrid S.compile q x y ↔ S.Step q (decode x) (decode y) := by
  have top : OnGrid S.compile q x y ↔ 0 ≤ S.load (x,y) ∧ OnGrid S.core q x y := by
    unfold OnGrid
    rw [Fin.forall_fin_succ]
    simp only [compile, Fin.cons_zero, Fin.cons_succ, mul_zero]
  rw [top, core, both_iff, both_iff, reverseRows_iff, side_iff, side_iff,
    both_iff, exactRows_iff, exactRows_iff]
  let X := decode (m := m) x
  let Y := decode (m := m) y
  change (0 ≤ (S.p : ℤ) * X.2 - (X.1.2 S.c - X.1.2 S.a) ∧ _ ∧
    (∀ i, Y.1.2 i - ((∑ j, S.G.L i j * X.1.2 j) +
      ∑ e, X.1.1 e * S.G.offset e i) = (q : ℤ)*0) ∧
    (∀ u, flow S.G.dst X.1.1 u - flow S.G.src Y.1.1 u = (q : ℤ)*0)) ↔ S.Step q X Y
  simp only [sub_nonneg, mul_zero, sub_eq_zero, Step]
  exact ⟨fun ⟨l, ⟨⟨a,b⟩, c,d⟩, e,f⟩ => ⟨a,c,e,f,b,d,l⟩,
    fun ⟨a,c,e,f,b,d,l⟩ => ⟨l, ⟨⟨a,b⟩, c,d⟩, e,f⟩⟩

theorem integer_iff (x y : Vec (m+d+1)) :
    S.compile.Step x y ↔ S.Step 1 (decode x) (decode y) := by
  simpa only [OnGrid, Nat.cast_one, one_mul, Rows.Step] using S.compile_iff 1 x y

def withCode (p : ℕ) : System v m d k := { S with p }

/-- As a function of p, the only change is p times source coordinate 0
in row 0. Every right-hand side stays fixed. -/
theorem one_entry (p : ℕ) :
    (S.withCode p).compile.rhs = (S.withCode 0).compile.rhs ∧
    ∀ i (x y : Vec (m+d+1)),
      (S.withCode p).compile.lhs i (x,y) = (S.withCode 0).compile.lhs i (x,y) +
        (if i = 0 then (p : ℤ) * x 0 else 0) := by
  refine ⟨rfl, ?_⟩
  intro i x y
  cases i using Fin.cases with
  | zero =>
    rw [if_pos rfl]
    let z := (decode (m := m) x).1.2 S.c - (decode (m := m) x).1.2 S.a
    change (p : ℤ) * x 0 - z = ((0 : ℕ) : ℤ) * x 0 - z + (p : ℤ) * x 0
    ring
  | succ i =>
    rw [if_neg (Fin.succ_ne_zero i), add_zero]
    simp only [compile, Fin.cons_succ]
    rfl

lemma encode_step {x y : State m d} (h : S.Step 1 x y) : S.compile.Step (encode x) (encode y) := by
  rw [S.integer_iff, decode_encode, decode_encode]
  exact h

theorem binary (h : S.G.Binary) {x y z w : Vec (m+d+1)}
    (hy : S.compile.Step x y) (hz : S.compile.Step x z) (hw : S.compile.Step x w) :
    y = z ∨ y = w ∨ z = w := by
  have inj : Function.Injective (@decode m d) := Function.LeftInverse.injective encode_decode
  rw [S.integer_iff] at hy hz hw
  exact (S.two_successors h hy hz hw).imp (fun e => inj e) (fun g => g.imp (fun e => inj e) (fun e => inj e))

end System

variable {S : System v m d k} {b : Ports m d}

theorem Loops.rows_grid (h : Loops S b) (q : ℕ) (hq : 2 ≤ q) :
    ∃ x, OnGrid S.compile q x x := by
  obtain ⟨x, hx, _, _⟩ := h.fixed_grid q hq
  refine ⟨encode x, ?_⟩
  rw [S.compile_iff, decode_encode]
  exact hx

theorem Loops.rows_lengths (h : Loops S b) (n : ℕ) :
    ∃ x, PathFrom S.compile.Step x n := by
  obtain ⟨x, t, ht, hs⟩ := h.arbitrary_lengths n
  exact ⟨encode x, encode ∘ t, congrArg encode ht, fun i hi => S.encode_step (hs i hi)⟩

theorem Loops.rows_opposite (h : Loops S b) :
    ∃ x y z w, S.compile.Step x y ∧ S.compile.Step z w ∧ y - x = -(w - z) ∧ y ≠ x := by
  obtain ⟨x, y, z, w, hx, hz, he, hn⟩ := h.opposite_steps
  refine ⟨_, _, _, _, S.encode_step hx, S.encode_step hz, ?_, ?_⟩
  · have inj : Function.Injective (@decode m d) := Function.LeftInverse.injective encode_decode
    apply inj
    rw [neg_sub] at he ⊢
    change decode (encode y) - decode (encode x) = decode (encode z) - decode (encode w)
    simpa only [decode_encode] using he
  · exact fun e => hn (Function.LeftInverse.injective decode_encode e)

theorem Isolated.rows_nontermination (hi : Isolated S b) (h : Loops S b) :
    Nontermination S.compile.Step ↔ Nontermination (main S b) := by
  rw [← hi.nontermination_iff h]
  constructor
  · rintro ⟨_, x, _, hx⟩
    exact ⟨decode (x 0), decode ∘ x, rfl, fun i => (S.integer_iff _ _).mp (hx i)⟩
  · rintro ⟨_, x, _, hx⟩
    exact ⟨encode (x 0), encode ∘ x, rfl, fun i => S.encode_step (hx i)⟩

theorem Isolated.rows_cycle (hi : Isolated S b) (h : Loops S b) :
    Cycle S.compile.Step ↔ Cycle (main S b) := by
  rw [← hi.cycle_iff h]
  constructor
  · have project {x y} (w : Walk S.compile.Step x y) : Walk (S.Step 1) (decode x) (decode y) := by
      induction w with
      | nil => exact .nil _
      | cons e _ ih => exact .cons ((S.integer_iff _ _).mp e) ih
    rintro ⟨x,y,e,w⟩
    exact ⟨_, _, (S.integer_iff _ _).mp e, project w⟩
  · have lift {x y} (w : Walk (S.Step 1) x y) : Walk S.compile.Step (encode x) (encode y) := by
      induction w with
      | nil => exact .nil _
      | cons e _ ih => exact .cons (S.encode_step e) ih
    rintro ⟨x,y,e,w⟩
    exact ⟨_, _, S.encode_step e, lift w⟩

end SLC.Grid
