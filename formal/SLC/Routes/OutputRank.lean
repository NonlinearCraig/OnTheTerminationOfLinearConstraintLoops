import SLC.Paper.MachineConsequences

/-! # Rational multiphase tuples on the fourteen reachable coordinates

The two data vectors have four coordinates each. Five control coordinates
and the initial residual coordinate bring the total to fourteen. All
coefficients, including the affine constant, are rational in all domains.
-/

namespace SLC.OutputRank
open SingleStart StackConsequences

abbrev Edge := Point 4 → Point 4 → Prop

structure Form where
  h : ℚ
  s : ℚ
  left : Fin 4 → ℚ
  right : Fin 4 → ℚ
  p : ℚ
  q : ℚ
  c : ℚ
  b : ℚ
  constant : ℚ

noncomputable def Form.fixed (a : Form) (h s : ℝ) (y : GatedRows.Pair 4) : ℝ :=
  a.constant + a.h*h + a.s*s + ∑ i, (a.left i*y.1 i + a.right i*y.2 i)

noncomputable def Form.eval (a : Form) (x : Point 4) : ℝ :=
  a.fixed x.1.h x.1.s x.1.y + a.p*x.1.p + a.q*x.1.q + a.c*x.1.c + a.b*x.2

def ranked (E : Edge) (d : ℕ) (f : Fin d → Form) : Prop :=
  ∀ x z, E x z → ∃ i, 0 ≤ (f i).eval x ∧ (∀ j, j < i → (f j).eval x ≤ 0) ∧
    ∀ j, j ≤ i → 1 ≤ (f j).eval x - (f j).eval z

def AtDepth (E : Edge) (d : ℕ) : Prop := 0 < d ∧ ∃ f, ranked E d f

def SomeDepth (E : Edge) : Prop := ∃ d, AtDepth E d

def clock (n : ℕ) : Form := ⟨0,0,0,0,0,n,1,0,0⟩

theorem eval_clock (n : ℕ) (x : Point 4) :
    (clock n).eval x = x.1.c+n*x.1.q := by
  simp [clock,Form.eval,Form.fixed,add_comm]

def Verify (E : Edge) : Prop := ranked E 1 (fun _ => clock 0)

variable {E : Edge} {d : ℕ}

theorem verify_iff :
    Verify E ↔ ∀ x z, E x z → 0 ≤ x.1.c ∧ 1 ≤ x.1.c - z.1.c := by
  simp [Verify,ranked,eval_clock]

theorem obstruction (ok : AtDepth E d) : First E := by
  obtain ⟨hd,f,r⟩ := ok
  let o : Fin d := ⟨0,hd⟩
  refine ⟨(f o).fixed,(f o).p,(f o).q,(f o).c,(f o).b,?_⟩
  intro F x z e
  obtain ⟨i,_,_,drop⟩ := r x z e
  exact drop o (Nat.zero_le i.val)

theorem pad (ok : One E) (hd : 0 < d) : AtDepth E d := by
  obtain ⟨n,h⟩ := ok
  refine ⟨hd,fun _ => clock n,fun x z e => ⟨⟨0,hd⟩,?_,?_,?_⟩⟩
  · rw [eval_clock]
    exact (h x z e).1
  · intro j lt
    exact (Nat.not_lt_zero j.val lt).elim
  · intro j _
    rw [eval_clock,eval_clock]
    exact (h x z e).2

theorem depth_iff {O : ℕ → Prop} (h : Outcome E O) (hd : 0 < d) :
    AtDepth E d ↔ ∃ N, ∀ j ≥ N, ¬ O j := by
  obtain ⟨finite,no⟩ := dichotomy h
  exact ⟨fun f => finite.mp (no.mp (obstruction f)),fun e => pad (finite.mpr e) hd⟩

theorem some_iff {O : ℕ → Prop} (h : Outcome E O) :
    SomeDepth E ↔ ∃ N, ∀ j ≥ N, ¬ O j := by
  constructor
  · rintro ⟨d,r⟩
    exact (depth_iff h r.1).mp r
  · exact fun e => ⟨1,(depth_iff h (by decide : 0 < 1)).mpr e⟩

end SLC.OutputRank
