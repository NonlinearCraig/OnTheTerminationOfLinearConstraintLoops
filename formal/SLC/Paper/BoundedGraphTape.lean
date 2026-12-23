import SLC.Paper.BoundedGraphReset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Ring

/-!
# The bounded one-tape simulation of Theorem 32

Each half of a tape of width s+1 is represented by its nearest digit
and a quotient below b^s. This is a bijective representation of the
integers in [0,b^(s+1)). A machine cannot write beyond the prescribed
box. The two terminal actions are distinct from ordinary moves.
-/

namespace SLC.BoundedGraph.Tape

variable {Q b s : ℕ}

abbrev Key (Q b : ℕ) := Fin Q × Fin b × Fin b × Fin b

abbrev Config (Q b s : ℕ) := Key Q b × Fin (b^s) × Fin (b^s)

inductive Direction
  | left | right | stay

inductive Action (Q b : ℕ)
  | accept | reject
  | move (q : Fin Q) (a : Fin b) (dir : Direction)

abbrev Machine (Q b : ℕ) := Fin Q → Fin b → Action Q b

def digitPair (b s : ℕ) (hb : 0 < b) : Fin b × Fin (b^s) ≃ Fin (b^(s+1)) where
  toFun p := ⟨p.1.val + b*p.2.val,by
    rw [pow_succ']
    have h := Nat.mul_le_mul_left b p.2.isLt
    rw [Nat.mul_succ] at h
    have := p.1.isLt
    omega⟩
  invFun i := (⟨i.val % b,Nat.mod_lt _ hb⟩,⟨i.val / b,by
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    rw [← pow_succ]
    exact i.isLt⟩)
  left_inv p := by
    apply Prod.ext <;> apply Fin.ext <;>
      simp [Nat.add_mul_div_left _ _ hb,Nat.add_mul_mod_self_left,
        Nat.div_eq_of_lt p.1.isLt,Nat.mod_eq_of_lt p.1.isLt]
  right_inv i := Fin.ext (Nat.mod_add_div _ _)

inductive Field
  | control | head | left | right
  deriving Fintype, DecidableEq

def data (x : Config Q b s) : Field → ℤ
  | .control => x.1.1.val
  | .head => x.1.2.1.val
  | .left => (x.1.2.2.1.val : ℤ) + (b : ℤ)*x.2.1.val
  | .right => (x.1.2.2.2.val : ℤ) + (b : ℤ)*x.2.2.val

theorem data_injective : Function.Injective (data (Q := Q) (b := b) (s := s)) := by
  rintro ⟨⟨q,a,l,r⟩,u,v⟩ ⟨⟨q',a',l',r'⟩,u',v'⟩ e
  have hb := Nat.zero_lt_of_lt a.isLt
  have left := congrFun e .left
  have right := congrFun e .right
  simp only [data] at left right
  have eq1 : q = q' := by simpa [data,Fin.ext_iff] using congrFun e .control
  have eq2 : a = a' := by simpa [data,Fin.ext_iff] using congrFun e .head
  have eq3 : (l,u) = (l',u') := by
    apply (digitPair b s hb).injective
    apply Fin.ext
    simp only [digitPair,Equiv.coe_fn_mk]
    exact_mod_cast left
  have eq4 : (r,v) = (r',v') := by
    apply (digitPair b s hb).injective
    apply Fin.ext
    simp only [digitPair,Equiv.coe_fn_mk]
    exact_mod_cast right
  cases eq1; cases eq2; cases eq3; cases eq4
  rfl

/-- Movement reads the nearest digit and pops the corresponding quotient.
A move in the opposite direction pushes the newly written symbol. -/
def write (k : Key Q b) (q : Fin Q) (c : Fin b) (d : Direction)
    (l r : ℤ) : Field → ℤ
  | .control => q.val
  | .head => match d with
    | .left => k.2.2.1.val
    | .right => k.2.2.2.val
    | .stay => c.val
  | .left => match d with
    | .left => l
    | .right => (b : ℤ) * (k.2.2.1.val + (b : ℤ)*l) + c.val
    | .stay => k.2.2.1.val + (b : ℤ)*l
  | .right => match d with
    | .right => r
    | .left => (b : ℤ) * (k.2.2.2.val + (b : ℤ)*r) + c.val
    | .stay => k.2.2.2.val + (b : ℤ)*r

variable (M : Machine Q b)

def action (k : Key Q b) := M k.1 k.2.1

def End (x : Config Q b s) : Prop := action M x.1 = .accept

def Next (x y : Config Q b s) : Prop :=
  ∃ q c d, action M x.1 = .move q c d ∧
    data y = write x.1 q c d x.2.1.val x.2.2.val

theorem deterministic (x y z : Config Q b s) (h : Next M x y) (g : Next M x z) : y = z := by
  obtain ⟨q,c,d,e,eq⟩ := h
  obtain ⟨q',c',d',e',eq'⟩ := g
  rw [e] at e'
  cases e'
  exact data_injective (eq.trans eq'.symm)

theorem final (x y : Config Q b s) (h : End M x) : ¬ Next M x y := by
  rintro ⟨_,_,_,e,_⟩
  rw [show action M x.1 = .accept from h] at e
  contradiction

def H (Q b s : ℕ) := 1 + Q*b^(2*(s+1)+1)

theorem count (Q b s : ℕ) : Fintype.card (Config Q b s) = Q*b^(2*(s+1)+1) := by
  simp only [Config,Key,Fintype.card_prod,Fintype.card_fin]
  rw [show 2*(s+1)+1 = s+s+3 by omega,pow_add,pow_add]
  ring

abbrev State (Q b s : ℕ) := Reset.State (Config Q b s) (H Q b s)

def Edge (x : Config Q b s) : State Q b s → State Q b s → Prop :=
  Reset.Edge (Next M) (End M) x (H Q b s)

theorem unique (x : Config Q b s) {u v w : State Q b s}
    (f : Edge M x u v) (g : Edge M x u w) : v = w :=
  Reset.deterministic (deterministic M) (final M) f g

theorem simulation (x : Config Q b s) :
    (Reset.Accepts (Next M) (End M) x ↔ Nontermination (Edge M x)) ∧
    (Reset.Accepts (Next M) (End M) x ↔ Budgets.Cycle (Edge M x)) ∧
    (¬ Reset.Accepts (Next M) (End M) x ↔ FiniteTime (Edge M x)) :=
  Reset.reduction (by rw [count,H]; omega)

end SLC.BoundedGraph.Tape
