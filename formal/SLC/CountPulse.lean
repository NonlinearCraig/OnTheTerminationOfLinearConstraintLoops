import SLC.Pulses
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Function.Basic

/-!
Three nested finite-control calls at constant capacity. There are seven
control points. The choice between an increment and a full test, or a
decrement and an empty test, is resolved by the register guards alone.
The proof constructs a successful word and proves it unique.
-/
namespace SLC.CountPulse

abbrev Ix := Fin 3
abbrev Store := Ix → ℕ

inductive Act where
  | inc (i : Ix)
  | full (i : Ix)
  | dec (i : Ix)
  | empty (i : Ix)
  | idle
  deriving Fintype, DecidableEq

inductive PC where
  | up (i : Ix)
  | down (i : Ix)
  | base
  deriving Fintype, DecidableEq

def child (i : Ix) : PC :=
  if i = 0 then .up 1 else if i = 1 then .up 2 else .base

def out (i : Ix) : Option PC :=
  if i = 0 then none else if i = 1 then some (.up 0) else some (.up 1)

def table : PC → Bool → Act × Option PC
  | .up i, false => (.full i, some (.down i))
  | .up i, true => (.inc i, some (child i))
  | .down i, false => (.empty i, out i)
  | .down i, true => (.dec i, some (.down i))
  | .base, _ => (.idle, some (.up 2))

def Ready (n : ℕ) (x : Store) : Act → Prop
  | .inc i => x i < n
  | .full i => x i = n
  | .dec i => 0 < x i
  | .empty i => x i = 0
  | .idle => True

def update (x : Store) : Act → Store
  | .inc i => Function.update x i (x i+1)
  | .dec i => Function.update x i (x i-1)
  | _ => x

def Fits (n : ℕ) (x : Store) : Prop := ∀ i, x i ≤ n

theorem fits_next {n : ℕ} {x : Store} {a : Act} (bound : Fits n x)
    (ok : Ready n x a) : Fits n (update x a) := by
  intro j
  have := bound j
  cases a <;> simp only [Ready, update, Function.update_apply] at * <;> grind

inductive Run (n : ℕ) :
    Option PC → Store → List Act → Option PC → Store → Prop
  | nil (q x) : Run n q x [] q x
  | cons {q x a k w d y} (b : Bool) (h : table q b = (a,k)) (ok : Ready n x a)
      (tail : Run n k (update x a) w d y) : Run n (some q) x (a::w) d y

variable {n : ℕ} {v w : List Act} {p q d : Option PC} {x y z : Store}

theorem Run.append (h : Run n p x v q y) (g : Run n q y w d z) :
    Run n p x (v ++ w) d z := by
  induction h with
  | nil => exact g
  | cons b eq ok _ ih => exact .cons b eq ok (ih g)

private theorem one_choice {s : PC} {b c : Bool}
    (u : Ready n x (table s b).1) (v : Ready n x (table s c).1) :
    table s b = table s c := by
  cases s <;> cases b <;> cases c <;> simp only [table, Ready] at * <;> first | rfl | omega

theorem Run.unique {p : Option PC} (h : Run n p x v none y) (g : Run n p x w none z) :
    v = w ∧ y = z := by
  generalize he : (none : Option PC) = stop at h
  induction h generalizing w with
  | nil => cases he; cases g; exact ⟨rfl,rfl⟩
  | @cons s x a k l _ _ b eq ok _ ih =>
    cases g with
    | cons c eq' ok' tail =>
      have hs : table s b = table s c :=
        one_choice (n := n) (x := x) (by rw [eq]; exact ok) (by rw [eq']; exact ok')
      rw [eq,eq'] at hs
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hs
      obtain ⟨rfl,rfl⟩ := ih tail he
      exact ⟨rfl,rfl⟩

/-- Fresh registers at level i and below. -/
def Fresh (i : Ix) (x : Store) : Prop := ∀ j, i ≤ j → x j = 0

private theorem down (n : ℕ) (i : Ix) (x : Store) (t : ℕ) :
    ∃ w, Run n (some (.down i)) (Function.update x i t) w (out i)
      (Function.update x i 0) ∧ w.length = t+1 := by
  induction t with
  | zero =>
    exact ⟨[.empty i], .cons false rfl (by simp [Ready]) (.nil _ _), rfl⟩
  | succ t ih =>
    obtain ⟨w,h,hw⟩ := ih
    exact ⟨.dec i :: w, .cons true rfl (by simp [Ready])
      (by simpa [update] using h), by simp [hw]⟩

private theorem up (n : ℕ) (i : Ix) (x : Store) (hf : Fresh i x)
    (L : ℕ) (body : ∀ t, ∃ w, Run n (some (child i)) (Function.update x i t)
      w (some (.up i)) (Function.update x i t) ∧ w.length = L)
    (t : ℕ) (ht : t ≤ n) :
    ∃ w, Run n (some (.up i)) (Function.update x i t) w (out i) x ∧
      w.length = (n-t)*(1+L)+1+(n+1) := by
  by_cases eq : t = n
  · subst t
    obtain ⟨w,h,hw⟩ := down n i x n
    rw [← hf i le_rfl, Function.update_eq_self] at h
    exact ⟨.full i :: w, .cons false rfl (by simp [Ready]) h, by simp [hw]; omega⟩
  · obtain ⟨v,hv,lv⟩ := body (t+1)
    obtain ⟨w,hw,lw⟩ := up n i x hf L body (t+1) (by omega)
    refine ⟨.inc i :: (v++w), .cons true rfl (by simp [Ready]; omega) ?_, ?_⟩
    · simpa [update] using hv.append hw
    · rw [List.length_cons, List.length_append, lv, lw, show n-t = (n-(t+1))+1 by omega,
        Nat.succ_mul]
      omega
termination_by n-t

private theorem level (n : ℕ) (i : Ix) (x : Store) (hf : Fresh i x)
    (k : ℕ) (body : ∀ t, ∃ w, Run n (some (child i)) (Function.update x i t)
      w (some (.up i)) (Function.update x i t) ∧ w.length = Pulses.calls n k) :
    ∃ w, Run n (some (.up i)) x w (out i) x ∧ w.length = Pulses.calls n (k+1) := by
  obtain ⟨w,h,hw⟩ := up n i x hf _ body 0 (Nat.zero_le _)
  rw [← hf i le_rfl, Function.update_eq_self] at h
  refine ⟨w,h,?_⟩
  rw [hw, Nat.sub_zero, Pulses.calls, Nat.mul_add, Nat.mul_one]
  omega

private lemma push {i j : Ix} (lt : i < j) (h : Fresh i x) (t : ℕ) :
    Fresh j (Function.update x i t) := by
  intro k hk
  rw [Function.update_of_ne (ne_of_gt (lt_of_lt_of_le lt hk))]
  exact h k (lt.le.trans hk)

def Call (n : ℕ) (w : List Act) (y : Store) : Prop := Run n (some (.up 0)) 0 w none y

theorem execute (n : ℕ) : ∃ w, Call n w 0 ∧ w.length = Pulses.calls n 3 := by
  have h : Fresh 0 0 := fun _ _ => rfl
  apply level n 0 _ h 2
  intro t
  have h₁ := push (j := 1) (by decide) h t
  apply level n 1 _ h₁ 1
  intro u
  have h₂ := push (j := 2) (by decide) h₁ u
  apply level n 2 _ h₂ 0
  intro v
  exact ⟨[.idle], .cons false rfl trivial (.nil _ _), rfl⟩

theorem exact_call (h : Call n w y) : w.length = Pulses.calls n 3 ∧ y = 0 := by
  obtain ⟨v,t,hv⟩ := execute n
  obtain ⟨rfl,rfl⟩ := Run.unique h t
  exact ⟨hv,rfl⟩

end SLC.CountPulse
