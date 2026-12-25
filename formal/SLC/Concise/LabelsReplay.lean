import SLC.Concise.LabelsInvariant
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Recovering a cycle and testing its periodic guards

A label cycle by itself does not suffice. We require an integer orbit
satisfying the phase-dependent guards eventually. This orbit need not
itself realize the label cycle, since any suffix can be used as a run.
-/

namespace SLC.Labels
open Finset
variable {n r : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)

abbrev Table (n r : ℕ) := Label n r → Option (Vec n × Label n r)

def Represents (T : Table n r) : Prop :=
  ∀ x y, P.Step x y → T (label P M x) = some (y-M x,label P M y)

open scoped Classical in
noncomputable def lookup (h : Label n r) : Option (Vec n × Label n r) :=
  if e : ∃ a : Vec n × Vec n, P.Step a.1 a.2 ∧ label P M a.1 = h then
    let a := Classical.choose e
    some (a.2-M a.1,label P M a.2)
  else none

theorem lookup_correct (funct : Functional P) : Represents P M (lookup P M) := by
  intro x y e
  have good : ∃ a : Vec n × Vec n, P.Step a.1 a.2 ∧ label P M a.1 = label P M x :=
    ⟨(x,y),e,rfl⟩
  rw [lookup,dif_pos good]
  obtain ⟨edge,lab⟩ := Classical.choose_spec good
  obtain ⟨a,b⟩ := determine P M funct edge e lab
  exact congrArg some (Prod.ext a b)

variable (T : Table n r) (h : Label n r)

/-- Replay from the saved label. The fallback is immaterial for
certified cycles, for which every query must be defined. -/
def replay : ℕ → Label n r
  | 0 => h
  | t+1 =>
    let a := replay t
    ((T a).getD (0,a)).2

def offset (t : ℕ) : Vec n := ((T (replay T h t)).getD (0,h)).1

def Cycle (s : ℕ) : Prop := replay T h s = h ∧
    ∀ t < s, ∃ p, T (replay T h t) = some p

theorem replay_run (ok : Represents P M T) (x : ℕ → Vec n)
    (run : ∀ t, P.Step (x t) (x (t+1))) (u j : ℕ) :
    replay T (label P M (x u)) j = label P M (x (u+j)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [replay,ih]
    dsimp only
    rw [ok _ _ (run _)]
    rfl

theorem repeated (ok : Represents P M T) (x : ℕ → Vec n)
    (run : ∀ t, P.Step (x t) (x (t+1))) {u s : ℕ} (pos : 0 < s)
    (close : label P M (x (u+s)) = label P M (x u)) (t : ℕ) :
    label P M (x (u+t)) = label P M (x (u+t%s)) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    rcases lt_or_ge t s with lt|ge
    · rw [Nat.mod_eq_of_lt lt]
    have p := replay_run P M T ok x run (u+s) (t-s)
    rw [close,replay_run P M T ok x run,
      show u+s+(t-s) = u+t by omega] at p
    rw [Nat.mod_eq_sub_mod ge,← p]
    exact ih _ (by omega)

/-- This guard is Gz ≥ c - Bd for the fixed matrix G = A + BM. -/
def Guard (z d : Vec n) : Prop :=
  ∀ i, P.rhs i - P.lhs i (0,d) ≤ J P M i z

theorem guard_iff (z d : Vec n) : Guard P M z d ↔ P.Step z (M z+d) := by
  unfold Guard Rows.Step
  apply forall_congr'
  intro i
  rw [sub_le_iff_le_add,J_apply,← map_add]
  simp

def Passes (s : ℕ) (d : ℕ → Vec n) : Prop :=
  ∃ z : ℕ → Vec n, (∀ t, z (t+1) = M (z t) + d (t%s)) ∧
    ∃ N, ∀ t ≥ N, Guard P M (z t) (d (t%s))

theorem run_of_eventual {s : ℕ} {d : ℕ → Vec n} (h : Passes P M s d) :
    Nontermination P.Step := by
  obtain ⟨z,recurrence,N,g⟩ := h
  refine ⟨z N,fun t => z (N+t),rfl,fun t => ?_⟩
  change P.Step (z (N+t)) (z (N+(t+1)))
  rw [← Nat.add_assoc,recurrence (N+t)]
  exact (guard_iff P M _ _).mp (g _ (Nat.le_add_right _ _))

theorem cycle_of_return (ok : Represents P M T) (x : ℕ → Vec n)
    (run : ∀ t, P.Step (x t) (x (t+1))) {u s : ℕ} (pos : 0 < s)
    (close : label P M (x (u+s)) = label P M (x u)) :
    Cycle T (label P M (x u)) s ∧
    Passes P M s (offset T (label P M (x u))) := by
  have update (t : ℕ) :
      x (u+t+1) = M (x (u+t)) + offset T (label P M (x u)) (t%s) := by
    rw [offset,replay_run P M T ok x run,← repeated P M T ok x run pos close,
      ok _ _ (run _)]
    exact (add_sub_cancel _ _).symm
  refine ⟨⟨(replay_run P M T ok x run u s).trans close,fun t _ => ?_⟩,
    fun t => x (u+t),update,0,fun t _ => ?_⟩
  · rw [replay_run P M T ok x run]
    exact ⟨_,ok _ _ (run _)⟩
  · rw [guard_iff,← update]
    exact run _

def Inside (R : ℕ) (a : Label n r) : Prop :=
  ∀ j i, (a j i).natAbs ≤ R

def volume (n r R : ℕ) := ((2*R+1)^r)^n

theorem collision (a : ℕ → Label n r) (R : ℕ) (h : ∀ t, Inside R (a t)) :
    ∃ u s, 0 < s ∧ u+s ≤ volume n r R ∧ a (u+s) = a u := by
  let code (t : Fin (volume n r R+1)) (j : Fin n) (i : Fin r) : Fin (2*R+1) :=
    ⟨(a t j i + R).toNat,by have := h t j i; omega⟩
  have size : Fintype.card (Fin n → Fin r → Fin (2*R+1)) <
      Fintype.card (Fin (volume n r R+1)) := by
    simp only [Fintype.card_fun,Fintype.card_fin,volume,Nat.lt_succ_self]
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt code size
  have same : a i = a j := by
    funext k l
    have e : (a i k l + R).toNat = (a j k l + R).toNat :=
      congrArg Fin.val (congrFun (congrFun eq k) l)
    have p := h i k l
    have q := h j k l
    omega
  have diff : i.val ≠ j.val := fun e => ne (Fin.ext e)
  rcases lt_or_gt_of_ne diff with lt|lt
  · exact ⟨i,j.val-i.val,by omega,by omega,by rw [Nat.add_sub_of_le lt.le,same]⟩
  · exact ⟨j,i.val-j.val,by omega,by omega,by rw [Nat.add_sub_of_le lt.le,same]⟩

/-- One saved label and the period suffice. Only the forward implication
needs a bound on labels. The converse uses an arbitrary eventual orbit. -/
theorem periodic_iff (ok : Represents P M T) (R : ℕ)
    (bound : ∀ x : ℕ → Vec n, (∀ t, P.Step (x t) (x (t+1))) →
      ∀ t, Inside R (label P M (x t))) :
    Nontermination P.Step ↔ ∃ h : Label n r, Inside R h ∧
      ∃ s, 0 < s ∧ s ≤ volume n r R ∧ Cycle T h s ∧
      Passes P M s (offset T h) := by
  constructor
  · rintro ⟨_,x,_,run⟩
    obtain ⟨u,s,p,sz,ret⟩ := collision (fun t => label P M (x t)) R (bound x run)
    exact ⟨_,bound x run u,s,p,by omega,cycle_of_return P M T ok x run p ret⟩
  · rintro ⟨_,_,_,_,_,_,pass⟩
    exact run_of_eventual P M pass

end SLC.Labels
