import SLC.ControlVisits
import SLC.TourWord

/-!
# Binary controller of the repeated trial

An operation is represented by a first slot and a private second slot
remembering the selected branch. The phase advances twice per operation.
Three final slots lead to Q. Parameter values, register contents and
repetition counts do not occur in the control type.
-/

namespace SLC.TrialController

open SLC.Physical
open SLC.TrialProgram (Program Label)
open SLC.Phases (Phase)
open SLC.Blocks (Shape Vertex root compile word)
open SLC.ControlWords (Drives BlockPath drives_iff)
open SLC.Budgets (Mark)
open SLC.ControlVisits (Marked)
open List (replicate)

variable {R L U : Type} {n : ℕ}

inductive Job (L : Type) (n : ℕ)
  | grow (v : Label L n)
  | plus (v : CountPulse.PC)
  | minus (v : CountPulse.PC)
  deriving Fintype

inductive Hub (L : Type) (n : ℕ)
  | P | Q
  | first (j : Job L n) (q : Phase)
  | second (j : Job L n) (q : Phase) (b : Bool)
  | abc (q : Phase)
  | ab (q : Phase)
  | a (q : Phase)
  deriving Fintype

def mark : Hub L n → Mark
  | .P => .P
  | .Q => .Q
  | _ => .other

theorem onlyP (h : Hub L n) (e : mark h = .P) : h = .P := by
  cases h <;> first | rfl | contradiction

theorem onlyQ (h : Hub L n) (e : mark h = .Q) : h = .Q := by
  cases h <;> first | rfl | contradiction

def stayP (R : Type) := wait R .P 0
def stayQ (R : Type) := wait R .Q 0
def back (R : Type) := wait R .Q (-1)

def positive (q : Phase) : Hub L n := .first (.plus (.up 0)) q
def negative (q : Phase) : Hub L n := .first (.minus (.up 0)) q

def route (key : U → Job L n) (out : Phase → Hub L n) :
    Option U → Phase → Hub L n
  | none => out
  | some v => fun q => .first (key v) q

def choice (D : U → Bool → Duo R × Option U)
    (key : U → Job L n) (out : Phase → Hub L n) (v : U) (b : Bool) :
    Duo R × (Phase → Hub L n) :=
  ((D v b).1,route key out (D v b).2)

variable [DecidableEq R] (P : Program R L n)

def dispatch : Job L n → Bool → Duo R × (Phase → Hub L n)
  | .grow v => choice (growth P) Job.grow positive v
  | .plus v => choice (constantStage R 1) Job.plus negative v
  | .minus v => choice (constantStage R (-1)) Job.minus Hub.abc v

def table : Hub L n → Bool → Hub L n × Shape (Letter R)
  | .P, false => (.P,.single (stayP R))
  | .P, true => (.first (.grow .selectE) 0,warm R TrialClock.warmup)
  | .Q, false => (.Q,.single (stayQ R))
  | .Q, true => (.P,.single (back R))
  | .first j q, b =>
    let d := (dispatch P j b).1
    (.second j q b,shape d.m q d.f)
  | .second j q b, _ =>
    let d := (dispatch P j b).1
    ((dispatch P j b).2 (Duo.phase q),shape d.l (Phases.next q) d.g)
  | .abc q, _ => (.ab (Phases.next q),shape .abc q (finish true))
  | .ab q, _ => (.a (Phases.next q),shape .ab q (finish false))
  | .a q, _ => (.Q,shape .a q (finish false))

def graph := compile (table P)

omit [DecidableEq R] in
private theorem slot_marked (m : TrialClock.Mode) (q : Phase) (d : Pattern R) :
    Marked .other (shape m q d) := by
  cases m <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem marked (h : Hub L n) (b : Bool) : Marked (mark h) (table P h b).2 := by
  cases h with
  | P => cases b <;> first | rfl | exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | Q => cases b <;> rfl
  | _ => first | exact slot_marked _ _ _ | exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem stamp (s : Vertex (Hub L n)) (b : Bool) :
    (graph P s b).2.mark = ControlVisits.stamp (table P) mark s :=
  ControlVisits.stamp_eq (marked P) s b

private theorem prepend (j : Job L n) (q : Phase) (b : Bool) (i k : ℕ)
    {u : Hub L n} {w : List (Letter R)}
    (tail : BlockPath (table P) ((dispatch P j b).2 (Duo.phase q)) w u) :
    BlockPath (table P) (.first j q) ((dispatch P j b).1.pair q i k ++ w) u := by
  rw [Duo.pair,List.append_assoc]
  exact .cons b i (.cons false k tail)

private theorem expand (D : U → Bool → Duo R × Option U) (key : U → Job L n)
    (out : Phase → Hub L n) (eq : ∀ v b, dispatch P (key v) b = choice D key out v b)
    {u : Option U} {q z : Phase} {v w : List (Letter R)} {t : Hub L n}
    (e : Expansion D u q v z) (tail : BlockPath (table P) (out z) w t) :
    BlockPath (table P) (route key out u q) (v ++ w) t := by
  induction e with
  | done => exact tail
  | @more x d a q r z b i k h _ ih =>
    have next := prepend P (key x) q b i k (u := t) (w := r ++ w)
    rw [eq,choice,h] at next
    rw [List.append_assoc]
    exact next (ih tail)

private theorem close (q : Phase) (i j k : ℕ) :
    BlockPath (table P) (.abc q) (closing R q i j k) .Q := by
  have end₃ : BlockPath (table P) (.a (Duo.phase q))
      (strip .a (Duo.phase q) (finish false) k) .Q := by
    rw [← List.append_nil (strip _ _ _ _)]
    exact .cons false k (.nil _)
  exact .cons false i (.cons false j end₃)

theorem toQ {w : List (Letter R)} (tour : TourWord P w) :
    Drives (graph P) (root .P) w (root .Q) := by
  obtain ⟨u,v,z,q,s,t,i,j,k,h₁,h₂,h₃,rfl⟩ := tour
  apply (drives_iff _ _ _ _).mpr
  have tail := expand P (constantStage R (-1)) Job.minus Hub.abc (fun _ _ => rfl)
    h₃ (close P t i j k)
  have mid := expand P (constantStage R 1) Job.plus negative (fun _ _ => rfl) h₂ tail
  have head := expand P (growth P) Job.grow positive (fun _ _ => rfl) h₁ mid
  exact .cons true 0 head

theorem waitP (i : ℕ) : Drives (graph P) (root .P) (replicate i (stayP R)) (root .P) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [List.replicate_succ]
    exact ⟨_,⟨false,rfl⟩,ih⟩

theorem waitQ (j : ℕ) : Drives (graph P) (root .Q) (replicate j (stayQ R)) (root .Q) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [List.replicate_succ]
    exact ⟨_,⟨false,rfl⟩,ih⟩

theorem round {w : List (Letter R)} (tour : TourWord P w) (i j : ℕ) :
    Drives (graph P) (root .P)
      (replicate i (stayP R) ++ w ++ replicate j (stayQ R) ++ [back R]) (root .P) := by
  rw [ControlWords.drives_append]
  exact ⟨root .Q,ControlWords.drives_append.mpr
    ⟨root .Q,ControlWords.drives_append.mpr ⟨_,waitP P i,toQ P tour⟩,waitQ P j⟩,
    ⟨_,⟨true,rfl⟩,rfl⟩⟩

end SLC.TrialController
