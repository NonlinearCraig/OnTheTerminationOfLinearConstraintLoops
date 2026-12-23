import SLC.Paper.ThreeClock

/-!
# A fixed template for arbitrary input chains

Two copies of each loading instruction suffice. The top copy marks
the entry to a chain and the other marks a jump to the next lower
level. A private vertex keeps its level until the whole script ends.
This lets the number of labels vary without choosing a new numbering
at each input.
-/

namespace RC3.Template

open SLC.Machine

variable {L : Type} {a b : ℕ}

abbrev Fixed (L : Type) := Hub (Label L 2 2)

def anchor : Hub (Label L a b) → Fixed L
  | .P => .P
  | .Q => .Q
  | .main (.first _) => .main (.first 1)
  | .main (.second _) => .main (.second 1)
  | .main (.orig q) => .main (.orig q)
  | .main .clearFirst => .main .clearFirst
  | .main .clearSecond => .main .clearSecond
  | .main .stop => .main .stop

def level : Hub (Label L a b) → ℕ
  | .main (.first i) => i.val+1
  | .main (.second i) => i.val+1
  | _ => 0

def address : Node L a b → Node L 2 2 × ℕ
  | .hub q => (.hub (anchor q),level q)
  | .inside q c i => (.inside (anchor q) c i,level q)

def enterB (pc : L) (j : ℕ) : Node L 2 2 × ℕ :=
  if j = 0 then (.hub (.main (.orig pc)),0) else (.hub (.main (.second 1)),j)

def enterA (pc : L) (b j : ℕ) : Node L 2 2 × ℕ :=
  if j = 0 then enterB pc b else (.hub (.main (.first 1)),j)

def resolve (pc : L) (a b k : ℕ) : Node L 2 2 → Node L 2 2 × ℕ
  | .inside q c i => (.inside q c i,k)
  | .hub (.main (.first i)) => enterA pc b (if i.val = 0 then k-1 else a)
  | .hub (.main (.second i)) => enterB pc (if i.val = 0 then k-1 else b)
  | .hub q => (.hub q,0)

private theorem B_eq (pc : L) (j : ℕ) (h : j ≤ b) :
    enterB pc j = address (.hub (.main (Normalize.enterB pc a j h))) := by
  unfold enterB Normalize.enterB
  split
  · rfl
  · next ne =>
    simp only [address,anchor,level,Prod.mk.injEq]
    exact ⟨trivial,by omega⟩

private theorem A_eq (pc : L) (j : ℕ) (h : j ≤ a) :
    enterA pc b j = address (.hub (.main (Normalize.enterA pc b j h))) := by
  unfold enterA Normalize.enterA
  split
  · exact B_eq pc b le_rfl
  · next ne =>
    simp only [address,anchor,level,Prod.mk.injEq]
    exact ⟨trivial,by omega⟩

abbrev T (M : L → Instr L) (pc : L) (a b : ℕ) :=
  table (Normalize.program M pc) (Normalize.initial pc a b)

variable (M : L → Instr L) (pc : L)

theorem template (q : Hub (Label L a b)) (c : Bool) :
    (T M pc 2 2 (anchor q) c).first = (T M pc a b q c).first ∧
    (T M pc 2 2 (anchor q) c).tail = (T M pc a b q c).tail ∧
    resolve pc a b (level q) (.hub (T M pc 2 2 (anchor q) c).dst) =
      address (.hub (T M pc a b q c).dst) := by
  cases q with
  | P =>
    cases c
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,A_eq pc a le_rfl⟩
  | Q => cases c <;> exact ⟨rfl,rfl,rfl⟩
  | main q =>
    cases q with
    | first i => exact ⟨rfl,rfl,A_eq pc i.val i.isLt.le⟩
    | second i => exact ⟨rfl,rfl,B_eq pc i.val i.isLt.le⟩
    | clearFirst | clearSecond | stop => cases c <;> exact ⟨rfl,rfl,rfl⟩
    | orig q =>
      simp only [T,table,anchor,Normalize.program]
      cases M q <;> cases c <;> exact ⟨rfl,rfl,rfl⟩

private theorem go_eq (q : Hub (Label L a b)) (c : Bool) (i : ℕ) :
    resolve pc a b (level q) (go (T M pc 2 2) (anchor q) c i) =
      address (go (T M pc a b) q c i) := by
  obtain ⟨_,tail,dst⟩ := template M pc q c
  rw [go,go]
  simp only [tail]
  split
  · rfl
  · exact dst

theorem step_eq (v : Node L a b) (c : Bool) :
    let w := step M pc 2 2 (address v).1 c
    (resolve pc a b (address v).2 w.1,w.2) =
      (address (step M pc a b v c).1,(step M pc a b v c).2) := by
  cases v with
  | hub q => exact Prod.ext (go_eq M pc q c 0) (template M pc q c).1
  | inside q d i =>
    have tail := (template M pc q d).2.1
    change (resolve pc a b (level q) (control (T M pc 2 2) (.inside (anchor q) d i) c).1,
      (control (T M pc 2 2) (.inside (anchor q) d i) c).2) =
      (address (control (T M pc a b) (.inside q d i) c).1,
      (control (T M pc a b) (.inside q d i) c).2)
    simp only [control,tail]
    cases (T M pc a b q d).tail.drop i.val with
    | nil => rfl
    | cons t w =>
      dsimp only
      split
      · rfl
      · exact Prod.ext (go_eq M pc q d (i.val+1)) rfl

end RC3.Template
