import SLC.Paper.ThreeClockData
import SLC.FiniteMachine
import Mathlib.Data.Fintype.Sigma

/-!
# Binary control for Appendix B

Each public hub has two choices. At an internal vertex the branch has
already been chosen and only a plus token can repeat. The private
vertices remember the owner and the branch. Unused indices are
self-loops, never entered by an execution from a hub.
-/

namespace RC3

open SLC.Budgets (Walk)

structure Script (L : Type) where
  dst : L
  first : D
  tail : Word

abbrev Circuit (L : Type) := L → Bool → Script L

inductive Vertex (L : Type)
  | hub (q : L)
  | inside (q : L) (b : Bool) (i : Fin 20)
  deriving Fintype, DecidableEq

variable {L : Type}

def Script.code (r : Script L) : Word := .one r.first :: r.tail

def Big (T : Circuit L) (x y : L × X) : Prop :=
  ∃ b, (T x.1 b).dst = y.1 ∧ Exec (T x.1 b).code x.2 y.2

def Short (T : Circuit L) : Prop := ∀ q b, (T q b).tail.length ≤ 20

variable (T : Circuit L)

def go (q : L) (b : Bool) (j : Nat) : Vertex L :=
  if h : j < (T q b).tail.length ∧ j < 20 then .inside q b ⟨j,h.2⟩
  else .hub (T q b).dst

def stay : Tok → Bool → Bool
  | .one _, _ => false
  | .plus _, c => c

def control : Vertex L → Bool → Vertex L × D
  | .hub q, b => (go T q b 0, (T q b).first)
  | .inside q b i, c =>
    match (T q b).tail.drop i.val with
    | [] => (.inside q b i,idle)
    | a :: _ => (if stay a c then .inside q b i else go T q b (i.val+1), a.cmd)

private theorem source_ok {l : Word} {x y : X} (h : Exec l x y) (o : ok y) : ok x := by
  cases h with
  | nil => exact o
  | step g _ | loop g _ => exact g

private theorem drop_next {w l : Word} {a : Tok} {j : Nat}
    (e : w.drop j = a::l) : w.drop (j+1) = l := by
  rw [← List.drop_drop,e]
  rfl

private theorem drop_lt {w l : Word} {a : Tok} {j : Nat}
    (e : w.drop j = a::l) : j < w.length := by
  have h := congrArg List.length e
  simp only [List.length_drop,List.length_cons] at h
  omega

def publicPt (x : L × X) : Vertex L × X := (.hub x.1,x.2)

private theorem exec_walk (short : Short T) (q : L) (b : Bool) {l : Word} {x y : X}
    (ex : Exec l x y) (oy : ok y) (j : Nat) (e : (T q b).tail.drop j = l) :
    Walk (Edge (control T)) (go T q b j,x) (.hub (T q b).dst,y) := by
  induction ex generalizing j with
  | nil =>
    have h := congrArg List.length e
    simp only [List.length_drop,List.length_nil] at h
    rw [go,dif_neg (by omega)]
    exact .nil _
  | @step a l x y ox rest ih =>
    have lt := drop_lt e
    have hi := lt.trans_le (short q b)
    have h : control T (.inside q b ⟨j,hi⟩) false = (go T q b (j+1), a.cmd) := by
      simp only [control,e]
      cases a <;> rfl
    rw [go,dif_pos ⟨lt,hi⟩]
    refine .cons ?_ (ih oy _ (drop_next e))
    exact ⟨false,congrArg Prod.fst h,ox,source_ok rest oy,by rw [show
      (control T (.inside q b ⟨j,hi⟩) false).2 = a.cmd from congrArg Prod.snd h]⟩
  | @loop d l x y ox rest ih =>
    have lt := drop_lt e
    have hi := lt.trans_le (short q b)
    have h : control T (.inside q b ⟨j,hi⟩) true = (.inside q b ⟨j,hi⟩, d) := by
      simp only [control,e]
      rfl
    have g : go T q b j = .inside q b ⟨j,hi⟩ := dif_pos ⟨lt,hi⟩
    refine .cons ?_ (ih oy _ e)
    rw [g]
    exact ⟨true,congrArg Prod.fst h,ox,source_ok rest oy,by rw [show
      (control T (.inside q b ⟨j,hi⟩) true).2 = d from congrArg Prod.snd h]⟩

private theorem appendWalk {A : Type} {R : A → A → Prop} {a b c : A}
    (f : Walk R a b) (g : Walk R b c) : Walk R a c := by
  induction f with
  | nil => exact g
  | cons e _ ih => exact .cons e (ih g)

theorem expand (short : Short T) {x y : L × X} (h : Walk (Big T) x y) (o : ok y.2) :
    Walk (Edge (control T)) (publicPt x) (publicPt y) := by
  induction h with
  | nil => exact .nil _
  | @cons x y z e _ ih =>
    obtain ⟨q,p⟩ := x
    obtain ⟨v,r⟩ := y
    obtain ⟨b,eq,ex⟩ := e
    change (T q b).dst = v at eq
    subst v
    have tail := ih o
    have okr : ok r := by
      have aux {u t : Vertex L × X} (path : Walk (Edge (control T)) u t)
          (g : ok t.2) : ok u.2 := by
        cases path with
        | nil => exact g
        | cons h _ => obtain ⟨_,_,hx,_⟩ := h; exact hx
      exact aux tail o
    change Exec (.one (T q b).first :: (T q b).tail) p r at ex
    cases ex with
    | step ox rest =>
      refine .cons ?_ (appendWalk (exec_walk T short q b rest okr 0 rfl) tail)
      exact ⟨b,rfl,ox,source_ok rest okr,rfl⟩

private def More (endpt : L × X) : Vertex L → X → Prop
  | .hub q,x => Walk (Big T) (q,x) endpt
  | .inside q b i,x =>
    (T q b).tail.drop i.val ≠ [] ∧ ∃ z, Exec ((T q b).tail.drop i.val) x z ∧ Walk (Big T) ((T q b).dst,z) endpt

private theorem remaining (short : Short T) {t : L × X} {q : L} {b : Bool}
    {j : Nat} {x : X} (h : More T t (go T q b j) x) :
    ∃ z, Exec ((T q b).tail.drop j) x z ∧ Walk (Big T) ((T q b).dst,z) t := by
  unfold go at h
  split at h
  · exact h.2
  · have := short q b
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨x,.nil _,h⟩

private theorem pull (short : Short T) {t : L × X} {u v : Vertex L × X}
    (e : Edge (control T) u v) (h : More T t v.1 v.2) : More T t u.1 u.2 := by
  obtain ⟨k,x⟩ := u
  obtain ⟨l,y⟩ := v
  obtain ⟨c,eq,ox,_,eq'⟩ := e
  change (control T k c).1 = l at eq
  change adv x (control T k c).2 = y at eq'
  subst l y
  change More T t (control T k c).1 (adv x (control T k c).2) at h
  cases k with
  | hub q =>
    obtain ⟨r,ex,path⟩ := remaining T short (q := q) (b := c) (j := 0) h
    exact Walk.cons (y := ((T q c).dst,r)) ⟨c,rfl,.step ox ex⟩ path
  | inside q b i =>
    change (T q b).tail.drop i.val ≠ [] ∧ ∃ z, Exec ((T q b).tail.drop i.val) x z ∧ _
    cases eq : (T q b).tail.drop i.val with
    | nil =>
      simp only [control,eq] at h
      change More T t (.inside q b i) (adv x idle) at h
      exact False.elim (h.1 eq)
    | cons a l =>
      refine ⟨by simp,?_⟩
      simp only [control,eq] at h
      split at h
      · next repeatStep =>
        change More T t (.inside q b i) (adv x a.cmd) at h
        obtain ⟨r,ex,path⟩ := h.2
        rw [eq] at ex
        cases a with
        | one => contradiction
        | plus => exact ⟨r,.loop ox ex,path⟩
      · obtain ⟨r,ex,path⟩ := remaining T short h
        rw [drop_next eq] at ex
        exact ⟨r,.step ox ex,path⟩

theorem collapse (short : Short T) (x y : L × X)
    (h : Walk (Edge (control T)) (publicPt x) (publicPt y)) : Walk (Big T) x y := by
  have aux {u v : Vertex L × X} (path : Walk (Edge (control T)) u v)
      (endpt : More T y v.1 v.2) : More T y u.1 u.2 := by
    induction path with
    | nil => exact endpt
    | cons e _ ih => exact pull T short e (ih endpt)
  exact aux h (Walk.nil _)

theorem control_iff (short : Short T) (x y : L × X) (o : ok y.2) :
    Walk (Edge (control T)) (publicPt x) (publicPt y) ↔ Walk (Big T) x y :=
  ⟨collapse T short x y,fun h => expand T short h o⟩

end RC3
