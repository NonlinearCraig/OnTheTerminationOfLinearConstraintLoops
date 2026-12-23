import SLC.TrialController

/-! Parsing a complete finite path of the physical controller. -/

namespace SLC.TrialController

open SLC.Physical
open SLC.TrialProgram (Program Label)
open SLC.Phases (Phase)
open SLC.Blocks (Shape Vertex root compile word)
open SLC.ControlWords (Drives BlockPath drives_iff)
open SLC.Budgets (Mark)
open List (replicate)

variable {R L U : Type} {n : ℕ}

private def Stage (D : U → Bool → Duo R × Option U)
    (out : Phase → List (Letter R) → Prop) (v : U) (q : Phase) (w : List (Letter R)) : Prop :=
  ∃ s t z, Expansion D (some v) q s z ∧ out z t ∧ w = s ++ t

private def End (R : Type) (q : Phase) (w : List (Letter R)) : Prop :=
  ∃ i j k, w = closing R q i j k

private def Minus (R : Type) :=
  Stage (constantStage R (-1)) (End R) (.up 0)

private def Plus (R : Type) :=
  Stage (constantStage R 1) (Minus R) (.up 0)

variable [DecidableEq R] (P : Program R L n)

private def Ready : Hub L n → List (Letter R) → Prop
  | .first (.grow u) q => Stage (growth P) (Plus R) u q
  | .first (.plus u) q => Stage (constantStage R 1) (Minus R) u q
  | .first (.minus u) q => Stage (constantStage R (-1)) (End R) u q
  | .abc q => End R q
  | _ => fun _ => False

private def Suffix : Hub L n → List (Letter R) → Prop
  | .P,w => ∃ i v, TourWord P v ∧ w = replicate i (stayP R) ++ v
  | .Q,w => w = []
  | .a q,w => ∃ k, w = strip .a q (finish false) k
  | .ab q,w => ∃ j k, w = strip .ab q (finish false) j ++ strip .a (Phases.next q) (finish false) k
  | .second u q b,w =>
    let d := dispatch P u b
    ∃ j t, Ready P (d.2 (Duo.phase q)) t ∧ w = strip d.1.l (Phases.next q) d.1.g j ++ t
  | h,w => Ready P h w

private theorem accept (key : U → Job L n) (out : Phase → Hub L n) (u : Option U)
    (q : Phase) (w : List (Letter R))
    (done : Suffix P (out q) w → Ready P (out q) w)
    (h : Suffix P (route key out u q) w) : Ready P (route key out u q) w := by
  cases u with
  | none => exact done h
  | some v => exact h

private theorem after (u : Job L n) (b : Bool) (q : Phase) (w : List (Letter R))
    (h : Suffix P ((dispatch P u b).2 q) w) : Ready P ((dispatch P u b).2 q) w := by
  cases u <;> simp only [dispatch,choice] at h ⊢
  all_goals exact accept P _ _ _ _ _ (fun t => t) h

private theorem parse (D : U → Bool → Duo R × Option U) (key : U → Job L n)
    (out : Phase → Hub L n) (next : Phase → List (Letter R) → Prop)
    (done : ∀ q t, Ready P (out q) t → next q t)
    (more : ∀ v q t, Ready P (.first (key v) q) t ↔ Stage D next v q t)
    (v : U) (b : Bool) (q : Phase) (i j : ℕ) (w : List (Letter R))
    (h : Ready P ((choice D key out v b).2 (Duo.phase q)) w) :
    Ready P (.first (key v) q) ((choice D key out v b).1.pair q i j ++ w) := by
  apply (more _ _ _).mpr
  simp only [choice] at h ⊢
  obtain ⟨d,u,eq⟩ : ∃ d u, D v b = (d,u) := ⟨_,_,rfl⟩
  rw [eq] at h ⊢
  cases u with
  | none =>
    exact ⟨_,w,_,.more b i j eq (.done _),done _ _ h,by simp⟩
  | some v' =>
    obtain ⟨s,t,z,e,r,rfl⟩ := (more v' _ _).mp h
    exact ⟨_,t,z,.more b i j eq e,r,(List.append_assoc _ _ _).symm⟩

private theorem enter (u : Job L n) (b : Bool) (q : Phase) (i j : ℕ) (w : List (Letter R))
    (h : Ready P ((dispatch P u b).2 (Duo.phase q)) w) :
    Ready P (.first u q) ((dispatch P u b).1.pair q i j ++ w) := by
  cases u with
  | grow v =>
    exact parse P (growth P) Job.grow positive (Plus R)
      (fun _ _ h => h) (fun _ _ _ => Iff.rfl) v b q i j w h
  | plus v =>
    exact parse P (constantStage R 1) Job.plus negative (Minus R)
      (fun _ _ h => h) (fun _ _ _ => Iff.rfl) v b q i j w h
  | minus v =>
    exact parse P (constantStage R (-1)) Job.minus Hub.abc (End R)
      (fun _ _ h => h) (fun _ _ _ => Iff.rfl) v b q i j w h

private theorem pull (u : Hub L n) (b : Bool) (k : ℕ) (w : List (Letter R))
    (h : Suffix P (table P u b).1 w)
    (ne : ∀ l ∈ word (table P u b).2 k, l.mark ≠ .Q) :
    Suffix P u (word (table P u b).2 k ++ w) := by
  cases u with
  | P =>
    cases b with
    | false =>
      obtain ⟨i,v,hv,rfl⟩ := h
      exact ⟨i+1,v,hv,by rw [List.replicate_succ]; rfl⟩
    | true =>
      obtain ⟨s,_,q,grow,⟨t,_,z,up,⟨v,_,l,down,⟨i,j,k',rfl⟩,rfl⟩,rfl⟩,rfl⟩ := h
      exact ⟨0,_,⟨s,t,v,q,z,l,i,j,k',grow,up,down,rfl⟩,rfl⟩
  | Q =>
    cases b
    · exact (ne (stayQ R) (List.mem_cons_self) rfl).elim
    · exact (ne (back R) (List.mem_cons_self) rfl).elim
  | first u q =>
    obtain ⟨j,t,r,rfl⟩ := h
    have e := enter P u b q k j t r
    rw [Duo.pair,List.append_assoc] at e
    exact e
  | second u q c => exact ⟨k,w,after P u c _ w h,rfl⟩
  | abc q =>
    obtain ⟨j,l,rfl⟩ := h
    exact ⟨k,j,l,rfl⟩
  | ab q =>
    obtain ⟨l,rfl⟩ := h
    exact ⟨k,l,rfl⟩
  | a q =>
    change w = [] at h
    rw [h,List.append_nil]
    exact ⟨k,rfl⟩

private theorem parse_toQ {u v : Hub L n} {w : List (Letter R)}
    (path : BlockPath (table P) u w v) (last : v = .Q)
    (avoid : ∀ l ∈ w, l.mark ≠ .Q) : Suffix P u w := by
  induction path with
  | nil => rw [last]; exact rfl
  | cons b k _ ih =>
    exact pull P _ b k _ (ih last (fun l h => avoid l (List.mem_append_right _ h)))
      (fun l h => avoid l (List.mem_append_left _ h))

theorem fromP {w : List (Letter R)} (ctl : Drives (graph P) (root .P) w (root .Q))
    (avoid : ∀ l ∈ w, l.mark ≠ .Q) :
    ∃ i v, TourWord P v ∧ w = replicate i (stayP R) ++ v :=
  parse_toQ P ((drives_iff _ _ _ _).mp ctl) rfl avoid

theorem fromQ {w : List (Letter R)} (ctl : Drives (graph P) (root .Q) w (root .P))
    (avoid : ∀ l ∈ w, l.mark ≠ .P) :
    ∃ j, w = replicate j (stayQ R) ++ [back R] := by
  induction w with
  | nil =>
    change root Hub.Q = root (Hub.P (L := L) (n := n)) at ctl
    cases ctl
  | cons l w ih =>
    obtain ⟨v,⟨b,h⟩,t⟩ := ctl
    cases b with
    | false =>
      change (root Hub.Q,stayQ R) = (v,l) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      obtain ⟨j,rfl⟩ := ih t (fun e he => avoid e (List.mem_cons_of_mem _ he))
      exact ⟨j+1,by rw [List.replicate_succ]; rfl⟩
    | true =>
      change (root Hub.P,back R) = (v,l) at h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      cases w with
      | nil => exact ⟨0,rfl⟩
      | cons e w =>
        obtain ⟨u,⟨b,h⟩,_⟩ := t
        have eq : (graph P (root .P) b).2 = e := congrArg Prod.snd h
        have tag := stamp P (root .P) b
        rw [eq] at tag
        exact (avoid e (by simp) tag).elim

open SLC.PhysicalBudgets (Emits)

variable [Fintype R] {a : R} {p : ℕ} {w : List (Letter R)}
variable {x : ℕ → Vertex (Hub L n) × State R}

theorem firstQ (em : Emits a p (graph P) x w)
    (start : (x 0).1 = root .P) (last : (x w.length).1 = root .Q)
    (avoid : ∀ i < w.length, (x i).1 ≠ root .Q) :
    ∃ i v, TourWord P v ∧ w = replicate i (stayP R) ++ v := by
  have ctl := em.traces.1
  rw [start,last] at ctl
  exact fromP P ctl (ControlVisits.no_mark (marked P) onlyQ (by decide) em start avoid)

theorem firstP (em : Emits a p (graph P) x w)
    (start : (x 0).1 = root .Q) (last : (x w.length).1 = root .P)
    (avoid : ∀ i < w.length, (x i).1 ≠ root .P) :
    ∃ j, w = replicate j (stayQ R) ++ [back R] := by
  have ctl := em.traces.1
  rw [start,last] at ctl
  exact fromQ P ctl (ControlVisits.no_mark (marked P) onlyP (by decide) em start avoid)

end SLC.TrialController
