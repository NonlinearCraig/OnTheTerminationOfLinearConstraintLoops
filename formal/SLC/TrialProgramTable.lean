import SLC.TrialProgramControl

/-!
# Total binary dispatch of a growing trial

The private execution vertex at a halting label and the final stop marker
are unreachable in the total table. A missing second choice duplicates
the available operation. The bridge exits to the constant-capacity code.
-/

namespace SLC.TrialProgram

variable {R L : Type} {n : ℕ}

def Live (P : Program R L n) (v : Label L n) : Prop :=
  v ≠ .stop ∧ ∀ q, v = .exec q → P.M q ≠ .halt

theorem live_start (P : Program R L n) : Live P .selectE := ⟨nofun,fun _ => nofun⟩

def dest : Label L n → Option (Label L n)
  | .stop => none
  | v => some v

def table (P : Program R L n) (v : Label L n) (b : Bool) :
    Op R × Option (Label L n) :=
  let edge := ((branch P v b).or (branch P v false)).getD (.idle,.selectE)
  (edge.1,dest edge.2)

variable {P : Program R L n} {v u : Label L n} {o : Op R}
  {b : Bool} {t : Option (Label L n)}

private theorem default_exists (hv : Live P v) : ∃ e, branch P v false = some e := by
  cases v with
  | stop => exact False.elim (hv.1 rfl)
  | exec q =>
    have hn := hv.2 q rfl
    cases he : P.M q <;> first | contradiction | simp [branch,he]
  | _ => exact ⟨_,rfl⟩

theorem table_iff (hv : Live P v) :
    (∃ b, table P v b = (o,t)) ↔ ∃ l, Arc P v o l ∧ dest l = t := by
  constructor
  · rintro ⟨b,e⟩
    obtain ⟨⟨a,r⟩,h⟩ := default_exists hv
    cases g : branch P v b with
    | none =>
      simp [table,g,h] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨r,arc_iff.mpr ⟨false,h⟩,rfl⟩
    | some e' =>
      obtain ⟨a',r'⟩ := e'
      simp [table,g] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨r',arc_iff.mpr ⟨b,g⟩,rfl⟩
  · rintro ⟨l,h,rfl⟩
    obtain ⟨b,e⟩ := arc_iff.mp h
    exact ⟨b,by simp [table,e]⟩

private theorem clear_live (P : Program R L n) (k : ℕ) (h : k ≤ n) :
    Live P (clearAt k h) := by
  cases k <;> exact ⟨nofun,fun _ => nofun⟩

theorem table_live (hv : Live P v) (e : table P v b = (o,some u)) : Live P u := by
  obtain ⟨r,arc,eq⟩ := (table_iff hv).mp ⟨b,e⟩
  have hr : r = u := by cases r <;> cases eq <;> rfl
  subst u
  cases arc with
  | bridge => contradiction
  | enter h => exact ⟨nofun,by rintro q e'; cases e'; exact h⟩
  | exit | leave => exact clear_live _ _ _
  | _ => exact ⟨nofun,fun _ => nofun⟩

theorem table_exit (hv : Live P v) (e : table P v b = (o,none)) :
    v = .bridge ∧ o = .bridge := by
  obtain ⟨r,arc,eq⟩ := (table_iff hv).mp ⟨b,e⟩
  have hr : r = .stop := by cases r <;> cases eq; rfl
  cases arc with
  | bridge => exact ⟨rfl,rfl⟩
  | exit | leave => exact False.elim ((clear_live P _ _).1 hr)
  | _ => contradiction

theorem table_bridge (P : Program R L n) (b : Bool) :
    table P .bridge b = (.bridge,none) := rfl

variable [DecidableEq R] {p B : ℕ} {x y : Store R} {w : List (Op R)}

def Rest (P : Program R L n) (p B : ℕ) (t : Option (Label L n))
    (x : Store R) (w : List (Op R)) (y : Store R) : Prop :=
  match t with
  | some l => Run P p B l x w y
  | none => w = [] ∧ y = x

private theorem rest_iff : Rest P p B (dest v) x w y ↔ Run P p B v x w y := by
  cases v with
  | stop =>
    constructor
    · rintro ⟨rfl,rfl⟩; exact .done
    · intro h
      cases h with
      | done => exact ⟨rfl,rfl⟩
      | more e _ _ => cases e
  | _ => rfl

theorem run_table_iff (hv : Live P v) :
    Run P p B v x (o::w) y ↔ Legal P.a p B o x ∧
      ∃ b t, table P v b = (o,t) ∧ Rest P p B t (next o x) w y := by
  constructor
  · intro h
    cases h with
    | @more _ u _ _ _ _ arc ok tail =>
      obtain ⟨b,e⟩ := (table_iff (o := o) (t := dest u) hv).mpr ⟨u,arc,rfl⟩
      exact ⟨ok,b,_,e,rest_iff.mpr tail⟩
  · rintro ⟨ok,b,t,e,tail⟩
    obtain ⟨u,arc,rfl⟩ := (table_iff hv).mp ⟨b,e⟩
    exact .more arc ok (rest_iff.mp tail)

theorem Run.nonempty (h : Run P p B v x w y) (hv : Live P v) : w ≠ [] := by
  cases h with
  | done => exact False.elim (hv.1 rfl)
  | more => nofun

end SLC.TrialProgram
