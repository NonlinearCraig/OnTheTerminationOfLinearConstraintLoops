import SLC.Paper.ThreeClockProgram

/-!
# Simulation of normalized two-counter machines, Appendix B

Walk backwards from the exact terminal vertex. Even when there are
earlier visits to the terminal label with nonzero data, the safe suffix
forces all three slot lengths before the first such visit.
-/

namespace RC3

open SLC.Machine
open SLC.Budgets (Walk)

variable {L : Type} {M : L → Instr L} {m : Nat} {x y : Config L}

def frame (m : Nat) (x : Config L) : X := initState m (x.reg false) (x.reg true)

private theorem effect_iff (a : Cmd) (c d : Nat) : Effect a c d ↔
    (toOp a).allows c ∧ (c : Int) + (toOp a).change = d := by
  cases a <;> simp [Effect,toOp,Op.allows,Op.change] <;> omega

private theorem effect_of_allowed {a : Cmd} {c : Nat} (ok : (toOp a).allows c) :
    Effect a c ((c : Int) + (toOp a).change).toNat := by
  apply (effect_iff _ _ _).mpr
  exact ⟨ok, by cases a <;> simp [toOp,Op.allows,Op.change] at *; omega⟩

private theorem valid (h : SLC.Machine.Small m x) (i : Bool) : small m (x.reg i) := by
  have := h i
  unfold small
  omega

theorem simulate (pc : L) (b : SLC.Machine.Small m x) (step : Step M x y) :
    Big (table M pc) (.main x.pc,frame m x) (.main y.pc,frame (m+1) y) := by
  obtain ⟨cmd,off,eff⟩ := step
  obtain ⟨c,hc⟩ := (menu_offers _ _ _).mp off
  refine ⟨c,?_⟩
  change (table M pc (.main x.pc) c).dst = .main y.pc ∧
    Exec (table M pc (.main x.pc) c).code (frame m x) (frame (m+1) y)
  rw [table,hc,select,round_code]
  refine ⟨rfl,(ordinary _ _ _ _ _ (valid b false) (valid b true) (safe_initial _ _ _)).mpr ?_⟩
  have h i := (effect_iff _ _ _).mp (eff i)
  exact ⟨(h false).1,(h true).1,by rw [(h false).2,(h true).2]⟩

private theorem decode_step (b : SLC.Machine.Small m x) (cmd : Bool → Cmd)
    (dst : L) (off : Offers dst cmd (M x.pc)) {z : X} (fz : safe z)
    (h : Exec (runWord (toOp (cmd false)) (toOp (cmd true)) false) (frame m x) z) :
    ∃ y : Config L, Step M x y ∧ y.pc = dst ∧ frame (m+1) y = z := by
  obtain ⟨f,t,eq⟩ := (ordinary _ _ _ _ _ (valid b false) (valid b true) fz).mp h
  let y : Config L := ⟨dst,fun i => ((x.reg i : Int) + (toOp (cmd i)).change).toNat⟩
  have eff (i : Bool) : Effect (cmd i) (x.reg i) (y.reg i) := by
    apply effect_of_allowed
    cases i
    · exact f
    · exact t
  refine ⟨y,⟨cmd,off,eff⟩,rfl,?_⟩
  rw [((effect_iff _ _ _).mp (eff false)).2, ((effect_iff _ _ _).mp (eff true)).2] at eq
  exact eq

theorem complete (pc : L) {k : Nat} (h : HaltsIn M k x) (b : SLC.Machine.Small m x) :
    Walk (Big (table M pc)) (.main x.pc,frame m x) (.Q,blank) := by
  induction h generalizing m with
  | @done x halt clear =>
    refine .cons (y := (.Q,blank)) ⟨false,?_⟩ (.nil _)
    change (table M pc (.main x.pc) false).dst = .Q ∧
      Exec (table M pc (.main x.pc) false).code (frame m x) blank
    rw [table,halt,menu,select,round_code]
    exact ⟨rfl,(terminal _ _ _ (valid b false) (valid b true) safe_blank).mpr
      ⟨by rw [clear]; rfl, by rw [clear]; rfl,rfl⟩⟩
  | next step _ ih => exact .cons (simulate pc b step) (ih (step.bound b))

private def Back (M : L → Instr L) (pc : L) (v : Hub L) (s : X) : Prop :=
  safe s ∧ match v with
    | .P => s = blank → Normalize.Accepts M (start pc)
    | .Q => True
    | .main q => ∀ (m : Nat) (x : Config L), SLC.Machine.Small m x →
        x.pc = q → frame m x = s → Normalize.Accepts M x

private theorem back_step (pc : L) {u v : Hub L × X} (e : Big (table M pc) u v)
    (endpt : Back M pc v.1 v.2) : Back M pc u.1 u.2 := by
  obtain ⟨q,s⟩ := u
  obtain ⟨r,t⟩ := v
  obtain ⟨c,eq,ex⟩ := e
  change (table M pc q c).dst = r at eq
  subst r
  change Back M pc (table M pc q c).dst t at endpt
  change Exec (table M pc q c).code s t at ex
  have caps : Caps (table M pc q c).code := by
    intro token h
    obtain ⟨i,_,j,_,k,_⟩ := good_table M pc q c token h
    exact ⟨i.2,j.2,k.2⟩
  refine ⟨safe_of_exec ex caps endpt.1,?_⟩
  cases q with
  | Q => exact trivial
  | P =>
    intro hs
    change s = blank at hs
    subst s
    cases c with
    | false => exact endpt.2 ((wait_iff .P _).mp ex).symm
    | true =>
      have warmup := (warm_iff pc t).mp ex
      exact endpt.2 0 (start pc) (fun _ => Nat.le_refl 0) rfl warmup
  | main q =>
    intro m x b here eq
    change x.pc = q at here
    change frame m x = s at eq
    subst s q
    rw [table] at endpt ex
    cases em : menu (M x.pc) c with
    | none =>
      rw [em,select,round_code] at ex
      obtain ⟨f,g,_⟩ := (terminal _ _ _ (valid b false) (valid b true) endpt.1).mp ex
      refine ⟨0,.done ((menu_halt _ _).mp em) (fun i => ?_)⟩
      cases i <;> omega
    | some p =>
      obtain ⟨dst,cmd⟩ := p
      rw [em,select,round_code] at ex
      rw [em,select] at endpt
      have offered := (menu_offers _ dst cmd).mpr ⟨c,em⟩
      obtain ⟨y,step,loc,data⟩ := decode_step b cmd dst offered endpt.1 ex
      exact Normalize.prepend step (endpt.2 _ y (step.bound b) loc data)

theorem exact_iff (M : L → Instr L) (pc : L) :
    Walk (Edge (control (table M pc))) (.hub .P,blank) (.hub .Q,blank) ↔
    Normalize.Accepts M (start pc) := by
  refine (control_iff _ (short M pc) (.P,blank) (.Q,blank) ok_blank).trans ?_
  constructor
  · intro path
    have back {u v : Hub L × X} (p : Walk (Big (table M pc)) u v)
        (h : Back M pc v.1 v.2) : Back M pc u.1 u.2 := by
      induction p with
      | nil => exact h
      | cons e _ ih => exact back_step pc e (ih h)
    exact (back path ⟨safe_blank,trivial⟩).2 rfl
  · rintro ⟨k,h⟩
    have b : SLC.Machine.Small 0 (start pc) := fun _ => Nat.le_refl _
    exact .cons ⟨true,rfl,(warm_iff pc _).mpr rfl⟩ (complete pc h b)

end RC3
