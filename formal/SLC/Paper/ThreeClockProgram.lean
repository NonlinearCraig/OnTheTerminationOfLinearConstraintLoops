import SLC.Paper.ThreeClockRounds
import SLC.Paper.ThreeClockGraph

/-!
# The twelve preparation edges and the instruction table of Appendix B
-/

namespace RC3

open SLC.Machine

inductive Hub (L : Type)
  | P | Q | main (label : L)
  deriving Fintype, DecidableEq

variable {L : Type}

def wait (dst : Hub L) : Script (Hub L) := ⟨dst,idle,[]⟩

def rise : D := ⟨⟨1,0⟩,az,az,rz,rz⟩
def turn : D := ⟨⟨-2,1⟩,az,az,⟨0,1⟩,⟨0,1⟩⟩
def both : D := ⟨⟨-2,1⟩,⟨1,0⟩,az,⟨0,1⟩,⟨0,1⟩⟩

def warm (pc : L) : Script (Hub L) :=
  ⟨.main pc,rise,[.one rise,.one rise,.one rise,.one rise,.one rise,
    .one turn,.one turn,.one both,.one both,.one both,.one both]⟩

theorem warm_iff (pc : L) (z : X) :
    Exec (warm pc).code blank z ↔ initState 0 0 0 = z := by
  simp only [warm,Script.code,one_iff,empty_iff]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,_,_,_,_,h⟩
    exact h
  · rintro rfl
    repeat' apply And.intro
    all_goals first | rfl | decide

theorem wait_iff (dst : Hub L) (z : X) :
    Exec (wait dst).code blank z ↔ blank = z := by
  rw [show (wait dst).code = [.one idle] from rfl, one_iff,empty_iff,idle_blank]
  exact and_iff_right ok_blank

theorem safe_initial (m : Nat) (c d : Int) : safe (initState m c d) := by
  have sq (z : Int) : 0 ≤ z*z := by
    by_cases h : 0 ≤ z
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  refine ⟨fun t => ?_,fun t => ?_,safe_blank.1⟩
  · change 0 ≤ valN m*valN m + 2*(t:Int)*(-valN m) + (t:Int)*t
    have := sq (valN m-t)
    grind
  · change 0 ≤ (valN m-2)*(valN m-2) + 2*(t:Int)*(valN m-2) + (t:Int)*t
    have := sq (valN m-2+t)
    grind

def toOp : Cmd → Op
  | .idle => .keep
  | .inc => .inc
  | .dec => .dec
  | .test => .check

def menu : Instr L → Bool → Option (L × (Bool → Cmd))
  | .halt,_ => none
  | .inc i dst,_ => some (dst,onCounter i .inc)
  | .branch i z _,false => some (z,onCounter i .test)
  | .branch i _ p,true => some (p,onCounter i .dec)

theorem menu_halt (i : Instr L) (b : Bool) : menu i b = none ↔ i = .halt := by
  cases i <;> cases b <;> simp [menu]

theorem menu_offers (i : Instr L) (dst : L) (cmd : Bool → Cmd) :
    Offers dst cmd i ↔ ∃ b, menu i b = some (dst,cmd) := by
  cases i <;> simp [Offers,menu,Bool.exists_bool,eq_comm]

def roundScript (dst : Hub L) (u v : Op) (stop : Bool) : Script (Hub L) :=
  ⟨dst, (pack (firstSlot u v)).a, (runWord u v stop).tail⟩

theorem round_code (dst : Hub L) (u v : Op) (stop : Bool) :
    (roundScript dst u v stop).code = runWord u v stop := rfl

def select : Option (L × (Bool → Cmd)) → Script (Hub L)
  | none => roundScript .Q .keep .keep true
  | some (dst,cmd) => roundScript (.main dst) (toOp (cmd false)) (toOp (cmd true)) false

def table (M : L → Instr L) (pc : L) : Circuit (Hub L)
  | .P,false => wait .P
  | .P,true => warm pc
  | .Q,false => wait .Q
  | .Q,true => wait .P
  | .main q,b => select (menu (M q) b)

theorem short (M : L → Instr L) (pc : L) : Short (table M pc) := by
  intro q b
  cases q with
  | P | Q => cases b <;> exact Nat.le_of_ble_eq_true rfl
  | main q =>
    rw [table]
    cases menu (M q) b <;> exact Nat.le_refl _

def Good (w : Word) : Prop := ∀ t ∈ w, SmallDelta t.cmd

theorem good_round (u v : Op) (stop : Bool) : Good (runWord u v stop) := by
  cases u <;> cases v <;> cases stop <;> unfold Good SmallDelta Small <;> decide

theorem good_table (M : L → Instr L) (pc : L) (q : Hub L) (b : Bool) :
    Good (table M pc q b).code := by
  cases q with
  | P | Q =>
    cases b <;> simp only [table,wait,warm,Script.code] <;>
      unfold Good SmallDelta Small <;> decide
  | main q =>
    rw [table]
    cases menu (M q) b with
    | none => exact good_round .keep .keep true
    | some p => exact good_round (toOp (p.2 false)) (toOp (p.2 true)) false

theorem small_control (M : L → Instr L) (pc : L) (v : Vertex (Hub L)) (b : Bool) :
    SmallDelta (control (table M pc) v b).2 := by
  cases v with
  | hub q => exact good_table M pc q b (.one (table M pc q b).first) (.head _)
  | inside q c i =>
    simp only [control]
    cases e : (table M pc q c).tail.drop i.val with
    | nil => exact show SmallDelta idle by unfold SmallDelta Small; decide
    | cons a t =>
      apply good_table M pc q c a
      apply List.mem_cons_of_mem
      exact List.mem_of_mem_drop (by rw [e]; exact .head _)

end RC3
