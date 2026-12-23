import SLC.Paper.ThreeClockTracks
import Mathlib.Tactic.Linarith

/-! Appendix B. Adapted from programs/rc3-lean/Table.lean. -/

namespace RC3

def load12 : CT := ⟨⟨1,1⟩,⟨1,1⟩,⟨-2,1⟩,⟨-2,1⟩,⟨-2,1⟩,⟨-2,0⟩,⟨-2,0⟩⟩
def begin4 : CT := ⟨az,az,az,az,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩⟩
def begin2 : CT := ⟨az,az,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩⟩
def begin3 : CT := ⟨az,az,az,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩,⟨1,0⟩⟩
def loadNext : CT := ⟨⟨1,1⟩,⟨-2,1⟩,⟨-2,1⟩,⟨-2,1⟩,⟨-2,1⟩,⟨-2,1⟩,⟨-2,0⟩⟩
def still : CT := ⟨az,az,az,az,az,az,az⟩



private theorem sq (m : Nat) : 0 ≤ (m:Int)*m := Int.mul_nonneg (by omega) (by omega)

private theorem posCross (t m : Nat) (h : t < m+2) :
    0 ≤ (t:Int)*((m:Int)+1-t) := Int.mul_nonneg (by omega) (by omega)

private theorem posDiff (t m : Nat) :
    0 ≤ ((m:Int)+2-t)*((m:Int)+2-t) := by
  have h : 0 ≤ (m:Int)+2-t ∨ (m:Int)+2-t ≤ 0 := by omega
  rcases h with hp|hn
  · exact Int.mul_nonneg hp hp
  · exact Int.mul_nonneg_of_nonpos_of_nonpos hn hn

private theorem posExtra (t m : Nat) (h : t < m+2) :
    0 ≤ ((t:Int)+2)*((m:Int)+3-t) := Int.mul_nonneg (by omega) (by omega)

private theorem posExtra2 (t m : Nat) (h : t < m+2) :
    0 ≤ ((t:Int)+3)*((m:Int)+4-t) := Int.mul_nonneg (by omega) (by omega)

macro "cl_test" m:ident : tactic =>
  `(tactic| (
    simp [clocks, plays, legal, leave, gap, lastAct, head4, cp, clOK, valN, cz, prep, ready,
      active, begin4, begin3, begin2, load12, loadNext, still, az]
    <;> (repeat' apply And.intro)
    all_goals
      first
      | omega
      | ring1
      | linarith only [sq $m, Int.natCast_nonneg $m]
      | (intro t ht
         (repeat' apply And.intro)
         all_goals first
           | omega
           | linarith only [sq $m, sq t, Int.natCast_nonneg $m, Int.natCast_nonneg t,
             posCross t $m (by omega), posDiff t $m, posExtra t $m (by omega), posExtra2 t $m (by omega)])))

theorem act_plan (m : Nat) : clocks active (ready (valN m)) (m+2) cz := by cl_test m
theorem load_plan (m : Nat) : clocks load12 (prep (valN m-2)) (m+2) (ready (valN m)) := by cl_test m
theorem head_plan (m : Nat) : clocks begin4 cz (m+2) (prep (valN m-2)) := by cl_test m
theorem long_plan (m : Nat) : clocks begin2 cz (m+2) (prep (valN m)) := by cl_test m
theorem next_plan (m : Nat) : clocks loadNext (prep (valN m)) (m+2) (ready (valN (m+1))) := by cl_test m
theorem carry_plan (m : Nat) : clocks begin3 cz (m+2) (prep (valN (m+1)-2)) := by cl_test m
theorem still_plan (m : Nat) : clocks still cz (m+2) cz := by cl_test m

inductive Op where
  | keep | inc | dec | check
  deriving DecidableEq, Repr

def Op.change : Op → Int
  | .inc => 1
  | .dec => -1
  | _ => 0

def Op.allows (o : Op) (c : Int) : Prop :=
  (o = .dec → 0 < c) ∧ (o = .check → c = 0)

def noneR : RT := ⟨rz,rz,rz,rz,rz,rz,rz⟩
def pay (a : Int) : RT := ⟨⟨0,a⟩,⟨0,a⟩,⟨0,a⟩,⟨0,a⟩,⟨0,a⟩,rz,rz⟩
def addR : RT := ⟨rz,rz,rz,rz,rz,rz,⟨0,1⟩⟩
def front (u : Op) : RT :=
  if u = .check then pay (-1)
  else ⟨⟨u.change, -u.change⟩,rz,rz,rz,rz,rz,rz⟩
def restore (u : Op) : RT := if u = .check then pay 1 else noneR

def storeReg (m : Nat) (c : Int) : Reg := ⟨c, valN m - c⟩
def tmpReg (m : Nat) (u : Op) (c : Int) : Reg :=
  if u = .check then rz else storeReg m (c + u.change)

def small (m : Nat) (c : Int) : Prop := 0 ≤ c ∧ c ≤ (m:Int)

theorem small_step (m : Nat) (c : Int) (u : Op) (h : small m c)
    (g : u.allows c) : small (m+1) (c + u.change) := by
  cases u <;> simp [small, Op.change, Op.allows] at * <;> omega

macro "reg_test" : tactic =>
  `(tactic| (simp [regs, plays, legal, leave, gap, lastAct, head4, rp, regOK, valN, rz,
    Op.allows, Op.change, small, storeReg, tmpReg, front, restore, noneR, addR, pay] at * <;> grind (splits := 50)))

theorem front_plan (m : Nat) (u : Op) (c : Int) (h : small m c) (g : u.allows c) :
    regs (front u) (storeReg m c) (m+2) (tmpReg m u c) := by cases u <;> reg_test

theorem second_plan (m : Nat) (u : Op) (c : Int) (h : small m c) (g : u.allows c) :
    regs (restore u) (tmpReg m u c) (m+2) (storeReg m (c + u.change)) := by cases u <;> reg_test

theorem valid_op (m : Nat) (u : Op) (c : Int) (h : small m c)
    (v : regOK (lastAct rp (front u) (storeReg m c) (m+2))) : u.allows c := by
  cases u <;> reg_test

theorem add_plan (m : Nat) (c : Int) (h : small (m+1) c) :
    regs addR (storeReg m c) (m+2) (storeReg (m+1) c) := by reg_test

theorem idle_plan (m : Nat) (c : Int) (h : small m c) :
    regs noneR (storeReg m c) (m+2) (storeReg m c) := by reg_test

theorem drain_plan (m : Nat) :
    regs (pay (-1)) (storeReg m 0) (m+2) rz := by reg_test

theorem valid_end (m : Nat) (c : Int) (h : small m c)
    (v : regOK (lastAct rp (pay (-1)) (storeReg m c) (m+2))) : c = 0 := by reg_test

end RC3
