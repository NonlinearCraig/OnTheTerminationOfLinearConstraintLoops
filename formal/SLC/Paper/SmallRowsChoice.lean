import SLC.Paper.SmallRowsBudget
import SLC.Rows

/-!
# Closing a cycle at the first outgoing selector

An arbitrary relation fitting the encoding is sufficient for this part of
Appendix B. In particular the branching theorem applies to all integer
states, including those never reached from a distinguished endpoint.
-/

namespace RC3.SmallRows

open SLC SLC.Budgets

variable {V T : Type} [DecidableEq V]

def target (step : Table V) (e : V × Bool) : V := (step e.1 e.2).1

structure Encoding (step : Table V) (P Q : V) (R : T → T → Prop)
    (put : V × Bool → Cash → T) : Prop where
  unique : ∀ {e f x y}, put e x = put f y → e = f ∧ x = y
  iff : ∀ x y, R x y ↔ ∃ e f a b, x = put e a ∧ y = put f b ∧
    target step e = f.1 ∧ Motion step P Q e a b

variable {step : Table V} {P Q : V} {R : T → T → Prop}
    {put : V × Bool → Cash → T}

theorem Motion.functional {e : V × Bool} {x y z : Cash}
    (h : Motion step P Q e x y) (k : Motion step P Q e x z) : y = z := by
  obtain ⟨_,_,a,b,c⟩ := h
  obtain ⟨_,_,d,f,g⟩ := k
  have eql := a.symm.trans d
  rw [eql] at b c
  exact Prod.ext eql (Prod.ext (by omega) (by omega))

namespace Encoding

variable (E : Encoding step P Q R put)
include E

theorem two_successors {x y z w : T} (hy : R x y) (hz : R x z) (hw : R x w) :
    y = z ∨ y = w ∨ z = w := by
  obtain ⟨e,f,a,b,rfl,rfl,ef,ab⟩ := (E.iff _ _).mp hy
  obtain ⟨e',g,a',c,eq,rfl,eg,ac⟩ := (E.iff _ _).mp hz
  obtain ⟨e'',k,a'',d,eq',rfl,ek,ad⟩ := (E.iff _ _).mp hw
  obtain ⟨rfl,rfl⟩ := E.unique eq
  obtain ⟨rfl,rfl⟩ := E.unique eq'
  rw [← ab.functional ac, ← ab.functional ad]
  have choices : f.2 = g.2 ∨ f.2 = k.2 ∨ g.2 = k.2 := by
    cases f.2 <;> cases g.2 <;> cases k.2 <;> simp
  rcases choices with h|h|h
  · exact .inl (by rw [show f = g from Prod.ext (ef.symm.trans eg) h])
  · exact .inr (.inl (by rw [show f = k from Prod.ext (ef.symm.trans ek) h]))
  · exact .inr (.inr (by rw [show g = k from Prod.ext (eg.symm.trans ek) h]))

theorem project_run (h : Nontermination R) : Nontermination (Paid step P Q) := by
  obtain ⟨_,z,_,run⟩ := h
  have repr (i : Nat) : ∃ e a, z i = put e a := by
    obtain ⟨e,_,a,_,eq,_⟩ := (E.iff _ _).mp (run i)
    exact ⟨e,a,eq⟩
  choose e a rep using repr
  refine ⟨_,fun i => ((e i).1,a i),rfl,fun i => ?_⟩
  obtain ⟨u,v,b,c,eq,eq',link,m⟩ := (E.iff _ _).mp (run i)
  obtain ⟨rfl,rfl⟩ := E.unique ((rep i).symm.trans eq)
  obtain ⟨rfl,rfl⟩ := E.unique ((rep (i+1)).symm.trans eq')
  exact ⟨(e i).2,link,m⟩

theorem lift_walk {x y : Loc V} (w : Walk (Paid step P Q) x y) (endBit : Bool) :
    ∃ bit, Walk R (put (x.1,bit) x.2) (put (y.1,endBit) y.2) := by
  induction w with
  | nil => exact ⟨endBit,.nil _⟩
  | @cons x z y h _ ih =>
    obtain ⟨bit,link,m⟩ := h
    obtain ⟨next,w⟩ := ih
    exact ⟨bit,.cons ((E.iff _ _).mpr ⟨(x.1,bit),(z.1,next),_,_,rfl,rfl,link,m⟩) w⟩

theorem lift_cycle (h : Cycle (Paid step P Q)) : Cycle R := by
  obtain ⟨x,y,⟨b,dst,m⟩,w⟩ := h
  obtain ⟨c,path⟩ := E.lift_walk w b
  exact ⟨_,_,(E.iff _ _).mpr ⟨(x.1,b),(y.1,c),_,_,rfl,rfl,dst,m⟩,path⟩

theorem equivalences (pq : P ≠ Q) (hp : step P false = (P,idle))
    (hq : step Q false = (Q,idle)) (back : step Q true = (P,idle)) :
    (Walk (Edge step) (P,blank) (Q,blank) ↔ Cycle R) ∧ (Cycle R ↔ Nontermination R) := by
  have inf (c : Cycle R) : Nontermination R := by
    obtain ⟨x,hx⟩ := c.infinite
    exact ⟨_,x,rfl,hx⟩
  have forward (w : Walk (Edge step) (P,blank) (Q,blank)) :=
    E.lift_cycle (cycle_of_path pq hp hq back w)
  have reverse (h : Nontermination R) := path_of_run hp hq (E.project_run h)
  exact ⟨⟨forward,fun c => reverse (inf c)⟩,⟨inf,fun h => forward (reverse h)⟩⟩

end Encoding

end RC3.SmallRows

