import SLC.ControlWords

/-!
# Exact visits at genuine roots of a compiled controller

Internal vertices associated with a one-letter shape have no incoming
path from a root. They are nevertheless allowed as initial states.
Their mark may be P or Q. After a visit to the other mark, they cannot
account for the next exact visit.
-/

namespace SLC.ControlVisits

open SLC.Physical
open SLC.Blocks (Shape Vertex root compile)
open SLC.Budgets (Mark)
open SLC.RoundGraph
open SLC.PhysicalBudgets (Emits Report)

variable {H R : Type}

def Marked (m : Mark) : Shape (Letter R) → Prop
  | .single a => a.mark = m
  | .init a b c d e f g h =>
    a.mark = m ∧ b.mark = .other ∧ c.mark = .other ∧ d.mark = .other ∧
      e.mark = .other ∧ f.mark = .other ∧ g.mark = .other ∧ h.mark = .other
  | .slot a b c d e =>
    a.mark = m ∧ b.mark = .other ∧ c.mark = .other ∧ d.mark = .other ∧ e.mark = .other

private def inner : Shape (Letter R) → Mark
  | .single a => a.mark
  | _ => .other

def stamp (f : H → Bool → H × Shape (Letter R)) (mark : H → Mark) : Vertex H → Mark
  | .root h => mark h
  | .inside h b _ => inner (f h b).2

variable {f : H → Bool → H × Shape (Letter R)} {mark : H → Mark}

theorem stamp_eq (ok : ∀ h b, Marked (mark h) (f h b).2) (v : Vertex H) (b : Bool) :
    (compile f v b).2.mark = stamp f mark v := by
  cases v with
  | root h =>
    have k := ok h b
    rw [compile,stamp]
    cases e : (f h b).2 <;> rw [e] at k
    · exact k
    · exact k.1
    · exact k.1
  | inside h c s =>
    have k := ok h c
    rw [compile,stamp]
    cases e : (f h c).2 <;> rw [e] at k
    · cases s <;> cases b <;> rfl
    · obtain ⟨_,a,d,i,j,l,m,n⟩ := k
      cases s <;> cases b <;> first | exact a | exact d | exact i | exact j | exact l | exact m | exact n
    · obtain ⟨_,a,d,i,j⟩ := k
      cases s <;> cases b <;> first | exact a | exact d | exact i | exact j

private def Region (f : H → Bool → H × Shape (Letter R)) (m : Mark) : Vertex H → Prop
  | .root _ => True
  | .inside h b _ => inner (f h b).2 = .other ∨ inner (f h b).2 = m

private theorem region_step (m : Mark) (v : Vertex H) (b : Bool)
    (h : Region f m v) : Region f m (compile f v b).1 := by
  cases v with
  | root u =>
    rw [compile]
    cases e : (f u b).2
    · exact trivial
    · change Region f m (.inside u b .second)
      rw [Region,e]
      exact .inl rfl
    · change Region f m (.inside u b .loop)
      rw [Region,e]
      exact .inl rfl
  | inside u c s =>
    cases s <;> cases b <;> first | exact h | exact trivial

def At (h : H) (x : Vertex H × State R) : Prop := x.1 = root h ∧ x.2.core = Core.zero
def view (R : Type) (h : H) : View (Vertex H × State R) :=
  ⟨At h,fun x => x.2.B.toNat,fun x => x.2.pulse⟩

variable [Fintype R] {a : R} {p : ℕ}

private theorem reach_root {x : ℕ → Vertex H × State R}
    (run : ∀ i, Edge a p (compile f) (x i) (x (i+1))) {i j : ℕ} (ij : i ≤ j)
    {m n : Mark} (mn : m ≠ n) (no : n ≠ .other)
    (hi : PhysicalBudgets.At (stamp f mark) m (x i))
    (hj : PhysicalBudgets.At (stamp f mark) n (x j))
    {q : H} (unique : ∀ h, mark h = n → h = q) : At q (x j) := by
  have reg (k : ℕ) (hk : i ≤ k) : Region f m (x k).1 := by
    induction k, hk using Nat.le_induction with
    | base =>
      have hm := hi.1
      cases e : (x i).1 with
      | root => exact trivial
      | inside => rw [e,stamp] at hm; exact .inr hm
    | succ k _ ih =>
      obtain ⟨b,e,_⟩ := run k
      rw [← e]
      exact region_step m _ _ ih
  refine ⟨?_,hj.2⟩
  have he := hj.1
  have hr := reg j ij
  cases e : (x j).1 with
  | root h =>
    rw [e,stamp] at he
    rw [unique h he]
  | inside =>
    rw [e,stamp] at he
    rw [e,Region,he] at hr
    exact (hr.elim no mn.symm).elim

theorem visits {P Q : H} (ok : ∀ h b, Marked (mark h) (f h b).2)
    (hp : ∀ h, mark h = .P → h = P) (hq : ∀ h, mark h = .Q → h = Q) :
    Visits (Edge a p (compile f)) (At P) ∧ Visits (Edge a p (compile f)) (At Q) := by
  constructor
  · intro x run
    obtain ⟨i,_,_,hi⟩ := (PhysicalBudgets.exact_visits (stamp_eq ok) run 0).2
    obtain ⟨j,ij,_,hj⟩ := (PhysicalBudgets.exact_visits (stamp_eq ok) run i).1
    exact ⟨j,reach_root run ij (by decide) (by decide) hi hj hp⟩
  · intro x run
    obtain ⟨i,_,_,hi⟩ := (PhysicalBudgets.exact_visits (stamp_eq ok) run 0).1
    obtain ⟨j,ij,_,hj⟩ := (PhysicalBudgets.exact_visits (stamp_eq ok) run i).2
    exact ⟨j,reach_root run ij (by decide) (by decide) hi hj hq⟩

/-- Between a genuine root and the first visit to q, no edge can emit
the mark of q. Unused internal states cannot occur in this interval. -/
theorem no_mark {h q : H} {m : Mark} {x : ℕ → Vertex H × State R}
    {w : List (Letter R)} (ok : ∀ h b, Marked (mark h) (f h b).2)
    (unique : ∀ v, mark v = m → v = q) (ne : m ≠ .other)
    (em : Emits a p (compile f) x w) (start : (x 0).1 = root h)
    (avoid : ∀ i < w.length, (x i).1 ≠ root q) : ∀ l ∈ w, l.mark ≠ m := by
  have reg (i : ℕ) (hi : i ≤ w.length) : Region f .other (x i).1 := by
    induction i with
    | zero => rw [start]; exact trivial
    | succ i ih =>
      obtain ⟨b,eq,_⟩ := em i hi
      have e := region_step .other _ b (ih (by omega))
      rw [eq] at e
      exact e
  intro l hl eq
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hl
  obtain ⟨b,hb,_⟩ := em i hi
  have tag := stamp_eq ok (x i).1 b
  rw [hb] at tag
  have atx := tag.symm.trans eq
  have good := reg i hi.le
  cases e : (x i).1 with
  | root v =>
    rw [e,stamp] at atx
    exact avoid i hi (e.trans (congrArg root (unique v atx)))
  | inside =>
    rw [e,stamp] at atx
    rw [e,Region,atx] at good
    exact good.elim ne ne

/-- A finite trial is read only between genuine roots. -/
def Reports (a : R) (p : ℕ) (f : H → Bool → H × Shape (Letter R))
    (P Q : H) (r : ℕ) (valid : ℕ → ℕ → Prop) : Prop :=
  ∀ (x : ℕ → Vertex H × State R) (w : List (Letter R)) (q : ℕ),
    Emits a p (compile f) x w → Tour (At P) (At Q) x q w.length →
      ∃ d, Report p r valid (x 0).2.B w d

theorem reads {P Q : H} {r : ℕ} {valid : ℕ → ℕ → Prop}
    (ok : ∀ h b, Marked (mark h) (f h b).2)
    (hp : ∀ h, mark h = .P → h = P) (hq : ∀ h, mark h = .Q → h = Q)
    (rep : Reports a p f P Q r valid) :
    Reads (Edge a p (compile f)) (view R P) p r valid := by
  obtain ⟨vp,vq⟩ := visits (a := a) (p := p) ok hp hq
  apply Reads.of_tours vp vq
  intro x q n h tour
  obtain ⟨w,rfl,em⟩ := PhysicalBudgets.record h
  obtain ⟨d,rd⟩ := rep x w q em tour
  have len : (d.word p r).length = w.length := by rw [← rd.ticks,List.length_map]
  have clock := em.pulse (len ▸ d.positive p r)
  rw [rd.ticks] at clock
  exact ⟨d,len,tour.endP,congrArg Int.toNat em.traces.2.2.2,rd.input,rd.registers,
    rd.trial,clock.1,by rw [len]; exact clock.2⟩

end SLC.ControlVisits
