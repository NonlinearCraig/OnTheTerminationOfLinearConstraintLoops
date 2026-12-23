import SLC.Paper.ThreeClockUniversal

/-!
# The first undecidability conclusion of Theorem 67

The input is a literal finite list, one pair of outgoing edges per
vertex, and the two distinguished vertex numbers. Validity includes
closure of the finite vertex set under both choices. Off-list values
of the total lookup function therefore do not affect reachability.
-/

namespace RC3.GraphCode

open SLC SLC.Budgets

abbrev Row := (ℕ × D) × (ℕ × D)
abbrev Input := ℕ × ℕ × List Row

def read (g : Input) (i : ℕ) (b : Bool) : ℕ × D :=
  let e := g.2.2[i]?.getD ((i,idle),(i,idle))
  if b then e.2 else e.1

def Valid (g : Input) : Prop :=
  g.1 < g.2.2.length ∧ g.2.1 < g.2.2.length ∧ g.1 ≠ g.2.1 ∧
  read g g.1 false = (g.1,idle) ∧ read g g.2.1 false = (g.2.1,idle) ∧
  read g g.2.1 true = (g.1,idle) ∧
  ∀ i < g.2.2.length, ∀ b, (read g i b).1 < g.2.2.length ∧ SmallDelta (read g i b).2

def Mutual (g : Input) : Prop :=
  Walk (Edge (read g)) (g.1,blank) (g.2.1,blank) ∧
  Walk (Edge (read g)) (g.2.1,blank) (g.1,blank)

variable (f : Family)

def encode (n : ℕ) : Input :=
  (f.p n,f.q n,(List.range (f.v n)).map fun i => (f.s n i false,f.s n i true))

theorem encode_pr : Primrec (encode f) := by
  have entry (b : Bool) : Primrec (fun z : ℕ × ℕ => f.s z.1 z.2 b) :=
    f.s_pr.comp (Primrec.fst.pair (Primrec.snd.pair (Primrec.const b)))
  exact f.p_pr.pair (f.q_pr.pair
    (Primrec.list_map (Primrec.list_range.comp f.v_pr) ((entry false).pair (entry true)).to₂))

variable (n : ℕ)

theorem read_encode (i : ℕ) (hi : i < f.v n) (b : Bool) :
    read (encode f n) i b = f.s n i b := by
  have h : i < (List.range (f.v n)).length := by simpa
  cases b <;> simp [read,encode,List.getElem?_eq_getElem h]

private theorem commute (i : Fin (f.v n)) (b : Bool) :
    read (encode f n) i.val b = ((f.step n i b).1.val,(f.step n i b).2) :=
  read_encode f n i.val i.isLt b

theorem valid (h : f.Valid n) : Valid (encode f n) := by
  obtain ⟨ne,hp,hq,back,small⟩ := h
  have len : (encode f n).2.2.length = f.v n := by simp [encode]
  unfold Valid
  rw [len]
  refine ⟨f.hp n,f.hq n,fun e => ne (Fin.ext e),?_,?_,?_,?_⟩
  · exact (commute f n (f.P n) false).trans (by rw [hp]; rfl)
  · exact (commute f n (f.Q n) false).trans (by rw [hq]; rfl)
  · exact (commute f n (f.Q n) true).trans (by rw [back]; rfl)
  · intro i hi b
    rw [read_encode f n i hi b]
    exact ⟨f.inside n i b hi,small ⟨i,hi⟩ b⟩

theorem mutual_iff (h : f.Valid n) : Mutual (encode f n) ↔ f.Reaches n := by
  have rel := MapWalk.iff (p := f.P n) (q := f.Q n) Fin.val (commute f n)
    (fun _ e => Fin.ext e)
  have eq := (valid f n h).2.2.2.2.2.1
  have edge : Edge (read (encode f n)) ((encode f n).2.1,blank) ((encode f n).1,blank) :=
    ⟨true,congrArg Prod.fst eq,ok_blank,ok_blank,
      (congrArg (adv blank) (congrArg Prod.snd eq)).trans idle_blank⟩
  exact ⟨fun m => rel.mp m.1,fun p => ⟨rel.mpr p,.cons edge (.nil _)⟩⟩

theorem realize {U : ℕ → Prop} (h : REPred U) :
    ∃ g : ℕ → Input, Primrec g ∧ ∀ i, Valid (g i) ∧ (U i ↔ Mutual (g i)) := by
  obtain ⟨f,hf⟩ := RC3.realize h
  exact ⟨encode f,encode_pr f,fun i => ⟨valid f i (hf i).1,
    (hf i).2.trans (mutual_iff f i (hf i).1).symm⟩⟩

/-- No algorithm decides mutual reachability even just on valid finite
tables with the prescribed waits, return edge and offset bounds. -/
theorem undecidable :
    ¬ ∃ T : Input → Prop, ComputablePred T ∧ ∀ g, Valid g → (T g ↔ Mutual g) := by
  rintro ⟨T,hT,spec⟩
  obtain ⟨u,hu⟩ := Conditional.complete_domain
  obtain ⟨g,hg,hs⟩ := realize hu.1
  exact hu.undecidable (ComputablePred.computable_of_manyOneReducible
    ⟨g,hg.to_comp,fun i => (hs i).2.trans (spec _ (hs i).1).symm⟩ hT)

end RC3.GraphCode
