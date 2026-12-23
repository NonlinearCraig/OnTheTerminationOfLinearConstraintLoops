import SLC.Example5Path

/-!
Adapted from the project's research/lean54-extra/Extra/FalsePrefix.lean.

# Example 5 up to edge 4007

The true machine alternates an increment and a decrement. Each pair restores the
zero registers and the initial phase, but increases the capacity by four. The path
uses the actual eight preparation edges and all edges of each of the 86 slots.
-/

namespace SLC.Example5

open SLC.Machine SLC.Numeric SLC.Control SLC.Phases SLC.Blocks

def source : Fin 3 → Instr (Fin 3) := ![.inc false 1, .branch false 2 0, .halt]

def initial : Config (Fin 3) := ⟨0,Normalize.input 0 0⟩

private theorem excludes {x : Config (Fin 3)} (h : Halts source x) :
    ¬ (x.pc = 0 ∨ (x.pc = 1 ∧ 0 < x.reg false)) := by
  induction h with
  | @done x endHere =>
    rintro (h|⟨h,_⟩) <;> rw [h] at endHere <;> cases endHere
  | @next x y act _ ih =>
    obtain ⟨cmd,off,eff⟩ := act
    have e := eff false
    apply mt _ ih
    rintro (here|⟨here,positive⟩)
    · rw [here] at off
      change y.pc = 1 ∧ cmd = onCounter false .inc at off
      rw [off.2] at e
      change y.reg false = x.reg false + 1 at e
      exact Or.inr ⟨off.1,by omega⟩
    · rw [here] at off
      change (y.pc = 2 ∧ cmd = onCounter false .test) ∨
        (y.pc = 0 ∧ cmd = onCounter false .dec) at off
      rcases off with ⟨_,eq⟩ | ⟨eq,_⟩
      · rw [eq] at e
        change x.reg false = 0 ∧ _ at e
        omega
      · exact .inl eq

theorem never_halts : ¬ Halts source initial := fun h => excludes h (.inl rfl)

abbrev Lab := Label (Fin 3) 0 0
abbrev Point := Vertex (Hub Lab) × State
def table : Lab → Instr Lab := Normalize.program source 0
def ctl := dispatch table (.orig 0)
def rel := Numeric.Edge (compile ctl)
def startPoint : Point := (root .P,Numeric.zero)

private theorem slotTime {src dst : Hub Lab} {m : Mode} {f : Bool → Op}
    {p : Phase} {s t : State} {n : ℕ} (b : Bool)
    (h : ctl src b = (dst,mapped p (slot m f)))
    (chunk : Chunk m f n (role p s) (role (Phases.next p) t)) :
    Timed rel n (root src,s) (root dst,t) := by
  have hn := chunk.1.size
  have tr : Trace Numeric.Step s (word (ctl src b).2 (n-4)) t := by
    rw [h]
    exact (slot_iff p s t (n-4) m f).mpr (by rwa [Nat.sub_add_cancel hn])
  have len : (word (ctl src b).2 (n-4)).length = n := by
    simp only [h,slot,mapped,word,List.length_cons,List.length_append,List.length_replicate,
      List.length_nil]
    omega
  have path := of_word ctl src b (n-4) tr
  rw [len, h] at path
  exact path

private def regs (n : ℕ) (v : Bool → ℕ) : State := ⟨full n,fun i => encode n (v i)⟩

private theorem instruction {q d : Lab} {s t : State} {p : Phase}
    {n : ℕ} {v u : Bool → ℕ} {cmd : Bool → Cmd}
    (hn : 4 ≤ n) (small : ∀ i, v i < n)
    (offer : Offers d cmd (table q)) (act : ∀ i, Effect (cmd i) (v i) (u i))
    (hs : role p s = regs n v)
    (ht : role (Phases.next (Phases.next p)) t = regs (n+2) u) :
    Timed rel (n+(n+1)) (root (.main q p),s)
      (root (.main d (Phases.next (Phases.next p))),t) := by
  have pair (i : Bool) := (moves_transfer (cmd i) n (n+1) (encode n (v i))
    (encode (n+2) (u i))).mpr
    ((transfer_spec hn (small i) (cmd i) _).mpr (by simpa [encode] using act i))
  choose mid hm using pair
  obtain ⟨b,hb⟩ := choose_of_offer offer p
  obtain ⟨w,hw⟩ := role_surj (Phases.next p) ⟨full (n+1),mid⟩
  refine Timed.append (y := (root (.second d cmd (Phases.next p)),w)) ?_ ?_
  · apply slotTime (p := p) (m := .grow) (f := fun i => .first (cmd i)) b
    · exact hb
    rw [hs,hw]
    exact ⟨grow_ok hn,fun i => (hm i).1⟩
  · apply slotTime (p := Phases.next p) (m := .grow) (f := fun i => .second (cmd i)) false rfl
    rw [hw,ht]
    exact ⟨grow_ok (show 4 ≤ n+1 by omega),fun i => (hm i).2⟩

private def oneReg (i : Bool) : ℕ := if i then 0 else 1
private def low (n : ℕ) : Point := (root (.main (.orig 0) 0),regs n (fun _ => 0))
private def high (n : ℕ) : Point := (root (.main (.orig 1) 2),role 2 (regs n oneReg))

private theorem inc {n : ℕ} (hn : 4 ≤ n) : Timed rel (n+(n+1)) (low n) (high (n+2)) :=
  instruction (q := .orig 0) (d := .orig 1) (p := 0) (cmd := onCounter false .inc)
    (v := fun _ => 0) (u := oneReg) hn (fun _ => Nat.lt_of_lt_of_le (by decide : 0 < 4) hn)
    ⟨rfl,rfl⟩ (by intro i; cases i <;> rfl) rfl rfl

private theorem dec {n : ℕ} (hn : 4 ≤ n) : Timed rel (n+(n+1)) (high n) (low (n+2)) :=
  instruction (q := .orig 1) (d := .orig 0) (p := 2) (cmd := onCounter false .dec)
    (v := oneReg) (u := fun _ => 0) hn
    (by intro i; unfold oneReg; split <;> omega)
    (.inr ⟨rfl,rfl⟩) (by intro i; cases i <;> rfl) rfl rfl

private def elapsed : ℕ → ℕ
  | 0 => 8
  | j+1 => let n := 4 + 4*j
           elapsed j + (n+(n+1)) + ((n+2)+(n+2+1))

private theorem cycles (j : ℕ) : Timed rel (elapsed j) startPoint (low (4+4*j)) := by
  induction j with
  | zero =>
    have warm : Trace Numeric.Step Numeric.zero (word warmup 0) (regs 4 (fun _ => 0)) :=
      (warmup_iff (.orig 0 : Lab) 0 _).mpr ((initialize_iff _ _).mpr rfl)
    exact of_word ctl .P true 0 warm
  | succ j ih =>
    rw [elapsed, show 4+4*(j+1) = 4+4*j+2+2 by omega]
    exact (ih.append (inc (by omega))).append (dec (by omega))

/-- Coordinates in physical order. The two counters stay equal to 1 and 0 from
the last honest increment through the attempted return. -/
def snapshot (a b c d u v w z y₀ y₁ r₀ r₁ : ℤ) : State :=
  ⟨⟨⟨⟨a,u⟩,⟨b,v⟩,⟨c,w⟩,⟨d,z⟩⟩,y₀,y₁⟩,fun i => if i then ⟨0,r₁⟩ else ⟨1,r₀⟩⟩

def before : Point :=
  (root (.main (.orig 1) 2),snapshot 9 0 8100 8461 3 0 (-90) 89 90 0 89 90)

theorem honest : Timed rel 4007 startPoint before := by
  have e : high 90 = before := by
    refine Prod.ext rfl ?_
    apply congrArg₂ State.mk
    · rfl
    · funext i
      cases i <;> rfl
  rw [← e]
  exact (cycles 21).append (inc (by decide))

end SLC.Example5
