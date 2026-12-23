import SLC.Concise.LabelsQuery

/-!
# Replay of the deterministic label table by bounded search

All three finite tests (tightness, labelled feasibility and replay)
are expressed with executable Lean definitions. Enumeration is used
for its semantics. No space or time claim for Lean's list evaluator
is intended.
-/

namespace SLC.Labels
open IntegerHull.Box

variable {n r b m ρ : ℕ} (P : Rows n r) (M : Vec n →+ Vec n)

def candidates (n w : ℕ) : List (Vec n × Vec n) :=
  (points w n).flatMap fun x => (points w n).map (fun y => (x,y))

def accepts (b m : ℕ) (h : Label n r) (z : Vec n × Vec n) : Bool :=
  decide ((∀ i, P.rhs i ≤ P.lhs i z) ∧ compute P M b m z.1 = h)

def representative (b m : ℕ) (h : Label n r) :=
  (candidates n (sizeBound n r b m (labelBits h))).find? (accepts P M b m h)

def search (b m : ℕ) : Table n r := fun h =>
  (representative P M b m h).map fun z => (z.2 - M z.1,compute P M b m z.2)

theorem accepts_iff (hp : Height P (2^b)) (hm : MatrixSize M m)
    (h : Label n r) (z : Vec n × Vec n) :
    accepts P M b m h z ↔ P.Step z.1 z.2 ∧ label P M z.1 = h := by
  rw [accepts,decide_eq_true_eq,compute_eq P M hp hm]
  rfl

theorem representative_sound (hp : Height P (2^b)) (hm : MatrixSize M m)
    {h : Label n r} {z : Vec n × Vec n} (e : representative P M b m h = some z) :
    P.Step z.1 z.2 ∧ label P M z.1 = h :=
  (accepts_iff P M hp hm h z).mp (List.find?_some e)

theorem representative_complete (hp : Height P (2^b)) (hm : MatrixSize M m)
    {h : Label n r} {x y : Vec n} (e : P.Step x y) (eq : label P M x = h) :
    ∃ z, representative P M b m h = some z := by
  cases g : representative P M b m h with
  | some z => exact ⟨z,rfl⟩
  | none =>
    obtain ⟨a,z,step,ok,sa,sz⟩ := short_query P M hp hm h e eq
    have mem : (a,z) ∈ candidates n (sizeBound n r b m (labelBits h)) :=
      List.mem_flatMap.mpr ⟨a,in_points sa,List.mem_map.mpr ⟨z,in_points sz,rfl⟩⟩
    have no := List.find?_eq_none.mp g _ mem
    exact (no ((accepts_iff P M hp hm h _).mpr ⟨step,ok⟩)).elim

theorem search_correct (funct : Functional P) (hp : Height P (2^b)) (hm : MatrixSize M m) :
    Represents P M (search P M b m) := by
  intro x y e
  obtain ⟨z,hz⟩ := representative_complete P M hp hm e rfl
  obtain ⟨f,eq⟩ := representative_sound P M hp hm hz
  obtain ⟨a,c⟩ := determine P M funct f e eq
  rw [search,hz,Option.map_some,compute_eq P M hp hm]
  exact congrArg some (Prod.ext a c)

theorem volume_bits (n r w : ℕ) :
    volume n r (2^w) ≤ 2^((w+2)*r*n) := by
  rw [volume,pow_mul,pow_mul]
  apply Nat.pow_le_pow_left
  apply Nat.pow_le_pow_left
  rw [pow_add]
  have : 0 < 2^w := Nat.pow_pos (by decide)
  omega

theorem offset_bits (h : RealDeviation P M) (hp : Height P (2^b)) (hm : MatrixSize M m)
    (hr : r < 2^ρ) (a : Label n r) (t : ℕ) :
    FitsVec (edgeBits n b ρ + m+n+1) (offset (search P M b m) a t) := by
  rw [offset]
  generalize replay (search P M b m) a t = z
  rw [search]
  cases e : representative P M b m z with
  | none => exact fun i => by change |(0 : ℤ)| ≤ _; rw [abs_zero]; positivity
  | some q =>
    obtain ⟨edge,_⟩ := representative_sound P M hp hm e
    change FitsVec _ (q.2-M q.1)
    obtain ⟨x,y,_,hx,hy,eq,_⟩ := small_edge P M (real_implies_integer P M h) hp hr edge
    rw [eq]
    exact offset_size M hm hx hy

/-- In the forward direction every replayed label stays in the finite
box. In the reverse direction no agreement between the guessed labels
and the eventual integer orbit is required. -/
theorem periodic_search (funct : Functional P) (h : RealDeviation P M)
    (hp : Height P (2^b)) (hm : MatrixSize M m) (hr : r < 2^ρ) :
    let R := 2 ^ radiusBits n b m ρ
    let T := search P M b m
    Nontermination P.Step ↔ ∃ a : Label n r, Inside R a ∧
      ∃ s, 0 < s ∧ s ≤ volume n r R ∧ (∀ j < s, Inside R (replay T a j)) ∧
        Cycle T a s ∧ Passes P M s (offset T a) := by
  intro R T
  have ok := search_correct P M funct hp hm
  constructor
  · rintro ⟨_,x,_,run⟩
    have all := (lemma67 P M funct h hp hm hr).2 x run
    obtain ⟨u,s,pos,len,ret⟩ := collision (fun t => label P M (x t)) R all
    refine ⟨_,all u,s,pos,by omega,fun j _ => ?_,cycle_of_return P M T ok x run pos ret⟩
    rw [replay_run P M T ok x run]
    exact all _
  · rintro ⟨_,_,_,_,_,_,_,pass⟩
    exact run_of_eventual P M pass

end SLC.Labels
