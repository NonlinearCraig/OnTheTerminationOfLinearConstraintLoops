import SLC.Paper.TilingData

/-!
# The integer edge in Theorem 48

All scalar tests below are linear in the two states for fixed W and b.
Only the local tests are relaxed. The target of the last edge retains
the time and clock bounds, both register pins and the u-box.
-/

namespace SLC.Tiling

open Selectors TimedRows

variable {b W : ℕ}

structure State (b : ℕ) where
  t : ℤ
  clock : Clock ℤ
  A : ℤ
  C : ℤ
  z : ℤ
  δ : ℤ
  row : Axis
  col : Axis
  u : Vec b
  v : Vec b

def relax (W : ℕ) (d : ℤ) : ℤ := (4*(N W : ℤ)+4)*d

structure Bound (W : ℕ) (x : State b) : Prop where
  time : 0 ≤ x.t ∧ x.t ≤ N W
  clk : x.clock.valid (N W)
  words : 0 ≤ x.A ∧ 0 ≤ x.C
  pinC : near x.C x.z x.clock.p
  pinA : near x.A x.z (x.clock.slack W)
  switch : bit x.δ
  delay : x.δ ≤ x.t
  ubox : box x.u

def PairTest (rule : Fin b → Fin b → Bool) (a c : Vec b) (last s : ℤ) : Prop :=
  ∀ i j, rule i j = false → a i + c j ≤ 1 + last + s

def CornerTest (corner : Fin b) (a : Vec b) (r c : Axis) (s : ℤ) : Prop :=
  (r.f+r.l)+(c.f+c.l)-1 ≤ a corner + s

structure Local (T : Table b) (W : ℕ) (x y : State b) (s : ℤ) : Prop where
  vbox : box x.v
  rbox : Axis.Normal W x.row
  cbox : Axis.Normal W x.col
  usum : near (∑ i, x.u i) 1 s
  vsum : near (∑ i, x.v i) 1 s
  pos : near x.t ((W : ℤ)*x.row.a+x.col.a) s
  rf : Axis.Flags W x.row s
  cf : Axis.Flags W x.col s
  horiz : PairTest T.H x.u y.u x.col.l s
  vert : PairTest T.V x.u x.v x.row.l s
  corner : CornerTest T.corner x.u x.row x.col s

structure Edge (T : Table b) (W : ℕ) (x y : State b) : Prop where
  src : Bound W x
  tgt : Bound W y
  time : y.t = x.t+1
  tick : y.clock = x.clock.tick
  wordA : x.A = (b : ℤ)*y.A+digit x.u
  wordC : x.C = (b : ℤ)*y.C+digit x.v
  keep : y.z = x.z
  mode : y.δ = x.δ
  tiles : Local T W x y (relax W x.δ)

theorem pair_iff {rule : Fin b → Fin b → Bool} {i j : Fin b} {a : ℕ} (ha : a < W) :
    PairTest rule (hot i) (hot j) (Axis.mark W a).l 0 ↔
      (a+1 < W → rule i j = true) := by
  constructor
  · intro h hlt
    cases he : rule i j with
    | true => rfl
    | false =>
      have bad := h i j he
      simp [hot,Axis.mark,hlt.ne] at bad
  · intro h x y he
    unfold hot
    simp only [Axis.mark]
    by_cases eq : a+1 = W
    · simp only [eq,if_true]
      split_ifs <;> omega
    · have ne : ¬(x = i ∧ y = j) := by
        rintro ⟨rfl,rfl⟩
        rw [h (by omega)] at he
        contradiction
      simp only [eq,if_false]
      split_ifs <;> omega

theorem corner_iff {i j : Fin b} {r c : ℕ} (hw : 2 ≤ W) (hr : r < W) (hc : c < W) :
    CornerTest i (hot j) (Axis.mark W r) (Axis.mark W c) 0 ↔
      (End W r → End W c → j = i) := by
  rw [CornerTest,Axis.end_value hw hr,Axis.end_value hw hc]
  unfold hot
  by_cases ar : End W r <;> by_cases ac : End W c <;> by_cases e : j = i <;>
    simp [ar,ac,e,Ne.symm]

variable {T : Table b} {x y : State b}

theorem Local.marked {j : ℕ} (h : Local T W x y 0) (ht : x.t = j) :
    x.row = Axis.mark W (j/W) ∧ x.col = Axis.mark W (j%W) := by
  obtain ⟨r,_,er⟩ := Axis.as_index h.rbox h.rf
  obtain ⟨c,hc,ec⟩ := Axis.as_index h.cbox h.cf
  have eq := (near_zero _ _).mp h.pos
  rw [ht,er,ec] at eq
  change (j : ℤ) = (W : ℤ)*r+c at eq
  have hj : j = W*r+c := by exact_mod_cast eq
  obtain ⟨hr',hc'⟩ := location (r := r) hc
  rw [hj,hr',hc']
  exact ⟨er,ec⟩

theorem Local.chosen (h : Local T W x y 0) (u : box x.u) :
    ∃ i j : Fin b, x.u = hot i ∧ x.v = hot j := by
  have hx : Valid x.u := ⟨fun i => (u i).1, (near_zero _ _).mp h.usum⟩
  have hy : Valid x.v := ⟨fun i => (h.vbox i).1, (near_zero _ _).mp h.vsum⟩
  obtain ⟨i,hi,_⟩ := hx.one_hot
  obtain ⟨j,hj,_⟩ := hy.one_hot
  exact ⟨i,j,hi,hj⟩

/-- The affine ranking drops by exactly one on every individual edge. -/
theorem ranking (e : Edge T W x y) :
    0 ≤ (N W : ℤ)-x.t ∧ ((N W : ℤ)-x.t)-((N W : ℤ)-y.t) = 1 := by
  have := e.time
  have := e.src.time
  omega

section Walk

variable {n : ℕ} {w : ℕ → State b} (e : ∀ j < n, Edge T W (w j) (w (j+1)))

include e in
theorem state_trace {j : ℕ} (hj : j ≤ n) :
    (w j).t = (w 0).t+j ∧ (w j).z = (w 0).z ∧ (w j).δ = (w 0).δ := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨t,z,d⟩ := ih (by omega)
    have h := e j hj
    rw [h.time,h.keep,h.mode,t,z,d,Int.natCast_succ,add_assoc]
    exact ⟨rfl,rfl,rfl⟩

include e in
theorem bound_at (hn : 0 < n) {j : ℕ} (hj : j ≤ n) : Bound W (w j) := by
  cases j with
  | zero => exact (e 0 hn).src
  | succ j => exact (e j hj).tgt

theorem upper (h : Path (Edge T W) n) : n ≤ N W := by
  obtain ⟨w,e⟩ := h
  by_cases hn : 0 < n
  · have a := (e 0 hn).src.time
    have b := (bound_at e hn le_rfl).time
    have t := (state_trace e le_rfl).1
    omega
  · omega

end Walk

section Full

variable {w : ℕ → State b} (hw : 2 ≤ W) (e : ∀ j < N W, Edge T W (w j) (w (j+1)))

include hw e in
theorem full_trace {j : ℕ} (hj : j ≤ N W) :
    (w j).t = j ∧ (w j).δ = 0 ∧ (w j).clock = Clock.full (w 0).clock.h j := by
  have hn : 0 < N W := by have := side_lt hw; omega
  have start := (e 0 hn).src
  have final := (bound_at e hn le_rfl).time
  have endt := (state_trace e le_rfl).1
  have t0 : (w 0).t = 0 := by have := start.time; omega
  have d0 : (w 0).δ = 0 := by
    have := start.switch.1
    have := start.delay
    omega
  obtain ⟨t,_,d⟩ := state_trace e hj
  exact ⟨by omega,d.trans d0, Clock.forced (w := fun j => (w j).clock)
    (fun _ h => (bound_at e hn h).clk) (fun i h => (e i h).tick) hj⟩

include hw e in
theorem pins : (w 0).C = (w W).A := by
  have hs := side_lt hw
  have hc := (e 0 (by omega)).src.pinC
  have ha := (e W hs).src.pinA
  rw [(full_trace hw e (Nat.zero_le _)).2.2] at hc
  rw [(full_trace hw e hs.le).2.2,Clock.full_slack] at ha
  simp [Clock.full] at hc ha
  exact hc.trans (((state_trace e hs.le).2.1).symm.trans ha.symm)

include hw e in
theorem local_at {j : ℕ} (hj : j < N W) : Local T W (w j) (w (j+1)) 0 := by
  have h := (e j hj).tiles
  simpa [relax,(full_trace hw e hj.le).2.1] using h

include hw e in
theorem labels :
    ∃ d a : ℕ → Fin b, ∀ j < N W, (w j).u = hot (d j) ∧ (w j).v = hot (a j) := by
  have each (j : ℕ) : ∃ x y : Fin b, j < N W → (w j).u = hot x ∧ (w j).v = hot y := by
    by_cases hj : j < N W
    · obtain ⟨x,y,h⟩ := (local_at hw e hj).chosen (e j hj).src.ubox
      exact ⟨x,y,fun _ => h⟩
    · exact ⟨T.corner,T.corner,fun h => (hj h).elim⟩
  choose d a g using each
  exact ⟨d,a,g⟩

include hw e in
theorem below {d a : ℕ → Fin b}
    (lab : ∀ j < N W, (w j).u = hot (d j) ∧ (w j).v = hot (a j))
    {j : ℕ} (hj : j+W < N W) : a j = d (j+W) := by
  have word (i : ℕ) (hi : i+W < N W) :
      (b : ℤ)*(w (i+1)).C+(a i).val = (w i).C ∧
      (b : ℤ)*(w (i+W+1)).A+(d (i+W)).val = (w (i+W)).A := by
    have h₁ : i < N W := by omega
    exact ⟨by simpa [(lab i h₁).2] using (e i h₁).wordC.symm,
      by simpa [(lab _ hi).1] using (e _ hi).wordA.symm⟩
  have eq (i : ℕ) (hi : i+W ≤ N W) : (w i).C = (w (i+W)).A := by
    induction i with
    | zero => simpa using pins hw e
    | succ i ih =>
      obtain ⟨c,a⟩ := word i (by omega)
      rw [show i+1+W = i+W+1 by omega]
      exact (peel (c.trans ((ih (by omega)).trans a.symm))).2
  obtain ⟨c,g⟩ := word j hj
  exact (peel (c.trans ((eq j hj.le).trans g.symm))).1

end Full

theorem tiled_of_path (hw : 2 ≤ W) (h : Path (Edge T W) (N W)) : Tiled T W := by
  obtain ⟨w,e⟩ := h
  obtain ⟨d,a,lab⟩ := labels hw e
  refine (listing_iff T hw).mpr ⟨d,fun j hj => ?_⟩
  have g := local_at hw e hj
  obtain ⟨r,c⟩ := g.marked (full_trace hw e hj.le).1
  have hr := row_lt hw hj
  have hc := Nat.mod_lt j (by omega : 0 < W)
  obtain ⟨u,v⟩ := lab j hj
  refine ⟨fun hcol => ?_,fun hrow => ?_,?_⟩
  · have a := g.horiz
    rw [u,(lab _ (across hw hj hcol).1).1,c] at a
    exact (pair_iff hc).mp a hcol
  · have a := g.vert
    rw [u,v,r,below hw e lab (down hw hrow).1] at a
    exact (pair_iff hr).mp a hrow
  · have a := g.corner
    rw [u,r,c] at a
    exact (corner_iff hw hr hc).mp a

end SLC.Tiling
