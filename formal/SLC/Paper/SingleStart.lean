import SLC.Paper.ReachableSignal

/-!
# One prescribed coordinate for the signal loop in Theorem 56

The extra coordinate is initially zero. At both ends it majorizes
all the absolute initial residuals. Arbitrarily increasing its value
at the middle point of a reachable two-edge path rules out both signs
of its coefficient in a decreasing affine function.
-/

namespace SLC.SingleStart

open Bellman FlowRows FirstComponent SignalBridge GatedRows

variable {r : ℕ}
abbrev X (r : ℕ) := State (Pair r)
abbrev Point (r : ℕ) := X r × ℝ

variable (A : Model ℚ r) (T : Finset (Row A → ℚ))
    (v μ : V ℚ r) (i : Fin r) (D : ℝ → Prop) (dom : ∀ n : ℕ, D n) (L : ℕ)

noncomputable def residuals (x : X r) : (Bool ⊕ (Bool × Fin r)) → ℝ
  | .inl false => x.p
  | .inl true => x.q - x.h
  | .inr (false,k) => x.y.1 k - x.h * v k
  | .inr (true,k) => x.y.2 k - x.h * Signal.basis i k

def Valid (x : X r) (b : ℝ) : Prop :=
  D b ∧ 0 ≤ b ∧ ∀ j, |residuals v i x j| ≤ b

theorem zero_iff (x : X r) (d : D 0) :
    Valid v i D x 0 ↔ x.p = 0 ∧ x.q = x.h ∧
      x.y = (scale x.h (liftVec ℝ v),scale x.h (Signal.basis i)) := by
  constructor
  · rintro ⟨_,_,h⟩
    have e (j) : residuals v i x j = 0 := abs_nonpos_iff.mp (h j)
    exact ⟨e (.inl false),sub_eq_zero.mp (e (.inl true)),
      Prod.ext (funext fun k => sub_eq_zero.mp (e (.inr (false,k))))
        (funext fun k => sub_eq_zero.mp (e (.inr (true,k))))⟩
  · rintro ⟨p,q,y⟩
    refine ⟨d,le_rfl,?_⟩
    rintro (b|⟨b,k⟩) <;> cases b <;> simp [residuals,p,q,y,scale,liftVec]

include dom in
theorem arbitrarily_large (x : X r) (lower : ℝ) :
    ∃ b, Valid v i D x b ∧ lower < b := by
  classical
  obtain ⟨m,hm⟩ := exists_nat_gt
    (max lower (∑ j, |residuals v i x j|))
  refine ⟨m,⟨dom m,Nat.cast_nonneg _,fun j => ?_⟩,(lt_of_le_of_lt (le_max_left _ _) hm)⟩
  exact (Finset.single_le_sum (fun k _ => abs_nonneg (residuals v i x k))
    (Finset.mem_univ j)).trans ((le_max_right _ _).trans hm.le)

def Step (x z : Point r) : Prop :=
  LinearStep A T v μ D L x.1 z.1 ∧ Valid v i D x.1 x.2 ∧ Valid v i D z.1 z.2

/-- The initial set has just one equality. All other constraints are
part of the transition relation. -/
inductive Seen : Point r → Prop
  | start {x} : x.2 = 0 → Seen x
  | next {x z} : Seen x → Step A T v μ i D L x z → Seen z

def Live (x z : Point r) : Prop := Seen A T v μ i D L x ∧ Step A T v μ i D L x z

local notation "Access" => Accessible A T v μ i D L
local notation "Base" => LinearStep A T v μ D L
local notation "Visits" => Seen A T v μ i D L
local notation "OnEdge" => Live A T v μ i D L

include dom in
theorem project {x z : Point r} (h : OnEdge x z) : Access x.1 ∧ Base x.1 z.1 := by
  refine ⟨?_,h.2.1⟩
  obtain ⟨visit,edge⟩ := h
  induction visit generalizing z with
  | @start x e =>
    obtain ⟨p,q,y⟩ := (zero_iff v i D x.1 (by simpa using dom 0)).mp (e ▸ edge.2.1)
    exact .start edge.1.source p q y edge.1.src
  | next _ e ih => exact .step (ih e) e.1

include dom in
theorem lift_state {x : X r} (h : Access x) :
    ∃ b, Visits (x,b) ∧ Valid v i D x b := by
  induction h with
  | @start x _ p q y _ =>
    exact ⟨0,.start rfl,(zero_iff v i D x (by simpa using dom 0)).mpr ⟨p,q,y⟩⟩
  | @step x z _ e ih =>
    obtain ⟨b,s,w⟩ := ih
    obtain ⟨a,u,_⟩ := arbitrarily_large v i D dom z 0
    exact ⟨a,s.next ⟨e,w,u⟩,u⟩

include dom in
theorem projected_edges (x z : X r) :
    (∃ b a, OnEdge (x,b) (z,a)) ↔ Access x ∧ Base x z := by
  constructor
  · rintro ⟨_,_,h⟩
    exact project A T v μ i D dom L h
  · rintro ⟨r,e⟩
    obtain ⟨b,s,w⟩ := lift_state A T v μ i D dom L r
    obtain ⟨a,u,_⟩ := arbitrarily_large v i D dom z 0
    exact ⟨b,a,s,e,w,u⟩

include dom in
/-- Increasing the middle coordinate while keeping both endpoints fixed
is possible even when the state domain is the integer lattice. -/
theorem zero_coefficient (hv : Cube v) (f : X r → ℝ) (β : ℝ)
    (dec : ∀ x z, OnEdge x z → 1 ≤ f x.1 + β*x.2 - (f z.1 + β*z.2)) :
    β = 0 := by
  have e := paired (A := system A T v μ i D dom) (L := L) dom 0 0
  rw [← all_eq A T v μ i D dom L hv] at e
  obtain ⟨⟨rx,xy⟩,_,yz⟩ := e
  obtain ⟨b,s,w⟩ := lift_state A T v μ i D dom L rx
  have use {x y z : X r} {b : ℝ} (s : Visits (x,b)) (w : Valid v i D x b)
      (xy : Base x y) (yz : Base y z) : β = 0 := by
    obtain ⟨c,u,_⟩ := arbitrarily_large v i D dom z 0
    rcases lt_trichotomy β 0 with neg|eq|pos
    · obtain ⟨m,v',gt⟩ := arbitrarily_large v i D dom y ((1+f z+β*c-f y)/β)
      have bad := dec (y,m) (z,c) ⟨s.next ⟨xy,w,v'⟩,yz,v',u⟩
      dsimp only at bad
      linarith only [bad,(div_lt_iff_of_neg neg).mp gt]
    · exact eq
    · obtain ⟨m,v',gt⟩ := arbitrarily_large v i D dom y ((f x+β*b-f y-1)/β)
      have bad := dec (x,b) (y,m) ⟨s,xy,w,v'⟩
      dsimp only at bad
      linarith only [bad,(div_lt_iff₀ pos).mp gt]
  exact use s w xy yz

include dom in
theorem first_iff (hv : Cube v) (f : X r → ℝ) (β : ℝ) :
    (∀ x z, OnEdge x z → 1 ≤ f x.1 + β*x.2 - (f z.1 + β*z.2)) ↔
      β = 0 ∧ ∀ x z, Access x ∧ Base x z → 1 ≤ f x - f z := by
  constructor
  · intro h
    have e := zero_coefficient A T v μ i D dom L hv f β h
    refine ⟨e,fun x z hz => ?_⟩
    obtain ⟨b,a,t⟩ := (projected_edges A T v μ i D dom L x z).mpr hz
    simpa [e] using h (x,b) (z,a) t
  · rintro ⟨rfl,d⟩ x z h
    simpa using d _ _ (project A T v μ i D dom L h)

/-- The supplied clock, a positive tuple, the first-component obstruction,
and the runtime bound now use only the one equality b = 0 at time zero. -/
def Outcome (E : Point r → Point r → Prop) (O : ℕ → Prop) : Prop :=
  ((∀ x z, E x z → 0 ≤ x.1.c ∧ 1 ≤ x.1.c - z.1.c) ↔ ∀ j, ¬ O j) ∧
  ((∃ N, ∀ j ≥ N, ¬ O j) → ∃ B : ℕ, ∀ x z, E x z →
    0 ≤ x.1.c + B*x.1.q ∧ 1 ≤ x.1.c + B*x.1.q - (z.1.c+B*z.1.q)) ∧
  ((∀ N : ℕ, ∃ j ≥ N, O j) → ∀ (f : ℝ → ℝ → Pair r → ℝ) (p q c β : ℝ),
    let F := fun x : X r => f x.h x.s x.y + p*x.p + q*x.q + c*x.c
    ¬ ∀ x z, E x z → 1 ≤ F x.1 + β*x.2 - (F z.1 + β*z.2)) ∧
  (∀ (w : ℕ → Point r) (n : ℕ), (w 0).2 = 0 →
    (∀ t < n, E (w t) (w (t+1))) → n ≤ 2*⌊(w 0).1.c / 2⌋₊ + 1)

include dom in
theorem transfer {O : ℕ → Prop} (hv : Cube v)
    (out : ReachableSignal.Results (fun x z => Access x ∧ Base x z) O) :
    Outcome OnEdge O := by
  obtain ⟨clock,finite,inf,len⟩ := out
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · intro good
    apply clock.mp
    intro x z e
    obtain ⟨b,a,t⟩ := (projected_edges A T v μ i D dom L x z).mpr e
    exact good (x,b) (z,a) t
  · intro no x z e
    exact clock.mpr no _ _ (project A T v μ i D dom L e)
  · intro short
    obtain ⟨B,hB⟩ := finite short
    exact ⟨B,fun _ _ e => hB _ _ (project A T v μ i D dom L e)⟩
  · intro many f p q c β F dec
    exact inf many f p q c ((first_iff A T v μ i D dom L hv F β).mp dec).2
  · intro w n h0 steps
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      have e := (steps 0 (Nat.succ_pos _)).2.2.1
      rw [h0] at e
      have p := ((zero_iff v i D _ (by simpa using dom 0)).mp e).1
      exact len (fun t => (w t).1) _ p
        (fun j hj => project A T v μ i D dom L (steps j hj))

/-- The 8 data coordinates, 5 controls and one extra coordinate. -/
theorem fourteen (M : Model ℚ 4) :
    ∃ U : Finset (Row M → ℚ), ∀ (a b : V ℚ 4), Cube a → Prob b →
    ∀ (l : ℕ) (C δ : ℝ), 2 ≤ l → 0 < C → 0 < δ → C < (l : ℝ)^2 →
    ∀ O, Encodes M a b 2 O C δ →
      Outcome (Live M U a b 2 onZ l) O ∧
      Outcome (Live M U a b 2 onQ l) O ∧
      Outcome (Live M U a b 2 onR l) O := by
  obtain ⟨U,hu⟩ := ReachableSignal.linear_results M
  refine ⟨U,fun a b ha hb l C δ hl cp dp gap O enc => ?_⟩
  have out := hu a b ha hb l C δ hl cp dp gap O enc
  exact ⟨transfer M U a b 2 onZ naturalsZ l ha (out onZ naturalsZ),
    transfer M U a b 2 onQ naturalsQ l ha (out onQ naturalsQ),
    transfer M U a b 2 onR naturalsR l ha (out onR naturalsR)⟩

end SLC.SingleStart
