import SLC.Paper.GatedRows
import SLC.Paper.ChargeBound

/-!
# Verification and synthesis on the reachable edges of the signal loop

The projected rows are fixed before choosing the initial vectors, domain
and output predicate. The reduction from a program to a Bellman model
with the required gap is outside this result.
-/

namespace SLC.ReachableSignal

open FirstComponent SignalBridge GatedRows Bellman FlowRows

variable {Y : Type} {A : Data Y} {L : ℕ} {D : ℝ → Prop} {g : ℕ → ℝ}

/-- One positive signal defeats the supplied clock alone, including on
integer points. A nonpositive upper bound at every stage suffices. -/
theorem clock_iff (dom : ∀ n : ℕ, D n) (hl : 2 ≤ L)
    (box : ∀ h j y, 0 ≤ h → Path A h j y → -h ≤ A.signal y ∧ A.signal y ≤ h)
    (upper : ∀ h j y, 0 ≤ h → Path A h j y → A.signal y ≤ h*g j)
    (hit : Attained A L g) :
    (∀ x z, All A D L x z → 0 ≤ x.c ∧ 1 ≤ x.c-z.c) ↔ ∀ j, g j ≤ 0 := by
  constructor
  · intro good j
    by_contra! pos
    obtain ⟨k,a,y,hk,path,val,eq⟩ := hit j pos 0
    have kp : 0 < k := by exact_mod_cast hk
    have lp : 0 < L := by omega
    have hp : 0 < L^(2*j+1)*k := by positivity
    have e := last_edge dom box hp rfl path val
    have drop := (good _ _ e).2
    have gt : (0 : ℝ) < a := by rw [eq]; positivity
    simp only [even,odd,Nat.cast_one] at drop
    linarith only [drop,gt]
  · intro no x z h
    obtain ⟨j,p,_⟩ := phases h.1
    have u := (upper _ _ _ h.2.source.scale p).trans
      (mul_nonpos_of_nonneg_of_nonpos h.2.source.scale (no j))
    exact ⟨h.2.source.clock,by linarith only [u,h.2.charge]⟩

variable {r : ℕ}

/-- A direct formulation on the reachable edges of the linear inequalities. -/
def Results (E : State (Pair r) → State (Pair r) → Prop) (O : ℕ → Prop) : Prop :=
  ((∀ x z, E x z → 0 ≤ x.c ∧ 1 ≤ x.c - z.c) ↔ ∀ j, ¬ O j) ∧
  ((∃ N, ∀ j ≥ N, ¬ O j) →
    ∃ B : ℕ, ∀ x z, E x z → 0 ≤ x.c + B*x.q ∧ 1 ≤ x.c + B*x.q - (z.c+B*z.q)) ∧
  ((∀ N : ℕ, ∃ j ≥ N, O j) → ∀ (f : ℝ → ℝ → Pair r → ℝ) (p q c : ℝ),
    let F := fun x : State (Pair r) => f x.h x.s x.y + p*x.p + q*x.q + c*x.c
    ¬ ∀ x z, E x z → 1 ≤ F x - F z) ∧
  (∀ (w : ℕ → State (Pair r)) (n : ℕ), (w 0).p = 0 →
    (∀ t < n, E (w t) (w (t+1))) → n ≤ 2*⌊(w 0).c / 2⌋₊ + 1)

/-- The same 13 variables and the same projected tests handle verification,
synthesis, and the length bound, with a common choice for all three domains. -/
theorem linear_results (M : Model ℚ 4) :
    ∃ U : Finset (Row M → ℚ), ∀ (v μ : V ℚ 4), Cube v → Prob μ →
    ∀ (L : ℕ) (C δ : ℝ), 2 ≤ L → 0 < C → 0 < δ → C < (L : ℝ)^2 →
    ∀ O, Encodes M v μ 2 O C δ → ∀ D : ℝ → Prop, (∀ n : ℕ, D n) →
    Results (fun x z => Accessible M U v μ 2 D L x ∧ LinearStep M U v μ D L x z) O := by
  obtain ⟨U,hu⟩ := Signal.lemma58 M
  refine ⟨U,?_⟩
  intro v μ hv hp L C δ hl cp dp large O enc D dom
  rw [all_eq M U v μ 2 D dom L hv]
  obtain ⟨_,opt,s⟩ := hu v μ hv hp
  obtain ⟨yes,no⟩ := first M U v μ 2 D dom hv hp opt s hl cp dp large
  refine ⟨?_,?_,?_,?_⟩
  · rw [clock_iff dom hl (fun _ _ _ => bounds M U v μ 2 D dom hv hp)
      (fun _ _ _ => path_upper M U v μ 2 D dom opt) (hit M U v μ 2 D dom L hv hp s)]
    exact ⟨fun h j out => (show 0 < δ/C^j by positivity).not_ge
      (((enc j).1 out).trans (h j)),fun h j => (enc j).2 (h j)⟩
  · rintro ⟨N,hN⟩
    exact yes ⟨N,fun j hj => (enc j).2 (hN j hj)⟩
  · intro inf
    apply no
    intro N
    obtain ⟨j,hj,out⟩ := inf N
    exact ⟨j,hj,(enc j).1 out⟩
  · intro w n p edges
    cases n with
    | zero => exact Nat.zero_le _
    | succ n =>
      exact prefix_bound (fun _ _ _ hh q => (bounds M U v μ 2 D dom hv hp hh q).2)
        w (edges 0 (Nat.succ_pos _)).1 p (fun j hj => (edges j hj).2)

end SLC.ReachableSignal
