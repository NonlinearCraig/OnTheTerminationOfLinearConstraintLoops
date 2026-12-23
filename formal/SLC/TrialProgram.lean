import SLC.TrialProgramSim
import SLC.TrialProgramTable

/-!
# One complete trial up to the constant-capacity calls

The input and program choices are the observed counts of their increment
operations. The separator and the signed transfer test force the second
choice to equal the matrix parameter. Both directions use the same finite
binary control, including the final growing pair.
-/

namespace SLC.TrialProgram

open Universal (Steps valid pairInput)

variable {R L : Type} {n p B e t : ℕ} [DecidableEq R]
  (P : Program R L n) {w : List (Op R)} {out : Store R}

/-- Contents after choosing e and transferring j units, with c left to move. -/
def pre (e c j : ℕ) : Store R
  | .reg i => pairInput P.a P.f j e i
  | .alpha => e
  | .c => c
  | .scratch _ => 0

theorem pre_zero : pre P 0 0 0 = 0 := by
  funext i
  cases i <;> simp [pre,pairInput]

theorem pre_empty (e j : ℕ) :
    pre P e 0 j = extended e (pairInput P.a P.f j e) := by
  funext i
  cases i <;> rfl

theorem pre_guard (e c j p B : ℕ) (s : ℤ) :
    Guard P.a p B s (pre P e c j) ↔ e ≤ B ∧ (c : ℤ) - j ≤ (p : ℤ) * s := by
  simp [Guard,pre,pairInput]

theorem choose_next (e : ℕ) :
    next (.choose P.f) (pre P e 0 0) = pre P (e+1) 0 0 := by
  funext i
  cases i with
  | reg j =>
    by_cases h : j = P.f
    · subst j; simp [next,pre,pairInput,P.distinct.symm]
    · simp [next,pre,pairInput,h]
  | _ => simp [next,pre]

theorem load_next (e c : ℕ) :
    next .load (pre P e c 0) = pre P e (c+1) 0 := by
  funext i
  cases i <;> simp [next,pre]

theorem move_next (e c j : ℕ) :
    next (.move P.a) (pre P e (c+1) j) = pre P e c (j+1) := by
  funext i
  cases i with
  | reg r =>
    by_cases h : r = P.a
    · subst r; simp [next,pre,pairInput]
    · simp [next,pre,pairInput,h]
  | _ => simp [next,pre]

variable [Fintype R]

def tailCost (n t s : ℕ) := 2*t+1+s+n+1

private theorem transfer_sound (c j : ℕ) (he : e ≤ B) (hp : c+j ≤ p)
    (path : Run P p B .transfer (pre P e c j) w out) :
    c+j = p ∧ out = 0 ∧ ∃ t s, valid P.M P.pc P.a P.f p e t ∧
      s ≤ 2*e+p+t ∧ stats w = ⟨0,0,t,s⟩ ∧ w.length = c+1+tailCost n t s := by
  induction w generalizing c j with
  | nil => cases path
  | cons o w ih =>
    cases path with
    | more edge ok run =>
      cases edge with
      | move =>
        have hc : 0 < c := ok.1
        cases c with
        | zero => contradiction
        | succ c =>
          rw [move_next] at run
          obtain ⟨eq,hy,t,s,hv,hs,rec,hl⟩ := ih c (j+1) (by omega) run
          exact ⟨by omega,hy,t,s,hv,hs,rec,by rw [List.length_cons]; omega⟩
      | claim =>
        have hc : c = 0 := ok.1
        subst c
        have g := ((pre_guard P e 0 j p B (-1)).mp ok.2.1).2
        have eq : j = p := by omega
        subst j
        change Run P p B (.sim P.pc) (pre P e 0 p) w out at run
        rw [pre_empty] at run
        obtain ⟨t,l,x,steps,hy,rec,hl⟩ := simulation_sound P he run
        have hb := steps.input_bound P.distinct
        refine ⟨by omega,hy,t,mass (extended e x),⟨l,x,steps⟩,?_,rec,?_⟩
        · rw [mass_extended]; omega
        · rw [List.length_cons,hl]; unfold tailCost; omega

private theorem chooseD_sound (k : ℕ) (he : e ≤ B)
    (path : Run P p B .selectD (pre P e k 0) w out) :
    out = 0 ∧ ∃ d t s, k+d = p ∧ valid P.M P.pc P.a P.f p e t ∧
      s ≤ 2*e+p+t ∧ stats w = ⟨0,d,t,s⟩ ∧ w.length = d+1+p+1+tailCost n t s := by
  induction w generalizing k with
  | nil => cases path
  | cons o w ih =>
    cases path with
    | more edge ok run =>
      cases edge with
      | moreD =>
        rw [load_next] at run
        obtain ⟨hy,d,t,s,eq,hv,hs,rec,hl⟩ := ih (k+1) run
        exact ⟨hy,d+1,t,s,by omega,hv,hs,by rw [stats,rec]; rfl,
          by rw [List.length_cons]; omega⟩
      | endD =>
        have g := ((pre_guard P e k 0 p B 1).mp ok.2.1).2
        obtain ⟨eq,hy,t,s,hv,hs,rec,hl⟩ := transfer_sound P k 0 he (by omega) run
        exact ⟨hy,0,t,s,eq,hv,hs,rec,by rw [List.length_cons]; omega⟩

private theorem chooseE_sound (k : ℕ)
    (path : Run P p B .selectE (pre P k 0 0) w out) :
    out = 0 ∧ ∃ e t s, k+e ≤ B ∧ valid P.M P.pc P.a P.f p (k+e) t ∧
      s ≤ 2*(k+e)+p+t ∧ stats w = ⟨e,p,t,s⟩ ∧ w.length = e+1+p+1+p+1+tailCost n t s := by
  induction w generalizing k with
  | nil => cases path
  | cons o w ih =>
    cases path with
    | more edge ok run =>
      cases edge with
      | moreE =>
        rw [choose_next] at run
        obtain ⟨hy,e,t,s,he,hv,hs,rec,hl⟩ := ih (k+1) run
        exact ⟨hy,e+1,t,s,by omega,by rwa [show k+(e+1)=k+1+e by omega],
          by omega,by rw [stats,rec]; rfl,by rw [List.length_cons]; omega⟩
      | endE =>
        have he : k ≤ B := ok.2.1.1
        obtain ⟨hy,d,t,s,eq,hv,hs,rec,hl⟩ := chooseD_sound P 0 he run
        rw [Nat.zero_add] at eq
        subst d
        exact ⟨hy,0,t,s,he,hv,hs,rec,by rw [List.length_cons]; omega⟩

/-- All observations are taken from the same actual operation word. -/
structure Report (p B : ℕ) (w : List (Op R)) (out : Store R) : Prop where
  clear : out = 0
  parameter : (stats w).d = p
  input : (stats w).e ≤ B
  prefix_ok : valid P.M P.pc P.a P.f p (stats w).e (stats w).t
  total : (stats w).s ≤ 2*(stats w).e+p+(stats w).t
  length : w.length = (stats w).e+1+p+1+p+1+2*(stats w).t+1+(stats w).s+n+1

theorem sound (path : Run P p B .selectE 0 w out) : Report P p B w out := by
  rw [← pre_zero P] at path
  obtain ⟨hy,e,t,s,he,hv,hs,rec,hl⟩ := chooseE_sound P 0 path
  rw [Nat.zero_add] at he hv hs
  constructor
  · exact hy
  · rw [rec]
  · rw [rec]; exact he
  · rw [rec]; exact hv
  · rw [rec]; exact hs
  · rw [rec,hl]
    dsimp only [tailCost]
    omega

omit [Fintype R] in
theorem Report.capacity {P : Program R L n} (h : Report P p B w out) :
    4+2*w.length = Pulses.capacity p (stats w).e (stats w).t (stats w).s n := by
  rw [h.length]; rfl


omit [Fintype R] in
private theorem transfer_complete (he : e ≤ B) (c j : ℕ) (hp : c+j=p)
    (tail : Run P p B (.sim P.pc) (extended e (pairInput P.a P.f p e)) w 0) :
    ∃ u, Run P p B .transfer (pre P e c j) u 0 ∧ stats u = stats w := by
  induction c generalizing j with
  | zero =>
    rw [Nat.zero_add] at hp
    subst j
    have ok : Legal P.a p B .claim (pre P e 0 p) := by
      refine ⟨rfl,?_,?_⟩
      · simp only [pre_guard,sign]; omega
      · change Guard P.a p B 1 (pre P e 0 p)
        rw [pre_guard]; omega
    refine ⟨.claim :: w,.more .claim ok ?_,rfl⟩
    change Run P p B _ (pre P e 0 p) _ _
    rwa [pre_empty]
  | succ c ih =>
    obtain ⟨u,path,rec⟩ := ih (j+1) (by omega)
    have ok : Legal P.a p B (.move P.a) (pre P e (c+1) j) := by
      refine ⟨Nat.succ_pos _,?_,?_⟩
      · simp only [pre_guard,sign]; omega
      · rw [move_next,pre_guard]; omega
    exact ⟨_ :: u,.more .move ok (by rwa [move_next]),rec⟩

omit [Fintype R] in
private theorem chooseD_complete (he : e ≤ B) (d k : ℕ) (hp : k+d=p)
    (tail : Run P p B .transfer (pre P e p 0) w 0) :
    ∃ u, Run P p B .selectD (pre P e k 0) u 0 ∧
      (stats u).e = (stats w).e ∧ (stats u).t = (stats w).t := by
  induction d generalizing k with
  | zero =>
    rw [Nat.add_zero] at hp
    subst k
    have g : Guard P.a p B 1 (pre P e p 0) := by rw [pre_guard]; omega
    exact ⟨_,.more .endD ⟨trivial,g,g⟩ tail,rfl,rfl⟩
  | succ d ih =>
    obtain ⟨u,path,h₁,h₂⟩ := ih (k+1) (by omega)
    have ok : Legal P.a p B .load (pre P e k 0) := by
      refine ⟨trivial,?_,?_⟩
      · simp only [pre_guard,sign]; omega
      · rw [load_next,pre_guard]; omega
    exact ⟨_ :: u,.more .moreD ok (by rwa [load_next]),h₁,h₂⟩

omit [Fintype R] in
private theorem chooseE_complete (he : e ≤ B) (m k : ℕ) (hk : k+m=e)
    (tail : Run P p B .selectD (pre P e 0 0) w 0) (hzero : (stats w).e = 0) :
    ∃ u, Run P p B .selectE (pre P k 0 0) u 0 ∧
      (stats u).e = m ∧ (stats u).t = (stats w).t := by
  induction m generalizing k with
  | zero =>
    rw [Nat.add_zero] at hk
    subst k
    have g : Guard P.a p B 1 (pre P e 0 0) := by rw [pre_guard]; omega
    exact ⟨_,.more .endE ⟨trivial,g,g⟩ tail,hzero,rfl⟩
  | succ m ih =>
    obtain ⟨u,path,h₁,h₂⟩ := ih (k+1) (by omega)
    have ok : Legal P.a p B (.choose P.f) (pre P k 0 0) := by
      refine ⟨trivial,?_,?_⟩
      · simp only [pre_guard,sign]; omega
      · rw [choose_next,pre_guard]; omega
    exact ⟨_ :: u,.more .moreE ok (by rwa [choose_next]),congrArg Nat.succ h₁,h₂⟩

/-- Every genuine prefix, including the empty one or one ending at halt,
extends to a complete trial with exactly the requested choices. -/
theorem complete (he : e ≤ B) (h : valid P.M P.pc P.a P.f p e t) :
    ∃ w, Run P p B .selectE 0 w 0 ∧ (stats w).e = e ∧ (stats w).t = t := by
  obtain ⟨q,x,steps⟩ := h
  obtain ⟨u,sim,rec⟩ := simulation_complete P p he steps
  obtain ⟨v,moves,hv⟩ := transfer_complete P he p 0 rfl sim
  obtain ⟨z,load,h₁,h₂⟩ := chooseD_complete P he p 0 (Nat.zero_add p) moves
  obtain ⟨w,path,hw,ht⟩ := chooseE_complete P he e 0 (Nat.zero_add e) load
    (by rw [h₁,hv,rec])
  rw [pre_zero] at path
  exact ⟨w,path,hw,by rw [ht,h₂,hv,rec]⟩

theorem trial_iff :
    (∃ w, Slots P p B 0 .selectE 0 w 0 ∧ (stats w).e = e ∧ (stats w).t = t) ↔
      e ≤ B ∧ valid P.M P.pc P.a P.f p e t := by
  have link (w : List (Op R)) : Slots P p B 0 .selectE 0 w 0 ↔ Run P p B .selectE 0 w 0 :=
    slots_iff 0 (fun _ => le_rfl)
  constructor
  · rintro ⟨w,path,rfl,rfl⟩
    have report := sound P ((link w).mp path)
    exact ⟨report.input,report.prefix_ok⟩
  · rintro ⟨he,h⟩
    obtain ⟨w,path,ew,tw⟩ := complete P he h
    exact ⟨w,(link w).mpr path,ew,tw⟩

end SLC.TrialProgram
