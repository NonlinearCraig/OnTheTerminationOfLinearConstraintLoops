import SLC.Paper.Signal
import SLC.Paper.FirstComponent
import SLC.Paper.ChainLattice

/-!
# From a projected signal to the first-component obstruction

For each fixed horizon we clear the denominators of a rational maximizer,
its value and the geometric budget. The scale is chosen before any clock.
-/

namespace SLC.SignalBridge

open Bellman Signal FirstComponent FlowRows

abbrev Y (r : ℕ) := V ℝ r × V ℝ r

variable {r : ℕ}

def Allowed (D : ℝ → Prop) (y : Y r) : Prop :=
  (∀ k, D (y.1 k)) ∧ (∀ k, D (y.2 k))

variable (A : Model ℚ r) (T : Finset (Row A → ℚ))
    (v μ : V ℚ r) (i : Fin r) (D : ℝ → Prop) (dom : ∀ n : ℕ, D n)

private theorem zero_edge : Signal.Edge A T (0 : ℝ) 0 0 0 0 := by
  constructor
  · simp [CubeAt,MassAt]
  · simp [CubeAt,MassAt]
  · simp [dot]
  · simp [Tests]

private theorem zero_allowed (dom : ∀ n : ℕ, D n) : Allowed D (0 : Y r) := by
  have a : D 0 := by simpa using dom 0
  exact ⟨fun _ => a,fun _ => a⟩

private theorem zero_scale (u : V ℝ r) : scale 0 u = 0 := by
  funext k
  simp [scale]

noncomputable def system (dom : ∀ n : ℕ, D n) : Data (Y r) where
  start h := (scale h (liftVec ℝ v),scale h (Signal.basis i))
  allowed := Allowed D
  Q h y z := Allowed D y ∧ Allowed D z ∧ Signal.Edge A T h y.1 y.2 z.1 z.2
  signal y := Signal.ell (liftVec ℝ v) (liftVec ℝ μ) y.1 y.2
  zero_allowed := by
    rw [zero_scale,zero_scale]
    exact zero_allowed D dom
  zero_step := by
    rw [zero_scale,zero_scale]
    exact ⟨zero_allowed D dom,zero_allowed D dom,zero_edge A T⟩
  zero_value := by simp [ell,dot,scale]


variable {h : ℝ} {j : ℕ} {y : Y r}

theorem to_trail (path : Path (system A T v μ i D dom) h j y) :
    ∃ x m, Trail A T v i h j x m ∧ x j = y.1 ∧ m j = y.2 := by
  induction path with
  | base =>
    exact ⟨fun _ => scale h (liftVec ℝ v),fun _ => scale h (Signal.basis i),
      ⟨rfl,rfl,by intro k hk; omega⟩,rfl,rfl⟩
  | @step n y z _ e ih =>
    obtain ⟨x,m,t,ex,em⟩ := ih
    refine ⟨fun k => if k ≤ n then x k else z.1,
      fun k => if k ≤ n then m k else z.2,⟨?_,?_,?_⟩,by simp,by simp⟩
    · simpa using t.1
    · simpa using t.2.1
    · intro k hk
      by_cases eq : k = n
      · subst k
        simp only [le_refl,↓reduceIte,Nat.not_succ_le_self,ex,em]
        exact e.2.2
      · have lt : k < n := by omega
        simp only [if_pos lt.le,if_pos (show k+1 ≤ n from lt)]
        exact t.2.2 k lt

theorem of_trail {x m : ℕ → V ℝ r} (t : Trail A T v i h j x m)
    (ok : ∀ k ≤ j, Allowed D (x k,m k)) :
    Path (system A T v μ i D dom) h j (x j,m j) := by
  induction j with
  | zero =>
    have e : (x 0,m 0) = (system A T v μ i D dom).start h := by
      rw [t.1,t.2.1]
      rfl
    rw [e]
    exact .base (by rw [← e]; exact ok 0 le_rfl)
  | succ n ih =>
    exact (ih ⟨t.1,t.2.1,fun k hk => t.2.2 k (by omega)⟩
      (fun k hk => ok k (by omega))).step
        ⟨ok n (by omega),ok _ le_rfl,t.2.2 n (by omega)⟩

theorem bounds (hv : Cube v) (hp : Prob μ) (hh : 0 ≤ h)
    (p : Path (system A T v μ i D dom) h j y) :
    -h ≤ (system A T v μ i D dom).signal y ∧
    (system A T v μ i D dom).signal y ≤ h := by
  obtain ⟨x,m,t,ex,em⟩ := to_trail A T v μ i D dom p
  have b := (trail_bounds A T v μ i hv hp hh t j le_rfl).2.2
  rw [ex,em] at b
  exact abs_le.mp b

noncomputable def g (j : ℕ) : ℝ := Signal.gap A v μ i j

theorem path_upper (opt : Maximum A T v μ i ℝ) (hh : 0 ≤ h)
    (p : Path (system A T v μ i D dom) h j y) :
    (system A T v μ i D dom).signal y ≤ h * g A v μ i j := by
  obtain ⟨x,m,t,ex,em⟩ := to_trail A T v μ i D dom p
  have b := (opt h hh j).1 x m t
  rw [ex,em] at b
  exact b

/-- A denominator for every nonnegative coordinate along the given finite path.
Any natural multiple works, even when some entries vanish. -/
private theorem clear (x : ℕ → V ℚ r) (n : ℕ) :
    ∃ b : ℕ, 0 < b ∧ ∀ h : ℕ, b ∣ h → ∀ k ≤ n, ∀ u : Fin r,
      0 ≤ (x k u : ℝ) → ∃ a : ℕ, (h : ℝ) * (x k u : ℝ) = a := by
  obtain ⟨b,z,hb,eq⟩ := Chain.clear_path x n
  refine ⟨b,hb,?_⟩
  rintro _ ⟨w,rfl⟩ k hk u pos
  have e : ((z k u : ℤ) : ℚ) = (b : ℚ) * x k u := congrFun (eq k hk) u
  have e' : (b : ℝ) * (x k u : ℝ) = (z k u : ℝ) := by exact_mod_cast e.symm
  have hp : (0 : ℝ) ≤ z k u := e' ▸ mul_nonneg (Nat.cast_nonneg _) pos
  have hp' : 0 ≤ z k u := by exact_mod_cast hp
  refine ⟨w * (z k u).toNat,?_⟩
  rw [Nat.cast_mul,mul_comm (b : ℝ),mul_assoc,e',Nat.cast_mul]
  exact congrArg (fun a : ℝ => (w : ℝ)*a) (by exact_mod_cast (Int.toNat_of_nonneg hp').symm)


private theorem scale_trail {x m : ℕ → V ℝ r}
    (t : Trail A T v i (1 : ℝ) j x m) (hh : 0 ≤ h) :
    Trail A T v i h j (scale h ∘ x) (scale h ∘ m) := by
  refine ⟨by simp [t.1,scale_one],by simp [t.2.1,scale_one],?_⟩
  intro k hk
  simpa only [mul_one,Function.comp_apply] using Signal.homogeneous A T hh (t.2.2 k hk)

theorem hit (L : ℕ) (hv : Cube v) (hp : Prob μ) (s : Shared A T v μ i) :
    Attained (system A T v μ i D dom) L (g A v μ i) := by
  intro n pos M
  obtain ⟨x,m,_,_,run,e⟩ := s 1 zero_le_one n
  rw [Rat.cast_one] at run
  rw [Rat.cast_one,one_mul] at e
  obtain ⟨bx,px,hx⟩ := clear x n
  obtain ⟨bm,pm,hm⟩ := clear m n
  obtain ⟨bg,pg,hg⟩ := clear (fun _ => fun _ : Fin 1 => Signal.gap A v μ i n) 0
  obtain ⟨w,hw⟩ := exists_nat_gt M
  let k := bx*bm*bg*w
  have hk : M < (k : ℝ) := by
    have t : w ≤ k := Nat.le_mul_of_pos_left _ (by positivity)
    exact hw.trans_le (Nat.cast_le.mpr t)
  let H := L^(2*n+1)*k
  have dx : bx ∣ H := ⟨L^(2*n+1)*bm*bg*w,by unfold H k; ring⟩
  have dm : bm ∣ H := ⟨L^(2*n+1)*bx*bg*w,by unfold H k; ring⟩
  have dg : bg ∣ H := ⟨L^(2*n+1)*bx*bm*w,by unfold H k; ring⟩
  obtain ⟨a,ha⟩ := hg H dg 0 le_rfl 0 pos.le
  let X := scale (H : ℝ) ∘ liftVec ℝ ∘ x
  let U := scale (H : ℝ) ∘ liftVec ℝ ∘ m
  have ok (l : ℕ) (hl : l ≤ n) : Allowed D (X l,U l) := by
    obtain ⟨cx,cm,_⟩ := trail_bounds A T v μ i hv hp zero_le_one run l hl
    constructor
    · intro u
      obtain ⟨a',e'⟩ := hx H dx l hl u (cx u).1
      change D ((H : ℝ)*(x l u : ℝ))
      rw [e']
      exact dom _
    · intro u
      obtain ⟨a',e'⟩ := hm H dm l hl u (cm.1 u)
      change D ((H : ℝ)*(m l u : ℝ))
      rw [e']
      exact dom _
  refine ⟨k,a,(X n,U n),hk,of_trail A T v μ i D dom
    (scale_trail A T v i run (Nat.cast_nonneg H)) ok,?_,ha.symm⟩
  change ell (liftVec ℝ v) (liftVec ℝ μ) (scale (H : ℝ) (liftVec ℝ (x n)))
    (scale (H : ℝ) (liftVec ℝ (m n))) = a
  rw [ell,dot_scale_left,dot_scale_right,← mul_sub]
  unfold ell at e
  rw [e]
  exact ha


/-- Only the numerical output gap of the supplied model remains.
The relation, scales, paths and clocks are all constructed. -/
theorem first (hv : Cube v) (hp : Prob μ)
    (opt : Maximum A T v μ i ℝ) (s : Shared A T v μ i)
    {L : ℕ} {C δ : ℝ} (hl : 2 ≤ L) (cp : 0 < C) (dp : 0 < δ) (large : C < (L : ℝ)^2) :
    ((∃ N, ∀ j ≥ N, g A v μ i j ≤ 0) → ∃ B, Ranks (system A T v μ i D dom) D L B) ∧
    ((∀ N : ℕ, ∃ j ≥ N, δ/C^j ≤ g A v μ i j) →
      ∀ f p q c, ¬ Decreases (system A T v μ i D dom) D L f p q c) :=
  FirstComponent.lemma59 dom hl cp dp large
    (fun _ _ _ => bounds A T v μ i D dom hv hp)
    (fun _ _ _ => path_upper A T v μ i D dom opt)
    (hit A T v μ i D dom L hv hp s)

/-- Separate the use of the machine's output convention from the ranking
argument. The predicate O records output times, including time zero. -/
def Encodes (O : ℕ → Prop) (C δ : ℝ) : Prop :=
  ∀ j, (O j → δ/C^j ≤ g A v μ i j) ∧ (¬ O j → g A v μ i j ≤ 0)

def Conclusion (L : ℕ) (O : ℕ → Prop) : Prop :=
  ((∃ N, ∀ j ≥ N, ¬ O j) → ∃ B, Ranks (system A T v μ i D dom) D L B) ∧
  ((∀ N : ℕ, ∃ j ≥ N, O j) →
    ∀ f p q c, ¬ Decreases (system A T v μ i D dom) D L f p q c)

/-- One projected relation works for all subdomains of the reals
containing the naturals. The dimensions are 4+4 data and 5 controls. -/
theorem lemma59 (M : Model ℚ 4) :
    ∃ U : Finset (Row M → ℚ), ∀ (v μ : V ℚ 4), Cube v → Prob μ →
    ∀ (L : ℕ) (C δ : ℝ), 2 ≤ L → 0 < C → 0 < δ → C < (L : ℝ)^2 →
    ∀ O, Encodes M v μ 2 O C δ →
    ∀ (D : ℝ → Prop) (dom : ∀ n : ℕ, D n), Conclusion M U v μ 2 D dom L O := by
  obtain ⟨U,hu⟩ := Signal.lemma58 M
  refine ⟨U,?_⟩
  intro v μ hv hp L C δ hl cp dp large O enc D dom
  obtain ⟨_,opt,s⟩ := hu v μ hv hp
  obtain ⟨one,none⟩ := first M U v μ 2 D dom hv hp opt s hl cp dp large
  constructor
  · rintro ⟨N,hN⟩
    exact one ⟨N,fun j hj => (enc j).2 (hN j hj)⟩
  · intro inf
    apply none
    intro N
    obtain ⟨j,hj,out⟩ := inf N
    exact ⟨j,hj,(enc j).1 out⟩


def onZ (x : ℝ) : Prop := ∃ m : ℤ, x = m
def onQ (x : ℝ) : Prop := ∃ q : ℚ, x = q
def onR (_ : ℝ) : Prop := True

theorem naturalsZ (n : ℕ) : onZ n := ⟨n,by simp⟩
theorem naturalsQ (n : ℕ) : onQ n := ⟨n,by simp⟩
theorem naturalsR (n : ℕ) : onR n := trivial

theorem three_domains (M : Model ℚ 4) :
    ∃ U : Finset (Row M → ℚ), ∀ (v μ : V ℚ 4), Cube v → Prob μ →
    ∀ (L : ℕ) (C δ : ℝ), 2 ≤ L → 0 < C → 0 < δ → C < (L : ℝ)^2 →
    ∀ O, Encodes M v μ 2 O C δ →
      Conclusion M U v μ 2 onZ naturalsZ L O ∧
      Conclusion M U v μ 2 onQ naturalsQ L O ∧
      Conclusion M U v μ 2 onR naturalsR L O := by
  obtain ⟨U,hu⟩ := lemma59 M
  refine ⟨U,?_⟩
  intro v μ hv hp L C δ hl cp dp large O enc
  have out := hu v μ hv hp L C δ hl cp dp large O enc
  exact ⟨out onZ naturalsZ,out onQ naturalsQ,out onR naturalsR⟩

end SLC.SignalBridge
