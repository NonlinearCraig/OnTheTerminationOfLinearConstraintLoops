import SLC.Paper.Horizon

/-!
# First components on reachable edges (Lemma 59)

Work in ambient real coordinates. The predicate D can restrict the five
control coordinates to integers or rationals. The type Y and relation Q
incorporate the corresponding restrictions and boxes on the data. We use
the two active phases of the rows in (alternation), and keep both (charges).
The interface to the signal construction consists of an upper bound on Q
paths and attainment on arbitrarily large integral scales.
-/

namespace SLC.FirstComponent

variable {Y : Type}

structure Data (Y : Type) where
  start : ℝ → Y
  Q : ℝ → Y → Y → Prop
  signal : Y → ℝ
  allowed : Y → Prop
  zero_allowed : allowed (start 0)
  zero_step : Q 0 (start 0) (start 0)
  zero_value : signal (start 0) = 0

inductive Path (A : Data Y) (h : ℝ) : ℕ → Y → Prop
  | base : A.allowed (A.start h) → Path A h 0 (A.start h)
  | step {i y z} : Path A h i y → A.Q h y z → Path A h (i+1) z

structure State (Y : Type) where
  h : ℝ
  s : ℝ
  p : ℝ
  q : ℝ
  c : ℝ
  y : Y

variable (A : Data Y) (D : ℝ → Prop) (L : ℕ)

structure Box (x : State Y) : Prop where
  domain : D x.h ∧ D x.s ∧ D x.p ∧ D x.q ∧ D x.c
  scale : 0 ≤ x.h
  reserve : 2*x.h ≤ x.s
  phase : 0 ≤ x.p ∧ x.p ≤ x.s
  budget : 0 ≤ x.q
  clock : 0 ≤ x.c

structure Edge (x z : State Y) : Prop where
  source : Box D x
  target : Box D z
  scale : z.h = x.h
  reserve : z.s = x.s
  flip : z.p = x.s-x.p
  shrink : (L : ℝ)*z.q = x.q
  freeze : x.p = 0 → z.y = x.y
  advance : x.p = x.s → A.Q x.h x.y z.y
  charge : 1-A.signal x.y ≤ x.c-z.c
  safety : 1+x.h-(x.s-x.p) ≤ x.c-z.c

inductive Reach : State Y → Prop
  | start {x} : Box D x → x.p = 0 → x.q = x.h → x.y = A.start x.h → A.allowed (A.start x.h) → Reach x
  | step {x z} : Reach x → Edge A D L x z → Reach z

def All (x z : State Y) : Prop := Reach A D L x ∧ Edge A D L x z

def Ranks (B : ℕ) : Prop :=
  ∀ x z, All A D L x z → 0 ≤ x.c + B*x.q ∧ 1 ≤ x.c + B*x.q - (z.c + B*z.q)

/-- This also allows arbitrary nonlinear dependence on the coordinates
that are stationary along the obstructing edges. -/
def Decreases (r : ℝ → ℝ → Y → ℝ) (p q c : ℝ) : Prop :=
  let f := fun x : State Y => r x.h x.s x.y + p*x.p + q*x.q + c*x.c
  ∀ x z, All A D L x z → 1 ≤ f x - f z

variable {A D L}

theorem phases {x : State Y} (reach : Reach A D L x) :
    ∃ j, Path A x.h j x.y ∧
      ((x.p = 0 ∧ (L : ℝ)^(2*j)*x.q = x.h) ∨
       (x.p = x.s ∧ (L : ℝ)^(2*j+1)*x.q = x.h)) := by
  induction reach with
  | @start x _ hp hq hy ok =>
    refine ⟨0,by rw [hy]; exact .base ok,Or.inl ⟨hp,?_⟩⟩
    simpa using hq
  | @step x z _ e ih =>
    obtain ⟨i,u,⟨hp,hq⟩|⟨hp,hq⟩⟩ := ih
    · refine ⟨i,?_,Or.inr ⟨?_,?_⟩⟩
      · rw [e.scale,e.freeze hp]
        exact u
      · rw [e.flip,hp,sub_zero,e.reserve]
      · rw [pow_succ,mul_assoc,e.shrink,e.scale,hq]
    · refine ⟨i+1,?_,Or.inl ⟨?_,?_⟩⟩
      · rw [e.scale]
        exact u.step (e.advance hp)
      · rw [e.flip,hp,sub_self]
      · rw [show 2*(i+1)=2*i+1+1 by omega,pow_succ,mul_assoc,e.shrink,e.scale,hq]

private theorem cap (a : ℕ → ℝ) (n : ℕ) : ∃ B : ℕ, ∀ j < n, a j ≤ B := by
  induction n with
  | zero => exact ⟨0,fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ n ih =>
    obtain ⟨b,hb⟩ := ih
    obtain ⟨c,hc⟩ := exists_nat_gt (a n)
    refine ⟨b+c,fun j hj => ?_⟩
    rw [Nat.cast_add]
    by_cases e : j = n
    · rw [e]
      exact hc.le.trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
    · exact (hb j (by omega)).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))

/-- A single natural coefficient works on the whole reachable set. -/
theorem finite_rank {g : ℕ → ℝ} (hl : 2 ≤ L)
    (upper : ∀ h j y, 0 ≤ h → Path A h j y → A.signal y ≤ h*g j)
    (finite : ∃ N, ∀ j ≥ N, g j ≤ 0) : ∃ B, Ranks A D L B := by
  obtain ⟨N,hN⟩ := finite
  obtain ⟨B,hB⟩ := cap (fun j => (L : ℝ)^(2*j+1)*g j) N
  have small (j : ℕ) : (L : ℝ)^(2*j+1)*g j ≤ B := by
    rcases lt_or_ge j N with t|t
    · exact hB j t
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hN j t)).trans (Nat.cast_nonneg _)
  refine ⟨B,fun x z ⟨r,e⟩ =>
    ⟨add_nonneg e.source.clock (mul_nonneg (Nat.cast_nonneg _) e.source.budget),?_⟩⟩
  have l : (2 : ℝ) ≤ L := by exact_mod_cast hl
  have u : z.q ≤ x.q - z.q := by
    linarith only [mul_le_mul_of_nonneg_right l e.target.budget,e.shrink]
  have up := mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) B)
  obtain ⟨j,path,⟨_,hq⟩|⟨hp,_⟩⟩ := phases r
  · have b := mul_le_mul_of_nonneg_right (small j) e.target.budget
    rw [mul_right_comm, pow_succ,mul_assoc _ _ z.q,e.shrink,hq] at b
    linarith only [upper _ _ _ e.source.scale path,e.charge,up,b]
  · have safe := e.safety
    rw [hp] at safe
    linarith only [safe,e.source.scale,up,mul_nonneg (Nat.cast_nonneg (α := ℝ) B) e.target.budget]

def even (h s q c : ℕ) (y : Y) : State Y :=
  ⟨h,s,0,q,c,y⟩

def odd (h s q c : ℕ) (y : Y) : State Y :=
  ⟨h,s,s,q,c,y⟩

private theorem boxes (dom : ∀ n : ℕ, D n) (h s q c : ℕ) (hs : 2*h ≤ s) (y : Y) :
    Box D (even h s q c y) ∧ Box D (odd h s q c y) := by
  have z : D 0 := by simpa using dom 0
  have b : (2 : ℝ)*h ≤ s := by exact_mod_cast hs
  exact ⟨⟨⟨dom h,dom s,z,dom q,dom c⟩,Nat.cast_nonneg _,b,⟨le_rfl,Nat.cast_nonneg _⟩,
      Nat.cast_nonneg _,Nat.cast_nonneg _⟩,
    ⟨⟨dom h,dom s,dom s,dom q,dom c⟩,Nat.cast_nonneg _,b,⟨Nat.cast_nonneg _,le_rfl⟩,
      Nat.cast_nonneg _,Nat.cast_nonneg _⟩⟩

theorem paired (dom : ∀ n : ℕ, D n) (s c : ℕ) :
    All A D L (even 0 s 0 (c+1+1) (A.start 0)) (odd 0 s 0 (c+1) (A.start 0)) ∧
    All A D L (odd 0 s 0 (c+1) (A.start 0)) (even 0 s 0 c (A.start 0)) := by
  have b (k : ℕ) := boxes dom 0 s 0 k (by simp) (A.start 0)
  have r : Reach A D L (even 0 s 0 (c+1+1) (A.start 0)) :=
    .start (b _).1 rfl rfl (by simp [even]) (by simpa [even] using A.zero_allowed)
  have e : Edge A D L (even 0 s 0 (c+1+1) (A.start 0)) (odd 0 s 0 (c+1) (A.start 0)) := by
    refine ⟨(b _).1,(b _).2,rfl,rfl,?_,?_,fun _ => rfl,?_,?_,?_⟩
    all_goals simp [even,odd,A.zero_value,A.zero_step]
  refine ⟨⟨r,e⟩,r.step e,(b _).2,(b _).1,rfl,rfl,?_,?_,fun _ => rfl,?_,?_,?_⟩
  all_goals simp [even,odd,A.zero_value,A.zero_step]

/-- The earlier clocks can be chosen *after* the scale, spending 1+h
at every earlier edge. This leaves the last clock entirely free. -/
private theorem lift_path (dom : ∀ n : ℕ, D n) (h : ℕ) (pos : 0 < h)
    (low : ∀ j y, Path A h j y → -(h : ℝ) ≤ A.signal y)
    {j y} (path : Path A h j y) (q c : ℕ) (div : L^(2*j)*q = h) :
    Reach A D L (even h (2*h) q c y) := by
  have b (q c : ℕ) (y : Y) := boxes dom h (2*h) q c le_rfl y
  have large : (0 : ℝ) < h := by exact_mod_cast pos
  induction path generalizing q c with
  | base ok =>
    simp only [mul_zero,pow_zero,one_mul] at div
    exact .start (b _ _ _).1 rfl (by simp [even,div]) rfl ok
  | @step i y z w a ih =>
    have div' : L^(2*i)*(L*(L*q)) = h := by
      rw [show 2*(i+1)=2*i+1+1 by omega,pow_succ,pow_succ,mul_assoc,mul_assoc] at div
      exact div
    have first : Edge A D L (even h (2*h) (L*(L*q)) (c+1+h+1+h) y)
        (odd h (2*h) (L*q) (c+1+h) y) := by
      refine ⟨(b _ _ _).1,(b _ _ _).2,rfl,rfl,?_,?_,fun _ => rfl,?_,?_,?_⟩
      all_goals simp only [even,odd,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      · ring
      · intro e
        linarith
      · linarith only [low _ _ w]
      · linarith
    have second : Edge A D L (odd h (2*h) (L*q) (c+1+h) y) (even h (2*h) q c z) := by
      refine ⟨(b _ _ _).2,(b _ _ _).1,rfl,rfl,?_,?_,?_,fun _ => a,?_,?_⟩
      all_goals simp only [even,odd,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
      · ring
      · intro e
        linarith
      · linarith only [low _ _ w]
      · linarith
    exact ((ih _ _ div').step first).step second

/-- Integral attainment at the positive times. Here k is the final q.
Scaling any one denominator-clearing witness by all positive integers
suffices to meet this quantifier. -/
def Attained (A : Data Y) (L : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ j, 0 < g j → ∀ T : ℝ, ∃ (k a : ℕ) (y : Y),
    T < k ∧ Path A (↑(L^(2*j+1)*k : ℕ)) j y ∧
    A.signal y = a ∧ (a : ℝ) = ↑(L^(2*j+1)*k : ℕ) * g j

theorem last_edge (dom : ∀ n : ℕ, D n)
    (bounds : ∀ h j y, 0 ≤ h → Path A h j y → -h ≤ A.signal y ∧ A.signal y ≤ h)
    {h j k a : ℕ} (hp : 0 < h) (eq : h = L^(2*j+1)*k)
    {y : Y} (path : Path A h j y) (v : A.signal y = a) :
    All A D L (even h (2*h) (L*k) 1 y) (odd h (2*h) k a y) := by
  have b (q c : ℕ) := boxes dom h (2*h) q c le_rfl y
  have p : (0 : ℝ) < h := by exact_mod_cast hp
  have l := (bounds _ _ _ p.le path).2
  refine ⟨lift_path dom h hp (fun i z u => (bounds _ i z p.le u).1) path _ _ ?_,
    (b _ _).1,(b _ _).2,rfl,rfl,?_,?_,fun _ => rfl,?_,?_,?_⟩
  · rw [eq,pow_succ,mul_assoc]
  all_goals simp only [even,odd,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  · ring
  · intro e
    linarith
  · linarith
  · linarith

/-- An output lower bound of δ/C^j dominates the geometric q cost. -/
theorem amplified {g : ℕ → ℝ} {C δ : ℝ}
    (cp : 0 < C) (dp : 0 < δ) (gap : C < (L : ℝ)^2)
    (outputs : ∀ N : ℕ, ∃ j ≥ N, δ/C^j ≤ g j) (B : ℝ) :
    ∃ j, 0 < g j ∧ B < (L : ℝ)^(2*j)*g j := by
  have big : 1 < (L : ℝ)^2/C := (one_lt_div cp).mpr gap
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (B/δ) big
  obtain ⟨j,hj,r⟩ := outputs N
  refine ⟨j,lt_of_lt_of_le (by positivity) r,?_⟩
  have b := (div_lt_iff₀ dp).mp (hN.trans_le (pow_le_pow_right₀ big.le hj))
  rw [div_pow,←pow_mul] at b
  calc
    B < (L : ℝ)^(2*j)/C^j * δ := b
    _ = (L : ℝ)^(2*j)*(δ/C^j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left r (by positivity)

/-- Contradiction using the final even edge at a large integral scale
and a zero-scale odd edge with the same reserve. This eliminates p
without needing any limiting argument for its coefficient. -/
theorem no_first {g : ℕ → ℝ} (dom : ∀ n : ℕ, D n) (hl : 2 ≤ L)
    (bounds : ∀ h j y, 0 ≤ h → Path A h j y → -h ≤ A.signal y ∧ A.signal y ≤ h)
    (hit : Attained A L g) (large : ∀ B : ℝ, ∃ j, 0 < g j ∧ B < (L : ℝ)^(2*j)*g j)
    (r : ℝ → ℝ → Y → ℝ) (p q c : ℝ) : ¬ Decreases A D L r p q c := by
  intro drop
  have zero (s : ℕ) : 1 ≤ p * (s : ℝ) + c := by
    have h := drop _ _ (paired dom s 0).2
    simp only [even,odd,Nat.cast_zero,Nat.cast_add,Nat.cast_one] at h
    linarith only [h]
  have hc : 1 ≤ c := by simpa using zero 0
  obtain ⟨j,pos,high⟩ := large (|q|+1)
  obtain ⟨k,a,y,hk,path,v,eq⟩ := hit j pos (2*c)
  have kpos : (0 : ℝ) < k := by linarith
  have lp : (2 : ℝ) ≤ L := by exact_mod_cast hl
  have kp : 0 < k := by exact_mod_cast kpos
  have ln : 0 < L := by omega
  have huge : (0 : ℝ) < L*k := by positivity
  have gt : (|q|+1)*((L : ℝ)*k) < a := by
    rw [eq,Nat.cast_mul,Nat.cast_pow,pow_succ]
    exact (mul_lt_mul_of_pos_right high huge).trans_eq (by ring)
  have paid : q*((L : ℝ)*k-k) ≤ |q| * ((L : ℝ)*k) := by
    have l : (0 : ℝ) ≤ L*k-k := by
      linarith only [mul_le_mul_of_nonneg_right lp kpos.le,kpos]
    exact (mul_le_mul_of_nonneg_right (le_abs_self q) l).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ kpos.le) (abs_nonneg _))
  have weight : (a : ℝ) ≤ c*a := by
    simpa using mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) a)
  have bad := drop _ _ (last_edge dom bounds (by positivity) rfl path v)
  simp only [even,odd,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] at bad
  have cancel := zero (2*(L^(2*j+1)*k))
  simp only [Nat.cast_mul,Nat.cast_ofNat] at cancel
  linarith only [bad,cancel,gt,weight,paid,hk,kpos,mul_le_mul_of_nonneg_right lp kpos.le]

/-- Lemma 59 for the active-phase semantics, given the signal estimates. -/
theorem lemma59 {g : ℕ → ℝ} {C δ : ℝ} (dom : ∀ n : ℕ, D n) (hl : 2 ≤ L)
    (cp : 0 < C) (dp : 0 < δ) (gap : C < (L : ℝ)^2)
    (bounds : ∀ h j y, 0 ≤ h → Path A h j y → -h ≤ A.signal y ∧ A.signal y ≤ h)
    (upper : ∀ h j y, 0 ≤ h → Path A h j y → A.signal y ≤ h*g j)
    (hit : Attained A L g) :
    ((∃ N, ∀ j ≥ N, g j ≤ 0) → ∃ B, Ranks A D L B) ∧
    ((∀ N : ℕ, ∃ j ≥ N, δ/C^j ≤ g j) → ∀ r p q c, ¬ Decreases A D L r p q c) :=
  ⟨finite_rank hl upper,fun inf => no_first dom hl bounds hit (amplified cp dp gap inf)⟩

end SLC.FirstComponent
