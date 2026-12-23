import SLC.Paper.SignsFrozen

/-!
# The frozen sum of Lemma 40

Use the first scale as a state coordinate and recover the second by subtraction.
One projection argument handles ordinary paths, displacement chains, infinite
runs and fixed grids. In a displacement chain all scale displacements are zero.
On a grid the scale numerators themselves give the two projected denominators.
-/

namespace SLC.Separations
namespace Frozen
open Finset

variable {K : Type} [CommRing K] [LinearOrder K]
  {P Q : Loop} {δ : Bool} {s : K} {T : ℕ → Prop}

def weight (δ : Bool) (s : K) : ℕ → K
  | 0 => s
  | _+1 => if δ then 0 else s

def target {X : Type} [Add X] (δ : Bool) (x y : X) :=
  if δ then x+y else y

/-- δ false means ordinary path. δ true means displacement chain. -/
def Trace (P : Loop) (δ : Bool) (s : K) (T : ℕ → Prop) : Prop :=
  ∃ z : ℕ → Fin P.dim → K, ∀ t, T t →
    Scaled P (weight δ s t) (z t) (target δ (z t) (z (t+1)))

omit [LinearOrder K] in
private theorem w_sub (δ : Bool) (s h : K) (t : ℕ) :
    weight δ (s - h) t = weight δ s t - weight δ h t := by
  cases t <;> cases δ <;> simp [weight]

private theorem empty_side (P : Loop) (δ : Bool) (T : ℕ → Prop) :
    Trace P δ (0 : K) T := by
  refine ⟨fun _ _ => 0, fun t _ i => ?_⟩
  cases t <;> cases δ <;> simp [target, weight]

abbrev V (P Q : Loop) (K : Type) := Fin (P.dim + Q.dim + 1) → K

def pack (P Q : Loop) (h : K) (x : Fin P.dim → K) (y : Fin Q.dim → K) : V P Q K :=
  Fin.cons h (Fin.append x y)

omit [CommRing K] [LinearOrder K] in
@[simp] theorem pack_head (h : K) (x : Fin P.dim → K) (y : Fin Q.dim → K) :
    (pack P Q h x y) 0 = h := rfl

omit [CommRing K] [LinearOrder K] in
@[simp] theorem pack_left (h : K) (x : Fin P.dim → K) (y : Fin Q.dim → K) :
    leftPart P Q (pack P Q h x y) = x := by
  funext i
  simp [leftPart,pack]

omit [CommRing K] [LinearOrder K] in
@[simp] theorem pack_right (h : K) (x : Fin P.dim → K) (y : Fin Q.dim → K) :
    rightPart P Q (pack P Q h x y) = y := by
  funext i
  simp [rightPart,pack]

omit [LinearOrder K] in
private theorem target_left (P Q : Loop) (δ : Bool) (x y : V P Q K) :
    leftPart P Q (target δ x y) = target δ (leftPart P Q x) (leftPart P Q y) := by
  cases δ <;> rfl

omit [LinearOrder K] in
private theorem target_right (P Q : Loop) (δ : Bool) (x y : V P Q K) :
    rightPart P Q (target δ x y) = target δ (rightPart P Q x) (rightPart P Q y) := by
  cases δ <;> rfl

def Splits (P Q : Loop) (K : Type) [CommRing K] [LinearOrder K] : Prop :=
  ∀ (s : K) (x y : V P Q K), Scaled (frozen P Q) s x y ↔
    0 ≤ x 0 ∧ x 0 ≤ s ∧ y 0 = x 0 ∧
      Scaled P (x 0) (leftPart P Q x) (leftPart P Q y) ∧
      Scaled Q (s - x 0) (rightPart P Q x) (rightPart P Q y)

theorem split_iff (split : Splits P Q K) (zero : T 0)
    (pred : ∀ t, T (t+1) → T t) :
    Trace (frozen P Q) δ s T ↔
      ∃ h, 0 ≤ h ∧ h ≤ s ∧ Trace P δ h T ∧ Trace Q δ (s-h) T := by
  constructor
  · rintro ⟨z',g⟩
    let z : ℕ → V P Q K := z'
    have rows (t : ℕ) (ht : T t) := (split _ (z t) (target δ (z t) (z (t+1)))).mp (g t ht)
    have head (t : ℕ) (ht : T t) : z t 0 = weight δ (z 0 0) t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        have prev := pred t ht
        have eq := (rows t prev).2.2.1
        cases δ
        · simp only [target, Bool.false_eq_true, ↓reduceIte] at eq
          rw [eq, ih prev]
          cases t <;> rfl
        · simp only [target, ↓reduceIte, Pi.add_apply, add_eq_left] at eq
          exact eq
    have a := rows 0 zero
    refine ⟨z 0 0, a.1, a.2.1, ⟨fun t => leftPart P Q (z t), ?_⟩,
      ⟨fun t => rightPart P Q (z t), ?_⟩⟩
    · intro t ht
      have g₁ := (rows t ht).2.2.2.1
      rwa [head t ht, target_left] at g₁
    · intro t ht
      have g₂ := (rows t ht).2.2.2.2
      rw [w_sub]
      rwa [head t ht, target_right] at g₂
  · rintro ⟨h,nn,le,⟨x,hx⟩,⟨y,hy⟩⟩
    let z := fun t => pack P Q (weight δ h t) (x t) (y t)
    refine ⟨z, fun t ht => (split _ _ _).mpr ?_⟩
    simp only [z, target_left, target_right, pack_head, pack_left, pack_right]
    refine ⟨?_,?_,?_,hx t ht,?_⟩
    · cases t <;> cases δ <;> simp [weight,nn]
    · cases t <;> cases δ <;> simp [weight,le]
    · cases t <;> cases δ <;> simp [target,weight,Pi.add_apply]
    · rw [← w_sub]
      exact hy t ht

end Frozen

namespace Frozen
open Finset

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {P Q : Loop} {δ : Bool} {s : K} {T : ℕ → Prop}

private theorem rescale {x y : Fin P.dim → K} {h : K} (hp : 0 ≤ h)
    (g : Scaled P s x y) : Scaled P (h*s) (h • x) (h • y) := by
  intro i
  have le := mul_le_mul_of_nonneg_left (g i) hp
  rw [mul_assoc]
  simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ h, ← mul_sum]
  rwa [← mul_add]

theorem Trace.unit (pos : 0 < s) (g : Trace P δ s T) :
    Trace P δ (1 : K) T := by
  obtain ⟨z,ok⟩ := g
  refine ⟨fun t => s⁻¹ • z t, fun t ht => ?_⟩
  have h := rescale (inv_pos.mpr pos).le (ok t ht)
  have eq : s⁻¹ * weight δ s t = weight δ 1 t := by
    cases t <;> cases δ <;> simp [weight, pos.ne']
  rw [eq] at h
  cases δ <;> simpa only [target, Bool.false_eq_true, ↓reduceIte, smul_add] using h

theorem unit_iff (split : Splits P Q K) (zero : T 0)
    (pred : ∀ t, T (t+1) → T t) :
    Trace (frozen P Q) δ (1 : K) T ↔ Trace P δ (1 : K) T ∨ Trace Q δ (1 : K) T := by
  rw [split_iff split zero pred]
  constructor
  · rintro ⟨h,nn,_,a,b⟩
    rcases nn.eq_or_lt with e|lt
    · subst h
      rw [sub_zero] at b
      exact .inr b
    · exact .inl (a.unit lt)
  · rintro (a|b)
    · exact ⟨1,zero_le_one,le_rfl,a,by rw [sub_self]; exact empty_side _ _ _⟩
    · exact ⟨0,le_rfl,zero_le_one,empty_side _ _ _,by rw [sub_zero]; exact b⟩

omit [IsStrictOrderedRing K] in
theorem ordinary (P : Loop) (x y : Fin P.dim → K) (t : ℕ) :
    Scaled P (weight false 1 t) x (target false x y) ↔ Over K P.data x y := by
  cases t <;> simp [Scaled, Over, weight, target]

omit [IsStrictOrderedRing K] in
theorem infinite (P : Loop) :
    Trace P false (1 : K) (fun _ => True) ↔ Nontermination (Over K P.data) := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_,z,rfl,fun t => (ordinary P _ _ t).mp (hz t trivial)⟩
  · rintro ⟨_,z,_,hz⟩
    exact ⟨z, fun t _ => (ordinary P _ _ t).mpr (hz t)⟩

theorem nt_iff (split : Splits P Q K) :
    Nontermination (Over K (frozen P Q).data) ↔
      Nontermination (Over K P.data) ∨ Nontermination (Over K Q.data) := by
  rw [← infinite, ← infinite, ← infinite]
  exact unit_iff split trivial (fun _ _ => trivial)

def Deep (P : Loop) (δ : Bool) (n : ℕ) : Prop :=
  Trace P δ (1 : ℚ) (fun t => t ≤ n)

theorem Deep.truncate {d n : ℕ} (p : Deep P δ n) (le : d ≤ n) : Deep P δ d := by
  obtain ⟨z,g⟩ := p
  exact ⟨z,fun t ht => g t (ht.trans le)⟩

theorem horizon (P : Loop) (n : ℕ) :
    Deep P false n ↔ ∃ x, PathFrom (Over ℚ P.data) x (n+1) := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_,z,rfl,fun t ht => (ordinary P _ _ t).mp (hz t (Nat.le_of_lt_succ ht))⟩
  · rintro ⟨_,z,_,hz⟩
    exact ⟨z,fun t ht => (ordinary P _ _ t).mpr (hz t (Nat.lt_succ_of_le ht))⟩

def left (P : Loop) (i : Fin P.rows) :=
  Chain.row (fun j => (P.data.A i j : ℚ))

def right (P : Loop) (i : Fin P.rows) :=
  Chain.row (fun j => (P.data.B i j : ℚ))

def rhs (P : Loop) := fun i => (P.data.rhs i : ℚ)

private theorem displacement (P : Loop) (s : ℚ) (x y : Fin P.dim → ℚ) :
    Scaled P s x (target true x y) ↔
      ∀ i, s * rhs P i ≤ left P i x + right P i x + right P i y := by
  simp only [Scaled, target, ↓reduceIte, left, right, rhs, Pi.add_apply, mul_add, sum_add_distrib, Chain.row_apply, add_assoc]

theorem chain (P : Loop) (n : ℕ) :
    Deep P true n ↔ Chain.Displacements (left P) (right P) (rhs P) n := by
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨z 0,fun t => z (t+1),?_,?_⟩
    · simpa only [weight, one_mul] using
        (displacement P _ _ _).mp (hz 0 (Nat.zero_le _))
    · intro t ht
      simpa only [weight, ↓reduceIte, zero_mul] using (displacement P _ _ _).mp (hz (t+1) ht)
  · rintro ⟨x,y,h₀,h⟩
    refine ⟨fun t => Nat.casesOn t x y,fun t ht => (displacement P _ _ _).mpr ?_⟩
    cases t with
    | zero =>
      simp only [weight,one_mul]
      exact h₀
    | succ t =>
      simp only [weight, ↓reduceIte, zero_mul]
      exact h t ht

theorem c1 (P : Loop) : P ∈ C1 ↔ ∃ n, ¬ Deep P false n := by
  apply exists_congr
  intro n
  rw [horizon,not_exists]

theorem c2 (P : Loop) : P ∈ C2 ↔ ∃ d, 1 ≤ d ∧ ¬ Deep P true d := by
  apply exists_congr
  intro d
  apply and_congr_right
  intro hd
  rw [chain]
  exact Dual.rank_iff_no_chain (left P) (right P) (rhs P) hd

theorem limits (split : Splits P Q ℚ) (δ : Bool) (lo : ℕ) :
    (∃ d, lo ≤ d ∧ ¬ Deep (frozen P Q) δ d) ↔
    (∃ d, lo ≤ d ∧ ¬ Deep P δ d) ∧ (∃ d, lo ≤ d ∧ ¬ Deep Q δ d) := by
  have eq (d : ℕ) : Deep (frozen P Q) δ d ↔ Deep P δ d ∨ Deep Q δ d :=
    unit_iff split (Nat.zero_le _) fun _ => Nat.le_of_succ_le
  constructor
  · rintro ⟨d,le,h⟩
    rw [eq,not_or] at h
    exact ⟨⟨d,le,h.1⟩,⟨d,le,h.2⟩⟩
  · rintro ⟨⟨i,hi,hp⟩,⟨j,_,hq⟩⟩
    refine ⟨max i j, le_trans hi (le_max_left _ _), ?_⟩
    rw [eq,not_or]
    exact ⟨fun h => hp (h.truncate (le_max_left _ _)),
      fun h => hq (h.truncate (le_max_right _ _))⟩

theorem grid_step (P : Loop) (q t : ℕ) (x y : Vec P.dim) :
    Scaled P (weight false (q : ℤ) t) x (target false x y) ↔ Grid.OnGrid P.data q x y := by
  cases t <;> simp [Grid.OnGrid, Scaled, Rows.lhs_eq, weight, target]

theorem grid_run (P : Loop) (q : ℕ) :
    Trace P false (q : ℤ) (fun _ => True) ↔ Nontermination (Grid.OnGrid P.data q) := by
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨_,z,rfl,fun t => (grid_step P q t _ _).mp (hz t trivial)⟩
  · rintro ⟨_,z,_,hz⟩
    exact ⟨z,fun t _ => (grid_step P q t _ _).mpr (hz t)⟩

/-- Quantification over positive integer scales is exactly quantification
over the common denominators of grid executions. -/
theorem grids (P : Loop) :
    P ∈ C5 ↔ ∀ q : ℤ, 0 < q → ¬ Trace P false q (fun _ => True) := by
  constructor
  · intro h q pos run
    apply h q.toNat (by omega)
    rw [← grid_run, Int.toNat_of_nonneg pos.le]
    exact run
  · intro h q pos run
    exact h q (by omega) ((grid_run P q).mpr run)

end Frozen

open Frozen

/-- A joint uniform bound is the larger of the two component bounds. -/
theorem frozen_C1 (P Q : Loop) : frozen P Q ∈ C1 ↔ P ∈ C1 ∧ Q ∈ C1 := by
  rw [c1, c1, c1]
  simpa only [Nat.zero_le, true_and] using
    limits (P := P) (Q := Q) (scaled_frozen P Q) false 0

/-- Both projected displacement chains have a frozen scale. At least
one scale is positive, so it produces a chain in its component. -/
theorem frozen_C2 (P Q : Loop) : frozen P Q ∈ C2 ↔ P ∈ C2 ∧ Q ∈ C2 := by
  rw [c2, c2, c2]
  exact limits (scaled_frozen P Q) true 1

theorem frozen_C3 (P Q : Loop) : frozen P Q ∈ C3 ↔ P ∈ C3 ∧ Q ∈ C3 :=
  (not_congr (nt_iff (K := ℝ) (P := P) (Q := Q) (scaled_frozen P Q))).trans not_or

theorem frozen_C4 (P Q : Loop) : frozen P Q ∈ C4 ↔ P ∈ C4 ∧ Q ∈ C4 :=
  (not_congr (nt_iff (K := ℚ) (P := P) (Q := Q) (scaled_frozen P Q))).trans not_or

/-- Projecting a q-grid trace to the first factor gives an h-grid trace
when h is its positive scale numerator. Otherwise the second scale is q. -/
theorem frozen_C5 (P Q : Loop) : frozen P Q ∈ C5 ↔ P ∈ C5 ∧ Q ∈ C5 := by
  rw [grids, grids, grids]
  have decomp (q : ℤ) := split_iff (P := P) (Q := Q) (s := q) (δ := false)
    (T := fun _ => True) (scaled_frozen P Q) trivial (fun _ _ => trivial)
  constructor
  · intro h
    constructor
    · intro q pos run
      exact h q pos ((decomp q).mpr
        ⟨q,pos.le,le_rfl,run,by rw [sub_self]; exact empty_side _ _ _⟩)
    · intro q pos run
      exact h q pos ((decomp q).mpr
        ⟨0,le_rfl,pos.le,empty_side _ _ _,by rwa [sub_zero]⟩)
  · rintro ⟨hp,hq⟩ q pos run
    obtain ⟨h,nn,_,a,b⟩ := (decomp q).mp run
    rcases nn.eq_or_lt with e|lt
    · subst h
      rw [sub_zero] at b
      exact hq q pos b
    · exact hp h lt a

end SLC.Separations

