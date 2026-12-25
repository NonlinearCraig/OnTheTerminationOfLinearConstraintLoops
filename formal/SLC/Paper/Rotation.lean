import SLC.Paper.Chain
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Proposition 62. A reachable ranking without a finite convex support

The proof works over any Archimedean ordered field. Only midpoint closure
of each piece is needed. A congruence modulo five excludes periodic
rotations, and a polynomial identity supplies the contraction estimates.
-/

namespace SLC.Rotation

abbrev State (K : Type) := Fin 3 → K

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Initial (x : State K) : Prop := x 0 = 1 ∧ x 1 = 0 ∧ 0 ≤ x 2

def Edge (x y : State K) : Prop :=
  y 0 = (3*x 0 - 4*x 1)/5 ∧ y 1 = (4*x 0 + 3*x 1)/5 ∧
  0 ≤ x 2 ∧ 0 ≤ y 2 ∧ |x 0| ≤ x 2 - y 2 ∧ |x 1| ≤ x 2 - y 2

inductive Reach : State K → Prop
  | start {x} : Initial x → Reach x
  | next {x y} : Reach x → Edge x y → Reach y

def Reachable (x y : State K) : Prop := Reach x ∧ Edge x y

def radiusSq (x : State K) : K := x 0 ^ 2 + x 1 ^ 2

theorem orthogonal {x y : State K} (e : Edge x y) : radiusSq y = radiusSq x := by
  unfold radiusSq
  rw [e.1,e.2.1]
  ring

theorem unit {x : State K} (h : Reach x) : radiusSq x = 1 := by
  induction h with
  | start h => simp [radiusSq,h.1,h.2.1]
  | next _ e ih => exact (orthogonal e).trans ih

def score : State K →ₗ[K] K where
  toFun x := 2*x 2
  map_add' x y := by simp [mul_add]
  map_smul' r x := by simp [mul_left_comm]

private theorem sq_bound {z r : K} (h : |z| ≤ r) : z^2 ≤ r^2 := by
  simpa using pow_le_pow_left₀ (abs_nonneg z) h 2

theorem rank_reachable :
    Chain.Rank (Reachable (K := K)) 1 (fun _ => score) (fun _ => 0) := by
  rintro x y ⟨r,_,_,hx,_,h₀,h₁⟩
  refine ⟨0,by decide,?_,fun i hi => False.elim (Nat.not_lt_zero i hi),?_⟩
  · change 0 ≤ 2*x 2 + 0
    linarith
  · intro i _
    change 1 ≤ 2*x 2 - 2*y 2
    have h := unit r
    unfold radiusSq at h
    have hd : 0 ≤ x 2 - y 2 := (abs_nonneg _).trans h₀
    by_contra! hn
    have lt : 0 < 1/2 - (x 2 - y 2) := by linarith
    linarith only [h,sq_bound h₀,sq_bound h₁,mul_nonneg hd lt.le,hn]

/-! ## Rotation coefficients and a uniform midpoint estimate -/

private def numer : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | n+1 => (3*(numer n).1 - 4*(numer n).2, 4*(numer n).1 + 3*(numer n).2)

private theorem residue (n : ℕ) :
    (numer (n+1)).1 % 5 = 3 ∧ (numer (n+1)).2 % 5 = 4 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [numer]
    simp only
    omega

private def rot : ℕ → K × K
  | 0 => (1,0)
  | n+1 => ((3*(rot n).1 - 4*(rot n).2)/5, (4*(rot n).1 + 3*(rot n).2)/5)

private theorem numerator (n : ℕ) :
    (5 : K)^n * (rot n).1 = ((numer n).1 : K) ∧
    (5 : K)^n * (rot n).2 = ((numer n).2 : K) := by
  induction n with
  | zero => simp [rot,numer]
  | succ n ih =>
    rw [rot,numer,pow_succ]
    push_cast
    constructor <;> linarith only [ih.1,ih.2]

private theorem circle (n : ℕ) :
    (rot (K := K) n).1 ^ 2 + (rot (K := K) n).2 ^ 2 = 1 := by
  induction n with
  | zero => simp [rot]
  | succ n ih =>
    rw [rot]
    simp only
    linarith only [ih]

private theorem strict (n : ℕ) : (rot (K := K) (n+1)).1 < 1 := by
  have h : (rot (K := K) (n+1)).1 ≠ 1 := by
    intro eq
    have p := (numerator (K := K) (n+1)).1
    rw [eq,mul_one] at p
    have z : (5 : ℤ)^(n+1) = (numer (n+1)).1 := by exact_mod_cast p
    rw [pow_succ] at z
    have := (residue n).1
    omega
  apply lt_of_le_of_ne _ h
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq
    (by linarith only [circle (K := K) (n+1),sq_nonneg (rot (K := K) (n+1)).2]) zero_le_one)

private def spin (x : State K) : ℕ → State K
  | 0 => x
  | n+1 => ![(3*spin x n 0 - 4*spin x n 1)/5,
              (4*spin x n 0 + 3*spin x n 1)/5, spin x n 2 - 1]

private theorem spin_coords (x : State K) (n : ℕ) :
    spin x n 0 = (rot n).1 * x 0 - (rot n).2 * x 1 ∧
    spin x n 1 = (rot n).2 * x 0 + (rot n).1 * x 1 ∧
    spin x n 2 = x 2 - n := by
  induction n with
  | zero => simp [spin,rot]
  | succ n ih =>
    rw [spin, rot]
    simp [ih.1,ih.2.1,ih.2.2]
    constructor <;> first | ring1 | (constructor <;> ring)

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem spin_add (x : State K) (i r : ℕ) : spin x (i+r) = spin (spin x i) r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [← Nat.add_assoc, spin, ih]; rfl

private theorem radius_spin (x : State K) (n : ℕ) : radiusSq (spin x n) = radiusSq x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [spin]
    unfold radiusSq at *
    simp
    linarith only [ih]

def mid (x y : State K) : State K := fun i => (x i + y i)/2

private theorem mid_radius (x : State K) (n : ℕ) :
    radiusSq (mid x (spin x n)) = (1 + (rot n).1)/2 * radiusSq x := by
  have c := spin_coords x n
  unfold radiusSq mid
  rw [c.1,c.2.1]
  linarith only [congrArg (fun u => u * (x 0 ^ 2 + x 1 ^ 2)) (circle (K := K) n)]

private theorem uniform (m : ℕ) : ∃ ρ : K, 0 ≤ ρ ∧ ρ < 1 ∧
    ∀ n < m, (1 + (rot (K := K) (n+1)).1)/2 ≤ ρ := by
  induction m with
  | zero => exact ⟨0,le_rfl,zero_lt_one,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ m ih =>
    obtain ⟨ρ,hρ,lρ,w⟩ := ih
    refine ⟨max ρ ((1 + (rot (K := K) (m+1)).1)/2),hρ.trans (le_max_left _ _),
      max_lt lρ (by linarith only [strict (K := K) m]),?_⟩
    intro n hn
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hn) with h|rfl
    · exact (w n h).trans (le_max_left _ _)
    · exact le_max_right _ _

/-! ## Inductive sets with finitely many midpoint-closed pieces -/

def Invariant (J : State K → Prop) : Prop :=
  (∀ x, Initial x → J x) ∧ ∀ x y, J x → Edge x y → J y

def Pieces (J : State K → Prop) (m : ℕ) : Prop :=
  ∃ P : Fin m → State K → Prop,
    (∀ x, J x ↔ ∃ i, P i x) ∧ ∀ i x y, P i x → P i y → P i (mid x y)

private theorem two {m : ℕ} (g : Fin (m+1) → Fin m) :
    ∃ i j, i < j ∧ g i = g j := by
  by_contra! h
  have inj : Function.Injective g := by
    intro i j e
    rcases lt_trichotomy i j with l|eq|r
    · exact (h i j l e).elim
    · exact eq
    · exact (h j i r e.symm).elim
  have p := Fintype.card_le_of_injective g inj
  simp only [Fintype.card_fin] at p
  omega

private theorem box {x : State K} {e : K} (h : radiusSq x ≤ e^2) (he : 0 ≤ e) :
    |x 0| ≤ e ∧ |x 1| ≤ e := by
  unfold radiusSq at h
  exact ⟨abs_le_of_sq_le_sq (by linarith only [h,sq_nonneg (x 1)]) he,
    abs_le_of_sq_le_sq (by linarith only [h,sq_nonneg (x 0)]) he⟩

variable {J : State K → Prop} {m : ℕ}

private theorem along (inv : Invariant J) {x : State K} (hx : J x) (small : radiusSq x ≤ 1)
    (n : ℕ) (hn : (n : K) ≤ x 2) : J (spin x n) := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have c := (spin_coords x n).2.2
    obtain ⟨a,b⟩ := box (x := spin x n) (e := 1)
      (by rw [radius_spin,one_pow]; exact small) zero_le_one
    apply inv.2 _ _ (ih (by linarith only [hn]))
    rw [spin]
    refine ⟨rfl,rfl,by linarith only [c,hn],?_,?_,?_⟩
    · change 0 ≤ spin x n 2 - 1
      linarith only [c,hn]
    · change _ ≤ spin x n 2 - (spin x n 2 - 1)
      linarith only [a]
    · change _ ≤ spin x n 2 - (spin x n 2 - 1)
      linarith only [b]

private theorem shrink (inv : Invariant J) (pieces : Pieces J m)
    {ρ : K} (w : ∀ n < m, (1 + (rot (K := K) (n+1)).1)/2 ≤ ρ)
    {x : State K} (hx : J x) (small : radiusSq x ≤ 1) (clock : (m : K) ≤ x 2) :
    ∃ y, J y ∧ radiusSq y ≤ ρ * radiusSq x ∧ x 2 - m ≤ y 2 := by
  obtain ⟨P,cover,closed⟩ := pieces
  have cut (i : Fin (m+1)) : (i.val : K) ≤ m := Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt)
  have color (i : Fin (m+1)) : ∃ a, P a (spin x i) :=
    (cover _).mp (along inv hx small i ((cut i).trans clock))
  choose g hg using color
  obtain ⟨i,j,lt,eq⟩ := two g
  refine ⟨mid (spin x i) (spin x j), (cover _).mpr
    ⟨g j,closed _ _ _ (eq ▸ hg i) (hg j)⟩,?_,?_⟩
  · obtain ⟨r,er⟩ := Nat.exists_eq_add_of_lt (show i.val < j.val from lt)
    have rm : r < m := by omega
    rw [er,Nat.add_assoc,spin_add,mid_radius,radius_spin]
    exact mul_le_mul_of_nonneg_right (w r rm) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · unfold mid
    rw [(spin_coords x i).2.2,(spin_coords x j).2.2]
    linarith only [cut i,cut j]

private theorem tiny [Archimedean K] (inv : Invariant J) (pieces : Pieces J m)
    {e : K} (he : 0 < e) : ∃ x, J x ∧ radiusSq x ≤ e^2 ∧ 1 ≤ x 2 := by
  obtain ⟨ρ,hρ,lρ,w⟩ := uniform (K := K) m
  have many (k : ℕ) (c : K) (hc : 0 ≤ c) : ∃ x, J x ∧ radiusSq x ≤ ρ^k ∧ c ≤ x 2 := by
    induction k generalizing c with
    | zero =>
      refine ⟨![1,0,c],inv.1 _ ⟨rfl,rfl,hc⟩,?_,le_rfl⟩
      simp [radiusSq]
    | succ k ih =>
      obtain ⟨x,hx,sm,clock⟩ := ih (c+m) (add_nonneg hc (Nat.cast_nonneg m))
      obtain ⟨y,hy,r,s⟩ := shrink inv pieces w hx
        (sm.trans (pow_le_one₀ hρ lρ.le)) (by linarith only [hc,clock])
      rw [pow_succ']
      exact ⟨y,hy,r.trans (mul_le_mul_of_nonneg_left sm hρ),by linarith only [clock,s]⟩
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (pow_pos he 2) lρ
  obtain ⟨x,hx,r,c⟩ := many k 1 zero_le_one
  exact ⟨x,hx,r.trans hk.le,c⟩

/-! ## An arbitrarily small decrease on an edge of the invariant -/

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem expansion (a : State K →ₗ[K] K) (x y : State K) :
    a x - a y = (x 0-y 0)*a ![1,0,0] + (x 1-y 1)*a ![0,1,0] + (x 2-y 2)*a ![0,0,1] := by
  have v : x-y = (x 0-y 0) • (![1,0,0] : State K) + (x 1-y 1) • (![0,1,0] : State K) +
      (x 2-y 2) • (![0,0,1] : State K) := by
    funext i
    fin_cases i <;> simp
  rw [← map_sub, v, map_add, map_add, map_smul, map_smul, map_smul]
  rfl

private theorem coeff_bound {x y e : K} (hx : |x| ≤ e) (hy : |y| ≤ e) (z : K) :
    (x-y)*z ≤ 2*e*|z| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  linarith only [abs_sub x y,hx,hy]

theorem small_drop [Archimedean K] (inv : Invariant J) (pieces : Pieces J m)
    (a : State K →ₗ[K] K) : ∃ x y, J x ∧ Edge x y ∧ a x - a y < 1 := by
  let A := a ![1,0,0]
  let B := a ![0,1,0]
  let C := a ![0,0,1]
  let D := |A| + |B| + |C|
  have hD : 0 ≤ D := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
  have pos : 0 < 2*D+1 := by linarith only [hD]
  let e := 1 / (2*D+1)
  have he : 0 < e := one_div_pos.mpr pos
  have le : e ≤ 1 := (div_le_one pos).mpr (by linarith only [hD])
  have eq : e * (2*D+1) = 1 := div_mul_cancel₀ _ pos.ne'
  obtain ⟨x,hx,r,c⟩ := tiny inv pieces he
  obtain ⟨x₀,x₁⟩ := box r he.le
  let y : State K := ![(3*x 0 - 4*x 1)/5,(4*x 0 + 3*x 1)/5,x 2 - e]
  have drop : x 2 - y 2 = e := sub_sub_cancel _ _
  have edge : Edge x y := by
    refine ⟨rfl,rfl,zero_le_one.trans c,?_,?_,?_⟩
    · linarith only [drop,le,c]
    · exact drop.symm ▸ x₀
    · exact drop.symm ▸ x₁
  obtain ⟨y₀,y₁⟩ := box ((orthogonal edge).trans_le r) he.le
  refine ⟨x,y,hx,edge,?_⟩
  rw [expansion,drop]
  have last : e*C ≤ 2*e*|C| := by
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self C) he.le,
      mul_nonneg he.le (abs_nonneg C)]
  change (x 0-y 0)*A + (x 1-y 1)*B + e*C < 1
  unfold D at eq
  linarith only [eq,he,last,coeff_bound x₀ y₀ A,coeff_bound x₁ y₁ B]

def Restricted (J : State K → Prop) (x y : State K) : Prop := J x ∧ Edge x y

theorem no_rank [Archimedean K] (inv : Invariant J) (pieces : Pieces J m)
    (d : ℕ) (a : ℕ → State K →ₗ[K] K) (b : ℕ → K) :
    ¬ Chain.Rank (Restricted J) d a b := by
  intro h
  obtain ⟨x,y,hx,edge,lt⟩ := small_drop inv pieces (a 0)
  obtain ⟨i,_,_,_,dec⟩ := h x y ⟨hx,edge⟩
  exact lt.not_ge (dec 0 (Nat.zero_le i))

/-- Finite unions over the state field. Over ℚ the quantifier on
the interpolation parameter only ranges over rational numbers. -/
def ConvexUnion (J : State K → Prop) (m : ℕ) : Prop :=
  ∃ P : Fin m → State K → Prop, (∀ x, J x ↔ ∃ i, P i x) ∧
    ∀ i x y, P i x → P i y → ∀ t : K, 0 ≤ t → t ≤ 1 →
      P i (fun j => t*x j + (1-t)*y j)

theorem midpoint_pieces (h : ConvexUnion J m) : Pieces J m := by
  obtain ⟨P,cover,closed⟩ := h
  refine ⟨P,cover,?_⟩
  intro i x y hx hy
  have eq : mid x y = fun j => (1/2 : K)*x j + (1-1/2)*y j := by
    funext j
    unfold mid
    ring
  rw [eq]
  exact closed i x y hx hy _ (by norm_num) (by norm_num)

/-- Proposition 62 over any Archimedean ordered field, in particular
ℚ and ℝ. The first component would have to decrease by one on every
edge. Neither the remaining components nor an affine offset can help. -/
theorem proposition62 (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] :
    Chain.Rank (Reachable (K := K)) 1 (fun _ => score) (fun _ => 0) ∧
    ∀ (J : State K → Prop) (m : ℕ), Invariant J → ConvexUnion J m →
    ∀ d (a : ℕ → State K →ₗ[K] K) (b : ℕ → K), ¬ Chain.Rank (Restricted J) d a b :=
  ⟨rank_reachable,fun _ _ inv h => no_rank inv (midpoint_pieces h)⟩

end SLC.Rotation
