import SLC.Doubling
import SLC.Parametric
import SLC.Paper.ChainDefs
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separation witnesses for Theorem 39

The distinction between real and rational executions uses the quadratic
form `y² + 2xy - 7x²`. Its absolute value grows by a factor of seven at
each step, while the square of `4x + y` grows by a factor of at most four
on a positive trajectory. This avoids asymptotics of the two roots.
-/

namespace SLC.Separations

/-- The transition of S3. The first coordinate alone has a guard. -/
def s3 {K : Type} [Ring K] [LinearOrder K] (u v : K × K) : Prop :=
  1 ≤ u.1 ∧ v.1 = u.2 ∧ v.2 = 7 * u.1 - 2 * u.2

/-- A construction of the needed root using completeness of the reals.
The transformation r ↦ (2r+2)/(r+2) moves r towards √2 while preserving
the sign of r²-2. -/
private theorem root_two : ∃ r : ℝ, 1 ≤ r ∧ r ^ 2 = 2 := by
  let U := {v : ℝ | 0 ≤ v ∧ v ^ 2 ≤ 2}
  have mem : (1 : ℝ) ∈ U := ⟨by norm_num, by norm_num⟩
  have bnd : BddAbove U := by
    refine ⟨2, fun v hv => ?_⟩
    have h : v ^ 2 ≤ 2 := hv.2
    nlinarith
  let r := sSup U
  have hr : 1 ≤ r := le_csSup bnd mem
  let z := (2*r + 2) / (r + 2)
  have he : z * (r+2) = 2*r+2 := div_mul_cancel₀ _ (by linarith)
  have hz : 0 < z := pos_of_mul_pos_left (by rw [he]; linarith) (by linarith)
  have eq : (z^2 - 2) * (r+2)^2 = 2 * (r^2 - 2) := by
    calc
      _ = (z * (r+2))^2 - 2 * (r+2)^2 := by ring
      _ = _ := by rw [he]; ring
  refine ⟨r, hr, le_antisymm ?_ ?_⟩
  · by_contra! h
    have gt : 2 < z ^ 2 := by
      by_contra! h'
      have := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h') (sq_nonneg (r+2))
      linarith
    have rz : r ≤ z := by
      apply csSup_le (Set.nonempty_of_mem mem)
      intro b hb
      obtain ⟨hb0, hb2⟩ : 0 ≤ b ∧ b ^ 2 ≤ 2 := hb
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_right rz (show 0 ≤ r+2 by linarith)]
  · by_contra! h
    have lt : z ^ 2 ≤ 2 := by
      by_contra! h'
      have := mul_nonneg (sub_nonneg.mpr h'.le) (sq_nonneg (r+2))
      linarith
    have zr : z ≤ r := le_csSup bnd (show z ∈ U from ⟨hz.le, lt⟩)
    nlinarith [mul_le_mul_of_nonneg_right zr (show 0 ≤ r+2 by linarith)]

theorem s3_real : Nontermination (s3 (K := ℝ)) := by
  obtain ⟨r, hr, he⟩ := root_two
  let a := 2*r - 1
  have ha : 1 ≤ a := by dsimp [a]; linarith
  have eq : a*a = 7 - 2*a := by dsimp [a]; nlinarith
  refine ⟨_, fun n => (a^n, a^n * a), rfl, fun n => ?_⟩
  refine ⟨one_le_pow₀ ha, pow_succ a n, ?_⟩
  change a^(n+1) * a = 7 * a^n - 2 * (a^n * a)
  rw [pow_succ, mul_assoc, eq]
  ring

/-- Positive integral solutions of p² = 2q² would yield a smaller
positive denominator q' = p - q with p' = 2q - p. -/
private theorem no_pair (q : ℕ) (p : ℤ) (hp : 0 < p) (hq : 0 < q) :
    p^2 ≠ 2*(q : ℤ)^2 := by
  induction q using Nat.strong_induction_on generalizing p with
  | ind q ih =>
    intro he
    have hq' : (0 : ℤ) < q := by omega
    have lo : (q : ℤ) < p := by nlinarith
    have hi : p < 2*(q : ℤ) := by nlinarith
    apply ih (p-q).toNat (by omega) (2*q-p) (by omega) (by omega)
    rw [Int.toNat_of_nonneg (by omega)]
    nlinarith

private theorem no_rat_root (a : ℚ) (ha : 0 < a) : a^2 ≠ 2 := by
  intro he
  have hd : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_nz
  rw [← a.num_div_den, div_pow, div_eq_iff (pow_ne_zero 2 hd)] at he
  apply no_pair a.den a.num (Rat.num_pos.mpr ha) a.den_pos
  exact_mod_cast he

section PositiveRun

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def defect (x : K × K) : K :=
  x.2^2 + 2*x.1*x.2 - 7*x.1^2

private theorem defect_step {x y : K × K} (h : s3 x y) :
    |defect y| = 7 * |defect x| := by
  have e : defect y = -(7 * defect x) := by
    unfold defect
    rw [h.2.1, h.2.2]
    ring
  rw [e, abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : K) ≤ 7)]

/-- A bound on the initial defect using the first n steps of any run. -/
theorem defect_bound (u : ℕ → K × K) (h : ∀ t, s3 (u t) (u (t+1))) (n t : ℕ) :
    ((n : K) + 2) * |defect (u t)| ≤ 2 * (4*(u t).1 + (u t).2)^2 := by
  have pos (j : ℕ) : 0 ≤ (u j).1 ∧ 0 ≤ (u j).2 := by
    have a := (h j).1
    have b := (h (j+1)).1
    rw [(h j).2.1] at b
    exact ⟨by linarith, by linarith⟩
  induction n generalizing t with
  | zero =>
    rw [Nat.cast_zero, zero_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have xy := mul_nonneg (pos t).1 (pos t).2
    rw [abs_le, defect]
    constructor <;> nlinarith [sq_nonneg (u t).1, sq_nonneg (u t).2]
  | succ n ih =>
    have prev := ih (t+1)
    rw [defect_step (h t), (h t).2.1, (h t).2.2] at prev
    have growth : (4*(u t).2 + (7*(u t).1 - 2*(u t).2))^2 ≤
        (2 * (4*(u t).1 + (u t).2))^2 := by
      apply sq_le_sq' <;> linarith [(pos t).1, (pos t).2]
    rw [Nat.cast_succ]
    nlinarith only [prev, growth, abs_nonneg (defect (u t)),
      mul_nonneg (Nat.cast_nonneg (α := K) n) (abs_nonneg (defect (u t)))]

/-- Every infinite S3 path lies entirely on the positive eigenray. -/
theorem defect_zero [Archimedean K] (u : ℕ → K × K)
    (h : ∀ t, s3 (u t) (u (t+1))) (t : ℕ) : defect (u t) = 0 := by
  by_contra he
  have ha := abs_pos.mpr he
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * (4*(u t).1 + (u t).2)^2 / |defect (u t)|)
  have gt := (div_lt_iff₀ ha).mp hn
  nlinarith only [ha, gt, defect_bound u h n t]

end PositiveRun

theorem s3_rational : ¬ Nontermination (s3 (K := ℚ)) := by
  rintro ⟨_, u, _, h⟩
  have hx : 0 < (u 0).1 := lt_of_lt_of_le zero_lt_one (h 0).1
  have hy : 0 < (u 0).2 := by
    rw [← (h 0).2.1]
    exact lt_of_lt_of_le zero_lt_one (h 1).1
  have he := defect_zero u h 0
  unfold defect at he
  have hp : 0 < 2 * (u 0).1 := by linarith
  apply no_rat_root (((u 0).1 + (u 0).2) / (2*(u 0).1)) (div_pos (by linarith) hp)
  rw [div_pow, div_eq_iff (pow_ne_zero 2 hp.ne')]
  linarith

theorem s3_separates : Nontermination (s3 (K := ℝ)) ∧ ¬ Nontermination (s3 (K := ℚ)) :=
  ⟨s3_real, s3_rational⟩

/-! ## S4 has no common denominator -/

def s4 {K : Type} [Ring K] [LinearOrder K] (x y : K) : Prop :=
  1 ≤ x ∧ 2 * y = 3 * x

theorem s4_rational : Nontermination (s4 (K := ℚ)) := by
  refine ⟨_, fun n => (3/2 : ℚ)^n, rfl, fun t => ?_⟩
  refine ⟨one_le_pow₀ (by norm_num), ?_⟩
  change 2 * (3/2 : ℚ)^(t+1) = 3 * (3/2)^t
  rw [pow_succ]
  ring

/-- For a finite segment of length n the initial numerator is a multiple
of 2^n. Taking first differences divides each numerator by two. -/
theorem s4_divides (x : ℕ → ℤ) (n : ℕ) (hr : ∀ t < n, 2*x (t+1) = 3*x t) :
    (2 : ℤ)^n ∣ x 0 := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    let z (t : ℕ) := x (t+1) - x t
    have halve (t : ℕ) (ht : t ≤ n) : 2*z t = x t := by
      have := hr t (by omega)
      dsimp only [z]
      omega
    have next (t : ℕ) (ht : t < n) : 2*z (t+1) = 3*z t := by
      have := hr t (by omega)
      have := halve t ht.le
      have := halve (t+1) ht
      omega
    obtain ⟨k, hk⟩ := ih z next
    refine ⟨k, ?_⟩
    rw [← halve 0 (by omega), hk, pow_succ]
    ring

private theorem s4_integer (x : ℕ → ℤ) (hr : ∀ t, 2*x (t+1) = 3*x t)
    (hp : 0 < x 0) : False := by
  have grow (n : ℕ) : (n : ℤ) < 2^n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Nat.cast_succ, pow_succ]; omega
  let n := (x 0).toNat
  have big := grow n
  have divides := s4_divides x n (fun t _ => hr t)
  have := Int.le_of_dvd hp divides
  omega

def s4Grid (q : ℕ) (x y : ℤ) : Prop :=
  s4 ((x : ℚ) / q) ((y : ℚ) / q)

theorem s4_no_grid (q : ℕ) (hq : 0 < q) : ¬ Nontermination (s4Grid q) := by
  rintro ⟨_, x, _, run⟩
  have hq' : (0 : ℚ) < q := by exact_mod_cast hq
  apply s4_integer x
  · intro t
    have he := (run t).2
    rw [← mul_div_assoc, ← mul_div_assoc] at he
    have hh := congrArg (fun z => z * (q:ℚ)) he
    simp only [div_mul_cancel₀ _ hq'.ne'] at hh
    exact_mod_cast hh
  · have hg := (run 0).1
    rw [le_div_iff₀ hq'] at hg
    exact_mod_cast (show (0 : ℚ) < (x 0 : ℚ) by linarith)

theorem s4_separates : Nontermination (s4 (K := ℚ)) ∧
    ∀ q : ℕ, 0 < q → ¬ Nontermination (s4Grid q) :=
  ⟨s4_rational, s4_no_grid⟩

/-! ## S1 and S2 over both fields -/

section Rankings

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def s1 (x y : Fin 1 → K) : Prop := 1 ≤ x 0 ∧ y 0 = x 0 - 1

theorem s1_paths (n : ℕ) : ∃ z, PathFrom (s1 (K := K)) z n := by
  refine ⟨_, fun t _ => (n : K) - t, rfl, fun t ht => ?_⟩
  have le : (t : K) + 1 ≤ n := by exact_mod_cast ht
  change 1 ≤ (n : K) - t ∧ (n : K) - (t+1 : ℕ) = (n : K) - t - 1
  rw [Nat.cast_succ]
  constructor <;> linarith

theorem s1_rank : Chain.Rank (s1 (K := K)) 1 (fun _ => Chain.row ![(1 : K)]) (fun _ => 0) := by
  intro x y h
  refine ⟨0, by omega, ?_, fun j hj => (Nat.not_lt_zero j hj).elim, fun j _ => ?_⟩
  · simpa [Chain.row_apply] using (zero_le_one.trans h.1)
  · simp [Chain.row_apply, h.2]

/-- One variable and the rational affine ranking f(x) = x suffice. -/
theorem s1_separates :
    Chain.Rank (s1 (K := K)) 1 (fun _ => Chain.row ![(1 : K)]) (fun _ => 0) ∧
    ∀ n, ∃ z, PathFrom (s1 (K := K)) z n :=
  ⟨s1_rank, s1_paths⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
private theorem linear_two (f : (Fin 2 → K) →ₗ[K] K) (x : Fin 2 → K) :
    f x = f ![1, 0] * x 0 + f ![0, 1] * x 1 := by
  have he : x = x 0 • ![(1 : K), 0] + x 1 • ![(0 : K), 1] := by
    funext i
    fin_cases i <;> simp
  calc
    f x = f (x 0 • ![(1 : K), 0] + x 1 • ![(0 : K), 1]) := congrArg f he
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm (x 0), mul_comm (x 1)]

/-- Even arbitrary field coefficients in a finite tuple cannot rank S2. -/
theorem s2_no_rank [Archimedean K] (d : ℕ)
    (a : ℕ → (Fin 2 → K) →ₗ[K] K) (b : ℕ → K) :
    ¬ Chain.Rank Doubling.edge d a b := by
  intro rank
  obtain ⟨t, ht, evade⟩ := Doubling.uncovered (k := d) (fun i => a i ![1,0])
    (fun i => a i ![0,1]) (fun i => b i)
  let x := ![(t : K)^2, t]
  let y : Fin 2 → K := ![2*(t : K)^2, 3*(t : K)]
  have one : (1 : K) ≤ t := by exact_mod_cast ht
  have edge : Doubling.edge x y := ⟨one, by simp [x]; nlinarith, rfl, rfl⟩
  obtain ⟨i, hi, start, _, drop⟩ := rank x y edge
  have hd := drop i le_rfl
  rw [linear_two (a i) x] at start hd
  rw [linear_two (a i) y] at hd
  simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one] at start hd
  apply evade ⟨i, hi⟩
  refine ⟨start, ?_⟩
  dsimp only
  linarith

theorem s2_separates [Archimedean K] :
    ¬ Nontermination (Doubling.edge (R := K)) ∧
      ∀ d (a : ℕ → (Fin 2 → K) →ₗ[K] K) b, ¬ Chain.Rank Doubling.edge d a b :=
  ⟨Doubling.terminates, s2_no_rank⟩

end Rankings
/-! ## The four witnesses as actual integer matrices -/

def mat1 : Rows 1 3 where
  rhs := ![1, 1, -1]
  lhs := fun i => AddMonoidHom.mk' (fun z =>
    ![z.1 0, z.1 0 - z.2 0, z.2 0 - z.1 0] i)
    (by
      intro x y
      fin_cases i <;> simp [Pi.add_apply] <;> omega)

def mat2 : Rows 2 6 where
  rhs := ![1, 0, 0, 0, 0, 0]
  lhs := fun i => AddMonoidHom.mk' (fun z =>
    ![z.1 1, z.1 0 - z.1 1,
      2*z.1 0 - z.2 0, z.2 0 - 2*z.1 0,
      3*z.1 1 - z.2 1, z.2 1 - 3*z.1 1] i)
    (by
      intro x y
      fin_cases i <;> simp [Pi.add_apply] <;> omega)

def mat3 : Rows 2 5 where
  rhs := ![1, 0, 0, 0, 0]
  lhs := fun i => AddMonoidHom.mk' (fun z =>
    ![z.1 0, z.1 1 - z.2 0, z.2 0 - z.1 1,
      7*z.1 0 - 2*z.1 1 - z.2 1, z.2 1 - 7*z.1 0 + 2*z.1 1] i)
    (by
      intro x y
      fin_cases i <;> simp [Pi.add_apply] <;> omega)

def mat4 : Rows 1 3 where
  rhs := ![1, 0, 0]
  lhs := fun i => AddMonoidHom.mk' (fun z =>
    ![z.1 0, 2*z.2 0 - 3*z.1 0, 3*z.1 0 - 2*z.2 0] i)
    (by
      intro x y
      fin_cases i <;> simp [Pi.add_apply] <;> omega)

variable {d r : ℕ}

/-- Evaluate the same integer matrices over any ordered field. -/
def Over (K : Type) [Field K] [LinearOrder K] (P : Rows d r) (x y : Fin d → K) : Prop :=
  ∀ i, (P.rhs i : K) ≤ (∑ j, (P.A i j : K) * x j) + ∑ j, (P.B i j : K) * y j

section Matrices

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

theorem mat1_eq : Over K mat1 = s1 := by
  funext x y
  apply propext
  simp [Over, Fin.forall_fin_succ, mat1, Rows.A, Rows.B, Rows.unitVec, s1]
  intro _
  constructor
  · rintro ⟨a,b⟩
    linarith
  · intro h
    constructor <;> linarith

theorem mat2_eq : Over K mat2 = Doubling.edge := by
  funext x y
  apply propext
  simp [Over, Fin.forall_fin_succ, Fin.sum_univ_two, mat2, Rows.A, Rows.B, Rows.unitVec,
    Doubling.edge]
  intro _ _
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨le_antisymm a b, le_antisymm c d⟩
  · rintro ⟨h,g⟩
    exact ⟨h.le, h.ge, g.le, g.ge⟩

theorem mat3_iff (x y : Fin 2 → K) :
    Over K mat3 x y ↔ s3 (x 0, x 1) (y 0, y 1) := by
  simp [Over, Fin.forall_fin_succ, Fin.sum_univ_two, mat3, Rows.A, Rows.B, Rows.unitVec, s3]
  intro _
  constructor
  · rintro ⟨a,b,c,d⟩
    exact ⟨le_antisymm a b, by linarith⟩
  · rintro ⟨h,g⟩
    exact ⟨h.le, h.ge, by linarith, by linarith⟩

theorem mat3_runs : Nontermination (Over K mat3) ↔ Nontermination (s3 (K := K)) := by
  constructor
  · rintro ⟨_, x, _, h⟩
    exact ⟨_, fun n => (x n 0, x n 1), rfl, fun t => (mat3_iff _ _).mp (h t)⟩
  · rintro ⟨_, x, _, h⟩
    refine ⟨_, fun n => ![(x n).1, (x n).2], rfl, fun t => ?_⟩
    exact (mat3_iff _ _).mpr (h t)

theorem mat4_iff (x y : Fin 1 → K) : Over K mat4 x y ↔ s4 (x 0) (y 0) := by
  simp [Over, Fin.forall_fin_succ, mat4, Rows.A, Rows.B, Rows.unitVec, s4]
  intro _
  constructor
  · rintro ⟨a,b⟩
    linarith
  · intro h
    constructor <;> linarith

theorem mat4_runs : Nontermination (Over K mat4) ↔ Nontermination (s4 (K := K)) := by
  constructor
  · rintro ⟨_, x, _, h⟩
    exact ⟨_, fun n => x n 0, rfl, fun t => (mat4_iff _ _).mp (h t)⟩
  · rintro ⟨_, x, _, h⟩
    refine ⟨_, fun n _ => x n, rfl, fun t => ?_⟩
    exact (mat4_iff _ _).mpr (h t)

theorem mat4_no_grid (q : ℕ) (hq : 0 < q) :
    ¬ Nontermination (Grid.OnGrid mat4 q) := by
  rintro ⟨_, x, _, h⟩
  apply s4_no_grid q hq
  refine ⟨_, fun n => x n 0, rfl, fun t => ?_⟩
  let z := fun n i => (x n i : ℚ) / q
  exact (mat4_iff (z t) (z (t+1))).mp ((Grid.grid_iff _ hq _ _).mp (h t))

end Matrices

end SLC.Separations
