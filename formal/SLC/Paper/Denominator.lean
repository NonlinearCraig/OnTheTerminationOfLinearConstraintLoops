import SLC.Parametric
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact finite runtime on a fixed grid

The final claim of Theorem 42 in the 54-page manuscript. A two-variable,
nine-row deterministic loop has rational maximum length N. Matching this
length on the grid with denominator q requires and suffices that 2^N divides q.
The last theorem specializes to N = 2^k and bounds the binary lengths of both
the displayed integral input coefficients and the required denominator.
-/

namespace SLC.Denominator

abbrev Point := Fin 2 → ℚ

/-- The five source guards followed by the affine update. The endpoint of
the final step need not satisfy the source guards. -/
def Edge (N : ℕ) (a b : Point) : Prop :=
  1 ≤ a 0 ∧ a 0 ≤ (N : ℚ) ∧ 0 ≤ a 1 ∧ a 1 ≤ 1 ∧ a 0 - N + 1 ≤ a 1 ∧
    b 0 = a 0 - 1 ∧ b 1 = a 1 / 2

/-- Store both signs of each update equality, clearing the denominator 2. -/
def matrix (N : ℕ) : Rows 2 9 where
  rhs := ![1, -(N : ℤ), 0, -1, 1 - (N : ℤ), 1, -1, 0, 0]
  lhs := fun i => AddMonoidHom.mk' (fun z =>
    ![z.1 0, -z.1 0, z.1 1, -z.1 1, z.1 1 - z.1 0,
      z.1 0 - z.2 0, z.2 0 - z.1 0, z.1 1 - 2 * z.2 1, 2 * z.2 1 - z.1 1] i)
    (by
      intro a b
      fin_cases i <;> simp [Pi.add_apply] <;> omega)

/-- Interpret the coefficient matrices of the integer rows over ℚ. -/
def OverQ (P : Rows 2 9) (a b : Point) : Prop :=
  ∀ i, (P.rhs i : ℚ) ≤ (∑ j, (P.A i j : ℚ) * a j) + ∑ j, (P.B i j : ℚ) * b j

theorem matrix_iff (N : ℕ) (a b : Point) : OverQ (matrix N) a b ↔ Edge N a b := by
  simp [OverQ, Fin.forall_fin_succ, Fin.sum_univ_two, matrix, Rows.A, Rows.B,
    Rows.unitVec, Edge]
  intro _ _ _ _
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅⟩
    refine ⟨?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃,h₄,h₅]
  · rintro ⟨h₁,h₂,h₃⟩
    refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [h₁,h₂,h₃]

def scale (q : ℕ) (z : Vec 2) : Point := fun j => (z j : ℚ) / q

theorem grid_edge_iff (N : ℕ) {q : ℕ} (hq : 0 < q) (a b : Vec 2) :
    Grid.OnGrid (matrix N) q a b ↔ Edge N (scale q a) (scale q b) :=
  (Grid.grid_iff _ hq _ _).trans (matrix_iff _ _ _)

variable {N n q : ℕ}

theorem deterministic {a b c : Point} (h : Edge N a b) (g : Edge N a c) : b = c := by
  obtain ⟨_,_,_,_,_,hb,hb'⟩ := h
  obtain ⟨_,_,_,_,_,hc,hc'⟩ := g
  funext i
  fin_cases i
  · exact hb.trans hc.symm
  · exact hb'.trans hc'.symm

def orbit (N i : ℕ) : Point := ![(N : ℚ) - i, 1 / 2 ^ i]

theorem orbit_step {i : ℕ} (hi : i < N) : Edge N (orbit N i) (orbit N (i+1)) := by
  have h : (i : ℚ) + 1 ≤ N := by exact_mod_cast hi
  have p : 0 < (2 : ℚ) ^ i := by positivity
  have r : 0 ≤ 1 / (2 : ℚ) ^ i := div_nonneg zero_le_one p.le
  simp only [Edge, orbit, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_add,
    Nat.cast_one]
  refine ⟨by linarith only [h], sub_le_self _ (Nat.cast_nonneg _), r, ?_, ?_, ?_, ?_⟩
  · rw [div_le_iff₀ p, one_mul]
    exact one_le_pow₀ (by norm_num)
  · by_cases e : i = 0
    · subst i
      simp
    · have h₁ : (1 : ℚ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr e
      linarith only [h₁,r]
  · ring
  · rw [pow_succ, div_div]

/-- The countdown coordinate fixes the length, even for a fractional start. -/
private theorem progress {z : ℕ → Point}
    (h : ∀ i < n, Edge N (z i) (z (i+1))) {j : ℕ} (hj : j ≤ n) :
    z j 0 = z 0 0 - (j : ℚ) ∧ z j 1 * 2 ^ j = z 0 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨t,x⟩ := ih (Nat.le_of_succ_le hj)
    obtain ⟨_,_,_,_,_,next,half⟩ := h j hj
    constructor
    · rw [next,t,Nat.cast_succ]
      ring
    · rw [half,pow_succ,← x]
      ring

private theorem start_bounds {z : ℕ → Point}
    (h : ∀ i < n, Edge N (z i) (z (i+1))) (hn : 0 < n) :
    (n : ℚ) ≤ z 0 0 ∧ z 0 0 ≤ (N : ℚ) := by
  have last := (h (n-1) (by omega)).1
  rw [(progress h (Nat.sub_le _ _)).1, Nat.cast_sub hn, Nat.cast_one] at last
  exact ⟨by linarith only [last],(h 0 hn).2.1⟩

theorem length_le {a : Point} (h : PathFrom (Edge N) a n) : n ≤ N := by
  by_cases e : n = 0
  · exact e ▸ Nat.zero_le _
  obtain ⟨z,_,hz⟩ := h
  obtain ⟨l,r⟩ := start_bounds hz (Nat.pos_of_ne_zero e)
  exact_mod_cast l.trans r

/-- A full path has the unique initial point (N,1) and visits every point
of the displayed orbit, including the endpoint after the guard expires. -/
theorem rigid {z : ℕ → Point} (hN : 0 < N)
    (h : ∀ i < N, Edge N (z i) (z (i+1))) {j : ℕ} (hj : j ≤ N) :
    z j = orbit N j := by
  obtain ⟨l,r⟩ := start_bounds h hN
  have t : z 0 0 = (N : ℚ) := le_antisymm r l
  obtain ⟨_,_,_,u,v,_⟩ := h 0 hN
  have x : z 0 1 = 1 := by linarith only [u,v,t]
  obtain ⟨a,b⟩ := progress h hj
  funext i
  fin_cases i
  · exact a.trans (by rw [t]; rfl)
  · apply (eq_div_iff (by positivity : (2 : ℚ)^j ≠ 0)).mpr
    exact b.trans x

/-- The rational maximum is attained, and no longer path exists. -/
theorem rational_maximum (N : ℕ) :
    PathFrom (Edge N) (orbit N 0) N ∧
    ∀ (n : ℕ) (a : Point), PathFrom (Edge N) a n → n ≤ N :=
  ⟨⟨orbit N,rfl,fun _ hi => orbit_step hi⟩,fun _ _ h => length_le h⟩

theorem grid_le {a : Vec 2} (hq : 0 < q) (h : PathFrom (Grid.OnGrid (matrix N) q) a n) :
    n ≤ N := by
  obtain ⟨z,_,hz⟩ := h
  exact length_le (a := scale q (z 0))
    ⟨scale q ∘ z,rfl,fun i hi => (grid_edge_iff N hq _ _).mp (hz i hi)⟩

private def numerator (N q i : ℕ) : Vec 2 :=
  ![((N : ℤ) - i) * q, ((q / 2 ^ i : ℕ) : ℤ)]

private theorem scaled_numerator (hq : 0 < q) (hdiv : 2 ^ N ∣ q) {i : ℕ} (hi : i ≤ N) :
    scale q (numerator N q i) = orbit N i := by
  have hq' : (q : ℚ) ≠ 0 := (Nat.cast_pos.mpr hq).ne'
  funext j
  fin_cases j
  · change (((((N : ℤ) - i) * q : ℤ) : ℚ) / q) = (N : ℚ) - i
    rw [div_eq_iff hq']
    simp
  · change (((q / 2 ^ i : ℕ) : ℤ) : ℚ) / q = 1 / 2 ^ i
    rw [div_eq_div_iff hq' (by positivity : (2 : ℚ) ^ i ≠ 0), one_mul]
    exact_mod_cast Nat.div_mul_cancel ((pow_dvd_pow 2 hi).trans hdiv)

theorem grid_iff (N : ℕ) (hq : 0 < q) :
    (∃ a, PathFrom (Grid.OnGrid (matrix N) q) a N) ↔ 2 ^ N ∣ q := by
  constructor
  · rintro ⟨_,z,_,h⟩
    by_cases e : N = 0
    · simp [e]
    have step (i : ℕ) (hi : i < N) : Edge N ((scale q ∘ z) i) ((scale q ∘ z) (i+1)) :=
      (grid_edge_iff N hq _ _).mp (h i hi)
    have last := congrFun (rigid (Nat.pos_of_ne_zero e) step le_rfl) 1
    change (z N 1 : ℚ) / q = 1 / 2 ^ N at last
    rw [div_eq_div_iff (Nat.cast_pos.mpr hq).ne' (by positivity : (2 : ℚ) ^ N ≠ 0),
      one_mul,mul_comm] at last
    apply Int.natCast_dvd_natCast.mp
    exact ⟨z N 1,by exact_mod_cast last.symm⟩
  · intro hd
    refine ⟨_,numerator N q,rfl,fun i hi => ?_⟩
    rw [grid_edge_iff N hq,scaled_numerator hq hd hi.le,scaled_numerator hq hd hi]
    exact orbit_step hi

/-- Maximum length in edge count with unrestricted starts. -/
def Maximum {α : Type} (R : α → α → Prop) (m : ℕ) : Prop :=
  (∃ a, PathFrom R a m) ∧ ∀ n a, PathFrom R a n → n ≤ m

theorem rational_matrix_maximum (N : ℕ) : Maximum (OverQ (matrix N)) N := by
  have e : OverQ (matrix N) = Edge N := by
    funext a b
    exact propext (matrix_iff N a b)
  rw [e]
  exact ⟨⟨_,(rational_maximum N).1⟩,(rational_maximum N).2⟩

theorem grid_maximum_iff (N : ℕ) (hq : 0 < q) :
    Maximum (Grid.OnGrid (matrix N) q) N ↔ 2 ^ N ∣ q :=
  ⟨fun h => (grid_iff N hq).mp h.1,
    fun h => ⟨(grid_iff N hq).mpr h,fun _ _ p => grid_le hq p⟩⟩

/-- The shorter orbit has second coordinate zero throughout. It works on
every grid and starts one unit lower on the countdown. -/
private theorem shorter (N : ℕ) (hq : 0 < q) :
    ∃ a, PathFrom (Grid.OnGrid (matrix N) q) a (N-1) := by
  let z (j : ℕ) : Vec 2 := ![((N : ℤ) - 1 - j) * q, 0]
  have scaled (j : ℕ) : scale q (z j) = ![(N : ℚ) - 1 - j, 0] := by
    funext i
    fin_cases i
    · change (((((N : ℤ) - 1 - j) * q : ℤ) : ℚ) / q) = (N : ℚ) - 1 - j
      rw [div_eq_iff (Nat.cast_pos.mpr hq).ne']
      simp
    · simp [scale,z]
  refine ⟨_,z,rfl,fun i hi => ?_⟩
  have h : (i : ℚ) + 2 ≤ N := by exact_mod_cast (show i + 2 ≤ N by omega)
  have p : (0 : ℚ) ≤ i := Nat.cast_nonneg i
  rw [grid_edge_iff N hq,scaled,scaled]
  simp only [Edge, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_succ]
  refine ⟨?_,?_,le_rfl,zero_le_one,?_,?_,zero_div _ |>.symm⟩ <;> linarith only [h,p]

/-- Exact maximum even on grids whose denominator lacks a factor 2. -/
theorem exact_grid_runtime (N : ℕ) (hq : 0 < q) :
    Maximum (Grid.OnGrid (matrix N) q) (if 2 ^ N ∣ q then N else N-1) := by
  split
  · exact (grid_maximum_iff N hq).mpr ‹_›
  · rename_i h
    refine ⟨shorter N hq, fun n a p => ?_⟩
    have hn := grid_le hq p
    have ne : n ≠ N := by
      rintro rfl
      exact h ((grid_iff _ hq).mp ⟨a,p⟩)
    omega

/-- One sign bit and the binary magnitude, writing zero with one digit. -/
def signedBits (z : ℤ) : ℕ := z.natAbs.log2 + 2

/-- Total length of the 45 integer coefficients, including all zeros. -/
def coefficientBits (P : Rows 2 9) : ℕ :=
  ∑ i, (signedBits (P.rhs i) + ∑ j, (signedBits (P.A i j) + signedBits (P.B i j)))

private theorem small_coefficients (N : ℕ) : ∀ i j,
    signedBits ((matrix N).A i j) ≤ 3 ∧ signedBits ((matrix N).B i j) ≤ 3 := by
  simp [Fin.forall_fin_succ,Rows.A,Rows.B,matrix,Rows.unitVec]
  decide

private theorem rhs_size (N : ℕ) (p : 1 ≤ N) (i : Fin 9) :
    ((matrix N).rhs i).natAbs ≤ N := by
  fin_cases i <;> simp [matrix] <;> omega

private theorem rhs_bits (k : ℕ) (i : Fin 9) : signedBits ((matrix (2 ^ k)).rhs i) ≤ k + 2 := by
  have h := rhs_size _ (Nat.one_le_two_pow (n := k)) i
  unfold signedBits
  apply Nat.add_le_add_right
  by_cases e : ((matrix (2 ^ k)).rhs i).natAbs = 0
  · simp [e]
  · exact Nat.le_of_lt_succ ((Nat.log2_lt e).mpr
      (lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

theorem coefficient_bits (k : ℕ) : coefficientBits (matrix (2 ^ k)) ≤ 9 * (k + 14) := by
  unfold coefficientBits
  have card : (Finset.univ : Finset (Fin 9)).card • (k + 14 : ℕ) = 9 * (k + 14) := by
    simp
  rw [← card]
  apply Finset.sum_le_card_nsmul
  intro i _
  rw [Fin.sum_univ_two]
  have h := rhs_bits k i
  have a := small_coefficients (2 ^ k) i 0
  have b := small_coefficients (2 ^ k) i 1
  omega

/-- The least denominator length preserving the exact rational maximum
is 2^k + 1 bits, although the matrices have only linearly many bits. -/
theorem exponential_bits (k : ℕ) :
    let N := 2 ^ k
    let P := matrix N
    coefficientBits P ≤ 9 * (k + 14) ∧ Maximum (OverQ P) N ∧
      (∀ q : ℕ, 0 < q → Maximum (Grid.OnGrid P q) N → 2 ^ k + 1 ≤ q.log2 + 1) ∧
      ∃ q : ℕ, 0 < q ∧ Maximum (Grid.OnGrid P q) N ∧ q.log2 + 1 = 2 ^ k + 1 := by
  dsimp only
  refine ⟨coefficient_bits k,rational_matrix_maximum _,?_,?_⟩
  · intro q hq h
    exact Nat.add_le_add_right
      ((Nat.le_log2 hq.ne').mpr (Nat.le_of_dvd hq ((grid_maximum_iff _ hq).mp h))) 1
  · have h : 0 < 2 ^ (2 ^ k) := Nat.pow_pos (by decide)
    exact ⟨_,h,(grid_maximum_iff _ h).mpr dvd_rfl,by rw [Nat.log2_two_pow]⟩

end SLC.Denominator
