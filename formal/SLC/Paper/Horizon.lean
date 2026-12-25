import SLC.Paper.Chain
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Example 57. Different linear rankings at different horizons

The coordinates in order are s, p, q, c. To contradict the first
component of a putative global tuple, combine three copies of an even
step at s=4 with an odd step at s=12. This cancels both p and c, leaving
only a q displacement which becomes arbitrarily small.
-/

namespace SLC.Horizon

abbrev State (K : Type) := Fin 4 → K

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

def Box (x : State K) : Prop :=
  4 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 1 ≤ x 0 ∧ 0 ≤ x 2 ∧ 0 ≤ x 3

def Initial (x : State K) : Prop := Box x ∧ x 1 = 0 ∧ x 2 = 1

def Edge (x y : State K) : Prop :=
  Box x ∧ Box y ∧ y 0 = x 0 ∧ y 1 = x 0 - x 1 ∧ y 2 = x 2 / 2 ∧
    -1 ≤ x 3 - y 3 ∧ 3 - (x 0 - x 1) ≤ x 3 - y 3

/-- Only the starting state has to satisfy the initial constraints. -/
inductive Reach : ℕ → State K → Prop
  | start {x} : Initial x → Reach 0 x
  | next {j x y} : Reach j x → Edge x y → Reach (j+1) y

def Prefix (N : ℕ) (x y : State K) : Prop := ∃ j < N, Reach j x ∧ Edge x y

def All (x y : State K) : Prop := ∃ j, Reach j x ∧ Edge x y

private theorem signal {j : ℕ} {x : State K} (h : Reach j x) : 2^j * x 2 = 1 := by
  induction h with
  | start h => rw [h.2.2,pow_zero,one_mul]
  | next _ e ih =>
    rw [pow_succ,e.2.2.2.2.1]
    linarith only [ih]

def score (N : ℕ) : State K →ₗ[K] K where
  toFun x := x 3 + 2^(N+1) * x 2
  map_add' x y := by simp only [Pi.add_apply]; ring
  map_smul' r x := by simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply]; ring

theorem finite_rank (N : ℕ) :
    Chain.Rank (Prefix (K := K) N) 1 (fun _ => score N) (fun _ => 0) := by
  rintro x y ⟨j,hj,r,e⟩
  obtain ⟨bx,_,_,_,half,dc,_⟩ := e
  have q := bx.2.2.2.1
  have c := bx.2.2.2.2
  refine ⟨0,by decide,?_,fun i hi => False.elim (Nat.not_lt_zero i hi),?_⟩
  · change 0 ≤ x 3 + 2^(N+1) * x 2 + 0
    exact add_nonneg (add_nonneg c (mul_nonneg (pow_nonneg (by norm_num) _) q)) le_rfl
  · intro i hi
    have h : (2 : K)^(j+1) ≤ 2^N :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hj)
    have large := mul_le_mul_of_nonneg_right h q
    rw [pow_succ] at large
    change 1 ≤ x 3 + 2^(N+1)*x 2 - (y 3 + 2^(N+1)*y 2)
    rw [half,pow_succ]
    linarith only [large,signal r,dc]

theorem terminates [Archimedean K] {x : State K} (h : Initial x) : ¬ RunFrom Edge x := by
  rintro ⟨w,rfl,e⟩
  have bound (n : ℕ) : w (2*n) 1 = 0 ∧ w (2*n) 3 + 2*(n : K) ≤ w 0 3 := by
    induction n with
    | zero => simpa using h.2.1
    | succ n ih =>
      obtain ⟨_,_,hs,hp,_,d,_⟩ := e (2*n)
      obtain ⟨_,_,_,hp',_,_,d'⟩ := e (2*n+1)
      rw [hp,hs,ih.1] at hp' d'
      rw [show 2*(n+1) = 2*n+1+1 by omega, hp', Nat.cast_succ]
      constructor
      · ring
      · linarith only [ih.2,d,d']
  obtain ⟨n,hn⟩ := exists_nat_gt (w 0 3)
  linarith only [hn, (bound n).2, (e (2*n)).1.2.2.2.2, Nat.cast_nonneg (α := K) n]

private def q : ℕ → K
  | 0 => 1
  | n+1 => q n / 2 / 2

private theorem small (n : ℕ) : 0 ≤ q (K := K) n ∧ ((n : K)+1) * q n ≤ 1 := by
  induction n with
  | zero => simp [q]
  | succ n ih =>
    rw [q,Nat.cast_succ]
    constructor
    · exact div_nonneg (div_nonneg ih.1 (by norm_num)) (by norm_num)
    · linarith only [ih.1,ih.2,mul_nonneg (Nat.cast_nonneg (α := K) n) ih.1]

private theorem up {s c r : K} (hs : 4 ≤ s) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    Edge ![s,0,r,c] ![s,s,r/2,c+1] := by
  simp [Edge,Box]
  all_goals repeat' first | constructor | linarith

private theorem down {s c r : K} (hs : 4 ≤ s) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    Edge ![s,s,r/2,c+2+1] ![s,0,r/2/2,c] := by
  simp [Edge,Box]
  all_goals repeat' first | constructor | linarith

private theorem pairs (n : ℕ) {s c : K} (hs : 4 ≤ s) (hc : 0 ≤ c) :
    Reach (2*n) ![s,0,q n,c] := by
  induction n generalizing c with
  | zero =>
    apply Reach.start
    simp [Initial, Box, q]
    all_goals repeat' first | constructor | linarith
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega,q]
    have nn := (small (K := K) n).1
    exact ((ih (c := c+2) (by linarith)).next (up hs (by linarith) nn)).next (down hs hc nn)

private theorem cancel (r : K) :
    (3 : K) • (![4,0,r,0] - ![4,4,r/2,1] : State K) +
      (![12,12,r/2,0+2+1] - ![12,0,r/2/2,0] : State K) =
    (7*r/4) • (![0,0,1,0] : State K) := by
  funext i
  fin_cases i <;> simp <;> ring

theorem no_rank [Archimedean K] (d : ℕ) (a : ℕ → State K →ₗ[K] K) (b : ℕ → K) :
    ¬ Chain.Rank All d a b := by
  intro h
  have drop (x y : State K) (e : All x y) : 1 ≤ a 0 x - a 0 y := by
    obtain ⟨i,_,_,_,dec⟩ := h _ _ e
    exact dec 0 (Nat.zero_le i)
  obtain ⟨n,hn⟩ := exists_nat_gt (a 0 ![0,0,1,0])
  obtain ⟨nn,sm⟩ := small (K := K) n
  have p4 : (4 : K) ≤ 4 := le_rfl
  have p12 : (4 : K) ≤ 12 := by norm_num
  have first := drop _ _ ⟨2*n, pairs n p4 (le_refl 0), up p4 (le_refl 0) nn⟩
  have c : (0 : K) ≤ 0+2 := by norm_num
  have second := drop _ _ ⟨2*n+1, (pairs n p12 c).next (up p12 c nn),
    down p12 (le_refl 0) nn⟩
  have comb := congrArg (a 0) (cancel (q (K := K) n))
  simp only [map_add,map_sub,map_smul,smul_eq_mul] at comb
  linarith only [comb, first, second, sm, nn, mul_le_mul_of_nonneg_right hn.le nn]

/-- Example 57 over every Archimedean ordered field, including ℚ and ℝ. -/
theorem example57 (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Archimedean K] :
    (∀ x : State K, Initial x → ¬ RunFrom Edge x) ∧
    (∀ N, Chain.Rank (Prefix (K := K) N) 1 (fun _ => score N) (fun _ => 0)) ∧
    (∀ d (a : ℕ → State K →ₗ[K] K) (b : ℕ → K), ¬ Chain.Rank All d a b) :=
  ⟨fun _ h => terminates h, finite_rank, no_rank⟩

end SLC.Horizon
