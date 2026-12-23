import SLC.SpectrumCore
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Runtime of the finite-depth integer examples in Theorem 37

The deterministic orbit has a closed form after doubling its first
coordinate. A sufficiently large integral slack realizes each requested
length. The optional timer prevents every longer path, using integrality
of the slack in the distinction between zero and at least one.
-/

namespace SLC.Spectrum

def orbit (t : Option ℕ) (x : Vec 4) : ℕ → Vec 4
  | 0 => x
  | j+1 => update t (orbit t x j)

/-- Closed form without division by two. -/
theorem orbit_eq (t : Option ℕ) (x : Vec 4) (j : ℕ) :
    orbit t x j 1 = 2^j * x 1 ∧
    2 * orbit t x j 0 = 2^j * (2 * x 0 - j * x 1) ∧
    orbit t x j 2 = x 2 ∧
    orbit t x j 3 = x 3 + j * (tick t x - x 3) := by
  induction j with
  | zero => simp [orbit]
  | succ j ih =>
    rw [orbit]
    change 2 * orbit t x j 1 = _ ∧ 2 * (2 * orbit t x j 0 - orbit t x j 1) = _ ∧
      orbit t x j 2 = _ ∧ tick t (orbit t x j) = _
    refine ⟨?_,?_,ih.2.2.1,?_⟩
    · rw [ih.1,pow_succ]
      ring
    · rw [ih.2.1,ih.1,pow_succ,Nat.cast_succ]
      ring
    · cases t <;> simp only [tick,ih.2.2.2,ih.2.2.1,Nat.cast_succ] <;> ring

theorem path_iff (M : ℕ) (t : Option ℕ) (x : Vec 4) (l : ℕ) :
    PathFrom (Step M t) x l ↔ ∀ j < l, guard M t (orbit t x j) := by
  constructor
  · rintro ⟨u,rfl,h⟩
    have it (j : ℕ) (hj : j ≤ l) : u j = orbit t (u 0) j := by
      induction j with
      | zero => rfl
      | succ j ih => rw [(h j hj).2,orbit,← ih (by omega)]
    intro j hj
    rw [← it j hj.le]
    exact (h j hj).1
  · exact fun h => ⟨orbit t x,rfl,fun j hj => ⟨h j hj,rfl⟩⟩

/-- A single choice of source works with or without a timer. -/
def start (l : ℕ) : Vec 4 := ![(l : ℤ),1,(l : ℤ) * 2^l,0]

private theorem timer_legal (t : Option ℕ) {j l : ℕ} (hj : j < l)
    (hl : ∀ n, t = some n → l ≤ n) :
    timerGuard t (orbit t (start l) j) := by
  cases t with
  | none => exact True.intro
  | some n =>
    have h := hl n rfl
    obtain ⟨_,_,hs,hu⟩ := orbit_eq (some n) (start l) j
    rw [timerGuard,hu,hs,tick]
    change 0 ≤ 0 + (j : ℤ) * (0 + K (some n) * ((l : ℤ)*2^l) - 1 - 0) ∧
      0 + (j : ℤ) * (0 + K (some n) * ((l : ℤ)*2^l) - 1 - 0) ≤
      ((n : ℤ) - 1) * K (some n) * ((l : ℤ)*2^l)
    simp only [zero_add,sub_zero,mul_assoc]
    have hpow : 1 ≤ (2 : ℤ)^l := one_le_pow₀ (by decide)
    have hrate : 1 ≤ K (some n) * ((l : ℤ)*2^l) :=
      one_le_mul_of_one_le_of_one_le (K_pos _) (one_le_mul_of_one_le_of_one_le
        (by omega) hpow)
    refine ⟨mul_nonneg (by omega) (by omega),?_⟩
    exact (mul_le_mul_of_nonneg_left (sub_le_self _ (by decide : (0 : ℤ) ≤ 1))
      (by omega : 0 ≤ (j : ℤ))).trans
      (mul_le_mul_of_nonneg_right (by omega) (by omega))

theorem realize (M : ℕ) (t : Option ℕ) (l : ℕ) (hl : ∀ n, t = some n → l ≤ n) :
    PathFrom (Step M t) (start l) l := by
  rw [path_iff]
  intro j hj
  obtain ⟨hy,hx,hs,_⟩ := orbit_eq t (start l) j
  change orbit t (start l) j 1 = 2^j * 1 at hy
  change 2 * orbit t (start l) j 0 = 2^j * (2 * (l : ℤ) - j * 1) at hx
  change orbit t (start l) j 2 = (l : ℤ) * 2^l at hs
  rw [mul_one] at hy
  rw [mul_one] at hx
  have p : 1 ≤ (2 : ℤ)^j := one_le_pow₀ (by decide)
  have q : (2 : ℤ)^j ≤ 2^l := pow_le_pow_right₀ (by decide) hj.le
  have nn : 0 ≤ (l : ℤ)*2^l := mul_nonneg (by omega) (by omega)
  refine ⟨by omega, by omega, ?_, ?_, timer_legal t hj hl⟩
  · have z : 0 ≤ (2 : ℤ)^j * (2 * (l : ℤ) - j) := mul_nonneg (by omega) (by omega)
    omega
  · have h₁ := mul_le_mul_of_nonneg_left
      (show 2 * (l : ℤ) - j ≤ 2 * l by omega) (show 0 ≤ (2 : ℤ)^j by omega)
    have h₂ := mul_le_mul_of_nonneg_right q (show 0 ≤ 2 * (l : ℤ) by omega)
    have h₃ := mul_le_mul_of_nonneg_right (K_pos t) nn
    have h₄ : 0 ≤ (M : ℤ) * orbit t (start l) j 1 := mul_nonneg (by omega) (by omega)
    rw [hs]
    linarith only [hx,h₁,h₂,h₃,h₄]

/-- The timer cannot remain legal through the source at time n. -/
theorem timer_bound {M n l : ℕ} (hn : 1 ≤ n) {x : Vec 4}
    (h : PathFrom (Step M (some n)) x l) : l ≤ n := by
  by_contra! hlt
  rw [path_iff] at h
  have g : guard M (some n) x := h 0 (by omega)
  have s := g.2.1
  have u := g.2.2.2.2
  have v := (h n hlt).2.2.2.2
  obtain ⟨_,_,hs,hu⟩ := orbit_eq (some n) x n
  rw [timerGuard] at u
  rw [timerGuard,hu,hs,tick] at v
  by_cases zero : x 2 = 0
  · simp only [zero,mul_zero,add_zero] at u v
    linarith only [u.2,v.1,show (1 : ℤ) ≤ n by omega]
  · have r := mul_le_mul_of_nonneg_left (show 1 ≤ x 2 by omega)
      (show 0 ≤ K (some n) by have := K_pos (some n); omega)
    have e : K (some n) = (n : ℤ) + 1 := rfl
    linarith only [u.1,v.2,r,e]

theorem finite_time (M n : ℕ) (hn : 1 ≤ n) (l : ℕ) :
    (∃ z, PathFrom (Step M (some n)) z l) ↔ l ≤ n := by
  refine ⟨fun ⟨_,h⟩ => timer_bound hn h,fun h => ⟨_,realize M _ l ?_⟩⟩
  intro m hm
  exact (Option.some.inj hm) ▸ h

theorem unbounded_time (M l : ℕ) : ∃ z, PathFrom (Step M none) z l :=
  ⟨_,realize M none l (by simp)⟩

/-- Unified characterization by the set of all finite path lengths. -/
theorem runtime (M : ℕ) (t : Option ℕ) (ht : ∀ n, t = some n → 1 ≤ n) (l : ℕ) :
    (∃ z, PathFrom (Step M t) z l) ↔ ∀ n, t = some n → l ≤ n := by
  refine ⟨?_,fun h => ⟨_,realize M _ l h⟩⟩
  rintro ⟨z,h⟩ n rfl
  exact timer_bound (ht _ rfl) h

theorem nonempty (M : ℕ) (t : Option ℕ) (ht : ∀ n, t = some n → 1 ≤ n) :
    ∃ x y, Step M t x y := by
  obtain ⟨u,_,run⟩ := realize M t 1 ht
  exact ⟨_,_,run 0 Nat.zero_lt_one⟩

/-- Unbounded time without a timer does not produce an infinite integer
run. Every fixed source eventually fails the guard on x. -/
theorem terminates (M : ℕ) (t : Option ℕ) : ¬ Nontermination (Step M t) := by
  rintro ⟨x,h⟩
  have g (j : ℕ) : guard M t (orbit t x j) :=
    (path_iff _ _ _ _).mp (run_deep _ h (j+1)) j (Nat.lt_succ_self _)
  have init : guard M t x := g 0
  let j := (2 * x 0).natAbs + 1
  have y := mul_le_mul_of_nonneg_left init.1 (show 0 ≤ (j : ℤ) by omega)
  have neg : 2 * x 0 - (j : ℤ) * x 1 < 0 := by
    dsimp only [j] at y ⊢
    omega
  have impossible := mul_neg_of_pos_of_neg (pow_pos (by decide : (0 : ℤ) < 2) j) neg
  rw [← (orbit_eq t x j).2.1] at impossible
  have := (g j).2.2.1
  omega

end SLC.Spectrum
