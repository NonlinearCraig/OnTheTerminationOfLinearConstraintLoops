import SLC.Paper.PeriodicRun

/-!
# Output dimensions of the periodic construction

If every period of a variable is at most H then each clause block uses
at most H³ cells. The product clock only appears as a binary integer.
-/

namespace SLC.Periodic
open Finset

variable {s c H : ℕ}

theorem Moduli.total_bound (p : Moduli s) (h : ∀ i, p.p i ≤ H) :
    p.total ≤ H^s := by
  unfold Moduli.total
  simpa only [prod_const,Finset.card_univ,Fintype.card_fin] using
    (prod_le_prod' (s := univ) (f := p.p) (g := fun _ => H) (fun i _ => h i))

theorem Moduli.clock_bound (p : Moduli s) (h : ∀ i, p.p i ≤ H) :
    p.total-1 < 2^(H*s) := by
  have g (u : ℕ) : u + 1 ≤ 2^u := by
    induction u with
    | zero => simp
    | succ i ih => rw [pow_succ]; omega
  have pos := p.total_pos
  rw [pow_mul]
  exact (Nat.sub_lt pos (by decide)).trans_le
    ((p.total_bound h).trans (Nat.pow_le_pow_left ((Nat.le_succ _).trans (g H)) s))

namespace Formula
variable (F : Formula s c) (p : Moduli s)

theorem period_bound (hH : 1 ≤ H) (h : ∀ i, p.p i ≤ H) (b : Block s c) :
    F.period p b ≤ H^3 := by
  cases b with
  | inl i => exact (h i).trans (le_self_pow₀ hH (by decide))
  | inr j =>
    calc
      F.period p (.inr j) ≤ ∏ _i ∈ F.support j, H := prod_le_prod' fun i _ => h i
      _ ≤ H^3 := by rw [prod_const]; exact pow_le_pow_right₀ hH (F.support_card j)

theorem count (hH : 1 ≤ H) (h : ∀ i, p.p i ≤ H) :
    let S := F.schedule p
    Fintype.card S.Cell ≤ (s+c)*H^3 ∧
    Fintype.card S.Vars ≤ (s+c)*H^3+1 ∧
    Fintype.card S.Row ≤ 3+(s+c)*H^3*4 := by
  let S := F.schedule p
  have cells : Fintype.card S.Cell ≤ (s+c)*H^3 := by
    simp only [Schedule.Cell,Fintype.card_sigma,Fintype.card_fin]
    refine (sum_le_sum (fun i _ => F.period_bound p hH h i)).trans ?_
    simp
  refine ⟨cells,?_,?_⟩
  · simp only [Schedule.Vars,Fintype.card_option]
    exact Nat.add_le_add_right cells _
  · simp only [Schedule.Row,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right 4 cells) _

theorem prime_count :
    let p := firstPrimes s
    let S := F.schedule p
    let H := primeAt s
    Fintype.card S.Cell ≤ (s+c)*H^3 ∧
    Fintype.card S.Vars ≤ (s+c)*H^3+1 ∧
    Fintype.card S.Row ≤ 3+(s+c)*H^3*4 ∧ p.total-1 < 2^(H*s) := by
  have h (i : Fin s) : (firstPrimes s).p i ≤ primeAt s := (primeAt_strict i.isLt).le
  obtain ⟨a,b,d⟩ := F.count (firstPrimes s) (primeAt_prime s).pos h
  exact ⟨a,b,d,(firstPrimes s).clock_bound h⟩

end Formula
end SLC.Periodic
