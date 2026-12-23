import SLC.Paper.RegularSignsDominance
import SLC.Paper.RegularSignsSelected

/-!
# The degree test on a single rate in Lemma 65

After dividing by the exponential, keep a selected set of coordinates
positive, force the lower-leading coordinates to zero, and leave the
others free. The starting block may have arbitrarily high degree.
-/

namespace SLC.RegularSigns.Windows
open Finset
open Polynomial (Degree BoundedSum)
open Shift (Block)
noncomputable section

variable {I P Z : Type} [Fintype I] [Fintype P] [Fintype Z] {l k D : ℕ} {r : ℝ}

private theorem equations (A B : I → (Fin D → ℝ) →ₗ[ℝ] ℝ)
    (G : P → (Fin D → ℝ) →ₗ[ℝ] ℝ) (H : Z → (Fin D → ℝ) →ₗ[ℝ] ℝ)
    (x : ℕ → Fin D → ℝ) (eq : ∀ n i, A i (x n) + B i (x (n+1)) = 0)
    (zero : ∀ n j, H j (x n) = 0)
    (big : ∀ j, ∃ c : ℝ, 0 < c ∧ ∀ n, c ≤ G j (x n))
    (slow : Slow (RingHom.id ℝ) x) :
    ∃ y : ℕ → Fin D → ℝ, (∀ n i, A i (y n) + B i (y (n+1)) = 0) ∧
      (∀ n j, H j (y n) = 0) ∧ (∀ n j, 1 ≤ G j (y n)) ∧
      ∀ a : (Fin D → ℝ) →ₗ[ℝ] ℝ, Degree D (fun n => a (y n)) := by
  let U : P ⊕ Bool × (I ⊕ Z) → (Fin D → ℝ) →ₗ[ℝ] ℝ :=
    Sum.elim G (fun p => if p.1 then Sum.elim A H p.2 else -Sum.elim A H p.2)
  let F : I ⊕ Z → (Fin D → ℝ) →ₗ[ℝ] ℝ := Sum.elim B (fun _ => 0)
  let V : P ⊕ Bool × (I ⊕ Z) → (Fin D → ℝ) →ₗ[ℝ] ℝ :=
    Sum.elim (fun _ => 0) (fun p => if p.1 then F p.2 else -F p.2)
  have all (n : ℕ) : ∀ i, 0 ≤ U i (x n) + V i (x (n+1)) := by
    have h (q : I ⊕ Z) : Sum.elim A H q (x n) + F q (x (n+1)) = 0 := by
      rcases q with i|j
      · exact eq n i
      change H j (x n) + 0 = 0
      rw [zero,add_zero]
    rintro (j|⟨b,q⟩)
    · obtain ⟨c,hc,b⟩ := big j
      change 0 ≤ G j (x n) + 0
      rw [add_zero]
      exact hc.le.trans (b n)
    cases b
    · change 0 ≤ -Sum.elim A H q (x n) + -F q (x (n+1))
      rw [← neg_add,h,neg_zero]
    exact (h q).ge
  have div (j : P) : ¬ BoundedSum (fun n => G j (x n)) := by
    obtain ⟨c,hc,b⟩ := big j
    rintro ⟨C,hC⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (C/c)
    have le := (sum_le_sum (s := range n) (fun i _ => b i)).trans (hC n)
    exact ((div_lt_iff₀ hc).mp hn).not_ge (by simpa [nsmul_eq_mul] using le)
  obtain ⟨y,run,pos,deg⟩ := Polynomial.prescribed (φ := RingHom.id ℝ) (fun _ _ h => h) G
    (fun j => ⟨.inl j,rfl,rfl⟩) x all slow div
  have ok (n : ℕ) (q : I ⊕ Z) : Sum.elim A H q (y n) + F q (y (n+1)) = 0 := by
    have a : 0 ≤ Sum.elim A H q (y n) + F q (y (n+1)) := run n (.inr (true,q))
    have b : 0 ≤ -Sum.elim A H q (y n) + -F q (y (n+1)) := run n (.inr (false,q))
    linarith only [a,b]
  exact ⟨y,fun n i => ok n (.inl i),fun n j => by simpa [F] using ok n (.inr j),
    fun n j => pos j n,deg⟩

omit [Fintype I] in
private theorem slide_equations {T : Matrix I l k} {u : ℕ → Fin k → ℝ}
    (h : Solves T u) (n : ℕ) (i : I ⊕ Fin l × Fin k) :
    lhs T i (slide l u n) + rhs T i (slide l u (n+1)) = 0 := by
  rcases i with i|⟨t,j⟩
  · exact (evaluate T u i n).trans (h n i)
  change slide l u n (index t.succ j) + -slide l u (n+1) (index t.castSucc j) = 0
  rw [slide_index,slide_index,Fin.val_castSucc,Fin.val_succ,
    show n+(t.val+1)=n+1+t.val by omega,add_neg_cancel]

omit [Fintype I] in
private theorem read_equations {T : Matrix I l k} {z : ℕ → State l k}
    (h : ∀ n i, lhs T i (z n) + rhs T i (z (n+1)) = 0) : Solves T (read z) := by
  have agree (n : ℕ) (t : Fin (l+1)) (j : Fin k) : z n (index t j) = read z (n+t.val) j := by
    induction t using Fin.induction generalizing n with
    | zero => rfl
    | succ t ih =>
      have step : z n (index t.succ j) = z (n+1) (index t.castSucc j) :=
        sub_eq_zero.mp (h n (.inr (t,j)))
      rw [step,ih,Fin.val_castSucc,Fin.val_succ,show n+1+t.val=n+(t.val+1) by omega]
  have eq : z = slide l (read z) := by
    funext n a
    obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective a
    change z n (index t j) = slide l (read z) n (index t j)
    rw [slide_index,agree]
  intro n i
  rw [← evaluate,← eq]
  exact h n (.inl i)

private theorem shifted_slow {u : ℕ → Fin k → ℝ} (hr : 0 < r)
    (block : ∀ j, Block r (fun n => u n j)) (l N : ℕ) :
    Slow (RingHom.id ℝ) (fun n => r⁻¹ ^ n • slide l u (n+N)) := by
  intro i R hR
  obtain ⟨⟨t,j⟩,rfl⟩ := finProdFinEquiv.surjective i
  have small := ((block j).image (_root_.Polynomial.X^(N+t.val))).minor hr
    (lt_mul_of_one_lt_right hr hR)
  intro ε he
  obtain ⟨M,hM⟩ := small ε he
  refine ⟨M,fun n hn => ?_⟩
  change |r⁻¹ ^ n * slide l u (n+N) (index t j)| ≤ _
  rw [slide_index,abs_mul,abs_of_pos (pow_pos (inv_pos.mpr hr) n),inv_pow,
    inv_mul_le_iff₀ (pow_pos hr n),monomial,pow_zero,mul_one]
  have bd := hM n hn
  rw [Shift.act_shift,monomial,pow_zero,mul_one,mul_pow,mul_left_comm,← add_assoc] at bd
  exact bd

/-- The degree reduction used at each retained leading rate. -/
theorem degree_at_rate {T : Matrix I l k} {u : ℕ → Fin k → ℝ}
    (hr : 0 < r) (sol : Solves T u) (block : ∀ j, Block r (fun n => u n j))
    (positive zero : Fin k → Prop)
    (margin : ∀ j, positive j → Margin r 0 (fun n => u n j))
    (silent : ∀ j, zero j → ∀ n, u n j = 0) :
    ∃ p : ℕ → Fin k → ℝ, Solves T (fun n => r^n • p n) ∧
      (∀ j, Degree ((l+1)*k) (fun n => p n j)) ∧
      (∀ j, positive j → ∀ n, 1 ≤ p n j) ∧ (∀ j, zero j → ∀ n, p n j = 0) := by
  classical
  let P := {j // positive j}
  let Z := {j // zero j}
  let G (j : P) := cell (0 : Fin (l+1)) j.val
  let H (j : Z) := cell (0 : Fin (l+1)) j.val
  have lower (j : P) : ∃ (c : ℝ) (N : ℕ), 0 < c ∧ ∀ n ≥ N, c*r^n ≤ u n j.val := by
    obtain ⟨c,hc,N,hN⟩ := margin _ j.property
    exact ⟨c,N,hc,fun n hn => by simpa only [monomial,pow_zero,mul_one] using hN n hn⟩
  choose c start pos lower using lower
  let N := ∑ j, start j
  let x (n : ℕ) := r⁻¹ ^ n • slide l u (n+N)
  have eq (n : ℕ) (i) : lhs T i (x n) + (r • rhs T i) (x (n+1)) = 0 := by
    simp only [x,LinearMap.smul_apply,map_smul,smul_eq_mul,pow_succ,← mul_assoc]
    rw [mul_assoc (r⁻¹ ^ n) r⁻¹ r,inv_mul_cancel₀ hr.ne',mul_one,← mul_add,
      show n+1+N=n+N+1 by omega,slide_equations sol,mul_zero]
  have coord (j : Fin k) (n : ℕ) :
      cell (0 : Fin (l+1)) j (x n) = r⁻¹ ^ n * u (n+N) j := by
    change r⁻¹ ^ n * slide l u (n+N) (index (0 : Fin (l+1)) j) = _
    rw [slide_index,Fin.val_zero,add_zero]
  have vanish (n : ℕ) (j : Z) : H j (x n) = 0 := by
    unfold H
    rw [coord,silent _ j.property,mul_zero]
  have big (j : P) : ∃ b : ℝ, 0 < b ∧ ∀ n, b ≤ G j (x n) := by
    refine ⟨_,mul_pos (pos j) (pow_pos hr N),fun n => ?_⟩
    have cut : start j ≤ N := single_le_sum (fun i _ => Nat.zero_le (start i)) (mem_univ j)
    unfold G
    rw [coord,inv_pow,le_inv_mul_iff₀ (pow_pos hr n),mul_left_comm,← pow_add]
    exact lower j (n+N) (by omega)
  obtain ⟨z,hz,hzero,hpos,degree⟩ := equations (lhs T) (fun i => r • rhs T i)
    G H x eq vanish big (shifted_slow hr block l N)
  have restore (n : ℕ) (i) :
      lhs T i (r^n • z n) + rhs T i (r^(n+1) • z (n+1)) = 0 := by
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,pow_succ,mul_assoc,← mul_add]
    have h : lhs T i (z n) + r * rhs T i (z (n+1)) = 0 := hz n i
    rw [h,mul_zero]
  exact ⟨read z,read_equations (z := fun n => r^n • z n) restore,
    fun j => degree (cell (0 : Fin (l+1)) j),
    fun j hj n => hpos n ⟨j,hj⟩,fun j hj n => hzero n ⟨j,hj⟩⟩

end
end SLC.RegularSigns.Windows
