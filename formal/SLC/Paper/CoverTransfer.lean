import SLC.Paper.ChainComplete
import SLC.Paper.Transfer
import SLC.Paper.SignsCover

/-!
# Theorem 19 with mixed coefficient fields

The covering functions can have real coefficients even when only the
rational edges are covered. A finite family of closed tests extends to
the real polyhedron. Applying the chain obstruction there and Farkas over
ℚ produces one rational tuple, valid on the edges of both domains.
-/

namespace SLC.Transfer
open Finset Chain
variable {n k : ℕ} {I : Type}

/-- Real affine functions, tested only on the rational points of R. -/
def CoversRat (R : (Fin n → ℚ) → (Fin n → ℚ) → Prop) (k : ℕ)
    (a : ℕ → (Fin n → ℝ) →ₗ[ℝ] ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ x z, R x z → ∃ i < k, 0 ≤ a i (up x) + b i ∧ 1 ≤ a i (up x) - a i (up z)

private def basis (j : Fin n) (l : Fin n) : ℝ := if j = l then 1 else 0

private theorem as_row (g : (Fin n → ℝ) →ₗ[ℝ] ℝ) (x : Fin n → ℝ) :
    ∑ j, g (basis j) * x j = g x := by
  have h : ∑ j, x j • basis j = x := by
    funext k
    simp [sum_apply,basis,mul_ite]
  conv => rhs; rw [← h,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,mul_comm]

private noncomputable def side (g : (Fin n → ℝ) →ₗ[ℝ] ℝ) (l : Bool) :
    Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun j => g (basis j)) (fun j => if l then -g (basis j) else 0)

private noncomputable def threshold (v : ℝ) (l : Bool) : ℝ := if l then 1 else -v

private theorem two_tests (g : (Fin n → ℝ) →ₗ[ℝ] ℝ) (v : ℝ) (y : Fin n ⊕ Fin n → ℝ) :
    (∀ l, threshold v l ≤ ∑ j, side g l j * y j) ↔
      0 ≤ g (fun j => y (.inl j)) + v ∧
        1 ≤ g (fun j => y (.inl j)) - g (fun j => y (.inr j)) := by
  have f := as_row g (fun j => y (.inl j))
  have h := as_row g (fun j => y (.inr j))
  simp only [Bool.forall_bool,threshold,side,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    Bool.false_eq_true,if_false,if_true,neg_mul,zero_mul,sum_neg_distrib,
    sum_const_zero,add_zero,f,h,sub_eq_add_neg]
  exact and_congr (by constructor <;> intro a <;> linarith only [a]) Iff.rfl

variable [Fintype I] (A B : I → Fin n → ℚ) (c : I → ℚ)
  {a : ℕ → (Fin n → ℝ) →ₗ[ℝ] ℝ} {b : ℕ → ℝ}

theorem cover_real (h : CoversRat (Edge (ratRows A) (ratRows B) c) k a b) :
    OneStep (Edge (realRows A) (realRows B) (realRhs c)) k a b := by
  intro x z edge
  let M : I → Fin n ⊕ Fin n → ℚ := fun i => Sum.elim (A i) (B i)
  let U (i : Fin k) := side (a i.val)
  let V (i : Fin k) := threshold (b i.val)
  let y := Sum.elim x z
  have cov : ∀ w : Fin n ⊕ Fin n → ℚ, (∀ i, c i ≤ ∑ j, M i j * w j) →
      ∃ i, ∀ l, V i l ≤ ∑ j, U i l j * (w j : ℝ) := by
    intro w hw
    obtain ⟨i,hi,ok⟩ := h (fun j => w (.inl j)) (fun j => w (.inr j)) (by
      intro r
      simpa only [M,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,ratRows,row_apply] using hw r)
    exact ⟨⟨i,hi⟩,(two_tests (a i) (b i) (fun j => (w j : ℝ))).mpr ok⟩
  have hx : ∀ i, (c i : ℝ) ≤ ∑ j, (M i j : ℝ) * y j := by
    intro i
    simpa only [M,y,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,realRows,realRhs,
      row_apply,up] using edge i
  obtain ⟨i,hi⟩ := SLC.Paper.dense_cover M c U V cov y hx
  exact ⟨i.val,i.isLt,(two_tests (a i.val) (b i.val) y).mp hi⟩

/-- The same depth and the same rational coefficients work over both fields.
The input assumption quantifies only over rational edges. -/
theorem theorem19_mixed (h : CoversRat (Edge (ratRows A) (ratRows B) c) k a b) :
    ∃ (f : ℕ → Fin n → ℚ) (g : ℕ → ℚ),
      Rank (Edge (ratRows A) (ratRows B) c) (3^k) (ratRows f) g ∧
      Rank (Edge (realRows A) (realRows B) (realRhs c)) (3^k) (realRows f) (realRhs g) := by
  have no := (cover_real A B c h).no_chain
  obtain ⟨u,cert⟩ := (Dual.no_chain_iff _ _ _ (3^k)).mp (fun s => no (chain_up A B c s))
  exact rational_witness A B c (Nat.pow_pos (by decide)) cert

theorem theorem19_real (h : OneStep (Edge (realRows A) (realRows B) (realRhs c)) k a b) :
    ∃ (f : ℕ → Fin n → ℚ) (g : ℕ → ℚ),
      Rank (Edge (realRows A) (realRows B) (realRhs c)) (3^k) (realRows f) (realRhs g) := by
  have rational : CoversRat (Edge (ratRows A) (ratRows B) c) k a b :=
    fun _ _ e => h _ _ (edge_up A B c e)
  obtain ⟨f,g,_,r⟩ := theorem19_mixed A B c rational
  exact ⟨f,g,r⟩

end SLC.Transfer
