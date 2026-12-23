import SLC.Paper.AffineThresholdLevel
import SLC.Paper.MarkovTestClear

/-!
# Small feasible initial points over the rationals

Add the rows t ± xⱼ ≥ 0 to the transposed guard system. The level
estimate gives an explicit common bound for t and hence every xⱼ.
-/

namespace SLC.AffineThreshold.Level
open Finset Markov
noncomputable section

variable {n R : ℕ} {I : Type} [Fintype I] (v : I → Fin (n+1) → ℚ)

abbrev Rows (I : Type) (n : ℕ) := I ⊕ (Fin n × Bool)

def lhs : Rows I n → Fin n → ℚ
  | .inl i => fun j => v i j.castSucc
  | .inr (j,false) => Pi.single j 1
  | .inr (j,true) => Pi.single j (-1)

def flag : Rows I n → ℚ
  | .inl _ => 0
  | .inr _ => 1

def rhs : Rows I n → ℚ
  | .inl i => -(v i (Fin.last n))
  | .inr _ => 0

omit [Fintype I] in
theorem test (x : Fin n → ℚ) (t : ℚ) :
    (∀ i, rhs v i - flag i * t ≤ Chain.row (lhs v i) x) ↔
    (∀ i, 0 ≤ v i ⬝ᵥ aug x) ∧ ∀ j, |x j| ≤ t := by
  have orig (i : I) :
      rhs v (.inl i) - flag (n := n) (.inl i) * t ≤ Chain.row (lhs v (.inl i)) x ↔
        0 ≤ v i ⬝ᵥ aug x := by
    rw [aug_dot]
    simp only [rhs,flag,zero_mul,sub_zero,lhs,Chain.row_apply,dotProduct]
    exact neg_le_iff_add_nonneg
  have lo (j : Fin n) :
      rhs v (.inr (j,false)) - flag (I := I) (.inr (j,false)) * t ≤
      Chain.row (lhs v (.inr (j,false))) x ↔ -t ≤ x j := by
    simp [rhs,flag,lhs,Chain.row_apply,Pi.single_apply,ite_mul]
  have hi (j : Fin n) :
      rhs v (.inr (j,true)) - flag (I := I) (.inr (j,true)) * t ≤
      Chain.row (lhs v (.inr (j,true))) x ↔ x j ≤ t := by
    simp [rhs,flag,lhs,Chain.row_apply,Pi.single_apply,ite_mul]
  constructor
  · intro g
    exact ⟨fun i => (orig i).mp (g _),
      fun j => abs_le.mpr ⟨(lo j).mp (g _),(hi j).mp (g _)⟩⟩
  · rintro ⟨g,b⟩ (i|⟨j,_|_⟩)
    · exact (orig i).mpr (g i)
    · exact (lo j).mpr (abs_le.mp (b j)).1
    · exact (hi j).mpr (abs_le.mp (b j)).2

theorem box {u : ℚ} (hR : 1 ≤ R)
    (integral : ∀ i j, ∃ a : ℤ, (a : ℚ) = v i j)
    (small : ∀ i j, |v i j| ≤ R)
    (large : (limit (Fintype.card (Rows I n)) (n+1) R : ℚ) * R ≤ u)
    (feasible : ∃ x, ∀ i, 0 ≤ v i ⬝ᵥ aug x) :
    ∃ x, (∀ i, 0 ≤ v i ⬝ᵥ aug x) ∧ ∀ j, |x j| ≤ u := by
  obtain ⟨y,hy⟩ := feasible
  have hr : (1 : ℚ) ≤ R := by exact_mod_cast hR
  have hf : Can (lhs v) flag (rhs v) (∑ j, |y j|) :=
    ⟨y,(test v _ _).mpr ⟨hy,fun j =>
      single_le_sum (f := fun i => |y i|) (fun _ _ => abs_nonneg _) (mem_univ j)⟩⟩
  have hi (i j) : ∃ a : ℤ, (a : ℚ) = vec (lhs v) flag i j := by
    cases j using Fin.lastCases with
    | last =>
      rcases i with i|i
      · exact ⟨0,by simp [vec,flag]⟩
      · exact ⟨1,by simp [vec,flag]⟩
    | cast j =>
      rw [vec,Fin.snoc_castSucc]
      rcases i with i|⟨l,_|_⟩
      · exact integral _ _
      · exact ⟨if j = l then 1 else 0,by simp [lhs,Pi.single_apply]⟩
      · exact ⟨if j = l then -1 else 0,by simp [lhs,Pi.single_apply]⟩
  have hs (i j) : |vec (lhs v) flag i j| ≤ R := by
    cases j using Fin.lastCases with
    | last =>
      rcases i with i|i <;> simp [vec,flag,hr]
    | cast j =>
      rw [vec,Fin.snoc_castSucc]
      rcases i with i|⟨l,_|_⟩
      · exact small _ _
      all_goals
        simp only [lhs,Pi.single_apply]
        split <;> simp [hr]
  have hc (i) : rhs v i ≤ R := by
    rcases i with i|i
    · exact (neg_le_abs _).trans (small i _)
    · exact Nat.cast_nonneg _
  obtain ⟨x,hx⟩ := bound (lhs v) flag (rhs v) hf
    (by rintro (i|i) <;> simp [flag]) hi hs hc large
  exact ⟨x,(test v _ _).mp hx⟩

def sizeBase (m n B : ℕ) : ℕ :=
  Markov.base (m+n*2) (n+1) B * ((n+1)*B+1)^2

theorem sizeBase_pos (m n B : ℕ) : 1 ≤ sizeBase m n B :=
  Nat.one_le_of_lt (Nat.mul_pos (Markov.base_pos _ _ _) (by positivity))

variable {k m : ℕ}

theorem sizeBase_bound (B : ℕ) (hk : 1 ≤ k) :
    let D := Fintype.card (Rows (GuardIndex k m) n)
    let R := ((n+1)*B+1)^(k+1)
    limit D (n+1) R * R ≤ sizeBase m n B ^ k := by
  intro D R
  have le : D ≤ (k+1)*(m+n*2) := by
    simp only [D,GuardIndex,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,
      Fintype.card_bool]
    rw [Nat.mul_add]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)) _
  rw [sizeBase,mul_pow,← pow_mul]
  refine Nat.mul_le_mul (le_trans ?_ (Markov.size B (m+n*2) (n+1) hk))
    (pow_le_pow_right₀ (Nat.succ_pos _) (by omega))
  exact Nat.mul_le_mul le (Nat.pow_le_pow_left
    (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.mul_le_mul_right R le) _)) _) _)

theorem small_point (P : Loop ℚ (Fin n → ℚ) (Fin m)) (hk : 1 ≤ k) (h : P.Path (k+1)) :
    ∃ x : Fin n → ℚ,
      (∀ i : GuardIndex k m, 0 ≤ trows P (factorM P) (factorW P) i.1.val i.2 ⬝ᵥ aug x) ∧
      ∀ j, |x j| ≤ (sizeBase m n (Markov.height P) : ℚ)^k := by
  let R := ((n+1)*Markov.height P+1)^(k+1)
  have good := cleared P
  have small (i : GuardIndex k m) l :
      |trows P (factorM P) (factorW P) i.1.val i.2 l| ≤ (R : ℚ) :=
    (trows_bound P _ _ _ good i.1.val i.2 l).trans (Nat.cast_le.mpr
      (pow_le_pow_right₀ (Nat.succ_pos _) (Nat.succ_le_succ (Nat.le_of_lt_succ i.1.isLt))))
  refine box _ (show 1 ≤ R by unfold R; exact Nat.one_le_of_lt (by positivity))
    (fun i => trows_integer P _ _ _ good i.1.val i.2) small ?_
    ((trows_path P _ _ good.ha good.hd).mp h)
  rw [← Nat.cast_mul,← Nat.cast_pow]
  exact Nat.cast_le.mpr (sizeBase_bound _ hk)

end
end SLC.AffineThreshold.Level
