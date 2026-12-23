import SLC.Paper.SmallRowsMatrix

/-! The coefficient estimates for the actual signed inequalities. -/

namespace RC3.SmallRows
open Axis

variable {V : Type} [DecidableEq V] (step : Table V) (P Q : V)

private theorem small_unit (a b : Col V) : 0 ≤ unit a b ∧ unit a b ≤ 1 := by
  unfold unit
  split <;> omega

private theorem small_guard (a b : Col V) : |guard a b| ≤ 3 := by
  have h (j : Col V) : |unit j b| ≤ 3 := by
    rw [abs_le]; have := small_unit j b; omega
  rcases a with e|a|j
  · exact h _
  · simp only [guard,data]
    split
    · exact h _
    · norm_num
  · exact h _

private theorem small_shear (a : Axis) (i : Col V) :
    0 ≤ rowShear a i ∧ rowShear a i ≤ 2 := by
  have h₀ := small_unit (.inr (.inl v0)) i
  have h₁ := small_unit (.inr (.inl v1)) i
  have h₂ := small_unit (.inr (.inl v2)) i
  cases a <;> simp only [rowShear,data,Pi.zero_apply,Pi.smul_apply,zsmul_eq_mul,
    Int.cast_id] <;> omega

private theorem small_mass (a : Axis) :
    0 ≤ (sumMass : Form V) (.inr (.inl a)) ∧ (sumMass : Form V) (.inr (.inl a)) ≤ 1 := by
  cases a <;> simp [sumMass,data,unit]

private theorem small_flow (s : Pick V → V) (v : V) (i : Col V) :
    |flow s v i| ≤ 3 := by
  cases i with
  | inr => norm_num [flow,select]
  | inl e =>
    simp only [flow,select]
    split <;> norm_num

omit [DecidableEq V] in
private theorem small_count (i : Col V) : |count i| ≤ 3 := by
  cases i <;> norm_num [count,select]

private theorem small_delta (h : ∀ p b, SmallDelta (step p b).2) (a : Axis) (i : Col V) :
    |(data a + rowShear a + label step a : Form V) i| ≤ 3 := by
  rcases i with e|z
  · have g : rowShear a (Sum.inl e : Col V) = 0 := by
      cases a <;> simp [rowShear,data,unit]
    have k := small_offset (h e.1 e.2) a
    simp only [Small] at k
    simp [g,data,unit,label,select,abs_le]
    omega
  · have u := small_unit (.inr (.inl a)) (.inr z : Col V)
    have v := small_shear a (.inr z : Col V)
    rw [abs_le]
    simp only [Pi.add_apply,label,select,data]
    omega

private theorem mass_sel (e : Pick V) : sumMass (.inl e) = 0 := by simp [sumMass,data,unit]

private theorem mass_cash (b : Bool) :
    (sumMass : Form V) (.inr (.inr b)) = 0 := by simp [sumMass,data,unit]

private theorem small_debit (b : Bool) (i : Col V) :
    |((3 : ℤ) • sumMass - money b - (3 : ℤ) • unit (.inl (mark P Q b,false)) : Form V) i| ≤ 3 := by
  rw [abs_le]
  rcases i with e|a|c
  · simp [mass_sel,money,unit]
    split <;> omega
  · have := small_mass (V := V) a
    simp [money,unit]
    omega
  · simp [mass_cash,money,unit]
    split <;> omega

private theorem small_credit (b : Bool) (i : Col V) :
    |((3 : ℤ) • sumMass + money b : Form V) i| ≤ 3 := by
  rw [abs_le]
  rcases i with e|a|c
  · simp [mass_sel,money,unit]
  · have := small_mass (V := V) a
    simp [money,unit]
    omega
  · simp [mass_cash,money,unit]
    split <;> omega

theorem left_le (h : ∀ p b, SmallDelta (step p b).2) (j : Equation V) (i : Col V) :
    |left step P Q j i| ≤ 3 := by
  rcases j with (_|_)|v|a|b
  · exact small_count _
  · norm_num [left]
  · exact small_flow _ _ _
  · rw [left,Pi.neg_apply,abs_neg]
    exact small_delta step h a i
  · exact small_debit P Q b i

theorem right_le (j : Equation V) (i : Col V) : |right j i| ≤ 3 := by
  rcases j with (_|_)|v|a|b
  · norm_num [right]
  · exact small_count _
  · rw [right,Pi.neg_apply,abs_neg]
    exact small_flow _ _ _
  · have := small_unit (.inr (.inl a)) i
    rw [right,data,abs_le]
    omega
  · exact small_credit b i

theorem A_le (h : ∀ p b, SmallDelta (step p b).2) (j : Index V) (i : Col V) :
    |A step P Q j i| ≤ 3 := by
  rcases j with ⟨_|_,c⟩|⟨b,j⟩
  · exact small_guard _ _
  · norm_num [A]
  · cases b <;> simpa [A,sign] using left_le step P Q h j i

theorem B_le (j : Index V) (i : Col V) : |B j i| ≤ 3 := by
  rcases j with ⟨_|_,c⟩|⟨b,j⟩
  · norm_num [B]
  · exact small_guard _ _
  · cases b <;> simpa [B,sign] using right_le j i

omit [DecidableEq V] in
theorem rhs_le (j : Index V) : |rhs j| ≤ 1 := by
  rcases j with c|⟨b,t⟩
  · norm_num [rhs]
  · rcases t with e|v|a|q <;> cases b <;> norm_num [rhs,constant]

end RC3.SmallRows

