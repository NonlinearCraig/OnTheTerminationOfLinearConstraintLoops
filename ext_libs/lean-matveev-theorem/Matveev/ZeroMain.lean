module

public import Matveev.ZeroFunc
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The obstruction subgroup and its degrees

`docs/blueprint/zero-estimate.md`, inequality (2) at the end of Step 6. Suppose that `P ≠ 0` in `box L` and its derivatives of order `≤ Σ M_i`
along `dirs b` vanish at `γ^x`, `x ≤ Σ X_i`. Then there are a basis `l` of a saturated lattice of rank `ν`, a proposition `e` (is `Y₀` zero
on the subgroup?), and `1 ≤ r ≤ r' = codim ν e`, such that

`|E| · binom(M_{r−1} + σ, σ) · |det (l_{i, J k})| ≤ r'! · (L₀ if e) · ∏_k L_{J k}`

for all choices `J` of `ν` coordinates, for `E ⊆ {0, …, X_{r−1}}` with distinct cosets and for `σ` transversal directions (`main`).
-/

@[expose] public section

open MvPolynomial Finset Module
open scoped Pointwise

namespace Matveev.Zero

section Limits

open Filter Topology

lemma limit_one {α : Type*} [Fintype α] (a b : ℕ) (e : α → ℕ)
    (h : ∀ Q : ℕ, a * (Q + 1) ^ Fintype.card α ≤ b * ∏ i, (Q + 1 + e i)) : a ≤ b := by
  have h1 : ∀ Q : ℕ, (a : ℝ) ≤ b * ∏ i, (1 + (e i : ℝ) / (Q + 1)) := by
    intro Q
    have h2 : (a : ℝ) * ((Q : ℝ) + 1) ^ Fintype.card α ≤ b * ∏ i, ((Q : ℝ) + 1 + e i) := by
      exact_mod_cast h Q
    have hQ : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
    have h3 : ∏ i, ((Q : ℝ) + 1 + e i) = ((Q : ℝ) + 1) ^ Fintype.card α * ∏ i, (1 + (e i : ℝ) / (Q + 1)) := by
      rw [← card_univ, ← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ ↦ by field_simp
    rw [h3] at h2
    have h4 : (0 : ℝ) < ((Q : ℝ) + 1) ^ Fintype.card α := by positivity
    nlinarith
  have hlim : Tendsto (fun Q : ℕ ↦ (b : ℝ) * ∏ i, (1 + (e i : ℝ) / (Q + 1))) atTop (𝓝 (b * ∏ _i : α, (1 + 0))) := by
    refine Tendsto.const_mul _ (tendsto_finsetProd _ fun i _ ↦ tendsto_const_nhds.add ?_)
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (e i : ℝ)
    rw [mul_zero] at this
    refine this.congr fun Q ↦ ?_
    rw [mul_one_div]
  have h5 := ge_of_tendsto' hlim h1
  simp only [add_zero, prod_const_one, mul_one] at h5
  exact_mod_cast h5

lemma limit_two {α : Type*} [Fintype α] (a : ℕ) (K L : α → ℕ)
    (h : ∀ τ : ℕ, a * (τ + Fintype.card α).choose (Fintype.card α) ≤ ∏ i, (K i + τ * L i)) :
    a ≤ (Fintype.card α).factorial * ∏ i, L i := by
  set s := Fintype.card α with hs
  have h1 : ∀ τ : ℕ, (a : ℝ) ≤ s.factorial * ∏ i, ((K i : ℝ) / (τ + 1) + L i) := by
    intro τ
    have h2 := h (τ + 1)
    have h3 : (τ + 1) ^ s ≤ s.factorial * (τ + 1 + s).choose s := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      have h4 := Nat.pow_sub_le_descFactorial (τ + 1 + s) s
      refine le_trans ?_ h4
      exact Nat.pow_le_pow_left (by omega) s
    have h4 : a * (τ + 1) ^ s ≤ s.factorial * ∏ i, (K i + (τ + 1) * L i) := by
      calc a * (τ + 1) ^ s ≤ a * (s.factorial * (τ + 1 + s).choose s) := Nat.mul_le_mul_left _ h3
        _ = s.factorial * (a * (τ + 1 + s).choose s) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ h2
    have h5 : (a : ℝ) * ((τ : ℝ) + 1) ^ s ≤ s.factorial * ∏ i, ((K i : ℝ) + ((τ : ℝ) + 1) * L i) := by
      exact_mod_cast h4
    have hτ : (0 : ℝ) < (τ : ℝ) + 1 := by positivity
    have h6 : ∏ i, ((K i : ℝ) + ((τ : ℝ) + 1) * L i) = ((τ : ℝ) + 1) ^ s * ∏ i, ((K i : ℝ) / (τ + 1) + L i) := by
      rw [hs, ← card_univ, ← prod_const, ← prod_mul_distrib]
      exact prod_congr rfl fun i _ ↦ by field_simp
    rw [h6] at h5
    have h7 : (0 : ℝ) < ((τ : ℝ) + 1) ^ s := by positivity
    nlinarith
  have hlim : Tendsto (fun τ : ℕ ↦ (s.factorial : ℝ) * ∏ i, ((K i : ℝ) / (τ + 1) + L i)) atTop
      (𝓝 (s.factorial * ∏ i, (0 + (L i : ℝ)))) := by
    refine Tendsto.const_mul _ (tendsto_finsetProd _ fun i _ ↦ Tendsto.add ?_ tendsto_const_nhds)
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K i : ℝ)
    rw [mul_zero] at this
    refine this.congr fun Q ↦ ?_
    rw [mul_one_div]
  have h5 := ge_of_tendsto' hlim h1
  simp only [zero_add] at h5
  exact_mod_cast h5

end Limits

variable {ι : Type*} [Fintype ι]

section TowerOf

/-- The translates of `U`. -/
noncomputable def trs (γ : G ι) (X : ℕ) (U : Submodule ℂ (R ι)) : Submodule ℂ (R ι) :=
  ⨆ x ∈ range (X + 1), U.map (tr (γ ^ x)).toLinearMap

omit [Fintype ι] in
lemma tr_mem_trs {γ : G ι} {X x : ℕ} (hx : x ≤ X) {U : Submodule ℂ (R ι)} {f : R ι} (hf : f ∈ U) :
    tr (γ ^ x) f ∈ trs γ X U :=
  Submodule.mem_iSup_of_mem x (Submodule.mem_iSup_of_mem (mem_range.mpr (by omega)) ⟨f, hf, rfl⟩)

omit [Fintype ι] in
lemma trs_le {γ : G ι} {X : ℕ} {U V : Submodule ℂ (R ι)}
    (h : ∀ x ≤ X, ∀ f ∈ U, tr (γ ^ x) f ∈ V) : trs γ X U ≤ V := by
  refine iSup₂_le fun x hx ↦ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact h x (by rw [mem_range] at hx; omega) f hf

lemma op_mono {b : ι → ℤ} {U V : Submodule ℂ (R ι)} (h : U ≤ V) : op b U ≤ op b V :=
  op_le (h.trans (le_op b V)) fun _ hw _ hf ↦ der_mem_op hw (h hf)

lemma op_iter_mono {b : ι → ℤ} (M : ℕ) : ∀ {U V : Submodule ℂ (R ι)}, U ≤ V → (op b)^[M] U ≤ (op b)^[M] V := by
  induction M with
  | zero => exact fun h ↦ h
  | succ M ih => exact fun h ↦ ih (op_mono h)

lemma le_op_iter (b : ι → ℤ) (M : ℕ) (U : Submodule ℂ (R ι)) : U ≤ (op b)^[M] U := by
  induction M generalizing U with
  | zero => exact le_rfl
  | succ M ih => exact (le_op b U).trans (ih (op b U))

lemma op_trs (b : ι → ℤ) (γ : G ι) (X : ℕ) (U : Submodule ℂ (R ι)) : op b (trs γ X U) ≤ trs γ X (op b U) := by
  refine op_le (trs_le fun x hx f hf ↦ tr_mem_trs hx (le_op b U hf)) fun w hw f hf ↦ ?_
  have h : trs γ X U ≤ (trs γ X (op b U)).comap (der w).toLinearMap := by
    refine trs_le fun x hx f hf ↦ ?_
    show der w (tr (γ ^ x) f) ∈ trs γ X (op b U)
    rw [der_tr]
    exact tr_mem_trs hx (der_mem_op hw hf)
  exact h hf

lemma op_iter_trs (b : ι → ℤ) (γ : G ι) (X M : ℕ) (U : Submodule ℂ (R ι)) :
    (op b)^[M] (trs γ X U) ≤ trs γ X ((op b)^[M] U) := by
  induction M generalizing U with
  | zero => exact le_rfl
  | succ M ih => exact (op_iter_mono M (op_trs b γ X U)).trans (ih (op b U))

omit [Fintype ι] in
lemma trs_trs (γ : G ι) (X X' : ℕ) (U : Submodule ℂ (R ι)) : trs γ X (trs γ X' U) ≤ trs γ (X' + X) U := by
  refine trs_le fun x hx f hf ↦ ?_
  have h : trs γ X' U ≤ (trs γ (X' + X) U).comap (tr (γ ^ x)).toLinearMap := by
    refine trs_le fun x' hx' f hf ↦ ?_
    show tr (γ ^ x) (tr (γ ^ x') f) ∈ trs γ (X' + X) U
    rw [tr_tr, ← pow_add]
    exact tr_mem_trs (by omega) hf
  exact h hf

/-- The spaces `T_j`. -/
noncomputable def towerT (γ : G ι) (X M : ℕ → ℕ) (b : ι → ℤ) (P : R ι) : ℕ → Submodule ℂ (R ι)
  | 0 => Submodule.span ℂ {P}
  | j + 1 => trs γ (X j) ((op b)^[M j] (towerT γ X M b P j))

lemma towerT_le (γ : G ι) (X M : ℕ → ℕ) (b : ι → ℤ) (P : R ι) (j : ℕ) :
    towerT γ X M b P j ≤ trs γ (∑ i ∈ range j, X i) ((op b)^[∑ i ∈ range j, M i] (Submodule.span ℂ {P})) := by
  induction j with
  | zero =>
    intro f hf
    have := tr_mem_trs (γ := γ) (X := 0) le_rfl hf
    rw [pow_zero, tr_one] at this
    exact this
  | succ j ih =>
    rw [sum_range_succ, sum_range_succ]
    refine le_trans (trs_le fun x hx f hf ↦ ?_) (trs_trs γ (X j) (∑ i ∈ range j, X i) _)
    refine tr_mem_trs hx ?_
    have h1 := op_iter_mono (b := b) (M j) ih hf
    have h2 := op_iter_trs b γ _ (M j) _ h1
    rw [← Function.iterate_add_apply, add_comm (M j)] at h2
    exact h2

lemma towerT_box (γ : G ι) (X M : ℕ → ℕ) (b : ι → ℤ) {P : R ι} {L : Option ι → ℕ} (hP : P ∈ box L) (j : ℕ) :
    towerT γ X M b P j ≤ box L := by
  have hop : ∀ (N : ℕ) (U : Submodule ℂ (R ι)), U ≤ box L → (op b)^[N] U ≤ box L := by
    intro N
    induction N with
    | zero => exact fun U h ↦ h
    | succ N ih => exact fun U h ↦ ih _ (op_le h fun w _ f hf ↦ der_mem_box w (h hf))
  induction j with
  | zero =>
    show Submodule.span ℂ {P} ≤ box L
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hP
  | succ j ih => exact trs_le fun x _ f hf ↦ tr_mem_box _ (hop _ _ ih hf)

/-- The tower of a polynomial. -/
noncomputable def towerOf (γ : G ι) (X M : ℕ → ℕ) (b : ι → ℤ) (P : R ι) (hP : P ≠ 0)
    (hvan : ∀ x ≤ ∑ i ∈ range (Fintype.card ι + 1), X i,
      ∀ f ∈ (op b)^[∑ i ∈ range (Fintype.card ι + 1), M i] (Submodule.span ℂ {P}), ev (γ ^ x) f = 0) : Tower ι where
  γ := γ
  X := X
  T := towerT γ X M b P
  tr_mem j x hx f hf := tr_mem_trs hx (le_op_iter b (M j) _ hf)
  vanish f hf := by
    have h : trs γ (∑ i ∈ range (Fintype.card ι + 1), X i)
        ((op b)^[∑ i ∈ range (Fintype.card ι + 1), M i] (Submodule.span ℂ {P})) ≤
        (I {(1 : G ι)}).restrictScalars ℂ := by
      refine trs_le fun x hx f hf ↦ ?_
      show tr (γ ^ x) f ∈ I {(1 : G ι)}
      rw [mem_I_singleton, ev_tr, mul_one]
      exact hvan x hx f hf
    exact mem_I_singleton.mp (h (towerT_le γ X M b P _ hf))
  ne_bot := ⟨P, Submodule.subset_span rfl, hP⟩

end TowerOf

section Trans

/-- The derivative of a monomial without `Y₀`. -/
lemma der_prod (w : ℂ × (ι → ℂ)) (k : ι → ℕ) : der w (∏ j, X (some j) ^ k j) =
    C (dot (fun j ↦ (k j : ℤ)) w.2) * ∏ j, X (some j) ^ k j := by
  classical
  have h : ∀ s : Finset ι, der w (∏ j ∈ s, X (some j) ^ k j) =
      C (∑ j ∈ s, (k j : ℂ) * w.2 j) * ∏ j ∈ s, X (some j) ^ k j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      have hpow : der w (X (some j) ^ k j) = C ((k j : ℂ) * w.2 j) * X (some j) ^ k j := by
        rw [Derivation.leibniz_pow, der_X_some, smul_eq_mul, nsmul_eq_mul]
        rcases Nat.eq_zero_or_pos (k j) with h0 | h0
        · rw [h0]; simp
        · have e : X (some j) ^ k j = X (some j) ^ (k j - 1) * (X (some j) : R ι) := by
            rw [← pow_succ, Nat.sub_add_cancel h0]
          conv_rhs => rw [e]
          rw [map_mul, map_natCast]
          ring
      rw [prod_insert hj, sum_insert hj, Derivation.leibniz, ih, hpow, smul_eq_mul, smul_eq_mul, map_add]
      ring
  rw [h univ]
  congr 2

/-- The derivative of a binomial, at points where its character is trivial. -/
lemma ev_der_binom (w : ℂ × (ι → ℂ)) {l : ι → ℤ} {g : G ι} (hg : chi' l g = 1) :
    ev g (der w (binom l)) = dot l w.2 * (chi' (fun j ↦ ((-l j).toNat : ℤ)) g : ℂ) := by
  have h : (fun j ↦ ((l j).toNat : ℤ)) = (fun j ↦ ((-l j).toNat : ℤ)) + l := by
    funext j
    simp only [Pi.add_apply]
    omega
  rw [binom, map_sub, der_prod, der_prod, map_sub, map_mul, map_mul, ev_C, ev_C, ev_prod, ev_prod, h, add_dot,
    chi'_add, hg, mul_one]
  ring

end Trans

open Classical in
/-- **Inequality (2).** -/
theorem main (γ : G ι) (P : R ι) (hP : P ≠ 0) (L : Option ι → ℕ) (hPL : P ∈ box L) (b : ι → ℤ) (Xs Ms : ℕ → ℕ)
    (hvan : ∀ x ≤ ∑ i ∈ range (Fintype.card ι + 1), Xs i,
      ∀ f ∈ (op b)^[∑ i ∈ range (Fintype.card ι + 1), Ms i] (Submodule.span ℂ {P}), ev (γ ^ x) f = 0) :
    ∃ (r ν : ℕ) (l : Fin ν → ι → ℤ) (e : Prop), 1 ≤ r ∧ r ≤ codim ν e ∧ LinearIndependent ℤ l ∧
      (∀ x : ι → ℤ, (∀ w ∈ perp (Set.range l), dot x w = 0) → x ∈ Submodule.span ℤ (Set.range l)) ∧
      ∀ (E : Finset ℕ), (∀ x ∈ E, x ≤ Xs (r - 1)) →
        (∀ x ∈ E, ∀ x' ∈ E, x ≠ x' → ¬ I (γ ^ x' • (sub (Set.range l) e : Set (G ι))) ≤
          I (γ ^ x • (sub (Set.range l) e : Set (G ι)))) →
        ∀ (s : ℕ) (m : Fin s → ι → ℤ), (∀ i, m i ∈ Submodule.span ℤ (Set.range l)) →
        ∀ (v : Fin s → ι → ℂ), (∀ k, dot b (v k) = 0) → (∀ i k, dot (m i) (v k) = if i = k then 1 else 0) →
        ∀ J : Fin ν ↪ ι, E.card * (Ms (r - 1) + codim s e).choose (codim s e) *
            (Matrix.det (Matrix.of fun i k ↦ l i (J k))).natAbs ≤
          (codim ν e).factorial * ((if e then L none else 1) * ∏ k, L (some (J k))) := by
  set t := towerOf γ Xs Ms b P hP hvan with ht
  obtain ⟨r, C, hS⟩ := t.exists_stall
  obtain ⟨ν, l, hl, hprim, hconn, hr, fs, hlen, hfs, hreg⟩ := hS.exists_regular
  set e := AddZero (stab C) with he
  refine ⟨r, ν, l, e, hS.one_le, hr, hl, hprim, ?_⟩
  intro E hE hEinc s m hm v hbv hmv J
  by_cases hdet : Matrix.det (Matrix.of fun i k ↦ l i (J k)) = 0
  · rw [hdet, Int.natAbs_zero, mul_zero]
    exact Nat.zero_le _
  rcases E.eq_empty_or_nonempty with hEe | hEne
  · rw [hEe, card_empty, zero_mul, zero_mul]
    exact Nat.zero_le _
  set H := sub (Set.range l) e with hH
  set M := Ms (r - 1) with hM
  -- the primes
  set pE : E → Ideal (R ι) := fun x ↦ I (γ ^ (x : ℕ) • (H : Set (G ι))) with hpE
  have hpp : ∀ x, (pE x).IsPrime := fun x ↦ isPrime_I_smul _ (isPrime_I_sub _ _)
  have hcoset : ∀ x, t.coset (stab C) x = I (γ ^ x • (H : Set (G ι))) := fun x ↦ by
    rw [Tower.coset, hconn]
    rfl
  set Pset : Set (Ideal (R ι)) := Set.range pE with hPset
  have hPp : ∀ p ∈ Pset, p.IsPrime := by
    rintro _ ⟨x, rfl⟩
    exact hpp x
  set Jd := locIdeal Pset hPp fs with hJd
  have hfsL : ∀ f ∈ fs, f ∈ box L := by
    intro f hf
    have h1 : t.space r C ≤ box L := by
      rw [Tower.space, Submodule.span_le]
      rintro _ ⟨f, hf, c, -, rfl⟩
      exact tr_mem_box _ (towerT_box γ Xs Ms b hPL _ hf)
    exact h1 (hfs f hf)
  have hregP : ∀ p ∈ Pset, ∀ (i : ℕ) (hi : i < fs.length) (g : R ι),
      (∃ s ∉ p, s * (fs[i] * g) ∈ Ideal.ofList (fs.take i)) → ∃ s ∉ p, s * g ∈ Ideal.ofList (fs.take i) := by
    rintro _ ⟨x, rfl⟩ i hi g hg
    have h1 := hreg x (hE x x.2) i hi g
    rw [hcoset] at h1
    exact h1 hg
  -- the `f_i` vanish to order `M`
  have hsymF : ∀ x : E, ∀ f ∈ t.space r C, f ∈ sym b (pE x) M := by
    intro x
    refine le_sym M _ ?_
    have h1 : t.space r C ≤ ⨆ c ∈ C, (t.T (r - 1)).map (tr c).toLinearMap := by
      rw [Tower.space, Submodule.span_le]
      rintro _ ⟨f, hf, c, hc, rfl⟩
      exact Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc ⟨f, hf, rfl⟩)
    -- derivatives and the translations by `c`
    have h2 : ∀ (N : ℕ) (U : Submodule ℂ (R ι)),
        (op b)^[N] (⨆ c ∈ C, U.map (tr c).toLinearMap) ≤ ⨆ c ∈ C, ((op b)^[N] U).map (tr c).toLinearMap := by
      intro N
      induction N with
      | zero => exact fun U ↦ le_rfl
      | succ N ih =>
        intro U
        refine le_trans (op_iter_mono N ?_) (ih (op b U))
        refine op_le (iSup₂_mono fun c _ ↦ Submodule.map_mono (le_op b U)) fun w hw f hf ↦ ?_
        have h3 : (⨆ c ∈ C, U.map (tr c).toLinearMap) ≤
            (⨆ c ∈ C, (op b U).map (tr c).toLinearMap).comap (der w).toLinearMap := by
          refine iSup₂_le fun c hc ↦ ?_
          rintro _ ⟨f, hf, rfl⟩
          refine Submodule.mem_iSup_of_mem c (Submodule.mem_iSup_of_mem hc ⟨der w f, der_mem_op hw hf, ?_⟩)
          exact (der_tr w c f).symm
        exact h3 hf
    intro f hf
    have h3 := h2 M _ (op_iter_mono M h1 hf)
    have h4 : (⨆ c ∈ C, ((op b)^[M] (t.T (r - 1))).map (tr c).toLinearMap) ≤ (pE x).restrictScalars ℂ := by
      refine iSup₂_le fun c hc ↦ ?_
      rintro _ ⟨f, hf, rfl⟩
      rintro _ ⟨h, hh, rfl⟩
      show ev (γ ^ (x : ℕ) * h) (tr c f) = 0
      rw [ev_tr, mul_comm, mul_assoc]
      have h5 : h ∈ stab C := by
        refine conn_le hS.stab_closed ?_
        rw [hconn]
        exact hh
      have h6 : h * c ∈ C := by
        have := Set.smul_mem_smul_set (a := h) hc
        rwa [mem_stab.mp h5] at this
      have h7 : tr (γ ^ (x : ℕ)) f ∈ t.T r := by
        have h8 : tr (γ ^ (x : ℕ)) f ∈ t.T (r - 1 + 1) := tr_mem_trs (hE x x.2) hf
        rwa [Nat.sub_add_cancel hS.one_le] at h8
      have h9 := hS.vanish _ h7 _ h6
      rwa [ev_tr] at h9
    exact h4 h3
  have hJsym : ∀ x : E, Jd ≤ sym b (pE x) M := by
    intro x g hg
    obtain ⟨u, hu, hug⟩ := hg (pE x) ⟨x, rfl⟩
    refine sym_saturated (hpp x) hu M g ?_
    refine Ideal.span_le.mpr ?_ hug
    intro f hf
    exact hsymF x f (hfs f hf)
  -- the transversal elements and directions
  have hmH : ∀ i, ∀ g ∈ H, chi' (m i) g = 1 := fun i ↦
    chi'_sub_iff.mpr fun w hw ↦ dot_eq_zero_of_mem_span (hm i) hw
  have hback : ∀ (x : E) (f : R ι), tr (γ ^ (x : ℕ))⁻¹ f ∈ pE x ↔ f ∈ I (H : Set (G ι)) := fun x f ↦ by
    rw [hpE]
    simp only
    rw [mem_I_smul, tr_tr, mul_inv_cancel, tr_one]
  have hone : ∀ g : G ι, ev g (1 : R ι) = 1 := fun g ↦ map_one _
  have hlower : ∃ c : Option ι → ℕ, ∀ (T : Option ι → ℕ) (U : Submodule ℂ (R ι)), U ≤ box T →
      (∀ x, ∀ f ∈ U, f ∈ pE x → f = 0) →
      E.card * (M + codim s e).choose (codim s e) * finrank ℂ U ≤ hd Jd (box (T + c)) := by
    have hinc : ∀ x x' : E, x ≠ x' → ¬ pE x' ≤ pE x := fun x x' hne ↦
      hEinc x x.2 x' x'.2 fun h ↦ hne (Subtype.ext h)
    by_cases hee : e
    · have h1 := hd_lower (κ := Option (Fin s)) b pE hpp hinc
        (fun x k ↦ tr (γ ^ (x : ℕ))⁻¹ (k.elim (X none) fun i ↦ binom (m i)))
        (fun x k ↦ (hback x _).mpr (by
          cases k with
          | none =>
            intro g hg
            show ev g (X none) = 0
            rw [ev_X_none]
            exact add_eq_zero hee g hg
          | some i =>
            intro g hg
            exact ev_binom_eq_zero.mpr (hmH i g hg)))
        (fun k ↦ k.elim (1, 0) fun i ↦ (0, v i))
        (fun k ↦ by
          cases k with
          | none =>
            show dot b (0 : ι → ℂ) = 0
            simp [dot]
          | some i => exact hbv i)
        (fun x i j hij ↦ by
          rw [der_tr, hback]
          intro g hg
          cases i with
          | none =>
            cases j with
            | none => exact absurd rfl hij
            | some j =>
              show ev g (der _ (binom (m j))) = 0
              rw [ev_der_binom _ (hmH j g hg)]
              simp [dot]
          | some i =>
            cases j with
            | none =>
              show ev g (der _ (X none)) = 0
              rw [der_X_none, ev_C]
              rfl
            | some j =>
              show ev g (der _ (binom (m j))) = 0
              rw [ev_der_binom _ (hmH j g hg)]
              show dot (m j) (v i) * _ = 0
              rw [hmv, ite_eq_right (fun h ↦ hij (by rw [h])), zero_mul])
        (fun x i ↦ by
          rw [der_tr, hback]
          intro hmem
          have h0 := hmem 1 H.one_mem
          cases i with
          | none =>
            have h1 : ev (1 : G ι) (der ((1 : ℂ), (0 : ι → ℂ)) (X none)) = 0 := h0
            rw [der_X_none, ev_C] at h1
            exact one_ne_zero h1
          | some i =>
            have h1 : ev (1 : G ι) (der ((0 : ℂ), v i) (binom (m i))) = 0 := h0
            rw [ev_der_binom _ (hmH i 1 H.one_mem)] at h1
            have h2 : dot (m i) (v i) = 1 := by rw [hmv, ite_eq_left rfl]
            rw [show ((0 : ℂ), v i).2 = v i from rfl, h2, one_mul] at h1
            exact Units.ne_zero _ h1) M Jd hJsym
      have hκ : Fintype.card (Option (Fin s)) = codim s e := by
        rw [Fintype.card_option, Fintype.card_fin, codim, ite_eq_left hee]
      rw [hκ, Fintype.card_coe] at h1
      exact h1
    · have h1 := hd_lower (κ := Fin s) b pE hpp hinc
        (fun x k ↦ tr (γ ^ (x : ℕ))⁻¹ (binom (m k)))
        (fun x k ↦ (hback x _).mpr fun g hg ↦ ev_binom_eq_zero.mpr (hmH k g hg))
        (fun i ↦ (0, v i)) (fun i ↦ hbv i)
        (fun x i j hij ↦ by
          rw [der_tr, hback]
          intro g hg
          rw [ev_der_binom _ (hmH j g hg)]
          show dot (m j) (v i) * _ = 0
          rw [hmv, ite_eq_right (fun h ↦ hij h.symm), zero_mul])
        (fun x i ↦ by
          rw [der_tr, hback]
          intro hmem
          have h1 := hmem 1 H.one_mem
          rw [ev_der_binom _ (hmH i 1 H.one_mem)] at h1
          have h2 : dot (m i) (v i) = 1 := by rw [hmv, ite_eq_left rfl]
          rw [show ((0 : ℂ), v i).2 = v i from rfl, h2, one_mul] at h1
          exact Units.ne_zero _ h1) M Jd hJsym
      have hκ : Fintype.card (Fin s) = codim s e := by
        rw [Fintype.card_fin, codim, ite_eq_right hee, add_zero]
      rw [hκ, Fintype.card_coe] at h1
      exact h1
  obtain ⟨c, hc⟩ := hlower
  set B := E.card * (M + codim s e).choose (codim s e) with hB
  set d := (Matrix.det (Matrix.of fun i k ↦ l i (J k))).natAbs with hdd
  -- the count, for `T = d` on `J` and `T = Q` elsewhere
  have key : ∀ Q τ : ℕ, B * (d * (∏ _j : {j // j ∉ Set.range J}, (Q + 1)) * ((if e then 0 else Q) + 1)) *
      (τ + codim ν e).choose (codim ν e) ≤
      ((if e then 0 else Q) + c none + τ * L none + 1) *
        ((∏ k, (d + c (some (J k)) + τ * L (some (J k)) + 1)) *
          ∏ j : {j // j ∉ Set.range J}, (Q + c (some j) + τ * L (some j) + 1)) := by
    intro Q τ
    set T : Option ι → ℕ := fun o ↦ o.elim (if e then 0 else Q) fun j ↦ if j ∈ Set.range J then d else Q with hT
    have hTJ : ∀ k, T (some (J k)) = d := fun k ↦ ite_eq_left ⟨k, rfl⟩
    have hTo : ∀ j : {j // j ∉ Set.range J}, T (some j) = Q := fun j ↦ ite_eq_right j.2
    have hTn : T none = if e then 0 else Q := rfl
    obtain ⟨U, hUT, hUI, hUr⟩ := exists_space hprim e J hdet T fun k ↦ (hTJ k).ge
    have h1 := hc T U hUT fun x f hf hfI ↦ hUI _ f hf hfI
    rw [hUr] at h1
    have h2 := count Pset hPp L fs hfsL hregP (T + c) _ h1 τ
    rw [hlen] at h2
    have hprod : ∏ i, ((T + c) i + τ * L i + 1) = ((if e then 0 else Q) + c none + τ * L none + 1) *
        ((∏ k, (d + c (some (J k)) + τ * L (some (J k)) + 1)) *
          ∏ j : {j // j ∉ Set.range J}, (Q + c (some j) + τ * L (some j) + 1)) := by
      rw [Fintype.prod_option]
      congr 1
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun j ↦ j ∈ Set.range J)]
      congr 1
      · have h3 := Fintype.prod_equiv (Equiv.ofInjective J J.injective)
          (fun k ↦ d + c (some (J k)) + τ * L (some (J k)) + 1)
          (fun j : {j // j ∈ Set.range J} ↦ (T + c) (some (j : ι)) + τ * L (some (j : ι)) + 1) fun k ↦ by
            show d + c (some (J k)) + _ + 1 = T (some (J k)) + c (some (J k)) + _ + 1
            rw [hTJ]
            rfl
        convert h3.symm
      · refine prod_congr rfl fun j _ ↦ ?_
        show T (some (j : ι)) + c (some j) + _ + 1 = _
        rw [hTo]
    rw [hprod] at h2
    have hLHS : ∏ j : {j // j ∉ Set.range J}, (T (some j) + 1) = ∏ _j : {j // j ∉ Set.range J}, (Q + 1) :=
      prod_congr rfl fun j _ ↦ by rw [hTo]
    rw [hLHS] at h2
    have hTn' : (if e then 0 else T none) = if e then 0 else Q := by
      split_ifs
      · rfl
      · rw [hTn]; exact ite_eq_right ‹_›
    rw [hTn'] at h2
    exact h2
  by_cases hee : e
  · -- `Y₀` is one of the coordinates
    have h1 : ∀ τ, (B * d) * (τ + Fintype.card (Option (Fin ν))).choose (Fintype.card (Option (Fin ν))) ≤
        ∏ i : Option (Fin ν), ((i.elim (c none + 1) fun k ↦ d + c (some (J k)) + 1) +
          τ * (i.elim (L none) fun k ↦ L (some (J k)))) := by
      intro τ
      have hcod : codim ν e = Fintype.card (Option (Fin ν)) := by
        rw [Fintype.card_option, Fintype.card_fin, codim, ite_eq_left hee]
      refine limit_one _ _ (fun j : {j // j ∉ Set.range J} ↦ c (some j) + τ * L (some j)) fun Q ↦ ?_
      have h2 := key Q τ
      rw [ite_eq_left hee, hcod] at h2
      rw [Fintype.prod_option]
      calc B * d * (τ + Fintype.card (Option (Fin ν))).choose (Fintype.card (Option (Fin ν))) *
            (Q + 1) ^ Fintype.card {j // j ∉ Set.range J}
          = B * (d * (∏ _j : {j // j ∉ Set.range J}, (Q + 1)) * (0 + 1)) *
            (τ + Fintype.card (Option (Fin ν))).choose (Fintype.card (Option (Fin ν))) := by
            rw [prod_const, card_univ]; ring
        _ ≤ _ := h2
        _ = _ := by
          have e1 : ∏ j : {j // j ∉ Set.range J}, (Q + c (some j) + τ * L (some j) + 1) =
              ∏ j : {j // j ∉ Set.range J}, (Q + 1 + (c (some j) + τ * L (some j))) :=
            prod_congr rfl fun j _ ↦ by ring
          have e2 : ∏ k, (d + c (some (J k)) + τ * L (some (J k)) + 1) =
              ∏ k, (d + c (some (J k)) + 1 + τ * L (some (J k))) := prod_congr rfl fun k _ ↦ by ring
          rw [e1, e2]
          simp only [Option.elim]
          ring
    have h2 := limit_two _ _ _ h1
    rw [Fintype.card_option, Fintype.card_fin, Fintype.prod_option] at h2
    rw [codim, ite_eq_left hee, ite_eq_left hee]
    exact h2
  · have h1 : ∀ τ, (B * d) * (τ + Fintype.card (Fin ν)).choose (Fintype.card (Fin ν)) ≤
        ∏ k : Fin ν, ((d + c (some (J k)) + 1) + τ * L (some (J k))) := by
      intro τ
      have hcod : codim ν e = Fintype.card (Fin ν) := by
        rw [Fintype.card_fin, codim, ite_eq_right hee, add_zero]
      refine limit_one _ _ (fun j : Option {j // j ∉ Set.range J} ↦
        j.elim (c none + τ * L none) fun j ↦ c (some j) + τ * L (some j)) fun Q ↦ ?_
      have h2 := key Q τ
      rw [ite_eq_right hee, hcod] at h2
      rw [Fintype.prod_option, Fintype.card_option]
      calc B * d * (τ + Fintype.card (Fin ν)).choose (Fintype.card (Fin ν)) *
            (Q + 1) ^ (Fintype.card {j // j ∉ Set.range J} + 1)
          = B * (d * (∏ _j : {j // j ∉ Set.range J}, (Q + 1)) * (Q + 1)) *
            (τ + Fintype.card (Fin ν)).choose (Fintype.card (Fin ν)) := by
            rw [prod_const, card_univ]; ring
        _ ≤ _ := h2
        _ = _ := by
          have e1 : ∏ j : {j // j ∉ Set.range J}, (Q + c (some j) + τ * L (some j) + 1) =
              ∏ j : {j // j ∉ Set.range J}, (Q + 1 + (c (some j) + τ * L (some j))) :=
            prod_congr rfl fun j _ ↦ by ring
          have e2 : ∏ k, (d + c (some (J k)) + τ * L (some (J k)) + 1) =
              ∏ k, (d + c (some (J k)) + 1 + τ * L (some (J k))) := prod_congr rfl fun k _ ↦ by ring
          rw [e1, e2]
          simp only [Option.elim]
          ring
    have h2 := limit_two _ _ _ h1
    rw [Fintype.card_fin] at h2
    rw [codim, ite_eq_right hee, ite_eq_right hee, add_zero, one_mul]
    exact h2

end Matveev.Zero
