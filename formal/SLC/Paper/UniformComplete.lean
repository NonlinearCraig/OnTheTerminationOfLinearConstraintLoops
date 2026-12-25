import SLC.Paper.UniformDerivative
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Roots

/-! Complete uniform estimates for Lemma 25: LP basic feasible attainment,
piecewise-rational decomposition on `[0, 1]`, endpoint sign stability,
derivative vanishing at interior local minima, and polynomial / fixed-dimension
affine bit-width bounds. -/

namespace SLC.Uniform
open Matrix Polynomial Saturated Filter Topology
open PencilBasis (liftQ liftQ_injective)
noncomputable section

section LPBasicFeasible

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

private def blockEquiv (I J : Type) (k : ℕ) : Block I J k ≃ (Fin k → I) × (Fin k → J) where
  toFun B := (B.row, B.col)
  invFun p := ⟨p.1, p.2⟩
  left_inv B := by cases B; rfl
  right_inv p := by cases p; rfl

omit [Fintype I] [DecidableEq I] in
private theorem exists_linIndep_feasible (P : Program I J) (f : ℤ[X] →+* ℝ)
    {M : ℝ} (hb : ∀ x, P.Feasible f x → ∀ j, x j ≤ M) :
    ∀ m : ℕ, ∀ x : J → ℝ, P.Feasible f x →
      (Finset.univ.filter (fun j : J => x j ≠ 0)).card ≤ m →
      ∃ x' : J → ℝ, P.Feasible f x' ∧ (f ∘ P.cost) ⬝ᵥ x ≤ (f ∘ P.cost) ⬝ᵥ x' ∧
        LinearIndependent ℝ (fun j : {j : J // x' j ≠ 0} => fun i : I => f (P.mat i j.1)) := by
  intro m
  induction m with
  | zero =>
    intro x hx hcard
    refine ⟨x, hx, le_rfl, ?_⟩
    have hempty : IsEmpty {j : J // x j ≠ 0} := by
      rw [← Fintype.card_eq_zero_iff]
      have h0 : (Finset.univ.filter (fun j : J => x j ≠ 0)).card = 0 := Nat.le_zero.mp hcard
      simpa [Fintype.card_subtype] using h0
    exact linearIndependent_empty_type
  | succ m ih =>
    intro x hx hcard
    let S : Finset J := Finset.univ.filter (fun j : J => x j ≠ 0)
    by_cases hli : LinearIndependent ℝ (fun j : S => fun i : I => f (P.mat i j.1))
    · refine ⟨x, hx, le_rfl, ?_⟩
      let e : {j : J // x j ≠ 0} ≃ S :=
        Equiv.subtypeEquivRight (by intro j; simp [S])
      exact hli.comp e e.injective
    · rw [Fintype.linearIndependent_iff] at hli
      push Not at hli
      obtain ⟨g, hsum, j₁, hj₁⟩ := hli
      let d₀ : J → ℝ := fun j => if hj : j ∈ S then g ⟨j, hj⟩ else 0
      have hd₀_supp : ∀ j, x j = 0 → d₀ j = 0 := by
        intro j hj
        have hnot : j ∉ S := by simp [S, hj]
        simp [d₀, hnot]
      have hd₀_ne : ∃ j, x j ≠ 0 ∧ d₀ j ≠ 0 := by
        refine ⟨j₁.1, (Finset.mem_filter.mp j₁.2).2, ?_⟩
        simp [d₀, j₁.2, hj₁]
      have hd₀_mat : ∀ i : I, (f ∘ P.mat i) ⬝ᵥ d₀ = 0 := by
        intro i
        have hi := congrFun hsum i
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
        change ∑ j : J, f (P.mat i j) * d₀ j = 0
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj => by simp [d₀, hj])]
        rw [← Finset.sum_coe_sort S (fun j => f (P.mat i j) * d₀ j)]
        simpa [d₀, mul_comm] using hi
      let d : J → ℝ := if 0 ≤ (f ∘ P.cost) ⬝ᵥ d₀ then d₀ else -d₀
      have hd_cost : 0 ≤ (f ∘ P.cost) ⬝ᵥ d := by
        by_cases hc : 0 ≤ (f ∘ P.cost) ⬝ᵥ d₀
        · simp [d, hc]
        · simp only [d, hc, ↓reduceIte, dotProduct_neg, neg_nonneg]
          linarith
      have hd_supp : ∀ j, x j = 0 → d j = 0 := by
        intro j hj
        by_cases hc : 0 ≤ (f ∘ P.cost) ⬝ᵥ d₀
        · simp [d, hc, hd₀_supp j hj]
        · simp [d, hc, hd₀_supp j hj]
      have hd_ne : ∃ j, x j ≠ 0 ∧ d j ≠ 0 := by
        obtain ⟨j, hxj, hdj⟩ := hd₀_ne
        refine ⟨j, hxj, ?_⟩
        by_cases hc : 0 ≤ (f ∘ P.cost) ⬝ᵥ d₀
        · simp [d, hc, hdj]
        · simp [d, hc, hdj]
      have hd_mat : ∀ i : I, (f ∘ P.mat i) ⬝ᵥ d = 0 := by
        intro i
        by_cases hc : 0 ≤ (f ∘ P.cost) ⬝ᵥ d₀
        · simp [d, hc, hd₀_mat i]
        · simp [d, hc, dotProduct_neg, hd₀_mat i]
      have hneg_ex : ∃ j, d j < 0 := by
        by_contra hno
        push Not at hno
        obtain ⟨j₂, _, hdj₂⟩ := hd_ne
        have hpos : 0 < d j₂ := lt_of_le_of_ne (hno j₂) hdj₂.symm
        let t : ℝ := (|M| + |x j₂| + 1) / d j₂
        have ht : 0 ≤ t := by positivity
        let y : J → ℝ := fun j => x j + t * d j
        have hy : P.Feasible f y := by
          refine ⟨fun j => add_nonneg (hx.1 j) (mul_nonneg ht (hno j)), fun i => ?_⟩
          have hadd : (f ∘ P.mat i) ⬝ᵥ y = (f ∘ P.mat i) ⬝ᵥ x + t * ((f ∘ P.mat i) ⬝ᵥ d) := by
            change (f ∘ P.mat i) ⬝ᵥ (x + t • d) = _
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          rw [hadd, hd_mat i, mul_zero, add_zero, hx.2 i]
        have hbd := hb y hy j₂
        have hyj : y j₂ = x j₂ + (|M| + |x j₂| + 1) := by
          simp [y, t, div_mul_cancel₀ _ hpos.ne']
        linarith [le_abs_self M, neg_le_abs (x j₂)]
      let negSet : Finset J := Finset.univ.filter (fun j : J => d j < 0)
      have hneg_ne : negSet.Nonempty := by
        obtain ⟨j, hj⟩ := hneg_ex
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      obtain ⟨j₀, hj₀_mem, hj₀_min⟩ := Finset.exists_min_image negSet (fun j => x j / (-d j)) hneg_ne
      have hj₀_neg : d j₀ < 0 := (Finset.mem_filter.mp hj₀_mem).2
      have hj₀_xne : x j₀ ≠ 0 := fun h0 => hj₀_neg.ne (hd_supp j₀ h0)
      have hj₀_xpos : 0 < x j₀ := lt_of_le_of_ne (hx.1 j₀) hj₀_xne.symm
      let lam : ℝ := x j₀ / (-d j₀)
      have hlam : 0 < lam := div_pos hj₀_xpos (neg_pos.mpr hj₀_neg)
      let x' : J → ℝ := fun j => x j + lam * d j
      have hx' : P.Feasible f x' := by
        refine ⟨fun j => ?_, fun i => ?_⟩
        · by_cases hdj : d j < 0
          · have hmem : j ∈ negSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj⟩
            have hle : lam ≤ x j / (-d j) := hj₀_min j hmem
            have hnegpos : 0 < -d j := neg_pos.mpr hdj
            have hmul : lam * (-d j) ≤ x j := (le_div_iff₀ hnegpos).mp hle
            linarith
          · push Not at hdj
            exact add_nonneg (hx.1 j) (mul_nonneg hlam.le hdj)
        · have hadd : (f ∘ P.mat i) ⬝ᵥ x' = (f ∘ P.mat i) ⬝ᵥ x + lam * ((f ∘ P.mat i) ⬝ᵥ d) := by
            change (f ∘ P.mat i) ⬝ᵥ (x + lam • d) = _
            rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
          rw [hadd, hd_mat i, mul_zero, add_zero, hx.2 i]
      have hcost : (f ∘ P.cost) ⬝ᵥ x ≤ (f ∘ P.cost) ⬝ᵥ x' := by
        have hadd : (f ∘ P.cost) ⬝ᵥ x' = (f ∘ P.cost) ⬝ᵥ x + lam * ((f ∘ P.cost) ⬝ᵥ d) := by
          change (f ∘ P.cost) ⬝ᵥ (x + lam • d) = _
          rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        rw [hadd]
        exact le_add_of_nonneg_right (mul_nonneg hlam.le hd_cost)
      let S' : Finset J := Finset.univ.filter (fun j : J => x' j ≠ 0)
      have hsub : S' ⊂ S := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j hj => ?_, fun heq => ?_⟩
        · simp only [S', S, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          intro hxj
          apply hj
          simp [x', hxj, hd_supp j hxj]
        · have hj₀_in : j₀ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀_xne⟩
          rw [← heq] at hj₀_in
          have hne0 : x' j₀ ≠ 0 := (Finset.mem_filter.mp hj₀_in).2
          apply hne0
          have hzero : lam * d j₀ = -x j₀ := by
            dsimp only [lam]
            have hdn : d j₀ ≠ 0 := hj₀_neg.ne
            rw [div_eq_mul_inv, inv_neg, mul_neg, neg_mul, mul_assoc, inv_mul_cancel₀ hdn, mul_one]
          simp only [x', hzero, add_neg_cancel]
      have hcard' : S'.card ≤ m := by
        change S.card ≤ m + 1 at hcard
        have hlt := Finset.card_lt_card hsub
        omega
      obtain ⟨x'', hx'', hcost'', hli''⟩ := ih x' hx' hcard'
      exact ⟨x'', hx'', hcost.trans hcost'', hli''⟩

omit [DecidableEq I] in
private theorem block_of_linIndep_feasible (P : Program I J) (f : ℤ[X] →+* ℝ)
    (x : J → ℝ) (hx : P.Feasible f x)
    (hli : LinearIndependent ℝ (fun j : {j : J // x j ≠ 0} => fun i : I => f (P.mat i j.1))) :
    ∃ (k : ℕ) (_ : k ≤ Fintype.card J) (B : Block I J k) (xB : Fin k → ℝ),
      P.BasicFeasible B f xB ∧ f (P.den B) ≠ 0 ∧ Program.extend B xB = x := by
  let S : Finset J := Finset.univ.filter (fun j : J => x j ≠ 0)
  let k : ℕ := S.card
  have hk : k ≤ Fintype.card J := Finset.card_le_univ S
  let eS : Fin k ≃ S := S.equivFin.symm
  let col : Fin k → J := fun l => (eS l).1
  have hcol_inj : Function.Injective col := Subtype.val_injective.comp eS.injective
  let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let M : Matrix (Fin (Fintype.card I)) (Fin k) ℝ :=
    Matrix.of fun a b => f (P.mat (eI a) (col b))
  have hM_inj : ∀ v : Fin k → ℝ, M *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hsum : ∑ j : {j : J // x j ≠ 0},
        v (eS.symm ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩⟩) •
          (fun i : I => f (P.mat i j.1)) = 0 := by
      ext i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have hi := congrFun hv (eI.symm i)
      simp only [M, mulVec, dotProduct, Matrix.of_apply, Equiv.apply_symm_apply,
        Pi.zero_apply] at hi
      let eSub : Fin k ≃ {j : J // x j ≠ 0} :=
        eS.trans (Equiv.subtypeEquivRight (by intro j; simp [S]))
      rw [Fintype.sum_equiv eSub.symm _ (fun b => f (P.mat i (col b)) * v b)]
      · simpa [mul_comm] using hi
      · intro a
        have heq_sub : eS.symm ⟨a.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.2⟩⟩ = eSub.symm a :=
          congrArg eS.symm (Subtype.ext rfl)
        have hcol_eq : col (eSub.symm a) = a.1 := by simp [col, eSub]
        rw [heq_sub, hcol_eq, mul_comm]
    have hzero := (Fintype.linearIndependent_iff.mp hli) _ hsum
    ext l
    have hl := hzero ⟨col l, (Finset.mem_filter.mp (eS l).2).2⟩
    simpa [col] using hl
  obtain ⟨r', hr', D, ind, rows, same⟩ := Saturated.select_rows M
  have hrk : r' = k := by
    by_contra hne
    have hlt : r' < k := lt_of_le_of_ne hr' hne
    have hrank_lt : Module.finrank ℝ (LinearMap.range D.mulVecLin) < Module.finrank ℝ (Fin k → ℝ) := by
      have h1 : Module.finrank ℝ (LinearMap.range D.mulVecLin) ≤ r' :=
        (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
      rw [Module.finrank_fin_fun ℝ]
      exact lt_of_le_of_lt h1 hlt
    have hadd := LinearMap.finrank_range_add_finrank_ker D.mulVecLin
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker D.mulVecLin) := by omega
    have hker_ne : LinearMap.ker D.mulVecLin ≠ ⊥ := by
      intro hbot
      rw [hbot, finrank_bot] at hker_pos
      exact lt_irrefl 0 hker_pos
    rw [Submodule.ne_bot_iff] at hker_ne
    obtain ⟨v, hv_mem, hv_ne⟩ := hker_ne
    have hDv : D *ᵥ v = 0 := hv_mem
    have hMv : M *ᵥ v = 0 := (same v).mp hDv
    exact hv_ne (hM_inj v hMv)
  subst hrk
  choose pick hpick using rows
  let row : Fin k → I := fun a => eI (pick a)
  let B : Block I J k := ⟨row, col⟩
  have hmat : (P.matrix B).map f = D := by
    ext a b
    have hrow := congrFun (hpick a) b
    simpa [Program.matrix, B, row, col, M] using hrow.symm
  have hden : f (P.den B) ≠ 0 := by
    rw [Program.den, RingHom.map_det]
    change ((P.matrix B).map f).det ≠ 0
    rw [hmat]
    intro hdet
    obtain ⟨u, hu_ne, hu_eq⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
    exact hu_ne (ind u hu_eq)
  let xB : Fin k → ℝ := fun l => x (col l)
  have hext : Program.extend B xB = x := by
    ext j
    simp only [Program.extend, xB]
    by_cases hj : j ∈ S
    · obtain ⟨l, hl⟩ := eS.surjective ⟨j, hj⟩
      have hcol_l : col l = j := congrArg Subtype.val hl
      rw [Finset.sum_eq_single l]
      · simp [B, hcol_l]
      · intro b _ hb
        rw [if_neg]
        intro hcb
        exact hb (hcol_inj (hcb.trans hcol_l.symm))
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · have hxj : x j = 0 := by
        by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      rw [hxj]
      apply Finset.sum_eq_zero
      intro l _
      rw [if_neg]
      intro hcb
      apply hj
      rw [← hcb]
      exact (eS l).2
  have hbf : P.BasicFeasible B f xB := by
    refine ⟨fun l => hx.1 (col l), fun i => ?_⟩
    change (f ∘ P.mat i) ∘ B.col ⬝ᵥ xB = f (P.rhs i)
    rw [← Program.dot_extend B xB (f ∘ P.mat i), hext]
    exact hx.2 i
  exact ⟨k, hk, B, xB, hbf, hden, hext⟩

omit [DecidableEq I] in
theorem exists_optimal_basic_feasible (P : Program I J) (f : ℤ[X] →+* ℝ)
    (hb : ∃ M : ℝ, ∀ x, P.Feasible f x → ∀ j, x j ≤ M)
    {x₀ : J → ℝ} (hx₀ : P.Feasible f x₀) :
    ∃ (k : ℕ) (_ : k ≤ Fintype.card J) (B : Block I J k) (xB : Fin k → ℝ),
      P.BasicFeasible B f xB ∧ f (P.den B) ≠ 0 ∧
      (∀ y, P.Feasible f y → (f ∘ P.cost) ⬝ᵥ y ≤ f (P.value B) / f (P.den B)) ∧
      (f ∘ P.objective B) ⬝ᵥ xB = f (P.value B) / f (P.den B) := by
  classical
  obtain ⟨M, hM⟩ := hb
  letI : ∀ k : ℕ, Fintype (Block I J k) := fun k => Fintype.ofEquiv _ (blockEquiv I J k).symm
  let Cand := Σ k : Fin (Fintype.card J + 1), Block I J k.1
  let valid : Finset Cand :=
    Finset.univ.filter (fun p => f (P.den p.2) ≠ 0 ∧ P.Pass p.2 f)
  have hne : valid.Nonempty := by
    obtain ⟨x', hx', _, hli⟩ :=
      exists_linIndep_feasible P f hM (Fintype.card J) x₀ hx₀ (Finset.card_le_univ _)
    obtain ⟨k, hk, B, xB, hbf, hden, _⟩ := block_of_linIndep_feasible P f x' hx' hli
    have hpass : P.Pass B f := (P.pass_iff B f hden).mpr ⟨xB, hbf⟩
    exact ⟨⟨⟨k, Nat.lt_succ_of_le hk⟩, B⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hden, hpass⟩⟩
  obtain ⟨p, hp_mem, hp_max⟩ :=
    Finset.exists_max_image valid (fun p => f (P.value p.2) / f (P.den p.2)) hne
  have hp_prop := (Finset.mem_filter.mp hp_mem).2
  obtain ⟨xB, hbf⟩ := (P.pass_iff p.2 f hp_prop.1).mp hp_prop.2
  refine ⟨p.1.1, Nat.lt_succ_iff.mp p.1.2, p.2, xB, hbf, hp_prop.1, fun y hy => ?_,
    P.basic_value p.2 f hp_prop.1 hbf⟩
  obtain ⟨y', hy', hcost, hli⟩ :=
    exists_linIndep_feasible P f hM (Fintype.card J) y hy (Finset.card_le_univ _)
  obtain ⟨l, hl, T, yT, hbfT, hdenT, hextT⟩ := block_of_linIndep_feasible P f y' hy' hli
  have hpassT : P.Pass T f := (P.pass_iff T f hdenT).mpr ⟨yT, hbfT⟩
  let q : Cand := ⟨⟨l, Nat.lt_succ_of_le hl⟩, T⟩
  have hq_mem : q ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdenT, hpassT⟩
  have hle_max := hp_max q hq_mem
  have hvalT : (f ∘ P.cost) ⬝ᵥ y' = f (P.value T) / f (P.den T) := by
    rw [← hextT, Program.dot_extend]
    change (f ∘ P.objective T) ⬝ᵥ yT = f (P.value T) / f (P.den T)
    exact P.basic_value T f hdenT hbfT
  exact hcost.trans (hvalT.le.trans hle_max)

omit [DecidableEq I] in
theorem exists_optimal_block_of_estimates {r d b : ℕ} (P : Program I J) (f : ℤ[X] →+* ℝ)
    (he : P.Estimates r d b)
    (hb : ∃ M : ℝ, ∀ x, P.Feasible f x → ∀ j, x j ≤ M)
    {x₀ : J → ℝ} (hx₀ : P.Feasible f x₀) :
    ∃ (k : ℕ) (_ : k ≤ r + 1) (B : Block I J k) (xB : Fin k → ℝ),
      P.BasicFeasible B f xB ∧ f (P.den B) ≠ 0 ∧ P.Bounds B (r + 1) d b ∧
      (∀ y, P.Feasible f y → (f ∘ P.cost) ⬝ᵥ y ≤ f (P.value B) / f (P.den B)) ∧
      (f ∘ P.objective B) ⬝ᵥ xB = f (P.value B) / f (P.den B) := by
  obtain ⟨k, _, B, xB, hbf, hden, hmax, hval⟩ := exists_optimal_basic_feasible P f hb hx₀
  have hne : P.den B ≠ 0 := fun h0 => hden (by simp [h0])
  exact ⟨k, he.order B hne, B, xB, hbf, hden, he.basis B hne, hmax, hval⟩

end LPBasicFeasible

section ProgramSpecializations

variable {s r n d b H : ℕ}

theorem phiLP_bounded (R : Matrix (Fin s) (Fin s) ℤ[X]) (v : Fin s → ℤ) (f : ℤ[X] →+* ℝ) :
    ∀ x, (phiLP R v).Feasible f x → ∀ j, x j ≤ 1 := by
  intro x hx j
  obtain ⟨hnn, _, hsum⟩ := (phi_feasible R v f x).mp hx
  exact (Finset.single_le_sum (fun l _ => hnn l) (Finset.mem_univ j)).trans_eq hsum

theorem etaLP_bounded (R : Matrix (Fin s) (Fin s) ℤ[X]) (f : ℤ[X] →+* ℝ) :
    ∀ y, (etaLP R).Feasible f y → ∀ j, y j ≤ 1 := by
  intro y hy j
  obtain ⟨hphi, _, hle⟩ := (eta_feasible R f y).mp hy
  obtain ⟨hnn, _, hsum⟩ := (phi_feasible R 0 f (shifted y)).mp hphi
  cases s with
  | zero =>
    simp at hsum
  | succ m =>
    have hshift_le (i : Fin (m + 1)) : shifted y i ≤ 1 :=
      (Finset.single_le_sum (fun l _ => hnn l) (Finset.mem_univ i)).trans_eq hsum
    cases j with
    | none => exact (hle 0).trans (hshift_le 0)
    | some j =>
      have hy0 : 0 ≤ y none := hy.1 none
      exact (le_add_of_nonneg_right hy0).trans (hshift_le j)

def eta (R : Matrix (Fin s) (Fin s) ℝ[X]) (t : ℝ) : ℝ :=
  sSup { a : ℝ | ∃ v ∈ feasibleSet R t, ∀ j, a ≤ v j }

theorem phiLP_feasible_iff {K : Matrix (Fin s) (Fin s) ℚ[X]} {h : ℚ[X]}
    {c : ℚ} {U : Matrix (Fin s) (Fin s) ℤ[X]} {a : ℤ[X]}
    (p : Normalization K h c U a d H) (v : Fin s → ℤ) (t : ℝ) (x : Fin s → ℝ) :
    (phiLP (Q U a) v).Feasible (atReal t) x ↔
      x ∈ feasibleSet (realQ (Rat.castHom ℝ) K h) t := by
  rw [phi_feasible]
  have hQ : (Q U a).map (atReal t) *ᵥ x = 0 ↔
      (realQ (Rat.castHom ℝ) K h).map (evalRingHom t) *ᵥ x = 0 := by
    have eq1 : (Q U a).map (atReal t) =
        ((c : ℝ) • (1 : Matrix (Fin s) (Fin s) ℝ)) * (Q K h).map (eval₂RingHom (Rat.castHom ℝ) t) := by
      change ((Q U a).map liftQ).map (eval₂RingHom (Rat.castHom ℝ) t) = _
      rw [p.complement, Matrix.smul_mul, Matrix.one_mul]
      ext i j
      simp
    have eq2 : (realQ (Rat.castHom ℝ) K h).map (evalRingHom t) =
        (Q K h).map (eval₂RingHom (Rat.castHom ℝ) t) := by
      ext i j
      exact eval_map (Rat.castHom ℝ) t
    have hc : (c : ℝ) ≠ 0 := by exact_mod_cast p.pos.ne'
    rw [eq1, eq2, ← mulVec_mulVec, smul_mulVec, one_mulVec]
    constructor
    · intro h0
      funext i
      exact mul_left_cancel₀ hc (by simpa [mul_zero] using congrFun h0 i)
    · intro h0
      rw [h0, smul_zero]
  simp only [feasibleSet, Set.mem_setOf_eq, hQ]

theorem phi_cost_eq (R : Matrix (Fin s) (Fin s) ℤ[X]) (v : Fin s → ℤ) (t : ℝ) (x : Fin s → ℝ) :
    ((atReal t) ∘ (phiLP R v).cost) ⬝ᵥ x = (fun j => (v j : ℝ)) ⬝ᵥ x := by
  have h (j : Fin s) : atReal t ((phiLP R v).cost j) = (v j : ℝ) := by
    change eval₂ (Rat.castHom ℝ) t (liftQ (C (v j))) = (v j : ℝ)
    rw [lift_C, eval₂_C]
    simp
  simp only [dotProduct, Function.comp_apply, h]

theorem phi_optimal_block {K : Matrix (Fin s) (Fin s) ℚ[X]} {h : ℚ[X]}
    {c : ℚ} {U : Matrix (Fin s) (Fin s) ℤ[X]} {a : ℤ[X]}
    (p : Normalization K h c U a d H) (v : Fin s → ℤ) {w : ℕ}
    (he : (phiLP (Q U a) v).Estimates r d w) (t : ℝ)
    (hne : (feasibleSet (realQ (Rat.castHom ℝ) K h) t).Nonempty) :
    ∃ (k : ℕ) (_ : k ≤ r + 1) (B : Block (Option (Fin s)) (Fin s) k) (xB : Fin k → ℝ),
      (phiLP (Q U a) v).BasicFeasible B (atReal t) xB ∧
      atReal t ((phiLP (Q U a) v).den B) ≠ 0 ∧
      (phiLP (Q U a) v).Bounds B (r + 1) d w ∧
      phi (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) t =
        atReal t ((phiLP (Q U a) v).value B) / atReal t ((phiLP (Q U a) v).den B) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀' : (phiLP (Q U a) v).Feasible (atReal t) x₀ :=
    (phiLP_feasible_iff p v t x₀).mpr hx₀
  obtain ⟨k, hk, B, xB, hbf, hden, hbd, hmax, hval⟩ :=
    exists_optimal_block_of_estimates (phiLP (Q U a) v) (atReal t) he
      ⟨1, phiLP_bounded (Q U a) v (atReal t)⟩ hx₀'
  refine ⟨k, hk, B, xB, hbf, hden, hbd, ?_⟩
  obtain ⟨hfeas, hext⟩ := hbf.extend
  have hmem : Program.extend B xB ∈ feasibleSet (realQ (Rat.castHom ℝ) K h) t :=
    (phiLP_feasible_iff p v t _).mp hfeas
  have hdot : (fun j => (v j : ℝ)) ⬝ᵥ Program.extend B xB =
      atReal t ((phiLP (Q U a) v).value B) / atReal t ((phiLP (Q U a) v).den B) := by
    rw [← phi_cost_eq (Q U a) v t, hext, hval]
  apply le_antisymm
  · obtain ⟨y, hy, hphi_eq, _⟩ :=
      phi_max (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) ⟨x₀, hx₀⟩
    rw [← hphi_eq, ← phi_cost_eq (Q U a) v t]
    exact hmax y ((phiLP_feasible_iff p v t y).mpr hy)
  · rw [← hdot]
    exact le_phi _ _ hmem

theorem eta_optimal_block {K : Matrix (Fin s) (Fin s) ℚ[X]} {h : ℚ[X]}
    {c : ℚ} {U : Matrix (Fin s) (Fin s) ℤ[X]} {a : ℤ[X]}
    (p : Normalization K h c U a d H) {w : ℕ}
    (he : (etaLP (Q U a)).Estimates r d w) (t : ℝ)
    (hne : (feasibleSet (realQ (Rat.castHom ℝ) K h) t).Nonempty) :
    ∃ (k : ℕ) (_ : k ≤ r + 1) (B : Block (Option (Fin s)) (Option (Fin s)) k) (yB : Fin k → ℝ),
      (etaLP (Q U a)).BasicFeasible B (atReal t) yB ∧
      atReal t ((etaLP (Q U a)).den B) ≠ 0 ∧
      (etaLP (Q U a)).Bounds B (r + 1) d w ∧
      eta (realQ (Rat.castHom ℝ) K h) t =
        atReal t ((etaLP (Q U a)).value B) / atReal t ((etaLP (Q U a)).den B) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀' : (phiLP (Q U a) 0).Feasible (atReal t) x₀ :=
    (phiLP_feasible_iff p 0 t x₀).mpr hx₀
  obtain ⟨y₀, hy₀, _, _⟩ := eta_represent (Q U a) (atReal t) x₀ 0 le_rfl hx₀' (fun j => hx₀.1 j)
  obtain ⟨k, hk, B, yB, hbf, hden, hbd, hmax, hval⟩ :=
    exists_optimal_block_of_estimates (etaLP (Q U a)) (atReal t) he
      ⟨1, etaLP_bounded (Q U a) (atReal t)⟩ hy₀
  refine ⟨k, hk, B, yB, hbf, hden, hbd, ?_⟩
  obtain ⟨hfeas, hext⟩ := hbf.extend
  obtain ⟨hphi, hnn, hshift⟩ := (eta_feasible (Q U a) (atReal t) _).mp hfeas
  have hmem : shifted (Program.extend B yB) ∈ feasibleSet (realQ (Rat.castHom ℝ) K h) t :=
    (phiLP_feasible_iff p 0 t _).mp hphi
  have hval_eq : (Program.extend B yB) none =
      atReal t ((etaLP (Q U a)).value B) / atReal t ((etaLP (Q U a)).den B) := by
    rw [← eta_value (Q U a) (atReal t) (Program.extend B yB), hext, hval]
  let S_eta : Set ℝ := { a : ℝ | ∃ v ∈ feasibleSet (realQ (Rat.castHom ℝ) K h) t, ∀ j, a ≤ v j }
  have hin : (Program.extend B yB) none ∈ S_eta := ⟨_, hmem, hshift⟩
  have hbdd : BddAbove S_eta := by
    refine ⟨1, ?_⟩
    rintro z ⟨v, hv, hle⟩
    cases s with
    | zero =>
      exfalso
      have hsum := hv.2.2
      simp at hsum
    | succ m =>
      exact (hle 0).trans ((Finset.single_le_sum (fun l _ => hv.1 l)
        (Finset.mem_univ (0 : Fin (m + 1)))).trans_eq hv.2.2)
  apply le_antisymm
  · apply csSup_le ⟨_, hin⟩
    rintro z ⟨v, hv, hle⟩
    by_cases hz : 0 ≤ z
    · have hv' : (phiLP (Q U a) 0).Feasible (atReal t) v :=
        (phiLP_feasible_iff p 0 t v).mpr hv
      obtain ⟨y, hy, _, hy_val⟩ := eta_represent (Q U a) (atReal t) v z hz hv' hle
      rw [← hy_val]
      exact hmax y hy
    · push Not at hz
      exact hz.le.trans (hnn.trans hval_eq.le)
  · rw [← hval_eq]
    exact le_csSup hbdd hin

theorem eta_pos_iff_interior (R : Matrix (Fin s) (Fin s) ℝ[X]) (t : ℝ) :
    0 < eta R t ↔ ∃ v ∈ feasibleSet R t, ∀ j, 0 < v j := by
  let S_eta : Set ℝ := { a : ℝ | ∃ v ∈ feasibleSet R t, ∀ j, a ≤ v j }
  constructor
  · intro hpos
    have hne : S_eta.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      have h0 : eta R t = 0 := by simp [eta, S_eta, hempty]
      linarith
    obtain ⟨a, ha, ha_pos⟩ := exists_lt_of_lt_csSup hne hpos
    obtain ⟨v, hv, hle⟩ := ha
    exact ⟨v, hv, fun j => ha_pos.trans_le (hle j)⟩
  · rintro ⟨v, hv, hpos⟩
    cases s with
    | zero =>
      exfalso
      have hsum := hv.2.2
      simp at hsum
    | succ m =>
      let a := Finset.univ.inf' Finset.univ_nonempty v
      have ha_pos : 0 < a := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun j _ => hpos j)
      have ha_mem : a ∈ S_eta := ⟨v, hv, fun j => Finset.inf'_le v (Finset.mem_univ j)⟩
      have hbdd : BddAbove S_eta := by
        refine ⟨1, ?_⟩
        rintro z ⟨w, hw, hle⟩
        exact (hle 0).trans ((Finset.single_le_sum (fun l _ => hw.1 l)
          (Finset.mem_univ (0 : Fin (m + 1)))).trans_eq hw.2.2)
      exact ha_pos.trans_le (le_csSup hbdd ha_mem)

end ProgramSpecializations

section PiecewiseRational

private def realPoly (p : ℤ[X]) : ℝ[X] := (liftQ p).map (Rat.castHom ℝ)

private theorem atReal_eq_eval (t : ℝ) (p : ℤ[X]) : atReal t p = (realPoly p).eval t :=
  (eval_map (Rat.castHom ℝ) t).symm

private theorem realPoly_ne_zero_iff (p : ℤ[X]) : realPoly p ≠ 0 ↔ p ≠ 0 := by
  constructor
  · intro hne hp
    apply hne
    simp [realPoly, hp]
  · intro hp h0
    apply hp
    apply liftQ_injective
    apply Polynomial.map_injective (Rat.castHom ℝ) (Rat.castHom ℝ).injective
    simpa [realPoly] using h0

def rootSet (polys : Finset ℤ[X]) : Finset ℝ :=
  polys.biUnion fun p => if p = 0 then ∅ else (realPoly p).roots.toFinset

theorem mem_rootSet_of_eval_zero {polys : Finset ℤ[X]} {p : ℤ[X]}
    (hp : p ∈ polys) (hne : p ≠ 0) {t : ℝ} (ht : atReal t p = 0) :
    t ∈ rootSet polys := by
  rw [rootSet, Finset.mem_biUnion]
  refine ⟨p, hp, ?_⟩
  rw [if_neg hne, Multiset.mem_toFinset, Polynomial.mem_roots ((realPoly_ne_zero_iff p).mpr hne)]
  rwa [Polynomial.IsRoot, ← atReal_eq_eval]

theorem constant_sign_on_Ioo {polys : Finset ℤ[X]} {α β : ℝ}
    (hdisj : Disjoint (Set.Ioo α β) (rootSet polys : Set ℝ))
    {q : ℤ[X]} (hq : q ∈ polys) (hne : q ≠ 0) :
    (∀ t ∈ Set.Ioo α β, 0 < atReal t q) ∨ (∀ t ∈ Set.Ioo α β, atReal t q < 0) := by
  have hnz : ∀ t ∈ Set.Ioo α β, atReal t q ≠ 0 := by
    intro t ht hz
    have hmem : t ∈ (rootSet polys : Set ℝ) := mem_rootSet_of_eval_zero hq hne hz
    exact Set.disjoint_left.mp hdisj ht hmem
  by_cases hlt : α < β
  · let t₀ : ℝ := (α + β) / 2
    have ht₀ : t₀ ∈ Set.Ioo α β := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have hcont : Continuous fun t : ℝ => atReal t q := by
      simp_rw [atReal_eq_eval]
      exact (realPoly q).continuous
    rcases (hnz t₀ ht₀).lt_or_gt with hneg | hpos
    · right
      intro t ht
      by_contra hnot
      push Not at hnot
      have hz := intermediate_value_uIcc (a := t) (b := t₀) hcont.continuousOn
      have hmem0 : (0 : ℝ) ∈ Set.uIcc (atReal t q) (atReal t₀ q) := by
        rw [Set.uIcc_of_ge (hneg.le.trans hnot)]
        exact ⟨hneg.le, hnot⟩
      obtain ⟨z, hz_uIcc, hz_eq⟩ := hz hmem0
      have hz_Ioo : z ∈ Set.Ioo α β := by
        rw [Set.mem_uIcc] at hz_uIcc
        rcases hz_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨ht.1.trans_le h1, h2.trans_lt ht₀.2⟩
        · exact ⟨ht₀.1.trans_le h1, h2.trans_lt ht.2⟩
      exact hnz z hz_Ioo hz_eq
    · left
      intro t ht
      by_contra hnot
      push Not at hnot
      have hz := intermediate_value_uIcc (a := t₀) (b := t) hcont.continuousOn
      have hmem0 : (0 : ℝ) ∈ Set.uIcc (atReal t₀ q) (atReal t q) := by
        rw [Set.uIcc_of_ge (hnot.trans hpos.le)]
        exact ⟨hnot, hpos.le⟩
      obtain ⟨z, hz_uIcc, hz_eq⟩ := hz hmem0
      have hz_Ioo : z ∈ Set.Ioo α β := by
        rw [Set.mem_uIcc] at hz_uIcc
        rcases hz_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨ht₀.1.trans_le h1, h2.trans_lt ht.2⟩
        · exact ⟨ht.1.trans_le h1, h2.trans_lt ht₀.2⟩
      exact hnz z hz_Ioo hz_eq
  · left
    intro t ht
    exfalso
    exact hlt (ht.1.trans ht.2)

def programTestPolys {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (P : Program I J) (r : ℕ) : Finset ℤ[X] := by
  classical
  letI : ∀ k : ℕ, Fintype (Block I J k) := fun k => Fintype.ofEquiv _ (blockEquiv I J k).symm
  let blocks := (Finset.range (r + 2)).biUnion fun k =>
    (Finset.univ : Finset (Block I J k)).image (fun B => (⟨k, B⟩ : Σ k, Block I J k))
  let valid := blocks.filter (fun p => P.den p.2 ≠ 0)
  exact
    (valid.image (fun p => P.den p.2)) ∪
    (valid.biUnion (fun p => Finset.univ.image (fun j : Fin p.1 => signPoly (P.coord p.2 j) (P.den p.2)))) ∪
    (valid.biUnion (fun p => Finset.univ.image (fun i : I => P.checkRow p.2 i))) ∪
    (valid.biUnion (fun p => valid.image (fun q => P.comparison p.2 q.2))) ∪
    (valid.image (fun p => critical (P.value p.2) (P.den p.2)))

private theorem mem_valid_of_block {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (P : Program I J) {r k : ℕ} (hk : k ≤ r + 1) (B : Block I J k) (hne : P.den B ≠ 0) :
    P.den B ∈ programTestPolys P r ∧
    (∀ j, signPoly (P.coord B j) (P.den B) ∈ programTestPolys P r) ∧
    (∀ i, P.checkRow B i ∈ programTestPolys P r) ∧
    (∀ {l : ℕ} (_ : l ≤ r + 1) (T : Block I J l), P.den T ≠ 0 →
      P.comparison B T ∈ programTestPolys P r) ∧
    critical (P.value B) (P.den B) ∈ programTestPolys P r := by
  classical
  letI : ∀ m : ℕ, Fintype (Block I J m) := fun m => Fintype.ofEquiv _ (blockEquiv I J m).symm
  have hk_range : k ∈ Finset.range (r + 2) := Finset.mem_range.mpr (by omega)
  have hB_mem : (⟨k, B⟩ : Σ m, Block I J m) ∈
      ((Finset.range (r + 2)).biUnion fun m =>
        (Finset.univ : Finset (Block I J m)).image (fun B' => (⟨m, B'⟩ : Σ m, Block I J m))).filter
        (fun p => P.den p.2 ≠ 0) := by
    rw [Finset.mem_filter, Finset.mem_biUnion]
    exact ⟨⟨k, hk_range, Finset.mem_image.mpr ⟨B, Finset.mem_univ _, rfl⟩⟩, hne⟩
  refine ⟨?_, fun j => ?_, fun i => ?_, fun {l} hl T hT => ?_, ?_⟩
  · unfold programTestPolys
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨k, B⟩, hB_mem, rfl⟩))))
  · unfold programTestPolys
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨⟨k, B⟩, hB_mem,
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩))))
  · unfold programTestPolys
    refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨⟨k, B⟩, hB_mem,
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)))
  · have hl_range : l ∈ Finset.range (r + 2) := Finset.mem_range.mpr (by omega)
    have hT_mem : (⟨l, T⟩ : Σ m, Block I J m) ∈
        ((Finset.range (r + 2)).biUnion fun m =>
          (Finset.univ : Finset (Block I J m)).image (fun B' => (⟨m, B'⟩ : Σ m, Block I J m))).filter
          (fun p => P.den p.2 ≠ 0) := by
      rw [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨⟨l, hl_range, Finset.mem_image.mpr ⟨T, Finset.mem_univ _, rfl⟩⟩, hT⟩
    unfold programTestPolys
    exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨⟨k, B⟩, hB_mem,
        Finset.mem_image.mpr ⟨⟨l, T⟩, hT_mem, rfl⟩⟩))
  · unfold programTestPolys
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨k, B⟩, hB_mem, rfl⟩)

private theorem test_nonneg_propagate {polys : Finset ℤ[X]} {α β : ℝ}
    (hdisj : Disjoint (Set.Ioo α β) (rootSet polys : Set ℝ))
    {q : ℤ[X]} (hq : q ∈ polys) {t₀ t : ℝ} (ht₀ : t₀ ∈ Set.Ioo α β) (ht : t ∈ Set.Ioo α β)
    (hnn : 0 ≤ atReal t₀ q) : 0 ≤ atReal t q := by
  by_cases hzero : q = 0
  · simp [hzero]
  · rcases constant_sign_on_Ioo hdisj hq hzero with hpos | hneg
    · exact (hpos t ht).le
    · exfalso
      linarith [hneg t₀ ht₀, hnn]

private theorem test_zero_propagate {polys : Finset ℤ[X]} {α β : ℝ}
    (hdisj : Disjoint (Set.Ioo α β) (rootSet polys : Set ℝ))
    {q : ℤ[X]} (hq : q ∈ polys) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo α β)
    (hz : atReal t₀ q = 0) : q = 0 := by
  by_contra hzero
  have hmem : t₀ ∈ (rootSet polys : Set ℝ) := mem_rootSet_of_eval_zero hq hzero hz
  exact Set.disjoint_left.mp hdisj ht₀ hmem

theorem optimal_block_on_interval {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {r d b : ℕ} (P : Program I J) (he : P.Estimates r d b)
    (hb : ∃ M : ℝ, ∀ t x, P.Feasible (atReal t) x → ∀ j, x j ≤ M)
    {polys : Finset ℤ[X]} (hsub : programTestPolys P r ⊆ polys)
    {α β : ℝ} (hdisj : Disjoint (Set.Ioo α β) (rootSet polys : Set ℝ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ioo α β) {x₀ : J → ℝ} (hx₀ : P.Feasible (atReal t₀) x₀) :
    ∃ (k : ℕ) (_ : k ≤ r + 1) (B : Block I J k),
      P.Bounds B (r + 1) d b ∧
      (∀ t ∈ Set.Ioo α β,
        atReal t (P.den B) ≠ 0 ∧
        P.Pass B (atReal t) ∧
        (∃ xB, P.BasicFeasible B (atReal t) xB ∧
          P.Feasible (atReal t) (Program.extend B xB) ∧
          (atReal t ∘ P.objective B) ⬝ᵥ xB = atReal t (P.value B) / atReal t (P.den B)) ∧
        (∀ x, P.Feasible (atReal t) x →
          (atReal t ∘ P.cost) ⬝ᵥ x ≤ atReal t (P.value B) / atReal t (P.den B))) ∧
      (∀ t₁ ∈ Set.Ioo α β,
        (∀ᶠ x in 𝓝 t₁, atReal t₁ (P.value B) / atReal t₁ (P.den B) ≤
          atReal x (P.value B) / atReal x (P.den B)) →
        critical (P.value B) (P.den B) = 0) := by
  obtain ⟨M, hM⟩ := hb
  obtain ⟨k, hk, B, xB, hbf, hden₀, hbd, hmax₀, _⟩ :=
    exists_optimal_block_of_estimates P (atReal t₀) he ⟨M, hM t₀⟩ hx₀
  have hneB : P.den B ≠ 0 := fun h0 => hden₀ (by simp [h0])
  have hpass₀ : P.Pass B (atReal t₀) := (P.pass_iff B (atReal t₀) hden₀).mpr ⟨xB, hbf⟩
  have hmemB := mem_valid_of_block P hk B hneB
  refine ⟨k, hk, B, hbd, fun t ht => ?_, fun t₁ ht₁ hmin => ?_⟩
  · have hden_t : atReal t (P.den B) ≠ 0 := by
      intro hz
      exact Set.disjoint_left.mp hdisj ht (mem_rootSet_of_eval_zero (hsub hmemB.1) hneB hz)
    have hpass_t : P.Pass B (atReal t) := by
      refine ⟨fun j => test_nonneg_propagate hdisj (hsub (hmemB.2.1 j)) ht₀ ht (hpass₀.1 j),
        fun i => ?_⟩
      have hzero_poly := test_zero_propagate hdisj (hsub (hmemB.2.2.1 i)) ht₀ (hpass₀.2 i)
      simp [hzero_poly]
    obtain ⟨xBt, hbf_t⟩ := (P.pass_iff B (atReal t) hden_t).mp hpass_t
    refine ⟨hden_t, hpass_t, ⟨xBt, hbf_t, (hbf_t.extend).1, P.basic_value B (atReal t) hden_t hbf_t⟩, ?_⟩
    intro x hx
    obtain ⟨l, hl, T, yT, hbfT, hdenT_t, _, hmax_t, hval_t⟩ :=
      exists_optimal_block_of_estimates P (atReal t) he ⟨M, hM t⟩ hx
    have hneT : P.den T ≠ 0 := fun h0 => hdenT_t (by simp [h0])
    have hpassT_t : P.Pass T (atReal t) := (P.pass_iff T (atReal t) hdenT_t).mpr ⟨yT, hbfT⟩
    have hmemT := mem_valid_of_block P hl T hneT
    have hdenT_₀ : atReal t₀ (P.den T) ≠ 0 := by
      intro hz
      exact Set.disjoint_left.mp hdisj ht₀ (mem_rootSet_of_eval_zero (hsub hmemT.1) hneT hz)
    have hpassT_₀ : P.Pass T (atReal t₀) := by
      refine ⟨fun j => test_nonneg_propagate hdisj (hsub (hmemT.2.1 j)) ht ht₀ (hpassT_t.1 j),
        fun i => ?_⟩
      have hzero_poly := test_zero_propagate hdisj (hsub (hmemT.2.2.1 i)) ht (hpassT_t.2 i)
      simp [hzero_poly]
    obtain ⟨yT₀, hbfT₀⟩ := (P.pass_iff T (atReal t₀) hdenT_₀).mp hpassT_₀
    have hle₀ : atReal t₀ (P.value T) / atReal t₀ (P.den T) ≤
        atReal t₀ (P.value B) / atReal t₀ (P.den B) := by
      rw [← P.basic_value T (atReal t₀) hdenT_₀ hbfT₀, ← (hbfT₀.extend).2]
      exact hmax₀ _ (hbfT₀.extend).1
    have hcmp₀ : 0 ≤ atReal t₀ (P.comparison B T) := by
      rw [← P.comparison_iff B (atReal t₀) T hden₀ hdenT_₀ hbf hbfT₀,
        P.basic_value T (atReal t₀) hdenT_₀ hbfT₀, P.basic_value B (atReal t₀) hden₀ hbf]
      exact hle₀
    have hcmp_t : 0 ≤ atReal t (P.comparison B T) :=
      test_nonneg_propagate hdisj (hsub (hmemB.2.2.2.1 hl T hneT)) ht₀ ht hcmp₀
    have hle_t : atReal t (P.value T) / atReal t (P.den T) ≤
        atReal t (P.value B) / atReal t (P.den B) := by
      rw [← P.basic_value T (atReal t) hdenT_t hbfT, ← P.basic_value B (atReal t) hden_t hbf_t,
        P.comparison_iff B (atReal t) T hden_t hdenT_t hbf_t hbfT]
      exact hcmp_t
    exact (hmax_t x hx).trans hle_t
  · have hden_t₁ : atReal t₁ (P.den B) ≠ 0 := by
      intro hz
      exact Set.disjoint_left.mp hdisj ht₁ (mem_rootSet_of_eval_zero (hsub hmemB.1) hneB hz)
    have hcrit := critical_of_local_min (P.value B) (P.den B) t₁ hden_t₁ hmin
    exact test_zero_propagate hdisj (hsub hmemB.2.2.2.2) ht₁ hcrit

theorem lemma25_piecewise_rational {K : Matrix (Fin s) (Fin s) ℚ[X]} {h : ℚ[X]}
    {c : ℚ} {U : Matrix (Fin s) (Fin s) ℤ[X]} {a : ℤ[X]}
    (p : Normalization K h c U a d H) (v : Fin s → ℤ) {w₁ w₂ : ℕ}
    (he_phi : (phiLP (Q U a) v).Estimates r d w₁)
    (he_eta : (etaLP (Q U a)).Estimates r d w₂) :
    let polys := programTestPolys (phiLP (Q U a) v) r ∪ programTestPolys (etaLP (Q U a)) r
    let Z : Finset ℝ := rootSet polys
    (∀ t ∈ Set.Icc (0 : ℝ) 1, (feasibleSet (realQ (Rat.castHom ℝ) K h) t).Nonempty →
      (∃ (k₁ : ℕ) (_ : k₁ ≤ r + 1) (B₁ : Block (Option (Fin s)) (Fin s) k₁),
        (phiLP (Q U a) v).Bounds B₁ (r + 1) d w₁ ∧
        atReal t ((phiLP (Q U a) v).den B₁) ≠ 0 ∧
        (phiLP (Q U a) v).Pass B₁ (atReal t) ∧
        phi (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) t =
          atReal t ((phiLP (Q U a) v).value B₁) / atReal t ((phiLP (Q U a) v).den B₁)) ∧
      (∃ (k₂ : ℕ) (_ : k₂ ≤ r + 1) (B₂ : Block (Option (Fin s)) (Option (Fin s)) k₂),
        (etaLP (Q U a)).Bounds B₂ (r + 1) d w₂ ∧
        atReal t ((etaLP (Q U a)).den B₂) ≠ 0 ∧
        (etaLP (Q U a)).Pass B₂ (atReal t) ∧
        eta (realQ (Rat.castHom ℝ) K h) t =
          atReal t ((etaLP (Q U a)).value B₂) / atReal t ((etaLP (Q U a)).den B₂))) ∧
    (∀ (α β : ℝ), Disjoint (Set.Ioo α β) (Z : Set ℝ) →
      ∀ t₀ ∈ Set.Ioo α β, (feasibleSet (realQ (Rat.castHom ℝ) K h) t₀).Nonempty →
      (∃ (k₁ : ℕ) (_ : k₁ ≤ r + 1) (B₁ : Block (Option (Fin s)) (Fin s) k₁),
        (phiLP (Q U a) v).Bounds B₁ (r + 1) d w₁ ∧
        (∀ t ∈ Set.Ioo α β,
          atReal t ((phiLP (Q U a) v).den B₁) ≠ 0 ∧
          (phiLP (Q U a) v).Pass B₁ (atReal t) ∧
          phi (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) t =
            atReal t ((phiLP (Q U a) v).value B₁) / atReal t ((phiLP (Q U a) v).den B₁)) ∧
        (∀ t₁ ∈ Set.Ioo α β,
          (∀ᶠ x in 𝓝 t₁, phi (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) t₁ ≤
            phi (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) x) →
          critical ((phiLP (Q U a) v).value B₁) ((phiLP (Q U a) v).den B₁) = 0)) ∧
      (∃ (k₂ : ℕ) (_ : k₂ ≤ r + 1) (B₂ : Block (Option (Fin s)) (Option (Fin s)) k₂),
        (etaLP (Q U a)).Bounds B₂ (r + 1) d w₂ ∧
        (∀ t ∈ Set.Ioo α β,
          atReal t ((etaLP (Q U a)).den B₂) ≠ 0 ∧
          (etaLP (Q U a)).Pass B₂ (atReal t) ∧
          eta (realQ (Rat.castHom ℝ) K h) t =
            atReal t ((etaLP (Q U a)).value B₂) / atReal t ((etaLP (Q U a)).den B₂)) ∧
        (∀ t₁ ∈ Set.Ioo α β,
          (∀ᶠ x in 𝓝 t₁, eta (realQ (Rat.castHom ℝ) K h) t₁ ≤
            eta (realQ (Rat.castHom ℝ) K h) x) →
          critical ((etaLP (Q U a)).value B₂) ((etaLP (Q U a)).den B₂) = 0))) := by
  intro polys Z
  constructor
  · intro t _ hne
    obtain ⟨k₁, hk₁, B₁, xB₁, hbf₁, hden₁, hbd₁, hphi⟩ := phi_optimal_block p v he_phi t hne
    obtain ⟨k₂, hk₂, B₂, yB₂, hbf₂, hden₂, hbd₂, heta⟩ := eta_optimal_block p he_eta t hne
    exact ⟨⟨k₁, hk₁, B₁, hbd₁, hden₁, ((phiLP (Q U a) v).pass_iff B₁ (atReal t) hden₁).mpr ⟨xB₁, hbf₁⟩, hphi⟩,
      ⟨k₂, hk₂, B₂, hbd₂, hden₂, ((etaLP (Q U a)).pass_iff B₂ (atReal t) hden₂).mpr ⟨yB₂, hbf₂⟩, heta⟩⟩
  · intro α β hdisj t₀ ht₀ ⟨x₀, hx₀⟩
    have hx₀_phi : (phiLP (Q U a) v).Feasible (atReal t₀) x₀ :=
      (phiLP_feasible_iff p v t₀ x₀).mpr hx₀
    have hx₀_zero : (phiLP (Q U a) 0).Feasible (atReal t₀) x₀ :=
      (phiLP_feasible_iff p 0 t₀ x₀).mpr hx₀
    obtain ⟨y₀, hy₀, _, _⟩ :=
      eta_represent (Q U a) (atReal t₀) x₀ 0 le_rfl hx₀_zero (fun j => hx₀.1 j)
    obtain ⟨k₁, hk₁, B₁, hbd₁, hspec₁, hcrit₁⟩ :=
      optimal_block_on_interval (phiLP (Q U a) v) he_phi
        ⟨1, fun t => phiLP_bounded (Q U a) v (atReal t)⟩
        Finset.subset_union_left hdisj ht₀ hx₀_phi
    obtain ⟨k₂, hk₂, B₂, hbd₂, hspec₂, hcrit₂⟩ :=
      optimal_block_on_interval (etaLP (Q U a)) he_eta
        ⟨1, fun t => etaLP_bounded (Q U a) (atReal t)⟩
        Finset.subset_union_right hdisj ht₀ hy₀
    refine ⟨⟨k₁, hk₁, B₁, hbd₁, fun t ht => ?_, fun t₁ ht₁ hmin => ?_⟩,
      ⟨k₂, hk₂, B₂, hbd₂, fun t ht => ?_, fun t₁ ht₁ hmin => ?_⟩⟩
    · obtain ⟨hden, hpass, ⟨xB, hbf, hfeas, hext⟩, hmax⟩ := hspec₁ t ht
      have hne_t : (feasibleSet (realQ (Rat.castHom ℝ) K h) t).Nonempty :=
        ⟨_, (phiLP_feasible_iff p v t _).mp hfeas⟩
      have hphi_eq : phi (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) t =
          atReal t ((phiLP (Q U a) v).value B₁) / atReal t ((phiLP (Q U a) v).den B₁) := by
        obtain ⟨y, hy, hphi_y, _⟩ := phi_max (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) hne_t
        apply le_antisymm
        · rw [← hphi_y, ← phi_cost_eq (Q U a) v t]
          exact hmax y ((phiLP_feasible_iff p v t y).mpr hy)
        · have hmem := (phiLP_feasible_iff p v t _).mp hfeas
          have hdot : (fun j => (v j : ℝ)) ⬝ᵥ Program.extend B₁ xB =
              atReal t ((phiLP (Q U a) v).value B₁) / atReal t ((phiLP (Q U a) v).den B₁) := by
            rw [← phi_cost_eq (Q U a) v t, (hbf.extend).2, hext]
          rw [← hdot]
          exact le_phi _ _ hmem
      exact ⟨hden, hpass, hphi_eq⟩
    · have hIoo : Set.Ioo α β ∈ 𝓝 t₁ := isOpen_Ioo.mem_nhds ht₁
      apply hcrit₁ t₁ ht₁
      filter_upwards [hIoo, hmin] with x hx_mem hx_le
      have hphi_t₁ : phi (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) t₁ =
          atReal t₁ ((phiLP (Q U a) v).value B₁) / atReal t₁ ((phiLP (Q U a) v).den B₁) := by
        obtain ⟨_, _, ⟨xB, hbf, hfeas, hext⟩, hmax⟩ := hspec₁ t₁ ht₁
        have hne_t₁ : (feasibleSet (realQ (Rat.castHom ℝ) K h) t₁).Nonempty :=
          ⟨_, (phiLP_feasible_iff p v t₁ _).mp hfeas⟩
        obtain ⟨y, hy, hphi_y, _⟩ := phi_max (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) hne_t₁
        apply le_antisymm
        · rw [← hphi_y, ← phi_cost_eq (Q U a) v t₁]
          exact hmax y ((phiLP_feasible_iff p v t₁ y).mpr hy)
        · rw [← hext, ← (hbf.extend).2, phi_cost_eq]
          exact le_phi _ _ ((phiLP_feasible_iff p v t₁ _).mp hfeas)
      have hphi_x : phi (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) x =
          atReal x ((phiLP (Q U a) v).value B₁) / atReal x ((phiLP (Q U a) v).den B₁) := by
        obtain ⟨_, _, ⟨xB, hbf, hfeas, hext⟩, hmax⟩ := hspec₁ x hx_mem
        have hne_x : (feasibleSet (realQ (Rat.castHom ℝ) K h) x).Nonempty :=
          ⟨_, (phiLP_feasible_iff p v x _).mp hfeas⟩
        obtain ⟨y, hy, hphi_y, _⟩ := phi_max (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) hne_x
        apply le_antisymm
        · rw [← hphi_y, ← phi_cost_eq (Q U a) v x]
          exact hmax y ((phiLP_feasible_iff p v x y).mpr hy)
        · rw [← hext, ← (hbf.extend).2, phi_cost_eq]
          exact le_phi _ _ ((phiLP_feasible_iff p v x _).mp hfeas)
      rwa [← hphi_t₁, ← hphi_x]
    · obtain ⟨hden, hpass, ⟨yB, hbf, hfeas, hext⟩, hmax⟩ := hspec₂ t ht
      obtain ⟨hphi_feas, hnn, hshift⟩ := (eta_feasible (Q U a) (atReal t) _).mp hfeas
      have hmem : shifted (Program.extend B₂ yB) ∈ feasibleSet (realQ (Rat.castHom ℝ) K h) t :=
        (phiLP_feasible_iff p 0 t _).mp hphi_feas
      have hval_eq : (Program.extend B₂ yB) none =
          atReal t ((etaLP (Q U a)).value B₂) / atReal t ((etaLP (Q U a)).den B₂) := by
        rw [← eta_value (Q U a) (atReal t) (Program.extend B₂ yB), (hbf.extend).2, hext]
      let S_eta : Set ℝ :=
        { z : ℝ | ∃ w ∈ feasibleSet (realQ (Rat.castHom ℝ) K h) t, ∀ j, z ≤ w j }
      have hin : (Program.extend B₂ yB) none ∈ S_eta := ⟨_, hmem, hshift⟩
      have hbdd : BddAbove S_eta := by
        refine ⟨1, ?_⟩
        rintro z ⟨w, hw, hle⟩
        cases s with
        | zero =>
          exfalso
          have hsum := hw.2.2
          simp at hsum
        | succ m =>
          exact (hle 0).trans ((Finset.single_le_sum (fun l _ => hw.1 l)
            (Finset.mem_univ (0 : Fin (m + 1)))).trans_eq hw.2.2)
      have heta_eq : eta (realQ (Rat.castHom ℝ) K h) t =
          atReal t ((etaLP (Q U a)).value B₂) / atReal t ((etaLP (Q U a)).den B₂) := by
        apply le_antisymm
        · apply csSup_le ⟨_, hin⟩
          rintro z ⟨w, hw, hle⟩
          by_cases hz : 0 ≤ z
          · have hw' : (phiLP (Q U a) 0).Feasible (atReal t) w :=
              (phiLP_feasible_iff p 0 t w).mpr hw
            obtain ⟨y, hy, _, hy_val⟩ := eta_represent (Q U a) (atReal t) w z hz hw' hle
            rw [← hy_val]
            exact hmax y hy
          · push Not at hz
            exact hz.le.trans (hnn.trans hval_eq.le)
        · rw [← hval_eq]
          exact le_csSup hbdd hin
      exact ⟨hden, hpass, heta_eq⟩
    · have hIoo : Set.Ioo α β ∈ 𝓝 t₁ := isOpen_Ioo.mem_nhds ht₁
      apply hcrit₂ t₁ ht₁
      have heta_eq_on (x : ℝ) (hx_mem : x ∈ Set.Ioo α β) :
          eta (realQ (Rat.castHom ℝ) K h) x =
            atReal x ((etaLP (Q U a)).value B₂) / atReal x ((etaLP (Q U a)).den B₂) := by
        obtain ⟨_, _, ⟨yB, hbf, hfeas, hext⟩, hmax⟩ := hspec₂ x hx_mem
        obtain ⟨hphi_feas, hnn, hshift⟩ := (eta_feasible (Q U a) (atReal x) _).mp hfeas
        have hmem : shifted (Program.extend B₂ yB) ∈ feasibleSet (realQ (Rat.castHom ℝ) K h) x :=
          (phiLP_feasible_iff p 0 x _).mp hphi_feas
        have hval_eq : (Program.extend B₂ yB) none =
            atReal x ((etaLP (Q U a)).value B₂) / atReal x ((etaLP (Q U a)).den B₂) := by
          rw [← eta_value (Q U a) (atReal x) (Program.extend B₂ yB), (hbf.extend).2, hext]
        let S_eta : Set ℝ :=
          { z : ℝ | ∃ w ∈ feasibleSet (realQ (Rat.castHom ℝ) K h) x, ∀ j, z ≤ w j }
        have hin : (Program.extend B₂ yB) none ∈ S_eta := ⟨_, hmem, hshift⟩
        have hbdd : BddAbove S_eta := by
          refine ⟨1, ?_⟩
          rintro z ⟨w, hw, hle⟩
          cases s with
          | zero =>
            exfalso
            have hsum := hw.2.2
            simp at hsum
          | succ m =>
            exact (hle 0).trans ((Finset.single_le_sum (fun l _ => hw.1 l)
              (Finset.mem_univ (0 : Fin (m + 1)))).trans_eq hw.2.2)
        apply le_antisymm
        · apply csSup_le ⟨_, hin⟩
          rintro z ⟨w, hw, hle⟩
          by_cases hz : 0 ≤ z
          · have hw' : (phiLP (Q U a) 0).Feasible (atReal x) w :=
              (phiLP_feasible_iff p 0 x w).mpr hw
            obtain ⟨y, hy, _, hy_val⟩ := eta_represent (Q U a) (atReal x) w z hz hw' hle
            rw [← hy_val]
            exact hmax y hy
          · push Not at hz
            exact hz.le.trans (hnn.trans hval_eq.le)
        · rw [← hval_eq]
          exact le_csSup hbdd hin
      filter_upwards [hIoo, hmin] with x hx_mem hx_le
      rwa [← heta_eq_on t₁ ht₁, ← heta_eq_on x hx_mem]

end PiecewiseRational

section EndpointStability

theorem endpoint_sign_stability_zero {q : ℤ[X]} {D H : ℕ}
    (hq : q ≠ 0) (hs : Size q D H) (hH : 1 ≤ H) :
    let a := q.natTrailingDegree
    ∀ t : ℝ, 0 < t → t ≤ (2 * (D + 1) * H : ℝ)⁻¹ →
      atReal t q ≠ 0 ∧
      (0 < atReal t q ↔ 0 < q.coeff a) ∧
      (atReal t q < 0 ↔ q.coeff a < 0) ∧
      (1 / 2 : ℝ) * |(q.coeff a : ℝ)| * t ^ a ≤ |atReal t q| ∧
      (1 / 2 : ℝ) * t ^ D ≤ |atReal t q| := by
  intro a t ht_pos ht_le
  have hca_ne : q.coeff a ≠ 0 := Polynomial.coeff_natTrailingDegree_ne_zero.mpr hq
  have ha_le_deg : a ≤ q.natDegree := Polynomial.natTrailingDegree_le_natDegree (p := q)
  have ha_le_D : a ≤ D := ha_le_deg.trans hs.degree
  have hH_pos : (0 : ℝ) < H := by exact_mod_cast hH
  have hden_pos : (0 : ℝ) < 2 * (D + 1) * H := by positivity
  have hden_ge2 : (2 : ℝ) ≤ 2 * (D + 1) * H := by
    have hD1 : (1 : ℝ) ≤ D + 1 := by exact_mod_cast Nat.le_add_left 1 D
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    nlinarith
  have ht_le_one : t ≤ 1 := ht_le.trans ((inv_le_one_of_one_le₀ (by linarith)).trans le_rfl)
  have hreal_deg : (realPoly q).natDegree ≤ D := by
    have h1 : (realPoly q).natDegree ≤ (liftQ q).natDegree := Polynomial.natDegree_map_le
    have h2 : (liftQ q).natDegree ≤ q.natDegree := Polynomial.natDegree_map_le
    exact (h1.trans h2).trans hs.degree
  have heval : atReal t q =
      (q.coeff a : ℝ) * t ^ a +
        ∑ k ∈ Finset.Ico (a + 1) (D + 1), (q.coeff k : ℝ) * t ^ k := by
    rw [atReal_eq_eval, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hreal_deg)]
    have hsplit : Finset.range (D + 1) = Finset.range a ∪ Finset.Ico a (D + 1) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      omega
    have hdisj : Disjoint (Finset.range a) (Finset.Ico a (D + 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      rw [Finset.mem_range] at hk1
      rw [Finset.mem_Ico] at hk2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hhead : ∑ k ∈ Finset.range a, (realPoly q).coeff k * t ^ k = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hzk : q.coeff k = 0 :=
        Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (Finset.mem_range.mp hk)
      have hrk : (realPoly q).coeff k = (q.coeff k : ℝ) := by
        simp [realPoly, Polynomial.coeff_map, liftQ]
      rw [hrk, hzk, Int.cast_zero, zero_mul]
    rw [hhead, zero_add, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.lt_succ_of_le ha_le_D),
      Finset.sum_insert (by simp)]
    have hr_coeff (k : ℕ) : (realPoly q).coeff k = (q.coeff k : ℝ) := by
      simp [realPoly, Polynomial.coeff_map, liftQ]
    simp_rw [hr_coeff]
  let tail : ℝ := ∑ k ∈ Finset.Ico (a + 1) (D + 1), (q.coeff k : ℝ) * t ^ k
  have htail_bound : |tail| ≤ (1 / 2 : ℝ) * t ^ a := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hterm : ∀ k ∈ Finset.Ico (a + 1) (D + 1),
        |(q.coeff k : ℝ) * t ^ k| ≤ t ^ a / (2 * (D + 1)) := by
      intro k hk
      have hk_gt : a + 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hcoeff : |(q.coeff k : ℝ)| ≤ H := by
        exact_mod_cast hs.height k
      have hpow : t ^ k ≤ t ^ a * (2 * (D + 1) * H : ℝ)⁻¹ := by
        have hka : k = a + (k - a) := by omega
        rw [hka, pow_add]
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg ht_pos.le _)
        have hsub : 1 ≤ k - a := by omega
        exact (pow_le_pow_of_le_one ht_pos.le ht_le_one hsub).trans (by simpa using ht_le)
      rw [abs_mul, abs_of_nonneg (pow_nonneg ht_pos.le k)]
      calc
        |(q.coeff k : ℝ)| * t ^ k
            ≤ H * (t ^ a * (2 * (D + 1) * H : ℝ)⁻¹) :=
          mul_le_mul hcoeff hpow (pow_nonneg ht_pos.le k) hH_pos.le
        _ = t ^ a / (2 * (D + 1)) := by
          field_simp [hH_pos.ne']
    apply (Finset.sum_le_sum hterm).trans
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico]
    have hcard : ((D + 1 - (a + 1) : ℕ) : ℝ) ≤ (D + 1 : ℕ) := by
      exact_mod_cast Nat.sub_le (D + 1) (a + 1)
    have hD1_pos : (0 : ℝ) < D + 1 := by positivity
    calc
      ((D + 1 - (a + 1) : ℕ) : ℝ) * (t ^ a / (2 * (D + 1)))
          ≤ (D + 1 : ℕ) * (t ^ a / (2 * (D + 1))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (1 / 2 : ℝ) * t ^ a := by
        have hD1_cast : ((D + 1 : ℕ) : ℝ) = (D : ℝ) + 1 := by push_cast; rfl
        rw [hD1_cast]
        field_simp [hD1_pos.ne']
  have hca_abs_ge1 : (1 : ℝ) ≤ |(q.coeff a : ℝ)| := by
    have h1 : (1 : ℤ) ≤ |q.coeff a| := Int.one_le_abs hca_ne
    exact_mod_cast h1
  have htail_ca : |tail| ≤ (1 / 2 : ℝ) * |(q.coeff a : ℝ)| * t ^ a := by
    calc
      |tail| ≤ (1 / 2 : ℝ) * t ^ a := htail_bound
      _ = (1 / 2 : ℝ) * 1 * t ^ a := by ring
      _ ≤ (1 / 2 : ℝ) * |(q.coeff a : ℝ)| * t ^ a := by
        gcongr
  have hpow_pos : 0 < t ^ a := pow_pos ht_pos a
  have hhalf_pos : 0 < (1 / 2 : ℝ) * |(q.coeff a : ℝ)| * t ^ a := by positivity
  have hmain_abs : (1 / 2 : ℝ) * |(q.coeff a : ℝ)| * t ^ a ≤ |atReal t q| := by
    rw [heval]
    have htri := abs_sub_abs_le_abs_sub ((q.coeff a : ℝ) * t ^ a) (-tail)
    rw [sub_neg_eq_add, abs_neg] at htri
    have hlead : |((q.coeff a : ℝ) * t ^ a)| = |(q.coeff a : ℝ)| * t ^ a := by
      rw [abs_mul, abs_of_nonneg hpow_pos.le]
    rw [hlead] at htri
    change |(q.coeff a : ℝ)| * t ^ a - |tail| ≤ |(q.coeff a : ℝ) * t ^ a + tail| at htri
    linarith [htri, htail_ca]
  have hD_abs : (1 / 2 : ℝ) * t ^ D ≤ |atReal t q| := by
    have hpow : t ^ D ≤ t ^ a := pow_le_pow_of_le_one ht_pos.le ht_le_one ha_le_D
    calc
      (1 / 2 : ℝ) * t ^ D ≤ (1 / 2 : ℝ) * t ^ a := by gcongr
      _ = (1 / 2 : ℝ) * 1 * t ^ a := by ring
      _ ≤ (1 / 2 : ℝ) * |(q.coeff a : ℝ)| * t ^ a := by gcongr
      _ ≤ |atReal t q| := hmain_abs
  have hne_t : atReal t q ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hD_abs
    have hpD : 0 < (1 / 2 : ℝ) * t ^ D := by positivity
    linarith
  have hpos_iff : 0 < atReal t q ↔ 0 < q.coeff a := by
    constructor
    · intro hpos
      by_contra hnot
      have hlt : q.coeff a < 0 := lt_of_le_of_ne (not_lt.mp hnot) hca_ne
      have hca_r : (q.coeff a : ℝ) < 0 := by exact_mod_cast hlt
      have habs : |(q.coeff a : ℝ)| = -(q.coeff a : ℝ) := abs_of_neg hca_r
      have hle_neg : atReal t q ≤ -(1 / 2 : ℝ) * |(q.coeff a : ℝ)| * t ^ a := by
        rw [heval]
        have htail_le : tail ≤ |tail| := le_abs_self tail
        dsimp only [tail] at htail_le htail_ca
        have hca_eq : (1 / 2 : ℝ) * |(q.coeff a : ℝ)| * t ^ a =
            -(1 / 2 : ℝ) * ((q.coeff a : ℝ) * t ^ a) := by
          rw [habs]; ring
        have hca_eq2 : -(1 / 2 : ℝ) * |(q.coeff a : ℝ)| * t ^ a =
            (1 / 2 : ℝ) * ((q.coeff a : ℝ) * t ^ a) := by
          rw [habs]; ring
        rw [hca_eq] at htail_ca
        rw [hca_eq2]
        linarith
      linarith
    · intro hpos
      have hca_r : (0 : ℝ) < q.coeff a := by exact_mod_cast hpos
      have habs : |(q.coeff a : ℝ)| = (q.coeff a : ℝ) := abs_of_pos hca_r
      have hge_pos : (1 / 2 : ℝ) * |(q.coeff a : ℝ)| * t ^ a ≤ atReal t q := by
        rw [heval]
        have htail_ge : -|tail| ≤ tail := neg_abs_le tail
        dsimp only [tail] at htail_ge htail_ca
        rw [habs] at htail_ca ⊢
        linarith
      linarith
  have hneg_iff : atReal t q < 0 ↔ q.coeff a < 0 := by
    rw [← not_iff_not]
    push Not
    constructor
    · intro hge
      have hgt : 0 < atReal t q := lt_of_le_of_ne hge hne_t.symm
      exact (hpos_iff.mp hgt).le
    · intro hge
      have hgt : 0 < q.coeff a := lt_of_le_of_ne hge hca_ne.symm
      exact (hpos_iff.mpr hgt).le
  exact ⟨hne_t, hpos_iff, hneg_iff, hmain_abs, hD_abs⟩

private theorem height_mul_one_sub_X {p : ℤ[X]} {B : ℕ} (hp : Height p B) :
    Height (p * (C 1 - X)) (2 * B) := by
  intro k
  have hsub : p * (C 1 - X) = p - p * X := by
    rw [mul_sub, map_one, mul_one]
  rw [hsub, coeff_sub]
  cases k with
  | zero =>
    rw [coeff_mul_X_zero, sub_zero]
    exact (hp 0).trans (by exact_mod_cast Nat.le_mul_of_pos_left B (by decide))
  | succ k =>
    rw [coeff_mul_X]
    have h1 := hp (k + 1)
    have h2 := hp k
    have htri := abs_sub (p.coeff (k + 1)) (p.coeff k)
    have h2B : ((2 * B : ℕ) : ℤ) = (B : ℤ) + (B : ℤ) := by push_cast; ring
    linarith

private theorem size_one_sub_X_pow (k : ℕ) : Size ((C (1 : ℤ) - X) ^ k) k (2 ^ k) := by
  induction k with
  | zero =>
    simpa using Size.one 0 (by decide)
  | succ k ih =>
    rw [pow_succ]
    refine ⟨?_, ?_⟩
    · have h1 : (C (1 : ℤ) - X).natDegree ≤ 1 := by
        apply (natDegree_sub_le _ _).trans
        exact max_le (by simp) (by simp)
      exact natDegree_mul_le.trans (Nat.add_le_add ih.degree h1)
    · rw [pow_succ, mul_comm (2 ^ k) 2]
      exact height_mul_one_sub_X ih.height

private theorem size_comp_one_sub_X {q : ℤ[X]} {D H : ℕ} (hs : Size q D H) :
    Size (q.comp (C 1 - X)) D ((D + 1) * H * 2 ^ D) := by
  have heq : q.comp (C 1 - X) =
      ∑ k ∈ Finset.range (D + 1), C (q.coeff k) * (C 1 - X) ^ k := by
    rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def]
    refine Finset.sum_subset (fun k hk => Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((Polynomial.le_natDegree_of_mem_supp k hk).trans hs.degree))) ?_
    intro k _ hk
    simp [Polynomial.notMem_support_iff.mp hk]
  rw [heq]
  refine ⟨?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro k hk
    have hk_le : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (natDegree_C_mul_le _ _).trans ((size_one_sub_X_pow k).degree.trans hk_le)
  · intro m
    rw [finsetSum_coeff]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hterm : ∀ k ∈ Finset.range (D + 1),
        |((C (q.coeff k) * (C (1 : ℤ) - X) ^ k).coeff m)| ≤ ((H : ℤ) * (2 ^ D : ℕ)) := by
      intro k hk
      have hk_le : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [coeff_C_mul, abs_mul]
      have h1 : |q.coeff k| ≤ (H : ℤ) := hs.height k
      have h2 : |((C (1 : ℤ) - X) ^ k).coeff m| ≤ ((2 ^ D : ℕ) : ℤ) := by
        exact (size_one_sub_X_pow k).height.mono (Nat.pow_le_pow_right (by decide) hk_le) m
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    apply (Finset.sum_le_sum hterm).trans
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring_nf
    exact le_rfl

theorem endpoint_sign_stability_one {q : ℤ[X]} {D H : ℕ}
    (hq : q ≠ 0) (hs : Size q D H) (hH : 1 ≤ H) :
    let q₁ := q.comp (C 1 - X)
    let H₁ := (D + 1) * H * 2 ^ D
    let a := q₁.natTrailingDegree
    q₁ ≠ 0 ∧
    ∀ t : ℝ, 1 - (2 * (D + 1) * H₁ : ℝ)⁻¹ ≤ t → t < 1 →
      atReal t q ≠ 0 ∧
      (0 < atReal t q ↔ 0 < q₁.coeff a) ∧
      (atReal t q < 0 ↔ q₁.coeff a < 0) ∧
      (1 / 2 : ℝ) * |(q₁.coeff a : ℝ)| * (1 - t) ^ a ≤ |atReal t q| ∧
      (1 / 2 : ℝ) * (1 - t) ^ D ≤ |atReal t q| := by
  intro q₁ H₁ a
  have hq₁_ne : q₁ ≠ 0 := by
    intro h0
    apply hq
    have hcomp : q₁.comp (C 1 - X) = q := by
      dsimp only [q₁]
      rw [Polynomial.comp_assoc]
      have hinv : (C (1 : ℤ) - X).comp (C 1 - X) = X := by
        simp [Polynomial.sub_comp, Polynomial.X_comp]
      rw [hinv, Polynomial.comp_X]
    rw [h0, Polynomial.zero_comp] at hcomp
    exact hcomp.symm
  have hs₁ : Size q₁ D H₁ := size_comp_one_sub_X hs
  have hH₁ : 1 ≤ H₁ := by
    have hD1 : 1 ≤ D + 1 := Nat.le_add_left 1 D
    have h2D : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    exact Nat.mul_pos (Nat.mul_pos hD1 hH) h2D
  refine ⟨hq₁_ne, fun t ht_lo ht_lt => ?_⟩
  have heq : atReal t q = atReal (1 - t) q₁ := by
    simp only [q₁, atReal_eq_eval, realPoly]
    have hmap : ((liftQ (q.comp (C 1 - X))).map (Rat.castHom ℝ)) =
        ((liftQ q).map (Rat.castHom ℝ)).comp (C 1 - X) := by
      simp [liftQ, Polynomial.map_comp, Polynomial.map_sub, Polynomial.map_X]
    rw [hmap, Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
    simp [sub_sub_cancel]
  rw [heq]
  exact endpoint_sign_stability_zero hq₁_ne hs₁ hH₁ (1 - t) (sub_pos.mpr ht_lt) (by linarith)

end EndpointStability

section BitBounds

theorem normalizedBits_mono {r₁ r₂ b₁ b₂ ℓ₁ ℓ₂ : ℕ}
    (hr : r₁ ≤ r₂) (hb : b₁ ≤ b₂) (hℓ : ℓ₁ ≤ ℓ₂) :
    normalizedBits r₁ b₁ ℓ₁ ≤ normalizedBits r₂ b₂ ℓ₂ := by
  unfold normalizedBits factorBits sampleBits rawBits detBits gramBits
  gcongr

theorem rowBits_mono {r₁ r₂ d₁ d₂ b₁ b₂ : ℕ}
    (hr : r₁ ≤ r₂) (hd : d₁ ≤ d₂) (hb : b₁ ≤ b₂) :
    rowBits r₁ d₁ b₁ ≤ rowBits r₂ d₂ b₂ := by
  unfold rowBits detBits
  gcongr

theorem testBits_mono {d₁ d₂ b₁ b₂ : ℕ} (hd : d₁ ≤ d₂) (hb : b₁ ≤ b₂) :
    testBits d₁ b₁ ≤ testBits d₂ b₂ := by
  unfold testBits productBits
  gcongr

theorem rowBits_affine (r d b : ℕ) :
    rowBits r d b = rowBits r d 0 + (r + 1) * b := by
  unfold rowBits detBits
  ring

theorem testBits_eq (d b : ℕ) :
    testBits d b = 5 * d + 4 + 4 * b := by
  unfold testBits productBits
  ring

theorem testBits_affine (d b : ℕ) :
    testBits d b = testBits d 0 + 4 * b := by
  rw [testBits_eq, testBits_eq]

def lemma25Constant0 (n : ℕ) : ℕ :=
  testBits (Program.boundDegree (n + 1) (2 * n))
    (rowBits (n + 1) (2 * n) (normalizedBits n 1 1 + 1))

def lemma25Constant1 (n : ℕ) : ℕ :=
  4 * (n + 2) * (1 + (2 * n + 2 + n) * (4 * n + 2))

theorem phi_rowBits_le_fixed {r n b s : ℕ} (hr : r ≤ n) :
    let m := normalizedBits r (b + 1) (s.log2 + 1)
    rowBits (r + 1) (2 * r) (m + b) ≤
      rowBits (n + 1) (2 * n) (normalizedBits n 1 1) +
        (n + 2) * (1 + (2 * n + 2 + n) * (4 * n + 2)) * (b + s.log2) := by
  intro m
  have hm_le : m ≤ normalizedBits n (b + 1) (s.log2 + 1) :=
    normalizedBits_mono hr le_rfl le_rfl
  have hm_aff : normalizedBits n (b + 1) (s.log2 + 1) =
      normalizedBits n 1 1 + ((2 * n + 2) * b + n * s.log2) * (4 * n + 2) := by
    rw [normalizedBits_affine n (b + 1) (s.log2 + 1), normalizedBits_affine n 1 1]
    ring
  have hr_le : rowBits (r + 1) (2 * r) (m + b) ≤
      rowBits (n + 1) (2 * n) (normalizedBits n (b + 1) (s.log2 + 1) + b) :=
    rowBits_mono (Nat.add_le_add_right hr 1) (Nat.mul_le_mul_left 2 hr)
      (Nat.add_le_add_right hm_le b)
  apply hr_le.trans
  rw [hm_aff, rowBits_affine, rowBits_affine (n + 1) (2 * n) (normalizedBits n 1 1)]
  have h1 : (2 * n + 2) * b + n * s.log2 ≤ (2 * n + 2 + n) * (b + s.log2) := by
    nlinarith
  have h2 : b ≤ b + s.log2 := Nat.le_add_right _ _
  have h3 : ((2 * n + 2) * b + n * s.log2) * (4 * n + 2) + b ≤
      (1 + (2 * n + 2 + n) * (4 * n + 2)) * (b + s.log2) := by
    nlinarith
  nlinarith

theorem eta_rowBits_le_fixed {r n b s : ℕ} (hr : r ≤ n) :
    let m := normalizedBits r (b + 1) (s.log2 + 1)
    rowBits (r + 1) (2 * r) (s.log2 + 1 + m) ≤
      rowBits (n + 1) (2 * n) (normalizedBits n 1 1 + 1) +
        (n + 2) * (1 + (2 * n + 2 + n) * (4 * n + 2)) * (b + s.log2) := by
  intro m
  have hm_le : m ≤ normalizedBits n (b + 1) (s.log2 + 1) :=
    normalizedBits_mono hr le_rfl le_rfl
  have hm_aff : normalizedBits n (b + 1) (s.log2 + 1) =
      normalizedBits n 1 1 + ((2 * n + 2) * b + n * s.log2) * (4 * n + 2) := by
    rw [normalizedBits_affine n (b + 1) (s.log2 + 1), normalizedBits_affine n 1 1]
    ring
  have hr_le : rowBits (r + 1) (2 * r) (s.log2 + 1 + m) ≤
      rowBits (n + 1) (2 * n) (s.log2 + 1 + normalizedBits n (b + 1) (s.log2 + 1)) :=
    rowBits_mono (Nat.add_le_add_right hr 1) (Nat.mul_le_mul_left 2 hr)
      (Nat.add_le_add_left hm_le _)
  apply hr_le.trans
  rw [hm_aff, rowBits_affine, rowBits_affine (n + 1) (2 * n) (normalizedBits n 1 1 + 1)]
  have h1 : (2 * n + 2) * b + n * s.log2 ≤ (2 * n + 2 + n) * (b + s.log2) := by
    nlinarith
  have h2 : s.log2 ≤ b + s.log2 := Nat.le_add_left _ _
  have h3 : s.log2 + ((2 * n + 2) * b + n * s.log2) * (4 * n + 2) ≤
      (1 + (2 * n + 2 + n) * (4 * n + 2)) * (b + s.log2) := by
    nlinarith
  nlinarith

theorem phi_testBits_le_fixed {r n b s : ℕ} (hr : r ≤ n) :
    let m := normalizedBits r (b + 1) (s.log2 + 1)
    testBits (Program.boundDegree (r + 1) (2 * r)) (rowBits (r + 1) (2 * r) (m + b)) ≤
      lemma25Constant0 n + lemma25Constant1 n * (b + s.log2) := by
  intro m
  have hd : Program.boundDegree (r + 1) (2 * r) ≤ Program.boundDegree (n + 1) (2 * n) := by
    unfold Program.boundDegree
    gcongr
  have htb : testBits (Program.boundDegree (r + 1) (2 * r)) (rowBits (r + 1) (2 * r) (m + b)) ≤
      testBits (Program.boundDegree (n + 1) (2 * n))
        (rowBits (n + 1) (2 * n) (normalizedBits n 1 1) +
          (n + 2) * (1 + (2 * n + 2 + n) * (4 * n + 2)) * (b + s.log2)) :=
    testBits_mono hd (phi_rowBits_le_fixed hr)
  apply htb.trans
  rw [testBits_eq]
  dsimp [lemma25Constant0, lemma25Constant1]
  rw [testBits_eq]
  have hmono : rowBits (n + 1) (2 * n) (normalizedBits n 1 1) ≤
      rowBits (n + 1) (2 * n) (normalizedBits n 1 1 + 1) :=
    rowBits_mono le_rfl le_rfl (Nat.le_succ _)
  nlinarith [hmono]

theorem eta_testBits_le_fixed {r n b s : ℕ} (hr : r ≤ n) :
    let m := normalizedBits r (b + 1) (s.log2 + 1)
    testBits (Program.boundDegree (r + 1) (2 * r)) (rowBits (r + 1) (2 * r) (s.log2 + 1 + m)) ≤
      lemma25Constant0 n + lemma25Constant1 n * (b + s.log2) := by
  intro m
  have hd : Program.boundDegree (r + 1) (2 * r) ≤ Program.boundDegree (n + 1) (2 * n) := by
    unfold Program.boundDegree
    gcongr
  have htb : testBits (Program.boundDegree (r + 1) (2 * r)) (rowBits (r + 1) (2 * r) (s.log2 + 1 + m)) ≤
      testBits (Program.boundDegree (n + 1) (2 * n))
        (rowBits (n + 1) (2 * n) (normalizedBits n 1 1 + 1) +
          (n + 2) * (1 + (2 * n + 2 + n) * (4 * n + 2)) * (b + s.log2)) :=
    testBits_mono hd (eta_rowBits_le_fixed hr)
  apply htb.trans
  rw [testBits_eq]
  dsimp [lemma25Constant0, lemma25Constant1]
  rw [testBits_eq]
  ring_nf
  exact le_rfl

end BitBounds

section CompleteLemma25

theorem lemma25_complete {s n b : ℕ} {A B : Fin s → Fin n → ℤ} {v : Fin s → ℤ}
    (ha : ∀ j i, |A j i| ≤ (2 : ℤ) ^ b) (hb : ∀ j i, |B j i| ≤ (2 : ℤ) ^ b)
    (hv : ∀ j, |v j| ≤ (2 : ℤ) ^ b)
    (lt : genericRank (pencil (ratRows A) (ratRows B)) < s) :
    let L := pencil (ratRows A) (ratRows B)
    let r := genericRank L
    let m := normalizedBits r (b + 1) (s.log2 + 1)
    let D_phi := Program.boundDegree (r + 1) (2 * r)
    let B_phi := rowBits (r + 1) (2 * r) (m + b)
    let B_eta := rowBits (r + 1) (2 * r) (s.log2 + 1 + m)
    r ≤ n ∧
    ∃ D : Matrix (Fin r) (Fin s) ℚ[X], ∃ g K h c U a,
      Selected L D ∧ Reduction D g K h ∧ Acts L K h ∧
      (∀ t, Fiber L r K h (Rat.castHom ℝ) t) ∧
      Normalization K h c U a (2 * r) (2 ^ m) ∧
      (phiLP (Q U a) v).Estimates r (2 * r) (m + b) ∧
      (etaLP (Q U a)).Estimates r (2 * r) (s.log2 + 1 + m) ∧
      D_phi ≤ (n + 1) * (2 * n) + 2 * n ∧
      testBits D_phi B_phi ≤ lemma25Constant0 n + lemma25Constant1 n * (b + s.log2) ∧
      testBits D_phi B_eta ≤ lemma25Constant0 n + lemma25Constant1 n * (b + s.log2) ∧
      (∃ Z : Finset ℝ,
        (∀ t ∈ Set.Icc (0 : ℝ) 1, (feasibleSet (realQ (Rat.castHom ℝ) K h) t).Nonempty →
          (∃ (k₁ : ℕ) (_ : k₁ ≤ r + 1) (B₁ : Block (Option (Fin s)) (Fin s) k₁),
            (phiLP (Q U a) v).Bounds B₁ (r + 1) (2 * r) (m + b) ∧
            atReal t ((phiLP (Q U a) v).den B₁) ≠ 0 ∧
            (phiLP (Q U a) v).Pass B₁ (atReal t) ∧
            phi (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) t =
              atReal t ((phiLP (Q U a) v).value B₁) / atReal t ((phiLP (Q U a) v).den B₁)) ∧
          (∃ (k₂ : ℕ) (_ : k₂ ≤ r + 1) (B₂ : Block (Option (Fin s)) (Option (Fin s)) k₂),
            (etaLP (Q U a)).Bounds B₂ (r + 1) (2 * r) (s.log2 + 1 + m) ∧
            atReal t ((etaLP (Q U a)).den B₂) ≠ 0 ∧
            (etaLP (Q U a)).Pass B₂ (atReal t) ∧
            eta (realQ (Rat.castHom ℝ) K h) t =
              atReal t ((etaLP (Q U a)).value B₂) / atReal t ((etaLP (Q U a)).den B₂))) ∧
        (∀ (α β : ℝ), Disjoint (Set.Ioo α β) (Z : Set ℝ) →
          ∀ t₀ ∈ Set.Ioo α β, (feasibleSet (realQ (Rat.castHom ℝ) K h) t₀).Nonempty →
          (∃ (k₁ : ℕ) (_ : k₁ ≤ r + 1) (B₁ : Block (Option (Fin s)) (Fin s) k₁),
            (phiLP (Q U a) v).Bounds B₁ (r + 1) (2 * r) (m + b) ∧
            (∀ t ∈ Set.Ioo α β,
              atReal t ((phiLP (Q U a) v).den B₁) ≠ 0 ∧
              (phiLP (Q U a) v).Pass B₁ (atReal t) ∧
              phi (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) t =
                atReal t ((phiLP (Q U a) v).value B₁) / atReal t ((phiLP (Q U a) v).den B₁)) ∧
            (∀ t₁ ∈ Set.Ioo α β,
              (∀ᶠ x in 𝓝 t₁, phi (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) t₁ ≤
                phi (realQ (Rat.castHom ℝ) K h) (fun j => (v j : ℝ)) x) →
              critical ((phiLP (Q U a) v).value B₁) ((phiLP (Q U a) v).den B₁) = 0)) ∧
          (∃ (k₂ : ℕ) (_ : k₂ ≤ r + 1) (B₂ : Block (Option (Fin s)) (Option (Fin s)) k₂),
            (etaLP (Q U a)).Bounds B₂ (r + 1) (2 * r) (s.log2 + 1 + m) ∧
            (∀ t ∈ Set.Ioo α β,
              atReal t ((etaLP (Q U a)).den B₂) ≠ 0 ∧
              (etaLP (Q U a)).Pass B₂ (atReal t) ∧
              eta (realQ (Rat.castHom ℝ) K h) t =
                atReal t ((etaLP (Q U a)).value B₂) / atReal t ((etaLP (Q U a)).den B₂)) ∧
            (∀ t₁ ∈ Set.Ioo α β,
              (∀ᶠ x in 𝓝 t₁, eta (realQ (Rat.castHom ℝ) K h) t₁ ≤
                eta (realQ (Rat.castHom ℝ) K h) x) →
              critical ((etaLP (Q U a)).value B₂) ((etaLP (Q U a)).den B₂) = 0)))) ∧
      (∀ q : ℤ[X], q ≠ 0 → Program.TestSize (r + 1) (2 * r) (m + b) q →
        let H_t := 2 ^ testBits D_phi B_phi
        let a_q := q.natTrailingDegree
        ∀ t : ℝ, 0 < t → t ≤ (2 * (4 * D_phi + 1) * H_t : ℝ)⁻¹ →
          atReal t q ≠ 0 ∧
          (0 < atReal t q ↔ 0 < q.coeff a_q) ∧
          (atReal t q < 0 ↔ q.coeff a_q < 0) ∧
          (1 / 2 : ℝ) * (t ^ (4 * D_phi)) ≤ |atReal t q|) ∧
      (∀ q : ℤ[X], q ≠ 0 → Program.TestSize (r + 1) (2 * r) (m + b) q →
        let H_t := 2 ^ testBits D_phi B_phi
        let H₁ := (4 * D_phi + 1) * H_t * 2 ^ (4 * D_phi)
        let q₁ := q.comp (C 1 - X)
        let a_q := q₁.natTrailingDegree
        q₁ ≠ 0 ∧
        ∀ t : ℝ, 1 - (2 * (4 * D_phi + 1) * H₁ : ℝ)⁻¹ ≤ t → t < 1 →
          atReal t q ≠ 0 ∧
          (0 < atReal t q ↔ 0 < q₁.coeff a_q) ∧
          (atReal t q < 0 ↔ q₁.coeff a_q < 0) ∧
          (1 / 2 : ℝ) * ((1 - t) ^ (4 * D_phi)) ≤ |atReal t q|) := by
  obtain ⟨rn, D, g, K, h, c, U, a, sel, red, act, fib, norm, he_phi, he_eta⟩ :=
    lemma25_fixed ha hb hv lt
  refine ⟨rn, D, g, K, h, c, U, a, sel, red, act, fib, norm, he_phi, he_eta, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Program.boundDegree
    nlinarith
  · exact phi_testBits_le_fixed rn
  · exact eta_testBits_le_fixed rn
  · exact ⟨_, lemma25_piecewise_rational norm v he_phi he_eta⟩
  · intro q hq hs H_t _ t ht_pos ht_le
    have hH : 1 ≤ (2 ^ testBits (Program.boundDegree (genericRank (pencil (ratRows A) (ratRows B)) + 1)
        (2 * genericRank (pencil (ratRows A) (ratRows B))))
        (rowBits (genericRank (pencil (ratRows A) (ratRows B)) + 1)
          (2 * genericRank (pencil (ratRows A) (ratRows B)))
          (normalizedBits (genericRank (pencil (ratRows A) (ratRows B))) (b + 1) (s.log2 + 1) + b)) : ℕ) :=
      Nat.one_le_two_pow
    dsimp only [H_t] at ht_le
    obtain ⟨hne, hpos, hneg, _, hD⟩ :=
      endpoint_sign_stability_zero hq hs hH t ht_pos (by push_cast; exact ht_le)
    exact ⟨hne, hpos, hneg, hD⟩
  · intro q hq hs H_t H₁ q₁ _
    have hH : 1 ≤ (2 ^ testBits (Program.boundDegree (genericRank (pencil (ratRows A) (ratRows B)) + 1)
        (2 * genericRank (pencil (ratRows A) (ratRows B))))
        (rowBits (genericRank (pencil (ratRows A) (ratRows B)) + 1)
          (2 * genericRank (pencil (ratRows A) (ratRows B)))
          (normalizedBits (genericRank (pencil (ratRows A) (ratRows B))) (b + 1) (s.log2 + 1) + b)) : ℕ) :=
      Nat.one_le_two_pow
    obtain ⟨hq₁, hrest⟩ := endpoint_sign_stability_one hq hs hH
    refine ⟨hq₁, fun t ht_lo ht_lt => ?_⟩
    dsimp only [H₁, H_t] at ht_lo
    push_cast at ht_lo
    obtain ⟨hne, hpos, hneg, _, hD⟩ := hrest t (by push_cast; exact ht_lo) ht_lt
    exact ⟨hne, hpos, hneg, hD⟩

end CompleteLemma25

end
end SLC.Uniform
