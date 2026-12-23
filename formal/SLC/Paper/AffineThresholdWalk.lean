import SLC.Paper.AffineThresholdNormal

/-!
# Full paths of the bounded simulation

The only condition on the input walk is a bound on its first point.
The scale L itself is used in the transition. No coefficient L^k is
needed in the constructed loop.
-/

namespace SLC.AffineThreshold.Loop
open Sign

variable {K X I J : Type} [Field K] [AddCommGroup X] [Module K X]
  [LinearOrder K] [IsStrictOrderedRing K]
variable (P : Loop K X I) (e : Chart K X J)

def SmallPath (k : ℕ) (L : K) : Prop :=
  ∃ x : ℕ → X, (∀ j < k+1, P.Edge (x j) (x (j+1))) ∧ ∀ i, |e (x 0) i| ≤ L^k

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem unpack_read (z : Doubled K (Option J)) (i : J) :
    e (unpack e z).1 i = z (false,some i) - z (true,some i) :=
  congrFun (e.extend.apply_symm_apply (Sign.read z)) (some i)

variable [Fintype J] [DecidableEq J]

theorem recover {k : ℕ} {B L : K} (hB : 1 ≤ B) (hL : 1 ≤ L)
    (h : (P.normal e k B L).Path (k+1)) : P.SmallPath e k L := by
  obtain ⟨z,run⟩ := h
  have step (j) (hj : j ≤ k) := (P.normal_edge e k B L _ _).mp (run j (by omega))
  have dom (j) (hj : j ≤ k) := (step j hj).1
  have scalars (j) (hj : j ≤ k) :
      (z j).2 = (z 0).2 + j ∧ (z j).1.1.2 = (z 0).1.1.2 ∧
      (z j).1.2 = L⁻¹^j * (z 0).1.2 := by
    induction j with
    | zero => simp
    | succ i ih =>
      obtain ⟨ht,ha,hd⟩ := ih (by omega)
      rw [(step i (by omega)).2]
      simp only [ht,ha,hd,Nat.cast_succ,pow_succ',mul_assoc,add_assoc,and_self]
  have first := dom 0 (by omega)
  have last := dom k le_rfl
  have t0 : (z 0).2 = 0 := by linarith [first.timeLo,last.timeHi,(scalars k le_rfl).1]
  have d0 : (z 0).1.2 = 1 := by linarith [first.dStart,first.dHi]
  have ha : (L^k)⁻¹ ≤ (z 0).1.1.2 := by
    obtain ⟨ht,hh,hd⟩ := scalars k le_rfl
    have := last.aEnd
    rw [ht,hh,hd,d0,mul_one,t0,zero_add,inv_pow] at this
    linarith
  let v : ℕ → X × K := fun j => unpack e (z j).1.1.1
  have h0 : (v 0).2 = (z 0).1.1.2 := by
    dsimp only [v]
    linarith [first.hLo,first.hHi]
  have vstep (j) (hj : j ≤ k) : v (j+1) = B⁻¹ • P.total (v j) := by
    dsimp only [v]
    rw [(step j hj).2]
    exact P.act_unpack e B _
  have hLk : 0 < L^k := pow_pos (zero_lt_one.trans_le hL) _
  have bh : B⁻¹ ≠ 0 := inv_ne_zero (zero_lt_one.trans_le hB).ne'
  have pos (j) (hj : j ≤ k) : 0 < (v j).2 := by
    induction j with
    | zero => exact (inv_pos.mpr hLk).trans_le (ha.trans h0.symm.le)
    | succ j ih =>
      rw [vstep _ (by omega)]
      exact mul_pos (inv_pos.mpr (zero_lt_one.trans_le hB)) (ih (by omega))
  refine ⟨fun j => (v j).2⁻¹ • (v j).1,?_,?_⟩
  · intro j hj
    have hj' : j ≤ k := by omega
    dsimp only
    rw [vstep j hj']
    change P.Edge _ ((B⁻¹ * (v j).2)⁻¹ • (B⁻¹ • P.homogeneous (v j)))
    rw [mul_inv_rev,← smul_smul,inv_smul_smul₀ bh]
    exact P.unscale (pos j hj') ⟨(dom j hj').guard,rfl⟩
  · intro i
    have bound : |e (v 0).1 i| ≤ 1 := by
      rw [show e (v 0).1 i = _ from unpack_read e _ i,abs_le]
      obtain ⟨u,v⟩ := first.box (false,some i)
      obtain ⟨w,y⟩ := first.box (true,some i)
      constructor <;> linarith
    have p := pos 0 (by omega)
    rw [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr p)]
    refine (mul_le_of_le_one_right (inv_pos.mpr p).le bound).trans ?_
    rw [inv_le_comm₀ p hLk,h0]
    exact ha

theorem encode {k : ℕ} {B L : K} (hB : ScaleOK (P.matrix e) B) (hL : 1 ≤ L)
    (h : P.SmallPath e k L) : (P.normal e k B L).Path (k+1) := by
  obtain ⟨x,walk,small⟩ := h
  let a := (L^k)⁻¹
  have lp := zero_lt_one.trans_le hL
  have bp := zero_lt_one.trans_le hB.1
  have ap : 0 < a := inv_pos.mpr (pow_pos lp _)
  have ub (M : K) (hm : 1 ≤ M) (n : ℕ) : M⁻¹^n ≤ 1 := by
    rw [inv_pow,inv_le_one₀ (pow_pos (zero_lt_one.trans_le hm) _)]
    exact one_le_pow₀ hm
  have au : a ≤ 1 := by rw [show a = _ from (inv_pow L k).symm]; exact ub _ hL k
  let v := a • e.extend (x 0,1)
  have vb (j) : |v j| ≤ 1 := by
    dsimp only [v]
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ap]
    cases j with
    | none =>
      change a * |(1 : K)| ≤ 1
      rwa [abs_one,mul_one]
    | some i =>
      change (L^k)⁻¹ * |e (x 0) i| ≤ 1
      rw [inv_mul_le_iff₀ (pow_pos lp _),mul_one]
      exact small i
  let z : ℕ → Doubled K (Option J) := fun j =>
    (act (P.matrix e) B)^[j] (put v)
  have next (j) : z (j+1) = act (P.matrix e) B (z j) := Function.iterate_succ_apply' _ _ _
  have box (j) : ∀ i, 0 ≤ z j i ∧ z j i ≤ 1 := by
    induction j with
    | zero => exact put_box vb
    | succ j ih => rw [next]; exact act_box _ _ hB ih
  have correct (j) (hj : j ≤ k) :
      unpack e (z j) = (B⁻¹^j * a) • (x j,(1 : K)) := by
    induction j with
    | zero =>
      change e.extend.symm (Sign.read (put v)) = _
      rw [read_put,pow_zero,one_mul]
      dsimp only [v]
      rw [map_smul,LinearEquiv.symm_apply_apply]
    | succ j ih =>
      rw [next,P.act_unpack,ih (by omega),map_smul,smul_smul,pow_succ',mul_assoc]
      have eq : P.total (x j,1) = (x (j+1),1) := by
        refine Prod.ext ?_ rfl
        change P.F (x j) + (1 : K) • P.u = x (j+1)
        rw [one_smul]
        exact ((P.edge_iff _ _).mp (walk j (by omega))).2.symm
      rw [eq]
  refine ⟨fun j => (((z j,a),L⁻¹^j),(j : K)),?_⟩
  intro j hj
  rw [P.normal_edge]
  refine ⟨?_,?_⟩
  · have jp := Nat.cast_nonneg (α := K) j
    have jk : (j : K) ≤ k := by exact_mod_cast Nat.le_of_lt_succ hj
    have dp := pow_pos (inv_pos.mpr lp) j
    have du := ub _ hL j
    have tp := mul_pos (pow_pos (inv_pos.mpr bp) j) ap
    have tu := mul_le_of_le_one_left ap.le (ub _ hB.1 j)
    have low : 1 ≤ L⁻¹^j + (j : K) ∧ 0 ≤ (j : K) + B⁻¹^j * a - a := by
      cases j with
      | zero => simp
      | succ i =>
        have hp : (1 : K) ≤ ↑(i+1 : ℕ) := by exact_mod_cast Nat.succ_pos _
        constructor <;> linarith
    have high : -(k : K) ≤ a - L⁻¹^j - j := by
      by_cases eq : j = k
      · subst j
        rw [inv_pow]
        dsimp only [a]
        linarith
      · have : (j : K)+1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
        linarith
    refine ⟨box j,jp,jk,ap.le,au,dp.le,du,low.1,?_,?_,high,?_⟩
    · dsimp
      rw [correct j (by omega),Prod.smul_snd,smul_eq_mul,mul_one]
      linarith
    · dsimp
      rw [correct j (by omega),Prod.smul_snd,smul_eq_mul,mul_one]
      exact low.2
    · intro i
      dsimp
      rw [correct j (by omega),Prod.smul_snd,smul_eq_mul,mul_one,Prod.smul_fst,map_smul,
        smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (((P.edge_iff _ _).mp (walk j hj)).1 i) tp.le
  · dsimp
    rw [next,pow_succ',Nat.cast_succ]

theorem normal_path_iff {k : ℕ} {B L : K} (hB : ScaleOK (P.matrix e) B) (hL : 1 ≤ L) :
    (P.normal e k B L).Path (k+1) ↔ P.SmallPath e k L :=
  ⟨P.recover e hB.1 hL,P.encode e hB hL⟩

end SLC.AffineThreshold.Loop
