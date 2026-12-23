import SLC.Paper.UniformRank

/-! Lemma 25 up to the fixed-basis estimates. An identically singular
square minor cannot be used at any real parameter. Every other minor
satisfies the same bounds independently of where it is used. -/

namespace SLC.Uniform
open Matrix Polynomial Saturated
open PencilBasis (liftQ liftQ_injective)
noncomputable section

variable {s r n k d b w : ℕ} {I J : Type}

theorem exists_nonsingular {q : ℤ[X]} (ne : q ≠ 0) : ∃ t, atReal t q ≠ 0 := by
  by_contra! h
  apply ne
  apply liftQ_injective
  apply Polynomial.map_injective (Rat.castHom ℝ) (Rat.castHom ℝ).injective
  rw [map_zero,Polynomial.map_zero]
  apply Polynomial.zero_of_eval_zero
  intro t
  rw [eval_map]
  exact h t

namespace Program

structure Estimates (P : Program I J) (r d b : ℕ) : Prop where
  size : P.Sized d b
  order : ∀ {k : ℕ} (B : Block I J k), P.den B ≠ 0 → k ≤ r+1

variable {P : Program I J}

theorem Estimates.basis (e : P.Estimates r d b) (B : Block I J k) (ne : P.den B ≠ 0) :
    P.Bounds B (r+1) d b := P.bounds B e.size (e.order B ne)

theorem Estimates.tests (e : P.Estimates r d b) (B : Block I J k) (ne : P.den B ≠ 0) :
    TestSize (r+1) d b (P.den B) ∧
    (∀ j, TestSize (r+1) d b (signPoly (P.coord B j) (P.den B))) ∧
    (∀ i, TestSize (r+1) d b (P.checkRow B i)) ∧
    (∀ {l : ℕ} (T : Block I J l), P.den T ≠ 0 → TestSize (r+1) d b (P.comparison B T)) ∧
    TestSize (r+1) d b (critical (P.value B) (P.den B)) := by
  obtain ⟨hd,hc,hr,hm,hx⟩ := P.tests B e.size (e.order B ne)
  exact ⟨hd,hc,hr,fun T nt => hm T (e.order T nt),hx⟩

variable [Fintype I] [Fintype J]

theorem of_rank (hp : P.Sized d b) (hr : ∀ t, (P.mat.map (atReal t)).rank ≤ r+1) :
    P.Estimates r d b := by
  refine ⟨hp,fun B ne => ?_⟩
  obtain ⟨t,ht⟩ := exists_nonsingular ne
  exact (block_order P B (atReal t) ht).trans (hr t)

variable [DecidableEq J] (B : Block I J k) (x : Fin k → ℝ)

def extend (B : Block I J k) (x : Fin k → ℝ) : J → ℝ :=
  fun j => ∑ l, if B.col l = j then x l else 0

omit [Fintype I] in
theorem dot_extend (v : J → ℝ) : v ⬝ᵥ extend B x = (v ∘ B.col) ⬝ᵥ x := by
  simp only [dotProduct,extend,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

omit [Fintype I] in
theorem BasicFeasible.extend {f : ℤ[X] →+* ℝ} (hx : P.BasicFeasible B f x) :
    P.Feasible f (Program.extend B x) ∧
      (f ∘ P.cost) ⬝ᵥ Program.extend B x = (f ∘ P.objective B) ⬝ᵥ x := by
  refine ⟨⟨fun j => ?_,fun i => ?_⟩,dot_extend _ _ _⟩
  · exact Finset.sum_nonneg fun l _ => ite_nonneg (hx.1 l) le_rfl
  · rw [dot_extend]
    exact hx.2 i

end Program

theorem program_estimates {K : Matrix (Fin s) (Fin s) ℚ[X]} {h : ℚ[X]}
    {c : ℚ} {U : Matrix (Fin s) (Fin s) ℤ[X]} {a : ℤ[X]} {L : Matrix (Fin n) (Fin s) ℚ[X]}
    (p : Normalization K h c U a d (2^b)) (fib : ∀ t, Fiber L r K h (Rat.castHom ℝ) t)
    {v : Fin s → ℤ} (hv : ∀ j, |v j| ≤ (2 : ℤ)^w) (hs : 0 < s) :
    (phiLP (Q U a) v).Estimates r d (b+w) ∧
    (etaLP (Q U a)).Estimates r d (s.log2+1+b) := by
  have le : s ≤ 2^(s.log2+1) := ((Nat.log2_lt hs.ne').mp (Nat.lt_succ_self _)).le
  obtain ⟨hp,he⟩ := programs_sized v p hv le
  have rk (t : ℝ) := Nat.add_le_add_right (normalized_rank p t (fib t)) 1
  exact ⟨Program.of_rank hp (fun t => (phi_rank _ _ _).trans (rk t)),
    Program.of_rank he (fun t => (eta_rank _ _).trans (rk t))⟩

theorem lemma25_fixed {A B : Fin s → Fin n → ℤ} {v : Fin s → ℤ}
    (ha : ∀ j i, |A j i| ≤ (2 : ℤ)^b) (hb : ∀ j i, |B j i| ≤ (2 : ℤ)^b)
    (hv : ∀ j, |v j| ≤ (2 : ℤ)^b)
    (lt : genericRank (pencil (ratRows A) (ratRows B)) < s) :
    let L := pencil (ratRows A) (ratRows B)
    let r := genericRank L
    let m := normalizedBits r (b+1) (s.log2+1)
    r ≤ n ∧ ∃ D : Matrix (Fin r) (Fin s) ℚ[X], ∃ g K h c U a,
      Selected L D ∧ Reduction D g K h ∧ Acts L K h ∧
      (∀ t, Fiber L r K h (Rat.castHom ℝ) t) ∧ Normalization K h c U a (2*r) (2^m) ∧
      (phiLP (Q U a) v).Estimates r (2*r) (m+b) ∧
      (etaLP (Q U a)).Estimates r (2*r) (s.log2+1+m) := by
  obtain ⟨rn,D,g,K,h,c,U,a,sel,red,act,fib,p⟩ := uniform_pencil ha hb lt
  exact ⟨rn,D,g,K,h,c,U,a,sel,red,act,fib,p,program_estimates p fib hv
    ((Nat.zero_le _).trans_lt lt)⟩

end
end SLC.Uniform
