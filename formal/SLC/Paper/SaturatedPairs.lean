import SLC.Paper.SaturatedUpper

/-! # Theorem 27. Opposite update rows and their persistence -/

namespace SLC.Saturated
open Matrix Polynomial Finset
noncomputable section

variable {F : Type} [Field F] {n s : ℕ} {A B : Fin s → Fin n → F}
  {T : Matrix (Fin n) (Fin n) F} {e : F →+* ℝ} {t : ℝ} {w : Fin s → ℝ}

/-- For every coordinate of the update, a row for the corresponding
equality and a row for its negative are present. The right sides are
irrelevant to the interior test. -/
def Paired (A B : Fin s → Fin n → F) (T : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ j, ∃ p q, (∀ i, A p i = -T j i) ∧ (∀ i, B p i = if i=j then 1 else 0) ∧
    A q = -A p ∧ B q = -B p

theorem Paired.shift (pairs : Paired A B T) : Paired (A+B) B (T-1) := by
  intro j
  obtain ⟨p,q,ha,hb,op,oq⟩ := pairs j
  refine ⟨p,q,fun i => ?_,hb,?_,oq⟩
  · simp only [Pi.add_apply, ha, hb, Matrix.sub_apply, Matrix.one_apply, eq_comm]
    ring
  · simp [op,oq,add_comm]

theorem Separator.kill (P : Projector e A B) (sep : Separator (P.K.map (eval₂RingHom e t)) w)
    {y : Fin s → F[X]} (sol : pencil A B *ᵥ y = 0) :
    w ⬝ᵥ (eval₂RingHom e t ∘ y) = 0 := by
  have im := ((P.fiber t).image _).mpr (P.acts.kernel_of_solution (eval₂RingHom e t) y sol)
  obtain ⟨x,hx⟩ := im
  rw [← hx, dotProduct_mulVec, ← mulVec_transpose, sep.annihilate, zero_dotProduct]

theorem Separator.opposite (P : Projector e A B) (sep : Separator (P.K.map (eval₂RingHom e t)) w)
    {p q : Fin s} (op : A q = -A p) (oq : B q = -B p) : w p = 0 ∧ w q = 0 := by
  let y : Fin s → F[X] := Pi.single p 1 + Pi.single q 1
  have sol : pencil A B *ᵥ y = 0 := by
    unfold y
    rw [mulVec_add]
    funext i
    have opi : A q i = -A p i := congrFun op i
    have oqi : B q i = -B p i := congrFun oq i
    simp only [pencil, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply, Pi.single_apply,
      Pi.zero_apply]
    simp [opi, oqi, map_neg]
    ring
  have eq := sep.kill P sol
  simp [y, dotProduct, Pi.single_apply, apply_ite (eval₂ e t), mul_add, mul_ite,
    sum_add_distrib] at eq
  exact ⟨by linarith [sep.nonnegative p,sep.nonnegative q],
    by linarith [sep.nonnegative p,sep.nonnegative q]⟩

theorem Paired.survives {A B : Fin (s+1) → Fin n → F} (pairs : Paired A B T)
    (P : Projector e A B) {i : Fin (s+1)} (step : P.CanDelete i) :
    Paired (A ∘ i.succAbove) (B ∘ i.succAbove) T := by
  obtain ⟨t,_,w,sep,pos⟩ := step
  intro j
  obtain ⟨p,q,ha,hb,op,oq⟩ := pairs j
  have both := sep.opposite P op oq
  obtain ⟨p',hp⟩ := (i.eq_self_or_eq_succAbove p).resolve_left (fun eq =>
    pos.ne' (eq ▸ both.1))
  obtain ⟨q',hq⟩ := (i.eq_self_or_eq_succAbove q).resolve_left (fun eq =>
    pos.ne' (eq ▸ both.2))
  subst p
  subst q
  exact ⟨p',q',ha,hb,op,oq⟩

/-- The homogeneous matrix for the update rows. -/
def block (T : Matrix (Fin n) (Fin n) F) : Matrix (Fin n) (Fin n) F[X] :=
  Matrix.of fun i j => (1-X) * C (-T j i) + X * C (if i=j then 1 else 0)

theorem Paired.select (pairs : Paired A B T) (P : Projector e A B)
    (sep : Separator (P.K.map (eval₂RingHom e t)) w) :
    ∃ E : Matrix (Fin s) (Fin n) F[X], pencil A B * E = block T ∧
      w ᵥ* E.map (eval₂RingHom e t) = 0 := by
  choose p q ha hb op oq using pairs
  have zero (j) : w (p j) = 0 := (sep.opposite P (op j) (oq j)).1
  let E : Matrix (Fin s) (Fin n) F[X] := Matrix.of fun i j => if i = p j then 1 else 0
  refine ⟨E,?_,?_⟩
  · apply Matrix.ext
    intro i j
    simp [Matrix.mul_apply,E,mul_ite,pencil,block,ha,hb]
  · funext j
    simp [vecMul,dotProduct,E,apply_ite (eval₂ e t),mul_ite,zero]

/-- A separator must live over a singular block. Multiply by the
adjugate to get a polynomial solution before specializing at t. -/
theorem Paired.singular (pairs : Paired A B T) (P : Projector e A B)
    (sep : Separator (P.K.map (eval₂RingHom e t)) w) : (block T).det.eval₂ e t = 0 := by
  obtain ⟨E,eq,zero⟩ := pairs.select P sep
  let U := block T
  let L := pencil A B
  let ones : Fin s → F[X] := fun _ => 1
  let z := U.adjugate *ᵥ (L *ᵥ ones)
  have sol : pencil A B *ᵥ (U.det • ones - E *ᵥ z) = 0 := by
    rw [mulVec_sub,mulVec_smul,mulVec_mulVec,eq]
    change U.det • (L *ᵥ ones) - U *ᵥ (U.adjugate *ᵥ (L *ᵥ ones)) = 0
    rw [mulVec_mulVec,Matrix.mul_adjugate,smul_mulVec,one_mulVec,sub_self]
  let f := eval₂RingHom e t
  have val : f ∘ (U.det • ones - E *ᵥ z) =
      (fun _ => f U.det) - E.map f *ᵥ (f ∘ z) := by
    funext i
    simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      ones, mul_one, map_sub, RingHom.map_mulVec]
  have ann := sep.kill P sol
  rw [val, dotProduct_sub, dotProduct_mulVec, zero, zero_dotProduct, sub_zero] at ann
  simpa [dotProduct, ← Finset.sum_mul, sep.total, f, U] using ann

end
end SLC.Saturated
