import SLC.Concise.BitCore

/-! # The real fibre at an integral source in the one-bit construction -/

namespace SLC.Bit
open Grid Selectors Finset
noncomputable section
variable {v m d k n : ℕ} {S : System v m d k} {l : Fin m → Bool} {p : ℕ}

/-- The segment is parallel to a specified axis, with an integral base
point. No rationality assumption is made about the possible targets. -/
def Segment (E : W n → W n → Prop) (i : Fin n) : Prop :=
  ∀ x : Vec n, (∃ y, E (cast x) y) → ∃ a : Vec n, a i = 0 ∧
    ∀ y, E (cast x) y ↔ 0 ≤ y i ∧ y i ≤ 1 ∧ ∀ j, j ≠ i → y j = a j

private theorem origin {x : Vec (size m d)} {y : W (size m d)}
    (h : Edge S l p (cast x) y) : ∃ e, sel x = hot e := by
  have b := ((side_cast S x).mp h.2.2.2.1).1
  have hz : Valid (sel x) := ⟨b.1,by simpa [old] using b.2.1⟩
  obtain ⟨e,he,_⟩ := hz.one_hot
  exact ⟨e,he⟩

private theorem current {x : Vec (size m d)} {e : Fin m} (h : sel x = hot e)
    (f : Fin m → Fin v) (u : Fin v) :
    mass f (sel (cast x)) u = if f e = u then 1 else 0 := by
  have a := flow_hot f e u
  rw [← h] at a
  have eq : mass f (sel (cast x)) u = (flow f (sel x) u : ℝ) := by
    simp [mass,flow,cast,sel,apply_ite Int.cast]
  rw [eq,a]
  split <;> simp

private theorem possible {x : Vec (size m d)} {y : W (size m d)} {i e : Fin m}
    (h : Edge S l p (cast x) y) (he : sel x = hot e) (b : 0 < sel y i) :
    S.G.src i = S.G.dst e ∧ (l i = true ↔ x eta = 1) := by
  obtain ⟨_,_,_,_,a,dyn,lo,hi,gate⟩ := h
  constructor
  · have gt : 0 < mass S.G.src (sel y) (S.G.src i) := by
      apply lt_of_lt_of_le b
      have le := single_le_sum (s := (univ : Finset (Fin m)))
        (f := fun f => if S.G.src f = S.G.src i then sel y f else 0)
        (fun f _ => by dsimp only; split; exact a.1 f; exact le_rfl) (mem_univ i)
      simpa only [if_true] using le
    rw [← dyn.2 _,current he] at gt
    split at gt
    · exact Eq.symm ‹_›
    · exact False.elim ((lt_irrefl _) gt)
  · have c := gate i
    have lo' : 0 ≤ x eta := by exact_mod_cast (show (0:ℝ) ≤ x eta from lo)
    have hi' : x eta ≤ 1 := by exact_mod_cast (show (x eta : ℝ) ≤ 1 from hi)
    change (if l i then sel y i ≤ (x eta : ℝ) else sel y i + (x eta : ℝ) ≤ 1) at c
    cases t : l i
    · rw [t,if_neg (by decide)] at c
      have lt : (x eta : ℝ) < 1 := by linarith only [c,b]
      simp [show x eta ≠ 1 from (show x eta < 1 by exact_mod_cast lt).ne]
    · rw [t,if_pos rfl] at c
      have pos : (0 : ℝ) < x eta := b.trans_le c
      have ip : 0 < x eta := by exact_mod_cast pos
      simp [show x eta = 1 by omega]

/-- Index j is determined even across different real targets. -/
private theorem supports (hl : Correct S.G l) {x : Vec (size m d)}
    {y : W (size m d)} (h : Edge S l p (cast x) y) :
    ∃ j, ∀ z, Edge S l p (cast x) z → sel z = cast (hot j) := by
  obtain ⟨e,he⟩ := origin h
  have a := h.2.2.2.2.1
  obtain ⟨j,_,ne⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ i, sel y i ≠ 0 by rw [a.2.1]; norm_num)
  obtain ⟨src,bit⟩ := possible h he ((a.1 j).lt_of_ne ne.symm)
  refine ⟨j,fun z g => ?_⟩
  have b := g.2.2.2.2.1
  have q (i : Fin m) (n : i ≠ j) : sel z i = 0 := by
    by_contra nz
    obtain ⟨src',bit'⟩ := possible g he ((b.1 i).lt_of_ne (Ne.symm nz))
    have eq : l i = l j := by
      have g := bit'.trans bit.symm
      cases h₁ : l i <;> cases h₂ : l j <;> simp [h₁,h₂] at g ⊢
    exact n (hl _ _ (src'.trans src.symm) eq)
  have one : sel z j = 1 := by
    have sum := b.2.1
    rwa [sum_eq_single j (fun i _ n => q i n) (by simp)] at sum
  funext i
  by_cases n : i = j
  · subst i; simp [hot,cast,one]
  · simp [hot,cast,n,q i n]

private theorem numerical {x : Vec (size m d)} {y : W (size m d)}
    (h : Edge S l p (cast x) y) (i : Fin d) :
    pos y i = (((∑ j, S.G.L i j * pos x j) + ∑ j, S.G.offset j i * sel x j : ℤ) : ℝ) := by
  rw [h.2.2.2.2.2.1.1 i]
  simp only [Int.cast_add,Int.cast_sum,Int.cast_mul]
  rfl

theorem segment (hl : Correct S.G l) (p : ℕ) : Segment (Edge S l p) eta := by
  rintro x ⟨y,h⟩
  obtain ⟨j,g⟩ := supports hl h
  let z : Vec d := fun i => (∑ u, S.G.L i u * pos x u) + ∑ u, S.G.offset u i * sel x u
  let b : Grid.State m d := ((hot j,z),S.label (hot j))
  let a := tag b 0
  have o : old a = b := old_tag _ _
  have fixed (w) (e : Edge S l p (cast x) w) :
      w 0 = a 0 ∧ sel w = sel (cast a) ∧ pos w = pos (cast a) := by
    refine ⟨?_,?_,?_⟩
    · change w 0 = ((old a).2 : ℝ)
      rw [o,e.2.2.2.2.1.2.2.2,g w e]
      simp [b,System.label,cast,mul_comm]
    · change sel w = cast (old a).1.1
      rw [o,g w e]
    · change pos w = cast (old a).1.2
      rw [o]
      exact funext (numerical e)
  have coords (w : W (size m d)) :
      (∀ i, i ≠ eta → w i = a i) ↔
      w 0 = a 0 ∧ sel w = sel (cast a) ∧ pos w = pos (cast a) := by
    constructor
    · intro f
      refine ⟨f 0 (Fin.succ_ne_zero _).symm,funext fun i => f (si i) ?_,
          funext fun i => f (yi i) ?_⟩ <;> exact fun g => Fin.succ_ne_zero _ (Fin.succ_injective _ g)
    · rintro ⟨w0,s,t⟩ i hi
      cases i using Fin.cases with
      | zero => exact w0
      | succ i =>
        cases i using Fin.cases with
        | zero => exact (hi rfl).elim
        | succ u =>
          cases u using Fin.addCases with
          | left i => exact congrFun s i
          | right i => exact congrFun t i
  refine ⟨a,eta_tag b 0,fun w => ⟨fun e => ⟨e.2.1,e.2.2.1,(coords w).mpr (fixed w e)⟩,?_⟩⟩
  rintro ⟨lo,hi,eq⟩
  obtain ⟨u,s,t⟩ := (coords w).mp eq
  obtain ⟨u',s',t'⟩ := fixed y h
  refine ⟨h.1,lo,hi,?_⟩
  simpa only [Body,Side,Feed,Gates,u,s,t,u',s',t'] using h.2.2.2

end
end SLC.Bit
