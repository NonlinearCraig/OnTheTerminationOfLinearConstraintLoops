import SLC.Paper.ThreeClockLookup

/-!
# Reachability under the primitive recursive graph numbering

The number of vertices is a fixed multiple of a+b+1. Only the
simulation image is relevant to the equivalence. Every transition
out of that image's vertices still lands in the image, and the
number of Q has a unique preimage.
-/

namespace RC3

open SLC.Budgets (Walk)

namespace MapWalk

variable {A B : Type} {s : A → Bool → A × D} {t : B → Bool → B × D}
    (f : A → B) (h : ∀ a c, t (f a) c = (f (s a c).1,(s a c).2))

def pt (x : A × X) : B × X := (f x.1,x.2)

include h in
theorem forward {x y : A × X} (w : Walk (Edge s) x y) :
    Walk (Edge t) (pt f x) (pt f y) := by
  induction w with
  | nil => exact .nil _
  | @cons x y z e _ ih =>
    obtain ⟨c,eq,ox,oy,d⟩ := e
    refine .cons ⟨c,?_,ox,oy,?_⟩ ih
    · simp only [pt,h,eq]
    · simpa only [pt,h] using d

include h in
theorem backward {x y : B × X} (w : Walk (Edge t) x y) (u : A × X) (eq : pt f u = x) :
    ∃ v, Walk (Edge s) u v ∧ pt f v = y := by
  induction w generalizing u with
  | nil => exact ⟨u,.nil _,eq⟩
  | @cons x y z e _ ih =>
    subst x
    obtain ⟨c,he,ox,oy,d⟩ := e
    simp only [pt,h] at he d
    obtain ⟨v,w,hv⟩ := ih ((s u.1 c).1,y.2) (Prod.ext he rfl)
    exact ⟨v,.cons ⟨c,rfl,ox,oy,d⟩ w,hv⟩

include h in
theorem iff {p q : A} (un : ∀ r, f r = f q → r = q) :
    Walk (Edge t) (f p,blank) (f q,blank) ↔ Walk (Edge s) (p,blank) (q,blank) := by
  constructor
  · intro w
    obtain ⟨⟨r,x⟩,path,eq⟩ := backward f h w (p,blank) rfl
    have hr : r = q := un _ (congrArg Prod.fst eq)
    have hx : x = blank := congrArg Prod.snd eq
    subst r x
    exact path
  · exact fun w => forward f h w

end MapWalk

namespace Template

open SLC.Machine

variable {L : Type} {w : ℕ} (σ : Node L 2 2 ≃ Fin w) (M : L → Instr L) (pc : L)
  {a b : ℕ → ℕ} (ha : Primrec a) (hb : Primrec b)

def family : Family where
  v n := w * (a n + b n + 1)
  p _ := number σ (P,0)
  q _ := number σ (Q,0)
  s n i c := lookup σ M pc (a n) (b n) i c
  hp _ := number_lt σ (Nat.zero_le _)
  hq _ := number_lt σ (Nat.zero_le _)
  inside n := lookup_inside σ M pc (a n) (b n)
  v_pr := Primrec.nat_mul.comp (Primrec.const w)
    (Primrec.nat_add.comp (Primrec.nat_add.comp ha hb) (Primrec.const 1))
  p_pr := Primrec.const _
  q_pr := Primrec.const _
  s_pr := lookup_pr σ M pc ha hb

private theorem addr_le {a b : ℕ} (v : Node L a b) : (address v).2 ≤ a+b := by
  have h (q : Hub (Label L a b)) : level q ≤ a+b := by
    cases q with
    | P | Q => exact Nat.zero_le _
    | main q =>
      cases q with
      | orig | clearFirst | clearSecond | stop => exact Nat.zero_le _
      | first i | second i => simp only [level]; omega
  cases v with
  | hub q | inside q => exact h q

variable (n : ℕ)

def inject (v : Node L (a n) (b n)) : Fin (w*(a n+b n+1)) :=
  ⟨number σ (address v),number_lt σ (addr_le v)⟩

theorem commute (v : Node L (a n) (b n)) (c : Bool) :
    (family σ M pc ha hb).step n (inject σ n v) c =
      (inject σ n (step M pc (a n) (b n) v c).1,(step M pc (a n) (b n) v c).2) := by
  have e := step_eq M pc v c
  dsimp only at e
  have p := congrArg Prod.fst e
  have d := congrArg Prod.snd e
  simp only at p d
  apply Prod.ext
  · apply Fin.ext
    change (lookup σ M pc (a n) (b n) (number σ (address v)) c).1 =
      number σ (address (step M pc (a n) (b n) v c).1)
    simp only [lookup,which_number,number_level,p]
  · change (lookup σ M pc (a n) (b n) (number σ (address v)) c).2 = _
    simp only [lookup,which_number,d]

theorem family_valid : (family σ M pc ha hb).Valid n := by
  constructor
  · intro eq
    have h := congrArg Fin.val eq
    change number σ (P,0) = number σ (Q,0) at h
    have e := congrArg (which σ) h
    rw [which_number,which_number] at e
    cases e
  refine ⟨commute σ M pc ha hb n P false,commute σ M pc ha hb n Q false,
    commute σ M pc ha hb n Q true,?_⟩
  intro v c
  exact offsets M pc 2 2 (which σ v.val) c

theorem family_iff : (family σ M pc ha hb).Reaches n ↔
    Halts M ⟨pc,Normalize.input (a n) (b n)⟩ := by
  refine Iff.trans ?_ (reduction M pc (a n) (b n))
  refine MapWalk.iff (p := P) (q := Q) _ (commute σ M pc ha hb n) ?_
  intro v hv
  have e := congrArg (which σ) (congrArg Fin.val hv)
  change which σ (number σ (address v)) = which σ (number σ (Q,0)) at e
  rw [which_number,which_number] at e
  cases v with
  | inside => contradiction
  | hub q =>
    cases q with
    | P => cases e
    | Q => rfl
    | main l => cases l <;> cases e

end Template
end RC3
