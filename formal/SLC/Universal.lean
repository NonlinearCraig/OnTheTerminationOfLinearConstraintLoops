import SLC.UniversalSearch
import SLC.Conditional

/-!
# Fixed finite-register machines for recursively enumerable predicates

The compiler has only finitely many instruction labels. Restricting the
register set to the largest index read or written preserves and reflects
halting on every input, including arbitrary initial contents.
-/

namespace SLC.Universal

open SLC.Register

variable {L : Type}

def used : Instr ℕ L → ℕ
  | .halt => 0
  | .inc i _ | .branch i _ _ => i

def limit [Fintype L] (M : Program L) : ℕ :=
  Finset.univ.sup fun q => used (M q)

theorem limit_ge [Fintype L] (M : Program L) (q : L) : used (M q) ≤ limit M :=
  Finset.le_sup (f := fun q => used (M q)) (Finset.mem_univ q)

def index (w i : ℕ) : Fin (w+1) :=
  if h : i ≤ w then ⟨i,Nat.lt_succ_of_le h⟩ else 0

def restrict (w : ℕ) (s : Store) : Fin (w+1) → ℕ := fun i => s i.val

def lower (w : ℕ) (M : Program L) (q : L) : Instr (Fin (w+1)) L :=
  match M q with
  | .halt => .halt
  | .inc i d => .inc (index w i) d
  | .branch i z p => .branch (index w i) z p

variable {w : ℕ} {M : Program L}

theorem index_val {i : ℕ} (hi : i ≤ w) : (index w i).val = i := by
  simp [index,hi]

theorem restrict_at (s : Store) {i : ℕ} (hi : i ≤ w) :
    restrict w s (index w i) = s i := by
  simp [restrict,index_val hi]

theorem restrict_update (s : Store) {i : ℕ} (hi : i ≤ w) (a : ℕ) :
    restrict w (Function.update s i a) = Function.update (restrict w s) (index w i) a := by
  funext j
  by_cases eq : j = index w i
  · subst j
    rw [restrict_at _ hi, Function.update_self, Function.update_self]
  · have ne : j.val ≠ i := fun h => eq (Fin.ext (h.trans (index_val hi).symm))
    simp [restrict, Function.update_of_ne ne, Function.update_of_ne eq]

theorem restrict_input (w n : ℕ) : restrict w (input 0 n) = input 0 n := by
  funext i
  simp [restrict,input, Fin.val_eq_zero_iff]

theorem lower_forward (bound : ∀ q, used (M q) ≤ w) {q s} (h : Halts M q s) :
    Halts (lower w M) q (restrict w s) := by
  induction h with
  | done op => exact .done (by simp [lower,op])
  | @inc q s i d op _ ih =>
    have hi : i ≤ w := by simpa only [op,used] using bound q
    rw [restrict_update _ hi] at ih
    apply Halts.inc (i := index w i) (l := d) (by simp [lower,op])
    rwa [restrict_at _ hi]
  | @zero q s i z p op hz _ ih =>
    have hi : i ≤ w := by simpa only [op,used] using bound q
    exact .zero (i := index w i) (p := p) (by simp [lower,op])
      (by rwa [restrict_at _ hi]) ih
  | @pos q s i z p op hp _ ih =>
    have hi : i ≤ w := by simpa only [op,used] using bound q
    rw [restrict_update _ hi] at ih
    apply Halts.pos (i := index w i) (z := z) (p := p) (by simp [lower,op])
      (by rwa [restrict_at _ hi])
    rwa [restrict_at _ hi]

theorem lower_back (bound : ∀ q, used (M q) ≤ w) {q t} (h : Halts (lower w M) q t) :
    ∀ s, restrict w s = t → Halts M q s := by
  induction h with
  | @done q t op =>
    intro s _
    apply Halts.done
    cases hm : M q <;> simp [lower,hm] at op ⊢
  | @inc q t i d op _ ih =>
    intro s hs
    subst t
    cases hm : M q with
    | halt | branch => simp [lower,hm] at op
    | inc j e =>
      have hj : j ≤ w := by simpa only [hm,used] using bound q
      simp only [lower,hm,Instr.inc.injEq] at op
      obtain ⟨rfl,rfl⟩ := op
      exact .inc hm (ih _ (by rw [restrict_update _ hj,restrict_at _ hj]))
  | @zero q t i z p op hz _ ih =>
    intro s hs
    subst t
    cases hm : M q with
    | halt | inc => simp [lower,hm] at op
    | branch j a b =>
      have hj : j ≤ w := by simpa only [hm,used] using bound q
      simp only [lower,hm,Instr.branch.injEq] at op
      obtain ⟨rfl,rfl,rfl⟩ := op
      rw [restrict_at _ hj] at hz
      exact .zero hm hz (ih _ rfl)
  | @pos q t i z p op hp _ ih =>
    intro s hs
    subst t
    cases hm : M q with
    | halt | inc => simp [lower,hm] at op
    | branch j a b =>
      have hj : j ≤ w := by simpa only [hm,used] using bound q
      simp only [lower,hm,Instr.branch.injEq] at op
      obtain ⟨rfl,rfl,rfl⟩ := op
      rw [restrict_at _ hj] at hp
      exact .pos hm hp (ih _ (by rw [restrict_update _ hj, restrict_at _ hj]))

theorem lower_iff (bound : ∀ q, used (M q) ≤ w) (pc : L) (s : Store) :
    Halts (lower w M) pc (restrict w s) ↔ Halts M pc s :=
  ⟨fun h => lower_back bound h _ rfl, lower_forward bound⟩

theorem finite_program {D : ℕ → Prop} (h : REPred D) :
    ∃ (w : ℕ) (L : Type) (_ : Fintype L) (M : L → Instr (Fin (w+1)) L) (pc : L),
      ∀ n, Halts M pc (input 0 n) ↔ D n := by
  obtain ⟨P,hp⟩ := program_for_re h
  let w := limit (scanner P)
  refine ⟨w,Scan P.Lab,inferInstance,lower w (scanner P),embed P.entry,fun n => ?_⟩
  rw [← restrict_input w n, lower_iff (limit_ge (scanner P))]
  exact hp n

theorem realize {D : ℕ → Prop} (h : REPred D) :
    ∃ (R L : Type) (_ : Fintype R) (_ : Fintype L) (de : DecidableEq R)
      (M : L → Instr R L) (pc : L) (i : R),
      ∀ n, @Halts R L de M pc (@input R de i n) ↔ D n := by
  obtain ⟨w,L,f,M,pc,h⟩ := finite_program h
  exact ⟨Fin (w+1),L,inferInstance,f,inferInstance,M,pc,0,h⟩

/-- One fixed finite register machine, one input register initially n,
all other registers initially zero, and an RE-complete halting domain. -/
theorem exists_machine :
    ∃ (R L : Type) (_ : Fintype R) (_ : Fintype L) (de : DecidableEq R)
      (M : L → Instr R L) (pc : L) (i : R),
      Conditional.REComplete (fun n => @Halts R L de M pc (@input R de i n)) := by
  obtain ⟨p,hp⟩ := Conditional.complete_domain
  obtain ⟨R,L,fr,fl,de,M,pc,i,h⟩ := realize hp.1
  refine ⟨R,L,fr,fl,de,M,pc,i,?_⟩
  have eq := funext fun n => propext (h n)
  rw [eq]
  exact hp

end SLC.Universal
