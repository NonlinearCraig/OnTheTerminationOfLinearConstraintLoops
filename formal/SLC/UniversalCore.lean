import SLC.Register
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option

/-!
# Total subroutines on a register tape

Each fragment has a finite set of labels and a single external return
port. It works in any surrounding program that implements the fragment's
instructions. Register names are natural numbers here. The final program
has finite control, so a later lemma will restrict its register set.
-/

namespace SLC.Universal

open SLC.Register
open Function (update)

abbrev Store := ℕ → ℕ
abbrev Program (L : Type) := L → Instr ℕ L

variable {L K J : Type}

def bump (s : Store) (i : ℕ) : Store := update s i (s i + 1)
def dec (s : Store) (i : ℕ) : Store := update s i (s i - 1)

/-- A finite path of actual register instructions. -/
inductive Route (M : Program L) : L → Store → L → Store → Prop where
  | nil (q s) : Route M q s q s
  | inc {q s i l r t} (op : M q = .inc i l) :
      Route M l (bump s i) r t → Route M q s r t
  | zero {q s i z p r t} (op : M q = .branch i z p) (h : s i = 0) :
      Route M z s r t → Route M q s r t
  | pos {q s i z p r t} (op : M q = .branch i z p) (h : 0 < s i) :
      Route M p (dec s i) r t → Route M q s r t

theorem Route.then_do {M : Program L} {p q r : L} {x y z : Store}
    (a : Route M p x q y) (b : Route M q y r z) : Route M p x r z := by
  induction a with
  | nil => exact b
  | inc op _ ih => exact .inc op (ih b)
  | zero op h _ ih => exact .zero op h (ih b)
  | pos op h _ ih => exact .pos op h (ih b)

theorem Route.halts {M : Program L} {p q : L} {x y : Store}
    (a : Route M p x q y) (b : Halts M q y) : Halts M p x := by
  induction a with
  | nil => exact b
  | inc op _ ih => exact .inc op (ih b)
  | zero op h _ ih => exact .zero op h (ih b)
  | pos op h _ ih => exact .pos op h (ih b)

def rename (f : L → K) : Instr ℕ L → Instr ℕ K
  | .halt => .halt
  | .inc i q => .inc i (f q)
  | .branch i z p => .branch i (f z) (f p)

theorem rename_comp (f : L → K) (g : K → J) (op : Instr ℕ L) :
    rename g (rename f op) = rename (g ∘ f) op := by cases op <;> rfl

structure Fragment where
  Lab : Type
  finite : Fintype Lab
  entry : Option Lab
  code : Lab → Instr ℕ (Option Lab)

attribute [instance] Fragment.finite

def Installed (P : Fragment) (M : Program L) (j : Option P.Lab → L) : Prop :=
  ∀ i, M (j (some i)) = rename j (P.code i)

def Implements (P : Fragment) (f : Store → Store) : Prop :=
  ∀ {L : Type} (M : Program L) (j : Option P.Lab → L), Installed P M j →
    ∀ s, Route M (j P.entry) s (j none) (f s)

def Computes (f : Store → Store) : Prop := ∃ P, Implements P f

def empty : Fragment := ⟨Empty, inferInstance, none, Empty.elim⟩
def increment (i : ℕ) : Fragment :=
  ⟨Unit, inferInstance, some (), fun _ => .inc i none⟩

theorem computes_id : Computes id :=
  ⟨empty, fun _ _ _ s => .nil _ s⟩

theorem computes_inc (i : ℕ) : Computes fun s => bump s i := by
  refine ⟨increment i, ?_⟩
  intro L M j h s
  exact .inc (h ()) (.nil _ _)

def right (P Q : Fragment) : Option Q.Lab → Option (P.Lab ⊕ Q.Lab) :=
  Option.map Sum.inr

def left (P Q : Fragment) : Option P.Lab → Option (P.Lab ⊕ Q.Lab)
  | none => right P Q Q.entry
  | some i => some (.inl i)

def chain (P Q : Fragment) : Fragment where
  Lab := P.Lab ⊕ Q.Lab
  finite := inferInstance
  entry := left P Q P.entry
  code
    | .inl i => rename (left P Q) (P.code i)
    | .inr i => rename (right P Q) (Q.code i)

theorem Computes.then_do {f g : Store → Store} (hf : Computes f) (hg : Computes g) :
    Computes fun s => g (f s) := by
  obtain ⟨P,hp⟩ := hf
  obtain ⟨Q,hq⟩ := hg
  refine ⟨chain P Q, ?_⟩
  intro L M j h s
  have u : Installed P M (j ∘ left P Q) := by
    intro i
    exact (h (Sum.inl i)).trans (rename_comp _ _ _)
  have v : Installed Q M (j ∘ right P Q) := by
    intro i
    exact (h (Sum.inr i)).trans (rename_comp _ _ _)
  exact (hp M _ u s).then_do (hq M _ v (f s))

def loop (i : ℕ) (P : Fragment) : Fragment where
  Lab := Option P.Lab
  finite := inferInstance
  entry := some none
  code
    | none => .branch i none (some P.entry)
    | some l => rename some (P.code l)

def tick (i : ℕ) (f : Store → Store) (x : Store) := f (dec x i)

def times (i : ℕ) (f : Store → Store) (x : Store) := (tick i f)^[x i] x

theorem Computes.loop {f : Store → Store} (hf : Computes f) (i : ℕ)
    (free : ∀ x, f x i = x i) : Computes (times i f) := by
  obtain ⟨P,hp⟩ := hf
  refine ⟨Universal.loop i P, ?_⟩
  intro L M j h s
  have u : Installed P M (j ∘ some) := by
    intro l
    exact (h (some l)).trans (rename_comp _ _ _)
  have go (k : ℕ) (x : Store) (hk : x i = k) :
      Route M (j (some none)) x (j none) ((tick i f)^[k] x) := by
    induction k generalizing x with
    | zero => exact .zero (h none) hk (.nil _ _)
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      apply Route.pos (h none) (by omega)
      apply (hp M _ u (dec x i)).then_do
      apply ih
      simp [free, dec, hk]
  exact go _ s rfl

/-! ## Clearing, transfer and nondestructive copy -/

def clear (i : ℕ) (s : Store) := update s i 0

theorem times_succ {f : Store → Store} {i : ℕ}
    (free : ∀ x, f x i = x i) (s : Store) (hi : 0 < s i) :
    times i f s = times i f (f (dec s i)) := by
  have h : s i = (s i - 1).succ := by omega
  unfold times
  rw [h, Function.iterate_succ_apply, free]
  simp [tick,dec]

theorem times_drain {f : Store → Store} {i : ℕ} (free : ∀ x, f x i = x i)
    (s : Store) : times i f s i = 0 := by
  induction h : s i generalizing s with
  | zero => simp [times, h]
  | succ k ih =>
    rw [times_succ free s (by omega)]
    apply ih
    simp [free, dec,h]

theorem times_value {f : Store → Store} {i j d : ℕ}
    (free : ∀ x, f x i = x i) (ne : j ≠ i) (delta : ∀ x, f x j = x j + d)
    (s : Store) : times i f s j = s j + s i * d := by
  induction h : s i generalizing s with
  | zero => simp [times,h]
  | succ k ih =>
    rw [times_succ free s (by omega), ih _ (by simp [free,dec,h]), delta]
    simp only [dec, Function.update_of_ne ne, Nat.succ_mul]
    omega

theorem computes_clear (i : ℕ) : Computes (clear i) := by
  have he : clear i = times i id := by
    funext s j
    by_cases h : j = i
    · subst j
      rw [times_drain (f := id) (i := i) (fun _ => rfl)]
      simp [clear]
    · rw [times_value (f := id) (d := 0) (fun _ => rfl) h (fun _ => rfl)]
      simp [clear,h]
  rw [he]
  exact computes_id.loop i (fun _ => rfl)

def move (i j : ℕ) := times i (fun s => bump s j)

theorem computes_move {i j : ℕ} (h : i ≠ j) : Computes (move i j) :=
  (computes_inc j).loop i (by intro s; simp [bump,h])

theorem move_add {i j : ℕ} (h : i ≠ j) (s : Store) : move i j s j = s j + s i := by
  unfold move
  rw [times_value (d := 1) (by intro x; simp [bump,h]) h.symm (by intro x; simp [bump])]
  simp

theorem move_keep {i j k : ℕ} (h : i ≠ j) (hi : k ≠ i) (hj : k ≠ j)
    (s : Store) : move i j s k = s k := by
  unfold move
  rw [times_value (d := 0) (by intro x; simp [bump,h]) hi (by intro x; simp [bump,hj])]
  simp

def duplicate (i j : ℕ) := times i (fun s => bump (bump s j) (j+1))

theorem duplicate_free {i j : ℕ} (h : i < j) (s : Store) :
    bump (bump s j) (j+1) i = s i := by
  simp [bump, show i ≠ j+1 by omega, show i ≠ j by omega]

def copy (i j : ℕ) (s : Store) :=
  move (j+1) i (duplicate i j (clear (j+1) (clear j s)))

theorem computes_copy {i j : ℕ} (h : i < j) : Computes (copy i j) :=
  (((computes_clear j).then_do (computes_clear (j+1))).then_do
    (((computes_inc j).then_do (computes_inc (j+1))).loop i (duplicate_free h))).then_do
    (computes_move (by omega : j+1 ≠ i))

theorem copy_out {i j : ℕ} (h : i < j) (s : Store) : copy i j s j = s i := by
  rw [copy, move_keep (by omega) (by omega) (by omega), duplicate]
  rw [times_value (d := 1) (duplicate_free h) (by omega)
    (by intro x; simp [bump])]
  simp [clear, show i ≠ j+1 by omega, show i ≠ j by omega]

theorem copy_keep {i j k : ℕ} (h : i < j) (hk : k < j) (s : Store) :
    copy i j s k = s k := by
  by_cases he : k = i
  · subst k
    rw [copy, move_add (by omega), duplicate, times_drain (duplicate_free h),
      times_value (d := 1) (duplicate_free h) (by omega)
        (by intro x; simp [bump])]
    simp [clear, show i ≠ j+1 by omega, show i ≠ j by omega]
  · rw [copy, move_keep (by omega) (by omega) he, duplicate,
      times_value (d := 0) (duplicate_free h) he
        (by intro x; simp [bump, show k ≠ j+1 by omega, show k ≠ j by omega])]
    simp [clear, show k ≠ j+1 by omega, show k ≠ j by omega]

def replace (i j : ℕ) (s : Store) :=
  if i = j then s else move i j (clear j s)

theorem computes_replace (i j : ℕ) : Computes (replace i j) := by
  unfold replace
  by_cases h : i = j
  · simp only [h, if_true]
    exact computes_id
  · simp only [h, if_false]
    exact (computes_clear j).then_do (computes_move h)

theorem replace_out (i j : ℕ) (s : Store) : replace i j s j = s i := by
  unfold replace
  split
  · next h => rw [h]
  · next h => rw [move_add h]; simp [clear,h]

theorem replace_keep {i j k : ℕ} (hi : k ≠ i) (hj : k ≠ j) (s : Store) :
    replace i j s k = s k := by
  unfold replace
  split
  · rfl
  · next h => rw [move_keep h hi hj]; simp [clear,hj]

end SLC.Universal
