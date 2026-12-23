import SLC.UniversalPair

/-!
# Exact execution prefixes of a fixed register machine

A step cannot leave a halting label. A prefix can end there. Every
instruction increases the sum of registers by at most one.
-/

namespace SLC.Universal

open SLC.Register

variable {R L : Type} [DecidableEq R]

def advance (M : L → Instr R L) (q : L) (x : R → ℕ) :
    Option (L × (R → ℕ)) :=
  match M q with
  | .halt => none
  | .inc i d => some (d, Function.update x i (x i + 1))
  | .branch i z p =>
    if x i = 0 then some (z,x) else some (p, Function.update x i (x i - 1))

inductive Steps (M : L → Instr R L) : ℕ → L → (R → ℕ) → L → (R → ℕ) → Prop
  | nil (q x) : Steps M 0 q x q x
  | cons {n q x l y r z} :
      advance M q x = some (l,y) → Steps M n l y r z → Steps M (n+1) q x r z

def valid (M : L → Instr R L) (pc : L) (i j : R) (p e t : ℕ) : Prop :=
  ∃ q x, Steps M t pc (pairInput i j p e) q x

variable {M : L → Instr R L} {q l r : L} {x y z : R → ℕ} {n : ℕ}

theorem Steps.truncate (h : Steps M n q x l y) (k : ℕ) (hk : k ≤ n) :
    ∃ r z, Steps M k q x r z := by
  induction h generalizing k with
  | nil a s =>
    have : k = 0 := by omega
    subst k
    exact ⟨a,s,.nil _ _⟩
  | cons step _ ih =>
    cases k with
    | zero => exact ⟨_,_,.nil _ _⟩
    | succ k =>
      obtain ⟨r,z,t⟩ := ih k (by omega)
      exact ⟨r,z,.cons step t⟩

theorem truncate (M : L → Instr R L) (pc : L) (i j : R) (p e a b : ℕ) (h : a ≤ b) :
    valid M pc i j p e b → valid M pc i j p e a := by
  rintro ⟨q,x,t⟩
  exact t.truncate a h

theorem prefix_succ (M : L → Instr R L) (q : L) (x : R → ℕ) (n : ℕ) :
    (∃ r z, Steps M (n+1) q x r z) ↔
      ∃ l y, advance M q x = some (l,y) ∧ ∃ r z, Steps M n l y r z := by
  constructor
  · rintro ⟨r,z,t⟩
    cases t with
    | cons step tail => exact ⟨_,_,step,r,z,tail⟩
  · rintro ⟨l,y,step,r,z,tail⟩
    exact ⟨r,z,.cons step tail⟩

theorem halted_bound (h : Halts M q x) : ∃ n, ¬ ∃ r z, Steps M n q x r z := by
  induction h with
  | done op => exact ⟨1, by simp [prefix_succ,advance,op]⟩
  | inc op _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1, by simpa [prefix_succ,advance,op] using hn⟩
  | zero op hz _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1, by simpa [prefix_succ,advance,op,hz] using hn⟩
  | pos op hp _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1, by simpa [prefix_succ,advance,op,hp.ne'] using hn⟩

theorem prefix_of_nonhalt (h : ¬ Halts M q x) (n : ℕ) : ∃ r z, Steps M n q x r z := by
  induction n generalizing q x with
  | zero => exact ⟨_,_,.nil _ _⟩
  | succ n ih =>
    rw [prefix_succ]
    cases op : M q with
    | halt => exact (h (.done op)).elim
    | inc i d =>
      exact ⟨d,_,by simp [advance,op],ih (fun t => h (.inc op t))⟩
    | branch i a b =>
      by_cases hx : x i = 0
      · exact ⟨a,x,by simp [advance,op,hx],ih (fun t => h (.zero op hx t))⟩
      · exact ⟨b,_,by simp [advance,op,hx],ih (fun t => h (.pos op (Nat.pos_of_ne_zero hx) t))⟩

theorem all_iff (M : L → Instr R L) (pc : L) (i j : R) (p e : ℕ) :
    (∀ t, valid M pc i j p e t) ↔ ¬ Halts M pc (pairInput i j p e) := by
  constructor
  · intro hs h
    obtain ⟨n,hn⟩ := halted_bound h
    exact hn (hs n)
  · exact fun h t => prefix_of_nonhalt h t

variable [Fintype R]

theorem update_bound (x : R → ℕ) (i : R) (k : ℕ) (hk : k ≤ x i + 1) :
    (∑ r, Function.update x i k r) ≤ (∑ r, x r) + 1 := by
  calc
    _ ≤ ∑ r, (x r + if r = i then 1 else 0) := by
      apply Finset.sum_le_sum
      intro r _
      by_cases h : r = i
      · subst r
        simpa using hk
      · simp [h]
    _ = _ := by simp [Finset.sum_add_distrib]

theorem advance_bound (h : advance M q x = some (l,y)) :
    (∑ i, y i) ≤ (∑ i, x i) + 1 := by
  unfold advance at h
  split at h
  · contradiction
  · cases h
    exact update_bound x _ _ le_rfl
  · split at h
    · cases h
      exact Nat.le_succ _
    · cases h
      exact update_bound x _ _ (by omega)

theorem Steps.sum_bound (h : Steps M n q x l y) :
    (∑ i, y i) ≤ (∑ i, x i) + n := by
  induction h with
  | nil => simp
  | cons step _ ih =>
    have := advance_bound step
    omega

theorem pair_sum {i j : R} (h : i ≠ j) (p e : ℕ) :
    (∑ r, pairInput i j p e r) = p + e := by
  calc
    _ = ∑ r, ((if r = i then p else 0) + if r = j then e else 0) := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hr : r = i
      · subst r
        simp [pairInput,h]
      · simp [pairInput,hr]
    _ = _ := by simp [Finset.sum_add_distrib]

theorem Steps.input_bound {i j : R} {p e : ℕ} (t : Steps M n q (pairInput i j p e) l y)
    (h : i ≠ j) : (∑ r, y r) ≤ p + e + n := by
  simpa [pair_sum h] using t.sum_bound

end SLC.Universal
