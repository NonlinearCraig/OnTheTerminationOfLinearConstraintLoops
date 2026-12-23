import SLC.UniversalCore
import Mathlib.Computability.Primrec.List

/-!
# Compiling vector primitive recursion

Source registers are below the designated output. A compiled fragment
preserves every register below the output, and it works for arbitrary
contents of all scratch registers.
-/

namespace SLC.Universal

open List.Vector

variable {n m : ℕ}

def read (src : Fin n → ℕ) (s : Store) : List.Vector ℕ n :=
  ofFn fun i => s (src i)

def Builds (f : List.Vector ℕ n → ℕ) : Prop :=
  ∀ (src : Fin n → ℕ) (out : ℕ), (∀ i, src i < out) →
    ∃ P, Computes P ∧ ∀ s, P s out = f (read src s) ∧ ∀ i < out, P s i = s i

theorem read_eq (src : Fin n → ℕ) {x y : Store}
    (h : ∀ i, x (src i) = y (src i)) : read src x = read src y :=
  congrArg ofFn (funext h)

theorem build_get (i : Fin n) : Builds (fun v => v.get i) := by
  intro src out h
  refine ⟨_, computes_copy (h i), fun s => ⟨?_, fun k hk => copy_keep (h i) hk s⟩⟩
  simp [read, copy_out (h i)]

theorem build_zero : Builds (n := 0) (fun _ => 0) := by
  intro src out _
  exact ⟨_, computes_clear out, fun s => ⟨by simp [clear],
    fun i hi => by simp [clear, Nat.ne_of_lt hi]⟩⟩

theorem build_succ : Builds (n := 1) (fun v => v.head.succ) := by
  intro src out h
  refine ⟨_, (computes_copy (h 0)).then_do (computes_inc out),
    fun s => ⟨?_,fun i hi => ?_⟩⟩
  · simp [bump, copy_out (h 0), read]
  · simp [bump, Nat.ne_of_lt hi, copy_keep (h 0) hi]

/-- Prepare k arguments sequentially in fresh, consecutive registers. -/
theorem prepare (g : Fin n → List.Vector ℕ m → ℕ) (hg : ∀ i, Builds (g i))
    (src : Fin m → ℕ) (out : ℕ) (h : ∀ i, src i < out) (k : ℕ) (hk : k ≤ n) :
    ∃ P, Computes P ∧ ∀ s, (∀ i < out, P s i = s i) ∧
      ∀ i : Fin n, i.val < k → P s (out + i.val) = g i (read src s) := by
  induction k with
  | zero => exact ⟨id, computes_id, fun _ => ⟨fun _ _ => rfl, fun _ hi => by omega⟩⟩
  | succ k ih =>
    obtain ⟨P,hp,p⟩ := ih (by omega)
    let a : Fin n := ⟨k,hk⟩
    obtain ⟨Q,hq,q⟩ := hg a src (out+k) (fun i => by have := h i; omega)
    refine ⟨_, hp.then_do hq, fun s => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · exact ((q _).2 i (by omega)).trans ((p s).1 i hi)
    · by_cases e : i.val = k
      · obtain rfl : i = a := Fin.ext e
        have hx := read_eq src (x := P s) (y := s) (fun j => (p s).1 _ (h j))
        exact (q _).1.trans (congrArg (g a) hx)
      · exact ((q _).2 _ (by omega)).trans ((p s).2 i (by omega))

theorem builds_comp {f : List.Vector ℕ n → ℕ} (g : Fin n → List.Vector ℕ m → ℕ)
    (hf : Builds f) (hg : ∀ i, Builds (g i)) :
    Builds (fun v => f (ofFn fun i => g i v)) := by
  intro src out h
  obtain ⟨P,hp,p⟩ := prepare g hg src out h n le_rfl
  obtain ⟨Q,hq,q⟩ := hf (fun i => out + i.val) (out+n) (fun i => Nat.add_lt_add_left i.isLt out)
  refine ⟨_, (hp.then_do hq).then_do (computes_replace (out+n) out),
    fun s => ⟨?_, fun i hi => ?_⟩⟩
  · rw [replace_out, (q _).1]
    exact congrArg f (congrArg ofFn (funext (fun i => (p s).2 i i.isLt)))
  · rw [replace_keep (by omega) (by omega), (q _).2 _ (by omega), (p s).1 i hi]

/-! ## A bounded loop for primitive recursion -/

def args (src : Fin n → ℕ) (out : ℕ) : Fin (n+2) → ℕ :=
  Fin.cases (out+1) (Fin.cases out src)

theorem args_bound {src : Fin n → ℕ} {out : ℕ} (h : ∀ i, src i < out)
    (i : Fin (n+2)) : args src out i < out+3 := by
  cases i using Fin.cases with
  | zero => simp [args]
  | succ i =>
    cases i using Fin.cases with
    | zero => change out < out+3; omega
    | succ i => simpa [args] using (show src i < out+3 by have := h i; omega)

theorem read_cons (a : ℕ) (src : Fin n → ℕ) (s : Store) :
    read (Fin.cases a src) s = s a ::ᵥ read src s := by
  apply List.Vector.ext
  intro i
  cases i using Fin.cases <;> simp [read]

def body (out : ℕ) (Q : Store → Store) (s : Store) :=
  bump (replace (out+3) out (Q s)) (out+1)

theorem body_free {out : ℕ} {Q : Store → Store}
    (h : ∀ s i, i < out+3 → Q s i = s i) (s : Store) :
    body out Q s (out+2) = s (out+2) := by
  simp [body,bump, replace_keep (by omega : out+2 ≠ out+3)
    (by omega : out+2 ≠ out), h _ _ (by omega : out+2 < out+3)]

def recurse (f : List.Vector ℕ n → ℕ) (g : List.Vector ℕ (n+2) → ℕ)
    (v : List.Vector ℕ n) (k : ℕ) : ℕ :=
  Nat.rec (f v) (fun j a => g (j ::ᵥ a ::ᵥ v)) k

theorem builds_prec {f : List.Vector ℕ n → ℕ} {g : List.Vector ℕ (n+2) → ℕ}
    (hf : Builds f) (hg : Builds g) :
    Builds (n := n+1) (fun v => recurse f g v.tail v.head) := by
  intro src out h
  let fromTail : Fin n → ℕ := fun i => src i.succ
  have bound (i : Fin n) : fromTail i < out := h i.succ
  obtain ⟨P,hp,p⟩ := hf fromTail out bound
  obtain ⟨Q,hq,q⟩ := hg (args fromTail out) (out+3) (args_bound bound)
  have loopable : Computes (body out Q) :=
    (hq.then_do (computes_replace (out+3) out)).then_do (computes_inc (out+1))
  have free := body_free (out := out) (Q := Q) (fun s => (q s).2)
  have fits : src 0 < out + 2 := by have := h 0; omega
  let init (s : Store) := copy (src 0) (out+2) (clear (out+1) (P s))
  have init_ok : Computes init :=
    (hp.then_do (computes_clear (out+1))).then_do (computes_copy fits)
  refine ⟨_, init_ok.then_do (loopable.loop _ free), ?_⟩
  intro s
  let run (k : ℕ) := (tick (out+2) (body out Q))^[k] (init s)
  have count : init s (out+2) = s (src 0) := by
    unfold init
    rw [copy_out fits, clear, Function.update_of_ne
      (by have := h 0; omega : src 0 ≠ out+1), (p _).2 _ (h 0)]
  have inv (k : ℕ) : run k out = recurse f g (read fromTail s) k ∧
      run k (out+1) = k ∧ ∀ i < out, run k i = s i := by
    induction k with
    | zero =>
      change init s out = f (read fromTail s) ∧ init s (out+1) = 0 ∧ _
      refine ⟨?_,?_,?_⟩
      · unfold init
        rw [copy_keep fits (by omega), clear, Function.update_of_ne (by omega)]
        exact (p _).1
      · unfold init
        rw [copy_keep fits (by omega)]
        simp [clear]
      · intro i hi
        change init s i = s i
        unfold init
        rw [copy_keep fits (by omega), clear, Function.update_of_ne (by omega)]
        exact (p _).2 i hi
    | succ k ih =>
      let cur := dec (run k) (out+2)
      have next : run (k+1) = body out Q cur := Function.iterate_succ_apply' _ _ _
      have prev (i : ℕ) (hi : i < out+2) : cur i = run k i :=
        Function.update_of_ne (by omega : i ≠ out+2) _ _
      have orig : read fromTail cur = read fromTail s :=
        read_eq _ fun i => (prev _ (by have := bound i; omega)).trans (ih.2.2 _ (bound i))
      rw [next]
      refine ⟨?_,?_,?_⟩
      · unfold body bump
        rw [Function.update_of_ne (by omega), replace_out, (q cur).1]
        unfold args
        rw [read_cons, read_cons, orig, prev (out+1) (by omega),
          prev out (by omega), ih.1, ih.2.1]
        rfl
      · unfold body bump
        rw [Function.update_self, replace_keep (by omega) (by omega),
          (q cur).2 _ (by omega), prev _ (by omega), ih.2.1]
      · intro i hi
        unfold body bump
        rw [Function.update_of_ne (by omega), replace_keep (by omega) (by omega),
          (q cur).2 _ (by omega), prev _ (by omega), ih.2.2 i hi]
  unfold times
  rw [count]
  have spec := inv (s (src 0))
  simp only [read, head_ofFn, tail_ofFn]
  exact ⟨spec.1,spec.2.2⟩

theorem builds_of_prim {f : List.Vector ℕ n → ℕ} (h : Nat.Primrec' f) : Builds f := by
  induction h with
  | zero => exact build_zero
  | succ => exact build_succ
  | get i => exact build_get i
  | comp g _ _ hf hg => exact builds_comp g hf hg
  | prec _ _ hf hg => exact builds_prec hf hg


/-- Compute any binary primitive recursive test from registers zero
and one, store it in register two, and preserve both arguments. -/
theorem binary_program {f : ℕ → ℕ → ℕ} (hf : Primrec₂ f) :
    ∃ P, Computes P ∧ ∀ s, P s 2 = f (s 0) (s 1) ∧ P s 0 = s 0 ∧ P s 1 = s 1 := by
  obtain ⟨P,hp,h⟩ :=
    builds_of_prim (Nat.Primrec'.prim_iff₂.mpr hf) (fun i => i.val) 2 (fun i => i.isLt)
  refine ⟨P,hp,fun s => ⟨?_,(h s).2 0 (by decide),(h s).2 1 (by decide)⟩⟩
  simpa [read] using (h s).1

end SLC.Universal
