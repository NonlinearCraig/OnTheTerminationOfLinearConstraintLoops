import SLC.Paper.TapeSweep

/-!
# Every completed sweep implements one synchronous transition

A finite prefix represents an infinite zero-padded column stream. A
radius-one rule fixing zero can increase the stored width by at most one.
-/

namespace SLC.Sweep
open StackCode

variable {A L X : Type} (z o : A) (r : Rule A L)

def word (c : ℕ → A) (j : ℕ) : ℕ → List A
  | 0 => []
  | t+1 => c j :: word c (j+1) t

def prev (c : ℕ → A) (j : ℕ) : A := if j = 0 then o else c (j-1)

theorem update_word (g : Local A) (c d : ℕ → A)
    (step : ∀ i, g (prev o c i) (c i) (c (i+1)) = d i)
    (j t : ℕ) (h : ∀ k ≥ j+t+1, c k = z) :
    update z g (prev o c j) (c j) (word c (j+1) t) = word d j (t+2) := by
  induction t generalizing j with
  | zero =>
    have a := step j
    have b := step (j+1)
    rw [h (j+1) (by omega)] at a
    rw [show prev o c (j+1) = c j by simp [prev],h (j+1) (by omega),h (j+1+1) (by omega)] at b
    simp only [word,update,a,b]
  | succ t ih =>
    rw [word,update,step,word]
    have e := ih (j+1) (fun k hk => h k (by omega))
    rw [show prev o c (j+1) = c j by simp [prev]] at e
    exact congrArg (List.cons (d j)) e

variable (f : X → X) (pc : X → L) (cols : X → ℕ → A)

structure Implements : Prop where
  control : ∀ x, (r (pc x) (cols x 0)).1 = pc (f x)
  columns : ∀ x k, (r (pc x) (cols x 0)).2 (prev o (cols x) k)
    (cols x k) (cols x (k+1)) = cols (f x) k
  blank : ∀ q a, (r q a).2 z z z = z

def Represents (x : X) (y : Board A L) : Prop :=
  ∃ n : ℕ, ∃ pad : List (Option A), (∀ k ≥ n+1, cols x k = z) ∧
    y = showWord pad (.inl (pc x)) (word (cols x) 0 (n+1))

variable {z o r f pc cols}

theorem Implements.block (h : Implements z o r f pc cols) (O : L → Prop)
    (x : X) (y : Board A L) (e : Represents z pc cols x y) :
    (O (pc x) ↔ light O y.state) ∧
      ∃ n : ℕ, Represents z pc cols (f x) ((move z o r)^[n+1] y) ∧
        ∀ i < n, ¬ light O ((move z o r)^[i+1] y).state := by
  obtain ⟨n,pad,stop,rfl⟩ := e
  rw [word]
  refine ⟨Iff.rfl,?_⟩
  obtain ⟨m,finish,dark⟩ :=
    (cycle z o r O pad (pc x) (cols x 0) (word (cols x) 1 n)).duration
  refine ⟨m,?_,fun i hi => ?_⟩
  · rw [Function.iterate_succ_apply,finish,h.control]
    have eq := update_word z o _ _ _ (h.columns x) 0 n (by simpa using stop)
    rw [show prev o (cols x) 0 = o by simp [prev]] at eq
    rw [eq]
    refine ⟨n+1,none::pad,fun k hk => ?_,rfl⟩
    rw [← h.columns]
    have a : prev o (cols x) k = z := by
      rw [prev,if_neg (by omega),stop _ (by omega)]
    rw [a,stop k (by omega),stop (k+1) (by omega),h.blank]
  · rw [Function.iterate_succ_apply]
    exact dark i hi

end SLC.Sweep
