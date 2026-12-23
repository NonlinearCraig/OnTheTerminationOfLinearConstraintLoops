import SLC.Paper.FirstComponent

/-!
# Prefix length bound for the prescribed-start reduction

An even edge costs at least 1-h and the following odd edge at least
1+h. This is independent of whether the signal has finitely many
positive values. The estimate applies from any reached phase-zero state.
-/

namespace SLC.FirstComponent

variable {Y : Type} {A : Data Y} {D : ℝ → Prop} {L : ℕ}

private theorem pair_cost
    (bound : ∀ h j y, 0 ≤ h → Path A h j y → A.signal y ≤ h)
    {x z t : State Y} (rx : Reach A D L x) (hp : x.p = 0)
    (e : Edge A D L x z) (f : Edge A D L z t) :
    t.p = 0 ∧ t.c + 2 ≤ x.c := by
  obtain ⟨_,path,_⟩ := phases rx
  have phase : z.p = z.s := by rw [e.flip,hp,sub_zero,e.reserve]
  have odd := f.safety
  rw [phase,e.scale] at odd
  constructor
  · rw [f.flip,phase,sub_self]
  · linarith only [odd,e.charge,bound _ _ _ e.source.scale path]

theorem prefix_bound
    (bound : ∀ h j y, 0 ≤ h → Path A h j y → A.signal y ≤ h)
    {n : ℕ} (w : ℕ → State Y) (rw₀ : Reach A D L (w 0)) (hp : (w 0).p = 0)
    (edges : ∀ i < n, Edge A D L (w i) (w (i+1))) :
    n ≤ 2*⌊(w 0).c / 2⌋₊ + 1 := by
  have rounds (j : ℕ) (len : 2*j ≤ n) :
      Reach A D L (w (2*j)) ∧ (w (2*j)).p = 0 ∧
      0 ≤ (w (2*j)).c ∧ (w (2*j)).c + 2*(j : ℝ) ≤ (w 0).c := by
    induction j with
    | zero =>
      have c : 0 ≤ (w 0).c := by
        generalize w 0 = x at rw₀ ⊢
        cases rw₀ with
        | start b _ _ _ _ => exact b.clock
        | step _ e => exact e.target.clock
      exact ⟨rw₀,hp,c,by simp⟩
    | succ j ih =>
      obtain ⟨r,p,_,small⟩ := ih (by omega)
      have e := edges (2*j) (by omega)
      have f := edges (2*j+1) (by omega)
      obtain ⟨z,cost⟩ := pair_cost bound r p e f
      rw [show 2*(j+1)=2*j+1+1 by omega,Nat.cast_succ]
      exact ⟨(r.step e).step f,z,f.target.clock,by linarith only [small,cost]⟩
  obtain ⟨_,_,nn,cost⟩ := rounds (n/2) (by omega)
  have k : n/2 ≤ ⌊(w 0).c / 2⌋₊ := Nat.le_floor (by linarith only [cost,nn])
  omega

theorem terminates
    (bound : ∀ h j y, 0 ≤ h → Path A h j y → A.signal y ≤ h)
    {x : State Y} (rx : Reach A D L x) (hp : x.p = 0) : ¬ RunFrom (Edge A D L) x := by
  rintro ⟨w,rfl,e⟩
  have h := prefix_bound bound (n := 2*⌊(w 0).c / 2⌋₊ + 2) w rx hp (fun i _ => e i)
  omega

end SLC.FirstComponent
