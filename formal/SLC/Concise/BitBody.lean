import SLC.Concise.BitLinear

/-! # The fixed rows of the one-bit construction -/

namespace SLC.Bit
open Grid Selectors Finset
noncomputable section

variable {v m d k : ℕ}

theorem si_ne (i : Fin m) : (si i : Fin (size m d)) ≠ eta :=
  fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)

theorem yi_ne (i : Fin d) : (yi i : Fin (size m d)) ≠ eta :=
  fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h)

private theorem side (S : System v m d k) (u : W (size m d) → W (size m d) → W (size m d))
    (a : Linear eta (fun x y => u x y 0))
    (b : ∀ j, Linear eta (fun x y => sel (u x y) j))
    (c : ∀ j, Linear eta (fun x y => pos (u x y) j)) :
    Poly eta (fun x y => Side S (u x y)) := by
  unfold Side
  refine Poly.and (Poly.all (fun j => ?_)) (Poly.and ?_ (Poly.and (Poly.all (fun i => ?_)) ?_))
  · simpa only [Int.cast_zero] using Poly.lower 0 (b j)
  · simpa only [Int.cast_one] using Poly.equal 1 (Linear.sum b)
  · exact Poly.lower (S.G.b i) (Linear.sum (fun j => (c j).mul (S.G.A i j)))
  · exact Poly.eq a (Linear.sum fun j => (b j).mul (S.sign j))

private theorem flow {u : W (size m d) → W (size m d) → W (size m d)}
    (b : ∀ j, Linear eta (fun x y => sel (u x y) j))
    (f : Fin m → Fin v) (a : Fin v) :
    Linear eta (fun x y => mass f (sel (u x y)) a) := by
  unfold mass
  apply Linear.sum
  intro j
  by_cases h : f j = a
  · simpa only [if_pos h] using b j
  · simp only [if_neg h]
    exact Linear.nil

private theorem updates (S : System v m d k) : Poly eta (Feed S) := by
  change Poly eta (fun x y => Feed S x y)
  unfold Feed
  refine Poly.and (Poly.all fun i => ?_) (Poly.all fun i => ?_)
  · exact Poly.eq (Linear.right (yi_ne i)) (Linear.add
      (Linear.sum (fun j => (Linear.left (yi j)).mul (S.G.L i j)))
      (Linear.sum (fun j => (Linear.left (si j)).mul (S.G.offset j i))))
  · exact Poly.eq (flow (u := fun x _ => x) (fun j => Linear.left (si j)) S.G.dst i)
      (flow (u := fun _ y => y) (fun j => Linear.right (si_ne j)) S.G.src i)

private theorem choose_bit (l : Fin m → Bool) :
    Poly (eta (m := m) (d := d)) (Gates l) := by
  change Poly eta (fun x y => Gates l x y)
  unfold Gates
  apply Poly.all
  intro i
  cases h : l i
  · simpa only [sel,Bool.false_eq_true,if_false,Int.cast_one] using
      Poly.upper 1 ((Linear.right (si_ne (d := d) i)).add (Linear.left eta))
  · exact Poly.le (Linear.right (si_ne i)) (Linear.left eta)

theorem body (S : System v m d k) (l : Fin m → Bool) :
    Poly eta (Body S l) := by
  change Poly eta (fun x y => Body S l x y)
  unfold Body
  refine Poly.and (side S (fun x _ => x) (Linear.left 0)
    (fun i => Linear.left (si i)) (fun i => Linear.left (yi i))) ?_
  refine Poly.and (side S (fun _ y => y) (Linear.right (Fin.succ_ne_zero _).symm)
    (fun i => Linear.right (si_ne i)) (fun i => Linear.right (yi_ne i))) ?_
  refine (updates S).and (Poly.and ?_ (Poly.and ?_ (choose_bit l)))
  · simpa only [Int.cast_zero] using
      (Poly.lower 0 (Linear.left (i := eta) (eta (m := m) (d := d))))
  · simpa only [Int.cast_one] using
      (Poly.upper 1 (Linear.left (i := eta) (eta (m := m) (d := d))))

end
end SLC.Bit
