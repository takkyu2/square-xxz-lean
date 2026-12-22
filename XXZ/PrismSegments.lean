module

public import XXZ.PrismSummed

/-!
# Segmenting a large double sum into bounded kernel checks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {x y z u v : ℕ} {p : ℕ → Cell}

variable {D : Index} {l r z z' : Spins.Terms}

theorem Compiled.split {k : ℕ}
    (a : Compiled D (l.take k) r z) (b : Compiled D (l.drop k) r z') :
    Compiled D l r (z++z') := by
  have he := a.left b
  rwa [List.take_append_drop] at he

theorem Compiled.cons (l : Spins.Terms) (r : Spins.Terms) (i k : ℕ)
    (a : Compiled D ((l.drop i).take k) r z) (b : Compiled D (l.drop (i+k)) r z') :
    Compiled D (l.drop i) r (z++z') :=
  Compiled.split a (by rw [List.drop_drop]; exact b)

theorem Compiled.last (l r : Spins.Terms) (i k : ℕ) (h : (l.drop i).length ≤ k)
    (a : Compiled D ((l.drop i).take k) r z) :
    Compiled D (l.drop i) r z := by
  rwa [List.take_of_length_le h] at a

def shortList : ℕ → ℕ → Spins.Terms
  | 0,_ => []
  | n+1,x =>
    (Nat.land x 8388607,Int.sub (Int.ofNat (Nat.land (Nat.shiftRight x 23) 33554431)) 16777216)::
      shortList n (Nat.shiftRight x 48)

end XY.Square.Dots.Prism
