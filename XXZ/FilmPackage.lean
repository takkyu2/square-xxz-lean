module

public import XXZ.FilmCodec

/-!
# A checked triple of unrounded, coupling and rounded matrices
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Lanes

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}


structure Package (n : ℕ) where
  exactCost : Mat (Row n)
  attach : Mat (Row n)
  approximate : Mat (Row n)
  valid : TestedAt exactCost attach approximate

abbrev Family (n : ℕ) := Bool → Bool → Axis → Package n

def familyK (P : Family n) : Data n := fun d b a => (P d b a).exactCost
def familyA (P : Family n) : Data n := fun d b a => (P d b a).attach
def familyE (P : Family n) : Data n := fun d b a => (P d b a).approximate

theorem family_tested (P : Family n) : Tested (familyK P) (familyA P) :=
  fun d b a => (P d b a).valid.certified

def makePort (hm : m ≤ 128) (e : Row n ≃ Fin m)
    {neg : Bool} {p q z x : List ℕ}
    (hu : (1 - (realRect m m 52 (2^50) x)ᴴ * realRect m m 52 (2^50) x).PosSemidef)
    (hp : p.length = m) (ht : weightTest (2^52) p = true)
    (hq : (matrix m m 58 q)ᵀ = parity neg • matrix m m 58 q)
    (hc : ∀ i, ∑ j, |matrix m m 58 q i j| ≤ 22 * (↑(2*(2^50):ℕ):ℤ))
    (h : Interval m 58 58 (2^50) p q 0 m z) : Package n :=
  ⟨_,_,_,useData hm e hu hp ht hq hc h⟩

def triple (P Q R : Package n) (a : Axis) := if a = 0 then P else if a = 1 then Q else R

end SquareBand.Film
