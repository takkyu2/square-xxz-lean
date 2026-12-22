module

public import XXZ.LoomPaid

/-!
# Combining adjacent batches without unfolding their arithmetic
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Weld.Loom

open Matrix Finset SquareBand.Strip SquareBand.Strip.Lanes
open scoped MatrixOrder

variable {r n k m a b c d : ℕ} {x y z : Rows}

namespace Board
variable (p : Board)

def Piece (f : ℕ → Bool) (l m : ℕ) := ∀ i, l ≤ i → i < m → f i = true

theorem Piece.part {f : ℕ → Bool} {l m : ℕ}
    (he : Test.each (m-l) fun j => f (l+j)) : Piece f l m := by
  intro i hi hu
  have h := Test.each_iff.mp he ⟨i-l,by omega⟩
  change f (l+(i-l)) = true at h
  rwa [Nat.add_sub_of_le hi] at h

theorem Piece.glue {f : ℕ → Bool} {l m : ℕ} (hx : Piece f l m) (hy : Piece f m n) :
    Piece f l n := by
  intro i hi hu
  rcases lt_or_ge i m with hl|hl
  · exact hx i hi hl
  exact hy i hl hu

theorem Piece.all {f : ℕ → Bool} (hx : Piece f 0 n) : Test.each n f :=
  Test.each_iff.mpr fun i => hx i (Nat.zero_le _) i.isLt

variable (l : Line)

def fits (i : ℕ) := p.checkArm (l.toCol i) (l.fromCol i) (l.normal i) (l.signed i)

theorem line_ok (hu : Piece (p.fits l) 0 n)
    (hd : distinct n l.fromCol && distinct n l.toCol) :
    p.checkLine l n := Bool.and_eq_true _ _ |>.mpr ⟨hd,hu.all⟩

def matchPrice (n : ℕ) (q : ℕ → ℤ) (i : ℕ) := p.costH l n i == q i

theorem charged {q : ℕ → ℤ} (hc : Piece (p.matchPrice l n q) 0 n) (i : Fin n) :
    p.costH l n i = q i := eq_of_beq (hc i (Nat.zero_le _) i.isLt)

end Board

end XY.Square.Weld.Loom
