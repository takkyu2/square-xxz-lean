module

public import XXZ.LoomPayoff

/-!
# Physical bits and the two moves at the middle column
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

open XY.Square.Weld.Frame

variable {L R : StripLabels} {l r : Wing ℤ} {f : Chart} {P : Words} {u : Tape ℤ}


def flagLow : Small → ℤ := ![0,1,0,0,1,0,1,0]

def bitsAt (x : Tail) := (flagLow x.1,flagLow x.2)

def Painted (k : ℕ) (f : Chart) := ∀ m h, p.readAll (f m h) k = flagLow m

def shows (n d : ℕ) (l r : Wing ℤ) (L R : StripLabels) :=
  Test.each n fun i =>
    let x := L.visible R i
    bitsAt x.2.1 == l.2 && bitsAt x.2.2 == r.2 &&
      flagLow x.1 == (bif Nat.ble d i then 1 else 0)

def bump (u : Tape ℤ) : Tape (Bar 7) :=
  fun h j => if j = (3:Fin 7).castSucc then u h else 0

theorem bump_send (j : ℕ) :
    bump (send k j (1:ℤ)) = send k j center := by
  funext h v
  simp only [bump,send,mark,Pi.add_apply,Pi.neg_apply,ite_apply,Pi.zero_apply,
    center,XY.Square.Weld.dot]
  split_ifs <;> norm_num

theorem bump_mark :
    bump (mark k (-1:ℤ)) = mark k (-center) := by
  funext h v
  simp only [bump,mark,Pi.neg_apply,ite_apply,Pi.zero_apply,center,XY.Square.Weld.dot]
  split_ifs <;> norm_num

theorem vertical_bit (hu : u k = -1) (l r : Wing ℤ) (i : Fin 7) :
    rowV l r 1 i + bump u k i.castSucc = rowV l r 0 i := by
  fin_cases i <;> simp [rowV,bump,hu,Fin.castSucc]

theorem stamp (hk : p.Painted k f) (a : Tail) (c : Hidden p.display k l.1)
    (ha : bitsAt a = l.2) : paintWing p.readAll k (traceSide f a c) = l := by
  change (p.display c.1.1 k,p.readAll (f a.1 c.2.1) k,p.readAll (f a.2 c.2.2) k) = l
  rw [c.1.2,hk _ _,hk _ _]
  exact Prod.ext rfl ha

theorem render (hk : p.Painted k f) (h : shows n d l r L R)
    (c : Surround p.display k l r) (i : Fin n) :
    rowAt p.readAll k (windowV f (assigned L R n) (c,i)) =
      rowV l r (if above d i then 1 else 0) := by
  have hs := Test.each_iff.mp h i
  simp only [Bool.and_eq_true,beq_iff_eq] at hs
  rw [windowV,seen,readV]
  change rowV (paintWing _ _ (traceSide _ (L.visible R i).2.1 c.2.1))
    (paintWing _ _ (traceSide _ (L.visible R i).2.2 c.2.2))
    (p.readAll (f (L.visible R i).1 c.1) k) = _
  rw [p.stamp hk _ _ hs.1.1,p.stamp hk _ _ hs.1.2,hk _ _,hs.2]
  simp [above]

end Board

end XY.Square.Weld.Loom
