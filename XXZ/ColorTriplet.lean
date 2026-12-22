module

public import XXZ.ColorRoute

/-!
# Splitting the absolute remainder into three disjoint ranges
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dots.Prism

open Finset Matrix Instrument Pulse.Axis Pulse.Iso Bands
open scoped ComplexOrder

variable {L n m : ℕ} {t K d : ℝ} {ψ φ : Wave (Site L)} {w : World} {i j : Site w.L}

variable {D : Index} {q : Bool} {c e u v : ℤ} {A : Test} {k : ℕ} {G : Sheet}

variable {S T : Signal} {a b x y : ℝ}

namespace Curves

variable {F : Line} {i j z : ℤ} {h : ℕ}


theorem triplet {B : Edge} {k p u v : ℕ}
    (a : floorBound (B.row k) 1 11520 p)
    (b : floorBound (B.row k) 11521 11520 u)
    (c : floorBound (B.row k) 23041 11519 v)
    (hle : ((p+(u+v):ℕ):ℤ) ≤ B.scalar k + B.row k 0) : RowOK B k :=
  by
  have one (f : ℕ → ℤ) {i n p j m r l : ℕ}
      (ha : floorBound f i n p) (hb : floorBound f j m r)
      (e : i+n=j) (d : n+m=l) : floorBound f i l (p+r) := by
    subst j
    subst l
    exact ha.extend hb
  have hbc := one _ (l:=23039) b c (by decide +kernel) (by decide +kernel)
  have habc := one _ (l:=34559) a hbc (by decide +kernel) (by decide +kernel)
  exact row habc hle

end Curves

end XY.Square.Dots.Prism
