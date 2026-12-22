module

public import XXZ.FilmSeed

/-!
# A single physical insertion on the last left column
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Transfer

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {w : ℕ} {d : Type} [Fintype d] [DecidableEq d]
  {V : Bool → Col w → Mat d} {ρ : Bool → Mat d}


variable [NeZero w]

def leftPart (V : Bool → Col w → Mat d) (s : Bool) (k : ℕ) :=
  beginWith (k+1) k (route V s (k+1+k))

def rightPart (V : Bool → Col w → Mat d) (s : Bool) (k : ℕ) :=
  endWith (k+1) k (route V s (k+1+k))

def puncture (V : Bool → Col w → Mat d) (s b : Bool) (k : ℕ) (a : Option Axis) :=
  stampAt (centerBit k) (tip w b) a (route V s (k+1+k))

def leftHit (V : Bool → Col w → Mat d) (s b : Bool) (k : ℕ) (a : Option Axis) :=
  beginWith (k+1) k (puncture V s b k a)

omit [Fintype d] [DecidableEq d] in
theorem right_plain (V : Bool → Col w → Mat d) (s b : Bool) (k : ℕ) (a : Option Axis) :
    endWith (k+1) k (puncture V s b k a) = rightPart V s k := by
  funext j
  have h : Fin.natAdd (k+1) j ≠ centerBit k := by
    intro he
    have := congrArg Fin.val he
    simp [centerBit] at this
    omega
  simp [endWith,puncture,stampAt,h,rightPart]

omit [Fintype d] [DecidableEq d] in
theorem left_plain (V : Bool → Col w → Mat d) (s b : Bool) (k : ℕ) (a : Option Axis) :
    dropEdge true (leftHit V s b k a) = dropEdge true (leftPart V s k) := by
  funext j
  have h : Fin.castAdd k j.castSucc ≠ centerBit k := by
    intro he
    have := congrArg Fin.val he
    simp [centerBit] at this
    omega
  simp [dropEdge,beginWith,leftHit,puncture,stampAt,h,leftPart]

omit [Fintype d] [DecidableEq d] in
theorem marked_at (V : Bool → Col w → Mat d) (s b : Bool) (k : ℕ) (a : Option Axis) :
    leftHit V s b k a (outEdge true k) =
      stamp (tip w b) a (V (Strip.shift s k)) := by
  simp [leftHit,beginWith,puncture,stampAt,outEdge,centerBit,route]

variable {s b : Bool} {r g : ℕ} {p : Strip.Lanes.Rows} {ts : Strip.Lanes.Slices}
  {W : Bool → Col w → Mat (Fin r)} {σ : Mat (Fin r)}

theorem last_tape {f : Tag w} {a : Option Axis}
    (h : Tape true b (dropEdge true (leftPart W s k))
      (dropEdge true (leftPart W s k)) σ p)
    (h₁ : Labeled r ts (W (Strip.shift s k)) (initial w))
    (h₂ : Labeled r ts (stamp (tip w b) a (W (Strip.shift s k))) f)
    (hw : 2^w*2 ≤ 16) (hg : r*4^k ≤ 2^g)
    (hi : approved r k g p (openLetters r true b ts (initial w)) (openLetters r true b ts f) = true) :
    Tape true b (leftPart W s k) (leftHit W s b k a) σ
      (quartet r k g p (openLetters r true b ts (initial w)) (openLetters r true b ts f)) := by
  refine Tape.advance ?_ h₁ ?_ hw hg hi
  · rw [left_plain]; exact h
  · rw [marked_at]; exact h₂

end SquareBand.Film
