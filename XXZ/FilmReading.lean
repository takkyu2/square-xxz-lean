module

public import XXZ.FilmRate

/-!
# Checked transfers without exposed auxiliary labels
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace SquareBand.Film

open Finset Matrix SquareBand.Bath SquareBand.Reflection
open scoped Kronecker
open SquareBand.Strip.Transfer
open SquareBand.Strip.Lanes

variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
  [DecidableEq X] [DecidableEq Y] {n m k : ℕ}
variable {r g : ℕ} {e : Bool} {p q : Rows} {ts us : Slices}


structure Reading (e : Bool) (n : ℕ) (Y : Mat (Fin r)) (p : Rows) : Prop where
  length : p.length = r
  gauge : Gauge e n Y (environment r 1 p 0)

def price (r : ℕ) (p q : Rows) := matrix 1 1 208 (contract r 1 1 p q) 0 0

theorem Seed.read {Z : Mat (Fin r)} (h : Seed e Z p) : Reading e 0 Z p :=
  ⟨h.length,h.gauge _⟩

theorem Reading.bound {Y Z : Mat (Fin r)} {i : ℤ} {c : ℝ}
    (h : Reading true n Y p) (j : Reading false m Z q) (hn : n ≤ 4) (hm : m ≤ 4)
    (hr : r ≤ 32) (he : price r p q = i) (hc : c ≤ (i : ℝ)/2^168 - 1/10^18) :
    c ≤ Strip.Transfer.inner Y Z := by
  have hu := Gauge.pair hn hm h.gauge j.gauge
  have hx : Strip.Transfer.inner (environment r 1 p 0) (environment r 1 q 0) =
      (i:ℝ) / 2^168 :=
    (contract_read hr (by decide : 1 ≤ 64) h.length j.length 0 0).trans
      (congrArg (fun z : ℤ => (z:ℝ)/2^168) he)
  rw [hx,abs_le] at hu
  exact hc.trans (sub_le_comm.mp hu.2)

variable {w : ℕ} {T U : Col w → Mat (Fin r)} {f j : Tag w} {σ : Mat (Fin r)}

def closedStep (r : ℕ) (e : Bool) (p : Rows) (ts : Slices) (j : Tag w) :=
  promote r 1 5 p (allLetters r e ts (initial w)) (allLetters r e ts j)

def physicalOK (r : ℕ) (e : Bool) (p : Rows) (ts : Slices) (j : Tag w) :=
  inspect r 1 5 p (allLetters r e ts (initial w)) (allLetters r e ts j)

theorem read_physical (ht : Labeled r ts T (initial w)) (hu : Labeled r ts U j)
    (hp : Seed e σ p) (hw : 2^w*4 ≤ 16) (hi : physicalOK r e p ts j = true) :
    Reading e 1 (Strip.Transfer.shift e T U σ) (closedStep r e p ts j) := by
  have hg : r*1 ≤ 2^5 := by have := ht.size; omega
  exact ⟨((ht.all e).inspected (hu.all e) ht.size hw hg hp.length hi).length,
    (ht.all e).gauge (hu.all e) ht.size hw hg hp.length hi 0 (hp.gauge _)⟩

theorem go_in (ht : Labeled r ts T (initial w)) (hu : Labeled r ts U j)
    (hp : Seed true σ p) (hw : 2^w*4 ≤ 16) (hi : physicalOK r true p ts j = true) :
    Reading true 1 (send T U σ) (closedStep r true p ts j) := read_physical ht hu hp hw hi

theorem go_out (ht : Labeled r ts T (initial w)) (hu : Labeled r ts U j)
    (hp : Seed false σ p) (hw : 2^w*4 ≤ 16) (hi : physicalOK r false p ts j = true) :
    Reading false 1 (receive T U σ) (closedStep r false p ts j) := read_physical ht hu hp hw hi

end SquareBand.Film
