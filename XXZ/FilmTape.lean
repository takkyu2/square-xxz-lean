module

public import XXZ.FilmQuad

/-!
# A family of error enclosures for the complete set of boundary words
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
variable {w : ℕ} {b : Bool}

structure Tape (e b : Bool) (T U : StripSeq w (Fin r) n) (σ : Mat (Fin r)) (p : Rows) : Prop where
  length : p.length = r
  entry : ∀ x y, Gauge e n (action e b T U σ x y) (environment r (4^n) p (serial e x y))

structure Seed (e : Bool) (σ : Mat (Fin r)) (p : Rows) : Prop where
  length : p.length = r
  size : size e σ 1
  value : ∀ i : Fin 1, environment r 1 p i = σ

theorem Seed.gauge {σ : Mat (Fin r)} (h : Seed e σ p) (i : Fin 1) :
    Gauge e 0 σ (environment r 1 p i) := by
  rw [h.value]
  exact Gauge.zero h.size

theorem Tape.zero {T U : StripSeq w (Fin r) 0} {σ : Mat (Fin r)} (h : Seed e σ p) :
    Tape e b T U σ p := by
  refine ⟨h.length, fun x y => ?_⟩
  rw [action_zero]
  exact h.gauge _

theorem Tape.advance {T U : StripSeq w (Fin r) (n+1)} {σ : Mat (Fin r)}
    {f j : Tag w} (h : Tape e b (dropEdge e T) (dropEdge e U) σ p)
    (ht : Labeled r ts (T (outEdge e n)) f) (hu : Labeled r us (U (outEdge e n)) j)
    (hw : 2^w*2 ≤ 16) (hg : r*4^n ≤ 2^g)
    (hi : approved r n g p (openLetters r e b ts f) (openLetters r e b us j) = true) :
    Tape e b T U σ (quartet r n g p (openLetters r e b ts f) (openLetters r e b us j)) := by
  refine ⟨combine_length _ _ _ _, fun x y => ?_⟩
  rw [action_step,quartet,combined _ hg]
  exact (ht.reveal e b _).gauge (hu.reveal e b _) ht.size hw hg h.length (approved.check hi _ _) _
    (h.entry _ _)

theorem Tape.close {T U : StripSeq w (Fin r) (n+m)} {σ : Mat (Fin r)}
    (h : Tape true b (beginWith n m T) (beginWith n m U) σ p)
    (j : Tape false b (endWith n m T) (endWith n m U) 1 q)
    (hn : n ≤ 4) (hm : m ≤ 4) (x y : Row n) (u v : Row m) :
    |Strip.Transfer.inner (environment r (4^n) p (serial true x y))
        (environment r (4^m) q (serial false u v)) -
        picture b T U σ (Fin.append x u) (Fin.append y v)| ≤ 1/10^18 := by
  rw [picture_parts]
  exact Gauge.pair hn hm (h.entry x y) (j.entry u v)

end SquareBand.Film
