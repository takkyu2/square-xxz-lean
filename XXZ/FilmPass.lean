module

public import XXZ.FilmLabel
public import XXZ.Sheet.Strip.Sliced

/-!
# Rounding once after the full sum over the hidden alphabet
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


def carry (r n g : ℕ) (p : Rows) (ts us : Slices) : Rows :=
  output r n g us (fronts r n g p ts)

def promote (r n g : ℕ) (p : Rows) (ts us : Slices) : Rows :=
  restore r n (carry r n g p ts us)

def inspect (r n g : ℕ) (p : Rows) (ts us : Slices) : Bool :=
  fuseTest r n g us (fronts r n g p ts) (carry r n g p ts us)

variable {ι : X ≃ Fin k} {T U : X → Mat (Fin r)}

omit [DecidableEq X] in
theorem Print.inspected (ht : Print r e ι T ts) (hu : Print r e ι U us) (hr : r ≤ 32)
    (hk : k ≤ 16) (hg : r*n ≤ 2^g) (hp : p.length = r) (hi : inspect r n g p ts us = true) :
    Pass r n k p ts us (promote r n g p ts us) :=
  secondPass hk (by omega) hg ht.length hu.length hu.width
    (fronts_mid (by omega) hg hp ht.width) hi rfl

omit [DecidableEq X] in
theorem Print.move (ht : Print r e ι T ts) (hu : Print r e ι U us) (hr : r ≤ 32)
    (h : Pass r n k p ts us q) (a : Fin n) :
    size e (environment r n q a -
      Strip.Transfer.shift e T U (environment r n p a)) (1/10^22) := by
  rw [ht.eq,hu.eq,shift_rename]
  have hb : (r : ℝ) ≤ 32 := by exact_mod_cast hr
  cases e
  · exact (h.right a).mono (by unfold stepError; linarith only [hb])
  · have hh := pow_le_pow_left₀ (by positivity) hb 2
    exact (h.left a).mono (by unfold stepError; linarith only [hh])

omit [DecidableEq X] in
theorem Print.gauge (ht : Print r e ι T ts) (hu : Print r e ι U us)
    (hr : r ≤ 32) (hk : k ≤ 16) (hg : r*n ≤ 2^g)
    (hp : p.length = r) (hi : inspect r n g p ts us = true) (a : Fin n)
    {Z : Mat (Fin r)} (hz : Gauge e m Z (environment r n p a)) :
    Gauge e (m+1) (Strip.Transfer.shift e T U Z)
      (environment r n (promote r n g p ts us) a) :=
  hz.advance ht.cap hu.cap (ht.move hu hr (ht.inspected hu hr hk hg hp hi) a)

end SquareBand.Film
