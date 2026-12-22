module

public import XXZ.LoomPass

/-!
# Ordinary and sign-conjugated tables after a row projection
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

set_option exponentiation.threshold 1024

structure Double where
  plain : ℕ → Rows
  signed : ℕ → Rows

def checkDouble (a : ℕ) (E : ℕ → ℕ → Rows) (f g : ℕ → Site)
    (D : Double) (i : ℕ) :=
  E (f i) (g i) == D.plain i && both a (D.plain i) (D.signed i)

structure Tagged (d a n : ℕ) (f g : ℕ → Site) (D : Double)
    (A : Site → Site → RM 19) : Prop where
  plain : ∀ i : Fin n, Packs a d (D.plain i) (A (f i) (g i))
  signed : ∀ i : Fin n, Packs a d (D.signed i) (liftInt S * A (f i) (g i) * liftInt S)

variable (h : ∀ i : Site, p.Suitable i)

theorem project_ok {E : ℕ → Rows} {A : Site → RM 19} {f g : ℕ → Site}
    {D : Double} {u : ℤ} (hb : budget a) (hE : ∀ i : Site, Packs a d (E i) (A i))
    (hc : Piece (checkDouble (a+96) (p.channel E a k u) f g D) 0 n) :
    Tagged (d+64) (a+96) n f g D (projectBit (p.bundle h) p.display k u A) := by
  have hm (i : Fin n) := hc i (Nat.zero_le _) i.isLt
  simp only [checkDouble,Bool.and_eq_true,beq_iff_eq] at hm
  have hp (i : Fin n) := p.channel_ok h E hb hE k u (f i) (g i)
  constructor
  · intro i
    rw [← (hm i).1]
    exact hp i
  intro i
  have ht := hp i
  rw [(hm i).1] at ht
  exact p.both_packs h ht (hm i).2

def Diag (d a : ℕ) (D : Double) (A : Site → Site → RM 19) :=
  Tagged d a 89 tab tab D A

theorem Diag.main {A : Site → Site → RM 19} {D : Double} (he : Diag d a D A) (i : Site) :
    Packs a d (D.plain i) (A i i) := by
  simpa only [tab_eq] using Tagged.plain he i

theorem Diag.turn {A : Site → Site → RM 19} {D : Double} (he : Diag d a D A) (i : Site) :
    Packs a d (D.signed i) (liftInt S * A i i * liftInt S) := by
  simpa only [tab_eq] using Tagged.signed he i

end Board

end XY.Square.Weld.Loom
