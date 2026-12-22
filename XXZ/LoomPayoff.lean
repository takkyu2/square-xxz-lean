module

public import XXZ.LoomDebit

/-!
# Lower bounds for the local vertical price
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

open Contraction
open SquareBand.Gram

namespace Bid

variable {s : Bid n} {i j : ℕ}

def gain (s : Bid n) (X Y W : ℤ) (U V : ℝ) :=
  s.rate * (s.sigma * credit n X + credit n Y / s.sigma) -
    (s.rate^2 * weigh s.tau U V + s.debit W)/2

structure Paid (s : Bid n) (U V e : ℝ) : Prop where
  valid : s.Fits
  inward : Paired n s.d s.P
  removal : Paired n s.d s.Q
  opposite : s.Opposite
  enough : ∀ A : RM n, A.PosSemidef → Nearby A s.H →
    e ≤ fee s.sigma s.rate (weigh s.tau U V) A (moves inward).op (moves removal).op
      (priceInv (above s.d) s.tau) (s.skew inward removal)

theorem paid {U V e : ℝ} {X Y W : ℤ} {w : ℕ → ℤ} (h : s.Fits)
    (hp : Paired n s.d s.P) (hq : Paired n s.d s.Q)
    (hz : s.Opposite) (hx : earned n s.d s.P s.H = X) (hy : earned n s.d s.Q s.H = Y)
    (ht : Piece (s.scoreTest w) 0 n) (hw : addUp n w = W)
    (he : e ≤ s.gain X Y W U V) : s.Paid U V e := by
  refine ⟨h,hp,hq,hz,?_⟩
  intro A ha hh
  have hs := h.prices.1
  have ha' := credit_le hp ha hh
  have hb' := credit_le hq ha hh
  rw [hx] at ha'
  rw [hy] at hb'
  have hc := debit_le h hh (measured ht hw)
  refine he.trans ?_
  simp only [gain,fee,adjust_skew]
  exact sub_le_sub
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ha' hs.le)
      (div_le_div_of_nonneg_right hb' hs.le)) s.rate_nonneg)
    (div_le_div_of_nonneg_right (add_le_add le_rfl hc) (by norm_num))

end Bid

end Board

end XY.Square.Weld.Loom
