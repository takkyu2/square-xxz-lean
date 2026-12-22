module

public import XXZ.LoomIncome

/-!
# Transferring the integer score to the penalty trace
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

def debit (s : Bid n) (x : ℤ) : ℝ :=
  (x:ℝ)/(2^69 * s.gamma) + 16*(n:ℝ)^3*precision

theorem measured {w : ℕ → ℤ} {x : ℤ} (ht : Piece (s.scoreTest w) 0 n)
    (hw : addUp n w = x) :
    x = ∑ i : Fin n, ∑ j : Fin n, s.gram i j * level s.H i j := by
  rw [← hw,addUp_eq]
  refine sum_congr rfl fun i _ => ?_
  have hx := ht i (Nat.zero_le _) i.isLt
  rw [scoreTest,beq_iff_eq,score,addUp_eq] at hx
  exact hx.symm

theorem debit_le {A : RM n} {x : ℤ} (h : s.Fits) (hh : Nearby A s.H)
    (hw : x = ∑ i : Fin n, ∑ j : Fin n, s.gram i j * level s.H i j) :
    trace (A * s.penalty) ≤ s.debit x := by
  have hf (i j : Fin n) :
      s.penalty i j * A j i ≤ (s.gram i j:ℝ) * level s.H i j / (2^69*s.gamma) +
        16*n*precision := by
    have hd := mul_le_mul (penalty_le h i j) (hh j i) (abs_nonneg _) (by positivity)
    rw [← abs_mul,level_comm _ j i] at hd
    have ha := le_trans (le_abs_self _) hd
    rw [mul_sub,gram_real h] at ha
    rw [div_mul_div_comm,mul_comm (s.gamma:ℝ)] at ha
    rw [gram_real h]
    linarith
  rw [trace_mul_comm,Matrix.trace,debit,hw]
  simp only [diag_apply,Matrix.mul_apply,Int.cast_sum,Int.cast_mul,sum_div]
  refine le_trans (sum_le_sum fun i _ => sum_le_sum fun j _ => hf i j) ?_
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  exact le_of_eq (by ring)

end Bid

end Board

end XY.Square.Weld.Loom
