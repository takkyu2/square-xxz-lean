module

public import XXZ.LoomPenalty

/-!
# Reading the two linear rewards from directed edges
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


def earned (n d : ℕ) (P H : Words) : ℤ :=
  addUp n fun i => if d ≤ i ∧ P i < n then level H i (P i) else 0

variable {P H : Words} {A : RM n}

theorem edge_sum (h : Paired n d P) (H : Words) :
    earned n d P H = ∑ e ∈ (moves h).edges, level H e.1 e.2 := by
  rw [earned,addUp_eq,moves]
  simp only [sum_filter,Fintype.sum_prod_type,above,Nat.ble_eq]
  refine sum_congr rfl fun i _ => ?_
  by_cases ht : d ≤ i.val ∧ P i < n
  · let j : Fin n := ⟨P i,ht.2⟩
    rw [sum_eq_single j,ite_eq_left ht,ite_eq_left ⟨ht.1,rfl⟩]
    · intro k _ hk
      rw [ite_eq_right (show ¬(d ≤ i.val ∧ P i = k.val) from fun e => hk (Fin.ext e.2.symm))]
    exact fun e => False.elim (e (mem_univ _))
  rw [ite_eq_right ht]
  symm
  apply sum_eq_zero
  intro j _
  rw [ite_eq_right (show ¬(d ≤ i.val ∧ P i = j.val) by omega)]

def credit (n : ℕ) (x : ℤ) : ℝ := (x:ℝ)/2^69 - (n:ℝ)^2*precision

theorem credit_le (h : Paired n d P) (ha : A.PosSemidef) (hh : Nearby A H) :
    credit n (earned n d P H) ≤ trace (A * (moves h).op) := by
  have hc : ((moves h).edges.card:ℝ) ≤ (n:ℝ)^2 := by
    have := card_le_univ (moves h).edges
    rw [Fintype.card_prod,Fintype.card_fin,← pow_two] at this
    exact_mod_cast this
  rw [credit,edge_sum h,Int.cast_sum,sum_div,(moves h).price ha]
  refine le_trans (sub_le_sub_left (mul_le_mul_of_nonneg_right hc ?_) _) ?_
  · unfold precision; positivity
  rw [← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  exact sum_le_sum fun e _ => by linarith [(abs_le.mp (hh e.1 e.2)).1]

end Board

end XY.Square.Weld.Loom
