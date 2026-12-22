module

public import XXZ.LoomGram

/-!
# The weighted square as an exact matrix and a uniform entry bound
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

def penalty (s : Bid n) :=
  s.matrixᴴ * priceInv (above s.d) s.tau * s.matrix

def charge (s : Bid n) (k : Fin n) : ℝ :=
  if above s.d k then 2*s.tau⁻¹ else 2*s.tau

theorem penalty_eq (s : Bid n) (i j : Fin n) :
    s.penalty i j = ∑ k, s.matrix k i * s.charge k * s.matrix k j := by
  rw [penalty,Matrix.mul_apply]
  simp only [priceInv,Matrix.mul_diagonal,Matrix.conjTranspose_apply,star_trivial,charge]

variable (h : s.Fits)
include h

theorem charge_le (k : Fin n) : |s.charge k| ≤ 4 := by
  obtain ⟨_,_,ht,hu⟩ := h.positive
  have ha : (s.t:ℝ) ≤ 2*s.u := by exact_mod_cast (show s.t ≤ 2*s.u by unfold Fits at h; omega)
  have hb : (s.u:ℝ) ≤ 2*s.t := by exact_mod_cast (show s.u ≤ 2*s.t by unfold Fits at h; omega)
  rw [charge,tau]
  split
  · rw [abs_of_pos (by positivity),inv_div,← mul_div_assoc,div_le_iff₀ ht]; linarith
  · rw [abs_of_pos (by positivity),← mul_div_assoc,div_le_iff₀ hu]; linarith

theorem penalty_le (i j : Fin n) : |s.penalty i j| ≤ 16*n := by
  rw [penalty_eq]
  refine (abs_sum_le_sum_abs ..).trans (le_trans (sum_le_sum (g:=fun _ => (2:ℝ)*4*2) ?_) ?_)
  · intro k _
    rw [abs_mul,abs_mul]
    exact mul_le_mul (mul_le_mul (h.matrix_le _ _) (charge_le h k) (abs_nonneg _) (by norm_num))
      (h.matrix_le _ _) (abs_nonneg _) (by norm_num)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by ring)

theorem charge_eq (k : Fin n) :
    s.charge k = 2*(s.part k:ℝ)/(s.t * (s.u:ℝ)) := by
  obtain ⟨_,_,ht,hu⟩ := h.positive
  simp only [charge,tau,above,Nat.ble_eq,part,Int.cast_ite,Int.cast_pow,Int.cast_natCast]
  split <;> split <;> first | omega | field_simp

theorem gram_real (i j : Fin n) :
    s.penalty i j = (s.gram i j:ℝ) / s.gamma := by
  obtain ⟨ha,hb,ht,hu⟩ := h.positive
  rw [penalty_eq,gram_eq h,Int.cast_sum,sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [charge_eq h]
  simp only [matrix,Matrix.of_apply,normJ,gamma,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_mul]
  field_simp

end Bid

end Board

end XY.Square.Weld.Loom
