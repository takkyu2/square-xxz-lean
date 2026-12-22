module

public import XXZ.LoomTranspose

/-!
# Skew perturbations realizing the certified bid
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

def pivot (s : Bid n) (hp : Paired n s.d s.P) (hq : Paired n s.d s.Q) :=
  s.sigma • (moves hp).op - s.sigma⁻¹ • (moves hq).op

def skew (s : Bid n) (hp : Paired n s.d s.P) (hq : Paired n s.d s.Q) :=
  s.matrix - s.pivot hp hq

variable (hp : Paired n s.d s.P) (hq : Paired n s.d s.Q)

theorem adjust_skew :
    adjust s.sigma (moves hp).op (moves hq).op (s.skew hp hq) = s.matrix := by
  rw [adjust,skew,pivot,add_sub_cancel]

theorem pivot_scaled (h : s.Fits) (i j : Fin n) :
    2*s.pivot hp hq i j = (s.Outside i j : ℝ) / s.normJ := by
  obtain ⟨ha,hb,_⟩ := h.positive
  simp only [pivot,sigma,Outside,normJ,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    op_entry,Int.cast_sub,Int.cast_ite,Int.cast_mul,Int.cast_pow,Int.cast_natCast,
    Int.cast_ofNat,Int.cast_zero,Nat.cast_mul,Nat.cast_ofNat]
  split <;> split <;> field_simp <;> ring

theorem skew_correct (h : s.Fits) (hz : s.Opposite) :
    (s.skew hp hq)ᴴ = -s.skew hp hq := by
  ext i j
  have h₁ := pivot_scaled hp hq h i j
  have h₂ := pivot_scaled hp hq h j i
  rw [← hz i j,Int.cast_add] at h₁
  rw [← hz j i,Int.cast_add] at h₂
  simp only [skew,Matrix.conjTranspose_apply,star_trivial,Matrix.neg_apply,
    Matrix.sub_apply,matrix,Matrix.of_apply]
  rw [add_div] at h₁ h₂
  linarith

end Bid

end Board

end XY.Square.Weld.Loom
