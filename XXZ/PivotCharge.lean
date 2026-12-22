module

public import XXZ.BeaconTop
public import XXZ.AzimuthMoving
public import XXZ.Number

/-!
# Exact charge selection for polynomial powers of a direction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pivot

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder
open Beacon

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}
  {d i l : ℕ} {N : ℤ}

theorem vacant (hc : HasCount N ψ) (hp : Grade j P) (hj : j ≠ 0) :
    ev ψ (P L 0) = 0 := by
  induction hp with
  | zero => simp [ev]
  | atom u hu =>
    exact hc.neutral (relabel (shiftMap L 0) u) (by rw [diff_relabel,hu]; exact hj)
  | plus _ _ ha hb => rw [Pi.add_apply,Pi.add_apply,ev_add,ha,hb,add_zero]
  | scale _ c ha => rw [Pi.smul_apply,Pi.smul_apply,ev_smul,ha,mul_zero]

theorem power_grade (k d : ℕ) : Grade (-(d:ℤ)) (pointer k ^ d) := by
  induction d with
  | zero => simp only [Nat.cast_zero,neg_zero,pow_zero]; exact .atom [] rfl
  | succ d ih =>
    rw [pow_succ,Nat.cast_succ,neg_add]
    exact ih.times (pointer_grade k)

def run (ψ : Wave (Site L)) (k d : ℕ) := (direction L k)^d *ᵥ ψ

theorem disjoint (hc : HasCount N ψ) (k : ℕ) (h : i ≠ d) :
    br (run ψ k i) (run ψ k d) = 0 := by
  have hh := vacant hc ((power_grade k i).adj.times (power_grade k d)) (by omega)
  rw [Pi.mul_apply,Pi.mul_apply,Pi.star_apply,Pi.star_apply,Pi.pow_apply,Pi.pow_apply,
    Pi.pow_apply,Pi.pow_apply,pointer_zero] at hh
  rw [run,run,br_adj,mulVec_mulVec,br_ev]
  exact hh

theorem unmatched (hc : HasCount N ψ) (k : ℕ) (h : i ≠ d+1) :
    br (run ψ k i) (ladder 0 false *ᵥ run ψ k d) = 0 := by
  have hl : Grade (-1) (Pulse.letter 0 false) := Grade.single 0 false
  have hh := vacant hc ((power_grade k i).adj.times (hl.times (power_grade k d))) (by omega)
  simp only [Pi.mul_apply,Pi.star_apply,Pi.pow_apply,pointer_zero,Pulse.letter,shiftMap,
    project_zero,zero_add] at hh
  rw [run,run,br_adj,mulVec_mulVec,mulVec_mulVec,br_ev,mul_assoc]
  exact hh

end XY.Square.Pivot
