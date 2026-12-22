module

public import XXZ.TowerCost

/-!
# The squared norm ratio loses at most one commutator per step
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Tower

open Finset Matrix Selection XY.Square.Near
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B H P Q : Op X} {v w : Wave X}
  {a b c d r s t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}

theorem reverse (ha : ‖adOp Aᴴ A‖ ≤ δ) (v : Wave X) :
    mass (Aᴴ *ᵥ v) ≤ mass (A *ᵥ v) + δ*mass v := by
  have he := (Pulse.val_norm v (adOp A Aᴴ)).trans
    (mul_le_mul_of_nonneg_right ((flip A Aᴴ).trans_le ha) (mass_nonneg _))
  have hh := Pulse.val_square v Aᴴ
  rw [conjTranspose_conjTranspose] at hh
  rwa [adOp,Pulse.val_sub,hh,Pulse.val_square,sub_le_iff_le_add'] at he

theorem step_ratio (ha : ‖adOp Aᴴ A‖ ≤ δ) (hr : 0 ≤ r)
    (hv : r*mass v ≤ mass (A *ᵥ v)) :
    (r-δ)*mass (A *ᵥ v) ≤ mass (A *ᵥ (A *ᵥ v)) := by
  have he := shifted_mass (Aᴴ*A) v r
  rw [ev_square,Complex.ofReal_re,← mulVec_mulVec] at he
  linarith only [mass_nonneg ((Aᴴ*A-(r:ℂ) • 1) *ᵥ v),he,
    reverse ha (A *ᵥ v),mul_le_mul_of_nonneg_left hv hr]

theorem chain (ha : ‖adOp Aᴴ A‖ ≤ δ) (hr : 0 ≤ r) (hv : mass v = 1)
    (hx : r+n*δ ≤ mass (A *ᵥ v)) :
    r^n ≤ mass (A^n *ᵥ v) ∧ r*mass (A^n *ᵥ v) ≤ mass (A *ᵥ (A^n *ᵥ v)) := by
  have hd := (norm_nonneg _).trans ha
  induction n generalizing r with
  | zero =>
    simp only [pow_zero,one_mulVec,hv,mul_one,Nat.cast_zero,zero_mul,add_zero] at hx ⊢
    exact ⟨le_rfl,hx⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hx
    obtain ⟨h₁,h₂⟩ := ih (add_nonneg hr hd) (by linarith only [hx])
    rw [pow_succ' r,pow_succ' A,← mulVec_mulVec]
    refine ⟨(mul_le_mul (le_add_of_nonneg_right hd) ?_ ?_ ?_).trans h₂,?_⟩
    · exact (pow_le_pow_left₀ hr (le_add_of_nonneg_right hd) _).trans h₁
    · positivity
    · positivity
    simpa only [add_sub_cancel_right] using step_ratio ha (add_nonneg hr hd) h₂

end XY.Square.Tower
