module

public import XXZ.BeaconRadial

/-!
# Controlling a polynomial direction by scalar defects of both ladder samples
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Beacon

open Finset Matrix Selection Pulse Pulse.Iso Strand Azimuth Weave
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {ω η : State} {P Q : Spot} {x y : Cell} {j : ℤ}
  {g : Box t K μ} {σ : Series t K μ ω} {τ : Series t K μ η} {u : ℝ}

theorem radial (ha : ‖A‖ ≤ 1) (hv : mass v = 1) (hc : 0 ≤ c) (n : ℕ) :
    c*len ((modulusOp A n-(c:ℂ) • 1) *ᵥ v) ≤
      len ((A-(c:ℂ) • 1) *ᵥ v) + c*len ((Aᴴ-(c:ℂ) • 1) *ᵥ v) + √(down n) := by
  have hh : modulusOp A n * modulusOp A n - ((c:ℂ)^2) • 1 =
      Aᴴ*(A-(c:ℂ) • 1) + (c:ℂ) • (Aᴴ-(c:ℂ) • 1) - (Aᴴ*A-modulusOp A n*modulusOp A n) := by
    rw [Matrix.mul_sub,Matrix.mul_smul,mul_one,smul_sub,smul_smul,pow_two]
    abel
  apply (abs_lower ha hc v n).trans
  rw [hh,sub_mulVec,add_mulVec,← mulVec_mulVec]
  exact (len_sub ..).trans (add_le_add ((len_add ..).trans
    (add_le_add (len_contract (Cloud.adj_le ha) _) (len_scale_op hc ..).le)) (rejected ha hv n))

theorem scalar (ha : ‖A‖ ≤ 1) (hv : mass v = 1) (hc : 0 ≤ c) (n : ℕ) :
    c^2*len ((Azimuth.unit A n-1) *ᵥ v) ≤
      (1+c)*(len ((A-(c:ℂ) • 1) *ᵥ v)+√(down n)) + c*len ((Aᴴ-(c:ℂ) • 1) *ᵥ v) := by
  have hh : (c:ℂ) • (Azimuth.unit A n-1) =
      (A-(c:ℂ) • 1) - A*errorTerm (Azimuth.unit A n) -
        Azimuth.unit A n*(modulusOp A n-(c:ℂ) • 1) := by
    rw [modulusOp,errorTerm,smul_sub,Matrix.mul_sub,Matrix.mul_sub,mul_one,Matrix.mul_smul,
      mul_one,← mul_assoc A _ (Azimuth.unit A n),← other_abs,mul_assoc (Azimuth.unit A n),← abs_adj]
    abel
  have h₀ : len ((A*errorTerm (Azimuth.unit A n)) *ᵥ v) ≤ √(down n) := by
    rw [← mulVec_mulVec]; exact Real.sqrt_le_sqrt (removed ha hv n)
  have hi : c*len ((Azimuth.unit A n-1) *ᵥ v) ≤
      len ((A-(c:ℂ) • 1) *ᵥ v) + √(down n) + len ((modulusOp A n-(c:ℂ) • 1) *ᵥ v) := by
    rw [← len_scale_op hc,hh,sub_mulVec,sub_mulVec]
    apply (len_sub ..).trans
    apply add_le_add ((len_sub ..).trans (add_le_add le_rfl h₀))
    rw [← mulVec_mulVec]
    exact len_contract (unit_le ha n) _
  linarith only [mul_le_mul_of_nonneg_left hi hc,radial ha hv hc n]

end XY.Square.Beacon
