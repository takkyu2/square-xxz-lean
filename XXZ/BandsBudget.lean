module

public import XXZ.BandsHankel
public import XXZ.StrandPack
public import XXZ.NearMode
public import XXZ.NearReach

/-!
# Uniform norm budgets in units J = 1
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bands

open Matrix Finset Instrument Momentum Pulse.Axis Poles
open scoped ComplexOrder
open Dots Pulse.Iso
open scoped Matrix.Norms.L2Operator
open Strand

variable {L : ℕ} {t K u r d C : ℝ} {ψ φ : Wave (Site L)} {q : Bool} {p : Site L}
  {X : Type} [Fintype X] {H : Op X} {f g : ℝ → ℝ}
  {i j : Site L} {a b : ℝ} {U V : Op (Site L)}
  {n m : ℕ} {A B : Op (Site L)} {s : Finset (Site L)}

theorem gate_norm (h : IsGate A) : ‖A‖ ≤ 1 := by
  apply Pulse.norm_by_mass zero_le_one
  intro φ
  rw [act_norm h]
  simp

theorem sx_bound (i : Site L) : ‖sx i‖ ≤ 1 := gate_norm (by rw [IsGate,xh,xx])
theorem sy_bound (i : Site L) : ‖sy i‖ ≤ 1 := gate_norm (by rw [IsGate,yh,neg_mul,yy,neg_neg])

theorem z_bound (i : Site L) : ‖spinZ i‖ ≤ 1/2 := by
  have hh : ‖sz i‖ ≤ 1 := gate_norm (by rw [IsGate,zh,zz])
  rw [z_factor,norm_smul] at hh
  norm_num at hh
  linarith

theorem axis_norm (q : Bool) (i : Site L) : ‖axis q i‖ ≤ 1/2 := by
  cases q
  · rw [axis,ite_eq_right (by decide),spinX,add_comm (ladder i true),norm_smul]
    have hh : ‖ladder i false + ladder i true‖ ≤ 1 := sx_bound i
    norm_num
    linarith
  rw [axis,ite_eq_left rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,color,stagger_abs,one_mul]
  exact z_bound _

theorem bond_comm_norm (hk : 0 ≤ K) (hu : K ≤ 2) (hne : i ≠ j) (A : Op (Site L)) :
    ‖adOp (piece (1/2) K (2*K) i j) A‖ ≤ 2 * ‖A‖ := by
  have hh : ‖hop i j + hop j i‖ ≤ 1 := by
    have hv : ‖sx i * sx j - sy i * sy j‖ ≤ 2 := by
      apply (norm_sub_le ..).trans
      have xx := (norm_mul_le (sx i) (sx j)).trans
        (mul_le_mul (sx_bound _) (sx_bound _) (norm_nonneg _) zero_le_one)
      have yy := (norm_mul_le (sy i) (sy j)).trans
        (mul_le_mul (sy_bound _) (sy_bound _) (norm_nonneg _) zero_le_one)
      linarith
    rw [Dots.transverse hne,norm_smul] at hv
    norm_num at hv
    linarith
  have hz := (norm_mul_le (spinZ i) (spinZ j)).trans
    (mul_le_mul (z_bound _) (z_bound _) (norm_nonneg _) (by norm_num))
  rw [center,linear_ad,smul_ad,show adOp 1 A = 0 by simp [adOp],smul_zero,add_zero]
  apply (Near.comm_norm ..).trans
  refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) ?_) (norm_nonneg _)
  apply (norm_add_le ..).trans
  rw [norm_smul,norm_smul,norm_neg,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hk,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  linarith only [hh,mul_le_mul_of_nonneg_left hz hk,hu]

end XY.Square.Bands
