module

public import XXZ.DrivePreserve

/-!
# Commutators of the growing real average with arbitrary window order
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Drive

open Finset Matrix Selection XY.Square.Near Pin Pulse.Iso Faint Kick
open scoped Matrix.Norms.L2Operator ComplexOrder
open Band NormedSpace

variable {X : Type} [Fintype X] {A B H U T V : Op X} {v w : Wave X}
  {a b c r s z t K μ h E ε δ C D : ℝ} {n k m L R : ℕ} {ψ : Wave (Site L)}
  {p q : Parameters} {u f g : Wave (Site L)} {x y : Site L} {i j : Cell}

theorem local_comm (hi : Function.Injective (windowMap L n)) (x : Site L) (o : Bool) :
    ‖adOp (ax (wide L n false)) (ladder x o)‖ ≤ 4 / volume n := by
  rw [ax,Tower.wide_adj,linear_ad,wide,wide,smul_ad,smul_ad,← smul_add,Tower.scale_norm]
  apply div_le_div_of_nonneg_right _ (volume_pos _).le
  exact (norm_add_le ..).trans ((add_le_add (ad_collective hi false x o)
    (ad_collective hi true x o)).trans (by norm_num))

theorem comm_w (hi : Function.Injective (windowMap L n)) (x : Site L) :
    ‖adOp (ax (wide L n false)) (W x)‖ ≤ 8 / volume n := by
  rw [← site_w,ay,ladder_adj,ad_smul,norm_smul,Complex.norm_I,one_mul,ad_sub]
  apply (norm_sub_le ..).trans
  exact (add_le_add (local_comm hi x _) (local_comm hi x _)).trans_eq (by ring)

theorem comm_avg (hi : Function.Injective (windowMap L n)) (R : ℕ) (o : Bool) :
    ‖adOp (ax (wide L n false)) (wide L R o)‖ ≤ 4 / volume n := by
  rw [show wide L R o = (((volume R)⁻¹:ℝ):ℂ) • collective (windowMap L R) o from rfl,ad_smul,Tower.scale_norm,div_le_iff₀ (volume_pos R),mul_comm,collective,ad_sum]
  exact Tower.sum_bound _ fun _ => local_comm hi _ _

theorem comm_product (hi : Function.Injective (windowMap L n)) (R : ℕ) (o b : Bool) :
    ‖adOp (ax (wide L n false)) (wide L R o * wide L R b)‖ ≤ 8 / volume n := by
  rw [ad_product]
  exact (norm_add_le ..).trans ((add_le_add (Kick.prod (comm_avg hi R o) (wide_norm ..))
    (Kick.prod (wide_norm ..) (comm_avg hi R b))).trans_eq (by ring))

theorem comm_quad (hi : Function.Injective (windowMap L n)) (R : ℕ) :
    ‖adOp (ax (wide L n false)) (quad (wide L R false))‖ ≤ 16 / volume n := by
  rw [quad,Tower.wide_adj,ad_linear]
  exact (norm_add_le ..).trans ((add_le_add (comm_product hi R true false)
    (comm_product hi R false true)).trans_eq (by ring))

theorem quad_norm (L R : ℕ) : ‖quad (wide L R false)‖ ≤ 2 := by
  rw [quad,Tower.wide_adj]
  exact (norm_add_le ..).trans ((add_le_add (Kick.prod (wide_norm ..) (wide_norm ..))
    (Kick.prod (wide_norm ..) (wide_norm ..))).trans (by norm_num))

end XY.Square.Drive
