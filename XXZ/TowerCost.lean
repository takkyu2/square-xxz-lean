module

public import XXZ.TowerTwice

/-!
# Using the full-space ground inequality for non-self-adjoint polynomial trials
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

theorem double (hv : H *ᵥ v = 0) (hh : H.IsHermitian) (P : Op X) :
    ev v (-adOp Pᴴ (adOp P H)) = ev (P *ᵥ v) H + ev (Pᴴ *ᵥ v) H := by
  have hz (Q : Op X) : ev v (Q * H) = 0 := by
    rw [← br_ev,← mulVec_mulVec,hv,mulVec_zero,br_zero]
  have he := ev_adjoint v ((P*Pᴴ)*H)
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,hh.eq,hz,map_zero] at he
  have hi : -adOp Pᴴ (adOp P H) = Pᴴ*H*P + P*H*Pᴴ - Pᴴ*P*H - H*(P*Pᴴ) := by
    unfold adOp
    noncomm_ring
  rw [hi,ev_sub,ev_sub,ev_add,hz,he,sub_zero,sub_zero,ev_post,ev_post,conjTranspose_conjTranspose]

theorem ground_cost (hg : FieldGround t K μ h E L ψ) (P : Op (Site L)) :
    (ev (P *ᵥ ψ) (gapOp t K μ h E L)).re ≤ ‖adOp Pᴴ (adOp P (fieldOp t K μ h L))‖ := by
  have he := Pulse.val_norm ψ (-adOp Pᴴ (adOp P (gapOp t K μ h E L)))
  have hs : adOp P (gapOp t K μ h E L) = adOp P (fieldOp t K μ h L) := by
    rw [gapOp,ad_sub,ad_smul,show adOp P 1 = 0 by simp [adOp],smul_zero,sub_zero]
  rw [Pulse.val,norm_neg,hg.unit,mul_one,double hg.zero (gap_hermitian ..),hs,
    Complex.add_re] at he
  exact (le_add_of_nonneg_right (hg.lower _)).trans he

theorem price (hg : FieldGround t K μ h E L ψ) {A : Op (Site L)} (ha : ‖A‖ ≤ 1)
    (c : ℝ) (n : ℕ) :
    (ev (geom A c n *ᵥ ψ) (gapOp t K μ h E L)).re ≤
      budget c n ^ 2 * (‖adOp Aᴴ (adOp A (fieldOp t K μ h L))‖ +
        ‖adOp Aᴴ A‖*‖adOp A (fieldOp t K μ h L)‖) :=
  (ground_cost hg _).trans (bound ha _ c n)

end XY.Square.Tower
