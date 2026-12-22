module

public import XXZ.NearMode

/-!
# A volume-independent oscillator-strength estimate for the perpendicular spin
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Near

open Finset Matrix Selection Pulse.Iso
open scoped Matrix.Norms.L2Operator

variable {t K μ h E : ℝ} {L : ℕ} {ψ : Wave (Site L)}

open Instrument

theorem double (hg : FieldGround t K μ h E L ψ) {P : Op (Site L)} (hp : Pᴴ = P) :
    ev ψ (osc P (fieldOp t K μ h L)) =
      2 * ev (P *ᵥ ψ) (gapOp t K μ h E L) := by
  let H := gapOp t K μ h E L
  have hz : H *ᵥ ψ = 0 := hg.zero
  have hm : adOp P H = adOp P (fieldOp t K μ h L) := by
    rw [show H = fieldOp t K μ h L - _ by rfl,ad_sub,ad_smul,
      show adOp P 1 = 0 by simp [adOp],smul_zero,sub_zero]
  have he : ev ψ (P*P*H) = 0 := by
    rw [← br_ev,← mulVec_mulVec,hz,mulVec_zero]
    simp [br]
  have hh := ev_adjoint ψ (P*P*H)
  rw [conjTranspose_mul,conjTranspose_mul,hp,show Hᴴ=H from (gap_hermitian ..).eq,he,map_zero] at hh
  have hi : osc P H = P*H*P + P*H*P - P*P*H - H*(P*P) := by
    unfold osc adOp
    noncomm_ring
  rw [osc,← hm,← osc,hi,ev_post,hp,ev_sub,ev_sub,ev_add,he,hh,two_mul,sub_zero,sub_zero]

theorem bill (hg : FieldGround t K μ h E L ψ) (hh : |h| ≤ 1) (u : Site L → ℝ) :
    (ev (Instrument.mode W u *ᵥ ψ) (gapOp t K μ h E L)).re ≤
      16*magnitude t K μ * ∑ x, (u x)^2 := by
  let P := Instrument.mode W u
  let c := magnitude t K μ
  let y (x : Site L) (b : Bool) := x + project L (step b)
  have ha (x : Site L) (b : Bool) :
      (ev ψ (osc P (term t K μ h x (y x b)))).re ≤ 8*c*((u x)^2+(u (y x b))^2) := by
    apply le_trans (Pulse.val_norm ..)
    rw [hg.unit,mul_one]
    apply le_trans ((term_local t K μ h x (y x b)).osc_le (neighbor_ne L x b) u)
    have hc : ‖term t K μ h x (y x b)‖ ≤ c := term_le hh _ _ _ _ _
    gcongr
  have hb (b : Bool) : (∑ x, (ev ψ (osc P (term t K μ h x (y x b)))).re) ≤
      16*c * ∑ x, (u x)^2 := by
    have he := sum_le_sum (s := univ) (fun x _ => ha x b)
    rw [← mul_sum,sum_add_distrib,
      show (∑ x, (u (y x b))^2) = ∑ x, (u x)^2 from
        Equiv.sum_comp (Equiv.addRight (project L (step b))) (fun x => (u x)^2)] at he
    linarith only [he]
  have hd := congrArg Complex.re (double hg (mode_adj (fun x => (Ray.W_h x).eq) u))
  rw [split] at hd
  simp only [osc,ad_sum,← sum_neg_distrib,ev_sum,Complex.re_sum,two_mul,Complex.add_re] at hd
  rw [sum_comm,Fintype.sum_bool] at hd
  change _ ≤ 16*c * _
  have hu := hb true
  have hv := hb false
  unfold P y osc at hu hv
  linarith only [hu,hv,hd]

end XY.Square.Near
